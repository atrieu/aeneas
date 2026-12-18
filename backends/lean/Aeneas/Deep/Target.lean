module
public import Lean
public import Aeneas.Std.Target
public import Aeneas.Std.Primitives
public import Aeneas.Deep.Basic
public import Aeneas.Deep.Tactic
public section

/-! # The configurations of a crate translated for several targets

A crate translated for several targets at once (Charon's `--targets`) has, for each function
whose body differs between the configurations, one function per configuration
(`f.«64bit-tables»`, …) and a *dispatcher* `f`, which calls the one of the target:

```lean
def f (x : T) : Result U := do
  let tgt ← get_target
  if tgt = "64bit-tables" then f.«64bit-tables» x
  else if … else f.«32bit-notables» x
```

`target` is opaque: the deep term of `f` has the leaf `get_target` (noncomputable, so the
drivers leave the term out) and a string literal per configuration. At a configuration `t` the
dispatcher is the call of the branch of `t`. `#deep_targets crate [t₁, …, tₙ]` defines, for each
dispatcher of the crate and each configuration `t`, the deep term of that call and its
denotation theorem under the hypothesis `target = t`:

```lean
def f.deep_target.«t» : <the type of f.deep> := .call (.crate FunName.f_t) … (the parameters)
theorem f.deep_target_eq.«t» : target = t → ∀ x, f x = (f.deep_target.«t»).denote (x ::ₑ .nil)
```

The term is the branch of `f.deep` for `t` (the last one when `t` is none of the literals: the
configurations listed are those of the literals and one more), moved out of the binder of
`tgt`: a call whose arguments are parameters or literals, elaborated again in the type
environment of `f.deep` without the type of the target (`String`, the last type of the
environment; the term is then closed when the dispatcher is). The theorem is proved by `simp` (the
comparisons of the literals) and `deep_rfl`. Nothing is trusted: the terms are checked by their
theorems, which the kernel checks. The drivers (`#deep_c`, `#deep_l`, `#deep_report`,
`#deep_l_theorem`) take `target := t` and use these terms in place of the dispatchers. -/

namespace Aeneas.Deep

open Lean Meta Elab Command Term

/-- Is this constant a deep term (its type is `Aeneas.Deep.Expr …` under binders)? -/
meta def isDeepTerm (n : Name) : TermElabM Bool := do
  if n.isInternal || n.getString! != "deep" then return false
  let some ci := (← getEnv).find? n | return false
  forallTelescope ci.type fun _ ty => do
    return (← whnfD ty).getAppFn.constName? == some ``Aeneas.Deep.Expr

/-- The deep term at the configuration `t` of the dispatcher whose deep term is `deep`
(`f.deep`): `f.deep_target.«t»` -/
meta def targetTerm (deep : Name) (t : String) : Name :=
  deep.getPrefix ++ `deep_target ++ Name.mkSimple t

/-- Its denotation theorem: `f.deep_target_eq.«t»` -/
meta def targetThm (deep : Name) (t : String) : Name :=
  deep.getPrefix ++ `deep_target_eq ++ Name.mkSimple t

/-- The denotation theorem of a deep term the drivers use (`foo.deep_eq` for `foo.deep`;
`f.deep_target_eq.«t»` for `f.deep_target.«t»`, under the hypothesis `target = t`), and
whether it takes that hypothesis -/
meta def denotationThm (term : Name) : Name × Bool :=
  match term with
  | .str (.str p "deep_target") t => (p ++ `deep_target_eq ++ Name.mkSimple t, true)
  | _ => (term.getPrefix ++ `deep_eq, false)

/-- The deep term of `deep` (`f.deep`) at the configuration `target` when there is one (a
dispatcher specialized by `#deep_targets`), `deep` otherwise -/
meta def atTarget (env : Environment) (target : Option String) (deep : Name) : Name :=
  match target with
  | some t => if env.contains (targetTerm deep t) then targetTerm deep t else deep
  | none => deep

/-- The arguments of `e` (up to reducible unfolding: `Expr.lit` is a leaf), an application
of the constructor `c` to all its arguments -/
meta def ctorArgs? (c : Name) (e : Lean.Expr) : MetaM (Option (Array Lean.Expr)) := do
  let e ← whnfR e
  let info ← getConstInfoCtor c
  if e.isAppOfArity c (info.numParams + info.numFields) then return some e.getAppArgs
  return none

/-- The string literal `e` -/
meta def strLit? (e : Lean.Expr) : MetaM (Option String) := do
  match (← whnfR e).consumeMData with
  | .lit (.strVal s) => return some s
  | _ => return none

/-- A dispatch: `bind (leaf (.fn "@getTarget") (.result (.var i)) …) p k`, `k` a chain of
`ite (eq (var 0) (lit cᵢ)) bᵢ …`. The index of the type of the target (a string) in the type
environment, the literals with their branches, and the last branch (inside the binder of
`tgt`) -/
structure Dispatch where
  tyIdx : Nat
  cases : Array (String × Lean.Expr)
  last : Lean.Expr

/-- The dispatch of a body (the arguments of the constructors, after their 7 parameters
`N F G` and the instances and `σ`: the first field is the context) -/
meta def dispatch? (body : Lean.Expr) : MetaM (Option Dispatch) := do
  let some a ← ctorArgs? ``Expr.bind body | return none
  let some l ← ctorArgs? ``Expr.leaf a[11]! | return none
  let tag ← whnfR l[8]!
  unless tag.isAppOfArity ``Leaf.fn 1 && (← strLit? tag.appArg!) == some "@getTarget" do
    return none
  -- the type of the leaf: `.result (.var i)`
  let some r ← ctorArgs? ``Ty.result l[9]! | return none
  let some tv ← ctorArgs? ``Ty.var r[1]! | return none
  let some i ← evalNat (← instantiateMVars tv[1]!) |>.run | return none
  let mut cases := #[]
  let mut k := a[13]!
  repeat
    let some i ← ctorArgs? ``Expr.ite k | break
    let some c ← ctorArgs? ``Cond.eq i[9]! | return none
    let some v ← ctorArgs? ``Expr.var c[10]! | return none
    unless (← whnfR v[9]!).isAppOf ``Var.zero do return none
    let some lt ← ctorArgs? ``Expr.leaf c[11]! | return none
    unless (← whnfR lt[8]!).isConstOf ``Leaf.lit do return none
    let some s ← strLit? lt[10]! | return none
    cases := cases.push (s, i[10]!)
    k := i[11]!
  if cases.isEmpty then return none
  return some { tyIdx := i, cases, last := k }

/-- The branch of a dispatch at the configuration `t` -/
meta def Dispatch.branch (d : Dispatch) (t : String) : Lean.Expr :=
  match d.cases.find? (·.1 == t) with
  | some (_, b) => b
  | none => d.last

/-- The elements of a list literal -/
meta def listElems (l : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let mut out := #[]
  let mut l ← whnfR l
  repeat
    if l.isAppOfArity ``List.cons 3 then
      out := out.push l.getAppArgs[1]!
      l ← whnfR l.getAppArgs[2]!
    else if l.isAppOfArity ``List.nil 1 then break
    else throwError "not a list literal{indentExpr l}"
  return out

/-- The type environment `σ` without the type of the target, its type of index `i`, when it is
the last one (it is the first type the body escapes into the environment, after the
parameters): the environment of the terms at a configuration, which do not read the target -/
meta def dropTargetTy (σ : Lean.Expr) (i : Nat) : MetaM Lean.Expr := do
  let σ ← whnfR σ
  unless σ.isAppOfArity ``TyEnv.mk 2 do return σ
  let tys ← listElems σ.getAppArgs[0]!
  unless i + 1 == tys.size do return σ
  return mkApp2 (mkConst ``TyEnv.mk) (← mkListLit (mkSort 1) tys.pop.toList) σ.getAppArgs[1]!

/-- The deep variable of index `i`, as syntax -/
meta def varStx (i : Nat) : MetaM Term := do
  let mut v ← `(.zero)
  for _ in [0:i] do v ← `((.succ $v))
  `((.var $v))

/-- The index of a deep variable -/
meta partial def varIdx (v : Lean.Expr) : MetaM Nat := do
  if (← ctorArgs? ``Var.zero v).isSome then return 0
  let some a ← ctorArgs? ``Var.succ v | throwError "not a variable{indentExpr v}"
  return (← varIdx a[4]!) + 1

/-- `e`, a branch of a dispatch (a term of the context `α :: Γ`, inside the binder of `tgt`), as
syntax for a term of `Γ`: a call whose arguments are variables other than `tgt` (shifted out of
its binder) or literals. The proofs of the call are `rfl`, elaborated again. -/
meta def branchStx (e : Lean.Expr) : TermElabM Term := do
  let some a ← ctorArgs? ``Expr.call e | throwError "the branch is not a call"
  let arg (e : Lean.Expr) : TermElabM Term := do
    if let some v ← ctorArgs? ``Expr.var e then
      let i ← varIdx v[9]!
      if i == 0 then throwError "the branch reads the target"
      return ← varStx (i - 1)
    if let some l ← ctorArgs? ``Expr.uscalarLit e then
      return ← `((.uscalarLit $(← exprToSyntax l[8]!) $(← exprToSyntax l[9]!) (by decide)))
    if let some l ← ctorArgs? ``Expr.iscalarLit e then
      return ← `((.iscalarLit $(← exprToSyntax l[8]!) $(← exprToSyntax l[9]!) (by decide)))
    if let some l ← ctorArgs? ``Expr.boolLit e then
      return ← `((.boolLit $(← exprToSyntax l[8]!)))
    if (← ctorArgs? ``Expr.unitLit e).isSome then return ← `(.unitLit)
    throwError "an argument which is neither a parameter nor a literal"
  -- the arguments, from the last one
  let mut args := #[]
  let mut es := a[15]!
  repeat
    let some c ← ctorArgs? ``Exprs.cons es | break
    args := args.push (← arg c[10]!)
    es := c[11]!
  unless (← ctorArgs? ``Exprs.nil es).isSome do throwError "unexpected arguments"
  let mut out ← `(.nil)
  for x in args.reverse do out ← `((.cons $x $out))
  `((Aeneas.Deep.Expr.call $(← exprToSyntax a[8]!) $(← exprToSyntax a[9]!) $(← exprToSyntax a[10]!)
      $(← exprToSyntax a[11]!) $(← exprToSyntax a[12]!) rfl rfl $out))

/-- The value of `f.deep_target.«t»`: under the binders of `f.deep`, the branch of `t`, a term of
the context of the parameters and of the type environment without the type of the target; an
error when `f.deep` is not a dispatch or the branch is not such a call. With the type
environment of `f.deep` and the one of the new term. -/
meta def targetValue (deep : Name) (t : String) : TermElabM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let ci ← getConstInfo deep
  let some v := ci.value? | throwError "{deep} has no value"
  let v := v.instantiateLevelParams ci.levelParams (ci.levelParams.map mkLevelParam)
  lambdaTelescope v fun xs body => do
    let some d ← dispatch? body | throwError "{deep} is not a dispatch on the target"
    let ty ← whnfR (← inferType body)
    unless ty.isAppOfArity ``Expr 9 do throwError "unexpected type of {deep}"
    let tyArgs := ty.getAppArgs
    let σ' ← dropTargetTy tyArgs[6]! d.tyIdx
    let expected := mkAppN ty.getAppFn (tyArgs.set! 6 σ')
    let stx ← branchStx (← whnfR (d.branch t))
    let e ← withSynthesize (elabTermEnsuringType stx expected)
    let e ← instantiateMVars e
    if e.hasMVar then throwError "the branch of {t} does not elaborate"
    return (← mkLambdaFVars xs e, tyArgs[6]!, σ')

/-- `deep_target% f.deep "t"`: the value of `f.deep_target.«t»` -/
elab "deep_target% " deep:ident t:str : term => do
  let n ← realizeGlobalConstNoOverload deep
  return (← targetValue n t.getString).1

/-- `deep_target_stmt% f.deep "t"`: the statement of `f.deep_target_eq.«t»`, the one of
`f.deep_eq` under `target = t`, with `f.deep_target.«t»` for `f.deep` and the environment of
the parameters in the type environment of the new term -/
elab "deep_target_stmt% " deep:ident t:str : term => do
  let n ← realizeGlobalConstNoOverload deep
  -- the index of the type of the target in the type environment
  let ci ← getConstInfo n
  let some v := ci.value? | throwError "{n} has no value"
  let some i ← lambdaTelescope v fun _ body => do return (← dispatch? body).map (·.tyIdx)
    | throwError "{n} is not a dispatch on the target"
  let eq ← getConstInfo (n.getPrefix ++ `deep_eq)
  let ty := eq.type.instantiateLevelParams eq.levelParams
    (← eq.levelParams.mapM fun _ => mkFreshLevelMVar)
  let new := targetTerm n t.getString
  let stmt ← forallTelescope ty fun ys body => do
    -- `f … = Expr.denote (f.deep …) env`: its type environment, the seventh argument
    let some (_, _, rhs) := body.eq? | throwError "unexpected statement of {eq.name}"
    unless rhs.isAppOfArity ``Expr.denote 11 do throwError "unexpected statement of {eq.name}"
    let σ := rhs.getAppArgs[6]!
    let σ' ← dropTargetTy σ i
    let body := body.replace fun e => match e with
      | .const c us => if c == n then some (.const new us) else none
      | e => if e == σ then some σ' else none
    mkForallFVars ys body
  let hyp ← mkEq (mkConst ``Aeneas.Std.target) (mkStrLit t.getString)
  let stmt := mkForall `htarget .default hyp stmt
  unless ← isTypeCorrect stmt do throwError "the statement of {new} does not check"
  return stmt

syntax (name := deepTargets) "#deep_targets " ident " [" str,* "]" : command

/-- Specialize the dispatchers of a crate at its configurations: for each dispatcher `f` and
each configuration `t`, `f.deep_target.«t»` and `f.deep_target_eq.«t»` (above) -/
elab_rules : command
  | `(#deep_targets $crate:ident [$ts,*]) => do
    let cr := crate.getId
    let configs := ts.getElems.map (·.getString)
    let env ← getEnv
    let names := env.constants.fold (init := #[]) fun acc n _ =>
      if !n.isInternal && n.getString! == "deep" && cr.isPrefixOf n then acc.push n else acc
    let names := names.qsort (fun a b => a.toString < b.toString)
    let mut done : Array Name := #[]
    let mut refused : Array String := #[]
    for n in names do
      -- a dispatcher: its literals are configurations, and one configuration is not a literal
      let r : Option (Except String Unit) ← liftTermElabM do
        unless ← isDeepTerm n do return none
        let ci ← getConstInfo n
        let some v := ci.value? | return none
        lambdaTelescope v fun _ body => do
          let some d ← dispatch? body | return none
          let lits := d.cases.map (·.1)
          if lits.any (!configs.contains ·) || configs.size != lits.size + 1 then
            return some (.error s!"its configurations are {lits} and one more")
          -- each branch moves out of the binder of `tgt`
          for t in configs do
            try let _ ← targetValue n t
            catch e => return some (.error s!"at {t}: {← e.toMessageData.toString}")
          return some (.ok ())
      match r with
      | none => continue
      | some (.error msg) => refused := refused.push s!"{n.getPrefix} ({msg})"
      | some (.ok ()) =>
        let f := mkIdent (`_root_ ++ n.getPrefix)
        let deepId := mkIdent (`_root_ ++ n)
        for t in configs do
          let tLit := Syntax.mkStrLit t
          elabCommand (← `(
            def $(mkIdent (`_root_ ++ targetTerm n t)) :=
              no_implicit_lambda% (deep_target% $deepId $tLit)))
          elabCommand (← `(
            theorem $(mkIdent (`_root_ ++ targetThm n t)) : deep_target_stmt% $deepId $tLit := by
              intro htarget
              intros
              unfold $f:ident
              simp only [Aeneas.Std.get_target_eq, htarget, Aeneas.Std.bind_ok, ↓reduceIte]
              all_goals deep_rfl))
        done := done.push n.getPrefix
    let refusedMsg := if refused.isEmpty then "" else
      s!"\nnot specialized: {", ".intercalate refused.toList}"
    logInfo m!"#deep_targets: {done.size} dispatchers at {configs.size} configurations{refusedMsg}"

end Aeneas.Deep

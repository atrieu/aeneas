module
public import Lean
public import Aeneas.Std.Primitives
public import Aeneas.Deep.Basic
public import Aeneas.Deep.Tactic
public import Aeneas.Deep.Target
public import Aeneas.Deep.Model
public import Aeneas.Deep.Replace
public section

/-! # The functions of a crate which are a borrow primitive

The `IndexMut` implementation of a type wrapping an array (`Scalar52(pub [u64; 5])`) is the
borrow primitive, wrapped:

```lean
def Scalar52.index_mut (self : Scalar52) (i : Usize) : Result (U64 × (U64 → Scalar52)) := do
  let (x, back) ← Array.index_mut_usize self i
  ok (x, fun y => back y)
```

which equals `Array.index_mut_usize self i` by the right identity of the monad
(`bind_back_eta`), not by definition. A caller binds the backward function the call returns,
which the compiler only accepts from a primitive (the borrow idiom: `closureVar` otherwise).
`#deep_inline crate` defines

- for each function `g` of the crate whose deep term starts with the call of a borrow primitive
  on its parameters, in order, and which equals that call: `g.deep_prim`, the call, and
  `g.deep_prim_eq`, its denotation theorem (by the right identity);
- for each deep term `c.deep` of the crate which calls such functions: `c.deep_inline`, the term
  with these calls replaced by the calls of their primitives (the proofs of the calls elaborated
  again), and `c.deep_inline_eq`, its denotation theorem (the shallow definition unfolded, the
  calls of `g` rewritten by `g.deep_prim_eq`, then the kernel).

Nothing is trusted: the terms are checked by their theorems. The drivers (`#deep_c`, `#deep_l`,
`#deep_report`) take `c.deep_inline` in place of `c.deep`: the caller then compiles, its call
being a borrow. -/

namespace Aeneas.Deep

open Lean Meta Elab Command Term

/-- A pair whose second component is a function is its eta-expansion, under `bind`: the
`IndexMut` of a wrapper is the borrow primitive -/
theorem bind_back_eta {α γ δ : Type} (m : Std.Result (α × (γ → δ))) :
    (do let (a, b) ← m; Std.Result.ok (a, fun x => b x)) = m := by
  conv_rhs => rw [← Std.bind_pure m]
  rfl

/-- The deep term of `c` (`c.deep`) with the calls of the borrow functions inlined -/
meta def inlineTerm (deep : Name) : Name := deep.getPrefix ++ `deep_inline

/-- Its denotation theorem -/
meta def inlineThm (deep : Name) : Name := deep.getPrefix ++ `deep_inline_eq

/-- The deep term of a borrow function `g` (`g.deep`): the call of its primitive -/
meta def primTerm (deep : Name) : Name := deep.getPrefix ++ `deep_prim

/-- Its denotation theorem -/
meta def primThm (deep : Name) : Name := deep.getPrefix ++ `deep_prim_eq

/-- The borrow primitives (those whose result holds the backward function) -/
meta def borrowPrims : List Name :=
  [``Prim.arrayIndexMut, ``Prim.sliceIndexMut, ``Prim.vecIndexMut, ``Prim.arrayToSliceMut]

/-- The index of a deep variable (`Var.zero`, `Var.succ`) -/
meta partial def varIndex? (v : Lean.Expr) : MetaM (Option Nat) := do
  if (← ctorArgs? ``Var.zero v).isSome then return some 0
  let some a ← ctorArgs? ``Var.succ v | return none
  return (← varIndex? a[4]!).map (· + 1)

/-- The arguments of a list of deep terms -/
meta partial def exprsArgs (es : Lean.Expr) : MetaM (Option (List Lean.Expr)) := do
  if (← ctorArgs? ``Exprs.nil es).isSome then return some []
  let some c ← ctorArgs? ``Exprs.cons es | return none
  return (← exprsArgs c[11]!).map (c[10]! :: ·)

/-- The deep variable of index `i` (`.var i`) -/
meta def isVar (i : Nat) (e : Lean.Expr) : MetaM Bool := do
  let some v ← ctorArgs? ``Expr.var e | return false
  return (← varIndex? v[9]!) == some i

/-- The return of the pair bound by the pattern `(x, back)` (`x` the variable 0, `back` the
variable 1): `ok (x, back)`, or the eta-expansion of `back` as the translation writes it,
`let f := fun y => (let a := back y; a); ok (x, f)` -/
meta def isPairReturn (k : Lean.Expr) : MetaM Bool := do
  let pair (e : Lean.Expr) (a b : Nat) : MetaM Bool := do
    let some o ← ctorArgs? ``Expr.ok e | return false
    let some t ← ctorArgs? ``Expr.tuple o[9]! | return false
    let some [x, y] ← exprsArgs (← whnfR t[9]!) | return false
    return (← isVar a x) && (← isVar b y)
  if ← pair k 0 1 then return true
  let some l ← ctorArgs? ``Expr.let_ k | return false
  -- the eta-expansion of `back` (the variable 2 under the binder of the lambda)
  let some lam ← ctorArgs? ``Expr.lam l[11]! | return false
  let appBack (e : Lean.Expr) : MetaM Bool := do
    let some ap ← ctorArgs? ``Expr.app e | return false
    return (← isVar 2 ap[10]!) && (← isVar 0 ap[11]!)
  let body := lam[12]!
  let eta ← (do
    if ← appBack body then return true
    let some bl ← ctorArgs? ``Expr.let_ body | return false
    return (← appBack bl[11]!) && (← isVar 0 bl[13]!))
  return eta && (← pair l[13]! 1 0)

/-- The call of a borrow primitive a body is (`bind (call (prim P) … args) (x, back)
(ok (x, back))`, `back` possibly eta-expanded), its arguments the `n` parameters in order:
the call -/
meta def borrowCall? (n : Nat) (body : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some b ← ctorArgs? ``Expr.bind body | return none
  unless ← isPairReturn b[13]! do return none
  let e ← whnfR b[11]!
  let some c ← ctorArgs? ``Expr.call e | return none
  let f ← whnfR c[8]!
  unless f.isAppOfArity ``FunRef.prim 2 do return none
  let p ← whnfR f.appArg!
  unless borrowPrims.any p.isConstOf do return none
  let some args ← exprsArgs (← whnfR c[15]!) | return none
  unless args.length == n do return none
  for (a, i) in args.zipIdx do
    let some v ← ctorArgs? ``Expr.var a | return none
    unless (← varIndex? v[9]!) == some i do return none
  return some e

/-- The constructor of the function a deep term calls (`.call (.crate c) …`), syntactically -/
meta def crateCallee? (e : Lean.Expr) : Option Name :=
  if e.isAppOfArity ``Expr.call 16 then
    let f := e.getAppArgs[8]!
    if f.isAppOfArity ``FunRef.crate 2 then f.appArg!.constName? else none
  else none

/-- The deep term `v` (a value under its binders) with the calls of the borrow functions
(`aliases`: their constructors, and the primitive calls of their terms) replaced by the
calls of their primitives, the proofs of each call elaborated again -/
meta def inlineCalls (aliases : Array (Name × Lean.Expr)) (v : Lean.Expr) : TermElabM Lean.Expr :=
  Meta.transform v (post := fun e => do
    let some g := crateCallee? e | return .continue
    let some (_, prim) := aliases.find? (·.1 == g) | return .continue
    let a := e.getAppArgs
    let p := prim.getAppArgs
    let stx ← `((Aeneas.Deep.Expr.call $(← exprToSyntax p[8]!) $(← exprToSyntax p[9]!)
      $(← exprToSyntax p[10]!) $(← exprToSyntax a[11]!) $(← exprToSyntax a[12]!) rfl rfl
      $(← exprToSyntax a[15]!)))
    let e' ← withSynthesize (elabTermEnsuringType stx (← inferType e))
    let e' ← instantiateMVars e'
    if e'.hasMVar then throwError "the call of the primitive does not elaborate"
    return .done e')

/-- The statement of the denotation theorem of `new`, a variant of the deep term `deep`: the one
of `deep` (`f.deep_eq`) with `new` for `deep` -/
meta def variantStmt (deep new : Name) : MetaM Lean.Expr := do
  let ci ← getConstInfo (deep.getPrefix ++ `deep_eq)
  let ty := ci.type.instantiateLevelParams ci.levelParams (← ci.levelParams.mapM fun _ => mkFreshLevelMVar)
  return ty.replace fun e => match e with
    | .const c us => if c == deep then some (.const new us) else none
    | _ => none

/-- `deep_prim% g.deep`: the value of `g.deep_prim`, the call of the primitive under the binders
of `g.deep` -/
elab "deep_prim% " deep:ident : term => do
  let n ← realizeGlobalConstNoOverload deep
  let ci ← getConstInfo n
  let some v := ci.value? | throwError "{n} has no value"
  let v := v.instantiateLevelParams ci.levelParams (ci.levelParams.map mkLevelParam)
  lambdaTelescope v fun xs body => do
    let ty ← whnfR (← inferType body)
    let some call ← borrowCall? (← listElems ty.getAppArgs[7]!).size body
      | throwError "{n} does not start with the call of a borrow primitive on its parameters"
    mkLambdaFVars xs call

/-- `deep_inline% c.deep`: the value of `c.deep_inline`, with the calls of the borrow functions
`gs` (the constructors and the terms `g.deep_prim`) replaced by their primitives -/
elab "deep_inline% " deep:ident " [" gs:term,* "]" : term => do
  let n ← realizeGlobalConstNoOverload deep
  let ci ← getConstInfo n
  let some v := ci.value? | throwError "{n} has no value"
  let v := v.instantiateLevelParams ci.levelParams (ci.levelParams.map mkLevelParam)
  let mut aliases := #[]
  for g in gs.getElems do
    let `(($c:ident, $t:ident)) := g | throwError "expected (constructor, term)"
    let c ← realizeGlobalConstNoOverload c
    let t ← realizeGlobalConstNoOverload t
    let some tv := (← getConstInfo t).value? | throwError "{t} has no value"
    let call ← lambdaTelescope tv fun _ b => pure b
    aliases := aliases.push (c, call)
  inlineCalls aliases v

/-- `deep_variant_stmt% c.deep c.new`: the statement of the denotation theorem of the variant -/
elab "deep_variant_stmt% " deep:ident new:ident : term => do
  let n ← realizeGlobalConstNoOverload deep
  let new ← realizeGlobalConstNoOverload new
  let stmt ← variantStmt n new
  unless ← isTypeCorrect stmt do throwError "the statement of {new} does not check"
  return stmt

/-- The constructor of the function a deep term is the body of: its entry in the table, whose
implementation is the shallow function -/
meta def ctorOfDeep (F : Name) (deep : Name) : MetaM (Option Name) := do
  let env ← getEnv
  let some (.inductInfo iv) := env.find? F | return none
  -- the constructor named after the shallow function, relative to some enclosing namespace
  let comps := deep.getPrefix.components
  for k in [0:comps.length] do
    let rel := (comps.drop k).foldl (init := Name.anonymous) fun acc x => acc ++ x
    let ctor := F ++ Name.mkSimple (ctorOfLeanName rel.toString)
    if iv.ctors.contains ctor then return some ctor
  return none

/-- The deep term the drivers take for the deep term `deep` (`f.deep`): its replacement when
it is recorded (`#deep_replace`, `Replace.lean`), its term at the configuration `target` for a
dispatcher (`#deep_targets`), its term with the borrow functions inlined for a caller of these
(`#deep_inline`), `deep` otherwise -/
meta def variantOf (env : Environment) (target : Option String) (deep : Name) : Name :=
  if env.contains (replaceOk deep) then replaceTerm deep
  else
    let n := atTarget env target deep
    if n == deep && env.contains (inlineTerm deep) then inlineTerm deep else n

syntax (name := deepInline) "#deep_inline " ident : command

/-- Inline the borrow functions of a crate in their callers (above) -/
elab_rules : command
  | `(#deep_inline $crate:ident) => do
    let cr := crate.getId
    let env ← getEnv
    let names := env.constants.fold (init := #[]) fun acc n _ =>
      if !n.isInternal && n.getString! == "deep" && cr.isPrefixOf n then acc.push n else acc
    let names := names.qsort (fun a b => a.toString < b.toString)
    let names ← liftTermElabM <| names.filterM isDeepTerm
    -- the borrow functions: their constructors
    let mut aliases : Array (Name × Name) := #[]
    let mut refused : Array String := #[]
    for n in names do
      let isCall ← liftTermElabM do
        let ci ← getConstInfo n
        let some v := ci.value? | return false
        lambdaTelescope v fun _ body => do
          let ty ← whnfR (← inferType body)
          return (← borrowCall? (← listElems ty.getAppArgs[7]!).size body).isSome
      unless isCall do continue
      -- the constructor of `g` in the table of the functions
      let F ← liftTermElabM do
        let ci ← getConstInfo n
        forallTelescope ci.type fun _ ty => do
          let ty ← whnfR ty
          return ty.getAppArgs[1]!.constName?
      let some F := F | continue
      let some ctor ← liftTermElabM (ctorOfDeep F n) | continue
      let deepId := mkIdent (`_root_ ++ n)
      let primId := mkIdent (`_root_ ++ primTerm n)
      let g := mkIdent (`_root_ ++ n.getPrefix)
      try
        elabCommand (← `(def $primId := no_implicit_lambda% (deep_prim% $deepId)))
        elabCommand (← `(
          theorem $(mkIdent (`_root_ ++ primThm n)) : deep_variant_stmt% $deepId $primId := by
            intros
            unfold $g:ident
            -- (`deep_rfl` leaves its check to the kernel: it can not be a first alternative)
            first
              | (refine (Aeneas.Deep.bind_back_eta _).trans ?_; deep_rfl)
              | deep_rfl))
        aliases := aliases.push (ctor, primTerm n)
      catch e =>
        refused := refused.push s!"{n.getPrefix} ({← e.toMessageData.toString})"
    -- the callers
    let mut done : Array Name := #[]
    for n in names do
      let calls ← liftTermElabM do
        let some v := (← getConstInfo n).value? | return #[]
        return aliases.filter fun (c, _) => v.getUsedConstants.contains c
      if calls.isEmpty then continue
      let gs ← calls.mapM fun (c, t) => `(($(mkIdent c), $(mkIdent (`_root_ ++ t))))
      let deepId := mkIdent (`_root_ ++ n)
      let newId := mkIdent (`_root_ ++ inlineTerm n)
      let f := mkIdent (`_root_ ++ n.getPrefix)
      let eqs ← calls.mapM fun (_, t) =>
        `(Lean.Parser.Tactic.simpLemma| $(mkIdent (`_root_ ++ t.getPrefix ++ `deep_prim_eq)):ident)
      try
        elabCommand (← `(def $newId := no_implicit_lambda% (deep_inline% $deepId [$gs,*])))
        elabCommand (← `(
          theorem $(mkIdent (`_root_ ++ inlineThm n)) : deep_variant_stmt% $deepId $newId := by
            intros
            unfold $f:ident
            simp only [$eqs,*]
            deep_rfl))
        done := done.push n.getPrefix
      catch e =>
        refused := refused.push s!"{n.getPrefix} ({← e.toMessageData.toString})"
    let refusedMsg := if refused.isEmpty then "" else
      s!"\nnot inlined: {"; ".intercalate refused.toList}"
    logInfo m!"#deep_inline: {aliases.size} borrow functions, inlined in {done.size} terms{refusedMsg}"

end Aeneas.Deep

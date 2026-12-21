module
public import Aeneas.Deep.CompileLRec
@[expose] public section

/-! # The crate theorem, instantiated (phase L.6)

`crate_correct_rec` holds of any program holding the compiled definitions. For a crate given
as a list of definitions (`DefInst`), the program is their compiled functions followed by the
routines the compiler emits (`defsProg`), and the hypotheses of the theorem reduce to checks
on each definition: its IR (`compile`, cheap to evaluate), the standard comparisons of the IR,
the success of its compilation to L (`DefInst.fd?`, a boolean check the kernel evaluates,
`decide +kernel`) and the layout of its value (`DefOK.of_check`); the lookups of the program
are comparisons of names (`defsProg_lookup`); the callees of each definition are those of the
earlier ones, whose models are the call sites' by the denotation theorems (`CalleeOKV.congr`,
`CalleeOKV.toR`, `CalleeOKV.pure`).

The tactics below discharge these hypotheses definition by definition, call site by call site
(the IR computed by the elaborator): enough for a crate of a few definitions stated by hand.
`#deep_l_theorem` goes through `CompileLCheck` instead (one evaluated check for all the
definitions, one theorem per definition), which scales to a crate of a thousand. -/

namespace Aeneas.Deep.CompileLCorrect

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.CompileL Aeneas.Deep.Compile

section
variable {N F G : Type} [TypeNames N] [inst : FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G]
  [DecidableEq N] (W₀ : WEnv N)

/-- The function compiled from a definition with the summaries `summ`, if any -/
def DefInst.fd? (summ : Summs) (d : DefInst (F := F) (G := G) W₀) : Option L.FunDecl :=
  match compile d.e with
  | .ok s => (compileFn summ d.name (subst d.R d.C) (substCArg d.C) s).toOption.map (·.1)
  | .error _ => none

/-- The routines the compiler emits with every program -/
def routines : L.Prog := [("__udiv64", udiv), ("__urem64", urem), ("__alloc", allocFn)]

/-- The program of a list of definitions: their compiled functions, then the routines -/
def defsProg (summ : Summs) (ds : List (DefInst (F := F) (G := G) W₀)) : L.Prog :=
  ds.map (fun d => (d.name, (d.fd? W₀ summ).getD default)) ++ routines

omit [TypeNames N] [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G] [DecidableEq N] in
theorem lookup_map_of_nodup.{u, v} {α : Type u} {β : Type v} (k : α → String) (v : α → β) :
    ∀ (xs : List α), (xs.map k).Nodup → ∀ x ∈ xs, (xs.map fun y => (k y, v y)).lookup (k x) = some (v x)
  | [], _, _, hx => by simp at hx
  | y :: ys, hnd, x, hx => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.lookup_cons]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left hxy
      have hne : k x ≠ k y := fun h => hnd.1 (h ▸ List.mem_map_of_mem hx')
      rw [show (k x == k y) = false from by simp [hne]]
      exact lookup_map_of_nodup k v ys hnd.2 x hx'

omit [TypeNames N] [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G] [DecidableEq N] in
theorem lookup_map_none.{u, v} {α : Type u} {β : Type v} (k : α → String) (v : α → β) (n : String) :
    ∀ (xs : List α), (∀ x ∈ xs, k x ≠ n) → (xs.map fun y => (k y, v y)).lookup n = none
  | [], _ => rfl
  | y :: ys, h => by
    rw [List.map_cons, List.lookup_cons]
    have hne : n ≠ k y := fun e => h y (List.mem_cons_self ..) e.symm
    rw [show (n == k y) = false from by simp [hne]]
    exact lookup_map_none k v n ys fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- The lookup of a definition in the program: its compiled function, the names being distinct -/
theorem defsProg_lookup (summ : Summs) (ds : List (DefInst (F := F) (G := G) W₀))
    (hnd : (ds.map DefInst.name).Nodup) (d : DefInst (F := F) (G := G) W₀) (hd : d ∈ ds)
    (hsome : (d.fd? W₀ summ).isSome = true) : (defsProg W₀ summ ds).lookup d.name = d.fd? W₀ summ := by
  have h := lookup_map_of_nodup (DefInst.name (F := F) (G := G) (W₀ := W₀)) (fun d : DefInst (F := F) (G := G) W₀ => (d.fd? W₀ summ).getD default) ds hnd d hd
  beta_reduce at h
  unfold defsProg
  rw [List.lookup_append, h]
  rcases ho : d.fd? W₀ summ with _ | fd
  · rw [ho] at hsome; cases hsome
  · rfl

/-- The division routines of the program of definitions none of which is named as them -/
theorem defsProg_divIn (summ : Summs) (ds : List (DefInst (F := F) (G := G) W₀))
    (h : ∀ d ∈ ds, d.name ≠ "__udiv64" ∧ d.name ≠ "__urem64") : DivIn (defsProg W₀ summ ds) := by
  have h₁ := lookup_map_none (DefInst.name (F := F) (G := G) (W₀ := W₀)) (fun d : DefInst (F := F) (G := G) W₀ => (d.fd? W₀ summ).getD default) "__udiv64" ds
    fun d hd => (h d hd).1
  have h₂ := lookup_map_none (DefInst.name (F := F) (G := G) (W₀ := W₀)) (fun d : DefInst (F := F) (G := G) W₀ => (d.fd? W₀ summ).getD default) "__urem64" ds
    fun d hd => (h d hd).2
  beta_reduce at h₁ h₂
  unfold defsProg routines
  constructor
  · rw [List.lookup_append, h₁]; rfl
  · rw [List.lookup_append, h₂]; rfl

/-- The allocation routine of the program of definitions none of which is named as it -/
theorem defsProg_allocOK (summ : Summs) (ds : List (DefInst (F := F) (G := G) W₀))
    (h : ∀ d ∈ ds, d.name ≠ "__alloc") : AllocOK (defsProg W₀ summ ds) := by
  have h₁ := lookup_map_none (DefInst.name (F := F) (G := G) (W₀ := W₀)) (fun d : DefInst (F := F) (G := G) W₀ => (d.fd? W₀ summ).getD default) "__alloc" ds h
  beta_reduce at h₁
  unfold AllocOK defsProg routines
  rw [List.lookup_append, h₁]
  rfl

/-- A definition compiled into the program, from its checks: the IR `s` with the standard
comparisons, the compilation to L succeeding, its function at its name, the layout of its
value -/
theorem DefOK.of_check (prog : L.Prog) (summ : Summs) (d : DefInst (F := F) (G := G) W₀)
    (s : Stmt N F G (W₀.instW d.R d.C).env d.Γ d.τ) (hc : compile d.e = .ok s) (hstd : s.std)
    (hsome : (d.fd? W₀ summ).isSome = true) (hlook : prog.lookup d.name = d.fd? W₀ summ)
    (hl : (layoutAt (layoutF (maxDepth - 1)) (subst d.R d.C d.τ.value)).toBool = true) :
    DefOK W₀ prog summ d := by
  unfold DefInst.fd? at hsome hlook
  rw [hc] at hsome hlook
  dsimp only at hsome hlook
  cases hfn : compileFn summ d.name (subst d.R d.C) (substCArg d.C) s with
  | error e => simp [hfn, Except.toOption] at hsome
  | ok r =>
    obtain ⟨fd, insts, out⟩ := r
    cases hla : layoutAt (layoutF (maxDepth - 1)) (subst d.R d.C d.τ.value) with
    | error e => simp [hla, Except.toBool] at hl
    | ok l =>
      exact ⟨s, fd, insts, out, l, hc, hstd, hfn, by rw [hlook, hfn]; rfl, hla⟩

omit [Repr F] [Repr G] [inst : FunNames F N] [GlobalNames G N] in
/-- The specification of a callee in `Result` -/
theorem CalleeOKV.toR {R : List (Ty N)} {C : List CArg} {prog : L.Prog} {inputs : List (Ty N)} {τ : Ty N}
    {name : String} {sm : Summ} {impl : Env N (W₀.instW R C).env inputs → Result (τ.denote (W₀.instW R C).env)}
    (h : CalleeOKV W₀ R C prog name sm (τ := .result τ) impl) : CalleeOKR W₀ R C prog name sm impl := h

end

/-! ## Tactics

`l_callees ih` closes the callees of a definition of a crate (`DefInst.callees`, the index of
the definition a numeral, `ih` the specifications of the earlier ones): it computes the IR,
unfolds its callees, and closes each call site with `l_site`. `l_site ih` tries each earlier
definition `j` as the callee (`CalleeOKV.congr` from `ih j`, through `CalleeOKV.toR` at a call
in `Result`, `CalleeOKV.pure` at a pure call or a global), the models equal by the denotation
theorem of the term of `j`, named after it (`foo.deep_eq` for the term `foo.deep`).

A pure callee consumes no parameter (`CalleeOKV.pure`). This is by `rfl` when the summaries
consume nothing, literally; when some definition consumes a parameter (a crate with arrays
stored into in place), the summaries are a table by name, which does not reduce, and the
tactics take the fact as a second argument `hp : ∀ j (hj : j < defs.length),
defs[j].τ.isResult = false → (summ defs[j].name).consumed = []` (evaluated by the driver). -/

open Lean Meta in
/-- The constructor named by the first `ctorName` in `e`: the function or global a name of
the crate stands for -/
meta def lCtorOf? (e : Lean.Expr) : Option Name :=
  (e.find? fun t => t.isAppOf ``CPrint.ctorName).bind fun t => t.appArg!.getAppFn.constName?

open Lean Meta in
/-- The elements of a list literal, up to unfolding of the head -/
meta partial def lListElems (l : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let l ← whnfD l
  match_expr l with
  | List.cons _ a rest => return #[a] ++ (← lListElems rest)
  | _ => return #[]

open Lean Meta Elab Tactic in
/-- The definitions of the crate (as a list literal) in the specifications `ih : ∀ j (hj : j < i),
CalleeOKV … defs[j].name …` of the earlier ones -/
meta def lDefs (ih : Lean.Expr) : TacticM (Array Lean.Expr) := do
  forallTelescopeReducing (← inferType ih) fun _ body => do
    let some g := body.find? fun t => t.isAppOfArity ``GetElem.getElem 8
      | throwError "l_site: no definition in{indentExpr body}"
    lListElems g.getAppArgs[5]!

open Lean Meta Elab Tactic in
/-- Close a model equality `DefInst.model d xs = m xs` by the denotation theorem `thm` of `d`,
the arguments `xs` taken apart -/
meta def lModelEq (thm : Name) : TacticM Unit := do
  evalTactic (← `(tactic|
    rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩))
  let t := mkIdent thm
  evalTactic (← `(tactic| first
    | exact ($t ..).symm
    | (simp only [Aeneas.Deep.IR.IExpr.denote]; exact ($t ..).symm)))

open Lean Meta Elab Tactic in
/-- Close a call-site obligation of a definition from the specifications `ih` of the earlier
definitions: the callee is the definition of the same name, its model the call site's by its
denotation theorem (`foo.deep_eq` for the term `foo.deep`) -/
elab "l_site " ih:term:max hp:(ppSpace colGt term:max)? : tactic => withMainContext do
  let defs ← lDefs (← elabTerm ih none)
  let some c := lCtorOf? (← instantiateMVars (← (← getMainGoal).getType))
    | throwError "l_site: no callee name in{indentExpr (← (← getMainGoal).getType)}"
  let mut found := none
  for j in [0:defs.size] do
    if lCtorOf? (← instantiateMVars defs[j]!) == some c then found := some j
  let some j := found | throwError "l_site: no definition named after {c}"
  -- the denotation theorem of the term of the definition
  let e := defs[j]!.getAppArgs.back!
  let some te := e.getAppFn.constName? | throwError "l_site: the term of {c} is not a constant"
  -- `f.deep_eq` for `f.deep`, and the theorem of a variant (`f.deep_inline_eq`,
  -- `f.deep_replace_eq`)
  let thm := match te with
    | .str p s => if s.startsWith "deep" then .str p (s ++ "_eq") else te.getPrefix ++ `deep_eq
    | _ => te.getPrefix ++ `deep_eq
  let jl := Syntax.mkNumLit (toString j)
  -- a call in `Result` (`CalleeOKR`) or a pure call or a global (`CalleeOK`)
  let goalTy ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  if goalTy.isAppOf ``CalleeOK then
    -- the callee consumes no parameter: by reduction, or by the fact given
    let hsm ← match hp with
      | some hp => `((by first | rfl | exact $hp $jl (by decide) rfl))
      | none => `(rfl)
    evalTactic (← `(tactic|
      refine CalleeOK.congr _ _ _ _ (fun xs => ?_) (CalleeOKV.pure _ _ _ _ rfl _ _ $hsm _ ($ih $jl (by omega)))))
  else
    evalTactic (← `(tactic|
      refine CalleeOKV.toR _ (CalleeOKV.congr _ _ _ _ (fun xs => ?_) ($ih $jl (by omega)))))
  lModelEq thm

open Lean Meta Elab Tactic in
/-- Close the callees of a definition of a crate (`DefInst.callees` of a definition at a numeral
index) from the specifications `ih` of the earlier definitions -/
elab "l_callees " ih:term:max hp:(ppSpace colGt term:max)? : tactic => withMainContext do
  let s := mkIdent `s
  let hs := mkIdent `hs
  evalTactic (← `(tactic| intro $s:ident $hs:ident))
  let h := mkIdent `hir
  evalTactic (← `(tactic| have $h:ident := Except.ok.inj ((Eq.symm $hs).trans rfl)))
  evalTactic (← `(tactic| subst $h:ident))
  let l₁ := mkIdent ``Aeneas.Deep.IR.Stmt.callees
  let l₂ := mkIdent ``Aeneas.Deep.IR.SBranches.callees
  let l₃ := mkIdent ``Aeneas.Deep.IR.IExpr.callees
  let l₄ := mkIdent ``Aeneas.Deep.IR.ICond.callees
  let l₅ := mkIdent ``Aeneas.Deep.IR.IExprs.callees
  let l₆ := mkIdent ``true_and
  let l₇ := mkIdent ``and_true
  evalTactic (← `(tactic| try simp only [$l₁:ident, $l₂:ident, $l₃:ident, $l₄:ident, $l₅:ident, $l₆:ident, $l₇:ident]))
  evalTactic (← `(tactic| repeat' apply And.intro))
  match hp with
  | some hp => evalTactic (← `(tactic| all_goals first | exact True.intro | l_site $ih $hp))
  | none => evalTactic (← `(tactic| all_goals first | exact True.intro | l_site $ih))

open Lean Meta Elab Tactic in
/-- The list of definitions (a constant) and its length, from a hypothesis `i < defs.length` or
`d ∈ defs` -/
meta def lDefsConst (h : Lean.Expr) : TacticM (Name × Nat) := do
  let ty ← whnfR (← instantiateMVars (← inferType h))
  let l ← match_expr ty with
    | LT.lt _ _ _ len => match_expr len with
      | List.length _ l => pure l
      | _ => throwError "expected the length of the definitions{indentExpr len}"
    | Membership.mem _ _ _ l _ => pure l
    | _ => throwError "expected a bound or a membership{indentExpr ty}"
  let some c := l.getAppFn.constName? | throwError "the definitions are not a constant{indentExpr l}"
  return (c, (← lListElems l).size)

open Lean Meta Elab Tactic in
/-- Close the checks of the definitions of a crate (the goal `∀ d ∈ defs, DefOK W₀ prog summ d`,
`defs` a constant): `hlook` the lookups of the program, `hcomp` the compilations to L -/
elab "l_defs_ok " hlook:term:max hcomp:term:max : tactic => withMainContext do
  let d := mkIdent `d
  let hd := mkIdent `hd
  evalTactic (← `(tactic| intro $d:ident $hd:ident))
  let (c, n) ← withMainContext do lDefsConst (← getLocalDeclFromUserName `hd).toExpr
  let hl := mkIdent `hl
  let hs := mkIdent `hs
  evalTactic (← `(tactic| have $hl:ident := $hlook $d $hd))
  evalTactic (← `(tactic| have $hs:ident := $hcomp $d $hd))
  let defsId := mkIdent c
  let memCons := mkIdent ``List.mem_cons
  let memNil := mkIdent ``List.mem_nil_iff
  let orF := mkIdent ``or_false
  evalTactic (← `(tactic| simp only [$defsId:ident, $memCons:ident, $memNil:ident, $orF:ident] at $hd:ident))
  -- one goal per definition
  let h := mkIdent `hdeq
  for _ in [0:n - 1] do
    evalTactic (← `(tactic| on_goal -1 => rcases $hd:ident with $h:ident | $hd:ident))
  evalTactic (← `(tactic| all_goals first | subst $h:ident | subst $hd:ident))
  evalTactic (← `(tactic| all_goals refine DefOK.of_check _ _ _ _ _ rfl ?_ $hs $hl rfl))
  let ls := [``Aeneas.Deep.IR.Stmt.std, ``Aeneas.Deep.IR.SBranches.std, ``Aeneas.Deep.IR.ICond.std,
    ``Aeneas.Deep.IR.IExpr.std, ``Aeneas.Deep.IR.IExprs.std, ``CmpTy, ``StdLT, ``StdLE, ``StdBEq].map mkIdent
  let (l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉) := (ls[0]!, ls[1]!, ls[2]!, ls[3]!, ls[4]!, ls[5]!, ls[6]!, ls[7]!, ls[8]!)
  evalTactic (← `(tactic| all_goals simp [$l₁:ident, $l₂:ident, $l₃:ident, $l₄:ident, $l₅:ident, $l₆:ident,
    $l₇:ident, $l₈:ident, $l₉:ident]))

open Lean Meta Elab Tactic in
/-- Close the callees of the definitions of a crate (the second hypothesis of
`crate_correct_rec`, `defs` a constant), none recursive: each by `l_callees` -/
elab "l_crate_callees" hp:(ppSpace colGt term:max)? : tactic => withMainContext do
  let i := mkIdent `i
  let hi := mkIdent `hi
  let ih := mkIdent `ih
  evalTactic (← `(tactic| intro $i:ident $hi:ident $ih:ident))
  let (c, n) ← withMainContext do lDefsConst (← getLocalDeclFromUserName `hi).toExpr
  for _ in [0:n] do
    evalTactic (← `(tactic| on_goal -1 => rcases $i:ident with _ | $i:ident))
    match hp with
    | some hp => evalTactic (← `(tactic| on_goal -2 => exact Or.inl (by l_callees $ih $hp)))
    | none => evalTactic (← `(tactic| on_goal -2 => exact Or.inl (by l_callees $ih)))
  -- past the last definition
  let defsId := mkIdent c
  let lc := mkIdent ``List.length_cons
  let ln := mkIdent ``List.length_nil
  evalTactic (← `(tactic| on_goal -1 => (simp only [$defsId:ident, $lc:ident, $ln:ident] at $hi:ident; omega)))

end Aeneas.Deep.CompileLCorrect

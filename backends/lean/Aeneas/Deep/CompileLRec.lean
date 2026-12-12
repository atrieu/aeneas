module
public import Aeneas.Deep.CompileLCrate
import all Init.Internal.Order.Basic
@[expose] public section

/-! # Self-recursive functions (phase L.5, recursion)

The model of a recursive function is a fixpoint (`partial_fixpoint`), so the correctness of
its compiled function cannot rest on the correctness of its callees, one of which is itself
(`crate_correct`). The terms of a crate depend only on the signatures of its functions
(`FunSigs`), so that they read the same under another table of implementations with the same
signatures: the table where the implementation of the recursive function `f₀` is an
approximant `g` (`FunNames.override`). The function theorem holds under any table, so that the
compiled function has a run for each result of the term read under the table with `g` as soon
as it has one for each result of `g` at the recursive calls: the property "each result has a
run" is preserved by one unfolding, so it holds of the fixpoint by fixpoint induction (from
the `fixpoint_induct` of the definition, with the admissible postconditions
`admissible_post`), which is the correctness of the model at the recursive calls; that of the
model of the instance follows by its denotation theorem (`rec_inst_correct`, the hypotheses
gathered in `Inst.recOK`). A crate whose instances are self-recursive or call only earlier
ones is correct (`crate_correct_rec`). Mutually recursive groups are left out. -/

namespace Aeneas.Deep

set_option warn.classDefReducibility false in
/-- The table `inst` with the implementation of `f₀` replaced by `g`: the same signatures, so
that the terms of the crate read the same under it (`FunNames.toFunSigs`), the calls to `f₀`
denoting `g` -/
def FunNames.override {F N : Type} [TypeNames N] [DecidableEq F] (inst : FunNames F N) (f₀ : F)
    (g : (ρ : TyEnv) → Fn (Tys.denote ρ (inst.defs f₀).sig.inputs) (Ty.denote ρ (inst.defs f₀).sig.output)) :
    FunNames F N :=
  ⟨fun f => ⟨(inst.defs f).sig, if h : f = f₀ then by subst h; exact g else (inst.defs f).impl⟩⟩

/-- Under the override, `f₀` is `g` -/
theorem FunNames.impl_override_self {F N : Type} [TypeNames N] [DecidableEq F] (inst : FunNames F N) (f₀ : F)
    (g : (ρ : TyEnv) → Fn (Tys.denote ρ (inst.defs f₀).sig.inputs) (Ty.denote ρ (inst.defs f₀).sig.output)) :
    @FunRef.impl F N _ (inst.override f₀ g) (.crate f₀) = g := by
  funext ρ
  change (dite (f₀ = f₀) _ _ : (ρ : TyEnv) → Fn (Tys.denote ρ (inst.defs f₀).sig.inputs)
    (Ty.denote ρ (inst.defs f₀).sig.output)) ρ = g ρ
  rw [dite_eq_left rfl]

/-- Under the override, another function is the same -/
theorem FunNames.impl_override_ne {F N : Type} [TypeNames N] [DecidableEq F] (inst : FunNames F N) (f₀ : F)
    (g : (ρ : TyEnv) → Fn (Tys.denote ρ (inst.defs f₀).sig.inputs) (Ty.denote ρ (inst.defs f₀).sig.output))
    {f : F} (hne : f ≠ f₀) : @FunRef.impl F N _ (inst.override f₀ g) (.crate f) = @FunRef.impl F N _ inst (.crate f) := by
  funext ρ
  change (dite (f = f₀) _ _ : (ρ : TyEnv) → Fn (Tys.denote ρ (inst.defs f).sig.inputs)
    (Ty.denote ρ (inst.defs f).sig.output)) ρ = (inst.defs f).impl ρ
  rw [dite_eq_right hne]

/-- The postconditions of the results of a function in `Result` are admissible: the motive of
the fixpoint induction (`fixpoint_induct`) of a recursive function, for its partial
correctness (a chain whose supremum returns contains that return, `Result.csup_ok_mem`) -/
theorem admissible_post {α β : Type} (Q : α → β → Prop) :
    Lean.Order.admissible (fun f : α → Std.Result β => ∀ x v, f x = .ok v → Q x v) :=
  Lean.Order.admissible_pi_apply (fun x r => ∀ v, r = Std.Result.ok v → Q x v)
    fun _ _ hc h v hv => h _ (Std.Result.csup_ok_mem hc hv) v rfl

end Aeneas.Deep

namespace Aeneas.Deep.CompileLCorrect

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.CompileL Aeneas.Deep.Compile

section
variable {N F G : Type} [TypeNames N] [inst : FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G]
  [DecidableEq N] [DecidableEq F] (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) (prog : L.Prog)
  (hW : W₀.mono) (hal : AllocOK prog) (hplat : System.Platform.numBits = 64)

/-- The run of the function `name` of the program (with the summary `sm`) on any arguments
representing `xs` at the layouts `ls`, to words representing `v` at the layout `l`: the
specification `CalleeOKR` at its layouts -/
def CalleeRun {inputs : List (Ty N)} {τ : Ty N} (name : String) (sm : Summ) (ls : List Layout) (l : Layout)
    (xs : Env N (W₀.instW R C).env inputs) (v : τ.denote (W₀.instW R C).env) : Prop :=
  ∃ Nb, ∀ (fr : Nat → Prop) (mem : L.Mem) (ws : List L.Word), ArenaOK mem →
    (∀ a, fr a → a < top mem) → RepEnvF (W₀.instW R C) fr mem ls inputs xs ws →
    ArgsOwned mem (.tuple ls) ws (outP (consumedPos ls sm.consumed)) → Nb ≤ free mem →
    ∃ n mem' ws', L.run prog n name ws mem = .ok (ws', mem') ∧
      MemExtW (ownW (.tuple ls) ws (outP (consumedPos ls sm.consumed))) mem mem' ∧ top mem' ≤ top mem + Nb ∧
      RepF (W₀.instW R C) fr mem' l τ v ws' ∧
      OutW (ownW (.tuple ls) ws (outP (consumedPos ls sm.consumed))) (top mem) mem' l ws' sm.owned

omit [Repr F] [Repr G] [DecidableEq F] in
/-- The specification of a callee at its layouts: each result of the model has a run -/
theorem CalleeOKR_iff {inputs : List (Ty N)} {τ : Ty N} (name : String) (sm : Summ)
    (impl : Env N (W₀.instW R C).env inputs → Result (τ.denote (W₀.instW R C).env)) {ls : List Layout} {l : Layout}
    (hls : layoutsAt (layoutF (maxDepth - 1)) (substs R C inputs) = .ok ls)
    (hl : layoutAt (layoutF (maxDepth - 1)) (subst R C τ) = .ok l) :
    CalleeOKR W₀ R C prog name sm impl ↔
      ∀ xs v, Option.ofResult (impl xs) = some v → CalleeRun W₀ R C prog name sm ls l xs v := by
  constructor
  · rintro ⟨ls', l', hls', hl', h⟩
    rw [hls] at hls'; rw [hl] at hl'
    cases hls'; cases hl'
    exact h
  · exact fun h => ⟨ls, l, hls, hl, h⟩

omit [DecidableEq F] in
/-- A compiled function has layouts for its parameters -/
theorem compileFn_layouts (summ : Summs) (name : String) {Γ : List (Ty N)} {τ : Ty N}
    (s : Stmt N F G (W₀.instW R C).env Γ τ) {r : L.FunDecl × List (String × List (Ty N) × List CArg) × Out}
    (h : compileFn summ name (subst R C) (substCArg C) s = .ok r) :
    ∃ ls, layoutsAt (layoutF (maxDepth - 1)) (substs R C Γ) = .ok ls := by
  simp only [compileFn, Bind.bind, Except.bind] at h
  generalize hpc : paramCtx (subst R C) Γ = pc at h
  cases pc with
  | error e => cases h
  | ok p =>
    obtain ⟨ctx, np, ls⟩ := p
    exact ⟨ls, (paramCtx_ok R C Γ ctx np ls hpc).2.1⟩

omit [Repr N] [Repr F] [Repr G] [DecidableEq N] in
/-- Under the table with an approximant of `f₀`, a fallible call to another function is the
same -/
theorem callImplR_override_ne {σ : TyEnv} (f₀ : F) (g : _) {f : F} (hne : f ≠ f₀) (targs : List (Ty N))
    (cargs : List CArg) (inputs : List (Ty N)) (τ : Ty N) (h₁ : _) (h₂ : _) :
    @callImplR N F _ (inst.override f₀ g) σ (.crate f) targs cargs inputs τ h₁ h₂ =
      @callImplR N F _ inst σ (.crate f) targs cargs inputs τ h₁ h₂ := by
  funext xs
  simp only [callImplR]
  rw [FunNames.impl_override_ne inst f₀ g hne]
  rfl

omit [Repr N] [Repr F] [Repr G] [DecidableEq N] in
/-- The same, for a pure call -/
theorem callImpl_override_ne {σ : TyEnv} (f₀ : F) (g : _) {f : F} (hne : f ≠ f₀) (targs : List (Ty N))
    (cargs : List CArg) (inputs : List (Ty N)) (output : Ty N) (h₁ : _) (h₂ : _) :
    @callImpl N F _ (inst.override f₀ g) σ (.crate f) targs cargs inputs output h₁ h₂ =
      @callImpl N F _ inst σ (.crate f) targs cargs inputs output h₁ h₂ := by
  funext xs
  simp only [callImpl]
  rw [FunNames.impl_override_ne inst f₀ g hne]
  rfl

/-- A self-recursive instance: the instance `I` of the function `f₀`, whose recursive calls
are at the arguments `targs`, `cargs` (the model of a recursive call is
`callImplR (.crate f₀) targs cargs I.Γ I.τ h₁ h₂`), such that

- its callees are correct under the table where `f₀` is any approximant `g` whose model at
  the recursive calls is correct (the callees other than `f₀` are those of the table,
  `callImplR_override_ne`);
- the model at the recursive calls satisfies any property of its results preserved by one
  unfolding, the term read under the approximants (fixpoint induction, from the
  `fixpoint_induct` of its definition with `admissible_post`);
- the model of the instance is the model at the recursive calls (its denotation theorem). -/
def Inst.recOK (summ : Summs) (I : Inst (F := F) (G := G) W₀) : Prop :=
  ∃ (f₀ : F) (targs : List (Ty N)) (cargs : List CArg)
    (h₁ : Tys.denote (W₀.instW I.R I.C).env I.Γ =
      Tys.denote (Ty.argEnv (W₀.instW I.R I.C).env targs cargs) (FunRef.sig (N := N) (.crate f₀)).inputs)
    (h₂ : Ty.denote (Ty.argEnv (W₀.instW I.R I.C).env targs cargs) (FunRef.sig (N := N) (.crate f₀)).output =
      Ty.denote (W₀.instW I.R I.C).env (.result I.τ)),
    (∀ g s, compile I.e = .ok s →
      CalleeOKR W₀ I.R I.C prog I.name (summ I.name)
        (@callImplR N F _ (inst.override f₀ g) _ (.crate f₀) targs cargs I.Γ I.τ h₁ h₂) →
      @Stmt.callees N F G _ (inst.override f₀ g) _ _ _ _ _ W₀ I.R I.C prog summ I.Γ (.result I.τ) s) ∧
    (∀ Q : Env N (W₀.instW I.R I.C).env I.Γ → I.τ.denote (W₀.instW I.R I.C).env → Prop,
      (∀ g, (∀ xs v, Option.ofResult
          (@callImplR N F _ (inst.override f₀ g) _ (.crate f₀) targs cargs I.Γ I.τ h₁ h₂ xs) = some v → Q xs v) →
        ∀ xs v, Option.ofResult (@Expr.denote N F G _ (inst.override f₀ g) _ _ _ _ I.e xs) = some v → Q xs v) →
      ∀ xs v, Option.ofResult (callImplR (.crate f₀) targs cargs I.Γ I.τ h₁ h₂ xs) = some v → Q xs v) ∧
    (∀ xs, Inst.model W₀ I xs = callImplR (.crate f₀) targs cargs I.Γ I.τ h₁ h₂ xs)

include hplat hW hal in
/-- The theorem of a self-recursive instance: the property "each result has a run" of the
model at the recursive calls is preserved by one unfolding (the statement theorem under the
table with the approximant), so it holds by fixpoint induction; the model of the instance is
that model -/
theorem rec_inst_correct (hdiv : DivOK prog) (summ : Summs) (I : Inst (F := F) (G := G) W₀)
    (hok : InstOK W₀ prog summ I) (hrec : I.recOK W₀ prog summ) :
    CalleeOKR W₀ I.R I.C prog I.name (summ I.name) (Inst.model W₀ I) := by
  obtain ⟨f₀, targs, cargs, h₁, h₂, hcal, hfix, hden⟩ := hrec
  obtain ⟨s, fd, calls, out, l, hc, hstd, hfn, hlook, hl⟩ := hok
  obtain ⟨ls, hls⟩ := compileFn_layouts W₀ I.R I.C summ I.name s hfn
  rw [show Inst.model W₀ I = _ from funext hden, CalleeOKR_iff W₀ _ _ prog _ _ _ hls hl]
  refine hfix _ fun g hg => ?_
  -- the statement theorem under the table with the approximant `g`
  have hfn' := @fn_correct N F G _ (inst.override f₀ g) _ _ _ _ _ W₀ I.R I.C prog hW hal hplat hdiv summ I.Γ I.τ
    I.e s hc hstd (hcal g s hc ((CalleeOKR_iff W₀ _ _ prog _ _ _ hls hl).mpr hg)) fd calls out I.name hfn hlook l hl
  exact (CalleeOKR_iff W₀ _ _ prog _ _ _ hls hl).mp hfn'

include hplat hW hal in
/-- The crate theorem with self-recursive instances: the instances of a program in an order
where the callees of each precede it, but for its recursive calls, are all correct, provided
each has its callees correct from the correctness of the earlier instances (`crate_correct`)
or is self-recursive with its callees but itself correct from them (`Inst.recOK`) -/
theorem crate_correct_rec (hdiv : DivOK prog) (summ : Summs) (insts : List (Inst (F := F) (G := G) W₀))
    (hok : ∀ I ∈ insts, InstOK W₀ prog summ I)
    (hcal : ∀ (i : Nat) (hi : i < insts.length),
      (∀ (j : Nat) (hj : j < i),
        CalleeOKR W₀ insts[j].R insts[j].C prog insts[j].name (summ insts[j].name) insts[j].model) →
      insts[i].callees W₀ prog summ ∨ insts[i].recOK W₀ prog summ) :
    ∀ (i : Nat) (hi : i < insts.length),
      CalleeOKR W₀ insts[i].R insts[i].C prog insts[i].name (summ insts[i].name) insts[i].model := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    rcases hcal i hi (fun j hj => ih j hj (by omega)) with hcs | hrec
    · obtain ⟨s, fd, calls, out, l, hc, hstd, hfn, hlook, hl⟩ := hok insts[i] (List.getElem_mem hi)
      exact fn_correct W₀ _ _ prog hW hal hplat hdiv summ insts[i].e s hc hstd (hcs s hc) fd calls out
        insts[i].name hfn hlook l hl
    · exact rec_inst_correct W₀ prog hW hal hplat hdiv summ insts[i] (hok _ (List.getElem_mem hi)) hrec

end

end Aeneas.Deep.CompileLCorrect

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
gathered in `Inst.recOK`). A group of mutually recursive instances is correct the same way,
the approximants of all its functions read at once (`FunNames.overrideBy`, `group_correct`,
the hypotheses gathered in `GroupOK`; self-recursion is a group of one). A crate whose
definitions (functions and globals, of any type, `DefInst`) call only earlier ones, or are
self-recursive, or belong to such groups, is correct (`crate_correct_rec`). -/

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

set_option warn.classDefReducibility false in
/-- The table `inst` with the implementations of the functions of a group `grp` replaced by
`g`: the same signatures (a group of mutually recursive functions read under approximants) -/
def FunNames.overrideBy {F N : Type} [TypeNames N] (inst : FunNames F N) (grp : F → Prop) [DecidablePred grp]
    (g : ∀ f, grp f → (ρ : TyEnv) → Fn (Tys.denote ρ (inst.defs f).sig.inputs) (Ty.denote ρ (inst.defs f).sig.output)) :
    FunNames F N :=
  ⟨fun f => ⟨(inst.defs f).sig, if h : grp f then g f h else (inst.defs f).impl⟩⟩

/-- Under the override of a group, a function outside it is the same -/
theorem FunNames.impl_overrideBy_out {F N : Type} [TypeNames N] (inst : FunNames F N) (grp : F → Prop)
    [DecidablePred grp]
    (g : ∀ f, grp f → (ρ : TyEnv) → Fn (Tys.denote ρ (inst.defs f).sig.inputs) (Ty.denote ρ (inst.defs f).sig.output))
    {f : F} (hf : ¬ grp f) :
    @FunRef.impl F N _ (inst.overrideBy grp g) (.crate f) = @FunRef.impl F N _ inst (.crate f) := by
  funext ρ
  change (dite (grp f) _ _ : (ρ : TyEnv) → Fn (Tys.denote ρ (inst.defs f).sig.inputs)
    (Ty.denote ρ (inst.defs f).sig.output)) ρ = (inst.defs f).impl ρ
  rw [dite_eq_right hf]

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

omit [Repr F] [Repr G] [DecidableEq F] [inst : FunNames F N] [GlobalNames G N] in
/-- The specification of a callee holds of any model equal to its model -/
theorem CalleeOKV.congr {inputs : List (Ty N)} {τ : Ty N} {name : String} {sm : Summ}
    {impl impl' : Env N (W₀.instW R C).env inputs → τ.denote (W₀.instW R C).env} (he : ∀ xs, impl xs = impl' xs)
    (h : CalleeOKV W₀ R C prog name sm impl) : CalleeOKV W₀ R C prog name sm impl' := by
  rwa [show impl' = impl from funext fun xs => (he xs).symm]

omit [Repr F] [Repr G] [DecidableEq F] [inst : FunNames F N] [GlobalNames G N] in
/-- The same, for a pure callee -/
theorem CalleeOK.congr {inputs : List (Ty N)} {output : Ty N} {name : String}
    {impl impl' : Env N (W₀.instW R C).env inputs → output.denote (W₀.instW R C).env} (he : ∀ xs, impl xs = impl' xs)
    (h : CalleeOK W₀ R C prog name impl) : CalleeOK W₀ R C prog name impl' := by
  rwa [show impl' = impl from funext fun xs => (he xs).symm]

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

omit [Repr N] [Repr F] [Repr G] [DecidableEq N] [DecidableEq F] in
/-- Under the override of a group, a fallible call to a function outside it is the same -/
theorem callImplR_overrideBy_out {σ : TyEnv} (grp : F → Prop) [DecidablePred grp] (g : _) {f : F} (hf : ¬ grp f)
    (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N)) (τ : Ty N) (h₁ : _) (h₂ : _) :
    @callImplR N F _ (inst.overrideBy grp g) σ (.crate f) targs cargs inputs τ h₁ h₂ =
      @callImplR N F _ inst σ (.crate f) targs cargs inputs τ h₁ h₂ := by
  funext xs
  simp only [callImplR]
  rw [FunNames.impl_overrideBy_out inst grp g hf]
  rfl

omit [Repr N] [Repr F] [Repr G] [DecidableEq N] [DecidableEq F] in
/-- The same, for a pure call -/
theorem callImpl_overrideBy_out {σ : TyEnv} (grp : F → Prop) [DecidablePred grp] (g : _) {f : F} (hf : ¬ grp f)
    (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N)) (output : Ty N) (h₁ : _) (h₂ : _) :
    @callImpl N F _ (inst.overrideBy grp g) σ (.crate f) targs cargs inputs output h₁ h₂ =
      @callImpl N F _ inst σ (.crate f) targs cargs inputs output h₁ h₂ := by
  funext xs
  simp only [callImpl]
  rw [FunNames.impl_overrideBy_out inst grp g hf]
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

/-! ## Groups of mutually recursive instances -/

/-- A member of a group of mutually recursive instances: the instance `I` of the function `f`,
called within the group at the arguments `targs`, `cargs` (the model of such a call is
`RecMember.model`) -/
structure RecMember (W₀ : WEnv N) where
  I : Inst (F := F) (G := G) W₀
  f : F
  targs : List (Ty N)
  cargs : List CArg
  h₁ : Tys.denote (W₀.instW I.R I.C).env I.Γ =
    Tys.denote (Ty.argEnv (W₀.instW I.R I.C).env targs cargs) (FunRef.sig (N := N) (.crate f)).inputs
  h₂ : Ty.denote (Ty.argEnv (W₀.instW I.R I.C).env targs cargs) (FunRef.sig (N := N) (.crate f)).output =
    Ty.denote (W₀.instW I.R I.C).env (.result I.τ)

/-- The functions of a group -/
abbrev groupFuns {W₀ : WEnv N} (ms : List (RecMember (F := F) (G := G) W₀)) (f : F) : Prop := f ∈ ms.map RecMember.f

/-- Approximants of the functions of a group -/
abbrev GroupImpl {W₀ : WEnv N} (ms : List (RecMember (F := F) (G := G) W₀)) : Type 1 :=
  ∀ f, groupFuns ms f → (ρ : TyEnv) → Fn (Tys.denote ρ (inst.defs f).sig.inputs) (Ty.denote ρ (inst.defs f).sig.output)

/-- The model of a call to a member within the group -/
def RecMember.model {W₀ : WEnv N} (m : RecMember (F := F) (G := G) W₀) :
    Env N (W₀.instW m.I.R m.I.C).env m.I.Γ → Result (m.I.τ.denote (W₀.instW m.I.R m.I.C).env) :=
  callImplR (.crate m.f) m.targs m.cargs m.I.Γ m.I.τ m.h₁ m.h₂

/-- The same, under the table with the approximants `g` of the functions of the group `ms` -/
def RecMember.modelBy {W₀ : WEnv N} (ms : List (RecMember (F := F) (G := G) W₀)) (g : GroupImpl ms)
    (m : RecMember (F := F) (G := G) W₀) :
    Env N (W₀.instW m.I.R m.I.C).env m.I.Γ → Result (m.I.τ.denote (W₀.instW m.I.R m.I.C).env) :=
  @callImplR N F _ (inst.overrideBy (groupFuns ms) g) _ (.crate m.f) m.targs m.cargs m.I.Γ m.I.τ m.h₁ m.h₂

/-- A group of mutually recursive instances: the hypotheses of `Inst.recOK` for all its members
at once (self-recursion is a group of one) -/
def GroupOK (summ : Summs) (ms : List (RecMember (F := F) (G := G) W₀)) : Prop :=
  (∀ g : GroupImpl ms,
    (∀ m ∈ ms, CalleeOKR W₀ m.I.R m.I.C prog m.I.name (summ m.I.name) (RecMember.modelBy ms g m)) →
    ∀ m ∈ ms, ∀ s, compile m.I.e = .ok s →
      @Stmt.callees N F G _ (inst.overrideBy (groupFuns ms) g) _ _ _ _ _ W₀ m.I.R m.I.C prog summ m.I.Γ
        (.result m.I.τ) s) ∧
  (∀ Q : (m : RecMember (F := F) (G := G) W₀) → Env N (W₀.instW m.I.R m.I.C).env m.I.Γ →
      m.I.τ.denote (W₀.instW m.I.R m.I.C).env → Prop,
    (∀ g : GroupImpl ms,
      (∀ m ∈ ms, ∀ xs v, Option.ofResult (RecMember.modelBy ms g m xs) = some v → Q m xs v) →
      ∀ m ∈ ms, ∀ xs v,
        Option.ofResult (@Expr.denote N F G _ (inst.overrideBy (groupFuns ms) g) _ _ _ _ m.I.e xs) = some v →
          Q m xs v) →
    ∀ m ∈ ms, ∀ xs v, Option.ofResult (m.model xs) = some v → Q m xs v) ∧
  (∀ m ∈ ms, ∀ xs, Inst.model W₀ m.I xs = m.model xs)

include hplat hW hal in
/-- The theorem of a group of mutually recursive instances: the property "each result has a
run" of the models of all the members at once is preserved by one unfolding (the function
theorem of each member under the table with the approximants), so it holds by fixpoint
induction -/
theorem group_correct (hdiv : DivOK prog) (summ : Summs) (ms : List (RecMember (F := F) (G := G) W₀))
    (hok : ∀ m ∈ ms, InstOK W₀ prog summ m.I) (hgrp : GroupOK W₀ prog summ ms) :
    ∀ m ∈ ms, CalleeOKR W₀ m.I.R m.I.C prog m.I.name (summ m.I.name) (Inst.model W₀ m.I) := by
  obtain ⟨hcal, hfix, hden⟩ := hgrp
  -- each result has a run, at the layouts of the member
  let Q : (m : RecMember (F := F) (G := G) W₀) → Env N (W₀.instW m.I.R m.I.C).env m.I.Γ →
      m.I.τ.denote (W₀.instW m.I.R m.I.C).env → Prop := fun m xs v => ∀ ls l,
    layoutsAt (layoutF (maxDepth - 1)) (substs m.I.R m.I.C m.I.Γ) = .ok ls →
    layoutAt (layoutF (maxDepth - 1)) (subst m.I.R m.I.C m.I.τ) = .ok l →
    CalleeRun W₀ m.I.R m.I.C prog m.I.name (summ m.I.name) ls l xs v
  have hQ : ∀ m ∈ ms, ∀ impl, CalleeOKR W₀ m.I.R m.I.C prog m.I.name (summ m.I.name) impl ↔
      ∀ xs v, Option.ofResult (impl xs) = some v → Q m xs v := by
    intro m hm impl
    obtain ⟨s, fd, calls, out, l, -, -, hfn, -, hl⟩ := hok m hm
    obtain ⟨ls, hls⟩ := compileFn_layouts W₀ m.I.R m.I.C summ m.I.name s hfn
    rw [CalleeOKR_iff W₀ _ _ prog _ _ _ hls hl]
    constructor
    · intro h xs v hv ls' l' hls' hl'
      rw [hls] at hls'; rw [hl] at hl'
      cases hls'; cases hl'
      exact h xs v hv
    · exact fun h xs v hv => h xs v hv ls l hls hl
  intro m hm
  rw [show Inst.model W₀ m.I = _ from funext (hden m hm), hQ m hm]
  refine hfix Q (fun g hg m' hm' => ?_) m hm
  -- the function theorem of `m'` under the table with the approximants `g`
  obtain ⟨s, fd, calls, out, l, hc, hstd, hfn, hlook, hl⟩ := hok m' hm'
  have hfn' := @fn_correct N F G _ (inst.overrideBy (groupFuns ms) g) _ _ _ _ _ W₀ m'.I.R m'.I.C prog hW hal hplat
    hdiv summ m'.I.Γ m'.I.τ m'.I.e s hc hstd
    (hcal g (fun m'' hm'' => (hQ m'' hm'' _).mpr (hg m'' hm'')) m' hm' s hc) fd calls out m'.I.name hfn hlook l hl
  exact (hQ m' hm' _).mp hfn'

/-! ## The crate: definitions of any type (phase L.6) -/

/-- A definition of the crate compiled into the program: a function or a global, its term of
any type (`Inst` for a term in `Result`) -/
structure DefInst (W₀ : WEnv N) where
  name : String
  R : List (Ty N)
  C : List CArg
  Γ : List (Ty N)
  τ : Ty N
  e : Expr N F G (W₀.instW R C).env Γ τ

/-- The model of a definition: the denotation of its term -/
noncomputable def DefInst.model {W₀ : WEnv N} (d : DefInst (F := F) (G := G) W₀) :
    Env N (W₀.instW d.R d.C).env d.Γ → d.τ.denote (W₀.instW d.R d.C).env :=
  fun xs => d.e.denote xs

/-- A definition compiled into the program with the summaries `summ` (`InstOK`) -/
def DefOK (summ : Summs) (d : DefInst (F := F) (G := G) W₀) : Prop :=
  ∃ (s : Stmt N F G (W₀.instW d.R d.C).env d.Γ d.τ) (fd : L.FunDecl)
    (insts : List (String × List (Ty N) × List CArg)) (out : Out) (l : Layout),
    compile d.e = .ok s ∧ s.std ∧ compileFn summ d.name (subst d.R d.C) (substCArg d.C) s = .ok (fd, insts, out) ∧
    prog.lookup d.name = some fd ∧ layoutAt (layoutF (maxDepth - 1)) (subst d.R d.C d.τ.value) = .ok l

/-- The callees of the IR of a definition are correct at their summaries -/
def DefInst.callees (summ : Summs) (d : DefInst (F := F) (G := G) W₀) : Prop :=
  ∀ s, compile d.e = .ok s → s.callees W₀ d.R d.C prog summ

/-- An instance in `Result` as a definition -/
def Inst.toDef {W₀ : WEnv N} (I : Inst (F := F) (G := G) W₀) : DefInst (F := F) (G := G) W₀ :=
  ⟨I.name, I.R, I.C, I.Γ, .result I.τ, I.e⟩

include hplat hW hal in
/-- The crate theorem: the definitions of a program (functions and globals, of any type) in an
order where the callees of each precede it, but for the recursive calls, are all correct
(`CalleeOKV`: `CalleeOKR` for a function in `Result`, and `CalleeOK` for the others, by
`CalleeOKV.pure`), provided each has its callees correct from the correctness of the earlier
definitions, or is self-recursive (`Inst.recOK`) or in a group of mutually recursive
instances (`GroupOK`) with its callees but those correct from them -/
theorem crate_correct_rec (hdiv : DivOK prog) (summ : Summs) (ds : List (DefInst (F := F) (G := G) W₀))
    (hok : ∀ d ∈ ds, DefOK W₀ prog summ d)
    (hcal : ∀ (i : Nat) (hi : i < ds.length),
      (∀ (j : Nat) (hj : j < i),
        CalleeOKV W₀ ds[j].R ds[j].C prog ds[j].name (summ ds[j].name) ds[j].model) →
      ds[i].callees W₀ prog summ ∨ (∃ I : Inst (F := F) (G := G) W₀, I.toDef = ds[i] ∧ I.recOK W₀ prog summ) ∨
        ∃ ms : List (RecMember (F := F) (G := G) W₀), (∃ m ∈ ms, m.I.toDef = ds[i]) ∧
          (∀ m ∈ ms, InstOK W₀ prog summ m.I) ∧ GroupOK W₀ prog summ ms) :
    ∀ (i : Nat) (hi : i < ds.length),
      CalleeOKV W₀ ds[i].R ds[i].C prog ds[i].name (summ ds[i].name) ds[i].model := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    rcases hcal i hi (fun j hj => ih j hj (by omega)) with hcs | ⟨I, hI, hrec⟩ | ⟨ms, ⟨m, hm, hmI⟩, hok', hgrp⟩
    · obtain ⟨s, fd, calls, out, l, hc, hstd, hfn, hlook, hl⟩ := hok ds[i] (List.getElem_mem hi)
      exact fn_correctV W₀ _ _ prog hW hal hplat hdiv summ ds[i].e s hc hstd (hcs s hc) fd calls out
        ds[i].name hfn hlook l hl
    · have hokI : InstOK W₀ prog summ I := by
        have h := hok ds[i] (List.getElem_mem hi)
        rw [← hI] at h
        exact h
      rw [← hI]
      exact rec_inst_correct W₀ prog hW hal hplat hdiv summ I hokI hrec
    · rw [← hmI]
      exact group_correct W₀ prog hW hal hplat hdiv summ ms hok' hgrp m hm

end

end Aeneas.Deep.CompileLCorrect

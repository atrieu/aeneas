module
public import Aeneas.Deep.CompileLExpr
public import Aeneas.Deep.CompileLOps
public import Aeneas.Deep.Unchecked
@[expose] public section

/-! # The statement theorem (phases L.3 and L.4)

The statements compiled from a statement of the IR run, from a state whose locals and
memory represent the environment, to the destination of the statement's value: returned
(`Dest.ret`) or stored in locals (`Dest.locals`), its words representing the value in the
final memory, whenever the unchecked semantics of the IR (`Stmt.execU`) returns a value.
The memory is extended (`MemExt`: the arena grows, nothing below its old top is written) by
at most a bound fixed by the environment and the value, as for the expressions. The callees
are assumed correct at every call site (`Stmt.callees`), as are the division routines
(`DivOK`, proved of the routines the compiler emits by `DivIn.divOK`); the allocation routine
is in the program (`AllocOK`). -/

namespace Aeneas.Deep.CompileLCorrect

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.CompileL
open CPrint (ctorName funName)

section
-- on the signatures only, so that a term reads the same under other implementations
variable {N F G : Type} [TypeNames N] [FunSigs F N] [GlobalSigs G N]

mutual
  /-- The comparisons of a statement use the standard instances -/
  def _root_.Aeneas.Deep.IR.Stmt.std {σ : TyEnv} {Γ : List (Ty N)} {τ : Ty N} : Stmt N F G σ Γ τ → Prop
    | .pure e | .ret e => e.std
    | .fail _ _ | .global .. => True
    | .borrow _ _ _ _ _ _ args _ k => args.std ∧ k.std
    | .letVal e _ k => e.std ∧ k.std
    | .letStmt s _ k | .bindStmt s _ k => s.std ∧ k.std
    | .call _ _ _ _ _ _ _ args => args.std
    | .scalarBinop _ _ a b => a.std ∧ b.std
    | .neg _ a => a.std
    | .assert c => c.std
    | .ite c t e => c.std ∧ t.std ∧ e.std
    | .switch _ (inst := _) _ _ _ _ scrut brs => scrut.std ∧ brs.std
    | .loop _ init body => init.std ∧ body.std
  termination_by structural s => s
  def _root_.Aeneas.Deep.IR.SBranches.std {σ : TyEnv} {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N} :
      SBranches N F G σ Γ shape τ → Prop
    | .nil => True
    | .cons b bs => b.std ∧ bs.std
  termination_by structural brs => brs
end

end

section
variable {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G]
  [DecidableEq N]

variable (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) (prog : L.Prog)

variable (hW : W₀.mono) (hal : AllocOK prog)
variable {lv fr : Nat → Prop} {summ : Summs}

/-! ## The destinations -/

/-- A run of statements to a destination, the memory extended (except on the write set
`D`, phase L.5) by at most `Nb` words: the value returned, or stored in the locals (the
others below the state unchanged), its words satisfying `Q` in the final memory; or
discarded, with a frame -/
def DestResW (D : Nat → Prop) (st : St N) (d : Dest) (ss : List L.Stmt) (s₀ : L.St) (Nb : Nat)
    (Q : L.Mem → List L.Word → Prop) : Prop :=
  match d with
  | .ret => ∃ s₁ ws, RunsTo prog ss s₀ (.ret ws) s₁ ∧ MemExtW D s₀.mem s₁.mem ∧ top s₁.mem ≤ top s₀.mem + Nb ∧
      Q s₁.mem ws
  | .locals ls => ∃ s₁, RunsTo prog ss s₀ .normal s₁ ∧ MemExtW D s₀.mem s₁.mem ∧ top s₁.mem ≤ top s₀.mem + Nb ∧
      (∀ x, x < st.next → x ∉ ls → s₁.loc x = s₀.loc x) ∧ Q s₁.mem (ls.map s₁.loc)
  | .discard => ∃ s₁, RunsTo prog ss s₀ .normal s₁ ∧ FrameW D st.next Nb s₀ s₁

/-- The same, writing nothing below the old `TOP` -/
abbrev DestRes (st : St N) (d : Dest) (ss : List L.Stmt) (s₀ : L.St) (Nb : Nat)
    (Q : L.Mem → List L.Word → Prop) : Prop :=
  DestResW prog (fun _ => False) st d ss s₀ Nb Q

/-- The locals of a destination: distinct, as many as the layout has slots, below the
state and outside the context -/
def DestOK (ctx : Ctx) (st : St N) (l : Layout) : Dest → Prop
  | .locals ls => ls.Nodup ∧ ls.length = l.size ∧ ∀ x ∈ ls, x < st.next ∧ ∀ ls' ∈ ctx, x ∉ ls'
  | _ => True

omit [TypeNames N] [Repr N] in
theorem DestOK.mono {ctx : Ctx} {st st' : St N} {l : Layout} {d : Dest} (h : DestOK ctx st l d)
    (hst : st.next ≤ st'.next) : DestOK ctx st' l d := by
  cases d with
  | locals ls =>
    obtain ⟨hnd, hlen, hls⟩ := h
    exact ⟨hnd, hlen, fun x hx => ⟨Nat.lt_of_lt_of_le (hls x hx).1 hst, (hls x hx).2⟩⟩
  | _ => trivial

omit [TypeNames N] [Repr N] in
/-- A context extended with locals at or above the state -/
theorem DestOK.append {ctx ctx' : Ctx} {st : St N} {l : Layout} {d : Dest} (h : DestOK ctx st l d)
    (hctx' : ∀ ls' ∈ ctx', ∀ x ∈ ls', st.next ≤ x) : DestOK (ctx' ++ ctx) st l d := by
  cases d with
  | locals ls =>
    obtain ⟨hnd, hlen, hls⟩ := h
    refine ⟨hnd, hlen, fun x hx => ⟨(hls x hx).1, fun ls' hls' hxl => ?_⟩⟩
    rcases List.mem_append.mp hls' with h' | h'
    · have := hctx' ls' h' x hxl; have := (hls x hx).1; omega
    · exact (hls x hx).2 ls' h' hxl
  | _ => trivial

theorem RunsTo.single {p : L.Prog} {a : L.Stmt} {s₀ s₁ : L.St} {sig : L.Sig}
    (h : ∃ n, (L.exec p n a).run s₀ = .ok (sig, s₁)) : RunsTo p [a] s₀ sig s₁ := by
  cases sig with
  | normal => exact RunsTo.cons h (RunsTo.nil _ _)
  | brk => exact RunsTo.cons_exit (by simp) h
  | ret _ => exact RunsTo.cons_exit (by simp) h

omit [TypeNames N] [Repr N] in
/-- Statements before a run to a destination, with a frame -/
theorem DestResW.after {D : Nat → Prop} {st : St N} {d : Dest} {ss ts : List L.Stmt} {s₀ s₁ : L.St} {N₁ N₂ : Nat}
    {Q : L.Mem → List L.Word → Prop} (hrun : RunsTo prog ss s₀ .normal s₁) (hfr : FrameW D st.next N₁ s₀ s₁)
    (h : DestResW prog D st d ts s₁ N₂ Q) : DestResW prog D st d (ss ++ ts) s₀ (N₁ + N₂) Q := by
  cases d with
  | ret =>
    obtain ⟨s₂, ws, h₂, hm, ht, hq⟩ := h
    exact ⟨s₂, ws, RunsTo.append hrun h₂, hfr.1.trans hm, by have := hfr.2.1; omega, hq⟩
  | locals ls =>
    obtain ⟨s₂, h₂, hm, ht, hout, hq⟩ := h
    exact ⟨s₂, RunsTo.append hrun h₂, hfr.1.trans hm, by have := hfr.2.1; omega,
      fun x hx hxl => (hout x hx hxl).trans (hfr.2.2 x hx), hq⟩
  | discard =>
    obtain ⟨s₂, h₂, hfr₂⟩ := h
    exact ⟨s₂, RunsTo.append hrun h₂, FrameW.trans hfr hfr₂ (Nat.le_refl _)⟩

omit [TypeNames N] [Repr N] in
theorem DestResW.mono {D : Nat → Prop} {st st' : St N} {d : Dest} {ss : List L.Stmt} {s₀ : L.St} {Nb : Nat}
    {Q : L.Mem → List L.Word → Prop} (hst : st.next ≤ st'.next) (h : DestResW prog D st' d ss s₀ Nb Q) :
    DestResW prog D st d ss s₀ Nb Q := by
  cases d with
  | ret => exact h
  | locals ls =>
    obtain ⟨s₂, h₂, hm, ht, hout, hq⟩ := h
    exact ⟨s₂, h₂, hm, ht, fun x hx hxl => hout x (by omega) hxl, hq⟩
  | discard =>
    obtain ⟨s₂, h₂, hfr₂⟩ := h
    exact ⟨s₂, h₂, hfr₂.mono hst⟩

omit [TypeNames N] [Repr N] in
/-- A larger bound, a weaker relation -/
theorem DestResW.weaken {D : Nat → Prop} {st : St N} {d : Dest} {ss : List L.Stmt} {s₀ : L.St} {Nb Nb' : Nat}
    {Q Q' : L.Mem → List L.Word → Prop} (hN : Nb ≤ Nb') (hQ : ∀ m ws, Q m ws → Q' m ws)
    (h : DestResW prog D st d ss s₀ Nb Q) : DestResW prog D st d ss s₀ Nb' Q' := by
  cases d with
  | ret =>
    obtain ⟨s₂, ws, h₂, hm, ht, hq⟩ := h
    exact ⟨s₂, ws, h₂, hm, by omega, hQ _ _ hq⟩
  | locals ls =>
    obtain ⟨s₂, h₂, hm, ht, hout, hq⟩ := h
    exact ⟨s₂, h₂, hm, by omega, hout, hQ _ _ hq⟩
  | discard =>
    obtain ⟨s₂, h₂, hfr₂⟩ := h
    exact ⟨s₂, h₂, hfr₂.1, by have := hfr₂.2.1; omega, hfr₂.2.2⟩

omit [TypeNames N] [Repr N] in
theorem DestResW.ite_true {D : Nat → Prop} {st : St N} {d : Dest} {cnd : L.Cond} (hc : pureC cnd = true) {t e : List L.Stmt}
    {s₀ : L.St} {Nb : Nat} {Q : L.Mem → List L.Word → Prop} (hcv : cval s₀.loc cnd = true)
    (h : DestResW prog D st d t s₀ Nb Q) : DestResW prog D st d [.ite cnd (seqOf t) (seqOf e)] s₀ Nb Q := by
  cases d with
  | ret =>
    obtain ⟨s₂, ws, h₂, hm⟩ := h; exact ⟨s₂, ws, RunsTo.single (RunsTo.ite_true hc hcv h₂), hm⟩
  | locals ls =>
    obtain ⟨s₂, h₂, hm⟩ := h
    exact ⟨s₂, RunsTo.single (RunsTo.ite_true hc hcv h₂), hm⟩
  | discard => obtain ⟨s₂, h₂, hfr₂⟩ := h; exact ⟨s₂, RunsTo.single (RunsTo.ite_true hc hcv h₂), hfr₂⟩

omit [TypeNames N] [Repr N] in
theorem DestResW.ite_false {D : Nat → Prop} {st : St N} {d : Dest} {cnd : L.Cond} (hc : pureC cnd = true) {t e : List L.Stmt}
    {s₀ : L.St} {Nb : Nat} {Q : L.Mem → List L.Word → Prop} (hcv : cval s₀.loc cnd = false)
    (h : DestResW prog D st d e s₀ Nb Q) : DestResW prog D st d [.ite cnd (seqOf t) (seqOf e)] s₀ Nb Q := by
  cases d with
  | ret =>
    obtain ⟨s₂, ws, h₂, hm⟩ := h; exact ⟨s₂, ws, RunsTo.single (RunsTo.ite_false hc hcv h₂), hm⟩
  | locals ls =>
    obtain ⟨s₂, h₂, hm⟩ := h
    exact ⟨s₂, RunsTo.single (RunsTo.ite_false hc hcv h₂), hm⟩
  | discard => obtain ⟨s₂, h₂, hfr₂⟩ := h; exact ⟨s₂, RunsTo.single (RunsTo.ite_false hc hcv h₂), hfr₂⟩

omit [TypeNames N] [Repr N] in
/-- `yield`: pure values which read the context or locals at or above the state go to the
destination, the memory unchanged -/
theorem yield_ok {D : Nat → Prop} {ctx : Ctx} {st : St N} {l : Layout} {d : Dest} (hd : DestOK ctx st l d) (vals : List L.Expr)
    (hi : Nat) (hp : vals.all pureE = true) (hr : ∀ e ∈ vals, readsIn ctx st.next hi e)
    (hlen : ∀ ls, d = .locals ls → vals.length = l.size) (s₀ : L.St) (hok : ArenaOK s₀.mem)
    (Q : L.Mem → List L.Word → Prop)
    (hq : Q s₀.mem (vals.map (pval s₀.loc))) :
    DestResW prog D st d (yield d vals) s₀ 0 Q := by
  cases d with
  | ret => exact ⟨s₀, _, RunsTo.single ⟨1, exec_ret prog 0 vals hp s₀⟩, MemExtW.refl hok, by omega, hq⟩
  | discard => exact ⟨s₀, RunsTo.nil _ _, FrameW.refl _ _ hok⟩
  | locals ls =>
    obtain ⟨hnd, hlsl, hls⟩ := hd
    obtain ⟨s₁, hrun, hm, hout, hmap⟩ := RunsTo.sets prog ls vals (by rw [hlsl, hlen ls rfl]) hnd hp s₀
      (fun loc hloc e he => pval_frame ctx st.next hi s₀.loc loc
        (fun ls' hls' x hx => hloc x (fun hxl => (hls x hxl).2 ls' hls' hx))
        (fun x hx1 _ => hloc x (fun hxl => by have := (hls x hxl).1; omega)) e (hr e he))
    refine ⟨s₁, hrun, by rw [hm]; exact MemExtW.refl hok, by rw [hm]; omega, fun x _ hxl => hout x hxl, ?_⟩
    rw [hmap, hm]; exact hq

/-! ## The callees of a statement -/

/-- The model of a fallible call: the implementation of the instance, on the arguments -/
def callImplR {σ : TyEnv} (f : FunRef F) (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N))
    (τ : Ty N)
    (h₁ : Tys.denote σ inputs = Tys.denote (Ty.argEnv σ targs cargs) (FunRef.sig (N := N) f).inputs)
    (h₂ : Ty.denote (Ty.argEnv σ targs cargs) (FunRef.sig (N := N) f).output = Ty.denote σ (.result τ))
    (xs : Env N σ inputs) : Result (τ.denote σ) :=
  (h₂ ▸ Fn.apply (FunRef.impl (N := N) f (Ty.argEnv σ targs cargs)) (h₁ ▸ xs.toHList) : Ty.denote σ (.result τ))

/-- The model of a global in `Result` -/
def globalImplR {σ : TyEnv} (g : G) (targs : List (Ty N)) (cargs : List CArg) (τ : Ty N)
    (h : Ty.denote (Ty.argEnv σ targs cargs) (GlobalSigs.ty (N := N) g) = Ty.denote σ (.result τ)) :
    Result (τ.denote σ) :=
  (h ▸ GlobalNames.impl (N := N) g (Ty.argEnv σ targs cargs) : Ty.denote σ (.result τ))

omit [Repr N] [Repr F] [Repr G] in
theorem Stmt.execU_call {σ : TyEnv} {Γ : List (Ty N)} (f : FunRef F) (targs : List (Ty N)) (cargs : List CArg)
    (inputs : List (Ty N)) (τ : Ty N) (h₁ : _) (h₂ : _) (args : IExprs N F G σ Γ inputs) (env : Env N σ Γ) :
    (Stmt.call f targs cargs inputs τ h₁ h₂ args).execU env =
      Option.ofResult (callImplR f targs cargs inputs τ h₁ h₂ (args.denote env)) := by
  simp only [Stmt.execU, callImplR]

omit [Repr N] [Repr F] [Repr G] in
theorem Stmt.execU_global {σ : TyEnv} {Γ : List (Ty N)} (g : G) (targs : List (Ty N)) (cargs : List CArg)
    (τ : Ty N) (h : _) (env : Env N σ Γ) :
    (Stmt.global (F := F) (Γ := Γ) g targs cargs τ h).execU env = Option.ofResult (globalImplR g targs cargs τ h) := by
  simp only [Stmt.execU, globalImplR]

/-- The division routines of the program: on a non-zero divisor, the quotient and the
remainder of the words (of the routines `udiv`, `urem`: `DivIn.divOK`) -/
def DivOK : Prop :=
  (∀ (a b : L.Word) (mem : L.Mem), b ≠ 0 → ∃ n, L.run prog n "__udiv64" [a, b] mem = .ok ([a / b], mem)) ∧
  (∀ (a b : L.Word) (mem : L.Mem), b ≠ 0 → ∃ n, L.run prog n "__urem64" [a, b] mem = .ok ([a % b], mem))

variable (summ) in
mutual
  /-- The callees of the calls and the globals of a statement are correct, at their
  summaries -/
  def _root_.Aeneas.Deep.IR.Stmt.callees {Γ : List (Ty N)} {τ : Ty N} :
      Stmt N F G (W₀.instW R C).env Γ τ → Prop
    | .pure e | .ret e => e.callees W₀ R C prog
    | .fail _ _ => True
    | .borrow _ _ _ _ _ _ args _ k => args.callees W₀ R C prog ∧ k.callees
    | .letVal e _ k => e.callees W₀ R C prog ∧ k.callees
    | .letStmt s _ k | .bindStmt s _ k => s.callees ∧ k.callees
    | .call (.crate fn) targs cargs inputs τ h₁ h₂ args =>
      CalleeOKR W₀ R C prog (instName R C (ctorName fn) targs cargs) (summ (instName R C (ctorName fn) targs cargs))
        (callImplR (.crate fn) targs cargs inputs τ h₁ h₂) ∧ args.callees W₀ R C prog
    | .call (.prim _) _ _ _ _ _ _ args => args.callees W₀ R C prog
    | .global g targs cargs τ h =>
      CalleeOKR W₀ R C prog (instName R C (ctorName g) targs cargs) (summ (instName R C (ctorName g) targs cargs))
        (fun (_ : Env N (W₀.instW R C).env []) => globalImplR g targs cargs τ h)
    | .scalarBinop _ _ a b => a.callees W₀ R C prog ∧ b.callees W₀ R C prog
    | .neg _ a => a.callees W₀ R C prog
    | .assert c => c.callees W₀ R C prog
    | .ite c t e => c.callees W₀ R C prog ∧ t.callees ∧ e.callees
    | .switch _ (inst := _) _ _ _ _ scrut brs => scrut.callees W₀ R C prog ∧ brs.callees
    | .loop _ init body => init.callees W₀ R C prog ∧ body.callees
  termination_by structural s => s
  def _root_.Aeneas.Deep.IR.SBranches.callees {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N} :
      SBranches N F G (W₀.instW R C).env Γ shape τ → Prop
    | .nil => True
    | .cons b bs => b.callees ∧ bs.callees
  termination_by structural brs => brs
end

/-- A representation with its footprint, at a descriptor equal at the instance -/
theorem RepF_transport {α α' : Ty N} (hα : α.plain) (hα' : α'.plain) (h : subst R C α = subst R C α')
    (x : α.denote (W₀.instW R C).env) (x' : α'.denote (W₀.instW R C).env) (hx : HEq x x') (fr : Nat → Prop)
    (m : L.Mem) (l : Layout) (ws : List L.Word) :
    RepF (W₀.instW R C) fr m l α x ws ↔ RepF (W₀.instW R C) fr m l α' x' ws := by
  have ht := fun m => Rep_transport W₀ R C hα hα' h x x' hx m l ws
  constructor
  · rintro ⟨hr, hf⟩
    obtain ⟨⟨hb, he⟩, hav⟩ := hf hα
    exact ⟨(ht m).mp hr, fun _ => ⟨⟨hb, fun D m' hm hD => ⟨(ht m').mp (he D m' hm hD).1, (he D m' hm hD).2⟩⟩, hav⟩⟩
  · rintro ⟨hr, hf⟩
    obtain ⟨⟨hb, he⟩, hav⟩ := hf hα'
    exact ⟨(ht m).mpr hr, fun _ => ⟨⟨hb, fun D m' hm hD => ⟨(ht m').mpr (he D m' hm hD).1, (he D m' hm hD).2⟩⟩, hav⟩⟩

/-! ## The contexts of the bound variables -/

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem CtxRel_cons {W : WEnv N} {resolve : Ty N → Ty N} {ctx : Ctx} {lv fr : Nat → Prop} {Γ : List (Ty N)}
    {τ : Ty N} {env : Env N W.env Γ} {s : L.St} (ls : List Nat) (x : τ.denote W.env)
    (hx : ∀ l, layout resolve τ = .ok l → RepF W fr s.mem l τ x (ls.map s.loc)) (h : CtxRel W resolve ctx lv fr env s) :
    CtxRel W resolve (ls :: ctx) (liveExt 1 lv) fr (x ::ₑ env) s := by
  refine ⟨h.ok, fun τ' v l hv hl => ?_, h.below, fun τ' v l hv hl hpl ls' hls' => ?_⟩
  · cases v with
    | zero => exact ⟨ls, rfl, (hx l hl).1⟩
    | succ v => exact h.2 τ' v l (by simpa [liveExt, Var.toNat] using hv) hl
  · cases v with
    | zero =>
      simp only [Var.toNat, List.getElem?_cons_zero, Option.some.injEq] at hls'
      subst hls'; exact (hx l hl).2 hpl
    | succ v => exact h.fp τ' v l (by simpa [liveExt, Var.toNat] using hv) hl hpl ls' (by simpa [Var.toNat] using hls')

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem CtxRel_cons_inv {W : WEnv N} {resolve : Ty N → Ty N} {ctx : Ctx} {lv fr : Nat → Prop} {Γ : List (Ty N)}
    {τ : Ty N} {env : Env N W.env Γ} {s : L.St} {ls : List Nat} {x : τ.denote W.env}
    (h : CtxRel W resolve (ls :: ctx) (liveExt 1 lv) fr (x ::ₑ env) s) :
    (∀ l, layout resolve τ = .ok l → RepF W fr s.mem l τ x (ls.map s.loc)) ∧ CtxRel W resolve ctx lv fr env s := by
  refine ⟨fun l hl => ?_, h.ok, fun τ' v l hv hl => ?_, h.below, fun τ' v l hv hl hpl ls' hls' => ?_⟩
  · obtain ⟨ls', hls', hw⟩ := h.repF .zero (by simp [liveExt, Var.toNat]) hl
    simp only [Var.toNat, List.getElem?_cons_zero, Option.some.injEq] at hls'
    subst hls'; exact hw
  · obtain ⟨ls', hls', hw⟩ := h.2 _ (.succ v) l (by simpa [liveExt, Var.toNat] using hv) hl
    exact ⟨ls', by simpa [Var.toNat] using hls', hw⟩
  · exact h.fp _ (.succ v) l (by simpa [liveExt, Var.toNat] using hv) hl hpl ls' (by simpa [Var.toNat] using hls')

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem CtxRel_nil {W : WEnv N} {resolve : Ty N → Ty N} {lv fr : Nat → Prop} {s : L.St} (hok : ArenaOK s.mem)
    (hfr : ∀ a, fr a → a < top s.mem) : CtxRel W resolve [] lv fr (.nil : Env N W.env []) s :=
  ⟨hok, (fun _ v => nomatch v), hfr, (fun _ v => nomatch v)⟩

theorem liveExt_succ (k : Nat) (lv : Nat → Prop) (i : Nat) (h : liveExt (k + 1) lv i) :
    liveExt 1 (liveExt k lv) i := by
  intro h1 h2
  have := h (by omega)
  rwa [show i - 1 - k = i - (k + 1) by omega]

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The variables bound before (all live), then the context -/
theorem CtxRel_append {W : WEnv N} {resolve : Ty N → Ty N} {lv fr : Nat → Prop} {s : L.St} :
    ∀ {Δ₁ Δ₂ : List (Ty N)} (vs₁ vs₂ : Ctx) (env₁ : Env N W.env Δ₁) (env₂ : Env N W.env Δ₂),
      vs₁.length = Δ₁.length → CtxRel W resolve vs₁ (fun _ => True) fr env₁ s → CtxRel W resolve vs₂ lv fr env₂ s →
      CtxRel W resolve (vs₁ ++ vs₂) (liveExt Δ₁.length lv) fr (env₁.append env₂) s
  | _, _, [], vs₂, .nil, env₂, _, _, h₂ => h₂.mono fun i hi => by simpa [liveExt] using hi
  | _, _, _ :: _, _, .nil, _, h, _, _ => by simp at h
  | _, _, [], _, .cons _ _, _, h, _, _ => by simp at h
  | _, _, ls :: vs₁, vs₂, .cons x env₁, env₂, hlen, h₁, h₂ => by
    obtain ⟨hx, h₁'⟩ := CtxRel_cons_inv (h₁.mono fun _ _ => trivial)
    simp only [List.cons_append, Env.append]
    exact (CtxRel_cons ls x hx (CtxRel_append vs₁ vs₂ env₁ env₂ (by simpa using hlen) h₁' h₂)).mono
      (liveExt_succ _ lv)

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The context relation, with the memory extended and the locals of the context unchanged -/
theorem CtxRel_ext {W : WEnv N} (hW : W.mono) {resolve : Ty N → Ty N} {ctx : Ctx} {lv fr : Nat → Prop}
    {Γ : List (Ty N)} {env : Env N W.env Γ} {s s' : L.St} (h : CtxRel W resolve ctx lv fr env s)
    (hm : MemExt s.mem s'.mem) (hfr : ∀ ls ∈ ctx, ∀ x ∈ ls, s'.loc x = s.loc x) :
    CtxRel W resolve ctx lv fr env s' := by
  refine ⟨hm.ok, fun τ v l hv hl => ?_, fun a ha => Nat.lt_of_lt_of_le (h.below a ha) hm.le_top,
    fun τ v l hv hl hpl ls hls => ?_⟩
  · obtain ⟨ls, hls, hw⟩ := h.2 τ v l hv hl
    refine ⟨ls, hls, ?_⟩
    rw [List.map_congr_left (fun x hx => hfr ls (List.mem_of_getElem? hls) x hx)]
    exact Rep_mono hW hm hw
  · rw [List.map_congr_left (fun x hx => hfr ls (List.mem_of_getElem? hls) x hx)]
    obtain ⟨hfp, hav⟩ := h.fp τ v l hv hl hpl ls hls
    have hs := (hfp.2 _ _ hm fun _ h => h.elim).2
    exact ⟨hfp.stable hm fun _ h => h.elim, fun a ha hf => hav a ha ((hs a).mp hf)⟩

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem CtxRel_resolve {W : WEnv N} {resolve resolve' : Ty N → Ty N} (h : resolve' = resolve) {ctx : Ctx}
    {lv fr : Nat → Prop} {Γ : List (Ty N)} {env : Env N W.env Γ} {s : L.St} (hc : CtxRel W resolve ctx lv fr env s) :
    CtxRel W resolve' ctx lv fr env s := h ▸ hc

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The patterns bind as many lists of locals as variables -/
theorem bindPat_length (resolve : Ty N → Ty N) :
    (∀ {α : Ty N} {Δ : List (Ty N)} (p : Pat N α Δ) (ls : List Nat) (vs : List (List Nat)),
      bindPat resolve p ls = .ok vs → vs.length = Δ.length) ∧
    (∀ {tys Δ : List (Ty N)} (ps : Pats N tys Δ) (ls : List Nat) (vs : List (List Nat)),
      bindPats resolve tys ps ls = .ok vs → vs.length = Δ.length) := by
  have hvar : ∀ {τ : Ty N} (ls : List Nat) (vs : List (List Nat)),
      bindPat resolve (Pat.var (τ := τ)) ls = .ok vs → vs.length = [τ].length := by
    intro τ ls vs h; simp only [bindPat, Pure.pure, Except.pure] at h; cases h; rfl
  have hignore : ∀ {τ : Ty N} (ls : List Nat) (vs : List (List Nat)),
      bindPat resolve (Pat.ignore (τ := τ)) ls = .ok vs → vs.length = ([] : List (Ty N)).length := by
    intro τ ls vs h; simp only [bindPat, Pure.pure, Except.pure] at h; cases h; rfl
  have hnil : ∀ (ls : List Nat) (vs : List (List Nat)),
      bindPats resolve [] Pats.nil ls = .ok vs → vs.length = ([] : List (Ty N)).length := by
    intro ls vs h; simp only [bindPats, Pure.pure, Except.pure] at h; cases h; rfl
  have hcons : ∀ {τ : Ty N} {tys Δ₁ Δ₂ : List (Ty N)} (p : Pat N τ Δ₁) (ps : Pats N tys Δ₂),
      (∀ (ls : List Nat) (vs : List (List Nat)), bindPat resolve p ls = .ok vs → vs.length = Δ₁.length) →
      (∀ (ls : List Nat) (vs : List (List Nat)), bindPats resolve tys ps ls = .ok vs → vs.length = Δ₂.length) →
      ∀ (ls : List Nat) (vs : List (List Nat)), bindPats resolve (τ :: tys) (Pats.cons p ps) ls = .ok vs →
        vs.length = (Δ₁ ++ Δ₂).length := by
    intro τ tys Δ₁ Δ₂ p ps ihp ihps ls vs h
    simp only [bindPats, Bind.bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · simp only [Pure.pure, Except.pure] at h
          cases h
          rename_i a ha _ b hb
          simp only [List.length_append, ihp _ _ ha, ihps _ _ hb]
  refine ⟨fun {α Δ} p => ?_, fun {tys Δ} ps => ?_⟩
  · exact @Pat.rec N (fun α Δ p => ∀ (ls : List Nat) (vs : List (List Nat)), bindPat resolve p ls = .ok vs → vs.length = Δ.length)
      (fun tys Δ ps => ∀ (ls : List Nat) (vs : List (List Nat)), bindPats resolve tys ps ls = .ok vs → vs.length = Δ.length)
      (fun {τ} => hvar) (fun {τ} => hignore) (fun ps ih => ih) hnil (fun p ps ihp ihps => hcons p ps ihp ihps) α Δ p
  · exact @Pats.rec N (fun α Δ p => ∀ (ls : List Nat) (vs : List (List Nat)), bindPat resolve p ls = .ok vs → vs.length = Δ.length)
      (fun tys Δ ps => ∀ (ls : List Nat) (vs : List (List Nat)), bindPats resolve tys ps ls = .ok vs → vs.length = Δ.length)
      (fun {τ} => hvar) (fun {τ} => hignore) (fun ps ih => ih) hnil (fun p ps ihp ihps => hcons p ps ihp ihps) tys Δ ps

/-! ## The `while` statement -/

theorem exec_while_cont (p : L.Prog) (n : Nat) (c : L.Cond) (hc : pureC c = true) (s : L.Stmt) {st st' st'' : L.St}
    {r : L.Sig} (hcv : cval st.loc c = true) (hb : (L.exec p (n + 1) s).run st = .ok (.normal, st'))
    (hk : (L.exec p n (.while c s)).run st' = .ok (r, st'')) :
    (L.exec p (n + 1) (.while c s)).run st = .ok (r, st'') := by
  show (L.step p (L.exec p n) (.while c s)).run st = _
  simp only [L.step]
  refine L.run_bind_of (evalC_pure c hc st) ?_
  rw [hcv]
  simp only [↓reduceIte]
  exact L.run_bind_of hb hk

theorem exec_while_brk (p : L.Prog) (n : Nat) (c : L.Cond) (hc : pureC c = true) (s : L.Stmt) {st st' : L.St}
    (hcv : cval st.loc c = true) (hb : (L.exec p (n + 1) s).run st = .ok (.brk, st')) :
    (L.exec p (n + 1) (.while c s)).run st = .ok (.normal, st') := by
  show (L.step p (L.exec p n) (.while c s)).run st = _
  simp only [L.step]
  refine L.run_bind_of (evalC_pure c hc st) ?_
  rw [hcv]
  simp only [↓reduceIte]
  exact L.run_bind_of hb rfl

theorem exec_while_ret (p : L.Prog) (n : Nat) (c : L.Cond) (hc : pureC c = true) (s : L.Stmt) {st st' : L.St}
    {v : List L.Word} (hcv : cval st.loc c = true) (hb : (L.exec p (n + 1) s).run st = .ok (.ret v, st')) :
    (L.exec p (n + 1) (.while c s)).run st = .ok (.ret v, st') := by
  show (L.step p (L.exec p n) (.while c s)).run st = _
  simp only [L.step]
  refine L.run_bind_of (evalC_pure c hc st) ?_
  rw [hcv]
  simp only [↓reduceIte]
  exact L.run_bind_of hb rfl

/-- An iteration of a `while` whose body continues: the body, then the loop again -/
theorem RunsTo.while_cont {p : L.Prog} {c : L.Cond} (hc : pureC c = true) {body : List L.Stmt} {s₀ s₁ s₂ : L.St}
    {sig : L.Sig} (hcv : cval s₀.loc c = true) (hb : RunsTo p body s₀ .normal s₁)
    (hk : ∃ m, (L.exec p m (.while c (seqOf body))).run s₁ = .ok (sig, s₂)) :
    ∃ m, (L.exec p m (.while c (seqOf body))).run s₀ = .ok (sig, s₂) := by
  obtain ⟨nb, hnb⟩ := hb
  obtain ⟨m, hm⟩ := hk
  refine ⟨max nb m + 1, exec_while_cont p (max nb m) c hc _ (st' := s₁) hcv ?_ ?_⟩
  · exact L.exec_le p (by omega : nb ≤ max nb m + 1) _ _ _ hnb
  · exact L.exec_le p (by omega : m ≤ max nb m) _ _ _ hm

theorem RunsTo.while_brk {p : L.Prog} {c : L.Cond} (hc : pureC c = true) {body : List L.Stmt} {s₀ s₁ : L.St}
    (hcv : cval s₀.loc c = true) (hb : RunsTo p body s₀ .brk s₁) :
    ∃ m, (L.exec p m (.while c (seqOf body))).run s₀ = .ok (.normal, s₁) := by
  obtain ⟨nb, hnb⟩ := hb
  exact ⟨nb + 1, exec_while_brk p nb c hc _ hcv (L.exec_le p (Nat.le_succ nb) _ _ _ hnb)⟩

theorem RunsTo.while_ret {p : L.Prog} {c : L.Cond} (hc : pureC c = true) {body : List L.Stmt} {s₀ s₁ : L.St}
    {v : List L.Word} (hcv : cval s₀.loc c = true) (hb : RunsTo p body s₀ (.ret v) s₁) :
    ∃ m, (L.exec p m (.while c (seqOf body))).run s₀ = .ok (.ret v, s₁) := by
  obtain ⟨nb, hnb⟩ := hb
  exact ⟨nb + 1, exec_while_ret p nb c hc _ hcv (L.exec_le p (Nat.le_succ nb) _ _ _ hnb)⟩

/-! ## The bound patterns -/

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- `slots`: the size of the layout -/
theorem slots_ok (resolve : Ty N → Ty N) (τ : Ty N) (n : Nat) (h : slots resolve τ = .ok n) :
    ∃ l, layout resolve τ = .ok l ∧ n = l.size := by
  simp only [slots, Bind.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i l hl
    simp only [Pure.pure, Except.pure] at h
    cases h
    exact ⟨l, hl, rfl⟩

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The variables of a pattern bound over the locals holding the words of a value (of a
plain type) hold the words of the variables, with their footprints -/
theorem bindPat_ctx {st : St N} (hres : st.resolve = subst R C) :
    (∀ {α : Ty N} {Δ : List (Ty N)} (p : Pat N α Δ), ∀ (ls : List Nat) (vs : List (List Nat)), bindPat st.resolve p ls = .ok vs → α.plain → ∀ (l : Layout),
        layout st.resolve α = .ok l → ∀ (x : α.denote (W₀.instW R C).env) (s : L.St), ArenaOK s.mem →
        (∀ a, fr a → a < top s.mem) → RepF (W₀.instW R C) fr s.mem l α x (ls.map s.loc) →
        CtxRel (W₀.instW R C) st.resolve vs (fun _ => True) fr (p.bindEnv x) s) ∧
    (∀ {tys Δ : List (Ty N)} (ps : Pats N tys Δ), ∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve tys ps ls = .ok vs →
        Tys.plainB tys = true → ∀ (ls' : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls' →
        ∀ (x : Tys.denoteTuple (W₀.instW R C).env tys) (s : L.St), ArenaOK s.mem → (∀ a, fr a → a < top s.mem) →
        RepTuple (W₀.instW R C) s.mem ls' tys x (ls.map s.loc) → (∀ a, fr a → ¬ fpWs s.mem ls' (ls.map s.loc) a) →
        CtxRel (W₀.instW R C) st.resolve vs (fun _ => True) fr (ps.bindEnv x) s) := by
  have hvar : ∀ {τ : Ty N}, ∀ (ls : List Nat) (vs : List (List Nat)), bindPat st.resolve (Pat.var (τ := τ)) ls = .ok vs → τ.plain → ∀ (l : Layout),
        layout st.resolve τ = .ok l → ∀ (x : τ.denote (W₀.instW R C).env) (s : L.St), ArenaOK s.mem →
        (∀ a, fr a → a < top s.mem) → RepF (W₀.instW R C) fr s.mem l τ x (ls.map s.loc) →
        CtxRel (W₀.instW R C) st.resolve vs (fun _ => True) fr (Pat.var.bindEnv x) s := by
    intro τ ls vs h _ l hl x s hok hfrb hw
    simp only [bindPat, Pure.pure, Except.pure] at h
    cases h
    exact (CtxRel_cons ls x (fun l' hl' => by rw [hl] at hl'; cases hl'; exact hw)
      (CtxRel_nil (lv := fun _ => True) hok hfrb)).mono fun _ _ _ => trivial
  have hignore : ∀ {τ : Ty N}, ∀ (ls : List Nat) (vs : List (List Nat)), bindPat st.resolve (Pat.ignore (τ := τ)) ls = .ok vs → τ.plain → ∀ (l : Layout),
        layout st.resolve τ = .ok l → ∀ (x : τ.denote (W₀.instW R C).env) (s : L.St), ArenaOK s.mem →
        (∀ a, fr a → a < top s.mem) → RepF (W₀.instW R C) fr s.mem l τ x (ls.map s.loc) →
        CtxRel (W₀.instW R C) st.resolve vs (fun _ => True) fr (Pat.ignore.bindEnv x) s := by
    intro τ ls vs h _ l hl x s hok hfrb hw
    simp only [bindPat, Pure.pure, Except.pure] at h
    cases h
    exact CtxRel_nil hok hfrb
  have htuple : ∀ {tys Δ : List (Ty N)} (ps : Pats N tys Δ), (∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve tys ps ls = .ok vs →
        Tys.plainB tys = true → ∀ (ls' : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls' →
        ∀ (x : Tys.denoteTuple (W₀.instW R C).env tys) (s : L.St), ArenaOK s.mem → (∀ a, fr a → a < top s.mem) →
        RepTuple (W₀.instW R C) s.mem ls' tys x (ls.map s.loc) → (∀ a, fr a → ¬ fpWs s.mem ls' (ls.map s.loc) a) →
        CtxRel (W₀.instW R C) st.resolve vs (fun _ => True) fr (ps.bindEnv x) s) → ∀ (ls : List Nat) (vs : List (List Nat)), bindPat st.resolve (Pat.tuple ps) ls = .ok vs → (Ty.tuple tys).plain → ∀ (l : Layout),
        layout st.resolve (.tuple tys) = .ok l → ∀ (x : (Ty.tuple tys).denote (W₀.instW R C).env) (s : L.St), ArenaOK s.mem →
        (∀ a, fr a → a < top s.mem) → RepF (W₀.instW R C) fr s.mem l _ x (ls.map s.loc) →
        CtxRel (W₀.instW R C) st.resolve vs (fun _ => True) fr ((Pat.tuple ps).bindEnv x) s := by
    intro tys Δ ps ih ls vs h hpl l hl x s hok hfrb hw
    rw [layout_eq R C st hres] at hl
    simp only [subst] at hl
    obtain ⟨ls', rfl, hls'⟩ := layoutAt_tuple _ _ _ hl
    simp only [bindPat] at h
    have hav := (hw.2 hpl).2
    have hw := hw.1
    rw [Rep_tuple] at hw
    exact ih ls vs h (plain_tuple tys hpl) ls' hls' x s hok hfrb hw (fun a ha hf => hav a ha (by rw [fpW_tuple]; exact hf))
  have hnil : ∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve [] Pats.nil ls = .ok vs →
        Tys.plainB ([] : List (Ty N)) = true → ∀ (ls' : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C []) = .ok ls' →
        ∀ (x : Tys.denoteTuple (W₀.instW R C).env []) (s : L.St), ArenaOK s.mem → (∀ a, fr a → a < top s.mem) →
        RepTuple (W₀.instW R C) s.mem ls' [] x (ls.map s.loc) → (∀ a, fr a → ¬ fpWs s.mem ls' (ls.map s.loc) a) →
        CtxRel (W₀.instW R C) st.resolve vs (fun _ => True) fr (Pats.nil.bindEnv x) s := by
    intro ls vs h _ ls' _ x s hok hfrb _ _
    simp only [bindPats, Pure.pure, Except.pure] at h
    cases h
    exact CtxRel_nil hok hfrb
  have hcons : ∀ {τ : Ty N} {tys Δ₁ Δ₂ : List (Ty N)} (p : Pat N τ Δ₁) (ps : Pats N tys Δ₂),
      (∀ (ls : List Nat) (vs : List (List Nat)), bindPat st.resolve p ls = .ok vs → τ.plain → ∀ (l : Layout),
        layout st.resolve τ = .ok l → ∀ (x : τ.denote (W₀.instW R C).env) (s : L.St), ArenaOK s.mem →
        (∀ a, fr a → a < top s.mem) → RepF (W₀.instW R C) fr s.mem l τ x (ls.map s.loc) →
        CtxRel (W₀.instW R C) st.resolve vs (fun _ => True) fr (p.bindEnv x) s) → (∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve tys ps ls = .ok vs →
        Tys.plainB tys = true → ∀ (ls' : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls' →
        ∀ (x : Tys.denoteTuple (W₀.instW R C).env tys) (s : L.St), ArenaOK s.mem → (∀ a, fr a → a < top s.mem) →
        RepTuple (W₀.instW R C) s.mem ls' tys x (ls.map s.loc) → (∀ a, fr a → ¬ fpWs s.mem ls' (ls.map s.loc) a) →
        CtxRel (W₀.instW R C) st.resolve vs (fun _ => True) fr (ps.bindEnv x) s) → ∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve (τ :: tys) (Pats.cons p ps) ls = .ok vs →
        Tys.plainB (τ :: tys) = true → ∀ (ls' : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C (τ :: tys)) = .ok ls' →
        ∀ (x : Tys.denoteTuple (W₀.instW R C).env (τ :: tys)) (s : L.St), ArenaOK s.mem → (∀ a, fr a → a < top s.mem) →
        RepTuple (W₀.instW R C) s.mem ls' (τ :: tys) x (ls.map s.loc) → (∀ a, fr a → ¬ fpWs s.mem ls' (ls.map s.loc) a) →
        CtxRel (W₀.instW R C) st.resolve vs (fun _ => True) fr ((Pats.cons p ps).bindEnv x) s := by
    intro τ tys Δ₁ Δ₂ p ps ihp ihps ls vs h hpl ls' hls' x s hok hfrb hw hav
    have hpτ : τ.plain := (plains_cons τ tys hpl).1
    have hpts := (plains_cons τ tys hpl).2
    simp only [substs] at hls'
    obtain ⟨l, ls'', rfl, hl, hls''⟩ := layoutsAt_cons _ _ _ _ hls'
    simp only [bindPats, Bind.bind, Except.bind] at h
    split at h
    · cases h
    · rename_i n hn
      obtain ⟨l', hl', rfl⟩ := slots_ok st.resolve τ n hn
      have hl'' := hl'
      rw [layout_eq R C st hres, hl] at hl''
      simp only [Except.ok.injEq] at hl''
      subst hl''
      split at h
      · cases h
      · rename_i a ha
        split at h
        · cases h
        · rename_i b hb
          simp only [Pure.pure, Except.pure] at h
          cases h
          cases ps with
          | nil =>
            cases ls'' with
            | nil =>
              rw [RepTuple_one] at hw
              have hlen := rep_len W₀ R C hres hpτ hl' hw
              simp only [Pats.bindEnv]
              have hla := (bindPat_length st.resolve).1 p _ _ ha
              have hlen' : (ls.map s.loc).length = l.size := by rw [hlen]
              refine (CtxRel_append (lv := fun _ => True) _ _ _ _ hla ?_ ?_).mono fun _ _ _ => trivial
              · refine ihp _ _ ha hpτ l hl' x s hok hfrb ?_
                rw [List.map_take, List.take_of_length_le (by rw [hlen])]
                exact RepF.of_rep W₀ R C hres hl' hok hw fun _ a ha hf => hav a ha ((fpWs_one s.mem l _ hlen' a).mpr hf)
              · exact hnil _ _ hb rfl [] rfl () s hok hfrb
                  (by rw [RepTuple_nil, List.map_drop, List.drop_of_length_le (by rw [hlen])])
                  (fun a _ h => by rw [fpWs_nil] at h; exact h)
            | cons _ _ => simp only [substs] at hls''; cases layoutsAt_nil _ _ hls''
          | cons q ps' =>
            rename_i τ' tys' _ _
            cases ls'' with
            | nil => obtain ⟨_, _, h', _⟩ := layoutsAt_cons _ _ _ _ hls''; cases h'
            | cons l'' ls''' =>
              rw [RepTuple_cons] at hw
              obtain ⟨w₁, w₂, hw₁, hw₂, hws⟩ := hw
              have hlen := rep_len W₀ R C hres hpτ hl' hw₁
              simp only [Pats.bindEnv]
              have hla := (bindPat_length st.resolve).1 p _ _ ha
              have hwl : (ls.take l.size).map s.loc = w₁ := by
                rw [List.map_take, hws, List.take_left' hlen]
              have hwr : (ls.drop l.size).map s.loc = w₂ := by
                rw [List.map_drop, hws, List.drop_left' hlen]
              rw [hws] at hav
              refine (CtxRel_append (lv := fun _ => True) _ _ _ _ hla ?_ ?_).mono fun _ _ _ => trivial
              · refine ihp _ _ ha hpτ l hl' x.1 s hok hfrb (hwl ▸ ?_)
                exact RepF.of_rep W₀ R C hres hl' hok hw₁ fun _ a ha hf =>
                  hav a ha ((fpWs_cons_append s.mem l _ w₁ w₂ hlen a).mpr (Or.inl hf))
              · exact ihps _ _ hb hpts (l'' :: ls''') hls'' x.2 s hok hfrb (hwr ▸ hw₂) (fun a ha hf =>
                  hav a ha ((fpWs_cons_append s.mem l _ w₁ w₂ hlen a).mpr (Or.inr (hwr ▸ hf))))
  refine ⟨fun {α Δ} p => ?_, fun {tys Δ} ps => ?_⟩
  · exact @Pat.rec N (fun α Δ p => ∀ (ls : List Nat) (vs : List (List Nat)), bindPat st.resolve p ls = .ok vs → α.plain → ∀ (l : Layout),
        layout st.resolve α = .ok l → ∀ (x : α.denote (W₀.instW R C).env) (s : L.St), ArenaOK s.mem →
        (∀ a, fr a → a < top s.mem) → RepF (W₀.instW R C) fr s.mem l α x (ls.map s.loc) →
        CtxRel (W₀.instW R C) st.resolve vs (fun _ => True) fr (p.bindEnv x) s) (fun tys Δ ps => ∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve tys ps ls = .ok vs →
        Tys.plainB tys = true → ∀ (ls' : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls' →
        ∀ (x : Tys.denoteTuple (W₀.instW R C).env tys) (s : L.St), ArenaOK s.mem → (∀ a, fr a → a < top s.mem) →
        RepTuple (W₀.instW R C) s.mem ls' tys x (ls.map s.loc) → (∀ a, fr a → ¬ fpWs s.mem ls' (ls.map s.loc) a) →
        CtxRel (W₀.instW R C) st.resolve vs (fun _ => True) fr (ps.bindEnv x) s)
      (fun {τ} => hvar) (fun {τ} => hignore) (fun ps ih => htuple ps ih) hnil
      (fun p ps ihp ihps => hcons p ps ihp ihps) α Δ p
  · exact @Pats.rec N (fun α Δ p => ∀ (ls : List Nat) (vs : List (List Nat)), bindPat st.resolve p ls = .ok vs → α.plain → ∀ (l : Layout),
        layout st.resolve α = .ok l → ∀ (x : α.denote (W₀.instW R C).env) (s : L.St), ArenaOK s.mem →
        (∀ a, fr a → a < top s.mem) → RepF (W₀.instW R C) fr s.mem l α x (ls.map s.loc) →
        CtxRel (W₀.instW R C) st.resolve vs (fun _ => True) fr (p.bindEnv x) s) (fun tys Δ ps => ∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve tys ps ls = .ok vs →
        Tys.plainB tys = true → ∀ (ls' : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls' →
        ∀ (x : Tys.denoteTuple (W₀.instW R C).env tys) (s : L.St), ArenaOK s.mem → (∀ a, fr a → a < top s.mem) →
        RepTuple (W₀.instW R C) s.mem ls' tys x (ls.map s.loc) → (∀ a, fr a → ¬ fpWs s.mem ls' (ls.map s.loc) a) →
        CtxRel (W₀.instW R C) st.resolve vs (fun _ => True) fr (ps.bindEnv x) s)
      (fun {τ} => hvar) (fun {τ} => hignore) (fun ps ih => htuple ps ih) hnil
      (fun p ps ihp ihps => hcons p ps ihp ihps) tys Δ ps

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The locals a pattern binds are locals of the value -/
theorem bindPat_mem (resolve : Ty N → Ty N) :
    (∀ {α : Ty N} {Δ : List (Ty N)} (p : Pat N α Δ) (ls : List Nat) (vs : List (List Nat)),
      bindPat resolve p ls = .ok vs → ∀ ls' ∈ vs, ∀ x ∈ ls', x ∈ ls) ∧
    (∀ {tys Δ : List (Ty N)} (ps : Pats N tys Δ) (ls : List Nat) (vs : List (List Nat)),
      bindPats resolve tys ps ls = .ok vs → ∀ ls' ∈ vs, ∀ x ∈ ls', x ∈ ls) := by
  have hvar : ∀ {τ : Ty N} (ls : List Nat) (vs : List (List Nat)),
      bindPat resolve (Pat.var (τ := τ)) ls = .ok vs → ∀ ls' ∈ vs, ∀ x ∈ ls', x ∈ ls := by
    intro τ ls vs h ls' hls' x hx
    simp only [bindPat, Pure.pure, Except.pure] at h
    cases h
    simp only [List.mem_singleton] at hls'
    subst hls'; exact hx
  have hignore : ∀ {τ : Ty N} (ls : List Nat) (vs : List (List Nat)),
      bindPat resolve (Pat.ignore (τ := τ)) ls = .ok vs → ∀ ls' ∈ vs, ∀ x ∈ ls', x ∈ ls := by
    intro τ ls vs h ls' hls' x hx
    simp only [bindPat, Pure.pure, Except.pure] at h
    cases h
    simp at hls'
  have hnil : ∀ (ls : List Nat) (vs : List (List Nat)), bindPats resolve [] Pats.nil ls = .ok vs →
      ∀ ls' ∈ vs, ∀ x ∈ ls', x ∈ ls := by
    intro ls vs h ls' hls' x hx
    simp only [bindPats, Pure.pure, Except.pure] at h
    cases h
    simp at hls'
  have hcons : ∀ {τ : Ty N} {tys Δ₁ Δ₂ : List (Ty N)} (p : Pat N τ Δ₁) (ps : Pats N tys Δ₂),
      (∀ (ls : List Nat) (vs : List (List Nat)), bindPat resolve p ls = .ok vs → ∀ ls' ∈ vs, ∀ x ∈ ls', x ∈ ls) →
      (∀ (ls : List Nat) (vs : List (List Nat)), bindPats resolve tys ps ls = .ok vs → ∀ ls' ∈ vs, ∀ x ∈ ls', x ∈ ls) →
      ∀ (ls : List Nat) (vs : List (List Nat)), bindPats resolve (τ :: tys) (Pats.cons p ps) ls = .ok vs →
        ∀ ls' ∈ vs, ∀ x ∈ ls', x ∈ ls := by
    intro τ tys Δ₁ Δ₂ p ps ihp ihps ls vs h ls' hls' x hx
    simp only [bindPats, Bind.bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · simp only [Pure.pure, Except.pure] at h
          cases h
          rename_i a ha _ b hb
          rcases List.mem_append.mp hls' with h' | h'
          · exact List.mem_of_mem_take (ihp _ _ ha ls' h' x hx)
          · exact List.mem_of_mem_drop (ihps _ _ hb ls' h' x hx)
  refine ⟨fun {α Δ} p => ?_, fun {tys Δ} ps => ?_⟩
  · exact @Pat.rec N
      (fun α Δ p => ∀ (ls : List Nat) (vs : List (List Nat)), bindPat resolve p ls = .ok vs → ∀ ls' ∈ vs, ∀ x ∈ ls', x ∈ ls)
      (fun tys Δ ps => ∀ (ls : List Nat) (vs : List (List Nat)), bindPats resolve tys ps ls = .ok vs →
        ∀ ls' ∈ vs, ∀ x ∈ ls', x ∈ ls)
      (fun {τ} => hvar) (fun {τ} => hignore) (fun ps ih => ih) hnil (fun p ps ihp ihps => hcons p ps ihp ihps) α Δ p
  · exact @Pats.rec N
      (fun α Δ p => ∀ (ls : List Nat) (vs : List (List Nat)), bindPat resolve p ls = .ok vs → ∀ ls' ∈ vs, ∀ x ∈ ls', x ∈ ls)
      (fun tys Δ ps => ∀ (ls : List Nat) (vs : List (List Nat)), bindPats resolve tys ps ls = .ok vs →
        ∀ ls' ∈ vs, ∀ x ∈ ls', x ∈ ls)
      (fun {τ} => hvar) (fun {τ} => hignore) (fun ps ih => ih) hnil (fun p ps ihp ihps => hcons p ps ihp ihps) tys Δ ps

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem fieldLocals_length (ls : List Nat) : ∀ (off : Nat) (sizes : List Nat), (fieldLocals ls off sizes).length = sizes.length
  | _, [] => rfl
  | off, n :: sizes => by simp [fieldLocals, fieldLocals_length ls (off + n) sizes]

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem fieldLocals_mem (ls : List Nat) : ∀ (off : Nat) (sizes : List Nat), ∀ ls' ∈ fieldLocals ls off sizes, ∀ x ∈ ls', x ∈ ls
  | _, [], _, h => by simp [fieldLocals] at h
  | off, n :: sizes, ls', h => by
    simp only [fieldLocals, List.mem_cons] at h
    rcases h with rfl | h
    · exact fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx)
    · exact fieldLocals_mem ls (off + n) sizes ls' h

omit [TypeNames N] [Repr N] in
/-- A context extended with locals of the scrutinee of a `switch` -/
theorem DestOK.fields {ctx ctx' : Ctx} {ls : List Nat} {st : St N} {l : Layout} {d : Dest}
    (h : DestOK (ls :: ctx) st l d) (hctx' : ∀ ls' ∈ ctx', ∀ x ∈ ls', x ∈ ls) : DestOK (ctx' ++ ctx) st l d := by
  cases d with
  | locals ls₀ =>
    obtain ⟨hnd, hlen, hls⟩ := h
    refine ⟨hnd, hlen, fun x hx => ⟨(hls x hx).1, fun ls' hls' hxl => ?_⟩⟩
    rcases List.mem_append.mp hls' with h' | h'
    · exact (hls x hx).2 ls (List.mem_cons_self) (hctx' ls' h' x hxl)
    · exact (hls x hx).2 ls' (List.mem_cons_of_mem _ h') hxl
  | _ => trivial

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem Ty.value_of_not_result {τ : Ty N} (h : τ.isResult = false) : τ.value = τ := by
  cases τ <;> first | rfl | simp [Ty.isResult] at h

omit [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The words of a value of a type which is not a `Result`, as a value of the type -/
theorem Rep_ofValue (W : WEnv N) (m : L.Mem) (l : Layout) {τ : Ty N} (h : τ.isResult = false)
    (x : τ.value.denote W.env) (ws : List L.Word) : Rep W m l τ (Ty.ofValue h x) ws ↔ Rep W m l τ.value x ws := by
  cases τ <;> first | exact Iff.rfl | simp [Ty.isResult] at h

omit [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The same, with the footprint -/
theorem RepF_ofValue (W : WEnv N) (fr : Nat → Prop) (m : L.Mem) (l : Layout) {τ : Ty N} (h : τ.isResult = false)
    (x : τ.value.denote W.env) (ws : List L.Word) :
    RepF W fr m l τ (Ty.ofValue h x) ws ↔ RepF W fr m l τ.value x ws := by
  cases τ <;> first | exact Iff.rfl | simp [Ty.isResult] at h

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem materialize_eq (st : St N) (v : List L.Expr) :
    materialize st v = (sets (fresh st v.length).1 v, (fresh st v.length).1, (fresh st v.length).2) := rfl


/-! ## The result of compiling a statement -/

/-- What the compilation of a statement establishes: the state grew, and, for every
environment on which the unchecked semantics returns a value, an arena bound `Nb` such that,
for any frame, from any state related to the environment with `Nb` free words, the
statements run to the destination with words representing the value -/
def StmtRes {Γ : List (Ty N)} {τ : Ty N} (st : St N) (ctx : Ctx) (lv : Nat → Prop) (d : Dest) (ss : List L.Stmt) (st' : St N)
    (l : Layout) (val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)) : Prop :=
  StOK st st' ∧ ∀ (env : Env N (W₀.instW R C).env Γ) (v : τ.value.denote (W₀.instW R C).env), val env = some v →
    ∃ Nb, ∀ (fr : Nat → Prop) (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ → Nb ≤ free s₀.mem →
      DestRes prog st d ss s₀ Nb (fun m ws => RepF (W₀.instW R C) fr m l τ.value v ws)

/-- Statements computing values into pure expressions, then `yield` -/
theorem StmtRes.ofRun {Γ : List (Ty N)} {τ : Ty N} {st st' : St N} {ctx : Ctx} {d : Dest} {l : Layout}
    (hd : DestOK ctx st l d) (ss : List L.Stmt) (vals : List L.Expr) (hst : StOK st st')
    (hp : vals.all pureE = true) (hr : ∀ e ∈ vals, readsIn ctx st.next st'.next e)
    {val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)}
    (hlen : ∀ ls, d = .locals ls → ∀ m x ws, Rep (W₀.instW R C) m l τ.value x ws → ws.length = l.size)
    (hrun : ∀ (env : Env N (W₀.instW R C).env Γ) v, val env = some v → ∃ Nb, ∀ (fr : Nat → Prop) (s₀ : L.St),
      CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ → Nb ≤ free s₀.mem →
      ∃ s₁, RunsTo prog ss s₀ .normal s₁ ∧ Frame st.next Nb s₀ s₁ ∧
        RepF (W₀.instW R C) fr s₁.mem l τ.value v (vals.map (pval s₁.loc))) :
    StmtRes W₀ R C prog st ctx lv d (ss ++ yield d vals) st' l val := by
  refine ⟨hst, fun env v hv => ?_⟩
  obtain ⟨Nb, hrun⟩ := hrun env v hv
  refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr, hw⟩ := hrun fr s₀ hc hfree
  have := DestResW.after prog hrun₁ hfr (yield_ok prog hd vals _ hp hr
    (fun ls hls => by rw [← List.length_map (f := pval s₁.loc)]; exact hlen ls hls _ _ _ hw.1) s₁ hfr.1.ok
    (fun m ws => RepF (W₀.instW R C) fr m l τ.value v ws) hw)
  rw [Nat.add_zero] at this
  exact this

/-- The value of an expression, to the destination -/
theorem StmtRes.ofExpr {Γ : List (Ty N)} {τ : Ty N} {st : St N} {ctx : Ctx} {d : Dest} {l : Layout}
    (hd : DestOK ctx st l d) {v : Val N} {P : WRel W₀ R C Γ} (hv : ExprRes W₀ R C prog st ctx lv v P)
    {val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)}
    (hval : ∀ fr env x m ws, val env = some x → P fr env m ws → RepF (W₀.instW R C) fr m l τ.value x ws)
    (hlen : ∀ ls, d = .locals ls → ∀ m x ws, Rep (W₀.instW R C) m l τ.value x ws → ws.length = l.size) :
    StmtRes W₀ R C prog st ctx lv d (v.stmts ++ yield d v.vals) v.st l val := by
  obtain ⟨hs, hp, hr, hrun⟩ := hv
  refine StmtRes.ofRun W₀ R C prog hd v.stmts v.vals hs hp hr hlen (fun env x hx => ?_)
  obtain ⟨Nb, hrun⟩ := hrun env
  refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr, hw⟩ := hrun fr s₀ hc hfree
  exact ⟨s₁, hrun₁, hfr, hval fr env x _ _ hx hw⟩

/-- A fallible call: the arguments, then the callee (by its specification, on the runs
of the model which return) stores its results in the fresh locals -/
theorem ExprRes.callR {Γ inputs : List (Ty N)} {output : Ty N} {st : St N} {ctx : Ctx}
    {as : Val N} {ls₀ : List Layout} {args : Env N (W₀.instW R C).env Γ → Env N (W₀.instW R C).env inputs}
    (hA : ExprRes W₀ R C prog st ctx lv as (RelEnv W₀ R C ls₀ inputs args))
    (name : String) (sm : Summ) (hcons : consumedPos ls₀ sm.consumed = [])
    (impl : Env N (W₀.instW R C).env inputs → Result (output.denote (W₀.instW R C).env))
    (l : Layout) (hlenR : ∀ m x ws, Rep (W₀.instW R C) m l output x ws → ws.length = l.size)
    (hrun : ∀ xs v, Option.ofResult (impl xs) = some v → ∃ Nb, ∀ (fr : Nat → Prop) (mem : L.Mem) (ws : List L.Word),
      ArenaOK mem → (∀ a, fr a → a < top mem) → RepEnvF (W₀.instW R C) fr mem ls₀ inputs xs ws →
      ArgsOwned mem (.tuple ls₀) ws (outP (consumedPos ls₀ sm.consumed)) → Nb ≤ free mem →
      ∃ n mem' ws', L.run prog n name ws mem = .ok (ws', mem') ∧
        MemExtW (ownW (.tuple ls₀) ws (outP (consumedPos ls₀ sm.consumed))) mem mem' ∧ top mem' ≤ top mem + Nb ∧
        RepF (W₀.instW R C) fr mem' l output v ws' ∧
        OutW (ownW (.tuple ls₀) ws (outP (consumedPos ls₀ sm.consumed))) (top mem) mem' l ws' sm.owned)
    {st₁ st₂ : St N} (hst₁ : StOK as.st st₁) (hn₁ : st₁.next = as.st.next) {ls : List Nat}
    (hf : fresh st₁ l.size = (ls, st₂)) :
    StOK st st₂ ∧ (∀ e ∈ vars ls, readsIn ctx st.next st₂.next e) ∧
    ∀ (env : Env N (W₀.instW R C).env Γ) v, Option.ofResult (impl (args env)) = some v → ∃ Nb,
      ∀ (fr : Nat → Prop) (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ → Nb ≤ free s₀.mem →
      ∃ s₁, RunsTo prog (as.stmts ++ [.call ls name as.vals]) s₀ .normal s₁ ∧ Frame st.next Nb s₀ s₁ ∧
        RepF (W₀.instW R C) fr s₁.mem l output v ((vars ls).map (pval s₁.loc)) ∧
        OutW (fun _ => False) (top s₀.mem) s₁.mem l ((vars ls).map (pval s₁.loc)) sm.owned := by
  simp only [hcons] at hrun
  have hf' := fresh_spec st₁ l.size
  rw [hf] at hf'; simp only at hf'
  obtain ⟨hnd, hlsl, hrange, hn₂, hr₂, hrC₂⟩ := hf'
  obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
  have hst₂ : StOK st₁ st₂ := ⟨by omega, hr₂, hrC₂⟩
  refine ⟨hsA.trans (hst₁.trans hst₂), ?_, ?_⟩
  · intro e' he'
    simp only [vars, List.mem_map] at he'
    obtain ⟨x, hx, rfl⟩ := he'
    exact Or.inr ⟨Nat.le_trans hsA.1 (hn₁ ▸ (hrange x hx).1), hn₂ ▸ (hrange x hx).2⟩
  · intro env v hv
    obtain ⟨NA, hrunA⟩ := hrunA env
    obtain ⟨NF, hrunF⟩ := hrun (args env) v hv
    refine ⟨NA + NF, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc (by omega)
    have hfree₁ := hfr₁.free_le
    obtain ⟨n, mem', ws', hn, hext, htop, hrep, hout'⟩ := hrunF fr s₁.mem _ hfr₁.1.ok
      (fun a ha => Nat.lt_of_lt_of_le (hc.below a ha) hfr₁.1.le_top) hw₁ (ArgsOwned_none outP_nil _ _ _)
      (by omega)
    have hnone : ∀ y, ¬ ownW (.tuple ls₀) (as.vals.map (pval s₁.loc)) (outP []) y :=
      fun y => ownW_none outP_nil _ _ y
    replace hext : MemExt s₁.mem mem' := hext.mono fun y hy => hnone y hy
    have hinv := invoke_of_run prog n name _ s₁ _ _ hn
    have hexec := exec_call prog n ls name as.vals hpA s₁ _ _ hinv
    have hlen' : ws'.length = ls.length := by rw [hlsl]; exact hlenR _ _ _ hrep.1
    obtain ⟨hm, hout, hmap⟩ := setLocs_spec ls _ { mem := mem', loc := s₁.loc } hnd hlen'
    refine ⟨_, RunsTo.append hrun₁ (RunsTo.cons ⟨n + 1, hexec⟩ (RunsTo.nil _ _)), ?_, ?_⟩
    · refine Frame.trans hfr₁ ⟨?_, ?_, fun x hx => ?_⟩ (Nat.le_refl _)
      · rw [hm]; exact hext
      · rw [hm]; exact htop
      · exact hout x (fun hxl => by have := (hrange x hxl).1; have := hsA.1; omega)
    · rw [vars_map_pval, hmap, hm]
      exact ⟨hrep, hout'.weaken (fun y hy => absurd hy (hnone y)) hfr₁.1.le_top⟩

/-! ## The theorem -/

variable (hplat : System.Platform.numBits = 64)

variable (summ) in
/-- The statement of the statement theorem, for the statements of size at most `n` (the
type of a statement whose value goes to locals is plain: its words have the size of its
layout) -/
def StmtP (n : Nat) : Prop :=
  ∀ (st : St N), st.resolve = subst R C → st.resolveC = substCArg C → ∀ (ctx : Ctx), CtxBelow ctx st.next →
    ∀ (d : Dest) (l : Layout), DestOK ctx st l d →
    ∀ (lv : Nat → Prop) {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G (W₀.instW R C).env Γ τ), (∀ i ∈ s.fvs, lv i) →
    sizeOf s ≤ n → (∀ ls, d = .locals ls → τ.value.plain) →
    s.std → s.callees W₀ R C prog summ → ∀ (ss : List L.Stmt) (st' : St N) (out : Out),
    stmt summ st ctx [] d s = .ok (ss, st', out) →
    layout st.resolve τ.value = .ok l → StmtRes W₀ R C prog st ctx lv d ss st' l s.execU

variable (summ) in
/-- The branches of a `switch` from variant `i` on, on the locals `ls` of the scrutinee:
when the tag is that of the `k`-th branch and its field locals hold the fields, the
compiled dispatch runs as the branch -/
def BranchesP (n : Nat) : Prop :=
  ∀ (st : St N), st.resolve = subst R C → st.resolveC = substCArg C → ∀ (ctx : Ctx), CtxBelow ctx st.next →
    ∀ (d : Dest) (l : Layout) (ls : List Nat), DestOK (ls :: ctx) st l d → (∀ x ∈ ls, x < st.next) →
    ∀ (lv : Nat → Prop) {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N}
    (brs : SBranches N F G (W₀.instW R C).env Γ shape τ), (∀ i ∈ brs.fvs, lv i) → sizeOf brs ≤ n → (∀ ls₀, d = .locals ls₀ → τ.value.plain) → brs.std → brs.callees W₀ R C prog summ →
    ∀ (tagged : Bool) (vs : List (List Layout)) (i : Nat), i + shape.length < 2 ^ 64 →
    (tagged = false → i + shape.length ≤ 1) → ∀ (ss : List L.Stmt) (st' : St N) (out : Option Out),
    branches summ st ctx [] d tagged vs ls i brs = .ok (ss, st', out) → layout st.resolve τ.value = .ok l →
    StOK st st' ∧ ∀ (k : Nat) (hk : k < shape.length)
      (xs₀ : HList (Tys.denote (W₀.instW R C).env (shape.getD k []))) (env : Env N (W₀.instW R C).env Γ)
      (v : τ.value.denote (W₀.instW R C).env),
      Fn.apply (Alts.getV (W₀.instW R C).env shape k hk (brs.execU env)) xs₀ = some v → ∃ Nb,
      ∀ (fr : Nat → Prop) (s₀ : L.St),
      CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ → Nb ≤ free s₀.mem →
      (tagged = true → s₀.loc ls.head! = UInt64.ofNat (i + k)) →
      (variantOffset tagged vs (i + k)).2.length = (shape.getD k []).length →
      CtxRel (W₀.instW R C) st.resolve
        (fieldLocals ls (variantOffset tagged vs (i + k)).1 (variantOffset tagged vs (i + k)).2) (fun _ => True) fr
        (Env.ofHList (shape.getD k []) xs₀) s₀ →
      DestRes prog st d ss s₀ Nb (fun m ws => RepF (W₀.instW R C) fr m l τ.value v ws)

/-! ### The loop -/

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem vars_pure (ls : List Nat) : (vars ls).all pureE = true := by simp [vars, List.all_map, pureE]

theorem exec_brk (p : L.Prog) (n : Nat) (s : L.St) : (L.exec p (n + 1) .brk).run s = .ok (.brk, s) := by
  show (L.step p (L.exec p n) .brk).run s = _; rfl

omit [TypeNames N] [Repr N] [DecidableEq N] in
/-- An iteration of the loop which continues: the body, the update, then the loop again -/
theorem DestResW.while_cont_iter {D : Nat → Prop} {st : St N} {d : Dest} {c cnd : L.Cond} (hc : pureC c = true) (hcnd : pureC cnd = true)
    {sb upd dn : List L.Stmt} {s₀ s₁ s₂ : L.St} {N₁ N₂ : Nat} {Q : L.Mem → List L.Word → Prop}
    (hcv : cval s₀.loc c = true) (hsb : RunsTo prog sb s₀ .normal s₁) (hcf : cval s₁.loc cnd = true)
    (hupd : RunsTo prog upd s₁ .normal s₂) (hfr : FrameW D st.next N₁ s₀ s₂)
    (h : DestResW prog D st d [.while c (seqOf (sb ++ [.ite cnd (seqOf upd) (seqOf dn)]))] s₂ N₂ Q) :
    DestResW prog D st d [.while c (seqOf (sb ++ [.ite cnd (seqOf upd) (seqOf dn)]))] s₀ (N₁ + N₂) Q := by
  have hbody : RunsTo prog (sb ++ [.ite cnd (seqOf upd) (seqOf dn)]) s₀ .normal s₂ :=
    RunsTo.append hsb (RunsTo.single (RunsTo.ite_true hcnd hcf hupd))
  cases d with
  | ret =>
    obtain ⟨s₃, ws, h₃, hm, ht, hq⟩ := h
    exact ⟨s₃, ws, RunsTo.while_cont hc hcv hbody h₃, hfr.1.trans hm, by have := hfr.2.1; omega, hq⟩
  | locals ls =>
    obtain ⟨s₃, h₃, hm, ht, hout, hq⟩ := h
    exact ⟨s₃, RunsTo.while_cont hc hcv hbody h₃, hfr.1.trans hm, by have := hfr.2.1; omega,
      fun y hy hyl => (hout y hy hyl).trans (hfr.2.2 y hy), hq⟩
  | discard =>
    obtain ⟨s₃, h₃, hfr₃⟩ := h
    exact ⟨s₃, RunsTo.while_cont hc hcv hbody h₃, FrameW.trans hfr hfr₃ (Nat.le_refl _)⟩

omit [TypeNames N] [Repr N] [DecidableEq N] in
/-- The last iteration of the loop: the body, then the value to the destination and `break` -/
theorem DestResW.while_done {D : Nat → Prop} {st : St N} {d : Dest} {c cnd : L.Cond} (hc : pureC c = true) (hcnd : pureC cnd = true)
    {sb upd dn : List L.Stmt} {s₀ s₁ : L.St} {N₁ N₂ : Nat} {Q : L.Mem → List L.Word → Prop}
    (hcv : cval s₀.loc c = true) (hsb : RunsTo prog sb s₀ .normal s₁) (hcf : cval s₁.loc cnd = false)
    (hfr : FrameW D st.next N₁ s₀ s₁) (h : DestResW prog D st d dn s₁ N₂ Q) :
    DestResW prog D st d [.while c (seqOf (sb ++ [.ite cnd (seqOf upd) (seqOf (dn ++ [.brk]))]))] s₀ (N₁ + N₂) Q := by
  cases d with
  | ret =>
    obtain ⟨s₂, ws, h₂, hm, ht, hq⟩ := h
    have hbody : RunsTo prog (sb ++ [.ite cnd (seqOf upd) (seqOf (dn ++ [.brk]))]) s₀ (.ret ws) s₂ :=
      RunsTo.append hsb (RunsTo.single (RunsTo.ite_false hcnd hcf (RunsTo.append_exit (by simp) h₂)))
    exact ⟨s₂, ws, RunsTo.while_ret hc hcv hbody, hfr.1.trans hm, by have := hfr.2.1; omega, hq⟩
  | locals ls =>
    obtain ⟨s₂, h₂, hm, ht, hout, hq⟩ := h
    have hbody : RunsTo prog (sb ++ [.ite cnd (seqOf upd) (seqOf (dn ++ [.brk]))]) s₀ .brk s₂ :=
      RunsTo.append hsb (RunsTo.single (RunsTo.ite_false hcnd hcf
        (RunsTo.append h₂ (RunsTo.single ⟨1, exec_brk prog 0 s₂⟩))))
    exact ⟨s₂, RunsTo.while_brk hc hcv hbody, hfr.1.trans hm, by have := hfr.2.1; omega,
      fun y hy hyl => (hout y hy hyl).trans (hfr.2.2 y hy), hq⟩
  | discard =>
    obtain ⟨s₂, h₂, hfr₂⟩ := h
    have hbody : RunsTo prog (sb ++ [.ite cnd (seqOf upd) (seqOf (dn ++ [.brk]))]) s₀ .brk s₂ :=
      RunsTo.append hsb (RunsTo.single (RunsTo.ite_false hcnd hcf
        (RunsTo.append h₂ (RunsTo.single ⟨1, exec_brk prog 0 s₂⟩))))
    exact ⟨s₂, RunsTo.while_brk hc hcv hbody, FrameW.trans hfr hfr₂ (Nat.le_refl _)⟩

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The layout of a `ControlFlow` -/
theorem layout_cf {st : St N} (hres : st.resolve = subst R C) {α β : Ty N} {la lb : Layout}
    (hla : layout st.resolve α = .ok la) (hlb : layout st.resolve β = .ok lb) :
    layout st.resolve (.controlFlow α β) = .ok (.cf la lb) := by
  rw [layout_eq R C st hres] at hla hlb ⊢
  simp only [subst, layoutAt, hla, hlb, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-! ### The lift, the scalar operations and the switch -/

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The model of `lift`: the argument, as a value of the result type -/
theorem lift_model {A B : Type} {Δ : List Type} (h₁ : Δ = [A]) (hAB : A = B) (h₂ : Result A = Result B)
    (xs : HList Δ) (v : B) (hv : Option.ofResult (h₂ ▸ Fn.apply (@Std.lift A) (h₁ ▸ xs) : Result B) = some v)
    (C : Type) (hCA : C = A) (x : C) (hx : HEq xs (x ::ₕ HList.nil)) : HEq v x := by
  subst h₁
  subst hAB
  subst hCA
  have := eq_of_heq hx
  subst this
  change Option.ofResult (Result.ok x) = some v at hv
  rw [ofResult_eq_some, Result.ok.injEq] at hv
  subst hv
  rfl

omit [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem Env.toHList_ofHList {σ : TyEnv} : ∀ (Δ : List (Ty N)) (xs : HList (Tys.denote σ Δ)),
    (Env.ofHList Δ xs).toHList = xs
  | [], .nil => rfl
  | _ :: Δ, .cons x xs => by simp only [Env.ofHList, Env.toHList, Env.toHList_ofHList Δ xs]

/-- The alternative of a variant, over lists of types -/
def Alts.get {A : Type} : (L : List (List Type)) → (k : Nat) → k < L.length → Alts L A → Fn (L.getD k []) A
  | _ :: _, 0, _, (a, _) => a
  | _ :: L, k + 1, h, (_, as) => Alts.get L k (Nat.lt_of_succ_lt_succ h) as

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem apply_heq {A : Type} {Δ Δ' : List Type} (h : Δ = Δ') {f : Fn Δ A} {f' : Fn Δ' A} (hf : HEq f f')
    {xs : HList Δ} {xs' : HList Δ'} (hx : HEq xs xs') : Fn.apply f xs = Fn.apply f' xs' := by
  subst h; cases hf; cases hx; rfl

omit [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem getD_map_tys (ρ : TyEnv) : ∀ (vs : List (List (Ty N))) (k : Nat),
    (vs.map (Tys.denote ρ)).getD k [] = Tys.denote ρ (vs.getD k [])
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: vs, k + 1 => getD_map_tys ρ vs k

omit [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem get_getV {A : Type} (ρ : TyEnv) : ∀ (vs : List (List (Ty N))) (k : Nat) (hk : k < (vs.map (Tys.denote ρ)).length)
    (hk' : k < vs.length) (E : Alts (vs.map (Tys.denote ρ)) A),
    HEq (Alts.get (vs.map (Tys.denote ρ)) k hk E) (Alts.getV ρ vs k hk' E)
  | _ :: _, 0, _, _, (_, _) => HEq.rfl
  | _ :: vs, k + 1, hk, hk', (_, as) => get_getV ρ vs k (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hk') as

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The locals of the fields of a variant, slices of the locals of the scrutinee, with the
footprints of the fields -/
theorem CtxRel_fields {st : St N} (hres : st.resolve = subst R C) :
    ∀ (tys : List (Ty N)) (ls' : List Layout) (env' : Env N (W₀.instW R C).env tys) (ls : List Nat) (off : Nat)
      (pre wsF post : List L.Word) (s : L.St), ArenaOK s.mem → (∀ a, fr a → a < top s.mem) →
      Tys.plainB tys = true → layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls' → pre.length = off →
      RepEnv (W₀.instW R C) s.mem ls' tys env' wsF → (∀ a, fr a → ¬ fpWs s.mem ls' wsF a) →
      ls.map s.loc = pre ++ wsF ++ post →
      CtxRel (W₀.instW R C) st.resolve (fieldLocals ls off (ls'.map Layout.size)) (fun _ => True) fr env' s
  | [], _, .nil, _, _, _, _, _, s, hok, hfrb, _, hls, _, _, _, _ => by
    obtain rfl := layoutsAt_nil _ _ hls
    exact CtxRel_nil hok hfrb
  | τ :: tys, ls', .cons x xs, ls, off, pre, wsF, post, s, hok, hfrb, hpl, hls, hpre, hr, hav, hw => by
    simp only [substs] at hls
    obtain ⟨l, ls'', rfl, hl, hls''⟩ := layoutsAt_cons _ _ _ _ hls
    obtain ⟨hpτ, hpts⟩ := plains_cons τ tys hpl
    simp only [RepEnv] at hr
    obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := hr
    have hlτ : layout st.resolve τ = .ok l := by rw [layout_eq R C st hres]; exact hl
    have hlen := rep_len W₀ R C hres hpτ hlτ h₁
    simp only [List.map_cons, fieldLocals]
    refine (CtxRel_cons (lv := fun _ => True) _ x ?_ ?_).mono fun _ _ _ => trivial
    · intro l' hl'
      rw [hlτ] at hl'
      simp only [Except.ok.injEq] at hl'
      subst hl'
      rw [List.map_take, List.map_drop, hw, List.append_assoc, List.append_assoc, List.drop_left' hpre,
        List.take_left' hlen]
      exact RepF.of_rep W₀ R C hres hlτ hok h₁ fun _ a ha hf =>
        hav a ha ((fpWs_cons_append s.mem l _ w₁ w₂ hlen a).mpr (Or.inl hf))
    · refine CtxRel_fields hres tys ls'' xs ls (off + l.size) (pre ++ w₁) w₂ post s hok hfrb hpts hls''
        (by simp [hpre, hlen]) h₂ (fun a ha hf => hav a ha ((fpWs_cons_append s.mem l _ w₁ w₂ hlen a).mpr (Or.inr hf))) ?_
      rw [hw]; simp only [List.append_assoc]

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The checks of the shape of a `switch`: as many branches as variants, fewer than the
words count, the fields of each branch the resolved fields of the variant -/
theorem checkShape_ok {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C)
    (T : TypeRef N) (targs : List (Ty N)) (cargs : List CArg) :
    ∀ (shape : List (List (Ty N))) (i : Nat), checkShape st T targs cargs shape i = .ok () →
      i + shape.length = (TypeRef.variants T).length ∧ (TypeRef.variants T).length < 2 ^ 64 ∧
      ∀ (k : Nat), k < shape.length →
        (shape.getD k []).length = ((TypeRef.variants T).getD (i + k) []).length ∧
        ∀ (j : Nat) (hj : j < (shape.getD k []).length) (hj' : j < ((TypeRef.variants T).getD (i + k) []).length),
          (shape.getD k [])[j].plain ∧ st.resolve (shape.getD k [])[j] =
            subst (substs R C targs) (cargs.map (substCArg C)) ((TypeRef.variants T).getD (i + k) [])[j]
  | [], i, h => by
    simp only [checkShape] at h
    split at h
    · rename_i hc
      obtain ⟨h1, h2⟩ := hc
      have h1' := beq_iff_eq.mp h1
      exact ⟨by simp [h1'], h1' ▸ h2, fun k hk => by simp at hk⟩
    · cases h
  | Δ :: shape, i, h => by
    simp only [checkShape, resolveArgs_eq st R C hres hresC, Bind.bind, Except.bind] at h
    split at h
    · cases h
    · rename_i u hchk
      obtain ⟨hlen, hk⟩ := checkTys_ok st _ _ hchk
      simp only [fieldsOf, List.length_map] at hlen
      obtain ⟨h1, h2, h3⟩ := checkShape_ok hres hresC T targs cargs shape (i + 1) h
      refine ⟨by simp only [List.length_cons]; omega, h2, fun k hk' => ?_⟩
      cases k with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero]
        refine ⟨hlen, fun j hj hj' => ?_⟩
        have := hk j hj (by simp only [fieldsOf, List.length_map]; exact hj')
        simpa [fieldsOf] using this
      | succ k =>
        simp only [List.getD_cons_succ]
        rw [show i + (k + 1) = i + 1 + k by omega]
        exact h3 k (by simpa using hk')

include hW in
/-- A division routine on the values of two expressions, its result to the destination -/
theorem StmtRes.divcall {Γ : List (Ty N)} {τ : Ty N} {st : St N} {ctx : Ctx} (hctxb : CtxBelow ctx st.next)
    {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {va vb : Val N}
    {wa wb : Env N (W₀.instW R C).env Γ → L.Word}
    (hA : ExprRes W₀ R C prog st ctx lv va (fun _ env _ ws => ws = [wa env]))
    (hB : ExprRes W₀ R C prog va.st ctx lv vb (fun _ env _ ws => ws = [wb env])) {a' b' : L.Expr}
    (ha' : va.vals = [a']) (hb' : vb.vals = [b']) (name : String) (f : L.Word → L.Word → L.Word)
    (hrun : ∀ (a b : L.Word) (mem : L.Mem), b ≠ 0 → ∃ n, L.run prog n name [a, b] mem = .ok ([f a b], mem))
    {st₂ : St N} {ls : List Nat} (hf : fresh vb.st 1 = (ls, st₂))
    {val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)}
    (hval : ∀ env v, val env = some v →
      wb env ≠ 0 ∧ ∀ fr m, RepF (W₀.instW R C) fr m l τ.value v [f (wa env) (wb env)])
    (hlen : ∀ ls₀, d = .locals ls₀ → ∀ m x ws, Rep (W₀.instW R C) m l τ.value x ws → ws.length = l.size) :
    StmtRes W₀ R C prog st ctx lv d (va.stmts ++ vb.stmts ++ [.call ls name [a', b']] ++ yield d (vars ls)) st₂ l val := by
  have hf' := fresh_spec vb.st 1
  rw [hf] at hf'; simp only at hf'
  obtain ⟨hnd, hlsl, hrange, hn₂, hr₂, hrC₂⟩ := hf'
  obtain ⟨hst, hra, hrb, hrun2⟩ := ExprRes.seq W₀ R C prog hW hctxb (fun _ _ _ _ _ _ h => h) hA hB
  have hst₂ : StOK vb.st st₂ := ⟨by omega, hr₂, hrC₂⟩
  refine StmtRes.ofRun W₀ R C prog hd _ (vars ls) (hst.trans hst₂) (vars_pure _) ?_ hlen ?_
  · intro e' he'
    simp only [vars, List.mem_map] at he'
    obtain ⟨x, hx, rfl⟩ := he'
    exact Or.inr ⟨Nat.le_trans hst.1 (hrange x hx).1, by rw [hn₂]; exact (hrange x hx).2⟩
  · intro env v hv
    obtain ⟨hne, hw⟩ := hval env v hv
    obtain ⟨Nb, hrun2⟩ := hrun2 env
    refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hrun2 fr s₀ hc hfree
    rw [ha'] at hwa; rw [hb'] at hwb
    simp only [List.map, List.cons.injEq, and_true] at hwa hwb
    obtain ⟨n, hn⟩ := hrun (wa env) (wb env) s₁.mem hne
    have hinv := invoke_of_run prog n name _ s₁ _ _ hn
    have hargs : [a', b'].map (pval s₁.loc) = [wa env, wb env] := by simp [hwa, hwb]
    rw [← hargs] at hinv
    have hpa := hA.2.1
    have hpb := hB.2.1
    rw [ha'] at hpa; rw [hb'] at hpb
    simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
    have hexec := exec_call prog n ls name [a', b'] (by simp [hpa, hpb]) s₁ _ _ hinv
    obtain ⟨hm, hout, hmap⟩ := setLocs_spec ls [f (wa env) (wb env)] { mem := s₁.mem, loc := s₁.loc } hnd
      (by rw [hlsl]; rfl)
    refine ⟨_, RunsTo.append hrun₁ (RunsTo.cons ⟨n + 1, hexec⟩ (RunsTo.nil _ _)),
      ⟨by rw [hm]; exact hfr₁.1, by rw [hm]; exact hfr₁.2.1, fun x hx => ?_⟩, ?_⟩
    · exact (hout x (fun hxl => by have := (hrange x hxl).1; have := hst.1; omega)).trans (hfr₁.2.2 x hx)
    · rw [vars_map_pval, hmap, hm]; exact hw fr _


include hW in
/-- The signed divisions (phase L.5): the magnitudes of the words to the unsigned routine, the
sign of the result applied to its word, normalised -/
theorem StmtRes.divcallS {Γ : List (Ty N)} {τ : Ty N} {st : St N} {ctx : Ctx} (hctxb : CtxBelow ctx st.next)
    {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {va vb : Val N}
    {wa wb : Env N (W₀.instW R C).env Γ → L.Word}
    (hA : ExprRes W₀ R C prog st ctx lv va (fun _ env _ ws => ws = [wa env]))
    (hB : ExprRes W₀ R C prog va.st ctx lv vb (fun _ env _ ws => ws = [wb env])) {a' b' : L.Expr}
    (ha' : va.vals = [a']) (hb' : vb.vals = [b']) (name : String) (f : L.Word → L.Word → L.Word)
    (hrun : ∀ (a b : L.Word) (mem : L.Mem), b ≠ 0 → ∃ n, L.run prog n name [a, b] mem = .ok ([f a b], mem))
    (op : ScalarBinop) (ty : ScalarTy) {st₂ : St N} {ls : List Nat} (hf : fresh vb.st 1 = (ls, st₂))
    {val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)}
    (hval : ∀ env v, val env = some v →
      absWord (wb env) (maskWord (wb env)) ≠ 0 ∧ ∀ fr m, RepF (W₀.instW R C) fr m l τ.value v
        [normW ty (absWord (f (absWord (wa env) (maskWord (wa env))) (absWord (wb env) (maskWord (wb env))))
          (divSignW op (wa env) (wb env)))])
    (hlen : ∀ ls₀, d = .locals ls₀ → ∀ m x ws, Rep (W₀.instW R C) m l τ.value x ws → ws.length = l.size) :
    StmtRes W₀ R C prog st ctx lv d (va.stmts ++ vb.stmts ++ [.call ls name [absE a' (sgnMask a'), absE b' (sgnMask b')]] ++
      yield d [norm ty (absE (.var ls.head!) (divSign op a' b'))]) st₂ l val := by
  have hf' := fresh_spec vb.st 1
  rw [hf] at hf'; simp only at hf'
  obtain ⟨hnd, hlsl, hrange, hn₂, hr₂, hrC₂⟩ := hf'
  obtain ⟨l₀, rfl⟩ : ∃ l₀, ls = [l₀] := by
    match ls, hlsl with
    | [l₀], _ => exact ⟨l₀, rfl⟩
  have hl₀ := hrange l₀ (List.mem_singleton_self _)
  obtain ⟨hst, hra, hrb, hrun2⟩ := ExprRes.seq W₀ R C prog hW hctxb (fun _ _ _ _ _ _ h => h) hA hB
  have hst₂ : StOK vb.st st₂ := ⟨by omega, hr₂, hrC₂⟩
  rw [ha'] at hra; rw [hb'] at hrb
  have hra' := hra a' (List.mem_singleton_self _)
  have hrb' := hrb b' (List.mem_singleton_self _)
  have hpa := hA.2.1
  have hpb := hB.2.1
  rw [ha'] at hpa; rw [hb'] at hpb
  simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
  have hrs : ∀ e, readsIn ctx st.next vb.st.next e → readsIn ctx st.next st₂.next e :=
    readsIn_mono (Nat.le_refl _) (by omega)
  refine StmtRes.ofRun W₀ R C prog hd _ _ (hst.trans hst₂) ?_ ?_ hlen ?_
  · simp only [List.all_cons, List.all_nil, Bool.and_true]
    exact pureE_norm _ _ (by cases op <;> simp [absE, divSign, sgnMask, pureE, word, hpa, hpb])
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    refine readsIn_norm _ _ ?_
    have hv : readsIn ctx st.next st₂.next (.var l₀) := Or.inr ⟨Nat.le_trans hst.1 hl₀.1, by rw [hn₂]; exact hl₀.2⟩
    have hma : readsIn ctx st.next st₂.next (sgnMask a') := ⟨trivial, hrs a' hra', trivial⟩
    have hmb : readsIn ctx st.next st₂.next (sgnMask b') := ⟨trivial, hrs b' hrb', trivial⟩
    have hs : readsIn ctx st.next st₂.next (divSign op a' b') := by
      cases op <;> first | exact ⟨hma, hmb⟩ | exact hma
    exact ⟨⟨hv, hs⟩, hs⟩
  · intro env v hv
    obtain ⟨hne, hw⟩ := hval env v hv
    obtain ⟨Nb, hrun2⟩ := hrun2 env
    refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hrun2 fr s₀ hc hfree
    rw [ha'] at hwa; rw [hb'] at hwb
    simp only [List.map, List.cons.injEq, and_true] at hwa hwb
    obtain ⟨n, hn⟩ := hrun _ _ s₁.mem hne
    have hinv := invoke_of_run prog n name _ s₁ _ _ hn
    have hargs : [absE a' (sgnMask a'), absE b' (sgnMask b')].map (pval s₁.loc) =
        [absWord (wa env) (maskWord (wa env)), absWord (wb env) (maskWord (wb env))] := by
      simp [pval_absE, pval_sgnMask, hwa, hwb]
    rw [← hargs] at hinv
    have hexec := exec_call prog n [l₀] name [absE a' (sgnMask a'), absE b' (sgnMask b')]
      (by simp [absE, sgnMask, pureE, word, hpa, hpb]) s₁ _ _ hinv
    obtain ⟨hm, hout, hmap⟩ := setLocs_spec [l₀] [f (absWord (wa env) (maskWord (wa env)))
      (absWord (wb env) (maskWord (wb env)))] { mem := s₁.mem, loc := s₁.loc } hnd rfl
    have hfrm : ∀ e, readsIn ctx st.next vb.st.next e →
        pval (L.St.setLocs { mem := s₁.mem, loc := s₁.loc } [l₀] [f (absWord (wa env) (maskWord (wa env)))
          (absWord (wb env) (maskWord (wb env)))]).loc e = pval s₁.loc e := fun e he =>
      pval_frame ctx st.next vb.st.next s₁.loc _
        (fun ls' hls' x hx => hout x (fun hxl => by
          simp only [List.mem_singleton] at hxl; subst hxl
          have := hctxb ls' hls' _ hx; have := hst.1; omega))
        (fun x _ hx2 => hout x (fun hxl => by simp only [List.mem_singleton] at hxl; subst hxl; omega)) e he
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
    refine ⟨_, RunsTo.append hrun₁ (RunsTo.cons ⟨n + 1, hexec⟩ (RunsTo.nil _ _)),
      ⟨by rw [hm]; exact hfr₁.1, by rw [hm]; exact hfr₁.2.1, fun x hx => ?_⟩, ?_⟩
    · exact (hout x (fun hxl => by
        simp only [List.mem_singleton] at hxl; subst hxl; have := hst.1; omega)).trans (hfr₁.2.2 x hx)
    · simp only [List.map_cons, List.map_nil, List.head!_cons, pval_norm, pval_absE, pval_divSign, pval, hmap,
        hfrm a' hra', hfrm b' hrb', hwa, hwb, hm]
      exact hw fr _

/-! ### The cases proven apart -/

include hplat hW hal in
theorem lift_case {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx}
    (hctxb : CtxBelow ctx st.next) {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)}
    (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N)) (τ : Ty N) (h₁ : _) (h₂ : _)
    (args : IExprs N F G (W₀.instW R C).env Γ inputs) (hlv : ∀ i ∈ args.fvs, lv i) (hstd : args.std) (hcal : args.callees W₀ R C prog)
    (hdp : ∀ ls, d = .locals ls → τ.plain) (ss : List L.Stmt) (st' : St N)
    {out : Out} (h : stmt summ st ctx [] d (.call (.prim .lift) targs cargs inputs τ h₁ h₂ args) = .ok (ss, st', out))
    (hl : layout st.resolve (Ty.result τ).value = .ok l) :
    StmtRes W₀ R C prog st ctx lv d ss st' l (Stmt.call (.prim .lift) targs cargs inputs τ h₁ h₂ args).execU := by
  simp only [Ty.value] at hl
  simp only [stmt, inPlaceArgs_nil, callOut_prim, Bind.bind, Except.bind] at h
  split at h
  · cases h
  rename_i u hsig
  obtain ⟨hpt, hins, hpins, hpo, hout⟩ := checkSig_ok st _ _ _ _ _ hsig
  split at h
  · cases h
  rename_i ls₀ hls₀
  split at h
  · cases h
  rename_i as has
  simp only [CompileL.call, Pure.pure, Except.pure] at h
  cases h
  rw [resolveArgs_eq st R C hres hresC] at hins hout
  rw [hres] at hins hls₀ hout
  cases args with
  | nil => simp at hins
  | @cons α tys₀ a args =>
  cases args with
  | cons _ _ => simp at hins
  | nil =>
  simp only [FunRef.sig, FunRef.def, Prim.def, List.map_cons, List.map_nil, List.cons.injEq, and_true,
    subst] at hins hout
  simp only [Ty.result.injEq] at hout
  have hατ : subst R C α = subst R C τ := hins.trans hout.symm
  have hpα : α.plain := hpins 0 (by simp)
  have hpτ : τ.plain := hpo
  have hla : layoutAt (layoutF (maxDepth - 1)) (subst R C α) = .ok l := by
    rw [hατ, ← layout_eq R C st hres]; exact hl
  have hls : layoutsAt (layoutF (maxDepth - 1)) (substs R C [α]) = .ok [l] := by
    simp only [substs, layoutsAt, hla, Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp only [IExprs.std] at hstd
  simp only [IExprs.callees] at hcal
  have hA := (expr_correct_aux W₀ R C prog hW hal hplat (sizeOf (IExprs.cons a .nil))).2.1 st hres hresC ctx hctxb lv
    (IExprs.cons a .nil) hlv (Nat.le_refl _) ⟨hstd.1, trivial⟩ ⟨hcal.1, trivial⟩ as has [l] hls
  refine StmtRes.ofExpr W₀ R C prog hd hA ?_ (fun ls hls m x ws hr => rep_len W₀ R C hres (hdp ls hls) hl hr)
  intro fr env x m ws hx hw
  rw [Stmt.execU_call] at hx
  have hατ' : α.denote (W₀.instW R C).env = τ.denote (W₀.instW R C).env := denote_eq_of_subst W₀ R C hατ
  have hA₁ : α.denote (W₀.instW R C).env = tyAt (Ty.argEnv (W₀.instW R C).env targs cargs).types 0 := by
    have := h₁
    simp only [Tys.denote, Tys.denoteD, Ty.denoteD, List.cons.injEq] at this
    exact this.1
  have hvx : HEq x (a.denote env) := lift_model h₁ (hA₁.symm.trans hατ') h₂ _ x hx _ hA₁ (a.denote env)
    (heq_of_eq (by simp only [IExprs.denote, Env.toHList]))
  simp only [RelEnv, IExprs.denote, RepEnvF] at hw
  obtain ⟨w₁, w₂, hr₁, rfl, rfl⟩ := hw
  rw [List.append_nil]
  exact (RepF_transport W₀ R C hpα hpτ hατ _ _ hvx.symm fr m l w₁).mp hr₁

include hplat hW hal in
theorem scalarBinop_case (hdiv : DivOK prog) {st : St N} (hres : st.resolve = subst R C)
    (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {d : Dest} {l : Layout}
    (hd : DestOK ctx st l d) {Γ : List (Ty N)} (op : ScalarBinop) (ty : ScalarTy)
    (a : IExpr N F G (W₀.instW R C).env Γ (.scalar ty)) (b : IExpr N F G (W₀.instW R C).env Γ (.scalar (op.rhsTy ty)))
    (hlv : ∀ i ∈ a.fvs ++ b.fvs, lv i) (hstd : a.std ∧ b.std) (hcal : a.callees W₀ R C prog ∧ b.callees W₀ R C prog)
    (ss : List L.Stmt) (st' : St N) {out : Out} (h : stmt summ st ctx [] d (.scalarBinop op ty a b) = .ok (ss, st', out))
    (hl : layout st.resolve (Ty.result (.scalar ty)).value = .ok l) :
    StmtRes W₀ R C prog st ctx lv d ss st' l (Stmt.scalarBinop op ty a b).execU := by
  simp only [Ty.value] at hl
  rw [layout_eq R C st hres] at hl
  by_cases hw : wide ty = true
  · -- a wide scalar: the operation on the limbs
    rw [show subst R C (Ty.scalar ty) = Ty.scalar ty from rfl, layoutAt_scalar_wide _ _ (by simpa [wide] using hw)] at hl
    cases hl
    simp only [stmt, Bind.bind, Except.bind, hw, ↓reduceIte] at h
    split at h
    · cases h
    rename_i hcr
    have hbr := check64_ok _ hcr
    split at h
    · cases h
    rename_i va hva
    have hA := expr_correct W₀ R C prog hW hal hplat st hres hresC ctx hctxb a (fun i hi => hlv i (by simp [hi])) hstd.1 hcal.1 va hva (.limbs 2)
      (layout_wide R C st hres ty hw)
    split at h
    · cases h
    rename_i vb hvb
    split at h
    · cases h
    rename_i vs hvs
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hlen : ∀ ls, d = .locals ls → ∀ m x ws,
        Rep (W₀.instW R C) m (.limbs 2) (Ty.result (.scalar ty)).value x ws → ws.length = (Layout.limbs 2).size :=
      fun _ _ m x ws h => by simp only [Ty.value, Rep_limbs] at h; subst h; simp [Layout.size]
    have hwA : ExprRes W₀ R C prog st ctx lv va (fun _ env _ ws => ws = limbsOf 2 (scalarNat ty (a.denote env))) :=
      ExprRes.congr W₀ R C prog hA (fun fr env m loc hw => by simpa only [Rel, RepF_limbs, Rep_limbs] using hw)
    -- the operation, on the values of the operands
    have hfin : ∀ (Q : WRel W₀ R C Γ) (hQ : Q.Mono)
        (hB : ExprRes W₀ R C prog va.st ctx lv vb Q)
        (hpv : va.vals.all pureE = true → vb.vals.all pureE = true → vs.all pureE = true)
        (hrv : (∀ e' ∈ va.vals, readsIn ctx st.next vb.st.next e') → (∀ e' ∈ vb.vals, readsIn ctx st.next vb.st.next e') →
          ∀ e' ∈ vs, readsIn ctx st.next vb.st.next e')
        (hsem : ∀ env v, Stmt.execU (Stmt.scalarBinop op ty a b) env = some v → ∀ (loc : L.Locals),
          va.vals.map (pval loc) = limbsOf 2 (scalarNat ty (a.denote env)) → ∀ fr m, Q fr env m (vb.vals.map (pval loc)) →
          vs.map (pval loc) = limbsOf 2 (scalarNat ty v)),
        StmtRes W₀ R C prog st ctx lv d (va.stmts ++ vb.stmts ++ yield d vs) vb.st (.limbs 2)
          (Stmt.scalarBinop op ty a b).execU := by
      intro Q hQ hB hpv hrv hsem
      have hseq := ExprRes.seq W₀ R C prog hW hctxb (fun _ _ _ _ _ _ h => h) hwA hB
      refine StmtRes.ofRun W₀ R C prog hd _ vs hseq.1 (hpv hA.2.1 hB.2.1) (hrv hseq.2.1 hseq.2.2.1) hlen
        (fun env v hv => ?_)
      obtain ⟨Nb, hseq'⟩ := hseq.2.2.2 env
      refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
      obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hseq' fr s₀ hc hfree
      refine ⟨s₁, hrun₁, hfr₁, ?_⟩
      simp only [Ty.value, RepF_limbs, Rep_limbs]
      exact hsem env v hv s₁.loc hwa fr s₁.mem hwb
    cases op with
    | add | sub | mul =>
      have hB := expr_correct W₀ R C prog hW hal hplat va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b (fun i hi => hlv i (by simp [hi]))
        hstd.2 hcal.2 vb hvb (.limbs 2) (layout_wide R C va.st (hA.1.res hres) ty hw)
      have hwB : ExprRes W₀ R C prog va.st ctx lv vb (fun _ env _ ws => ws = limbsOf 2 (scalarNat ty (b.denote env))) :=
        ExprRes.congr W₀ R C prog hB (fun fr env m loc hw => by simpa only [Rel, RepF_limbs, Rep_limbs] using hw)
      simp only [wideOp, Pure.pure, Except.pure, Except.ok.injEq] at hvs
      subst hvs
      refine hfin _ (fun _ _ _ _ _ _ h => h) hwB ?_ ?_ ?_
      · intro hpa hpb
        first
          | exact List.all_eq_true.mpr (addL_closed closed_pure _ _ _ (List.all_eq_true.mp hpa) (List.all_eq_true.mp hpb) rfl)
          | exact List.all_eq_true.mpr (subL_closed closed_pure _ _ (List.all_eq_true.mp hpa) (List.all_eq_true.mp hpb))
          | exact List.all_eq_true.mpr (mulL_closed closed_pure _ _ (List.all_eq_true.mp hpa) (List.all_eq_true.mp hpb))
      · intro hra hrb
        first
          | exact addL_closed (closed_reads _ _ _) _ _ _ hra hrb trivial
          | exact subL_closed (closed_reads _ _ _) _ _ hra hrb
          | exact mulL_closed (closed_reads _ _ _) _ _ hra hrb
      · intro env v hv loc hwa _ m hwb
        simp only [Stmt.execU] at hv
        first
          | (rw [pval_addL, hwa, hwb, pval_word]; exact (wide_add hplat ty hw _ _ v hv).symm)
          | (rw [pval_subL, hwa, hwb]; exact (wide_sub hplat ty hw _ _ v hv).symm)
          | (have hla : va.vals.length = 2 := by simpa using congrArg List.length hwa
             have hlb : vb.vals.length = 2 := by simpa using congrArg List.length hwb
             rw [pval_mulL loc _ _ hla hlb, hwa, hwb]; exact (wide_mul hplat ty hw _ _ v hv).symm)
    | div | rem => simp [wideOp] at hvs
    | shl r =>
      have hB := expr_correct W₀ R C prog hW hal hplat va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b (fun i hi => hlv i (by simp [hi]))
        hstd.2 hcal.2 vb hvb .word (by rw [layout_eq R C va.st (hA.1.res hres)]; exact layoutAt_scalar_ok _ _ hbr)
      have hwB : ExprRes W₀ R C prog va.st ctx lv vb (fun _ env _ ws => ws = [scalarWord r (b.denote env)]) :=
        ExprRes.congr W₀ R C prog hB (fun fr env m loc hw => by simpa only [Rel, RepF_scalar, Rep_scalar] using hw)
      generalize hbv : vb.vals = bvs at hvs
      rcases bvs with _ | ⟨e, _ | ⟨e', es⟩⟩
      · simp [wideOp] at hvs
      · cases e
        case const k =>
          simp only [wideOp] at hvs
          split at hvs
          · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hvs
            subst hvs
            refine hfin _ (fun _ _ _ _ _ _ h => h) hwB ?_ ?_ ?_
            · intro hpa _
              have hla := List.all_eq_true.mp hpa
              exact List.all_eq_true.mpr ((shiftL_closed closed_pure _ _ hla).1)
            · intro hra _
              exact (shiftL_closed (closed_reads _ _ _) _ _ hra).1
            · intro env v hv loc hwa _ m hwb
              simp only [Stmt.execU] at hv
              rw [hbv] at hwb
              simp only [List.map, pval, List.cons.injEq, and_true] at hwb
              have hla : va.vals.length = 2 := by simpa using congrArg List.length hwa
              obtain ⟨-, he⟩ := wide_shl hplat ty r hw hbr _ _ v hv
              rw [(pval_shiftL loc _ _ hla).1, hwa, he, ← hwb]
          · cases hvs
        all_goals simp [wideOp] at hvs
      · simp [wideOp] at hvs
    | shr r =>
      have hB := expr_correct W₀ R C prog hW hal hplat va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b (fun i hi => hlv i (by simp [hi]))
        hstd.2 hcal.2 vb hvb .word (by rw [layout_eq R C va.st (hA.1.res hres)]; exact layoutAt_scalar_ok _ _ hbr)
      have hwB : ExprRes W₀ R C prog va.st ctx lv vb (fun _ env _ ws => ws = [scalarWord r (b.denote env)]) :=
        ExprRes.congr W₀ R C prog hB (fun fr env m loc hw => by simpa only [Rel, RepF_scalar, Rep_scalar] using hw)
      generalize hbv : vb.vals = bvs at hvs
      rcases bvs with _ | ⟨e, _ | ⟨e', es⟩⟩
      · simp [wideOp] at hvs
      · cases e
        case const k =>
          simp only [wideOp] at hvs
          split at hvs
          · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hvs
            subst hvs
            refine hfin _ (fun _ _ _ _ _ _ h => h) hwB ?_ ?_ ?_
            · intro hpa _
              have hla := List.all_eq_true.mp hpa
              split
              · exact List.all_eq_true.mpr ((shiftL_closed closed_pure _ _ hla).2.2)
              · exact List.all_eq_true.mpr ((shiftL_closed closed_pure _ _ hla).2.1)
            · intro hra _
              split
              · exact (shiftL_closed (closed_reads _ _ _) _ _ hra).2.2
              · exact (shiftL_closed (closed_reads _ _ _) _ _ hra).2.1
            · intro env v hv loc hwa _ m hwb
              simp only [Stmt.execU] at hv
              rw [hbv] at hwb
              simp only [List.map, pval, List.cons.injEq, and_true] at hwb
              have hla : va.vals.length = 2 := by simpa using congrArg List.length hwa
              obtain ⟨-, he⟩ := wide_shr hplat ty r hw hbr _ _ v hv
              rw [he, ← hwb]
              split
              · rw [(pval_shiftL loc _ _ hla).2.2, hwa]
              · rw [(pval_shiftL loc _ _ hla).2.1, hwa]
          · cases hvs
        all_goals simp [wideOp] at hvs
      · simp [wideOp] at hvs
  · have hb₀ : bitsOf ty < 128 := not_wide ty (by simpa using hw)
    obtain ⟨rfl, _⟩ := layoutAt_scalar _ _ _ hl hb₀
    simp only [Bool.not_eq_true] at hw
    simp only [stmt, Bind.bind, Except.bind, hw, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i hc
      have hb := check64_ok _ hc
      split at h
      · cases h
      · rename_i hcr
        have hbr := check64_ok _ hcr
        split at h
        · cases h
        · rename_i va hva
          have hA := expr_correct W₀ R C prog hW hal hplat st hres hresC ctx hctxb a (fun i hi => hlv i (by simp [hi])) hstd.1 hcal.1 va hva .word
            (by rw [layout_eq R C st hres]; exact layoutAt_scalar_ok _ _ hb)
          split at h
          · cases h
          · rename_i vb hvb
            have hB := expr_correct W₀ R C prog hW hal hplat va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b (fun i hi => hlv i (by simp [hi]))
              hstd.2 hcal.2 vb hvb .word (by rw [layout_eq R C va.st (hA.1.res hres)]; exact layoutAt_scalar_ok _ _ hbr)
            split at h
            · cases h
            · rename_i r hr
              obtain ⟨a', b', st₁, ss₁⟩ := r
              obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
              have hwA : ExprRes W₀ R C prog st ctx lv va (fun _ env _ ws => ws = [scalarWord ty (a.denote env)]) :=
                ExprRes.congr W₀ R C prog hA (fun fr env m loc hw => by simpa only [Rel, RepF_scalar, Rep_scalar] using hw)
              have hwB : ExprRes W₀ R C prog va.st ctx lv vb (fun _ env _ ws => ws = [scalarWord (op.rhsTy ty) (b.denote env)]) :=
                ExprRes.congr W₀ R C prog hB (fun fr env m loc hw => by simpa only [Rel, RepF_scalar, Rep_scalar] using hw)
              have hlen : ∀ ls, d = .locals ls → ∀ m x ws,
                  Rep (W₀.instW R C) m Layout.word (Ty.result (.scalar ty)).value x ws → ws.length = Layout.word.size :=
                fun _ _ m x ws h => by simp only [Ty.value, Rep_scalar] at h; subst h; rfl
              have hseq := ExprRes.seq W₀ R C prog hW hctxb (fun _ _ _ _ _ _ h => h) hwA hwB
              have hvals : ∀ env, ∃ Nb, ∀ (fr : Nat → Prop) (s : L.St), CtxRel (W₀.instW R C) st.resolve ctx lv fr env s →
                  Nb ≤ free s.mem →
                  ∃ s₁, RunsTo prog (va.stmts ++ vb.stmts) s .normal s₁ ∧ Frame st.next Nb s s₁ ∧
                    pval s₁.loc a' = scalarWord ty (a.denote env) ∧
                    pval s₁.loc b' = scalarWord (op.rhsTy ty) (b.denote env) := by
                intro env
                obtain ⟨Nb, hseq'⟩ := hseq.2.2.2 env
                refine ⟨Nb, fun fr s hc hfree => ?_⟩
                obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hseq' fr s hc hfree
                rw [ha'] at hwa; rw [hb'] at hwb
                simp only [List.map, List.cons.injEq, and_true] at hwa hwb
                exact ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩
              have hst := hseq.1
              have hra : readsIn ctx st.next vb.st.next a' := by
                have := hseq.2.1; rw [ha'] at this; exact this a' (List.mem_singleton_self _)
              have hrb : readsIn ctx st.next vb.st.next b' := by
                have := hseq.2.2.1; rw [hb'] at this; exact this b' (List.mem_singleton_self _)
              have hpa : pureE a' = true := by have := hA.2.1; rw [ha'] at this; simpa using this
              have hpb : pureE b' = true := by have := hB.2.1; rw [hb'] at this; simpa using this
              have h128 : ¬ (bitsOf ty ≥ 128) := by omega
              cases op with
              | add =>
                simp only [divCall, scalarOp, eq_false h128, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                refine StmtRes.ofRun W₀ R C prog hd _ [norm ty (.bin .add a' b')] hst
                  (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact pureE_norm _ _ (by simp [pureE, hpa, hpb]))
                  (mem_single (readsIn_norm _ _ (readsIn_bin _ _ _ hra hrb))) hlen (fun env v hv => ?_)
                obtain ⟨Nb, hvals'⟩ := hvals env
                refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
                obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hvals' fr s₀ hc hfree
                refine ⟨s₁, hrun₁, hfr₁, ?_⟩
                simp only [Stmt.execU] at hv
                simp only [List.map, pval_norm, pval, L.BinOp.eval, hwa, hwb]
                simp only [Ty.value, RepF_scalar, Rep_scalar]
                rw [← scalarWord_add hplat ty hb, hv]; rfl
              | sub =>
                simp only [divCall, scalarOp, eq_false h128, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                refine StmtRes.ofRun W₀ R C prog hd _ [norm ty (.bin .sub a' b')] hst
                  (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact pureE_norm _ _ (by simp [pureE, hpa, hpb]))
                  (mem_single (readsIn_norm _ _ (readsIn_bin _ _ _ hra hrb))) hlen (fun env v hv => ?_)
                obtain ⟨Nb, hvals'⟩ := hvals env
                refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
                obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hvals' fr s₀ hc hfree
                refine ⟨s₁, hrun₁, hfr₁, ?_⟩
                simp only [Stmt.execU] at hv
                simp only [List.map, pval_norm, pval, L.BinOp.eval, hwa, hwb]
                simp only [Ty.value, RepF_scalar, Rep_scalar]
                rw [← scalarWord_sub hplat ty hb, hv]; rfl
              | mul =>
                simp only [divCall, scalarOp, eq_false h128, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                refine StmtRes.ofRun W₀ R C prog hd _ [norm ty (.bin .mul a' b')] hst
                  (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact pureE_norm _ _ (by simp [pureE, hpa, hpb]))
                  (mem_single (readsIn_norm _ _ (readsIn_bin _ _ _ hra hrb))) hlen (fun env v hv => ?_)
                obtain ⟨Nb, hvals'⟩ := hvals env
                refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
                obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hvals' fr s₀ hc hfree
                refine ⟨s₁, hrun₁, hfr₁, ?_⟩
                simp only [Stmt.execU] at hv
                simp only [List.map, pval_norm, pval, L.BinOp.eval, hwa, hwb]
                simp only [Ty.value, RepF_scalar, Rep_scalar]
                rw [← scalarWord_mul hplat ty hb, hv]; rfl
              | div =>
                simp only [divCall] at h
                cases ty with
                | i t =>
                  -- the signed division (phase L.5)
                  simp only [isSigned, ↓reduceIte, callTo, Pure.pure, Except.pure] at h
                  generalize hf : fresh vb.st 1 = q at h
                  obtain ⟨ls, st₂⟩ := q
                  simp only at h
                  cases h
                  refine StmtRes.divcallS W₀ R C prog hW hctxb hd hwA hwB ha' hb' "__udiv64" (· / ·) hdiv.1 .div (.i t) hf
                    ?_ hlen
                  intro env v hv
                  simp only [Stmt.execU] at hv
                  obtain ⟨hne, hw⟩ := scalarWord_sdiv hplat t hb _ _ v hv
                  exact ⟨hne, fun _ m => by simp only [Ty.value, RepF_scalar, Rep_scalar]; rw [hw]; rfl⟩
                | u t =>
                  simp only [isSigned, Bool.false_eq_true, ↓reduceIte, callTo, Pure.pure, Except.pure] at h
                  generalize hf : fresh vb.st 1 = q at h
                  obtain ⟨ls, st₂⟩ := q
                  simp only at h
                  cases h
                  refine StmtRes.divcall W₀ R C prog hW hctxb hd hwA hwB ha' hb' "__udiv64" (· / ·) hdiv.1 hf ?_ hlen
                  intro env v hv
                  simp only [Stmt.execU] at hv
                  obtain ⟨hne, hw⟩ := scalarWord_div hplat t hb _ _ v hv
                  exact ⟨hne, fun _ m => by simp only [Ty.value, RepF_scalar, Rep_scalar]; rw [hw]⟩
              | rem =>
                simp only [divCall] at h
                cases ty with
                | i t =>
                  -- the signed division (phase L.5)
                  simp only [isSigned, ↓reduceIte, callTo, Pure.pure, Except.pure] at h
                  generalize hf : fresh vb.st 1 = q at h
                  obtain ⟨ls, st₂⟩ := q
                  simp only at h
                  cases h
                  refine StmtRes.divcallS W₀ R C prog hW hctxb hd hwA hwB ha' hb' "__urem64" (· % ·) hdiv.2 .rem (.i t) hf
                    ?_ hlen
                  intro env v hv
                  simp only [Stmt.execU] at hv
                  obtain ⟨hne, hw⟩ := scalarWord_srem hplat t hb _ _ v hv
                  exact ⟨hne, fun _ m => by simp only [Ty.value, RepF_scalar, Rep_scalar]; rw [hw]; rfl⟩
                | u t =>
                  simp only [isSigned, Bool.false_eq_true, ↓reduceIte, callTo, Pure.pure, Except.pure] at h
                  generalize hf : fresh vb.st 1 = q at h
                  obtain ⟨ls, st₂⟩ := q
                  simp only at h
                  cases h
                  refine StmtRes.divcall W₀ R C prog hW hctxb hd hwA hwB ha' hb' "__urem64" (· % ·) hdiv.2 hf ?_ hlen
                  intro env v hv
                  simp only [Stmt.execU] at hv
                  obtain ⟨hne, hw⟩ := scalarWord_rem hplat t hb _ _ v hv
                  exact ⟨hne, fun _ m => by simp only [Ty.value, RepF_scalar, Rep_scalar]; rw [hw]⟩
              | shl rhs =>
                simp only [divCall, scalarOp, eq_false h128, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                refine StmtRes.ofRun W₀ R C prog hd _ [norm ty (.bin .shl a' b')] hst
                  (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact pureE_norm _ _ (by simp [pureE, hpa, hpb]))
                  (mem_single (readsIn_norm _ _ (readsIn_bin _ _ _ hra hrb))) hlen (fun env v hv => ?_)
                obtain ⟨Nb, hvals'⟩ := hvals env
                refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
                obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hvals' fr s₀ hc hfree
                refine ⟨s₁, hrun₁, hfr₁, ?_⟩
                simp only [Stmt.execU] at hv
                simp only [List.map, pval_norm, pval, L.BinOp.eval, hwa, hwb]
                simp only [Ty.value, RepF_scalar, Rep_scalar]
                rw [scalarWord_shl hplat ty rhs hb hbr _ _ v hv]
              | shr rhs =>
                simp only [divCall, scalarOp, eq_false h128, ↓reduceIte] at h
                cases ty with
                | u t =>
                  simp only [isSigned, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
                  cases h
                  refine StmtRes.ofRun W₀ R C prog hd _ [.bin .shr a' b'] hst
                    (by simp [pureE, hpa, hpb]) (mem_single (readsIn_bin _ _ _ hra hrb)) hlen (fun env v hv => ?_)
                  obtain ⟨Nb, hvals'⟩ := hvals env
                  refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
                  obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hvals' fr s₀ hc hfree
                  refine ⟨s₁, hrun₁, hfr₁, ?_⟩
                  simp only [Stmt.execU] at hv
                  simp only [List.map, pval, L.BinOp.eval, hwa, hwb]
                  simp only [Ty.value, RepF_scalar, Rep_scalar]
                  rw [scalarWord_shr_u hplat t rhs hb hbr _ _ v hv]
                | i t =>
                  simp only [isSigned, ↓reduceIte, Pure.pure, Except.pure] at h
                  cases h
                  refine StmtRes.ofRun W₀ R C prog hd _
                    [.bin .sub (.bin .shr (.bin .add a' (word (2 ^ 63))) b') (.bin .shr (word (2 ^ 63)) b')] hst
                    (by simp [pureE, pureE_word, hpa, hpb])
                    (mem_single (readsIn_bin _ _ _ (readsIn_bin _ _ _ (readsIn_bin _ _ _ hra (readsIn_word _ _ _ _)) hrb)
                      (readsIn_bin _ _ _ (readsIn_word _ _ _ _) hrb))) hlen (fun env v hv => ?_)
                  obtain ⟨Nb, hvals'⟩ := hvals env
                  refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
                  obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hvals' fr s₀ hc hfree
                  refine ⟨s₁, hrun₁, hfr₁, ?_⟩
                  simp only [Stmt.execU] at hv
                  simp only [List.map, pval, L.BinOp.eval, pval_word, hwa, hwb]
                  simp only [Ty.value, RepF_scalar, Rep_scalar]
                  rw [scalarWord_shr_i hplat t rhs hb hbr _ _ v hv]


include hplat hW hal in
theorem neg_case {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx}
    (hctxb : CtxBelow ctx st.next) {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)}
    (ty : IScalarTy) (a : IExpr N F G (W₀.instW R C).env Γ (.scalar (.i ty)))
    (hlv : ∀ i ∈ a.fvs, lv i) (hstd : a.std) (hcal : a.callees W₀ R C prog)
    (ss : List L.Stmt) (st' : St N) {out : Out} (h : stmt summ st ctx [] d (.neg ty a) = .ok (ss, st', out))
    (hl : layout st.resolve (Ty.result (.scalar (.i ty))).value = .ok l) :
    StmtRes W₀ R C prog st ctx lv d ss st' l (Stmt.neg ty a).execU := by
  simp only [Ty.value] at hl
  rw [layout_eq R C st hres] at hl
  by_cases hw : wide (.i ty) = true
  · -- a wide scalar: `0 - x` on the limbs
    rw [show subst R C (Ty.scalar (.i ty)) = Ty.scalar (.i ty) from rfl,
      layoutAt_scalar_wide _ _ (by simpa [wide] using hw)] at hl
    cases hl
    simp only [stmt, Bind.bind, Except.bind, hw, ↓reduceIte] at h
    split at h
    · cases h
    rename_i va hva
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hA := expr_correct W₀ R C prog hW hal hplat st hres hresC ctx hctxb a (fun i hi => hlv i (by simp [hi])) hstd hcal va hva (.limbs 2)
      (layout_wide R C st hres _ hw)
    refine StmtRes.ofRun W₀ R C prog hd va.stmts _ hA.1
      (List.all_eq_true.mpr (subL_closed closed_pure _ _ (litL_closed closed_pure 2 0) (List.all_eq_true.mp hA.2.1)))
      (subL_closed (closed_reads _ _ _) _ _ (litL_closed (closed_reads _ _ _) 2 0) hA.2.2.1)
      (fun _ _ m x ws h => by simp only [Ty.value, Rep_limbs] at h; subst h; simp [Layout.size])
      (fun env v hv => ?_)
    obtain ⟨Nb, hrunA⟩ := hA.2.2.2 env
    refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw'⟩ := hrunA fr s₀ hc hfree
    simp only [Rel, RepF_limbs, Rep_limbs] at hw'
    refine ⟨s₁, hrun₁, hfr₁, ?_⟩
    simp only [Stmt.execU] at hv
    simp only [Ty.value, RepF_limbs, Rep_limbs]
    rw [pval_subL, pval_litL, hw']
    exact (wide_neg hplat ty hw _ v hv).symm
  have hb₀ : bitsOf (.i ty) < 128 := not_wide _ (by simpa using hw)
  obtain ⟨rfl, _⟩ := layoutAt_scalar _ _ _ hl hb₀
  simp only [Bool.not_eq_true] at hw
  simp only [stmt, Bind.bind, Except.bind, hw, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · rename_i hc
    have hb := check64_ok _ hc
    split at h
    · cases h
    · rename_i va hva
      have hA := expr_correct W₀ R C prog hW hal hplat st hres hresC ctx hctxb a (fun i hi => hlv i (by simp [hi])) hstd hcal va hva .word
        (by rw [layout_eq R C st hres]; exact layoutAt_scalar_ok _ _ hb)
      split at h
      · cases h
      · rename_i r hr
        obtain ⟨a', st₁, ss₁⟩ := r
        obtain ⟨ha', rfl, rfl⟩ := one_ok va a' st₁ ss₁ hr
        simp only [Pure.pure, Except.pure] at h
        cases h
        have hpa : pureE a' = true := by have := hA.2.1; rw [ha'] at this; simpa using this
        have hra : readsIn ctx st.next va.st.next a' := by
          have := hA.2.2.1; rw [ha'] at this; exact this a' (List.mem_singleton_self _)
        refine StmtRes.ofRun W₀ R C prog hd va.stmts [norm (.i ty) (.bin .sub (word 0) a')] hA.1
          (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact pureE_norm _ _ (by simp [pureE, pureE_word, hpa]))
          (mem_single (readsIn_norm _ _ (readsIn_bin _ _ _ (readsIn_word _ _ _ _) hra)))
          (fun _ _ m x ws h => by simp only [Ty.value, Rep_scalar] at h; subst h; rfl) (fun env v hv => ?_)
        obtain ⟨Nb, hrunA⟩ := hA.2.2.2 env
        refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
        obtain ⟨s₁, hrun₁, hfr₁, hw⟩ := hrunA fr s₀ hc hfree
        rw [ha'] at hw
        simp only [Rel, RepF_scalar, Rep_scalar, List.map, List.cons.injEq, and_true] at hw
        refine ⟨s₁, hrun₁, hfr₁, ?_⟩
        simp only [Stmt.execU] at hv
        simp only [List.map, pval_norm, pval, L.BinOp.eval, pval_word, hw]
        simp only [Ty.value, RepF_scalar, Rep_scalar]
        rw [scalarWord_neg hplat ty hb _ v hv]


/-! ### The switch -/

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem heq_eqRec_alts {L L' : List (List Type)} {A : Type} (h : L = L') (E : Alts L A) : HEq (h ▸ E) E := by
  subst h; rfl

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem get_heq {A : Type} {L L' : List (List Type)} (h : L = L') (E : Alts L A) (E' : Alts L' A) (hE : HEq E E')
    (k : Nat) (hk : k < L.length) (hk' : k < L'.length) : HEq (Alts.get L k hk E) (Alts.get L' k hk' E') := by
  subst h; cases hE; rfl

include hplat hW hal in
theorem switch_case {n : Nat} (ihb : BranchesP (F := F) (G := G) W₀ R C prog summ n) {st : St N} (hres : st.resolve = subst R C)
    (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {d : Dest} {l : Layout}
    (hd : DestOK ctx st l d) {Γ : List (Ty N)} {τ : Ty N} (hdp : ∀ ls, d = .locals ls → τ.value.plain)
    (T : TypeRef N) [inst : ElimFn N T]
    (targs : List (Ty N)) (cargs : List CArg) (shape : List (List (Ty N))) (hs : _)
    (scrut : IExpr N F G (W₀.instW R C).env Γ (.adt T targs cargs))
    (brs : SBranches N F G (W₀.instW R C).env Γ shape τ) (hsz : sizeOf brs ≤ n)
    (hlv : ∀ i ∈ scrut.fvs ++ brs.fvs, lv i) (hstd : scrut.std ∧ brs.std) (hcal : scrut.callees W₀ R C prog ∧ brs.callees W₀ R C prog summ)
    (ss : List L.Stmt) (st' : St N) {out : Out} (h : stmt summ st ctx [] d (.switch T targs cargs shape hs scrut brs) = .ok (ss, st', out))
    (hl : layout st.resolve τ.value = .ok l) :
    StmtRes W₀ R C prog st ctx lv d ss st' l (Stmt.switch T targs cargs shape hs scrut brs).execU := by
  simp only [stmt, Bind.bind, Except.bind] at h
  split at h
  · cases h
  rename_i u hshape
  split at h
  · cases h
  rename_i r hadt
  obtain ⟨tagged, vs⟩ := r
  obtain ⟨hpt, hlay⟩ := adtLayout_ok _ _ _ _ _ _ hadt
  split at h
  · cases h
  rename_i v hv
  have hA := expr_correct W₀ R C prog hW hal hplat st hres hresC ctx hctxb scrut (fun i hi => hlv i (by simp [hi])) hstd.1 hcal.1 v hv _ hlay
  rw [materialize_eq] at h
  generalize hf : fresh v.st v.vals.length = q at h
  obtain ⟨ls, st₁⟩ := q
  simp only at h
  have hf' := fresh_spec v.st v.vals.length
  rw [hf] at hf'; simp only at hf'
  obtain ⟨hnd, hlsl, hrange, hn₁, hr₁, hrC₁⟩ := hf'
  have hst₁ : StOK v.st st₁ := ⟨by omega, hr₁, hrC₁⟩
  have hst₁' := hA.1.trans hst₁
  split at h
  · cases h
  rename_i r hbr
  obtain ⟨sb, st₂, _⟩ := r
  simp only [Pure.pure, Except.pure] at h
  cases h
  -- the layout of the scrutinee
  have hlay' := hlay
  rw [layout_eq R C st hres] at hlay'
  simp only [subst] at hlay'
  rcases layoutAt_adt _ _ _ _ _ hlay' with ⟨_, _, -, -, -, -, he⟩ | ⟨_, _, -, -, -, -, he⟩ |
    ⟨-, -, hvpl, -, vs', he, hvs⟩
  · cases he
  · cases he
  simp only [Layout.adt.injEq] at he
  obtain ⟨htg, rfl⟩ := he
  have hvlen := mapE_length _ _ _ hvs
  -- the shape
  obtain ⟨hsl, hbound, hshk⟩ := checkShape_ok R C hres hresC T targs cargs shape 0 hshape
  simp only [Nat.zero_add] at hsl hshk
  -- the branches
  have hls_below : ∀ x ∈ ls, x < st₁.next := fun x hx => by have := (hrange x hx).2; omega
  have hd₁ : DestOK (ls :: ctx) st₁ l d := by
    cases d with
    | locals ls₀ =>
      obtain ⟨hnd₀, hlen₀, hls₀⟩ := hd
      refine ⟨hnd₀, hlen₀, fun x hx => ⟨by have := (hls₀ x hx).1; have := hst₁'.1; omega,
        fun ls' hls' hxl => ?_⟩⟩
      simp only [List.mem_cons] at hls'
      rcases hls' with rfl | hls'
      · have := (hrange x hxl).1; have := (hls₀ x hx).1; have := hA.1.1; omega
      · exact (hls₀ x hx).2 ls' hls' hxl
    | _ => trivial
  have hB := ihb st₁ (hst₁'.res hres) (hst₁'.resC hresC) ctx (hctxb.mono hst₁'.1) d l ls hd₁ hls_below lv brs
    (fun i hi => hlv i (by simp [hi])) hsz hdp
    hstd.2 hcal.2 tagged vs 0 (by omega) (fun ht => by rw [htg] at ht; simp at ht; omega) sb st' _ hbr
    (by rw [hst₁'.2.1]; exact hl)
  refine ⟨hst₁'.trans hB.1, fun env r hr => ?_⟩
  simp only [Stmt.execU] at hr
  obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
  obtain ⟨NA, hrunA⟩ := hrunA env
  by_cases hex : ∃ (k : Nat) (hk : k < (TypeRef.variants T).length)
      (fs : HList (Tys.denote (Ty.argEnv (W₀.instW R C).env targs cargs) ((TypeRef.variants T).getD k []))),
      Canon T (Ty.argEnv (W₀.instW R C).env targs cargs) (scrut.denote env) k hk fs
  swap
  · -- without a canonical form, no state represents the scrutinee
    refine ⟨NA, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, -, -, hw₁⟩ := hrunA fr s₀ hc hfree
    simp only [Rel] at hw₁
    have hw₁ := hw₁.1
    rw [Rep_adt] at hw₁
    obtain ⟨k, hk, fs, wf, hcan, -⟩ := hw₁
    exact absurd ⟨k, hk, fs, hcan⟩ hex
  obtain ⟨k, hk, fs, hcan⟩ := hex
  -- the branch of the variant, on its fields
  rw [Canon_elim T _ _ k hk fs hcan] at hr
  have hk₀ : k < shape.length := by omega
  have hT : Tys.denote (W₀.instW R C).env (shape.getD k []) =
      Tys.denote (Ty.argEnv (W₀.instW R C).env targs cargs) ((TypeRef.variants T).getD k []) := by
    rw [← getD_map_tys, ← getD_map_tys, hs]
  let xs₀ : HList (Tys.denote (W₀.instW R C).env (shape.getD k [])) := cast (congrArg HList hT).symm fs
  have hxs₀ : HEq xs₀ fs := cast_heq _ _
  have hv₀ : Fn.apply (Alts.getV (W₀.instW R C).env shape k hk₀ (brs.execU env)) xs₀ = some r := by
    rw [← hr]
    refine apply_heq hT ?_ hxs₀
    refine (get_getV _ shape k (by simpa using hk₀) hk₀ _).symm.trans ?_
    refine (get_heq hs _ _ (heq_eqRec_alts hs _).symm k (by simpa using hk₀) (by simpa using hk)).trans ?_
    exact get_getV _ (TypeRef.variants T) k (by simpa using hk) hk _
  obtain ⟨NBk, hBk⟩ := hB.2 k hk₀ xs₀ env r hv₀
  refine ⟨NA + NBk, fun fr s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc (by omega)
  obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog ls v.vals hlsl hnd hpA s₁
    (fun loc hloc e' he' => pval_frame ctx _ _ s₁.loc loc
      (fun ls' hls' x hx => hloc x (fun hxl => by
        have := hctxb ls' hls' x hx; have := (hrange x hxl).1; have := hsA.1; omega))
      (fun x _ hx2 => hloc x (fun hxl => by have := (hrange x hxl).1; omega)) e' (hrA e' he'))
  have hfr₂ : Frame st.next NA s₀ s₂ := ⟨hm₂ ▸ hfr₁.1, hm₂ ▸ hfr₁.2.1, fun x hx =>
    (hout₂ x (fun hxl => by have := (hrange x hxl).1; have := hsA.1; omega)).trans (hfr₁.2.2 x hx)⟩
  have hc₂ : CtxRel (W₀.instW R C) st₁.resolve ctx lv fr env s₂ := by
    rw [hst₁'.2.1]; exact CtxRel_frame W₀ R C hW hctxb hfr₂ hc
  refine DestResW.after prog (RunsTo.append hrun₁ hrun₂) hfr₂ (DestResW.mono prog hst₁'.1 ?_)
  -- the words of the scrutinee, in its locals
  simp only [Rel] at hw₁
  rw [← hmap₂, ← hm₂] at hw₁
  have hw₁F := hw₁
  have hw₁ := hw₁.1
  rw [Rep_adt] at hw₁
  obtain ⟨k', hk', fs', wf, hcan', hfields, hws⟩ := hw₁
  obtain ⟨rfl, hfs⟩ := Canon_unique T _ _ hcan' hcan
  have hk'' : k' < vs.length := by omega
  have hvsk : mapE (fun φ => layoutF (maxDepth - 1) (subst (substs R C targs) (cargs.map (substCArg C)) φ))
      ((TypeRef.variants T).getD k' []) = .ok (vs.getD k' []) := by
    rw [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ hk'']
    exact mapE_ok_getElem _ _ _ hvs k' hk' hk''
  obtain ⟨hlenk, hkj⟩ := hshk k' hk₀
  have hclo : FBelow (W₀.instW R C) (fun l' t m' y ws' =>
      if _ : sizeOf l' < sizeOf vs then Rep (W₀.instW R C) m' l' t y ws' else False) (sizeOf (vs.getD k' [])) := by
    intro l' t m' y ws' hl'
    have hlt : sizeOf l' < sizeOf vs := by
      have := List.sizeOf_lt_of_mem (List.getElem_mem hk'')
      rw [List.getD_eq_getElem _ _ hk''] at hl'; omega
    simp only [hlt, ↓reduceDIte]
  have hΔpl : Tys.plainB ((TypeRef.variants T).getD k' []) = true := by
    rw [List.getD_eq_getElem _ _ hk']
    exact List.all_eq_true.mp hvpl _ (List.getElem_mem hk')
  have hfpl : Tys.plainB (shape.getD k' []) = true :=
    plainB_of_getElem _ (fun j hj => (hkj j hj (by rw [← hlenk]; exact hj)).1)
  have hrenv := (RepFields_ctor W₀ R C hres targs cargs hpt _ (vs.getD k' []) (shape.getD k' [])
    ((TypeRef.variants T).getD k' []) hlenk (fun j hj hj' => hkj j hj hj') hΔpl hclo (Env.ofHList _ xs₀) fs'
    (by rw [Env.toHList_ofHList]; exact hxs₀.trans hfs.symm) s₂.mem wf).mp hfields
  have hvk : (vs.getD k' []).length = ((TypeRef.variants T).getD k' []).length := mapE_length _ _ _ hvsk
  have hoff : (variantOffset tagged vs k').1 =
      ((if tagged then [UInt64.ofNat k'] else []) ++ zeros (Layout.sizess (vs.take k'))).length := by
    simp only [variantOffset, List.length_append, zeros, List.length_replicate, Layout.sizess_eq]
    cases tagged <;> simp
  have hcf : CtxRel (W₀.instW R C) st₁.resolve
      (fieldLocals ls (variantOffset tagged vs (0 + k')).1 (variantOffset tagged vs (0 + k')).2) (fun _ => True) fr
      (Env.ofHList (shape.getD k' []) xs₀) s₂ := by
    rw [Nat.zero_add, hst₁'.2.1]
    have hlsk := layoutsAt_of_checked R C hres targs cargs _ _ _ hlenk (fun j hj hj' => (hkj j hj hj').2) hvsk
    -- the fields, within the scrutinee
    have hvlenT := layoutAt_adt_len _ _ _ _ _ _ hlay'
    exact CtxRel_fields W₀ R C hres (shape.getD k' []) (vs.getD k' []) _ ls _ _ wf
      (zeros (Layout.sizess (vs.drop (k' + 1)))) s₂ hc₂.1 hc₂.below hfpl hlsk hoff.symm hrenv
      (fun a ha hf => (hw₁F.2 (by simpa [Ty.plain, Ty.plainB] using hpt)).2 a ha (by
        rw [hws, fpW_adt_words s₂.mem tagged vs k' hk'' (by omega)
          (fun ht => by rw [htg] at ht; simp at ht; omega) wf (hrenv.length_inst W₀ R C hfpl hlsk)]
        exact hf)) hws
  have htag : tagged = true → s₂.loc ls.head! = UInt64.ofNat (0 + k') := by
    intro ht
    simp only [ht, ↓reduceIte, List.singleton_append] at hws
    cases ls with
    | nil => simp at hws
    | cons l₀ ls' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hws
      rw [Nat.zero_add]; exact hws.1
  exact hBk fr s₂ hc₂ (by have := hfr₂.free_le; omega) htag
    (by rw [Nat.zero_add]; show ((vs.getD k' []).map Layout.size).length = _; rw [List.length_map, hvk, hlenk]) hcf

/-! ### The primitives of the statements

The fallible primitives of the containers and of the iterators of ranges (a call statement
of a primitive): the arguments, transported to the substituted signature of the primitive,
then the compiled code of the primitive (`CompileL.prim`), whose words represent the result
of the implementation of the primitive whenever it returns. -/

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem denotes_eq_of_substs {ins ins' : List (Ty N)} (h : substs R C ins = substs R C ins') :
    Tys.denote (W₀.instW R C).env ins = Tys.denote (W₀.instW R C).env ins' :=
  (denotes_subst W₀.env R C ins).symm.trans ((congrArg (Tys.denote W₀.env) h).trans (denotes_subst W₀.env R C ins'))

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- Two plain environments of descriptors with the same resolution represent the same values
by the same words -/
theorem RepEnv_transport : ∀ (ins ins' : List (Ty N)) (ls : List Layout) (xs : Env N (W₀.instW R C).env ins)
    (xs' : Env N (W₀.instW R C).env ins'), Tys.plainB ins = true → Tys.plainB ins' = true →
    substs R C ins = substs R C ins' → HEq xs.toHList xs'.toHList → ∀ (m : L.Mem) (ws : List L.Word),
    RepEnv (W₀.instW R C) m ls ins xs ws ↔ RepEnv (W₀.instW R C) m ls ins' xs' ws
  | [], [], ls, .nil, .nil, _, _, _, _, m, ws => Iff.rfl
  | [], _ :: _, _, _, _, _, _, h, _, _, _ => by simp [substs] at h
  | _ :: _, [], _, _, _, _, _, h, _, _, _ => by simp [substs] at h
  | τ :: ins, τ' :: ins', ls, .cons x xs, .cons x' xs', hp, hp', h, hxs, m, ws => by
    simp only [substs, List.cons.injEq] at h
    obtain ⟨hpτ, hpins⟩ := plains_cons τ ins hp
    obtain ⟨hpτ', hpins'⟩ := plains_cons τ' ins' hp'
    simp only [Env.toHList] at hxs
    obtain ⟨hx, hxs'⟩ := heq_hcons (denote_eq_of_subst W₀ R C h.1) (denotes_eq_of_substs W₀ R C h.2) hxs
    cases ls with
    | nil => simp only [RepEnv]
    | cons l ls =>
      simp only [RepEnv]
      exact exists_congr fun w₁ => exists_congr fun w₂ =>
        and_congr (Rep_transport W₀ R C hpτ hpτ' h.1 x x' hx m l w₁)
          (and_congr_left fun _ => RepEnv_transport ins ins' ls xs xs' hpins hpins' h.2 hxs' m w₂)

theorem RepEnvF_transport : ∀ (ins ins' : List (Ty N)) (ls : List Layout) (xs : Env N (W₀.instW R C).env ins)
    (xs' : Env N (W₀.instW R C).env ins'), Tys.plainB ins = true → Tys.plainB ins' = true →
    substs R C ins = substs R C ins' → HEq xs.toHList xs'.toHList → ∀ (m : L.Mem) (ws : List L.Word),
    RepEnvF (W₀.instW R C) fr m ls ins xs ws ↔ RepEnvF (W₀.instW R C) fr m ls ins' xs' ws
  | [], [], ls, .nil, .nil, _, _, _, _, m, ws => Iff.rfl
  | [], _ :: _, _, _, _, _, _, h, _, _, _ => by simp [substs] at h
  | _ :: _, [], _, _, _, _, _, h, _, _, _ => by simp [substs] at h
  | τ :: ins, τ' :: ins', ls, .cons x xs, .cons x' xs', hp, hp', h, hxs, m, ws => by
    simp only [substs, List.cons.injEq] at h
    obtain ⟨hpτ, hpins⟩ := plains_cons τ ins hp
    obtain ⟨hpτ', hpins'⟩ := plains_cons τ' ins' hp'
    simp only [Env.toHList] at hxs
    obtain ⟨hx, hxs'⟩ := heq_hcons (denote_eq_of_subst W₀ R C h.1) (denotes_eq_of_substs W₀ R C h.2) hxs
    cases ls with
    | nil => simp only [RepEnvF]
    | cons l ls =>
      simp only [RepEnvF]
      exact exists_congr fun w₁ => exists_congr fun w₂ =>
        and_congr (RepF_transport W₀ R C hpτ hpτ' h.1 x x' hx fr m l w₁)
          (and_congr_left fun _ => RepEnvF_transport ins ins' ls xs xs' hpins hpins' h.2 hxs' m w₂)

omit [Repr N] [Repr F] [Repr G] [GlobalNames G N] [DecidableEq N] in
theorem callImplR_heq {σ : TyEnv} (f : FunRef F) (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N))
    (τ : Ty N) (h₁ : _) (h₂ : _) (xs : Env N σ inputs) :
    HEq (callImplR f targs cargs inputs τ h₁ h₂ xs)
      (Fn.apply (FunRef.impl (N := N) f (Ty.argEnv σ targs cargs)) (h₁ ▸ xs.toHList)) := by
  unfold callImplR; exact heq_eqRec_type h₂ _

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem ofResult_heq {X Y : Type} (hXY : X = Y) (a : Result X) (b : Result Y) (hab : HEq a b) (r : X)
    (h : Option.ofResult a = some r) : b = .ok (cast hXY r) := by
  subst hXY; cases hab; exact (ofResult_eq_some _ _).mp h

omit [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem prim_inputs_plain (p : Prim) : Tys.plainB (Prim.def (N := N) p).sig.inputs = true := by
  cases p <;> rfl

include hplat hW hal in
/-- The arguments of a call statement of a primitive: at the substituted signature, and
the model as the implementation of the primitive -/
theorem prim_args {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx}
    (hctxb : CtxBelow ctx st.next) {Γ : List (Ty N)} (p : Prim)
    (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N)) (τ : Ty N)
    (h₁ : Tys.denote (W₀.instW R C).env inputs =
      Tys.denote (Ty.argEnv (W₀.instW R C).env targs cargs) (FunRef.sig (N := N) (F := F) (.prim p)).inputs)
    (h₂ : Ty.denote (Ty.argEnv (W₀.instW R C).env targs cargs) (FunRef.sig (N := N) (F := F) (.prim p)).output =
      Ty.denote (W₀.instW R C).env (.result τ))
    (args : IExprs N F G (W₀.instW R C).env Γ inputs) (hlv : ∀ i ∈ args.fvs, lv i) (hstd : args.std) (hcal : args.callees W₀ R C prog)
    {u : Unit} (hsig : checkSig st (FunRef.prim (F := F) p) targs cargs inputs (.result τ) = .ok u)
    {ls₀ : List Layout} (hls₀ : layoutsAt (layoutF (maxDepth - 1)) (inputs.map st.resolve) = .ok ls₀)
    {as : Val N} (has : exprs st ctx args = .ok as) :
    ∃ (xs' : Env N (W₀.instW R C).env Γ →
        Env N (W₀.instW R C).env (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim p)).inputs)),
      Tys.plainB targs = true ∧
      τ.plain ∧ subst R C (.result τ) = subst R C (subst targs cargs (FunRef.sig (N := N) (F := F) (.prim p)).output) ∧
      layoutsAt (layoutF (maxDepth - 1)) (substs R C (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim p)).inputs))
        = .ok ls₀ ∧
      ExprRes W₀ R C prog st ctx lv as (RelEnv W₀ R C ls₀ _ xs') ∧
      (∀ env, ∃ ys : HList (Tys.denote (Ty.argEnv (W₀.instW R C).env targs cargs)
          (FunRef.sig (N := N) (F := F) (.prim p)).inputs),
        HEq ys (xs' env).toHList ∧
        HEq (callImplR (.prim p) targs cargs inputs τ h₁ h₂ (args.denote env))
          (Fn.apply (FunRef.impl (N := N) (F := F) (.prim p) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys)) ∧
      substs R C inputs = substs R C (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim p)).inputs) := by
  obtain ⟨hpt, hins, hpins, hpo, hout⟩ := checkSig_ok st _ _ _ _ _ hsig
  rw [resolveArgs_eq st R C hres hresC] at hins hout
  rw [hres] at hins hls₀ hout
  have hins' : substs R C inputs = substs R C (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim p)).inputs) := by
    rw [substs_subst, substs_eq_map, substs_eq_map]; exact hins
  have hT : Tys.denote (W₀.instW R C).env inputs =
      Tys.denote (W₀.instW R C).env (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim p)).inputs) :=
    h₁.trans (denotes_subst _ targs cargs _).symm
  let xs' : Env N (W₀.instW R C).env Γ →
      Env N (W₀.instW R C).env (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim p)).inputs) :=
    fun env => Env.ofHList _ (cast (congrArg HList hT) (args.denote env).toHList)
  have hxs' : ∀ env, HEq (args.denote env).toHList (xs' env).toHList := fun env => by
    show HEq _ (Env.ofHList _ _).toHList
    rw [Env.toHList_ofHList]; exact (cast_heq _ _).symm
  have hplin : Tys.plainB inputs = true := plainB_of_getElem _ (fun j hj => hpins j hj)
  have hplsub : Tys.plainB (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim p)).inputs) = true :=
    plains_subst targs cargs hpt _ (prim_inputs_plain p)
  have hA := (expr_correct_aux W₀ R C prog hW hal hplat (sizeOf args)).2.1 st hres hresC ctx hctxb lv args hlv
    (Nat.le_refl _) hstd hcal as has ls₀ (by rw [substs_eq_map]; exact hls₀)
  refine ⟨xs', hpt, hpo, ?_, by rw [← hins']; rw [substs_eq_map]; exact hls₀, ?_, ?_, ?_⟩
  · rw [subst_subst]; exact hout
  · exact ExprRes.congr W₀ R C prog hA (fun fr env m loc hw =>
      (RepEnvF_transport W₀ R C _ _ ls₀ _ _ hplin hplsub hins' (hxs' env) m _).mp hw)
  · intro env
    exact ⟨h₁ ▸ (args.denote env).toHList, (heq_eqRec_list h₁ _).trans (hxs' env),
      callImplR_heq _ _ _ _ _ _ _ _⟩
  · exact hins'


include hplat hW hal in
/-- The common part of a call statement of a primitive: the compiled primitive on the
compiled arguments, the arguments at the substituted signature, the model as the
implementation of the primitive -/
theorem prim_prelude {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx}
    (hctxb : CtxBelow ctx st.next) {d : Dest} {Γ : List (Ty N)} (p : Prim) (hp : p ≠ .lift)
    (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N)) (τ : Ty N) (h₁ : _) (h₂ : _)
    (args : IExprs N F G (W₀.instW R C).env Γ inputs) (hlv : ∀ i ∈ args.fvs, lv i) (hstd : args.std) (hcal : args.callees W₀ R C prog)
    (ss : List L.Stmt) (st' : St N)
    {out : Out} (h : stmt summ st ctx [] d (.call (.prim p) targs cargs inputs τ h₁ h₂ args) = .ok (ss, st', out)) :
    ∃ (as v : Val N) (ls₀ : List Layout)
      (xs' : Env N (W₀.instW R C).env Γ →
        Env N (W₀.instW R C).env (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim p)).inputs)),
      ss = v.stmts ++ yield d v.vals ∧ st' = v.st ∧ prim as p targs cargs = .ok v ∧ Tys.plainB targs = true ∧
      τ.plain ∧ subst R C (.result τ) = subst R C (subst targs cargs (FunRef.sig (N := N) (F := F) (.prim p)).output) ∧
      layoutsAt (layoutF (maxDepth - 1)) (substs R C (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim p)).inputs))
        = .ok ls₀ ∧
      ExprRes W₀ R C prog st ctx lv as (RelEnv W₀ R C ls₀ _ xs') ∧
      ∀ env, ∃ ys : HList (Tys.denote (Ty.argEnv (W₀.instW R C).env targs cargs)
          (FunRef.sig (N := N) (F := F) (.prim p)).inputs),
        HEq ys (xs' env).toHList ∧
        HEq (callImplR (.prim p) targs cargs inputs τ h₁ h₂ (args.denote env))
          (Fn.apply (FunRef.impl (N := N) (F := F) (.prim p) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys) := by
  simp only [stmt, inPlaceArgs_nil, callOut_prim, Bind.bind, Except.bind] at h
  split at h
  · cases h
  rename_i u hsig
  split at h
  · cases h
  rename_i ls₀ hls₀
  split at h
  · cases h
  rename_i as has
  split at h
  · cases h
  rename_i v hv
  simp only [Pure.pure, Except.pure] at h
  cases h
  obtain ⟨xs', hpt, hpo, hout, hls₀', hA, hmodel, -⟩ :=
    prim_args W₀ R C prog hW hal hplat hres hresC hctxb p targs cargs inputs τ h₁ h₂ args hlv hstd hcal hsig hls₀ has
  have hv' : prim as p targs cargs = .ok v := by
    cases p <;> first | exact absurd rfl hp | exact hv
  exact ⟨as, v, ls₀, xs', rfl, rfl, hv', hpt, hpo, hout, hls₀', hA, hmodel⟩

include hal in
/-- A fresh block (`acnt` elements of `k` words) holding a copy of the first `ccnt` elements
of a block and an element stored at `idx`, all computed from the values of a result
(`allocTo`, `copyBlock`, `storeWords`): the run for one environment -/
theorem copyStoreV_run {Γ : List (Ty N)} {st : St N} {ctx : Ctx} (hctx : CtxBelow ctx st.next)
    {as : Val N} {P : WRel W₀ R C Γ} (hP : P.Mono) (hA : ExprRes W₀ R C prog st ctx lv as P)
    (k : Nat) (ae ce aE iE : L.Expr) (xs extra : List L.Expr)
    (hpae : pureE ae = true) (hpce : pureE ce = true) (hpaE : pureE aE = true) (hpiE : pureE iE = true)
    (hpxs : xs.all pureE = true)
    (hreads : ∀ e ∈ [ae, ce, aE, iE] ++ xs ++ extra, readsIn ctx st.next as.st.next e)
    (env : Env N (W₀.instW R C).env Γ) (acnt ccnt idx : Nat)
    (Rc : (Nat → Prop) → L.Mem → Nat → List L.Word → List L.Word → Prop)
    (hRc : ∀ fr m m' offv wx we, MemExt m m' → Rc fr m offv wx we → Rc fr m' offv wx we)
    (hfacts : ∀ fr m loc, ArenaOK m → P fr env m (as.vals.map (pval loc)) → ∃ offv,
      pval loc ae = UInt64.ofNat (acnt * k) ∧ pval loc ce = UInt64.ofNat (ccnt * k) ∧
      pval loc aE = UInt64.ofNat offv ∧ pval loc iE = UInt64.ofNat idx ∧
      idx < 2 ^ 64 ∧ ccnt ≤ acnt ∧ idx < acnt ∧ offv + ccnt * k ≤ top m ∧
      xs.length = k ∧ Rc fr m offv (xs.map (pval loc)) (extra.map (pval loc)))
    {sa : List L.Stmt} {o : Nat} {st₂ : St N} (halloc : allocTo as.st ae = (sa, o, st₂)) :
    ∃ Nb, ∀ (fr : Nat → Prop) (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ → Nb ≤ free s₀.mem →
      ∃ s₁, RunsTo prog (as.stmts ++ sa ++ [copyBlock (.var o) aE ce] ++ storeWords (.var o) iE k xs) s₀ .normal s₁ ∧
        Frame st.next Nb s₀ s₁ ∧ ∃ off offv wx we, (L.Expr.var o :: extra).map (pval s₁.loc) = UInt64.ofNat off :: we ∧
          top s₀.mem ≤ off ∧ off + acnt * k ≤ top s₁.mem ∧ Rc fr s₁.mem offv wx we ∧ heapWords s₁.mem (off + idx * k) k = wx ∧
          (∀ j, j < ccnt → j ≠ idx → heapWords s₁.mem (off + j * k) k = heapWords s₁.mem (offv + j * k) k) ∧
          ∃ m₁ : L.Mem, MemExt m₁ s₁.mem ∧ top m₁ = off ∧ Rc fr m₁ offv wx we := by
  obtain ⟨rfl, rfl, hn₂, hr₂, hrC₂⟩ := allocTo_eq halloc
  obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
  obtain ⟨NA, hrunA⟩ := hrunA env
  refine ⟨NA + acnt * k, fun fr s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc (by omega)
  have hok₁ := hfr₁.1.ok
  have hfree₁ := hfr₁.free_le
  obtain ⟨offv, hae, hce, haE, hiE, hidx', hcc, hidxa, hsrc, hxl, hRc₁⟩ := hfacts fr s₁.mem s₁.loc hok₁ hw₁
  have hfit : acnt * k < 2 ^ 64 := by
    have := hc.1.1; have := hc.1.2; unfold free at hfree; omega
  have hn : (pval s₁.loc ae).toNat ≤ free s₁.mem := by rw [hae, UInt64.toNat_ofNat_of_lt' hfit]; omega
  have hex := exec_alloc prog hal 0 as.st.next ae hpae s₁ hok₁ hn
  set s₂ : L.St := { mem := s₁.mem.setG TOP (s₁.mem.glob TOP + pval s₁.loc ae), loc := fun y => if y = as.st.next then s₁.mem.glob TOP else s₁.loc y } with hs₂
  have hext₂ : MemExt s₁.mem s₂.mem := MemExt.alloc s₁.mem hok₁ _ hn
  have htop₂ : top s₂.mem = top s₁.mem + acnt * k := by
    rw [top_alloc s₁.mem hok₁ _ hn, hae, UInt64.toNat_ofNat_of_lt' hfit]
  have hsz₂ : (heap s₂.mem).size = (heap s₁.mem).size := rfl
  have hloc₂ : ∀ x, x < as.st.next → s₂.loc x = s₁.loc x := by
    intro x hx
    have hne : x ≠ as.st.next := by omega
    simp only [hs₂, hne, ↓reduceIte]
  have hpre : ∀ e, readsIn ctx st.next as.st.next e → pval s₂.loc e = pval s₁.loc e := fun e he =>
    pval_of_frame (hctx.mono hsA.1) (Nat.le_refl _) hloc₂ e he
  have hoff₂ : s₂.loc as.st.next = UInt64.ofNat (top s₁.mem) := by
    show (if as.st.next = as.st.next then s₁.mem.glob TOP else s₁.loc as.st.next) = _
    rw [if_pos rfl]; exact (ofNat_top _).symm
  have hck : ccnt * k ≤ acnt * k := Nat.mul_le_mul_right _ hcc
  have hik : (idx + 1) * k ≤ acnt * k := Nat.mul_le_mul_right _ hidxa
  rw [Nat.succ_mul] at hik
  obtain ⟨m₃, hrun₃, hw₃, hwords₃, hothers₃⟩ := exec_copyStoreG prog (.var as.st.next) aE iE ce rfl hpaE hpiE
    hpce ccnt k xs hpxs hxl s₂ (top s₁.mem) offv idx
    (by rw [hpre ce (hreads ce (by simp))]; exact hce) hoff₂
    (by rw [hpre aE (hreads aE (by simp))]; exact haE) (by rw [hpre iE (hreads iE (by simp))]; exact hiE)
    hidx' (by omega) hsrc
    (by rw [hsz₂]; have := hok₁.1; unfold free at hfree₁ hfree; omega)
    (by rw [hsz₂]; have := hok₁.1; unfold free at hfree₁ hfree; omega) (by rw [hsz₂]; exact hok₁.2)
  have hext₃ : MemExt s₁.mem m₃ := MemExt.of_writeAbove hext₂ hw₃
  refine ⟨{ mem := m₃, loc := s₂.loc }, ?_, ?_, ?_⟩
  · rw [List.append_assoc (as.stmts ++ [L.Stmt.call [as.st.next] "__alloc" [ae]])]
    exact RunsTo.append (RunsTo.append hrun₁ (RunsTo.cons ⟨2, hex⟩ (RunsTo.nil _ _))) hrun₃
  · refine Frame.trans hfr₁ ⟨hext₃, ?_, fun x hx => hloc₂ x (by have := hsA.1; omega)⟩ (Nat.le_refl _)
    show top m₃ ≤ top s₁.mem + acnt * k
    rw [hw₃.top_eq, htop₂]
  · refine ⟨top s₁.mem, offv, xs.map (pval s₁.loc), extra.map (pval s₁.loc), ?_, hfr₁.1.le_top, ?_,
      hRc _ _ _ _ _ _ hext₃ hRc₁, ?_, fun j hj hne => ?_, s₁.mem, hext₃, rfl, hRc₁⟩
    · show s₂.loc as.st.next :: extra.map (pval s₂.loc) = _
      rw [hoff₂, List.map_congr_left (fun e he => hpre e (hreads e (by simp [he])))]
    · show top s₁.mem + acnt * k ≤ top m₃
      rw [hw₃.top_eq, htop₂]
    · rw [hwords₃, List.map_congr_left (fun e he => hpre e (hreads e (by simp [he])))]
    · rw [hothers₃ j hj hne]
      have : (j + 1) * k ≤ ccnt * k := Nat.mul_le_mul_right _ hj
      rw [Nat.succ_mul] at this
      exact (heapWords_writeAbove hw₃ (by omega)).symm

set_option maxHeartbeats 1000000 in
include hplat hW hal in
theorem prim_case (hdiv : DivOK prog) {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx}
    (hctxb : CtxBelow ctx st.next) {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)}
    (p : Prim) (hp : p ≠ .lift) (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N)) (τ : Ty N)
    (h₁ : _) (h₂ : _) (args : IExprs N F G (W₀.instW R C).env Γ inputs) (hlv : ∀ i ∈ args.fvs, lv i) (hstd : args.std)
    (hcal : args.callees W₀ R C prog) (hdp : ∀ ls, d = .locals ls → τ.plain) (ss : List L.Stmt) (st' : St N)
    {out : Out} (h : stmt summ st ctx [] d (.call (.prim p) targs cargs inputs τ h₁ h₂ args) = .ok (ss, st', out))
    (hl : layout st.resolve (Ty.result τ).value = .ok l) :
    StmtRes W₀ R C prog st ctx lv d ss st' l (Stmt.call (.prim p) targs cargs inputs τ h₁ h₂ args).execU := by
  obtain ⟨as, v, ls₀, xs', rfl, rfl, hv, hpt, hpτ, hout, hls₀, hA, hmodel⟩ :=
    prim_prelude W₀ R C prog hW hal hplat hres hresC hctxb p hp targs cargs inputs τ h₁ h₂ args hlv hstd hcal ss st' h
  simp only [Ty.value] at hl
  have hlen : ∀ ls, d = .locals ls → ∀ m x ws, Rep (W₀.instW R C) m l (Ty.result τ).value x ws → ws.length = l.size :=
    fun ls hls m x ws hr => rep_len W₀ R C hres (hdp ls hls) hl hr
  simp only [CompileL.prim, Bind.bind, Except.bind] at hv
  split at hv
  · cases hv
  rename_i kn hkn
  obtain ⟨kk, nn⟩ := kn
  obtain ⟨⟨le₀, hle₀, rfl⟩, hn', hK'⟩ := primArgs_ok as.st R C (hA.1.res hres) (hA.1.resC hresC) targs cargs kk nn hkn
  cases p
  all_goals first | (exact absurd rfl hp) | skip
  all_goals first | (exfalso; simp [FunRef.sig, FunRef.def, Prim.def, subst] at hout; done) | skip
  all_goals first | (split at hv <;> first | (cases hv; done) | contradiction) | skip
  case arrayIndex =>
    split at hv
    all_goals first | (cases hv; done) | contradiction | skip
    rename_i a' i' _ hvals
    generalize hlw : loadWords as.st a' i' le₀.size = q at hv
    obtain ⟨sl, lsv, st₂⟩ := q
    simp only [Pure.pure, Except.pure] at hv
    cases hv
    simp only [loadWords, Prod.mk.injEq] at hlw
    obtain ⟨rfl, rfl, rfl⟩ := hlw
    have hf' := fresh_spec as.st le₀.size
    obtain ⟨hnd, hlsl, hrange, hn₂, hr₂, hrC₂⟩ := hf'
    -- the layouts
    have hK : substCArg C (cargs.getD 0 (.lit 0 (Nat.zero_le _))) = .lit nn hn' := by
      rw [← hK']; cases cargs <;> rfl
    have hT : subst R C (targs.getD 0 .unit) = (substs R C targs).getD 0 .unit := (getD_substs R C targs 0).symm
    have hsc : ∀ (cs : List CArg) (i : Nat), substCArg cs (.var i) = cs.getD i (.lit 0 (Nat.zero_le _)) :=
      fun _ _ => rfl
    simp only [FunRef.sig, FunRef.def, Prim.def, substs, subst, hsc] at hls₀
    obtain ⟨l₁, ls₁, rfl, hl₁, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀
    obtain ⟨l₂, ls₂, rfl, hl₂, hls₂⟩ := layoutsAt_cons _ _ _ _ hls₁
    obtain rfl := layoutsAt_nil _ _ hls₂
    rw [hK] at hl₁
    obtain ⟨_, _, le, hlit, hle, hfit, rfl⟩ := layoutAt_array _ _ _ _ hl₁
    cases hlit
    have hle' : layoutAt (layoutF (maxDepth - 1)) ((substs R C targs).getD 0 .unit) = .ok le₀ := hle₀
    rw [← hT, hle] at hle'
    have hlele : le = le₀ := by injection hle'
    subst hlele
    simp only [FunRef.sig, FunRef.def, Prim.def, subst, Ty.result.injEq] at hout
    have hlτ : l = le := by
      rw [layout_eq R C st hres, hout, hle] at hl; injection hl with hl; exact hl.symm
    subst hlτ
    have hpT : (targs.getD 0 .unit).plain := plains_getD targs 0 hpt
    obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
    rw [hvals] at hpA hrA
    have hpa : pureE a' = true ∧ pureE i' = true := by simpa using hpA
    refine StmtRes.ofRun W₀ R C prog hd _ (vars (fresh as.st l.size).1)
      (hsA.trans ⟨by omega, hr₂, hrC₂⟩) (vars_pure _) (fun e he => ?_) hlen (fun env r hr => ?_)
    · simp only [vars, List.mem_map] at he
      obtain ⟨x, hx, rfl⟩ := he
      exact Or.inr ⟨Nat.le_trans hsA.1 (hrange x hx).1, by rw [hn₂]; exact (hrange x hx).2⟩
    rw [Stmt.execU_call] at hr
    obtain ⟨ys, hys, hcall⟩ := hmodel env
    obtain ⟨NA, hrunA⟩ := hrunA env
    refine ⟨NA, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc hfree
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe with | cons x₂ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, hr₄, rfl⟩, hws⟩ : ∃ w₁ w₂,
        RepF (W₀.instW R C) fr s₁.mem (.block l nn) (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _))))
          x₁ w₁ ∧
        (∃ w₃ w₄, RepF (W₀.instW R C) fr s₁.mem l₂ (Ty.scalar (.u .Usize)) x₂ w₃ ∧ w₄ = [] ∧ w₂ = w₃ ++ w₄) ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₄
    obtain ⟨off, rfl, hlenx, htop, hel⟩ := Eq.mp (Rep_block (W₀.instW R C) s₁.mem w₁ l nn (targs.getD 0 .unit)
      (cargs.getD 0 (.lit 0 (Nat.zero_le _))) x₁) hr₁.1
    obtain ⟨rfl, -⟩ := layoutAt_scalar _ _ _ hl₂ (by decide)
    have hr₃' := Eq.mp (Rep_scalar (W₀.instW R C) s₁.mem w₃ (.u .Usize) x₂) hr₃.1
    rw [scalarWord_usize hplat x₂] at hr₃'
    subst hr₃'
    rw [hvals] at hws
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.cons.injEq,
      and_true] at hws
    obtain ⟨hwa, hwi⟩ := hws
    -- the model: the element at the index
    have happ := fnApply2 (denote_subst _ targs cargs (Ty.array (.var 0) (.var 0))) rfl
      (T := Result (tyAt (Ty.argEnv (W₀.instW R C).env targs cargs).types 0))
      (FunRef.impl (N := N) (F := F) (.prim .arrayIndex) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys x₁ x₂ hys
    have hm : HEq (callImplR (.prim .arrayIndex) targs cargs inputs τ h₁ h₂ (args.denote env))
        (Std.Array.index_usize x₁ x₂) :=
      hcall.trans (happ.trans (heq_array_index (tyAt_denote _ targs 0) (CArg.getD_map_denote _ cargs 0) _ x₁
        (cast_heq _ _) x₂))
    have hτT : τ.denote (W₀.instW R C).env = (targs.getD 0 .unit).denote (W₀.instW R C).env :=
      denote_eq_of_subst W₀ R C hout
    obtain ⟨hi, hrv⟩ := array_index_ok x₁ x₂ _ (ofResult_heq hτT _ _ hm r hr)
    have hi' : x₂.val < nn := Nat.lt_of_lt_of_eq hi hlenx
    have hn64 : nn < 2 ^ 64 := by have h32 : UScalar.cMax .Usize = 4294967295 := (by decide); omega
    have hok₁ := hfr₁.1.ok
    have hbd : off + x₂.val * l.size + l.size ≤ (heap s₁.mem).size := by
      have : (x₂.val + 1) * l.size ≤ nn * l.size := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; have := hok₁.1; omega
    obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := exec_loadWords prog a' i' hpa.1 hpa.2 l.size (fresh as.st l.size).1 hlsl
      hnd s₁ off x₂.val hwa hwi (by omega) hbd hok₁.2 (fun loc hloc => by
        have hfr' : ∀ e, readsIn ctx st.next as.st.next e → pval loc e = pval s₁.loc e := fun e he =>
          pval_frame ctx st.next as.st.next s₁.loc loc
            (fun ls' hls' x hx => hloc x (fun hxl => by
              have := hctxb ls' hls' x hx; have := (hrange x hxl).1; have := hsA.1; omega))
            (fun x _ hx2 => hloc x (fun hxl => by have := (hrange x hxl).1; omega)) e he
        exact ⟨hfr' a' (hrA a' (by simp)), hfr' i' (hrA i' (by simp))⟩)
    refine ⟨s₂, RunsTo.append hrun₁ hrun₂, ⟨hm₂ ▸ hfr₁.1, hm₂ ▸ hfr₁.2.1, fun y hy =>
      (hout₂ y (fun hyl => by have := (hrange y hyl).1; have := hsA.1; omega)).trans (hfr₁.2.2 y hy)⟩, ?_⟩
    rw [vars_map_pval, hmap₂, hm₂]
    -- the element: within the array
    refine RepF.of_rep W₀ R C hres hl hok₁ ((Rep_transport W₀ R C hpτ hpT hout r _
      ((cast_heq _ r).symm.trans (heq_of_eq hrv)) s₁.mem l _).mpr (hel x₂.val hi)) fun _ a ha hf =>
      elem_block_avoid (by have := hok₁.1; have := hok₁.2; omega)
        (hr₁.2 (by simpa [Ty.plain, Ty.plainB] using hpT)).2 x₂.val hi' a ha hf
  case sliceIndex =>
    split at hv
    all_goals first | (cases hv; done) | contradiction | skip
    rename_i a' len' i' _ hvals
    generalize hlw : loadWords as.st a' i' le₀.size = q at hv
    obtain ⟨sl, lsv, st₂⟩ := q
    simp only [Pure.pure, Except.pure] at hv
    cases hv
    simp only [loadWords, Prod.mk.injEq] at hlw
    obtain ⟨rfl, rfl, rfl⟩ := hlw
    have hf' := fresh_spec as.st le₀.size
    obtain ⟨hnd, hlsl, hrange, hn₂, hr₂, hrC₂⟩ := hf'
    have hT : subst R C (targs.getD 0 .unit) = (substs R C targs).getD 0 .unit := (getD_substs R C targs 0).symm
    simp only [FunRef.sig, FunRef.def, Prim.def, substs, subst] at hls₀
    obtain ⟨l₁, ls₁, rfl, hl₁, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀
    obtain ⟨l₂, ls₂, rfl, hl₂, hls₂⟩ := layoutsAt_cons _ _ _ _ hls₁
    obtain rfl := layoutsAt_nil _ _ hls₂
    obtain ⟨le, hle, rfl⟩ := layoutAt_slice _ _ _ hl₁
    have hle' : layoutAt (layoutF (maxDepth - 1)) ((substs R C targs).getD 0 .unit) = .ok le₀ := hle₀
    rw [← hT, hle] at hle'
    have hlele : le = le₀ := by injection hle'
    subst hlele
    simp only [FunRef.sig, FunRef.def, Prim.def, subst, Ty.result.injEq] at hout
    have hlτ : l = le := by
      rw [layout_eq R C st hres, hout, hle] at hl; injection hl with hl; exact hl.symm
    subst hlτ
    have hpT : (targs.getD 0 .unit).plain := plains_getD targs 0 hpt
    obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
    rw [hvals] at hpA hrA
    have hpa : pureE a' = true ∧ pureE len' = true ∧ pureE i' = true := by simpa using hpA
    refine StmtRes.ofRun W₀ R C prog hd _ (vars (fresh as.st l.size).1)
      (hsA.trans ⟨by omega, hr₂, hrC₂⟩) (vars_pure _) (fun e he => ?_) hlen (fun env r hr => ?_)
    · simp only [vars, List.mem_map] at he
      obtain ⟨x, hx, rfl⟩ := he
      exact Or.inr ⟨Nat.le_trans hsA.1 (hrange x hx).1, by rw [hn₂]; exact (hrange x hx).2⟩
    rw [Stmt.execU_call] at hr
    obtain ⟨ys, hys, hcall⟩ := hmodel env
    obtain ⟨NA, hrunA⟩ := hrunA env
    refine ⟨NA, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc hfree
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe with | cons x₂ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, hr₄, rfl⟩, hws⟩ : ∃ w₁ w₂,
        RepF (W₀.instW R C) fr s₁.mem (.slice l) (Ty.slice (targs.getD 0 .unit)) x₁ w₁ ∧
        (∃ w₃ w₄, RepF (W₀.instW R C) fr s₁.mem l₂ (Ty.scalar (.u .Usize)) x₂ w₃ ∧ w₄ = [] ∧ w₂ = w₃ ++ w₄) ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₄
    obtain ⟨off, hw₁, htop, hel⟩ := Eq.mp (Rep_slice (W₀.instW R C) s₁.mem w₁ l (targs.getD 0 .unit) x₁) hr₁.1
    subst hw₁
    obtain ⟨rfl, -⟩ := layoutAt_scalar _ _ _ hl₂ (by decide)
    have hr₃' := Eq.mp (Rep_scalar (W₀.instW R C) s₁.mem w₃ (.u .Usize) x₂) hr₃.1
    rw [scalarWord_usize hplat x₂] at hr₃'
    subst hr₃'
    rw [hvals] at hws
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.cons.injEq,
      and_true] at hws
    obtain ⟨hwa, hwl, hwi⟩ := hws
    -- the model: the element at the index
    have happ := fnApply2 (denote_subst _ targs cargs (Ty.slice (.var 0))) rfl
      (T := Result (tyAt (Ty.argEnv (W₀.instW R C).env targs cargs).types 0))
      (FunRef.impl (N := N) (F := F) (.prim .sliceIndex) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys x₁ x₂ hys
    have hm : HEq (callImplR (.prim .sliceIndex) targs cargs inputs τ h₁ h₂ (args.denote env)) _ :=
      hcall.trans (happ.trans (heq_slice_index (tyAt_denote _ targs 0) _ x₁ (cast_heq _ _) x₂))
    have hτT : τ.denote (W₀.instW R C).env = (targs.getD 0 .unit).denote (W₀.instW R C).env :=
      denote_eq_of_subst W₀ R C hout
    obtain ⟨hi, hrv⟩ := slice_index_ok x₁ x₂ _ (ofResult_heq hτT _ _ hm r hr)
    have hx₂ : x₂.val < 2 ^ 64 := by have := x₂.hBounds; simpa [hplat] using this
    have hok₁ := hfr₁.1.ok
    have hbi : (x₂.val + 1) * l.size ≤ (Slice.val x₁).length * l.size := Nat.mul_le_mul_right _ hi
    have htop' := Nat.le_trans (Nat.add_le_add_left hbi off) htop
    have hbd : off + x₂.val * l.size + l.size ≤ (heap s₁.mem).size := by
      rw [Nat.succ_mul] at htop'; have := hok₁.1; omega
    obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := exec_loadWords prog a' i' hpa.1 hpa.2.2 l.size
      (fresh as.st l.size).1 hlsl hnd s₁ off x₂.val hwa hwi hx₂ hbd hok₁.2 (fun loc hloc => by
        have hfr' : ∀ e, readsIn ctx st.next as.st.next e → pval loc e = pval s₁.loc e := fun e he =>
          pval_frame ctx st.next as.st.next s₁.loc loc
            (fun ls' hls' x hx => hloc x (fun hxl => by
              have := hctxb ls' hls' x hx; have := (hrange x hxl).1; have := hsA.1; omega))
            (fun x _ hx2 => hloc x (fun hxl => by have := (hrange x hxl).1; omega)) e he
        exact ⟨hfr' a' (hrA a' (by simp)), hfr' i' (hrA i' (by simp))⟩)
    refine ⟨s₂, RunsTo.append hrun₁ hrun₂, ⟨hm₂ ▸ hfr₁.1, hm₂ ▸ hfr₁.2.1, fun y hy =>
      (hout₂ y (fun hyl => by have := (hrange y hyl).1; have := hsA.1; omega)).trans (hfr₁.2.2 y hy)⟩, ?_⟩
    rw [vars_map_pval, hmap₂, hm₂]
    -- the element: within the slice
    refine RepF.of_rep W₀ R C hres hl hok₁ ((Rep_transport W₀ R C hpτ hpT hout r _
      ((cast_heq _ r).symm.trans (heq_of_eq hrv)) s₁.mem l _).mpr (hel x₂.val hi)) fun _ a ha hf =>
      elem_slice_avoid (by have := hok₁.1; have := hok₁.2; omega) (slice_length_lt hplat x₁)
        (hr₁.2 (by simpa [Ty.plain, Ty.plainB] using hpT)).2 x₂.val hi a ha hf
  case vecIndex =>
    split at hv
    all_goals first | (cases hv; done) | contradiction | skip
    rename_i a' len' i' _ hvals
    generalize hlw : loadWords as.st a' i' le₀.size = q at hv
    obtain ⟨sl, lsv, st₂⟩ := q
    simp only [Pure.pure, Except.pure] at hv
    cases hv
    simp only [loadWords, Prod.mk.injEq] at hlw
    obtain ⟨rfl, rfl, rfl⟩ := hlw
    have hf' := fresh_spec as.st le₀.size
    obtain ⟨hnd, hlsl, hrange, hn₂, hr₂, hrC₂⟩ := hf'
    have hT : subst R C (targs.getD 0 .unit) = (substs R C targs).getD 0 .unit := (getD_substs R C targs 0).symm
    simp only [FunRef.sig, FunRef.def, Prim.def, substs, subst] at hls₀
    obtain ⟨l₁, ls₁, rfl, hl₁, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀
    obtain ⟨l₂, ls₂, rfl, hl₂, hls₂⟩ := layoutsAt_cons _ _ _ _ hls₁
    obtain rfl := layoutsAt_nil _ _ hls₂
    rcases layoutAt_adt _ _ _ _ _ hl₁ with ⟨τ'', le, -, htg, -, hle, rfl⟩ | ⟨_, _, hTi, -⟩ |
      ⟨hne, -⟩
    rotate_left
    · cases hTi
    · exact absurd rfl hne
    simp only [List.cons.injEq, and_true] at htg
    subst htg
    have hle' : layoutAt (layoutF (maxDepth - 1)) ((substs R C targs).getD 0 .unit) = .ok le₀ := hle₀
    rw [← hT, hle] at hle'
    have hlele : le = le₀ := by injection hle'
    subst hlele
    simp only [FunRef.sig, FunRef.def, Prim.def, subst, Ty.result.injEq] at hout
    have hlτ : l = le := by
      rw [layout_eq R C st hres, hout, hle] at hl; injection hl with hl; exact hl.symm
    subst hlτ
    have hpT : (targs.getD 0 .unit).plain := plains_getD targs 0 hpt
    obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
    rw [hvals] at hpA hrA
    have hpa : pureE a' = true ∧ pureE len' = true ∧ pureE i' = true := by simpa using hpA
    refine StmtRes.ofRun W₀ R C prog hd _ (vars (fresh as.st l.size).1)
      (hsA.trans ⟨by omega, hr₂, hrC₂⟩) (vars_pure _) (fun e he => ?_) hlen (fun env r hr => ?_)
    · simp only [vars, List.mem_map] at he
      obtain ⟨x, hx, rfl⟩ := he
      exact Or.inr ⟨Nat.le_trans hsA.1 (hrange x hx).1, by rw [hn₂]; exact (hrange x hx).2⟩
    rw [Stmt.execU_call] at hr
    obtain ⟨ys, hys, hcall⟩ := hmodel env
    obtain ⟨NA, hrunA⟩ := hrunA env
    refine ⟨NA, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc hfree
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe with | cons x₂ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, hr₄, rfl⟩, hws⟩ : ∃ w₁ w₂,
        RepF (W₀.instW R C) fr s₁.mem (.slice l) (Ty.adt (.builtin .vec) [targs.getD 0 .unit] []) x₁ w₁ ∧
        (∃ w₃ w₄, RepF (W₀.instW R C) fr s₁.mem l₂ (Ty.scalar (.u .Usize)) x₂ w₃ ∧ w₄ = [] ∧ w₂ = w₃ ++ w₄) ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₄
    obtain ⟨off, hw₁, htop, hel⟩ := Eq.mp (Rep_vec (W₀.instW R C) s₁.mem w₁ l (targs.getD 0 .unit) x₁) hr₁.1
    subst hw₁
    obtain ⟨rfl, -⟩ := layoutAt_scalar _ _ _ hl₂ (by decide)
    have hr₃' := Eq.mp (Rep_scalar (W₀.instW R C) s₁.mem w₃ (.u .Usize) x₂) hr₃.1
    rw [scalarWord_usize hplat x₂] at hr₃'
    subst hr₃'
    rw [hvals] at hws
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.cons.injEq,
      and_true] at hws
    obtain ⟨hwa, hwl, hwi⟩ := hws
    -- the model: the element at the index
    have happ := fnApply2 (denote_subst _ targs cargs (Ty.adt (.builtin .vec) [.var 0] [])) rfl
      (T := Result (tyAt (Ty.argEnv (W₀.instW R C).env targs cargs).types 0))
      (FunRef.impl (N := N) (F := F) (.prim .vecIndex) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys x₁ x₂ hys
    have hm : HEq (callImplR (.prim .vecIndex) targs cargs inputs τ h₁ h₂ (args.denote env)) _ :=
      hcall.trans (happ.trans (heq_vec_index (tyAt_denote _ targs 0) _ x₁ (cast_heq _ _) x₂))
    have hτT : τ.denote (W₀.instW R C).env = (targs.getD 0 .unit).denote (W₀.instW R C).env :=
      denote_eq_of_subst W₀ R C hout
    obtain ⟨hi, hrv⟩ := vec_index_ok x₁ x₂ _ (ofResult_heq hτT _ _ hm r hr)
    have hx₂ : x₂.val < 2 ^ 64 := by have := x₂.hBounds; simpa [hplat] using this
    have hok₁ := hfr₁.1.ok
    have hbi : (x₂.val + 1) * l.size ≤ (alloc.vec.Vec.val x₁).length * l.size := Nat.mul_le_mul_right _ hi
    have htop' := Nat.le_trans (Nat.add_le_add_left hbi off) htop
    have hbd : off + x₂.val * l.size + l.size ≤ (heap s₁.mem).size := by
      rw [Nat.succ_mul] at htop'; have := hok₁.1; omega
    obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := exec_loadWords prog a' i' hpa.1 hpa.2.2 l.size
      (fresh as.st l.size).1 hlsl hnd s₁ off x₂.val hwa hwi hx₂ hbd hok₁.2 (fun loc hloc => by
        have hfr' : ∀ e, readsIn ctx st.next as.st.next e → pval loc e = pval s₁.loc e := fun e he =>
          pval_frame ctx st.next as.st.next s₁.loc loc
            (fun ls' hls' x hx => hloc x (fun hxl => by
              have := hctxb ls' hls' x hx; have := (hrange x hxl).1; have := hsA.1; omega))
            (fun x _ hx2 => hloc x (fun hxl => by have := (hrange x hxl).1; omega)) e he
        exact ⟨hfr' a' (hrA a' (by simp)), hfr' i' (hrA i' (by simp))⟩)
    refine ⟨s₂, RunsTo.append hrun₁ hrun₂, ⟨hm₂ ▸ hfr₁.1, hm₂ ▸ hfr₁.2.1, fun y hy =>
      (hout₂ y (fun hyl => by have := (hrange y hyl).1; have := hsA.1; omega)).trans (hfr₁.2.2 y hy)⟩, ?_⟩
    rw [vars_map_pval, hmap₂, hm₂]
    -- the element: within the vector
    refine RepF.of_rep W₀ R C hres hl hok₁ ((Rep_transport W₀ R C hpτ hpT hout r _
      ((cast_heq _ r).symm.trans (heq_of_eq hrv)) s₁.mem l _).mpr (hel x₂.val hi)) fun _ a ha hf =>
      elem_slice_avoid (by have := hok₁.1; have := hok₁.2; omega) (slice_length_lt hplat x₁.slice)
        (hr₁.2 (by simpa [Ty.plain, Ty.plainB, Tys.plainB] using hpT)).2 x₂.val hi a ha hf
  case arrayUpdate =>
    split at hv
    all_goals first | (cases hv; done) | contradiction | skip
    rename_i a' i' xv _ hvals
    dsimp only at hv
    generalize halloc : allocTo as.st (word (nn * le₀.size)) = q at hv
    obtain ⟨sa, o, st₂⟩ := q
    simp only [Pure.pure, Except.pure] at hv
    cases hv
    have hK : substCArg C (cargs.getD 0 (.lit 0 (Nat.zero_le _))) = .lit nn hn' := by
      rw [← hK']; cases cargs <;> rfl
    have hT : subst R C (targs.getD 0 .unit) = (substs R C targs).getD 0 .unit := (getD_substs R C targs 0).symm
    have hsc : ∀ (cs : List CArg) (i : Nat), substCArg cs (.var i) = cs.getD i (.lit 0 (Nat.zero_le _)) :=
      fun _ _ => rfl
    simp only [FunRef.sig, FunRef.def, Prim.def, substs, subst, hsc] at hls₀
    obtain ⟨l₁, ls₁, rfl, hl₁, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀
    obtain ⟨l₂, ls₂, rfl, hl₂, hls₂⟩ := layoutsAt_cons _ _ _ _ hls₁
    obtain ⟨l₃, ls₃, rfl, hl₃, hls₃⟩ := layoutsAt_cons _ _ _ _ hls₂
    obtain rfl := layoutsAt_nil _ _ hls₃
    rw [hK] at hl₁
    obtain ⟨_, _, le, hlit, hle, hfit, rfl⟩ := layoutAt_array _ _ _ _ hl₁
    cases hlit
    have hle' : layoutAt (layoutF (maxDepth - 1)) ((substs R C targs).getD 0 .unit) = .ok le₀ := hle₀
    rw [← hT, hle] at hle'
    have hlele : le = le₀ := by injection hle'
    subst hlele
    rw [hle] at hl₃
    have hl3 : l₃ = le := by injection hl₃ with h; exact h.symm
    subst hl3
    simp only [FunRef.sig, FunRef.def, Prim.def, subst, hsc, Ty.result.injEq] at hout
    have hlτ : l = .block l₃ nn := by
      rw [layout_eq R C st hres, hout, hK, layoutAt_array_ok _ _ nn hn' l₃ hle hfit] at hl
      injection hl with hl; exact hl.symm
    subst hlτ
    have hpT : (targs.getD 0 .unit).plain := plains_getD targs 0 hpt
    have hlT : layout st.resolve (targs.getD 0 .unit) = .ok l₃ := by rw [layout_eq R C st hres]; exact hle
    have hA0 := hA
    obtain ⟨hsA, hpA, hrA, -⟩ := hA0
    rw [hvals] at hpA hrA
    have hpa : pureE a' = true ∧ pureE i' = true ∧ xv.all pureE = true := by simpa using hpA
    obtain ⟨rfl, rfl, hn₃, hr₃, hrC₃⟩ := allocTo_eq halloc
    refine StmtRes.ofRun W₀ R C prog hd _ [.var as.st.next]
      (hsA.trans ⟨by omega, hr₃, hrC₃⟩) rfl (fun e he => ?_) hlen (fun env r hr => ?_)
    · simp only [List.mem_singleton] at he
      subst he
      exact Or.inr ⟨hsA.1, hn₃ ▸ Nat.lt_succ_self _⟩
    rw [Stmt.execU_call] at hr
    obtain ⟨ys, hys, hcall⟩ := hmodel env
    generalize hxe : xs' env = xe at hys
    cases xe with | cons x₁ xe =>
    cases xe with | cons x₂ xe =>
    cases xe with | cons x₃ xe =>
    cases xe
    -- the model: the array updated at the index
    have happ := fnApply3 (denote_subst _ targs cargs (Ty.array (.var 0) (.var 0))) rfl
      (denote_subst _ targs cargs (.var 0))
      (T := Result ((Ty.array (.var 0) (.var 0) : Ty N).denote (Ty.argEnv (W₀.instW R C).env targs cargs)))
      (FunRef.impl (N := N) (F := F) (.prim .arrayUpdate) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys x₁ x₂ x₃ hys
    have hm : HEq (callImplR (.prim .arrayUpdate) targs cargs inputs τ h₁ h₂ (args.denote env))
        (Std.Array.update x₁ x₂ x₃) :=
      hcall.trans (happ.trans (heq_array_update (tyAt_denote _ targs 0) (CArg.getD_map_denote _ cargs 0) _ x₁
        (cast_heq _ _) x₂ _ x₃ (cast_heq _ _)))
    have hτT : τ.denote (W₀.instW R C).env =
        (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))).denote (W₀.instW R C).env :=
      denote_eq_of_subst W₀ R C hout
    obtain ⟨hi, hrv⟩ := array_update_ok x₁ x₂ x₃ _ (ofResult_heq hτT _ _ hm r hr)
    have hx₂ : x₂.val < 2 ^ 64 := by have := x₂.hBounds; simpa [hplat] using this
    have hlen1 : (Std.Array.val x₁).length = nn := (Std.Array.property x₁).trans (carg0_val W₀ R C cargs nn hn' hK')
    have hi' : x₂.val < nn := Nat.lt_of_lt_of_eq hi hlen1
    have hfacts : ∀ fr m loc, ArenaOK m → RelEnv W₀ R C [.block l₃ nn, l₂, l₃]
        (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim .arrayUpdate)).inputs) xs' fr env m
          (as.vals.map (pval loc)) → ∃ offv,
        pval loc (word (nn * l₃.size)) = UInt64.ofNat (nn * l₃.size) ∧
        pval loc (word (nn * l₃.size)) = UInt64.ofNat (nn * l₃.size) ∧
        pval loc a' = UInt64.ofNat offv ∧ pval loc i' = UInt64.ofNat x₂.val ∧
        x₂.val < 2 ^ 64 ∧ nn ≤ nn ∧ x₂.val < nn ∧ offv + nn * l₃.size ≤ top m ∧
        xv.length = l₃.size ∧ (fun fr m offv wx we => we = [] ∧ (Std.Array.val x₁).length = nn ∧ offv + nn * l₃.size ≤ top m ∧
        (∀ (j : Nat) (hj : j < (Std.Array.val x₁).length),
          RepF (W₀.instW R C) fr m l₃ (targs.getD 0 .unit) (Std.Array.val x₁)[j]
            (heapWords m (offv + j * l₃.size) l₃.size)) ∧
        RepF (W₀.instW R C) fr m l₃ (targs.getD 0 .unit) x₃ wx) fr m offv (xv.map (pval loc)) (([] : List L.Expr).map (pval loc)) := by
      intro fr m loc hok hw
      simp only [RelEnv] at hw
      rw [hxe] at hw
      obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, ⟨w₅, w₆, hr₅, hr₆, rfl⟩, rfl⟩, hws⟩ : ∃ w₁ w₂,
          RepF (W₀.instW R C) fr m (.block l₃ nn)
            (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))) x₁ w₁ ∧
          (∃ w₃ w₄, RepF (W₀.instW R C) fr m l₂ (Ty.scalar (.u .Usize)) x₂ w₃ ∧
            (∃ w₅ w₆, RepF (W₀.instW R C) fr m l₃ (targs.getD 0 .unit) x₃ w₅ ∧ w₆ = [] ∧ w₄ = w₅ ++ w₆) ∧
            w₂ = w₃ ++ w₄) ∧
          as.vals.map (pval loc) = w₁ ++ w₂ := hw
      subst hr₆
      obtain ⟨off, rfl, hlenx, htop, hel⟩ := Eq.mp (Rep_block (W₀.instW R C) m w₁ l₃ nn (targs.getD 0 .unit)
        (cargs.getD 0 (.lit 0 (Nat.zero_le _))) x₁) hr₁.1
      -- the elements, within the array
      have helF : ∀ (j : Nat) (hj : j < (Std.Array.val x₁).length), RepF (W₀.instW R C) fr m l₃ (targs.getD 0 .unit)
          (Std.Array.val x₁)[j] (heapWords m (off + j * l₃.size) l₃.size) := fun j hj =>
        RepF.of_rep W₀ R C hres hlT hok (hel j hj) fun _ a ha hf => elem_block_avoid
          (by have := hok.1; have := hok.2; omega) (hr₁.2 (by simpa [Ty.plain, Ty.plainB] using hpT)).2 j
          (by omega) a ha hf
      obtain ⟨rfl, -⟩ := layoutAt_scalar _ _ _ hl₂ (by decide)
      have hr₃' := Eq.mp (Rep_scalar (W₀.instW R C) m w₃ (.u .Usize) x₂) hr₃.1
      rw [scalarWord_usize hplat x₂] at hr₃'
      subst hr₃'
      have hlen₅ := rep_len W₀ R C hres hpT hlT hr₅.1
      rw [hvals] at hws
      simp only [List.map_cons, List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at hws
      obtain ⟨hwa, hwi, hxv⟩ := hws
      refine ⟨off, rfl, rfl, hwa, hwi, hx₂, Nat.le_refl _, hi', htop,
        by rw [← List.length_map (f := pval loc), hxv]; exact hlen₅, rfl, hlenx, htop, helF, by rw [hxv]; exact hr₅⟩
    obtain ⟨Nb, hrun'⟩ := copyStoreV_run W₀ R C prog hal hctxb (RelEnv.mono W₀ R C hW _ _ _) hA l₃.size
      (word (nn * l₃.size)) (word (nn * l₃.size)) a' i' xv [] rfl rfl hpa.1 hpa.2.1 hpa.2.2
      (fun e he => by
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.nil_append, List.mem_nil_iff,
          or_false] at he
        rcases he with rfl | rfl | rfl | rfl | he
        · trivial
        · trivial
        · exact hrA _ (by simp)
        · exact hrA _ (by simp)
        · exact hrA _ (by simp [he]))
      env nn nn x₂.val
      (fun fr m offv wx we => we = [] ∧ (Std.Array.val x₁).length = nn ∧ offv + nn * l₃.size ≤ top m ∧
        (∀ (j : Nat) (hj : j < (Std.Array.val x₁).length),
          RepF (W₀.instW R C) fr m l₃ (targs.getD 0 .unit) (Std.Array.val x₁)[j]
            (heapWords m (offv + j * l₃.size) l₃.size)) ∧
        RepF (W₀.instW R C) fr m l₃ (targs.getD 0 .unit) x₃ wx)
      (fun fr m m' offv wx we hm ⟨hwe, hlenx, htop, hel, hx⟩ => ⟨hwe, hlenx, Nat.le_trans htop hm.le_top,
        fun j hj => by
          have : (j + 1) * l₃.size ≤ nn * l₃.size := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at this
          rw [heapWords_ext hm (by omega)]
          exact RepF.mono (instW_mono W₀ hW R C) (hel j hj) hm, RepF.mono (instW_mono W₀ hW R C) hx hm⟩)
      hfacts halloc
    refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, off, offv, wx, we, hws, hfresh, hoff, ⟨rfl, hlenx, htopv, hel, hrx⟩, hidxw, hothers, -⟩ :=
      hrun' fr s₀ hc hfree
    refine ⟨s₁, hrun₁, hfr₁, ?_⟩
    rw [hws]
    refine RepF.of_rep W₀ R C hres hl hfr₁.1.ok ?_ fun _ a ha hf => ?_
    swap
    · -- a fresh block: the elements of the array, and the new one
      rw [fpW_block_one, toNat_ofNat_lt (by have := hfr₁.1.ok.1; have := hfr₁.1.ok.2; omega)] at hf
      refine elemsFp_fresh (fun a ha => Nat.lt_of_lt_of_le (hc.below a ha) hfresh) (fun j hj a ha hf' => ?_) a ha hf
      by_cases hji : j = x₂.val
      · subst hji; rw [hidxw] at hf'; exact (hrx.2 hpT).2 a ha hf'
      · rw [hothers j hj hji] at hf'; exact ((hel j (by omega)).2 hpT).2 a ha hf'
    refine (Rep_transport W₀ R C (α' := Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _))))
      hpτ hpT hout r _ ((cast_heq _ r).symm.trans (heq_of_eq hrv)) s₁.mem _ _).mpr ?_
    exact Rep_set_array (W₀.instW R C) s₁.mem l₃ nn (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))
      x₁ x₂ offv hlenx (fun j hj => (hel j hj).1) x₃ off hoff (by rw [hidxw]; exact hrx.1) hothers
  case sliceUpdate =>
    split at hv
    all_goals first | (cases hv; done) | contradiction | skip
    rename_i a' len' i' xv _ hvals
    dsimp only at hv
    generalize halloc : allocTo as.st (.bin .mul len' (word le₀.size)) = q at hv
    obtain ⟨sa, o, st₂⟩ := q
    simp only [Pure.pure, Except.pure] at hv
    cases hv
    have hT : subst R C (targs.getD 0 .unit) = (substs R C targs).getD 0 .unit := (getD_substs R C targs 0).symm
    simp only [FunRef.sig, FunRef.def, Prim.def, substs, subst] at hls₀
    obtain ⟨l₁, ls₁, rfl, hl₁, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀
    obtain ⟨l₂, ls₂, rfl, hl₂, hls₂⟩ := layoutsAt_cons _ _ _ _ hls₁
    obtain ⟨l₃, ls₃, rfl, hl₃, hls₃⟩ := layoutsAt_cons _ _ _ _ hls₂
    obtain rfl := layoutsAt_nil _ _ hls₃
    obtain ⟨le, hle, rfl⟩ := layoutAt_slice _ _ _ hl₁
    have hle' : layoutAt (layoutF (maxDepth - 1)) ((substs R C targs).getD 0 .unit) = .ok le₀ := hle₀
    rw [← hT, hle] at hle'
    have hlele : le = le₀ := by injection hle'
    subst hlele
    rw [hle] at hl₃
    have hl3 : l₃ = le := by injection hl₃ with h; exact h.symm
    subst hl3
    simp only [FunRef.sig, FunRef.def, Prim.def, subst, Ty.result.injEq] at hout
    have hlτ : l = .slice l₃ := by
      rw [layout_eq R C st hres, hout, layoutAt_slice_ok _ _ l₃ hle] at hl
      injection hl with hl; exact hl.symm
    subst hlτ
    have hpT : (targs.getD 0 .unit).plain := plains_getD targs 0 hpt
    have hlT : layout st.resolve (targs.getD 0 .unit) = .ok l₃ := by rw [layout_eq R C st hres]; exact hle
    have hA0 := hA
    obtain ⟨hsA, hpA, hrA, -⟩ := hA0
    rw [hvals] at hpA hrA
    have hpa : pureE a' = true ∧ pureE len' = true ∧ pureE i' = true ∧ xv.all pureE = true := by simpa using hpA
    obtain ⟨rfl, rfl, hn₃, hr₃, hrC₃⟩ := allocTo_eq halloc
    refine StmtRes.ofRun W₀ R C prog hd _ [.var as.st.next, len']
      (hsA.trans ⟨by omega, hr₃, hrC₃⟩) (by simp [pureE, hpa.2.1]) (fun e he => ?_) hlen (fun env r hr => ?_)
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      · exact Or.inr ⟨hsA.1, hn₃ ▸ Nat.lt_succ_self _⟩
      · exact readsIn_mono (Nat.le_refl _) (by rw [hn₃]; exact Nat.le_succ_of_le (Nat.le_refl _)) _
          (hrA _ (by simp))
    rw [Stmt.execU_call] at hr
    obtain ⟨ys, hys, hcall⟩ := hmodel env
    generalize hxe : xs' env = xe at hys
    cases xe with | cons x₁ xe =>
    cases xe with | cons x₂ xe =>
    cases xe with | cons x₃ xe =>
    cases xe
    have happ := fnApply3 (denote_subst _ targs cargs (Ty.slice (.var 0))) rfl (denote_subst _ targs cargs (.var 0))
      (T := Result ((Ty.slice (.var 0) : Ty N).denote (Ty.argEnv (W₀.instW R C).env targs cargs)))
      (FunRef.impl (N := N) (F := F) (.prim .sliceUpdate) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys x₁ x₂ x₃ hys
    have hm : HEq (callImplR (.prim .sliceUpdate) targs cargs inputs τ h₁ h₂ (args.denote env))
        (Slice.update x₁ x₂ x₃) :=
      hcall.trans (happ.trans (heq_slice_update (tyAt_denote _ targs 0) _ x₁ (cast_heq _ _) x₂ _ x₃ (cast_heq _ _)))
    have hτT : τ.denote (W₀.instW R C).env = (Ty.slice (targs.getD 0 .unit)).denote (W₀.instW R C).env :=
      denote_eq_of_subst W₀ R C hout
    obtain ⟨hi, hrv⟩ := slice_update_ok x₁ x₂ x₃ _ (ofResult_heq hτT _ _ hm r hr)
    have hx₂ : x₂.val < 2 ^ 64 := by have := x₂.hBounds; simpa [hplat] using this
    have hfacts : ∀ fr m loc, ArenaOK m → RelEnv W₀ R C [.slice l₃, l₂, l₃]
        (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim .sliceUpdate)).inputs) xs' fr env m
          (as.vals.map (pval loc)) → ∃ offv,
        pval loc (.bin .mul len' (word l₃.size)) = UInt64.ofNat ((Slice.val x₁).length * l₃.size) ∧
        pval loc (.bin .mul len' (word l₃.size)) = UInt64.ofNat ((Slice.val x₁).length * l₃.size) ∧
        pval loc a' = UInt64.ofNat offv ∧ pval loc i' = UInt64.ofNat x₂.val ∧
        x₂.val < 2 ^ 64 ∧ (Slice.val x₁).length ≤ (Slice.val x₁).length ∧ x₂.val < (Slice.val x₁).length ∧
        offv + (Slice.val x₁).length * l₃.size ≤ top m ∧ xv.length = l₃.size ∧
        (fun fr m offv wx we => we = [UInt64.ofNat (Slice.val x₁).length] ∧
          offv + (Slice.val x₁).length * l₃.size ≤ top m ∧
          (∀ (j : Nat) (hj : j < (Slice.val x₁).length),
            RepF (W₀.instW R C) fr m l₃ (targs.getD 0 .unit) (Slice.val x₁)[j]
              (heapWords m (offv + j * l₃.size) l₃.size)) ∧
          RepF (W₀.instW R C) fr m l₃ (targs.getD 0 .unit) x₃ wx) fr m offv (xv.map (pval loc)) ([len'].map (pval loc)) := by
      intro fr m loc hok hw
      simp only [RelEnv] at hw
      rw [hxe] at hw
      obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, ⟨w₅, w₆, hr₅, hr₆, rfl⟩, rfl⟩, hws⟩ : ∃ w₁ w₂,
          RepF (W₀.instW R C) fr m (.slice l₃) (Ty.slice (targs.getD 0 .unit)) x₁ w₁ ∧
          (∃ w₃ w₄, RepF (W₀.instW R C) fr m l₂ (Ty.scalar (.u .Usize)) x₂ w₃ ∧
            (∃ w₅ w₆, RepF (W₀.instW R C) fr m l₃ (targs.getD 0 .unit) x₃ w₅ ∧ w₆ = [] ∧ w₄ = w₅ ++ w₆) ∧
            w₂ = w₃ ++ w₄) ∧
          as.vals.map (pval loc) = w₁ ++ w₂ := hw
      subst hr₆
      obtain ⟨off, rfl, htop, hel⟩ := Eq.mp (Rep_slice (W₀.instW R C) m w₁ l₃ (targs.getD 0 .unit) x₁) hr₁.1
      -- the elements, within the slice
      have helF : ∀ (j : Nat) (hj : j < (Slice.val x₁).length), RepF (W₀.instW R C) fr m l₃ (targs.getD 0 .unit)
          (Slice.val x₁)[j] (heapWords m (off + j * l₃.size) l₃.size) := fun j hj =>
        RepF.of_rep W₀ R C hres hlT hok (hel j hj) fun _ a ha hf => elem_slice_avoid
          (by have := hok.1; have := hok.2; omega) (slice_length_lt hplat x₁)
          (hr₁.2 (by simpa [Ty.plain, Ty.plainB] using hpT)).2 j hj a ha hf
      obtain ⟨rfl, -⟩ := layoutAt_scalar _ _ _ hl₂ (by decide)
      have hr₃' := Eq.mp (Rep_scalar (W₀.instW R C) m w₃ (.u .Usize) x₂) hr₃.1
      rw [scalarWord_usize hplat x₂] at hr₃'
      subst hr₃'
      have hlen₅ := rep_len W₀ R C hres hpT hlT hr₅.1
      rw [hvals] at hws
      simp only [List.map_cons, List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at hws
      obtain ⟨hwa, hwl, hwi, hxv⟩ := hws
      have hmul : pval loc (.bin .mul len' (word l₃.size)) = UInt64.ofNat ((Slice.val x₁).length * l₃.size) := by
        simp only [pval, L.BinOp.eval, hwl, pval_word, UInt64.ofNat_mul]
        rfl
      refine ⟨off, hmul, hmul, hwa, hwi, hx₂, Nat.le_refl _, hi, htop,
        by rw [← List.length_map (f := pval loc), hxv]; exact hlen₅, ?_, htop, helF, by rw [hxv]; exact hr₅⟩
      simp only [List.map_cons, List.map_nil, hwl]
      rfl
    obtain ⟨Nb, hrun'⟩ := copyStoreV_run W₀ R C prog hal hctxb (RelEnv.mono W₀ R C hW _ _ _) hA l₃.size
      (.bin .mul len' (word l₃.size)) (.bin .mul len' (word l₃.size)) a' i' xv [len']
      (by simp [pureE, hpa.2.1, pureE_word]) (by simp [pureE, hpa.2.1, pureE_word]) hpa.1 hpa.2.2.1 hpa.2.2.2
      (fun e he => by
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.nil_append, List.mem_nil_iff,
          or_false] at he
        rcases he with rfl | rfl | rfl | rfl | he | rfl
        · exact ⟨hrA _ (by simp), trivial⟩
        · exact ⟨hrA _ (by simp), trivial⟩
        · exact hrA _ (by simp)
        · exact hrA _ (by simp)
        · exact hrA _ (by simp [he])
        · exact hrA _ (by simp))
      env (Slice.val x₁).length (Slice.val x₁).length x₂.val
      (fun fr m offv wx we => we = [UInt64.ofNat (Slice.val x₁).length] ∧
          offv + (Slice.val x₁).length * l₃.size ≤ top m ∧
          (∀ (j : Nat) (hj : j < (Slice.val x₁).length),
            RepF (W₀.instW R C) fr m l₃ (targs.getD 0 .unit) (Slice.val x₁)[j]
              (heapWords m (offv + j * l₃.size) l₃.size)) ∧
          RepF (W₀.instW R C) fr m l₃ (targs.getD 0 .unit) x₃ wx)
      (fun fr m m' offv wx we hm ⟨hwe, htop, hel, hx⟩ => ⟨hwe, Nat.le_trans htop hm.le_top,
        fun j hj => by
          have : (j + 1) * l₃.size ≤ (Slice.val x₁).length * l₃.size := Nat.mul_le_mul_right _ hj
          rw [Nat.succ_mul] at this
          rw [heapWords_ext hm (by omega)]
          exact RepF.mono (instW_mono W₀ hW R C) (hel j hj) hm, RepF.mono (instW_mono W₀ hW R C) hx hm⟩)
      hfacts halloc
    refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, off, offv, wx, we, hws, hfresh, hoff, ⟨rfl, htopv, hel, hrx⟩, hidxw, hothers, -⟩ :=
      hrun' fr s₀ hc hfree
    refine ⟨s₁, hrun₁, hfr₁, ?_⟩
    rw [hws]
    refine RepF.of_rep W₀ R C hres hl hfr₁.1.ok ?_ fun _ a ha hf => ?_
    swap
    · -- a fresh block: the elements of the slice, and the new one
      rw [fpW_slice_two _ _ _ _ (slice_length_lt hplat x₁),
        toNat_ofNat_lt (by have := hfr₁.1.ok.1; have := hfr₁.1.ok.2; omega)] at hf
      refine elemsFp_fresh (fun a ha => Nat.lt_of_lt_of_le (hc.below a ha) hfresh) (fun j hj a ha hf' => ?_) a ha hf
      by_cases hji : j = x₂.val
      · subst hji; rw [hidxw] at hf'; exact (hrx.2 hpT).2 a ha hf'
      · rw [hothers j hj hji] at hf'; exact ((hel j hj).2 hpT).2 a ha hf'
    refine (Rep_transport W₀ R C (α' := Ty.slice (targs.getD 0 .unit))
      hpτ hpT hout r _ ((cast_heq _ r).symm.trans (heq_of_eq hrv)) s₁.mem _ _).mpr ?_
    exact Rep_set_slice (W₀.instW R C) s₁.mem l₃ (targs.getD 0 .unit) x₁ x₂ offv (fun j hj => (hel j hj).1) x₃ off hoff
      (by rw [hidxw]; exact hrx.1) hothers
  case vecPush =>
    split at hv
    all_goals first | (cases hv; done) | contradiction | skip
    rename_i a' len' xv _ hvals
    dsimp only at hv
    generalize halloc : allocTo as.st (.bin .mul (.bin .add len' (word 1)) (word le₀.size)) = q at hv
    obtain ⟨sa, o, st₂⟩ := q
    simp only [Pure.pure, Except.pure] at hv
    cases hv
    have hT : subst R C (targs.getD 0 .unit) = (substs R C targs).getD 0 .unit := (getD_substs R C targs 0).symm
    simp only [FunRef.sig, FunRef.def, Prim.def, substs, subst, List.map_nil] at hls₀
    obtain ⟨l₁, ls₁, rfl, hl₁, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀
    obtain ⟨l₃, ls₃, rfl, hl₃, hls₃⟩ := layoutsAt_cons _ _ _ _ hls₁
    obtain rfl := layoutsAt_nil _ _ hls₃
    rcases layoutAt_adt _ _ _ _ _ hl₁ with ⟨τ'', le, -, htg, -, hle, rfl⟩ | ⟨_, _, hTi, -⟩ |
      ⟨hne, -⟩
    rotate_left
    · cases hTi
    · exact absurd rfl hne
    simp only [List.cons.injEq, and_true] at htg
    subst htg
    have hle' : layoutAt (layoutF (maxDepth - 1)) ((substs R C targs).getD 0 .unit) = .ok le₀ := hle₀
    rw [← hT, hle] at hle'
    have hlele : le = le₀ := by injection hle'
    subst hlele
    rw [hle] at hl₃
    have hl3 : l₃ = le := by injection hl₃ with h; exact h.symm
    subst hl3
    simp only [FunRef.sig, FunRef.def, Prim.def, subst, substs, List.map_nil, Ty.result.injEq] at hout
    have hlτ : l = .slice l₃ := by
      rw [layout_eq R C st hres, hout] at hl
      rcases layoutAt_adt _ _ _ _ _ hl with ⟨τ₂, le₂, -, htg₂, -, hle₂, rfl⟩ | ⟨_, _, hTi, -⟩ | ⟨hne, -⟩
      · simp only [List.cons.injEq, and_true] at htg₂
        subst htg₂
        rw [hle] at hle₂; injection hle₂ with h; rw [h]
      · cases hTi
      · exact absurd rfl hne
    subst hlτ
    have hpT : (targs.getD 0 .unit).plain := plains_getD targs 0 hpt
    have hlT : layout st.resolve (targs.getD 0 .unit) = .ok l₃ := by rw [layout_eq R C st hres]; exact hle
    have hA0 := hA
    obtain ⟨hsA, hpA, hrA, -⟩ := hA0
    rw [hvals] at hpA hrA
    have hpa : pureE a' = true ∧ pureE len' = true ∧ xv.all pureE = true := by simpa using hpA
    obtain ⟨rfl, rfl, hn₃, hr₃, hrC₃⟩ := allocTo_eq halloc
    refine StmtRes.ofRun W₀ R C prog hd _ [.var as.st.next, .bin .add len' (word 1)]
      (hsA.trans ⟨by omega, hr₃, hrC₃⟩) (by simp [pureE, hpa.2.1, pureE_word]) (fun e he => ?_) hlen
      (fun env r hr => ?_)
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      · exact Or.inr ⟨hsA.1, hn₃ ▸ Nat.lt_succ_self _⟩
      · exact ⟨readsIn_mono (Nat.le_refl _) (by rw [hn₃]; exact Nat.le_succ_of_le (Nat.le_refl _)) _
          (hrA _ (by simp)), trivial⟩
    rw [Stmt.execU_call] at hr
    obtain ⟨ys, hys, hcall⟩ := hmodel env
    generalize hxe : xs' env = xe at hys
    cases xe with | cons x₁ xe =>
    cases xe with | cons x₂ xe =>
    cases xe
    have happ := fnApply2 (denote_subst _ targs cargs (Ty.adt (.builtin .vec) [.var 0] []))
      (denote_subst _ targs cargs (.var 0))
      (T := Result ((Ty.adt (.builtin .vec) [.var 0] [] : Ty N).denote (Ty.argEnv (W₀.instW R C).env targs cargs)))
      (FunRef.impl (N := N) (F := F) (.prim .vecPush) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys x₁ x₂ hys
    have hm : HEq (callImplR (.prim .vecPush) targs cargs inputs τ h₁ h₂ (args.denote env))
        (alloc.vec.Vec.push x₁ x₂) :=
      hcall.trans (happ.trans (heq_vec_push (tyAt_denote _ targs 0) _ x₁ (cast_heq _ _) _ x₂ (cast_heq _ _)))
    have hτT : τ.denote (W₀.instW R C).env =
        (Ty.adt (.builtin .vec) [targs.getD 0 .unit] []).denote (W₀.instW R C).env :=
      denote_eq_of_subst W₀ R C hout
    have hrv := vec_push_ok x₁ x₂ _ (ofResult_heq hτT _ _ hm r hr)
    have hL : (alloc.vec.Vec.val x₁).length < 2 ^ 64 := slice_length_lt hplat x₁.slice
    have hfacts : ∀ fr m loc, ArenaOK m → RelEnv W₀ R C [.slice l₃, l₃]
        (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim .vecPush)).inputs) xs' fr env m
          (as.vals.map (pval loc)) → ∃ offv,
        pval loc (.bin .mul (.bin .add len' (word 1)) (word l₃.size)) =
          UInt64.ofNat (((alloc.vec.Vec.val x₁).length + 1) * l₃.size) ∧
        pval loc (.bin .mul len' (word l₃.size)) = UInt64.ofNat ((alloc.vec.Vec.val x₁).length * l₃.size) ∧
        pval loc a' = UInt64.ofNat offv ∧ pval loc len' = UInt64.ofNat (alloc.vec.Vec.val x₁).length ∧
        (alloc.vec.Vec.val x₁).length < 2 ^ 64 ∧
        (alloc.vec.Vec.val x₁).length ≤ (alloc.vec.Vec.val x₁).length + 1 ∧
        (alloc.vec.Vec.val x₁).length < (alloc.vec.Vec.val x₁).length + 1 ∧
        offv + (alloc.vec.Vec.val x₁).length * l₃.size ≤ top m ∧ xv.length = l₃.size ∧
        (fun fr m offv wx we => we = [UInt64.ofNat ((alloc.vec.Vec.val x₁).length + 1)] ∧
          offv + (alloc.vec.Vec.val x₁).length * l₃.size ≤ top m ∧
          (∀ (j : Nat) (hj : j < (alloc.vec.Vec.val x₁).length),
            RepF (W₀.instW R C) fr m l₃ (targs.getD 0 .unit) (alloc.vec.Vec.val x₁)[j]
              (heapWords m (offv + j * l₃.size) l₃.size)) ∧
          RepF (W₀.instW R C) fr m l₃ (targs.getD 0 .unit) x₂ wx) fr m offv (xv.map (pval loc))
          ([L.Expr.bin .add len' (word 1)].map (pval loc)) := by
      intro fr m loc hok hw
      simp only [RelEnv] at hw
      rw [hxe] at hw
      obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, hr₄, rfl⟩, hws⟩ : ∃ w₁ w₂,
          RepF (W₀.instW R C) fr m (.slice l₃) (Ty.adt (.builtin .vec) [targs.getD 0 .unit] []) x₁ w₁ ∧
          (∃ w₃ w₄, RepF (W₀.instW R C) fr m l₃ (targs.getD 0 .unit) x₂ w₃ ∧ w₄ = [] ∧ w₂ = w₃ ++ w₄) ∧
          as.vals.map (pval loc) = w₁ ++ w₂ := hw
      subst hr₄
      obtain ⟨off, rfl, htop, hel⟩ := Eq.mp (Rep_vec (W₀.instW R C) m w₁ l₃ (targs.getD 0 .unit) x₁) hr₁.1
      -- the elements, within the vector
      have helF : ∀ (j : Nat) (hj : j < (alloc.vec.Vec.val x₁).length), RepF (W₀.instW R C) fr m l₃
          (targs.getD 0 .unit) (alloc.vec.Vec.val x₁)[j] (heapWords m (off + j * l₃.size) l₃.size) := fun j hj =>
        RepF.of_rep W₀ R C hres hlT hok (hel j hj) fun _ a ha hf => elem_slice_avoid
          (by have := hok.1; have := hok.2; omega) hL
          (hr₁.2 (by simpa [Ty.plain, Ty.plainB, Tys.plainB] using hpT)).2 j hj a ha hf
      have hlen₃ := rep_len W₀ R C hres hpT hlT hr₃.1
      rw [hvals] at hws
      simp only [List.map_cons, List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at hws
      obtain ⟨hwa, hwl, hxv⟩ := hws
      have hadd : pval loc (.bin .add len' (word 1)) = UInt64.ofNat ((alloc.vec.Vec.val x₁).length + 1) := by
        simp only [pval, L.BinOp.eval, hwl, pval_word, UInt64.ofNat_add]
        rfl
      refine ⟨off, ?_, ?_, hwa, hwl, hL, Nat.le_succ _, Nat.lt_succ_self _, htop,
        by rw [← List.length_map (f := pval loc), hxv]; exact hlen₃, ?_, htop, helF, by rw [hxv]; exact hr₃⟩
      · show L.BinOp.eval .mul (pval loc (.bin .add len' (word 1))) (pval loc (word l₃.size)) = _
        rw [hadd, pval_word]
        simp only [L.BinOp.eval, UInt64.ofNat_mul]
      · simp only [pval, L.BinOp.eval, hwl, pval_word, UInt64.ofNat_mul]
        rfl
      · simp only [List.map_cons, List.map_nil, hadd]
    obtain ⟨Nb, hrun'⟩ := copyStoreV_run W₀ R C prog hal hctxb (RelEnv.mono W₀ R C hW _ _ _) hA l₃.size
      (.bin .mul (.bin .add len' (word 1)) (word l₃.size)) (.bin .mul len' (word l₃.size)) a' len' xv
      [.bin .add len' (word 1)]
      (by simp [pureE, hpa.2.1, pureE_word]) (by simp [pureE, hpa.2.1, pureE_word]) hpa.1 hpa.2.1 hpa.2.2
      (fun e he => by
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.nil_append, List.mem_nil_iff,
          or_false] at he
        rcases he with rfl | rfl | rfl | rfl | he | rfl
        · exact ⟨⟨hrA _ (by simp), trivial⟩, trivial⟩
        · exact ⟨hrA _ (by simp), trivial⟩
        · exact hrA _ (by simp)
        · exact hrA _ (by simp)
        · exact hrA _ (by simp [he])
        · exact ⟨hrA _ (by simp), trivial⟩)
      env ((alloc.vec.Vec.val x₁).length + 1) (alloc.vec.Vec.val x₁).length (alloc.vec.Vec.val x₁).length
      (fun fr m offv wx we => we = [UInt64.ofNat ((alloc.vec.Vec.val x₁).length + 1)] ∧
          offv + (alloc.vec.Vec.val x₁).length * l₃.size ≤ top m ∧
          (∀ (j : Nat) (hj : j < (alloc.vec.Vec.val x₁).length),
            RepF (W₀.instW R C) fr m l₃ (targs.getD 0 .unit) (alloc.vec.Vec.val x₁)[j]
              (heapWords m (offv + j * l₃.size) l₃.size)) ∧
          RepF (W₀.instW R C) fr m l₃ (targs.getD 0 .unit) x₂ wx)
      (fun fr m m' offv wx we hm ⟨hwe, htop, hel, hx⟩ => ⟨hwe, Nat.le_trans htop hm.le_top,
        fun j hj => by
          have : (j + 1) * l₃.size ≤ (alloc.vec.Vec.val x₁).length * l₃.size := Nat.mul_le_mul_right _ hj
          rw [Nat.succ_mul] at this
          rw [heapWords_ext hm (by omega)]
          exact RepF.mono (instW_mono W₀ hW R C) (hel j hj) hm, RepF.mono (instW_mono W₀ hW R C) hx hm⟩)
      hfacts halloc
    refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, off, offv, wx, we, hws, hfresh, hoff, ⟨rfl, htopv, hel, hrx⟩, hidxw, hothers, -⟩ :=
      hrun' fr s₀ hc hfree
    refine ⟨s₁, hrun₁, hfr₁, ?_⟩
    rw [hws]
    have hpV : (Ty.adt (.builtin .vec) [targs.getD 0 .unit] [] : Ty N).plain := by
      simp only [Ty.plain, Ty.plainB, Tys.plainB, Bool.and_true]; exact hpT
    have hL' : (alloc.vec.Vec.val x₁).length + 1 < 2 ^ 64 := by
      have h := congrArg List.length hrv
      rw [List.length_append] at h
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq h.symm) (slice_length_lt hplat (alloc.vec.Vec.slice _))
    refine RepF.of_rep W₀ R C hres hl hfr₁.1.ok ?_ fun _ a ha hf => ?_
    swap
    · -- a fresh block: the elements of the vector, and the new one
      rw [fpW_slice_two _ _ _ _ hL',
        toNat_ofNat_lt (by have := hfr₁.1.ok.1; have := hfr₁.1.ok.2; omega)] at hf
      refine elemsFp_fresh (fun a ha => Nat.lt_of_lt_of_le (hc.below a ha) hfresh) (fun j hj a ha hf' => ?_) a ha hf
      by_cases hji : j = (alloc.vec.Vec.val x₁).length
      · subst hji; rw [hidxw] at hf'; exact (hrx.2 hpT).2 a ha hf'
      · have hj' : j < (alloc.vec.Vec.val x₁).length := by omega
        rw [hothers j hj' hji] at hf'; exact ((hel j hj').2 hpT).2 a ha hf'
    refine (Rep_transport W₀ R C (α' := Ty.adt (.builtin .vec) [targs.getD 0 .unit] [])
      hpτ hpV hout r (cast hτT r) (cast_heq hτT r).symm s₁.mem _ _).mpr ?_
    exact Rep_vec_push (W₀.instW R C) s₁.mem l₃ (targs.getD 0 .unit) x₁ _ x₂ hrv offv (fun j hj => (hel j hj).1) off hoff
      ((congrArg (Rep (W₀.instW R C) s₁.mem l₃ (targs.getD 0 .unit) x₂) hidxw).mpr hrx.1)
      (fun j hj => hothers j hj (Nat.ne_of_lt hj))
  case divCeil ty =>
    split at hv
    all_goals first | (cases hv; done) | contradiction | skip
    rename_i a' b' heq hvals
    cases heq
    split at hv
    · cases hv
    rename_i hty
    simp only [callTo] at hv
    generalize hfr1 : fresh as.st 1 = q at hv
    obtain ⟨ls, st₂⟩ := q
    simp only [Pure.pure, Except.pure] at hv
    cases hv
    have hf' := fresh_spec as.st 1
    rw [hfr1] at hf'; simp only at hf'
    obtain ⟨hnd, hlsl, hrange, hn₂, hr₂, hrC₂⟩ := hf'
    obtain ⟨q₁, rfl⟩ : ∃ q₁, ls = [q₁] := by
      rcases ls with _ | ⟨q₁, _ | ⟨_, _⟩⟩ <;> simp at hlsl
      exact ⟨q₁, rfl⟩
    obtain ⟨hq₁a, hq₁b⟩ := hrange q₁ (by simp)
    simp only [List.head!_cons]
    -- the layouts: two words, one word
    have hls₀' : layoutsAt (layoutF (maxDepth - 1))
        (substs R C (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim (.divCeil ty))).inputs)) =
        .ok [.word, .word] := by
      cases ty <;> first | exact absurd rfl hty | rfl
    rw [hls₀'] at hls₀; cases hls₀
    simp only [FunRef.sig, FunRef.def, Prim.def, subst, substs, List.map_nil, Ty.result.injEq] at hout
    have hlout : layoutAt (layoutF (maxDepth - 1)) (Ty.scalar (N := N) (.u ty)) = .ok .word := by
      cases ty <;> first | exact absurd rfl hty | rfl
    have hlτ : l = .word := by
      rw [layout_eq R C st hres, hout, hlout] at hl; injection hl with hl; exact hl.symm
    subst hlτ
    have hA0 := hA
    obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA0
    rw [hvals] at hpA hrA
    have hpa : pureE a' = true ∧ pureE b' = true := by simpa using hpA
    have hra : readsIn ctx st.next as.st.next a' := hrA a' (by simp)
    have hrb : readsIn ctx st.next as.st.next b' := hrA b' (by simp)
    have hra' := readsIn_mono (Nat.le_refl _) (by omega : as.st.next ≤ as.st.next + 1) a' hra
    have hrb' := readsIn_mono (Nat.le_refl _) (by omega : as.st.next ≤ as.st.next + 1) b' hrb
    have hrq : readsIn ctx st.next (as.st.next + 1) (.var q₁) := Or.inr ⟨by have := hsA.1; omega, by omega⟩
    refine StmtRes.ofRun W₀ R C prog hd _ _ (hsA.trans ⟨by omega, hr₂, hrC₂⟩)
      (by simp [pureE, hpa.1, hpa.2]) (fun e he => ?_) hlen (fun env r hr => ?_)
    · simp only [List.mem_singleton] at he
      subst he
      rw [hn₂]
      exact readsIn_bin _ _ _ hrq (readsIn_cmpw _ _ _ hra' (readsIn_bin _ _ _ hrq hrb'))
    rw [Stmt.execU_call] at hr
    obtain ⟨ys, hys, hcall⟩ := hmodel env
    obtain ⟨NA, hrunA⟩ := hrunA env
    refine ⟨NA, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc hfree
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe with | cons x₂ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, hr₄, rfl⟩, hws⟩ : ∃ w₁ w₂,
        RepF (W₀.instW R C) fr s₁.mem .word (Ty.scalar (.u ty)) x₁ w₁ ∧
        (∃ w₃ w₄, RepF (W₀.instW R C) fr s₁.mem .word (Ty.scalar (.u ty)) x₂ w₃ ∧ w₄ = [] ∧ w₂ = w₃ ++ w₄) ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₄
    have hr₁' := Eq.mp (Rep_scalar (W₀.instW R C) s₁.mem w₁ (.u ty) x₁) hr₁.1
    have hr₃' := Eq.mp (Rep_scalar (W₀.instW R C) s₁.mem w₃ (.u ty) x₂) hr₃.1
    subst hr₁' hr₃'
    rw [hvals] at hws
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.cons.injEq,
      and_true] at hws
    obtain ⟨hwa, hwb⟩ := hws
    -- the model: the ceiling division
    have happ := fnApply2 (rfl : UScalar ty = UScalar ty) rfl (T := Result (UScalar ty))
      (FunRef.impl (N := N) (F := F) (.prim (.divCeil ty)) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys x₁ x₂ hys
    have hτT : τ.denote (W₀.instW R C).env = UScalar ty :=
      denote_eq_of_subst W₀ R C (α' := Ty.scalar (.u ty)) hout
    have hdc := ofResult_heq hτT _ _ (hcall.trans happ) r hr
    obtain ⟨hne, hword⟩ := div_ceil_word hplat ty hty x₁ x₂ (cast hτT r) hdc
    -- the call of the division routine
    obtain ⟨n, hn⟩ := hdiv.1 (scalarWord (.u ty) x₁) (scalarWord (.u ty) x₂) s₁.mem hne
    have hinv := invoke_of_run prog n "__udiv64" _ s₁ _ _ hn
    have hargs : [a', b'].map (pval s₁.loc) = [scalarWord (.u ty) x₁, scalarWord (.u ty) x₂] := by
      simp [hwa, hwb]
    rw [← hargs] at hinv
    have hexec := exec_call prog n [q₁] "__udiv64" [a', b'] (by simp [hpa.1, hpa.2]) s₁ _ _ hinv
    obtain ⟨hm, hout₂, hmap⟩ := setLocs_spec [q₁] [scalarWord (.u ty) x₁ / scalarWord (.u ty) x₂]
      { mem := s₁.mem, loc := s₁.loc } (by simp) rfl
    have hfrs : ∀ e, readsIn ctx st.next as.st.next e →
        pval (({ mem := s₁.mem, loc := s₁.loc } : L.St).setLocs [q₁]
          [scalarWord (.u ty) x₁ / scalarWord (.u ty) x₂]).loc e = pval s₁.loc e := fun e he =>
      pval_frame ctx st.next as.st.next s₁.loc _
        (fun ls' hls' x hx => hout₂ x (fun hxl => by
          have hx1 : x = q₁ := List.mem_singleton.mp hxl
          have := hctxb ls' hls' x hx; have := hsA.1; omega))
        (fun x _ hx2 => hout₂ x (fun hxl => by
          have hx1 : x = q₁ := List.mem_singleton.mp hxl
          omega)) e he
    refine ⟨_, RunsTo.append hrun₁ (RunsTo.cons ⟨n + 1, hexec⟩ (RunsTo.nil _ _)),
      ⟨by rw [hm]; exact hfr₁.1, by rw [hm]; exact hfr₁.2.1, fun x hx => ?_⟩, ?_⟩
    · exact (hout₂ x (fun hxl => by
        have hx1 : x = q₁ := List.mem_singleton.mp hxl
        have := hsA.1; omega)).trans (hfr₁.2.2 x hx)
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
      simp only [List.map_cons, List.map_nil, pval, L.BinOp.eval, hmap, hfrs a' hra, hfrs b' hrb, hwa, hwb]
      rw [← hword]
      refine RepF.of_rep_noBlock W₀ R C hres hl hfr₁.1.ok ?_ rfl
      rw [hm]
      refine (Rep_transport W₀ R C (α' := Ty.scalar (.u ty)) hpτ rfl hout r (cast hτT r) (cast_heq _ _).symm
        s₁.mem .word _).mpr ?_
      exact (Rep_scalar (W₀.instW R C) s₁.mem _ (.u ty) _).mpr rfl
  case rangeNext ty =>
    split at hv
    all_goals first | (cases hv; done) | contradiction | skip
    rename_i s' e' heq hvals
    cases heq
    split at hv
    · cases hv
    rename_i hty
    generalize hfr4 : fresh as.st 4 = q at hv
    obtain ⟨ls, st₂⟩ := q
    simp only [Pure.pure, Except.pure] at hv
    cases hv
    have hf' := fresh_spec as.st 4
    rw [hfr4] at hf'; simp only at hf'
    obtain ⟨hnd, hlsl, hrange, hn₂, hr₂, hrC₂⟩ := hf'
    have hls₀' : layoutsAt (layoutF (maxDepth - 1))
        (substs R C (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim (.rangeNext ty))).inputs)) =
        .ok [.adt false [[.word, .word]]] := by
      cases ty <;> first | exact absurd rfl hty | rfl
    rw [hls₀'] at hls₀; cases hls₀
    simp only [FunRef.sig, FunRef.def, Prim.def, subst, substs, List.map_nil, Ty.result.injEq] at hout
    have hlout : layoutAt (layoutF (maxDepth - 1)) (Ty.tuple [Ty.adt (N := N) (.builtin .option) [.scalar (.u ty)] [],
        .adt (.builtin .range) [.scalar (.u ty)] []]) =
        .ok (.tuple [.adt true [[], [.word]], .adt false [[.word, .word]]]) := by
      cases ty <;> first | exact absurd rfl hty | rfl
    have hlτ : l = .tuple [.adt true [[], [.word]], .adt false [[.word, .word]]] := by
      rw [layout_eq R C st hres, hout, hlout] at hl; injection hl with hl; exact hl.symm
    subst hlτ
    have hA0 := hA
    obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA0
    rw [hvals] at hpA hrA
    have hpa : pureE s' = true ∧ pureE e' = true := by simpa using hpA
    refine StmtRes.ofRun W₀ R C prog hd _ (vars ls) (hsA.trans ⟨by omega, hr₂, hrC₂⟩) (vars_pure _)
      (fun e he => ?_) hlen (fun env r hr => ?_)
    · simp only [vars, List.mem_map] at he
      obtain ⟨x, hx, rfl⟩ := he
      exact Or.inr ⟨Nat.le_trans hsA.1 (hrange x hx).1, by rw [hn₂]; exact (hrange x hx).2⟩
    rw [Stmt.execU_call] at hr
    obtain ⟨ys, hys, hcall⟩ := hmodel env
    obtain ⟨NA, hrunA⟩ := hrunA env
    refine ⟨NA, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc hfree
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, hr₂, hws⟩ : ∃ w₁ w₂, RepF (W₀.instW R C) fr s₁.mem (.adt false [[.word, .word]])
        (Ty.adt (.builtin .range) [.scalar (.u ty)] []) x₁ w₁ ∧ w₂ = [] ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₂
    have hr₁' := (Rep_range_u ty (W₀.instW R C) s₁.mem x₁ w₁).mp hr₁.1
    subst hr₁'
    rw [hvals] at hws
    simp only [List.map_cons, List.map_nil, List.append_nil, List.cons.injEq, and_true] at hws
    obtain ⟨hws, hwe⟩ := hws
    -- the model
    have happ := fnApply1 (denote_subst _ targs cargs (Ty.adt (.builtin .range) [.scalar (.u ty)] []))
      (T := (Ty.result (.tuple [.adt (.builtin .option) [.scalar (.u ty)] [],
        .adt (.builtin .range) [.scalar (.u ty)] []]) : Ty N).denote (Ty.argEnv (W₀.instW R C).env targs cargs))
      (FunRef.impl (N := N) (F := F) (.prim (.rangeNext ty)) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys x₁ hys
    have hτT : τ.denote (W₀.instW R C).env = (Option (UScalar ty) × core.ops.range.Range (UScalar ty)) :=
      denote_eq_of_subst W₀ R C (α' := Ty.tuple [.adt (.builtin .option) [.scalar (.u ty)] [],
        .adt (.builtin .range) [.scalar (.u ty)] []]) hout
    have hnext := ofResult_heq hτT _ _ (hcall.trans happ) r hr
    generalize hrr : cast hτT r = rr at hnext
    obtain ⟨o, r'⟩ := rr
    have hx₁s := uscalar_lt_word hplat ty hty x₁.start
    have hx₁e := uscalar_lt_word hplat ty hty x₁.end
    -- the conditional
    have hcv : cval s₁.loc (.cmp .ult s' e') = decide (x₁.start.val < x₁.end.val) := by
      simp only [cval, hws, hwe, L.Cmp.eval, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' hx₁s,
        UInt64.toNat_ofNat_of_lt' hx₁e]
    have hfrs : ∀ (loc : L.Locals), (∀ y, y ∉ ls → loc y = s₁.loc y) → ∀ e ∈ [s', e'], pval loc e = pval s₁.loc e :=
      fun loc hloc e he => pval_frame ctx st.next as.st.next s₁.loc loc
        (fun ls' hls' x hx => hloc x (fun hxl => by
          have := hctxb ls' hls' x hx; have := (hrange x hxl).1; have := hsA.1; omega))
        (fun x _ hx2 => hloc x (fun hxl => by have := (hrange x hxl).1; omega)) e (hrA e (by simpa using he))
    have hn := range_next_u_ok ty x₁ o r' hnext
    have hr' : HEq r (o, r') := (cast_heq hτT r).symm.trans (heq_of_eq hrr)
    have hpc : pureC (.cmp .ult s' e') = true := by simp [pureC, hpa.1, hpa.2]
    have hframe : ∀ s₂ : L.St, s₂.mem = s₁.mem → (∀ y, y ∉ ls → s₂.loc y = s₁.loc y) → Frame st.next NA s₀ s₂ :=
      fun s₂ hm₂ hout₂ => ⟨hm₂ ▸ hfr₁.1, hm₂ ▸ hfr₁.2.1, fun y hy =>
        (hout₂ y (fun hyl => by have := (hrange y hyl).1; have := hsA.1; omega)).trans (hfr₁.2.2 y hy)⟩
    rcases hn with ⟨hlt, rfl, hr's, hr'e⟩ | ⟨hlt, rfl, rfl⟩
    · obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog ls [word 1, s', .bin .add s' (word 1), e']
        (by rw [hlsl]; rfl) hnd (by simp [pureE, pureE_word, hpa.1, hpa.2]) s₁ (fun loc hloc e he => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
          rcases he with rfl | rfl | rfl | rfl
          · rfl
          · exact hfrs loc hloc _ (by simp)
          · simp only [pval, L.BinOp.eval]; rw [hfrs loc hloc s' (by simp)]; rfl
          · exact hfrs loc hloc _ (by simp))
      refine ⟨s₂, RunsTo.append hrun₁ (RunsTo.single (RunsTo.ite_true hpc (by rw [hcv]; simpa using hlt) hrun₂)),
        hframe s₂ hm₂ hout₂, ?_⟩
      rw [vars_map_pval, hmap₂, hm₂]
      refine RepF.of_rep_noBlock W₀ R C hres hl hfr₁.1.ok ?_ rfl
      refine (Rep_transport W₀ R C (α' := Ty.tuple [.adt (.builtin .option) [.scalar (.u ty)] [],
        .adt (.builtin .range) [.scalar (.u ty)] []]) hpτ rfl hout r (some x₁.start, r') hr' s₁.mem _ _).mpr ?_
      rw [Rep_tuple, RepTuple_cons]
      refine ⟨[1, UInt64.ofNat x₁.start.val], [UInt64.ofNat r'.start.val, UInt64.ofNat r'.end.val],
        (Rep_option_u ty _ _ _ _).mpr rfl, ?_, ?_⟩
      · rw [RepTuple_one]; exact (Rep_range_u ty _ _ _ _).mpr rfl
      · simp only [List.map_cons, List.map_nil, pval_word, hws, hwe, pval, L.BinOp.eval, hr's, hr'e,
          List.cons_append, List.nil_append]
        simp [UInt64.ofNat_add]
    · obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog ls [word 0, word 0, s', e']
        (by rw [hlsl]; rfl) hnd (by simp [pureE, pureE_word, hpa.1, hpa.2]) s₁ (fun loc hloc e he => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
          rcases he with rfl | rfl | rfl | rfl
          · rfl
          · rfl
          · exact hfrs loc hloc _ (by simp)
          · exact hfrs loc hloc _ (by simp))
      refine ⟨s₂, RunsTo.append hrun₁ (RunsTo.single (RunsTo.ite_false hpc (by rw [hcv]; simpa using hlt) hrun₂)),
        hframe s₂ hm₂ hout₂, ?_⟩
      rw [vars_map_pval, hmap₂, hm₂]
      refine RepF.of_rep_noBlock W₀ R C hres hl hfr₁.1.ok ?_ rfl
      refine (Rep_transport W₀ R C (α' := Ty.tuple [.adt (.builtin .option) [.scalar (.u ty)] [],
        .adt (.builtin .range) [.scalar (.u ty)] []]) hpτ rfl hout r (none, r') hr' s₁.mem _ _).mpr ?_
      rw [Rep_tuple, RepTuple_cons]
      refine ⟨[0, 0], [UInt64.ofNat r'.start.val, UInt64.ofNat r'.end.val],
        (Rep_option_u ty _ _ _ _).mpr rfl, ?_, ?_⟩
      · rw [RepTuple_one]; exact (Rep_range_u ty _ _ _ _).mpr rfl
      · simp only [List.map_cons, List.map_nil, pval_word, hws, hwe, List.cons_append, List.nil_append]
        rfl
  case sliceIter =>
    split at hv
    all_goals first | (cases hv; done) | contradiction | skip
    rename_i s' len' _ hvals
    simp only [Pure.pure, Except.pure] at hv
    cases hv
    have hT : subst R C (targs.getD 0 .unit) = (substs R C targs).getD 0 .unit := (getD_substs R C targs 0).symm
    simp only [FunRef.sig, FunRef.def, Prim.def, substs, subst] at hls₀
    obtain ⟨l₁, ls₁, rfl, hl₁, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀
    obtain rfl := layoutsAt_nil _ _ hls₁
    obtain ⟨le, hle, rfl⟩ := layoutAt_slice _ _ _ hl₁
    simp only [FunRef.sig, FunRef.def, Prim.def, subst, substs, List.map, Ty.result.injEq] at hout
    have hlτ : l = .iter le := by
      rw [layout_eq R C st hres, hout, layoutAt_iter_ok _ _ le hle] at hl; injection hl with hl; exact hl.symm
    subst hlτ
    have hpT : (targs.getD 0 .unit).plain := plains_getD targs 0 hpt
    have hpI : (Ty.adt (.builtin .sliceIter) [targs.getD 0 .unit] [] : Ty N).plain := by
      simp only [Ty.plain, Ty.plainB, Tys.plainB, Bool.and_true]; exact hpT
    obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
    rw [hvals] at hpA hrA
    have hpa : pureE s' = true ∧ pureE len' = true := by simpa using hpA
    refine StmtRes.ofRun W₀ R C prog hd _ [s', len', word 0] hsA (by simp [hpa.1, hpa.2, pureE_word])
      (fun e he => ?_) hlen (fun env r hr => ?_)
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hrA _ (by simp)
      · exact hrA _ (by simp)
      · exact readsIn_word ctx _ _ 0
    rw [Stmt.execU_call] at hr
    obtain ⟨ys, hys, hcall⟩ := hmodel env
    obtain ⟨NA, hrunA⟩ := hrunA env
    refine ⟨NA, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc hfree
    refine ⟨s₁, hrun₁, hfr₁, ?_⟩
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, hr₂, hws⟩ : ∃ w₁ w₂, RepF (W₀.instW R C) fr s₁.mem (.slice le) (Ty.slice (targs.getD 0 .unit))
        x₁ w₁ ∧ w₂ = [] ∧ as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₂
    rw [List.append_nil, hvals] at hws
    -- the model: the iterator at the index `0`
    have happ := fnApply1 (denote_subst _ targs cargs (Ty.slice (.var 0)))
      (T := (Ty.result (.adt (.builtin .sliceIter) [.var 0] []) : Ty N).denote (Ty.argEnv (W₀.instW R C).env targs cargs))
      (FunRef.impl (N := N) (F := F) (.prim .sliceIter) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys x₁ hys
    have hm : HEq (callImplR (.prim .sliceIter) targs cargs inputs τ h₁ h₂ (args.denote env)) (core.slice.Slice.iter x₁) :=
      hcall.trans (happ.trans (heq_slice_iter (tyAt_denote _ targs 0) _ x₁ (cast_heq _ _)))
    have hτT : τ.denote (W₀.instW R C).env = core.slice.iter.Iter ((targs.getD 0 .unit).denote (W₀.instW R C).env) :=
      denote_eq_of_subst W₀ R C (α' := Ty.adt (.builtin .sliceIter) [targs.getD 0 .unit] []) hout
    have hnext := ofResult_heq hτT _ _ hm r hr
    have hrv : cast hτT r = ⟨x₁, 0⟩ := by
      have e : core.slice.Slice.iter x₁ = Result.ok ⟨x₁, 0⟩ := rfl
      rw [e] at hnext
      exact (Eq.mp Result.ok.injEq hnext).symm
    have e2 : [s', len', word 0].map (pval s₁.loc) = w₁ ++ [UInt64.ofNat 0] := by
      rw [← hws]; simp [pval_word]
    rw [e2]
    -- the iterator reads what the slice reads
    have hw2 : w₁.length = 2 := by rw [← hws]; rfl
    refine RepF.of_rep W₀ R C hres hl hfr₁.1.ok ?_ fun _ a ha hf =>
      (hr₁.2 (by simpa [Ty.plain, Ty.plainB] using hpT)).2 a ha ((fpW_iter_of_slice _ _ _ hw2 _ _).mp hf)
    refine (Rep_transport W₀ R C (α' := Ty.adt (.builtin .sliceIter) [targs.getD 0 .unit] []) hpτ hpI hout r
      ⟨x₁, 0⟩ ((cast_heq hτT r).symm.trans (heq_of_eq hrv)) s₁.mem _ _).mpr ?_
    exact Rep_slice_iter _ s₁.mem le (targs.getD 0 .unit) x₁ 0 (Nat.zero_le _) w₁ hr₁.1
  case sliceIntoIter =>
    split at hv
    all_goals first | (cases hv; done) | contradiction | skip
    rename_i s' len' _ hvals
    simp only [Pure.pure, Except.pure] at hv
    cases hv
    have hT : subst R C (targs.getD 0 .unit) = (substs R C targs).getD 0 .unit := (getD_substs R C targs 0).symm
    simp only [FunRef.sig, FunRef.def, Prim.def, substs, subst] at hls₀
    obtain ⟨l₁, ls₁, rfl, hl₁, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀
    obtain rfl := layoutsAt_nil _ _ hls₁
    obtain ⟨le, hle, rfl⟩ := layoutAt_slice _ _ _ hl₁
    simp only [FunRef.sig, FunRef.def, Prim.def, subst, substs, List.map, Ty.result.injEq] at hout
    have hlτ : l = .iter le := by
      rw [layout_eq R C st hres, hout, layoutAt_iter_ok _ _ le hle] at hl; injection hl with hl; exact hl.symm
    subst hlτ
    have hpT : (targs.getD 0 .unit).plain := plains_getD targs 0 hpt
    have hpI : (Ty.adt (.builtin .sliceIter) [targs.getD 0 .unit] [] : Ty N).plain := by
      simp only [Ty.plain, Ty.plainB, Tys.plainB, Bool.and_true]; exact hpT
    obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
    rw [hvals] at hpA hrA
    have hpa : pureE s' = true ∧ pureE len' = true := by simpa using hpA
    refine StmtRes.ofRun W₀ R C prog hd _ [s', len', word 0] hsA (by simp [hpa.1, hpa.2, pureE_word])
      (fun e he => ?_) hlen (fun env r hr => ?_)
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hrA _ (by simp)
      · exact hrA _ (by simp)
      · exact readsIn_word ctx _ _ 0
    rw [Stmt.execU_call] at hr
    obtain ⟨ys, hys, hcall⟩ := hmodel env
    obtain ⟨NA, hrunA⟩ := hrunA env
    refine ⟨NA, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc hfree
    refine ⟨s₁, hrun₁, hfr₁, ?_⟩
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, hr₂, hws⟩ : ∃ w₁ w₂, RepF (W₀.instW R C) fr s₁.mem (.slice le) (Ty.slice (targs.getD 0 .unit))
        x₁ w₁ ∧ w₂ = [] ∧ as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₂
    rw [List.append_nil, hvals] at hws
    -- the model: the iterator at the index `0`
    have happ := fnApply1 (denote_subst _ targs cargs (Ty.slice (.var 0)))
      (T := (Ty.result (.adt (.builtin .sliceIter) [.var 0] []) : Ty N).denote (Ty.argEnv (W₀.instW R C).env targs cargs))
      (FunRef.impl (N := N) (F := F) (.prim .sliceIntoIter) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys x₁ hys
    have hm : HEq (callImplR (.prim .sliceIntoIter) targs cargs inputs τ h₁ h₂ (args.denote env)) (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter x₁) :=
      hcall.trans (happ.trans (heq_slice_into_iter (tyAt_denote _ targs 0) _ x₁ (cast_heq _ _)))
    have hτT : τ.denote (W₀.instW R C).env = core.slice.iter.Iter ((targs.getD 0 .unit).denote (W₀.instW R C).env) :=
      denote_eq_of_subst W₀ R C (α' := Ty.adt (.builtin .sliceIter) [targs.getD 0 .unit] []) hout
    have hnext := ofResult_heq hτT _ _ hm r hr
    have hrv : cast hτT r = ⟨x₁, 0⟩ := by
      have e : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter x₁ = Result.ok ⟨x₁, 0⟩ := rfl
      rw [e] at hnext
      exact (Eq.mp Result.ok.injEq hnext).symm
    have e2 : [s', len', word 0].map (pval s₁.loc) = w₁ ++ [UInt64.ofNat 0] := by
      rw [← hws]; simp [pval_word]
    rw [e2]
    -- the iterator reads what the slice reads
    have hw2 : w₁.length = 2 := by rw [← hws]; rfl
    refine RepF.of_rep W₀ R C hres hl hfr₁.1.ok ?_ fun _ a ha hf =>
      (hr₁.2 (by simpa [Ty.plain, Ty.plainB] using hpT)).2 a ha ((fpW_iter_of_slice _ _ _ hw2 _ _).mp hf)
    refine (Rep_transport W₀ R C (α' := Ty.adt (.builtin .sliceIter) [targs.getD 0 .unit] []) hpτ hpI hout r
      ⟨x₁, 0⟩ ((cast_heq hτT r).symm.trans (heq_of_eq hrv)) s₁.mem _ _).mpr ?_
    exact Rep_slice_iter _ s₁.mem le (targs.getD 0 .unit) x₁ 0 (Nat.zero_le _) w₁ hr₁.1
  case arrayIntoIter =>
    split at hv
    all_goals first | (cases hv; done) | contradiction | skip
    rename_i a' _ hvals
    simp only [Pure.pure, Except.pure] at hv
    cases hv
    have hK : substCArg C (cargs.getD 0 (.lit 0 (Nat.zero_le _))) = .lit nn hn' := by
      rw [← hK']; cases cargs <;> rfl
    have hsc : ∀ (cs : List CArg) (i : Nat), substCArg cs (.var i) = cs.getD i (.lit 0 (Nat.zero_le _)) :=
      fun _ _ => rfl
    simp only [FunRef.sig, FunRef.def, Prim.def, substs, subst, hsc] at hls₀
    obtain ⟨l₁, ls₁, rfl, hl₁, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀
    obtain rfl := layoutsAt_nil _ _ hls₁
    rw [hK] at hl₁
    obtain ⟨_, _, le, hlit, hle, hfit, rfl⟩ := layoutAt_array _ _ _ _ hl₁
    cases hlit
    simp only [FunRef.sig, FunRef.def, Prim.def, subst, substs, List.map, Ty.result.injEq] at hout
    have hlτ : l = .iter le := by
      rw [layout_eq R C st hres, hout, layoutAt_iter_ok _ _ le hle] at hl; injection hl with hl; exact hl.symm
    subst hlτ
    have hpT : (targs.getD 0 .unit).plain := plains_getD targs 0 hpt
    have hpI : (Ty.adt (.builtin .sliceIter) [targs.getD 0 .unit] [] : Ty N).plain := by
      simp only [Ty.plain, Ty.plainB, Tys.plainB, Bool.and_true]; exact hpT
    obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
    rw [hvals] at hpA hrA
    have hpa : pureE a' = true := by simpa using hpA
    refine StmtRes.ofRun W₀ R C prog hd _ [a', word nn, word 0] hsA (by simp [hpa, pureE_word])
      (fun e he => ?_) hlen (fun env r hr => ?_)
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hrA _ (by simp)
      · exact readsIn_word ctx _ _ nn
      · exact readsIn_word ctx _ _ 0
    rw [Stmt.execU_call] at hr
    obtain ⟨ys, hys, hcall⟩ := hmodel env
    obtain ⟨NA, hrunA⟩ := hrunA env
    refine ⟨NA, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc hfree
    refine ⟨s₁, hrun₁, hfr₁, ?_⟩
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, hr₂, hws⟩ : ∃ w₁ w₂,
        RepF (W₀.instW R C) fr s₁.mem (.block le nn) (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _))))
          x₁ w₁ ∧ w₂ = [] ∧ as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₂
    rw [List.append_nil, hvals] at hws
    -- the model: the iterator over the array as a slice, at the index `0`
    have happ := fnApply1 (denote_subst _ targs cargs (Ty.array (.var 0) (.var 0)))
      (T := (Ty.result (.adt (.builtin .sliceIter) [.var 0] []) : Ty N).denote (Ty.argEnv (W₀.instW R C).env targs cargs))
      (FunRef.impl (N := N) (F := F) (.prim .arrayIntoIter) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys x₁ hys
    have hm : HEq (callImplR (.prim .arrayIntoIter) targs cargs inputs τ h₁ h₂ (args.denote env))
        (SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter x₁) :=
      hcall.trans (happ.trans (heq_array_into_iter (tyAt_denote _ targs 0) (CArg.getD_map_denote _ cargs 0) _ x₁
        (cast_heq _ _)))
    have hτT : τ.denote (W₀.instW R C).env = core.slice.iter.Iter ((targs.getD 0 .unit).denote (W₀.instW R C).env) :=
      denote_eq_of_subst W₀ R C (α' := Ty.adt (.builtin .sliceIter) [targs.getD 0 .unit] []) hout
    have hnext := ofResult_heq hτT _ _ hm r hr
    obtain ⟨sv, hsv, hrv⟩ : ∃ sv : Slice ((targs.getD 0 .unit).denote (W₀.instW R C).env),
        Slice.val sv = Std.Array.val x₁ ∧ cast hτT r = ⟨sv, 0⟩ := by
      unfold SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hnext
      exact ⟨_, Slice.from_val _ _, (Eq.mp Result.ok.injEq hnext).symm⟩
    obtain ⟨off, rfl, hsl⟩ := Rep_array_as_slice _ s₁.mem le nn (targs.getD 0 .unit)
      (cargs.getD 0 (.lit 0 (Nat.zero_le _))) x₁ w₁ hr₁.1 sv hsv
    have e2 : [a', word nn, word 0].map (pval s₁.loc) = [UInt64.ofNat off, UInt64.ofNat nn] ++ [UInt64.ofNat 0] := by
      simp only [List.map_cons, List.map_nil, pval_word] at hws ⊢
      rw [List.cons.injEq] at hws
      rw [hws.1]; rfl
    rw [e2]
    -- the iterator reads what the array reads
    refine RepF.of_rep W₀ R C hres hl hfr₁.1.ok ?_ fun _ a ha hf =>
      (hr₁.2 (by simpa [Ty.plain, Ty.plainB] using hpT)).2 a ha (fpW_iter_block _ _ _ _ _ _ hf)
    refine (Rep_transport W₀ R C (α' := Ty.adt (.builtin .sliceIter) [targs.getD 0 .unit] []) hpτ hpI hout r
      ⟨sv, 0⟩ ((cast_heq hτT r).symm.trans (heq_of_eq hrv)) s₁.mem _ _).mpr ?_
    exact Rep_slice_iter _ s₁.mem le (targs.getD 0 .unit) sv 0 (Nat.zero_le _) _ hsl
  case sliceIterNext =>
    split at hv
    all_goals first | (cases hv; done) | contradiction | skip
    rename_i a' len' i' _ hvals
    generalize hf1 : fresh1 as.st = q at hv
    obtain ⟨t, st₁⟩ := q
    simp only at hv
    generalize hlw : loadWords st₁ a' i' le₀.size = q at hv
    obtain ⟨sl, lse, st₂⟩ := q
    simp only at hv
    generalize hf3 : fresh st₂ 3 = q at hv
    obtain ⟨lso, st₃⟩ := q
    simp only [Pure.pure, Except.pure] at hv
    cases hv
    simp only [fresh1, Prod.mk.injEq] at hf1
    obtain ⟨rfl, rfl⟩ := hf1
    simp only [loadWords, Prod.mk.injEq] at hlw
    obtain ⟨rfl, rfl, rfl⟩ := hlw
    obtain ⟨hnde, hlse, hrange, hn₂, hr₂, hrC₂⟩ := fresh_spec { as.st with next := as.st.next + 1 } le₀.size
    have hf3' := fresh_spec (fresh { as.st with next := as.st.next + 1 } le₀.size).2 3
    rw [hf3] at hf3'
    obtain ⟨hndo, hlso, hrangeo, hn₃, hr₃, hrC₃⟩ := hf3'
    simp only at hn₂ hr₂ hrC₂ hrange hndo hlso hrangeo hn₃ hr₃ hrC₃
    -- the layouts
    have hT : subst R C (targs.getD 0 .unit) = (substs R C targs).getD 0 .unit := (getD_substs R C targs 0).symm
    have hle₀' : layoutAt (layoutF (maxDepth - 1)) (subst R C (targs.getD 0 .unit)) = .ok le₀ := by
      rw [hT]; exact hle₀
    simp only [FunRef.sig, FunRef.def, Prim.def, substs, subst] at hls₀
    obtain ⟨l₁, ls₁, rfl, hl₁, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀
    obtain rfl := layoutsAt_nil _ _ hls₁
    have hiter : ∀ l', layoutAt (layoutF (maxDepth - 1))
        (.adt (.builtin .sliceIter) [subst R C (targs.getD 0 .unit)] []) = .ok l' → l' = .iter le₀ := by
      intro l' h'
      rcases layoutAt_adt _ _ _ _ _ h' with ⟨_, _, he, -⟩ | ⟨τi, lei, -, htgi, -, hlei, rfl⟩ | ⟨-, hrep, -⟩
      · cases he
      · simp only [List.cons.injEq, and_true] at htgi
        subst htgi
        rw [hle₀'] at hlei; cases hlei; rfl
      · cases hrep
    obtain rfl := hiter l₁ hl₁
    simp only [FunRef.sig, FunRef.def, Prim.def, subst, substs, List.map, Ty.result.injEq] at hout
    have hlτ : l = .tuple [.adt true [[], [le₀]], .iter le₀] := by
      rw [layout_eq R C st hres, hout] at hl
      obtain ⟨ls, rfl, hls⟩ := layoutAt_tuple _ _ _ hl
      obtain ⟨lop, ls', rfl, hlop, hls'⟩ := layoutsAt_cons _ _ _ _ hls
      obtain ⟨lit, ls'', rfl, hlit, hls''⟩ := layoutsAt_cons _ _ _ _ hls'
      obtain rfl := layoutsAt_nil _ _ hls''
      obtain rfl := hiter lit hlit
      rcases layoutAt_adt _ _ _ _ _ hlop with ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩ | ⟨-, -, -, -, vs, rfl, hvs⟩
      · cases he
      · cases he
      obtain ⟨f₀, fs', rfl, hf₀, hfs'⟩ := mapE_ok_cons _ _ _ _ hvs
      obtain ⟨f₁, fs'', rfl, hf₁, hfs''⟩ := mapE_ok_cons _ _ _ _ hfs'
      obtain rfl := mapE_ok_nil _ _ hfs''
      obtain rfl := mapE_ok_nil _ _ hf₀
      obtain ⟨lo', ls₂, rfl, hlo', hls₂⟩ := mapE_ok_cons _ _ _ _ hf₁
      obtain rfl := mapE_ok_nil _ _ hls₂
      have h8 := layoutF_le (maxDepth - 1) maxDepth (Nat.sub_le _ _) _ _ hlo'
      have h8' : layoutF maxDepth (subst R C (targs.getD 0 .unit)) = .ok le₀ := by rw [hT]; exact hle₀
      simp only [subst, List.getD_cons_zero] at h8
      rw [h8'] at h8; cases h8
      rfl
    subst hlτ
    have hpT : (targs.getD 0 .unit).plain := plains_getD targs 0 hpt
    have hpI : (Ty.tuple [.adt (.builtin .option) [targs.getD 0 .unit] [],
        .adt (.builtin .sliceIter) [targs.getD 0 .unit] []] : Ty N).plain := by
      simp only [Ty.plain, Ty.plainB, Tys.plainB, Bool.and_true, Bool.and_self]; exact hpT
    obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
    rw [hvals] at hpA hrA
    have hpa : pureE a' = true ∧ pureE len' = true ∧ pureE i' = true := by simpa using hpA
    have hnext₁ : st.next ≤ as.st.next := hsA.1
    refine StmtRes.ofRun W₀ R C prog hd _ (.var as.st.next :: vars (fresh { as.st with next := as.st.next + 1 } le₀.size).1 ++ vars lso)
      (hsA.trans ⟨by omega, hr₃.trans hr₂, hrC₃.trans hrC₂⟩) (by simp [vars, pureE])
      (fun e he => ?_) hlen (fun env r hr => ?_)
    · simp only [vars, List.mem_cons, List.mem_append, List.mem_map] at he
      rcases he with (rfl | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
      · exact Or.inr ⟨hnext₁, by show as.st.next < st₃.next; omega⟩
      · exact Or.inr ⟨Nat.le_trans (Nat.le_trans hnext₁ (Nat.le_succ _)) (hrange x hx).1,
          Nat.lt_of_lt_of_le (hrange x hx).2 (by omega)⟩
      · exact Or.inr ⟨Nat.le_trans (by omega) (hrangeo x hx).1, Nat.lt_of_lt_of_le (hrangeo x hx).2 (by omega)⟩
    rw [Stmt.execU_call] at hr
    obtain ⟨ys, hys, hcall⟩ := hmodel env
    obtain ⟨NA, hrunA⟩ := hrunA env
    refine ⟨NA, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc hfree
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, hr₂', hws⟩ : ∃ w₁ w₂, RepF (W₀.instW R C) fr s₁.mem (.iter le₀)
        (Ty.adt (.builtin .sliceIter) [targs.getD 0 .unit] []) x₁ w₁ ∧ w₂ = [] ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₂'
    rw [List.append_nil, hvals] at hws
    have hr₁s := (Rep_iter_slice _ s₁.mem w₁ le₀ (targs.getD 0 .unit) x₁).mp hr₁.1
    obtain ⟨hile, wsl, hsl, hw₁'⟩ := hr₁s
    obtain ⟨off, hwsl, hoff, hel⟩ := Eq.mp (Rep_slice _ s₁.mem wsl le₀ (targs.getD 0 .unit) _) hsl
    subst hwsl; subst hw₁'
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq, and_true] at hws
    obtain ⟨hwa, hwl, hwi⟩ := hws
    have hL64 := slice_length_lt hplat (core.slice.iter.Iter.slice x₁)
    have hI64 : core.slice.iter.Iter.i x₁ < 2 ^ 64 := Nat.lt_of_le_of_lt hile hL64
    -- the model
    have happ := fnApply1 (denote_subst _ targs cargs (Ty.adt (.builtin .sliceIter) [.var 0] []))
      (T := (Ty.result (.tuple [.adt (.builtin .option) [.var 0] [], .adt (.builtin .sliceIter) [.var 0] []]) :
        Ty N).denote (Ty.argEnv (W₀.instW R C).env targs cargs))
      (FunRef.impl (N := N) (F := F) (.prim .sliceIterNext) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys x₁ hys
    have hm : HEq (callImplR (.prim .sliceIterNext) targs cargs inputs τ h₁ h₂ (args.denote env))
        (core.slice.iter.IteratorSliceIter.next x₁) :=
      hcall.trans (happ.trans (heq_slice_iter_next (tyAt_denote _ targs 0) _ x₁ (cast_heq _ _)))
    have hτT : τ.denote (W₀.instW R C).env = (Option ((targs.getD 0 .unit).denote (W₀.instW R C).env) ×
        core.slice.iter.Iter ((targs.getD 0 .unit).denote (W₀.instW R C).env)) :=
      denote_eq_of_subst W₀ R C (α' := Ty.tuple [.adt (.builtin .option) [targs.getD 0 .unit] [],
        .adt (.builtin .sliceIter) [targs.getD 0 .unit] []]) hout
    have hnext := ofResult_heq hτT _ _ hm r hr
    generalize hrr : cast hτT r = rr at hnext
    obtain ⟨o, it'⟩ := rr
    have hr' : HEq r (o, it') := (cast_heq hτT r).symm.trans (heq_of_eq hrr)
    -- the conditional
    have hpc : pureC (.cmp .ult i' len') = true := by simp [pureC, hpa.2.1, hpa.2.2]
    have hcv : cval s₁.loc (.cmp .ult i' len') =
        decide (core.slice.iter.Iter.i x₁ < (Slice.val (core.slice.iter.Iter.slice x₁)).length) := by
      simp only [cval, hwi, hwl, L.Cmp.eval, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' hI64]
      rw [UInt64.toNat_ofNat_of_lt' (slice_length_lt hplat _)]
      rfl
    have hfrs : ∀ (loc : L.Locals), (∀ y, y < as.st.next → loc y = s₁.loc y) → ∀ e ∈ [a', len', i'],
        pval loc e = pval s₁.loc e :=
      fun loc hloc e he => pval_frame ctx st.next as.st.next s₁.loc loc
        (fun ls' hls' x hx => hloc x (by have := hctxb ls' hls' x hx; omega))
        (fun x _ hx2 => hloc x hx2) e (hrA e (by simpa using he))
    have hframe : ∀ s₂ : L.St, s₂.mem = s₁.mem → (∀ y, y < as.st.next → s₂.loc y = s₁.loc y) →
        Frame st.next NA s₀ s₂ :=
      fun s₂ hm₂ hout₂ => ⟨hm₂ ▸ hfr₁.1, hm₂ ▸ hfr₁.2.1, fun y hy => (hout₂ y (by omega)).trans (hfr₁.2.2 y hy)⟩
    have hok₁ := hfr₁.1.ok
    have hpIt : (Ty.adt (.builtin .sliceIter) [targs.getD 0 .unit] [] : Ty N).plain := by
      simp only [Ty.plain, Ty.plainB, Tys.plainB, Bool.and_true]; exact hpT
    have hlo_lt : ∀ x ∈ lso, as.st.next < x := fun x hx => by
      have := (hrangeo x hx).1; omega
    have hle_lt : ∀ x ∈ (fresh { as.st with next := as.st.next + 1 } le₀.size).1, as.st.next < x := fun x hx => by
      have := (hrange x hx).1; omega
    have hdisj : ∀ x ∈ (fresh { as.st with next := as.st.next + 1 } le₀.size).1, x ∉ lso := fun x hx hx' => by
      have := (hrange x hx).2; have := (hrangeo x hx').1; omega
    rcases slice_iter_next_ok x₁ o it' hnext with ⟨hlt, rfl, rfl⟩ | ⟨hge, rfl, hit⟩
    · -- in bounds: load the element, then the tag and the iterator
      have hbd : off + core.slice.iter.Iter.i x₁ * le₀.size + le₀.size ≤ (heap s₁.mem).size := by
        have h1 : (core.slice.iter.Iter.i x₁ + 1) * le₀.size ≤
            (Slice.val (core.slice.iter.Iter.slice x₁)).length * le₀.size := Nat.mul_le_mul_right _ hlt
        rw [Nat.succ_mul] at h1
        have h2 := Nat.add_le_add_left h1 off
        rw [← Nat.add_assoc] at h2
        exact Nat.le_trans h2 (Nat.le_trans hoff hok₁.1)
      obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := exec_loadWords prog a' i' hpa.1 hpa.2.2 le₀.size
        (fresh { as.st with next := as.st.next + 1 } le₀.size).1 hlse hnde s₁ off (core.slice.iter.Iter.i x₁) hwa hwi
        hI64 hbd hok₁.2 (fun loc hloc => by
          have h' : ∀ y, y < as.st.next → loc y = s₁.loc y := fun y hy => hloc y (fun hyl => by
            have := hle_lt y hyl; omega)
          exact ⟨hfrs loc h' a' (by simp), hfrs loc h' i' (by simp)⟩)
      obtain ⟨s₃, hrun₃, hm₃, hout₃, hmap₃⟩ := RunsTo.sets prog (as.st.next :: lso)
        [word 1, a', len', .bin .add i' (word 1)] (by simp [hlso]) (List.nodup_cons.mpr ⟨fun h => by
          have := hlo_lt _ h; omega, hndo⟩) (by simp [pureE, pureE_word, hpa.1, hpa.2.1, hpa.2.2]) s₂
        (fun loc hloc e he => by
          have h₂' : ∀ y, y < as.st.next → s₂.loc y = s₁.loc y := fun y hy => hout₂ y (fun hyl => by
            have := hle_lt y hyl; omega)
          have hl' : ∀ y, y < as.st.next → loc y = s₁.loc y := fun y hy =>
            (hloc y (fun h => by
              simp only [List.mem_cons] at h
              rcases h with rfl | h
              · omega
              · have := hlo_lt y h; omega)).trans (h₂' y hy)
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
          rcases he with rfl | rfl | rfl | rfl
          · rfl
          · rw [hfrs loc hl' _ (by simp), hfrs s₂.loc h₂' _ (by simp)]
          · rw [hfrs loc hl' _ (by simp), hfrs s₂.loc h₂' _ (by simp)]
          · simp only [pval, L.BinOp.eval]
            rw [hfrs loc hl' i' (by simp), hfrs s₂.loc h₂' i' (by simp)]
            rfl)
      refine ⟨s₃, RunsTo.append hrun₁ (RunsTo.single (RunsTo.ite_true hpc (by rw [hcv]; simpa using hlt)
        (RunsTo.append hrun₂ hrun₃))), hframe s₃ (hm₃.trans hm₂) (fun y hy =>
          (hout₃ y (fun h => by
            simp only [List.mem_cons] at h
            rcases h with rfl | h
            · omega
            · have := hlo_lt y h; omega)).trans (hout₂ y (fun hyl => by have := hle_lt y hyl; omega))), ?_⟩
      have hwords : ((L.Expr.var as.st.next :: vars (fresh { as.st with next := as.st.next + 1 } le₀.size).1) ++
          vars lso).map (pval s₃.loc) = (1 :: heapWords s₁.mem (off + core.slice.iter.Iter.i x₁ * le₀.size) le₀.size) ++
          [UInt64.ofNat off, UInt64.ofNat (Slice.val (core.slice.iter.Iter.slice x₁)).length,
            UInt64.ofNat (core.slice.iter.Iter.i x₁ + 1)] := by
        have e : ((L.Expr.var as.st.next :: vars (fresh { as.st with next := as.st.next + 1 } le₀.size).1) ++
            vars lso).map (pval s₃.loc) =
            ((as.st.next :: (fresh { as.st with next := as.st.next + 1 } le₀.size).1) ++ lso).map s₃.loc := by
          simp only [vars, List.map_append, List.map_cons, List.map_map]; rfl
        have hle₃ : (fresh { as.st with next := as.st.next + 1 } le₀.size).1.map s₃.loc =
            heapWords s₁.mem (off + core.slice.iter.Iter.i x₁ * le₀.size) le₀.size := by
          rw [← hmap₂]
          exact List.map_congr_left (fun y hy => hout₃ y (fun h => by
            simp only [List.mem_cons] at h
            rcases h with rfl | h
            · have := hle_lt _ hy; omega
            · exact hdisj y hy h))
        have hmap₃' : (as.st.next :: lso).map s₃.loc =
            [word 1, a', len', .bin .add i' (word 1)].map (pval s₂.loc) := hmap₃
        simp only [List.map_cons, List.map_nil, List.cons.injEq] at hmap₃'
        obtain ⟨ht₃, hlo₃⟩ := hmap₃'
        have h₂' : ∀ y, y < as.st.next → s₂.loc y = s₁.loc y := fun y hy => hout₂ y (fun hyl => by
          have := hle_lt y hyl; omega)
        have e₁ : pval s₂.loc a' = UInt64.ofNat off := by rw [hfrs s₂.loc h₂' a' (by simp)]; exact hwa
        have e₂ : pval s₂.loc len' = UInt64.ofNat (Slice.val (core.slice.iter.Iter.slice x₁)).length := by
          rw [hfrs s₂.loc h₂' len' (by simp)]; exact hwl
        have e₃ : pval s₂.loc i' = UInt64.ofNat (core.slice.iter.Iter.i x₁) := by
          rw [hfrs s₂.loc h₂' i' (by simp)]; exact hwi
        rw [e, List.map_append, List.map_cons, hle₃, ht₃, hlo₃]
        simp only [pval_word, pval, L.BinOp.eval, e₁, e₂, e₃, List.cons_append, List.nil_append, List.cons.injEq,
          and_true, true_and]
        simp [UInt64.ofNat_add]
      rw [hwords, hm₃, hm₂]
      -- the element and the iterator read what the iterator reads
      refine RepF.of_rep W₀ R C hres hl hok₁ ?_ fun _ a ha hf => (hr₁.2 hpIt).2 a ha
        (fpW_iter_some _ _ _ _ _ (by have := hok₁.1; have := hok₁.2; omega) hL64 hlt _ _ _ hf)
      refine (Rep_transport W₀ R C (α' := Ty.tuple [.adt (.builtin .option) [targs.getD 0 .unit] [],
        .adt (.builtin .sliceIter) [targs.getD 0 .unit] []]) hpτ hpI hout r _ hr' s₁.mem _ _).mpr ?_
      rw [Rep_tuple, RepTuple_cons]
      refine ⟨_, _, ?_, ?_, rfl⟩
      · exact (Rep_option_some _ _ le₀ _ _ _).mpr ⟨_, hel _ hlt, rfl⟩
      · rw [RepTuple_one]
        exact Rep_slice_iter _ s₁.mem le₀ (targs.getD 0 .unit) (core.slice.iter.Iter.slice x₁)
          (core.slice.iter.Iter.i x₁ + 1) hlt _ hsl
    · -- past the end: the tag `0`, zeros, the iterator unchanged
      subst it'
      obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog
        (as.st.next :: (fresh { as.st with next := as.st.next + 1 } le₀.size).1 ++ lso)
        (word 0 :: List.replicate le₀.size (word 0) ++ [a', len', i']) (by simp [hlse, hlso])
        (by
          refine List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨fun h => ?_, hnde⟩, hndo, fun x hx y hy hxy => ?_⟩
          · have := hle_lt _ h; omega
          · subst hxy
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · have := hlo_lt _ hy; omega
            · exact hdisj _ hx hy)
        (by simp [pureE, pureE_word, hpa.1, hpa.2.1, hpa.2.2, List.all_replicate]) s₁
        (fun loc hloc e he => by
          have hl' : ∀ y, y < as.st.next → loc y = s₁.loc y := fun y hy => hloc y (fun h => by
            simp only [List.mem_cons, List.mem_append] at h
            rcases h with (rfl | h) | h
            · omega
            · have := hle_lt y h; omega
            · have := hlo_lt y h; omega)
          simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.mem_nil_iff, or_false] at he
          rcases he with (rfl | ⟨-, rfl⟩) | rfl | rfl | rfl
          · rfl
          · rfl
          · exact hfrs loc hl' _ (by simp)
          · exact hfrs loc hl' _ (by simp)
          · exact hfrs loc hl' _ (by simp))
      refine ⟨s₂, RunsTo.append hrun₁ (RunsTo.single (RunsTo.ite_false hpc (by rw [hcv]; simpa using hge) hrun₂)),
        hframe s₂ hm₂ (fun y hy => hout₂ y (fun h => by
          simp only [List.mem_cons, List.mem_append] at h
          rcases h with (rfl | h) | h
          · omega
          · have := hle_lt y h; omega
          · have := hlo_lt y h; omega)), ?_⟩
      have hwords : ((L.Expr.var as.st.next :: vars (fresh { as.st with next := as.st.next + 1 } le₀.size).1) ++
          vars lso).map (pval s₂.loc) = (0 :: zeros le₀.size) ++ [UInt64.ofNat off,
            UInt64.ofNat (Slice.val (core.slice.iter.Iter.slice x₁)).length, UInt64.ofNat (core.slice.iter.Iter.i x₁)] := by
        have e : ((L.Expr.var as.st.next :: vars (fresh { as.st with next := as.st.next + 1 } le₀.size).1) ++
            vars lso).map (pval s₂.loc) =
            ((as.st.next :: (fresh { as.st with next := as.st.next + 1 } le₀.size).1) ++ lso).map s₂.loc := by
          simp only [vars, List.map_append, List.map_cons, List.map_map]; rfl
        rw [e, hmap₂]
        simp [pval_word, hwa, hwl, hwi, zeros, List.map_replicate]
        rfl
      rw [hwords, hm₂]
      -- the iterator reads what it read
      refine RepF.of_rep W₀ R C hres hl hok₁ ?_ fun _ a ha hf => (hr₁.2 hpIt).2 a ha
        (fpW_iter_none _ _ _ rfl _ hf)
      refine (Rep_transport W₀ R C (α' := Ty.tuple [.adt (.builtin .option) [targs.getD 0 .unit] [],
        .adt (.builtin .sliceIter) [targs.getD 0 .unit] []]) hpτ hpI hout r _ hr' s₁.mem _ _).mpr ?_
      rw [Rep_tuple, RepTuple_cons]
      refine ⟨_, _, (Rep_option_none _ _ le₀ _ _).mpr rfl, ?_, rfl⟩
      rw [RepTuple_one]
      exact hr₁.1
  case rangeRevUsize =>
    split at hv
    all_goals first | (cases hv; done) | contradiction | skip
    rename_i s' e' _ hvals
    simp only [Pure.pure, Except.pure] at hv
    cases hv
    have hls₀' : layoutsAt (layoutF (maxDepth - 1))
        (substs R C (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim .rangeRevUsize)).inputs)) =
        .ok [.adt false [[.word, .word]]] := rfl
    rw [hls₀'] at hls₀; cases hls₀
    simp only [FunRef.sig, FunRef.def, Prim.def, subst, substs, List.map_nil, Ty.result.injEq] at hout
    have hlout : layoutAt (layoutF (maxDepth - 1))
        (Ty.adt (N := N) (.builtin .rev) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []) =
        .ok (.adt false [[.adt false [[.word, .word]]]]) := rfl
    have hlτ : l = .adt false [[.adt false [[.word, .word]]]] := by
      rw [layout_eq R C st hres, hout, hlout] at hl; injection hl with hl; exact hl.symm
    subst hlτ
    have hA0 := hA
    obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA0
    rw [hvals] at hpA hrA
    refine StmtRes.ofRun W₀ R C prog hd _ [s', e'] hsA hpA hrA hlen (fun env r hr => ?_)
    rw [Stmt.execU_call] at hr
    obtain ⟨ys, hys, hcall⟩ := hmodel env
    obtain ⟨NA, hrunA⟩ := hrunA env
    refine ⟨NA, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc hfree
    refine ⟨s₁, hrun₁, hfr₁, ?_⟩
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, hr₂, hws⟩ : ∃ w₁ w₂, RepF (W₀.instW R C) fr s₁.mem (.adt false [[.word, .word]])
        (Ty.adt (.builtin .range) [.scalar (.u .Usize)] []) x₁ w₁ ∧ w₂ = [] ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₂
    have hr₁' := (Rep_range_usize hplat (W₀.instW R C) s₁.mem x₁ w₁).mp hr₁.1
    rw [List.append_nil, hvals] at hws
    rw [hws, hr₁']
    have happ := fnApply1 (denote_subst _ targs cargs (Ty.adt (.builtin .range) [.scalar (.u .Usize)] []))
      (T := (Ty.result (.adt (.builtin .rev) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []) : Ty N).denote
        (Ty.argEnv (W₀.instW R C).env targs cargs))
      (FunRef.impl (N := N) (F := F) (.prim .rangeRevUsize) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys x₁ hys
    have hτT : τ.denote (W₀.instW R C).env = core.iter.adapters.rev.Rev (core.ops.range.Range Usize) :=
      denote_eq_of_subst W₀ R C (α' := Ty.adt (.builtin .rev) [.adt (.builtin .range) [.scalar (.u .Usize)] []] [])
        hout
    have hnext := ofResult_heq hτT _ _ (hcall.trans happ) r hr
    have hrv : cast hτT r = { iter := x₁ } := by
      have e : FunRef.impl (N := N) (F := F) (.prim .rangeRevUsize) (Ty.argEnv (W₀.instW R C).env targs cargs)
          (cast (denote_subst _ targs cargs (Ty.adt (.builtin .range) [.scalar (.u .Usize)] [])) x₁) =
          Result.ok { iter := x₁ } := rfl
      rw [e, Result.ok.injEq] at hnext
      exact hnext.symm
    refine RepF.of_rep_noBlock W₀ R C hres hl hfr₁.1.ok ?_ rfl
    refine (Rep_transport W₀ R C (α' := Ty.adt (.builtin .rev) [.adt (.builtin .range) [.scalar (.u .Usize)] []] [])
      hpτ rfl hout r { iter := x₁ } ((cast_heq hτT r).symm.trans (heq_of_eq hrv)) s₁.mem _ _).mpr ?_
    exact (Rep_rev_range_usize hplat _ _ _ _).mpr rfl
  case revRangeNextUsize =>
    split at hv
    all_goals first | (cases hv; done) | contradiction | skip
    rename_i s' e' _ hvals
    generalize hfr4 : fresh as.st 4 = q at hv
    obtain ⟨ls, st₂⟩ := q
    simp only [Pure.pure, Except.pure] at hv
    cases hv
    have hf' := fresh_spec as.st 4
    rw [hfr4] at hf'; simp only at hf'
    obtain ⟨hnd, hlsl, hrange, hn₂, hr₂, hrC₂⟩ := hf'
    have hls₀' : layoutsAt (layoutF (maxDepth - 1))
        (substs R C (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim .revRangeNextUsize)).inputs)) =
        .ok [.adt false [[.adt false [[.word, .word]]]]] := rfl
    rw [hls₀'] at hls₀; cases hls₀
    simp only [FunRef.sig, FunRef.def, Prim.def, subst, substs, List.map_nil, Ty.result.injEq] at hout
    have hlout : layoutAt (layoutF (maxDepth - 1)) (Ty.tuple [Ty.adt (N := N) (.builtin .option) [.scalar (.u .Usize)] [],
        .adt (.builtin .rev) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []]) =
        .ok (.tuple [.adt true [[], [.word]], .adt false [[.adt false [[.word, .word]]]]]) := rfl
    have hlτ : l = .tuple [.adt true [[], [.word]], .adt false [[.adt false [[.word, .word]]]]] := by
      rw [layout_eq R C st hres, hout, hlout] at hl; injection hl with hl; exact hl.symm
    subst hlτ
    have hA0 := hA
    obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA0
    rw [hvals] at hpA hrA
    have hpa : pureE s' = true ∧ pureE e' = true := by simpa using hpA
    refine StmtRes.ofRun W₀ R C prog hd _ (vars ls) (hsA.trans ⟨by omega, hr₂, hrC₂⟩) (vars_pure _)
      (fun e he => ?_) hlen (fun env r hr => ?_)
    · simp only [vars, List.mem_map] at he
      obtain ⟨x, hx, rfl⟩ := he
      exact Or.inr ⟨Nat.le_trans hsA.1 (hrange x hx).1, by rw [hn₂]; exact (hrange x hx).2⟩
    rw [Stmt.execU_call] at hr
    obtain ⟨ys, hys, hcall⟩ := hmodel env
    obtain ⟨NA, hrunA⟩ := hrunA env
    refine ⟨NA, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc hfree
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, hr₂, hws⟩ : ∃ w₁ w₂, RepF (W₀.instW R C) fr s₁.mem (.adt false [[.adt false [[.word, .word]]]])
        (Ty.adt (.builtin .rev) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []) x₁ w₁ ∧ w₂ = [] ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₂
    have hr₁' := (Rep_rev_range_usize hplat (W₀.instW R C) s₁.mem x₁ w₁).mp hr₁.1
    subst hr₁'
    rw [hvals] at hws
    simp only [List.map_cons, List.map_nil, List.append_nil, List.cons.injEq, and_true] at hws
    obtain ⟨hws, hwe⟩ := hws
    have happ := fnApply1 (denote_subst _ targs cargs
        (Ty.adt (.builtin .rev) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []))
      (T := (Ty.result (.tuple [.adt (.builtin .option) [.scalar (.u .Usize)] [],
        .adt (.builtin .rev) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []]) : Ty N).denote
          (Ty.argEnv (W₀.instW R C).env targs cargs))
      (FunRef.impl (N := N) (F := F) (.prim .revRangeNextUsize) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys x₁ hys
    have hτT : τ.denote (W₀.instW R C).env =
        (Option Usize × core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) :=
      denote_eq_of_subst W₀ R C (α' := Ty.tuple [.adt (.builtin .option) [.scalar (.u .Usize)] [],
        .adt (.builtin .rev) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []]) hout
    have hnext := ofResult_heq hτT _ _ (hcall.trans happ) r hr
    generalize hrr : cast hτT r = rr at hnext
    obtain ⟨o, r'⟩ := rr
    have hx₁s := x₁.iter.start.hBounds
    have hx₁e := x₁.iter.end.hBounds
    simp only [UScalarTy.Usize_numBits_eq, hplat] at hx₁s hx₁e
    have hcv : cval s₁.loc (.cmp .ult s' e') = decide (x₁.iter.start.val < x₁.iter.end.val) := by
      simp only [cval, hws, hwe, L.Cmp.eval, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' hx₁s,
        UInt64.toNat_ofNat_of_lt' hx₁e]
    have hfrs : ∀ (loc : L.Locals), (∀ y, y ∉ ls → loc y = s₁.loc y) → ∀ e ∈ [s', e'], pval loc e = pval s₁.loc e :=
      fun loc hloc e he => pval_frame ctx st.next as.st.next s₁.loc loc
        (fun ls' hls' x hx => hloc x (fun hxl => by
          have := hctxb ls' hls' x hx; have := (hrange x hxl).1; have := hsA.1; omega))
        (fun x _ hx2 => hloc x (fun hxl => by have := (hrange x hxl).1; omega)) e (hrA e (by simpa using he))
    have hn := rev_next_ok x₁ o r' hnext
    have hr' : HEq r (o, r') := (cast_heq hτT r).symm.trans (heq_of_eq hrr)
    have hpc : pureC (.cmp .ult s' e') = true := by simp [pureC, hpa.1, hpa.2]
    have hframe : ∀ s₂ : L.St, s₂.mem = s₁.mem → (∀ y, y ∉ ls → s₂.loc y = s₁.loc y) → Frame st.next NA s₀ s₂ :=
      fun s₂ hm₂ hout₂ => ⟨hm₂ ▸ hfr₁.1, hm₂ ▸ hfr₁.2.1, fun y hy =>
        (hout₂ y (fun hyl => by have := (hrange y hyl).1; have := hsA.1; omega)).trans (hfr₁.2.2 y hy)⟩
    rcases hn with ⟨hlt, rfl, hr's, hr'e⟩ | ⟨hlt, rfl, rfl⟩
    · have hsub : ∀ (loc : L.Locals), pval loc e' = UInt64.ofNat x₁.iter.end.val →
          pval loc (.bin .sub e' (word 1)) = UInt64.ofNat r'.iter.end.val := by
        intro loc he
        simp only [pval, L.BinOp.eval, he, pval_word, hr'e]
        rw [UInt64.ofNat_sub (by omega)]
      obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog ls
        [word 1, .bin .sub e' (word 1), s', .bin .sub e' (word 1)]
        (by rw [hlsl]; rfl) hnd (by simp [pureE, pureE_word, hpa.1, hpa.2]) s₁ (fun loc hloc e he => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
          rcases he with rfl | rfl | rfl | rfl
          · rfl
          · simp only [pval, L.BinOp.eval]; rw [hfrs loc hloc e' (by simp)]; rfl
          · exact hfrs loc hloc _ (by simp)
          · simp only [pval, L.BinOp.eval]; rw [hfrs loc hloc e' (by simp)]; rfl)
      refine ⟨s₂, RunsTo.append hrun₁ (RunsTo.single (RunsTo.ite_true hpc (by rw [hcv]; simpa using hlt) hrun₂)),
        hframe s₂ hm₂ hout₂, ?_⟩
      rw [vars_map_pval, hmap₂, hm₂]
      refine RepF.of_rep_noBlock W₀ R C hres hl hfr₁.1.ok ?_ rfl
      refine (Rep_transport W₀ R C (α' := Ty.tuple [.adt (.builtin .option) [.scalar (.u .Usize)] [],
        .adt (.builtin .rev) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []]) hpτ rfl hout r
        (some r'.iter.end, r') hr' s₁.mem _ _).mpr ?_
      rw [Rep_tuple, RepTuple_cons]
      refine ⟨[1, UInt64.ofNat r'.iter.end.val], [UInt64.ofNat r'.iter.start.val, UInt64.ofNat r'.iter.end.val],
        (Rep_option_usize hplat _ _ _ _).mpr rfl, ?_, ?_⟩
      · rw [RepTuple_one]; exact (Rep_rev_range_usize hplat _ _ _ _).mpr rfl
      · simp only [List.map_cons, List.map_nil, pval_word, hsub s₁.loc hwe, hws, hr's, List.cons_append,
          List.nil_append]
        rfl
    · obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog ls [word 0, word 0, s', e']
        (by rw [hlsl]; rfl) hnd (by simp [pureE, pureE_word, hpa.1, hpa.2]) s₁ (fun loc hloc e he => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
          rcases he with rfl | rfl | rfl | rfl
          · rfl
          · rfl
          · exact hfrs loc hloc _ (by simp)
          · exact hfrs loc hloc _ (by simp))
      refine ⟨s₂, RunsTo.append hrun₁ (RunsTo.single (RunsTo.ite_false hpc (by rw [hcv]; simpa using hlt) hrun₂)),
        hframe s₂ hm₂ hout₂, ?_⟩
      rw [vars_map_pval, hmap₂, hm₂]
      refine RepF.of_rep_noBlock W₀ R C hres hl hfr₁.1.ok ?_ rfl
      refine (Rep_transport W₀ R C (α' := Ty.tuple [.adt (.builtin .option) [.scalar (.u .Usize)] [],
        .adt (.builtin .rev) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []]) hpτ rfl hout r (none, r') hr'
        s₁.mem _ _).mpr ?_
      rw [Rep_tuple, RepTuple_cons]
      refine ⟨[0, 0], [UInt64.ofNat r'.iter.start.val, UInt64.ofNat r'.iter.end.val],
        (Rep_option_usize hplat _ _ _ _).mpr rfl, ?_, ?_⟩
      · rw [RepTuple_one]; exact (Rep_rev_range_usize hplat _ _ _ _).mpr rfl
      · simp only [List.map_cons, List.map_nil, pval_word, hws, hwe, List.cons_append, List.nil_append]
        rfl
  case rangeStepByUsize =>
    split at hv
    all_goals first | (cases hv; done) | contradiction | skip
    rename_i s' e' k' _ hvals
    simp only [Pure.pure, Except.pure] at hv
    cases hv
    have hls₀' : layoutsAt (layoutF (maxDepth - 1))
        (substs R C (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim .rangeStepByUsize)).inputs)) =
        .ok [.adt false [[.word, .word]], .word] := rfl
    rw [hls₀'] at hls₀; cases hls₀
    simp only [FunRef.sig, FunRef.def, Prim.def, subst, substs, List.map_nil, Ty.result.injEq] at hout
    have hlout : layoutAt (layoutF (maxDepth - 1))
        (Ty.adt (N := N) (.builtin .stepBy) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []) =
        .ok (.adt false [[.adt false [[.word, .word]], .word]]) := rfl
    have hlτ : l = .adt false [[.adt false [[.word, .word]], .word]] := by
      rw [layout_eq R C st hres, hout, hlout] at hl; injection hl with hl; exact hl.symm
    subst hlτ
    have hA0 := hA
    obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA0
    rw [hvals] at hpA hrA
    refine StmtRes.ofRun W₀ R C prog hd _ [s', e', k'] hsA hpA hrA hlen (fun env r hr => ?_)
    rw [Stmt.execU_call] at hr
    obtain ⟨ys, hys, hcall⟩ := hmodel env
    obtain ⟨NA, hrunA⟩ := hrunA env
    refine ⟨NA, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc hfree
    refine ⟨s₁, hrun₁, hfr₁, ?_⟩
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe with | cons x₂ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, hr₄, rfl⟩, hws⟩ : ∃ w₁ w₂,
        RepF (W₀.instW R C) fr s₁.mem (.adt false [[.word, .word]])
          (Ty.adt (.builtin .range) [.scalar (.u .Usize)] []) x₁ w₁ ∧
        (∃ w₃ w₄, RepF (W₀.instW R C) fr s₁.mem .word (Ty.scalar (.u .Usize)) x₂ w₃ ∧ w₄ = [] ∧ w₂ = w₃ ++ w₄) ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₄
    have hr₁' := (Rep_range_usize hplat (W₀.instW R C) s₁.mem x₁ w₁).mp hr₁.1
    have hr₃' := Eq.mp (Rep_scalar (W₀.instW R C) s₁.mem w₃ (.u .Usize) x₂) hr₃.1
    rw [scalarWord_usize hplat x₂] at hr₃'
    rw [List.append_nil, hvals] at hws
    rw [hws, hr₁', hr₃']
    -- the model: the range and the step
    have happ := fnApply2 (denote_subst _ targs cargs (Ty.adt (.builtin .range) [.scalar (.u .Usize)] [])) rfl
      (T := (Ty.result (.adt (.builtin .stepBy) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []) : Ty N).denote
        (Ty.argEnv (W₀.instW R C).env targs cargs))
      (FunRef.impl (N := N) (F := F) (.prim .rangeStepByUsize) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys x₁ x₂ hys
    have hτT : τ.denote (W₀.instW R C).env = core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize) :=
      denote_eq_of_subst W₀ R C
        (α' := Ty.adt (.builtin .stepBy) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []) hout
    have hnext := ofResult_heq hτT _ _ (hcall.trans happ) r hr
    have hrv : cast hτT r = ⟨x₁, x₂⟩ := step_by_ok x₁ x₂ _ hnext
    refine RepF.of_rep_noBlock W₀ R C hres hl hfr₁.1.ok ?_ rfl
    refine (Rep_transport W₀ R C
      (α' := Ty.adt (.builtin .stepBy) [.adt (.builtin .range) [.scalar (.u .Usize)] []] [])
      hpτ rfl hout r ⟨x₁, x₂⟩ ((cast_heq hτT r).symm.trans (heq_of_eq hrv)) s₁.mem _ _).mpr ?_
    exact (Rep_stepBy_range_usize hplat _ _ _ _).mpr rfl
  case stepByRangeNextUsize =>
    split at hv
    all_goals first | (cases hv; done) | contradiction | skip
    rename_i s' e' k' _ hvals
    generalize hfr5 : fresh as.st 5 = q at hv
    obtain ⟨ls, st₂⟩ := q
    simp only [Pure.pure, Except.pure] at hv
    cases hv
    have hf' := fresh_spec as.st 5
    rw [hfr5] at hf'; simp only at hf'
    obtain ⟨hnd, hlsl, hrange, hn₂, hr₂, hrC₂⟩ := hf'
    have hls₀' : layoutsAt (layoutF (maxDepth - 1))
        (substs R C (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim .stepByRangeNextUsize)).inputs)) =
        .ok [.adt false [[.adt false [[.word, .word]], .word]]] := rfl
    rw [hls₀'] at hls₀; cases hls₀
    simp only [FunRef.sig, FunRef.def, Prim.def, subst, substs, List.map_nil, Ty.result.injEq] at hout
    have hlout : layoutAt (layoutF (maxDepth - 1)) (Ty.tuple [Ty.adt (N := N) (.builtin .option) [.scalar (.u .Usize)] [],
        .adt (.builtin .stepBy) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []]) =
        .ok (.tuple [.adt true [[], [.word]], .adt false [[.adt false [[.word, .word]], .word]]]) := rfl
    have hlτ : l = .tuple [.adt true [[], [.word]], .adt false [[.adt false [[.word, .word]], .word]]] := by
      rw [layout_eq R C st hres, hout, hlout] at hl; injection hl with hl; exact hl.symm
    subst hlτ
    have hA0 := hA
    obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA0
    rw [hvals] at hpA hrA
    have hpa : pureE s' = true ∧ pureE e' = true ∧ pureE k' = true := by simpa using hpA
    refine StmtRes.ofRun W₀ R C prog hd _ (vars ls) (hsA.trans ⟨by omega, hr₂, hrC₂⟩) (vars_pure _)
      (fun e he => ?_) hlen (fun env r hr => ?_)
    · simp only [vars, List.mem_map] at he
      obtain ⟨x, hx, rfl⟩ := he
      exact Or.inr ⟨Nat.le_trans hsA.1 (hrange x hx).1, by rw [hn₂]; exact (hrange x hx).2⟩
    rw [Stmt.execU_call] at hr
    obtain ⟨ys, hys, hcall⟩ := hmodel env
    obtain ⟨NA, hrunA⟩ := hrunA env
    refine ⟨NA, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc hfree
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, hr₂, hws⟩ : ∃ w₁ w₂, RepF (W₀.instW R C) fr s₁.mem
        (.adt false [[.adt false [[.word, .word]], .word]])
        (Ty.adt (.builtin .stepBy) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []) x₁ w₁ ∧ w₂ = [] ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₂
    have hr₁' := (Rep_stepBy_range_usize hplat (W₀.instW R C) s₁.mem x₁ w₁).mp hr₁.1
    subst hr₁'
    rw [hvals] at hws
    simp only [List.map_cons, List.map_nil, List.append_nil, List.cons.injEq, and_true] at hws
    obtain ⟨hws, hwe, hwk⟩ := hws
    -- the model
    have happ := fnApply1
      (denote_subst _ targs cargs (Ty.adt (.builtin .stepBy) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []))
      (T := (Ty.result (.tuple [.adt (.builtin .option) [.scalar (.u .Usize)] [],
        .adt (.builtin .stepBy) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []]) : Ty N).denote
          (Ty.argEnv (W₀.instW R C).env targs cargs))
      (FunRef.impl (N := N) (F := F) (.prim .stepByRangeNextUsize) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys x₁ hys
    have hτT : τ.denote (W₀.instW R C).env =
        (Option Usize × core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize)) :=
      denote_eq_of_subst W₀ R C (α' := Ty.tuple [.adt (.builtin .option) [.scalar (.u .Usize)] [],
        .adt (.builtin .stepBy) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []]) hout
    have hnext := ofResult_heq hτT _ _ (hcall.trans happ) r hr
    generalize hrr : cast hτT r = rr at hnext
    obtain ⟨o, r'⟩ := rr
    have hx₁s := x₁.iter.start.hBounds
    have hx₁e := x₁.iter.end.hBounds
    simp only [UScalarTy.Usize_numBits_eq, hplat] at hx₁s hx₁e
    -- the conditional
    have hcv : cval s₁.loc (.cmp .ult s' e') = decide (x₁.iter.start.val < x₁.iter.end.val) := by
      simp only [cval, hws, hwe, L.Cmp.eval, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' hx₁s,
        UInt64.toNat_ofNat_of_lt' hx₁e]
    have hfrs : ∀ (loc : L.Locals), (∀ y, y ∉ ls → loc y = s₁.loc y) →
        ∀ e ∈ [s', e', k'], pval loc e = pval s₁.loc e :=
      fun loc hloc e he => pval_frame ctx st.next as.st.next s₁.loc loc
        (fun ls' hls' x hx => hloc x (fun hxl => by
          have := hctxb ls' hls' x hx; have := (hrange x hxl).1; have := hsA.1; omega))
        (fun x _ hx2 => hloc x (fun hxl => by have := (hrange x hxl).1; omega)) e (hrA e (by simpa using he))
    have hn := stepBy_next_ok x₁ o r' hnext
    have hr' : HEq r (o, r') := (cast_heq hτT r).symm.trans (heq_of_eq hrr)
    have hpc : pureC (.cmp .ult s' e') = true := by simp [pureC, hpa.1, hpa.2.1]
    have hframe : ∀ s₂ : L.St, s₂.mem = s₁.mem → (∀ y, y ∉ ls → s₂.loc y = s₁.loc y) → Frame st.next NA s₀ s₂ :=
      fun s₂ hm₂ hout₂ => ⟨hm₂ ▸ hfr₁.1, hm₂ ▸ hfr₁.2.1, fun y hy =>
        (hout₂ y (fun hyl => by have := (hrange y hyl).1; have := hsA.1; omega)).trans (hfr₁.2.2 y hy)⟩
    rcases hn with ⟨hlt, rfl, hr's, hr'e, hr'k⟩ | ⟨hlt, rfl, rfl⟩
    · obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog ls [word 1, s', stepStart s' e' k', e', k']
        (by rw [hlsl]; rfl) hnd (by simp [pureE, stepStart, minE, pureE_word, hpa.1, hpa.2.1, hpa.2.2]) s₁
        (fun loc hloc e he => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl
          · rfl
          · exact hfrs loc hloc _ (by simp)
          · simp only [stepStart, minE, pval, pval_word]
            rw [hfrs loc hloc s' (by simp), hfrs loc hloc e' (by simp), hfrs loc hloc k' (by simp)]
          · exact hfrs loc hloc _ (by simp)
          · exact hfrs loc hloc _ (by simp))
      refine ⟨s₂, RunsTo.append hrun₁ (RunsTo.single (RunsTo.ite_true hpc (by rw [hcv]; simpa using hlt) hrun₂)),
        hframe s₂ hm₂ hout₂, ?_⟩
      rw [vars_map_pval, hmap₂, hm₂]
      refine RepF.of_rep_noBlock W₀ R C hres hl hfr₁.1.ok ?_ rfl
      refine (Rep_transport W₀ R C (α' := Ty.tuple [.adt (.builtin .option) [.scalar (.u .Usize)] [],
        .adt (.builtin .stepBy) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []]) hpτ rfl hout r
        (some x₁.iter.start, r') hr' s₁.mem _ _).mpr ?_
      rw [Rep_tuple, RepTuple_cons]
      refine ⟨[1, UInt64.ofNat x₁.iter.start.val],
        [UInt64.ofNat r'.iter.start.val, UInt64.ofNat r'.iter.end.val, UInt64.ofNat r'.step_by.val],
        (Rep_option_usize hplat _ _ _ _).mpr rfl, ?_, ?_⟩
      · rw [RepTuple_one]; exact (Rep_stepBy_range_usize hplat _ _ _ _).mpr rfl
      · -- the start moved past the step
        have hst : pval s₁.loc (stepStart s' e' k') = UInt64.ofNat r'.iter.start.val := by
          rw [pval_stepStart _ _ _ _ (by rw [hws, hwe, UInt64.toNat_ofNat_of_lt' hx₁s,
            UInt64.toNat_ofNat_of_lt' hx₁e]; exact hlt), hws, hwe, hwk, UInt64.toNat_ofNat_of_lt' hx₁s,
            UInt64.toNat_ofNat_of_lt' hx₁e, hr's, UInt64.toNat_ofNat_of_lt' (by
              have := x₁.step_by.hBounds; simp only [UScalarTy.Usize_numBits_eq, hplat] at this; exact this)]
        simp only [List.map_cons, List.map_nil, pval_word, hws, hwe, hwk, hst, hr'e, hr'k, List.cons_append,
          List.nil_append]
        rfl
    · obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog ls [word 0, word 0, s', e', k']
        (by rw [hlsl]; rfl) hnd (by simp [pureE_word, hpa.1, hpa.2.1, hpa.2.2]) s₁ (fun loc hloc e he => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl
          · rfl
          · rfl
          · exact hfrs loc hloc _ (by simp)
          · exact hfrs loc hloc _ (by simp)
          · exact hfrs loc hloc _ (by simp))
      refine ⟨s₂, RunsTo.append hrun₁ (RunsTo.single (RunsTo.ite_false hpc (by rw [hcv]; simpa using hlt) hrun₂)),
        hframe s₂ hm₂ hout₂, ?_⟩
      rw [vars_map_pval, hmap₂, hm₂]
      refine RepF.of_rep_noBlock W₀ R C hres hl hfr₁.1.ok ?_ rfl
      refine (Rep_transport W₀ R C (α' := Ty.tuple [.adt (.builtin .option) [.scalar (.u .Usize)] [],
        .adt (.builtin .stepBy) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []]) hpτ rfl hout r (none, r') hr'
        s₁.mem _ _).mpr ?_
      rw [Rep_tuple, RepTuple_cons]
      refine ⟨[0, 0], [UInt64.ofNat r'.iter.start.val, UInt64.ofNat r'.iter.end.val, UInt64.ofNat r'.step_by.val],
        (Rep_option_usize hplat _ _ _ _).mpr rfl, ?_, ?_⟩
      · rw [RepTuple_one]; exact (Rep_stepBy_range_usize hplat _ _ _ _).mpr rfl
      · simp only [List.map_cons, List.map_nil, pval_word, hws, hwe, hwk, List.cons_append, List.nil_append]
        rfl
  case sliceIndexRange =>
    split at hv
    all_goals first | (cases hv; done) | contradiction | skip
    rename_i a' len' s' e' _ hvals
    simp only [Pure.pure, Except.pure] at hv
    cases hv
    have hT : subst R C (targs.getD 0 .unit) = (substs R C targs).getD 0 .unit := (getD_substs R C targs 0).symm
    simp only [FunRef.sig, FunRef.def, Prim.def, substs, subst] at hls₀
    obtain ⟨l₁, ls₁, rfl, hl₁, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀
    obtain ⟨l₂, ls₂, rfl, hl₂, hls₂⟩ := layoutsAt_cons _ _ _ _ hls₁
    obtain rfl := layoutsAt_nil _ _ hls₂
    obtain ⟨le, hle, rfl⟩ := layoutAt_slice _ _ _ hl₁
    have hle' : layoutAt (layoutF (maxDepth - 1)) ((substs R C targs).getD 0 .unit) = .ok le₀ := hle₀
    rw [← hT, hle] at hle'
    have hlele : le = le₀ := by injection hle'
    subst hlele
    have hl₂' : l₂ = .adt false [[.word, .word]] := by
      have e : layoutAt (layoutF (maxDepth - 1)) (Ty.adt (N := N) (.builtin .range) [.scalar (.u .Usize)] []) =
        .ok (.adt false [[.word, .word]]) := rfl
      simp only [List.map_nil] at hl₂
      rw [e] at hl₂; injection hl₂ with hl₂; exact hl₂.symm
    subst hl₂'
    simp only [FunRef.sig, FunRef.def, Prim.def, subst, Ty.result.injEq] at hout
    have hlτ : l = .slice le := by
      rw [layout_eq R C st hres, hout, layoutAt_slice_ok _ _ le hle] at hl; injection hl with hl; exact hl.symm
    subst hlτ
    have hpT : (targs.getD 0 .unit).plain := plains_getD targs 0 hpt
    have hpS : (Ty.slice (targs.getD 0 .unit) : Ty N).plain := by simpa [Ty.plain, Ty.plainB] using hpT
    obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
    rw [hvals] at hpA hrA
    have hpa : pureE a' = true ∧ pureE len' = true ∧ pureE s' = true ∧ pureE e' = true := by simpa using hpA
    refine StmtRes.ofRun W₀ R C prog hd _ [.bin .add a' (.bin .mul s' (word le.size)), .bin .sub e' s'] hsA
      (by simp [pureE, pureE_word, hpa.1, hpa.2.2.1, hpa.2.2.2]) (fun e he => ?_) hlen (fun env r hr => ?_)
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      · exact readsIn_bin _ _ _ (hrA _ (by simp)) (readsIn_bin _ _ _ (hrA _ (by simp)) (readsIn_word ctx _ _ _))
      · exact readsIn_bin _ _ _ (hrA _ (by simp)) (hrA _ (by simp))
    rw [Stmt.execU_call] at hr
    obtain ⟨ys, hys, hcall⟩ := hmodel env
    obtain ⟨NA, hrunA⟩ := hrunA env
    refine ⟨NA, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc hfree
    refine ⟨s₁, hrun₁, hfr₁, ?_⟩
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe with | cons x₂ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, hr₄, rfl⟩, hws⟩ : ∃ w₁ w₂,
        RepF (W₀.instW R C) fr s₁.mem (.slice le) (Ty.slice (targs.getD 0 .unit)) x₁ w₁ ∧
        (∃ w₃ w₄, RepF (W₀.instW R C) fr s₁.mem (.adt false [[.word, .word]])
          (Ty.adt (.builtin .range) [.scalar (.u .Usize)] []) x₂ w₃ ∧ w₄ = [] ∧ w₂ = w₃ ++ w₄) ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₄
    have hr₃' := (Rep_range_usize hplat (W₀.instW R C) s₁.mem x₂ w₃).mp hr₃.1
    subst hr₃'
    -- the model: the elements of the range
    have happ := fnApply2 (denote_subst _ targs cargs (Ty.slice (.var 0))) rfl
      (T := (Ty.result (.slice (.var 0)) : Ty N).denote (Ty.argEnv (W₀.instW R C).env targs cargs))
      (FunRef.impl (N := N) (F := F) (.prim .sliceIndexRange) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys x₁ x₂
      hys
    have hm : HEq (callImplR (.prim .sliceIndexRange) targs cargs inputs τ h₁ h₂ (args.denote env)) _ :=
      hcall.trans (happ.trans (heq_slice_index_range (tyAt_denote _ targs 0) _ x₁ (cast_heq _ _) x₂))
    have hτT : τ.denote (W₀.instW R C).env = Slice ((targs.getD 0 .unit).denote (W₀.instW R C).env) :=
      denote_eq_of_subst W₀ R C (α' := Ty.slice (targs.getD 0 .unit)) hout
    obtain ⟨hab, hb, hval⟩ := slice_index_range_ok x₁ x₂ _ (ofResult_heq hτT _ _ hm r hr)
    obtain ⟨off, hw₁, htop, hrv⟩ := Rep_subslice _ s₁.mem le (targs.getD 0 .unit) x₁ (cast hτT r) _ _ hab hb hval
      w₁ hr₁.1
    subst hw₁
    rw [hvals] at hws
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq] at hws
    obtain ⟨hwa, -, hws', hwe', -⟩ := hws
    have e2 : [.bin .add a' (.bin .mul s' (word le.size)), .bin .sub e' s'].map (pval s₁.loc) =
        [UInt64.ofNat (off + x₂.start.val * le.size), UInt64.ofNat (x₂.end.val - x₂.start.val)] := by
      simp only [List.map_cons, List.map_nil, pval, L.BinOp.eval, pval_word, hwa, hws', hwe',
        UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_sub hab]
    rw [e2]
    -- the sub-slice reads what the slice reads
    have hok₁ := hfr₁.1.ok
    have hbd : off + (Slice.val x₁).length * le.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt htop (Nat.lt_of_le_of_lt hok₁.1 hok₁.2)
    refine RepF.of_rep W₀ R C hres hl hok₁ ?_ fun _ a ha hf =>
      (hr₁.2 hpS).2 a ha (fpW_subslice hab hb (slice_length_lt hplat x₁) hbd a hf)
    exact (Rep_transport W₀ R C (α' := Ty.slice (targs.getD 0 .unit)) hpτ hpS hout r (cast hτT r)
      (cast_heq hτT r).symm s₁.mem _ _).mpr hrv

/-! ### The borrows -/

/-- The pair a borrow binds (phase L.5d G3.2): the statements of the arguments `as` then of
the borrow `sl` run to words representing it in the fresh locals `ls`, the last ones the
words of the arguments -/
def BorrowVal (st : St N) (ctx : Ctx) (lv : Nat → Prop) {Γ : List (Ty N)} {α : Ty N} (as : Val N)
    (sl : List L.Stmt) (ls : List Nat) (st₃ : St N) (lα : Layout) (kp : Prop)
    (model : Env N (W₀.instW R C).env Γ → Option (α.denote (W₀.instW R C).env)) : Prop :=
  StOK st st₃ ∧ ls.Nodup ∧ (∀ x ∈ ls, st.next ≤ x ∧ x < st₃.next) ∧
  ∀ env xr, model env = some xr → ∃ NA, ∀ (fr : Nat → Prop) (s₀ : L.St),
    CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ → NA ≤ free s₀.mem →
    ∃ s₂, RunsTo prog (as.stmts ++ sl) s₀ .normal s₂ ∧ Frame st.next NA s₀ s₂ ∧
      (kp → (ls.drop (ls.length - as.vals.length)).map s₂.loc = as.vals.map (pval s₂.loc)) ∧
      RepF (W₀.instW R C) fr s₂.mem lα α xr (ls.map s₂.loc)

/-- The pair a borrow binds, from the arguments and the statements reading the element and
keeping the container (their words representing the pair) -/
theorem borrow_pack {st : St N} {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {Γ : List (Ty N)} {α : Ty N}
    {lα : Layout} {as : Val N} {P : WRel W₀ R C Γ} (hA : ExprRes W₀ R C prog st ctx lv as P)
    (sl : List L.Stmt) (ls : List Nat) (st₃ : St N) (hst₃ : StOK as.st st₃) (hnd : ls.Nodup)
    (hls : ∀ x ∈ ls, as.st.next ≤ x ∧ x < st₃.next)
    (kp : Prop) (model : Env N (W₀.instW R C).env Γ → Option (α.denote (W₀.instW R C).env))
    (hwords : ∀ env xr, model env = some xr → ∀ (fr : Nat → Prop) (s₁ : L.St), ArenaOK s₁.mem →
      P fr env s₁.mem (as.vals.map (pval s₁.loc)) →
      ∃ s₂, RunsTo prog sl s₁ .normal s₂ ∧ s₂.mem = s₁.mem ∧ (∀ y, y ∉ ls → s₂.loc y = s₁.loc y) ∧
        (kp → (ls.drop (ls.length - as.vals.length)).map s₂.loc = as.vals.map (pval s₁.loc)) ∧
        RepF (W₀.instW R C) fr s₂.mem lα α xr (ls.map s₂.loc)) :
    BorrowVal W₀ R C prog st ctx lv as sl ls st₃ lα kp model := by
  obtain ⟨hsA, -, hrA, hrunA⟩ := hA
  refine ⟨hsA.trans hst₃, hnd, fun x hx => ⟨Nat.le_trans hsA.1 (hls x hx).1, (hls x hx).2⟩, fun env xr hxr => ?_⟩
  obtain ⟨NA, hrunA⟩ := hrunA env
  refine ⟨NA, fun fr s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc hfree
  obtain ⟨s₂, hrun₂, hm₂, hout₂, hws₂, hrep₂⟩ := hwords env xr hxr fr s₁ hfr₁.1.ok hw₁
  have hfr₂ : Frame st.next NA s₀ s₂ := ⟨hm₂ ▸ hfr₁.1, hm₂ ▸ hfr₁.2.1, fun y hy =>
    (hout₂ y (fun hyl => by have := (hls y hyl).1; have := hsA.1; omega)).trans (hfr₁.2.2 y hy)⟩
  refine ⟨s₂, RunsTo.append hrun₁ hrun₂, hfr₂, fun hk => ?_, hrep₂⟩
  rw [hws₂ hk]
  exact List.map_congr_left fun e he => (pval_frame ctx st.next as.st.next s₁.loc s₂.loc
    (fun ls' hls' x hx => hout₂ x (fun hxl => by
      have := hctxb ls' hls' x hx; have := (hls x hxl).1; have := hsA.1; omega))
    (fun x _ hx2 => hout₂ x (fun hxl => by have := (hls x hxl).1; omega)) e (hrA e he)).symm

include hplat hW hal in
/-- The pair a borrow binds (phase L.5d G3.2): its statements, its continuation compiled with
the owned blocks the borrow passes on (`borrowOwn`), the pair at its layout -/
theorem borrow_val {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx}
    (hctxb : CtxBelow ctx st.next) {own : Own} {d : Dest} {Γ : List (Ty N)} {α τ : Ty N} {Δ : List (Ty N)}
    (m : MutIndex) (targs : List (Ty N)) (cargs : List CArg)
    (inputs : List (Ty N)) (h₁ : _) (h₂ : _) (args : IExprs N F G (W₀.instW R C).env Γ inputs) (p : Pat N α Δ)
    (k : Stmt N F G (W₀.instW R C).env (Δ ++ Γ) (.result τ))
    (hlv : ∀ i ∈ args.fvs, lv i) (hstd : args.std) (hcal : args.callees W₀ R C prog)
    {ss : List L.Stmt} {st' : St N} {out : Out}
    (h : stmt summ st ctx own d (.borrow m targs cargs inputs h₁ h₂ args p k) = .ok (ss, st', out)) :
    ∃ (as : Val N) (sl : List L.Stmt) (ls : List Nat) (st₃ : St N) (vs : List (List Nat)) (sk : List L.Stmt)
      (lα : Layout) (model : Env N (W₀.instW R C).env Γ → Option (α.denote (W₀.instW R C).env)),
      ss = as.stmts ++ sl ++ sk ∧ exprs st ctx args = .ok as ∧ bindPat st₃.resolve p ls = .ok vs ∧
      stmt summ st₃ (vs ++ ctx) (borrowOwn st₃.resolve own ctx (down Δ.length k.fvs) m α args vs ls) d k =
        .ok (sk, st', out) ∧
      α.plain ∧ layout st.resolve α = .ok lα ∧ (m = .array → as.vals.length = 2) ∧
      (∀ env, (Stmt.borrow m targs cargs inputs h₁ h₂ args p k).execU env =
        (model env).bind fun x => k.execU ((p.bindEnv x).append env)) ∧
      BorrowVal W₀ R C prog st ctx lv as sl ls st₃ lα (m = .array) model := by
  simp only [stmt, Bind.bind, Except.bind] at h
  split at h
  · cases h
  rename_i u hsig
  obtain ⟨hpt, hins, hpins, hpo, hout⟩ := checkSig_ok st _ _ _ _ _ hsig
  split at h
  · cases h
  rename_i ls₀ hls₀
  split at h
  · cases h
  rename_i as has
  split at h
  · cases h
  rename_i kn hkn
  obtain ⟨ke, nn⟩ := kn
  -- the arguments, at the substituted signature
  rw [resolveArgs_eq st R C hres hresC] at hins hout
  rw [hres] at hins hls₀ hout
  have hins' : substs R C inputs =
      substs R C (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim m.prim)).inputs) := by
    rw [substs_subst, substs_eq_map, substs_eq_map]; exact hins
  have hT : Tys.denote (W₀.instW R C).env inputs =
      Tys.denote (W₀.instW R C).env (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim m.prim)).inputs) :=
    h₁.trans (denotes_subst _ targs cargs _).symm
  let xs' : Env N (W₀.instW R C).env Γ →
      Env N (W₀.instW R C).env (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim m.prim)).inputs) :=
    fun env => Env.ofHList _ (cast (congrArg HList hT) (args.denote env).toHList)
  have hxs' : ∀ env, HEq (args.denote env).toHList (xs' env).toHList := fun env => by
    show HEq _ (Env.ofHList _ _).toHList
    rw [Env.toHList_ofHList]; exact (cast_heq _ _).symm
  have hplin : Tys.plainB inputs = true := plainB_of_getElem _ (fun j hj => hpins j hj)
  have hplsub : Tys.plainB (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim m.prim)).inputs) = true :=
    plains_subst targs cargs hpt _ (prim_inputs_plain m.prim)
  have hA₀ := (expr_correct_aux W₀ R C prog hW hal hplat (sizeOf args)).2.1 st hres hresC ctx hctxb lv args hlv
    (Nat.le_refl _) hstd hcal as has ls₀ (by rw [substs_eq_map]; exact hls₀)
  have hA := ExprRes.congr W₀ R C prog hA₀ (fun fr env m loc hw =>
    (RepEnvF_transport W₀ R C _ _ ls₀ _ _ hplin hplsub hins' (hxs' env) m _).mp hw)
  have hls₀' : layoutsAt (layoutF (maxDepth - 1))
      (substs R C (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim m.prim)).inputs)) = .ok ls₀ := by
    rw [← hins', substs_eq_map]; exact hls₀
  have hmodel : ∀ env, HEq (h₁ ▸ (args.denote env).toHList) (xs' env).toHList :=
    fun env => (heq_eqRec_list h₁ _).trans (hxs' env)
  have hout' : subst R C (.result α) =
      subst R C (subst targs cargs (FunRef.sig (N := N) (F := F) (.prim m.prim)).output) := by
    rw [subst_subst]; exact hout
  have hpα : α.plain := hpo
  cases m
  case array =>
    split at h
    all_goals first | contradiction | (simp [throw, throwThe, MonadExceptOf.throw, Except.bind] at h; done) | skip
    rename_i a' i' _ hvals
    dsimp only at h
    generalize hlw : loadWords as.st a' i' ke = lw at h
    obtain ⟨sl₁, el, st₄⟩ := lw
    generalize hmt : materialize st₄ as.vals = mt at h
    obtain ⟨sc, cl, st₃⟩ := mt
    simp only [Pure.pure, Except.pure] at h
    split at h
    · cases h
    rename_i vs hvs
    split at h
    · cases h
    rename_i r' hk
    obtain ⟨sk, st'', _⟩ := r'
    cases h
    simp only [loadWords, Prod.mk.injEq] at hlw
    obtain ⟨rfl, rfl, rfl⟩ := hlw
    rw [materialize_eq] at hmt
    simp only [Prod.mk.injEq] at hmt
    obtain ⟨rfl, rfl, rfl⟩ := hmt
    have hfe := fresh_spec as.st ke
    obtain ⟨hnde, hlene, hrange₁, hn₄, hr₄, hrC₄⟩ := hfe
    have hfc := fresh_spec (fresh as.st ke).2 as.vals.length
    obtain ⟨hndc, hlenc, hrange₂, hn₃, hr₃, hrC₃⟩ := hfc
    -- the layouts
    obtain ⟨⟨le₀, hle₀, rfl⟩, hn', hK'⟩ := primArgs_ok as.st R C (hA.1.res hres) (hA.1.resC hresC) targs cargs ke nn hkn
    have hK : substCArg C (cargs.getD 0 (.lit 0 (Nat.zero_le _))) = .lit nn hn' := by
      rw [← hK']; cases cargs <;> rfl
    have hT : subst R C (targs.getD 0 .unit) = (substs R C targs).getD 0 .unit := (getD_substs R C targs 0).symm
    have hle : layoutAt (layoutF (maxDepth - 1)) (subst R C (targs.getD 0 .unit)) = .ok le₀ := by rw [hT]; exact hle₀
    have hsc : ∀ (cs : List CArg) (i : Nat), substCArg cs (.var i) = cs.getD i (.lit 0 (Nat.zero_le _)) :=
      fun _ _ => rfl
    simp only [FunRef.sig, FunRef.def, Prim.def, MutIndex.prim, substs, subst, hsc] at hls₀'
    obtain ⟨l₁, ls₁, rfl, hl₁, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀'
    obtain ⟨l₂, ls₂, rfl, hl₂, hls₂⟩ := layoutsAt_cons _ _ _ _ hls₁
    obtain rfl := layoutsAt_nil _ _ hls₂
    rw [hK] at hl₁
    obtain ⟨_, _, le, hlit, hle', hfit, rfl⟩ := layoutAt_array _ _ _ _ hl₁
    cases hlit
    rw [hle] at hle'
    have hlele : le₀ = le := by injection hle'
    subst hlele
    obtain ⟨rfl, -⟩ := layoutAt_scalar _ _ _ hl₂ (by decide)
    simp only [FunRef.sig, FunRef.def, Prim.def, MutIndex.prim, subst, substs, hsc, Ty.result.injEq] at hout'
    have hpT : (targs.getD 0 .unit).plain := plains_getD targs 0 hpt
    have hlα : layout st.resolve α = .ok (.tuple [le₀, .setter (.block le₀ nn)]) := by
      rw [layout_eq R C st hres, hout', hK]
      simp only [layoutAt, layoutsAt, Bind.bind, Except.bind, hle, hfit, Ty.beq_refl', Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      rfl
    refine ⟨as, _, _, _, vs, sk, _, _, rfl, has, hvs, hk, hpα, hlα, (fun _ => by rw [hvals]; rfl), fun env => rfl,
      borrow_pack W₀ R C prog hctxb hA _ _ _
      (StOK.trans ⟨by omega, hr₄, hrC₄⟩ ⟨by omega, hr₃, hrC₃⟩)
      (List.nodup_append.mpr ⟨hnde, hndc, fun a ha b hb hab => by
        have := (hrange₁ a ha).2; have := (hrange₂ b hb).1; omega⟩)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨(hrange₁ x hx).1, by have := (hrange₁ x hx).2; omega⟩
        · exact ⟨by have := (hrange₂ x hx).1; omega, by rw [hn₃]; exact (hrange₂ x hx).2⟩)
      _ _ (fun env xr hxr fr s₁ hok hw => ?_)⟩
    obtain ⟨hsA, hpA, hrA, -⟩ := hA
    rw [hvals] at hpA hrA
    have hpa : pureE a' = true ∧ pureE i' = true := by simpa using hpA
    -- the arguments
    have hys := hmodel env
    generalize hxe : xs' env = xe at hw hys
    cases xe with | cons x₁ xe =>
    cases xe with | cons x₂ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, hr₄, rfl⟩, hws⟩ : ∃ w₁ w₂,
        RepF (W₀.instW R C) fr s₁.mem (.block le₀ nn)
          (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))) x₁ w₁ ∧
        (∃ w₃ w₄, RepF (W₀.instW R C) fr s₁.mem .word (Ty.scalar (.u .Usize)) x₂ w₃ ∧ w₄ = [] ∧ w₂ = w₃ ++ w₄) ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw
    subst hr₄
    have hr₁c := hr₁
    obtain ⟨off, rfl, hlenx, htop, hel⟩ := Eq.mp (Rep_block (W₀.instW R C) s₁.mem w₁ le₀ nn (targs.getD 0 .unit)
      (cargs.getD 0 (.lit 0 (Nat.zero_le _))) x₁) hr₁.1
    have hr₃' := Eq.mp (Rep_scalar (W₀.instW R C) s₁.mem w₃ (.u .Usize) x₂) hr₃.1
    rw [scalarWord_usize hplat x₂] at hr₃'
    subst hr₃'
    rw [hvals] at hws
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.cons.injEq,
      and_true] at hws
    obtain ⟨hwa, hwi⟩ := hws
    -- the model: the element and the setter
    generalize hyv : h₁ ▸ (args.denote env).toHList = ys at hxr hys
    cases ys with | cons y₁ ys =>
    cases ys with | cons y₂ ys =>
    cases ys
    obtain ⟨hy₁, hy₂⟩ := heq_hcons (denote_subst _ targs cargs (Ty.array (.var 0) (.var 0))).symm rfl hys
    obtain ⟨hy₂', -⟩ := heq_hcons rfl rfl hy₂
    obtain rfl : y₂ = x₂ := eq_of_heq hy₂'
    have hτα : α.denote (W₀.instW R C).env =
        (Ty.tuple [targs.getD 0 .unit, .arrow (targs.getD 0 .unit)
          (.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _))))]).denote (W₀.instW R C).env :=
      denote_eq_of_subst W₀ R C hout'
    have hbor := ofResult_heq hτα _ _ ((heq_eqRec_type h₂ _).trans
      (heq_array_borrow (tyAt_denote _ targs 0) (CArg.getD_map_denote _ cargs 0) y₁ x₁ hy₁ y₂)) xr hxr
    obtain ⟨hi, hpair⟩ := array_borrow_ok x₁ y₂ _ hbor
    have hi' : y₂.val < nn := Nat.lt_of_lt_of_eq hi hlenx
    have hx₂ : y₂.val < 2 ^ 64 := by have := y₂.hBounds; simpa [hplat] using this
    have hbd : off + y₂.val * le₀.size + le₀.size ≤ (heap s₁.mem).size := by
      have : (y₂.val + 1) * le₀.size ≤ nn * le₀.size := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; have := hok.1; omega
    have hfr' : ∀ (loc : L.Locals), (∀ y, y ∉ (fresh as.st le₀.size).1 → loc y = s₁.loc y) →
        ∀ e, readsIn ctx st.next as.st.next e → pval loc e = pval s₁.loc e := fun loc hloc e he =>
      pval_frame ctx st.next as.st.next s₁.loc loc
        (fun ls' hls' x hx => hloc x (fun hxl => by
          have := hctxb ls' hls' x hx; have := (hrange₁ x hxl).1; have := hsA.1; omega))
        (fun x _ hx2 => hloc x (fun hxl => by have := (hrange₁ x hxl).1; omega)) e he
    obtain ⟨s', hrun', hm', hloc', hmap'⟩ := exec_loadWords prog a' i' hpa.1 hpa.2 le₀.size
      (fresh as.st le₀.size).1 hlene hnde s₁ off y₂.val hwa hwi hx₂ hbd hok.2
      (fun loc hloc => ⟨hfr' loc hloc a' (hrA a' (by simp)), hfr' loc hloc i' (hrA i' (by simp))⟩)
    obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog (fresh (fresh as.st le₀.size).2 as.vals.length).1
      as.vals hlenc hndc (by rw [hvals]; simpa using hpa) s' (fun loc hloc e he => by
        have h1 : ∀ e, readsIn ctx st.next as.st.next e → pval loc e = pval s'.loc e := fun e he' =>
          pval_frame ctx st.next as.st.next s'.loc loc
            (fun ls' hls' x hx => hloc x (fun hxl => by
              have := hctxb ls' hls' x hx; have := (hrange₂ x hxl).1; have := hsA.1; omega))
            (fun x _ hx2 => hloc x (fun hxl => by have := (hrange₂ x hxl).1; omega)) e he'
        exact h1 e (hrA e (by rw [← hvals]; exact he)))
    have hvs₁ : as.vals.map (pval s'.loc) = [UInt64.ofNat off, UInt64.ofNat y₂.val] := by
      rw [hvals]
      simp only [List.map_cons, List.map_nil]
      rw [hfr' s'.loc hloc' a' (hrA a' (by simp)), hfr' s'.loc hloc' i' (hrA i' (by simp)), hwa, hwi]
    refine ⟨s₂, RunsTo.append hrun' hrun₂, by rw [hm₂, hm'], fun y hy => ?_, ?_, ?_⟩
    · rw [hout₂ y (fun h => hy (List.mem_append_right _ h)), hloc' y (fun h => hy (List.mem_append_left _ h))]
    · intro _
      rw [List.length_append, hlenc, Nat.add_sub_cancel, List.drop_left, hmap₂]
      exact List.map_congr_left fun e he => hfr' s'.loc hloc' e (hrA e (by rw [← hvals]; exact he))
    rw [List.map_append, hmap₂, hvs₁, hm₂, hm']
    have hel₂ : (fresh as.st le₀.size).1.map s₂.loc = (fresh as.st le₀.size).1.map s'.loc :=
      List.map_congr_left (fun y hy => hout₂ y (fun h => by
        have := (hrange₁ y hy).2; have := (hrange₂ y h).1; omega))
    rw [hel₂, hmap']
    -- the element and the setter read what the array reads
    have hpC : (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))).plain := by
      simpa [Ty.plain, Ty.plainB] using hpT
    refine RepF.of_rep W₀ R C hres hlα hok ?_ fun _ a ha hf => ?_
    swap
    · rcases fpW_borrow _ _ _ _ [UInt64.ofNat off] _ (by simp) rfl a hf with hf | hf
      · exact elem_block_avoid (by have := hok.1; have := hok.2; omega) (hr₁c.2 hpC).2 y₂.val hi' a ha hf
      · exact (hr₁c.2 hpC).2 a ha hf
    refine (Rep_transport W₀ R C (α' := Ty.tuple [targs.getD 0 .unit, .arrow (targs.getD 0 .unit)
      (.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _))))]) hpα
      (by simp [Ty.plain, Ty.plainB, Tys.plainB] at hpT ⊢; exact hpT) hout' xr _
      ((cast_heq hτα xr).symm.trans (heq_of_eq hpair)) s₁.mem _ _).mpr ?_
    refine Eq.mpr (Rep_tuple (W₀.instW R C) s₁.mem _ [le₀, .setter (.block le₀ nn)] _ _) ?_
    refine Eq.mpr (RepTuple_cons (W₀.instW R C) s₁.mem _ le₀ [.setter (.block le₀ nn)] _ _ [] _) ?_
    refine ⟨_, [UInt64.ofNat off, UInt64.ofNat y₂.val], hel y₂.val hi, ?_, rfl⟩
    refine Eq.mpr (RepTuple_one (W₀.instW R C) s₁.mem _ _ _ _) ?_
    refine Eq.mpr (Rep_setter_array (W₀.instW R C) s₁.mem _ _ _ _ _ _) ?_
    exact ⟨x₁, y₂, [UInt64.ofNat off], HEq.rfl, hi, hr₁c.1, rfl⟩
  case slice =>
    split at h
    all_goals first | contradiction | (simp [throw, throwThe, MonadExceptOf.throw, Except.bind] at h; done) | skip
    rename_i a' len' i' _ hvals
    dsimp only at h
    generalize hlw : loadWords as.st a' i' ke = lw at h
    obtain ⟨sl₁, el, st₄⟩ := lw
    generalize hmt : materialize st₄ as.vals = mt at h
    obtain ⟨sc, cl, st₃⟩ := mt
    simp only [Pure.pure, Except.pure] at h
    split at h
    · cases h
    rename_i vs hvs
    split at h
    · cases h
    rename_i r' hk
    obtain ⟨sk, st'', _⟩ := r'
    cases h
    simp only [loadWords, Prod.mk.injEq] at hlw
    obtain ⟨rfl, rfl, rfl⟩ := hlw
    rw [materialize_eq] at hmt
    simp only [Prod.mk.injEq] at hmt
    obtain ⟨rfl, rfl, rfl⟩ := hmt
    have hfe := fresh_spec as.st ke
    obtain ⟨hnde, hlene, hrange₁, hn₄, hr₄, hrC₄⟩ := hfe
    have hfc := fresh_spec (fresh as.st ke).2 as.vals.length
    obtain ⟨hndc, hlenc, hrange₂, hn₃, hr₃, hrC₃⟩ := hfc
    -- the layouts
    obtain ⟨⟨le₀, hle₀, rfl⟩, hn', hK'⟩ := primArgs_ok as.st R C (hA.1.res hres) (hA.1.resC hresC) targs cargs ke nn hkn
    have hT : subst R C (targs.getD 0 .unit) = (substs R C targs).getD 0 .unit := (getD_substs R C targs 0).symm
    have hle : layoutAt (layoutF (maxDepth - 1)) (subst R C (targs.getD 0 .unit)) = .ok le₀ := by rw [hT]; exact hle₀
    have hsc : ∀ (cs : List CArg) (i : Nat), substCArg cs (.var i) = cs.getD i (.lit 0 (Nat.zero_le _)) :=
      fun _ _ => rfl
    simp only [FunRef.sig, FunRef.def, Prim.def, MutIndex.prim, substs, subst, hsc] at hls₀'
    obtain ⟨l₁, ls₁, rfl, hl₁, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀'
    obtain ⟨l₂, ls₂, rfl, hl₂, hls₂⟩ := layoutsAt_cons _ _ _ _ hls₁
    obtain rfl := layoutsAt_nil _ _ hls₂
    obtain ⟨le, hle', rfl⟩ := layoutAt_slice _ _ _ hl₁
    rw [hle] at hle'
    have hlele : le₀ = le := by injection hle'
    subst hlele
    obtain ⟨rfl, -⟩ := layoutAt_scalar _ _ _ hl₂ (by decide)
    simp only [FunRef.sig, FunRef.def, Prim.def, MutIndex.prim, subst, substs, hsc, Ty.result.injEq] at hout'
    have hpT : (targs.getD 0 .unit).plain := plains_getD targs 0 hpt
    have hlα : layout st.resolve α = .ok (.tuple [le₀, .setter (.slice le₀)]) := by
      rw [layout_eq R C st hres, hout']
      simp only [layoutAt, layoutsAt, layoutVec, Bind.bind, Except.bind, hle, Ty.beq_refl', Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      rfl
    refine ⟨as, _, _, _, vs, sk, _, _, rfl, has, hvs, hk, hpα, hlα, (fun h => by cases h), fun env => rfl,
      borrow_pack W₀ R C prog hctxb hA _ _ _
      (StOK.trans ⟨by omega, hr₄, hrC₄⟩ ⟨by omega, hr₃, hrC₃⟩)
      (List.nodup_append.mpr ⟨hnde, hndc, fun a ha b hb hab => by
        have := (hrange₁ a ha).2; have := (hrange₂ b hb).1; omega⟩)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨(hrange₁ x hx).1, by have := (hrange₁ x hx).2; omega⟩
        · exact ⟨by have := (hrange₂ x hx).1; omega, by rw [hn₃]; exact (hrange₂ x hx).2⟩)
      _ _ (fun env xr hxr fr s₁ hok hw => ?_)⟩
    obtain ⟨hsA, hpA, hrA, -⟩ := hA
    rw [hvals] at hpA hrA
    have hpa : pureE a' = true ∧ pureE len' = true ∧ pureE i' = true := by simpa using hpA
    -- the arguments
    have hys := hmodel env
    generalize hxe : xs' env = xe at hw hys
    cases xe with | cons x₁ xe =>
    cases xe with | cons x₂ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, hr₄, rfl⟩, hws⟩ : ∃ w₁ w₂,
        RepF (W₀.instW R C) fr s₁.mem (.slice le₀) (Ty.slice (targs.getD 0 .unit)) x₁ w₁ ∧
        (∃ w₃ w₄, RepF (W₀.instW R C) fr s₁.mem .word (Ty.scalar (.u .Usize)) x₂ w₃ ∧ w₄ = [] ∧ w₂ = w₃ ++ w₄) ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw
    subst hr₄
    have hr₁c := hr₁
    obtain ⟨off, rfl, htop, hel⟩ := Eq.mp (Rep_slice (W₀.instW R C) s₁.mem w₁ le₀ (targs.getD 0 .unit) x₁) hr₁.1
    have hr₃' := Eq.mp (Rep_scalar (W₀.instW R C) s₁.mem w₃ (.u .Usize) x₂) hr₃.1
    rw [scalarWord_usize hplat x₂] at hr₃'
    subst hr₃'
    rw [hvals] at hws
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.cons.injEq,
      and_true] at hws
    obtain ⟨hwa, hwl, hwi⟩ := hws
    -- the model: the element and the setter
    generalize hyv : h₁ ▸ (args.denote env).toHList = ys at hxr hys
    cases ys with | cons y₁ ys =>
    cases ys with | cons y₂ ys =>
    cases ys
    obtain ⟨hy₁, hy₂⟩ := heq_hcons (denote_subst _ targs cargs (Ty.slice (.var 0))).symm rfl hys
    obtain ⟨hy₂', -⟩ := heq_hcons rfl rfl hy₂
    obtain rfl : y₂ = x₂ := eq_of_heq hy₂'
    have hτα : α.denote (W₀.instW R C).env =
        (Ty.tuple [targs.getD 0 .unit, .arrow (targs.getD 0 .unit) (Ty.slice (targs.getD 0 .unit))]).denote (W₀.instW R C).env :=
      denote_eq_of_subst W₀ R C hout'
    have hbor := ofResult_heq hτα _ _ ((heq_eqRec_type h₂ _).trans
      (heq_slice_borrow (tyAt_denote _ targs 0) y₁ x₁ hy₁ y₂)) xr hxr
    obtain ⟨hi, hpair⟩ := slice_borrow_ok x₁ y₂ _ hbor
    have hx₂ : y₂.val < 2 ^ 64 := by have := y₂.hBounds; simpa [hplat] using this
    have hbi : (y₂.val + 1) * le₀.size ≤ (Slice.val x₁).length * le₀.size := Nat.mul_le_mul_right _ hi
    have htop' := Nat.le_trans (Nat.add_le_add_left hbi off) htop
    have hbd : off + y₂.val * le₀.size + le₀.size ≤ (heap s₁.mem).size := by
      rw [Nat.succ_mul] at htop'; have := hok.1; omega
    have hfr' : ∀ (loc : L.Locals), (∀ y, y ∉ (fresh as.st le₀.size).1 → loc y = s₁.loc y) →
        ∀ e, readsIn ctx st.next as.st.next e → pval loc e = pval s₁.loc e := fun loc hloc e he =>
      pval_frame ctx st.next as.st.next s₁.loc loc
        (fun ls' hls' x hx => hloc x (fun hxl => by
          have := hctxb ls' hls' x hx; have := (hrange₁ x hxl).1; have := hsA.1; omega))
        (fun x _ hx2 => hloc x (fun hxl => by have := (hrange₁ x hxl).1; omega)) e he
    obtain ⟨s', hrun', hm', hloc', hmap'⟩ := exec_loadWords prog a' i' hpa.1 hpa.2.2 le₀.size
      (fresh as.st le₀.size).1 hlene hnde s₁ off y₂.val hwa hwi hx₂ hbd hok.2
      (fun loc hloc => ⟨hfr' loc hloc a' (hrA a' (by simp)), hfr' loc hloc i' (hrA i' (by simp))⟩)
    obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog (fresh (fresh as.st le₀.size).2 as.vals.length).1
      as.vals hlenc hndc (by rw [hvals]; simpa using hpa) s' (fun loc hloc e he => by
        have h1 : ∀ e, readsIn ctx st.next as.st.next e → pval loc e = pval s'.loc e := fun e he' =>
          pval_frame ctx st.next as.st.next s'.loc loc
            (fun ls' hls' x hx => hloc x (fun hxl => by
              have := hctxb ls' hls' x hx; have := (hrange₂ x hxl).1; have := hsA.1; omega))
            (fun x _ hx2 => hloc x (fun hxl => by have := (hrange₂ x hxl).1; omega)) e he'
        exact h1 e (hrA e (by rw [← hvals]; exact he)))
    have hvs₁ : as.vals.map (pval s'.loc) =
        [UInt64.ofNat off, UInt64.ofNat (Slice.val x₁).length, UInt64.ofNat y₂.val] := by
      rw [hvals]
      simp only [List.map_cons, List.map_nil]
      rw [hfr' s'.loc hloc' a' (hrA a' (by simp)), hfr' s'.loc hloc' len' (hrA len' (by simp)),
        hfr' s'.loc hloc' i' (hrA i' (by simp)), hwa, hwl, hwi]
      rfl
    refine ⟨s₂, RunsTo.append hrun' hrun₂, by rw [hm₂, hm'], fun y hy => ?_, ?_, ?_⟩
    · rw [hout₂ y (fun h => hy (List.mem_append_right _ h)), hloc' y (fun h => hy (List.mem_append_left _ h))]
    · intro _
      rw [List.length_append, hlenc, Nat.add_sub_cancel, List.drop_left, hmap₂]
      exact List.map_congr_left fun e he => hfr' s'.loc hloc' e (hrA e (by rw [← hvals]; exact he))
    rw [List.map_append, hmap₂, hvs₁, hm₂, hm']
    have hel₂ : (fresh as.st le₀.size).1.map s₂.loc = (fresh as.st le₀.size).1.map s'.loc :=
      List.map_congr_left (fun y hy => hout₂ y (fun h => by
        have := (hrange₁ y hy).2; have := (hrange₂ y h).1; omega))
    rw [hel₂, hmap']
    -- the element and the setter read what the slice reads
    have hpC : (Ty.slice (targs.getD 0 .unit)).plain := by simpa [Ty.plain, Ty.plainB] using hpT
    refine RepF.of_rep W₀ R C hres hlα hok ?_ fun _ a ha hf => ?_
    swap
    · rcases fpW_borrow _ _ _ _ [UInt64.ofNat off, UInt64.ofNat (Slice.val x₁).length] _ (by simp) rfl a hf with
        hf | hf
      · exact elem_slice_avoid (by have := hok.1; have := hok.2; omega) (slice_length_lt hplat x₁)
          (hr₁c.2 hpC).2 y₂.val hi a ha hf
      · exact (hr₁c.2 hpC).2 a ha hf
    refine (Rep_transport W₀ R C (α' := Ty.tuple [targs.getD 0 .unit, .arrow (targs.getD 0 .unit)
      (Ty.slice (targs.getD 0 .unit))]) hpα
      (by simp [Ty.plain, Ty.plainB, Tys.plainB] at hpT ⊢; exact hpT) hout' xr _
      ((cast_heq hτα xr).symm.trans (heq_of_eq hpair)) s₁.mem _ _).mpr ?_
    refine Eq.mpr (Rep_tuple (W₀.instW R C) s₁.mem _ [le₀, .setter (.slice le₀)] _ _) ?_
    refine Eq.mpr (RepTuple_cons (W₀.instW R C) s₁.mem _ le₀ [.setter (.slice le₀)] _ _ [] _) ?_
    refine ⟨_, [UInt64.ofNat off, UInt64.ofNat (Slice.val x₁).length, UInt64.ofNat y₂.val], hel y₂.val hi, ?_, rfl⟩
    refine Eq.mpr (RepTuple_one (W₀.instW R C) s₁.mem _ _ _ _) ?_
    refine Eq.mpr (Rep_setter_slice (W₀.instW R C) s₁.mem _ _ _ _ _) ?_
    exact ⟨x₁, y₂, [UInt64.ofNat off, UInt64.ofNat (Slice.val x₁).length], HEq.rfl, hi, hr₁c.1, rfl⟩
  case vec =>
    split at h
    all_goals first | contradiction | (simp [throw, throwThe, MonadExceptOf.throw, Except.bind] at h; done) | skip
    rename_i a' len' i' _ hvals
    dsimp only at h
    generalize hlw : loadWords as.st a' i' ke = lw at h
    obtain ⟨sl₁, el, st₄⟩ := lw
    generalize hmt : materialize st₄ as.vals = mt at h
    obtain ⟨sc, cl, st₃⟩ := mt
    simp only [Pure.pure, Except.pure] at h
    split at h
    · cases h
    rename_i vs hvs
    split at h
    · cases h
    rename_i r' hk
    obtain ⟨sk, st'', _⟩ := r'
    cases h
    simp only [loadWords, Prod.mk.injEq] at hlw
    obtain ⟨rfl, rfl, rfl⟩ := hlw
    rw [materialize_eq] at hmt
    simp only [Prod.mk.injEq] at hmt
    obtain ⟨rfl, rfl, rfl⟩ := hmt
    have hfe := fresh_spec as.st ke
    obtain ⟨hnde, hlene, hrange₁, hn₄, hr₄, hrC₄⟩ := hfe
    have hfc := fresh_spec (fresh as.st ke).2 as.vals.length
    obtain ⟨hndc, hlenc, hrange₂, hn₃, hr₃, hrC₃⟩ := hfc
    -- the layouts
    obtain ⟨⟨le₀, hle₀, rfl⟩, hn', hK'⟩ := primArgs_ok as.st R C (hA.1.res hres) (hA.1.resC hresC) targs cargs ke nn hkn
    have hT : subst R C (targs.getD 0 .unit) = (substs R C targs).getD 0 .unit := (getD_substs R C targs 0).symm
    have hle : layoutAt (layoutF (maxDepth - 1)) (subst R C (targs.getD 0 .unit)) = .ok le₀ := by rw [hT]; exact hle₀
    have hsc : ∀ (cs : List CArg) (i : Nat), substCArg cs (.var i) = cs.getD i (.lit 0 (Nat.zero_le _)) :=
      fun _ _ => rfl
    simp only [FunRef.sig, FunRef.def, Prim.def, MutIndex.prim, substs, subst, hsc] at hls₀'
    obtain ⟨l₁, ls₁, rfl, hl₁, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀'
    obtain ⟨l₂, ls₂, rfl, hl₂, hls₂⟩ := layoutsAt_cons _ _ _ _ hls₁
    obtain rfl := layoutsAt_nil _ _ hls₂
    rcases layoutAt_adt _ _ _ _ _ hl₁ with ⟨τ'', le, -, htg, -, hle', rfl⟩ | ⟨_, _, hTi, -⟩ |
      ⟨hne, -⟩
    rotate_left
    · cases hTi
    · exact absurd rfl hne
    simp only [List.cons.injEq, and_true] at htg
    subst htg
    rw [hle] at hle'
    have hlele : le₀ = le := by injection hle'
    subst hlele
    obtain ⟨rfl, -⟩ := layoutAt_scalar _ _ _ hl₂ (by decide)
    simp only [FunRef.sig, FunRef.def, Prim.def, MutIndex.prim, subst, substs, hsc, Ty.result.injEq] at hout'
    have hpT : (targs.getD 0 .unit).plain := plains_getD targs 0 hpt
    have hlα : layout st.resolve α = .ok (.tuple [le₀, .setter (.slice le₀)]) := by
      rw [layout_eq R C st hres, hout']
      simp only [layoutAt, layoutsAt, layoutVec, Bind.bind, Except.bind, hle, Ty.beq_refl', Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, List.map_nil]
      rfl
    refine ⟨as, _, _, _, vs, sk, _, _, rfl, has, hvs, hk, hpα, hlα, (fun h => by cases h), fun env => rfl,
      borrow_pack W₀ R C prog hctxb hA _ _ _
      (StOK.trans ⟨by omega, hr₄, hrC₄⟩ ⟨by omega, hr₃, hrC₃⟩)
      (List.nodup_append.mpr ⟨hnde, hndc, fun a ha b hb hab => by
        have := (hrange₁ a ha).2; have := (hrange₂ b hb).1; omega⟩)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨(hrange₁ x hx).1, by have := (hrange₁ x hx).2; omega⟩
        · exact ⟨by have := (hrange₂ x hx).1; omega, by rw [hn₃]; exact (hrange₂ x hx).2⟩)
      _ _ (fun env xr hxr fr s₁ hok hw => ?_)⟩
    obtain ⟨hsA, hpA, hrA, -⟩ := hA
    rw [hvals] at hpA hrA
    have hpa : pureE a' = true ∧ pureE len' = true ∧ pureE i' = true := by simpa using hpA
    -- the arguments
    have hys := hmodel env
    generalize hxe : xs' env = xe at hw hys
    cases xe with | cons x₁ xe =>
    cases xe with | cons x₂ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, hr₄, rfl⟩, hws⟩ : ∃ w₁ w₂,
        RepF (W₀.instW R C) fr s₁.mem (.slice le₀) (Ty.adt (.builtin .vec) [targs.getD 0 .unit] []) x₁ w₁ ∧
        (∃ w₃ w₄, RepF (W₀.instW R C) fr s₁.mem .word (Ty.scalar (.u .Usize)) x₂ w₃ ∧ w₄ = [] ∧ w₂ = w₃ ++ w₄) ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw
    subst hr₄
    have hr₁c := hr₁
    obtain ⟨off, rfl, htop, hel⟩ := Eq.mp (Rep_vec (W₀.instW R C) s₁.mem w₁ le₀ (targs.getD 0 .unit) x₁) hr₁.1
    have hr₃' := Eq.mp (Rep_scalar (W₀.instW R C) s₁.mem w₃ (.u .Usize) x₂) hr₃.1
    rw [scalarWord_usize hplat x₂] at hr₃'
    subst hr₃'
    rw [hvals] at hws
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.cons.injEq,
      and_true] at hws
    obtain ⟨hwa, hwl, hwi⟩ := hws
    -- the model: the element and the setter
    generalize hyv : h₁ ▸ (args.denote env).toHList = ys at hxr hys
    cases ys with | cons y₁ ys =>
    cases ys with | cons y₂ ys =>
    cases ys
    obtain ⟨hy₁, hy₂⟩ := heq_hcons (denote_subst _ targs cargs (Ty.adt (.builtin .vec) [.var 0] [])).symm rfl hys
    obtain ⟨hy₂', -⟩ := heq_hcons rfl rfl hy₂
    obtain rfl : y₂ = x₂ := eq_of_heq hy₂'
    have hτα : α.denote (W₀.instW R C).env =
        (Ty.tuple [targs.getD 0 .unit, .arrow (targs.getD 0 .unit) (Ty.adt (.builtin .vec) [targs.getD 0 .unit] [])]).denote (W₀.instW R C).env :=
      denote_eq_of_subst W₀ R C hout'
    have hbor := ofResult_heq hτα _ _ ((heq_eqRec_type h₂ _).trans
      (heq_vec_borrow (tyAt_denote _ targs 0) y₁ x₁ hy₁ y₂)) xr hxr
    obtain ⟨hi, hpair⟩ := vec_borrow_ok x₁ y₂ _ hbor
    have hx₂ : y₂.val < 2 ^ 64 := by have := y₂.hBounds; simpa [hplat] using this
    have hbi : (y₂.val + 1) * le₀.size ≤ (alloc.vec.Vec.val x₁).length * le₀.size := Nat.mul_le_mul_right _ hi
    have htop' := Nat.le_trans (Nat.add_le_add_left hbi off) htop
    have hbd : off + y₂.val * le₀.size + le₀.size ≤ (heap s₁.mem).size := by
      rw [Nat.succ_mul] at htop'; have := hok.1; omega
    have hfr' : ∀ (loc : L.Locals), (∀ y, y ∉ (fresh as.st le₀.size).1 → loc y = s₁.loc y) →
        ∀ e, readsIn ctx st.next as.st.next e → pval loc e = pval s₁.loc e := fun loc hloc e he =>
      pval_frame ctx st.next as.st.next s₁.loc loc
        (fun ls' hls' x hx => hloc x (fun hxl => by
          have := hctxb ls' hls' x hx; have := (hrange₁ x hxl).1; have := hsA.1; omega))
        (fun x _ hx2 => hloc x (fun hxl => by have := (hrange₁ x hxl).1; omega)) e he
    obtain ⟨s', hrun', hm', hloc', hmap'⟩ := exec_loadWords prog a' i' hpa.1 hpa.2.2 le₀.size
      (fresh as.st le₀.size).1 hlene hnde s₁ off y₂.val hwa hwi hx₂ hbd hok.2
      (fun loc hloc => ⟨hfr' loc hloc a' (hrA a' (by simp)), hfr' loc hloc i' (hrA i' (by simp))⟩)
    obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog (fresh (fresh as.st le₀.size).2 as.vals.length).1
      as.vals hlenc hndc (by rw [hvals]; simpa using hpa) s' (fun loc hloc e he => by
        have h1 : ∀ e, readsIn ctx st.next as.st.next e → pval loc e = pval s'.loc e := fun e he' =>
          pval_frame ctx st.next as.st.next s'.loc loc
            (fun ls' hls' x hx => hloc x (fun hxl => by
              have := hctxb ls' hls' x hx; have := (hrange₂ x hxl).1; have := hsA.1; omega))
            (fun x _ hx2 => hloc x (fun hxl => by have := (hrange₂ x hxl).1; omega)) e he'
        exact h1 e (hrA e (by rw [← hvals]; exact he)))
    have hvs₁ : as.vals.map (pval s'.loc) =
        [UInt64.ofNat off, UInt64.ofNat (alloc.vec.Vec.val x₁).length, UInt64.ofNat y₂.val] := by
      rw [hvals]
      simp only [List.map_cons, List.map_nil]
      rw [hfr' s'.loc hloc' a' (hrA a' (by simp)), hfr' s'.loc hloc' len' (hrA len' (by simp)),
        hfr' s'.loc hloc' i' (hrA i' (by simp)), hwa, hwl, hwi]
      rfl
    refine ⟨s₂, RunsTo.append hrun' hrun₂, by rw [hm₂, hm'], fun y hy => ?_, ?_, ?_⟩
    · rw [hout₂ y (fun h => hy (List.mem_append_right _ h)), hloc' y (fun h => hy (List.mem_append_left _ h))]
    · intro _
      rw [List.length_append, hlenc, Nat.add_sub_cancel, List.drop_left, hmap₂]
      exact List.map_congr_left fun e he => hfr' s'.loc hloc' e (hrA e (by rw [← hvals]; exact he))
    rw [List.map_append, hmap₂, hvs₁, hm₂, hm']
    have hel₂ : (fresh as.st le₀.size).1.map s₂.loc = (fresh as.st le₀.size).1.map s'.loc :=
      List.map_congr_left (fun y hy => hout₂ y (fun h => by
        have := (hrange₁ y hy).2; have := (hrange₂ y h).1; omega))
    rw [hel₂, hmap']
    -- the element and the setter read what the vector reads
    have hpC : (Ty.adt (.builtin .vec) [targs.getD 0 .unit] [] : Ty N).plain := by
      simpa [Ty.plain, Ty.plainB, Tys.plainB] using hpT
    refine RepF.of_rep W₀ R C hres hlα hok ?_ fun _ a ha hf => ?_
    swap
    · rcases fpW_borrow _ _ _ _ [UInt64.ofNat off, UInt64.ofNat (alloc.vec.Vec.val x₁).length] _ (by simp) rfl a
        hf with hf | hf
      · exact elem_slice_avoid (by have := hok.1; have := hok.2; omega) (slice_length_lt hplat x₁.slice)
          (hr₁c.2 hpC).2 y₂.val hi a ha hf
      · exact (hr₁c.2 hpC).2 a ha hf
    refine (Rep_transport W₀ R C (α' := Ty.tuple [targs.getD 0 .unit, .arrow (targs.getD 0 .unit)
      (Ty.adt (.builtin .vec) [targs.getD 0 .unit] [])]) hpα
      (by simp [Ty.plain, Ty.plainB, Tys.plainB] at hpT ⊢; exact hpT) hout' xr _
      ((cast_heq hτα xr).symm.trans (heq_of_eq hpair)) s₁.mem _ _).mpr ?_
    refine Eq.mpr (Rep_tuple (W₀.instW R C) s₁.mem _ [le₀, .setter (.slice le₀)] _ _) ?_
    refine Eq.mpr (RepTuple_cons (W₀.instW R C) s₁.mem _ le₀ [.setter (.slice le₀)] _ _ [] _) ?_
    refine ⟨_, [UInt64.ofNat off, UInt64.ofNat (alloc.vec.Vec.val x₁).length, UInt64.ofNat y₂.val], hel y₂.val hi, ?_, rfl⟩
    refine Eq.mpr (RepTuple_one (W₀.instW R C) s₁.mem _ _ _ _) ?_
    refine Eq.mpr (Rep_setter_vec (W₀.instW R C) s₁.mem _ _ _ _ _) ?_
    exact ⟨x₁, y₂, [UInt64.ofNat off, UInt64.ofNat (alloc.vec.Vec.val x₁).length], HEq.rfl, hi, hr₁c.1, rfl⟩
  case arraySubslice =>
    split at h
    all_goals first | contradiction | (simp [throw, throwThe, MonadExceptOf.throw, Except.bind] at h; done) | skip
    rename_i a' s' e' _ hvals
    dsimp only at h
    generalize hmt : materialize as.st [.bin .add a' (.bin .mul s' (word ke)), .bin .sub e' s', a', s', word 1] = mt at h
    obtain ⟨sc, cl, st₃⟩ := mt
    simp only [Pure.pure, Except.pure] at h
    split at h
    · cases h
    rename_i vs hvs
    split at h
    · cases h
    rename_i r' hk
    obtain ⟨sk, st'', _⟩ := r'
    cases h
    rw [materialize_eq] at hmt
    simp only [Prod.mk.injEq] at hmt
    obtain ⟨rfl, rfl, rfl⟩ := hmt
    have hfc := fresh_spec as.st [L.Expr.bin .add a' (.bin .mul s' (word ke)), .bin .sub e' s', a', s', word 1].length
    obtain ⟨hndc, hlenc, hrange₂, hn₃, hr₃, hrC₃⟩ := hfc
    -- the layouts
    obtain ⟨⟨le₀, hle₀, rfl⟩, hn', hK'⟩ := primArgs_ok as.st R C (hA.1.res hres) (hA.1.resC hresC) targs cargs ke nn hkn
    have hK : substCArg C (cargs.getD 0 (.lit 0 (Nat.zero_le _))) = .lit nn hn' := by
      rw [← hK']; cases cargs <;> rfl
    have hT : subst R C (targs.getD 0 .unit) = (substs R C targs).getD 0 .unit := (getD_substs R C targs 0).symm
    have hle : layoutAt (layoutF (maxDepth - 1)) (subst R C (targs.getD 0 .unit)) = .ok le₀ := by rw [hT]; exact hle₀
    have hsc : ∀ (cs : List CArg) (i : Nat), substCArg cs (.var i) = cs.getD i (.lit 0 (Nat.zero_le _)) :=
      fun _ _ => rfl
    simp only [FunRef.sig, FunRef.def, Prim.def, MutIndex.prim, substs, subst, hsc] at hls₀'
    obtain ⟨l₁, ls₁, rfl, hl₁, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀'
    obtain ⟨l₂, ls₂, rfl, hl₂, hls₂⟩ := layoutsAt_cons _ _ _ _ hls₁
    obtain rfl := layoutsAt_nil _ _ hls₂
    rw [hK] at hl₁
    obtain ⟨_, _, le, hlit, hle', hfit, rfl⟩ := layoutAt_array _ _ _ _ hl₁
    cases hlit
    rw [hle] at hle'
    have hlele : le₀ = le := by injection hle'
    subst hlele
    have hl₂' : l₂ = .adt false [[.word, .word]] := by
      have e : layoutAt (layoutF (maxDepth - 1)) (Ty.adt (N := N) (.builtin .range) [.scalar (.u .Usize)] []) =
        .ok (.adt false [[.word, .word]]) := rfl
      simp only [List.map_nil] at hl₂
      rw [e] at hl₂; injection hl₂ with hl₂; exact hl₂.symm
    subst hl₂'
    simp only [FunRef.sig, FunRef.def, Prim.def, MutIndex.prim, subst, substs, hsc, Ty.result.injEq] at hout'
    have hpT : (targs.getD 0 .unit).plain := plains_getD targs 0 hpt
    have hlα : layout st.resolve α = .ok (.tuple [.slice le₀, .back (.block le₀ nn)]) := by
      rw [layout_eq R C st hres, hout', hK]
      simp only [layoutAt, layoutsAt, Bind.bind, Except.bind, hle, hfit, Ty.beq_refl', Ty.beq_slice_self,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    refine ⟨as, _, _, _, vs, sk, _, _, rfl, has, hvs, hk, hpα, hlα, (fun h => by cases h), fun env => rfl,
      borrow_pack W₀ R C prog hctxb hA _ _ _
      ⟨by omega, hr₃, hrC₃⟩ hndc
      (fun x hx => ⟨(hrange₂ x hx).1, by rw [hn₃]; exact (hrange₂ x hx).2⟩)
      _ _ (fun env xr hxr fr s₁ hok hw => ?_)⟩
    obtain ⟨hsA, hpA, hrA, -⟩ := hA
    rw [hvals] at hpA hrA
    have hpa : pureE a' = true ∧ pureE s' = true ∧ pureE e' = true := by simpa using hpA
    have hys := hmodel env
    generalize hxe : xs' env = xe at hw hys
    cases xe with | cons x₁ xe =>
    cases xe with | cons x₂ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, hr₄, rfl⟩, hws⟩ : ∃ w₁ w₂,
        RepF (W₀.instW R C) fr s₁.mem (.block le₀ nn)
          (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))) x₁ w₁ ∧
        (∃ w₃ w₄, RepF (W₀.instW R C) fr s₁.mem (.adt false [[.word, .word]])
          (Ty.adt (.builtin .range) [.scalar (.u .Usize)] []) x₂ w₃ ∧ w₄ = [] ∧ w₂ = w₃ ++ w₄) ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw
    subst hr₄
    have hr₃' := (Rep_range_usize hplat (W₀.instW R C) s₁.mem x₂ w₃).mp hr₃.1
    subst hr₃'
    -- the model: the sub-slice and the backward function
    generalize hyv : h₁ ▸ (args.denote env).toHList = ys at hxr hys
    cases ys with | cons y₁ ys =>
    cases ys with | cons y₂ ys =>
    cases ys
    obtain ⟨hy₁, hys₂⟩ := heq_hcons (denote_subst _ targs cargs (Ty.array (.var 0) (.var 0))).symm rfl hys
    obtain ⟨hy₂, -⟩ := heq_hcons rfl rfl hys₂
    have hy₂' := eq_of_heq hy₂
    subst hy₂'
    have hheq := heq_array_index_range_mut (tyAt_denote _ targs 0) (CArg.getD_map_denote _ cargs 0) y₁ x₁ hy₁ y₂
    have hτα : α.denote (W₀.instW R C).env =
        (Ty.tuple [.slice (targs.getD 0 .unit), .arrow (.slice (targs.getD 0 .unit))
          (.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _))))]).denote (W₀.instW R C).env :=
      denote_eq_of_subst W₀ R C hout'
    have hbor := ofResult_heq hτα _ _ ((heq_eqRec_type h₂ _).trans hheq) xr hxr
    obtain ⟨hab, hb, hval1, hval2⟩ := array_index_range_mut_back x₁ y₂ _ hbor
    obtain ⟨off, rfl, hlen, htop, hsl⟩ := Rep_array_subslice (W₀.instW R C) s₁.mem le₀ nn (targs.getD 0 .unit)
      (cargs.getD 0 (.lit 0 (Nat.zero_le _))) x₁ (cast hτα xr).1 _ _ hab hb hval1 _ hr₁.1
    rw [hvals] at hws
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq] at hws
    obtain ⟨hwa, hws', hwe', -⟩ := hws
    obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog
      (fresh as.st [L.Expr.bin .add a' (.bin .mul s' (word le₀.size)), .bin .sub e' s', a', s', word 1].length).1
      [.bin .add a' (.bin .mul s' (word le₀.size)), .bin .sub e' s', a', s', word 1] hlenc hndc
      (by simp [pureE, pureE_word, hpa.1, hpa.2.1, hpa.2.2]) s₁ (fun loc hloc e he => by
        have h1 : ∀ e, readsIn ctx st.next as.st.next e → pval loc e = pval s₁.loc e := fun e he' =>
          pval_frame ctx st.next as.st.next s₁.loc loc
            (fun ls' hls' x hx => hloc x (fun hxl => by
              have := hctxb ls' hls' x hx; have := (hrange₂ x hxl).1; have := hsA.1; omega))
            (fun x _ hx2 => hloc x (fun hxl => by have := (hrange₂ x hxl).1; omega)) e he'
        have ha := h1 a' (hrA _ (by simp))
        have hs := h1 s' (hrA _ (by simp))
        have he' := h1 e' (hrA _ (by simp))
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · simp only [pval, ha, hs, pval_word]
        · simp only [pval, he', hs]
        · exact ha
        · exact hs
        · rfl)
    refine ⟨s₂, hrun₂, hm₂, hout₂, ?_, ?_⟩
    · intro h; cases h
    rw [hmap₂, hm₂]
    have hok₁ := hok
    have hbd : off + nn * le₀.size < 2 ^ 64 := Nat.lt_of_le_of_lt htop (Nat.lt_of_le_of_lt hok₁.1 hok₁.2)
    have hn64 : nn < 2 ^ 64 := by have h32 : UScalar.cMax .Usize = 4294967295 := (by decide); omega
    have hen : y₂.end.val ≤ nn := hlen ▸ hb
    have hsk : y₂.start.val * le₀.size ≤ nn * le₀.size := Nat.mul_le_mul_right _ (by omega)
    have e5 : [L.Expr.bin .add a' (.bin .mul s' (word le₀.size)), .bin .sub e' s', a', s', word 1].map (pval s₁.loc) =
        [UInt64.ofNat (off + y₂.start.val * le₀.size), UInt64.ofNat (y₂.end.val - y₂.start.val),
          UInt64.ofNat off, UInt64.ofNat y₂.start.val, boolWord true] := by
      simp only [List.map_cons, List.map_nil, pval, L.BinOp.eval, pval_word, hwa, hws', hwe',
        UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_sub hab]
      rfl
    rw [e5]
    -- the sub-slice and the backward function read what the array reads
    have hpC : (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))).plain := by
      simpa [Ty.plain, Ty.plainB] using hpT
    refine RepF.of_rep W₀ R C hres hlα hok ?_ fun _ a ha hf => (hr₁.2 hpC).2 a ha
      (fpW_to_subslice _ _ _ _ _ _ hab hen hn64 hbd _ _ a hf)
    refine (Rep_transport W₀ R C (α' := Ty.tuple [.slice (targs.getD 0 .unit), .arrow (.slice (targs.getD 0 .unit))
      (.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _))))]) hpα
      (by simp [Ty.plain, Ty.plainB, Tys.plainB] at hpT ⊢; exact hpT) hout' xr _
      (cast_heq hτα xr).symm s₁.mem _ _).mpr ?_
    refine Eq.mpr (Rep_tuple (W₀.instW R C) s₁.mem _ [.slice le₀, .back (.block le₀ nn)] _ _) ?_
    refine Eq.mpr (RepTuple_cons (W₀.instW R C) s₁.mem _ (.slice le₀) [.back (.block le₀ nn)] _ _ [] _) ?_
    refine ⟨_, [UInt64.ofNat off, UInt64.ofNat y₂.start.val, boolWord true], hsl, ?_, rfl⟩
    refine Eq.mpr (RepTuple_one (W₀.instW R C) s₁.mem _ _ _ _) ?_
    refine Eq.mpr (Rep_back (W₀.instW R C) s₁.mem _ _ _ _ _ _) ?_
    exact ⟨x₁, y₂.start.val, true, [UInt64.ofNat off], heq_of_eq hval2, Nat.le_trans hab hb, hr₁.1, rfl⟩
  case arraySlice =>
    split at h
    all_goals first | contradiction | (simp [throw, throwThe, MonadExceptOf.throw, Except.bind] at h; done) | skip
    rename_i a' _ hvals
    dsimp only at h
    generalize hmt : materialize as.st [a', word nn, a', word 0, word 0] = mt at h
    obtain ⟨sc, cl, st₃⟩ := mt
    simp only [Pure.pure, Except.pure] at h
    split at h
    · cases h
    rename_i vs hvs
    split at h
    · cases h
    rename_i r' hk
    obtain ⟨sk, st'', _⟩ := r'
    cases h
    rw [materialize_eq] at hmt
    simp only [Prod.mk.injEq] at hmt
    obtain ⟨rfl, rfl, rfl⟩ := hmt
    have hfc := fresh_spec as.st [a', word nn, a', word 0, word 0].length
    obtain ⟨hndc, hlenc, hrange₂, hn₃, hr₃, hrC₃⟩ := hfc
    -- the layouts
    obtain ⟨⟨le₀, hle₀, rfl⟩, hn', hK'⟩ := primArgs_ok as.st R C (hA.1.res hres) (hA.1.resC hresC) targs cargs ke nn hkn
    have hK : substCArg C (cargs.getD 0 (.lit 0 (Nat.zero_le _))) = .lit nn hn' := by
      rw [← hK']; cases cargs <;> rfl
    have hT : subst R C (targs.getD 0 .unit) = (substs R C targs).getD 0 .unit := (getD_substs R C targs 0).symm
    have hle : layoutAt (layoutF (maxDepth - 1)) (subst R C (targs.getD 0 .unit)) = .ok le₀ := by rw [hT]; exact hle₀
    have hsc : ∀ (cs : List CArg) (i : Nat), substCArg cs (.var i) = cs.getD i (.lit 0 (Nat.zero_le _)) :=
      fun _ _ => rfl
    simp only [FunRef.sig, FunRef.def, Prim.def, MutIndex.prim, substs, subst, hsc] at hls₀'
    obtain ⟨l₁, ls₁, rfl, hl₁, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀'
    obtain rfl := layoutsAt_nil _ _ hls₁
    rw [hK] at hl₁
    obtain ⟨_, _, le, hlit, hle', hfit, rfl⟩ := layoutAt_array _ _ _ _ hl₁
    cases hlit
    rw [hle] at hle'
    have hlele : le₀ = le := by injection hle'
    subst hlele
    simp only [FunRef.sig, FunRef.def, Prim.def, MutIndex.prim, subst, substs, hsc, Ty.result.injEq] at hout'
    have hpT : (targs.getD 0 .unit).plain := plains_getD targs 0 hpt
    have hlα : layout st.resolve α = .ok (.tuple [.slice le₀, .back (.block le₀ nn)]) := by
      rw [layout_eq R C st hres, hout', hK]
      simp only [layoutAt, layoutsAt, Bind.bind, Except.bind, hle, hfit, Ty.beq_refl', Ty.beq_slice_self,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    refine ⟨as, _, _, _, vs, sk, _, _, rfl, has, hvs, hk, hpα, hlα, (fun h => by cases h), fun env => rfl,
      borrow_pack W₀ R C prog hctxb hA _ _ _
      ⟨by omega, hr₃, hrC₃⟩ hndc
      (fun x hx => ⟨(hrange₂ x hx).1, by rw [hn₃]; exact (hrange₂ x hx).2⟩)
      _ _ (fun env xr hxr fr s₁ hok hw => ?_)⟩
    obtain ⟨hsA, hpA, hrA, -⟩ := hA
    rw [hvals] at hpA hrA
    have hpa : pureE a' = true := by simpa using hpA
    have hys := hmodel env
    generalize hxe : xs' env = xe at hw hys
    cases xe with | cons x₁ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, hr₂, hws⟩ : ∃ w₁ w₂,
        RepF (W₀.instW R C) fr s₁.mem (.block le₀ nn)
          (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))) x₁ w₁ ∧ w₂ = [] ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw
    subst hr₂
    obtain ⟨off, hw₁, hsl⟩ := Rep_to_slice (W₀.instW R C) s₁.mem le₀ nn (targs.getD 0 .unit)
      (cargs.getD 0 (.lit 0 (Nat.zero_le _))) x₁ w₁ hr₁.1
    subst hw₁
    rw [hvals] at hws
    simp only [List.map_cons, List.map_nil, List.append_nil, List.cons.injEq, and_true] at hws
    -- the model: the slice and the backward function
    generalize hyv : h₁ ▸ (args.denote env).toHList = ys at hxr hys
    cases ys with | cons y₁ ys =>
    cases ys
    obtain ⟨hy₁, -⟩ := heq_hcons (denote_subst _ targs cargs (Ty.array (.var 0) (.var 0))).symm rfl hys
    have hτα : α.denote (W₀.instW R C).env =
        (Ty.tuple [.slice (targs.getD 0 .unit), .arrow (.slice (targs.getD 0 .unit))
          (.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _))))]).denote (W₀.instW R C).env :=
      denote_eq_of_subst W₀ R C hout'
    have hbor := ofResult_heq hτα _ _ ((heq_eqRec_type h₂ _).trans
      (heq_to_slice_mut (tyAt_denote _ targs 0) (CArg.getD_map_denote _ cargs 0) y₁ x₁ hy₁)) xr hxr
    rw [Result.ok.injEq] at hbor
    obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog (fresh as.st [a', word nn, a', word 0, word 0].length).1
      [a', word nn, a', word 0, word 0] hlenc hndc (by simp [pureE_word, hpa]) s₁ (fun loc hloc e he => by
        have h1 : ∀ e, readsIn ctx st.next as.st.next e → pval loc e = pval s₁.loc e := fun e he' =>
          pval_frame ctx st.next as.st.next s₁.loc loc
            (fun ls' hls' x hx => hloc x (fun hxl => by
              have := hctxb ls' hls' x hx; have := (hrange₂ x hxl).1; have := hsA.1; omega))
            (fun x _ hx2 => hloc x (fun hxl => by have := (hrange₂ x hxl).1; omega)) e he'
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact h1 _ (hrA _ (by simp))
        · rfl
        · exact h1 _ (hrA _ (by simp))
        · rfl
        · rfl)
    refine ⟨s₂, hrun₂, hm₂, hout₂, ?_, ?_⟩
    · intro h; cases h
    rw [hmap₂, hm₂]
    simp only [List.map_cons, List.map_nil, pval_word, hws]
    -- the slice and the backward function read what the array reads
    have hpC : (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))).plain := by
      simpa [Ty.plain, Ty.plainB] using hpT
    refine RepF.of_rep W₀ R C hres hlα hok ?_ fun _ a ha hf => (hr₁.2 hpC).2 a ha (fpW_to_slice _ _ _ _ _ hf)
    refine (Rep_transport W₀ R C (α' := Ty.tuple [.slice (targs.getD 0 .unit), .arrow (.slice (targs.getD 0 .unit))
      (.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _))))]) hpα
      (by simp [Ty.plain, Ty.plainB, Tys.plainB] at hpT ⊢; exact hpT) hout' xr _
      ((cast_heq hτα xr).symm.trans (heq_of_eq hbor.symm)) s₁.mem _ _).mpr ?_
    refine Eq.mpr (Rep_tuple (W₀.instW R C) s₁.mem _ [.slice le₀, .back (.block le₀ nn)] _ _) ?_
    refine Eq.mpr (RepTuple_cons (W₀.instW R C) s₁.mem _ (.slice le₀) [.back (.block le₀ nn)] _ _ [] _) ?_
    refine ⟨_, [UInt64.ofNat off, UInt64.ofNat 0, UInt64.ofNat 0], hsl, ?_, rfl⟩
    refine Eq.mpr (RepTuple_one (W₀.instW R C) s₁.mem _ _ _ _) ?_
    refine Eq.mpr (Rep_back (W₀.instW R C) s₁.mem _ _ _ _ _ _) ?_
    exact ⟨x₁, 0, false, [UInt64.ofNat off], HEq.rfl, Nat.zero_le _, hr₁.1, rfl⟩

end

end Aeneas.Deep.CompileLCorrect

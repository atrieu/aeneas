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
(`DivOK`); the allocation routine is in the program (`AllocOK`). -/

namespace Aeneas.Deep.CompileLCorrect

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.CompileL
open CPrint (ctorName funName)

section
variable {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G]
  [DecidableEq N]

variable (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) (prog : L.Prog)

variable (hW : W₀.mono) (hal : AllocOK prog)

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
    (h : Ty.denote (Ty.argEnv σ targs cargs) (GlobalNames.ty (N := N) g) = Ty.denote σ (.result τ)) :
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
remainder of the words -/
def DivOK : Prop :=
  (∀ (a b : L.Word) (mem : L.Mem), b ≠ 0 → ∃ n, L.run prog n "__udiv64" [a, b] mem = .ok ([a / b], mem)) ∧
  (∀ (a b : L.Word) (mem : L.Mem), b ≠ 0 → ∃ n, L.run prog n "__urem64" [a, b] mem = .ok ([a % b], mem))

mutual
  /-- The callees of the calls and the globals of a statement are correct -/
  def _root_.Aeneas.Deep.IR.Stmt.callees {Γ : List (Ty N)} {τ : Ty N} :
      Stmt N F G (W₀.instW R C).env Γ τ → Prop
    | .pure e | .ret e => e.callees W₀ R C prog
    | .fail _ _ => True
    | .borrow _ _ _ _ _ _ args _ k => args.callees W₀ R C prog ∧ k.callees
    | .letVal e _ k => e.callees W₀ R C prog ∧ k.callees
    | .letStmt s _ k | .bindStmt s _ k => s.callees ∧ k.callees
    | .call (.crate fn) targs cargs inputs τ h₁ h₂ args =>
      CalleeOKR W₀ R C prog (instName R C (ctorName fn) targs cargs)
        (callImplR (.crate fn) targs cargs inputs τ h₁ h₂) ∧ args.callees W₀ R C prog
    | .call (.prim _) _ _ _ _ _ _ args => args.callees W₀ R C prog
    | .global g targs cargs τ h =>
      CalleeOKR W₀ R C prog (instName R C (ctorName g) targs cargs)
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
/-! ## The contexts of the bound variables -/

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem CtxRel_cons {W : WEnv N} {resolve : Ty N → Ty N} {ctx : Ctx} {Γ : List (Ty N)} {τ : Ty N}
    {env : Env N W.env Γ} {s : L.St} (ls : List Nat) (x : τ.denote W.env)
    (hx : ∀ l, layout resolve τ = .ok l → Rep W s.mem l τ x (ls.map s.loc)) (h : CtxRel W resolve ctx env s) :
    CtxRel W resolve (ls :: ctx) (x ::ₑ env) s := by
  refine ⟨h.1, fun τ' v l hl => ?_⟩
  cases v with
  | zero => exact ⟨ls, rfl, hx l hl⟩
  | succ v => exact h.2 τ' v l hl

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem CtxRel_cons_inv {W : WEnv N} {resolve : Ty N → Ty N} {ctx : Ctx} {Γ : List (Ty N)} {τ : Ty N}
    {env : Env N W.env Γ} {s : L.St} {ls : List Nat} {x : τ.denote W.env}
    (h : CtxRel W resolve (ls :: ctx) (x ::ₑ env) s) :
    (∀ l, layout resolve τ = .ok l → Rep W s.mem l τ x (ls.map s.loc)) ∧ CtxRel W resolve ctx env s := by
  refine ⟨fun l hl => ?_, h.1, fun τ' v l hl => ?_⟩
  · obtain ⟨ls', hls', hw⟩ := h.2 _ .zero l hl
    simp only [Var.toNat, List.getElem?_cons_zero, Option.some.injEq] at hls'
    subst hls'; exact hw
  · obtain ⟨ls', hls', hw⟩ := h.2 _ (.succ v) l hl
    exact ⟨ls', by simpa [Var.toNat] using hls', hw⟩

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem CtxRel_nil {W : WEnv N} {resolve : Ty N → Ty N} {s : L.St} (hok : ArenaOK s.mem) :
    CtxRel W resolve [] (.nil : Env N W.env []) s := ⟨hok, fun _ v => nomatch v⟩

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem CtxRel_append {W : WEnv N} {resolve : Ty N → Ty N} {s : L.St} :
    ∀ {Δ₁ Δ₂ : List (Ty N)} (vs₁ vs₂ : Ctx) (env₁ : Env N W.env Δ₁) (env₂ : Env N W.env Δ₂),
      vs₁.length = Δ₁.length → CtxRel W resolve vs₁ env₁ s → CtxRel W resolve vs₂ env₂ s →
      CtxRel W resolve (vs₁ ++ vs₂) (env₁.append env₂) s
  | _, _, [], vs₂, .nil, env₂, _, _, h₂ => h₂
  | _, _, _ :: _, _, .nil, _, h, _, _ => by simp at h
  | _, _, [], _, .cons _ _, _, h, _, _ => by simp at h
  | _, _, ls :: vs₁, vs₂, .cons x env₁, env₂, hlen, h₁, h₂ => by
    obtain ⟨hx, h₁'⟩ := CtxRel_cons_inv h₁
    simp only [List.cons_append, Env.append]
    exact CtxRel_cons ls x hx (CtxRel_append vs₁ vs₂ env₁ env₂ (by simpa using hlen) h₁' h₂)

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The context relation, with the memory extended and the locals of the context unchanged -/
theorem CtxRel_ext {W : WEnv N} (hW : W.mono) {resolve : Ty N → Ty N} {ctx : Ctx} {Γ : List (Ty N)}
    {env : Env N W.env Γ} {s s' : L.St} (h : CtxRel W resolve ctx env s) (hm : MemExt s.mem s'.mem)
    (hfr : ∀ ls ∈ ctx, ∀ x ∈ ls, s'.loc x = s.loc x) : CtxRel W resolve ctx env s' := by
  refine ⟨hm.ok, fun τ v l hl => ?_⟩
  obtain ⟨ls, hls, hw⟩ := h.2 τ v l hl
  refine ⟨ls, hls, ?_⟩
  rw [List.map_congr_left (fun x hx => hfr ls (List.mem_of_getElem? hls) x hx)]
  exact Rep_mono hW hm hw

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem CtxRel_resolve {W : WEnv N} {resolve resolve' : Ty N → Ty N} (h : resolve' = resolve) {ctx : Ctx}
    {Γ : List (Ty N)} {env : Env N W.env Γ} {s : L.St} (hc : CtxRel W resolve ctx env s) :
    CtxRel W resolve' ctx env s := h ▸ hc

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
plain type) hold the words of the variables -/
theorem bindPat_ctx {st : St N} (hres : st.resolve = subst R C) :
    (∀ {α : Ty N} {Δ : List (Ty N)} (p : Pat N α Δ), ∀ (ls : List Nat) (vs : List (List Nat)), bindPat st.resolve p ls = .ok vs → α.plain → ∀ (l : Layout),
        layout st.resolve α = .ok l → ∀ (x : α.denote (W₀.instW R C).env) (s : L.St), ArenaOK s.mem →
        Rep (W₀.instW R C) s.mem l α x (ls.map s.loc) → CtxRel (W₀.instW R C) st.resolve vs (p.bindEnv x) s) ∧
    (∀ {tys Δ : List (Ty N)} (ps : Pats N tys Δ), ∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve tys ps ls = .ok vs →
        Tys.plainB tys = true → ∀ (ls' : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls' →
        ∀ (x : Tys.denoteTuple (W₀.instW R C).env tys) (s : L.St), ArenaOK s.mem →
        RepTuple (W₀.instW R C) s.mem ls' tys x (ls.map s.loc) → CtxRel (W₀.instW R C) st.resolve vs (ps.bindEnv x) s) := by
  have hvar : ∀ {τ : Ty N} (ls : List Nat) (vs : List (List Nat)),
      bindPat st.resolve (Pat.var (τ := τ)) ls = .ok vs → τ.plain → ∀ (l : Layout), layout st.resolve τ = .ok l →
      ∀ (x : τ.denote (W₀.instW R C).env) (s : L.St), ArenaOK s.mem →
      Rep (W₀.instW R C) s.mem l τ x (ls.map s.loc) →
      CtxRel (W₀.instW R C) st.resolve vs (Pat.var.bindEnv x) s := by
    intro τ ls vs h _ l hl x s hok hw
    simp only [bindPat, Pure.pure, Except.pure] at h
    cases h
    exact CtxRel_cons ls x (fun l' hl' => by rw [hl] at hl'; cases hl'; exact hw) (CtxRel_nil hok)
  have hignore : ∀ {τ : Ty N} (ls : List Nat) (vs : List (List Nat)),
      bindPat st.resolve (Pat.ignore (τ := τ)) ls = .ok vs → τ.plain → ∀ (l : Layout), layout st.resolve τ = .ok l →
      ∀ (x : τ.denote (W₀.instW R C).env) (s : L.St), ArenaOK s.mem →
      Rep (W₀.instW R C) s.mem l τ x (ls.map s.loc) →
      CtxRel (W₀.instW R C) st.resolve vs (Pat.ignore.bindEnv x) s := by
    intro τ ls vs h _ l hl x s hok hw
    simp only [bindPat, Pure.pure, Except.pure] at h
    cases h
    exact CtxRel_nil hok
  have htuple : ∀ {tys Δ : List (Ty N)} (ps : Pats N tys Δ), (∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve tys ps ls = .ok vs →
        Tys.plainB tys = true → ∀ (ls' : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls' →
        ∀ (x : Tys.denoteTuple (W₀.instW R C).env tys) (s : L.St), ArenaOK s.mem →
        RepTuple (W₀.instW R C) s.mem ls' tys x (ls.map s.loc) → CtxRel (W₀.instW R C) st.resolve vs (ps.bindEnv x) s) →
      ∀ (ls : List Nat) (vs : List (List Nat)), bindPat st.resolve (Pat.tuple ps) ls = .ok vs →
      (Ty.tuple tys).plain → ∀ (l : Layout), layout st.resolve (.tuple tys) = .ok l →
      ∀ (x : (Ty.tuple tys).denote (W₀.instW R C).env) (s : L.St), ArenaOK s.mem →
      Rep (W₀.instW R C) s.mem l _ x (ls.map s.loc) →
      CtxRel (W₀.instW R C) st.resolve vs ((Pat.tuple ps).bindEnv x) s := by
    intro tys Δ ps ih ls vs h hpl l hl x s hok hw
    rw [layout_eq R C st hres] at hl
    simp only [subst] at hl
    obtain ⟨ls', rfl, hls'⟩ := layoutAt_tuple _ _ _ hl
    simp only [bindPat] at h
    rw [Rep_tuple] at hw
    exact ih ls vs h (plain_tuple tys hpl) ls' hls' x s hok hw
  have hnil : ∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve [] Pats.nil ls = .ok vs →
      Tys.plainB ([] : List (Ty N)) = true → ∀ (ls' : List Layout),
      layoutsAt (layoutF (maxDepth - 1)) (substs R C []) = .ok ls' →
      ∀ (x : Tys.denoteTuple (W₀.instW R C).env []) (s : L.St), ArenaOK s.mem →
      RepTuple (W₀.instW R C) s.mem ls' [] x (ls.map s.loc) →
      CtxRel (W₀.instW R C) st.resolve vs (Pats.nil.bindEnv x) s := by
    intro ls vs h _ ls' _ x s hok _
    simp only [bindPats, Pure.pure, Except.pure] at h
    cases h
    exact CtxRel_nil hok
  have hcons : ∀ {τ : Ty N} {tys Δ₁ Δ₂ : List (Ty N)} (p : Pat N τ Δ₁) (ps : Pats N tys Δ₂),
      (∀ (ls : List Nat) (vs : List (List Nat)), bindPat st.resolve p ls = .ok vs → τ.plain → ∀ (l : Layout),
        layout st.resolve τ = .ok l → ∀ (x : τ.denote (W₀.instW R C).env) (s : L.St), ArenaOK s.mem →
        Rep (W₀.instW R C) s.mem l τ x (ls.map s.loc) → CtxRel (W₀.instW R C) st.resolve vs (p.bindEnv x) s) →
      (∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve tys ps ls = .ok vs →
        Tys.plainB tys = true → ∀ (ls' : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls' →
        ∀ (x : Tys.denoteTuple (W₀.instW R C).env tys) (s : L.St), ArenaOK s.mem →
        RepTuple (W₀.instW R C) s.mem ls' tys x (ls.map s.loc) → CtxRel (W₀.instW R C) st.resolve vs (ps.bindEnv x) s) →
      ∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve (τ :: tys) (Pats.cons p ps) ls = .ok vs →
      Tys.plainB (τ :: tys) = true → ∀ (ls' : List Layout),
      layoutsAt (layoutF (maxDepth - 1)) (substs R C (τ :: tys)) = .ok ls' →
      ∀ (x : Tys.denoteTuple (W₀.instW R C).env (τ :: tys)) (s : L.St), ArenaOK s.mem →
      RepTuple (W₀.instW R C) s.mem ls' (τ :: tys) x (ls.map s.loc) →
      CtxRel (W₀.instW R C) st.resolve vs ((Pats.cons p ps).bindEnv x) s := by
    intro τ tys Δ₁ Δ₂ p ps ihp ihps ls vs h hpl ls' hls' x s hok hw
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
              refine CtxRel_append _ _ _ _ hla ?_ ?_
              · refine ihp _ _ ha hpτ l hl' x s hok ?_
                rw [List.map_take, List.take_of_length_le (by rw [hlen])]; exact hw
              · refine hnil _ _ hb rfl [] rfl () s hok ?_
                rw [RepTuple_nil, List.map_drop, List.drop_of_length_le (by rw [hlen])]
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
              refine CtxRel_append _ _ _ _ hla ?_ ?_
              · exact ihp _ _ ha hpτ l hl' x.1 s hok (hwl ▸ hw₁)
              · exact ihps _ _ hb hpts (l'' :: ls''') hls'' x.2 s hok (hwr ▸ hw₂)
  refine ⟨fun {α Δ} p => ?_, fun {tys Δ} ps => ?_⟩
  · exact @Pat.rec N (fun α Δ p => ∀ (ls : List Nat) (vs : List (List Nat)), bindPat st.resolve p ls = .ok vs → α.plain → ∀ (l : Layout),
        layout st.resolve α = .ok l → ∀ (x : α.denote (W₀.instW R C).env) (s : L.St), ArenaOK s.mem →
        Rep (W₀.instW R C) s.mem l α x (ls.map s.loc) → CtxRel (W₀.instW R C) st.resolve vs (p.bindEnv x) s) (fun tys Δ ps => ∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve tys ps ls = .ok vs →
        Tys.plainB tys = true → ∀ (ls' : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls' →
        ∀ (x : Tys.denoteTuple (W₀.instW R C).env tys) (s : L.St), ArenaOK s.mem →
        RepTuple (W₀.instW R C) s.mem ls' tys x (ls.map s.loc) → CtxRel (W₀.instW R C) st.resolve vs (ps.bindEnv x) s)
      (fun {τ} => hvar) (fun {τ} => hignore) (fun ps ih => htuple ps ih) hnil
      (fun p ps ihp ihps => hcons p ps ihp ihps) α Δ p
  · exact @Pats.rec N (fun α Δ p => ∀ (ls : List Nat) (vs : List (List Nat)), bindPat st.resolve p ls = .ok vs → α.plain → ∀ (l : Layout),
        layout st.resolve α = .ok l → ∀ (x : α.denote (W₀.instW R C).env) (s : L.St), ArenaOK s.mem →
        Rep (W₀.instW R C) s.mem l α x (ls.map s.loc) → CtxRel (W₀.instW R C) st.resolve vs (p.bindEnv x) s) (fun tys Δ ps => ∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve tys ps ls = .ok vs →
        Tys.plainB tys = true → ∀ (ls' : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls' →
        ∀ (x : Tys.denoteTuple (W₀.instW R C).env tys) (s : L.St), ArenaOK s.mem →
        RepTuple (W₀.instW R C) s.mem ls' tys x (ls.map s.loc) → CtxRel (W₀.instW R C) st.resolve vs (ps.bindEnv x) s)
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

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem materialize_eq (st : St N) (v : List L.Expr) :
    materialize st v = (sets (fresh st v.length).1 v, (fresh st v.length).1, (fresh st v.length).2) := rfl


/-! ## The result of compiling a statement -/

/-- What the compilation of a statement establishes: the state grew, and, for every
environment on which the unchecked semantics returns a value, an arena bound `Nb` such that
from any state related to the environment with `Nb` free words, the statements run to the
destination with words representing the value -/
def StmtRes {Γ : List (Ty N)} {τ : Ty N} (st : St N) (ctx : Ctx) (d : Dest) (ss : List L.Stmt) (st' : St N)
    (l : Layout) (val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)) : Prop :=
  StOK st st' ∧ ∀ (env : Env N (W₀.instW R C).env Γ) (v : τ.value.denote (W₀.instW R C).env), val env = some v →
    ∃ Nb, ∀ (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx env s₀ → Nb ≤ free s₀.mem →
      DestRes prog st d ss s₀ Nb (fun m ws => Rep (W₀.instW R C) m l τ.value v ws)

/-- Statements computing values into pure expressions, then `yield` -/
theorem StmtRes.ofRun {Γ : List (Ty N)} {τ : Ty N} {st st' : St N} {ctx : Ctx} {d : Dest} {l : Layout}
    (hd : DestOK ctx st l d) (ss : List L.Stmt) (vals : List L.Expr) (hst : StOK st st')
    (hp : vals.all pureE = true) (hr : ∀ e ∈ vals, readsIn ctx st.next st'.next e)
    {val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)}
    (hlen : ∀ ls, d = .locals ls → ∀ m x ws, Rep (W₀.instW R C) m l τ.value x ws → ws.length = l.size)
    (hrun : ∀ (env : Env N (W₀.instW R C).env Γ) v, val env = some v → ∃ Nb, ∀ (s₀ : L.St),
      CtxRel (W₀.instW R C) st.resolve ctx env s₀ → Nb ≤ free s₀.mem →
      ∃ s₁, RunsTo prog ss s₀ .normal s₁ ∧ Frame st.next Nb s₀ s₁ ∧
        Rep (W₀.instW R C) s₁.mem l τ.value v (vals.map (pval s₁.loc))) :
    StmtRes W₀ R C prog st ctx d (ss ++ yield d vals) st' l val := by
  refine ⟨hst, fun env v hv => ?_⟩
  obtain ⟨Nb, hrun⟩ := hrun env v hv
  refine ⟨Nb, fun s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr, hw⟩ := hrun s₀ hc hfree
  have := DestResW.after prog hrun₁ hfr (yield_ok prog hd vals _ hp hr
    (fun ls hls => by rw [← List.length_map (f := pval s₁.loc)]; exact hlen ls hls _ _ _ hw) s₁ hfr.1.ok
    (fun m ws => Rep (W₀.instW R C) m l τ.value v ws) hw)
  rw [Nat.add_zero] at this
  exact this

/-- The value of an expression, to the destination -/
theorem StmtRes.ofExpr {Γ : List (Ty N)} {τ : Ty N} {st : St N} {ctx : Ctx} {d : Dest} {l : Layout}
    (hd : DestOK ctx st l d) {v : Val N} {P : WRel W₀ R C Γ} (hv : ExprRes W₀ R C prog st ctx v P)
    {val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)}
    (hval : ∀ env x m ws, val env = some x → P env m ws → Rep (W₀.instW R C) m l τ.value x ws)
    (hlen : ∀ ls, d = .locals ls → ∀ m x ws, Rep (W₀.instW R C) m l τ.value x ws → ws.length = l.size) :
    StmtRes W₀ R C prog st ctx d (v.stmts ++ yield d v.vals) v.st l val := by
  obtain ⟨hs, hp, hr, hrun⟩ := hv
  refine StmtRes.ofRun W₀ R C prog hd v.stmts v.vals hs hp hr hlen (fun env x hx => ?_)
  obtain ⟨Nb, hrun⟩ := hrun env
  refine ⟨Nb, fun s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr, hw⟩ := hrun s₀ hc hfree
  exact ⟨s₁, hrun₁, hfr, hval env x _ _ hx hw⟩

/-- A fallible call: the arguments, then the callee (by its specification, on the runs
of the model which return) stores its results in the fresh locals -/
theorem ExprRes.callR {Γ inputs : List (Ty N)} {output : Ty N} {st : St N} {ctx : Ctx}
    {as : Val N} {ls₀ : List Layout} {args : Env N (W₀.instW R C).env Γ → Env N (W₀.instW R C).env inputs}
    (hA : ExprRes W₀ R C prog st ctx as (RelEnv W₀ R C ls₀ inputs args))
    (name : String) (impl : Env N (W₀.instW R C).env inputs → Result (output.denote (W₀.instW R C).env))
    (l : Layout) (hlenR : ∀ m x ws, Rep (W₀.instW R C) m l output x ws → ws.length = l.size)
    (hrun : ∀ xs v, Option.ofResult (impl xs) = some v → ∃ Nb, ∀ (mem : L.Mem) (ws : List L.Word),
      ArenaOK mem → RepEnv (W₀.instW R C) mem ls₀ inputs xs ws → Nb ≤ free mem →
      ∃ n mem' ws', L.run prog n name ws mem = .ok (ws', mem') ∧ MemExt mem mem' ∧ top mem' ≤ top mem + Nb ∧
        Rep (W₀.instW R C) mem' l output v ws')
    {st₁ st₂ : St N} (hst₁ : StOK as.st st₁) (hn₁ : st₁.next = as.st.next) {ls : List Nat}
    (hf : fresh st₁ l.size = (ls, st₂)) :
    StOK st st₂ ∧ (∀ e ∈ vars ls, readsIn ctx st.next st₂.next e) ∧
    ∀ (env : Env N (W₀.instW R C).env Γ) v, Option.ofResult (impl (args env)) = some v → ∃ Nb, ∀ (s₀ : L.St),
      CtxRel (W₀.instW R C) st.resolve ctx env s₀ → Nb ≤ free s₀.mem →
      ∃ s₁, RunsTo prog (as.stmts ++ [.call ls name as.vals]) s₀ .normal s₁ ∧ Frame st.next Nb s₀ s₁ ∧
        Rep (W₀.instW R C) s₁.mem l output v ((vars ls).map (pval s₁.loc)) := by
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
    refine ⟨NA + NF, fun s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA s₀ hc (by omega)
    have hfree₁ := hfr₁.free_le
    obtain ⟨n, mem', ws', hn, hext, htop, hrep⟩ := hrunF s₁.mem _ hfr₁.1.ok hw₁ (by omega)
    have hinv := invoke_of_run prog n name _ s₁ _ _ hn
    have hexec := exec_call prog n ls name as.vals hpA s₁ _ _ hinv
    have hlen' : ws'.length = ls.length := by rw [hlsl]; exact hlenR _ _ _ hrep
    obtain ⟨hm, hout, hmap⟩ := setLocs_spec ls _ { mem := mem', loc := s₁.loc } hnd hlen'
    refine ⟨_, RunsTo.append hrun₁ (RunsTo.cons ⟨n + 1, hexec⟩ (RunsTo.nil _ _)), ?_, ?_⟩
    · refine Frame.trans hfr₁ ⟨?_, ?_, fun x hx => ?_⟩ (Nat.le_refl _)
      · rw [hm]; exact hext
      · rw [hm]; exact htop
      · exact hout x (fun hxl => by have := (hrange x hxl).1; have := hsA.1; omega)
    · rw [vars_map_pval, hmap, hm]; exact hrep

/-! ## The theorem -/

variable (hplat : System.Platform.numBits = 64)

/-- The statement of the statement theorem, for the statements of size at most `n` (the
type of a statement whose value goes to locals is plain: its words have the size of its
layout) -/
def StmtP (n : Nat) : Prop :=
  ∀ (st : St N), st.resolve = subst R C → st.resolveC = substCArg C → ∀ (ctx : Ctx), CtxBelow ctx st.next →
    ∀ (d : Dest) (l : Layout), DestOK ctx st l d →
    ∀ {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G (W₀.instW R C).env Γ τ), sizeOf s ≤ n →
    (∀ ls, d = .locals ls → τ.value.plain) →
    s.std → s.callees W₀ R C prog → ∀ (ss : List L.Stmt) (st' : St N), stmt st ctx d s = .ok (ss, st') →
    layout st.resolve τ.value = .ok l → StmtRes W₀ R C prog st ctx d ss st' l s.execU

/-- The branches of a `switch` from variant `i` on, on the locals `ls` of the scrutinee:
when the tag is that of the `k`-th branch and its field locals hold the fields, the
compiled dispatch runs as the branch -/
def BranchesP (n : Nat) : Prop :=
  ∀ (st : St N), st.resolve = subst R C → st.resolveC = substCArg C → ∀ (ctx : Ctx), CtxBelow ctx st.next →
    ∀ (d : Dest) (l : Layout) (ls : List Nat), DestOK (ls :: ctx) st l d → (∀ x ∈ ls, x < st.next) →
    ∀ {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N} (brs : SBranches N F G (W₀.instW R C).env Γ shape τ),
    sizeOf brs ≤ n → (∀ ls₀, d = .locals ls₀ → τ.value.plain) → brs.std → brs.callees W₀ R C prog →
    ∀ (tagged : Bool) (vs : List (List Layout)) (i : Nat), i + shape.length < 2 ^ 64 →
    (tagged = false → i + shape.length ≤ 1) → ∀ (ss : List L.Stmt) (st' : St N),
    branches st ctx d tagged vs ls i brs = .ok (ss, st') → layout st.resolve τ.value = .ok l →
    StOK st st' ∧ ∀ (k : Nat) (hk : k < shape.length)
      (xs₀ : HList (Tys.denote (W₀.instW R C).env (shape.getD k []))) (env : Env N (W₀.instW R C).env Γ)
      (v : τ.value.denote (W₀.instW R C).env),
      Fn.apply (Alts.getV (W₀.instW R C).env shape k hk (brs.execU env)) xs₀ = some v → ∃ Nb, ∀ (s₀ : L.St),
      CtxRel (W₀.instW R C) st.resolve ctx env s₀ → Nb ≤ free s₀.mem →
      (tagged = true → s₀.loc ls.head! = UInt64.ofNat (i + k)) →
      (variantOffset tagged vs (i + k)).2.length = (shape.getD k []).length →
      CtxRel (W₀.instW R C) st.resolve
        (fieldLocals ls (variantOffset tagged vs (i + k)).1 (variantOffset tagged vs (i + k)).2)
        (Env.ofHList (shape.getD k []) xs₀) s₀ →
      DestRes prog st d ss s₀ Nb (fun m ws => Rep (W₀.instW R C) m l τ.value v ws)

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

omit [Repr F] [Repr G] in
include hW in
/-- The compiled loop: by the partial correctness of the unchecked loop, from a state whose
loop locals hold the words of the state of the loop; the arena bound is the sum of the
bounds of the iterations -/
theorem loop_run {Γ : List (Ty N)} {α β : Ty N} {Δ : List (Ty N)} {st st₁ st₂ st₃ : St N} {ctx : Ctx}
    (hres : st.resolve = subst R C) (hctxb : CtxBelow ctx st.next) {d : Dest} {lb : Layout}
    (hd : DestOK ctx st lb d) (hdp : ∀ ls, d = .locals ls → β.plain) (p : Pat N α Δ)
    (body : Stmt N F G (W₀.instW R C).env (Δ ++ Γ) (.result (.controlFlow α β)))
    {la : Layout} (hla : layout st.resolve α = .ok la) (hlb : layout st.resolve β = .ok lb) (hpα : α.plain)
    {stl : List Nat} (hstl : stl.Nodup)
    (hstlr : ∀ x ∈ stl, st.next ≤ x ∧ x < st₁.next) (hst₁ : StOK st st₁)
    {vs : List (List Nat)} (hvs : bindPat st₁.resolve p stl = .ok vs)
    {cf : List Nat} (hf : fresh st₁ (1 + la.size + lb.size) = (cf, st₂))
    {sb : List L.Stmt} (hB : StmtRes W₀ R C prog st₂ (vs ++ ctx) (.locals cf) sb st₃ (.cf la lb) body.execU)
    (env : Env N (W₀.instW R C).env Γ) :
    ∀ (x : α.denote (W₀.instW R C).env) (r : β.denote (W₀.instW R C).env),
      loopU (fun x => body.execU ((p.bindEnv x).append env)) x = some r →
      ∃ Nb, ∀ (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx env s₀ → Nb ≤ free s₀.mem →
      Rep (W₀.instW R C) s₀.mem la α x (stl.map s₀.loc) →
      DestRes prog st d [.while (.cmp .eq (word 0) (word 0))
        (seqOf (sb ++ [.ite (.cmp .eq (.var cf.head!) (word 0)) (seqOf (sets stl (vars ((cf.drop 1).take la.size))))
          (seqOf (yield d (vars (cf.drop (1 + la.size))) ++ [.brk]))]))] s₀ Nb
        (fun m ws => Rep (W₀.instW R C) m lb β r ws) := by
  have hf' := fresh_spec st₁ (1 + la.size + lb.size)
  rw [hf] at hf'; simp only at hf'
  obtain ⟨hnd, hcfl, hcfr, hn₂, hr₂, hrC₂⟩ := hf'
  have hst₂ : StOK st₁ st₂ := ⟨by omega, hr₂, hrC₂⟩
  have hst₂' := hst₁.trans hst₂
  obtain ⟨c₀, cf', rfl⟩ : ∃ c₀ cf', cf = c₀ :: cf' := by
    cases cf with
    | nil => simp at hcfl
    | cons c₀ cf' => exact ⟨c₀, cf', rfl⟩
  simp only [List.length_cons] at hcfl
  have hc₀ : c₀ ∈ c₀ :: cf' := List.mem_cons_self
  have hvsl := (bindPat_length st₁.resolve).1 p stl vs hvs
  intro x r hloop
  refine IR.loopU.partial_correctness _ (fun x r => ∃ Nb, ∀ (s₀ : L.St),
    CtxRel (W₀.instW R C) st.resolve ctx env s₀ → Nb ≤ free s₀.mem →
    Rep (W₀.instW R C) s₀.mem la α x (stl.map s₀.loc) → DestRes prog st d [.while (.cmp .eq (word 0) (word 0))
      (seqOf (sb ++ [.ite (.cmp .eq (.var (c₀ :: cf').head!) (word 0))
        (seqOf (sets stl (vars (((c₀ :: cf').drop 1).take la.size))))
        (seqOf (yield d (vars ((c₀ :: cf').drop (1 + la.size))) ++ [.brk]))]))] s₀ Nb
      (fun m ws => Rep (W₀.instW R C) m lb β r ws))
    ?_ x r hloop
  intro loopU' ihl x r hstep
  obtain ⟨cfv, hbody, hmatch⟩ := Option.bind_eq_some_iff.mp hstep
  obtain ⟨NB, hB'⟩ := hB.2 _ cfv hbody
  -- the body, from `s₀`
  have hc' : ∀ (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx env s₀ →
      Rep (W₀.instW R C) s₀.mem la α x (stl.map s₀.loc) →
      CtxRel (W₀.instW R C) st₂.resolve (vs ++ ctx) ((p.bindEnv x).append env) s₀ := by
    intro s₀ hc hstl₀
    rw [hst₂.2.1]
    refine CtxRel_append vs ctx _ _ hvsl ?_ ?_
    · exact (bindPat_ctx W₀ R C (hst₁.res hres)).1 p stl vs hvs hpα la (by rw [hst₁.2.1]; exact hla) x s₀ hc.1 hstl₀
    · rw [hst₁.2.1]; exact hc
  have hcv₀ : ∀ (s : L.St), cval s.loc (.cmp .eq (word 0) (word 0)) = true := fun _ => rfl
  have hframe : ∀ (s₀ s₁ : L.St), MemExt s₀.mem s₁.mem → top s₁.mem ≤ top s₀.mem + NB →
      (∀ y, y < st₂.next → y ∉ c₀ :: cf' → s₁.loc y = s₀.loc y) → Frame st.next NB s₀ s₁ :=
    fun s₀ s₁ hm ht hout => ⟨hm, ht, fun y hy => hout y (by have := hst₂'.1; omega)
      (fun hyl => by have := (hcfr y hyl).1; have := hst₁.1; omega)⟩
  cases cfv with
  | cont x' =>
    try simp only at hmatch
    obtain ⟨NR, hR⟩ := ihl x' r hmatch
    refine ⟨NB + NR, fun s₀ hc hfree hstl₀ => ?_⟩
    obtain ⟨s₁, hrun₁, hm₁, ht₁, hout₁, hmap₁⟩ := hB' s₀ (hc' s₀ hc hstl₀) (by omega)
    have hfr₁ := hframe s₀ s₁ hm₁ ht₁ hout₁
    simp only [Ty.value] at hmap₁
    rw [Rep_cont] at hmap₁
    obtain ⟨wa, hwa, hcfw⟩ := hmap₁
    have hlwa := rep_len W₀ R C hres hpα hla hwa
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hcfw
    obtain ⟨hc₀v, hcf'⟩ := hcfw
    simp only [List.drop_succ_cons, List.drop_zero]
    -- the update: the loop locals take the new state
    have hstll : stl.length = la.size := by
      have := rep_len W₀ R C hres hpα hla hstl₀; simpa using this
    have hupdlen : stl.length = (vars (cf'.take la.size)).length := by
      simp only [vars, List.length_map, List.length_take]; omega
    obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog stl (vars (cf'.take la.size)) hupdlen hstl
      (vars_pure _) s₁ (fun loc hloc e he => by
        simp only [vars, List.mem_map] at he
        obtain ⟨c, hc, rfl⟩ := he
        have hc' : c ∈ c₀ :: cf' := List.mem_cons_of_mem _ (List.mem_of_mem_take hc)
        show loc c = s₁.loc c
        exact hloc c (fun hcl => by have := (hstlr c hcl).2; have := (hcfr c hc').1; omega))
    have hstl₂ : Rep (W₀.instW R C) s₂.mem la α x' (stl.map s₂.loc) := by
      rw [hmap₂, vars_map_pval, List.map_take, hcf', List.take_left' hlwa, hm₂]; exact hwa
    have hfr₂ : Frame st.next NB s₀ s₂ := ⟨hm₂ ▸ hfr₁.1, hm₂ ▸ hfr₁.2.1, fun y hy =>
      (hout₂ y (fun hyl => by have := (hstlr y hyl).1; omega)).trans (hfr₁.2.2 y hy)⟩
    have hc₂ : CtxRel (W₀.instW R C) st.resolve ctx env s₂ := CtxRel_frame W₀ R C hW hctxb hfr₂ hc
    refine DestResW.while_cont_iter prog rfl rfl (hcv₀ s₀) hrun₁ ?_ hrun₂ hfr₂
      (hR s₂ hc₂ (by have := hfr₂.free_le; omega) hstl₂)
    simp only [cval, pval, L.Cmp.eval, word]
    rw [show (c₀ :: cf').head! = c₀ from rfl, hc₀v]
    decide
  | done y =>
    obtain rfl : y = r := Option.some.inj hmatch
    refine ⟨NB, fun s₀ hc hfree hstl₀ => ?_⟩
    obtain ⟨s₁, hrun₁, hm₁, ht₁, hout₁, hmap₁⟩ := hB' s₀ (hc' s₀ hc hstl₀) hfree
    have hfr₁ := hframe s₀ s₁ hm₁ ht₁ hout₁
    simp only [Ty.value] at hmap₁
    rw [Rep_done] at hmap₁
    obtain ⟨wb, hwb, hcfw⟩ := hmap₁
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hcfw
    obtain ⟨hc₀v, hcf'⟩ := hcfw
    have hdrop : (cf'.drop la.size).map s₁.loc = wb := by
      rw [List.map_drop, hcf', List.drop_left' (by simp [zeros])]
    have hy : DestRes prog st d (yield d (vars (cf'.drop la.size))) s₁ 0
        (fun m ws => Rep (W₀.instW R C) m lb β y ws) := by
      refine yield_ok prog hd _ st₂.next (vars_pure _) ?_ ?_ s₁ hfr₁.1.ok _ ?_
      · intro e he
        simp only [vars, List.mem_map] at he
        obtain ⟨c, hc, rfl⟩ := he
        have hc' : c ∈ c₀ :: cf' := List.mem_cons_of_mem _ (List.mem_of_mem_drop hc)
        refine Or.inr ⟨?_, ?_⟩
        · have := (hcfr c hc').1; have := hst₁.1; omega
        · have h2 := (hcfr c hc').2
          rw [hn₂]
          exact h2
      · intro ls hls
        have := rep_len W₀ R C hres (hdp ls hls) hlb hwb
        rw [← hdrop] at this
        simpa [vars] using this
      · rw [vars_map_pval, hdrop]; exact hwb
    rw [show 1 + la.size = la.size + 1 by omega, List.drop_succ_cons, ← Nat.add_zero NB]
    refine DestResW.while_done prog rfl rfl (hcv₀ s₀) hrun₁ ?_ hfr₁ hy
    simp only [cval, pval, L.Cmp.eval, word]
    rw [show (c₀ :: cf').head! = c₀ from rfl, hc₀v]
    decide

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
/-- The locals of the fields of a variant, slices of the locals of the scrutinee -/
theorem CtxRel_fields {st : St N} (hres : st.resolve = subst R C) :
    ∀ (tys : List (Ty N)) (ls' : List Layout) (env' : Env N (W₀.instW R C).env tys) (ls : List Nat) (off : Nat)
      (pre wsF post : List L.Word) (s : L.St), ArenaOK s.mem → Tys.plainB tys = true →
      layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls' → pre.length = off →
      RepEnv (W₀.instW R C) s.mem ls' tys env' wsF → ls.map s.loc = pre ++ wsF ++ post →
      CtxRel (W₀.instW R C) st.resolve (fieldLocals ls off (ls'.map Layout.size)) env' s
  | [], _, .nil, _, _, _, _, _, s, hok, _, hls, _, _, _ => by
    obtain rfl := layoutsAt_nil _ _ hls
    exact CtxRel_nil hok
  | τ :: tys, ls', .cons x xs, ls, off, pre, wsF, post, s, hok, hpl, hls, hpre, hr, hw => by
    simp only [substs] at hls
    obtain ⟨l, ls'', rfl, hl, hls''⟩ := layoutsAt_cons _ _ _ _ hls
    obtain ⟨hpτ, hpts⟩ := plains_cons τ tys hpl
    simp only [RepEnv] at hr
    obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := hr
    have hlen := rep_len W₀ R C hres hpτ (by rw [layout_eq R C st hres]; exact hl) h₁
    simp only [List.map_cons, fieldLocals]
    refine CtxRel_cons _ x ?_ ?_
    · intro l' hl'
      rw [layout_eq R C st hres, hl] at hl'
      simp only [Except.ok.injEq] at hl'
      subst hl'
      rw [List.map_take, List.map_drop, hw, List.append_assoc, List.append_assoc, List.drop_left' hpre,
        List.take_left' hlen]
      exact h₁
    · refine CtxRel_fields hres tys ls'' xs ls (off + l.size) (pre ++ w₁) w₂ post s hok hpts hls''
        (by simp [hpre, hlen]) h₂ ?_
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
    (hA : ExprRes W₀ R C prog st ctx va (fun env _ ws => ws = [wa env]))
    (hB : ExprRes W₀ R C prog va.st ctx vb (fun env _ ws => ws = [wb env])) {a' b' : L.Expr}
    (ha' : va.vals = [a']) (hb' : vb.vals = [b']) (name : String) (f : L.Word → L.Word → L.Word)
    (hrun : ∀ (a b : L.Word) (mem : L.Mem), b ≠ 0 → ∃ n, L.run prog n name [a, b] mem = .ok ([f a b], mem))
    {st₂ : St N} {ls : List Nat} (hf : fresh vb.st 1 = (ls, st₂))
    {val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)}
    (hval : ∀ env v, val env = some v →
      wb env ≠ 0 ∧ ∀ m, Rep (W₀.instW R C) m l τ.value v [f (wa env) (wb env)])
    (hlen : ∀ ls₀, d = .locals ls₀ → ∀ m x ws, Rep (W₀.instW R C) m l τ.value x ws → ws.length = l.size) :
    StmtRes W₀ R C prog st ctx d (va.stmts ++ vb.stmts ++ [.call ls name [a', b']] ++ yield d (vars ls)) st₂ l val := by
  have hf' := fresh_spec vb.st 1
  rw [hf] at hf'; simp only at hf'
  obtain ⟨hnd, hlsl, hrange, hn₂, hr₂, hrC₂⟩ := hf'
  obtain ⟨hst, hra, hrb, hrun2⟩ := ExprRes.seq W₀ R C prog hW hctxb (fun _ _ _ _ _ h => h) hA hB
  have hst₂ : StOK vb.st st₂ := ⟨by omega, hr₂, hrC₂⟩
  refine StmtRes.ofRun W₀ R C prog hd _ (vars ls) (hst.trans hst₂) (vars_pure _) ?_ hlen ?_
  · intro e' he'
    simp only [vars, List.mem_map] at he'
    obtain ⟨x, hx, rfl⟩ := he'
    exact Or.inr ⟨Nat.le_trans hst.1 (hrange x hx).1, by rw [hn₂]; exact (hrange x hx).2⟩
  · intro env v hv
    obtain ⟨hne, hw⟩ := hval env v hv
    obtain ⟨Nb, hrun2⟩ := hrun2 env
    refine ⟨Nb, fun s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hrun2 s₀ hc hfree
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
    · rw [vars_map_pval, hmap, hm]; exact hw _


/-! ### The cases proven apart -/

include hplat hW hal in
theorem lift_case {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx}
    (hctxb : CtxBelow ctx st.next) {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)}
    (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N)) (τ : Ty N) (h₁ : _) (h₂ : _)
    (args : IExprs N F G (W₀.instW R C).env Γ inputs) (hstd : args.std) (hcal : args.callees W₀ R C prog)
    (hdp : ∀ ls, d = .locals ls → τ.plain) (ss : List L.Stmt) (st' : St N)
    (h : stmt st ctx d (.call (.prim .lift) targs cargs inputs τ h₁ h₂ args) = .ok (ss, st'))
    (hl : layout st.resolve (Ty.result τ).value = .ok l) :
    StmtRes W₀ R C prog st ctx d ss st' l (Stmt.call (.prim .lift) targs cargs inputs τ h₁ h₂ args).execU := by
  simp only [Ty.value] at hl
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
  have hA := (expr_correct_aux W₀ R C prog hW hal hplat (sizeOf (IExprs.cons a .nil))).2.1 st hres hresC ctx hctxb
    (IExprs.cons a .nil) (Nat.le_refl _) ⟨hstd.1, trivial⟩ ⟨hcal.1, trivial⟩ as has [l] hls
  refine StmtRes.ofExpr W₀ R C prog hd hA ?_ (fun ls hls m x ws hr => rep_len W₀ R C hres (hdp ls hls) hl hr)
  intro env x m ws hx hw
  rw [Stmt.execU_call] at hx
  have hατ' : α.denote (W₀.instW R C).env = τ.denote (W₀.instW R C).env := denote_eq_of_subst W₀ R C hατ
  have hA₁ : α.denote (W₀.instW R C).env = tyAt (Ty.argEnv (W₀.instW R C).env targs cargs).types 0 := by
    have := h₁
    simp only [Tys.denote, Tys.denoteD, Ty.denoteD, List.cons.injEq] at this
    exact this.1
  have hvx : HEq x (a.denote env) := lift_model h₁ (hA₁.symm.trans hατ') h₂ _ x hx _ hA₁ (a.denote env)
    (heq_of_eq (by simp only [IExprs.denote, Env.toHList]))
  simp only [RelEnv, IExprs.denote, RepEnv] at hw
  obtain ⟨w₁, w₂, hr₁, rfl, rfl⟩ := hw
  rw [List.append_nil]
  exact (Rep_transport W₀ R C hpα hpτ hατ _ _ hvx.symm m l w₁).mp hr₁

include hplat hW hal in
theorem scalarBinop_case (hdiv : DivOK prog) {st : St N} (hres : st.resolve = subst R C)
    (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {d : Dest} {l : Layout}
    (hd : DestOK ctx st l d) {Γ : List (Ty N)} (op : ScalarBinop) (ty : ScalarTy)
    (a : IExpr N F G (W₀.instW R C).env Γ (.scalar ty)) (b : IExpr N F G (W₀.instW R C).env Γ (.scalar (op.rhsTy ty)))
    (hstd : a.std ∧ b.std) (hcal : a.callees W₀ R C prog ∧ b.callees W₀ R C prog)
    (ss : List L.Stmt) (st' : St N) (h : stmt st ctx d (.scalarBinop op ty a b) = .ok (ss, st'))
    (hl : layout st.resolve (Ty.result (.scalar ty)).value = .ok l) :
    StmtRes W₀ R C prog st ctx d ss st' l (Stmt.scalarBinop op ty a b).execU := by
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
    have hA := expr_correct W₀ R C prog hW hal hplat st hres hresC ctx hctxb a hstd.1 hcal.1 va hva (.limbs 2)
      (layout_wide R C st hres ty hw)
    split at h
    · cases h
    rename_i vb hvb
    split at h
    · cases h
    rename_i vs hvs
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlen : ∀ ls, d = .locals ls → ∀ m x ws,
        Rep (W₀.instW R C) m (.limbs 2) (Ty.result (.scalar ty)).value x ws → ws.length = (Layout.limbs 2).size :=
      fun _ _ m x ws h => by simp only [Ty.value, Rep_limbs] at h; subst h; simp [Layout.size]
    have hwA : ExprRes W₀ R C prog st ctx va (fun env _ ws => ws = limbsOf 2 (scalarNat ty (a.denote env))) :=
      ExprRes.congr W₀ R C prog hA (fun env m loc hw => by simpa only [Rel, Rep_limbs] using hw)
    -- the operation, on the values of the operands
    have hfin : ∀ (Q : Env N (W₀.instW R C).env Γ → L.Mem → List L.Word → Prop)
        (hQ : ∀ env m m' ws, MemExt m m' → Q env m ws → Q env m' ws)
        (hB : ExprRes W₀ R C prog va.st ctx vb Q)
        (hpv : va.vals.all pureE = true → vb.vals.all pureE = true → vs.all pureE = true)
        (hrv : (∀ e' ∈ va.vals, readsIn ctx st.next vb.st.next e') → (∀ e' ∈ vb.vals, readsIn ctx st.next vb.st.next e') →
          ∀ e' ∈ vs, readsIn ctx st.next vb.st.next e')
        (hsem : ∀ env v, Stmt.execU (Stmt.scalarBinop op ty a b) env = some v → ∀ (loc : L.Locals),
          va.vals.map (pval loc) = limbsOf 2 (scalarNat ty (a.denote env)) → ∀ m, Q env m (vb.vals.map (pval loc)) →
          vs.map (pval loc) = limbsOf 2 (scalarNat ty v)),
        StmtRes W₀ R C prog st ctx d (va.stmts ++ vb.stmts ++ yield d vs) vb.st (.limbs 2)
          (Stmt.scalarBinop op ty a b).execU := by
      intro Q hQ hB hpv hrv hsem
      have hseq := ExprRes.seq W₀ R C prog hW hctxb (fun _ _ _ _ _ h => h) hwA hB
      refine StmtRes.ofRun W₀ R C prog hd _ vs hseq.1 (hpv hA.2.1 hB.2.1) (hrv hseq.2.1 hseq.2.2.1) hlen
        (fun env v hv => ?_)
      obtain ⟨Nb, hseq'⟩ := hseq.2.2.2 env
      refine ⟨Nb, fun s₀ hc hfree => ?_⟩
      obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hseq' s₀ hc hfree
      refine ⟨s₁, hrun₁, hfr₁, ?_⟩
      simp only [Ty.value, Rep_limbs]
      exact hsem env v hv s₁.loc hwa s₁.mem hwb
    cases op with
    | add | sub | mul =>
      have hB := expr_correct W₀ R C prog hW hal hplat va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b
        hstd.2 hcal.2 vb hvb (.limbs 2) (layout_wide R C va.st (hA.1.res hres) ty hw)
      have hwB : ExprRes W₀ R C prog va.st ctx vb (fun env _ ws => ws = limbsOf 2 (scalarNat ty (b.denote env))) :=
        ExprRes.congr W₀ R C prog hB (fun env m loc hw => by simpa only [Rel, Rep_limbs] using hw)
      simp only [wideOp, Pure.pure, Except.pure, Except.ok.injEq] at hvs
      subst hvs
      refine hfin _ (fun _ _ _ _ _ h => h) hwB ?_ ?_ ?_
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
      · intro env v hv loc hwa m hwb
        simp only [Stmt.execU] at hv
        first
          | (rw [pval_addL, hwa, hwb, pval_word]; exact (wide_add hplat ty hw _ _ v hv).symm)
          | (rw [pval_subL, hwa, hwb]; exact (wide_sub hplat ty hw _ _ v hv).symm)
          | (have hla : va.vals.length = 2 := by simpa using congrArg List.length hwa
             have hlb : vb.vals.length = 2 := by simpa using congrArg List.length hwb
             rw [pval_mulL loc _ _ hla hlb, hwa, hwb]; exact (wide_mul hplat ty hw _ _ v hv).symm)
    | div | rem => simp [wideOp] at hvs
    | shl r =>
      have hB := expr_correct W₀ R C prog hW hal hplat va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b
        hstd.2 hcal.2 vb hvb .word (by rw [layout_eq R C va.st (hA.1.res hres)]; exact layoutAt_scalar_ok _ _ hbr)
      have hwB : ExprRes W₀ R C prog va.st ctx vb (fun env _ ws => ws = [scalarWord r (b.denote env)]) :=
        ExprRes.congr W₀ R C prog hB (fun env m loc hw => by simpa only [Rel, Rep_scalar] using hw)
      generalize hbv : vb.vals = bvs at hvs
      rcases bvs with _ | ⟨e, _ | ⟨e', es⟩⟩
      · simp [wideOp] at hvs
      · cases e
        case const k =>
          simp only [wideOp] at hvs
          split at hvs
          · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hvs
            subst hvs
            refine hfin _ (fun _ _ _ _ _ h => h) hwB ?_ ?_ ?_
            · intro hpa _
              have hla := List.all_eq_true.mp hpa
              exact List.all_eq_true.mpr ((shiftL_closed closed_pure _ _ hla).1)
            · intro hra _
              exact (shiftL_closed (closed_reads _ _ _) _ _ hra).1
            · intro env v hv loc hwa m hwb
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
      have hB := expr_correct W₀ R C prog hW hal hplat va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b
        hstd.2 hcal.2 vb hvb .word (by rw [layout_eq R C va.st (hA.1.res hres)]; exact layoutAt_scalar_ok _ _ hbr)
      have hwB : ExprRes W₀ R C prog va.st ctx vb (fun env _ ws => ws = [scalarWord r (b.denote env)]) :=
        ExprRes.congr W₀ R C prog hB (fun env m loc hw => by simpa only [Rel, Rep_scalar] using hw)
      generalize hbv : vb.vals = bvs at hvs
      rcases bvs with _ | ⟨e, _ | ⟨e', es⟩⟩
      · simp [wideOp] at hvs
      · cases e
        case const k =>
          simp only [wideOp] at hvs
          split at hvs
          · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hvs
            subst hvs
            refine hfin _ (fun _ _ _ _ _ h => h) hwB ?_ ?_ ?_
            · intro hpa _
              have hla := List.all_eq_true.mp hpa
              split
              · exact List.all_eq_true.mpr ((shiftL_closed closed_pure _ _ hla).2.2)
              · exact List.all_eq_true.mpr ((shiftL_closed closed_pure _ _ hla).2.1)
            · intro hra _
              split
              · exact (shiftL_closed (closed_reads _ _ _) _ _ hra).2.2
              · exact (shiftL_closed (closed_reads _ _ _) _ _ hra).2.1
            · intro env v hv loc hwa m hwb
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
          have hA := expr_correct W₀ R C prog hW hal hplat st hres hresC ctx hctxb a hstd.1 hcal.1 va hva .word
            (by rw [layout_eq R C st hres]; exact layoutAt_scalar_ok _ _ hb)
          split at h
          · cases h
          · rename_i vb hvb
            have hB := expr_correct W₀ R C prog hW hal hplat va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b
              hstd.2 hcal.2 vb hvb .word (by rw [layout_eq R C va.st (hA.1.res hres)]; exact layoutAt_scalar_ok _ _ hbr)
            split at h
            · cases h
            · rename_i r hr
              obtain ⟨a', b', st₁, ss₁⟩ := r
              obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
              have hwA : ExprRes W₀ R C prog st ctx va (fun env _ ws => ws = [scalarWord ty (a.denote env)]) :=
                ExprRes.congr W₀ R C prog hA (fun env m loc hw => by simpa only [Rel, Rep_scalar] using hw)
              have hwB : ExprRes W₀ R C prog va.st ctx vb (fun env _ ws => ws = [scalarWord (op.rhsTy ty) (b.denote env)]) :=
                ExprRes.congr W₀ R C prog hB (fun env m loc hw => by simpa only [Rel, Rep_scalar] using hw)
              have hlen : ∀ ls, d = .locals ls → ∀ m x ws,
                  Rep (W₀.instW R C) m Layout.word (Ty.result (.scalar ty)).value x ws → ws.length = Layout.word.size :=
                fun _ _ m x ws h => by simp only [Ty.value, Rep_scalar] at h; subst h; rfl
              have hseq := ExprRes.seq W₀ R C prog hW hctxb (fun _ _ _ _ _ h => h) hwA hwB
              have hvals : ∀ env, ∃ Nb, ∀ (s : L.St), CtxRel (W₀.instW R C) st.resolve ctx env s → Nb ≤ free s.mem →
                  ∃ s₁, RunsTo prog (va.stmts ++ vb.stmts) s .normal s₁ ∧ Frame st.next Nb s s₁ ∧
                    pval s₁.loc a' = scalarWord ty (a.denote env) ∧
                    pval s₁.loc b' = scalarWord (op.rhsTy ty) (b.denote env) := by
                intro env
                obtain ⟨Nb, hseq'⟩ := hseq.2.2.2 env
                refine ⟨Nb, fun s hc hfree => ?_⟩
                obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hseq' s hc hfree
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
                refine ⟨Nb, fun s₀ hc hfree => ?_⟩
                obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hvals' s₀ hc hfree
                refine ⟨s₁, hrun₁, hfr₁, ?_⟩
                simp only [Stmt.execU] at hv
                simp only [List.map, pval_norm, pval, L.BinOp.eval, hwa, hwb]
                simp only [Ty.value, Rep_scalar]
                rw [← scalarWord_add hplat ty hb, hv]; rfl
              | sub =>
                simp only [divCall, scalarOp, eq_false h128, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                refine StmtRes.ofRun W₀ R C prog hd _ [norm ty (.bin .sub a' b')] hst
                  (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact pureE_norm _ _ (by simp [pureE, hpa, hpb]))
                  (mem_single (readsIn_norm _ _ (readsIn_bin _ _ _ hra hrb))) hlen (fun env v hv => ?_)
                obtain ⟨Nb, hvals'⟩ := hvals env
                refine ⟨Nb, fun s₀ hc hfree => ?_⟩
                obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hvals' s₀ hc hfree
                refine ⟨s₁, hrun₁, hfr₁, ?_⟩
                simp only [Stmt.execU] at hv
                simp only [List.map, pval_norm, pval, L.BinOp.eval, hwa, hwb]
                simp only [Ty.value, Rep_scalar]
                rw [← scalarWord_sub hplat ty hb, hv]; rfl
              | mul =>
                simp only [divCall, scalarOp, eq_false h128, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                refine StmtRes.ofRun W₀ R C prog hd _ [norm ty (.bin .mul a' b')] hst
                  (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact pureE_norm _ _ (by simp [pureE, hpa, hpb]))
                  (mem_single (readsIn_norm _ _ (readsIn_bin _ _ _ hra hrb))) hlen (fun env v hv => ?_)
                obtain ⟨Nb, hvals'⟩ := hvals env
                refine ⟨Nb, fun s₀ hc hfree => ?_⟩
                obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hvals' s₀ hc hfree
                refine ⟨s₁, hrun₁, hfr₁, ?_⟩
                simp only [Stmt.execU] at hv
                simp only [List.map, pval_norm, pval, L.BinOp.eval, hwa, hwb]
                simp only [Ty.value, Rep_scalar]
                rw [← scalarWord_mul hplat ty hb, hv]; rfl
              | div =>
                simp only [divCall] at h
                cases ty with
                | i t => simp [isSigned] at h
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
                  exact ⟨hne, fun m => by simp only [Ty.value, Rep_scalar]; rw [hw]⟩
              | rem =>
                simp only [divCall] at h
                cases ty with
                | i t => simp [isSigned] at h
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
                  exact ⟨hne, fun m => by simp only [Ty.value, Rep_scalar]; rw [hw]⟩
              | shl rhs =>
                simp only [divCall, scalarOp, eq_false h128, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                refine StmtRes.ofRun W₀ R C prog hd _ [norm ty (.bin .shl a' b')] hst
                  (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact pureE_norm _ _ (by simp [pureE, hpa, hpb]))
                  (mem_single (readsIn_norm _ _ (readsIn_bin _ _ _ hra hrb))) hlen (fun env v hv => ?_)
                obtain ⟨Nb, hvals'⟩ := hvals env
                refine ⟨Nb, fun s₀ hc hfree => ?_⟩
                obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hvals' s₀ hc hfree
                refine ⟨s₁, hrun₁, hfr₁, ?_⟩
                simp only [Stmt.execU] at hv
                simp only [List.map, pval_norm, pval, L.BinOp.eval, hwa, hwb]
                simp only [Ty.value, Rep_scalar]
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
                  refine ⟨Nb, fun s₀ hc hfree => ?_⟩
                  obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hvals' s₀ hc hfree
                  refine ⟨s₁, hrun₁, hfr₁, ?_⟩
                  simp only [Stmt.execU] at hv
                  simp only [List.map, pval, L.BinOp.eval, hwa, hwb]
                  simp only [Ty.value, Rep_scalar]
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
                  refine ⟨Nb, fun s₀ hc hfree => ?_⟩
                  obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hvals' s₀ hc hfree
                  refine ⟨s₁, hrun₁, hfr₁, ?_⟩
                  simp only [Stmt.execU] at hv
                  simp only [List.map, pval, L.BinOp.eval, pval_word, hwa, hwb]
                  simp only [Ty.value, Rep_scalar]
                  rw [scalarWord_shr_i hplat t rhs hb hbr _ _ v hv]


include hplat hW hal in
theorem neg_case {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx}
    (hctxb : CtxBelow ctx st.next) {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)}
    (ty : IScalarTy) (a : IExpr N F G (W₀.instW R C).env Γ (.scalar (.i ty)))
    (hstd : a.std) (hcal : a.callees W₀ R C prog)
    (ss : List L.Stmt) (st' : St N) (h : stmt st ctx d (.neg ty a) = .ok (ss, st'))
    (hl : layout st.resolve (Ty.result (.scalar (.i ty))).value = .ok l) :
    StmtRes W₀ R C prog st ctx d ss st' l (Stmt.neg ty a).execU := by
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
    obtain ⟨rfl, rfl⟩ := h
    have hA := expr_correct W₀ R C prog hW hal hplat st hres hresC ctx hctxb a hstd hcal va hva (.limbs 2)
      (layout_wide R C st hres _ hw)
    refine StmtRes.ofRun W₀ R C prog hd va.stmts _ hA.1
      (List.all_eq_true.mpr (subL_closed closed_pure _ _ (litL_closed closed_pure 2 0) (List.all_eq_true.mp hA.2.1)))
      (subL_closed (closed_reads _ _ _) _ _ (litL_closed (closed_reads _ _ _) 2 0) hA.2.2.1)
      (fun _ _ m x ws h => by simp only [Ty.value, Rep_limbs] at h; subst h; simp [Layout.size])
      (fun env v hv => ?_)
    obtain ⟨Nb, hrunA⟩ := hA.2.2.2 env
    refine ⟨Nb, fun s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw'⟩ := hrunA s₀ hc hfree
    simp only [Rel, Rep_limbs] at hw'
    refine ⟨s₁, hrun₁, hfr₁, ?_⟩
    simp only [Stmt.execU] at hv
    simp only [Ty.value, Rep_limbs]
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
      have hA := expr_correct W₀ R C prog hW hal hplat st hres hresC ctx hctxb a hstd hcal va hva .word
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
        refine ⟨Nb, fun s₀ hc hfree => ?_⟩
        obtain ⟨s₁, hrun₁, hfr₁, hw⟩ := hrunA s₀ hc hfree
        rw [ha'] at hw
        simp only [Rel, Rep_scalar, List.map, List.cons.injEq, and_true] at hw
        refine ⟨s₁, hrun₁, hfr₁, ?_⟩
        simp only [Stmt.execU] at hv
        simp only [List.map, pval_norm, pval, L.BinOp.eval, pval_word, hw]
        simp only [Ty.value, Rep_scalar]
        rw [scalarWord_neg hplat ty hb _ v hv]


/-! ### The switch -/

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem heq_eqRec_alts {L L' : List (List Type)} {A : Type} (h : L = L') (E : Alts L A) : HEq (h ▸ E) E := by
  subst h; rfl

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem get_heq {A : Type} {L L' : List (List Type)} (h : L = L') (E : Alts L A) (E' : Alts L' A) (hE : HEq E E')
    (k : Nat) (hk : k < L.length) (hk' : k < L'.length) : HEq (Alts.get L k hk E) (Alts.get L' k hk' E') := by
  subst h; cases hE; rfl

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem plainB_of_getElem : ∀ (Δ : List (Ty N)), (∀ (j : Nat) (hj : j < Δ.length), Δ[j].plain) → Tys.plainB Δ = true
  | [], _ => rfl
  | τ :: Δ, h => by
    simp only [Tys.plainB, Bool.and_eq_true]
    exact ⟨h 0 (by simp), plainB_of_getElem Δ (fun j hj => h (j + 1) (by simpa using hj))⟩

include hplat hW hal in
theorem switch_case {n : Nat} (ihb : BranchesP (F := F) (G := G) W₀ R C prog n) {st : St N} (hres : st.resolve = subst R C)
    (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {d : Dest} {l : Layout}
    (hd : DestOK ctx st l d) {Γ : List (Ty N)} {τ : Ty N} (hdp : ∀ ls, d = .locals ls → τ.value.plain)
    (T : TypeRef N) [inst : ElimFn N T]
    (targs : List (Ty N)) (cargs : List CArg) (shape : List (List (Ty N))) (hs : _)
    (scrut : IExpr N F G (W₀.instW R C).env Γ (.adt T targs cargs))
    (brs : SBranches N F G (W₀.instW R C).env Γ shape τ) (hsz : sizeOf brs ≤ n)
    (hstd : scrut.std ∧ brs.std) (hcal : scrut.callees W₀ R C prog ∧ brs.callees W₀ R C prog)
    (ss : List L.Stmt) (st' : St N) (h : stmt st ctx d (.switch T targs cargs shape hs scrut brs) = .ok (ss, st'))
    (hl : layout st.resolve τ.value = .ok l) :
    StmtRes W₀ R C prog st ctx d ss st' l (Stmt.switch T targs cargs shape hs scrut brs).execU := by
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
  have hA := expr_correct W₀ R C prog hW hal hplat st hres hresC ctx hctxb scrut hstd.1 hcal.1 v hv _ hlay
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
  obtain ⟨sb, st₂⟩ := r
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
  have hB := ihb st₁ (hst₁'.res hres) (hst₁'.resC hresC) ctx (hctxb.mono hst₁'.1) d l ls hd₁ hls_below brs hsz hdp
    hstd.2 hcal.2 tagged vs 0 (by omega) (fun ht => by rw [htg] at ht; simp at ht; omega) sb st' hbr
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
    refine ⟨NA, fun s₀ hc hfree => ?_⟩
    obtain ⟨s₁, -, -, hw₁⟩ := hrunA s₀ hc hfree
    simp only [Rel] at hw₁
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
  refine ⟨NA + NBk, fun s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA s₀ hc (by omega)
  obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog ls v.vals hlsl hnd hpA s₁
    (fun loc hloc e' he' => pval_frame ctx _ _ s₁.loc loc
      (fun ls' hls' x hx => hloc x (fun hxl => by
        have := hctxb ls' hls' x hx; have := (hrange x hxl).1; have := hsA.1; omega))
      (fun x _ hx2 => hloc x (fun hxl => by have := (hrange x hxl).1; omega)) e' (hrA e' he'))
  have hfr₂ : Frame st.next NA s₀ s₂ := ⟨hm₂ ▸ hfr₁.1, hm₂ ▸ hfr₁.2.1, fun x hx =>
    (hout₂ x (fun hxl => by have := (hrange x hxl).1; have := hsA.1; omega)).trans (hfr₁.2.2 x hx)⟩
  have hc₂ : CtxRel (W₀.instW R C) st₁.resolve ctx env s₂ := by
    rw [hst₁'.2.1]; exact CtxRel_frame W₀ R C hW hctxb hfr₂ hc
  refine DestResW.after prog (RunsTo.append hrun₁ hrun₂) hfr₂ (DestResW.mono prog hst₁'.1 ?_)
  -- the words of the scrutinee, in its locals
  simp only [Rel] at hw₁
  rw [← hmap₂, ← hm₂] at hw₁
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
      (fieldLocals ls (variantOffset tagged vs (0 + k')).1 (variantOffset tagged vs (0 + k')).2)
      (Env.ofHList (shape.getD k' []) xs₀) s₂ := by
    rw [Nat.zero_add, hst₁'.2.1]
    exact CtxRel_fields W₀ R C hres (shape.getD k' []) (vs.getD k' []) _ ls _ _ wf
      (zeros (Layout.sizess (vs.drop (k' + 1)))) s₂ hc₂.1 hfpl
      (layoutsAt_of_checked R C hres targs cargs _ _ _ hlenk (fun j hj hj' => (hkj j hj hj').2) hvsk) hoff.symm
      hrenv hws
  have htag : tagged = true → s₂.loc ls.head! = UInt64.ofNat (0 + k') := by
    intro ht
    simp only [ht, ↓reduceIte, List.singleton_append] at hws
    cases ls with
    | nil => simp at hws
    | cons l₀ ls' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hws
      rw [Nat.zero_add]; exact hws.1
  exact hBk s₂ hc₂ (by have := hfr₂.free_le; omega) htag
    (by rw [Nat.zero_add]; show ((vs.getD k' []).map Layout.size).length = _; rw [List.length_map, hvk, hlenk]) hcf

include hplat hW hal in
theorem loop_case {n : Nat} (ih : StmtP (F := F) (G := G) W₀ R C prog n) {st : St N} (hres : st.resolve = subst R C)
    (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {d : Dest} {l : Layout}
    (hd : DestOK ctx st l d) {Γ : List (Ty N)} {α β : Ty N} {Δ : List (Ty N)} (p : Pat N α Δ)
    (init : IExpr N F G (W₀.instW R C).env Γ α)
    (body : Stmt N F G (W₀.instW R C).env (Δ ++ Γ) (.result (.controlFlow α β))) (hsz : sizeOf body ≤ n)
    (hdp : ∀ ls, d = .locals ls → β.plain)
    (hstd : init.std ∧ body.std) (hcal : init.callees W₀ R C prog ∧ body.callees W₀ R C prog)
    (ss : List L.Stmt) (st' : St N) (h : stmt st ctx d (.loop p init body) = .ok (ss, st'))
    (hl : layout st.resolve (Ty.result β).value = .ok l) :
    StmtRes W₀ R C prog st ctx d ss st' l (Stmt.loop p init body).execU := by
  simp only [Ty.value] at hl
  simp only [stmt, Bind.bind, Except.bind] at h
  split at h
  · cases h
  rename_i hpl'
  have hpcf : (Ty.controlFlow α β).plain := by simpa using hpl'
  obtain ⟨hpα, hpβ⟩ := plain_cf α β hpcf
  split at h
  · cases h
  rename_i na hna
  obtain ⟨la, hla, rfl⟩ := slots_ok st.resolve α na hna
  split at h
  · cases h
  rename_i nb hnb
  obtain ⟨lb, hlb, rfl⟩ := slots_ok st.resolve β nb hnb
  have hl' := hl
  rw [hlb] at hl'
  simp only [Except.ok.injEq] at hl'
  obtain rfl : lb = l := hl'
  split at h
  · cases h
  rename_i v hv
  have hA := expr_correct W₀ R C prog hW hal hplat st hres hresC ctx hctxb init hstd.1 hcal.1 v hv la hla
  rw [materialize_eq] at h
  generalize hf₁ : fresh v.st v.vals.length = q at h
  obtain ⟨stl, st₁⟩ := q
  simp only at h
  have hf₁' := fresh_spec v.st v.vals.length
  rw [hf₁] at hf₁'; simp only at hf₁'
  obtain ⟨hnd, hstll, hrange, hn₁, hr₁, hrC₁⟩ := hf₁'
  have hst₁ : StOK v.st st₁ := ⟨by omega, hr₁, hrC₁⟩
  have hst₁' := hA.1.trans hst₁
  split at h
  · cases h
  rename_i vs hvs
  generalize hf₂ : fresh st₁ (1 + la.size + lb.size) = q at h
  obtain ⟨cf, st₂⟩ := q
  simp only at h
  have hf₂' := fresh_spec st₁ (1 + la.size + lb.size)
  rw [hf₂] at hf₂'; simp only at hf₂'
  obtain ⟨hcfnd, hcfl, hcfr, hn₂, hr₂, hrC₂⟩ := hf₂'
  have hst₂ : StOK st₁ st₂ := ⟨by omega, hr₂, hrC₂⟩
  have hst₂' := hst₁'.trans hst₂
  split at h
  · cases h
  rename_i r hb
  obtain ⟨sb, st₃⟩ := r
  simp only [Pure.pure, Except.pure] at h
  cases h
  -- the body
  have hvs_mem := (bindPat_mem st₁.resolve).1 p stl vs hvs
  have hstlr : ∀ x ∈ stl, st.next ≤ x ∧ x < st₁.next := fun x hx =>
    ⟨Nat.le_trans hA.1.1 (hrange x hx).1, by rw [hn₁]; exact (hrange x hx).2⟩
  have hvs_below : ∀ ls' ∈ vs, ∀ x ∈ ls', st.next ≤ x ∧ x < st₁.next := fun ls' hls' x hx =>
    hstlr x (hvs_mem ls' hls' x hx)
  have hdcf : DestOK (vs ++ ctx) st₂ (.cf la lb) (.locals cf) :=
    ⟨hcfnd, by rw [hcfl]; try rfl, fun x hx => ⟨by have := (hcfr x hx).2; omega,
      fun ls' hls' hxl => by
        rcases List.mem_append.mp hls' with h' | h'
        · have := (hvs_below ls' h' x hxl).2; have := (hcfr x hx).1; omega
        · have := hctxb ls' h' x hxl; have := (hcfr x hx).1; have := hst₁'.1; omega⟩⟩
  have hB := ih st₂ (hst₂'.res hres) (hst₂'.resC hresC) (vs ++ ctx)
    (CtxBelow.append (fun ls' hls' x hx => by have := (hvs_below ls' hls' x hx).2; have := hst₂.1; omega)
      (hctxb.mono hst₂'.1))
    (.locals cf) (.cf la lb) hdcf body hsz (fun _ _ => hpcf) hstd.2 hcal.2 sb st' hb
    (by rw [hst₂'.2.1]; exact layout_cf R C hres hla hlb)
  refine ⟨hst₂'.trans hB.1, fun env r hr => ?_⟩
  simp only [Stmt.execU] at hr
  obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
  obtain ⟨NA, hrunA⟩ := hrunA env
  obtain ⟨NL, hloop⟩ := loop_run W₀ R C prog hW hres hctxb hd hdp p body hla hlb hpα hnd hstlr hst₁' hvs hf₂ hB env
    _ r hr
  refine ⟨NA + NL, fun s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA s₀ hc (by omega)
  -- the initial state into the loop locals
  obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog stl v.vals hstll hnd hpA s₁
    (fun loc hloc e' he' => pval_frame ctx _ _ s₁.loc loc
      (fun ls' hls' x hx => hloc x (fun hxl => by
        have := hctxb ls' hls' x hx; have := (hrange x hxl).1; have := hsA.1; omega))
      (fun x _ hx2 => hloc x (fun hxl => by have := (hrange x hxl).1; omega)) e' (hrA e' he'))
  have hfr₂ : Frame st.next NA s₀ s₂ := ⟨hm₂ ▸ hfr₁.1, hm₂ ▸ hfr₁.2.1, fun x hx =>
    (hout₂ x (fun hxl => by have := (hrange x hxl).1; have := hsA.1; omega)).trans (hfr₁.2.2 x hx)⟩
  have hc₂ : CtxRel (W₀.instW R C) st.resolve ctx env s₂ := CtxRel_frame W₀ R C hW hctxb hfr₂ hc
  have hstl₂ : Rep (W₀.instW R C) s₂.mem la α (init.denote env) (stl.map s₂.loc) := by
    rw [hmap₂, hm₂]; exact hw₁
  exact DestResW.after prog (RunsTo.append hrun₁ hrun₂) hfr₂
    (hloop s₂ hc₂ (by have := hfr₂.free_le; omega) hstl₂)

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
/-- The common part of a call statement of a primitive: the compiled primitive on the
compiled arguments, the arguments at the substituted signature, the model as the
implementation of the primitive -/
theorem prim_prelude {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx}
    (hctxb : CtxBelow ctx st.next) {d : Dest} {Γ : List (Ty N)} (p : Prim) (hp : p ≠ .lift)
    (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N)) (τ : Ty N) (h₁ : _) (h₂ : _)
    (args : IExprs N F G (W₀.instW R C).env Γ inputs) (hstd : args.std) (hcal : args.callees W₀ R C prog)
    (ss : List L.Stmt) (st' : St N)
    (h : stmt st ctx d (.call (.prim p) targs cargs inputs τ h₁ h₂ args) = .ok (ss, st')) :
    ∃ (as v : Val N) (ls₀ : List Layout)
      (xs' : Env N (W₀.instW R C).env Γ →
        Env N (W₀.instW R C).env (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim p)).inputs)),
      ss = v.stmts ++ yield d v.vals ∧ st' = v.st ∧ prim as p targs cargs = .ok v ∧ Tys.plainB targs = true ∧
      τ.plain ∧ subst R C (.result τ) = subst R C (subst targs cargs (FunRef.sig (N := N) (F := F) (.prim p)).output) ∧
      layoutsAt (layoutF (maxDepth - 1)) (substs R C (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim p)).inputs))
        = .ok ls₀ ∧
      ExprRes W₀ R C prog st ctx as (RelEnv W₀ R C ls₀ _ xs') ∧
      ∀ env, ∃ ys : HList (Tys.denote (Ty.argEnv (W₀.instW R C).env targs cargs)
          (FunRef.sig (N := N) (F := F) (.prim p)).inputs),
        HEq ys (xs' env).toHList ∧
        HEq (callImplR (.prim p) targs cargs inputs τ h₁ h₂ (args.denote env))
          (Fn.apply (FunRef.impl (N := N) (F := F) (.prim p) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys) := by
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
  rename_i v hv
  simp only [Pure.pure, Except.pure] at h
  cases h
  have hv' : prim as p targs cargs = .ok v := by
    cases p <;> first | exact absurd rfl hp | exact hv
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
  have hA := (expr_correct_aux W₀ R C prog hW hal hplat (sizeOf args)).2.1 st hres hresC ctx hctxb args
    (Nat.le_refl _) hstd hcal as has ls₀ (by rw [substs_eq_map]; exact hls₀)
  refine ⟨as, v, ls₀, xs', rfl, rfl, hv', hpt, hpo, ?_, by rw [← hins']; rw [substs_eq_map]; exact hls₀, ?_, ?_⟩
  · rw [subst_subst]; exact hout
  · exact ExprRes.congr W₀ R C prog hA (fun env m loc hw =>
      (RepEnv_transport W₀ R C _ _ ls₀ _ _ hplin hplsub hins' (hxs' env) m _).mp hw)
  · intro env
    exact ⟨h₁ ▸ (args.denote env).toHList, (heq_eqRec_list h₁ _).trans (hxs' env),
      callImplR_heq _ _ _ _ _ _ _ _⟩

include hal in
/-- A fresh block (`acnt` elements of `k` words) holding a copy of the first `ccnt` elements
of a block and an element stored at `idx`, all computed from the values of a result
(`allocTo`, `copyBlock`, `storeWords`): the run for one environment -/
theorem copyStoreV_run {Γ : List (Ty N)} {st : St N} {ctx : Ctx} (hctx : CtxBelow ctx st.next)
    {as : Val N} {P : WRel W₀ R C Γ} (hP : P.Mono) (hA : ExprRes W₀ R C prog st ctx as P)
    (k : Nat) (ae ce aE iE : L.Expr) (xs extra : List L.Expr)
    (hpae : pureE ae = true) (hpce : pureE ce = true) (hpaE : pureE aE = true) (hpiE : pureE iE = true)
    (hpxs : xs.all pureE = true)
    (hreads : ∀ e ∈ [ae, ce, aE, iE] ++ xs ++ extra, readsIn ctx st.next as.st.next e)
    (env : Env N (W₀.instW R C).env Γ) (acnt ccnt idx : Nat)
    (Rc : L.Mem → Nat → List L.Word → List L.Word → Prop)
    (hRc : ∀ m m' offv wx we, MemExt m m' → Rc m offv wx we → Rc m' offv wx we)
    (hfacts : ∀ m loc, P env m (as.vals.map (pval loc)) → ∃ offv,
      pval loc ae = UInt64.ofNat (acnt * k) ∧ pval loc ce = UInt64.ofNat (ccnt * k) ∧
      pval loc aE = UInt64.ofNat offv ∧ pval loc iE = UInt64.ofNat idx ∧
      idx < 2 ^ 64 ∧ ccnt ≤ acnt ∧ idx < acnt ∧ offv + ccnt * k ≤ top m ∧
      xs.length = k ∧ Rc m offv (xs.map (pval loc)) (extra.map (pval loc)))
    {sa : List L.Stmt} {o : Nat} {st₂ : St N} (halloc : allocTo as.st ae = (sa, o, st₂)) :
    ∃ Nb, ∀ (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx env s₀ → Nb ≤ free s₀.mem →
      ∃ s₁, RunsTo prog (as.stmts ++ sa ++ [copyBlock (.var o) aE ce] ++ storeWords (.var o) iE k xs) s₀ .normal s₁ ∧
        Frame st.next Nb s₀ s₁ ∧ ∃ off offv wx we, (L.Expr.var o :: extra).map (pval s₁.loc) = UInt64.ofNat off :: we ∧
          off + acnt * k ≤ top s₁.mem ∧ Rc s₁.mem offv wx we ∧ heapWords s₁.mem (off + idx * k) k = wx ∧
          ∀ j, j < ccnt → j ≠ idx → heapWords s₁.mem (off + j * k) k = heapWords s₁.mem (offv + j * k) k := by
  obtain ⟨rfl, rfl, hn₂, hr₂, hrC₂⟩ := allocTo_eq halloc
  obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
  obtain ⟨NA, hrunA⟩ := hrunA env
  refine ⟨NA + acnt * k, fun s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA s₀ hc (by omega)
  have hok₁ := hfr₁.1.ok
  have hfree₁ := hfr₁.free_le
  obtain ⟨offv, hae, hce, haE, hiE, hidx', hcc, hidxa, hsrc, hxl, hRc₁⟩ := hfacts s₁.mem s₁.loc hw₁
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
  · refine ⟨top s₁.mem, offv, xs.map (pval s₁.loc), extra.map (pval s₁.loc), ?_, ?_, hRc _ _ _ _ _ hext₃ hRc₁, ?_,
      fun j hj hne => ?_⟩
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
theorem prim_case {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx}
    (hctxb : CtxBelow ctx st.next) {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)}
    (p : Prim) (hp : p ≠ .lift) (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N)) (τ : Ty N)
    (h₁ : _) (h₂ : _) (args : IExprs N F G (W₀.instW R C).env Γ inputs) (hstd : args.std)
    (hcal : args.callees W₀ R C prog) (hdp : ∀ ls, d = .locals ls → τ.plain) (ss : List L.Stmt) (st' : St N)
    (h : stmt st ctx d (.call (.prim p) targs cargs inputs τ h₁ h₂ args) = .ok (ss, st'))
    (hl : layout st.resolve (Ty.result τ).value = .ok l) :
    StmtRes W₀ R C prog st ctx d ss st' l (Stmt.call (.prim p) targs cargs inputs τ h₁ h₂ args).execU := by
  obtain ⟨as, v, ls₀, xs', rfl, rfl, hv, hpt, hpτ, hout, hls₀, hA, hmodel⟩ :=
    prim_prelude W₀ R C prog hW hal hplat hres hresC hctxb p hp targs cargs inputs τ h₁ h₂ args hstd hcal ss st' h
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
    refine ⟨NA, fun s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA s₀ hc hfree
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe with | cons x₂ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, hr₄, rfl⟩, hws⟩ : ∃ w₁ w₂,
        Rep (W₀.instW R C) s₁.mem (.block l nn) (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _))))
          x₁ w₁ ∧
        (∃ w₃ w₄, Rep (W₀.instW R C) s₁.mem l₂ (Ty.scalar (.u .Usize)) x₂ w₃ ∧ w₄ = [] ∧ w₂ = w₃ ++ w₄) ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₄
    obtain ⟨off, rfl, hlenx, htop, hel⟩ := Eq.mp (Rep_block (W₀.instW R C) s₁.mem w₁ l nn (targs.getD 0 .unit)
      (cargs.getD 0 (.lit 0 (Nat.zero_le _))) x₁) hr₁
    obtain ⟨rfl, -⟩ := layoutAt_scalar _ _ _ hl₂ (by decide)
    have hr₃' := Eq.mp (Rep_scalar (W₀.instW R C) s₁.mem w₃ (.u .Usize) x₂) hr₃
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
    exact (Rep_transport W₀ R C hpτ hpT hout r _ ((cast_heq _ r).symm.trans (heq_of_eq hrv)) s₁.mem l _).mpr
      (hel x₂.val hi)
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
    refine ⟨NA, fun s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA s₀ hc hfree
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe with | cons x₂ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, hr₄, rfl⟩, hws⟩ : ∃ w₁ w₂,
        Rep (W₀.instW R C) s₁.mem (.slice l) (Ty.slice (targs.getD 0 .unit)) x₁ w₁ ∧
        (∃ w₃ w₄, Rep (W₀.instW R C) s₁.mem l₂ (Ty.scalar (.u .Usize)) x₂ w₃ ∧ w₄ = [] ∧ w₂ = w₃ ++ w₄) ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₄
    obtain ⟨off, hw₁, htop, hel⟩ := Eq.mp (Rep_slice (W₀.instW R C) s₁.mem w₁ l (targs.getD 0 .unit) x₁) hr₁
    subst hw₁
    obtain ⟨rfl, -⟩ := layoutAt_scalar _ _ _ hl₂ (by decide)
    have hr₃' := Eq.mp (Rep_scalar (W₀.instW R C) s₁.mem w₃ (.u .Usize) x₂) hr₃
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
    exact (Rep_transport W₀ R C hpτ hpT hout r _ ((cast_heq _ r).symm.trans (heq_of_eq hrv)) s₁.mem l _).mpr
      (hel x₂.val hi)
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
    refine ⟨NA, fun s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA s₀ hc hfree
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe with | cons x₂ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, hr₄, rfl⟩, hws⟩ : ∃ w₁ w₂,
        Rep (W₀.instW R C) s₁.mem (.slice l) (Ty.adt (.builtin .vec) [targs.getD 0 .unit] []) x₁ w₁ ∧
        (∃ w₃ w₄, Rep (W₀.instW R C) s₁.mem l₂ (Ty.scalar (.u .Usize)) x₂ w₃ ∧ w₄ = [] ∧ w₂ = w₃ ++ w₄) ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₄
    obtain ⟨off, hw₁, htop, hel⟩ := Eq.mp (Rep_vec (W₀.instW R C) s₁.mem w₁ l (targs.getD 0 .unit) x₁) hr₁
    subst hw₁
    obtain ⟨rfl, -⟩ := layoutAt_scalar _ _ _ hl₂ (by decide)
    have hr₃' := Eq.mp (Rep_scalar (W₀.instW R C) s₁.mem w₃ (.u .Usize) x₂) hr₃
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
    exact (Rep_transport W₀ R C hpτ hpT hout r _ ((cast_heq _ r).symm.trans (heq_of_eq hrv)) s₁.mem l _).mpr
      (hel x₂.val hi)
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
    have hfacts : ∀ m loc, RelEnv W₀ R C [.block l₃ nn, l₂, l₃]
        (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim .arrayUpdate)).inputs) xs' env m
          (as.vals.map (pval loc)) → ∃ offv,
        pval loc (word (nn * l₃.size)) = UInt64.ofNat (nn * l₃.size) ∧
        pval loc (word (nn * l₃.size)) = UInt64.ofNat (nn * l₃.size) ∧
        pval loc a' = UInt64.ofNat offv ∧ pval loc i' = UInt64.ofNat x₂.val ∧
        x₂.val < 2 ^ 64 ∧ nn ≤ nn ∧ x₂.val < nn ∧ offv + nn * l₃.size ≤ top m ∧
        xv.length = l₃.size ∧ (fun m offv wx we => we = [] ∧ (Std.Array.val x₁).length = nn ∧ offv + nn * l₃.size ≤ top m ∧
        (∀ (j : Nat) (hj : j < (Std.Array.val x₁).length),
          Rep (W₀.instW R C) m l₃ (targs.getD 0 .unit) (Std.Array.val x₁)[j]
            (heapWords m (offv + j * l₃.size) l₃.size)) ∧
        Rep (W₀.instW R C) m l₃ (targs.getD 0 .unit) x₃ wx) m offv (xv.map (pval loc)) (([] : List L.Expr).map (pval loc)) := by
      intro m loc hw
      simp only [RelEnv] at hw
      rw [hxe] at hw
      obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, ⟨w₅, w₆, hr₅, hr₆, rfl⟩, rfl⟩, hws⟩ : ∃ w₁ w₂,
          Rep (W₀.instW R C) m (.block l₃ nn)
            (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))) x₁ w₁ ∧
          (∃ w₃ w₄, Rep (W₀.instW R C) m l₂ (Ty.scalar (.u .Usize)) x₂ w₃ ∧
            (∃ w₅ w₆, Rep (W₀.instW R C) m l₃ (targs.getD 0 .unit) x₃ w₅ ∧ w₆ = [] ∧ w₄ = w₅ ++ w₆) ∧
            w₂ = w₃ ++ w₄) ∧
          as.vals.map (pval loc) = w₁ ++ w₂ := hw
      subst hr₆
      obtain ⟨off, rfl, hlenx, htop, hel⟩ := Eq.mp (Rep_block (W₀.instW R C) m w₁ l₃ nn (targs.getD 0 .unit)
        (cargs.getD 0 (.lit 0 (Nat.zero_le _))) x₁) hr₁
      obtain ⟨rfl, -⟩ := layoutAt_scalar _ _ _ hl₂ (by decide)
      have hr₃' := Eq.mp (Rep_scalar (W₀.instW R C) m w₃ (.u .Usize) x₂) hr₃
      rw [scalarWord_usize hplat x₂] at hr₃'
      subst hr₃'
      have hlen₅ := rep_len W₀ R C hres hpT hlT hr₅
      rw [hvals] at hws
      simp only [List.map_cons, List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at hws
      obtain ⟨hwa, hwi, hxv⟩ := hws
      refine ⟨off, rfl, rfl, hwa, hwi, hx₂, Nat.le_refl _, hi', htop,
        by rw [← List.length_map (f := pval loc), hxv]; exact hlen₅, rfl, hlenx, htop, hel, by rw [hxv]; exact hr₅⟩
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
      (fun m offv wx we => we = [] ∧ (Std.Array.val x₁).length = nn ∧ offv + nn * l₃.size ≤ top m ∧
        (∀ (j : Nat) (hj : j < (Std.Array.val x₁).length),
          Rep (W₀.instW R C) m l₃ (targs.getD 0 .unit) (Std.Array.val x₁)[j]
            (heapWords m (offv + j * l₃.size) l₃.size)) ∧
        Rep (W₀.instW R C) m l₃ (targs.getD 0 .unit) x₃ wx)
      (fun m m' offv wx we hm ⟨hwe, hlenx, htop, hel, hx⟩ => ⟨hwe, hlenx, Nat.le_trans htop hm.le_top,
        fun j hj => by
          have : (j + 1) * l₃.size ≤ nn * l₃.size := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at this
          rw [heapWords_ext hm (by omega)]
          exact Rep_mono (instW_mono W₀ hW R C) hm (hel j hj), Rep_mono (instW_mono W₀ hW R C) hm hx⟩)
      hfacts halloc
    refine ⟨Nb, fun s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, off, offv, wx, we, hws, hoff, ⟨rfl, hlenx, htopv, hel, hrx⟩, hidxw, hothers⟩ :=
      hrun' s₀ hc hfree
    refine ⟨s₁, hrun₁, hfr₁, ?_⟩
    rw [hws]
    refine (Rep_transport W₀ R C (α' := Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _))))
      hpτ hpT hout r _ ((cast_heq _ r).symm.trans (heq_of_eq hrv)) s₁.mem _ _).mpr ?_
    exact Rep_set_array (W₀.instW R C) s₁.mem l₃ nn (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))
      x₁ x₂ offv hlenx hel x₃ off hoff (by rw [hidxw]; exact hrx) hothers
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
    have hfacts : ∀ m loc, RelEnv W₀ R C [.slice l₃, l₂, l₃]
        (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim .sliceUpdate)).inputs) xs' env m
          (as.vals.map (pval loc)) → ∃ offv,
        pval loc (.bin .mul len' (word l₃.size)) = UInt64.ofNat ((Slice.val x₁).length * l₃.size) ∧
        pval loc (.bin .mul len' (word l₃.size)) = UInt64.ofNat ((Slice.val x₁).length * l₃.size) ∧
        pval loc a' = UInt64.ofNat offv ∧ pval loc i' = UInt64.ofNat x₂.val ∧
        x₂.val < 2 ^ 64 ∧ (Slice.val x₁).length ≤ (Slice.val x₁).length ∧ x₂.val < (Slice.val x₁).length ∧
        offv + (Slice.val x₁).length * l₃.size ≤ top m ∧ xv.length = l₃.size ∧
        (fun m offv wx we => we = [UInt64.ofNat (Slice.val x₁).length] ∧
          offv + (Slice.val x₁).length * l₃.size ≤ top m ∧
          (∀ (j : Nat) (hj : j < (Slice.val x₁).length),
            Rep (W₀.instW R C) m l₃ (targs.getD 0 .unit) (Slice.val x₁)[j]
              (heapWords m (offv + j * l₃.size) l₃.size)) ∧
          Rep (W₀.instW R C) m l₃ (targs.getD 0 .unit) x₃ wx) m offv (xv.map (pval loc)) ([len'].map (pval loc)) := by
      intro m loc hw
      simp only [RelEnv] at hw
      rw [hxe] at hw
      obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, ⟨w₅, w₆, hr₅, hr₆, rfl⟩, rfl⟩, hws⟩ : ∃ w₁ w₂,
          Rep (W₀.instW R C) m (.slice l₃) (Ty.slice (targs.getD 0 .unit)) x₁ w₁ ∧
          (∃ w₃ w₄, Rep (W₀.instW R C) m l₂ (Ty.scalar (.u .Usize)) x₂ w₃ ∧
            (∃ w₅ w₆, Rep (W₀.instW R C) m l₃ (targs.getD 0 .unit) x₃ w₅ ∧ w₆ = [] ∧ w₄ = w₅ ++ w₆) ∧
            w₂ = w₃ ++ w₄) ∧
          as.vals.map (pval loc) = w₁ ++ w₂ := hw
      subst hr₆
      obtain ⟨off, rfl, htop, hel⟩ := Eq.mp (Rep_slice (W₀.instW R C) m w₁ l₃ (targs.getD 0 .unit) x₁) hr₁
      obtain ⟨rfl, -⟩ := layoutAt_scalar _ _ _ hl₂ (by decide)
      have hr₃' := Eq.mp (Rep_scalar (W₀.instW R C) m w₃ (.u .Usize) x₂) hr₃
      rw [scalarWord_usize hplat x₂] at hr₃'
      subst hr₃'
      have hlen₅ := rep_len W₀ R C hres hpT hlT hr₅
      rw [hvals] at hws
      simp only [List.map_cons, List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at hws
      obtain ⟨hwa, hwl, hwi, hxv⟩ := hws
      have hmul : pval loc (.bin .mul len' (word l₃.size)) = UInt64.ofNat ((Slice.val x₁).length * l₃.size) := by
        simp only [pval, L.BinOp.eval, hwl, pval_word, UInt64.ofNat_mul]
        rfl
      refine ⟨off, hmul, hmul, hwa, hwi, hx₂, Nat.le_refl _, hi, htop,
        by rw [← List.length_map (f := pval loc), hxv]; exact hlen₅, ?_, htop, hel, by rw [hxv]; exact hr₅⟩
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
      (fun m offv wx we => we = [UInt64.ofNat (Slice.val x₁).length] ∧
          offv + (Slice.val x₁).length * l₃.size ≤ top m ∧
          (∀ (j : Nat) (hj : j < (Slice.val x₁).length),
            Rep (W₀.instW R C) m l₃ (targs.getD 0 .unit) (Slice.val x₁)[j]
              (heapWords m (offv + j * l₃.size) l₃.size)) ∧
          Rep (W₀.instW R C) m l₃ (targs.getD 0 .unit) x₃ wx)
      (fun m m' offv wx we hm ⟨hwe, htop, hel, hx⟩ => ⟨hwe, Nat.le_trans htop hm.le_top,
        fun j hj => by
          have : (j + 1) * l₃.size ≤ (Slice.val x₁).length * l₃.size := Nat.mul_le_mul_right _ hj
          rw [Nat.succ_mul] at this
          rw [heapWords_ext hm (by omega)]
          exact Rep_mono (instW_mono W₀ hW R C) hm (hel j hj), Rep_mono (instW_mono W₀ hW R C) hm hx⟩)
      hfacts halloc
    refine ⟨Nb, fun s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, off, offv, wx, we, hws, hoff, ⟨rfl, htopv, hel, hrx⟩, hidxw, hothers⟩ :=
      hrun' s₀ hc hfree
    refine ⟨s₁, hrun₁, hfr₁, ?_⟩
    rw [hws]
    refine (Rep_transport W₀ R C (α' := Ty.slice (targs.getD 0 .unit))
      hpτ hpT hout r _ ((cast_heq _ r).symm.trans (heq_of_eq hrv)) s₁.mem _ _).mpr ?_
    exact Rep_set_slice (W₀.instW R C) s₁.mem l₃ (targs.getD 0 .unit) x₁ x₂ offv hel x₃ off hoff
      (by rw [hidxw]; exact hrx) hothers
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
    have hfacts : ∀ m loc, RelEnv W₀ R C [.slice l₃, l₃]
        (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim .vecPush)).inputs) xs' env m
          (as.vals.map (pval loc)) → ∃ offv,
        pval loc (.bin .mul (.bin .add len' (word 1)) (word l₃.size)) =
          UInt64.ofNat (((alloc.vec.Vec.val x₁).length + 1) * l₃.size) ∧
        pval loc (.bin .mul len' (word l₃.size)) = UInt64.ofNat ((alloc.vec.Vec.val x₁).length * l₃.size) ∧
        pval loc a' = UInt64.ofNat offv ∧ pval loc len' = UInt64.ofNat (alloc.vec.Vec.val x₁).length ∧
        (alloc.vec.Vec.val x₁).length < 2 ^ 64 ∧
        (alloc.vec.Vec.val x₁).length ≤ (alloc.vec.Vec.val x₁).length + 1 ∧
        (alloc.vec.Vec.val x₁).length < (alloc.vec.Vec.val x₁).length + 1 ∧
        offv + (alloc.vec.Vec.val x₁).length * l₃.size ≤ top m ∧ xv.length = l₃.size ∧
        (fun m offv wx we => we = [UInt64.ofNat ((alloc.vec.Vec.val x₁).length + 1)] ∧
          offv + (alloc.vec.Vec.val x₁).length * l₃.size ≤ top m ∧
          (∀ (j : Nat) (hj : j < (alloc.vec.Vec.val x₁).length),
            Rep (W₀.instW R C) m l₃ (targs.getD 0 .unit) (alloc.vec.Vec.val x₁)[j]
              (heapWords m (offv + j * l₃.size) l₃.size)) ∧
          Rep (W₀.instW R C) m l₃ (targs.getD 0 .unit) x₂ wx) m offv (xv.map (pval loc))
          ([L.Expr.bin .add len' (word 1)].map (pval loc)) := by
      intro m loc hw
      simp only [RelEnv] at hw
      rw [hxe] at hw
      obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, hr₄, rfl⟩, hws⟩ : ∃ w₁ w₂,
          Rep (W₀.instW R C) m (.slice l₃) (Ty.adt (.builtin .vec) [targs.getD 0 .unit] []) x₁ w₁ ∧
          (∃ w₃ w₄, Rep (W₀.instW R C) m l₃ (targs.getD 0 .unit) x₂ w₃ ∧ w₄ = [] ∧ w₂ = w₃ ++ w₄) ∧
          as.vals.map (pval loc) = w₁ ++ w₂ := hw
      subst hr₄
      obtain ⟨off, rfl, htop, hel⟩ := Eq.mp (Rep_vec (W₀.instW R C) m w₁ l₃ (targs.getD 0 .unit) x₁) hr₁
      have hlen₃ := rep_len W₀ R C hres hpT hlT hr₃
      rw [hvals] at hws
      simp only [List.map_cons, List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at hws
      obtain ⟨hwa, hwl, hxv⟩ := hws
      have hadd : pval loc (.bin .add len' (word 1)) = UInt64.ofNat ((alloc.vec.Vec.val x₁).length + 1) := by
        simp only [pval, L.BinOp.eval, hwl, pval_word, UInt64.ofNat_add]
        rfl
      refine ⟨off, ?_, ?_, hwa, hwl, hL, Nat.le_succ _, Nat.lt_succ_self _, htop,
        by rw [← List.length_map (f := pval loc), hxv]; exact hlen₃, ?_, htop, hel, by rw [hxv]; exact hr₃⟩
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
      (fun m offv wx we => we = [UInt64.ofNat ((alloc.vec.Vec.val x₁).length + 1)] ∧
          offv + (alloc.vec.Vec.val x₁).length * l₃.size ≤ top m ∧
          (∀ (j : Nat) (hj : j < (alloc.vec.Vec.val x₁).length),
            Rep (W₀.instW R C) m l₃ (targs.getD 0 .unit) (alloc.vec.Vec.val x₁)[j]
              (heapWords m (offv + j * l₃.size) l₃.size)) ∧
          Rep (W₀.instW R C) m l₃ (targs.getD 0 .unit) x₂ wx)
      (fun m m' offv wx we hm ⟨hwe, htop, hel, hx⟩ => ⟨hwe, Nat.le_trans htop hm.le_top,
        fun j hj => by
          have : (j + 1) * l₃.size ≤ (alloc.vec.Vec.val x₁).length * l₃.size := Nat.mul_le_mul_right _ hj
          rw [Nat.succ_mul] at this
          rw [heapWords_ext hm (by omega)]
          exact Rep_mono (instW_mono W₀ hW R C) hm (hel j hj), Rep_mono (instW_mono W₀ hW R C) hm hx⟩)
      hfacts halloc
    refine ⟨Nb, fun s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, off, offv, wx, we, hws, hoff, ⟨rfl, htopv, hel, hrx⟩, hidxw, hothers⟩ :=
      hrun' s₀ hc hfree
    refine ⟨s₁, hrun₁, hfr₁, ?_⟩
    rw [hws]
    refine (Rep_transport W₀ R C (α' := Ty.adt (.builtin .vec) [targs.getD 0 .unit] [])
      hpτ (by simp only [Ty.plain, Ty.plainB, Tys.plainB, Bool.and_true]; exact hpT) hout r (cast hτT r)
      (cast_heq hτT r).symm s₁.mem _ _).mpr ?_
    exact Rep_vec_push (W₀.instW R C) s₁.mem l₃ (targs.getD 0 .unit) x₁ _ x₂ hrv offv hel off hoff
      ((congrArg (Rep (W₀.instW R C) s₁.mem l₃ (targs.getD 0 .unit) x₂) hidxw).mpr hrx)
      (fun j hj => hothers j hj (Nat.ne_of_lt hj))
  case rangeNextUsize =>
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
        (substs R C (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim .rangeNextUsize)).inputs)) =
        .ok [.adt false [[.word, .word]]] := rfl
    rw [hls₀'] at hls₀; cases hls₀
    simp only [FunRef.sig, FunRef.def, Prim.def, subst, substs, List.map_nil, Ty.result.injEq] at hout
    have hlout : layoutAt (layoutF (maxDepth - 1)) (Ty.tuple [Ty.adt (N := N) (.builtin .option) [.scalar (.u .Usize)] [],
        .adt (.builtin .range) [.scalar (.u .Usize)] []]) =
        .ok (.tuple [.adt true [[], [.word]], .adt false [[.word, .word]]]) := rfl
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
    refine ⟨NA, fun s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA s₀ hc hfree
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, hr₂, hws⟩ : ∃ w₁ w₂, Rep (W₀.instW R C) s₁.mem (.adt false [[.word, .word]])
        (Ty.adt (.builtin .range) [.scalar (.u .Usize)] []) x₁ w₁ ∧ w₂ = [] ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₂
    have hr₁' := (Rep_range_usize hplat (W₀.instW R C) s₁.mem x₁ w₁).mp hr₁
    subst hr₁'
    rw [hvals] at hws
    simp only [List.map_cons, List.map_nil, List.append_nil, List.cons.injEq, and_true] at hws
    obtain ⟨hws, hwe⟩ := hws
    -- the model
    have happ := fnApply1 (denote_subst _ targs cargs (Ty.adt (.builtin .range) [.scalar (.u .Usize)] []))
      (T := (Ty.result (.tuple [.adt (.builtin .option) [.scalar (.u .Usize)] [],
        .adt (.builtin .range) [.scalar (.u .Usize)] []]) : Ty N).denote (Ty.argEnv (W₀.instW R C).env targs cargs))
      (FunRef.impl (N := N) (F := F) (.prim .rangeNextUsize) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys x₁ hys
    have hτT : τ.denote (W₀.instW R C).env = (Option Usize × core.ops.range.Range Usize) :=
      denote_eq_of_subst W₀ R C (α' := Ty.tuple [.adt (.builtin .option) [.scalar (.u .Usize)] [],
        .adt (.builtin .range) [.scalar (.u .Usize)] []]) hout
    have hnext := ofResult_heq hτT _ _ (hcall.trans happ) r hr
    generalize hrr : cast hτT r = rr at hnext
    obtain ⟨o, r'⟩ := rr
    have hx₁s := x₁.start.hBounds
    have hx₁e := x₁.end.hBounds
    simp only [UScalarTy.Usize_numBits_eq, hplat] at hx₁s hx₁e
    -- the conditional
    have hcv : cval s₁.loc (.cmp .ult s' e') = decide (x₁.start.val < x₁.end.val) := by
      simp only [cval, hws, hwe, L.Cmp.eval, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' hx₁s,
        UInt64.toNat_ofNat_of_lt' hx₁e]
    have hfrs : ∀ (loc : L.Locals), (∀ y, y ∉ ls → loc y = s₁.loc y) → ∀ e ∈ [s', e'], pval loc e = pval s₁.loc e :=
      fun loc hloc e he => pval_frame ctx st.next as.st.next s₁.loc loc
        (fun ls' hls' x hx => hloc x (fun hxl => by
          have := hctxb ls' hls' x hx; have := (hrange x hxl).1; have := hsA.1; omega))
        (fun x _ hx2 => hloc x (fun hxl => by have := (hrange x hxl).1; omega)) e (hrA e (by simpa using he))
    have hn := range_next_ok x₁ o r' hnext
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
      refine (Rep_transport W₀ R C (α' := Ty.tuple [.adt (.builtin .option) [.scalar (.u .Usize)] [],
        .adt (.builtin .range) [.scalar (.u .Usize)] []]) hpτ rfl hout r (some x₁.start, r') hr' s₁.mem _ _).mpr ?_
      rw [Rep_tuple, RepTuple_cons]
      refine ⟨[1, UInt64.ofNat x₁.start.val], [UInt64.ofNat r'.start.val, UInt64.ofNat r'.end.val],
        (Rep_option_usize hplat _ _ _ _).mpr rfl, ?_, ?_⟩
      · rw [RepTuple_one]; exact (Rep_range_usize hplat _ _ _ _).mpr rfl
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
      refine (Rep_transport W₀ R C (α' := Ty.tuple [.adt (.builtin .option) [.scalar (.u .Usize)] [],
        .adt (.builtin .range) [.scalar (.u .Usize)] []]) hpτ rfl hout r (none, r') hr' s₁.mem _ _).mpr ?_
      rw [Rep_tuple, RepTuple_cons]
      refine ⟨[0, 0], [UInt64.ofNat r'.start.val, UInt64.ofNat r'.end.val],
        (Rep_option_usize hplat _ _ _ _).mpr rfl, ?_, ?_⟩
      · rw [RepTuple_one]; exact (Rep_range_usize hplat _ _ _ _).mpr rfl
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
    refine ⟨NA, fun s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA s₀ hc hfree
    refine ⟨s₁, hrun₁, hfr₁, ?_⟩
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, hr₂, hws⟩ : ∃ w₁ w₂, Rep (W₀.instW R C) s₁.mem (.slice le) (Ty.slice (targs.getD 0 .unit))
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
    refine (Rep_transport W₀ R C (α' := Ty.adt (.builtin .sliceIter) [targs.getD 0 .unit] []) hpτ hpI hout r
      ⟨x₁, 0⟩ ((cast_heq hτT r).symm.trans (heq_of_eq hrv)) s₁.mem _ _).mpr ?_
    have e2 : [s', len', word 0].map (pval s₁.loc) = w₁ ++ [UInt64.ofNat 0] := by
      rw [← hws]; simp [pval_word]
    rw [e2]
    exact Rep_slice_iter _ s₁.mem le (targs.getD 0 .unit) x₁ 0 (Nat.zero_le _) w₁ hr₁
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
    refine ⟨NA, fun s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA s₀ hc hfree
    refine ⟨s₁, hrun₁, hfr₁, ?_⟩
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, hr₂, hws⟩ : ∃ w₁ w₂, Rep (W₀.instW R C) s₁.mem (.slice le) (Ty.slice (targs.getD 0 .unit))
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
    refine (Rep_transport W₀ R C (α' := Ty.adt (.builtin .sliceIter) [targs.getD 0 .unit] []) hpτ hpI hout r
      ⟨x₁, 0⟩ ((cast_heq hτT r).symm.trans (heq_of_eq hrv)) s₁.mem _ _).mpr ?_
    have e2 : [s', len', word 0].map (pval s₁.loc) = w₁ ++ [UInt64.ofNat 0] := by
      rw [← hws]; simp [pval_word]
    rw [e2]
    exact Rep_slice_iter _ s₁.mem le (targs.getD 0 .unit) x₁ 0 (Nat.zero_le _) w₁ hr₁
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
    refine ⟨NA, fun s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA s₀ hc hfree
    refine ⟨s₁, hrun₁, hfr₁, ?_⟩
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, hr₂, hws⟩ : ∃ w₁ w₂,
        Rep (W₀.instW R C) s₁.mem (.block le nn) (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _))))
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
      (cargs.getD 0 (.lit 0 (Nat.zero_le _))) x₁ w₁ hr₁ sv hsv
    refine (Rep_transport W₀ R C (α' := Ty.adt (.builtin .sliceIter) [targs.getD 0 .unit] []) hpτ hpI hout r
      ⟨sv, 0⟩ ((cast_heq hτT r).symm.trans (heq_of_eq hrv)) s₁.mem _ _).mpr ?_
    have e2 : [a', word nn, word 0].map (pval s₁.loc) = [UInt64.ofNat off, UInt64.ofNat nn] ++ [UInt64.ofNat 0] := by
      simp only [List.map_cons, List.map_nil, pval_word] at hws ⊢
      rw [List.cons.injEq] at hws
      rw [hws.1]; rfl
    rw [e2]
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
    refine ⟨NA, fun s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA s₀ hc hfree
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, hr₂', hws⟩ : ∃ w₁ w₂, Rep (W₀.instW R C) s₁.mem (.iter le₀)
        (Ty.adt (.builtin .sliceIter) [targs.getD 0 .unit] []) x₁ w₁ ∧ w₂ = [] ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₂'
    rw [List.append_nil, hvals] at hws
    have hr₁s := (Rep_iter_slice _ s₁.mem w₁ le₀ (targs.getD 0 .unit) x₁).mp hr₁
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
      refine (Rep_transport W₀ R C (α' := Ty.tuple [.adt (.builtin .option) [targs.getD 0 .unit] [],
        .adt (.builtin .sliceIter) [targs.getD 0 .unit] []]) hpτ hpI hout r _ hr' s₃.mem _ _).mpr ?_
      rw [Rep_tuple, RepTuple_cons]
      refine ⟨1 :: heapWords s₁.mem (off + core.slice.iter.Iter.i x₁ * le₀.size) le₀.size,
        [UInt64.ofNat off, UInt64.ofNat (Slice.val (core.slice.iter.Iter.slice x₁)).length,
          UInt64.ofNat (core.slice.iter.Iter.i x₁ + 1)], ?_, ?_, ?_⟩
      · exact (Rep_option_some _ _ le₀ _ _ _).mpr ⟨_, by rw [hm₃, hm₂]; exact hel _ hlt, rfl⟩
      · rw [RepTuple_one]
        exact Rep_slice_iter _ s₃.mem le₀ (targs.getD 0 .unit) (core.slice.iter.Iter.slice x₁)
          (core.slice.iter.Iter.i x₁ + 1) hlt _ (by rw [hm₃, hm₂]; exact hsl)
      · have e : ((L.Expr.var as.st.next :: vars (fresh { as.st with next := as.st.next + 1 } le₀.size).1) ++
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
      refine (Rep_transport W₀ R C (α' := Ty.tuple [.adt (.builtin .option) [targs.getD 0 .unit] [],
        .adt (.builtin .sliceIter) [targs.getD 0 .unit] []]) hpτ hpI hout r _ hr' s₂.mem _ _).mpr ?_
      rw [Rep_tuple, RepTuple_cons]
      refine ⟨0 :: zeros le₀.size, [UInt64.ofNat off, UInt64.ofNat (Slice.val (core.slice.iter.Iter.slice x₁)).length,
          UInt64.ofNat (core.slice.iter.Iter.i x₁)], (Rep_option_none _ _ le₀ _ _).mpr rfl, ?_, ?_⟩
      · rw [RepTuple_one, hm₂]
        exact hr₁
      · have e : ((L.Expr.var as.st.next :: vars (fresh { as.st with next := as.st.next + 1 } le₀.size).1) ++
            vars lso).map (pval s₂.loc) =
            ((as.st.next :: (fresh { as.st with next := as.st.next + 1 } le₀.size).1) ++ lso).map s₂.loc := by
          simp only [vars, List.map_append, List.map_cons, List.map_map]; rfl
        rw [e, hmap₂]
        simp [pval_word, hwa, hwl, hwi, zeros, List.map_replicate]
        rfl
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
    refine ⟨NA, fun s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA s₀ hc hfree
    refine ⟨s₁, hrun₁, hfr₁, ?_⟩
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, hr₂, hws⟩ : ∃ w₁ w₂, Rep (W₀.instW R C) s₁.mem (.adt false [[.word, .word]])
        (Ty.adt (.builtin .range) [.scalar (.u .Usize)] []) x₁ w₁ ∧ w₂ = [] ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₂
    have hr₁' := (Rep_range_usize hplat (W₀.instW R C) s₁.mem x₁ w₁).mp hr₁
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
    refine ⟨NA, fun s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA s₀ hc hfree
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, hr₂, hws⟩ : ∃ w₁ w₂, Rep (W₀.instW R C) s₁.mem (.adt false [[.adt false [[.word, .word]]]])
        (Ty.adt (.builtin .rev) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []) x₁ w₁ ∧ w₂ = [] ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw₁
    subst hr₂
    have hr₁' := (Rep_rev_range_usize hplat (W₀.instW R C) s₁.mem x₁ w₁).mp hr₁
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
      refine (Rep_transport W₀ R C (α' := Ty.tuple [.adt (.builtin .option) [.scalar (.u .Usize)] [],
        .adt (.builtin .rev) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []]) hpτ rfl hout r (none, r') hr'
        s₁.mem _ _).mpr ?_
      rw [Rep_tuple, RepTuple_cons]
      refine ⟨[0, 0], [UInt64.ofNat r'.iter.start.val, UInt64.ofNat r'.iter.end.val],
        (Rep_option_usize hplat _ _ _ _).mpr rfl, ?_, ?_⟩
      · rw [RepTuple_one]; exact (Rep_rev_range_usize hplat _ _ _ _).mpr rfl
      · simp only [List.map_cons, List.map_nil, pval_word, hws, hwe, List.cons_append, List.nil_append]
        rfl

/-! ### The borrows -/

include hW in
/-- A borrow: the arguments, the statements reading the element and keeping the container
(their words representing the borrowed pair), then the continuation on the bound pattern -/
theorem borrow_finish {n : Nat} (ihs : StmtP (F := F) (G := G) W₀ R C prog n) {st : St N}
    (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next)
    {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)} {α τ : Ty N} {Δ : List (Ty N)}
    (hdp : ∀ ls, d = .locals ls → τ.plain) (p : Pat N α Δ)
    (k : Stmt N F G (W₀.instW R C).env (Δ ++ Γ) (.result τ)) (hsz : sizeOf k ≤ n) (hstd : k.std)
    (hcal : k.callees W₀ R C prog) (hpα : α.plain) {lα : Layout} (hlα : layout st.resolve α = .ok lα)
    {as : Val N} {P : WRel W₀ R C Γ} (hA : ExprRes W₀ R C prog st ctx as P)
    (sl : List L.Stmt) (ls : List Nat) (st₃ : St N) (hst₃ : StOK as.st st₃)
    (hls : ∀ x ∈ ls, as.st.next ≤ x ∧ x < st₃.next)
    {vs : List (List Nat)} (hvs : bindPat st₃.resolve p ls = .ok vs)
    {sk : List L.Stmt} {st' : St N} (hk : stmt st₃ (vs ++ ctx) d k = .ok (sk, st'))
    (hl : layout st.resolve (Ty.result τ).value = .ok l)
    (model : Env N (W₀.instW R C).env Γ → Option (α.denote (W₀.instW R C).env))
    (hwords : ∀ env xr, model env = some xr → ∀ (s₁ : L.St), ArenaOK s₁.mem →
      P env s₁.mem (as.vals.map (pval s₁.loc)) →
      ∃ s₂, RunsTo prog sl s₁ .normal s₂ ∧ s₂.mem = s₁.mem ∧ (∀ y, y ∉ ls → s₂.loc y = s₁.loc y) ∧
        Rep (W₀.instW R C) s₂.mem lα α xr (ls.map s₂.loc)) :
    StmtRes W₀ R C prog st ctx d (as.stmts ++ sl ++ sk) st' l
      (fun env => (model env).bind (fun x => k.execU ((p.bindEnv x).append env))) := by
  obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
  have hst₃' := hsA.trans hst₃
  have hvsl := (bindPat_length st₃.resolve).1 p ls vs hvs
  have hvs_below : ∀ ls' ∈ vs, ∀ x ∈ ls', st.next ≤ x ∧ x < st₃.next := fun ls' hls' x hx => by
    have hm := (bindPat_mem st₃.resolve).1 p ls vs hvs ls' hls' x hx
    exact ⟨Nat.le_trans hsA.1 (hls x hm).1, (hls x hm).2⟩
  have hK := ihs st₃ (hst₃'.res hres) (hst₃'.resC hresC) (vs ++ ctx)
    (CtxBelow.append (fun ls' hls' x hx => (hvs_below ls' hls' x hx).2) (hctxb.mono hst₃'.1))
    d l ((hd.append (fun ls' hls' x hx => (hvs_below ls' hls' x hx).1)).mono hst₃'.1) k hsz hdp hstd hcal sk st' hk
    (by rw [hst₃'.2.1]; exact hl)
  refine ⟨hst₃'.trans hK.1, fun env v hv => ?_⟩
  obtain ⟨xr, hxr, hkx⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨NK, hK'⟩ := hK.2 _ v hkx
  obtain ⟨NA, hrunA⟩ := hrunA env
  refine ⟨NA + NK, fun s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA s₀ hc (by omega)
  obtain ⟨s₂, hrun₂, hm₂, hout₂, hrep₂⟩ := hwords env xr hxr s₁ hfr₁.1.ok hw₁
  have hfr₂ : Frame st.next NA s₀ s₂ := ⟨hm₂ ▸ hfr₁.1, hm₂ ▸ hfr₁.2.1, fun y hy =>
    (hout₂ y (fun hyl => by have := (hls y hyl).1; have := hsA.1; omega)).trans (hfr₁.2.2 y hy)⟩
  have hc₂ : CtxRel (W₀.instW R C) st₃.resolve (vs ++ ctx) ((p.bindEnv xr).append env) s₂ := by
    refine CtxRel_append vs ctx _ _ hvsl ?_ ?_
    · exact (bindPat_ctx W₀ R C (hst₃'.res hres)).1 p ls vs hvs hpα lα (by rw [hst₃'.2.1]; exact hlα) xr s₂
        hfr₂.1.ok hrep₂
    · rw [hst₃'.2.1]; exact CtxRel_frame W₀ R C hW hctxb hfr₂ hc
  exact DestResW.after prog (RunsTo.append hrun₁ hrun₂) hfr₂
    (DestResW.mono prog hst₃'.1 (hK' s₂ hc₂ (by have := hfr₂.free_le; omega)))

include hplat hW hal in
theorem borrow_case {n : Nat} (ihs : StmtP (F := F) (G := G) W₀ R C prog n) {st : St N}
    (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next)
    {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)} {α τ : Ty N} {Δ : List (Ty N)}
    (hdp : ∀ ls, d = .locals ls → τ.plain) (m : MutIndex) (targs : List (Ty N)) (cargs : List CArg)
    (inputs : List (Ty N)) (h₁ : _) (h₂ : _) (args : IExprs N F G (W₀.instW R C).env Γ inputs) (p : Pat N α Δ)
    (k : Stmt N F G (W₀.instW R C).env (Δ ++ Γ) (.result τ)) (hsz : sizeOf k ≤ n)
    (hstd : args.std ∧ k.std) (hcal : args.callees W₀ R C prog ∧ k.callees W₀ R C prog)
    (ss : List L.Stmt) (st' : St N)
    (h : stmt st ctx d (.borrow m targs cargs inputs h₁ h₂ args p k) = .ok (ss, st'))
    (hl : layout st.resolve (Ty.result τ).value = .ok l) :
    StmtRes W₀ R C prog st ctx d ss st' l (Stmt.borrow m targs cargs inputs h₁ h₂ args p k).execU := by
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
  have hA₀ := (expr_correct_aux W₀ R C prog hW hal hplat (sizeOf args)).2.1 st hres hresC ctx hctxb args
    (Nat.le_refl _) hstd.1 hcal.1 as has ls₀ (by rw [substs_eq_map]; exact hls₀)
  have hA := ExprRes.congr W₀ R C prog hA₀ (fun env m loc hw =>
    (RepEnv_transport W₀ R C _ _ ls₀ _ _ hplin hplsub hins' (hxs' env) m _).mp hw)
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
    obtain ⟨sk, st''⟩ := r'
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
    refine borrow_finish W₀ R C prog hW ihs hres hresC hctxb hd hdp p k hsz hstd.2 hcal.2 hpα hlα hA _ _ _
      (StOK.trans ⟨by omega, hr₄, hrC₄⟩ ⟨by omega, hr₃, hrC₃⟩)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨(hrange₁ x hx).1, by have := (hrange₁ x hx).2; omega⟩
        · exact ⟨by have := (hrange₂ x hx).1; omega, by rw [hn₃]; exact (hrange₂ x hx).2⟩)
      hvs hk hl _ (fun env xr hxr s₁ hok hw => ?_)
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
        Rep (W₀.instW R C) s₁.mem (.block le₀ nn)
          (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))) x₁ w₁ ∧
        (∃ w₃ w₄, Rep (W₀.instW R C) s₁.mem .word (Ty.scalar (.u .Usize)) x₂ w₃ ∧ w₄ = [] ∧ w₂ = w₃ ++ w₄) ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw
    subst hr₄
    have hr₁c := hr₁
    obtain ⟨off, rfl, hlenx, htop, hel⟩ := Eq.mp (Rep_block (W₀.instW R C) s₁.mem w₁ le₀ nn (targs.getD 0 .unit)
      (cargs.getD 0 (.lit 0 (Nat.zero_le _))) x₁) hr₁
    have hr₃' := Eq.mp (Rep_scalar (W₀.instW R C) s₁.mem w₃ (.u .Usize) x₂) hr₃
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
    refine ⟨s₂, RunsTo.append hrun' hrun₂, by rw [hm₂, hm'], fun y hy => ?_, ?_⟩
    · rw [hout₂ y (fun h => hy (List.mem_append_right _ h)), hloc' y (fun h => hy (List.mem_append_left _ h))]
    rw [List.map_append, hmap₂, hvs₁, hm₂, hm']
    have hel₂ : (fresh as.st le₀.size).1.map s₂.loc = (fresh as.st le₀.size).1.map s'.loc :=
      List.map_congr_left (fun y hy => hout₂ y (fun h => by
        have := (hrange₁ y hy).2; have := (hrange₂ y h).1; omega))
    rw [hel₂, hmap']
    refine (Rep_transport W₀ R C (α' := Ty.tuple [targs.getD 0 .unit, .arrow (targs.getD 0 .unit)
      (.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _))))]) hpα
      (by simp [Ty.plain, Ty.plainB, Tys.plainB] at hpT ⊢; exact hpT) hout' xr _
      ((cast_heq hτα xr).symm.trans (heq_of_eq hpair)) s₁.mem _ _).mpr ?_
    refine Eq.mpr (Rep_tuple (W₀.instW R C) s₁.mem _ [le₀, .setter (.block le₀ nn)] _ _) ?_
    refine Eq.mpr (RepTuple_cons (W₀.instW R C) s₁.mem _ le₀ [.setter (.block le₀ nn)] _ _ [] _) ?_
    refine ⟨_, [UInt64.ofNat off, UInt64.ofNat y₂.val], hel y₂.val hi, ?_, rfl⟩
    refine Eq.mpr (RepTuple_one (W₀.instW R C) s₁.mem _ _ _ _) ?_
    refine Eq.mpr (Rep_setter_array (W₀.instW R C) s₁.mem _ _ _ _ _ _) ?_
    exact ⟨x₁, y₂, [UInt64.ofNat off], HEq.rfl, hi, hr₁c, rfl⟩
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
    obtain ⟨sk, st''⟩ := r'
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
    refine borrow_finish W₀ R C prog hW ihs hres hresC hctxb hd hdp p k hsz hstd.2 hcal.2 hpα hlα hA _ _ _
      (StOK.trans ⟨by omega, hr₄, hrC₄⟩ ⟨by omega, hr₃, hrC₃⟩)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨(hrange₁ x hx).1, by have := (hrange₁ x hx).2; omega⟩
        · exact ⟨by have := (hrange₂ x hx).1; omega, by rw [hn₃]; exact (hrange₂ x hx).2⟩)
      hvs hk hl _ (fun env xr hxr s₁ hok hw => ?_)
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
        Rep (W₀.instW R C) s₁.mem (.slice le₀) (Ty.slice (targs.getD 0 .unit)) x₁ w₁ ∧
        (∃ w₃ w₄, Rep (W₀.instW R C) s₁.mem .word (Ty.scalar (.u .Usize)) x₂ w₃ ∧ w₄ = [] ∧ w₂ = w₃ ++ w₄) ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw
    subst hr₄
    have hr₁c := hr₁
    obtain ⟨off, rfl, htop, hel⟩ := Eq.mp (Rep_slice (W₀.instW R C) s₁.mem w₁ le₀ (targs.getD 0 .unit) x₁) hr₁
    have hr₃' := Eq.mp (Rep_scalar (W₀.instW R C) s₁.mem w₃ (.u .Usize) x₂) hr₃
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
    refine ⟨s₂, RunsTo.append hrun' hrun₂, by rw [hm₂, hm'], fun y hy => ?_, ?_⟩
    · rw [hout₂ y (fun h => hy (List.mem_append_right _ h)), hloc' y (fun h => hy (List.mem_append_left _ h))]
    rw [List.map_append, hmap₂, hvs₁, hm₂, hm']
    have hel₂ : (fresh as.st le₀.size).1.map s₂.loc = (fresh as.st le₀.size).1.map s'.loc :=
      List.map_congr_left (fun y hy => hout₂ y (fun h => by
        have := (hrange₁ y hy).2; have := (hrange₂ y h).1; omega))
    rw [hel₂, hmap']
    refine (Rep_transport W₀ R C (α' := Ty.tuple [targs.getD 0 .unit, .arrow (targs.getD 0 .unit)
      (Ty.slice (targs.getD 0 .unit))]) hpα
      (by simp [Ty.plain, Ty.plainB, Tys.plainB] at hpT ⊢; exact hpT) hout' xr _
      ((cast_heq hτα xr).symm.trans (heq_of_eq hpair)) s₁.mem _ _).mpr ?_
    refine Eq.mpr (Rep_tuple (W₀.instW R C) s₁.mem _ [le₀, .setter (.slice le₀)] _ _) ?_
    refine Eq.mpr (RepTuple_cons (W₀.instW R C) s₁.mem _ le₀ [.setter (.slice le₀)] _ _ [] _) ?_
    refine ⟨_, [UInt64.ofNat off, UInt64.ofNat (Slice.val x₁).length, UInt64.ofNat y₂.val], hel y₂.val hi, ?_, rfl⟩
    refine Eq.mpr (RepTuple_one (W₀.instW R C) s₁.mem _ _ _ _) ?_
    refine Eq.mpr (Rep_setter_slice (W₀.instW R C) s₁.mem _ _ _ _ _) ?_
    exact ⟨x₁, y₂, [UInt64.ofNat off, UInt64.ofNat (Slice.val x₁).length], HEq.rfl, hi, hr₁c, rfl⟩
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
    obtain ⟨sk, st''⟩ := r'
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
    refine borrow_finish W₀ R C prog hW ihs hres hresC hctxb hd hdp p k hsz hstd.2 hcal.2 hpα hlα hA _ _ _
      (StOK.trans ⟨by omega, hr₄, hrC₄⟩ ⟨by omega, hr₃, hrC₃⟩)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨(hrange₁ x hx).1, by have := (hrange₁ x hx).2; omega⟩
        · exact ⟨by have := (hrange₂ x hx).1; omega, by rw [hn₃]; exact (hrange₂ x hx).2⟩)
      hvs hk hl _ (fun env xr hxr s₁ hok hw => ?_)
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
        Rep (W₀.instW R C) s₁.mem (.slice le₀) (Ty.adt (.builtin .vec) [targs.getD 0 .unit] []) x₁ w₁ ∧
        (∃ w₃ w₄, Rep (W₀.instW R C) s₁.mem .word (Ty.scalar (.u .Usize)) x₂ w₃ ∧ w₄ = [] ∧ w₂ = w₃ ++ w₄) ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw
    subst hr₄
    have hr₁c := hr₁
    obtain ⟨off, rfl, htop, hel⟩ := Eq.mp (Rep_vec (W₀.instW R C) s₁.mem w₁ le₀ (targs.getD 0 .unit) x₁) hr₁
    have hr₃' := Eq.mp (Rep_scalar (W₀.instW R C) s₁.mem w₃ (.u .Usize) x₂) hr₃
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
    refine ⟨s₂, RunsTo.append hrun' hrun₂, by rw [hm₂, hm'], fun y hy => ?_, ?_⟩
    · rw [hout₂ y (fun h => hy (List.mem_append_right _ h)), hloc' y (fun h => hy (List.mem_append_left _ h))]
    rw [List.map_append, hmap₂, hvs₁, hm₂, hm']
    have hel₂ : (fresh as.st le₀.size).1.map s₂.loc = (fresh as.st le₀.size).1.map s'.loc :=
      List.map_congr_left (fun y hy => hout₂ y (fun h => by
        have := (hrange₁ y hy).2; have := (hrange₂ y h).1; omega))
    rw [hel₂, hmap']
    refine (Rep_transport W₀ R C (α' := Ty.tuple [targs.getD 0 .unit, .arrow (targs.getD 0 .unit)
      (Ty.adt (.builtin .vec) [targs.getD 0 .unit] [])]) hpα
      (by simp [Ty.plain, Ty.plainB, Tys.plainB] at hpT ⊢; exact hpT) hout' xr _
      ((cast_heq hτα xr).symm.trans (heq_of_eq hpair)) s₁.mem _ _).mpr ?_
    refine Eq.mpr (Rep_tuple (W₀.instW R C) s₁.mem _ [le₀, .setter (.slice le₀)] _ _) ?_
    refine Eq.mpr (RepTuple_cons (W₀.instW R C) s₁.mem _ le₀ [.setter (.slice le₀)] _ _ [] _) ?_
    refine ⟨_, [UInt64.ofNat off, UInt64.ofNat (alloc.vec.Vec.val x₁).length, UInt64.ofNat y₂.val], hel y₂.val hi, ?_, rfl⟩
    refine Eq.mpr (RepTuple_one (W₀.instW R C) s₁.mem _ _ _ _) ?_
    refine Eq.mpr (Rep_setter_vec (W₀.instW R C) s₁.mem _ _ _ _ _) ?_
    exact ⟨x₁, y₂, [UInt64.ofNat off, UInt64.ofNat (alloc.vec.Vec.val x₁).length], HEq.rfl, hi, hr₁c, rfl⟩
  case arraySlice =>
    split at h
    all_goals first | contradiction | (simp [throw, throwThe, MonadExceptOf.throw, Except.bind] at h; done) | skip
    rename_i a' _ hvals
    dsimp only at h
    generalize hmt : materialize as.st [a', word nn, a'] = mt at h
    obtain ⟨sc, cl, st₃⟩ := mt
    simp only [Pure.pure, Except.pure] at h
    split at h
    · cases h
    rename_i vs hvs
    split at h
    · cases h
    rename_i r' hk
    obtain ⟨sk, st''⟩ := r'
    cases h
    rw [materialize_eq] at hmt
    simp only [Prod.mk.injEq] at hmt
    obtain ⟨rfl, rfl, rfl⟩ := hmt
    have hfc := fresh_spec as.st [a', word nn, a'].length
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
    refine borrow_finish W₀ R C prog hW ihs hres hresC hctxb hd hdp p k hsz hstd.2 hcal.2 hpα hlα hA _ _ _
      ⟨by omega, hr₃, hrC₃⟩
      (fun x hx => ⟨(hrange₂ x hx).1, by rw [hn₃]; exact (hrange₂ x hx).2⟩)
      hvs hk hl _ (fun env xr hxr s₁ hok hw => ?_)
    obtain ⟨hsA, hpA, hrA, -⟩ := hA
    rw [hvals] at hpA hrA
    have hpa : pureE a' = true := by simpa using hpA
    have hys := hmodel env
    generalize hxe : xs' env = xe at hw hys
    cases xe with | cons x₁ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, hr₂, hws⟩ : ∃ w₁ w₂,
        Rep (W₀.instW R C) s₁.mem (.block le₀ nn)
          (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))) x₁ w₁ ∧ w₂ = [] ∧
        as.vals.map (pval s₁.loc) = w₁ ++ w₂ := hw
    subst hr₂
    obtain ⟨off, hw₁, hsl⟩ := Rep_to_slice (W₀.instW R C) s₁.mem le₀ nn (targs.getD 0 .unit)
      (cargs.getD 0 (.lit 0 (Nat.zero_le _))) x₁ w₁ hr₁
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
    obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog (fresh as.st [a', word nn, a'].length).1
      [a', word nn, a'] hlenc hndc (by simp [pureE_word, hpa]) s₁ (fun loc hloc e he => by
        have h1 : ∀ e, readsIn ctx st.next as.st.next e → pval loc e = pval s₁.loc e := fun e he' =>
          pval_frame ctx st.next as.st.next s₁.loc loc
            (fun ls' hls' x hx => hloc x (fun hxl => by
              have := hctxb ls' hls' x hx; have := (hrange₂ x hxl).1; have := hsA.1; omega))
            (fun x _ hx2 => hloc x (fun hxl => by have := (hrange₂ x hxl).1; omega)) e he'
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact h1 _ (hrA _ (by simp))
        · rfl
        · exact h1 _ (hrA _ (by simp)))
    refine ⟨s₂, hrun₂, hm₂, hout₂, ?_⟩
    rw [hmap₂, hm₂]
    simp only [List.map_cons, List.map_nil, pval_word, hws]
    refine (Rep_transport W₀ R C (α' := Ty.tuple [.slice (targs.getD 0 .unit), .arrow (.slice (targs.getD 0 .unit))
      (.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _))))]) hpα
      (by simp [Ty.plain, Ty.plainB, Tys.plainB] at hpT ⊢; exact hpT) hout' xr _
      ((cast_heq hτα xr).symm.trans (heq_of_eq hbor.symm)) s₁.mem _ _).mpr ?_
    refine Eq.mpr (Rep_tuple (W₀.instW R C) s₁.mem _ [.slice le₀, .back (.block le₀ nn)] _ _) ?_
    refine Eq.mpr (RepTuple_cons (W₀.instW R C) s₁.mem _ (.slice le₀) [.back (.block le₀ nn)] _ _ [] _) ?_
    refine ⟨_, [UInt64.ofNat off], hsl, ?_, rfl⟩
    refine Eq.mpr (RepTuple_one (W₀.instW R C) s₁.mem _ _ _ _) ?_
    refine Eq.mpr (Rep_back (W₀.instW R C) s₁.mem _ _ _ _ _ _) ?_
    exact ⟨x₁, HEq.rfl, hr₁⟩

/-! ### The cases -/

set_option maxHeartbeats 1000000 in
include hplat hW hal in
theorem stmt_correct_aux (hdiv : DivOK prog) : ∀ (n : Nat),
    StmtP (F := F) (G := G) W₀ R C prog n ∧ BranchesP (F := F) (G := G) W₀ R C prog n
  | 0 => by
    refine ⟨?_, ?_⟩
    · intro st _ _ ctx _ d l _ Γ τ s hn; cases s <;> simp at hn
    · intro st _ _ ctx _ d l ls _ _ Γ shape τ brs hn; cases brs <;> simp at hn
  | n + 1 => by
    obtain ⟨ihs, ihb⟩ := stmt_correct_aux hdiv n
    refine ⟨?_, ?_⟩
    · intro st hres hresC ctx hctxb d l hd Γ τ s hsz hdp hstd hcal ss st' h hl
      have hlen : ∀ ls, d = .locals ls → ∀ m x ws, Rep (W₀.instW R C) m l τ.value x ws → ws.length = l.size :=
        fun ls hls m x ws hr => rep_len W₀ R C hres (hdp ls hls) hl hr
      cases s with
      | pure e =>
          simp only [Stmt.std] at hstd
          simp only [Stmt.callees] at hcal
          simp only [stmt, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i hτ
            split at h
            · cases h
            · rename_i v hv
              simp only [Pure.pure, Except.pure] at h
              cases h
              have hA := expr_correct W₀ R C prog hW hal hplat st hres hresC ctx hctxb e hstd hcal v hv l
                (by cases τ <;> first | exact hl | simp [Ty.isResult] at hτ)
              refine StmtRes.ofExpr W₀ R C prog hd hA ?_ hlen
              intro env x m ws hx hw
              simp only [Stmt.execU] at hx
              cases τ <;> simp only [Ty.toValue, Option.some.injEq] at hx <;> (try simp [Ty.isResult] at hτ) <;>
                first | (subst hx; exact hw) | (rw [Subsingleton.elim x (e.denote env)]; exact hw)
      | ret e =>
          simp only [Stmt.std] at hstd
          simp only [Stmt.callees] at hcal
          simp only [stmt, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i v hv
            simp only [Pure.pure, Except.pure] at h
            cases h
            have hA := expr_correct W₀ R C prog hW hal hplat st hres hresC ctx hctxb e hstd hcal v hv l hl
            refine StmtRes.ofExpr W₀ R C prog hd hA ?_ hlen
            intro env x m ws hx hw
            simp only [Stmt.execU, Option.some.injEq] at hx
            subst hx; exact hw
      | fail τ' err =>
          simp only [stmt, Pure.pure, Except.pure] at h
          cases h
          exact ⟨StOK.refl _, fun env v hv => by simp [Stmt.execU] at hv⟩
      | letVal e p k =>
          rename_i α Δ
          simp only [Stmt.std] at hstd
          simp only [Stmt.callees] at hcal
          simp only [stmt, Bind.bind, Except.bind] at h
          split at h
          · cases h
          rename_i hpα'
          have hpα : α.plain := by simpa using hpα'
          split at h
          · cases h
          · rename_i nα hnα
            obtain ⟨lα, hlα, rfl⟩ := slots_ok st.resolve α nα hnα
            split at h
            · cases h
            · rename_i v hv
              have hA := expr_correct W₀ R C prog hW hal hplat st hres hresC ctx hctxb e hstd.1 hcal.1 v hv lα hlα
              rw [materialize_eq] at h
              generalize hf : fresh v.st v.vals.length = q at h
              obtain ⟨stl, st₁⟩ := q
              simp only at h
              have hf' := fresh_spec v.st v.vals.length
              rw [hf] at hf'; simp only at hf'
              obtain ⟨hnd, hlsl, hrange, hn₁, hr₁, hrC₁⟩ := hf'
              have hst₁ : StOK v.st st₁ := ⟨by omega, hr₁, hrC₁⟩
              have hst₁' := hA.1.trans hst₁
              split at h
              · cases h
              · rename_i vs hvs
                split at h
                · cases h
                · rename_i r hk
                  obtain ⟨sk, st₂⟩ := r
                  simp only [Pure.pure, Except.pure] at h
                  cases h
                  have hvsl := (bindPat_length st₁.resolve).1 p stl vs hvs
                  have hvs_below : ∀ ls' ∈ vs, ∀ x ∈ ls', st.next ≤ x ∧ x < st₁.next := fun ls' hls' x hx => by
                    have hm := (bindPat_mem st₁.resolve).1 p stl vs hvs ls' hls' x hx
                    exact ⟨Nat.le_trans hA.1.1 (hrange x hm).1, by rw [hn₁]; exact (hrange x hm).2⟩
                  have hK := ihs st₁ (hst₁'.res hres) (hst₁'.resC hresC) (vs ++ ctx)
                    (CtxBelow.append (fun ls' hls' x hx => (hvs_below ls' hls' x hx).2) (hctxb.mono hst₁'.1))
                    d l ((hd.append (fun ls' hls' x hx => (hvs_below ls' hls' x hx).1)).mono hst₁'.1) k
                    (by simp at hsz; omega) hdp hstd.2 hcal.2 sk st' hk (by rw [hst₁'.2.1]; exact hl)
                  refine ⟨hst₁'.trans hK.1, fun env x hx => ?_⟩
                  simp only [Stmt.execU] at hx
                  obtain ⟨NK, hK'⟩ := hK.2 _ x hx
                  obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
                  obtain ⟨NA, hrunA⟩ := hrunA env
                  refine ⟨NA + NK, fun s₀ hc hfree => ?_⟩
                  obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA s₀ hc (by omega)
                  -- the materialisation
                  obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog stl v.vals hlsl hnd hpA s₁
                    (fun loc hloc e' he' => pval_frame ctx _ _ s₁.loc loc
                      (fun ls' hls' x hx => hloc x (fun hxl => by
                        have := hctxb ls' hls' x hx; have := (hrange x hxl).1; have := hsA.1; omega))
                      (fun x _ hx2 => hloc x (fun hxl => by have := (hrange x hxl).1; omega)) e' (hrA e' he'))
                  have hfr₂ : Frame st.next NA s₀ s₂ := ⟨hm₂ ▸ hfr₁.1, hm₂ ▸ hfr₁.2.1, fun x hx =>
                    (hout₂ x (fun hxl => by have := (hrange x hxl).1; have := hsA.1; omega)).trans (hfr₁.2.2 x hx)⟩
                  have hc₂ : CtxRel (W₀.instW R C) st₁.resolve (vs ++ ctx)
                      ((p.bindEnv (e.denote env)).append env) s₂ := by
                    refine CtxRel_append vs ctx _ _ hvsl ?_ ?_
                    · refine (bindPat_ctx W₀ R C (hst₁'.res hres)).1 p stl vs hvs hpα lα (by rw [hst₁'.2.1]; exact hlα)
                        (e.denote env) s₂ hfr₂.1.ok ?_
                      rw [hmap₂, hm₂]; exact hw₁
                    · rw [hst₁'.2.1]
                      exact CtxRel_frame W₀ R C hW hctxb hfr₂ hc
                  exact DestResW.after prog (RunsTo.append hrun₁ hrun₂) hfr₂
                    (DestResW.mono prog hst₁'.1 (hK' s₂ hc₂ (by have := hfr₂.free_le; omega)))
      | letStmt s p k =>
          rename_i α Δ hα
          simp only [Stmt.std] at hstd
          simp only [Stmt.callees] at hcal
          simp only [stmt, Bind.bind, Except.bind] at h
          split at h
          · cases h
          rename_i hpα'
          have hpα : α.plain := by simpa using hpα'
          split at h
          · cases h
          · rename_i nα hnα
            obtain ⟨lα, hlα, rfl⟩ := slots_ok st.resolve α nα hnα
            generalize hf : fresh st lα.size = q at h
            obtain ⟨ls, st₁⟩ := q
            simp only at h
            have hf' := fresh_spec st lα.size
            rw [hf] at hf'; simp only at hf'
            obtain ⟨hnd, hlsl, hrange, hn₁, hr₁, hrC₁⟩ := hf'
            have hst₁ : StOK st st₁ := ⟨by omega, hr₁, hrC₁⟩
            split at h
            · cases h
            · rename_i r hs
              obtain ⟨ss₁, st₂⟩ := r
              have hdls : DestOK ctx st₁ lα (.locals ls) := ⟨hnd, hlsl, fun x hx =>
                ⟨by have := (hrange x hx).2; omega, fun ls' hls' hxl => by
                  have := hctxb ls' hls' x hxl; have := (hrange x hx).1; omega⟩⟩
              have hS := ihs st₁ (hst₁.res hres) (hst₁.resC hresC) ctx (hctxb.mono hst₁.1) (.locals ls) lα hdls s
                (by simp at hsz; omega) (fun _ _ => by rw [Ty.value_of_not_result hα]; exact hpα) hstd.1 hcal.1 ss₁
                st₂ hs (by rw [hst₁.2.1, Ty.value_of_not_result hα]; exact hlα)
              split at h
              · cases h
              · rename_i vs hvs
                split at h
                · cases h
                · rename_i r hk
                  obtain ⟨sk, st₃⟩ := r
                  simp only [Pure.pure, Except.pure] at h
                  cases h
                  have hst₂ := hst₁.trans hS.1
                  have hvsl := (bindPat_length st₂.resolve).1 p ls vs hvs
                  have hvs_below : ∀ ls' ∈ vs, ∀ x ∈ ls', st.next ≤ x ∧ x < st₁.next := fun ls' hls' x hx => by
                    have hm := (bindPat_mem st₂.resolve).1 p ls vs hvs ls' hls' x hx
                    exact ⟨(hrange x hm).1, by rw [hn₁]; exact (hrange x hm).2⟩
                  have hK := ihs st₂ (hst₂.res hres) (hst₂.resC hresC) (vs ++ ctx)
                    (CtxBelow.append (fun ls' hls' x hx => by have := (hvs_below ls' hls' x hx).2; have := hS.1.1; omega)
                      (hctxb.mono hst₂.1))
                    d l ((hd.append (fun ls' hls' x hx => (hvs_below ls' hls' x hx).1)).mono hst₂.1) k
                    (by simp at hsz; omega) hdp hstd.2 hcal.2 sk st' hk (by rw [hst₂.2.1]; exact hl)
                  refine ⟨hst₂.trans hK.1, fun env v hv => ?_⟩
                  simp only [Stmt.execU] at hv
                  obtain ⟨x, hx, hkx⟩ := Option.bind_eq_some_iff.mp hv
                  obtain ⟨NS, hS'⟩ := hS.2 env x hx
                  obtain ⟨NK, hK'⟩ := hK.2 _ v hkx
                  refine ⟨NS + NK, fun s₀ hc hfree => ?_⟩
                  obtain ⟨s₁, hrun₁, hm₁, ht₁, hout₁, hmap₁⟩ := hS' s₀ (by rw [hst₁.2.1]; exact hc) (by omega)
                  have hfr₁ : Frame st.next NS s₀ s₁ := ⟨hm₁, ht₁, fun y hy => hout₁ y (by omega)
                    (fun hyl => by have := (hrange y hyl).1; omega)⟩
                  have hc₂ : CtxRel (W₀.instW R C) st₂.resolve (vs ++ ctx)
                      ((p.bindEnv (Ty.ofValue hα x)).append env) s₁ := by
                    refine CtxRel_append vs ctx _ _ hvsl ?_ ?_
                    · refine (bindPat_ctx W₀ R C (hst₂.res hres)).1 p ls vs hvs hpα lα (by rw [hst₂.2.1]; exact hlα)
                        (Ty.ofValue hα x) s₁ hm₁.ok ?_
                      exact (Rep_ofValue _ _ _ hα x _).mpr hmap₁
                    · rw [hst₂.2.1]
                      exact CtxRel_frame W₀ R C hW hctxb hfr₁ hc
                  exact DestResW.after prog hrun₁ hfr₁
                    (DestResW.mono prog hst₂.1 (hK' s₁ hc₂ (by have := hfr₁.free_le; omega)))
      | bindStmt s p k =>
          rename_i α τ' Δ
          simp only [Stmt.std] at hstd
          simp only [Stmt.callees] at hcal
          simp only [stmt, Bind.bind, Except.bind] at h
          split at h
          · cases h
          rename_i hpα'
          have hpα : α.plain := by simpa using hpα'
          split at h
          · cases h
          · rename_i nα hnα
            obtain ⟨lα, hlα, rfl⟩ := slots_ok st.resolve α nα hnα
            generalize hf : fresh st lα.size = q at h
            obtain ⟨ls, st₁⟩ := q
            simp only at h
            have hf' := fresh_spec st lα.size
            rw [hf] at hf'; simp only at hf'
            obtain ⟨hnd, hlsl, hrange, hn₁, hr₁, hrC₁⟩ := hf'
            have hst₁ : StOK st st₁ := ⟨by omega, hr₁, hrC₁⟩
            split at h
            · cases h
            · rename_i r hs
              obtain ⟨ss₁, st₂⟩ := r
              have hdls : DestOK ctx st₁ lα (.locals ls) := ⟨hnd, hlsl, fun x hx =>
                ⟨by have := (hrange x hx).2; omega, fun ls' hls' hxl => by
                  have := hctxb ls' hls' x hxl; have := (hrange x hx).1; omega⟩⟩
              have hS := ihs st₁ (hst₁.res hres) (hst₁.resC hresC) ctx (hctxb.mono hst₁.1) (.locals ls) lα hdls s
                (by simp at hsz; omega) (fun _ _ => hpα) hstd.1 hcal.1 ss₁ st₂ hs (by rw [hst₁.2.1]; exact hlα)
              split at h
              · cases h
              · rename_i vs hvs
                split at h
                · cases h
                · rename_i r hk
                  obtain ⟨sk, st₃⟩ := r
                  simp only [Pure.pure, Except.pure] at h
                  cases h
                  have hst₂ := hst₁.trans hS.1
                  have hvsl := (bindPat_length st₂.resolve).1 p ls vs hvs
                  have hvs_below : ∀ ls' ∈ vs, ∀ x ∈ ls', st.next ≤ x ∧ x < st₁.next := fun ls' hls' x hx => by
                    have hm := (bindPat_mem st₂.resolve).1 p ls vs hvs ls' hls' x hx
                    exact ⟨(hrange x hm).1, by rw [hn₁]; exact (hrange x hm).2⟩
                  have hK := ihs st₂ (hst₂.res hres) (hst₂.resC hresC) (vs ++ ctx)
                    (CtxBelow.append (fun ls' hls' x hx => by have := (hvs_below ls' hls' x hx).2; have := hS.1.1; omega)
                      (hctxb.mono hst₂.1))
                    d l ((hd.append (fun ls' hls' x hx => (hvs_below ls' hls' x hx).1)).mono hst₂.1) k
                    (by simp at hsz; omega) hdp hstd.2 hcal.2 sk st' hk (by rw [hst₂.2.1]; exact hl)
                  refine ⟨hst₂.trans hK.1, fun env v hv => ?_⟩
                  simp only [Stmt.execU] at hv
                  obtain ⟨x, hx, hkx⟩ := Option.bind_eq_some_iff.mp hv
                  obtain ⟨NS, hS'⟩ := hS.2 env x hx
                  obtain ⟨NK, hK'⟩ := hK.2 _ v hkx
                  refine ⟨NS + NK, fun s₀ hc hfree => ?_⟩
                  obtain ⟨s₁, hrun₁, hm₁, ht₁, hout₁, hmap₁⟩ := hS' s₀ (by rw [hst₁.2.1]; exact hc) (by omega)
                  have hfr₁ : Frame st.next NS s₀ s₁ := ⟨hm₁, ht₁, fun y hy => hout₁ y (by omega)
                    (fun hyl => by have := (hrange y hyl).1; omega)⟩
                  have hc₂ : CtxRel (W₀.instW R C) st₂.resolve (vs ++ ctx) ((p.bindEnv x).append env) s₁ := by
                    refine CtxRel_append vs ctx _ _ hvsl ?_ ?_
                    · exact (bindPat_ctx W₀ R C (hst₂.res hres)).1 p ls vs hvs hpα lα (by rw [hst₂.2.1]; exact hlα)
                        x s₁ hm₁.ok hmap₁
                    · rw [hst₂.2.1]
                      exact CtxRel_frame W₀ R C hW hctxb hfr₁ hc
                  exact DestResW.after prog hrun₁ hfr₁
                    (DestResW.mono prog hst₂.1 (hK' s₁ hc₂ (by have := hfr₁.free_le; omega)))
      | call f targs cargs inputs τ' h₁ h₂ args =>
          cases f with
          | prim p =>
            cases p
            case lift =>
              simp only [Stmt.std] at hstd
              simp only [Stmt.callees] at hcal
              exact lift_case W₀ R C prog hW hal hplat hres hresC hctxb hd targs cargs inputs τ' h₁ h₂ args hstd hcal
                hdp ss st' h hl
            all_goals
              simp only [Stmt.std] at hstd
              simp only [Stmt.callees] at hcal
              exact prim_case W₀ R C prog hW hal hplat hres hresC hctxb hd _ (by simp) targs cargs inputs τ' h₁ h₂
                args hstd hcal hdp ss st' h hl
          | crate fn =>
            simp only [Ty.value] at hl
            simp only [Stmt.std] at hstd
            simp only [Stmt.callees] at hcal
            obtain ⟨⟨ls₀, l₀, hls₀, hl₀, hrun⟩, hcala⟩ := hcal
            have hl' := hl
            rw [layout_eq R C st hres, hl₀] at hl'
            simp only [Except.ok.injEq] at hl'
            obtain rfl : l = _ := hl'.symm
            simp only [stmt, Bind.bind, Except.bind] at h
            split at h
            · cases h
            · rename_i u hsig
              have hpτ : τ'.plain := (checkSig_ok st _ _ _ _ _ hsig).2.2.2.1
              split at h
              · cases h
              split at h
              · cases h
              · rename_i as has
                have hA := (expr_correct_aux W₀ R C prog hW hal hplat (sizeOf args)).2.1 st hres hresC ctx hctxb args
                  (Nat.le_refl _) hstd hcala as has ls₀ hls₀
                simp only [CompileL.call, slots, hA.1.2.1, hl, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
                generalize hci : crateInst as.st (ctorName fn) targs cargs = q at h
                obtain ⟨name, st₁⟩ := q
                simp only [callTo] at h
                generalize hf : fresh st₁ l.size = q at h
                obtain ⟨ls, st₂⟩ := q
                try simp only at h
                cases h
                obtain ⟨rfl, hst₁, hn₁⟩ := crateInst_ok R C (hA.1.res hres) (hA.1.resC hresC) _ _ _ hci
                obtain ⟨hst, hr, hrun'⟩ := ExprRes.callR W₀ R C prog hA (instName R C (ctorName fn) targs cargs)
                  (callImplR (.crate fn) targs cargs inputs τ' h₁ h₂) l
                  (fun m x ws hx => rep_len W₀ R C hres hpτ hl hx) hrun hst₁ hn₁ hf
                refine StmtRes.ofRun W₀ R C prog hd _ (vars ls) hst (by simp [vars, List.all_map, pureE]) hr
                  hlen (fun env v hv => ?_)
                rw [Stmt.execU_call] at hv
                exact hrun' env v hv
      | global g targs cargs τ' hg =>
          simp only [Ty.value] at hl
          simp only [Stmt.callees] at hcal
          obtain ⟨ls₀, l₀, hls₀, hl₀, hrun⟩ := hcal
          obtain rfl := layoutsAt_nil _ _ hls₀
          have hl' := hl
          rw [layout_eq R C st hres, hl₀] at hl'
          simp only [Except.ok.injEq] at hl'
          obtain rfl : l = _ := hl'.symm
          simp only [stmt, slots, hl, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
          simp only [resolveArgs_eq st R C hres hresC] at h
          split at h
          · cases h
          · rename_i u hchk
            have hpτ : τ'.plain := (checkTy_ok st _ _ hchk).1
            generalize hci : crateInst st (ctorName g) targs cargs = q at h
            obtain ⟨name, st₁⟩ := q
            simp only [callTo] at h
            generalize hf : fresh st₁ l.size = q at h
            obtain ⟨ls, st₂⟩ := q
            try simp only at h
            cases h
            obtain ⟨rfl, hst₁, hn₁⟩ := crateInst_ok R C hres hresC _ _ _ hci
            obtain ⟨hst, hr, hrun'⟩ := ExprRes.callR W₀ R C prog (as := { vals := [], st := st })
              (args := fun _ => Env.nil)
              (ExprRes.pure W₀ R C prog st ctx [] rfl (fun _ h => (List.not_mem_nil h).elim)
                (fun _ _ _ => by simp only [RelEnv, List.map, RepEnv]))
              (instName R C (ctorName g) targs cargs) (fun _ => globalImplR g targs cargs τ' hg) l
              (fun m x ws hx => rep_len W₀ R C hres hpτ hl hx) hrun hst₁ hn₁ hf
            refine StmtRes.ofRun W₀ R C prog hd _ (vars ls) hst (by simp [vars, List.all_map, pureE]) hr
              hlen (fun env v hv => ?_)
            rw [Stmt.execU_global] at hv
            exact hrun' env v hv
      | scalarBinop op ty a b =>
          exact scalarBinop_case W₀ R C prog hW hal hplat hdiv hres hresC hctxb hd op ty a b hstd hcal ss st' h hl
      | neg ty a =>
          exact neg_case W₀ R C prog hW hal hplat hres hresC hctxb hd ty a hstd hcal ss st' h hl
      | assert c =>
          simp only [stmt, Pure.pure, Except.pure] at h
          cases h
          rw [layout_eq R C st hres] at hl
          obtain rfl := layoutAt_unit _ _ hl
          refine StmtRes.ofRun W₀ R C prog hd [] [word 0] (StOK.refl _) rfl (readsIn_word_mem _ _ _ _)
            hlen (fun env v hv => ⟨0, fun s₀ hc _ => ⟨s₀, RunsTo.nil _ _, Frame.refl _ _ hc.1, ?_⟩⟩)
          show Rep _ _ .word .unit v _
          rw [Rep_unit]; rfl
      | ite c t e =>
          simp only [Stmt.std] at hstd
          simp only [Stmt.callees] at hcal
          obtain ⟨hstdc, hstdt, hstde⟩ := hstd
          obtain ⟨hcalc, hcalt, hcale⟩ := hcal
          simp only [stmt, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i r hr
            obtain ⟨cnd, st₁, sc⟩ := r
            have hC := (expr_correct_aux W₀ R C prog hW hal hplat (sizeOf c)).2.2.1 st hres hresC ctx hctxb c
              (Nat.le_refl _) hstdc hcalc cnd st₁ sc hr
            split at h
            · cases h
            · rename_i r ht
              obtain ⟨st_, st₂⟩ := r
              have hT := ihs st₁ (hC.1.res hres) (hC.1.resC hresC) ctx (hctxb.mono hC.1.1) d l (hd.mono hC.1.1) t
                (by simp at hsz; omega) hdp hstdt hcalt st_ st₂ ht (by rw [hC.1.2.1]; exact hl)
              split at h
              · cases h
              · rename_i r he
                obtain ⟨se, st₃⟩ := r
                have hst₂ := hC.1.trans hT.1
                have hE := ihs st₂ (hst₂.res hres) (hst₂.resC hresC) ctx (hctxb.mono hst₂.1) d l (hd.mono hst₂.1) e
                  (by simp at hsz; omega) hdp hstde hcale se st₃ he (by rw [hst₂.2.1]; exact hl)
                simp only [Pure.pure, Except.pure] at h
                cases h
                refine ⟨hst₂.trans hE.1, fun env v hv => ?_⟩
                obtain ⟨hsC, hpC, hrC, hrunC⟩ := hC
                obtain ⟨NC, hrunC⟩ := hrunC env
                simp only [Stmt.execU] at hv
                by_cases hp : (c.denote env).prop
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)] at hv
                  obtain ⟨NT, hT'⟩ := hT.2 env v hv
                  refine ⟨NC + NT, fun s₀ hc hfree => ?_⟩
                  obtain ⟨s₁, hrun₁, hfr₁, hcv⟩ := hrunC s₀ hc (by omega)
                  refine DestResW.after prog hrun₁ hfr₁ ?_
                  refine DestResW.ite_true prog hpC (by rw [hcv]; exact @decide_eq_true _ (c.denote env).dec hp) ?_
                  exact DestResW.mono prog hsC.1 (hT' s₁ (by rw [hsC.2.1]; exact CtxRel_frame W₀ R C hW hctxb hfr₁ hc)
                    (by have := hfr₁.free_le; omega))
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)] at hv
                  obtain ⟨NE, hE'⟩ := hE.2 env v hv
                  refine ⟨NC + NE, fun s₀ hc hfree => ?_⟩
                  obtain ⟨s₁, hrun₁, hfr₁, hcv⟩ := hrunC s₀ hc (by omega)
                  refine DestResW.after prog hrun₁ hfr₁ ?_
                  refine DestResW.ite_false prog hpC (by rw [hcv]; exact @decide_eq_false _ (c.denote env).dec hp) ?_
                  exact DestResW.mono prog hst₂.1 (hE' s₁ (by rw [hst₂.2.1]; exact CtxRel_frame W₀ R C hW hctxb hfr₁ hc)
                    (by have := hfr₁.free_le; omega))
      | switch T targs cargs shape hs scrut brs =>
          rename_i inst
          exact switch_case W₀ R C prog hW hal hplat ihb hres hresC hctxb hd hdp T targs cargs shape hs scrut brs
            (by simp at hsz; omega) hstd hcal ss st' h hl
      | loop p init body =>
          exact loop_case W₀ R C prog hW hal hplat ihs hres hresC hctxb hd p init body (by simp at hsz; omega) hdp
            hstd hcal ss st' h hl
      | borrow m targs cargs inputs h₁ h₂ args p k =>
          simp only [Stmt.std] at hstd
          simp only [Stmt.callees] at hcal
          exact borrow_case W₀ R C prog hW hal hplat ihs hres hresC hctxb hd hdp m targs cargs inputs h₁ h₂ args p k
            (by simp at hsz; omega) hstd hcal ss st' h hl
    · intro st hres hresC ctx hctxb d l ls hd hls Γ shape τ brs hsz hdp hstd hcal tagged vs i hi htg ss st' h hl
      cases brs with
      | nil =>
        simp only [branches, Pure.pure, Except.pure] at h
        cases h
        exact ⟨StOK.refl _, fun k hk => by simp at hk⟩
      | cons b bs =>
        rename_i Δ shape'
        simp only [SBranches.std] at hstd
        simp only [SBranches.callees] at hcal
        simp only [branches, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i r hb
          obtain ⟨sb, st₁⟩ := r
          have hfl := fieldLocals_mem ls (variantOffset tagged vs i).1 (variantOffset tagged vs i).2
          have hB := ihs st hres hresC _ (CtxBelow.append (fun ls' hls' x hx => hls x (hfl ls' hls' x hx)) hctxb) d l
            (hd.fields hfl) b (by simp at hsz; omega) hdp hstd.1 hcal.1 sb st₁ hb hl
          -- the branch, when its tag is selected
          have hbranch : ∀ (xs₀ : HList (Tys.denote (W₀.instW R C).env Δ)) (env : Env N (W₀.instW R C).env Γ)
              (v : τ.value.denote (W₀.instW R C).env),
              b.execU ((Env.ofHList Δ xs₀).append env) = some v → ∃ Nb, ∀ (s₀ : L.St),
              CtxRel (W₀.instW R C) st.resolve ctx env s₀ → Nb ≤ free s₀.mem →
              (variantOffset tagged vs i).2.length = Δ.length →
              CtxRel (W₀.instW R C) st.resolve (fieldLocals ls (variantOffset tagged vs i).1 (variantOffset tagged vs i).2)
                (Env.ofHList Δ xs₀) s₀ →
              DestRes prog st d sb s₀ Nb (fun m ws => Rep (W₀.instW R C) m l τ.value v ws) := by
            intro xs₀ env v hv
            obtain ⟨Nb, hB'⟩ := hB.2 _ v hv
            exact ⟨Nb, fun s₀ hc hfree hlen hcf =>
              hB' s₀ (CtxRel_append _ _ _ _ (by rw [fieldLocals_length, hlen]) hcf hc) hfree⟩
          split at h
          · rename_i htag
            split at h
            · cases h
            · rename_i r hrest
              obtain ⟨rest, st₂⟩ := r
              simp only [Pure.pure, Except.pure] at h
              cases h
              have hREST := ihb st₁ (hB.1.res hres) (hB.1.resC hresC) ctx (hctxb.mono hB.1.1) d l ls (hd.mono hB.1.1)
                (fun x hx => by have := hls x hx; have := hB.1.1; omega) bs (by simp at hsz; omega) hdp hstd.2 hcal.2
                tagged vs (i + 1) (by simp at hi; omega) (by intro h; rw [htag] at h; cases h) rest st' hrest
                (by rw [hB.1.2.1]; exact hl)
              refine ⟨hB.1.trans hREST.1, fun k hk xs₀ env v hv => ?_⟩
              cases k with
              | zero =>
                simp only [SBranches.execU, Alts.getV] at hv
                have hv' : b.execU ((Env.ofHList Δ xs₀).append env) = some v := by
                  rw [← Fn.apply_curry (Tys.denote (W₀.instW R C).env Δ)
                    (fun fields => b.execU ((Env.ofHList Δ fields).append env)) xs₀]
                  exact hv
                obtain ⟨Nb, hbr⟩ := hbranch xs₀ env v hv'
                refine ⟨Nb, fun s₀ hc hfree htagv hlen hcf => ?_⟩
                refine DestResW.ite_true prog rfl ?_ (hbr s₀ hc hfree hlen hcf)
                simp only [cval, pval, L.Cmp.eval, htagv htag, word, Nat.add_zero, beq_self_eq_true]
              | succ k =>
                simp only [SBranches.execU, Alts.getV] at hv
                have hk' : k < shape'.length := by simpa using hk
                obtain ⟨Nb, hrest'⟩ := hREST.2 k hk' xs₀ env v hv
                refine ⟨Nb, fun s₀ hc hfree htagv hlen hcf => ?_⟩
                have := hrest' s₀ (by rw [hB.1.2.1]; exact hc) hfree
                  (fun ht => by rw [htagv ht]; congr 1; omega) (by rw [show i + 1 + k = i + (k + 1) by omega]; exact hlen)
                  (by rw [hB.1.2.1, show i + 1 + k = i + (k + 1) by omega]; exact hcf)
                refine DestResW.ite_false prog rfl ?_ (DestResW.mono prog hB.1.1 this)
                simp only [cval, pval, L.Cmp.eval, htagv htag, word, beq_eq_false_iff_ne, ne_eq]
                intro heq
                have h1 := congrArg UInt64.toNat heq
                simp only [UInt64.toNat_ofNat'] at h1
                rw [Nat.mod_eq_of_lt (by simp at hi; omega), Nat.mod_eq_of_lt (by simp at hi; omega)] at h1
                omega
          · rename_i htag
            simp only [Pure.pure, Except.pure] at h
            cases h
            refine ⟨hB.1, fun k hk xs₀ env v hv => ?_⟩
            cases k with
            | zero =>
              simp only [SBranches.execU, Alts.getV] at hv
              have hv' : b.execU ((Env.ofHList Δ xs₀).append env) = some v := by
                rw [← Fn.apply_curry (Tys.denote (W₀.instW R C).env Δ)
                  (fun fields => b.execU ((Env.ofHList Δ fields).append env)) xs₀]
                exact hv
              obtain ⟨Nb, hbr⟩ := hbranch xs₀ env v hv'
              exact ⟨Nb, fun s₀ hc hfree _ hlen hcf => hbr s₀ hc hfree hlen hcf⟩
            | succ k =>
              have := htg (by simpa using htag)
              simp at this hk
              omega

include hplat hW hal in
/-- The statement theorem: the statements compiled from a statement of the IR (its callees
and the division routines correct, the allocation routine in the program) run, from a state
related to the environment with enough free words in the arena, to the destination with
words representing the value, whenever the unchecked semantics returns one -/
theorem stmt_correct (hdiv : DivOK prog) {st : St N} (hres : st.resolve = subst R C)
    (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {d : Dest} {l : Layout}
    (hd : DestOK ctx st l d) {Γ : List (Ty N)} {τ : Ty N} (hdp : ∀ ls, d = .locals ls → τ.value.plain)
    (s : Stmt N F G (W₀.instW R C).env Γ τ) (hstd : s.std)
    (hcal : s.callees W₀ R C prog) (ss : List L.Stmt) (st' : St N) (h : stmt st ctx d s = .ok (ss, st'))
    (hl : layout st.resolve τ.value = .ok l) : StmtRes W₀ R C prog st ctx d ss st' l s.execU :=
  (stmt_correct_aux W₀ R C prog hW hal hplat hdiv (sizeOf s)).1 st hres hresC ctx hctxb d l hd s (Nat.le_refl _) hdp
    hstd hcal ss st' h hl

end

end Aeneas.Deep.CompileLCorrect

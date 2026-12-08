module
public import Aeneas.Deep.CompileLExpr
public import Aeneas.Deep.CompileLOps
public import Aeneas.Deep.Unchecked
@[expose] public section

/-! # The statement theorem (phase L.3)

The statements compiled from a statement of the IR run, from a state whose locals hold
the words of the environment, to the destination of the statement's value: returned
(`Dest.ret`), stored in locals (`Dest.locals`) or discarded (`Dest.discard`), whenever
the unchecked semantics of the IR (`Stmt.execU`) returns a value. The callees are assumed
correct at every call site (`Stmt.callees`), as are the division routines (`DivOK`). -/

namespace Aeneas.Deep.CompileLCorrect

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.CompileL
open CPrint (ctorName funName)

section
variable {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G]

variable (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) (prog : L.Prog)

/-! ## The destinations -/

/-- A run of statements to a destination: the value returned, stored in the locals (the
others below the state unchanged), or discarded; the memory unchanged -/
def DestRes (st : St N) (d : Dest) (ss : List L.Stmt) (s₀ : L.St) (ws : List L.Word) : Prop :=
  match d with
  | .ret => ∃ s₁, RunsTo prog ss s₀ (.ret ws) s₁ ∧ s₁.mem = s₀.mem
  | .locals ls => ∃ s₁, RunsTo prog ss s₀ .normal s₁ ∧ s₁.mem = s₀.mem ∧
      (∀ x, x < st.next → x ∉ ls → s₁.loc x = s₀.loc x) ∧ ls.map s₁.loc = ws
  | .discard => ∃ s₁, RunsTo prog ss s₀ .normal s₁ ∧ Frame st.next s₀ s₁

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
theorem DestRes.after {st : St N} {d : Dest} {ss ts : List L.Stmt} {s₀ s₁ : L.St} {ws : List L.Word}
    (hrun : RunsTo prog ss s₀ .normal s₁) (hfr : Frame st.next s₀ s₁) (h : DestRes prog st d ts s₁ ws) :
    DestRes prog st d (ss ++ ts) s₀ ws := by
  cases d with
  | ret =>
    obtain ⟨s₂, h₂, hm⟩ := h
    exact ⟨s₂, RunsTo.append hrun h₂, hm.trans hfr.1⟩
  | locals ls =>
    obtain ⟨s₂, h₂, hm, hout, hmap⟩ := h
    exact ⟨s₂, RunsTo.append hrun h₂, hm.trans hfr.1, fun x hx hxl => (hout x hx hxl).trans (hfr.2 x hx), hmap⟩
  | discard =>
    obtain ⟨s₂, h₂, hfr₂⟩ := h
    exact ⟨s₂, RunsTo.append hrun h₂, Frame.trans hfr hfr₂ (Nat.le_refl _)⟩

omit [TypeNames N] [Repr N] in
theorem DestRes.mono {st st' : St N} {d : Dest} {ss : List L.Stmt} {s₀ : L.St} {ws : List L.Word}
    (hst : st.next ≤ st'.next) (h : DestRes prog st' d ss s₀ ws) : DestRes prog st d ss s₀ ws := by
  cases d with
  | ret => exact h
  | locals ls =>
    obtain ⟨s₂, h₂, hm, hout, hmap⟩ := h
    exact ⟨s₂, h₂, hm, fun x hx hxl => hout x (by omega) hxl, hmap⟩
  | discard =>
    obtain ⟨s₂, h₂, hfr₂⟩ := h
    exact ⟨s₂, h₂, hfr₂.mono hst⟩

omit [TypeNames N] [Repr N] in
theorem DestRes.ite_true {st : St N} {d : Dest} {cnd : L.Cond} (hc : pureC cnd = true) {t e : List L.Stmt}
    {s₀ : L.St} {ws : List L.Word} (hcv : cval s₀.loc cnd = true) (h : DestRes prog st d t s₀ ws) :
    DestRes prog st d [.ite cnd (seqOf t) (seqOf e)] s₀ ws := by
  cases d with
  | ret => obtain ⟨s₂, h₂, hm⟩ := h; exact ⟨s₂, RunsTo.single (RunsTo.ite_true hc hcv h₂), hm⟩
  | locals ls =>
    obtain ⟨s₂, h₂, hm, hout, hmap⟩ := h
    exact ⟨s₂, RunsTo.single (RunsTo.ite_true hc hcv h₂), hm, hout, hmap⟩
  | discard => obtain ⟨s₂, h₂, hfr₂⟩ := h; exact ⟨s₂, RunsTo.single (RunsTo.ite_true hc hcv h₂), hfr₂⟩

omit [TypeNames N] [Repr N] in
theorem DestRes.ite_false {st : St N} {d : Dest} {cnd : L.Cond} (hc : pureC cnd = true) {t e : List L.Stmt}
    {s₀ : L.St} {ws : List L.Word} (hcv : cval s₀.loc cnd = false) (h : DestRes prog st d e s₀ ws) :
    DestRes prog st d [.ite cnd (seqOf t) (seqOf e)] s₀ ws := by
  cases d with
  | ret => obtain ⟨s₂, h₂, hm⟩ := h; exact ⟨s₂, RunsTo.single (RunsTo.ite_false hc hcv h₂), hm⟩
  | locals ls =>
    obtain ⟨s₂, h₂, hm, hout, hmap⟩ := h
    exact ⟨s₂, RunsTo.single (RunsTo.ite_false hc hcv h₂), hm, hout, hmap⟩
  | discard => obtain ⟨s₂, h₂, hfr₂⟩ := h; exact ⟨s₂, RunsTo.single (RunsTo.ite_false hc hcv h₂), hfr₂⟩

omit [TypeNames N] [Repr N] in
/-- `yield`: pure values which read the context or locals at or above the state go to the
destination -/
theorem yield_ok {ctx : Ctx} {st : St N} {l : Layout} {d : Dest} (hd : DestOK ctx st l d) (vals : List L.Expr)
    (hi : Nat) (hp : vals.all pureE = true) (hr : ∀ e ∈ vals, readsIn ctx st.next hi e)
    (hlen : vals.length = l.size) (s₀ : L.St) :
    DestRes prog st d (yield d vals) s₀ (vals.map (pval s₀.loc)) := by
  cases d with
  | ret => exact ⟨s₀, RunsTo.single ⟨1, exec_ret prog 0 vals hp s₀⟩, rfl⟩
  | discard => exact ⟨s₀, RunsTo.nil _ _, Frame.refl _ _⟩
  | locals ls =>
    obtain ⟨hnd, hlsl, hls⟩ := hd
    obtain ⟨s₁, hrun, hm, hout, hmap⟩ := RunsTo.sets prog ls vals (by rw [hlsl, hlen]) hnd hp s₀
      (fun loc hloc e he => pval_frame ctx st.next hi s₀.loc loc
        (fun ls' hls' x hx => hloc x (fun hxl => (hls x hxl).2 ls' hls' hx))
        (fun x hx1 _ => hloc x (fun hxl => by have := (hls x hxl).1; omega)) e (hr e he))
    exact ⟨s₁, hrun, hm, fun x _ hxl => hout x hxl, hmap⟩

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
    | .fail _ _ | .borrow .. => True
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
    | .fail _ _ | .borrow .. | .global .. => True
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
    {env : Env N W.env Γ} {loc : L.Locals} (ls : List Nat) (x : τ.denote W.env)
    (hx : ∀ l, layout resolve τ = .ok l → ls.map loc = words W l τ x) (h : CtxRel W resolve ctx env loc) :
    CtxRel W resolve (ls :: ctx) (x ::ₑ env) loc := by
  intro τ' v l hl
  cases v with
  | zero => exact ⟨ls, rfl, hx l hl⟩
  | succ v => exact h τ' v l hl

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem CtxRel_cons_inv {W : WEnv N} {resolve : Ty N → Ty N} {ctx : Ctx} {Γ : List (Ty N)} {τ : Ty N}
    {env : Env N W.env Γ} {loc : L.Locals} {ls : List Nat} {x : τ.denote W.env}
    (h : CtxRel W resolve (ls :: ctx) (x ::ₑ env) loc) :
    (∀ l, layout resolve τ = .ok l → ls.map loc = words W l τ x) ∧ CtxRel W resolve ctx env loc := by
  refine ⟨fun l hl => ?_, fun τ' v l hl => ?_⟩
  · obtain ⟨ls', hls', hw⟩ := h _ .zero l hl
    simp only [Var.toNat, List.getElem?_cons_zero, Option.some.injEq] at hls'
    subst hls'; exact hw
  · obtain ⟨ls', hls', hw⟩ := h _ (.succ v) l hl
    exact ⟨ls', by simpa [Var.toNat] using hls', hw⟩

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem CtxRel_nil {W : WEnv N} {resolve : Ty N → Ty N} {loc : L.Locals} :
    CtxRel W resolve [] (.nil : Env N W.env []) loc := fun _ v => nomatch v

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem CtxRel_append {W : WEnv N} {resolve : Ty N → Ty N} {loc : L.Locals} :
    ∀ {Δ₁ Δ₂ : List (Ty N)} (vs₁ vs₂ : Ctx) (env₁ : Env N W.env Δ₁) (env₂ : Env N W.env Δ₂),
      vs₁.length = Δ₁.length → CtxRel W resolve vs₁ env₁ loc → CtxRel W resolve vs₂ env₂ loc →
      CtxRel W resolve (vs₁ ++ vs₂) (env₁.append env₂) loc
  | _, _, [], vs₂, .nil, env₂, _, _, h₂ => h₂
  | _, _, _ :: _, _, .nil, _, h, _, _ => by simp at h
  | _, _, [], _, .cons _ _, _, h, _, _ => by simp at h
  | _, _, ls :: vs₁, vs₂, .cons x env₁, env₂, hlen, h₁, h₂ => by
    obtain ⟨hx, h₁'⟩ := CtxRel_cons_inv h₁
    simp only [List.cons_append, Env.append]
    exact CtxRel_cons ls x hx (CtxRel_append vs₁ vs₂ env₁ env₂ (by simpa using hlen) h₁' h₂)

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The context relation, with the locals of the context unchanged -/
theorem CtxRel_loc {W : WEnv N} {resolve : Ty N → Ty N} {ctx : Ctx} {Γ : List (Ty N)}
    {env : Env N W.env Γ} {loc loc' : L.Locals} (h : CtxRel W resolve ctx env loc)
    (hfr : ∀ ls ∈ ctx, ∀ x ∈ ls, loc' x = loc x) : CtxRel W resolve ctx env loc' := by
  intro τ v l hl
  obtain ⟨ls, hls, hw⟩ := h τ v l hl
  refine ⟨ls, hls, ?_⟩
  rw [← hw]
  exact List.map_congr_left (fun x hx => hfr ls (List.mem_of_getElem? hls) x hx)

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem CtxRel_resolve {W : WEnv N} {resolve resolve' : Ty N → Ty N} (h : resolve' = resolve) {ctx : Ctx}
    {Γ : List (Ty N)} {env : Env N W.env Γ} {loc : L.Locals} (hc : CtxRel W resolve ctx env loc) :
    CtxRel W resolve' ctx env loc := h ▸ hc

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
/-- The variables of a pattern bound over the locals holding the words of a value hold the
words of the variables -/
theorem bindPat_ctx [DecidableEq N] {st : St N} (hres : st.resolve = subst R C) :
    (∀ {α : Ty N} {Δ : List (Ty N)} (p : Pat N α Δ) (ls : List Nat) (vs : List (List Nat)),
      bindPat st.resolve p ls = .ok vs → ∀ (l : Layout), layout st.resolve α = .ok l →
      ∀ (x : α.denote (W₀.instW R C).env) (loc : L.Locals), ls.map loc = words (W₀.instW R C) l α x →
      CtxRel (W₀.instW R C) st.resolve vs (p.bindEnv x) loc) ∧
    (∀ {tys Δ : List (Ty N)} (ps : Pats N tys Δ) (ls : List Nat) (vs : List (List Nat)),
      bindPats st.resolve tys ps ls = .ok vs → ∀ (ls' : List Layout),
      layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls' →
      ∀ (x : Tys.denoteTuple (W₀.instW R C).env tys) (loc : L.Locals),
      ls.map loc = wordsTuple (W₀.instW R C) ls' tys x →
      CtxRel (W₀.instW R C) st.resolve vs (ps.bindEnv x) loc) := by
  have hvar : ∀ {τ : Ty N} (ls : List Nat) (vs : List (List Nat)),
      bindPat st.resolve (Pat.var (τ := τ)) ls = .ok vs → ∀ (l : Layout), layout st.resolve τ = .ok l →
      ∀ (x : τ.denote (W₀.instW R C).env) (loc : L.Locals), ls.map loc = words (W₀.instW R C) l τ x →
      CtxRel (W₀.instW R C) st.resolve vs (Pat.var.bindEnv x) loc := by
    intro τ ls vs h l hl x loc hw
    simp only [bindPat, Pure.pure, Except.pure] at h
    cases h
    exact CtxRel_cons ls x (fun l' hl' => by rw [hl] at hl'; cases hl'; exact hw) CtxRel_nil
  have hignore : ∀ {τ : Ty N} (ls : List Nat) (vs : List (List Nat)),
      bindPat st.resolve (Pat.ignore (τ := τ)) ls = .ok vs → ∀ (l : Layout), layout st.resolve τ = .ok l →
      ∀ (x : τ.denote (W₀.instW R C).env) (loc : L.Locals), ls.map loc = words (W₀.instW R C) l τ x →
      CtxRel (W₀.instW R C) st.resolve vs (Pat.ignore.bindEnv x) loc := by
    intro τ ls vs h l hl x loc hw
    simp only [bindPat, Pure.pure, Except.pure] at h
    cases h
    exact CtxRel_nil
  have htuple : ∀ {tys Δ : List (Ty N)} (ps : Pats N tys Δ),
      (∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve tys ps ls = .ok vs → ∀ (ls' : List Layout),
        layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls' →
        ∀ (x : Tys.denoteTuple (W₀.instW R C).env tys) (loc : L.Locals),
        ls.map loc = wordsTuple (W₀.instW R C) ls' tys x → CtxRel (W₀.instW R C) st.resolve vs (ps.bindEnv x) loc) →
      ∀ (ls : List Nat) (vs : List (List Nat)), bindPat st.resolve (Pat.tuple ps) ls = .ok vs →
      ∀ (l : Layout), layout st.resolve (.tuple tys) = .ok l →
      ∀ (x : (Ty.tuple tys).denote (W₀.instW R C).env) (loc : L.Locals), ls.map loc = words (W₀.instW R C) l _ x →
      CtxRel (W₀.instW R C) st.resolve vs ((Pat.tuple ps).bindEnv x) loc := by
    intro tys Δ ps ih ls vs h l hl x loc hw
    rw [layout_eq R C st hres] at hl
    simp only [subst] at hl
    obtain ⟨ls', rfl, hls'⟩ := layoutAt_tuple _ _ _ hl
    simp only [bindPat] at h
    simp only [words] at hw
    exact ih ls vs h ls' hls' x loc hw
  have hnil : ∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve [] Pats.nil ls = .ok vs →
      ∀ (ls' : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C []) = .ok ls' →
      ∀ (x : Tys.denoteTuple (W₀.instW R C).env []) (loc : L.Locals), ls.map loc = wordsTuple (W₀.instW R C) ls' [] x →
      CtxRel (W₀.instW R C) st.resolve vs (Pats.nil.bindEnv x) loc := by
    intro ls vs h ls' _ x loc _
    simp only [bindPats, Pure.pure, Except.pure] at h
    cases h
    exact CtxRel_nil
  have hcons : ∀ {τ : Ty N} {tys Δ₁ Δ₂ : List (Ty N)} (p : Pat N τ Δ₁) (ps : Pats N tys Δ₂),
      (∀ (ls : List Nat) (vs : List (List Nat)), bindPat st.resolve p ls = .ok vs → ∀ (l : Layout),
        layout st.resolve τ = .ok l → ∀ (x : τ.denote (W₀.instW R C).env) (loc : L.Locals),
        ls.map loc = words (W₀.instW R C) l τ x → CtxRel (W₀.instW R C) st.resolve vs (p.bindEnv x) loc) →
      (∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve tys ps ls = .ok vs → ∀ (ls' : List Layout),
        layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls' →
        ∀ (x : Tys.denoteTuple (W₀.instW R C).env tys) (loc : L.Locals),
        ls.map loc = wordsTuple (W₀.instW R C) ls' tys x → CtxRel (W₀.instW R C) st.resolve vs (ps.bindEnv x) loc) →
      ∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve (τ :: tys) (Pats.cons p ps) ls = .ok vs →
      ∀ (ls' : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C (τ :: tys)) = .ok ls' →
      ∀ (x : Tys.denoteTuple (W₀.instW R C).env (τ :: tys)) (loc : L.Locals),
      ls.map loc = wordsTuple (W₀.instW R C) ls' (τ :: tys) x →
      CtxRel (W₀.instW R C) st.resolve vs ((Pats.cons p ps).bindEnv x) loc := by
    intro τ tys Δ₁ Δ₂ p ps ihp ihps ls vs h ls' hls' x loc hw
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
          have hlen := words_len W₀ R C hres hl'
          cases ps with
          | nil =>
            cases ls'' with
            | nil =>
              simp only [wordsTuple] at hw
              simp only [Pats.bindEnv]
              have hla := (bindPat_length st.resolve).1 p _ _ ha
              refine CtxRel_append _ _ _ _ hla ?_ ?_
              · refine ihp _ _ ha l hl' x loc ?_
                rw [List.map_take, hw, List.take_of_length_le (by rw [hlen])]
              · refine hnil _ _ hb [] rfl () loc ?_
                simp only [wordsTuple]
                rw [List.map_drop, hw, List.drop_of_length_le (by rw [hlen])]
            | cons _ _ => simp only [substs] at hls''; cases layoutsAt_nil _ _ hls''
          | cons q ps' =>
            rename_i τ' tys' _ _
            cases ls'' with
            | nil => obtain ⟨_, _, h', _⟩ := layoutsAt_cons _ _ _ _ hls''; cases h'
            | cons l'' ls''' =>
              simp only [wordsTuple] at hw
              simp only [Pats.bindEnv]
              have hla := (bindPat_length st.resolve).1 p _ _ ha
              have hwl : (ls.take l.size).map loc = words (W₀.instW R C) l τ x.1 := by
                rw [List.map_take, hw, List.take_append_of_le_length (by rw [hlen]),
                  List.take_of_length_le (by rw [hlen])]
              have hwr : (ls.drop l.size).map loc = wordsTuple (W₀.instW R C) (l'' :: ls''') (τ' :: tys') x.2 := by
                rw [List.map_drop, hw, List.drop_append_of_le_length (by rw [hlen]),
                  List.drop_of_length_le (by rw [hlen]), List.nil_append]
              refine CtxRel_append _ _ _ _ hla ?_ ?_
              · exact ihp _ _ ha l hl' x.1 loc hwl
              · exact ihps _ _ hb (l'' :: ls''') hls'' x.2 loc hwr
  refine ⟨fun {α Δ} p => ?_, fun {tys Δ} ps => ?_⟩
  · exact @Pat.rec N
      (fun α Δ p => ∀ (ls : List Nat) (vs : List (List Nat)), bindPat st.resolve p ls = .ok vs → ∀ (l : Layout),
        layout st.resolve α = .ok l → ∀ (x : α.denote (W₀.instW R C).env) (loc : L.Locals),
        ls.map loc = words (W₀.instW R C) l α x → CtxRel (W₀.instW R C) st.resolve vs (p.bindEnv x) loc)
      (fun tys Δ ps => ∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve tys ps ls = .ok vs →
        ∀ (ls' : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls' →
        ∀ (x : Tys.denoteTuple (W₀.instW R C).env tys) (loc : L.Locals),
        ls.map loc = wordsTuple (W₀.instW R C) ls' tys x → CtxRel (W₀.instW R C) st.resolve vs (ps.bindEnv x) loc)
      (fun {τ} => hvar) (fun {τ} => hignore) (fun ps ih => htuple ps ih) hnil
      (fun p ps ihp ihps => hcons p ps ihp ihps) α Δ p
  · exact @Pats.rec N
      (fun α Δ p => ∀ (ls : List Nat) (vs : List (List Nat)), bindPat st.resolve p ls = .ok vs → ∀ (l : Layout),
        layout st.resolve α = .ok l → ∀ (x : α.denote (W₀.instW R C).env) (loc : L.Locals),
        ls.map loc = words (W₀.instW R C) l α x → CtxRel (W₀.instW R C) st.resolve vs (p.bindEnv x) loc)
      (fun tys Δ ps => ∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve tys ps ls = .ok vs →
        ∀ (ls' : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls' →
        ∀ (x : Tys.denoteTuple (W₀.instW R C).env tys) (loc : L.Locals),
        ls.map loc = wordsTuple (W₀.instW R C) ls' tys x → CtxRel (W₀.instW R C) st.resolve vs (ps.bindEnv x) loc)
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
theorem words_ofValue (W : WEnv N) (l : Layout) {τ : Ty N} (h : τ.isResult = false) (x : τ.value.denote W.env) :
    words W l τ (Ty.ofValue h x) = words W l τ.value x := by
  cases τ <;> first | rfl | simp [Ty.isResult] at h

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem materialize_eq (st : St N) (v : List L.Expr) :
    materialize st v = (sets (fresh st v.length).1 v, (fresh st v.length).1, (fresh st v.length).2) := rfl

/-! ## The result of compiling a statement -/

variable [DecidableEq N]

/-- What the compilation of a statement establishes: the state grew, and from any state
related to the environment, whenever the unchecked semantics returns a value, the
statements run to the destination with the words of the value -/
def StmtRes {Γ : List (Ty N)} {τ : Ty N} (st : St N) (ctx : Ctx) (d : Dest) (ss : List L.Stmt) (st' : St N)
    (l : Layout) (val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)) : Prop :=
  StOK st st' ∧ ∀ (env : Env N (W₀.instW R C).env Γ) (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx env s₀.loc →
    ∀ v, val env = some v → DestRes prog st d ss s₀ (words (W₀.instW R C) l τ.value v)

omit [DecidableEq N] in
/-- Statements computing values into pure expressions, then `yield` -/
theorem StmtRes.ofRun {Γ : List (Ty N)} {τ : Ty N} {st st' : St N} {ctx : Ctx} {d : Dest} {l : Layout}
    (hd : DestOK ctx st l d) (ss : List L.Stmt) (vals : List L.Expr) (hst : StOK st st')
    (hp : vals.all pureE = true) (hr : ∀ e ∈ vals, readsIn ctx st.next st'.next e)
    {val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)}
    (hlen : ∀ x, (words (W₀.instW R C) l τ.value x).length = l.size)
    (hrun : ∀ (env : Env N (W₀.instW R C).env Γ) (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx env s₀.loc →
      ∀ v, val env = some v → ∃ s₁, RunsTo prog ss s₀ .normal s₁ ∧ Frame st.next s₀ s₁ ∧
        vals.map (pval s₁.loc) = words (W₀.instW R C) l τ.value v) :
    StmtRes W₀ R C prog st ctx d (ss ++ yield d vals) st' l val := by
  refine ⟨hst, fun env s₀ hc v hv => ?_⟩
  obtain ⟨s₁, hrun₁, hfr, hw⟩ := hrun env s₀ hc v hv
  refine DestRes.after prog hrun₁ hfr ?_
  rw [← hw]
  exact yield_ok prog hd vals _ hp hr (by rw [← List.length_map (f := pval s₁.loc), hw, hlen]) s₁

omit [DecidableEq N] in
/-- The value of an expression, to the destination -/
theorem StmtRes.ofExpr {Γ : List (Ty N)} {τ : Ty N} {st : St N} {ctx : Ctx} {d : Dest} {l : Layout}
    (hd : DestOK ctx st l d) {v : Val N} {ws : Env N (W₀.instW R C).env Γ → List L.Word}
    (hv : ExprRes W₀ R C prog st ctx v ws)
    {val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)}
    (hval : ∀ env x, val env = some x → ws env = words (W₀.instW R C) l τ.value x)
    (hlen : ∀ x, (words (W₀.instW R C) l τ.value x).length = l.size) :
    StmtRes W₀ R C prog st ctx d (v.stmts ++ yield d v.vals) v.st l val := by
  obtain ⟨hs, hp, hr, hrun⟩ := hv
  refine StmtRes.ofRun W₀ R C prog hd v.stmts v.vals hs hp hr hlen (fun env s₀ hc x hx => ?_)
  obtain ⟨s₁, hrun₁, hfr, hw⟩ := hrun env s₀ hc
  exact ⟨s₁, hrun₁, hfr, by rw [hw, hval env x hx]⟩

omit [DecidableEq N] in
/-- A fallible call: the arguments, then the callee (by its specification, on the runs
of the model which return) stores its results in the fresh locals -/
theorem ExprRes.callR {Γ inputs : List (Ty N)} {output : Ty N} {st : St N} {ctx : Ctx}
    {as : Val N} {ls₀ : List Layout} {args : Env N (W₀.instW R C).env Γ → Env N (W₀.instW R C).env inputs}
    (hA : ExprRes W₀ R C prog st ctx as (fun env => wordsEnvL (W₀.instW R C) ls₀ inputs (args env)))
    (name : String) (impl : Env N (W₀.instW R C).env inputs → Result (output.denote (W₀.instW R C).env)) (l : Layout)
    (hrun : ∀ xs mem v, Option.ofResult (impl xs) = some v → ∃ n,
      L.run prog n name (wordsEnvL (W₀.instW R C) ls₀ inputs xs) mem = .ok (words (W₀.instW R C) l output v, mem))
    (hlen : ∀ x, (words (W₀.instW R C) l output x).length = l.size)
    {st₁ st₂ : St N} (hst₁ : StOK as.st st₁) (hn₁ : st₁.next = as.st.next) {ls : List Nat}
    (hf : fresh st₁ l.size = (ls, st₂)) :
    StOK st st₂ ∧ (∀ e ∈ vars ls, readsIn ctx st.next st₂.next e) ∧
    ∀ (env : Env N (W₀.instW R C).env Γ) (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx env s₀.loc →
      ∀ v, Option.ofResult (impl (args env)) = some v →
      ∃ s₁, RunsTo prog (as.stmts ++ [.call ls name as.vals]) s₀ .normal s₁ ∧ Frame st.next s₀ s₁ ∧
        (vars ls).map (pval s₁.loc) = words (W₀.instW R C) l output v := by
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
  · intro env s₀ hc v hv
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA env s₀ hc
    obtain ⟨n, hn⟩ := hrun (args env) s₁.mem v hv
    have hinv := invoke_of_run prog n name _ s₁ _ _ hn
    beta_reduce at hw₁
    rw [← hw₁] at hinv
    have hexec := exec_call prog n ls name as.vals hpA s₁ _ _ hinv
    have hlen' : (words (W₀.instW R C) l output v).length = ls.length := by rw [hlen, hlsl]
    obtain ⟨hm, hout, hmap⟩ := setLocs_spec ls _ { mem := s₁.mem, loc := s₁.loc } hnd hlen'
    refine ⟨_, RunsTo.append hrun₁ (RunsTo.cons ⟨n + 1, hexec⟩ (RunsTo.nil _ _)),
      ⟨hm.trans hfr₁.1, fun x hx => ?_⟩, ?_⟩
    · exact (hout x (fun hxl => by have := (hrange x hxl).1; have := hsA.1; omega)).trans (hfr₁.2 x hx)
    · rw [vars_map_pval, hmap]

/-! ## The theorem -/

variable (hplat : System.Platform.numBits = 64)

/-- The statement of the statement theorem, for the statements of size at most `n` -/
def StmtP (n : Nat) : Prop :=
  ∀ (st : St N), st.resolve = subst R C → st.resolveC = substCArg C → ∀ (ctx : Ctx), CtxBelow ctx st.next →
    ∀ (d : Dest) (l : Layout), DestOK ctx st l d →
    ∀ {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G (W₀.instW R C).env Γ τ), sizeOf s ≤ n →
    s.std → s.callees W₀ R C prog → ∀ (ss : List L.Stmt) (st' : St N), stmt st ctx d s = .ok (ss, st') →
    layout st.resolve τ.value = .ok l → StmtRes W₀ R C prog st ctx d ss st' l s.execU

/-- The branches of a `switch` from variant `i` on, on the locals `ls` of the scrutinee:
when the tag is that of the `k`-th branch and its field locals hold the fields, the
compiled dispatch runs as the branch -/
def BranchesP (n : Nat) : Prop :=
  ∀ (st : St N), st.resolve = subst R C → st.resolveC = substCArg C → ∀ (ctx : Ctx), CtxBelow ctx st.next →
    ∀ (d : Dest) (l : Layout) (ls : List Nat), DestOK (ls :: ctx) st l d → (∀ x ∈ ls, x < st.next) →
    ∀ {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N} (brs : SBranches N F G (W₀.instW R C).env Γ shape τ),
    sizeOf brs ≤ n → brs.std → brs.callees W₀ R C prog →
    ∀ (tagged : Bool) (vs : List (List Layout)) (i : Nat), i + shape.length < 2 ^ 64 →
    (tagged = false → i + shape.length ≤ 1) → ∀ (ss : List L.Stmt) (st' : St N),
    branches st ctx d tagged vs ls i brs = .ok (ss, st') → layout st.resolve τ.value = .ok l →
    StOK st st' ∧ ∀ (k : Nat) (hk : k < shape.length)
      (xs₀ : HList (Tys.denote (W₀.instW R C).env (shape.getD k []))) (env : Env N (W₀.instW R C).env Γ)
      (s₀ : L.St) (v : τ.value.denote (W₀.instW R C).env),
      Fn.apply (Alts.getV (W₀.instW R C).env shape k hk (brs.execU env)) xs₀ = some v →
      CtxRel (W₀.instW R C) st.resolve ctx env s₀.loc →
      (tagged = true → s₀.loc ls.head! = UInt64.ofNat (i + k)) →
      (variantOffset tagged vs (i + k)).2.length = (shape.getD k []).length →
      CtxRel (W₀.instW R C) st.resolve
        (fieldLocals ls (variantOffset tagged vs (i + k)).1 (variantOffset tagged vs (i + k)).2)
        (Env.ofHList (shape.getD k []) xs₀) s₀.loc →
      DestRes prog st d ss s₀ (words (W₀.instW R C) l τ.value v)

/-! ### The loop -/

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem vars_pure (ls : List Nat) : (vars ls).all pureE = true := by simp [vars, List.all_map, pureE]

theorem exec_brk (p : L.Prog) (n : Nat) (s : L.St) : (L.exec p (n + 1) .brk).run s = .ok (.brk, s) := by
  show (L.step p (L.exec p n) .brk).run s = _; rfl

omit [TypeNames N] [Repr N] [DecidableEq N] in
/-- An iteration of the loop which continues: the body, the update, then the loop again -/
theorem DestRes.while_cont_iter {st : St N} {d : Dest} {c cnd : L.Cond} (hc : pureC c = true) (hcnd : pureC cnd = true)
    {sb upd dn : List L.Stmt} {s₀ s₁ s₂ : L.St} {ws : List L.Word} (hcv : cval s₀.loc c = true)
    (hsb : RunsTo prog sb s₀ .normal s₁) (hcf : cval s₁.loc cnd = true) (hupd : RunsTo prog upd s₁ .normal s₂)
    (hfr : Frame st.next s₀ s₂)
    (h : DestRes prog st d [.while c (seqOf (sb ++ [.ite cnd (seqOf upd) (seqOf dn)]))] s₂ ws) :
    DestRes prog st d [.while c (seqOf (sb ++ [.ite cnd (seqOf upd) (seqOf dn)]))] s₀ ws := by
  have hbody : RunsTo prog (sb ++ [.ite cnd (seqOf upd) (seqOf dn)]) s₀ .normal s₂ :=
    RunsTo.append hsb (RunsTo.single (RunsTo.ite_true hcnd hcf hupd))
  cases d with
  | ret =>
    obtain ⟨s₃, h₃, hm⟩ := h
    exact ⟨s₃, RunsTo.while_cont hc hcv hbody h₃, hm.trans hfr.1⟩
  | locals ls =>
    obtain ⟨s₃, h₃, hm, hout, hmap⟩ := h
    exact ⟨s₃, RunsTo.while_cont hc hcv hbody h₃, hm.trans hfr.1,
      fun y hy hyl => (hout y hy hyl).trans (hfr.2 y hy), hmap⟩
  | discard =>
    obtain ⟨s₃, h₃, hfr₃⟩ := h
    exact ⟨s₃, RunsTo.while_cont hc hcv hbody h₃, Frame.trans hfr hfr₃ (Nat.le_refl _)⟩

omit [TypeNames N] [Repr N] [DecidableEq N] in
/-- The last iteration of the loop: the body, then the value to the destination and `break` -/
theorem DestRes.while_done {st : St N} {d : Dest} {c cnd : L.Cond} (hc : pureC c = true) (hcnd : pureC cnd = true)
    {sb upd dn : List L.Stmt} {s₀ s₁ : L.St} {ws : List L.Word} (hcv : cval s₀.loc c = true)
    (hsb : RunsTo prog sb s₀ .normal s₁) (hcf : cval s₁.loc cnd = false) (hfr : Frame st.next s₀ s₁)
    (h : DestRes prog st d dn s₁ ws) :
    DestRes prog st d [.while c (seqOf (sb ++ [.ite cnd (seqOf upd) (seqOf (dn ++ [.brk]))]))] s₀ ws := by
  cases d with
  | ret =>
    obtain ⟨s₂, h₂, hm⟩ := h
    have hbody : RunsTo prog (sb ++ [.ite cnd (seqOf upd) (seqOf (dn ++ [.brk]))]) s₀ (.ret ws) s₂ :=
      RunsTo.append hsb (RunsTo.single (RunsTo.ite_false hcnd hcf (RunsTo.append_exit (by simp) h₂)))
    exact ⟨s₂, RunsTo.while_ret hc hcv hbody, hm.trans hfr.1⟩
  | locals ls =>
    obtain ⟨s₂, h₂, hm, hout, hmap⟩ := h
    have hbody : RunsTo prog (sb ++ [.ite cnd (seqOf upd) (seqOf (dn ++ [.brk]))]) s₀ .brk s₂ :=
      RunsTo.append hsb (RunsTo.single (RunsTo.ite_false hcnd hcf
        (RunsTo.append h₂ (RunsTo.single ⟨1, exec_brk prog 0 s₂⟩))))
    exact ⟨s₂, RunsTo.while_brk hc hcv hbody, hm.trans hfr.1, fun y hy hyl => (hout y hy hyl).trans (hfr.2 y hy), hmap⟩
  | discard =>
    obtain ⟨s₂, h₂, hfr₂⟩ := h
    have hbody : RunsTo prog (sb ++ [.ite cnd (seqOf upd) (seqOf (dn ++ [.brk]))]) s₀ .brk s₂ :=
      RunsTo.append hsb (RunsTo.single (RunsTo.ite_false hcnd hcf
        (RunsTo.append h₂ (RunsTo.single ⟨1, exec_brk prog 0 s₂⟩))))
    exact ⟨s₂, RunsTo.while_brk hc hcv hbody, Frame.trans hfr hfr₂ (Nat.le_refl _)⟩

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The layout of a `ControlFlow` -/
theorem layout_cf {st : St N} (hres : st.resolve = subst R C) {α β : Ty N} {la lb : Layout}
    (hla : layout st.resolve α = .ok la) (hlb : layout st.resolve β = .ok lb) :
    layout st.resolve (.controlFlow α β) = .ok (.cf la lb) := by
  rw [layout_eq R C st hres] at hla hlb ⊢
  simp only [subst, layoutAt, hla, hlb, Bind.bind, Except.bind, Pure.pure, Except.pure]

omit [Repr F] [Repr G] in
/-- The compiled loop: by the partial correctness of the unchecked loop, from a state whose
loop locals hold the words of the state of the loop -/
theorem loop_run {Γ : List (Ty N)} {α β : Ty N} {Δ : List (Ty N)} {st st₁ st₂ st₃ : St N} {ctx : Ctx}
    (hres : st.resolve = subst R C) (hctxb : CtxBelow ctx st.next) {d : Dest} {lb : Layout}
    (hd : DestOK ctx st lb d) (p : Pat N α Δ)
    (body : Stmt N F G (W₀.instW R C).env (Δ ++ Γ) (.result (.controlFlow α β)))
    {la : Layout} (hla : layout st.resolve α = .ok la) (hlb : layout st.resolve β = .ok lb)
    {stl : List Nat} (hstl : stl.Nodup) (hstll : stl.length = la.size)
    (hstlr : ∀ x ∈ stl, st.next ≤ x ∧ x < st₁.next) (hst₁ : StOK st st₁)
    {vs : List (List Nat)} (hvs : bindPat st₁.resolve p stl = .ok vs)
    {cf : List Nat} (hf : fresh st₁ (1 + la.size + lb.size) = (cf, st₂))
    {sb : List L.Stmt} (hB : StmtRes W₀ R C prog st₂ (vs ++ ctx) (.locals cf) sb st₃ (.cf la lb) body.execU)
    (env : Env N (W₀.instW R C).env Γ) :
    ∀ (x : α.denote (W₀.instW R C).env) (r : β.denote (W₀.instW R C).env),
      loopU (fun x => body.execU ((p.bindEnv x).append env)) x = some r →
      ∀ (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx env s₀.loc →
      stl.map s₀.loc = words (W₀.instW R C) la α x →
      DestRes prog st d [.while (.cmp .eq (word 0) (word 0))
        (seqOf (sb ++ [.ite (.cmp .eq (.var cf.head!) (word 0)) (seqOf (sets stl (vars ((cf.drop 1).take la.size))))
          (seqOf (yield d (vars (cf.drop (1 + la.size))) ++ [.brk]))]))] s₀ (words (W₀.instW R C) lb β r) := by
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
  have hvs_mem := (bindPat_mem st₁.resolve).1 p stl vs hvs
  have hlenw : ∀ x, (words (W₀.instW R C) la α x).length = la.size := words_len W₀ R C hres hla
  have hlenwb : ∀ x, (words (W₀.instW R C) lb β x).length = lb.size := words_len W₀ R C hres hlb
  intro x r hloop
  refine IR.loopU.partial_correctness _ (fun x r => ∀ (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx env s₀.loc →
    stl.map s₀.loc = words (W₀.instW R C) la α x → DestRes prog st d [.while (.cmp .eq (word 0) (word 0))
      (seqOf (sb ++ [.ite (.cmp .eq (.var (c₀ :: cf').head!) (word 0))
        (seqOf (sets stl (vars (((c₀ :: cf').drop 1).take la.size))))
        (seqOf (yield d (vars ((c₀ :: cf').drop (1 + la.size))) ++ [.brk]))]))] s₀ (words (W₀.instW R C) lb β r))
    ?_ x r hloop
  intro loopU' ihl x r hstep s₀ hc hstl₀
  obtain ⟨cfv, hbody, hmatch⟩ := Option.bind_eq_some_iff.mp hstep
  -- the body, from `s₀`
  have hc' : CtxRel (W₀.instW R C) st₂.resolve (vs ++ ctx) ((p.bindEnv x).append env) s₀.loc := by
    rw [hst₂.2.1]
    refine CtxRel_append vs ctx _ _ hvsl ?_ ?_
    · exact (bindPat_ctx W₀ R C (hst₁.res hres)).1 p stl vs hvs la (by rw [hst₁.2.1]; exact hla) x s₀.loc hstl₀
    · rw [hst₁.2.1]; exact hc
  obtain ⟨s₁, hrun₁, hm₁, hout₁, hmap₁⟩ := hB.2 _ s₀ hc' cfv hbody
  have hfr₁ : Frame st.next s₀ s₁ := ⟨hm₁, fun y hy => hout₁ y (by have := hst₂'.1; omega)
    (fun hyl => by have := (hcfr y hyl).1; have := hst₁.1; omega)⟩
  simp only [List.map_cons, List.drop_succ_cons, List.drop_zero] at hmap₁ ⊢
  have hcv₀ : cval s₀.loc (.cmp .eq (word 0) (word 0)) = true := rfl
  cases cfv with
  | cont x' =>
    try simp only at hmatch
    simp only [Ty.value, words] at hmap₁
    simp only [List.cons_append, List.cons.injEq] at hmap₁
    obtain ⟨hc₀v, hcf'⟩ := hmap₁
    -- the update: the loop locals take the new state
    have hupdlen : stl.length = (vars (cf'.take la.size)).length := by
      simp only [vars, List.length_map, List.length_take]; omega
    obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog stl (vars (cf'.take la.size)) hupdlen hstl
      (vars_pure _) s₁ (fun loc hloc e he => by
        simp only [vars, List.mem_map] at he
        obtain ⟨c, hc, rfl⟩ := he
        have hc' : c ∈ c₀ :: cf' := List.mem_cons_of_mem _ (List.mem_of_mem_take hc)
        show loc c = s₁.loc c
        exact hloc c (fun hcl => by have := (hstlr c hcl).2; have := (hcfr c hc').1; omega))
    have hstl₂ : stl.map s₂.loc = words (W₀.instW R C) la α x' := by
      rw [hmap₂, vars_map_pval, List.map_take, hcf', List.take_left' (hlenw x')]
    have hfr₂ : Frame st.next s₀ s₂ := ⟨hm₂.trans hfr₁.1, fun y hy =>
      (hout₂ y (fun hyl => by have := (hstlr y hyl).1; omega)).trans (hfr₁.2 y hy)⟩
    have hc₂ : CtxRel (W₀.instW R C) st.resolve ctx env s₂.loc := CtxRel_frame W₀ R C hctxb hfr₂ hc
    refine DestRes.while_cont_iter prog rfl rfl hcv₀ hrun₁ ?_ hrun₂ hfr₂ (ihl x' r hmatch s₂ hc₂ hstl₂)
    simp only [cval, pval, L.Cmp.eval, word]
    rw [show (c₀ :: cf').head! = c₀ from rfl, hc₀v]
    decide
  | done y =>
    obtain rfl : y = r := Option.some.inj hmatch
    simp only [Ty.value, words] at hmap₁
    simp only [List.cons_append, List.cons.injEq] at hmap₁
    obtain ⟨hc₀v, hcf'⟩ := hmap₁
    have hdrop : (cf'.drop la.size).map s₁.loc = words (W₀.instW R C) lb β y := by
      rw [List.map_drop, hcf', List.drop_left' (by simp [zeros])]
    have hy : DestRes prog st d (yield d (vars (cf'.drop la.size))) s₁ (words (W₀.instW R C) lb β y) := by
      rw [← hdrop, ← vars_map_pval]
      refine yield_ok prog hd _ st₂.next (vars_pure _) ?_ ?_ s₁
      · intro e he
        simp only [vars, List.mem_map] at he
        obtain ⟨c, hc, rfl⟩ := he
        have hc' : c ∈ c₀ :: cf' := List.mem_cons_of_mem _ (List.mem_of_mem_drop hc)
        refine Or.inr ⟨?_, ?_⟩
        · have := (hcfr c hc').1; have := hst₁.1; omega
        · have h2 := (hcfr c hc').2
          rw [hn₂]
          exact h2
      · simp only [vars, List.length_map, List.length_drop]; omega
    rw [show 1 + la.size = la.size + 1 by omega, List.drop_succ_cons]
    refine DestRes.while_done prog rfl rfl hcv₀ hrun₁ ?_ hfr₁ hy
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

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem Fn.all_map_zip {A B : Type} (Q : A → B → Prop) :
    ∀ (Δ : List Type) (a : Fn Δ A) (b : Fn Δ B), (∀ xs : HList Δ, Q (Fn.apply a xs) (Fn.apply b xs)) →
      Fn.all (Fn.map (fun p => Q p.1 p.2) (Fn.zip a b))
  | [], _, _, h => h HList.nil
  | _ :: Δ, a, b, h => fun x => Fn.all_map_zip Q Δ (a x) (b x) (fun xs => h (x ::ₕ xs))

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

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- Two families of alternatives over equal lists of types, related pointwise on their
alternatives (on heterogeneously equal fields), are related under `Alts.all` -/
theorem alts_rel_gen {A B : Type} (Q : A → B → Prop) (L₀ L : List (List Type)) (hL : L₀ = L)
    (E : Alts L A) (U₀ : Alts L₀ B)
    (hall : ∀ (k : Nat) (hk : k < L.length) (hk₀ : k < L₀.length) (xs : HList (L.getD k []))
      (xs₀ : HList (L₀.getD k [])), HEq xs xs₀ → Q (Fn.apply (Alts.get L k hk E) xs) (Fn.apply (Alts.get L₀ k hk₀ U₀) xs₀)) :
    Alts.all (Alts.map (fun p => Q p.1 p.2) (Alts.zip E (hL ▸ U₀))) := by
  subst hL
  induction L₀ with
  | nil => trivial
  | cons Δ L ih =>
    obtain ⟨a, as⟩ := E
    obtain ⟨b, bs⟩ := U₀
    simp only [Alts.zip, Alts.map, Alts.all]
    refine ⟨Fn.all_map_zip Q _ a b (fun xs => hall 0 (Nat.succ_pos _) (Nat.succ_pos _) xs xs HEq.rfl),
      ih bs as (fun k hk hk₀ xs xs₀ hx => hall (k + 1) (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hk₀) xs xs₀ hx)⟩

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The locals of the fields of a variant, slices of the locals of the scrutinee -/
theorem CtxRel_fields {st : St N} (hres : st.resolve = subst R C) :
    ∀ (tys : List (Ty N)) (ls' : List Layout) (env' : Env N (W₀.instW R C).env tys) (ls : List Nat) (off : Nat)
      (pre post : List L.Word) (loc : L.Locals),
      layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls' → pre.length = off →
      ls.map loc = pre ++ wordsEnvL (W₀.instW R C) ls' tys env' ++ post →
      CtxRel (W₀.instW R C) st.resolve (fieldLocals ls off (ls'.map Layout.size)) env' loc
  | [], _, .nil, _, _, _, _, _, hls, _, _ => by
    obtain rfl := layoutsAt_nil _ _ hls
    exact CtxRel_nil
  | τ :: tys, ls', .cons x xs, ls, off, pre, post, loc, hls, hpre, hw => by
    simp only [substs] at hls
    obtain ⟨l, ls'', rfl, hl, hls''⟩ := layoutsAt_cons _ _ _ _ hls
    simp only [List.map_cons, fieldLocals]
    have hlen := words_len W₀ R C hres (by rw [layout_eq R C st hres]; exact hl) x
    simp only [wordsEnvL] at hw
    refine CtxRel_cons _ x ?_ ?_
    · intro l' hl'
      rw [layout_eq R C st hres, hl] at hl'
      simp only [Except.ok.injEq] at hl'
      subst hl'
      rw [List.map_take, List.map_drop, hw, List.drop_append_of_le_length (by simp; omega), List.drop_left' hpre,
        List.append_assoc, List.take_left' hlen]
    · refine CtxRel_fields hres tys ls'' xs ls (off + l.size) (pre ++ words (W₀.instW R C) l τ x) post loc hls''
        (by simp [hpre, hlen]) ?_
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
          st.resolve (shape.getD k [])[j] =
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

omit [DecidableEq N] in
/-- A division routine on the values of two expressions, its result to the destination -/
theorem StmtRes.divcall {Γ : List (Ty N)} {τ : Ty N} {st : St N} {ctx : Ctx} (hctxb : CtxBelow ctx st.next)
    {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {va vb : Val N}
    {wa wb : Env N (W₀.instW R C).env Γ → L.Word}
    (hA : ExprRes W₀ R C prog st ctx va (fun env => [wa env]))
    (hB : ExprRes W₀ R C prog va.st ctx vb (fun env => [wb env])) {a' b' : L.Expr}
    (ha' : va.vals = [a']) (hb' : vb.vals = [b']) (name : String) (f : L.Word → L.Word → L.Word)
    (hrun : ∀ (a b : L.Word) (mem : L.Mem), b ≠ 0 → ∃ n, L.run prog n name [a, b] mem = .ok ([f a b], mem))
    {st₂ : St N} {ls : List Nat} (hf : fresh vb.st 1 = (ls, st₂))
    {val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)}
    (hval : ∀ env v, val env = some v →
      wb env ≠ 0 ∧ words (W₀.instW R C) l τ.value v = [f (wa env) (wb env)])
    (hlen : ∀ x, (words (W₀.instW R C) l τ.value x).length = l.size) (hl : l = .word) :
    StmtRes W₀ R C prog st ctx d (va.stmts ++ vb.stmts ++ [.call ls name [a', b']] ++ yield d (vars ls)) st₂ l val := by
  subst hl
  have hf' := fresh_spec vb.st 1
  rw [hf] at hf'; simp only at hf'
  obtain ⟨hnd, hlsl, hrange, hn₂, hr₂, hrC₂⟩ := hf'
  obtain ⟨hst, hra, hrb, hrun2⟩ := ExprRes.seq W₀ R C prog hctxb hA hB
  have hst₂ : StOK vb.st st₂ := ⟨by omega, hr₂, hrC₂⟩
  refine StmtRes.ofRun W₀ R C prog hd _ (vars ls) (hst.trans hst₂) (vars_pure _) ?_ hlen ?_
  · intro e' he'
    simp only [vars, List.mem_map] at he'
    obtain ⟨x, hx, rfl⟩ := he'
    exact Or.inr ⟨Nat.le_trans hst.1 (hrange x hx).1, by rw [hn₂]; exact (hrange x hx).2⟩
  · intro env s₀ hc v hv
    obtain ⟨hne, hw⟩ := hval env v hv
    obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hrun2 env s₀ hc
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
      ⟨hm.trans hfr₁.1, fun x hx => ?_⟩, ?_⟩
    · exact (hout x (fun hxl => by have := (hrange x hxl).1; have := hst.1; omega)).trans (hfr₁.2 x hx)
    · rw [vars_map_pval, hmap, hw]

/-! ### The cases proven apart -/

include hplat in
theorem lift_case {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx}
    (hctxb : CtxBelow ctx st.next) {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)}
    (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N)) (τ : Ty N) (h₁ : _) (h₂ : _)
    (args : IExprs N F G (W₀.instW R C).env Γ inputs) (hstd : args.std) (hcal : args.callees W₀ R C prog)
    (ss : List L.Stmt) (st' : St N)
    (h : stmt st ctx d (.call (.prim .lift) targs cargs inputs τ h₁ h₂ args) = .ok (ss, st'))
    (hl : layout st.resolve (Ty.result τ).value = .ok l) :
    StmtRes W₀ R C prog st ctx d ss st' l (Stmt.call (.prim .lift) targs cargs inputs τ h₁ h₂ args).execU := by
  simp only [Ty.value] at hl
  simp only [stmt, Bind.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i u hsig
    split at h
    · cases h
    · rename_i as has
      simp only [CompileL.call, Pure.pure, Except.pure] at h
      cases h
      -- the signature: one argument, of the type of the result
      simp only [checkSig, resolveArgs_eq st R C hres hresC, Bind.bind, Except.bind] at hsig
      split at hsig
      · cases hsig
      · rename_i u₁ hin
        have hin' := checkTys_ok st _ _ hin
        have hout := checkTy_ok st _ _ hsig
        simp only [List.map, List.length_singleton] at hin' hout
        obtain ⟨hlen, hk⟩ := hin'
        obtain ⟨α, rfl⟩ : ∃ α, inputs = [α] := by
          cases inputs with
          | nil => simp at hlen
          | cons a t =>
            cases t with
            | nil => exact ⟨a, rfl⟩
            | cons => simp at hlen
        have hα := hk 0 (by simp) (by simp)
        rw [hres] at hα hout
        simp only [subst, Ty.result.injEq, List.getElem_cons_zero] at hα hout
        have hατ : subst R C α = subst R C τ := hα.trans hout.symm
        -- the layouts
        have hla : layoutAt (layoutF (maxDepth - 1)) (subst R C α) = .ok l := by
          rw [hατ, ← layout_eq R C st hres]; exact hl
        have hls : layoutsAt (layoutF (maxDepth - 1)) (substs R C [α]) = .ok [l] := by
          simp only [substs, layoutsAt, hla, Bind.bind, Except.bind, Pure.pure, Except.pure]
        have hA := (expr_correct_aux W₀ R C prog hplat (sizeOf args)).2.1 st hres hresC ctx hctxb args (Nat.le_refl _)
          hstd hcal as has [l] hls
        refine StmtRes.ofExpr W₀ R C prog hd hA ?_ (words_len W₀ R C hres hl)
        intro env v hv
        rw [Stmt.execU_call] at hv
        have hατ' : α.denote (W₀.instW R C).env = τ.denote (W₀.instW R C).env := by
          show α.denote (Ty.argEnv W₀.env R C) = τ.denote (Ty.argEnv W₀.env R C)
          rw [← denote_subst, ← denote_subst, hατ]
        generalize hxs : args.denote env = xs at hv ⊢
        cases xs with
        | cons x xs' =>
          cases xs'
          simp only [wordsEnvL, List.append_nil]
          have hA₁ : α.denote (W₀.instW R C).env = tyAt (Ty.argEnv (W₀.instW R C).env targs cargs).types 0 := by
            have := h₁
            simp only [Tys.denote, Tys.denoteD, Ty.denoteD, List.cons.injEq] at this
            exact this.1
          have hvx : HEq v x := lift_model h₁ (hA₁.symm.trans hατ') h₂ _ v hv _ hA₁ x HEq.rfl
          rw [words_instW, words_instW]
          exact words_congr W₀ l _ _ hατ _ _ ((cast_heq _ _).trans (hvx.symm.trans (cast_heq _ _).symm))

include hplat in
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
  obtain ⟨rfl, _⟩ := layoutAt_scalar _ _ _ hl
  simp only [stmt, Bind.bind, Except.bind] at h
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
        have hA := expr_correct W₀ R C prog hplat st hres hresC ctx hctxb a hstd.1 hcal.1 va hva .word
          (by rw [layout_eq R C st hres]; exact layoutAt_scalar_ok _ _ hb)
        split at h
        · cases h
        · rename_i vb hvb
          have hB := expr_correct W₀ R C prog hplat va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b
            hstd.2 hcal.2 vb hvb .word (by rw [layout_eq R C va.st (hA.1.res hres)]; exact layoutAt_scalar_ok _ _ hbr)
          split at h
          · cases h
          · rename_i r hr
            obtain ⟨a', b', st₁, ss₁⟩ := r
            obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
            have hwA : ExprRes W₀ R C prog st ctx va (fun env => [scalarWord ty (a.denote env)]) :=
              ExprRes.congr W₀ R C prog hA (fun env loc hw => by rw [hw]; unfold_words)
            have hwB : ExprRes W₀ R C prog va.st ctx vb (fun env => [scalarWord (op.rhsTy ty) (b.denote env)]) :=
              ExprRes.congr W₀ R C prog hB (fun env loc hw => by rw [hw]; unfold_words)
            have hlen : ∀ x, (words (W₀.instW R C) Layout.word (Ty.result (.scalar ty)).value x).length =
                Layout.word.size := fun x => by unfold_words; rfl
            have hseq := ExprRes.seq W₀ R C prog hctxb hwA hwB
            have hvals : ∀ env (s : L.St), CtxRel (W₀.instW R C) st.resolve ctx env s.loc →
                ∃ s₁, RunsTo prog (va.stmts ++ vb.stmts) s .normal s₁ ∧ Frame st.next s s₁ ∧
                  pval s₁.loc a' = scalarWord ty (a.denote env) ∧
                  pval s₁.loc b' = scalarWord (op.rhsTy ty) (b.denote env) := by
              intro env s hc
              obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hseq.2.2.2 env s hc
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
                (mem_single (readsIn_norm _ _ (readsIn_bin _ _ _ hra hrb))) hlen (fun env s₀ hc v hv => ?_)
              obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hvals env s₀ hc
              refine ⟨s₁, hrun₁, hfr₁, ?_⟩
              simp only [Stmt.execU] at hv
              simp only [List.map, pval_norm, pval, L.BinOp.eval, hwa, hwb]
              unfold_words
              rw [← scalarWord_add hplat ty hb, hv]; rfl
            | sub =>
              simp only [divCall, scalarOp, eq_false h128, ↓reduceIte, Pure.pure, Except.pure] at h
              cases h
              refine StmtRes.ofRun W₀ R C prog hd _ [norm ty (.bin .sub a' b')] hst
                (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact pureE_norm _ _ (by simp [pureE, hpa, hpb]))
                (mem_single (readsIn_norm _ _ (readsIn_bin _ _ _ hra hrb))) hlen (fun env s₀ hc v hv => ?_)
              obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hvals env s₀ hc
              refine ⟨s₁, hrun₁, hfr₁, ?_⟩
              simp only [Stmt.execU] at hv
              simp only [List.map, pval_norm, pval, L.BinOp.eval, hwa, hwb]
              unfold_words
              rw [← scalarWord_sub hplat ty hb, hv]; rfl
            | mul =>
              simp only [divCall, scalarOp, eq_false h128, ↓reduceIte, Pure.pure, Except.pure] at h
              cases h
              refine StmtRes.ofRun W₀ R C prog hd _ [norm ty (.bin .mul a' b')] hst
                (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact pureE_norm _ _ (by simp [pureE, hpa, hpb]))
                (mem_single (readsIn_norm _ _ (readsIn_bin _ _ _ hra hrb))) hlen (fun env s₀ hc v hv => ?_)
              obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hvals env s₀ hc
              refine ⟨s₁, hrun₁, hfr₁, ?_⟩
              simp only [Stmt.execU] at hv
              simp only [List.map, pval_norm, pval, L.BinOp.eval, hwa, hwb]
              unfold_words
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
                refine StmtRes.divcall W₀ R C prog hctxb hd hwA hwB ha' hb' "__udiv64" (· / ·) hdiv.1 hf ?_ hlen rfl
                intro env v hv
                simp only [Stmt.execU] at hv
                obtain ⟨hne, hw⟩ := scalarWord_div hplat t hb _ _ v hv
                exact ⟨hne, by unfold_words; rw [hw]⟩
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
                refine StmtRes.divcall W₀ R C prog hctxb hd hwA hwB ha' hb' "__urem64" (· % ·) hdiv.2 hf ?_ hlen rfl
                intro env v hv
                simp only [Stmt.execU] at hv
                obtain ⟨hne, hw⟩ := scalarWord_rem hplat t hb _ _ v hv
                exact ⟨hne, by unfold_words; rw [hw]⟩
            | shl rhs =>
              simp only [divCall, scalarOp, eq_false h128, ↓reduceIte, Pure.pure, Except.pure] at h
              cases h
              refine StmtRes.ofRun W₀ R C prog hd _ [norm ty (.bin .shl a' b')] hst
                (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact pureE_norm _ _ (by simp [pureE, hpa, hpb]))
                (mem_single (readsIn_norm _ _ (readsIn_bin _ _ _ hra hrb))) hlen (fun env s₀ hc v hv => ?_)
              obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hvals env s₀ hc
              refine ⟨s₁, hrun₁, hfr₁, ?_⟩
              simp only [Stmt.execU] at hv
              simp only [List.map, pval_norm, pval, L.BinOp.eval, hwa, hwb]
              unfold_words
              rw [scalarWord_shl hplat ty rhs hb hbr _ _ v hv]
            | shr rhs =>
              simp only [divCall, scalarOp, eq_false h128, ↓reduceIte] at h
              cases ty with
              | u t =>
                simp only [isSigned, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                refine StmtRes.ofRun W₀ R C prog hd _ [.bin .shr a' b'] hst
                  (by simp [pureE, hpa, hpb]) (mem_single (readsIn_bin _ _ _ hra hrb)) hlen (fun env s₀ hc v hv => ?_)
                obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hvals env s₀ hc
                refine ⟨s₁, hrun₁, hfr₁, ?_⟩
                simp only [Stmt.execU] at hv
                simp only [List.map, pval, L.BinOp.eval, hwa, hwb]
                unfold_words
                rw [scalarWord_shr_u hplat t rhs hb hbr _ _ v hv]
              | i t =>
                simp only [isSigned, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                refine StmtRes.ofRun W₀ R C prog hd _
                  [.bin .sub (.bin .shr (.bin .add a' (word (2 ^ 63))) b') (.bin .shr (word (2 ^ 63)) b')] hst
                  (by simp [pureE, pureE_word, hpa, hpb])
                  (mem_single (readsIn_bin _ _ _ (readsIn_bin _ _ _ (readsIn_bin _ _ _ hra (readsIn_word _ _ _ _)) hrb)
                    (readsIn_bin _ _ _ (readsIn_word _ _ _ _) hrb))) hlen (fun env s₀ hc v hv => ?_)
                obtain ⟨s₁, hrun₁, hfr₁, hwa, hwb⟩ := hvals env s₀ hc
                refine ⟨s₁, hrun₁, hfr₁, ?_⟩
                simp only [Stmt.execU] at hv
                simp only [List.map, pval, L.BinOp.eval, pval_word, hwa, hwb]
                unfold_words
                rw [scalarWord_shr_i hplat t rhs hb hbr _ _ v hv]

include hplat in
theorem neg_case {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx}
    (hctxb : CtxBelow ctx st.next) {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)}
    (ty : IScalarTy) (a : IExpr N F G (W₀.instW R C).env Γ (.scalar (.i ty)))
    (hstd : a.std) (hcal : a.callees W₀ R C prog)
    (ss : List L.Stmt) (st' : St N) (h : stmt st ctx d (.neg ty a) = .ok (ss, st'))
    (hl : layout st.resolve (Ty.result (.scalar (.i ty))).value = .ok l) :
    StmtRes W₀ R C prog st ctx d ss st' l (Stmt.neg ty a).execU := by
  simp only [Ty.value] at hl
  rw [layout_eq R C st hres] at hl
  obtain ⟨rfl, _⟩ := layoutAt_scalar _ _ _ hl
  simp only [stmt, Bind.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i hc
    have hb := check64_ok _ hc
    split at h
    · cases h
    · rename_i va hva
      have hA := expr_correct W₀ R C prog hplat st hres hresC ctx hctxb a hstd hcal va hva .word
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
          (fun x => by unfold_words; rfl) (fun env s₀ hc v hv => ?_)
        obtain ⟨s₁, hrun₁, hfr₁, hw⟩ := hA.2.2.2 env s₀ hc
        rw [ha'] at hw
        simp only [List.map, words, List.cons.injEq, and_true] at hw
        refine ⟨s₁, hrun₁, hfr₁, ?_⟩
        simp only [Stmt.execU] at hv
        simp only [List.map, pval_norm, pval, L.BinOp.eval, pval_word, hw]
        unfold_words
        rw [scalarWord_neg hplat ty hb _ v hv]

include hplat in
theorem loop_case {n : Nat} (ih : StmtP (F := F) (G := G) W₀ R C prog n) {st : St N} (hres : st.resolve = subst R C)
    (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {d : Dest} {l : Layout}
    (hd : DestOK ctx st l d) {Γ : List (Ty N)} {α β : Ty N} {Δ : List (Ty N)} (p : Pat N α Δ)
    (init : IExpr N F G (W₀.instW R C).env Γ α)
    (body : Stmt N F G (W₀.instW R C).env (Δ ++ Γ) (.result (.controlFlow α β))) (hsz : sizeOf body ≤ n)
    (hstd : init.std ∧ body.std) (hcal : init.callees W₀ R C prog ∧ body.callees W₀ R C prog)
    (ss : List L.Stmt) (st' : St N) (h : stmt st ctx d (.loop p init body) = .ok (ss, st'))
    (hl : layout st.resolve (Ty.result β).value = .ok l) :
    StmtRes W₀ R C prog st ctx d ss st' l (Stmt.loop p init body).execU := by
  simp only [Ty.value] at hl
  simp only [stmt, Bind.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i na hna
    obtain ⟨la, hla, rfl⟩ := slots_ok st.resolve α na hna
    split at h
    · cases h
    · rename_i nb hnb
      obtain ⟨lb, hlb, rfl⟩ := slots_ok st.resolve β nb hnb
      have hl' := hl
      rw [hlb] at hl'
      simp only [Except.ok.injEq] at hl'
      obtain rfl : lb = l := hl'
      split at h
      · cases h
      · rename_i v hv
        have hA := expr_correct W₀ R C prog hplat st hres hresC ctx hctxb init hstd.1 hcal.1 v hv la hla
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
        · rename_i vs hvs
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
          · rename_i r hb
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
              (.locals cf) (.cf la lb) hdcf body hsz hstd.2 hcal.2 sb st' hb
              (by rw [hst₂'.2.1]; exact layout_cf R C hres hla hlb)
            refine ⟨hst₂'.trans hB.1, fun env s₀ hc r hr => ?_⟩
            simp only [Stmt.execU] at hr
            obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
            obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA env s₀ hc
            beta_reduce at hw₁
            -- the initial state into the loop locals
            obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog stl v.vals hstll hnd hpA s₁
              (fun loc hloc e' he' => pval_frame ctx _ _ s₁.loc loc
                (fun ls' hls' x hx => hloc x (fun hxl => by
                  have := hctxb ls' hls' x hx; have := (hrange x hxl).1; have := hsA.1; omega))
                (fun x _ hx2 => hloc x (fun hxl => by have := (hrange x hxl).1; omega)) e' (hrA e' he'))
            have hfr₂ : Frame st.next s₀ s₂ := ⟨hm₂.trans hfr₁.1, fun x hx =>
              (hout₂ x (fun hxl => by have := (hrange x hxl).1; have := hsA.1; omega)).trans (hfr₁.2 x hx)⟩
            have hc₂ : CtxRel (W₀.instW R C) st.resolve ctx env s₂.loc := CtxRel_frame W₀ R C hctxb hfr₂ hc
            have hstl₂ : stl.map s₂.loc = words (W₀.instW R C) la α (init.denote env) := by rw [hmap₂, hw₁]
            have hstl_len : stl.length = la.size := by
              rw [hstll, ← List.length_map (f := pval s₁.loc), hw₁, words_len W₀ R C hres hla]
            have hloop := loop_run W₀ R C prog hres hctxb hd p body hla hlb hnd hstl_len hstlr hst₁' hvs hf₂ hB env _ r hr
              s₂ hc₂ hstl₂
            exact DestRes.after prog (RunsTo.append hrun₁ hrun₂) hfr₂ hloop

include hplat in
theorem switch_case {n : Nat} (ihb : BranchesP (F := F) (G := G) W₀ R C prog n) {st : St N} (hres : st.resolve = subst R C)
    (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {d : Dest} {l : Layout}
    (hd : DestOK ctx st l d) {Γ : List (Ty N)} {τ : Ty N} (T : TypeRef N) [inst : ElimFn N T]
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
  · rename_i u hshape
    split at h
    · cases h
    · rename_i r hadt
      obtain ⟨tagged, vs⟩ := r
      have hlay := adtLayout_ok _ _ _ _ _ _ hadt
      split at h
      · cases h
      · rename_i v hv
        have hA := expr_correct W₀ R C prog hplat st hres hresC ctx hctxb scrut hstd.1 hcal.1 v hv _ hlay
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
        · rename_i r hbr
          obtain ⟨sb, st₂⟩ := r
          simp only [Pure.pure, Except.pure] at h
          cases h
          -- the layout of the scrutinee
          have hlay' := hlay
          rw [layout_eq R C st hres] at hlay'
          simp only [subst] at hlay'
          obtain ⟨hrep, vs', he, hvs⟩ := layoutAt_adt _ _ _ _ _ hlay'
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
          have hB := ihb st₁ (hst₁'.res hres) (hst₁'.resC hresC) ctx (hctxb.mono hst₁'.1) d l ls hd₁ hls_below brs hsz
            hstd.2 hcal.2 tagged vs 0 (by omega) (fun ht => by rw [htg] at ht; simp at ht; omega) sb st' hbr
            (by rw [hst₁'.2.1]; exact hl)
          refine ⟨hst₁'.trans hB.1, fun env s₀ hc r hr => ?_⟩
          simp only [Stmt.execU] at hr
          obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
          obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA env s₀ hc
          beta_reduce at hw₁
          obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog ls v.vals hlsl hnd hpA s₁
            (fun loc hloc e' he' => pval_frame ctx _ _ s₁.loc loc
              (fun ls' hls' x hx => hloc x (fun hxl => by
                have := hctxb ls' hls' x hx; have := (hrange x hxl).1; have := hsA.1; omega))
              (fun x _ hx2 => hloc x (fun hxl => by have := (hrange x hxl).1; omega)) e' (hrA e' he'))
          have hfr₂ : Frame st.next s₀ s₂ := ⟨hm₂.trans hfr₁.1, fun x hx =>
            (hout₂ x (fun hxl => by have := (hrange x hxl).1; have := hsA.1; omega)).trans (hfr₁.2 x hx)⟩
          have hc₂ : CtxRel (W₀.instW R C) st₁.resolve ctx env s₂.loc := by
            rw [hst₁'.2.1]; exact CtxRel_frame W₀ R C hctxb hfr₂ hc
          refine DestRes.after prog (RunsTo.append hrun₁ hrun₂) hfr₂ (DestRes.mono prog hst₁'.1 ?_)
          -- the dispatch, by the naturality of the eliminator
          rw [hw₁] at hmap₂
          simp only [words] at hmap₂
          rw [elimWords_canon T] at hmap₂
          refine elim_rel (inst.elim _) (inst.elim_map _)
            (fun ws o => o = some r → ls.map s₂.loc = ws → DestRes prog st₁ d sb s₂ (words (W₀.instW R C) l τ.value r))
            (scrut.denote env) _ _ ?_ hr hmap₂
          refine alts_rel_gen
            (fun ws o => o = some r → ls.map s₂.loc = ws → DestRes prog st₁ d sb s₂ (words (W₀.instW R C) l τ.value r))
            _ _ hs _ _ (fun k hk hk₀ xs xs₀ hx => ?_)
          intro ho hls
          have hk' : k < (TypeRef.variants T).length := by simpa using hk
          have hk0' : k < shape.length := by simpa using hk₀
          -- the fields, at the types of the variant and of the branch
          generalize hxs' : cast (congrArg HList (getD_map_tys _ (TypeRef.variants T) k)) xs = xs'
          generalize hxs₀' : cast (congrArg HList (getD_map_tys _ shape k)) xs₀ = xs₀'
          have hx' : HEq xs' xs₀' := by
            rw [← hxs', ← hxs₀']
            exact (cast_heq _ _).trans (hx.trans (cast_heq _ _).symm)
          rw [apply_heq (getD_map_tys _ _ k) (get_getV _ (TypeRef.variants T) k hk hk' _)
            (hxs' ▸ (cast_heq _ _).symm)] at hls
          rw [apply_heq (getD_map_tys _ _ k) (get_getV _ shape k hk₀ hk0' _) (hxs₀' ▸ (cast_heq _ _).symm)] at ho
          erw [getV_alts ((W₀.instW R C).inst targs cargs (fun l' t y =>
              if _ : sizeOf l' < sizeOf vs then words (W₀.instW R C) l' t y else []))
            _ _ _ _ _ _ hk' hvlen.symm, Fn.apply_curry] at hls
          have hk'' : k < vs.length := by omega
          have hvsk : mapE (fun φ => layoutF (maxDepth - 1) (subst (substs R C targs) (cargs.map (substCArg C)) φ))
              ((TypeRef.variants T).getD k []) = .ok (vs.getD k []) := by
            rw [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ hk'']
            exact mapE_ok_getElem _ _ _ hvs k hk' hk''
          obtain ⟨hlenk, hkj⟩ := hshk k hk0'
          have hclo : FBelow (W₀.instW R C) (fun l' t y =>
              if _ : sizeOf l' < sizeOf vs then words (W₀.instW R C) l' t y else []) (sizeOf (vs.getD k [])) := by
            intro l' t y hl'
            have hlt : sizeOf l' < sizeOf vs := by
              have := List.sizeOf_lt_of_mem (List.getElem_mem hk'')
              rw [List.getD_eq_getElem _ _ hk''] at hl'; omega
            simp only [hlt, ↓reduceDIte]
          have hwf := wordsFields_ctor W₀ R C st hres targs cargs _ (vs.getD k []) (shape.getD k [])
            ((TypeRef.variants T).getD k []) hlenk hkj hclo (Env.ofHList _ xs₀') xs'
            (by rw [Env.toHList_ofHList]; exact hx'.symm)
          have hvk : (vs.getD k []).length = ((TypeRef.variants T).getD k []).length := mapE_length _ _ _ hvsk
          have hoff : (variantOffset tagged vs k).1 =
              ((if tagged then [UInt64.ofNat (0 + k)] else []) ++ zeros (0 + Layout.sizess (vs.take k))).length := by
            simp only [variantOffset, List.length_append, zeros, List.length_replicate, Layout.sizess_eq, Nat.zero_add]
            cases tagged <;> simp
          have hcf : CtxRel (W₀.instW R C) st₁.resolve
              (fieldLocals ls (variantOffset tagged vs (0 + k)).1 (variantOffset tagged vs (0 + k)).2)
              (Env.ofHList (shape.getD k []) xs₀') s₂.loc := by
            rw [Nat.zero_add, hst₁'.2.1]
            refine CtxRel_fields W₀ R C hres (shape.getD k []) (vs.getD k []) _ ls _ _
              (zeros (Layout.sizess (vs.drop (k + 1)))) s₂.loc
              (layoutsAt_of_checked R C st hres targs cargs _ _ _ hlenk hkj hvsk) hoff.symm ?_
            rw [hls, hwf]
          have htag : tagged = true → s₂.loc ls.head! = UInt64.ofNat (0 + k) := by
            intro ht
            simp only [ht, ↓reduceIte, List.singleton_append] at hls
            cases ls with
            | nil => simp at hls
            | cons l₀ ls' =>
              simp only [List.map_cons, List.cons_append, List.cons.injEq] at hls
              exact hls.1
          exact hB.2 k hk0' xs₀' env s₂ r ho hc₂ htag
            (by rw [Nat.zero_add]; show ((vs.getD k []).map Layout.size).length = _; rw [List.length_map, hvk, hlenk]) hcf

/-! ### The cases -/

include hplat in
theorem stmt_correct_aux (hdiv : DivOK prog) : ∀ (n : Nat),
    StmtP (F := F) (G := G) W₀ R C prog n ∧ BranchesP (F := F) (G := G) W₀ R C prog n
  | 0 => by
    refine ⟨?_, ?_⟩
    · intro st _ _ ctx _ d l _ Γ τ s hn; cases s <;> simp at hn
    · intro st _ _ ctx _ d l ls _ _ Γ shape τ brs hn; cases brs <;> simp at hn
  | n + 1 => by
    obtain ⟨ihs, ihb⟩ := stmt_correct_aux hdiv n
    refine ⟨?_, ?_⟩
    · intro st hres hresC ctx hctxb d l hd Γ τ s hsz hstd hcal ss st' h hl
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
              have hA := expr_correct W₀ R C prog hplat st hres hresC ctx hctxb e hstd hcal v hv l
                (by cases τ <;> first | exact hl | simp [Ty.isResult] at hτ)
              refine StmtRes.ofExpr W₀ R C prog hd hA ?_ (words_len W₀ R C hres hl)
              intro env x hx
              simp only [Stmt.execU] at hx
              cases τ <;> simp only [Ty.toValue, Option.some.injEq] at hx <;> (try simp [Ty.isResult] at hτ) <;>
                first | (subst hx; rfl) | rfl
      | ret e =>
          simp only [Stmt.std] at hstd
          simp only [Stmt.callees] at hcal
          simp only [stmt, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i v hv
            simp only [Pure.pure, Except.pure] at h
            cases h
            have hA := expr_correct W₀ R C prog hplat st hres hresC ctx hctxb e hstd hcal v hv l hl
            refine StmtRes.ofExpr W₀ R C prog hd hA ?_ (words_len W₀ R C hres hl)
            intro env x hx
            simp only [Stmt.execU, Option.some.injEq] at hx
            subst hx; rfl
      | fail τ' err =>
          simp only [stmt, Pure.pure, Except.pure] at h
          cases h
          exact ⟨StOK.refl _, fun env s₀ _ v hv => by simp [Stmt.execU] at hv⟩
      | letVal e p k =>
          rename_i α Δ
          simp only [Stmt.std] at hstd
          simp only [Stmt.callees] at hcal
          simp only [stmt, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i nα hnα
            obtain ⟨lα, hlα, rfl⟩ := slots_ok st.resolve α nα hnα
            split at h
            · cases h
            · rename_i v hv
              have hA := expr_correct W₀ R C prog hplat st hres hresC ctx hctxb e hstd.1 hcal.1 v hv lα hlα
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
                    (by simp at hsz; omega) hstd.2 hcal.2 sk st' hk (by rw [hst₁'.2.1]; exact hl)
                  refine ⟨hst₁'.trans hK.1, fun env s₀ hc x hx => ?_⟩
                  obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
                  obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA env s₀ hc
                  -- the materialisation
                  have hlenv : stl.length = v.vals.length := hlsl
                  obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog stl v.vals hlenv hnd hpA s₁
                    (fun loc hloc e' he' => pval_frame ctx _ _ s₁.loc loc
                      (fun ls' hls' x hx => hloc x (fun hxl => by
                        have := hctxb ls' hls' x hx; have := (hrange x hxl).1; have := hsA.1; omega))
                      (fun x _ hx2 => hloc x (fun hxl => by have := (hrange x hxl).1; omega)) e' (hrA e' he'))
                  have hfr₂ : Frame st.next s₀ s₂ := ⟨hm₂.trans hfr₁.1, fun x hx =>
                    (hout₂ x (fun hxl => by have := (hrange x hxl).1; have := hsA.1; omega)).trans (hfr₁.2 x hx)⟩
                  have hc₂ : CtxRel (W₀.instW R C) st₁.resolve (vs ++ ctx) ((p.bindEnv (e.denote env)).append env) s₂.loc := by
                    refine CtxRel_append vs ctx _ _ hvsl ?_ ?_
                    · refine (bindPat_ctx W₀ R C (hst₁'.res hres)).1 p stl vs hvs lα (by rw [hst₁'.2.1]; exact hlα)
                        (e.denote env) s₂.loc ?_
                      rw [hmap₂, hw₁]
                    · rw [hst₁'.2.1]
                      exact CtxRel_frame W₀ R C hctxb hfr₂ hc
                  simp only [Stmt.execU] at hx
                  have := hK.2 _ s₂ hc₂ x hx
                  exact DestRes.after prog (RunsTo.append hrun₁ hrun₂) hfr₂ (DestRes.mono prog hst₁'.1 this)
      | letStmt s p k =>
          rename_i α Δ hα
          simp only [Stmt.std] at hstd
          simp only [Stmt.callees] at hcal
          simp only [stmt, Bind.bind, Except.bind] at h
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
                (by simp at hsz; omega) hstd.1 hcal.1 ss₁ st₂ hs (by rw [hst₁.2.1, Ty.value_of_not_result hα]; exact hlα)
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
                    (by simp at hsz; omega) hstd.2 hcal.2 sk st' hk (by rw [hst₂.2.1]; exact hl)
                  refine ⟨hst₂.trans hK.1, fun env s₀ hc v hv => ?_⟩
                  simp only [Stmt.execU] at hv
                  obtain ⟨x, hx, hkx⟩ := Option.bind_eq_some_iff.mp hv
                  obtain ⟨s₁, hrun₁, hm₁, hout₁, hmap₁⟩ := hS.2 env s₀ (by rw [hst₁.2.1]; exact hc) x hx
                  have hfr₁ : Frame st.next s₀ s₁ := ⟨hm₁, fun y hy => hout₁ y (by omega)
                    (fun hyl => by have := (hrange y hyl).1; omega)⟩
                  have hc₂ : CtxRel (W₀.instW R C) st₂.resolve (vs ++ ctx)
                      ((p.bindEnv (Ty.ofValue hα x)).append env) s₁.loc := by
                    refine CtxRel_append vs ctx _ _ hvsl ?_ ?_
                    · refine (bindPat_ctx W₀ R C (hst₂.res hres)).1 p ls vs hvs lα (by rw [hst₂.2.1]; exact hlα)
                        (Ty.ofValue hα x) s₁.loc ?_
                      rw [hmap₁, words_ofValue]
                    · rw [hst₂.2.1]
                      exact CtxRel_frame W₀ R C hctxb hfr₁ hc
                  exact DestRes.after prog hrun₁ hfr₁ (DestRes.mono prog hst₂.1 (hK.2 _ s₁ hc₂ v hkx))
      | bindStmt s p k =>
          rename_i α τ' Δ
          simp only [Stmt.std] at hstd
          simp only [Stmt.callees] at hcal
          simp only [stmt, Bind.bind, Except.bind] at h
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
                (by simp at hsz; omega) hstd.1 hcal.1 ss₁ st₂ hs (by rw [hst₁.2.1]; exact hlα)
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
                    (by simp at hsz; omega) hstd.2 hcal.2 sk st' hk (by rw [hst₂.2.1]; exact hl)
                  refine ⟨hst₂.trans hK.1, fun env s₀ hc v hv => ?_⟩
                  simp only [Stmt.execU] at hv
                  obtain ⟨x, hx, hkx⟩ := Option.bind_eq_some_iff.mp hv
                  obtain ⟨s₁, hrun₁, hm₁, hout₁, hmap₁⟩ := hS.2 env s₀ (by rw [hst₁.2.1]; exact hc) x hx
                  have hfr₁ : Frame st.next s₀ s₁ := ⟨hm₁, fun y hy => hout₁ y (by omega)
                    (fun hyl => by have := (hrange y hyl).1; omega)⟩
                  have hc₂ : CtxRel (W₀.instW R C) st₂.resolve (vs ++ ctx) ((p.bindEnv x).append env) s₁.loc := by
                    refine CtxRel_append vs ctx _ _ hvsl ?_ ?_
                    · exact (bindPat_ctx W₀ R C (hst₂.res hres)).1 p ls vs hvs lα (by rw [hst₂.2.1]; exact hlα)
                        x s₁.loc hmap₁
                    · rw [hst₂.2.1]
                      exact CtxRel_frame W₀ R C hctxb hfr₁ hc
                  exact DestRes.after prog hrun₁ hfr₁ (DestRes.mono prog hst₂.1 (hK.2 _ s₁ hc₂ v hkx))
      | call f targs cargs inputs τ' h₁ h₂ args =>
          cases f with
          | prim p =>
            cases p
            case lift =>
              simp only [Stmt.std] at hstd
              simp only [Stmt.callees] at hcal
              exact lift_case W₀ R C prog hplat hres hresC hctxb hd targs cargs inputs τ' h₁ h₂ args hstd hcal ss st' h hl
            all_goals
              simp only [stmt, Bind.bind, Except.bind] at h
              split at h
              · cases h
              · split at h
                · cases h
                · simp [CompileL.call] at h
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
              split at h
              · cases h
              · rename_i as has
                have hA := (expr_correct_aux W₀ R C prog hplat (sizeOf args)).2.1 st hres hresC ctx hctxb args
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
                  (callImplR (.crate fn) targs cargs inputs τ' h₁ h₂) l hrun (words_len W₀ R C hres hl) hst₁ hn₁ hf
                refine StmtRes.ofRun W₀ R C prog hd _ (vars ls) hst (by simp [vars, List.all_map, pureE]) hr
                  (words_len W₀ R C hres hl) (fun env s₀ hc v hv => ?_)
                rw [Stmt.execU_call] at hv
                exact hrun' env s₀ hc v hv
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
            generalize hci : crateInst st (ctorName g) targs cargs = q at h
            obtain ⟨name, st₁⟩ := q
            simp only [callTo] at h
            generalize hf : fresh st₁ l.size = q at h
            obtain ⟨ls, st₂⟩ := q
            try simp only at h
            cases h
            obtain ⟨rfl, hst₁, hn₁⟩ := crateInst_ok R C hres hresC _ _ _ hci
            obtain ⟨hst, hr, hrun'⟩ := ExprRes.callR W₀ R C prog (as := { vals := [], st := st }) (args := fun _ => Env.nil)
              (ExprRes.pure W₀ R C prog st ctx [] rfl (fun _ h => (List.not_mem_nil h).elim) (fun _ _ _ => rfl))
              (instName R C (ctorName g) targs cargs) (fun _ => globalImplR g targs cargs τ' hg) l hrun
              (words_len W₀ R C hres hl) hst₁ hn₁ hf
            refine StmtRes.ofRun W₀ R C prog hd _ (vars ls) hst (by simp [vars, List.all_map, pureE]) hr
              (words_len W₀ R C hres hl) (fun env s₀ hc v hv => ?_)
            rw [Stmt.execU_global] at hv
            exact hrun' env s₀ hc v hv
      | scalarBinop op ty a b =>
          exact scalarBinop_case W₀ R C prog hplat hdiv hres hresC hctxb hd op ty a b hstd hcal ss st' h hl
      | neg ty a =>
          exact neg_case W₀ R C prog hplat hres hresC hctxb hd ty a hstd hcal ss st' h hl
      | assert c =>
          simp only [stmt, Pure.pure, Except.pure] at h
          cases h
          rw [layout_eq R C st hres] at hl
          obtain rfl := layoutAt_unit _ _ hl
          refine StmtRes.ofRun W₀ R C prog hd [] [word 0] (StOK.refl _) rfl (readsIn_word_mem _ _ _ _)
            (fun _ => by unfold_words; rfl) (fun env s₀ _ v hv => ⟨s₀, RunsTo.nil _ _, Frame.refl _ _, ?_⟩)
          unfold_words; rfl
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
            have hC := (expr_correct_aux W₀ R C prog hplat (sizeOf c)).2.2.1 st hres hresC ctx hctxb c (Nat.le_refl _)
              hstdc hcalc cnd st₁ sc hr
            split at h
            · cases h
            · rename_i r ht
              obtain ⟨st_, st₂⟩ := r
              have hT := ihs st₁ (hC.1.res hres) (hC.1.resC hresC) ctx (hctxb.mono hC.1.1) d l (hd.mono hC.1.1) t
                (by simp at hsz; omega) hstdt hcalt st_ st₂ ht (by rw [hC.1.2.1]; exact hl)
              split at h
              · cases h
              · rename_i r he
                obtain ⟨se, st₃⟩ := r
                have hst₂ := hC.1.trans hT.1
                have hE := ihs st₂ (hst₂.res hres) (hst₂.resC hresC) ctx (hctxb.mono hst₂.1) d l (hd.mono hst₂.1) e
                  (by simp at hsz; omega) hstde hcale se st₃ he (by rw [hst₂.2.1]; exact hl)
                simp only [Pure.pure, Except.pure] at h
                cases h
                refine ⟨hst₂.trans hE.1, fun env s₀ hc v hv => ?_⟩
                obtain ⟨hsC, hpC, hrC, hrunC⟩ := hC
                obtain ⟨s₁, hrun₁, hfr₁, hcv⟩ := hrunC env s₀ hc
                simp only [Stmt.execU] at hv
                refine DestRes.after prog hrun₁ hfr₁ ?_
                by_cases hp : (c.denote env).prop
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)] at hv
                  refine DestRes.ite_true prog hpC (by rw [hcv]; exact @decide_eq_true _ (c.denote env).dec hp) ?_
                  exact DestRes.mono prog hsC.1 (hT.2 env s₁ (by rw [hsC.2.1]; exact CtxRel_frame W₀ R C hctxb hfr₁ hc) v hv)
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)] at hv
                  refine DestRes.ite_false prog hpC (by rw [hcv]; exact @decide_eq_false _ (c.denote env).dec hp) ?_
                  exact DestRes.mono prog hst₂.1 (hE.2 env s₁ (by rw [hst₂.2.1]; exact CtxRel_frame W₀ R C hctxb hfr₁ hc) v hv)
      | switch T targs cargs shape hs scrut brs =>
          rename_i inst
          exact switch_case W₀ R C prog hplat ihb hres hresC hctxb hd T targs cargs shape hs scrut brs
            (by simp at hsz; omega) hstd hcal ss st' h hl
      | loop p init body =>
          exact loop_case W₀ R C prog hplat ihs hres hresC hctxb hd p init body (by simp at hsz; omega) hstd hcal
            ss st' h hl
      | borrow m targs cargs inputs h₁ h₂ args p k => simp [stmt] at h
    · intro st hres hresC ctx hctxb d l ls hd hls Γ shape τ brs hsz hstd hcal tagged vs i hi htg ss st' h hl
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
            (hd.fields hfl) b (by simp at hsz; omega) hstd.1 hcal.1 sb st₁ hb hl
          -- the branch, when its tag is selected
          have hbranch : ∀ (xs₀ : HList (Tys.denote (W₀.instW R C).env Δ)) (env : Env N (W₀.instW R C).env Γ)
              (s₀ : L.St) (v : τ.value.denote (W₀.instW R C).env),
              b.execU ((Env.ofHList Δ xs₀).append env) = some v →
              CtxRel (W₀.instW R C) st.resolve ctx env s₀.loc →
              (variantOffset tagged vs i).2.length = Δ.length →
              CtxRel (W₀.instW R C) st.resolve (fieldLocals ls (variantOffset tagged vs i).1 (variantOffset tagged vs i).2)
                (Env.ofHList Δ xs₀) s₀.loc →
              DestRes prog st d sb s₀ (words (W₀.instW R C) l τ.value v) := by
            intro xs₀ env s₀ v hv hc hlen hcf
            exact hB.2 _ s₀ (CtxRel_append _ _ _ _ (by rw [fieldLocals_length, hlen]) hcf hc) v hv
          split at h
          · rename_i htag
            split at h
            · cases h
            · rename_i r hrest
              obtain ⟨rest, st₂⟩ := r
              simp only [Pure.pure, Except.pure] at h
              cases h
              have hREST := ihb st₁ (hB.1.res hres) (hB.1.resC hresC) ctx (hctxb.mono hB.1.1) d l ls (hd.mono hB.1.1)
                (fun x hx => by have := hls x hx; have := hB.1.1; omega) bs (by simp at hsz; omega) hstd.2 hcal.2
                tagged vs (i + 1) (by simp at hi; omega) (by intro h; rw [htag] at h; cases h) rest st' hrest
                (by rw [hB.1.2.1]; exact hl)
              refine ⟨hB.1.trans hREST.1, fun k hk xs₀ env s₀ v hv hc htagv hlen hcf => ?_⟩
              cases k with
              | zero =>
                simp only [SBranches.execU, Alts.getV] at hv
                have hv' : b.execU ((Env.ofHList Δ xs₀).append env) = some v := by
                  rw [← Fn.apply_curry (Tys.denote (W₀.instW R C).env Δ)
                    (fun fields => b.execU ((Env.ofHList Δ fields).append env)) xs₀]
                  exact hv
                refine DestRes.ite_true prog rfl ?_ (hbranch xs₀ env s₀ v hv' hc hlen hcf)
                simp only [cval, pval, L.Cmp.eval, htagv htag, word, Nat.add_zero, beq_self_eq_true]
              | succ k =>
                simp only [SBranches.execU, Alts.getV] at hv
                have hk' : k < shape'.length := by simpa using hk
                have := hREST.2 k hk' xs₀ env s₀ v hv (by rw [hB.1.2.1]; exact hc)
                  (fun ht => by rw [htagv ht]; congr 1; omega) (by rw [show i + 1 + k = i + (k + 1) by omega]; exact hlen)
                  (by rw [hB.1.2.1, show i + 1 + k = i + (k + 1) by omega]; exact hcf)
                refine DestRes.ite_false prog rfl ?_ (DestRes.mono prog hB.1.1 this)
                simp only [cval, pval, L.Cmp.eval, htagv htag, word, beq_eq_false_iff_ne, ne_eq]
                intro heq
                have h1 := congrArg UInt64.toNat heq
                simp only [UInt64.toNat_ofNat'] at h1
                rw [Nat.mod_eq_of_lt (by simp at hi; omega), Nat.mod_eq_of_lt (by simp at hi; omega)] at h1
                omega
          · rename_i htag
            simp only [Pure.pure, Except.pure] at h
            cases h
            refine ⟨hB.1, fun k hk xs₀ env s₀ v hv hc _ hlen hcf => ?_⟩
            cases k with
            | zero =>
              simp only [SBranches.execU, Alts.getV] at hv
              have hv' : b.execU ((Env.ofHList Δ xs₀).append env) = some v := by
                rw [← Fn.apply_curry (Tys.denote (W₀.instW R C).env Δ)
                  (fun fields => b.execU ((Env.ofHList Δ fields).append env)) xs₀]
                exact hv
              exact hbranch xs₀ env s₀ v hv' hc hlen hcf
            | succ k =>
              have := htg (by simpa using htag)
              simp at this hk
              omega

include hplat in
/-- The statement theorem: the statements compiled from a statement of the IR (its callees
and the division routines correct) run, from a state related to the environment, to the
destination with the words of the value, whenever the unchecked semantics returns one -/
theorem stmt_correct (hdiv : DivOK prog) {st : St N} (hres : st.resolve = subst R C)
    (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {d : Dest} {l : Layout}
    (hd : DestOK ctx st l d) {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G (W₀.instW R C).env Γ τ) (hstd : s.std)
    (hcal : s.callees W₀ R C prog) (ss : List L.Stmt) (st' : St N) (h : stmt st ctx d s = .ok (ss, st'))
    (hl : layout st.resolve τ.value = .ok l) : StmtRes W₀ R C prog st ctx d ss st' l s.execU :=
  (stmt_correct_aux W₀ R C prog hplat hdiv (sizeOf s)).1 st hres hresC ctx hctxb d l hd s (Nat.le_refl _) hstd hcal
    ss st' h hl

end

end Aeneas.Deep.CompileLCorrect

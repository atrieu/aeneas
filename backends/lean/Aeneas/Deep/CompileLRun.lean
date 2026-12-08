module
public import Aeneas.Deep.CompileLScalars
public import Aeneas.Deep.L.FuelMono
@[expose] public section

/-! # Runs of the compiled statements (phase L.3)

The lemmas on the execution of L which the statement theorem composes: which locals an
expression reads (`readsIn`, so that the value of a hoisted expression survives the
statements hoisted after it), the frame of a run (`Frame`: the memory unchanged, the locals
below a bound unchanged), runs with some fuel (`RunsTo`) and their composition by fuel
monotonicity (`L.exec_le`), and the statements the compiler emits: `set` sequences, `ite`,
`ret`, `call` through a callee's specification, and one iteration of a `while`. -/

namespace Aeneas.Deep.CompileLCorrect

open Aeneas.Std Aeneas.Deep.CompileL

/-! ## The locals an expression reads -/

/-- Every local the expression reads is in one of the lists of `ctx`, or in `[lo, hi)` -/
def readsIn (ctx : Ctx) (lo hi : Nat) : L.Expr → Prop
  | .const _ => True
  | .var x => (∃ ls ∈ ctx, x ∈ ls) ∨ (lo ≤ x ∧ x < hi)
  | .bin _ a b => readsIn ctx lo hi a ∧ readsIn ctx lo hi b
  | .cmpw _ a b => readsIn ctx lo hi a ∧ readsIn ctx lo hi b
  | _ => False

def readsInC (ctx : Ctx) (lo hi : Nat) : L.Cond → Prop
  | .cmp _ a b => readsIn ctx lo hi a ∧ readsIn ctx lo hi b
  | .and p q | .or p q => readsInC ctx lo hi p ∧ readsInC ctx lo hi q
  | .not p => readsInC ctx lo hi p

/-- The locals of the context are below `n` -/
def CtxBelow (ctx : Ctx) (n : Nat) : Prop := ∀ ls ∈ ctx, ∀ x ∈ ls, x < n

theorem CtxBelow.mono {ctx : Ctx} {m n : Nat} (h : CtxBelow ctx m) (hmn : m ≤ n) : CtxBelow ctx n :=
  fun ls hls x hx => Nat.lt_of_lt_of_le (h ls hls x hx) hmn

theorem CtxBelow.append {ctx₁ ctx₂ : Ctx} {n : Nat} (h₁ : CtxBelow ctx₁ n) (h₂ : CtxBelow ctx₂ n) :
    CtxBelow (ctx₁ ++ ctx₂) n := by
  intro ls hls x hx
  rcases List.mem_append.mp hls with h | h
  · exact h₁ ls h x hx
  · exact h₂ ls h x hx

theorem readsIn_mono {ctx : Ctx} {lo hi lo' hi' : Nat} (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    ∀ (e : L.Expr), readsIn ctx lo hi e → readsIn ctx lo' hi' e
  | .const _, _ => trivial
  | .var x, h => by
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨Nat.le_trans hlo h1, Nat.lt_of_lt_of_le h2 hhi⟩
  | .bin _ a b, ⟨ha, hb⟩ => ⟨readsIn_mono hlo hhi a ha, readsIn_mono hlo hhi b hb⟩
  | .cmpw _ a b, ⟨ha, hb⟩ => ⟨readsIn_mono hlo hhi a ha, readsIn_mono hlo hhi b hb⟩
  | .ld8 .., h => h.elim
  | .ld64 .., h => h.elim
  | .len8 .., h => h.elim
  | .len64 .., h => h.elim
  | .ldc .., h => h.elim
  | .glob .., h => h.elim
  | .ld64t .., h => h.elim
  | .len64t .., h => h.elim
  | .ld8x8 .., h => h.elim
  | .ld32t .., h => h.elim
  | .ld32h .., h => h.elim

theorem readsInC_mono {ctx : Ctx} {lo hi lo' hi' : Nat} (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    ∀ (c : L.Cond), readsInC ctx lo hi c → readsInC ctx lo' hi' c
  | .cmp _ a b, ⟨ha, hb⟩ => ⟨readsIn_mono hlo hhi a ha, readsIn_mono hlo hhi b hb⟩
  | .and p q, ⟨hp, hq⟩ => ⟨readsInC_mono hlo hhi p hp, readsInC_mono hlo hhi q hq⟩
  | .or p q, ⟨hp, hq⟩ => ⟨readsInC_mono hlo hhi p hp, readsInC_mono hlo hhi q hq⟩
  | .not p, hp => readsInC_mono hlo hhi p hp

/-- A context extended with lists of locals in `[lo, hi)`: what the expression read in the
context, it reads in the extended one -/
theorem readsIn_ctx_mono {ctx ctx' : Ctx} {lo hi : Nat} (h : ∀ ls ∈ ctx, ls ∈ ctx') :
    ∀ (e : L.Expr), readsIn ctx lo hi e → readsIn ctx' lo hi e
  | .const _, _ => trivial
  | .var x, hx => by
    rcases hx with ⟨ls, hls, hx⟩ | hx
    · exact Or.inl ⟨ls, h ls hls, hx⟩
    · exact Or.inr hx
  | .bin _ a b, ⟨ha, hb⟩ => ⟨readsIn_ctx_mono h a ha, readsIn_ctx_mono h b hb⟩
  | .cmpw _ a b, ⟨ha, hb⟩ => ⟨readsIn_ctx_mono h a ha, readsIn_ctx_mono h b hb⟩
  | .ld8 .., h => h.elim
  | .ld64 .., h => h.elim
  | .len8 .., h => h.elim
  | .len64 .., h => h.elim
  | .ldc .., h => h.elim
  | .glob .., h => h.elim
  | .ld64t .., h => h.elim
  | .len64t .., h => h.elim
  | .ld8x8 .., h => h.elim
  | .ld32t .., h => h.elim
  | .ld32h .., h => h.elim

theorem readsIn_word (ctx : Ctx) (lo hi n : Nat) : readsIn ctx lo hi (word n) := trivial

theorem readsIn_norm {ctx : Ctx} {lo hi : Nat} (ty : ScalarTy) (e : L.Expr) (h : readsIn ctx lo hi e) :
    readsIn ctx lo hi (norm ty e) := by
  simp only [norm]
  split
  · exact h
  · split
    · exact ⟨⟨⟨h, trivial⟩, trivial⟩, trivial⟩
    · exact ⟨h, trivial⟩

theorem readsIn_vars {ctx : Ctx} {lo hi : Nat} (ls : List Nat) (h : ls ∈ ctx) :
    ∀ e ∈ vars ls, readsIn ctx lo hi e := by
  intro e he
  simp only [vars, List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact Or.inl ⟨ls, h, hx⟩

/-- The locals an expression reads being unchanged, its value is -/
theorem pval_frame (ctx : Ctx) (lo hi : Nat) (loc loc' : L.Locals)
    (hctx : ∀ ls ∈ ctx, ∀ x ∈ ls, loc' x = loc x) (hfr : ∀ x, lo ≤ x → x < hi → loc' x = loc x) :
    ∀ (e : L.Expr), readsIn ctx lo hi e → pval loc' e = pval loc e
  | .const _, _ => rfl
  | .var x, h => by
    simp only [pval]
    rcases h with ⟨ls, hls, hx⟩ | ⟨h1, h2⟩
    · exact hctx ls hls x hx
    · exact hfr x h1 h2
  | .bin op a b, ⟨ha, hb⟩ => by
    simp only [pval, pval_frame ctx lo hi loc loc' hctx hfr a ha, pval_frame ctx lo hi loc loc' hctx hfr b hb]
  | .cmpw c a b, ⟨ha, hb⟩ => by
    simp only [pval, pval_frame ctx lo hi loc loc' hctx hfr a ha, pval_frame ctx lo hi loc loc' hctx hfr b hb]
  | .ld8 .., h => h.elim
  | .ld64 .., h => h.elim
  | .len8 .., h => h.elim
  | .len64 .., h => h.elim
  | .ldc .., h => h.elim
  | .glob .., h => h.elim
  | .ld64t .., h => h.elim
  | .len64t .., h => h.elim
  | .ld8x8 .., h => h.elim
  | .ld32t .., h => h.elim
  | .ld32h .., h => h.elim

theorem cval_frame (ctx : Ctx) (lo hi : Nat) (loc loc' : L.Locals)
    (hctx : ∀ ls ∈ ctx, ∀ x ∈ ls, loc' x = loc x) (hfr : ∀ x, lo ≤ x → x < hi → loc' x = loc x) :
    ∀ (c : L.Cond), readsInC ctx lo hi c → cval loc' c = cval loc c
  | .cmp _ a b, ⟨ha, hb⟩ => by
    simp only [cval, pval_frame ctx lo hi loc loc' hctx hfr a ha, pval_frame ctx lo hi loc loc' hctx hfr b hb]
  | .and p q, ⟨hp, hq⟩ => by
    simp only [cval, cval_frame ctx lo hi loc loc' hctx hfr p hp, cval_frame ctx lo hi loc loc' hctx hfr q hq]
  | .or p q, ⟨hp, hq⟩ => by
    simp only [cval, cval_frame ctx lo hi loc loc' hctx hfr p hp, cval_frame ctx lo hi loc loc' hctx hfr q hq]
  | .not p, hp => by simp only [cval, cval_frame ctx lo hi loc loc' hctx hfr p hp]

/-- The expressions read in a context below `n` and in `[lo, hi)` with `hi ≤ n` are
unchanged by a frame at `n` -/
theorem pval_of_frame {ctx : Ctx} {lo hi n : Nat} (hctx : CtxBelow ctx n) (hhi : hi ≤ n)
    {loc loc' : L.Locals} (hfr : ∀ x, x < n → loc' x = loc x) (e : L.Expr) (he : readsIn ctx lo hi e) :
    pval loc' e = pval loc e :=
  pval_frame ctx lo hi loc loc' (fun ls hls x hx => hfr x (hctx ls hls x hx))
    (fun x _ h2 => hfr x (by omega)) e he

theorem cval_of_frame {ctx : Ctx} {lo hi n : Nat} (hctx : CtxBelow ctx n) (hhi : hi ≤ n)
    {loc loc' : L.Locals} (hfr : ∀ x, x < n → loc' x = loc x) (c : L.Cond) (hc : readsInC ctx lo hi c) :
    cval loc' c = cval loc c :=
  cval_frame ctx lo hi loc loc' (fun ls hls x hx => hfr x (hctx ls hls x hx))
    (fun x _ h2 => hfr x (by omega)) c hc

/-! ## Frames and runs -/

/-- The frame of a run: the memory unchanged, the locals below `n` unchanged -/
def Frame (n : Nat) (s₀ s₁ : L.St) : Prop := s₁.mem = s₀.mem ∧ ∀ x, x < n → s₁.loc x = s₀.loc x

theorem Frame.refl (n : Nat) (s : L.St) : Frame n s s := ⟨rfl, fun _ _ => rfl⟩

theorem Frame.trans {n m : Nat} {s₀ s₁ s₂ : L.St} (h₁ : Frame n s₀ s₁) (h₂ : Frame m s₁ s₂) (hnm : n ≤ m) :
    Frame n s₀ s₂ :=
  ⟨h₂.1.trans h₁.1, fun x hx => (h₂.2 x (by omega)).trans (h₁.2 x hx)⟩

theorem Frame.mono {n m : Nat} {s₀ s₁ : L.St} (h : Frame n s₀ s₁) (hmn : m ≤ n) : Frame m s₀ s₁ :=
  ⟨h.1, fun x hx => h.2 x (by omega)⟩

/-- A run of the statements with some fuel, ending with the signal `sig` -/
def RunsTo (p : L.Prog) (ss : List L.Stmt) (s₀ : L.St) (sig : L.Sig) (s₁ : L.St) : Prop :=
  ∃ n, (L.exec p n (seqOf ss)).run s₀ = .ok (sig, s₁)

theorem RunsTo.le {p : L.Prog} {ss : List L.Stmt} {s₀ : L.St} {sig : L.Sig} {s₁ : L.St} {n m : Nat}
    (h : (L.exec p n (seqOf ss)).run s₀ = .ok (sig, s₁)) (hnm : n ≤ m) :
    (L.exec p m (seqOf ss)).run s₀ = .ok (sig, s₁) :=
  L.exec_le p hnm _ _ _ h

theorem exec_skip (p : L.Prog) (n : Nat) (s : L.St) :
    (L.exec p (n + 1) .skip).run s = .ok (.normal, s) := rfl

theorem RunsTo.nil (p : L.Prog) (s : L.St) : RunsTo p [] s .normal s := ⟨1, rfl⟩

/-- `exec` on a sequence: the first statement, then the rest if it ended normally -/
theorem exec_seqOf_cons (p : L.Prog) (n : Nat) (a : L.Stmt) (ss : List L.Stmt) (s : L.St) :
    (L.exec p (n + 1) (seqOf (a :: ss))).run s =
      (match (L.exec p (n + 1) a).run s with
        | .error e => .error e
        | .ok (.normal, s') => (L.exec p (n + 1) (seqOf ss)).run s'
        | .ok (r, s') => .ok (r, s')) := by
  cases ss with
  | nil =>
    simp only [seqOf]
    cases h : (L.exec p (n + 1) a).run s with
    | error e => rfl
    | ok r =>
      obtain ⟨sig, s'⟩ := r
      cases sig <;> rfl
  | cons b ss =>
    show (L.step p (L.exec p n) (.seq a (seqOf (b :: ss)))).run s = _
    simp only [L.step]
    rw [StateT.run_bind]
    cases h : (L.exec p (n + 1) a).run s with
    | error e => rw [show (L.step p (L.exec p n) a).run s = .error e from h]; rfl
    | ok r =>
      obtain ⟨sig, s'⟩ := r
      rw [show (L.step p (L.exec p n) a).run s = .ok (sig, s') from h]
      cases sig <;> rfl

theorem RunsTo.cons {p : L.Prog} {a : L.Stmt} {ss : List L.Stmt} {s₀ s₁ s₂ : L.St} {sig : L.Sig}
    (ha : ∃ n, (L.exec p n a).run s₀ = .ok (.normal, s₁)) (hss : RunsTo p ss s₁ sig s₂) :
    RunsTo p (a :: ss) s₀ sig s₂ := by
  obtain ⟨n₁, h₁⟩ := ha
  obtain ⟨n₂, h₂⟩ := hss
  refine ⟨max n₁ n₂ + 1, ?_⟩
  rw [exec_seqOf_cons, L.exec_le p (by omega : n₁ ≤ max n₁ n₂ + 1) _ _ _ h₁]
  exact RunsTo.le h₂ (by omega)

/-- A first statement ending with a non-normal signal ends the sequence -/
theorem RunsTo.cons_exit {p : L.Prog} {a : L.Stmt} {ss : List L.Stmt} {s₀ s₁ : L.St} {sig : L.Sig}
    (hsig : sig ≠ .normal) (ha : ∃ n, (L.exec p n a).run s₀ = .ok (sig, s₁)) :
    RunsTo p (a :: ss) s₀ sig s₁ := by
  obtain ⟨n₁, h₁⟩ := ha
  refine ⟨n₁ + 1, ?_⟩
  rw [exec_seqOf_cons, L.exec_le p (by omega : n₁ ≤ n₁ + 1) _ _ _ h₁]
  cases sig with
  | normal => exact absurd rfl hsig
  | brk => rfl
  | ret _ => rfl

theorem RunsTo.append {p : L.Prog} {ss ts : List L.Stmt} {s₀ s₁ s₂ : L.St} {sig : L.Sig}
    (hss : RunsTo p ss s₀ .normal s₁) (hts : RunsTo p ts s₁ sig s₂) : RunsTo p (ss ++ ts) s₀ sig s₂ := by
  induction ss generalizing s₀ with
  | nil =>
    obtain ⟨n, h⟩ := hss
    cases n with
    | zero => cases h
    | succ n => simp only [seqOf, exec_skip, Except.ok.injEq, Prod.mk.injEq, true_and] at h; subst h; exact hts
  | cons a ss ih =>
    obtain ⟨n, h⟩ := hss
    cases n with
    | zero => cases h
    | succ n =>
      rw [exec_seqOf_cons] at h
      split at h
      · cases h
      · rename_i s' hs'
        exact RunsTo.cons ⟨n + 1, hs'⟩ (ih ⟨n + 1, h⟩)
      · rename_i _ _ hne _
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact absurd rfl hne

/-- A sequence exiting early: the prefix runs to a non-normal signal -/
theorem RunsTo.append_exit {p : L.Prog} {ss ts : List L.Stmt} {s₀ s₁ : L.St} {sig : L.Sig}
    (hsig : sig ≠ .normal) (hss : RunsTo p ss s₀ sig s₁) : RunsTo p (ss ++ ts) s₀ sig s₁ := by
  induction ss generalizing s₀ with
  | nil =>
    obtain ⟨n, h⟩ := hss
    cases n with
    | zero => cases h
    | succ n => simp only [seqOf, exec_skip, Except.ok.injEq, Prod.mk.injEq] at h; exact absurd h.1.symm hsig
  | cons a ss ih =>
    obtain ⟨n, h⟩ := hss
    cases n with
    | zero => cases h
    | succ n =>
      rw [exec_seqOf_cons] at h
      split at h
      · cases h
      · rename_i s' hs'
        exact RunsTo.cons ⟨n + 1, hs'⟩ (ih ⟨n + 1, h⟩)
      · rename_i r s' hr hs'
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact RunsTo.cons_exit hsig ⟨n + 1, hs'⟩

/-! ## The statements the compiler emits -/

theorem exec_set (p : L.Prog) (n : Nat) (x : L.Var) (e : L.Expr) (he : pureE e = true) (s : L.St) :
    (L.exec p (n + 1) (.set x e)).run s = .ok (.normal, s.setLoc x (pval s.loc e)) := by
  show (L.step p (L.exec p n) (.set x e)).run s = _
  simp only [L.step]
  rw [StateT.run_bind, show (L.evalE e).run s = .ok (pval s.loc e, s) from evalE_pure e he s]
  rfl

theorem exec_ret (p : L.Prog) (n : Nat) (es : List L.Expr) (he : es.all pureE = true) (s : L.St) :
    (L.exec p (n + 1) (.ret es)).run s = .ok (.ret (es.map (pval s.loc)), s) := by
  show (L.step p (L.exec p n) (.ret es)).run s = _
  simp only [L.step]
  rw [StateT.run_bind, show (L.evalArgs es).run s = .ok (es.map (pval s.loc), s) from evalArgs_pure es he s]
  rfl

theorem exec_ite (p : L.Prog) (n : Nat) (c : L.Cond) (hc : pureC c = true) (t e : L.Stmt) (s : L.St) :
    (L.exec p (n + 1) (.ite c t e)).run s =
      (if cval s.loc c then (L.exec p (n + 1) t).run s else (L.exec p (n + 1) e).run s) := by
  show (L.step p (L.exec p n) (.ite c t e)).run s = _
  simp only [L.step]
  rw [StateT.run_bind, show (L.evalC c).run s = .ok (cval s.loc c, s) from evalC_pure c hc s]
  cases cval s.loc c <;> rfl

theorem exec_abort (p : L.Prog) (n : Nat) (e : L.Expr) (he : pureE e = true) (s : L.St) :
    (L.exec p (n + 1) (.abort e)).run s = .error (.abort (pval s.loc e)) := by
  show (L.step p (L.exec p n) (.abort e)).run s = _
  simp only [L.step]
  rw [StateT.run_bind, show (L.evalE e).run s = .ok (pval s.loc e, s) from evalE_pure e he s]
  rfl

/-- The locals after a sequence of `set`s of distinct locals whose expressions read none
of them: each holds its expression (evaluated in the initial locals) -/
theorem RunsTo.sets (p : L.Prog) : ∀ (ls : List Nat) (vals : List L.Expr), ls.length = vals.length →
    ls.Nodup → vals.all pureE = true → ∀ (s₀ : L.St),
    (∀ (loc : L.Locals), (∀ x, x ∉ ls → loc x = s₀.loc x) → ∀ e ∈ vals, pval loc e = pval s₀.loc e) →
    ∃ s₁, RunsTo p (sets ls vals) s₀ .normal s₁ ∧ s₁.mem = s₀.mem ∧
      (∀ x, x ∉ ls → s₁.loc x = s₀.loc x) ∧ ls.map s₁.loc = vals.map (pval s₀.loc)
  | [], [], _, _, _, s₀, _ => ⟨s₀, RunsTo.nil p s₀, rfl, fun _ _ => rfl, rfl⟩
  | [], _ :: _, h, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _ => by simp at h
  | l :: ls, e :: vals, hlen, hnd, hp, s₀, hfr => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp only [List.nodup_cons] at hnd
    have hs₁ := exec_set p 0 l e hp.1 s₀
    -- the locals after the first `set`, outside `l`
    have hout : ∀ x, x ≠ l → (s₀.setLoc l (pval s₀.loc e)).loc x = s₀.loc x := by
      intro x hx; simp only [L.St.setLoc]; rw [ite_eq_right_of_eq_false _ _ (eq_false hx)]
    have hfr' : ∀ (loc : L.Locals), (∀ x, x ∉ ls → loc x = (s₀.setLoc l (pval s₀.loc e)).loc x) →
        ∀ e' ∈ vals, pval loc e' = pval (s₀.setLoc l (pval s₀.loc e)).loc e' := by
      intro loc hloc e' he'
      have h1 : pval loc e' = pval s₀.loc e' := hfr loc (fun x hx => by
        have hxl : x ≠ l := fun h => hx (h ▸ List.mem_cons_self)
        rw [hloc x (fun h => hx (List.mem_cons_of_mem _ h)), hout x hxl]) e' (List.mem_cons_of_mem _ he')
      have h2 : pval (s₀.setLoc l (pval s₀.loc e)).loc e' = pval s₀.loc e' := hfr _ (fun x hx =>
        hout x (fun h => hx (h ▸ List.mem_cons_self))) e' (List.mem_cons_of_mem _ he')
      rw [h1, h2]
    obtain ⟨s₂, hrun, hmem, hloc, hvals⟩ := RunsTo.sets p ls vals (by simpa using hlen) hnd.2 hp.2
      (s₀.setLoc l (pval s₀.loc e)) hfr'
    refine ⟨s₂, RunsTo.cons ⟨1, hs₁⟩ hrun, hmem, ?_, ?_⟩
    · intro x hx
      rw [hloc x (fun h => hx (List.mem_cons_of_mem _ h)), hout x (fun h => hx (h ▸ List.mem_cons_self))]
    · simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ?_⟩
      · rw [hloc l hnd.1]; simp [L.St.setLoc]
      · rw [hvals]
        exact List.map_congr_left (fun e' he' => hfr _ (fun x hx =>
          hout x (fun h => hx (h ▸ List.mem_cons_self))) e' (List.mem_cons_of_mem _ he'))

end Aeneas.Deep.CompileLCorrect

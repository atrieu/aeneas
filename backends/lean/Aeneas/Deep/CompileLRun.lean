module
public import Aeneas.Deep.CompileLCorrect
public import Aeneas.Deep.L.FuelMono
@[expose] public section

/-! # Runs of the compiled statements (phases L.3 and L.4)

The lemmas on the execution of L which the statement theorem composes: which locals an
expression reads (`readsIn`, so that the value of a hoisted expression survives the
statements hoisted after it), the frame of a run (`Frame`: the memory extended by at most
`N` words of the arena, the locals below a bound unchanged), runs with some fuel (`RunsTo`)
and their composition by fuel monotonicity (`L.exec_le`), the statements the compiler
emits: `set` sequences, `ite`, `ret`, `call` through a callee's specification, and one
iteration of a `while`; and the arena: the stores, the loads and the block copies the
container primitives emit, and the allocation routine `__alloc`. -/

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

/-- The frame of a run with the write set `D`: the memory extended except on `D`
(`MemExtW`) by at most `N` words of the arena, the locals below `n` unchanged -/
def FrameW (D : Nat → Prop) (n N : Nat) (s₀ s₁ : L.St) : Prop :=
  MemExtW D s₀.mem s₁.mem ∧ top s₁.mem ≤ top s₀.mem + N ∧ ∀ x, x < n → s₁.loc x = s₀.loc x

/-- The frame of a run which writes nothing below the old `TOP` (the empty write set) -/
abbrev Frame (n N : Nat) (s₀ s₁ : L.St) : Prop := FrameW (fun _ => False) n N s₀ s₁

section
variable {D : Nat → Prop}

theorem FrameW.refl (n : Nat) (s : L.St) (h : ArenaOK s.mem) : FrameW D n 0 s s :=
  ⟨MemExtW.refl h, Nat.le_refl _, fun _ _ => rfl⟩

theorem FrameW.trans {n m N₁ N₂ : Nat} {s₀ s₁ s₂ : L.St} (h₁ : FrameW D n N₁ s₀ s₁) (h₂ : FrameW D m N₂ s₁ s₂)
    (hnm : n ≤ m) : FrameW D n (N₁ + N₂) s₀ s₂ :=
  ⟨h₁.1.trans h₂.1, by have := h₁.2.1; have := h₂.2.1; omega,
   fun x hx => (h₂.2.2 x (by omega)).trans (h₁.2.2 x hx)⟩

theorem FrameW.mono_N {n N N' : Nat} {s₀ s₁ : L.St} (h : FrameW D n N s₀ s₁) (hN : N ≤ N') :
    FrameW D n N' s₀ s₁ :=
  ⟨h.1, by have := h.2.1; omega, h.2.2⟩

theorem FrameW.mono {n N n' : Nat} {s₀ s₁ : L.St} (h : FrameW D n N s₀ s₁) (hn : n' ≤ n) : FrameW D n' N s₀ s₁ :=
  ⟨h.1, h.2.1, fun x hx => h.2.2 x (by omega)⟩

/-- A larger write set -/
theorem FrameW.mono_W {D' : Nat → Prop} {n N : Nat} {s₀ s₁ : L.St} (h : FrameW D n N s₀ s₁)
    (hD : ∀ a, D a → D' a) : FrameW D' n N s₀ s₁ :=
  ⟨h.1.mono hD, h.2.1, h.2.2⟩

/-- A run which changes only locals -/
theorem FrameW.ofLoc {n : Nat} {s₀ s₁ : L.St} (hm : s₁.mem = s₀.mem) (h : ArenaOK s₀.mem)
    (hl : ∀ x, x < n → s₁.loc x = s₀.loc x) : FrameW D n 0 s₀ s₁ :=
  ⟨by rw [hm]; exact MemExtW.refl h, by rw [hm]; exact Nat.le_refl _, hl⟩

/-- The free words after a frame: at least the free words before, less the bound -/
theorem FrameW.free_le {n N : Nat} {s₀ s₁ : L.St} (h : FrameW D n N s₀ s₁) : free s₀.mem ≤ free s₁.mem + N := by
  have := h.1.size; have := h.2.1; unfold free; omega

end

/-! The same on the empty write set -/

theorem Frame.refl (n : Nat) (s : L.St) (h : ArenaOK s.mem) : Frame n 0 s s := FrameW.refl n s h

theorem Frame.trans {n m N₁ N₂ : Nat} {s₀ s₁ s₂ : L.St} (h₁ : Frame n N₁ s₀ s₁) (h₂ : Frame m N₂ s₁ s₂)
    (hnm : n ≤ m) : Frame n (N₁ + N₂) s₀ s₂ := FrameW.trans h₁ h₂ hnm

theorem Frame.mono_N {n N N' : Nat} {s₀ s₁ : L.St} (h : Frame n N s₀ s₁) (hN : N ≤ N') : Frame n N' s₀ s₁ :=
  FrameW.mono_N h hN

theorem Frame.mono {n N n' : Nat} {s₀ s₁ : L.St} (h : Frame n N s₀ s₁) (hn : n' ≤ n) : Frame n' N s₀ s₁ :=
  FrameW.mono h hn

theorem Frame.ofLoc {n : Nat} {s₀ s₁ : L.St} (hm : s₁.mem = s₀.mem) (h : ArenaOK s₀.mem)
    (hl : ∀ x, x < n → s₁.loc x = s₀.loc x) : Frame n 0 s₀ s₁ := FrameW.ofLoc hm h hl

theorem Frame.free_le {n N : Nat} {s₀ s₁ : L.St} (h : Frame n N s₀ s₁) : free s₀.mem ≤ free s₁.mem + N :=
  FrameW.free_le h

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

/-! ## The call statement -/

theorem run_get' (s : L.St) : (get : L.M L.St).run s = .ok (s, s) := rfl
theorem run_set' (s s' : L.St) : (set s' : L.M Unit).run s = .ok ((), s') := rfl
theorem run_modify' (f : L.St → L.St) (s : L.St) : (modify f : L.M Unit).run s = .ok ((), f s) := rfl
theorem run_pure' {α : Type} (a : α) (s : L.St) : (pure a : L.M α).run s = .ok (a, s) := rfl
theorem run_throw' {α : Type} (e : L.Err) (s : L.St) : (throw e : L.M α).run s = .error e := rfl

/-- The pair of a successful run, as two equations -/
theorem ok_inj {α : Type} {a b : α} {s s' : L.St} (h : (Except.ok (a, s) : Except L.Err (α × L.St)) = .ok (b, s')) :
    a = b ∧ s = s' := by
  simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact h

/-- `callFn`: the callee's body on a fresh frame, the caller's locals back -/
theorem callFn_of (k : L.Stmt → L.M L.Sig) (fd : L.FunDecl) (vs : List L.Word) (m : L.Mem) (l : L.Locals)
    (r : L.Sig) (s₂ : L.St) (h : (k fd.body).run { mem := m, loc := L.Locals.init vs } = .ok (r, s₂)) :
    (L.callFn k fd vs).run { mem := m, loc := l } = .ok (r.retVal, { mem := s₂.mem, loc := l }) := by
  unfold L.callFn
  refine L.run_bind_of (run_get' _) ?_
  refine L.run_bind_of (run_set' _ _) ?_
  refine L.run_bind_of h ?_
  refine L.run_bind_of (run_modify' _ _) ?_
  rfl

theorem callFn_ok (k : L.Stmt → L.M L.Sig) (fd : L.FunDecl) (vs : List L.Word) (m : L.Mem) (l : L.Locals)
    (rs : List L.Word) (s' : L.St) (h : (L.callFn k fd vs).run { mem := m, loc := l } = .ok (rs, s')) :
    ∃ r s₂, (k fd.body).run { mem := m, loc := L.Locals.init vs } = .ok (r, s₂) ∧
      rs = r.retVal ∧ s' = { mem := s₂.mem, loc := l } := by
  unfold L.callFn at h
  obtain ⟨s₀, s₁, h₁, h₂⟩ := L.run_bind_ok h
  rw [run_get'] at h₁
  obtain ⟨rfl, rfl⟩ := ok_inj h₁
  obtain ⟨_, s₂, h₃, h₄⟩ := L.run_bind_ok h₂
  rw [run_set'] at h₃
  obtain ⟨-, rfl⟩ := ok_inj h₃
  obtain ⟨r, s₃, h₅, h₆⟩ := L.run_bind_ok h₄
  obtain ⟨_, s₄, h₇, h₈⟩ := L.run_bind_ok h₆
  rw [run_modify'] at h₇
  obtain ⟨-, rfl⟩ := ok_inj h₇
  rw [run_pure'] at h₈
  obtain ⟨rfl, rfl⟩ := ok_inj h₈
  exact ⟨r, s₃, h₅, rfl, rfl⟩

theorem lookupFn_of (p : L.Prog) (f : L.FnName) (fd : L.FunDecl) (hl : p.lookup f = some fd) (s : L.St) :
    (L.lookupFn p f).run s = .ok (fd, s) := by
  unfold L.lookupFn; rw [hl]; rfl

theorem lookupFn_ok (p : L.Prog) (f : L.FnName) (s : L.St) (fd : L.FunDecl) (s' : L.St)
    (h : (L.lookupFn p f).run s = .ok (fd, s')) : p.lookup f = some fd ∧ s' = s := by
  unfold L.lookupFn at h
  cases hl : p.lookup f with
  | none => rw [hl, run_throw'] at h; cases h
  | some fd' =>
    rw [hl, run_pure'] at h
    obtain ⟨rfl, rfl⟩ := ok_inj h
    exact ⟨rfl, rfl⟩

theorem invoke_loc (p : L.Prog) (k : L.Stmt → L.M L.Sig) (f : L.FnName) (vs : List L.Word) (m : L.Mem)
    (l₁ l₂ : L.Locals) (rs : List L.Word) (s' : L.St)
    (h : (L.invoke p k f vs).run { mem := m, loc := l₁ } = .ok (rs, s')) :
    (L.invoke p k f vs).run { mem := m, loc := l₂ } = .ok (rs, { mem := s'.mem, loc := l₂ }) := by
  unfold L.invoke at h ⊢
  obtain ⟨fd, s₁, h₁, h₂⟩ := L.run_bind_ok h
  obtain ⟨hl, rfl⟩ := lookupFn_ok p f _ fd s₁ h₁
  obtain ⟨r, s₂, h₃, rfl, rfl⟩ := callFn_ok k fd vs m l₁ rs s' h₂
  exact L.run_bind_of (lookupFn_of p f fd hl _) (callFn_of k fd vs m l₂ r s₂ h₃)

/-- A run of a function of the program, from the caller's state: the result and the
memory of the run, the caller's locals back -/
theorem invoke_of_run (p : L.Prog) (n : Nat) (f : L.FnName) (vs : List L.Word) (s : L.St) (rs : List L.Word)
    (m' : L.Mem) (h : L.run p n f vs s.mem = .ok (rs, m')) :
    (L.invoke p (L.exec p n) f vs).run s = .ok (rs, { mem := m', loc := s.loc }) := by
  unfold L.run at h
  cases hi : (L.invoke p (L.exec p n) f vs).run { mem := s.mem, loc := L.Locals.init [] } with
  | error e => rw [hi] at h; cases h
  | ok r =>
    rw [hi] at h
    obtain ⟨rs', s'⟩ := r
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact invoke_loc p (L.exec p n) f vs s.mem (L.Locals.init []) s.loc rs' s' hi

/-- `setLocs` on distinct locals, as many values as locals -/
theorem setLocs_spec : ∀ (xs : List L.Var) (vs : List L.Word) (s : L.St), xs.Nodup → vs.length = xs.length →
    (s.setLocs xs vs).mem = s.mem ∧ (∀ y, y ∉ xs → (s.setLocs xs vs).loc y = s.loc y) ∧
      xs.map (s.setLocs xs vs).loc = vs
  | [], [], s, _, _ => ⟨rfl, fun _ _ => rfl, rfl⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, v :: vs, s, hnd, hlen => by
    simp only [List.nodup_cons] at hnd
    simp only [L.St.setLocs, List.headD_cons, List.tail_cons]
    obtain ⟨hm, hout, hmap⟩ := setLocs_spec xs vs (s.setLoc x v) hnd.2 (by simpa using hlen)
    refine ⟨hm, ?_, ?_⟩
    · intro y hy
      rw [hout y (fun h => hy (List.mem_cons_of_mem _ h)), L.St.setLoc]
      simp only; rw [ite_eq_right_iff.mpr (fun (h : y = x) => absurd (by rw [h]; exact List.mem_cons_self) hy)]
    · simp only [List.map_cons, hmap, List.cons.injEq, and_true]
      rw [hout x hnd.1]; simp [L.St.setLoc]

theorem exec_call (p : L.Prog) (n : Nat) (xs : List L.Var) (f : L.FnName) (es : List L.Expr)
    (he : es.all pureE = true) (s s' : L.St) (rs : List L.Word)
    (h : (L.invoke p (L.exec p n) f (es.map (pval s.loc))).run s = .ok (rs, s')) :
    (L.exec p (n + 1) (.call xs f es)).run s = .ok (.normal, s'.setLocs xs rs) := by
  show (L.step p (L.exec p n) (.call xs f es)).run s = _
  simp only [L.step]
  refine L.run_bind_of (evalArgs_pure es he s) ?_
  refine L.run_bind_of h ?_
  rfl

/-- A run of a function with more fuel -/
theorem run_le (p : L.Prog) {n n' : Nat} (hn : n ≤ n') (f : L.FnName) (vs : List L.Word) (m : L.Mem)
    (r : List L.Word × L.Mem) (h : L.run p n f vs m = .ok r) : L.run p n' f vs m = .ok r := by
  unfold L.run at h ⊢
  cases hi : (L.invoke p (L.exec p n) f vs).run { mem := m, loc := L.Locals.init [] } with
  | error e => rw [hi] at h; cases h
  | ok r' =>
    rw [hi] at h
    rw [L.invoke_mono (L.exec_le p hn) hi]
    exact h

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

/-! ## The arena

The memory of a run of a container primitive: the allocation moves `TOP`, the stores and
the block copies write at or above the old `TOP` (`WriteAbove`), so that the memory
extends the memory before the allocation (`MemExt.of_writeAbove`). -/

/-- The routine `__alloc` is in the program -/
def AllocOK (p : L.Prog) : Prop := p.lookup "__alloc" = some allocFn

theorem heap_setG (m : L.Mem) (g : L.GVar) (v : L.Word) : heap (m.setG g v) = heap m := rfl
theorem bytes_setG (m : L.Mem) (g : L.GVar) (v : L.Word) : (m.setG g v).bytes = m.bytes := rfl
theorem words_setG (m : L.Mem) (g : L.GVar) (v : L.Word) : (m.setG g v).words = m.words := rfl
theorem glob_setG (m : L.Mem) (g : L.GVar) (v : L.Word) : (m.setG g v).glob g = v := by simp [L.Mem.setG]
theorem glob_setG_ne (m : L.Mem) (g g' : L.GVar) (v : L.Word) (h : g' ≠ g) : (m.setG g v).glob g' = m.glob g' := by
  simp [L.Mem.setG, h]
theorem top_setG (m : L.Mem) (v : L.Word) : top (m.setG TOP v) = v.toNat := by simp [top, glob_setG]

theorem heap_set64 (m : L.Mem) (i v : L.Word) :
    heap (m.set64 (L.TieredArray.t0 HEAP) i v) = (heap m).set! i.toNat v := by
  simp [heap, L.Mem.set64, L.Mem.arr64]
theorem bytes_set64 (m : L.Mem) (i v : L.Word) : (m.set64 (L.TieredArray.t0 HEAP) i v).bytes = m.bytes := rfl
theorem glob_set64 (m : L.Mem) (i v : L.Word) : (m.set64 (L.TieredArray.t0 HEAP) i v).glob = m.glob := rfl
theorem top_set64 (m : L.Mem) (i v : L.Word) : top (m.set64 (L.TieredArray.t0 HEAP) i v) = top m := rfl
theorem words_set64_ne (m : L.Mem) (a : L.TieredArray) (i v : L.Word) (h : a ≠ L.TieredArray.t0 HEAP) :
    (m.set64 (L.TieredArray.t0 HEAP) i v).words a = m.words a := by simp [L.Mem.set64, h]
theorem size_heap_set64 (m : L.Mem) (i v : L.Word) :
    (heap (m.set64 (L.TieredArray.t0 HEAP) i v)).size = (heap m).size := by
  rw [heap_set64]; simp

/-- The word stored, and the others -/
theorem getElem?_heap_set64 (m : L.Mem) (i v : L.Word) (j : Nat) :
    (heap (m.set64 (L.TieredArray.t0 HEAP) i v))[j]? =
      if j = i.toNat ∧ i.toNat < (heap m).size then some v else (heap m)[j]? := by
  rw [heap_set64, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases hj : i.toNat = j
  · subst hj
    by_cases hi : i.toNat < (heap m).size
    · simp [hi]
    · simp only [hi, ↓reduceIte, and_false]
      exact (Array.getElem?_eq_none (Nat.le_of_not_lt hi)).symm
  · simp [hj, Ne.symm hj]

theorem heapWords_set64_disjoint (m : L.Mem) (i v : L.Word) (off k : Nat)
    (h : off + k ≤ i.toNat ∨ i.toNat < off) :
    heapWords (m.set64 (L.TieredArray.t0 HEAP) i v) off k = heapWords m off k := by
  simp only [heapWords]
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  rw [getElem?_heap_set64]
  have : ¬ (off + j = i.toNat ∧ i.toNat < (heap m).size) := fun ⟨e, _⟩ => by omega
  rw [if_neg this]

/-- A memory changed only at the words of the heap at or above `lo` -/
structure WriteAbove (lo : Nat) (m m' : L.Mem) : Prop where
  bytes : m'.bytes = m.bytes
  words : ∀ a, a ≠ L.TieredArray.t0 HEAP → m'.words a = m.words a
  glob : m'.glob = m.glob
  size : (heap m').size = (heap m).size
  below : ∀ i, i < lo → (heap m')[i]? = (heap m)[i]?

theorem WriteAbove.refl (lo : Nat) (m : L.Mem) : WriteAbove lo m m := ⟨rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl⟩

theorem WriteAbove.trans {lo : Nat} {m₁ m₂ m₃ : L.Mem} (h₁ : WriteAbove lo m₁ m₂) (h₂ : WriteAbove lo m₂ m₃) :
    WriteAbove lo m₁ m₃ :=
  ⟨h₂.bytes.trans h₁.bytes, fun a ha => (h₂.words a ha).trans (h₁.words a ha), h₂.glob.trans h₁.glob,
   h₂.size.trans h₁.size, fun i hi => (h₂.below i hi).trans (h₁.below i hi)⟩

theorem WriteAbove.mono {lo lo' : Nat} {m m' : L.Mem} (h : WriteAbove lo m m') (hlo : lo' ≤ lo) :
    WriteAbove lo' m m' :=
  ⟨h.bytes, h.words, h.glob, h.size, fun i hi => h.below i (by omega)⟩

theorem WriteAbove.top_eq {lo : Nat} {m m' : L.Mem} (h : WriteAbove lo m m') : top m' = top m := by
  unfold top; rw [h.glob]

theorem WriteAbove.set64 (lo : Nat) (m : L.Mem) (i v : L.Word) (hi : lo ≤ i.toNat) :
    WriteAbove lo m (m.set64 (L.TieredArray.t0 HEAP) i v) :=
  ⟨rfl, fun a ha => words_set64_ne m a i v ha, rfl, size_heap_set64 m i v, fun j hj => by
    rw [getElem?_heap_set64]
    have : ¬ (j = i.toNat ∧ i.toNat < (heap m).size) := fun ⟨e, _⟩ => by omega
    rw [if_neg this]⟩

/-- The memory after an extension then writes above the old `TOP` extends the old one -/
theorem MemExt.of_writeAbove {m₀ m₁ m₂ : L.Mem} (h₁ : MemExt m₀ m₁) (h₂ : WriteAbove (top m₀) m₁ m₂) :
    MemExt m₀ m₂ :=
  ⟨h₂.bytes.trans h₁.bytes, fun a ha => (h₂.words a ha).trans (h₁.words a ha),
   fun g hg => by rw [h₂.glob]; exact h₁.glob g hg, h₂.size.trans h₁.size,
   by rw [h₂.top_eq]; exact h₁.le_top,
   ⟨by rw [h₂.top_eq, h₂.size]; exact h₁.ok.1, by rw [h₂.size]; exact h₁.ok.2⟩,
   fun i hi hw => (h₂.below i hi).trans (h₁.below i hi hw)⟩

/-- The allocation: `TOP` moved past the block -/
theorem MemExt.alloc (m : L.Mem) (hok : ArenaOK m) (n : L.Word) (hn : n.toNat ≤ free m) :
    MemExt m (m.setG TOP (m.glob TOP + n)) := by
  have hsum : (m.glob TOP + n).toNat = top m + n.toNat := by
    have h1 := hok.1; have h2 := hok.2; unfold free at hn
    show ((m.glob TOP).toNat + n.toNat) % 2 ^ 64 = (m.glob TOP).toNat + n.toNat
    exact Nat.mod_eq_of_lt (by unfold top at h1 hn; omega)
  have h1 := hok.1; have h2 := hok.2; unfold free at hn
  refine ⟨rfl, fun _ _ => rfl, fun g hg => glob_setG_ne m TOP g _ hg, rfl, ?_, ?_, fun _ _ _ => rfl⟩
  · rw [top_setG, hsum]; omega
  · refine ⟨?_, ?_⟩
    · rw [top_setG, hsum, heap_setG]; omega
    · rw [heap_setG]; exact h2

theorem top_alloc (m : L.Mem) (hok : ArenaOK m) (n : L.Word) (hn : n.toNat ≤ free m) :
    top (m.setG TOP (m.glob TOP + n)) = top m + n.toNat := by
  rw [top_setG]
  have h1 := hok.1; have h2 := hok.2; unfold free at hn
  show ((m.glob TOP).toNat + n.toNat) % 2 ^ 64 = (m.glob TOP).toNat + n.toNat
  exact Nat.mod_eq_of_lt (by unfold top at h1 hn; omega)

/-! ### The statements on the heap -/

theorem st64_run (i v : L.Word) (s : L.St) (hb : i.toNat < (heap s.mem).size) :
    (L.st64 (L.TieredArray.t0 HEAP) i v).run s = .ok ((), { s with mem := s.mem.set64 (L.TieredArray.t0 HEAP) i v }) := by
  unfold L.st64
  refine L.run_bind_of (run_get' s) ?_
  have hb' : i.toNat < (s.mem.arr64 (L.TieredArray.t0 HEAP)).size := hb
  rw [if_pos hb']
  rfl

theorem ld64_run (i : L.Word) (s : L.St) (hb : i.toNat < (heap s.mem).size) :
    (L.ld64 (L.TieredArray.t0 HEAP) i).run s = .ok ((heap s.mem)[i.toNat]'hb, s) := by
  unfold L.ld64
  refine L.run_bind_of (run_get' s) ?_
  have hb' : i.toNat < (s.mem.arr64 (L.TieredArray.t0 HEAP)).size := hb
  rw [dif_pos hb']
  rfl

theorem exec_st64 (p : L.Prog) (n : Nat) (i e : L.Expr) (hi : pureE i = true) (he : pureE e = true) (s : L.St)
    (hb : (pval s.loc i).toNat < (heap s.mem).size) :
    (L.exec p (n + 1) (.st64 HEAP i e)).run s =
      .ok (.normal, { s with mem := s.mem.set64 (L.TieredArray.t0 HEAP) (pval s.loc i) (pval s.loc e) }) := by
  show (L.step p (L.exec p n) (.st64 HEAP i e)).run s = _
  simp only [L.step]
  refine L.run_bind_of (evalE_pure i hi s) ?_
  refine L.run_bind_of (evalE_pure e he s) ?_
  exact L.run_bind_of (st64_run _ _ s hb) (run_pure' _ _)

theorem exec_ld64 (p : L.Prog) (n : Nat) (x : L.Var) (i : L.Expr) (hi : pureE i = true) (s : L.St)
    (hb : (pval s.loc i).toNat < (heap s.mem).size) :
    (L.exec p (n + 1) (.set x (.ld64 HEAP i))).run s =
      .ok (.normal, s.setLoc x ((heap s.mem)[(pval s.loc i).toNat]'hb)) := by
  show (L.step p (L.exec p n) (.set x (.ld64 HEAP i))).run s = _
  simp only [L.step, L.evalE]
  refine L.run_bind_of (L.run_bind_of (evalE_pure i hi s) (ld64_run _ s hb)) ?_
  exact L.run_bind_of (run_modify' _ _) (run_pure' _ _)

theorem exec_copy64 (p : L.Prog) (n : Nat) (dst src cnt : L.Expr) (hd : pureE dst = true) (hs : pureE src = true)
    (hc : pureE cnt = true) (s : L.St)
    (hb : (pval s.loc dst).toNat + (pval s.loc cnt).toNat ≤ (heap s.mem).size ∧
      (pval s.loc src).toNat + (pval s.loc cnt).toNat ≤ (heap s.mem).size) :
    (L.exec p (n + 1) (copyBlock dst src cnt)).run s =
      .ok (.normal, { s with
        mem := s.mem.copy64 (L.TieredArray.t0 HEAP) (pval s.loc dst) (L.TieredArray.t0 HEAP) (pval s.loc src)
                (pval s.loc cnt).toNat }) := by
  show (L.step p (L.exec p n) (.copy64 (.plain HEAP) dst (.plain HEAP) src cnt)).run s = _
  simp only [L.step, L.warr]
  refine L.run_bind_of (run_pure' _ s) ?_
  refine L.run_bind_of (evalE_pure dst hd s) ?_
  refine L.run_bind_of (run_pure' _ s) ?_
  refine L.run_bind_of (evalE_pure src hs s) ?_
  refine L.run_bind_of (evalE_pure cnt hc s) ?_
  refine L.run_bind_of (run_get' s) ?_
  have hb' : (pval s.loc dst).toNat + (pval s.loc cnt).toNat ≤ (s.mem.arr64 (L.TieredArray.t0 HEAP)).size ∧
      (pval s.loc src).toNat + (pval s.loc cnt).toNat ≤ (s.mem.arr64 (L.TieredArray.t0 HEAP)).size := hb
  rw [if_pos hb']
  rfl

/-- The words of two blocks, elementwise -/
theorem heapWords_eq_iff (m m' : L.Mem) (off off' k : Nat) :
    heapWords m off k = heapWords m' off' k ↔
      ∀ j, j < k → (heap m)[off + j]?.getD 0 = (heap m')[off' + j]?.getD 0 := by
  simp only [heapWords, List.map_inj_left, List.mem_range]

/-- The block copy, word by word: the destination holds the source, the rest unchanged
(the source below the destination, disjoint) -/
theorem copy64_spec : ∀ (k : Nat) (m : L.Mem) (di si : L.Word), (heap m).size < 2 ^ 64 →
    di.toNat + k ≤ (heap m).size → si.toNat + k ≤ di.toNat →
    WriteAbove di.toNat m (m.copy64 (L.TieredArray.t0 HEAP) di (L.TieredArray.t0 HEAP) si k) ∧
    heapWords (m.copy64 (L.TieredArray.t0 HEAP) di (L.TieredArray.t0 HEAP) si k) di.toNat k = heapWords m si.toNat k ∧
    ∀ j, di.toNat + k ≤ j →
      (heap (m.copy64 (L.TieredArray.t0 HEAP) di (L.TieredArray.t0 HEAP) si k))[j]? = (heap m)[j]?
  | 0, m, di, si, _, _, _ => ⟨WriteAbove.refl _ _, by simp [heapWords], fun _ _ => rfl⟩
  | k + 1, m, di, si, hsz, hb, hdis => by
    simp only [L.Mem.copy64]
    have hdi : di.toNat < (heap m).size := by omega
    have hsi : si.toNat < (heap m).size := by omega
    have hdi1 : (di + 1).toNat = di.toNat + 1 := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
    have hsi1 : (si + 1).toNat = si.toNat + 1 := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
    have hsz₁ := size_heap_set64 m di ((m.arr64 (L.TieredArray.t0 HEAP))[si.toNat]!)
    obtain ⟨hw, hwords, habove⟩ := copy64_spec k (m.set64 (L.TieredArray.t0 HEAP) di ((m.arr64 (L.TieredArray.t0 HEAP))[si.toNat]!))
      (di + 1) (si + 1) (by rw [hsz₁]; exact hsz) (by rw [hdi1, hsz₁]; omega) (by rw [hdi1, hsi1]; omega)
    refine ⟨?_, ?_, ?_⟩
    · exact (WriteAbove.set64 di.toNat m di _ (Nat.le_refl _)).trans (hw.mono (by rw [hdi1]; omega))
    · rw [heapWords_eq_iff]
      intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero, Nat.add_zero, hw.below di.toNat (by rw [hdi1]; omega), getElem?_heap_set64]
        simp only [hdi, and_true, ↓reduceIte, L.Mem.arr64, Option.getD_some]
        show (heap m)[si.toNat]! = _
        rw [getElem!_pos (heap m) si.toNat hsi, Array.getElem?_eq_getElem hsi]
        rfl
      | succ j =>
        have := (heapWords_eq_iff _ _ _ _ _).mp hwords j (by omega)
        rw [hdi1, hsi1] at this
        rw [show di.toNat + (j + 1) = di.toNat + 1 + j by omega, show si.toNat + (j + 1) = si.toNat + 1 + j by omega, this,
          getElem?_heap_set64]
        have hne : ¬ (si.toNat + 1 + j = di.toNat ∧ di.toNat < (heap m).size) := fun ⟨e, _⟩ => by omega
        rw [if_neg hne]
    · intro j hj
      rw [habove j (by rw [hdi1]; omega), getElem?_heap_set64]
      have hne : ¬ (j = di.toNat ∧ di.toNat < (heap m).size) := fun ⟨e, _⟩ => by omega
      rw [if_neg hne]

theorem copy64_top (m : L.Mem) (di si : L.Word) (k : Nat) :
    top (m.copy64 (L.TieredArray.t0 HEAP) di (L.TieredArray.t0 HEAP) si k) = top m := by
  induction k generalizing m di si with
  | zero => rfl
  | succ k ih => simp only [L.Mem.copy64]; rw [ih]; rfl

/-! ### The allocation routine -/

theorem evalE_glob (g : L.GVar) (s : L.St) : (L.evalE (.glob g)).run s = .ok (s.mem.glob g, s) :=
  L.run_bind_of (run_get' s) (run_pure' _ _)
theorem evalE_len64 (a : L.ArrId) (s : L.St) : (L.evalE (.len64 a)).run s = .ok (s.mem.len64 a, s) :=
  L.run_bind_of (run_get' s) (run_pure' _ _)
theorem evalE_var (x : L.Var) (s : L.St) : (L.evalE (.var x)).run s = .ok (s.loc x, s) :=
  L.run_bind_of (run_get' s) (run_pure' _ _)
theorem evalE_const (w : L.Word) (s : L.St) : (L.evalE (.const w)).run s = .ok (w, s) := rfl
theorem evalE_bin_of (op : L.BinOp) (a b : L.Expr) (s : L.St) (va vb : L.Word)
    (ha : (L.evalE a).run s = .ok (va, s)) (hb : (L.evalE b).run s = .ok (vb, s)) :
    (L.evalE (.bin op a b)).run s = .ok (op.eval va vb, s) :=
  L.run_bind_of ha (L.run_bind_of hb (run_pure' _ _))
theorem evalC_cmp_of (c : L.Cmp) (a b : L.Expr) (s : L.St) (va vb : L.Word)
    (ha : (L.evalE a).run s = .ok (va, s)) (hb : (L.evalE b).run s = .ok (vb, s)) :
    (L.evalC (.cmp c a b)).run s = .ok (c.eval va vb, s) :=
  L.run_bind_of ha (L.run_bind_of hb (run_pure' _ _))
theorem evalArgs_nil (s : L.St) : (L.evalArgs []).run s = .ok ([], s) := rfl
theorem evalArgs_cons_of (e : L.Expr) (es : List L.Expr) (s : L.St) (v : L.Word) (vs : List L.Word)
    (he : (L.evalE e).run s = .ok (v, s)) (hes : (L.evalArgs es).run s = .ok (vs, s)) :
    (L.evalArgs (e :: es)).run s = .ok (v :: vs, s) :=
  L.run_bind_of he (L.run_bind_of hes (run_pure' _ _))

theorem exec_set_of (p : L.Prog) (n : Nat) (x : L.Var) (e : L.Expr) (s : L.St) (v : L.Word)
    (he : (L.evalE e).run s = .ok (v, s)) :
    (L.exec p (n + 1) (.set x e)).run s = .ok (.normal, s.setLoc x v) := by
  show (L.step p (L.exec p n) (.set x e)).run s = _
  simp only [L.step]
  exact L.run_bind_of he (L.run_bind_of (run_modify' _ _) (run_pure' _ _))

theorem exec_gset_of (p : L.Prog) (n : Nat) (g : L.GVar) (e : L.Expr) (s : L.St) (v : L.Word)
    (he : (L.evalE e).run s = .ok (v, s)) :
    (L.exec p (n + 1) (.gset g e)).run s = .ok (.normal, s.setG g v) := by
  show (L.step p (L.exec p n) (.gset g e)).run s = _
  simp only [L.step]
  exact L.run_bind_of he (L.run_bind_of (run_modify' _ _) (run_pure' _ _))

theorem exec_ite_of (p : L.Prog) (n : Nat) (c : L.Cond) (t e : L.Stmt) (s : L.St) (b : Bool)
    (hc : (L.evalC c).run s = .ok (b, s)) :
    (L.exec p (n + 1) (.ite c t e)).run s =
      (if b then (L.exec p (n + 1) t).run s else (L.exec p (n + 1) e).run s) := by
  show (L.step p (L.exec p n) (.ite c t e)).run s = _
  simp only [L.step]
  rw [StateT.run_bind, hc]
  cases b <;> rfl

theorem exec_ret_of (p : L.Prog) (n : Nat) (es : List L.Expr) (s : L.St) (vs : List L.Word)
    (h : (L.evalArgs es).run s = .ok (vs, s)) :
    (L.exec p (n + 1) (.ret es)).run s = .ok (.ret vs, s) := by
  show (L.step p (L.exec p n) (.ret es)).run s = _
  simp only [L.step]
  exact L.run_bind_of h (run_pure' _ _)

theorem ofNat_top (m : L.Mem) : UInt64.ofNat (top m) = m.glob TOP := UInt64.ofNat_toNat

/-- A call of `__alloc`: the result is the old `TOP`, moved past the block -/
theorem alloc_run (p : L.Prog) (hp : AllocOK p) (m : L.Mem) (hok : ArenaOK m) (n : L.Word) (hn : n.toNat ≤ free m) :
    L.run p 1 "__alloc" [n] m = .ok ([m.glob TOP], m.setG TOP (m.glob TOP + n)) := by
  have hcond : L.Cmp.eval .ult (UInt64.ofNat (heap m).size - m.glob TOP) n = false := by
    simp only [L.Cmp.eval, decide_eq_false_iff_not]
    have h1 := hok.1; have h2 := hok.2; unfold free at hn; unfold top at h1 hn
    have hle : m.glob TOP ≤ UInt64.ofNat (heap m).size := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' h2]; exact h1
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ hle, UInt64.toNat_ofNat_of_lt' h2]
    omega
  -- the body, statement by statement
  let s₀ : L.St := { mem := m, loc := L.Locals.init [n] }
  let s₁ : L.St := s₀.setLoc 1 (m.glob TOP)
  have hl1 : s₁.loc 1 = m.glob TOP := by simp [s₁, L.St.setLoc]
  have hl0 : s₁.loc 0 = n := by simp [s₁, s₀, L.St.setLoc, L.Locals.init]
  have hbody : (L.exec p (0 + 1) allocFn.body).run s₀ =
      .ok (.ret [m.glob TOP], s₁.setG TOP (m.glob TOP + n)) := by
    show (L.exec p (0 + 1) (seqOf [.set 1 (.glob TOP),
      .ite (.cmp .ult (.bin .sub (.len64 HEAP) (.var 1)) (.var 0)) (.abort (word OOM)) .skip,
      .gset TOP (.bin .add (.var 1) (.var 0)), .ret [.var 1]])).run s₀ = _
    rw [exec_seqOf_cons, exec_set_of p 0 1 _ s₀ _ (evalE_glob TOP s₀)]
    show (L.exec p (0 + 1) (seqOf [_, _, _])).run s₁ = _
    rw [exec_seqOf_cons, exec_ite_of p 0 _ _ _ s₁ false (by
      rw [evalC_cmp_of _ _ _ s₁ (UInt64.ofNat (heap m).size - m.glob TOP) n
        (evalE_bin_of _ _ _ s₁ _ _ (evalE_len64 HEAP s₁) (by rw [evalE_var, hl1])) (by rw [evalE_var, hl0]), hcond])]
    simp only [Bool.false_eq_true, ↓reduceIte, exec_skip]
    show (L.exec p (0 + 1) (seqOf [_, _])).run s₁ = _
    rw [exec_seqOf_cons, exec_gset_of p 0 TOP _ s₁ (m.glob TOP + n)
      (evalE_bin_of _ _ _ s₁ _ _ (by rw [evalE_var, hl1]) (by rw [evalE_var, hl0]))]
    show (L.exec p (0 + 1) (.ret [.var 1])).run _ = _
    rw [exec_ret_of p 0 _ _ [m.glob TOP] (evalArgs_cons_of _ _ _ _ _ (by rw [evalE_var]; rfl) (evalArgs_nil _))]
  unfold L.run L.invoke
  rw [L.run_bind_of (lookupFn_of p "__alloc" allocFn hp _) (callFn_of (L.exec p 1) allocFn [n] m _ _ _ hbody)]
  rfl

/-- The compiled allocation (`allocTo`): the fresh local holds the old `TOP`, the arena
is extended by the block -/
theorem exec_alloc (p : L.Prog) (hp : AllocOK p) (n : Nat) (o : L.Var) (e : L.Expr) (he : pureE e = true)
    (s : L.St) (hok : ArenaOK s.mem) (hn : (pval s.loc e).toNat ≤ free s.mem) :
    (L.exec p (n + 2) (.call [o] "__alloc" [e])).run s =
      .ok (.normal, { mem := s.mem.setG TOP (s.mem.glob TOP + pval s.loc e),
                      loc := fun y => if y = o then s.mem.glob TOP else s.loc y }) := by
  rw [exec_call p (n + 1) [o] "__alloc" [e] (by simpa using he) s
    { mem := s.mem.setG TOP (s.mem.glob TOP + pval s.loc e), loc := s.loc } [s.mem.glob TOP]
    (invoke_of_run p (n + 1) "__alloc" [pval s.loc e] s _ _
      (run_le p (by omega) _ _ _ _ (alloc_run p hp s.mem hok (pval s.loc e) hn)))]
  rfl

/-! ### Blocks of stores -/

theorem pval_addr (loc : L.Locals) (base i : L.Expr) (k j : Nat) :
    pval loc (addr base i k j) = pval loc base + pval loc i * UInt64.ofNat k + UInt64.ofNat j := rfl

theorem pureE_addr (base i : L.Expr) (hb : pureE base = true) (hi : pureE i = true) (k j : Nat) :
    pureE (addr base i k j) = true := by simp [addr, pureE, hb, hi, word]

/-- The address of a word of an element, as a number (no wrap: it is in the arena) -/
theorem addr_toNat (loc : L.Locals) (base i : L.Expr) (k j off idx : Nat)
    (hb : pval loc base = UInt64.ofNat off) (hi : pval loc i = UInt64.ofNat idx)
    (hidx : idx < 2 ^ 64) (hk : k < 2 ^ 64) (hlt : off + idx * k + j < 2 ^ 64) :
    (pval loc (addr base i k j)).toNat = off + idx * k + j := by
  have hs : UInt64.size = 2 ^ 64 := rfl
  rw [pval_addr, hb, hi, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul,
    UInt64.toNat_ofNat_of_lt' (n := off) (by omega), UInt64.toNat_ofNat_of_lt' (n := idx) (by omega),
    UInt64.toNat_ofNat_of_lt' (n := k) (by omega), UInt64.toNat_ofNat_of_lt' (n := j) (by omega),
    Nat.mod_eq_of_lt (a := idx * k) (by omega), Nat.mod_eq_of_lt (a := off + idx * k) (by omega),
    Nat.mod_eq_of_lt (a := off + idx * k + j) (by omega)]

/-- The words of a block, as a list, elementwise -/
theorem heapWords_eq_list (m : L.Mem) (off k : Nat) (ws : List L.Word) :
    heapWords m off k = ws ↔ ws.length = k ∧ ∀ j, j < k → (heap m)[off + j]?.getD 0 = ws.getD j 0 := by
  constructor
  · rintro rfl
    refine ⟨by simp, fun j hj => ?_⟩
    simp [heapWords, List.getD_eq_getElem?_getD, hj]
  · rintro ⟨hlen, h⟩
    apply List.ext_getElem (by simp [hlen])
    intro j hj₁ hj₂
    simp only [heapWords, List.getElem_map, List.getElem_range]
    rw [← List.getD_eq_getElem ws 0 hj₂]
    exact h j (by simpa using hj₁)

theorem heapWords_writeAbove {lo : Nat} {m m' : L.Mem} (h : WriteAbove lo m m') {off k : Nat} (hk : off + k ≤ lo) :
    heapWords m' off k = heapWords m off k := by
  simp only [heapWords]
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  rw [h.below (off + j) (by omega)]

/-- The stores of the words of a chunk from the word `j₀` of the element -/
theorem exec_stores_from (p : L.Prog) (base i : L.Expr) (hb : pureE base = true) (hi : pureE i = true) (k : Nat)
    (hk : k < 2 ^ 64) :
    ∀ (vs : List L.Expr) (j₀ : Nat) (s : L.St) (off idx : Nat), vs.all pureE = true →
    pval s.loc base = UInt64.ofNat off → pval s.loc i = UInt64.ofNat idx → idx < 2 ^ 64 →
    off + idx * k + j₀ + vs.length ≤ (heap s.mem).size → (heap s.mem).size < 2 ^ 64 →
    ∃ m', RunsTo p (((List.range' j₀ vs.length).zip vs).map (fun (j, e) => L.Stmt.st64 HEAP (addr base i k j) e))
        s .normal { mem := m', loc := s.loc } ∧
      WriteAbove (off + idx * k + j₀) s.mem m' ∧ heapWords m' (off + idx * k + j₀) vs.length = vs.map (pval s.loc) ∧
      ∀ j, off + idx * k + j₀ + vs.length ≤ j → (heap m')[j]? = (heap s.mem)[j]?
  | [], j₀, s, off, idx, _, _, _, _, _, _ =>
    ⟨s.mem, by simp only [List.length_nil, List.range'_zero, List.zip_nil_left, List.map_nil]; exact RunsTo.nil p s,
     WriteAbove.refl _ _, by simp [heapWords], fun _ _ => rfl⟩
  | e :: vs, j₀, s, off, idx, hp, hoff, hidx, hidx', hbound, hsz => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp only [List.length_cons] at hbound
    simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.map_cons]
    have hpos : off + idx * k + j₀ < (heap s.mem).size := by omega
    have haddr := addr_toNat s.loc base i k j₀ off idx hoff hidx hidx' hk (by omega)
    have hst := exec_st64 p 0 (addr base i k j₀) e (pureE_addr base i hb hi k j₀) hp.1 s (by rw [haddr]; exact hpos)
    set s₁ : L.St := { s with mem := s.mem.set64 (L.TieredArray.t0 HEAP) (pval s.loc (addr base i k j₀)) (pval s.loc e) }
      with hs₁
    have hloc₁ : s₁.loc = s.loc := rfl
    have hsz₁ : (heap s₁.mem).size = (heap s.mem).size := size_heap_set64 _ _ _
    obtain ⟨m', hrun, hw, hwords, habove⟩ := exec_stores_from p base i hb hi k hk vs (j₀ + 1) s₁ off idx hp.2
      (by rw [hloc₁]; exact hoff) (by rw [hloc₁]; exact hidx) hidx' (by rw [hsz₁]; omega) (by rw [hsz₁]; exact hsz)
    refine ⟨m', RunsTo.cons ⟨1, hst⟩ (by rw [hloc₁] at hrun; exact hrun), ?_, ?_, ?_⟩
    · exact (WriteAbove.set64 _ s.mem _ _ (Nat.le_of_eq haddr.symm)).trans (hw.mono (by omega))
    · rw [heapWords_eq_list]
      refine ⟨by simp, fun j hj => ?_⟩
      cases j with
      | zero =>
        simp only [Nat.add_zero, List.map_cons, List.getD_cons_zero]
        rw [hw.below _ (by omega), hs₁, getElem?_heap_set64, haddr]
        simp only [hpos, and_true, ↓reduceIte, Option.getD_some]
      | succ j =>
        have := ((heapWords_eq_list _ _ _ _).mp hwords).2 j (by omega)
        rw [hloc₁] at this
        rw [show off + idx * k + j₀ + (j + 1) = off + idx * k + (j₀ + 1) + j by omega, this]
        simp [List.getD_cons_succ]
    · intro j hj
      rw [habove j (by omega), hs₁, getElem?_heap_set64, haddr]
      have : ¬ (j = off + idx * k + j₀ ∧ off + idx * k + j₀ < (heap s.mem).size) := fun ⟨e, _⟩ => by omega
      rw [if_neg this]

/-- The stores of the `k` words of a chunk (`storeWords`): from a state whose locals give
the block and the index, the heap holds the values at the element, the rest unchanged -/
theorem exec_storeWords (p : L.Prog) (base i : L.Expr) (hb : pureE base = true) (hi : pureE i = true) (k : Nat)
    (hk : k < 2 ^ 64) (vs : List L.Expr) (hvs : vs.all pureE = true) (hlen : vs.length = k) (s : L.St) (off idx : Nat)
    (hoff : pval s.loc base = UInt64.ofNat off) (hidx : pval s.loc i = UInt64.ofNat idx) (hidx' : idx < 2 ^ 64)
    (hbound : off + idx * k + k ≤ (heap s.mem).size) (hsz : (heap s.mem).size < 2 ^ 64) :
    ∃ m', RunsTo p (storeWords base i k vs) s .normal { mem := m', loc := s.loc } ∧
      WriteAbove (off + idx * k) s.mem m' ∧ heapWords m' (off + idx * k) k = vs.map (pval s.loc) ∧
      ∀ j, off + idx * k + k ≤ j → (heap m')[j]? = (heap s.mem)[j]? := by
  obtain ⟨m', hrun, hw, hwords, habove⟩ := exec_stores_from p base i hb hi k hk vs 0 s off idx hvs hoff hidx hidx'
    (by omega) hsz
  refine ⟨m', ?_, by simpa using hw, by simpa [hlen] using hwords, fun j hj => habove j (by omega)⟩
  simp only [storeWords, List.range_eq_range', hlen] at hrun ⊢
  exact hrun

/-- A write at or above `lo` and below `lo + k` extends the memory with the write set
`[lo, lo + k)` (a store in place, phase L.5) -/
theorem MemExtW.of_write {lo k : Nat} {m m' : L.Mem} (hok : ArenaOK m) (hw : WriteAbove lo m m')
    (habove : ∀ j, lo + k ≤ j → (heap m')[j]? = (heap m)[j]?) : MemExtW (blockAt lo k) m m' :=
  ⟨hw.bytes, hw.words, fun _ _ => by rw [hw.glob], hw.size, by rw [hw.top_eq],
   ⟨by rw [hw.top_eq, hw.size]; exact hok.1, by rw [hw.size]; exact hok.2⟩,
   fun i _ hi => if h : i < lo then hw.below i h else habove i (by simp only [blockAt] at hi; omega)⟩

/-- The stores of the `k` words of an element in place (`storeWords` into a block below
`TOP`, phase L.5): the memory changes only on the slot of the element, which holds the
values -/
theorem exec_storeIn (p : L.Prog) (base i : L.Expr) (hb : pureE base = true) (hi : pureE i = true) (k : Nat)
    (hk : k < 2 ^ 64) (vs : List L.Expr) (hvs : vs.all pureE = true) (hlen : vs.length = k) (s : L.St) (off idx : Nat)
    (hoff : pval s.loc base = UInt64.ofNat off) (hidx : pval s.loc i = UInt64.ofNat idx) (hidx' : idx < 2 ^ 64)
    (hbound : off + idx * k + k ≤ top s.mem) (hok : ArenaOK s.mem) :
    ∃ m', RunsTo p (storeWords base i k vs) s .normal { mem := m', loc := s.loc } ∧
      MemExtW (blockAt (off + idx * k) k) s.mem m' ∧ heapWords m' (off + idx * k) k = vs.map (pval s.loc) ∧
      top m' = top s.mem := by
  obtain ⟨m', hrun, hw, hwords, habove⟩ := exec_storeWords p base i hb hi k hk vs hvs hlen s off idx hoff hidx hidx'
    (by have := hok.1; omega) hok.2
  exact ⟨m', hrun, MemExtW.of_write hok hw habove, hwords, hw.top_eq⟩

/-- The stores of `cnt` chunks of `k` words into the block at `off` held by the local `o`:
the block holds the chunks, the memory below it unchanged -/
theorem exec_storeChunks (p : L.Prog) (o : L.Var) (k : Nat) (chunk : Nat → List L.Expr) :
    ∀ (cnt : Nat), (0 < cnt → k < 2 ^ 64) → ∀ (s : L.St) (off : Nat), cnt < 2 ^ 64 →
    (∀ i, i < cnt → (chunk i).all pureE = true ∧ (chunk i).length = k) →
    s.loc o = UInt64.ofNat off → off + cnt * k ≤ (heap s.mem).size → (heap s.mem).size < 2 ^ 64 →
    ∃ m', RunsTo p ((List.range cnt).flatMap (fun i => storeWords (.var o) (word i) k (chunk i))) s .normal
        { mem := m', loc := s.loc } ∧
      WriteAbove off s.mem m' ∧ ∀ i, i < cnt → heapWords m' (off + i * k) k = (chunk i).map (pval s.loc)
  | 0, _, s, off, _, _, _, _, _ => ⟨s.mem, by simp only [List.range_zero, List.flatMap_nil]; exact RunsTo.nil p s,
      WriteAbove.refl _ _, fun i hi => by omega⟩
  | cnt + 1, hk, s, off, hcnt', hc, ho, hbound, hsz => by
    have hk' := hk (by omega)
    obtain ⟨m₁, hrun₁, hw₁, hwords₁⟩ := exec_storeChunks p o k chunk cnt (fun _ => hk') s off (by omega)
      (fun i hi => hc i (by omega)) ho
      (by have : cnt * k ≤ (cnt + 1) * k := Nat.mul_le_mul_right _ (by omega); omega) hsz
    have hsz₁ : (heap m₁).size = (heap s.mem).size := hw₁.size
    obtain ⟨hpc, hlc⟩ := hc cnt (by omega)
    have hcnt : cnt < 2 ^ 64 := by omega
    obtain ⟨m₂, hrun₂, hw₂, hwords₂, habove₂⟩ := exec_storeWords p (.var o) (word cnt) rfl rfl k hk' (chunk cnt) hpc hlc
      { mem := m₁, loc := s.loc } off cnt ho (pval_word _ _) hcnt
      (by show off + cnt * k + k ≤ (heap m₁).size; rw [hsz₁]; rw [Nat.succ_mul] at hbound; omega) (by rw [hsz₁]; exact hsz)
    refine ⟨m₂, ?_, hw₁.trans (hw₂.mono (by omega)), fun i hi => ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact RunsTo.append hrun₁ hrun₂
    · rcases Nat.lt_or_ge i cnt with h | h
      · rw [heapWords_writeAbove hw₂ (by have : (i + 1) * k ≤ cnt * k := Nat.mul_le_mul_right _ h; rw [Nat.succ_mul] at this; omega)]
        exact hwords₁ i h
      · obtain rfl : i = cnt := by omega
        exact hwords₂

/-- The chunks of a block copied as a whole -/
theorem heapWords_chunks {m m' : L.Mem} {off off' n k : Nat} (h : heapWords m off (n * k) = heapWords m' off' (n * k)) :
    ∀ i, i < n → heapWords m (off + i * k) k = heapWords m' (off' + i * k) k := by
  intro i hi
  rw [heapWords_eq_iff] at h ⊢
  intro j hj
  have := h (i * k + j) (by have : (i + 1) * k ≤ n * k := Nat.mul_le_mul_right _ hi; rw [Nat.succ_mul] at this; omega)
  rw [Nat.add_assoc, Nat.add_assoc]; exact this

/-- The copy of a block of `n` elements of `k` words into a fresh block, then the store of
the element `idx` (`copyBlock`, `storeWords`): the fresh block holds the stored element and
the other elements of the source, the memory below the fresh block unchanged -/
theorem exec_copyStore (p : L.Prog) (o a i : L.Var) (n k : Nat) (ce : L.Expr) (hce : pureE ce = true)
    (vs : List L.Expr) (hvs : vs.all pureE = true)
    (hlen : vs.length = k) (s : L.St) (off offv idx : Nat) (hcev : pval s.loc ce = UInt64.ofNat (n * k))
    (ho : s.loc o = UInt64.ofNat off)
    (ha : s.loc a = UInt64.ofNat offv) (hi : s.loc i = UInt64.ofNat idx) (hidx : idx < n) (hidx' : idx < 2 ^ 64)
    (hfit : n * k < 2 ^ 64) (hsrc : offv + n * k ≤ off) (hbound : off + n * k ≤ (heap s.mem).size)
    (hsz : (heap s.mem).size < 2 ^ 64) :
    ∃ m', RunsTo p ([copyBlock (.var o) (.var a) ce] ++ storeWords (.var o) (.var i) k vs) s .normal
        { mem := m', loc := s.loc } ∧
      WriteAbove off s.mem m' ∧ heapWords m' (off + idx * k) k = vs.map (pval s.loc) ∧
      ∀ j, j < n → j ≠ idx → heapWords m' (off + j * k) k = heapWords s.mem (offv + j * k) k := by
  have hs : UInt64.size = 2 ^ 64 := rfl
  have hk : k < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp at hidx
    · exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left k hpos) hfit
  have hoff : off < 2 ^ 64 := by omega
  have hcnt : (pval s.loc ce).toNat = n * k := by rw [hcev, UInt64.toNat_ofNat_of_lt' hfit]
  have hpo : (pval s.loc (.var o)).toNat = off := by simp only [pval, ho]; exact UInt64.toNat_ofNat_of_lt' hoff
  have hpa : (pval s.loc (.var a)).toNat = offv := by simp only [pval, ha]; exact UInt64.toNat_ofNat_of_lt' (by omega)
  have hcopy := exec_copy64 p 0 (.var o) (.var a) ce rfl rfl hce s (by rw [hpo, hpa, hcnt]; omega)
  simp only [pval, ho, ha] at hcopy
  obtain ⟨hw₁, hwords₁, -⟩ := copy64_spec (n * k) s.mem (UInt64.ofNat off) (UInt64.ofNat offv) hsz
    (by rw [UInt64.toNat_ofNat_of_lt' hoff]; exact hbound)
    (by rw [UInt64.toNat_ofNat_of_lt' hoff, UInt64.toNat_ofNat_of_lt' (by omega)]; exact hsrc)
  have hoffN : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt' hoff
  have hoffvN : (UInt64.ofNat offv).toNat = offv := UInt64.toNat_ofNat_of_lt' (by omega)
  rw [hoffN] at hw₁
  rw [hoffN, hoffvN] at hwords₁
  set m₁ := s.mem.copy64 (L.TieredArray.t0 HEAP) (UInt64.ofNat off) (L.TieredArray.t0 HEAP) (UInt64.ofNat offv)
    (UInt64.toNat (pval s.loc ce)) with hm₁
  have hm₁' : m₁ = s.mem.copy64 (L.TieredArray.t0 HEAP) (UInt64.ofNat off) (L.TieredArray.t0 HEAP) (UInt64.ofNat offv) (n * k) := by
    rw [hm₁, hcnt]
  have hsz₁ : (heap m₁).size = (heap s.mem).size := by rw [hm₁']; exact hw₁.size
  obtain ⟨m₂, hrun₂, hw₂, hwords₂, habove₂⟩ := exec_storeWords p (.var o) (.var i) rfl rfl k hk vs hvs hlen
    { mem := m₁, loc := s.loc } off idx (by simpa [pval] using ho) (by simpa [pval] using hi) hidx'
    (by show off + idx * k + k ≤ (heap m₁).size
        have : (idx + 1) * k ≤ n * k := Nat.mul_le_mul_right _ hidx
        rw [Nat.succ_mul] at this; rw [hsz₁]; omega)
    (by rw [hsz₁]; exact hsz)
  refine ⟨m₂, RunsTo.cons ⟨1, hcopy⟩ hrun₂, ?_, hwords₂, fun j hj hne => ?_⟩
  · rw [hm₁'] at hw₂
    exact hw₁.trans (hw₂.mono (by omega))
  · have hchunk := heapWords_chunks (m := m₁) (m' := s.mem) (off := off) (off' := offv) (n := n) (k := k)
      (by rw [hm₁']; exact hwords₁) j hj
    rw [← hchunk]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact heapWords_writeAbove hw₂ (by have : (j + 1) * k ≤ idx * k := Nat.mul_le_mul_right _ hlt; rw [Nat.succ_mul] at this; omega)
    · rw [heapWords_eq_iff]
      intro j' hj'
      rw [habove₂ _ (by have : (idx + 1) * k ≤ j * k := Nat.mul_le_mul_right _ hgt; rw [Nat.succ_mul] at this; omega)]

/-- The copy of `ccnt` elements of `k` words of a block into a fresh block (expressions for
the blocks and the index), then the store of the element `idx`: the fresh block holds the
stored element and the other copied elements, the memory below it unchanged -/
theorem exec_copyStoreG (p : L.Prog) (o a i ce : L.Expr) (ho' : pureE o = true) (ha' : pureE a = true)
    (hi' : pureE i = true) (hce : pureE ce = true) (ccnt k : Nat) (vs : List L.Expr) (hvs : vs.all pureE = true)
    (hlen : vs.length = k) (s : L.St) (off offv idx : Nat) (hcev : pval s.loc ce = UInt64.ofNat (ccnt * k))
    (ho : pval s.loc o = UInt64.ofNat off) (ha : pval s.loc a = UInt64.ofNat offv)
    (hi : pval s.loc i = UInt64.ofNat idx) (hidx' : idx < 2 ^ 64) (hfit : ccnt * k < 2 ^ 64)
    (hsrc : offv + ccnt * k ≤ off) (hbound : off + ccnt * k ≤ (heap s.mem).size)
    (hbound' : off + idx * k + k ≤ (heap s.mem).size) (hsz : (heap s.mem).size < 2 ^ 64) :
    ∃ m', RunsTo p ([copyBlock o a ce] ++ storeWords o i k vs) s .normal { mem := m', loc := s.loc } ∧
      WriteAbove off s.mem m' ∧ heapWords m' (off + idx * k) k = vs.map (pval s.loc) ∧
      ∀ j, j < ccnt → j ≠ idx → heapWords m' (off + j * k) k = heapWords s.mem (offv + j * k) k := by
  have hs : UInt64.size = 2 ^ 64 := rfl
  have hk : k < 2 ^ 64 := by omega
  have hoff : off < 2 ^ 64 := by omega
  have hcnt : (pval s.loc ce).toNat = ccnt * k := by rw [hcev, UInt64.toNat_ofNat_of_lt' hfit]
  have hoffN : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt' hoff
  have hoffvN : (UInt64.ofNat offv).toNat = offv := UInt64.toNat_ofNat_of_lt' (by omega)
  have hpo : (pval s.loc o).toNat = off := by rw [ho]; exact hoffN
  have hpa : (pval s.loc a).toNat = offv := by rw [ha]; exact hoffvN
  have hcopy := exec_copy64 p 0 o a ce ho' ha' hce s (by rw [hpo, hpa, hcnt]; omega)
  rw [ho, ha, hcnt] at hcopy
  obtain ⟨hw₁, hwords₁, -⟩ := copy64_spec (ccnt * k) s.mem (UInt64.ofNat off) (UInt64.ofNat offv) hsz
    (by rw [hoffN]; exact hbound) (by rw [hoffN, hoffvN]; exact hsrc)
  rw [hoffN] at hw₁
  rw [hoffN, hoffvN] at hwords₁
  set m₁ := s.mem.copy64 (L.TieredArray.t0 HEAP) (UInt64.ofNat off) (L.TieredArray.t0 HEAP) (UInt64.ofNat offv)
    (ccnt * k) with hm₁
  have hsz₁ : (heap m₁).size = (heap s.mem).size := hw₁.size
  obtain ⟨m₂, hrun₂, hw₂, hwords₂, habove₂⟩ := exec_storeWords p o i ho' hi' k hk vs hvs hlen
    { mem := m₁, loc := s.loc } off idx ho hi hidx'
    (by show off + idx * k + k ≤ (heap m₁).size; rw [hsz₁]; exact hbound') (by rw [hsz₁]; exact hsz)
  refine ⟨m₂, RunsTo.cons ⟨1, hcopy⟩ hrun₂, hw₁.trans (hw₂.mono (by omega)), hwords₂, fun j hj hne => ?_⟩
  have hchunk := heapWords_chunks (m := m₁) (m' := s.mem) (off := off) (off' := offv) (n := ccnt) (k := k)
    hwords₁ j hj
  rw [← hchunk]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact heapWords_writeAbove hw₂ (by have : (j + 1) * k ≤ idx * k := Nat.mul_le_mul_right _ hlt; rw [Nat.succ_mul] at this; omega)
  · rw [heapWords_eq_iff]
    intro j' hj'
    rw [habove₂ _ (by have : (idx + 1) * k ≤ j * k := Nat.mul_le_mul_right _ hgt; rw [Nat.succ_mul] at this; omega)]

theorem heapWords_succ (m : L.Mem) (off n : Nat) :
    heapWords m off (n + 1) = (heap m)[off]?.getD 0 :: heapWords m (off + 1) n := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  cases j with
  | zero => simp [heapWords]
  | succ j => simp [heapWords, Nat.add_assoc, Nat.add_comm 1 j]

/-- The loads of the words of an element into distinct locals from the word `j₀` of the
element (the block and the index do not read the locals) -/
theorem exec_loads_from (p : L.Prog) (base i : L.Expr) (hb : pureE base = true) (hi : pureE i = true) (k : Nat)
    (hk : k < 2 ^ 64) :
    ∀ (ls : List Nat) (j₀ : Nat) (s : L.St) (off idx : Nat), ls.Nodup →
    pval s.loc base = UInt64.ofNat off → pval s.loc i = UInt64.ofNat idx → idx < 2 ^ 64 →
    off + idx * k + j₀ + ls.length ≤ (heap s.mem).size → (heap s.mem).size < 2 ^ 64 →
    (∀ (loc : L.Locals), (∀ y, y ∉ ls → loc y = s.loc y) → pval loc base = pval s.loc base ∧ pval loc i = pval s.loc i) →
    ∃ s₁, RunsTo p (((List.range' j₀ ls.length).zip ls).map
        (fun (j, l) => L.Stmt.set l (.ld64 HEAP (addr base i k j)))) s .normal s₁ ∧
      s₁.mem = s.mem ∧ (∀ y, y ∉ ls → s₁.loc y = s.loc y) ∧ ls.map s₁.loc = heapWords s.mem (off + idx * k + j₀) ls.length
  | [], j₀, s, _, _, _, _, _, _, _, _, _ =>
    ⟨s, by simp only [List.length_nil, List.range'_zero, List.zip_nil_left, List.map_nil]; exact RunsTo.nil p s,
      rfl, fun _ _ => rfl, by simp [heapWords]⟩
  | l :: ls, j₀, s, off, idx, hnd, hoff, hidx, hidx', hbound, hsz, hfr => by
    simp only [List.nodup_cons] at hnd
    simp only [List.length_cons] at hbound
    simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.map_cons]
    have hpos : off + idx * k + j₀ < (heap s.mem).size := by omega
    have haddr := addr_toNat s.loc base i k j₀ off idx hoff hidx hidx' hk (by omega)
    have hld := exec_ld64 p 0 l (addr base i k j₀) (pureE_addr base i hb hi k j₀) s (by rw [haddr]; exact hpos)
    set s₁ : L.St := s.setLoc l ((heap s.mem)[(pval s.loc (addr base i k j₀)).toNat]'(by rw [haddr]; exact hpos))
      with hs₁
    have hloc₁ : ∀ y, y ≠ l → s₁.loc y = s.loc y := fun y hy => by
      simp only [hs₁, L.St.setLoc, hy, ↓reduceIte]
    have hfr₁ := hfr s₁.loc (fun y hy => hloc₁ y (fun h => hy (h ▸ List.mem_cons_self)))
    obtain ⟨s₂, hrun, hm, hout, hmap⟩ := exec_loads_from p base i hb hi k hk ls (j₀ + 1) s₁ off idx hnd.2
      (by rw [hfr₁.1]; exact hoff) (by rw [hfr₁.2]; exact hidx) hidx' (by show _ ≤ (heap s.mem).size; omega) hsz
      (fun loc hloc => by
        have h' := hfr loc (fun y hy => by
          rw [hloc y (fun h => hy (List.mem_cons_of_mem _ h))]
          exact hloc₁ y (fun h => hy (h ▸ List.mem_cons_self)))
        exact ⟨h'.1.trans hfr₁.1.symm, h'.2.trans hfr₁.2.symm⟩)
    refine ⟨s₂, RunsTo.cons ⟨1, hld⟩ hrun, hm, fun y hy => ?_, ?_⟩
    · rw [hout y (fun h => hy (List.mem_cons_of_mem _ h))]
      exact hloc₁ y (fun h => hy (h ▸ List.mem_cons_self))
    · rw [hmap, hout l hnd.1, heapWords_succ, show off + idx * k + j₀ + 1 = off + idx * k + (j₀ + 1) by omega]
      simp only [hs₁, L.St.setLoc, ↓reduceIte]
      congr 1
      rw [Array.getElem?_eq_getElem hpos, Option.getD_some]
      congr 1

/-- The loads of the `k` words of element `idx` of the block at `base` into distinct fresh
locals (`loadWords`) -/
theorem exec_loadWords (p : L.Prog) (base i : L.Expr) (hb : pureE base = true) (hi : pureE i = true) (k : Nat)
    (ls : List Nat) (hlen : ls.length = k) (hnd : ls.Nodup) (s : L.St) (off idx : Nat)
    (hoff : pval s.loc base = UInt64.ofNat off) (hidx : pval s.loc i = UInt64.ofNat idx) (hidx' : idx < 2 ^ 64)
    (hbound : off + idx * k + k ≤ (heap s.mem).size) (hsz : (heap s.mem).size < 2 ^ 64)
    (hfr : ∀ (loc : L.Locals), (∀ y, y ∉ ls → loc y = s.loc y) → pval loc base = pval s.loc base ∧ pval loc i = pval s.loc i) :
    ∃ s₁, RunsTo p (((List.range k).zip ls).map fun (j, l) => L.Stmt.set l (.ld64 HEAP (addr base i k j))) s .normal s₁ ∧
      s₁.mem = s.mem ∧ (∀ y, y ∉ ls → s₁.loc y = s.loc y) ∧ ls.map s₁.loc = heapWords s.mem (off + idx * k) k := by
  obtain ⟨s₁, hrun, hm, hout, hmap⟩ := exec_loads_from p base i hb hi k (by omega) ls 0 s off idx hnd hoff hidx hidx'
    (by omega) hsz hfr
  refine ⟨s₁, ?_, hm, hout, by simpa [hlen] using hmap⟩
  simp only [List.range_eq_range', ← hlen] at hrun ⊢
  exact hrun

end Aeneas.Deep.CompileLCorrect

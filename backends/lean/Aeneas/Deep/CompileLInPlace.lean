module
public import Aeneas.Deep.CompileLStmt
public import Aeneas.Deep.IRFree
@[expose] public section

/-! # The stores in place, and the statement theorem (phase L.5c)

The compiler stores in place into the block of an array of scalars which it owns: a block
which no representation of another variable reads, held by a variable which the rest of
the program does not read. The owned blocks of a context are groups of variables (`Own`):
the first holds the block, the others are its dead aliases, the variables consumed by the
stores in place before. The statement theorem is stated for a context with owned blocks
(`StmtResO`): its precondition relates the variables the statement reads only (the
context relation on the live variables, phase L.5d G1: the dead aliases, whose block
changed, are not among them), and the run writes, below the old top of the arena, only the
owned blocks. -/

namespace Aeneas.Deep.CompileLCorrect

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.CompileL
open CPrint (ctorName funName)

section
variable {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G]
  [DecidableEq N]

variable (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) (prog : L.Prog)

variable (hW : W₀.mono) (hal : AllocOK prog)
variable (hplat : System.Platform.numBits = 64)
variable {fr : Nat → Prop}

/-! ## The owned block -/

/-- The block of the variable `v`: its layout is a block of `n` elements of `le.size`
words, its local holds the offset `off` -/
def BlockOf (resolve : Ty N → Ty N) (ctx : Ctx) (s : L.St) {Γ : List (Ty N)} {τ : Ty N}
    (v : Var N Γ τ) (off len : Nat) : Prop :=
  ∃ le n la, layout resolve τ = .ok (.block le n) ∧ ctx[v.toNat]? = some [la] ∧ (s.loc la).toNat = off ∧
    len = n * le.size

/-- The words of the arena the stores in place may write: the blocks of the owned variables -/
def OwnBlock (resolve : Ty N → Ty N) (ctx : Ctx) (own : Own) (Γ : List (Ty N)) (s : L.St) (x : Nat) : Prop :=
  ∃ (τ : Ty N) (v : Var N Γ τ) (off len : Nat), v.toNat ∈ own ∧ BlockOf resolve ctx s v off len ∧
    off ≤ x ∧ x < off + len

/-- The owned blocks of a context (phase L.5d G3): each variable of `own` holds an array of
scalars in its block, below the top of the arena, the blocks pairwise disjoint; the
representation of every other live variable (`lv`) has a footprint below the top of the
arena which avoids them all, and so does its computed footprint (`fpW`, phase L.5d G2)
when its descriptor is plain -/
def OwnInv (resolve : Ty N → Ty N) (ctx : Ctx) (own : Own) (lv : Nat → Prop) {Γ : List (Ty N)}
    (env : Env N (W₀.instW R C).env Γ) (s : L.St) : Prop :=
  own.Nodup ∧
  (∀ h ∈ own, ∃ (τ : Ty N) (v : Var N Γ τ) (ty : ScalarTy) (k : CArg) (off len : Nat), v.toNat = h ∧
    τ = .array (.scalar ty) k ∧ BlockOf resolve ctx s v off len ∧ off + len ≤ top s.mem) ∧
  (∀ (τ τ' : Ty N) (v : Var N Γ τ) (v' : Var N Γ τ') (off len off' len' x : Nat), v.toNat ∈ own →
    v'.toNat ∈ own → v.toNat ≠ v'.toNat → BlockOf resolve ctx s v off len → BlockOf resolve ctx s v' off' len' →
    off ≤ x → x < off + len → ¬ (off' ≤ x ∧ x < off' + len')) ∧
  (∀ (τ : Ty N) (v : Var N Γ τ) (l : Layout), lv v.toNat → layout resolve τ = .ok l → v.toNat ∉ own →
    ∃ (ls : List Nat) (S : Nat → Prop), ctx[v.toNat]? = some ls ∧ Fp (W₀.instW R C) s.mem l τ (v.get env) (ls.map s.loc) S ∧
      (∀ x, S x → x < top s.mem) ∧ (∀ x, S x → ¬ OwnBlock resolve ctx own Γ s x) ∧
      (τ.plain → FpW (W₀.instW R C) s.mem l τ (v.get env) (ls.map s.loc) ∧
        ∀ x, fpW s.mem l (ls.map s.loc) x → ¬ OwnBlock resolve ctx own Γ s x))

/-- Fewer live variables -/
theorem OwnInv.mono {resolve : Ty N → Ty N} {ctx : Ctx} {own : Own} {lv lv' : Nat → Prop} {Γ : List (Ty N)}
    {env : Env N (W₀.instW R C).env Γ} {s : L.St} (h : OwnInv W₀ R C resolve ctx own lv env s)
    (hlv : ∀ i, lv' i → lv i) : OwnInv W₀ R C resolve ctx own lv' env s :=
  ⟨h.1, h.2.1, h.2.2.1, fun τ v l hv hl hnot => h.2.2.2 τ v l (hlv _ hv) hl hnot⟩

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem OwnBlock_nil (resolve : Ty N → Ty N) (ctx : Ctx) (Γ : List (Ty N)) (s : L.St) (x : Nat) :
    ¬ OwnBlock resolve ctx [] Γ s x := by
  rintro ⟨_, _, _, _, h, _⟩; cases h

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- Fewer owned variables, fewer owned words -/
theorem OwnBlock.sub {resolve : Ty N → Ty N} {ctx : Ctx} {own own' : Own} {Γ : List (Ty N)} {s : L.St}
    (h : ∀ i ∈ own', i ∈ own) {x : Nat} (hx : OwnBlock resolve ctx own' Γ s x) : OwnBlock resolve ctx own Γ s x := by
  obtain ⟨τ, v, off, len, hv, hb, h1, h2⟩ := hx
  exact ⟨τ, v, off, len, h _ hv, hb, h1, h2⟩

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The block of a variable is a function of the state -/
theorem BlockOf.unique {resolve : Ty N → Ty N} {ctx : Ctx} {s : L.St} {Γ : List (Ty N)} {τ : Ty N}
    {v : Var N Γ τ} {off len off' len' : Nat} (h : BlockOf resolve ctx s v off len)
    (h' : BlockOf resolve ctx s v off' len') : off = off' ∧ len = len' := by
  obtain ⟨le, n, la, hl, hla, rfl, rfl⟩ := h
  obtain ⟨le', n', la', hl', hla', rfl, rfl⟩ := h'
  rw [hl] at hl'; cases hl'
  rw [hla] at hla'; cases hla'
  exact ⟨rfl, rfl⟩

include hW in
/-- No owned variable: the context relation suffices -/
theorem OwnInv_nil {resolve : Ty N → Ty N} {ctx : Ctx} {lv : Nat → Prop} {Γ : List (Ty N)}
    {env : Env N (W₀.instW R C).env Γ} {s : L.St} (hc : CtxRel (W₀.instW R C) resolve ctx lv fr env s) :
    OwnInv W₀ R C resolve ctx [] lv env s := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩
  · intro _ h; simp at h
  · intro _ _ _ _ _ _ _ _ _ h; simp at h
  intro τ v l hv hl _
  obtain ⟨ls, hls, hr⟩ := hc.vars τ v l hv hl
  exact ⟨ls, _, hls, Rep_fp (instW_mono W₀ hW R C) hr, fun _ h => h, fun x _ hx => OwnBlock_nil _ _ _ _ x hx,
    fun hpl => ⟨(hc.fp τ v l hv hl hpl ls hls).1, fun x _ hx => OwnBlock_nil _ _ _ _ x hx⟩⟩

/-- The result of compiling a statement, with an owned block (`StmtRes` without): for every
environment on which the unchecked semantics returns a value, an arena bound such that from
any state related to the environment on the live variables `S` (those the statement reads)
and to its owned block, with enough free words, the statements run to the destination with
words representing the value, writing below the old top of the arena only the owned block -/
def StmtResO {Γ : List (Ty N)} {τ : Ty N} (st : St N) (ctx : Ctx) (own : Own) (S : Nat → Prop) (d : Dest)
    (ss : List L.Stmt) (st' : St N) (l : Layout)
    (val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)) : Prop :=
  StOK st st' ∧ ∀ (env : Env N (W₀.instW R C).env Γ) (v : τ.value.denote (W₀.instW R C).env), val env = some v →
    ∃ Nb, ∀ (fr : Nat → Prop) (s₀ : L.St),
      CtxRel (W₀.instW R C) st.resolve ctx S fr env s₀ → OwnInv W₀ R C st.resolve ctx own S env s₀ → Nb ≤ free s₀.mem →
      DestResW prog (OwnBlock st.resolve ctx own Γ s₀) st d ss s₀ Nb (fun m ws => RepF (W₀.instW R C) fr m l τ.value v ws)

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- A larger write set -/
theorem DestResW.mono_W {D D' : Nat → Prop} {st : St N} {d : Dest} {ss : List L.Stmt} {s₀ : L.St} {Nb : Nat}
    {Q : L.Mem → List L.Word → Prop} (hD : ∀ x, D x → D' x) (h : DestResW prog D st d ss s₀ Nb Q) :
    DestResW prog D' st d ss s₀ Nb Q := by
  cases d with
  | ret => obtain ⟨s₁, ws, h₁, hm, ht, hq⟩ := h; exact ⟨s₁, ws, h₁, hm.mono hD, ht, hq⟩
  | locals ls => obtain ⟨s₁, h₁, hm, ht, hout, hq⟩ := h; exact ⟨s₁, h₁, hm.mono hD, ht, hout, hq⟩
  | discard => obtain ⟨s₁, h₁, hfr⟩ := h; exact ⟨s₁, h₁, hfr.mono_W hD⟩

/-- A statement compiled without stores in place, with any owned block -/
theorem StmtRes.toO {Γ : List (Ty N)} {τ : Ty N} {st st' : St N} {ctx : Ctx} {d : Dest} {ss : List L.Stmt}
    {l : Layout} {val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)} {S : Nat → Prop}
    (h : StmtRes W₀ R C prog st ctx S d ss st' l val) (own : Own) :
    StmtResO W₀ R C prog st ctx own S d ss st' l val := by
  refine ⟨h.1, fun env v hv => ?_⟩
  obtain ⟨Nb, hrun⟩ := h.2 env v hv
  exact ⟨Nb, fun fr s₀ hc _ hfree => DestResW.mono_W prog (fun _ h => h.elim) (hrun fr s₀ hc hfree)⟩

include hW in
/-- Without an owned block, the statement theorem of phases L.3 and L.4 -/
theorem StmtResO.toRes {Γ : List (Ty N)} {τ : Ty N} {st st' : St N} {ctx : Ctx} {d : Dest} {ss : List L.Stmt}
    {l : Layout} {S : Nat → Prop} {val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)}
    (h : StmtResO W₀ R C prog st ctx [] S d ss st' l val) : StmtRes W₀ R C prog st ctx S d ss st' l val := by
  refine ⟨h.1, fun env v hv => ?_⟩
  obtain ⟨Nb, hrun⟩ := h.2 env v hv
  exact ⟨Nb, fun fr s₀ hc hfree => DestResW.mono_W prog (fun x hx => OwnBlock_nil _ _ _ _ x hx)
    (hrun fr s₀ hc (OwnInv_nil W₀ R C hW hc) hfree)⟩

/-- More live variables -/
theorem StmtRes.mono_lv {Γ : List (Ty N)} {τ : Ty N} {st st' : St N} {ctx : Ctx} {d : Dest} {ss : List L.Stmt}
    {l : Layout} {S S' : Nat → Prop} {val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)}
    (h : StmtRes W₀ R C prog st ctx S d ss st' l val) (hS : ∀ i, S i → S' i) :
    StmtRes W₀ R C prog st ctx S' d ss st' l val := by
  refine ⟨h.1, fun env v hv => ?_⟩
  obtain ⟨Nb, hrun⟩ := h.2 env v hv
  exact ⟨Nb, fun fr s₀ hc hfree => hrun fr s₀ (hc.mono hS) hfree⟩

/-- The statement theorem, with owned blocks -/
def StmtPO (n : Nat) : Prop :=
  ∀ (st : St N), st.resolve = subst R C → st.resolveC = substCArg C → ∀ (ctx : Ctx), CtxBelow ctx st.next →
    ∀ (own : Own) (d : Dest) (l : Layout), DestOK ctx st l d →
    ∀ {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G (W₀.instW R C).env Γ τ), sizeOf s ≤ n → (∀ ls, d = .locals ls → τ.value.plain) →
    s.std → s.callees W₀ R C prog → ∀ (ss : List L.Stmt) (st' : St N), stmt st ctx own d s = .ok (ss, st') →
    layout st.resolve τ.value = .ok l → StmtResO W₀ R C prog st ctx own (· ∈ s.fvs) d ss st' l s.execU

include hW in
theorem StmtPO.toP {n : Nat} (h : StmtPO (F := F) (G := G) W₀ R C prog n) : StmtP (F := F) (G := G) W₀ R C prog n :=
  fun st hres hresC ctx hctxb d l hd _ _ _ s hlv hsz hdp hstd hcal ss st' hs hl =>
    StmtRes.mono_lv W₀ R C prog
      ((h st hres hresC ctx hctxb [] d l hd s hsz hdp hstd hcal ss st' hs hl).toRes W₀ R C prog hW) hlv

/-! ### Values without blocks -/

omit [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem flat_aux : ∀ (n : Nat),
    (∀ (W : WEnv N) (τ : Ty N), sizeOf τ ≤ n → τ.flatB = true → ∀ (l : Layout) (x : τ.denote W.env)
      (ws : List L.Word) (m m' : L.Mem), Rep W m l τ x ws → Rep W m' l τ x ws) ∧
    (∀ (W : WEnv N) (tys : List (Ty N)), sizeOf tys ≤ n → Tys.flatB tys = true → ∀ (ls : List Layout)
      (x : Tys.denoteTuple W.env tys) (ws : List L.Word) (m m' : L.Mem),
      RepTuple W m ls tys x ws → RepTuple W m' ls tys x ws)
  | 0 => by
    refine ⟨?_, ?_⟩
    · intro W τ hn; cases τ <;> simp at hn
    · intro W tys hn; cases tys <;> simp at hn
  | n + 1 => by
    obtain ⟨ihT, ihTs⟩ := flat_aux n
    refine ⟨?_, ?_⟩
    · intro W τ hn hf l x ws m m' h
      cases τ <;> simp only [Ty.flatB] at hf <;> (try contradiction)
      · cases l <;> (try rep_absurd h)
        · rw [Rep_scalar] at h ⊢; exact h
        · rw [Rep_limbs] at h ⊢; exact h
      · cases l <;> (try rep_absurd h); rw [Rep_bool] at h ⊢; exact h
      · cases l <;> (try rep_absurd h); rw [Rep_char] at h ⊢; exact h
      · cases l <;> (try rep_absurd h); rw [Rep_unit] at h ⊢; exact h
      · rename_i tys
        cases l <;> (try rep_absurd h)
        rename_i ls
        rw [Rep_tuple] at h ⊢
        exact ihTs W tys (by simp at hn; omega) hf ls x ws m m' h
    · intro W tys hn hf ls x ws m m' h
      cases ls with
      | nil => cases tys <;> (try rep_absurd h); rw [RepTuple_nil] at h ⊢; exact h
      | cons l ls =>
        cases tys with
        | nil => rep_absurd h
        | cons τ tys =>
          simp only [Tys.flatB, Bool.and_eq_true] at hf
          cases tys with
          | nil =>
            cases ls with
            | nil => rw [RepTuple_one] at h ⊢; exact ihT W τ (by simp at hn; omega) hf.1 l x ws m m' h
            | cons _ _ => rep_absurd h
          | cons τ' tys =>
            rw [RepTuple_cons] at h ⊢
            obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := h
            exact ⟨w₁, w₂, ihT W τ (by simp at hn; omega) hf.1 l x.1 w₁ m m' h₁,
              ihTs W (τ' :: tys) (by simp at hn ⊢; omega) hf.2 ls x.2 w₂ m m' h₂, rfl⟩

omit [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The representation of a value without blocks does not read the memory: any footprint -/
theorem Fp_flat {W : WEnv N} {m : L.Mem} {l : Layout} {τ : Ty N} {x : τ.denote W.env} {ws : List L.Word}
    (hf : τ.flatB = true) (h : Rep W m l τ x ws) (S : Nat → Prop) : Fp W m l τ x ws S :=
  Fp_indep fun m' => (flat_aux (sizeOf τ)).1 W τ (Nat.le_refl _) hf l x ws m m' h

omit [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The layout of a value without blocks has no container -/
theorem flat_noBlock : ∀ (n : Nat),
    (∀ (W : WEnv N) (τ : Ty N), sizeOf τ ≤ n → τ.flatB = true → ∀ (l : Layout) (x : τ.denote W.env)
      (ws : List L.Word) (m : L.Mem), Rep W m l τ x ws → noBlockL l = true) ∧
    (∀ (W : WEnv N) (tys : List (Ty N)), sizeOf tys ≤ n → Tys.flatB tys = true → ∀ (ls : List Layout)
      (x : Tys.denoteTuple W.env tys) (ws : List L.Word) (m : L.Mem),
      RepTuple W m ls tys x ws → noBlockLs ls = true)
  | 0 => by
    refine ⟨?_, ?_⟩
    · intro W τ hn; cases τ <;> simp at hn
    · intro W tys hn; cases tys <;> simp at hn
  | n + 1 => by
    obtain ⟨ihT, ihTs⟩ := flat_noBlock n
    refine ⟨?_, ?_⟩
    · intro W τ hn hf l x ws m h
      cases τ <;> simp only [Ty.flatB] at hf <;> (try contradiction)
      · cases l <;> (try rep_absurd h) <;> rfl
      · cases l <;> (try rep_absurd h); rfl
      · cases l <;> (try rep_absurd h); rfl
      · cases l <;> (try rep_absurd h); rfl
      · rename_i tys
        cases l <;> (try rep_absurd h)
        rename_i ls
        rw [Rep_tuple] at h
        simp only [noBlockL]
        exact ihTs W tys (by simp at hn; omega) hf ls x ws m h
    · intro W tys hn hf ls x ws m h
      cases ls with
      | nil => rfl
      | cons l ls =>
        cases tys with
        | nil => rep_absurd h
        | cons τ tys =>
          simp only [Tys.flatB, Bool.and_eq_true] at hf
          cases tys with
          | nil =>
            cases ls with
            | nil =>
              rw [RepTuple_one] at h
              simp only [noBlockLs, Bool.and_true]
              exact ihT W τ (by simp at hn; omega) hf.1 l x ws m h
            | cons _ _ => rep_absurd h
          | cons τ' tys =>
            rw [RepTuple_cons] at h
            obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := h
            simp only [noBlockLs, Bool.and_eq_true]
            exact ⟨ihT W τ (by simp at hn; omega) hf.1 l x.1 w₁ m h₁,
              ihTs W (τ' :: tys) (by simp at hn ⊢; omega) hf.2 ls x.2 w₂ m h₂⟩

omit [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The representation of a value without blocks reads nothing (phase L.5d G2) -/
theorem FpW_flat {W : WEnv N} {m : L.Mem} {l : Layout} {τ : Ty N} {x : τ.denote W.env} {ws : List L.Word}
    (hf : τ.flatB = true) (h : Rep W m l τ x ws) : FpW W m l τ x ws ∧ ∀ a, ¬ fpW m l ws a := by
  have hnb := (flat_noBlock (sizeOf τ)).1 W τ (Nat.le_refl _) hf l x ws m h
  have hno : ∀ m' a, ¬ fpW m' l ws a := fun m' a => fpW_noBlock m' l hnb ws a
  exact ⟨⟨fun a ha => absurd ha (hno m a), fun _ m' _ _ =>
    ⟨(flat_aux (sizeOf τ)).1 W τ (Nat.le_refl _) hf l x ws m m' h,
      fun a => ⟨fun h => absurd h (hno m' a), fun h => absurd h (hno m a)⟩⟩⟩, hno m⟩

/-! ### The owned blocks under binders and extensions -/

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem OwnBlock_cons {resolve : Ty N → Ty N} {ctx : Ctx} {own : Own} {Γ : List (Ty N)} {s : L.St}
    (ls : List Nat) (τ : Ty N) (x : Nat) :
    OwnBlock resolve (ls :: ctx) (Own.shift own 1) (τ :: Γ) s x ↔ OwnBlock resolve ctx own Γ s x := by
  constructor
  · rintro ⟨τ', v, off, len, hh, ⟨le, n, la, hl, hla, hoff, hlen⟩, h1, h2⟩
    cases v with
    | zero => simp [Own.shift, Var.toNat] at hh
    | succ v =>
      exact ⟨τ', v, off, len, by simpa [Own.shift, Var.toNat] using hh,
        ⟨le, n, la, hl, by simpa [Var.toNat] using hla, hoff, hlen⟩, h1, h2⟩
  · rintro ⟨τ', v, off, len, hh, ⟨le, n, la, hl, hla, hoff, hlen⟩, h1, h2⟩
    exact ⟨τ', .succ v, off, len, by simpa [Own.shift, Var.toNat] using hh,
      ⟨le, n, la, hl, by simpa [Var.toNat] using hla, hoff, hlen⟩, h1, h2⟩

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- A new owned variable first -/
theorem OwnBlock_cons0 {resolve : Ty N → Ty N} {ctx : Ctx} {own : Own} {Γ : List (Ty N)} {s : L.St}
    (ls : List Nat) (τ : Ty N) (x : Nat) :
    OwnBlock resolve (ls :: ctx) (0 :: Own.shift own 1) (τ :: Γ) s x ↔
      (∃ off len, BlockOf resolve (ls :: ctx) s (.zero : Var N (τ :: Γ) τ) off len ∧ off ≤ x ∧ x < off + len) ∨
        OwnBlock resolve ctx own Γ s x := by
  constructor
  · rintro ⟨τ', v, off, len, hh, hb, h1, h2⟩
    cases v with
    | zero => exact Or.inl ⟨off, len, hb, h1, h2⟩
    | succ v =>
      refine Or.inr ((OwnBlock_cons ls τ x).mp ⟨τ', .succ v, off, len, ?_, hb, h1, h2⟩)
      simpa [Own.shift, Var.toNat] using hh
  · rintro (⟨off, len, hb, h1, h2⟩ | hx)
    · exact ⟨τ, .zero, off, len, by simp [Var.toNat], hb, h1, h2⟩
    · obtain ⟨τ', v, off, len, hh, hb, h1, h2⟩ := (OwnBlock_cons ls τ x).mpr hx
      exact ⟨τ', v, off, len, List.mem_cons_of_mem _ hh, hb, h1, h2⟩

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The block of a variable is read off the locals of the context -/
theorem BlockOf_ext {resolve : Ty N → Ty N} {ctx : Ctx} {Γ : List (Ty N)} {s s' : L.St}
    (hloc : ∀ ls ∈ ctx, ∀ y ∈ ls, s'.loc y = s.loc y) {τ : Ty N} (v : Var N Γ τ) (off len : Nat) :
    BlockOf resolve ctx s' v off len ↔ BlockOf resolve ctx s v off len := by
  constructor
  · rintro ⟨le, n, la, hl, hla, hoff, hlen⟩
    exact ⟨le, n, la, hl, hla, by rw [← hloc _ (List.mem_of_getElem? hla) la (by simp)]; exact hoff, hlen⟩
  · rintro ⟨le, n, la, hl, hla, hoff, hlen⟩
    exact ⟨le, n, la, hl, hla, by rw [hloc _ (List.mem_of_getElem? hla) la (by simp)]; exact hoff, hlen⟩

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The owned blocks are read off the locals of the context -/
theorem OwnBlock_ext {resolve : Ty N → Ty N} {ctx : Ctx} {own : Own} {Γ : List (Ty N)} {s s' : L.St}
    (hloc : ∀ ls ∈ ctx, ∀ y ∈ ls, s'.loc y = s.loc y) (x : Nat) :
    OwnBlock resolve ctx own Γ s' x ↔ OwnBlock resolve ctx own Γ s x := by
  constructor
  · rintro ⟨τ, v, off, len, hh, hb, h1, h2⟩
    exact ⟨τ, v, off, len, hh, (BlockOf_ext hloc v off len).mp hb, h1, h2⟩
  · rintro ⟨τ, v, off, len, hh, hb, h1, h2⟩
    exact ⟨τ, v, off, len, hh, (BlockOf_ext hloc v off len).mpr hb, h1, h2⟩

/-- The owned blocks in an extension of the memory which keeps the locals of the context -/
theorem OwnInv_ext {resolve : Ty N → Ty N} {ctx : Ctx} {own : Own} {lv : Nat → Prop} {Γ : List (Ty N)}
    {env : Env N (W₀.instW R C).env Γ} {s s' : L.St} (h : OwnInv W₀ R C resolve ctx own lv env s)
    (hm : MemExt s.mem s'.mem) (hloc : ∀ ls ∈ ctx, ∀ y ∈ ls, s'.loc y = s.loc y) :
    OwnInv W₀ R C resolve ctx own lv env s' := by
  obtain ⟨hnd, hown, hdis, hsafe⟩ := h
  refine ⟨hnd, fun h hh => ?_, fun τ τ' v v' off len off' len' x hv hv' hne hb hb' =>
    hdis τ τ' v v' off len off' len' x hv hv' hne ((BlockOf_ext hloc v _ _).mp hb) ((BlockOf_ext hloc v' _ _).mp hb'),
    fun τ' v' l hv' hl' hnot => ?_⟩
  · obtain ⟨τ, v, ty, k, off, len, hv, hτ, hb, htop⟩ := hown h hh
    exact ⟨τ, v, ty, k, off, len, hv, hτ, (BlockOf_ext hloc v off len).mpr hb, Nat.le_trans htop hm.le_top⟩
  · obtain ⟨ls, S, hls, hfp, hbelow, havoid, hplain⟩ := hsafe τ' v' l hv' hl' hnot
    have hmapl : ls.map s'.loc = ls.map s.loc :=
      List.map_congr_left fun y hy => hloc ls (List.mem_of_getElem? hls) y hy
    refine ⟨ls, S, hls, ?_, fun x hx => Nat.lt_of_lt_of_le (hbelow x hx) hm.le_top,
      fun x hx hob => havoid x hx ((OwnBlock_ext hloc x).mp hob), fun hpl => ?_⟩
    · rw [hmapl]
      exact hfp.stable hm (fun _ h => h.elim)
    · obtain ⟨hfpw, havw⟩ := hplain hpl
      rw [hmapl]
      exact ⟨hfpw.stable hm (fun _ h => h.elim), fun x hx hob =>
        havw x (((hfpw.2 _ _ hm (fun _ h => h.elim)).2 x).mp hx) ((OwnBlock_ext hloc x).mp hob)⟩

/-- A new variable, not owned, whose footprints avoid the owned blocks -/
theorem OwnInv_cons {resolve : Ty N → Ty N} {ctx : Ctx} {own : Own} {lv : Nat → Prop} {Γ : List (Ty N)}
    {env : Env N (W₀.instW R C).env Γ} {s : L.St} (h : OwnInv W₀ R C resolve ctx own lv env s)
    {τ : Ty N} (ls : List Nat) (x : τ.denote (W₀.instW R C).env)
    (hx : ∀ l, layout resolve τ = .ok l → ∃ S, Fp (W₀.instW R C) s.mem l τ x (ls.map s.loc) S ∧
      (∀ a, S a → a < top s.mem) ∧ (∀ a, S a → ¬ OwnBlock resolve ctx own Γ s a) ∧
      (τ.plain → FpW (W₀.instW R C) s.mem l τ x (ls.map s.loc) ∧
        ∀ a, fpW s.mem l (ls.map s.loc) a → ¬ OwnBlock resolve ctx own Γ s a)) :
    OwnInv W₀ R C resolve (ls :: ctx) (Own.shift own 1) (liveExt 1 lv) (x ::ₑ env) s := by
  obtain ⟨hnd, hown, hdis, hsafe⟩ := h
  refine ⟨List.Nodup.map (fun a b h => by simpa using h) hnd, fun h hh => ?_, fun τ₁ τ₂ v₁ v₂ off len off' len' y
    hv₁ hv₂ hne hb₁ hb₂ => ?_, fun τ' v' l hv' hl' hnot => ?_⟩
  · simp only [Own.shift, List.mem_map] at hh
    obtain ⟨h₀, hh₀, rfl⟩ := hh
    obtain ⟨τ₀, v, ty, k, off, len, hv, hτ, ⟨le, n, la, hl, hla, hoff, hlen⟩, htop⟩ := hown h₀ hh₀
    exact ⟨τ₀, .succ v, ty, k, off, len, by simp [Var.toNat, hv], hτ,
      ⟨le, n, la, hl, by simpa [Var.toNat] using hla, hoff, hlen⟩, htop⟩
  · cases v₁ with
    | zero => simp [Own.shift, Var.toNat] at hv₁
    | succ v₁ =>
    cases v₂ with
    | zero => simp [Own.shift, Var.toNat] at hv₂
    | succ v₂ =>
    obtain ⟨le, n, la, hl, hla, hoff, hlen⟩ := hb₁
    obtain ⟨le', n', la', hl', hla', hoff', hlen'⟩ := hb₂
    exact hdis _ _ v₁ v₂ off len off' len' y (by simpa [Own.shift, Var.toNat] using hv₁)
      (by simpa [Own.shift, Var.toNat] using hv₂) (by simpa [Var.toNat] using hne)
      ⟨le, n, la, hl, by simpa [Var.toNat] using hla, hoff, hlen⟩
      ⟨le', n', la', hl', by simpa [Var.toNat] using hla', hoff', hlen'⟩
  · cases v' with
    | zero =>
      obtain ⟨S, hfp, hbelow, havoid, hplain⟩ := hx l hl'
      exact ⟨ls, S, rfl, hfp, hbelow, fun y hy hob => havoid y hy ((OwnBlock_cons ls _ y).mp hob),
        fun hpl => ⟨(hplain hpl).1, fun y hy hob => (hplain hpl).2 y hy ((OwnBlock_cons ls _ y).mp hob)⟩⟩
    | succ v' =>
      have hnot' : v'.toNat ∉ own := fun hm => hnot (by simp [Own.shift, Var.toNat, hm])
      obtain ⟨ls', S, hls, hfp, hbelow, havoid, hplain⟩ :=
        hsafe τ' v' l (by simpa [liveExt, Var.toNat] using hv') hl' hnot'
      exact ⟨ls', S, by simpa [Var.toNat] using hls, hfp, hbelow,
        fun y hy hob => havoid y hy ((OwnBlock_cons ls _ y).mp hob),
        fun hpl => ⟨(hplain hpl).1, fun y hy hob => (hplain hpl).2 y hy ((OwnBlock_cons ls _ y).mp hob)⟩⟩

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem OwnBlock_append {resolve : Ty N → Ty N} {s : L.St} :
    ∀ {Δ Γ : List (Ty N)} (vs ctx : Ctx) (own : Own), vs.length = Δ.length → ∀ (x : Nat),
      OwnBlock resolve (vs ++ ctx) (Own.shift own Δ.length) (Δ ++ Γ) s x ↔ OwnBlock resolve ctx own Γ s x
  | [], _, [], ctx, own, _, x => by simp [Own.shift]
  | _ :: _, _, [], _, _, hlen, _ => by simp at hlen
  | [], _, _ :: _, _, _, hlen, _ => by simp at hlen
  | τ :: Δ, Γ, ls :: vs, ctx, own, hlen, x => by
    have hsh : Own.shift own (τ :: Δ).length = Own.shift (Own.shift own Δ.length) 1 := by
      simp only [Own.shift, List.map_map, List.length_cons]
      congr 1
    rw [hsh, List.cons_append, List.cons_append, OwnBlock_cons]
    exact OwnBlock_append vs ctx own (by simpa using hlen) x

/-- New variables, not owned, whose footprints avoid the owned blocks -/
theorem OwnInv_append {resolve : Ty N → Ty N} {lv : Nat → Prop} {s : L.St} :
    ∀ {Δ Γ : List (Ty N)} (vs : Ctx) (ctx : Ctx) (b : Env N (W₀.instW R C).env Δ)
      (env : Env N (W₀.instW R C).env Γ) (own : Own), vs.length = Δ.length →
      OwnInv W₀ R C resolve ctx own lv env s →
      (∀ (τ : Ty N) (v : Var N Δ τ) (l : Layout), layout resolve τ = .ok l → ∃ ls, vs[v.toNat]? = some ls ∧
        ∃ S, Fp (W₀.instW R C) s.mem l τ (v.get b) (ls.map s.loc) S ∧ (∀ a, S a → a < top s.mem) ∧
          (∀ a, S a → ¬ OwnBlock resolve ctx own Γ s a) ∧
          (τ.plain → FpW (W₀.instW R C) s.mem l τ (v.get b) (ls.map s.loc) ∧
            ∀ a, fpW s.mem l (ls.map s.loc) a → ¬ OwnBlock resolve ctx own Γ s a)) →
      OwnInv W₀ R C resolve (vs ++ ctx) (Own.shift own Δ.length) (liveExt Δ.length lv) (b.append env) s
  | [], _, [], ctx, .nil, env, own, _, h, _ => by
    simpa [Own.shift, Env.append] using OwnInv.mono W₀ R C h (lv' := liveExt 0 lv) fun i hi => by simpa using hi
  | _ :: _, _, [], _, .cons _ _, _, _, hlen, _, _ => by simp at hlen
  | [], _, _ :: _, _, .nil, _, _, hlen, _, _ => by simp at hlen
  | τ :: Δ, Γ, ls :: vs, ctx, .cons x b, env, own, hlen, h, hb => by
    have hvsl : vs.length = Δ.length := by simpa using hlen
    have ih := OwnInv_append vs ctx b env own hvsl h (fun τ' v l hl => by
      obtain ⟨ls', hls', hfp⟩ := hb τ' (.succ v) l hl
      exact ⟨ls', by simpa [Var.toNat] using hls', hfp⟩)
    have := OwnInv_cons W₀ R C ih ls x (fun l hl => by
      obtain ⟨ls', hls', S, hfp, hbelow, havoid, hplain⟩ := hb τ .zero l hl
      simp only [Var.toNat, List.getElem?_cons_zero, Option.some.injEq] at hls'
      subst hls'
      exact ⟨S, hfp, hbelow, fun a ha hob => havoid a ha ((OwnBlock_append vs ctx own hvsl a).mp hob),
        fun hpl => ⟨(hplain hpl).1, fun a ha hob =>
          (hplain hpl).2 a ha ((OwnBlock_append vs ctx own hvsl a).mp hob)⟩⟩)
    have hsh : Own.shift (Own.shift own Δ.length) 1 = Own.shift own (τ :: Δ).length := by
      simp only [Own.shift, List.map_map, List.length_cons]
      congr 1
    rw [hsh] at this
    exact OwnInv.mono W₀ R C this (liveExt_succ _ lv)

omit [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The type of a variable is the entry of its context at its index -/
theorem Var.getElem?_toNat : ∀ {Γ : List (Ty N)} {τ : Ty N} (v : Var N Γ τ), Γ[v.toNat]? = some τ
  | _ :: _, _, .zero => rfl
  | _ :: _, _, .succ v => by simpa [Var.toNat] using Var.getElem?_toNat v

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The footprint of an owned array of scalars is its block -/
theorem owner_fp {resolve : Ty N → Ty N} (hres : resolve = subst R C) {ctx : Ctx} {s : L.St}
    {Γ : List (Ty N)} {τ : Ty N} {ty : ScalarTy} {k : CArg} (hτ : τ = .array (.scalar ty) k) {v : Var N Γ τ}
    {off len : Nat} (hb : BlockOf resolve ctx s v off len) {l : Layout} (hl : layout resolve τ = .ok l)
    {ls : List Nat} (hls : ctx[v.toNat]? = some ls) {x : Nat} (hx : fpW s.mem l (ls.map s.loc) x) :
    off ≤ x ∧ x < off + len := by
  obtain ⟨le, n, la, hl', hla, rfl, rfl⟩ := hb
  rw [hl] at hl'; cases hl'
  rw [hls] at hla; cases hla
  simp only [List.map_cons, List.map_nil] at hx
  rw [fpW_block_one] at hx
  rcases hx with hb' | ⟨i, hi, hf⟩
  · exact hb'
  · -- the elements are scalars: no block
    exfalso
    subst hτ hres
    have hl2 : layoutAt (layoutF (maxDepth - 1)) (.array (.scalar ty) (substCArg C k)) = .ok (.block le n) := hl
    obtain ⟨_, _, le', -, hle', -, hb⟩ := layoutAt_array _ _ _ _ hl2
    cases hb
    have hnb : noBlockL le = true := by
      rcases layoutAt_scalar' _ ty le hle' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    exact fpW_noBlock _ le hnb _ x hf

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The elements of an array of scalars have no container -/
theorem scalarArray_elem {resolve : Ty N → Ty N} (hres : resolve = subst R C) {ty : ScalarTy} {k : CArg}
    {le : Layout} {n : Nat} (hl : layout resolve (.array (.scalar ty) k) = .ok (.block le n)) : noBlockL le = true := by
  subst hres
  have hl2 : layoutAt (layoutF (maxDepth - 1)) (.array (.scalar ty) (substCArg C k)) = .ok (.block le n) := hl
  obtain ⟨_, _, le', -, hle', -, hb⟩ := layoutAt_array _ _ _ _ hl2
  cases hb
  rcases layoutAt_scalar' _ ty le hle' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl

/-- Fewer owned variables: the others not read, or holding blocks of their own -/
theorem OwnInv.restrict {resolve : Ty N → Ty N} (hres : resolve = subst R C) {ctx : Ctx} {own own' : Own}
    {lv : Nat → Prop} {Γ : List (Ty N)} {env : Env N (W₀.instW R C).env Γ} {s : L.St}
    (h : OwnInv W₀ R C resolve ctx own lv env s) (hc : CtxRel (W₀.instW R C) resolve ctx lv fr env s)
    (hsub : ∀ i ∈ own', i ∈ own) (hnd : own'.Nodup) : OwnInv W₀ R C resolve ctx own' lv env s := by
  obtain ⟨-, hown, hdis, hsafe⟩ := h
  refine ⟨hnd, fun h hh => hown h (hsub h hh), fun τ τ' v v' off len off' len' x hv hv' hne hb hb' =>
    hdis τ τ' v v' off len off' len' x (hsub _ hv) (hsub _ hv') hne hb hb', fun τ v l hv hl hnot => ?_⟩
  by_cases hmem : v.toNat ∈ own
  · -- a demoted owner: its footprint is its block, disjoint from the others
    obtain ⟨τ₀, v₀, ty, k, off, len, hv₀, hτ, hb, htop⟩ := hown _ hmem
    have hτ0 : τ = τ₀ := by
      have h1 := Var.getElem?_toNat v; have h2 := Var.getElem?_toNat v₀
      rw [hv₀] at h2; rw [h1] at h2; exact Option.some.inj h2
    subst hτ0
    have hbv : BlockOf resolve ctx s v off len := by
      obtain ⟨le, n, la, hl₁, hla, hoff, hlen⟩ := hb
      exact ⟨le, n, la, hl₁, by rw [← hv₀]; exact hla, hoff, hlen⟩
    subst hτ
    obtain ⟨ls, hls, -⟩ := hc.vars _ v l hv hl
    have hpl : (Ty.array (.scalar ty) k : Ty N).plain := rfl
    obtain ⟨hfpw, -⟩ := hc.fp _ v l hv hl hpl ls hls
    have havoid : ∀ x, fpW s.mem l (ls.map s.loc) x → ¬ OwnBlock resolve ctx own' Γ s x := by
      rintro x hx ⟨τ₁, v₁, off₁, len₁, hv₁, hb₁, h1, h2⟩
      have hin := owner_fp R C hres rfl hbv hl hls hx
      have hne : v.toNat ≠ v₁.toNat := fun he => hnot (he ▸ hv₁)
      exact hdis _ _ v v₁ off len off₁ len₁ x hmem (hsub _ hv₁) hne hbv hb₁ hin.1 hin.2 ⟨h1, h2⟩
    exact ⟨ls, fpW s.mem l (ls.map s.loc), hls, fun D m' hm hD => (hfpw.2 D m' hm hD).1, hfpw.1, havoid,
      fun _ => ⟨hfpw, havoid⟩⟩
  · obtain ⟨ls, S, hls, hfp, hbelow, havoid, hplain⟩ := hsafe τ v l hv hl hmem
    exact ⟨ls, S, hls, hfp, hbelow, fun x hx hob => havoid x hx (OwnBlock.sub hsub hob),
      fun hpl => ⟨(hplain hpl).1, fun x hx hob => (hplain hpl).2 x hx (OwnBlock.sub hsub hob)⟩⟩

/-- Another frame, which the footprints of the live variables avoid -/
theorem CtxRel.reframe {W : WEnv N} {resolve : Ty N → Ty N} {ctx : Ctx} {lv : Nat → Prop} {Γ : List (Ty N)}
    {env : Env N W.env Γ} {s : L.St} (h : CtxRel W resolve ctx lv fr env s) (F : Nat → Prop)
    (hF : ∀ a, F a → a < top s.mem)
    (hav : ∀ (τ : Ty N) (v : Var N Γ τ) (l : Layout), lv v.toNat → layout resolve τ = .ok l → τ.plain →
      ∀ ls, ctx[v.toNat]? = some ls → ∀ a, F a → ¬ fpW s.mem l (ls.map s.loc) a) :
    CtxRel W resolve ctx lv F env s :=
  ⟨h.ok, h.vars, hF, fun τ v l hv hl hpl ls hls => ⟨(h.fp τ v l hv hl hpl ls hls).1, hav τ v l hv hl hpl ls hls⟩⟩

/-- The frame of a value which does not read the owned variables `kept`: their blocks too -/
theorem CtxRel.keep {resolve : Ty N → Ty N} (hres : resolve = subst R C) {ctx : Ctx} {own kept : Own}
    {lv : Nat → Prop} {Γ : List (Ty N)} {env : Env N (W₀.instW R C).env Γ} {s : L.St}
    (hc : CtxRel (W₀.instW R C) resolve ctx lv fr env s) (hown : OwnInv W₀ R C resolve ctx own lv env s)
    (hkept : ∀ i ∈ kept, i ∈ own ∧ ¬ lv i) :
    CtxRel (W₀.instW R C) resolve ctx lv (fun a => fr a ∨ OwnBlock resolve ctx kept Γ s a) env s := by
  obtain ⟨-, hownb, hdis, hsafe⟩ := hown
  refine hc.reframe _ (fun a ha => ha.elim (hc.below a) ?_) fun τ v l hv hl hpl ls hls a ha hf => ?_
  · rintro ⟨τ₁, v₁, off₁, len₁, hv₁, hb₁, h1, h2⟩
    obtain ⟨τ₀, v₀, ty, k, off, len, hv₀, hτ, hb, htop⟩ := hownb _ (hkept _ hv₁).1
    have hτ' : τ₁ = τ₀ := by
      have e1 := Var.getElem?_toNat v₁; have e2 := Var.getElem?_toNat v₀
      rw [hv₀] at e2; rw [e1] at e2; exact Option.some.inj e2
    subst hτ'
    have hb₀ : BlockOf resolve ctx s v₁ off len := by
      obtain ⟨le, n, la, hl₁, hla, hoff, hlen⟩ := hb
      exact ⟨le, n, la, hl₁, by rw [← hv₀]; exact hla, hoff, hlen⟩
    obtain ⟨rfl, rfl⟩ := BlockOf.unique hb₁ hb₀
    omega
  rcases ha with ha | ha
  · exact (hc.fp τ v l hv hl hpl ls hls).2 a ha hf
  · obtain ⟨τ₁, v₁, off₁, len₁, hv₁, hb₁, h1, h2⟩ := ha
    by_cases hmem : v.toNat ∈ own
    · obtain ⟨τ₀, v₀, ty, k, off, len, hv₀, hτ, hb, -⟩ := hownb _ hmem
      have hτ0 : τ = τ₀ := by
        have e1 := Var.getElem?_toNat v; have e2 := Var.getElem?_toNat v₀
        rw [hv₀] at e2; rw [e1] at e2; exact Option.some.inj e2
      subst hτ0
      have hbv : BlockOf resolve ctx s v off len := by
        obtain ⟨le, n, la, hl₁, hla, hoff, hlen⟩ := hb
        exact ⟨le, n, la, hl₁, by rw [← hv₀]; exact hla, hoff, hlen⟩
      have hin := owner_fp R C hres hτ hbv hl hls hf
      have hne : v.toNat ≠ v₁.toNat := fun he => (hkept _ hv₁).2 (he ▸ hv)
      exact hdis _ _ v v₁ off len off₁ len₁ a hmem (hkept _ hv₁).1 hne hbv hb₁ hin.1 hin.2 ⟨h1, h2⟩
    · obtain ⟨ls', S, hls', -, -, -, hplain⟩ := hsafe τ v l hv hl hmem
      rw [hls] at hls'; cases hls'
      exact (hplain hpl).2 a hf (OwnBlock.sub (fun i hi => (hkept i hi).1) ⟨τ₁, v₁, off₁, len₁, hv₁, hb₁, h1, h2⟩)

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The frame of a value which reads variables without blocks only: the arena below its top -/
theorem CtxRel.flat {W : WEnv N} {resolve : Ty N → Ty N} {ctx : Ctx} {lv : Nat → Prop} {Γ : List (Ty N)}
    {env : Env N W.env Γ} {s : L.St} (hc : CtxRel W resolve ctx lv fr env s)
    (hflat : ∀ (τ : Ty N) (v : Var N Γ τ), lv v.toNat → τ.flatB = true) :
    CtxRel W resolve ctx lv (fun a => a < top s.mem) env s :=
  hc.reframe _ (fun _ h => h) fun τ v l hv hl _ ls hls a _ hf => by
    obtain ⟨ls', hls', hr⟩ := hc.vars τ v l hv hl
    rw [hls] at hls'; cases hls'
    exact (FpW_flat (hflat τ v hv) hr).2 a hf

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The same variable, by its index -/
theorem BlockOf.of_toNat {resolve : Ty N → Ty N} {ctx : Ctx} {s : L.St} {Γ : List (Ty N)} {τ τ' : Ty N}
    {v : Var N Γ τ} {v' : Var N Γ τ'} (h : v.toNat = v'.toNat) {off len : Nat}
    (hb : BlockOf resolve ctx s v off len) : BlockOf resolve ctx s v' off len := by
  have e1 := Var.getElem?_toNat v; have e2 := Var.getElem?_toNat v'
  rw [h, e2] at e1
  obtain rfl := (Option.some.inj e1).symm
  obtain ⟨le, n, la, hl, hla, hoff, hlen⟩ := hb
  exact ⟨le, n, la, hl, by rw [← h]; exact hla, hoff, hlen⟩

/-- An owned block is below the top of the arena -/
theorem OwnInv.block_top {resolve : Ty N → Ty N} {ctx : Ctx} {own : Own} {lv : Nat → Prop} {Γ : List (Ty N)}
    {env : Env N (W₀.instW R C).env Γ} {s : L.St} (h : OwnInv W₀ R C resolve ctx own lv env s) {τ : Ty N}
    (v : Var N Γ τ) {off len : Nat} (hv : v.toNat ∈ own) (hb : BlockOf resolve ctx s v off len) :
    off + len ≤ top s.mem := by
  obtain ⟨τ₀, v₀, -, -, off₀, len₀, hv₀, -, hb₀, htop⟩ := h.2.1 _ hv
  obtain ⟨rfl, rfl⟩ := BlockOf.unique hb (BlockOf.of_toNat hv₀ hb₀)
  exact htop

/-- A new variable owning a fresh block (at or above the top of the arena before); the other
owned blocks stay owned -/
theorem OwnInv_fresh {resolve : Ty N → Ty N} {ctx : Ctx} {own : Own} {lv : Nat → Prop} {Γ : List (Ty N)}
    {env : Env N (W₀.instW R C).env Γ} {s₀ s : L.St} (h : OwnInv W₀ R C resolve ctx own lv env s₀)
    (hm : MemExt s₀.mem s.mem) (hloc : ∀ ls ∈ ctx, ∀ y ∈ ls, s.loc y = s₀.loc y)
    {τ : Ty N} {ty : ScalarTy} {k : CArg} (hτ : τ = .array (.scalar ty) k) {le : Layout} {n : Nat}
    (hl : layout resolve τ = .ok (.block le n)) (l₀ : Nat) (x : τ.denote (W₀.instW R C).env)
    (hfresh : ∀ y, (s.loc l₀).toNat ≤ y → y < (s.loc l₀).toNat + n * le.size → top s₀.mem ≤ y)
    (hfit : (s.loc l₀).toNat + n * le.size ≤ top s.mem) :
    OwnInv W₀ R C resolve ([l₀] :: ctx) (0 :: Own.shift own 1) (liveExt 1 lv) (x ::ₑ env) s := by
  have hold : ∀ {τ' : Ty N} (v : Var N Γ τ') (off len : Nat), v.toNat ∈ own → BlockOf resolve ctx s₀ v off len →
      off + len ≤ top s₀.mem := fun v _ _ hv hb => OwnInv.block_top W₀ R C h v hv hb
  obtain ⟨hnd, hown, hdis, hsafe⟩ := h
  have hbnew : BlockOf resolve ([l₀] :: ctx) s (.zero : Var N (τ :: Γ) τ) (s.loc l₀).toNat (n * le.size) :=
    ⟨le, n, l₀, hl, rfl, rfl, rfl⟩
  have hsucc : ∀ {τ' : Ty N} (v : Var N Γ τ') (off len : Nat),
      BlockOf resolve ([l₀] :: ctx) s (.succ v : Var N (τ :: Γ) τ') off len ↔ BlockOf resolve ctx s₀ v off len := by
    intro τ' v off len
    rw [← BlockOf_ext hloc v off len]
    constructor
    · rintro ⟨le, n, la, hl, hla, hoff, hlen⟩; exact ⟨le, n, la, hl, by simpa [Var.toNat] using hla, hoff, hlen⟩
    · rintro ⟨le, n, la, hl, hla, hoff, hlen⟩; exact ⟨le, n, la, hl, by simpa [Var.toNat] using hla, hoff, hlen⟩
  have hmemS : ∀ (i : Nat), i + 1 ∈ (0 :: Own.shift own 1) ↔ i ∈ own := fun i => by simp [Own.shift]
  have hnew : ∀ y, OwnBlock resolve ([l₀] :: ctx) (0 :: Own.shift own 1) (τ :: Γ) s y →
      top s₀.mem ≤ y ∨ OwnBlock resolve ctx own Γ s₀ y := by
    intro y hy
    rcases (OwnBlock_cons0 [l₀] τ y).mp hy with ⟨off, len, hb, h1, h2⟩ | hy
    · obtain ⟨rfl, rfl⟩ := BlockOf.unique hb hbnew; exact Or.inl (hfresh y h1 h2)
    · exact Or.inr ((OwnBlock_ext hloc y).mp hy)
  refine ⟨?_, fun h hh => ?_, fun τ₁ τ₂ v₁ v₂ off len off' len' y hv₁ hv₂ hne hb₁ hb₂ => ?_,
    fun τ' v' l hv' hl' hnot => ?_⟩
  · exact List.nodup_cons.mpr ⟨by simp [Own.shift], List.Nodup.map (fun a b h => by simpa using h) hnd⟩
  · rcases List.mem_cons.mp hh with rfl | hh
    · exact ⟨τ, .zero, ty, k, _, _, rfl, hτ, hbnew, hfit⟩
    · simp only [Own.shift, List.mem_map] at hh
      obtain ⟨h₀, hh₀, rfl⟩ := hh
      obtain ⟨τ₀, v, ty₀, k₀, off, len, hv, hτ₀, hb, htop⟩ := hown h₀ hh₀
      exact ⟨τ₀, .succ v, ty₀, k₀, off, len, by simp [Var.toNat, hv], hτ₀, (hsucc v off len).mpr hb,
        Nat.le_trans htop hm.le_top⟩
  · cases v₁ with
    | zero =>
      cases v₂ with
      | zero => exact absurd rfl hne
      | succ v₂ =>
        obtain ⟨rfl, rfl⟩ := BlockOf.unique hb₁ hbnew
        have := hold v₂ _ _ ((hmemS _).mp hv₂) ((hsucc v₂ off' len').mp hb₂)
        intro h1 h2 ⟨h3, h4⟩
        have := hfresh y h1 h2
        omega
    | succ v₁ =>
      cases v₂ with
      | zero =>
        obtain ⟨rfl, rfl⟩ := BlockOf.unique hb₂ hbnew
        have := hold v₁ _ _ ((hmemS _).mp hv₁) ((hsucc v₁ off len).mp hb₁)
        intro h1 h2 ⟨h3, h4⟩
        have := hfresh y h3 h4
        omega
      | succ v₂ =>
        exact hdis _ _ v₁ v₂ off len off' len' y ((hmemS _).mp hv₁) ((hmemS _).mp hv₂)
          (by simpa [Var.toNat] using hne) ((hsucc v₁ off len).mp hb₁) ((hsucc v₂ off' len').mp hb₂)
  · cases v' with
    | zero => exact absurd (List.mem_cons_self) hnot
    | succ v' =>
      have hnot' : v'.toNat ∉ own := fun hm' => hnot ((hmemS _).mpr hm')
      obtain ⟨ls, S, hls, hfp, hbelow, havoid, hplain⟩ :=
        hsafe τ' v' l (by simpa [liveExt, Var.toNat] using hv') hl' hnot'
      have hmapl : ls.map s.loc = ls.map s₀.loc :=
        List.map_congr_left fun y hy => hloc ls (List.mem_of_getElem? hls) y hy
      refine ⟨ls, S, by simpa [Var.toNat] using hls, ?_, fun y hy => Nat.lt_of_lt_of_le (hbelow y hy) hm.le_top,
        fun y hy hob => ?_, fun hpl => ?_⟩
      · show Fp _ _ _ _ _ _ _
        rw [hmapl]; exact hfp.stable hm (fun _ h => h.elim)
      · rcases hnew y hob with h1 | h1
        · have := hbelow y hy; omega
        · exact havoid y hy h1
      · obtain ⟨hfpw, havw⟩ := hplain hpl
        have hs := (hfpw.2 _ _ hm (fun _ h => h.elim)).2
        show FpW _ _ _ _ _ _ ∧ _
        rw [hmapl]
        refine ⟨hfpw.stable hm (fun _ h => h.elim), fun y hy hob => ?_⟩
        have hy₀ := (hs y).mp hy
        rcases hnew y hob with h1 | h1
        · have := hfpw.1 y hy₀; omega
        · exact havw y hy₀ h1

omit [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem Tys.flatB_append : ∀ (a b : List (Ty N)), Tys.flatB (a ++ b) = (Tys.flatB a && Tys.flatB b)
  | [], _ => by simp [Tys.flatB]
  | t :: a, b => by simp [Tys.flatB, Tys.flatB_append a b, Bool.and_assoc]

mutual
  /-- The variables a pattern binds in a value without blocks have none -/
  theorem Pat.flatB_bound : ∀ {α : Ty N} {Δ : List (Ty N)} (p : Pat N α Δ), α.flatB = true → Tys.flatB Δ = true
    | _, _, .var, h => by simp [Tys.flatB, h]
    | _, _, .ignore, _ => rfl
    | _, _, .tuple ps, h => Pats.flatB_bound ps (by simpa [Ty.flatB] using h)
  theorem Pats.flatB_bound : ∀ {tys Δ : List (Ty N)} (ps : Pats N tys Δ), Tys.flatB tys = true → Tys.flatB Δ = true
    | _, _, .nil, _ => rfl
    | _, _, .cons p ps, h => by
      simp only [Tys.flatB, Bool.and_eq_true] at h
      rw [Tys.flatB_append, Pat.flatB_bound p h.1, Pats.flatB_bound ps h.2]; rfl
end

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem Var.flatB : ∀ {Δ : List (Ty N)} {τ : Ty N}, Tys.flatB Δ = true → Var N Δ τ → τ.flatB = true
  | _ :: _, _, h, .zero => by simp only [Tys.flatB, Bool.and_eq_true] at h; exact h.1
  | _ :: _, _, h, .succ v => by simp only [Tys.flatB, Bool.and_eq_true] at h; exact Var.flatB h.2 v

omit [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem Tys.plainB_append : ∀ (a b : List (Ty N)), Tys.plainB (a ++ b) = (Tys.plainB a && Tys.plainB b)
  | [], _ => by simp [Tys.plainB]
  | t :: a, b => by simp [Tys.plainB, Tys.plainB_append a b, Bool.and_assoc]

mutual
  /-- The variables a pattern binds in a value of a plain descriptor are plain -/
  theorem Pat.plainB_bound : ∀ {α : Ty N} {Δ : List (Ty N)} (p : Pat N α Δ), α.plainB = true → Tys.plainB Δ = true
    | _, _, .var, h => by simp [Tys.plainB, h]
    | _, _, .ignore, _ => rfl
    | _, _, .tuple ps, h => Pats.plainB_bound ps (by simpa [Ty.plainB] using h)
  theorem Pats.plainB_bound : ∀ {tys Δ : List (Ty N)} (ps : Pats N tys Δ), Tys.plainB tys = true →
      Tys.plainB Δ = true
    | _, _, .nil, _ => rfl
    | _, _, .cons p ps, h => by
      simp only [Tys.plainB, Bool.and_eq_true] at h
      rw [Tys.plainB_append, Pat.plainB_bound p h.1, Pats.plainB_bound ps h.2]; rfl
end

omit [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem Var.plainB : ∀ {Δ : List (Ty N)} {τ : Ty N}, Tys.plainB Δ = true → Var N Δ τ → τ.plain
  | _ :: _, _, h, .zero => by simp only [Tys.plainB, Bool.and_eq_true] at h; exact h.1
  | _ :: _, _, h, .succ v => by simp only [Tys.plainB, Bool.and_eq_true] at h; exact Var.plainB h.2 v

/-! ### The owned blocks past a binding (phase L.5d G3) -/

/-- The frame of the value of a binding (`ownBind`): the arena below its top for a fresh
array of scalars; the frame and the blocks of the owned variables it does not read for a
value with blocks -/
def bindFrame (resolve : Ty N → Ty N) (ctx : Ctx) (own : Own) {α : Ty N} {Δ : List (Ty N)} (p : Pat N α Δ)
    (fresh : Bool) (fvs : List Nat) (fr : Nat → Prop) (Γ : List (Ty N)) (s : L.St) : Nat → Prop :=
  if fresh && p.isVar && scalarArray α then fun a => a < top s.mem
  else if α.flatB then fr
  else fun a => fr a ∨ OwnBlock resolve ctx (own.filter (!fvs.contains ·)) Γ s a

theorem bindFrame_below {resolve : Ty N → Ty N} {ctx : Ctx} {own : Own} {lv : Nat → Prop} {Γ : List (Ty N)}
    {env : Env N (W₀.instW R C).env Γ} {s : L.St} (h : OwnInv W₀ R C resolve ctx own lv env s)
    {α : Ty N} {Δ : List (Ty N)} (p : Pat N α Δ) (fresh : Bool) (fvs : List Nat) (hfr : ∀ a, fr a → a < top s.mem) :
    ∀ a, bindFrame resolve ctx own p fresh fvs fr Γ s a → a < top s.mem := by
  unfold bindFrame
  split
  · exact fun _ h => h
  split
  · exact hfr
  rintro a (ha | ⟨τ, v, off, len, hv, hb, h1, h2⟩)
  · exact hfr a ha
  · have := OwnInv.block_top W₀ R C h v (List.mem_of_mem_filter hv) hb; omega

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
theorem bindFrame_fr {resolve : Ty N → Ty N} {ctx : Ctx} {own : Own} {Γ : List (Ty N)} {s : L.St}
    {α : Ty N} {Δ : List (Ty N)} (p : Pat N α Δ) (fresh : Bool) (fvs : List Nat) (hfr : ∀ a, fr a → a < top s.mem) :
    ∀ a, fr a → bindFrame resolve ctx own p fresh fvs fr Γ s a := by
  unfold bindFrame
  split
  · exact hfr
  split
  · exact fun _ h => h
  · exact fun _ h => Or.inl h

/-- The context relation on the variables a bound value reads (`lve`), at its frame -/
theorem bindFrame_ctx {st : St N} (hres : st.resolve = subst R C) {ctx : Ctx} {own : Own} {lv lve : Nat → Prop}
    {Γ : List (Ty N)} {env : Env N (W₀.instW R C).env Γ} {s : L.St} {α : Ty N} {Δ : List (Ty N)} (p : Pat N α Δ)
    (fresh : Bool) (fvs : List Nat) (hc : CtxRel (W₀.instW R C) st.resolve ctx lv fr env s)
    (hown : OwnInv W₀ R C st.resolve ctx own lv env s) (hle : ∀ i, lve i → lv i) (hfvs : ∀ i, lve i → i ∈ fvs)
    (hfresh : (fresh && p.isVar && scalarArray α) = true → ∀ (τ : Ty N) (v : Var N Γ τ), lve v.toNat →
      τ.flatB = true) :
    CtxRel (W₀.instW R C) st.resolve ctx lve (bindFrame st.resolve ctx own p fresh fvs fr Γ s) env s := by
  unfold bindFrame
  split
  · rename_i h
    exact (hc.mono hle).flat (hfresh h)
  split
  · exact hc.mono hle
  · refine CtxRel.keep W₀ R C hres (hc.mono hle) (OwnInv.mono W₀ R C hown hle) fun i hi => ?_
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hi
    exact ⟨h1, fun hl => by simp [hfvs i hl] at h2⟩

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- Writes above the old top of the arena are allowed by every write set -/
theorem MemExtW.dropAbove {D : Nat → Prop} {m m' : L.Mem} (h : MemExtW (fun x => D x ∨ top m ≤ x) m m') :
    MemExtW D m m' :=
  ⟨h.bytes, h.words, h.glob, h.size, h.le_top, h.ok, fun i hi hD => h.below i hi (fun h' => h'.elim hD (by omega))⟩

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem DestResW.dropAbove {D : Nat → Prop} {st : St N} {d : Dest} {ss : List L.Stmt} {s₀ : L.St} {Nb : Nat}
    {Q : L.Mem → List L.Word → Prop} (h : DestResW prog (fun x => D x ∨ top s₀.mem ≤ x) st d ss s₀ Nb Q) :
    DestResW prog D st d ss s₀ Nb Q := by
  cases d with
  | ret => obtain ⟨s₁, ws, h₁, hm, ht, hq⟩ := h; exact ⟨s₁, ws, h₁, hm.dropAbove, ht, hq⟩
  | locals ls => obtain ⟨s₁, h₁, hm, ht, hout, hq⟩ := h; exact ⟨s₁, h₁, hm.dropAbove, ht, hout, hq⟩
  | discard => obtain ⟨s₁, h₁, hfr⟩ := h; exact ⟨s₁, h₁, hfr.1.dropAbove, hfr.2⟩

set_option maxHeartbeats 1000000 in
include hW in
/-- The continuation of a binding whose value is in the locals `stl`, at the frame of
`bindFrame` (phase L.5d G3): the context relation on the live variables of `k`, its owned
blocks (`ownBind`), the owned words written below the old top only where `own` was -/
theorem bind_cont {st : St N} (hres : st.resolve = subst R C) {ctx : Ctx} {own : Own} {Γ Δ : List (Ty N)}
    {α : Ty N} (p : Pat N α Δ) (stl : List Nat) {vs : List (List Nat)} (hvs : bindPat st.resolve p stl = .ok vs)
    (hpα : α.plain) {lα : Layout} (hlα : layout st.resolve α = .ok lα) (hstl : stl.length = lα.size)
    {lv lvk : Nat → Prop} (hlvk : ∀ i, lvk i → liveExt Δ.length lv i) (fresh : Bool) (fvs : List Nat)
    {env : Env N (W₀.instW R C).env Γ} (x : α.denote (W₀.instW R C).env) {s₀ s₂ : L.St}
    (hc : CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀) (hown : OwnInv W₀ R C st.resolve ctx own lv env s₀)
    (hm : MemExt s₀.mem s₂.mem) (hloc : ∀ ls ∈ ctx, ∀ y ∈ ls, s₂.loc y = s₀.loc y)
    (hx : RepF (W₀.instW R C) (bindFrame st.resolve ctx own p fresh fvs fr Γ s₀) s₂.mem lα α x (stl.map s₂.loc)) :
    CtxRel (W₀.instW R C) st.resolve (vs ++ ctx) lvk fr ((p.bindEnv x).append env) s₂ ∧
    OwnInv W₀ R C st.resolve (vs ++ ctx) (ownBind own p fresh fvs) lvk ((p.bindEnv x).append env) s₂ ∧
    ∀ y, OwnBlock st.resolve (vs ++ ctx) (ownBind own p fresh fvs) (Δ ++ Γ) s₂ y →
      OwnBlock st.resolve ctx own Γ s₀ y ∨ top s₀.mem ≤ y := by
  have hvsl := (bindPat_length st.resolve).1 p stl vs hvs
  have hFb := bindFrame_below W₀ R C hown p fresh fvs hc.below
  have hcb : CtxRel (W₀.instW R C) st.resolve vs (fun _ => True) (bindFrame st.resolve ctx own p fresh fvs fr Γ s₀)
      (p.bindEnv x) s₂ :=
    (bindPat_ctx W₀ R C hres).1 p stl vs hvs hpα lα hlα x s₂ hm.ok
      (fun a ha => Nat.lt_of_lt_of_le (hFb a ha) hm.le_top) hx
  have hc₀ : CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₂ := CtxRel_ext (instW_mono W₀ hW R C) hc hm hloc
  refine ⟨(CtxRel_append vs ctx _ _ hvsl (hcb.frame (bindFrame_fr p fresh fvs hc.below)) hc₀).mono hlvk, ?_⟩
  unfold ownBind
  by_cases hf : (fresh && p.isVar && scalarArray α) = true
  · -- a fresh array: owned
    rw [if_pos hf]
    have hFe : bindFrame st.resolve ctx own p fresh fvs fr Γ s₀ = fun a => a < top s₀.mem := by
      unfold bindFrame; rw [if_pos hf]
    rw [hFe] at hx
    simp only [Bool.and_eq_true] at hf
    obtain ⟨⟨-, hpv⟩, hsa⟩ := hf
    cases p with
    | ignore => simp [Pat.isVar] at hpv
    | tuple _ => simp [Pat.isVar] at hpv
    | var =>
    obtain ⟨ty, k, rfl⟩ : ∃ ty k, α = .array (.scalar ty) k := by
      cases α with
      | array e k => cases e with
        | scalar ty => exact ⟨ty, k, rfl⟩
        | _ => simp [scalarArray] at hsa
      | _ => simp [scalarArray] at hsa
    simp only [bindPat, Pure.pure, Except.pure, Except.ok.injEq] at hvs
    subst hvs
    have hlα' := hlα
    rw [layout_eq R C st hres] at hlα'
    obtain ⟨n, hn, le, -, hle, -, rfl⟩ := layoutAt_array _ _ _ _ hlα'
    obtain ⟨l₀, rfl⟩ : ∃ l₀, stl = [l₀] := by
      match stl, hstl with
      | [l₀], _ => exact ⟨l₀, rfl⟩
    have hr := hx.1
    rw [Rep_block] at hr
    obtain ⟨off, hws, -, htop, -⟩ := hr
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hws
    have hoffl : off < 2 ^ 64 := by have := hm.ok.1; have := hm.ok.2; omega
    have hoffv : (s₂.loc l₀).toNat = off := by rw [hws]; exact UInt64.toNat_ofNat_of_lt' hoffl
    have hpl : (Ty.array (.scalar ty) k : Ty N).plain := rfl
    have hfresh : ∀ y, (s₂.loc l₀).toNat ≤ y → y < (s₂.loc l₀).toNat + n * le.size → top s₀.mem ≤ y := by
      intro y h1 h2
      refine Nat.le_of_not_lt fun hy => (hx.2 hpl).2 y hy ?_
      simp only [List.map_cons, List.map_nil]
      rw [fpW_block_one]
      exact Or.inl ⟨h1, h2⟩
    refine ⟨OwnInv.mono W₀ R C (OwnInv_fresh W₀ R C hown hm hloc rfl hlα l₀ x hfresh (by rw [hoffv]; exact htop))
      hlvk, fun y hy => ?_⟩
    rcases (OwnBlock_cons0 [l₀] _ y).mp hy with ⟨off', len', hb, h1, h2⟩ | hy
    · obtain ⟨rfl, rfl⟩ := BlockOf.unique hb ⟨le, n, l₀, hlα, rfl, rfl, rfl⟩
      exact Or.inr (hfresh y h1 h2)
    · exact Or.inl ((OwnBlock_ext hloc y).mp hy)
  rw [if_neg hf]
  by_cases hfl : α.flatB = true
  · -- a value without blocks: every owned block stays owned
    rw [if_pos hfl]
    refine ⟨OwnInv.mono W₀ R C (OwnInv_append W₀ R C vs ctx _ _ _ hvsl (OwnInv_ext W₀ R C hown hm hloc) ?_) hlvk,
      fun y hy => Or.inl ((OwnBlock_ext hloc y).mp ((OwnBlock_append vs ctx own hvsl y).mp hy))⟩
    intro τ' v' l' hl'
    obtain ⟨ls', hls', hrep⟩ := hcb.vars τ' v' l' trivial hl'
    have hfv := Var.flatB (Pat.flatB_bound p hfl) v'
    exact ⟨ls', hls', fun _ => False, Fp_flat hfv hrep _, fun _ h => h.elim, fun _ h => h.elim,
      fun _ => ⟨(FpW_flat hfv hrep).1, fun a ha _ => (FpW_flat hfv hrep).2 a ha⟩⟩
  · -- a value with blocks: the owned blocks of the variables it does not read stay owned
    rw [if_neg hfl]
    have hFe : bindFrame st.resolve ctx own p fresh fvs fr Γ s₀ =
        fun a => fr a ∨ OwnBlock st.resolve ctx (own.filter (!fvs.contains ·)) Γ s₀ a := by
      unfold bindFrame; rw [if_neg (by simpa using hf), if_neg hfl]
    have hsub : ∀ i ∈ own.filter (!fvs.contains ·), i ∈ own := fun i hi => (List.mem_filter.mp hi).1
    have hown_k := OwnInv.restrict W₀ R C hres hown hc hsub (hown.1.filter _)
    have hplΔ := Pat.plainB_bound p hpα
    refine ⟨OwnInv.mono W₀ R C (OwnInv_append W₀ R C vs ctx _ _ _ hvsl (OwnInv_ext W₀ R C hown_k hm hloc) ?_) hlvk,
      fun y hy => Or.inl (OwnBlock.sub hsub ((OwnBlock_ext hloc y).mp ((OwnBlock_append vs ctx _ hvsl y).mp hy)))⟩
    intro τ' v' l' hl'
    obtain ⟨ls', hls', -⟩ := hcb.vars τ' v' l' trivial hl'
    obtain ⟨hfpw, hav⟩ := hcb.fp τ' v' l' trivial hl' (Var.plainB hplΔ v') ls' hls'
    rw [hFe] at hav
    have havk : ∀ a, fpW s₂.mem l' (ls'.map s₂.loc) a →
        ¬ OwnBlock st.resolve ctx (own.filter (!fvs.contains ·)) Γ s₂ a :=
      fun a ha hob => hav a (Or.inr ((OwnBlock_ext hloc a).mp hob)) ha
    exact ⟨ls', hls', fpW s₂.mem l' (ls'.map s₂.loc), fun D m' hmD hD => (hfpw.2 D m' hmD hD).1, hfpw.1, havk,
      fun _ => ⟨hfpw, havk⟩⟩

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The variables read are of descriptors without blocks -/
theorem flatVars_mem {Γ : List (Ty N)} {fvs : List Nat} (h : flatVars Γ fvs = true) {τ : Ty N}
    (v : Var N Γ τ) (hv : v.toNat ∈ fvs) : τ.flatB = true := by
  have := List.all_eq_true.mp h _ hv
  rw [Var.getElem?_toNat] at this
  simpa using this

set_option maxHeartbeats 1000000 in
include hplat hW hal in
/-- `let p := e; k`: the owned blocks of `k` by `ownBind` -/
theorem letVal_case {n : Nat} (ihsO : StmtPO (F := F) (G := G) W₀ R C prog n) {st : St N}
    (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next)
    {own : Own} {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)} {τ α : Ty N} {Δ : List (Ty N)}
    (e : IExpr N F G (W₀.instW R C).env Γ α) (p : Pat N α Δ) (k : Stmt N F G (W₀.instW R C).env (Δ ++ Γ) τ)
    (hsz : sizeOf (Stmt.letVal e p k) ≤ n + 1)
    (hdp : ∀ ls, d = .locals ls → τ.value.plain) (hstd : (Stmt.letVal e p k).std)
    (hcal : (Stmt.letVal e p k).callees W₀ R C prog) (ss : List L.Stmt) (st' : St N)
    (h : stmt st ctx own d (.letVal e p k) = .ok (ss, st')) (hl : layout st.resolve τ.value = .ok l) :
    StmtResO W₀ R C prog st ctx own (· ∈ (Stmt.letVal e p k).fvs) d ss st' l (Stmt.letVal e p k).execU := by
  simp only [Stmt.std] at hstd
  simp only [Stmt.callees] at hcal
  simp only [stmt, Bind.bind, Except.bind] at h
  split at h
  · cases h
  rename_i hpα'
  have hpα : α.plain := by simpa using hpα'
  split at h
  · cases h
  rename_i nα hnα
  obtain ⟨lα, hlα, rfl⟩ := slots_ok st.resolve α nα hnα
  split at h
  · cases h
  rename_i v hv
  have hA := expr_correct W₀ R C prog hW hal hplat (lv := (· ∈ e.fvs)) st hres hresC ctx hctxb e
    (fun i hi => hi) hstd.1 hcal.1 v hv lα hlα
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
  rename_i vs hvs
  split at h
  · cases h
  rename_i r hk
  obtain ⟨sk, st₂⟩ := r
  simp only [Pure.pure, Except.pure] at h
  cases h
  have hvsl := (bindPat_length st₁.resolve).1 p stl vs hvs
  have hvs_below : ∀ ls' ∈ vs, ∀ x ∈ ls', st.next ≤ x ∧ x < st₁.next := fun ls' hls' x hx => by
    have hm := (bindPat_mem st₁.resolve).1 p stl vs hvs ls' hls' x hx
    exact ⟨Nat.le_trans hA.1.1 (hrange x hm).1, by rw [hn₁]; exact (hrange x hm).2⟩
  have hK := ihsO st₁ (hst₁'.res hres) (hst₁'.resC hresC) (vs ++ ctx)
    (CtxBelow.append (fun ls' hls' x hx => (hvs_below ls' hls' x hx).2) (hctxb.mono hst₁'.1))
    (ownBind own p (flatVars Γ e.fvs) e.fvs) d l
    ((hd.append (fun ls' hls' x hx => (hvs_below ls' hls' x hx).1)).mono hst₁'.1) k
    (by simp at hsz; omega) hdp hstd.2 hcal.2 sk st' hk (by rw [hst₁'.2.1]; exact hl)
  refine ⟨hst₁'.trans hK.1, fun env x hx => ?_⟩
  simp only [Stmt.execU] at hx
  obtain ⟨NK, hK'⟩ := hK.2 _ x hx
  obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
  obtain ⟨NA, hrunA⟩ := hrunA env
  refine ⟨NA + NK, fun fr s₀ hc hown hfree => ?_⟩
  -- the value of `e`, at the frame of the binding
  have hcF := bindFrame_ctx W₀ R C hres p (flatVars Γ e.fvs) e.fvs hc hown (lve := (· ∈ e.fvs))
    (fun i hi => by simp [Stmt.fvs, hi]) (fun i hi => hi)
    (fun hfl τ' v' hv' => flatVars_mem (by simp only [Bool.and_eq_true] at hfl; exact hfl.1.1) v' hv')
  obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA _ s₀ hcF (by omega)
  -- the materialisation
  obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog stl v.vals hlsl hnd hpA s₁
    (fun loc hloc e' he' => pval_frame ctx _ _ s₁.loc loc
      (fun ls' hls' x hx => hloc x (fun hxl => by
        have := hctxb ls' hls' x hx; have := (hrange x hxl).1; have := hsA.1; omega))
      (fun x _ hx2 => hloc x (fun hxl => by have := (hrange x hxl).1; omega)) e' (hrA e' he'))
  have hfr₂ : Frame st.next NA s₀ s₂ := ⟨hm₂ ▸ hfr₁.1, hm₂ ▸ hfr₁.2.1, fun x hx =>
    (hout₂ x (fun hxl => by have := (hrange x hxl).1; have := hsA.1; omega)).trans (hfr₁.2.2 x hx)⟩
  have hloc₂ : ∀ ls ∈ ctx, ∀ y ∈ ls, s₂.loc y = s₀.loc y := fun ls hls y hy => hfr₂.2.2 y (hctxb ls hls y hy)
  have hlvk : ∀ i, i ∈ k.fvs → liveExt Δ.length (· ∈ (Stmt.letVal e p k).fvs) i :=
    liveExt_of_down fun j hj => by simp [Stmt.fvs, hj]
  have hw₂ : RepF (W₀.instW R C) (bindFrame st.resolve ctx own p (flatVars Γ e.fvs) e.fvs fr Γ s₀) s₂.mem lα α
      (e.denote env) (stl.map s₂.loc) := by
    rw [hmap₂, hm₂]; exact hw₁
  have hstl : stl.length = lα.size := by
    rw [← List.length_map (f := s₂.loc)]; exact rep_len W₀ R C hres hpα hlα hw₂.1
  obtain ⟨hc₂, hown₂, hD⟩ := bind_cont W₀ R C hW hres p stl (by rw [← hst₁'.2.1]; exact hvs) hpα hlα hstl hlvk
    (flatVars Γ e.fvs) e.fvs (e.denote env) hc hown hfr₂.1 hloc₂ hw₂
  have hrunK := hK' fr s₂ (by rw [hst₁'.2.1]; exact hc₂) (by rw [hst₁'.2.1]; exact hown₂)
    (by have := hfr₂.free_le; omega)
  -- the writes: the owned blocks before, and the fresh blocks
  exact DestResW.dropAbove prog (DestResW.after prog (RunsTo.append hrun₁ hrun₂) (FrameW.mono_W hfr₂ fun _ h => h.elim)
    (DestResW.mono_W prog (fun y hy => hD y (by rw [hst₁'.2.1] at hy; exact hy)) (DestResW.mono prog hst₁'.1 hrunK)))

/-! ### The store in place -/

/-- An array whose elements resolve to a type without blocks: the representations of its
elements do not read the memory -/
theorem Fp_resolved_flat {α : Ty N} (hα : α.plain) (hf : (subst R C α).flatB = true) {m : L.Mem} {l : Layout}
    {x : α.denote (W₀.instW R C).env} {ws : List L.Word} (h : Rep (W₀.instW R C) m l α x ws) (S : Nat → Prop) :
    Fp (W₀.instW R C) m l α x ws S :=
  Fp_indep fun m' => (Rep_instW W₀ R C l α hα x m' ws).mpr
    ((flat_aux (sizeOf (subst R C α))).1 W₀ _ (Nat.le_refl _) hf l _ ws m m'
      ((Rep_instW W₀ R C l α hα x m ws).mp h))

/-- The same: its layout has no container -/
theorem noBlock_resolved_flat {α : Ty N} (hα : α.plain) (hf : (subst R C α).flatB = true) {m : L.Mem}
    {l : Layout} {x : α.denote (W₀.instW R C).env} {ws : List L.Word} (h : Rep (W₀.instW R C) m l α x ws) :
    noBlockL l = true :=
  (flat_noBlock (sizeOf (subst R C α))).1 W₀ _ (Nat.le_refl _) hf l _ ws m ((Rep_instW W₀ R C l α hα x m ws).mp h)

/-- The values of the arguments of a call, the first a variable: its locals first -/
theorem exprs_var_cons {st : St N} {ctx : Ctx} {Γ : List (Ty N)} {τa : Ty N} {tys : List (Ty N)}
    (a : Var N Γ τa) (rest : IExprs N F G (W₀.instW R C).env Γ tys) {as : Val N}
    (has : exprs st ctx (.cons (.var a) rest) = .ok as) {la : Nat} (hla : ctx[a.toNat]? = some [la]) :
    ∃ vs : Val N, exprs st ctx rest = .ok vs ∧ as = { stmts := vs.stmts, vals := .var la :: vs.vals, st := vs.st } := by
  simp only [exprs, expr, lookup, hla, Bind.bind, Except.bind, Pure.pure, Except.pure] at has
  split at has
  · cases has
  rename_i vs hvs
  cases has
  exact ⟨vs, hvs, by simp [vars]⟩

include hplat hW hal in
/-- The call statement storing in place: the arguments as for a primitive, and the store
compiled in place on them -/
theorem inplace_prelude {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C)
    {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {own : Own} {d : Dest} {Γ : List (Ty N)} {lv : Nat → Prop}
    (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N)) (τ : Ty N) (h₁ : _) (h₂ : _)
    (args : IExprs N F G (W₀.instW R C).env Γ inputs) (hlv : ∀ i ∈ args.fvs, lv i) (hstd : args.std)
    (hcal : args.callees W₀ R C prog) (hip : inPlaceArgs own (FunRef.prim (F := F) .arrayUpdate) τ args = true) (ss : List L.Stmt) (st' : St N)
    (h : stmt st ctx own d (.call (.prim .arrayUpdate) targs cargs inputs τ h₁ h₂ args) = .ok (ss, st')) :
    ∃ (as v : Val N) (ls₀ : List Layout)
      (xs' : Env N (W₀.instW R C).env Γ →
        Env N (W₀.instW R C).env (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim .arrayUpdate)).inputs)),
      ss = v.stmts ++ yield d v.vals ∧ st' = v.st ∧ exprs st ctx args = .ok as ∧
      primInPlace as targs cargs = .ok v ∧ Tys.plainB targs = true ∧ τ.plain ∧
      subst R C (.result τ) = subst R C (subst targs cargs (FunRef.sig (N := N) (F := F) (.prim .arrayUpdate)).output) ∧
      layoutsAt (layoutF (maxDepth - 1))
        (substs R C (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim .arrayUpdate)).inputs)) = .ok ls₀ ∧
      ExprRes W₀ R C prog st ctx lv as (RelEnv W₀ R C ls₀ _ xs') ∧
      ∀ env, ∃ ys : HList (Tys.denote (Ty.argEnv (W₀.instW R C).env targs cargs)
          (FunRef.sig (N := N) (F := F) (.prim .arrayUpdate)).inputs),
        HEq ys (xs' env).toHList ∧
        HEq (callImplR (.prim .arrayUpdate) targs cargs inputs τ h₁ h₂ (args.denote env))
          (Fn.apply (FunRef.impl (N := N) (F := F) (.prim .arrayUpdate) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys) := by
  simp only [stmt, hip, ↓reduceIte, Bind.bind, Except.bind] at h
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
  obtain ⟨xs', hpt, hpo, hout, hls₀', hA, hmodel⟩ :=
    prim_args W₀ R C prog hW hal hplat hres hresC hctxb .arrayUpdate targs cargs inputs τ h₁ h₂ args hlv hstd hcal hsig
      hls₀ has
  exact ⟨as, v, ls₀, xs', rfl, rfl, has, hv, hpt, hpo, hout, hls₀', hA, hmodel⟩

set_option maxHeartbeats 4000000 in
include hplat hW hal in
/-- The store in place: from a state whose variable `a` holds the offset of its block, the
statements of the call run to a state where the block represents the updated array, the
memory changed at the stored element only; the value is the offset -/
theorem inplace_run {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C)
    {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {Γ : List (Ty N)} {τa : Ty N} {tys : List (Ty N)} {lv : Nat → Prop}
    (targs : List (Ty N)) (cargs : List CArg) (τ : Ty N) (h₁ : _) (h₂ : _)
    (a : Var N Γ τa) (rest : IExprs N F G (W₀.instW R C).env Γ tys) (hsca : scalarArray τ = true)
    {as v : Val N} {ls₀ : List Layout}
    {xs' : Env N (W₀.instW R C).env Γ →
      Env N (W₀.instW R C).env (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim .arrayUpdate)).inputs)}
    (has : exprs st ctx (.cons (.var a) rest) = .ok as) (hv : primInPlace as targs cargs = .ok v)
    (hpt : Tys.plainB targs = true) (hpτ : τ.plain)
    (hout : subst R C (.result τ) = subst R C (subst targs cargs (FunRef.sig (N := N) (F := F) (.prim .arrayUpdate)).output))
    (hls₀ : layoutsAt (layoutF (maxDepth - 1))
      (substs R C (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim .arrayUpdate)).inputs)) = .ok ls₀)
    (hA : ExprRes W₀ R C prog st ctx lv as (RelEnv W₀ R C ls₀ _ xs'))
    (hmodel : ∀ env, ∃ ys : HList (Tys.denote (Ty.argEnv (W₀.instW R C).env targs cargs)
          (FunRef.sig (N := N) (F := F) (.prim .arrayUpdate)).inputs),
        HEq ys (xs' env).toHList ∧
        HEq (callImplR (.prim .arrayUpdate) targs cargs (τa :: tys) τ h₁ h₂ ((IExprs.cons (.var a) rest).denote env))
          (Fn.apply (FunRef.impl (N := N) (F := F) (.prim .arrayUpdate) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys))
    {l : Layout} (hl : layout st.resolve τ = .ok l) {la : Nat} (hla : ctx[a.toNat]? = some [la]) :
    ∀ (env : Env N (W₀.instW R C).env Γ) (y : τ.denote (W₀.instW R C).env),
      (Stmt.call (.prim .arrayUpdate) targs cargs (τa :: tys) τ h₁ h₂ (.cons (.var a) rest)).execU env = some y →
      ∃ Nb, ∀ (fr : Nat → Prop) (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ → Nb ≤ free s₀.mem →
      ∃ (s₁ : L.St) (le : Layout) (n : Nat), l = .block le n ∧
        RunsTo prog v.stmts s₀ .normal s₁ ∧
        FrameW (blockAt (s₀.loc la).toNat (n * le.size)) st.next Nb s₀ s₁ ∧
        v.vals.map (pval s₁.loc) = [s₀.loc la] ∧ RepF (W₀.instW R C) fr s₁.mem l τ y [s₀.loc la] := by
  obtain ⟨vs, hvs, rfl⟩ := exprs_var_cons W₀ R C a rest has hla
  simp only [primInPlace, Bind.bind, Except.bind] at hv
  split at hv
  · cases hv
  rename_i kn hkn
  obtain ⟨kk, nn⟩ := kn
  obtain ⟨⟨le₀, hle₀, rfl⟩, hn', hK'⟩ := primArgs_ok vs.st R C (hA.1.res hres) (hA.1.resC hresC) targs cargs kk nn hkn
  split at hv
  all_goals first | (cases hv; done) | skip
  rename_i a' i' xv hvals
  simp only [Pure.pure, Except.pure] at hv
  cases hv
  simp only [List.cons.injEq] at hvals
  obtain ⟨rfl, hvs'⟩ := hvals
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
  -- the elements resolve to a scalar: their representations do not read the memory
  have hflat : (subst R C (targs.getD 0 .unit)).flatB = true := by
    cases τ with
    | array e k =>
      cases e with
      | scalar ty =>
        simp only [subst, Ty.array.injEq] at hout
        rw [← hout.1]; rfl
      | _ => simp [scalarArray] at hsca
    | _ => simp [scalarArray] at hsca
  have hA0 := hA
  obtain ⟨hsA, hpA, hrA, -⟩ := hA0
  simp only at hpA hrA
  rw [hvs'] at hpA hrA
  have hpa : pureE (.var la) = true ∧ pureE i' = true ∧ xv.all pureE = true := by simpa using hpA
  intro env r hr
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
  have hm : HEq (callImplR (.prim .arrayUpdate) targs cargs (τa :: tys) τ h₁ h₂ ((IExprs.cons (.var a) rest).denote env))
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
  obtain ⟨NA, hrunA⟩ := hA.2.2.2 env
  refine ⟨NA, fun fr s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc hfree
  have hok₁ := hfr₁.1.ok
  -- the arguments at `s₁`: the array (its block), the index, the element
  simp only [RelEnv] at hw₁
  rw [hxe] at hw₁
  obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, ⟨w₅, w₆, hr₅, hr₆, rfl⟩, rfl⟩, hws⟩ : ∃ w₁ w₂,
      RepF (W₀.instW R C) fr s₁.mem (.block l₃ nn)
        (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))) x₁ w₁ ∧
      (∃ w₃ w₄, RepF (W₀.instW R C) fr s₁.mem l₂ (Ty.scalar (.u .Usize)) x₂ w₃ ∧
        (∃ w₅ w₆, RepF (W₀.instW R C) fr s₁.mem l₃ (targs.getD 0 .unit) x₃ w₅ ∧ w₆ = [] ∧ w₄ = w₅ ++ w₆) ∧
        w₂ = w₃ ++ w₄) ∧
      (L.Expr.var la :: vs.vals).map (pval s₁.loc) = w₁ ++ w₂ := hw₁
  subst hr₆
  have hr₁c := hr₁
  obtain ⟨off, rfl, hlenx, htop, hel⟩ := Eq.mp (Rep_block (W₀.instW R C) s₁.mem w₁ l₃ nn (targs.getD 0 .unit)
    (cargs.getD 0 (.lit 0 (Nat.zero_le _))) x₁) hr₁.1
  obtain ⟨rfl, -⟩ := layoutAt_scalar _ _ _ hl₂ (by decide)
  have hr₃' := Eq.mp (Rep_scalar (W₀.instW R C) s₁.mem w₃ (.u .Usize) x₂) hr₃.1
  rw [scalarWord_usize hplat x₂] at hr₃'
  subst hr₃'
  have hlen₅ := rep_len W₀ R C hres hpT hlT hr₅.1
  rw [hvs'] at hws
  simp only [List.map_cons, List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at hws
  obtain ⟨hwa, hwi, hxv⟩ := hws
  -- the local of `a` holds the offset of the block, as in `s₀`
  have hla₀ : s₁.loc la = s₀.loc la := hfr₁.2.2 la (hctxb _ (List.mem_of_getElem? hla) la (by simp))
  have hoff₀ : s₀.loc la = UInt64.ofNat off := by rw [← hla₀]; exact hwa
  have hoffl : off < 2 ^ 64 := by
    have h1 := hok₁.1; have h2 := hok₁.2; omega
  have hoffv : (s₀.loc la).toNat = off := by
    rw [hoff₀]; exact UInt64.toNat_ofNat_of_lt' hoffl
  -- the store
  have hk64 : l₃.size < 2 ^ 64 := by
    have : (x₂.val + 1) * l₃.size ≤ nn * l₃.size := Nat.mul_le_mul_right _ hi'
    rw [Nat.succ_mul] at this
    have := hok₁.1; have := hok₁.2; omega
  have hbound : off + x₂.val * l₃.size + l₃.size ≤ top s₁.mem := by
    have : (x₂.val + 1) * l₃.size ≤ nn * l₃.size := Nat.mul_le_mul_right _ hi'
    rw [Nat.succ_mul] at this; omega
  obtain ⟨m₂, hrun₂, hm₂, hwords₂, htop₂⟩ := exec_storeIn prog (.var la) i' rfl hpa.2.1 l₃.size hk64 xv hpa.2.2
    (by rw [← List.length_map (f := pval s₁.loc), hxv]; exact hlen₅) s₁ off x₂.val hwa hwi hx₂ hbound hok₁
  -- the frame: the block of `a` only, below the old top
  have hm₂' : MemExtW (blockAt (s₀.loc la).toNat (nn * l₃.size)) s₁.mem m₂ := hm₂.mono fun x ⟨h1, h2⟩ => by
    rw [hoffv]
    have : (x₂.val + 1) * l₃.size ≤ nn * l₃.size := Nat.mul_le_mul_right _ hi'
    rw [Nat.succ_mul] at this
    exact ⟨by omega, by omega⟩
  refine ⟨{ mem := m₂, loc := s₁.loc }, l₃, nn, rfl, ?_, ?_, ?_, ?_⟩
  · exact RunsTo.append hrun₁ hrun₂
  · refine ⟨(MemExtW.mono hfr₁.1 fun _ h => h.elim).trans hm₂', ?_, hfr₁.2.2⟩
    show top m₂ ≤ _
    rw [htop₂]; exact hfr₁.2.1
  · show [s₁.loc la] = [s₀.loc la]; rw [hla₀]
  · rw [hoff₀]
    -- the block of the array, whose elements read nothing
    have hpA : (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))).plain := by
      simpa [Ty.plain, Ty.plainB] using hpT
    refine RepF.of_rep W₀ R C hres hl hm₂.ok ?_ fun _ a ha hf => ?_
    swap
    · rw [fpW_block_ofNat _ _ _ _ hoffl] at hf
      rcases hf with hb | ⟨i, hi, hfi⟩
      · exact (hr₁c.2 hpA).2 a ha ((fpW_block_ofNat _ _ _ _ hoffl a).mpr (Or.inl hb))
      · exact fpW_noBlock _ _ (noBlock_resolved_flat W₀ R C hpT hflat (hel i (by rw [hlenx]; exact hi))) _ _ hfi
    refine (Rep_transport W₀ R C (α' := Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _))))
      hpτ (by simpa [Ty.plain, Ty.plainB] using hpT) hout r _ ((cast_heq _ r).symm.trans (heq_of_eq hrv)) m₂ _ _).mpr ?_
    exact Rep_set_array_in (W₀.instW R C) s₁.mem m₂ l₃ nn (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))
      x₁ x₂ off hlenx htop (S := fun _ => False) (fun j hj _ => Fp_resolved_flat W₀ R C hpT hflat (hel j hj) _)
      x₃ (xv.map (pval s₁.loc)) (Fp_resolved_flat W₀ R C hpT hflat (by rw [← hxv] at hr₅; exact hr₅.1) _)
      (fun _ h => h.elim) hm₂ hwords₂

set_option maxHeartbeats 2000000 in
include hplat hW hal in
/-- The call storing in place into the owned block -/
theorem inplace_case {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C)
    {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {own : Own} {d : Dest} {l : Layout} (hd : DestOK ctx st l d)
    {Γ : List (Ty N)} {τ : Ty N} (f : FunRef F) (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N))
    (h₁ : _) (h₂ : _) (args : IExprs N F G (W₀.instW R C).env Γ inputs)
    (hip : inPlaceS own (Stmt.call f targs cargs inputs τ h₁ h₂ args) = true)
    (hstd : (Stmt.call f targs cargs inputs τ h₁ h₂ args).std)
    (hcal : (Stmt.call f targs cargs inputs τ h₁ h₂ args).callees W₀ R C prog) (ss : List L.Stmt) (st' : St N)
    (h : stmt st ctx own d (Stmt.call f targs cargs inputs τ h₁ h₂ args) = .ok (ss, st'))
    (hl : layout st.resolve (Ty.result τ).value = .ok l) :
    StmtResO W₀ R C prog st ctx own (· ∈ (Stmt.call f targs cargs inputs τ h₁ h₂ args).fvs) d ss st' l
      (Stmt.call f targs cargs inputs τ h₁ h₂ args).execU := by
  simp only [inPlaceS] at hip
  have hip' := hip
  cases f with
  | crate _ => simp [inPlaceArgs] at hip
  | prim p =>
  cases p <;> (try (simp [inPlaceArgs] at hip; done))
  cases args with
  | nil => simp [inPlaceArgs] at hip
  | cons e rest =>
  cases e <;> (try (simp [inPlaceArgs] at hip; done))
  rename_i τa tys a
  simp only [inPlaceArgs, Bool.and_eq_true, beq_iff_eq] at hip
  obtain ⟨⟨⟨ha, -⟩, hbeq⟩, hsca⟩ := hip
  have ha' : a.toNat ∈ own := by simpa using ha
  obtain rfl : τa = τ := Ty.eq_of_beq hbeq
  simp only [Stmt.std] at hstd
  simp only [Stmt.callees] at hcal
  simp only [Ty.value] at hl
  obtain ⟨as, v, ls₀, xs', rfl, rfl, has, hv, hpt, hpτ, hout, hls₀, hA, hmodel⟩ :=
    inplace_prelude W₀ R C prog hW hal hplat hres hresC hctxb (lv := (· ∈ (Stmt.call (.prim .arrayUpdate) targs cargs
      (τa :: tys) τa h₁ h₂ (.cons (.var a) rest)).fvs)) targs cargs _ τa h₁ h₂ _ (fun i hi => by simpa [Stmt.fvs] using hi)
      hstd hcal hip' ss st' h
  -- the value and the state of the store
  have hv' := hv
  simp only [primInPlace, Bind.bind, Except.bind] at hv'
  split at hv'
  · cases hv'
  split at hv'
  all_goals first | (cases hv'; done) | skip
  rename_i a' i' xv hvals
  simp only [Pure.pure, Except.pure] at hv'
  cases hv'
  refine ⟨hA.1, fun env y hy => ?_⟩
  -- the local of the owned variable: one word (else no state relates to the owned block)
  cases hla : ctx[a.toNat]? with
  | none =>
    refine ⟨0, fun _ s₀ _ hown _ => ?_⟩
    obtain ⟨_, v', _, _, _, _, hv', -, hblk, -⟩ := hown.2.1 _ ha'
    simp only [BlockOf] at hblk
    obtain ⟨_, _, _, -, hla', -⟩ := hblk
    rw [hv', hla] at hla'; cases hla'
  | some ls =>
  cases ls with
  | nil =>
    refine ⟨0, fun _ s₀ _ hown _ => ?_⟩
    obtain ⟨_, v', _, _, _, _, hv', -, hblk, -⟩ := hown.2.1 _ ha'
    simp only [BlockOf] at hblk
    obtain ⟨_, _, _, -, hla', -⟩ := hblk
    rw [hv', hla] at hla'; cases hla'
  | cons la ls =>
  cases ls with
  | cons _ _ =>
    refine ⟨0, fun _ s₀ _ hown _ => ?_⟩
    obtain ⟨_, v', _, _, _, _, hv', -, hblk, -⟩ := hown.2.1 _ ha'
    simp only [BlockOf] at hblk
    obtain ⟨_, _, _, -, hla', -⟩ := hblk
    rw [hv', hla] at hla'; cases hla'
  | nil =>
  obtain ⟨vs, -, has'⟩ := exprs_var_cons W₀ R C a rest has hla
  have ha' : a' = .var la := by rw [has'] at hvals; simp only [List.cons.injEq] at hvals; exact hvals.1.symm
  subst ha'
  obtain ⟨Nb, hrun⟩ := inplace_run W₀ R C prog hW hal hplat hres hresC hctxb targs cargs τa h₁ h₂ a rest hsca has hv
    hpt hpτ hout hls₀ hA hmodel hl hla env y hy
  refine ⟨Nb, fun fr s₀ hc hown hfree => ?_⟩
  obtain ⟨s₁, le, n, rfl, hrun₁, hfr₁, hvals₁, hrep⟩ := hrun fr s₀ hc hfree
  -- the block written is the owned block
  have hD : ∀ x, blockAt (s₀.loc la).toNat (n * le.size) x → OwnBlock st.resolve ctx own Γ s₀ x :=
    fun x hx => ⟨τa, a, (s₀.loc la).toNat, n * le.size, ha', ⟨le, n, la, hl, hla, rfl, rfl⟩, hx⟩
  have hdone := DestResW.after prog hrun₁ (FrameW.mono_W hfr₁ hD)
    (yield_ok prog hd [.var la] as.st.next (by simp [pureE]) (fun e he => by
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inl ⟨[la], List.mem_of_getElem? hla, by simp⟩)
      (fun _ _ => rfl) s₁ hfr₁.1.ok
      (fun m ws => RepF (W₀.instW R C) fr m (.block le n) τa y ws) (by rw [hvals₁]; exact hrep))
  rw [Nat.add_zero] at hdone
  exact hdone

theorem inPlaceS_nonRes {Γ : List (Ty N)} {α : Ty N} (hα : α.isResult = false) (own : Own)
    (s : Stmt N F G (W₀.instW R C).env Γ α) : inPlaceS own s = false := by
  cases s <;> first | rfl | simp [Ty.isResult] at hα

theorem storeS_nonRes {Γ : List (Ty N)} {α : Ty N} (hα : α.isResult = false)
    (s : Stmt N F G (W₀.instW R C).env Γ α) : storeS s = false := by
  cases s <;> first | rfl | simp [Ty.isResult] at hα

theorem storeVar_nonRes {Γ : List (Ty N)} {α : Ty N} (hα : α.isResult = false)
    (s : Stmt N F G (W₀.instW R C).env Γ α) : storeVar s = none := by
  cases s <;> first | rfl | simp [Ty.isResult] at hα

theorem ownBound_nonRes {Γ : List (Ty N)} {α α' τ : Ty N} {Δ : List (Ty N)} (hα : α.isResult = false) (own : Own)
    (s : Stmt N F G (W₀.instW R C).env Γ α) (p : Pat N α' Δ) (k : Stmt N F G (W₀.instW R C).env (Δ ++ Γ) τ) :
    ownBound own s p k = [] := by
  simp [ownBound, storeVar_nonRes W₀ R C hα s]

theorem ownCont_nonRes {Γ : List (Ty N)} {α α' τ : Ty N} {Δ : List (Ty N)} (hα : α.isResult = false) (own : Own)
    (s : Stmt N F G (W₀.instW R C).env Γ α) (p : Pat N α' Δ) (k : Stmt N F G (W₀.instW R C).env (Δ ++ Γ) τ) :
    ownCont own s p k = ownBind own p (flatVars Γ s.fvs) s.fvs := by
  simp [ownCont, ownBound_nonRes W₀ R C hα own s p k, storeS_nonRes W₀ R C hα s]

omit [Repr N] [Repr F] [Repr G] in
/-- The decision of the compiler at `let p ← s; k`: in place into the block of `a`, or not -/
theorem ownBound_cases {Γ : List (Ty N)} {α α' τ : Ty N} {Δ : List (Ty N)} (own : Own)
    (s : Stmt N F G (W₀.instW R C).env Γ α) (p : Pat N α' Δ) (k : Stmt N F G (W₀.instW R C).env (Δ ++ Γ) τ) :
    ownBound own s p k = [] ∨ ∃ a, ownBound own s p k = [a] ∧ storeVar s = some a ∧ inPlaceS own s = true ∧
      p.isVar = true ∧ a ∉ down Δ.length k.fvs := by
  unfold ownBound
  split
  · rename_i a hsv
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      refine Or.inr ⟨a, rfl, hsv, hc.1.1, hc.1.2, fun hm => ?_⟩
      have := hc.2
      simp [hm] at this
    · exact Or.inl rfl
  · exact Or.inl rfl

set_option maxHeartbeats 1000000 in
include hplat hW hal in
/-- `let p := s; k` (a statement computing a value which is not a result): the owned blocks
of `k` by `ownBind` -/
theorem letStmt_case {n : Nat} (ihsO : StmtPO (F := F) (G := G) W₀ R C prog n) {st : St N}
    (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next)
    {own : Own} {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)} {τ α : Ty N} {Δ : List (Ty N)}
    {hα : α.isResult = false} (s : Stmt N F G (W₀.instW R C).env Γ α) (p : Pat N α Δ)
    (k : Stmt N F G (W₀.instW R C).env (Δ ++ Γ) τ)
    (hsz : sizeOf (Stmt.letStmt (hα := hα) s p k) ≤ n + 1)
    (hdp : ∀ ls, d = .locals ls → τ.value.plain) (hstd : (Stmt.letStmt (hα := hα) s p k).std)
    (hcal : (Stmt.letStmt (hα := hα) s p k).callees W₀ R C prog) (ss : List L.Stmt) (st' : St N)
    (h : stmt st ctx own d (Stmt.letStmt (hα := hα) s p k) = .ok (ss, st')) (hl : layout st.resolve τ.value = .ok l) :
    StmtResO W₀ R C prog st ctx own (· ∈ (Stmt.letStmt (hα := hα) s p k).fvs) d ss st' l
      (Stmt.letStmt (hα := hα) s p k).execU := by
  simp only [Stmt.std] at hstd
  simp only [Stmt.callees] at hcal
  simp only [stmt, Bind.bind, Except.bind] at h
  rw [ownBound_nonRes W₀ R C hα own s p k, ownCont_nonRes W₀ R C hα own s p k] at h
  split at h
  · cases h
  rename_i hpα'
  have hpα : α.plain := by simpa using hpα'
  split at h
  · cases h
  rename_i nα hnα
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
  rename_i r hs
  obtain ⟨ss₁, st₂⟩ := r
  have hdls : DestOK ctx st₁ lα (.locals ls) := ⟨hnd, hlsl, fun x hx =>
    ⟨by have := (hrange x hx).2; omega, fun ls' hls' hxl => by
      have := hctxb ls' hls' x hxl; have := (hrange x hx).1; omega⟩⟩
  have hS := ihsO st₁ (hst₁.res hres) (hst₁.resC hresC) ctx (hctxb.mono hst₁.1) [] (.locals ls) lα hdls s
    (by simp at hsz; omega) (fun _ _ => by rw [Ty.value_of_not_result hα]; exact hpα)
    hstd.1 hcal.1 ss₁ st₂ hs (by rw [hst₁.2.1, Ty.value_of_not_result hα]; exact hlα)
  split at h
  · cases h
  rename_i vs hvs
  split at h
  · cases h
  rename_i r hk
  obtain ⟨sk, st₃⟩ := r
  simp only [Pure.pure, Except.pure] at h
  cases h
  have hst₂ := hst₁.trans hS.1
  have hvsl := (bindPat_length st₂.resolve).1 p ls vs hvs
  have hvs_below : ∀ ls' ∈ vs, ∀ x ∈ ls', st.next ≤ x ∧ x < st₁.next := fun ls' hls' x hx => by
    have hm := (bindPat_mem st₂.resolve).1 p ls vs hvs ls' hls' x hx
    exact ⟨(hrange x hm).1, by rw [hn₁]; exact (hrange x hm).2⟩
  have hK := ihsO st₂ (hst₂.res hres) (hst₂.resC hresC) (vs ++ ctx)
    (CtxBelow.append (fun ls' hls' x hx => by have := (hvs_below ls' hls' x hx).2; have := hS.1.1; omega)
      (hctxb.mono hst₂.1))
    _ d l ((hd.append (fun ls' hls' x hx => (hvs_below ls' hls' x hx).1)).mono hst₂.1) k
    (by simp at hsz; omega) hdp hstd.2 hcal.2 sk st' hk (by rw [hst₂.2.1]; exact hl)
  refine ⟨hst₂.trans hK.1, fun env v hv => ?_⟩
  simp only [Stmt.execU] at hv
  obtain ⟨x, hx, hkx⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨NS, hS'⟩ := hS.2 env x hx
  obtain ⟨NK, hK'⟩ := hK.2 _ v hkx
  have hlvk : ∀ i, i ∈ k.fvs → liveExt Δ.length (· ∈ (Stmt.letStmt (hα := hα) s p k).fvs) i :=
    liveExt_of_down fun j hj => by simp [Stmt.fvs, hj]
  refine ⟨NS + NK, fun fr s₀ hc hown hfree => ?_⟩
  -- the value of `s`, at the frame of the binding
  have hcF := bindFrame_ctx W₀ R C hres p (flatVars Γ s.fvs) s.fvs hc hown (lve := (· ∈ s.fvs))
    (fun i hi => by simp [Stmt.fvs, hi]) (fun i hi => hi)
    (fun hfl τ' v' hv' => flatVars_mem (by simp only [Bool.and_eq_true] at hfl; exact hfl.1.1) v' hv')
  have hcF' : CtxRel (W₀.instW R C) st₁.resolve ctx (· ∈ s.fvs)
      (bindFrame st.resolve ctx own p (flatVars Γ s.fvs) s.fvs fr Γ s₀) env s₀ := by
    rw [hst₁.2.1]; exact hcF
  obtain ⟨s₁, hrun₁, hm₁, ht₁, hout₁, hmap₁⟩ := hS' _ s₀ hcF' (OwnInv_nil W₀ R C hW hcF') (by omega)
  have hm₁' : MemExt s₀.mem s₁.mem := hm₁.mono fun x hx => OwnBlock_nil _ _ _ _ x hx
  have hfr₁ : Frame st.next NS s₀ s₁ := ⟨hm₁', ht₁, fun y hy => hout₁ y (by omega)
    (fun hyl => by have := (hrange y hyl).1; omega)⟩
  have hloc₁ : ∀ ls ∈ ctx, ∀ y ∈ ls, s₁.loc y = s₀.loc y := fun ls hls y hy => hfr₁.2.2 y (hctxb ls hls y hy)
  obtain ⟨hc₂, hown₂, hD⟩ := bind_cont W₀ R C hW hres p ls (by rw [← hst₂.2.1]; exact hvs) hpα hlα hlsl hlvk
    (flatVars Γ s.fvs) s.fvs (Ty.ofValue hα x) hc hown hm₁' hloc₁ ((RepF_ofValue _ _ _ _ hα x _).mpr hmap₁)
  have hrunK := hK' fr s₁ (by rw [hst₂.2.1]; exact hc₂) (by rw [hst₂.2.1]; exact hown₂)
    (by have := hfr₁.free_le; omega)
  exact DestResW.dropAbove prog (DestResW.after prog hrun₁ (FrameW.mono_W hfr₁ fun _ h => h.elim)
    (DestResW.mono_W prog (fun y hy => hD y (by rw [hst₂.2.1] at hy; exact hy)) (DestResW.mono prog hst₂.1 hrunK)))

set_option maxHeartbeats 4000000 in
include hplat hW hal in
/-- The store of `Array.update` by copy: the statements of the call run to a state where the
value is the offset of a fresh block (above the top of the arena before) representing the
updated array -/
theorem copy_run {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx}
    (hctxb : CtxBelow ctx st.next) {d : Dest} {Γ : List (Ty N)} {lv : Nat → Prop}
    (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N)) (τ : Ty N) (h₁ : _) (h₂ : _)
    (args : IExprs N F G (W₀.instW R C).env Γ inputs) (hlv : ∀ i ∈ args.fvs, lv i) (hstd : args.std)
    (hcal : args.callees W₀ R C prog)
    (ss : List L.Stmt) (st' : St N)
    (h : stmt st ctx [] d (.call (.prim .arrayUpdate) targs cargs inputs τ h₁ h₂ args) = .ok (ss, st'))
    {l : Layout} (hl : layout st.resolve τ = .ok l) :
    ∃ v : Val N, ss = v.stmts ++ yield d v.vals ∧ st' = v.st ∧ StOK st v.st ∧ v.vals.all pureE = true ∧
      (∀ e ∈ v.vals, readsIn ctx st.next v.st.next e) ∧ v.vals.length = 1 ∧
      ∀ (env : Env N (W₀.instW R C).env Γ) (r : τ.denote (W₀.instW R C).env),
        (Stmt.call (.prim .arrayUpdate) targs cargs inputs τ h₁ h₂ args).execU env = some r →
        ∃ Nb, ∀ (fr : Nat → Prop) (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ → Nb ≤ free s₀.mem →
        ∃ (s₁ : L.St) (le : Layout) (n off : Nat), l = .block le n ∧ RunsTo prog v.stmts s₀ .normal s₁ ∧
          Frame st.next Nb s₀ s₁ ∧ v.vals.map (pval s₁.loc) = [UInt64.ofNat off] ∧ top s₀.mem ≤ off ∧
          off + n * le.size ≤ top s₁.mem ∧ RepF (W₀.instW R C) fr s₁.mem l τ r [UInt64.ofNat off] := by
  obtain ⟨as, v, ls₀, xs', rfl, rfl, hv, hpt, hpτ, hout, hls₀, hA, hmodel⟩ :=
    prim_prelude W₀ R C prog hW hal hplat hres hresC hctxb .arrayUpdate (by simp) targs cargs inputs τ h₁ h₂ args
      hlv hstd hcal ss st' h
  simp only [CompileL.prim, Bind.bind, Except.bind] at hv
  split at hv
  · cases hv
  rename_i kn hkn
  obtain ⟨kk, nn⟩ := kn
  obtain ⟨⟨le₀, hle₀, rfl⟩, hn', hK'⟩ := primArgs_ok as.st R C (hA.1.res hres) (hA.1.resC hresC) targs cargs kk nn hkn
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
  refine ⟨_, rfl, rfl, hsA.trans ⟨by dsimp only; omega, hr₃, hrC₃⟩, rfl, fun e he => ?_, rfl, fun env r hr => ?_⟩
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
  obtain ⟨s₁, hrun₁, hfr₁, off, offv, wx, we, hws, hfresh, hoff, ⟨rfl, hlenx, htopv, hel, hrx⟩, hidxw, hothers⟩ :=
    hrun' fr s₀ hc hfree
  refine ⟨s₁, l₃, nn, off, rfl, hrun₁, hfr₁, by simpa using hws, hfresh, hoff, ?_⟩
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

/-! ### After the store in place -/

set_option maxHeartbeats 1000000 in
/-- After a store in place into the block of the owned variable `a`: the result, bound to a
new variable, owns the block; `a` is not live (`lv'`); the other live variables keep their
representations, which do not read the block, and the other owned variables their blocks -/
theorem inplace_post {resolve : Ty N → Ty N} (hres : resolve = subst R C) {ctx : Ctx} {Γ : List (Ty N)}
    {own : Own} {a : Nat} (ha : a ∈ own) {lv lv' : Nat → Prop} (hlv' : ∀ i, lv' (i + 1) → lv i ∧ i ≠ a)
    {env : Env N (W₀.instW R C).env Γ} {s₀ s₂ : L.St} {α : Ty N} {ty : ScalarTy} {kc : CArg}
    (hα : α = .array (.scalar ty) kc) (hhd : Γ[a]? = some α)
    (hc : CtxRel (W₀.instW R C) resolve ctx lv fr env s₀) (hown : OwnInv W₀ R C resolve ctx own lv env s₀)
    {la : Nat} (hla : ctx[a]? = some [la]) {le : Layout} {n : Nat} (hlα : layout resolve α = .ok (.block le n))
    (hm : MemExtW (blockAt (s₀.loc la).toNat (n * le.size)) s₀.mem s₂.mem)
    (hloc : ∀ ls ∈ ctx, ∀ y ∈ ls, s₂.loc y = s₀.loc y) {l₀ : Nat} (hl₀ : s₂.loc l₀ = s₀.loc la)
    (y : α.denote (W₀.instW R C).env) (hy : RepF (W₀.instW R C) fr s₂.mem (.block le n) α y [s₀.loc la]) :
    CtxRel (W₀.instW R C) resolve ([l₀] :: ctx) lv' fr (y ::ₑ env) s₂ ∧
    OwnInv W₀ R C resolve ([l₀] :: ctx) (0 :: Own.shift (own.erase a) 1) lv' (y ::ₑ env) s₂ ∧
    ∀ x, OwnBlock resolve ([l₀] :: ctx) (0 :: Own.shift (own.erase a) 1) (α :: Γ) s₂ x →
      OwnBlock resolve ctx own Γ s₀ x := by
  have hold := fun {τ' : Ty N} (v : Var N Γ τ') (off len : Nat) (hv : v.toNat ∈ own)
    (hb : BlockOf resolve ctx s₀ v off len) => OwnInv.block_top W₀ R C hown v hv hb
  obtain ⟨hnd, hownb, hdis, hsafe⟩ := hown
  -- the owned block of `a`, as a variable
  obtain ⟨τa, va, -, -, offa, lena, hva, -, hba, -⟩ := hownb a ha
  have hτa : τa = α := by have := Var.getElem?_toNat va; rw [hva, hhd] at this; exact (Option.some.inj this).symm
  subst τa
  have hbA : BlockOf resolve ctx s₀ va (s₀.loc la).toNat (n * le.size) :=
    ⟨le, n, la, hlα, by rw [hva]; exact hla, rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := BlockOf.unique hba hbA
  have hblk : ∀ x, blockAt (s₀.loc la).toNat (n * le.size) x → OwnBlock resolve ctx own Γ s₀ x :=
    fun x hx => ⟨_, va, _, _, by rw [hva]; exact ha, hbA, hx.1, hx.2⟩
  -- a live variable other than `a`: its computed footprint avoids the block
  have havA : ∀ (τ' : Ty N) (v : Var N Γ τ') (l' : Layout), lv v.toNat → v.toNat ≠ a →
      layout resolve τ' = .ok l' → τ'.plain → ∀ ls, ctx[v.toNat]? = some ls →
      ∀ x, blockAt (s₀.loc la).toNat (n * le.size) x → ¬ fpW s₀.mem l' (ls.map s₀.loc) x := by
    intro τ' v l' hv hne hl' hpl ls hls x hx hf
    by_cases hmem : v.toNat ∈ own
    · obtain ⟨τ₀, v₀, ty₀, k₀, off₀, len₀, hv₀, hτ₀, hb₀, -⟩ := hownb _ hmem
      have hb₀' := BlockOf.of_toNat hv₀ hb₀
      have hin := owner_fp R C hres (by
        have e1 := Var.getElem?_toNat v; have e2 := Var.getElem?_toNat v₀
        rw [hv₀, e1] at e2; rw [Option.some.inj e2]; exact hτ₀) hb₀' hl' hls hf
      exact hdis _ _ v va off₀ len₀ _ _ x hmem (by rw [hva]; exact ha) (by rw [hva]; exact hne) hb₀' hbA
        hin.1 hin.2 hx
    · obtain ⟨ls', S, hls', -, -, -, hplain⟩ := hsafe τ' v l' hv hl' hmem
      rw [hls] at hls'; cases hls'
      exact (hplain hpl).2 x hf (hblk x hx)
  have hmapc : ∀ {τ' : Ty N} (v : Var N Γ τ') (ls : List Nat), ctx[v.toNat]? = some ls →
      ls.map s₂.loc = ls.map s₀.loc :=
    fun v ls hls => List.map_congr_left fun y hy => hloc ls (List.mem_of_getElem? hls) y hy
  have hctx : CtxRel (W₀.instW R C) resolve ([l₀] :: ctx) lv' fr (y ::ₑ env) s₂ := by
    refine ⟨hm.ok, fun τ' v l' hv hl' => ?_, fun x hx => Nat.lt_of_lt_of_le (hc.below x hx) hm.le_top,
      fun τ' v l' hv hl' hpl ls hls => ?_⟩
    · cases v with
      | zero =>
        rw [hlα] at hl'; cases hl'
        exact ⟨[l₀], rfl, by simp only [List.map_cons, List.map_nil, hl₀]; exact hy.1⟩
      | succ v =>
        obtain ⟨hvl, hvn⟩ := hlv' v.toNat (by simpa [Var.toNat] using hv)
        obtain ⟨ls, hls, hr⟩ := hc.vars τ' v l' hvl hl'
        refine ⟨ls, by simpa [Var.toNat] using hls, ?_⟩
        simp only [Var.get]
        rw [hmapc v ls hls]
        by_cases hmem : v.toNat ∈ own
        · -- another owned array: plain, by its computed footprint
          obtain ⟨τ₀, v₀, ty₀, k₀, -, -, hv₀, hτ₀, -, -⟩ := hownb _ hmem
          have hpl : τ'.plain := by
            have e1 := Var.getElem?_toNat v; have e2 := Var.getElem?_toNat v₀
            rw [hv₀, e1] at e2; rw [Option.some.inj e2, hτ₀]; rfl
          obtain ⟨hfpw, -⟩ := hc.fp τ' v l' hvl hl' hpl ls hls
          exact (hfpw.2 _ _ hm fun x hx hf => havA τ' v l' hvl hvn hl' hpl ls hls x hx hf).1
        · obtain ⟨ls', S, hls', hfp, -, havoid, -⟩ := hsafe τ' v l' hvl hl' hmem
          rw [hls] at hls'; cases hls'
          exact hfp _ _ hm (fun x hx hs => havoid x hs (hblk x hx))
    · cases v with
      | zero =>
        rw [hlα] at hl'; cases hl'
        simp only [Var.toNat, List.getElem?_cons_zero, Option.some.injEq] at hls
        subst hls
        simp only [List.map_cons, List.map_nil, hl₀]
        exact hy.2 hpl
      | succ v =>
        obtain ⟨hvl, hvn⟩ := hlv' v.toNat (by simpa [Var.toNat] using hv)
        have hls' : ctx[v.toNat]? = some ls := by simpa [Var.toNat] using hls
        obtain ⟨hfpw, havf⟩ := hc.fp τ' v l' hvl hl' hpl ls hls'
        have hD : ∀ x, blockAt (s₀.loc la).toNat (n * le.size) x → ¬ fpW s₀.mem l' (ls.map s₀.loc) x :=
          fun x hx hf => havA τ' v l' hvl hvn hl' hpl ls hls' x hx hf
        have hs := (hfpw.2 _ _ hm hD).2
        simp only [Var.get]
        rw [hmapc v ls hls']
        exact ⟨hfpw.stable hm hD, fun x hx hf => havf x hx ((hs x).mp hf)⟩
  -- the owned blocks after: the block of `a`, now the new variable's, and the others
  have hbnew : BlockOf resolve ([l₀] :: ctx) s₂ (.zero : Var N (α :: Γ) α) (s₀.loc la).toNat (n * le.size) :=
    ⟨le, n, l₀, hlα, rfl, by rw [hl₀], rfl⟩
  have hsucc : ∀ {τ' : Ty N} (v : Var N Γ τ') (off len : Nat),
      BlockOf resolve ([l₀] :: ctx) s₂ (.succ v : Var N (α :: Γ) τ') off len ↔ BlockOf resolve ctx s₀ v off len := by
    intro τ' v off len
    rw [← BlockOf_ext hloc v off len]
    constructor
    · rintro ⟨le, n, la, hl, hla, hoff, hlen⟩; exact ⟨le, n, la, hl, by simpa [Var.toNat] using hla, hoff, hlen⟩
    · rintro ⟨le, n, la, hl, hla, hoff, hlen⟩; exact ⟨le, n, la, hl, by simpa [Var.toNat] using hla, hoff, hlen⟩
  have hmemE : ∀ i, i ∈ own.erase a ↔ i ∈ own ∧ i ≠ a := fun i => by
    rw [List.Nodup.mem_erase_iff hnd]; exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  have hmemS : ∀ (i : Nat), i + 1 ∈ (0 :: Own.shift (own.erase a) 1) ↔ i ∈ own ∧ i ≠ a := fun i => by
    rw [← hmemE]; simp [Own.shift]
  have hnew : ∀ x, OwnBlock resolve ([l₀] :: ctx) (0 :: Own.shift (own.erase a) 1) (α :: Γ) s₂ x →
      OwnBlock resolve ctx own Γ s₀ x := by
    intro x hx
    rcases (OwnBlock_cons0 [l₀] α x).mp hx with ⟨off, len, hb, h1, h2⟩ | hx
    · obtain ⟨rfl, rfl⟩ := BlockOf.unique hb hbnew; exact hblk x ⟨h1, h2⟩
    · exact OwnBlock.sub (fun i hi => ((hmemE i).mp hi).1) ((OwnBlock_ext hloc x).mp hx)
  refine ⟨hctx, ⟨?_, fun h hh => ?_, fun τ₁ τ₂ v₁ v₂ off len off' len' x hv₁ hv₂ hne hb₁ hb₂ => ?_,
    fun τ' v l' hv hl' hnot => ?_⟩, hnew⟩
  · refine List.nodup_cons.mpr ⟨by simp [Own.shift], ?_⟩
    exact List.Nodup.map (fun a b h => by simpa using h) (hnd.erase a)
  · rcases List.mem_cons.mp hh with rfl | hh
    · exact ⟨α, .zero, ty, kc, _, _, rfl, hα, hbnew, Nat.le_trans (hold va _ _ (by rw [hva]; exact ha) hbA) hm.le_top⟩
    · simp only [Own.shift, List.mem_map] at hh
      obtain ⟨h₀, hh₀, rfl⟩ := hh
      obtain ⟨τ₀, v, ty₀, k₀, off, len, hv, hτ₀, hb, htop⟩ := hownb h₀ ((hmemE _).mp hh₀).1
      exact ⟨τ₀, .succ v, ty₀, k₀, off, len, by simp [Var.toNat, hv], hτ₀, (hsucc v off len).mpr hb,
        Nat.le_trans htop hm.le_top⟩
  · cases v₁ with
    | zero =>
      cases v₂ with
      | zero => exact absurd rfl hne
      | succ v₂ =>
        obtain ⟨rfl, rfl⟩ := BlockOf.unique hb₁ hbnew
        obtain ⟨h2a, h2b⟩ := (hmemS _).mp hv₂
        exact hdis _ _ va v₂ _ _ off' len' x (by rw [hva]; exact ha) h2a (by rw [hva]; exact fun h => h2b h.symm)
          hbA ((hsucc v₂ off' len').mp hb₂)
    | succ v₁ =>
      cases v₂ with
      | zero =>
        obtain ⟨rfl, rfl⟩ := BlockOf.unique hb₂ hbnew
        obtain ⟨h1a, h1b⟩ := (hmemS _).mp hv₁
        intro h1 h2 h3
        exact hdis _ _ va v₁ _ _ off len x (by rw [hva]; exact ha) h1a (by rw [hva]; exact fun h => h1b h.symm)
          hbA ((hsucc v₁ off len).mp hb₁) h3.1 h3.2 ⟨h1, h2⟩
      | succ v₂ =>
        exact hdis _ _ v₁ v₂ off len off' len' x ((hmemS _).mp hv₁).1 ((hmemS _).mp hv₂).1
          (by simpa [Var.toNat] using hne) ((hsucc v₁ off len).mp hb₁) ((hsucc v₂ off' len').mp hb₂)
  · cases v with
    | zero => exact absurd (List.mem_cons_self) hnot
    | succ v =>
      obtain ⟨hvl, hvn⟩ := hlv' v.toNat (by simpa [Var.toNat] using hv)
      have hnot' : v.toNat ∉ own := fun hm' => hnot ((hmemS _).mpr ⟨hm', hvn⟩)
      obtain ⟨ls, S, hls, hfp, hbelow, havoid, hplain⟩ := hsafe τ' v l' hvl hl' hnot'
      refine ⟨ls, S, by simpa [Var.toNat] using hls, ?_, fun x hx => Nat.lt_of_lt_of_le (hbelow x hx) hm.le_top,
        fun x hx hob => havoid x hx (hnew x hob), fun hpl => ?_⟩
      · simp only [Var.get]
        rw [hmapc v ls hls]
        exact hfp.stable hm (fun x hx hs => havoid x hs (hblk x hx))
      · obtain ⟨hfpw, havw⟩ := hplain hpl
        have hD : ∀ x, blockAt (s₀.loc la).toNat (n * le.size) x → ¬ fpW s₀.mem l' (ls.map s₀.loc) x :=
          fun x hb hf => havw x hf (hblk x hb)
        simp only [Var.get]
        rw [hmapc v ls hls]
        exact ⟨hfpw.stable hm hD, fun x hx hob => havw x (((hfpw.2 _ _ hm hD).2 x).mp hx) (hnew x hob)⟩

omit [Repr N] [Repr F] [Repr G] [DecidableEq N] in
theorem Stmt.execU_bindStmt {σ : TyEnv} {Γ : List (Ty N)} {α τ : Ty N} {Δ : List (Ty N)}
    (s : Stmt N F G σ Γ (.result α)) (p : Pat N α Δ) (k : Stmt N F G σ (Δ ++ Γ) (.result τ)) (env : Env N σ Γ) :
    (Stmt.bindStmt s p k).execU env = (s.execU env).bind fun x => k.execU ((p.bindEnv x).append env) := by
  simp only [Stmt.execU]

set_option maxHeartbeats 4000000 in
include hplat hW hal in
/-- `let p ← s; k`: the store in place into an owned block, the store by copy into a fresh
block, or another binding (`ownBind`) -/
theorem bindStmt_case {n : Nat} (ihsO : StmtPO (F := F) (G := G) W₀ R C prog n) {st : St N}
    (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next)
    {own : Own} {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)} {τ α : Ty N} {Δ : List (Ty N)}
    (s : Stmt N F G (W₀.instW R C).env Γ (.result α)) (p : Pat N α Δ)
    (k : Stmt N F G (W₀.instW R C).env (Δ ++ Γ) (.result τ))
    (hsz : sizeOf (Stmt.bindStmt s p k) ≤ n + 1)
    (hdp : ∀ ls, d = .locals ls → (Ty.result τ).value.plain) (hstd : (Stmt.bindStmt s p k).std)
    (hcal : (Stmt.bindStmt s p k).callees W₀ R C prog) (ss : List L.Stmt) (st' : St N)
    (h : stmt st ctx own d (Stmt.bindStmt s p k) = .ok (ss, st'))
    (hl : layout st.resolve (Ty.result τ).value = .ok l) :
    StmtResO W₀ R C prog st ctx own (· ∈ (Stmt.bindStmt s p k).fvs) d ss st' l (Stmt.bindStmt s p k).execU := by
  simp only [Stmt.std] at hstd
  simp only [Stmt.callees] at hcal
  -- the variables of the bound statement, and of the continuation, are those of the whole
  have hlvs : ∀ i ∈ s.fvs, i ∈ (Stmt.bindStmt s p k).fvs := fun i hi => List.mem_append_left _ hi
  have hlvk0 : ∀ i ∈ down Δ.length k.fvs, i ∈ (Stmt.bindStmt s p k).fvs := fun i hi => List.mem_append_right _ hi
  simp only [stmt, Bind.bind, Except.bind] at h
  split at h
  · cases h
  rename_i hpα'
  have hpα : α.plain := by simpa using hpα'
  split at h
  · cases h
  rename_i nα hnα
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
  rename_i r hs
  obtain ⟨ss₁, st₂⟩ := r
  have hdls : DestOK ctx st₁ lα (.locals ls) := ⟨hnd, hlsl, fun x hx =>
    ⟨by have := (hrange x hx).2; omega, fun ls' hls' hxl => by
      have := hctxb ls' hls' x hxl; have := (hrange x hx).1; omega⟩⟩
  split at h
  · cases h
  rename_i vs hvs
  split at h
  · cases h
  rename_i r hk
  obtain ⟨sk, st₃⟩ := r
  simp only [Pure.pure, Except.pure] at h
  cases h
  have hlvk : ∀ i, i ∈ k.fvs → liveExt Δ.length (· ∈ (Stmt.bindStmt s p k).fvs) i :=
    liveExt_of_down fun j hj => by simp [Stmt.fvs, hj]
  rcases ownBound_cases W₀ R C own s p k with hob | ⟨a, hob, hsv, hip, hpv, hdead⟩
  swap
  · -- the store in place into the block of `a`
    rw [hob] at hs
    have hck : ownCont own s p k = 0 :: Own.shift (own.erase a) 1 := by simp only [ownCont, hob]
    rw [hck] at hk
    cases p with
    | ignore => simp [Pat.isVar] at hpv
    | tuple _ => simp [Pat.isVar] at hpv
    | var =>
    have hvs' : vs = [ls] := by simpa [bindPat, Pure.pure, Except.pure] using hvs.symm
    subst hvs'
    cases s with
    | call f targs cargs inputs τ' h₁ h₂ args =>
      simp only [inPlaceS] at hip
      cases f with
      | crate _ => simp [inPlaceArgs] at hip
      | prim pr =>
      cases pr <;> try (simp [inPlaceArgs] at hip; done)
      cases args with
      | nil => simp [inPlaceArgs] at hip
      | cons e rest =>
      cases e <;> try (simp [inPlaceArgs] at hip; done)
      rename_i τa tys a'
      simp only [inPlaceArgs, Bool.and_eq_true, beq_iff_eq] at hip
      obtain ⟨⟨⟨ha, hrest⟩, hbeq⟩, hsca⟩ := hip
      have ha' : a'.toNat ∈ own := by simpa using ha
      obtain rfl : a'.toNat = a := by simpa [storeVar] using hsv
      have hip₁ : inPlaceArgs [a'.toNat] (F := F) (FunRef.prim .arrayUpdate) α (.cons (.var a') rest) = true := by
        simp only [inPlaceArgs, Bool.and_eq_true, beq_iff_eq]
        exact ⟨⟨⟨by simp, hrest⟩, hbeq⟩, hsca⟩
      obtain rfl : τa = α := Ty.eq_of_beq hbeq
      obtain ⟨ty, kc, rfl⟩ : ∃ ty kc, τa = .array (.scalar ty) kc := by
        cases τa with
        | array e kc => cases e with
          | scalar ty => exact ⟨ty, kc, rfl⟩
          | _ => simp [scalarArray] at hsca
        | _ => simp [scalarArray] at hsca
      obtain ⟨as, v, ls₀, xs', rfl, rfl, has, hv, hpt, hpτ, hout, hls₀, hA', hmodel⟩ :=
        inplace_prelude W₀ R C prog hW hal hplat (hst₁.res hres) (hst₁.resC hresC) (hctxb.mono hst₁.1)
          targs cargs _ _ h₁ h₂ _ (fun i hi => hlvs i (by simpa [Stmt.fvs] using hi))
          (by simpa [Stmt.std] using hstd.1) (by simpa [Stmt.callees] using hcal.1) hip₁ _ _ hs
      have hv' := hv
      simp only [primInPlace, Bind.bind, Except.bind] at hv'
      split at hv'
      · cases hv'
      split at hv'
      all_goals first | (cases hv'; done) | skip
      rename_i a'' i' xv hvals
      simp only [Pure.pure, Except.pure] at hv'
      cases hv'
      have hst₂ : StOK st as.st := hst₁.trans hA'.1
      have hls_below : ∀ x ∈ ls, st.next ≤ x ∧ x < st₁.next := fun x hx =>
        ⟨(hrange x hx).1, by rw [hn₁]; exact (hrange x hx).2⟩
      have hK := ihsO as.st (hst₂.res hres) (hst₂.resC hresC) ([ls] ++ ctx)
        (CtxBelow.append (fun ls' hls' x hx => by
            simp only [List.mem_singleton] at hls'; subst hls'
            have := (hls_below x hx).2; have := hA'.1.1; omega) (hctxb.mono hst₂.1))
        _ d l ((hd.append (fun ls' hls' x hx => by
            simp only [List.mem_singleton] at hls'; subst hls'; exact (hls_below x hx).1)).mono hst₂.1) k
        (by simp at hsz; omega) hdp hstd.2 hcal.2 sk st' hk (by rw [hst₂.2.1]; exact hl)
      -- the local of the owned variable: one word (else no state relates to the owned block)
      cases hla : ctx[a'.toNat]? with
      | none =>
        refine ⟨(hst₂.trans hK.1), fun env y' _ => ⟨0, fun _ s₀ _ hown _ => ?_⟩⟩
        obtain ⟨_, v', _, _, _, _, hv', -, hblk, -⟩ := hown.2.1 _ ha'
        simp only [BlockOf] at hblk
        obtain ⟨_, _, _, -, hla', -⟩ := hblk
        rw [hv', hla] at hla'; cases hla'
      | some lsa =>
      cases lsa with
      | nil =>
        refine ⟨(hst₂.trans hK.1), fun env y' _ => ⟨0, fun _ s₀ _ hown _ => ?_⟩⟩
        obtain ⟨_, v', _, _, _, _, hv', -, hblk, -⟩ := hown.2.1 _ ha'
        simp only [BlockOf] at hblk
        obtain ⟨_, _, _, -, hla', -⟩ := hblk
        rw [hv', hla] at hla'; cases hla'
      | cons la lsa =>
      cases lsa with
      | cons _ _ =>
        refine ⟨(hst₂.trans hK.1), fun env y' _ => ⟨0, fun _ s₀ _ hown _ => ?_⟩⟩
        obtain ⟨_, v', _, _, _, _, hv', -, hblk, -⟩ := hown.2.1 _ ha'
        simp only [BlockOf] at hblk
        obtain ⟨_, _, _, -, hla', -⟩ := hblk
        rw [hv', hla] at hla'; cases hla'
      | nil =>
      obtain ⟨vs₀, -, has'⟩ := exprs_var_cons W₀ R C a' rest has hla
      have ha'' : a'' = .var la := by rw [has'] at hvals; simp only [List.cons.injEq] at hvals; exact hvals.1.symm
      subst ha''
      refine ⟨hst₂.trans hK.1, fun env y' hvk => ?_⟩
      rw [Stmt.execU_bindStmt] at hvk
      obtain ⟨x, hx, hkx⟩ := Option.bind_eq_some_iff.mp hvk
      obtain ⟨NS, hS'⟩ := inplace_run W₀ R C prog hW hal hplat (hst₁.res hres) (hst₁.resC hresC) (hctxb.mono hst₁.1)
        targs cargs _ h₁ h₂ a' rest hsca has hv hpt hpτ hout hls₀ hA' hmodel (by rw [hst₁.2.1]; exact hlα) hla
        env x hx
      -- the live variables of the continuation: not `a`
      have hlvka : ∀ i, i + 1 ∈ k.fvs → i ≠ a'.toNat := by
        intro i hi he
        exact hdead (by rw [← he]; exact mem_down.mpr (by simpa using hi))
      obtain ⟨NK, hK'⟩ := hK.2 _ y' hkx
      refine ⟨NS + NK, fun fr s₀ hc hown hfree => ?_⟩
      obtain ⟨s₁, le, nn, hlq, hrun₁, hfr₁, hvals₁, hrep₁⟩ := hS' fr s₀ (by rw [hst₁.2.1]; exact hc) (by omega)
      subst hlq
      -- the value into the local of the pattern
      obtain ⟨l₀, rfl⟩ : ∃ l₀, ls = [l₀] := by
        match ls, hlsl with
        | [l₀], _ => exact ⟨l₀, rfl⟩
      have hla_lt : la < st.next := hctxb [la] (List.mem_of_getElem? hla) la (by simp)
      have hl₀_ge : st.next ≤ l₀ := (hls_below l₀ (by simp)).1
      have hne : la ∉ [l₀] := by simp only [List.mem_singleton]; omega
      obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog [l₀] [.var la] rfl (by simp) (by simp [pureE]) s₁
        (fun loc hloc e' he' => by
          simp only [List.mem_singleton] at he'; subst he'
          show loc la = s₁.loc la
          exact hloc la hne)
      have hloc₂ : ∀ ls' ∈ ctx, ∀ y ∈ ls', s₂.loc y = s₀.loc y := fun ls' hls' y hy => by
        have hy' := hctxb ls' hls' y hy
        rw [hout₂ y (by simp only [List.mem_singleton]; omega)]
        exact hfr₁.2.2 y (by have := hst₁.1; omega)
      have hl₀ : s₂.loc l₀ = s₀.loc la := by
        have := hmap₂
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at this
        rw [this]
        have h2 := hvals₁
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h2
        exact h2
      have hm₂' : MemExtW (blockAt (s₀.loc la).toNat (nn * le.size)) s₀.mem s₂.mem := hm₂ ▸ hfr₁.1
      obtain ⟨hc₂, hown₂, hD⟩ := inplace_post W₀ R C hres ha' (lv' := (· ∈ k.fvs))
        (fun i hi => ⟨hlvk0 i (mem_down.mpr hi), hlvka i hi⟩) rfl (Var.getElem?_toNat a') hc hown hla
        hlα hm₂' hloc₂ hl₀ x
        (by rw [hm₂]; exact hrep₁)
      have hrunK := hK' fr s₂ (by rw [hst₂.2.1]; exact hc₂) (by rw [hst₂.2.1]; exact hown₂)
        (by have := hfr₁.free_le; rw [hm₂] at *; have h1 := hm₂ ▸ hfr₁.1.size; unfold free at *; omega)
      -- the writes: the owned blocks
      have hDs : ∀ x, blockAt (s₀.loc la).toNat (nn * le.size) x → OwnBlock st.resolve ctx own Γ s₀ x :=
        fun x hx => ⟨_, a', (s₀.loc la).toNat, nn * le.size, ha', ⟨le, nn, la, hlα, hla, rfl, rfl⟩, hx⟩
      have hfr₂ : FrameW (blockAt (s₀.loc la).toNat (nn * le.size)) st.next NS s₀ s₂ :=
        ⟨hm₂', by rw [hm₂]; exact hfr₁.2.1, fun y hy =>
          (hout₂ y (by simp only [List.mem_singleton]; omega)).trans (hfr₁.2.2 y (by have := hst₁.1; omega))⟩
      exact DestResW.after prog (RunsTo.append hrun₁ hrun₂) (FrameW.mono_W hfr₂ hDs)
        (DestResW.mono_W prog (fun y hy => hD y (by rw [hst₂.2.1] at hy; exact hy)) (DestResW.mono prog hst₂.1 hrunK))
    | _ => simp [inPlaceS] at hip
  rw [hob] at hs
  have hck : ownCont own s p k = ownBind own p (storeS s || flatVars Γ s.fvs) s.fvs := by simp only [ownCont, hob]
  rw [hck] at hk
  by_cases hB : (storeS s && p.isVar) = true
  · -- the store by copy: its fresh block is owned
    obtain ⟨hsto, hpv⟩ : storeS s = true ∧ p.isVar = true := by simpa using hB
    cases s with
    | call f targs cargs inputs τ' h₁ h₂ args =>
      cases f with
      | crate _ => simp [storeS] at hsto
      | prim pr =>
      cases pr <;> try (simp [storeS] at hsto; done)
      cases args with
      | nil => simp [storeS] at hsto
      | cons e rest =>
      cases e <;> try (simp [storeS] at hsto; done)
      rename_i τa tys a
      have hsca : scalarArray α = true := by simpa [storeS] using hsto
      obtain ⟨ty, kc, rfl⟩ : ∃ ty kc, α = .array (.scalar ty) kc := by
        cases α with
        | array e kc => cases e with
          | scalar ty => exact ⟨ty, kc, rfl⟩
          | _ => simp [scalarArray] at hsca
        | _ => simp [scalarArray] at hsca
      obtain ⟨v, rfl, rfl, hstv, hpv', hrv, hlen1, hcopy⟩ := copy_run W₀ R C prog hW hal hplat (hst₁.res hres)
        (hst₁.resC hresC) (hctxb.mono hst₁.1) targs cargs _ _ h₁ h₂ _
        (fun i hi => hlvs i (by simpa [Stmt.fvs] using hi)) (by simpa [Stmt.std] using hstd.1)
        (by simpa [Stmt.callees] using hcal.1) _ _ hs (by rw [hst₁.2.1]; exact hlα)
      have hst₂ : StOK st v.st := hst₁.trans hstv
      have hls_below : ∀ x ∈ ls, st.next ≤ x ∧ x < st₁.next := fun x hx =>
        ⟨(hrange x hx).1, by rw [hn₁]; exact (hrange x hx).2⟩
      have hvsl := (bindPat_length v.st.resolve).1 p ls vs hvs
      have hvs_below : ∀ ls' ∈ vs, ∀ x ∈ ls', st.next ≤ x ∧ x < st₁.next := fun ls' hls' x hx => by
        have hm := (bindPat_mem v.st.resolve).1 p ls vs hvs ls' hls' x hx
        exact ⟨(hrange x hm).1, by rw [hn₁]; exact (hrange x hm).2⟩
      have hK := ihsO v.st (hst₂.res hres) (hst₂.resC hresC) (vs ++ ctx)
        (CtxBelow.append (fun ls' hls' x hx => by have := (hvs_below ls' hls' x hx).2; have := hstv.1; omega)
          (hctxb.mono hst₂.1))
        _ d l ((hd.append (fun ls' hls' x hx => (hvs_below ls' hls' x hx).1)).mono hst₂.1) k
        (by simp at hsz; omega) hdp hstd.2 hcal.2 sk st' hk (by rw [hst₂.2.1]; exact hl)
      refine ⟨hst₂.trans hK.1, fun env y' hv => ?_⟩
      rw [Stmt.execU_bindStmt] at hv
      obtain ⟨x, hx, hkx⟩ := Option.bind_eq_some_iff.mp hv
      obtain ⟨NS, hS'⟩ := hcopy env x hx
      obtain ⟨NK, hK'⟩ := hK.2 _ y' hkx
      refine ⟨NS + NK, fun fr s₀ hc hown hfree => ?_⟩
      obtain ⟨s₁, le, nn, off, hlq, hrun₁, hfr₁, hvals₁, hfresh, htop₁, hrep₁⟩ :=
        hS' fr s₀ (by rw [hst₁.2.1]; exact hc) (by omega)
      subst hlq
      -- the value into the locals of the pattern
      obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog ls v.vals (by rw [hlsl, hlen1]; rfl) hnd hpv' s₁
        (fun loc hloc e' he' => pval_frame ctx _ _ s₁.loc loc
          (fun ls' hls' y hy => hloc y (fun hyl => by
            have := hctxb ls' hls' y hy; have := (hls_below y hyl).1; omega))
          (fun y hy1 _ => hloc y (fun hyl => by have := (hls_below y hyl).2; omega)) e' (hrv e' he'))
      have hfr₂ : Frame st.next NS s₀ s₂ := ⟨hm₂ ▸ hfr₁.1, hm₂ ▸ hfr₁.2.1, fun y hy =>
        (hout₂ y (fun hyl => by have := (hls_below y hyl).1; omega)).trans (hfr₁.2.2 y (by
          have := hst₁.1; omega))⟩
      have hloc₂ : ∀ ls ∈ ctx, ∀ y ∈ ls, s₂.loc y = s₀.loc y := fun ls hls y hy => hfr₂.2.2 y (hctxb ls hls y hy)
      -- the copy: a fresh block of scalars, above the old top
      have hFe : ∀ fresh fvs, fresh = true → bindFrame st.resolve ctx own p fresh fvs fr Γ s₀ =
          fun a => a < top s₀.mem := by
        intro fresh fvs hfr'
        unfold bindFrame; rw [if_pos (by simp [hfr', hpv, hsca])]
      have hx₂ : ∀ fvs, RepF (W₀.instW R C) (bindFrame st.resolve ctx own p true fvs fr Γ s₀)
          s₂.mem (.block le nn) (.array (.scalar ty) kc) x (ls.map s₂.loc) := by
        intro fvs
        rw [hFe _ _ rfl, hmap₂, hm₂, hvals₁]
        refine RepF.of_rep W₀ R C hres hlα hfr₁.1.ok hrep₁.1 fun _ y hy hf => ?_
        have hoffl : off < 2 ^ 64 := by have := hfr₁.1.ok.1; have := hfr₁.1.ok.2; omega
        rw [fpW_block_one, toNat_ofNat_lt hoffl] at hf
        rcases hf with ⟨h1, -⟩ | ⟨i, -, hf⟩
        · omega
        · exact fpW_noBlock _ _ (scalarArray_elem R C hres hlα) _ _ hf
      obtain ⟨hc₂, hown₂, hD⟩ := bind_cont W₀ R C hW hres p ls (by rw [← hst₂.2.1]; exact hvs) hpα hlα hlsl hlvk
        _ _ x hc hown hfr₂.1 hloc₂ (hx₂ _)
      have hrunK := hK' fr s₂ (by rw [hst₂.2.1]; exact hc₂) (by rw [hst₂.2.1]; exact hown₂)
        (by have := hfr₂.free_le; omega)
      exact DestResW.dropAbove prog (DestResW.after prog (RunsTo.append hrun₁ hrun₂)
        (FrameW.mono_W hfr₂ fun _ h => h.elim)
        (DestResW.mono_W prog (fun y hy => hD y (by rw [hst₂.2.1] at hy; exact hy)) (DestResW.mono prog hst₂.1 hrunK)))
    | _ => simp [storeS] at hsto
  -- the other bindings
  have hS := ihsO st₁ (hst₁.res hres) (hst₁.resC hresC) ctx (hctxb.mono hst₁.1) [] (.locals ls) lα hdls s
    (by simp at hsz; omega) (fun _ _ => hpα) hstd.1 hcal.1 ss₁ st₂ hs (by rw [hst₁.2.1]; exact hlα)
  have hst₂ := hst₁.trans hS.1
  have hvsl := (bindPat_length st₂.resolve).1 p ls vs hvs
  have hvs_below : ∀ ls' ∈ vs, ∀ x ∈ ls', st.next ≤ x ∧ x < st₁.next := fun ls' hls' x hx => by
    have hm := (bindPat_mem st₂.resolve).1 p ls vs hvs ls' hls' x hx
    exact ⟨(hrange x hm).1, by rw [hn₁]; exact (hrange x hm).2⟩
  have hK := ihsO st₂ (hst₂.res hres) (hst₂.resC hresC) (vs ++ ctx)
    (CtxBelow.append (fun ls' hls' x hx => by have := (hvs_below ls' hls' x hx).2; have := hS.1.1; omega)
      (hctxb.mono hst₂.1))
    _ d l ((hd.append (fun ls' hls' x hx => (hvs_below ls' hls' x hx).1)).mono hst₂.1) k
    (by simp at hsz; omega) hdp hstd.2 hcal.2 sk st' hk (by rw [hst₂.2.1]; exact hl)
  refine ⟨hst₂.trans hK.1, fun env v hv => ?_⟩
  simp only [Stmt.execU] at hv
  obtain ⟨x, hx, hkx⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨NS, hS'⟩ := hS.2 env x hx
  obtain ⟨NK, hK'⟩ := hK.2 _ v hkx
  refine ⟨NS + NK, fun fr s₀ hc hown hfree => ?_⟩
  -- the value of `s`, at the frame of the binding
  have hcF := bindFrame_ctx W₀ R C hres p (storeS s || flatVars Γ s.fvs) s.fvs hc hown (lve := (· ∈ s.fvs))
    (fun i hi => hlvs i hi) (fun i hi => hi) (fun hfl τ' v' hv' => flatVars_mem (by
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hfl
      rcases hfl.1.1 with h1 | h1
      · exact absurd (by simp [h1, hfl.1.2]) hB
      · exact h1) v' hv')
  have hcF' : CtxRel (W₀.instW R C) st₁.resolve ctx (· ∈ s.fvs)
      (bindFrame st.resolve ctx own p (storeS s || flatVars Γ s.fvs) s.fvs fr Γ s₀) env s₀ := by
    rw [hst₁.2.1]; exact hcF
  obtain ⟨s₁, hrun₁, hm₁, ht₁, hout₁, hmap₁⟩ := hS' _ s₀ hcF' (OwnInv_nil W₀ R C hW hcF') (by omega)
  have hm₁' : MemExt s₀.mem s₁.mem := hm₁.mono fun x hx => OwnBlock_nil _ _ _ _ x hx
  have hfr₁ : Frame st.next NS s₀ s₁ := ⟨hm₁', ht₁, fun y hy => hout₁ y (by omega)
    (fun hyl => by have := (hrange y hyl).1; omega)⟩
  have hloc₁ : ∀ ls ∈ ctx, ∀ y ∈ ls, s₁.loc y = s₀.loc y := fun ls hls y hy => hfr₁.2.2 y (hctxb ls hls y hy)
  obtain ⟨hc₂, hown₂, hD⟩ := bind_cont W₀ R C hW hres p ls (by rw [← hst₂.2.1]; exact hvs) hpα hlα hlsl hlvk
    _ _ x hc hown hm₁' hloc₁ hmap₁
  have hrunK := hK' fr s₁ (by rw [hst₂.2.1]; exact hc₂) (by rw [hst₂.2.1]; exact hown₂)
    (by have := hfr₁.free_le; omega)
  exact DestResW.dropAbove prog (DestResW.after prog hrun₁ (FrameW.mono_W hfr₁ fun _ h => h.elim)
    (DestResW.mono_W prog (fun y hy => hD y (by rw [hst₂.2.1] at hy; exact hy)) (DestResW.mono prog hst₂.1 hrunK)))

/-- The statements which pass the owned block on -/
def _root_.Aeneas.Deep.IR.Stmt.isChain {σ : TyEnv} {Γ : List (Ty N)} {τ : Ty N} : Stmt N F G σ Γ τ → Bool
  | .letVal .. | .letStmt .. | .bindStmt .. => true
  | _ => false

/-! ### The cases -/

set_option maxHeartbeats 1000000 in
include hplat hW hal in
theorem stmt_correct_aux (hdiv : DivOK prog) : ∀ (n : Nat),
    StmtPO (F := F) (G := G) W₀ R C prog n ∧ BranchesP (F := F) (G := G) W₀ R C prog n
  | 0 => by
    refine ⟨?_, ?_⟩
    · intro st _ _ ctx _ _ d l _ Γ τ s hn; cases s <;> simp at hn
    · intro st _ _ ctx _ d l ls _ _ lv Γ shape τ brs _ hn; cases brs <;> simp at hn
  | n + 1 => by
    obtain ⟨ihsO, ihb⟩ := stmt_correct_aux hdiv n
    have ihs := StmtPO.toP W₀ R C prog hW ihsO
    refine ⟨?_, ?_⟩
    · intro st hres hresC ctx hctxb own d l hd Γ τ s hsz hdp hstd hcal ss st' h hl
      -- the store in place
      by_cases hip : inPlaceS own s = true
      · cases s with
        | call f targs cargs inputs τ' h₁ h₂ args =>
          exact inplace_case W₀ R C prog hW hal hplat hres hresC hctxb hd f targs cargs inputs h₁ h₂ args hip hstd hcal
            ss st' h hl
        | _ => simp [inPlaceS] at hip
      -- the bindings, which pass the owned block on
      by_cases hch : s.isChain = true
      · cases s with
        | letVal e p k =>
          exact letVal_case W₀ R C prog hW hal hplat ihsO hres hresC hctxb hd e p k hsz hdp hstd hcal ss st' h hl
        | letStmt s p k =>
          exact letStmt_case W₀ R C prog hW hal hplat ihsO hres hresC hctxb hd s p k hsz hdp hstd hcal ss st' h hl
        | bindStmt s p k =>
          exact bindStmt_case W₀ R C prog hW hal hplat ihsO hres hresC hctxb hd s p k hsz hdp hstd hcal ss st' h hl
        | _ => exact absurd hch (by simp [Stmt.isChain])
      -- the others: the owned block is not used, the theorem without it
      have hown : stmt st ctx own d s = stmt st ctx [] d s := by
        cases s <;> first
          | rfl
          | exact absurd rfl hch
          | (simp only [inPlaceS] at hip; simp only [stmt, inPlaceArgs_nil, hip, Bool.false_eq_true, ↓reduceIte]; done)
      rw [hown] at h
      refine StmtRes.toO W₀ R C prog ?_ own
      -- the live variables: those of the statement
      generalize hS : (· ∈ s.fvs) = S
      have hlv : ∀ i ∈ s.fvs, S i := fun i hi => hS ▸ hi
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
              have hA := expr_correct W₀ R C prog hW hal hplat st hres hresC ctx hctxb e hlv hstd hcal v hv l
                (by cases τ <;> first | exact hl | simp [Ty.isResult] at hτ)
              refine StmtRes.ofExpr W₀ R C prog hd hA ?_ hlen
              intro fr env x m ws hx hw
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
            have hA := expr_correct W₀ R C prog hW hal hplat st hres hresC ctx hctxb e hlv hstd hcal v hv l hl
            refine StmtRes.ofExpr W₀ R C prog hd hA ?_ hlen
            intro fr env x m ws hx hw
            simp only [Stmt.execU, Option.some.injEq] at hx
            subst hx; exact hw
      | fail τ' err =>
          simp only [stmt, Pure.pure, Except.pure] at h
          cases h
          exact ⟨StOK.refl _, fun env v hv => by simp [Stmt.execU] at hv⟩
      | letVal e p k => exact absurd rfl hch
      | letStmt s p k => exact absurd rfl hch
      | bindStmt s p k => exact absurd rfl hch
      | call f targs cargs inputs τ' h₁ h₂ args =>
          cases f with
          | prim p =>
            cases p
            case lift =>
              simp only [Stmt.std] at hstd
              simp only [Stmt.callees] at hcal
              exact lift_case W₀ R C prog hW hal hplat hres hresC hctxb hd targs cargs inputs τ' h₁ h₂ args hlv hstd
                hcal hdp ss st' h hl
            all_goals
              simp only [Stmt.std] at hstd
              simp only [Stmt.callees] at hcal
              exact prim_case W₀ R C prog hW hal hplat hres hresC hctxb hd _ (by simp) targs cargs inputs τ' h₁ h₂
                args hlv hstd hcal hdp ss st' h hl
          | crate fn =>
            simp only [Ty.value] at hl
            simp only [Stmt.std] at hstd
            simp only [Stmt.callees] at hcal
            obtain ⟨⟨ls₀, l₀, hls₀, hl₀, hrun⟩, hcala⟩ := hcal
            have hl' := hl
            rw [layout_eq R C st hres, hl₀] at hl'
            simp only [Except.ok.injEq] at hl'
            obtain rfl : l = _ := hl'.symm
            simp only [stmt, inPlaceArgs_nil, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at h
            split at h
            · cases h
            · rename_i u hsig
              have hpτ : τ'.plain := (checkSig_ok st _ _ _ _ _ hsig).2.2.2.1
              split at h
              · cases h
              split at h
              · cases h
              · rename_i as has
                have hA := (expr_correct_aux W₀ R C prog hW hal hplat (sizeOf args)).2.1 st hres hresC ctx hctxb S
                  args hlv (Nat.le_refl _) hstd hcala as has ls₀ hls₀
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
                (fun _ _ _ _ => by simp only [RelEnv, List.map, RepEnvF]))
              (instName R C (ctorName g) targs cargs) (fun _ => globalImplR g targs cargs τ' hg) l
              (fun m x ws hx => rep_len W₀ R C hres hpτ hl hx) hrun hst₁ hn₁ hf
            refine StmtRes.ofRun W₀ R C prog hd _ (vars ls) hst (by simp [vars, List.all_map, pureE]) hr
              hlen (fun env v hv => ?_)
            rw [Stmt.execU_global] at hv
            exact hrun' env v hv
      | scalarBinop op ty a b =>
          exact scalarBinop_case W₀ R C prog hW hal hplat hdiv hres hresC hctxb hd op ty a b hlv hstd hcal ss st' h hl
      | neg ty a =>
          exact neg_case W₀ R C prog hW hal hplat hres hresC hctxb hd ty a hlv hstd hcal ss st' h hl
      | assert c =>
          simp only [stmt, Pure.pure, Except.pure] at h
          cases h
          rw [layout_eq R C st hres] at hl
          obtain rfl := layoutAt_unit _ _ hl
          refine StmtRes.ofRun W₀ R C prog hd [] [word 0] (StOK.refl _) rfl (readsIn_word_mem _ _ _ _)
            hlen (fun env v hv => ⟨0, fun fr s₀ hc _ => ⟨s₀, RunsTo.nil _ _, Frame.refl _ _ hc.1, ?_⟩⟩)
          show RepF _ _ _ .word .unit v _
          rw [RepF_unit, Rep_unit]; rfl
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
            have hC := (expr_correct_aux W₀ R C prog hW hal hplat (sizeOf c)).2.2.1 st hres hresC ctx hctxb S c
              (by fvs_sub) (Nat.le_refl _) hstdc hcalc cnd st₁ sc hr
            split at h
            · cases h
            · rename_i r ht
              obtain ⟨st_, st₂⟩ := r
              have hT := ihs st₁ (hC.1.res hres) (hC.1.resC hresC) ctx (hctxb.mono hC.1.1) d l (hd.mono hC.1.1) S t
                (by fvs_sub) (by simp at hsz; omega) hdp hstdt hcalt st_ st₂ ht (by rw [hC.1.2.1]; exact hl)
              split at h
              · cases h
              · rename_i r he
                obtain ⟨se, st₃⟩ := r
                have hst₂ := hC.1.trans hT.1
                have hE := ihs st₂ (hst₂.res hres) (hst₂.resC hresC) ctx (hctxb.mono hst₂.1) d l (hd.mono hst₂.1) S e
                  (by fvs_sub) (by simp at hsz; omega) hdp hstde hcale se st₃ he (by rw [hst₂.2.1]; exact hl)
                simp only [Pure.pure, Except.pure] at h
                cases h
                refine ⟨hst₂.trans hE.1, fun env v hv => ?_⟩
                obtain ⟨hsC, hpC, hrC, hrunC⟩ := hC
                obtain ⟨NC, hrunC⟩ := hrunC env
                simp only [Stmt.execU] at hv
                by_cases hp : (c.denote env).prop
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)] at hv
                  obtain ⟨NT, hT'⟩ := hT.2 env v hv
                  refine ⟨NC + NT, fun fr s₀ hc hfree => ?_⟩
                  obtain ⟨s₁, hrun₁, hfr₁, hcv⟩ := hrunC fr s₀ hc (by omega)
                  refine DestResW.after prog hrun₁ hfr₁ ?_
                  refine DestResW.ite_true prog hpC (by rw [hcv]; exact @decide_eq_true _ (c.denote env).dec hp) ?_
                  exact DestResW.mono prog hsC.1 (hT' fr s₁ (by rw [hsC.2.1]; exact CtxRel_frame W₀ R C hW hctxb hfr₁ hc)
                    (by have := hfr₁.free_le; omega))
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)] at hv
                  obtain ⟨NE, hE'⟩ := hE.2 env v hv
                  refine ⟨NC + NE, fun fr s₀ hc hfree => ?_⟩
                  obtain ⟨s₁, hrun₁, hfr₁, hcv⟩ := hrunC fr s₀ hc (by omega)
                  refine DestResW.after prog hrun₁ hfr₁ ?_
                  refine DestResW.ite_false prog hpC (by rw [hcv]; exact @decide_eq_false _ (c.denote env).dec hp) ?_
                  exact DestResW.mono prog hst₂.1 (hE' fr s₁ (by rw [hst₂.2.1]; exact CtxRel_frame W₀ R C hW hctxb hfr₁ hc)
                    (by have := hfr₁.free_le; omega))
      | switch T targs cargs shape hs scrut brs =>
          rename_i inst
          exact switch_case W₀ R C prog hW hal hplat ihb hres hresC hctxb hd hdp T targs cargs shape hs scrut brs
            (by simp at hsz; omega) hlv hstd hcal ss st' h hl
      | loop p init body =>
          exact loop_case W₀ R C prog hW hal hplat ihs hres hresC hctxb hd p init body (by simp at hsz; omega) hdp
            hlv hstd hcal ss st' h hl
      | borrow m targs cargs inputs h₁ h₂ args p k =>
          simp only [Stmt.std] at hstd
          simp only [Stmt.callees] at hcal
          exact borrow_case W₀ R C prog hW hal hplat ihs hres hresC hctxb hd hdp m targs cargs inputs h₁ h₂ args p k
            (by simp at hsz; omega) hlv hstd hcal ss st' h hl
    · intro st hres hresC ctx hctxb d l ls hd hls lv Γ shape τ brs hlv hsz hdp hstd hcal tagged vs i hi htg ss st' h hl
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
            (hd.fields hfl) (liveExt Δ.length lv) b (liveExt_of_down fun i hi => hlv i (by simp [SBranches.fvs, hi]))
            (by simp at hsz; omega) hdp hstd.1 hcal.1 sb st₁ hb hl
          -- the branch, when its tag is selected
          have hbranch : ∀ (xs₀ : HList (Tys.denote (W₀.instW R C).env Δ)) (env : Env N (W₀.instW R C).env Γ)
              (v : τ.value.denote (W₀.instW R C).env),
              b.execU ((Env.ofHList Δ xs₀).append env) = some v → ∃ Nb, ∀ (fr : Nat → Prop) (s₀ : L.St),
              CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ → Nb ≤ free s₀.mem →
              (variantOffset tagged vs i).2.length = Δ.length →
              CtxRel (W₀.instW R C) st.resolve (fieldLocals ls (variantOffset tagged vs i).1 (variantOffset tagged vs i).2)
                (fun _ => True) fr (Env.ofHList Δ xs₀) s₀ →
              DestRes prog st d sb s₀ Nb (fun m ws => RepF (W₀.instW R C) fr m l τ.value v ws) := by
            intro xs₀ env v hv
            obtain ⟨Nb, hB'⟩ := hB.2 _ v hv
            exact ⟨Nb, fun fr s₀ hc hfree hlen hcf =>
              hB' fr s₀ (CtxRel_append _ _ _ _ (by rw [fieldLocals_length, hlen]) hcf hc) hfree⟩
          split at h
          · rename_i htag
            split at h
            · cases h
            · rename_i r hrest
              obtain ⟨rest, st₂⟩ := r
              simp only [Pure.pure, Except.pure] at h
              cases h
              have hREST := ihb st₁ (hB.1.res hres) (hB.1.resC hresC) ctx (hctxb.mono hB.1.1) d l ls (hd.mono hB.1.1)
                (fun x hx => by have := hls x hx; have := hB.1.1; omega) lv bs
                (fun i hi => hlv i (by simp [SBranches.fvs, hi])) (by simp at hsz; omega) hdp hstd.2 hcal.2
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
                refine ⟨Nb, fun fr s₀ hc hfree htagv hlen hcf => ?_⟩
                refine DestResW.ite_true prog rfl ?_ (hbr fr s₀ hc hfree hlen hcf)
                simp only [cval, pval, L.Cmp.eval, htagv htag, word, Nat.add_zero, beq_self_eq_true]
              | succ k =>
                simp only [SBranches.execU, Alts.getV] at hv
                have hk' : k < shape'.length := by simpa using hk
                obtain ⟨Nb, hrest'⟩ := hREST.2 k hk' xs₀ env v hv
                refine ⟨Nb, fun fr s₀ hc hfree htagv hlen hcf => ?_⟩
                have := hrest' fr s₀ (by rw [hB.1.2.1]; exact hc) hfree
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
              exact ⟨Nb, fun fr s₀ hc hfree _ hlen hcf => hbr fr s₀ hc hfree hlen hcf⟩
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
    {lv : Nat → Prop} (s : Stmt N F G (W₀.instW R C).env Γ τ) (hlv : ∀ i ∈ s.fvs, lv i) (hstd : s.std)
    (hcal : s.callees W₀ R C prog) (ss : List L.Stmt) (st' : St N) (h : stmt st ctx [] d s = .ok (ss, st'))
    (hl : layout st.resolve τ.value = .ok l) : StmtRes W₀ R C prog st ctx lv d ss st' l s.execU :=
  StmtRes.mono_lv W₀ R C prog (((stmt_correct_aux W₀ R C prog hW hal hplat hdiv (sizeOf s)).1 st hres hresC ctx hctxb
    [] d l hd s (Nat.le_refl _) hdp hstd hcal ss st' h hl).toRes W₀ R C prog hW) hlv

end

end Aeneas.Deep.CompileLCorrect

module
public import Aeneas.Deep.CompileLStmt
public import Aeneas.Deep.IRFree
@[expose] public section

/-! # The stores in place, and the statement theorem (phases L.5c, L.5d G3 to G5)

The compiler stores in place into a block it owns: the block of an array whose offset an
*owned local* holds (`Own`, with the extent of the block), a block no representation of a
live variable reads but through the local, the local held by no variable the rest of the
program reads. A statement receives the owned locals it may consume (those not read after
it) and writes, below the old top of the arena, only their blocks; its value comes with
*owned positions* (`Out`, phase L.5d G3.2): words whose blocks the value owns, consumed or
fresh, pairwise disjoint, which the rest of its representation does not read (`OutOK`). A
binding passes on the owned locals its continuation reads and its value does not, and gives
the variables of its pattern the owned positions at the blocks of the value's layout, through
tuple patterns. A borrow of an owned array gives its setter the block, and the setter applied
in a binding stores into it. A call transfers or copies the arguments of the parameters its
callee consumes, and its value owns the positions of the callee's summary (phase L.5d G4).
The state of a loop owns blocks across the iterations: the body receives them at each
iteration and gives them back owned when it continues (phase L.5d G5, `loop_runO`). The
statement theorem is stated for these (`StmtResO`); its
precondition relates the variables the statement reads only (the context relation on the
live variables, phase L.5d G1). -/

namespace Aeneas.Deep.CompileLCorrect

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.CompileL
open CPrint (ctorName funName)

section
variable {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G]
  [DecidableEq N]

variable (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) (prog : L.Prog)

variable (hW : W₀.mono) (hal : AllocOK prog)
variable (hplat : System.Platform.numBits = 64)
variable {fr : Nat → Prop} {summ : Summs}

/-! ## The owned blocks -/

/-- The words of the arena the stores in place may write: the blocks of the owned locals -/
def OwnBlock (own : Own) (s : L.St) (x : Nat) : Prop :=
  ∃ p ∈ own, blockAt (s.loc p.1).toNat p.2 x

/-- The positions of a variable, of locals `ls`, holding owned blocks which cover the block
of the layout there -/
def ownP (own : Own) (ls : List Nat) (j e : Nat) : Prop :=
  ∃ la e', ls[j]? = some la ∧ (la, e') ∈ own ∧ e ≤ e'

/-- The representations of the live variables (`lv`) avoid the owned blocks: the residual
footprint of a variable of a plain descriptor (without the owned blocks it holds), the
footprint of the others -/
def OwnVars (resolve : Ty N → Ty N) (ctx : Ctx) (own : Own) (lv : Nat → Prop) {Γ : List (Ty N)}
    (env : Env N (W₀.instW R C).env Γ) (s : L.St) : Prop :=
  ∀ (τ : Ty N) (v : Var N Γ τ) (l : Layout), lv v.toNat → layout resolve τ = .ok l →
    ∃ ls, ctx[v.toNat]? = some ls ∧
      (τ.plain → ∀ x, fpWO s.mem l (ls.map s.loc) (ownP own ls) x → ¬ OwnBlock own s x) ∧
      (¬ τ.plain → ∃ S, Fp (W₀.instW R C) s.mem l τ (v.get env) (ls.map s.loc) S ∧
        (∀ x, S x → x < top s.mem) ∧ ∀ x, S x → ¬ OwnBlock own s x)

/-- The owned blocks of a context (phase L.5d G3.2): the locals of `own` are distinct locals
of the context, their blocks below the top of the arena and pairwise disjoint, and the
representations of the live variables avoid them -/
def OwnInv (resolve : Ty N → Ty N) (ctx : Ctx) (own : Own) (lv : Nat → Prop) {Γ : List (Ty N)}
    (env : Env N (W₀.instW R C).env Γ) (s : L.St) : Prop :=
  (own.map Prod.fst).Nodup ∧
  (∀ p ∈ own, (∃ ls ∈ ctx, p.1 ∈ ls) ∧ ∀ x, blockAt (s.loc p.1).toNat p.2 x → x < top s.mem) ∧
  (∀ p ∈ own, ∀ q ∈ own, p.1 ≠ q.1 → ∀ x, blockAt (s.loc p.1).toNat p.2 x → ¬ blockAt (s.loc q.1).toNat q.2 x) ∧
  OwnVars W₀ R C resolve ctx own lv env s

/-- The owned positions `out` of a value (its words `ws` at the layout `l`, in the memory
`m`) computed from the state `s₀` with the owned locals `own`: their blocks below the top of
the arena, owned in `s₀` or fresh, pairwise disjoint, avoided by the residual footprint (and
words for all the positions of the layout) -/
def OutOK (own : Own) (s₀ : L.St) (m : L.Mem) (l : Layout) (ws : List L.Word) (out : Out) : Prop :=
  OutW (OwnBlock own s₀) (top s₀.mem) m l ws out

/-- The result of compiling a statement, with owned locals (`StmtRes` without): for every
environment on which the unchecked semantics returns a value, an arena bound such that from
any state related to the environment on the live variables `S` (those the statement reads)
and to the owned locals, with enough free words, the statements run to the destination with
words representing the value, its owned positions `out`, writing below the old top of the
arena only the owned blocks -/
def StmtResO {Γ : List (Ty N)} {τ : Ty N} (st : St N) (ctx : Ctx) (own : Own) (S : Nat → Prop) (d : Dest)
    (ss : List L.Stmt) (st' : St N) (l : Layout) (out : Out)
    (val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)) : Prop :=
  StOK st st' ∧ ∀ (env : Env N (W₀.instW R C).env Γ) (v : τ.value.denote (W₀.instW R C).env), val env = some v →
    ∃ Nb, ∀ (fr : Nat → Prop) (s₀ : L.St),
      CtxRel (W₀.instW R C) st.resolve ctx S fr env s₀ → OwnInv W₀ R C st.resolve ctx own S env s₀ →
      Nb ≤ free s₀.mem → DestResW prog (OwnBlock own s₀) st d ss s₀ Nb
        (fun m ws => RepF (W₀.instW R C) fr m l τ.value v ws ∧ OutOK own s₀ m l ws out)

variable (summ) in
/-- The statement theorem, with owned locals -/
def StmtPO (n : Nat) : Prop :=
  ∀ (st : St N), st.resolve = subst R C → st.resolveC = substCArg C → ∀ (ctx : Ctx), CtxBelow ctx st.next →
    ∀ (own : Own) (d : Dest) (l : Layout), DestOK ctx st l d →
    ∀ {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G (W₀.instW R C).env Γ τ), sizeOf s ≤ n →
    (∀ ls, d = .locals ls → τ.value.plain) → s.std → s.callees W₀ R C prog summ →
    ∀ (ss : List L.Stmt) (st' : St N) (out : Out), stmt summ st ctx own d s = .ok (ss, st', out) →
    layout st.resolve τ.value = .ok l → StmtResO W₀ R C prog st ctx own (· ∈ s.fvs) d ss st' l out s.execU

/-! ### Basic facts -/

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem OwnBlock_nil (s : L.St) (x : Nat) : ¬ OwnBlock [] s x := by
  rintro ⟨_, h, _⟩; simp at h

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- Fewer owned locals, fewer owned words -/
theorem OwnBlock.sub {own own' : Own} {s : L.St} (h : ∀ p ∈ own', p ∈ own) {x : Nat}
    (hx : OwnBlock own' s x) : OwnBlock own s x := by
  obtain ⟨p, hp, hb⟩ := hx; exact ⟨p, h p hp, hb⟩

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The owned blocks are read off the owned locals -/
theorem OwnBlock_ext {own : Own} {s s' : L.St} (hloc : ∀ p ∈ own, s'.loc p.1 = s.loc p.1) (x : Nat) :
    OwnBlock own s' x ↔ OwnBlock own s x := by
  constructor
  · rintro ⟨p, hp, hb⟩; exact ⟨p, hp, by rw [← hloc p hp]; exact hb⟩
  · rintro ⟨p, hp, hb⟩; exact ⟨p, hp, by rw [hloc p hp]; exact hb⟩

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem ownP_nil (ls : List Nat) (j e : Nat) : ¬ ownP [] ls j e := by
  rintro ⟨_, _, _, h, _⟩; simp at h

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The owned locals are determined by their locals -/
theorem own_eq_of_fst : ∀ {own : Own}, (own.map Prod.fst).Nodup → ∀ {p q : Nat × Nat}, p ∈ own → q ∈ own →
    p.1 = q.1 → p = q
  | [], _, _, _, hp, _, _ => by simp at hp
  | r :: own, hnd, p, q, hp, hq, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hr, hnd⟩ := hnd
    rcases List.mem_cons.mp hp with hp1 | hp1 <;> rcases List.mem_cons.mp hq with hq1 | hq1
    · rw [hp1, hq1]
    · rw [hp1] at he; exact absurd (List.mem_map.mpr ⟨q, hq1, he.symm⟩) hr
    · rw [hq1] at he; exact absurd (List.mem_map.mpr ⟨p, hp1, he⟩) hr
    · exact own_eq_of_fst hnd hp1 hq1 he

/-- Fewer live variables -/
theorem OwnVars.mono {resolve : Ty N → Ty N} {ctx : Ctx} {own : Own} {lv lv' : Nat → Prop} {Γ : List (Ty N)}
    {env : Env N (W₀.instW R C).env Γ} {s : L.St} (h : OwnVars W₀ R C resolve ctx own lv env s)
    (hlv : ∀ i, lv' i → lv i) : OwnVars W₀ R C resolve ctx own lv' env s :=
  fun τ v l hv hl => h τ v l (hlv _ hv) hl

/-- Fewer live variables -/
theorem OwnInv.mono {resolve : Ty N → Ty N} {ctx : Ctx} {own : Own} {lv lv' : Nat → Prop} {Γ : List (Ty N)}
    {env : Env N (W₀.instW R C).env Γ} {s : L.St} (h : OwnInv W₀ R C resolve ctx own lv env s)
    (hlv : ∀ i, lv' i → lv i) : OwnInv W₀ R C resolve ctx own lv' env s :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono W₀ R C hlv⟩

/-- The owned blocks are below the top of the arena -/
theorem OwnInv.below {resolve : Ty N → Ty N} {ctx : Ctx} {own : Own} {lv : Nat → Prop} {Γ : List (Ty N)}
    {env : Env N (W₀.instW R C).env Γ} {s : L.St} (h : OwnInv W₀ R C resolve ctx own lv env s) {x : Nat}
    (hx : OwnBlock own s x) : x < top s.mem := by
  obtain ⟨p, hp, hb⟩ := hx; exact (h.2.1 p hp).2 x hb

include hW in
/-- No owned local: the context relation suffices -/
theorem OwnInv_nil {resolve : Ty N → Ty N} {ctx : Ctx} {lv : Nat → Prop} {Γ : List (Ty N)}
    {env : Env N (W₀.instW R C).env Γ} {s : L.St} (hc : CtxRel (W₀.instW R C) resolve ctx lv fr env s) :
    OwnInv W₀ R C resolve ctx [] lv env s := by
  refine ⟨List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h, fun τ v l hv hl => ?_⟩
  obtain ⟨ls, hls, hr⟩ := hc.vars τ v l hv hl
  exact ⟨ls, hls, fun _ x _ hx => OwnBlock_nil _ x hx,
    fun _ => ⟨_, Rep_fp (instW_mono W₀ hW R C) hr, fun _ h => h, fun x _ hx => OwnBlock_nil _ x hx⟩⟩

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- No owned position -/
theorem OutOK_nil (own : Own) (s₀ : L.St) (m : L.Mem) (l : Layout) (ws : List L.Word) : OutOK own s₀ m l ws [] :=
  ⟨fun a h => absurd h (ownW_none (outP_nil) l ws a), fun _ _ _ _ h => absurd h (outP_nil _ _),
    fun a _ h => ownW_none (outP_nil) l ws a h, fun h => absurd rfl h⟩

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- Another state, owning more -/
theorem OutOK.weaken {own own' : Own} {s₀ s₀' : L.St} {m : L.Mem} {l : Layout} {ws : List L.Word} {out : Out}
    (h : OutOK own s₀ m l ws out) (hD : ∀ y, OwnBlock own s₀ y → OwnBlock own' s₀' y ∨ top s₀'.mem ≤ y)
    (htop : top s₀'.mem ≤ top s₀.mem) : OutOK own' s₀' m l ws out := by
  refine ⟨fun a ha => ⟨(h.1 a ha).1, ?_⟩, h.2.1, h.2.2.1, h.2.2.2⟩
  rcases (h.1 a ha).2 with h1 | h1
  · exact hD a h1
  · exact Or.inr (Nat.le_trans htop h1)

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- Fewer owned positions -/
theorem OutOK.sub {own : Own} {s₀ : L.St} {m : L.Mem} {l : Layout} {ws : List L.Word} {o o' : Out}
    (h : OutOK own s₀ m l ws o) (hP : ∀ j e, outP o' j e → outP o j e) :
    OutOK own s₀ m l ws o' := by
  by_cases ho' : o' = []
  · subst ho'; exact OutOK_nil _ _ _ _ _
  have hne : o ≠ [] := by
    intro he; subst he
    obtain ⟨⟨j, e⟩, hm⟩ := List.exists_mem_of_ne_nil o' ho'
    exact outP_nil j e (hP j e ⟨e, hm, Nat.le_refl _⟩)
  have hlen := h.2.2.2 hne
  refine ⟨fun a ha => h.1 a (ownW_mono hP l ws a ha), h.2.1.mono hP, fun a hf ho => ?_, fun _ => hlen⟩
  rcases fpWO_mono m l ws a hf with hf | hd
  · exact h.2.2.1 a hf (ownW_mono hP l ws a ho)
  · rw [ownW_iff l ws _ a hlen] at hd ho
    obtain ⟨j₁, e₁, ⟨hp₁, hn₁⟩, ha₁, hb₁⟩ := hd
    obtain ⟨j₂, e₂, hp₂, ha₂, hb₂⟩ := ho
    by_cases hj : j₁ = j₂
    · subst hj
      obtain rfl := ownAt_unique l ws j₁ e₁ e₂ ha₁ ha₂
      exact hn₁ hp₂
    · exact h.2.1 j₁ e₁ j₂ e₂ hp₁ (hP _ _ hp₂) hj ha₁ ha₂ a hb₁ hb₂

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The owned positions of either of two values -/
theorem outP_merge {o₁ o₂ : Out} {j e : Nat} (h : outP (outMerge o₁ o₂) j e) : outP o₁ j e ∧ outP o₂ j e := by
  obtain ⟨e', hm, hle⟩ := h
  simp only [outMerge, List.mem_filterMap, Option.map_eq_some_iff] at hm
  obtain ⟨⟨j₁, e₁⟩, h₁, ⟨j₂, e₂⟩, hf, he⟩ := hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have h₂ := List.mem_of_find?_eq_some hf
  have hj := List.find?_some hf
  simp only [beq_iff_eq] at hj
  subst hj
  exact ⟨⟨e₁, h₁, by omega⟩, ⟨e₂, h₂, by omega⟩⟩

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- A larger write set -/
theorem DestResW.mono_W {D D' : Nat → Prop} {st : St N} {d : Dest} {ss : List L.Stmt} {s₀ : L.St} {Nb : Nat}
    {Q : L.Mem → List L.Word → Prop} (hD : ∀ x, D x → D' x) (h : DestResW prog D st d ss s₀ Nb Q) :
    DestResW prog D' st d ss s₀ Nb Q := by
  cases d with
  | ret => obtain ⟨s₁, ws, h₁, hm, ht, hq⟩ := h; exact ⟨s₁, ws, h₁, hm.mono hD, ht, hq⟩
  | locals ls => obtain ⟨s₁, h₁, hm, ht, hout, hq⟩ := h; exact ⟨s₁, h₁, hm.mono hD, ht, hout, hq⟩
  | discard => obtain ⟨s₁, h₁, hfr⟩ := h; exact ⟨s₁, h₁, hfr.mono_W hD⟩

/-- A statement compiled without stores in place and without owned positions, with any owned
locals -/
theorem StmtRes.toO {Γ : List (Ty N)} {τ : Ty N} {st st' : St N} {ctx : Ctx} {d : Dest} {ss : List L.Stmt}
    {l : Layout} {val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)} {S : Nat → Prop}
    (h : StmtRes W₀ R C prog st ctx S d ss st' l val) (own : Own) :
    StmtResO W₀ R C prog st ctx own S d ss st' l [] val := by
  refine ⟨h.1, fun env v hv => ?_⟩
  obtain ⟨Nb, hrun⟩ := h.2 env v hv
  refine ⟨Nb, fun fr s₀ hc _ hfree => ?_⟩
  have := hrun fr s₀ hc hfree
  cases d with
  | ret => obtain ⟨s₁, ws, h₁, hm, ht, hq⟩ := this; exact ⟨s₁, ws, h₁, hm.mono fun _ h => h.elim, ht, hq, OutOK_nil _ _ _ _ _⟩
  | locals ls => obtain ⟨s₁, h₁, hm, ht, hout, hq⟩ := this; exact ⟨s₁, h₁, hm.mono fun _ h => h.elim, ht, hout, hq, OutOK_nil _ _ _ _ _⟩
  | discard => obtain ⟨s₁, h₁, hfr⟩ := this; exact ⟨s₁, h₁, hfr.mono_W fun _ h => h.elim⟩

include hW in
/-- Without owned locals, the statement theorem of phases L.3 and L.4 -/
theorem StmtResO.toRes {Γ : List (Ty N)} {τ : Ty N} {st st' : St N} {ctx : Ctx} {d : Dest} {ss : List L.Stmt}
    {l : Layout} {S : Nat → Prop} {out : Out} {val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)}
    (h : StmtResO W₀ R C prog st ctx [] S d ss st' l out val) : StmtRes W₀ R C prog st ctx S d ss st' l val := by
  refine ⟨h.1, fun env v hv => ?_⟩
  obtain ⟨Nb, hrun⟩ := h.2 env v hv
  refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
  have := hrun fr s₀ hc (OwnInv_nil W₀ R C hW hc) hfree
  cases d with
  | ret => obtain ⟨s₁, ws, h₁, hm, ht, hq, -⟩ := this; exact ⟨s₁, ws, h₁, hm.mono fun x hx => OwnBlock_nil _ x hx, ht, hq⟩
  | locals ls => obtain ⟨s₁, h₁, hm, ht, hout, hq, -⟩ := this; exact ⟨s₁, h₁, hm.mono fun x hx => OwnBlock_nil _ x hx, ht, hout, hq⟩
  | discard => obtain ⟨s₁, h₁, hfr⟩ := this; exact ⟨s₁, h₁, hfr.mono_W fun x hx => OwnBlock_nil _ x hx⟩

/-- More live variables -/
theorem StmtRes.mono_lv {Γ : List (Ty N)} {τ : Ty N} {st st' : St N} {ctx : Ctx} {d : Dest} {ss : List L.Stmt}
    {l : Layout} {S S' : Nat → Prop} {val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)}
    (h : StmtRes W₀ R C prog st ctx S d ss st' l val) (hS : ∀ i, S i → S' i) :
    StmtRes W₀ R C prog st ctx S' d ss st' l val := by
  refine ⟨h.1, fun env v hv => ?_⟩
  obtain ⟨Nb, hrun⟩ := h.2 env v hv
  exact ⟨Nb, fun fr s₀ hc hfree => hrun fr s₀ (hc.mono hS) hfree⟩

include hW in
theorem StmtPO.toP {n : Nat} (h : StmtPO (F := F) (G := G) W₀ R C prog summ n) : StmtP (F := F) (G := G) W₀ R C prog summ n :=
  fun st hres hresC ctx hctxb d l hd _ _ _ s hlv hsz hdp hstd hcal ss st' out hs hl =>
    StmtRes.mono_lv W₀ R C prog
      ((h st hres hresC ctx hctxb [] d l hd s hsz hdp hstd hcal ss st' out hs hl).toRes W₀ R C prog hW) hlv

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


omit [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The type of a variable is the entry of its context at its index -/
theorem Var.getElem?_toNat : ∀ {Γ : List (Ty N)} {τ : Ty N} (v : Var N Γ τ), Γ[v.toNat]? = some τ
  | _ :: _, _, .zero => rfl
  | _ :: _, _, .succ v => by simpa [Var.toNat] using Var.getElem?_toNat v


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


omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The variables read are of descriptors without blocks -/
theorem flatVars_mem {Γ : List (Ty N)} {fvs : List Nat} (h : flatVars Γ fvs = true) {τ : Ty N}
    (v : Var N Γ τ) (hv : v.toNat ∈ fvs) : τ.flatB = true := by
  have := List.all_eq_true.mp h _ hv
  rw [Var.getElem?_toNat] at this
  simpa using this


/-! ### The footprints of the variables holding owned locals -/

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem mem_ctxLocals {ctx : Ctx} {xs : List Nat} {la : Nat} :
    la ∈ ctxLocals ctx xs ↔ ∃ i ∈ xs, ∃ ls, ctx[i]? = some ls ∧ la ∈ ls := by
  simp only [ctxLocals, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, hl⟩
    cases h : ctx[i]? with
    | none => rw [h] at hl; simp at hl
    | some ls => rw [h] at hl; exact ⟨i, hi, ls, h, hl⟩
  · rintro ⟨i, hi, ls, hls, hl⟩
    exact ⟨i, hi, by rw [hls]; exact hl⟩

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The footprint of a variable: its residual footprint and the blocks of its owned locals -/
theorem fpW_owned {m : L.Mem} {l : Layout} {ls : List Nat} {loc : Nat → L.Word} (hlen : l.size ≤ ls.length)
    (own : Own) {x : Nat} (hf : fpW m l (ls.map loc) x) :
    fpWO m l (ls.map loc) (ownP own ls) x ∨ ∃ la e', la ∈ ls ∧ (la, e') ∈ own ∧ blockAt (loc la).toNat e' x := by
  rcases (fpW_split m l _ (ownP own ls) x).mp hf with h | h
  · exact Or.inl h
  · rw [ownW_iff l _ _ x (by simpa using hlen)] at h
    obtain ⟨j, e, ⟨la, e', hla, hmem, hle⟩, -, hb⟩ := h
    refine Or.inr ⟨la, e', List.mem_of_getElem? hla, hmem, ?_⟩
    have : (ls.map loc).getD j 0 = loc la := by simp [List.getD_eq_getElem?_getD, hla]
    rw [this] at hb
    have := hb.2
    exact ⟨hb.1, by omega⟩

/-- The words of a live variable at the layout of its type -/
theorem CtxRel.len {resolve : Ty N → Ty N} (hres : resolve = subst R C) {ctx : Ctx} {lv : Nat → Prop}
    {Γ : List (Ty N)} {env : Env N (W₀.instW R C).env Γ} {s : L.St}
    (hc : CtxRel (W₀.instW R C) resolve ctx lv fr env s) {τ : Ty N} (v : Var N Γ τ) {l : Layout} (hv : lv v.toNat)
    (hl : layout resolve τ = .ok l) (hpl : τ.plain) {ls : List Nat} (hls : ctx[v.toNat]? = some ls) :
    l.size ≤ ls.length := by
  obtain ⟨ls', hls', hr⟩ := hc.vars τ v l hv hl
  rw [hls] at hls'; cases hls'
  have := Rep_length (k := maxDepth) (by rw [hres] at hl; exact hl) ((Rep_instW W₀ R C l τ hpl _ _ _).mp hr)
  simp at this; omega

/-- The footprint of a live variable avoids the owned blocks whose locals it does not hold -/
theorem OwnInv.fpW_avoid {resolve : Ty N → Ty N} (hres : resolve = subst R C) {ctx : Ctx} {own : Own}
    {lv : Nat → Prop} {Γ : List (Ty N)} {env : Env N (W₀.instW R C).env Γ} {s : L.St}
    (h : OwnInv W₀ R C resolve ctx own lv env s) (hc : CtxRel (W₀.instW R C) resolve ctx lv fr env s)
    {τ : Ty N} (v : Var N Γ τ) {l : Layout} (hv : lv v.toNat) (hl : layout resolve τ = .ok l) (hpl : τ.plain)
    {ls : List Nat} (hls : ctx[v.toNat]? = some ls) {D : Own} (hD : ∀ p ∈ D, p ∈ own ∧ p.1 ∉ ls) {x : Nat}
    (hx : OwnBlock D s x) : ¬ fpW s.mem l (ls.map s.loc) x := by
  intro hf
  obtain ⟨p, hp, hb⟩ := hx
  obtain ⟨ls', hls', hres', -⟩ := h.2.2.2 τ v l hv hl
  rw [hls] at hls'; cases hls'
  rcases fpW_owned (CtxRel.len W₀ R C hres hc v hv hl hpl hls) own hf with hO | ⟨la, e', hla, hmem, hb'⟩
  · exact hres' hpl x hO ⟨p, (hD p hp).1, hb⟩
  · have hne : la ≠ p.1 := fun he => (hD p hp).2 (he ▸ hla)
    exact h.2.2.1 (la, e') hmem p (hD p hp).1 hne x hb' hb

/-- Fewer owned locals (a filter of them) -/
theorem OwnInv.filter {resolve : Ty N → Ty N} (hres : resolve = subst R C) {ctx : Ctx} {own : Own}
    {lv : Nat → Prop} {Γ : List (Ty N)} {env : Env N (W₀.instW R C).env Γ} {s : L.St}
    (h : OwnInv W₀ R C resolve ctx own lv env s) (hc : CtxRel (W₀.instW R C) resolve ctx lv fr env s)
    (q : Nat × Nat → Bool) : OwnInv W₀ R C resolve ctx (own.filter q) lv env s := by
  obtain ⟨hnd, hent, hdis, hvars⟩ := h
  have hsub : ∀ p ∈ own.filter q, p ∈ own := fun p hp => (List.mem_filter.mp hp).1
  refine ⟨((List.filter_sublist).map Prod.fst).nodup hnd, fun p hp => hent p (hsub p hp),
    fun p hp p' hp' => hdis p (hsub p hp) p' (hsub p' hp'), fun τ v l hv hl => ?_⟩
  obtain ⟨ls, hls, hpl, hnpl⟩ := hvars τ v l hv hl
  refine ⟨ls, hls, fun hp x hx hob => ?_, fun hnp => ?_⟩
  · rcases fpWO_mono s.mem l _ x hx (P' := ownP own ls) with hO | hW'
    · exact hpl hp x hO (OwnBlock.sub hsub hob)
    · rw [ownW_iff l _ _ x (by simpa using CtxRel.len W₀ R C hres hc v hv hl hp hls)] at hW'
      obtain ⟨j, e, ⟨⟨la, e', hla, hmem, hle⟩, hnot⟩, -, hb⟩ := hW'
      have hloc : (ls.map s.loc).getD j 0 = s.loc la := by simp [List.getD_eq_getElem?_getD, hla]
      rw [hloc] at hb
      obtain ⟨p', hp', hb'⟩ := hob
      by_cases hpe : p'.1 = la
      · have := own_eq_of_fst hnd (hsub p' hp') hmem hpe
        subst this
        exact hnot ⟨_, _, hla, hp', hle⟩
      · have := hb.2
        exact hdis (la, e') hmem p' (hsub p' hp') (Ne.symm hpe) x ⟨hb.1, by dsimp only; omega⟩ hb'
  · obtain ⟨S, hfp, hb, hav⟩ := hnpl hnp
    exact ⟨S, hfp, hb, fun x hx hob => hav x hx (OwnBlock.sub hsub hob)⟩

/-- Another frame, which the footprints of the live variables avoid -/
theorem CtxRel.reframe {W : WEnv N} {resolve : Ty N → Ty N} {ctx : Ctx} {lv : Nat → Prop} {Γ : List (Ty N)}
    {env : Env N W.env Γ} {s : L.St} (h : CtxRel W resolve ctx lv fr env s) (F : Nat → Prop)
    (hF : ∀ a, F a → a < top s.mem)
    (hav : ∀ (τ : Ty N) (v : Var N Γ τ) (l : Layout), lv v.toNat → layout resolve τ = .ok l → τ.plain →
      ∀ ls, ctx[v.toNat]? = some ls → ∀ a, F a → ¬ fpW s.mem l (ls.map s.loc) a) :
    CtxRel W resolve ctx lv F env s :=
  ⟨h.ok, h.vars, hF, fun τ v l hv hl hpl ls hls => ⟨(h.fp τ v l hv hl hpl ls hls).1, hav τ v l hv hl hpl ls hls⟩⟩

/-- The frame of a value which does not read the owned locals `D` (none of its live variables
holds them): their blocks too -/
theorem CtxRel.keep {resolve : Ty N → Ty N} (hres : resolve = subst R C) {ctx : Ctx} {own : Own}
    {lv : Nat → Prop} {Γ : List (Ty N)} {env : Env N (W₀.instW R C).env Γ} {s : L.St}
    (hc : CtxRel (W₀.instW R C) resolve ctx lv fr env s) (hown : OwnInv W₀ R C resolve ctx own lv env s)
    (D : Own) (hD : ∀ p ∈ D, p ∈ own ∧ ∀ (τ : Ty N) (v : Var N Γ τ) (ls : List Nat), lv v.toNat →
      ctx[v.toNat]? = some ls → p.1 ∉ ls) :
    CtxRel (W₀.instW R C) resolve ctx lv (fun a => fr a ∨ OwnBlock D s a) env s := by
  refine hc.reframe _ (fun a ha => ha.elim (hc.below a) fun hb => hown.below W₀ R C (OwnBlock.sub
    (fun p hp => (hD p hp).1) hb)) fun τ v l hv hl hpl ls hls a ha hf => ?_
  rcases ha with ha | ha
  · exact (hc.fp τ v l hv hl hpl ls hls).2 a ha hf
  · exact OwnInv.fpW_avoid W₀ R C hres hown hc v hv hl hpl hls
      (fun p hp => ⟨(hD p hp).1, (hD p hp).2 τ v ls hv hls⟩) ha hf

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

/-- The context relation after writes into owned blocks which no live variable holds -/
theorem CtxRel.extW {resolve : Ty N → Ty N} (hres : resolve = subst R C) {ctx : Ctx} {own : Own}
    {lv : Nat → Prop} {Γ : List (Ty N)} {env : Env N (W₀.instW R C).env Γ} {s₀ s₂ : L.St}
    (hc : CtxRel (W₀.instW R C) resolve ctx lv fr env s₀) (hown : OwnInv W₀ R C resolve ctx own lv env s₀)
    {D : Own} (hD : ∀ p ∈ D, p ∈ own ∧ ∀ (τ : Ty N) (v : Var N Γ τ) (ls : List Nat), lv v.toNat →
      ctx[v.toNat]? = some ls → p.1 ∉ ls)
    (hm : MemExtW (OwnBlock D s₀) s₀.mem s₂.mem) (hloc : ∀ ls ∈ ctx, ∀ y ∈ ls, s₂.loc y = s₀.loc y) :
    CtxRel (W₀.instW R C) resolve ctx lv fr env s₂ := by
  have hmapl : ∀ (ls : List Nat), ls ∈ ctx → ls.map s₂.loc = ls.map s₀.loc := fun ls hls =>
    List.map_congr_left fun y hy => hloc ls hls y hy
  have havw : ∀ (τ : Ty N) (v : Var N Γ τ) (l : Layout), lv v.toNat → layout resolve τ = .ok l → τ.plain →
      ∀ ls, ctx[v.toNat]? = some ls → ∀ a, OwnBlock D s₀ a → ¬ fpW s₀.mem l (ls.map s₀.loc) a :=
    fun τ v l hv hl hpl ls hls a ha => OwnInv.fpW_avoid W₀ R C hres hown hc v hv hl hpl hls
      (fun p hp => ⟨(hD p hp).1, (hD p hp).2 τ v ls hv hls⟩) ha
  refine ⟨hm.ok, fun τ v l hv hl => ?_, fun a ha => Nat.lt_of_lt_of_le (hc.below a ha) hm.le_top,
    fun τ v l hv hl hpl ls hls => ?_⟩
  · obtain ⟨ls, hls, hr⟩ := hc.vars τ v l hv hl
    refine ⟨ls, hls, ?_⟩
    rw [hmapl ls (List.mem_of_getElem? hls)]
    by_cases hpl : τ.plain
    · exact ((hc.fp τ v l hv hl hpl ls hls).1.2 _ _ hm (havw τ v l hv hl hpl ls hls)).1
    · obtain ⟨ls', hls', -, hnpl⟩ := hown.2.2.2 τ v l hv hl
      rw [hls] at hls'; cases hls'
      obtain ⟨S, hfp, -, hav⟩ := hnpl hpl
      exact hfp _ _ hm fun a ha hs => hav a hs (OwnBlock.sub (fun p hp => (hD p hp).1) ha)
  · rw [hmapl ls (List.mem_of_getElem? hls)]
    obtain ⟨hfp, hav⟩ := hc.fp τ v l hv hl hpl ls hls
    have hs := (hfp.2 _ _ hm (havw τ v l hv hl hpl ls hls)).2
    exact ⟨hfp.stable hm (havw τ v l hv hl hpl ls hls), fun a ha hf => hav a ha ((hs a).mp hf)⟩


/-! ### The owned locals past a binding -/

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem mem_unread {own : Own} {ctx : Ctx} {xs : List Nat} {p : Nat × Nat} :
    p ∈ own.unread ctx xs ↔ p ∈ own ∧ p.1 ∉ ctxLocals ctx xs := by
  simp [Own.unread, List.mem_filter]

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem mem_kept {own : Own} {ctx : Ctx} {live fvs : List Nat} {lα : Layout} {p : Nat × Nat} :
    p ∈ own.kept ctx live fvs lα ↔
      p ∈ own ∧ p.1 ∈ ctxLocals ctx live ∧ (noBlockL lα = true ∨ p.1 ∉ ctxLocals ctx fvs) := by
  simp [Own.kept, List.mem_filter]

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem mem_bound {vs : List (List Nat)} {lα : Layout} {ls : List Nat} {out : Out} {p : Nat × Nat} :
    p ∈ Own.bound vs lα ls out ↔ ∃ j, (j, p.2) ∈ staticBlocks lα ∧
      (∃ q ∈ out, q.1 = j ∧ p.2 ≤ q.2) ∧ ls[j]? = some p.1 ∧ ∃ l' ∈ vs, p.1 ∈ l' := by
  unfold Own.bound
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨⟨j, e⟩, hj, hf⟩
    split at hf
    · rename_i hany
      simp only [Option.bind_eq_some_iff] at hf
      obtain ⟨l, hl, hf⟩ := hf
      split at hf
      · rename_i hvs
        simp only [Option.some.injEq] at hf
        subst hf
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hany
        simp only [List.any_eq_true, List.contains_iff_mem] at hvs
        obtain ⟨q, hq, hq1, hq2⟩ := hany
        exact ⟨j, hj, ⟨q, hq, hq1, hq2⟩, hl, hvs⟩
      · cases hf
    · cases hf
  · rintro ⟨j, hj, ⟨q, hq, hq1, hq2⟩, hl, hvs⟩
    refine ⟨(j, p.2), hj, ?_⟩
    have hany : (out.any fun q => q.1 == j && decide (p.2 ≤ q.2)) = true := by
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨q, hq, hq1, hq2⟩
    have hvs' : (vs.any fun l' => l'.contains p.1) = true := by
      simp only [List.any_eq_true, List.contains_iff_mem]; exact hvs
    simp only [hany, ↓reduceIte, hl, Option.bind_some, hvs']

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem nodup_getElem?_inj : ∀ {ls : List Nat}, ls.Nodup → ∀ {i j a : Nat}, ls[i]? = some a → ls[j]? = some a → i = j
  | [], _, _, _, _, hi, _ => by simp at hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | b :: ls, h, 0, j + 1, a, hi, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact absurd (List.mem_of_getElem? (by simpa using hj)) (List.nodup_cons.mp h).1
  | b :: ls, h, i + 1, 0, a, hi, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    exact absurd (List.mem_of_getElem? (by simpa using hi)) (List.nodup_cons.mp h).1
  | b :: ls, h, i + 1, j + 1, a, hi, hj => by
    simp only [List.getElem?_cons_succ] at hi hj
    rw [nodup_getElem?_inj (List.nodup_cons.mp h).2 hi hj]

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The locals the variables of a pattern get from the owned positions of its value are
distinct -/
theorem bound_nodup {vs : List (List Nat)} {lα : Layout} {ls : List Nat} {out : Out} (hls : ls.Nodup) :
    ((Own.bound vs lα ls out).map Prod.fst).Nodup := by
  have key : ∀ (c : Nat × Nat → Bool) (ps : List (Nat × Nat)), (ps.map Prod.fst).Nodup →
      ((ps.filterMap fun p => if c p then (ls[p.1]?).bind fun l => if vs.any (·.contains l) then some (l, p.2)
        else none else none).map Prod.fst).Nodup := by
    intro c ps hps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons, List.nodup_cons] at hps
      rw [List.filterMap_cons]
      split
      · exact ih hps.2
      · rename_i b hb
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hps.2⟩
        split at hb
        · simp only [Option.bind_eq_some_iff] at hb
          obtain ⟨l, hl, hb⟩ := hb
          split at hb
          · simp only [Option.some.injEq] at hb
            subst hb
            simp only [List.mem_map, List.mem_filterMap] at hm
            obtain ⟨⟨l', e'⟩, ⟨p', hp', hf⟩, hl'⟩ := hm
            split at hf
            · simp only [Option.bind_eq_some_iff] at hf
              obtain ⟨l'', hl'', hf⟩ := hf
              split at hf
              · simp only [Option.some.injEq, Prod.mk.injEq] at hf
                obtain ⟨rfl, rfl⟩ := hf
                simp only at hl'
                subst hl'
                have := nodup_getElem?_inj hls hl hl''
                exact hps.1 (List.mem_map.mpr ⟨p', hp', this.symm⟩)
              · cases hf
            · cases hf
          · cases hb
        · cases hb
  unfold Own.bound
  exact key _ _ (staticBlocks_nodup lα)

/-- A variable first -/
theorem OwnVars_cons {resolve : Ty N → Ty N} {ctx : Ctx} {own : Own} {lv : Nat → Prop} {Γ : List (Ty N)}
    {τ : Ty N} {env : Env N (W₀.instW R C).env Γ} {s : L.St} (ls : List Nat) (x : τ.denote (W₀.instW R C).env)
    (hx : ∀ l, layout resolve τ = .ok l →
      (τ.plain → ∀ y, fpWO s.mem l (ls.map s.loc) (ownP own ls) y → ¬ OwnBlock own s y) ∧
      (¬ τ.plain → ∃ S, Fp (W₀.instW R C) s.mem l τ x (ls.map s.loc) S ∧ (∀ y, S y → y < top s.mem) ∧
        ∀ y, S y → ¬ OwnBlock own s y))
    (h : OwnVars W₀ R C resolve ctx own lv env s) :
    OwnVars W₀ R C resolve (ls :: ctx) own (liveExt 1 lv) (x ::ₑ env) s := by
  intro τ' v l hv hl
  cases v with
  | zero => exact ⟨ls, rfl, hx l hl⟩
  | succ v =>
    obtain ⟨ls', hls', h1, h2⟩ := h τ' v l (by simpa [liveExt, Var.toNat] using hv) hl
    exact ⟨ls', by simpa [Var.toNat] using hls', h1, h2⟩

/-- The variables bound before (all live), then the context -/
theorem OwnVars_append {resolve : Ty N → Ty N} {own : Own} {lv : Nat → Prop} {s : L.St} :
    ∀ {Δ₁ Δ₂ : List (Ty N)} (vs₁ vs₂ : Ctx) (env₁ : Env N (W₀.instW R C).env Δ₁) (env₂ : Env N (W₀.instW R C).env Δ₂),
      vs₁.length = Δ₁.length → OwnVars W₀ R C resolve vs₁ own (fun _ => True) env₁ s →
      OwnVars W₀ R C resolve vs₂ own lv env₂ s →
      OwnVars W₀ R C resolve (vs₁ ++ vs₂) own (liveExt Δ₁.length lv) (env₁.append env₂) s
  | _, _, [], vs₂, .nil, env₂, _, _, h₂ => h₂.mono W₀ R C fun i hi => by simpa [liveExt] using hi
  | _, _, _ :: _, _, .nil, _, h, _, _ => by simp at h
  | _, _, [], _, .cons _ _, _, h, _, _ => by simp at h
  | _, _, ls :: vs₁, vs₂, .cons x env₁, env₂, hlen, h₁, h₂ => by
    simp only [List.cons_append, Env.append]
    have h₁' : OwnVars W₀ R C resolve vs₁ own (fun _ => True) env₁ s := fun τ v l _ hl => by
      obtain ⟨ls', hls', h1, h2⟩ := h₁ τ (.succ v) l trivial hl
      exact ⟨ls', by simpa [Var.toNat] using hls', h1, h2⟩
    refine (OwnVars_cons W₀ R C ls x (fun l hl => ?_)
      (OwnVars_append vs₁ vs₂ env₁ env₂ (by simpa using hlen) h₁' h₂)).mono W₀ R C (liveExt_succ _ lv)
    obtain ⟨ls', hls', h1, h2⟩ := h₁ _ .zero l trivial hl
    simp only [Var.toNat, List.getElem?_cons_zero, Option.some.injEq] at hls'
    subst hls'
    exact ⟨h1, h2⟩

/-- Variables of plain descriptors whose footprints avoid the owned blocks (a frame) -/
theorem OwnVars_of_frame {resolve : Ty N → Ty N} {ctx : Ctx} {own : Own} {lv : Nat → Prop} {Γ : List (Ty N)}
    {env : Env N (W₀.instW R C).env Γ} {s : L.St}
    (hc : CtxRel (W₀.instW R C) resolve ctx lv (OwnBlock own s) env s)
    (hpl : ∀ (τ : Ty N) (v : Var N Γ τ), lv v.toNat → τ.plain) : OwnVars W₀ R C resolve ctx own lv env s := by
  intro τ v l hv hl
  obtain ⟨ls, hls, -⟩ := hc.vars τ v l hv hl
  exact ⟨ls, hls, fun hp y hy hob => (hc.fp τ v l hv hl hp ls hls).2 y hob (fpWO_fpW hy),
    fun hnp => absurd (hpl τ v hv) hnp⟩


omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem drop_take_take {α : Type} (ls : List α) {o n k : Nat} (h : o + k ≤ n) :
    ((ls.take n).drop o).take k = (ls.drop o).take k := by
  rw [List.drop_take, List.take_take]
  congr 1; omega

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The variables of a pattern bound over the locals of a value (of layout `lα`) get the
locals at a component of the value, through tuples (`PosSub`) -/
theorem bindPat_pos {st : St N} (hres : st.resolve = subst R C) :
    (∀ {α : Ty N} {Δ : List (Ty N)} (p : Pat N α Δ) (ls : List Nat) (vs : List (List Nat)),
      bindPat st.resolve p ls = .ok vs → ∀ (lα : Layout), layout st.resolve α = .ok lα → ls.length = lα.size →
      ∀ (k : Nat) (τ : Ty N) (ly : Layout), Δ[k]? = some τ → layout st.resolve τ = .ok ly →
        ∃ o, vs[k]? = some ((ls.drop o).take ly.size) ∧ PosSub ly lα o) ∧
    (∀ {tys Δ : List (Ty N)} (ps : Pats N tys Δ) (ls : List Nat) (vs : List (List Nat)),
      bindPats st.resolve tys ps ls = .ok vs → ∀ (lss : List Layout),
      layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok lss → ls.length = Layout.sizes lss →
      ∀ (k : Nat) (τ : Ty N) (ly : Layout), Δ[k]? = some τ → layout st.resolve τ = .ok ly →
        ∃ o, vs[k]? = some ((ls.drop o).take ly.size) ∧ PosSub ly (.tuple lss) o) := by
  have hvar : ∀ {τ' : Ty N} (ls : List Nat) (vs : List (List Nat)),
      bindPat st.resolve (Pat.var (τ := τ')) ls = .ok vs → ∀ (lα : Layout), layout st.resolve τ' = .ok lα →
      ls.length = lα.size → ∀ (k : Nat) (τ : Ty N) (ly : Layout), [τ'][k]? = some τ → layout st.resolve τ = .ok ly →
        ∃ o, vs[k]? = some ((ls.drop o).take ly.size) ∧ PosSub ly lα o := by
    intro τ' ls vs h lα hlα hlen k τ ly hk hly
    simp only [bindPat, Pure.pure, Except.pure] at h
    cases h
    cases k with
    | succ k => simp at hk
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      rw [hlα] at hly
      cases hly
      exact ⟨0, by rw [List.drop_zero, List.take_of_length_le (by omega)]; rfl, PosSub.refl _⟩
  have hignore : ∀ {τ' : Ty N} (ls : List Nat) (vs : List (List Nat)),
      bindPat st.resolve (Pat.ignore (τ := τ')) ls = .ok vs → ∀ (lα : Layout), layout st.resolve τ' = .ok lα →
      ls.length = lα.size → ∀ (k : Nat) (τ : Ty N) (ly : Layout), ([] : List (Ty N))[k]? = some τ →
        layout st.resolve τ = .ok ly → ∃ o, vs[k]? = some ((ls.drop o).take ly.size) ∧ PosSub ly lα o := by
    intro τ' ls vs _ lα _ _ k τ ly hk _
    simp at hk
  have htuple : ∀ {tys Δ : List (Ty N)} (ps : Pats N tys Δ),
      (∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve tys ps ls = .ok vs → ∀ (lss : List Layout),
        layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok lss → ls.length = Layout.sizes lss →
        ∀ (k : Nat) (τ : Ty N) (ly : Layout), Δ[k]? = some τ → layout st.resolve τ = .ok ly →
          ∃ o, vs[k]? = some ((ls.drop o).take ly.size) ∧ PosSub ly (.tuple lss) o) →
      ∀ (ls : List Nat) (vs : List (List Nat)), bindPat st.resolve (Pat.tuple ps) ls = .ok vs →
      ∀ (lα : Layout), layout st.resolve (.tuple tys) = .ok lα → ls.length = lα.size →
      ∀ (k : Nat) (τ : Ty N) (ly : Layout), Δ[k]? = some τ → layout st.resolve τ = .ok ly →
        ∃ o, vs[k]? = some ((ls.drop o).take ly.size) ∧ PosSub ly lα o := by
    intro tys Δ ps ih ls vs h lα hlα hlen k τ ly hk hly
    rw [layout_eq R C st hres] at hlα
    simp only [subst] at hlα
    obtain ⟨lss, rfl, hlss⟩ := layoutAt_tuple _ _ _ hlα
    simp only [bindPat] at h
    exact ih ls vs h lss hlss (by rw [hlen]; rfl) k τ ly hk hly
  have hnil : ∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve [] Pats.nil ls = .ok vs →
      ∀ (lss : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C []) = .ok lss →
      ls.length = Layout.sizes lss → ∀ (k : Nat) (τ : Ty N) (ly : Layout), ([] : List (Ty N))[k]? = some τ →
        layout st.resolve τ = .ok ly → ∃ o, vs[k]? = some ((ls.drop o).take ly.size) ∧ PosSub ly (.tuple lss) o := by
    intro ls vs _ lss _ _ k τ ly hk _
    simp at hk
  have hcons : ∀ {τ' : Ty N} {tys Δ₁ Δ₂ : List (Ty N)} (p : Pat N τ' Δ₁) (ps : Pats N tys Δ₂),
      (∀ (ls : List Nat) (vs : List (List Nat)), bindPat st.resolve p ls = .ok vs → ∀ (lα : Layout),
        layout st.resolve τ' = .ok lα → ls.length = lα.size →
        ∀ (k : Nat) (τ : Ty N) (ly : Layout), Δ₁[k]? = some τ → layout st.resolve τ = .ok ly →
          ∃ o, vs[k]? = some ((ls.drop o).take ly.size) ∧ PosSub ly lα o) →
      (∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve tys ps ls = .ok vs → ∀ (lss : List Layout),
        layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok lss → ls.length = Layout.sizes lss →
        ∀ (k : Nat) (τ : Ty N) (ly : Layout), Δ₂[k]? = some τ → layout st.resolve τ = .ok ly →
          ∃ o, vs[k]? = some ((ls.drop o).take ly.size) ∧ PosSub ly (.tuple lss) o) →
      ∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve (τ' :: tys) (Pats.cons p ps) ls = .ok vs →
      ∀ (lss : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C (τ' :: tys)) = .ok lss →
      ls.length = Layout.sizes lss → ∀ (k : Nat) (τ : Ty N) (ly : Layout), (Δ₁ ++ Δ₂)[k]? = some τ →
        layout st.resolve τ = .ok ly → ∃ o, vs[k]? = some ((ls.drop o).take ly.size) ∧ PosSub ly (.tuple lss) o := by
    intro τ' tys Δ₁ Δ₂ p ps ihp ihps ls vs h lss hlss hlen k τ ly hk hly
    simp only [substs] at hlss
    obtain ⟨l, lss', rfl, hl, hlss'⟩ := layoutsAt_cons _ _ _ _ hlss
    have hlen' : ls.length = l.size + Layout.sizes lss' := hlen
    simp only [bindPats, Bind.bind, Except.bind] at h
    split at h
    · cases h
    · rename_i n hn
      obtain ⟨l', hl', rfl⟩ := slots_ok st.resolve τ' n hn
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
          have hal := (bindPat_length st.resolve).1 p _ _ ha
          by_cases hkl : k < Δ₁.length
          · rw [List.getElem?_append_left hkl] at hk
            obtain ⟨o, hok, hps⟩ := ihp _ _ ha l hl' (by simp only [List.length_take]; omega) k τ ly hk hly
            refine ⟨o, ?_, by simpa using PosSub.trans hps (PosSub.head l lss')⟩
            rw [List.getElem?_append_left (by omega), hok, drop_take_take _ hps.1]
          · rw [List.getElem?_append_right (by omega)] at hk
            obtain ⟨o, hok, hps⟩ := ihps _ _ hb lss' hlss' (by simp only [List.length_drop]; omega)
              (k - Δ₁.length) τ ly hk hly
            refine ⟨l.size + o, ?_, PosSub.trans hps (PosSub.tail l lss')⟩
            rw [List.getElem?_append_right (by omega), hal, hok, List.drop_drop]
  refine ⟨fun {α Δ} p => ?_, fun {tys Δ} ps => ?_⟩
  · exact @Pat.rec N (fun α Δ p => ∀ (ls : List Nat) (vs : List (List Nat)), bindPat st.resolve p ls = .ok vs →
        ∀ (lα : Layout), layout st.resolve α = .ok lα → ls.length = lα.size →
        ∀ (k : Nat) (τ : Ty N) (ly : Layout), Δ[k]? = some τ → layout st.resolve τ = .ok ly →
          ∃ o, vs[k]? = some ((ls.drop o).take ly.size) ∧ PosSub ly lα o)
      (fun tys Δ ps => ∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve tys ps ls = .ok vs →
        ∀ (lss : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok lss →
        ls.length = Layout.sizes lss → ∀ (k : Nat) (τ : Ty N) (ly : Layout), Δ[k]? = some τ →
          layout st.resolve τ = .ok ly → ∃ o, vs[k]? = some ((ls.drop o).take ly.size) ∧ PosSub ly (.tuple lss) o)
      (fun {τ} => hvar) (fun {τ} => hignore) (fun ps ih => htuple ps ih) hnil
      (fun p ps ihp ihps => hcons p ps ihp ihps) α Δ p
  · exact @Pats.rec N (fun α Δ p => ∀ (ls : List Nat) (vs : List (List Nat)), bindPat st.resolve p ls = .ok vs →
        ∀ (lα : Layout), layout st.resolve α = .ok lα → ls.length = lα.size →
        ∀ (k : Nat) (τ : Ty N) (ly : Layout), Δ[k]? = some τ → layout st.resolve τ = .ok ly →
          ∃ o, vs[k]? = some ((ls.drop o).take ly.size) ∧ PosSub ly lα o)
      (fun tys Δ ps => ∀ (ls : List Nat) (vs : List (List Nat)), bindPats st.resolve tys ps ls = .ok vs →
        ∀ (lss : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok lss →
        ls.length = Layout.sizes lss → ∀ (k : Nat) (τ : Ty N) (ly : Layout), Δ[k]? = some τ →
          layout st.resolve τ = .ok ly → ∃ o, vs[k]? = some ((ls.drop o).take ly.size) ∧ PosSub ly (.tuple lss) o)
      (fun {τ} => hvar) (fun {τ} => hignore) (fun ps ih => htuple ps ih) hnil
      (fun p ps ihp ihps => hcons p ps ihp ihps) tys Δ ps

set_option maxHeartbeats 4000000 in
include hW in
/-- The continuation of a binding (phase L.5d G3.2), whose value is in the locals `stl`: from
a state related on the live variables of the binding (`lv`, those of `live` among them) to
the owned locals `own`, a run writing below the old top only the owned blocks the
continuation does not read, and a value which avoids the owned blocks passed on and owns
`out`: the context relation on the live variables of the continuation, its owned locals
(`bindOwn`), owned in the state before or fresh -/
theorem bind_cont {st : St N} (hres : st.resolve = subst R C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next)
    {own : Own} {Γ Δ : List (Ty N)} {α : Ty N} (p : Pat N α Δ) (stl : List Nat) {vs : List (List Nat)}
    (hvs : bindPat st.resolve p stl = .ok vs) (hpα : α.plain) {lα : Layout} (hlα : layout st.resolve α = .ok lα)
    (hstl : stl.length = lα.size) (hnd : stl.Nodup) (hfresh : ∀ x ∈ stl, st.next ≤ x)
    {lv lvk : Nat → Prop} (live fvs : List Nat) (hlive : ∀ i ∈ live, lv i)
    (hlvk : ∀ i, lvk i → liveExt Δ.length (· ∈ live) i) (out : Out)
    {env : Env N (W₀.instW R C).env Γ} (x : α.denote (W₀.instW R C).env) {s₀ s₂ : L.St}
    (hc : CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀) (hown : OwnInv W₀ R C st.resolve ctx own lv env s₀)
    (hm : MemExtW (OwnBlock (own.unread ctx live) s₀) s₀.mem s₂.mem)
    (hloc : ∀ ls ∈ ctx, ∀ y ∈ ls, s₂.loc y = s₀.loc y)
    (hx : RepF (W₀.instW R C) fr s₂.mem lα α x (stl.map s₂.loc))
    (hxk : ∀ a, OwnBlock (own.kept ctx live fvs lα) s₀ a → ¬ fpW s₂.mem lα (stl.map s₂.loc) a)
    (hxo : OutOK (own.unread ctx live) s₀ s₂.mem lα (stl.map s₂.loc) out) :
    CtxRel (W₀.instW R C) st.resolve (vs ++ ctx) lvk fr ((p.bindEnv x).append env) s₂ ∧
    OwnInv W₀ R C st.resolve (vs ++ ctx) (bindOwn own ctx live fvs vs lα stl out) lvk
      ((p.bindEnv x).append env) s₂ ∧
    ∀ y, OwnBlock (bindOwn own ctx live fvs vs lα stl out) s₂ y → OwnBlock own s₀ y ∨ top s₀.mem ≤ y := by
  have hvsl := (bindPat_length st.resolve).1 p stl vs hvs
  obtain ⟨hnd₀, hent₀, hdis₀, hvars₀⟩ := hown
  have hown₀ : OwnInv W₀ R C st.resolve ctx own lv env s₀ := ⟨hnd₀, hent₀, hdis₀, hvars₀⟩
  -- the owned locals are locals of the context: below `st.next`, unchanged
  have hown_lt : ∀ q ∈ own, q.1 < st.next := fun q hq => by
    obtain ⟨⟨ls, hls, hq'⟩, -⟩ := hent₀ q hq
    exact hctxb ls hls q.1 hq'
  have hown_loc : ∀ q ∈ own, s₂.loc q.1 = s₀.loc q.1 := fun q hq => by
    obtain ⟨⟨ls, hls, hq'⟩, -⟩ := hent₀ q hq
    exact hloc ls hls q.1 hq'
  have hkept_own : ∀ q ∈ own.kept ctx live fvs lα, q ∈ own := fun q hq => (mem_kept.mp hq).1
  have hkb : ∀ a, OwnBlock (own.kept ctx live fvs lα) s₂ a ↔ OwnBlock (own.kept ctx live fvs lα) s₀ a :=
    OwnBlock_ext (fun q hq => hown_loc q (hkept_own q hq))
  -- the old live variables hold no owned local of the bound statement
  have hD : ∀ q ∈ own.unread ctx live, q ∈ own ∧ ∀ (τ : Ty N) (v : Var N Γ τ) (ls : List Nat),
      (· ∈ live) v.toNat → ctx[v.toNat]? = some ls → q.1 ∉ ls := fun q hq => by
    obtain ⟨hq, hnl⟩ := mem_unread.mp hq
    exact ⟨hq, fun τ v ls hv hls hql => hnl (mem_ctxLocals.mpr ⟨_, hv, ls, hls, hql⟩)⟩
  have hc' := hc.mono hlive
  have hown' := hown₀.mono W₀ R C hlive
  have hc₂ : CtxRel (W₀.instW R C) st.resolve ctx (· ∈ live) fr env s₂ :=
    CtxRel.extW W₀ R C hres hc' hown' hD hm hloc
  -- the words of the value
  have hws_len : (stl.map s₂.loc).length = lα.size := by rw [List.length_map, hstl]
  have hgetD : ∀ j la, stl[j]? = some la → (stl.map s₂.loc).getD j 0 = s₂.loc la := fun j la h => by
    simp [List.getD_eq_getElem?_getD, h]
  -- the owned blocks of the value: owned by the bound statement, or fresh
  have hval : ∀ a, ownW lα (stl.map s₂.loc) (outP out) a → a < top s₂.mem ∧
      ((∃ q ∈ own, q.1 ∉ ctxLocals ctx live ∧ blockAt (s₀.loc q.1).toNat q.2 a) ∨ top s₀.mem ≤ a) := by
    intro a ha
    obtain ⟨h1, h2⟩ := hxo.1 a ha
    refine ⟨h1, h2.imp (fun ⟨q, hq, hb⟩ => ⟨q, (mem_unread.mp hq).1, (mem_unread.mp hq).2, hb⟩) id⟩
  -- the static blocks owned by the variable
  have hnewb : ∀ q ∈ Own.bound vs lα stl out, ∃ j, (j, q.2) ∈ staticBlocks lα ∧ stl[j]? = some q.1 ∧
      outP out j q.2 ∧ ∀ a, blockAt (s₂.loc q.1).toNat q.2 a → ownW lα (stl.map s₂.loc) (outP out) a := by
    intro q hq
    obtain ⟨j, hj, ⟨q', hq', hq1, hq2⟩, hl, -⟩ := mem_bound.mp hq
    have hop : outP out j q.2 := ⟨q'.2, by rw [← hq1]; exact hq', hq2⟩
    refine ⟨j, hj, hl, hop, fun a hb => ?_⟩
    rw [ownW_iff lα _ _ a (by omega)]
    exact ⟨j, q.2, hop, staticBlocks_ownAt lα j q.2 hj _, by rw [hgetD j q.1 hl]; exact hb⟩
  have hnew_stl : ∀ q ∈ Own.bound vs lα stl out, q.1 ∈ stl := fun q hq => by
    obtain ⟨j, -, hl, -⟩ := hnewb q hq
    exact List.mem_of_getElem? hl
  have hkept_ctx : ∀ q ∈ own.kept ctx live fvs lα, q.1 < st.next := fun q hq => hown_lt q (hkept_own q hq)
  -- the owned blocks of the continuation: owned before, or fresh
  have hwrite : ∀ y, OwnBlock (bindOwn own ctx live fvs vs lα stl out) s₂ y → OwnBlock own s₀ y ∨ top s₀.mem ≤ y := by
    rintro y ⟨q, hq, hb⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl ⟨q, hkept_own q hq, by rw [← hown_loc q (hkept_own q hq)]; exact hb⟩
    · obtain ⟨j, -, -, -, hw⟩ := hnewb q hq
      rcases (hval y (hw y hb)).2 with ⟨q', hq', -, hb'⟩ | h
      · exact Or.inl ⟨q', hq', hb'⟩
      · exact Or.inr h
  -- the bound variables, at the frame of the owned blocks passed on
  have hFr : RepF (W₀.instW R C) (fun a => fr a ∨ OwnBlock (own.kept ctx live fvs lα) s₂ a) s₂.mem lα α x
      (stl.map s₂.loc) :=
    ⟨hx.1, fun hp => ⟨(hx.2 hp).1, fun a ha hf => ha.elim (fun h => (hx.2 hp).2 a h hf)
      (fun h => hxk a ((hkb a).mp h) hf)⟩⟩
  have hFb : ∀ a, (fr a ∨ OwnBlock (own.kept ctx live fvs lα) s₂ a) → a < top s₂.mem := by
    rintro a (ha | ⟨q, hq, hb⟩)
    · exact Nat.lt_of_lt_of_le (hc.below a ha) hm.le_top
    · rw [hown_loc q (hkept_own q hq)] at hb
      exact Nat.lt_of_lt_of_le ((hent₀ q (hkept_own q hq)).2 a hb) hm.le_top
  have hcb := (bindPat_ctx W₀ R C hres).1 p stl vs hvs hpα lα hlα x s₂ hm.ok hFb hFr
  refine ⟨(CtxRel_append vs ctx _ _ hvsl (hcb.frame fun a h => Or.inl h) hc₂).mono hlvk, ⟨?_, ?_, ?_, ?_⟩, hwrite⟩
  · -- distinct locals
    rw [bindOwn, List.map_append, List.nodup_append]
    refine ⟨((List.filter_sublist).map Prod.fst).nodup hnd₀, bound_nodup hnd, fun a ha b hb hab => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hb
    have h1 := hkept_ctx q hq
    have h2 := hfresh _ (hnew_stl q' hq')
    omega
  · -- the owned blocks: locals of the context, below the top
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨⟨ls, hls, hql⟩, hb⟩ := hent₀ q (hkept_own q hq)
      refine ⟨⟨ls, List.mem_append_right _ hls, hql⟩, fun a ha => ?_⟩
      rw [hown_loc q (hkept_own q hq)] at ha
      exact Nat.lt_of_lt_of_le (hb a ha) hm.le_top
    · obtain ⟨j, -, -, -, hw⟩ := hnewb q hq
      obtain ⟨-, -, -, -, l', hl', hql'⟩ := mem_bound.mp hq
      exact ⟨⟨l', List.mem_append_left _ hl', hql'⟩, fun a ha => (hval a (hw a ha)).1⟩
  · -- pairwise disjoint
    intro q hq q' hq' hne y hb hb'
    rcases List.mem_append.mp hq with hq | hq <;> rcases List.mem_append.mp hq' with hq' | hq'
    · rw [hown_loc q (hkept_own q hq)] at hb; rw [hown_loc q' (hkept_own q' hq')] at hb'
      exact hdis₀ q (hkept_own q hq) q' (hkept_own q' hq') hne y hb hb'
    · obtain ⟨j, -, -, -, hw⟩ := hnewb q' hq'
      rw [hown_loc q (hkept_own q hq)] at hb
      rcases (hval y (hw y hb')).2 with ⟨q'', hq'', hnl, hb''⟩ | htop
      · have hne' : q.1 ≠ q''.1 := fun he => hnl (he ▸ (mem_kept.mp hq).2.1)
        exact hdis₀ q (hkept_own q hq) q'' hq'' hne' y hb hb''
      · have := (hent₀ q (hkept_own q hq)).2 y hb; omega
    · obtain ⟨j, -, -, -, hw⟩ := hnewb q hq
      rw [hown_loc q' (hkept_own q' hq')] at hb'
      rcases (hval y (hw y hb)).2 with ⟨q'', hq'', hnl, hb''⟩ | htop
      · have hne' : q'.1 ≠ q''.1 := fun he => hnl (he ▸ (mem_kept.mp hq').2.1)
        exact hdis₀ q' (hkept_own q' hq') q'' hq'' hne' y hb' hb''
      · have := (hent₀ q' (hkept_own q' hq')).2 y hb'; omega
    · obtain ⟨j, hj, hl, hop, hw⟩ := hnewb q hq
      obtain ⟨j', hj', hl', hop', hw'⟩ := hnewb q' hq'
      have hjj : j ≠ j' := fun he => hne (by rw [he] at hl; rw [hl] at hl'; exact Option.some.inj hl')
      refine hxo.2.1 j q.2 j' q'.2 hop hop' hjj (staticBlocks_ownAt lα j q.2 hj _)
        (staticBlocks_ownAt lα j' q'.2 hj' _) y ?_ ?_
      · rw [hgetD j q.1 hl]; exact hb
      · rw [hgetD j' q'.1 hl']; exact hb'
  · -- the live variables: the bound ones, then those of the context
    refine OwnVars.mono W₀ R C (OwnVars_append W₀ R C vs ctx _ _ hvsl ?_ ?_) hlvk
    · -- the bound variables: at a component of the value (`PosSub`)
      intro τ v l _ hl
      obtain ⟨o, hvk, hps⟩ := (bindPat_pos R C hres).1 p stl vs hvs lα hlα hstl v.toNat τ l
        (Var.getElem?_toNat v) hl
      have hws' : ((stl.drop o).take l.size).map s₂.loc = ((stl.map s₂.loc).drop o).take l.size := by
        rw [List.map_take, List.map_drop]
      have hws'len : (((stl.map s₂.loc).drop o).take l.size).length = l.size := by
        simp only [List.length_take, List.length_drop, hws_len]; have := hps.1; omega
      have hPS := hps.2 _ hws_len
      refine ⟨_, hvk, fun _ y hy hob => ?_, fun hnp => absurd (Var.plainB (Pat.plainB_bound p hpα) v) hnp⟩
      rw [hws'] at hy
      rcases fpWO_mono s₂.mem l _ y hy (P' := fun i e => outP out (o + i) e) with hO | hW'
      · have hO' := hPS.1 s₂.mem (outP out) y hO
        obtain ⟨q, hq, hb⟩ := hob
        rcases List.mem_append.mp hq with hq | hq
        · exact hxk y ((hkb y).mp ⟨q, hq, hb⟩) (fpWO_fpW hO')
        · obtain ⟨j, -, -, -, hw⟩ := hnewb q hq
          exact hxo.2.2.1 y hO' (hw y hb)
      · obtain ⟨q, hq, hb⟩ := hob
        rw [ownW_iff l _ _ y (by omega)] at hW'
        obtain ⟨i₁, e₁, ⟨hp₁, hn₁⟩, ha₁, hb₁⟩ := hW'
        have hi₁ := ownAt_lt l _ i₁ e₁ ha₁
        have ha₁' := hPS.2 i₁ e₁ ha₁
        rw [getD_take_lt hi₁, getD_drop'] at hb₁
        rcases List.mem_append.mp hq with hq | hq
        · have hW'' : ownW lα (stl.map s₂.loc) (outP out) y :=
            (ownW_iff lα _ _ y (by omega)).mpr ⟨o + i₁, e₁, hp₁, ha₁', hb₁⟩
          rcases (hval y hW'').2 with ⟨q'', hq'', hnl, hb''⟩ | htop
          · rw [hown_loc q (hkept_own q hq)] at hb
            have hne' : q.1 ≠ q''.1 := fun he => hnl (he ▸ (mem_kept.mp hq).2.1)
            exact hdis₀ q (hkept_own q hq) q'' hq'' hne' y hb hb''
          · rw [hown_loc q (hkept_own q hq)] at hb
            have := (hent₀ q (hkept_own q hq)).2 y hb; omega
        · obtain ⟨j₂, hj₂, hl₂, hop₂, -⟩ := hnewb q hq
          by_cases hj : o + i₁ = j₂
          · subst hj
            obtain rfl := ownAt_unique lα _ (o + i₁) e₁ q.2 ha₁' (staticBlocks_ownAt lα _ q.2 hj₂ _)
            refine hn₁ ⟨q.1, q.2, ?_, List.mem_append_right _ hq, Nat.le_refl _⟩
            rw [List.getElem?_take, if_pos hi₁, List.getElem?_drop, hl₂]
          · exact hxo.2.1 (o + i₁) e₁ j₂ q.2 hp₁ hop₂ hj ha₁' (staticBlocks_ownAt lα j₂ q.2 hj₂ _) y hb₁
              (by rw [hgetD j₂ q.1 hl₂]; exact hb)
    · -- the variables of the context
      intro τ v l hv hl
      have hv' : v.toNat ∈ live := hv
      obtain ⟨ls, hls, hpl₀, hnpl₀⟩ := hvars₀ τ v l (hlive _ hv') hl
      have hmapl : ls.map s₂.loc = ls.map s₀.loc := List.map_congr_left fun y hy => hloc ls (List.mem_of_getElem? hls) y hy
      refine ⟨ls, hls, fun hp y hy hob => ?_, fun hnp => ?_⟩
      · rw [hmapl] at hy
        obtain ⟨hfpw, -⟩ := hc.fp τ v l (hlive _ hv') hl hp ls hls
        have havw : ∀ a, OwnBlock (own.unread ctx live) s₀ a → ¬ fpW s₀.mem l (ls.map s₀.loc) a :=
          fun a ha => OwnInv.fpW_avoid W₀ R C hres hown' hc' v hv' hl hp hls
            (fun q hq => ⟨(hD q hq).1, (hD q hq).2 τ v ls hv' hls⟩) ha
        rw [fpWO_extW hm hfpw.1 havw] at hy
        have hlen := CtxRel.len W₀ R C hres hc' v hv' hl hp hls
        rcases fpWO_mono s₀.mem l _ y hy (P' := ownP own ls) with hO | hW'
        · obtain ⟨q, hq, hb⟩ := hob
          rcases List.mem_append.mp hq with hq | hq
          · rw [hown_loc q (hkept_own q hq)] at hb
            exact hpl₀ hp y hO ⟨q, hkept_own q hq, hb⟩
          · obtain ⟨j, -, -, -, hw⟩ := hnewb q hq
            rcases (hval y (hw y hb)).2 with ⟨q'', hq'', -, hb''⟩ | htop
            · exact hpl₀ hp y hO ⟨q'', hq'', hb''⟩
            · have := hfpw.1 y (fpWO_fpW hO); omega
        · rw [ownW_iff l _ _ y (by simpa using hlen)] at hW'
          obtain ⟨j, e, ⟨⟨la, e', hla, hmem, hle⟩, hn⟩, -, hb₁⟩ := hW'
          have hloc₁ : (ls.map s₀.loc).getD j 0 = s₀.loc la := by simp [List.getD_eq_getElem?_getD, hla]
          rw [hloc₁] at hb₁
          have hy₁ : blockAt (s₀.loc la).toNat e' y := ⟨hb₁.1, by have := hb₁.2; omega⟩
          obtain ⟨q, hq, hb⟩ := hob
          rcases List.mem_append.mp hq with hq | hq
          · rw [hown_loc q (hkept_own q hq)] at hb
            by_cases hqe : q.1 = la
            · have := own_eq_of_fst hnd₀ (hkept_own q hq) hmem hqe
              subst this
              exact hn ⟨_, _, hla, List.mem_append_left _ hq, hle⟩
            · exact hdis₀ (la, e') hmem q (hkept_own q hq) (Ne.symm hqe) y hy₁ hb
          · obtain ⟨j', -, -, -, hw⟩ := hnewb q hq
            rcases (hval y (hw y hb)).2 with ⟨q'', hq'', hnl, hb''⟩ | htop
            · have hne' : la ≠ q''.1 := fun he => hnl (he ▸ mem_ctxLocals.mpr ⟨_, hv', ls, hls,
                List.mem_of_getElem? hla⟩)
              exact hdis₀ (la, e') hmem q'' hq'' hne' y hy₁ hb''
            · have := (hent₀ (la, e') hmem).2 y hy₁; omega
      · obtain ⟨S, hfp, hb, hav⟩ := hnpl₀ hnp
        rw [hmapl]
        refine ⟨S, hfp.stable hm (fun a ha hs => hav a hs (OwnBlock.sub (fun q hq => (hD q hq).1) ha)),
          fun a ha => Nat.lt_of_lt_of_le (hb a ha) hm.le_top, fun a ha hob => ?_⟩
        obtain ⟨q, hq, hbq⟩ := hob
        rcases List.mem_append.mp hq with hq | hq
        · rw [hown_loc q (hkept_own q hq)] at hbq
          exact hav a ha ⟨q, hkept_own q hq, hbq⟩
        · obtain ⟨j, -, -, -, hw⟩ := hnewb q hq
          rcases (hval a (hw a hbq)).2 with ⟨q'', hq'', -, hb''⟩ | htop
          · exact hav a ha ⟨q'', hq'', hb''⟩
          · have := hb a ha; omega


omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- A fresh array of elements without blocks owns its block -/
theorem freshOut_ok {own : Own} {s₀ : L.St} {m : L.Mem} {lα : Layout} {ws : List L.Word}
    (hlen : ws.length = lα.size) (hb : ∀ a, fpW m lα ws a → a < top m)
    (hfresh : ∀ a, a < top s₀.mem → ¬ fpW m lα ws a) : OutOK own s₀ m lα ws (freshOut lα) := by
  cases lα with
  | block le n =>
    simp only [freshOut]
    split
    · rename_i hnb
      obtain ⟨w, rfl⟩ : ∃ w, ws = [w] := by
        match ws, hlen with
        | [w], _ => exact ⟨w, rfl⟩
      have hP : outP [(0, n * le.size)] 0 (n * le.size) := ⟨_, List.mem_singleton_self _, Nat.le_refl _⟩
      refine ⟨fun a ha => ?_, fun j e j' e' _ _ hne ha ha' => ?_, fun a hf ho => ?_, fun _ => by
        rw [hlen]⟩
      · rw [ownW_block_one] at ha
        have hf : fpW m (.block le n) [w] a := by rw [fpW_block_one]; exact Or.inl ha.2
        exact ⟨hb a hf, Or.inr (Nat.le_of_not_lt fun h => hfresh a h hf)⟩
      · rw [ownAt_block] at ha ha'; omega
      · rw [fpWO_block_one] at hf
        rcases hf with ⟨hn, -⟩ | ⟨i, -, hf⟩
        · exact hn hP
        · exact fpW_noBlock m le hnb _ a hf
    · exact OutOK_nil _ _ _ _ _
  | _ => exact OutOK_nil _ _ _ _ _

include hW in
/-- The frame of a bound value: the blocks of the owned locals it does not read; the arena
below the old top when its variables have no blocks -/
theorem bound_frame {st : St N} (hres : st.resolve = subst R C) {ctx : Ctx} {own : Own} {Γ : List (Ty N)}
    {lv : Nat → Prop} {env : Env N (W₀.instW R C).env Γ} {s₀ : L.St} (fvs : List Nat) (hfvs : ∀ i ∈ fvs, lv i)
    (hc : CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀) (hown : OwnInv W₀ R C st.resolve ctx own lv env s₀)
    (fresh : Bool) (hfl : fresh = true → flatVars Γ fvs = true) :
    CtxRel (W₀.instW R C) st.resolve ctx (· ∈ fvs)
      (if fresh then (· < top s₀.mem) else fun a => fr a ∨ OwnBlock (own.unread ctx fvs) s₀ a) env s₀ := by
  split
  · rename_i hf
    exact (hc.mono hfvs).flat fun τ v hv => flatVars_mem (hfl hf) v hv
  · refine CtxRel.keep W₀ R C hres (hc.mono hfvs) (hown.mono W₀ R C hfvs) _ fun q hq => ?_
    obtain ⟨hq, hnl⟩ := mem_unread.mp hq
    exact ⟨hq, fun τ v ls hv hls hql => hnl (mem_ctxLocals.mpr ⟨_, hv, ls, hls, hql⟩)⟩

/-- The owned blocks a binding passes on avoid its value, at the frame of `bound_frame` -/
theorem bound_kept {ctx : Ctx} {own : Own} {live fvs : List Nat} {lα : Layout} {s₀ : L.St} {m : L.Mem}
    {ws : List L.Word} (fresh : Bool) (hbelow : ∀ q ∈ own, ∀ a, blockAt (s₀.loc q.1).toNat q.2 a → a < top s₀.mem)
    (hav : ∀ a, (if fresh then (· < top s₀.mem) else fun a => fr a ∨ OwnBlock (own.unread ctx fvs) s₀ a) a →
      ¬ fpW m lα ws a) :
    ∀ a, OwnBlock (own.kept ctx live fvs lα) s₀ a → ¬ fpW m lα ws a := by
  rintro a ⟨q, hq, hb⟩ hf
  obtain ⟨hq, -, hnb⟩ := mem_kept.mp hq
  cases fresh with
  | true => exact hav a (by simp only [↓reduceIte]; exact hbelow q hq a hb) hf
  | false =>
    rcases hnb with hnb | hnl
    · exact fpW_noBlock m lα hnb ws a hf
    · exact hav a (by simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inr ⟨q, mem_unread.mpr ⟨hq, hnl⟩, hb⟩) hf


/-! ### Moves (phase L.5d G3.2) -/

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- An element at two positions occurs twice -/
theorem count_ge_two : ∀ {l : List L.Expr} {i j : Nat} {x : L.Expr}, i ≠ j → l[i]? = some x → l[j]? = some x →
    2 ≤ l.count x
  | [], _, _, _, _, hi, _ => by simp at hi
  | _ :: _, 0, 0, _, hne, _, _ => absurd rfl hne
  | y :: l, 0, j + 1, x, _, hi, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
    simp only [List.getElem?_cons_succ] at hj
    have := List.count_pos_iff.mpr (List.mem_of_getElem? hj)
    simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]; omega
  | y :: l, i + 1, 0, x, _, hi, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
    simp only [List.getElem?_cons_succ] at hi
    have := List.count_pos_iff.mpr (List.mem_of_getElem? hi)
    simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]; omega
  | y :: l, i + 1, j + 1, x, hne, hi, hj => by
    simp only [List.getElem?_cons_succ] at hi hj
    have := count_ge_two (by omega) hi hj
    simp only [List.count_cons]; split <;> omega

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem moveOut_mem {own : Own} {vals : List L.Expr} {j e : Nat} (h : (j, e) ∈ moveOut own vals) :
    ∃ la, vals[j]? = some (.var la) ∧ vals.count (.var la) = 1 ∧ (la, e) ∈ own := by
  simp only [moveOut, List.mem_filterMap, List.mem_range] at h
  obtain ⟨j', -, hf⟩ := h
  split at hf
  · rename_i la hla
    split at hf
    · rename_i hc
      simp only [Option.map_eq_some_iff] at hf
      obtain ⟨p, hp, he⟩ := hf
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hp1 := List.find?_some hp
      simp only [beq_iff_eq] at hp1
      refine ⟨la, hla, by simpa using hc, ?_⟩
      rw [← hp1]; exact List.mem_of_find?_eq_some hp
    · cases hf
  · cases hf

/-- A move runs no statement -/
theorem move_pure {σ : TyEnv} {ctx : Ctx} : ∀ (n : Nat),
    (∀ {Γ : List (Ty N)} {α : Ty N} (e : IExpr N F G σ Γ α) (st : St N), sizeOf e ≤ n → e.isMove = true →
      ∀ v, expr st ctx e = .ok v → v.stmts = [] ∧ v.st = st) ∧
    (∀ {Γ tys : List (Ty N)} (es : IExprs N F G σ Γ tys) (st : St N), sizeOf es ≤ n → es.isMove = true →
      ∀ v, exprs st ctx es = .ok v → v.stmts = [] ∧ v.st = st)
  | 0 => ⟨fun e _ hn => by cases e <;> simp at hn, fun es _ hn => by cases es <;> simp at hn⟩
  | n + 1 => by
    obtain ⟨ihe, ihes⟩ := move_pure (σ := σ) (ctx := ctx) n
    refine ⟨fun e st hsz hmv v hv => ?_, fun es st hsz hmv v hv => ?_⟩
    · cases e <;> simp only [IExpr.isMove, Bool.false_eq_true] at hmv
      case var x =>
        cases hls : ctx[x.toNat]? with
        | none => simp only [expr, lookup, hls, Bind.bind, Except.bind] at hv; cases hv
        | some ls =>
          simp only [expr, lookup, hls, Bind.bind, Except.bind, Pure.pure, Except.pure] at hv
          cases hv; exact ⟨rfl, rfl⟩
      case tuple es =>
        exact ihes es st (by simp at hsz; omega) hmv v (by simpa [expr] using hv)
      case continue_ α β e =>
        simp only [expr, Bind.bind, Except.bind] at hv
        split at hv
        · cases hv
        rename_i ve hve
        split at hv
        · cases hv
        simp only [Pure.pure, Except.pure, Except.ok.injEq] at hv
        subst hv
        exact ihe e st (by simp at hsz; omega) hmv ve hve
      case break_ α β e =>
        simp only [expr, Bind.bind, Except.bind] at hv
        split at hv
        · cases hv
        rename_i ve hve
        split at hv
        · cases hv
        simp only [Pure.pure, Except.pure, Except.ok.injEq] at hv
        subst hv
        exact ihe e st (by simp at hsz; omega) hmv ve hve
    · cases es with
      | nil => simp only [exprs, Pure.pure, Except.pure, Except.ok.injEq] at hv; subst hv; exact ⟨rfl, rfl⟩
      | cons e es =>
        simp only [IExprs.isMove, Bool.and_eq_true] at hmv
        simp only [exprs, Bind.bind, Except.bind] at hv
        split at hv
        · cases hv
        rename_i ve hve
        obtain ⟨h1, h2⟩ := ihe e st (by simp at hsz; omega) hmv.1 ve hve
        split at hv
        · cases hv
        rename_i ves hves
        rw [h2] at hves
        obtain ⟨h3, h4⟩ := ihes es st (by simp at hsz; omega) hmv.2 ves hves
        simp only [Pure.pure, Except.pure, Except.ok.injEq] at hv
        subst hv
        exact ⟨by simp [h1, h3], h4⟩


omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The runs of L are deterministic -/
theorem RunsTo.det {p : L.Prog} {ss : List L.Stmt} {s₀ s₁ s₁' : L.St} {sig sig' : L.Sig}
    (h : RunsTo p ss s₀ sig s₁) (h' : RunsTo p ss s₀ sig' s₁') : sig = sig' ∧ s₁ = s₁' := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨n', hn'⟩ := h'
  have h1 := RunsTo.le hn (Nat.le_max_left n n')
  have h2 := RunsTo.le hn' (Nat.le_max_right n n')
  rw [h1] at h2
  simp only [Except.ok.injEq, Prod.mk.injEq] at h2
  exact h2


/-- The owned positions of the value of a term: moved, fresh, or none -/
theorem valOut_eq {Γ : List (Ty N)} {τ : Ty N} (resolve : Ty N → Ty N) (own : Own)
    (e : IExpr N F G (W₀.instW R C).env Γ τ) (vals : List L.Expr) :
    valOut resolve own e vals = if (e.isMove && τ.plainB && !(moveOut own vals).isEmpty) then moveOut own vals
      else if (flatVars Γ e.fvs && τ.plainB) then freshOutT resolve τ else [] := by
  unfold valOut
  by_cases h1 : e.isMove = true <;> by_cases h2 : τ.plainB = true <;>
    by_cases h3 : moveOut own vals = [] <;> simp [h1, h2, h3]


omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem lt_of_getElem?_some {α : Type} {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) : k < l.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

/-- The residual footprint of a moved value: within the residual footprint of one of the
variables it is made of (at the positions of its words in the value) -/
theorem move_decomp {st : St N} (hres : st.resolve = subst R C) {ctx : Ctx} {Γ : List (Ty N)}
    {env : Env N (W₀.instW R C).env Γ} {s : L.St} : ∀ (n : Nat),
    (∀ {α : Ty N} (e : IExpr N F G (W₀.instW R C).env Γ α), sizeOf e ≤ n → e.isMove = true → α.plain →
      ∀ (v : Val N), expr st ctx e = .ok v → ∀ (lα : Layout), layout st.resolve α = .ok lα →
      CtxRel (W₀.instW R C) st.resolve ctx (· ∈ e.fvs) fr env s →
      (v.vals.map (pval s.loc)).length = lα.size ∧
      ∀ (P : Nat → Nat → Prop) (a : Nat), fpWO s.mem lα (v.vals.map (pval s.loc)) P a →
        ∃ (j₀ : Nat) (τx : Ty N) (x : Var N Γ τx) (lx : Layout) (lsx : List Nat), x.toNat ∈ e.fvs ∧
          ctx[x.toNat]? = some lsx ∧ layout st.resolve τx = .ok lx ∧ τx.plain ∧
          (∀ i la, lsx[i]? = some la → v.vals[j₀ + i]? = some (.var la)) ∧
          fpWO s.mem lx (lsx.map s.loc) (fun i => P (j₀ + i)) a) ∧
    (∀ {tys : List (Ty N)} (es : IExprs N F G (W₀.instW R C).env Γ tys), sizeOf es ≤ n → es.isMove = true →
      Tys.plainB tys = true → ∀ (v : Val N), exprs st ctx es = .ok v →
      ∀ (ls : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls →
      CtxRel (W₀.instW R C) st.resolve ctx (· ∈ es.fvs) fr env s →
      (v.vals.map (pval s.loc)).length = Layout.sizes ls ∧
      ∀ (P : Nat → Nat → Prop) (a : Nat), fpWOs s.mem ls (v.vals.map (pval s.loc)) P a →
        ∃ (j₀ : Nat) (τx : Ty N) (x : Var N Γ τx) (lx : Layout) (lsx : List Nat), x.toNat ∈ es.fvs ∧
          ctx[x.toNat]? = some lsx ∧ layout st.resolve τx = .ok lx ∧ τx.plain ∧
          (∀ i la, lsx[i]? = some la → v.vals[j₀ + i]? = some (.var la)) ∧
          fpWO s.mem lx (lsx.map s.loc) (fun i => P (j₀ + i)) a)
  | 0 => ⟨fun e hn => by cases e <;> simp at hn, fun es hn => by cases es <;> simp at hn⟩
  | n + 1 => by
    obtain ⟨ihe, ihes⟩ := move_decomp hres (env := env) (s := s) n
    refine ⟨fun e hsz hmv hpα v hv lα hlα hc => ?_, fun es hsz hmv hpl v hv ls hls hc => ?_⟩
    · cases e <;> simp only [IExpr.isMove, Bool.false_eq_true] at hmv
      case var x =>
        cases hlsx : ctx[x.toNat]? with
        | none => simp only [expr, lookup, hlsx, Bind.bind, Except.bind] at hv; cases hv
        | some lsx =>
          simp only [expr, lookup, hlsx, Bind.bind, Except.bind, Pure.pure, Except.pure] at hv
          cases hv
          have hx : x.toNat ∈ (IExpr.var x : IExpr N F G (W₀.instW R C).env Γ _).fvs := by simp [IExpr.fvs]
          obtain ⟨lsx', hlsx', hr⟩ := hc.vars _ x lα hx hlα
          rw [hlsx] at hlsx'; cases hlsx'
          have hlen : (lsx.map s.loc).length = lα.size := rep_len W₀ R C hres hpα hlα hr
          have hmap : (vars lsx).map (pval s.loc) = lsx.map s.loc := by simp [vars, List.map_map, Function.comp, pval]
          refine ⟨by rw [hmap]; exact hlen, fun P a hf => ⟨0, _, x, lα, lsx, hx, hlsx, hlα, hpα, fun i la hi => ?_, ?_⟩⟩
          · simp [vars, hi]
          · rw [hmap] at hf; simpa using hf
      case tuple es =>
        rename_i tys
        have hl₀ := hlα
        rw [layout_eq R C st hres] at hlα
        simp only [subst] at hlα
        obtain ⟨ls, rfl, hls⟩ := layoutAt_tuple _ _ _ hlα
        obtain ⟨hlen, hdec⟩ := ihes es (by simp at hsz; omega) hmv (plain_tuple tys hpα) v (by simpa [expr] using hv) ls hls
          (by simpa [IExpr.fvs] using hc)
        refine ⟨by simpa [Layout.size] using hlen, fun P a hf => ?_⟩
        rw [fpWO_tuple] at hf
        obtain ⟨j₀, τx, x, lx, lsx, hxf, h1, h2, h3, h4, h5⟩ := hdec P a hf
        exact ⟨j₀, τx, x, lx, lsx, by simpa [IExpr.fvs] using hxf, h1, h2, h3, h4, h5⟩
      case continue_ α β e =>
        have hl₀ := hlα
        rw [layout_eq R C st hres] at hlα
        simp only [subst] at hlα
        obtain ⟨la, lb, rfl, ha, hb⟩ := layoutAt_cf _ _ _ _ hlα
        simp only [expr, Bind.bind, Except.bind] at hv
        split at hv
        · cases hv
        rename_i ve hve
        simp only [slots, layout_eq R C st hres, hb, Bind.bind, Except.bind, Pure.pure, Except.pure] at hv
        cases hv
        obtain ⟨hlen, hdec⟩ := ihe e (by simp at hsz; omega) hmv (plain_cf _ _ hpα).1 ve hve la
          (by rw [layout_eq R C st hres]; exact ha) (by simpa [IExpr.fvs] using hc)
        have hws : (word 0 :: ve.vals ++ List.replicate lb.size (word 0)).map (pval s.loc) =
            0 :: ve.vals.map (pval s.loc) ++ zeros lb.size := by
          simp [List.map_replicate, pval_word, zeros]
        refine ⟨by rw [hws]; simp [Layout.size, zeros, hlen]; omega, fun P a hf => ?_⟩
        rw [hws, fpWO_cont_words s.mem la lb _ hlen] at hf
        obtain ⟨j₀, τx, x, lx, lsx, hxf, h1, h2, h3, h4, h5⟩ := hdec _ a hf
        refine ⟨1 + j₀, τx, x, lx, lsx, by simpa [IExpr.fvs] using hxf, h1, h2, h3, fun i la' hi => ?_, ?_⟩
        · have := h4 i la' hi
          show (word 0 :: (ve.vals ++ List.replicate lb.size (word 0)))[1 + j₀ + i]? = _
          rw [show 1 + j₀ + i = (j₀ + i) + 1 by omega, List.getElem?_cons_succ, List.getElem?_append_left
            (lt_of_getElem?_some this)]
          exact this
        · simpa [Nat.add_assoc] using h5
      case break_ α β e =>
        have hl₀ := hlα
        rw [layout_eq R C st hres] at hlα
        simp only [subst] at hlα
        obtain ⟨la, lb, rfl, ha, hb⟩ := layoutAt_cf _ _ _ _ hlα
        simp only [expr, Bind.bind, Except.bind] at hv
        split at hv
        · cases hv
        rename_i ve hve
        simp only [slots, layout_eq R C st hres, ha, Bind.bind, Except.bind, Pure.pure, Except.pure] at hv
        cases hv
        obtain ⟨hlen, hdec⟩ := ihe e (by simp at hsz; omega) hmv (plain_cf _ _ hpα).2 ve hve lb
          (by rw [layout_eq R C st hres]; exact hb) (by simpa [IExpr.fvs] using hc)
        have hws : (word 1 :: List.replicate la.size (word 0) ++ ve.vals).map (pval s.loc) =
            1 :: zeros la.size ++ ve.vals.map (pval s.loc) := by
          simp [List.map_replicate, pval_word, zeros]
        refine ⟨by rw [hws]; simp [Layout.size, zeros, hlen]; omega, fun P a hf => ?_⟩
        rw [hws, fpWO_done_words s.mem la lb] at hf
        obtain ⟨j₀, τx, x, lx, lsx, hxf, h1, h2, h3, h4, h5⟩ := hdec _ a hf
        refine ⟨1 + la.size + j₀, τx, x, lx, lsx, by simpa [IExpr.fvs] using hxf, h1, h2, h3, fun i la' hi => ?_, ?_⟩
        · have := h4 i la' hi
          show (word 1 :: (List.replicate la.size (word 0) ++ ve.vals))[1 + la.size + j₀ + i]? = _
          rw [show 1 + la.size + j₀ + i = (la.size + (j₀ + i)) + 1 by omega, List.getElem?_cons_succ,
            List.getElem?_append_right (by simp)]
          simpa using this
        · simpa [Nat.add_assoc] using h5
    · cases es with
      | nil =>
        simp only [exprs, Pure.pure, Except.pure, Except.ok.injEq] at hv
        subst hv
        obtain rfl := layoutsAt_nil _ _ hls
        exact ⟨rfl, fun P a hf => by rw [fpWOs_nil] at hf; exact hf.elim⟩
      | cons e es =>
        simp only [IExprs.isMove, Bool.and_eq_true] at hmv
        obtain ⟨hpe, hpes⟩ := plains_cons _ _ hpl
        simp only [substs] at hls
        obtain ⟨l, ls', rfl, hl, hls'⟩ := layoutsAt_cons _ _ _ _ hls
        simp only [exprs, Bind.bind, Except.bind] at hv
        split at hv
        · cases hv
        rename_i ve hve
        split at hv
        · cases hv
        rename_i ves hves
        simp only [Pure.pure, Except.pure, Except.ok.injEq] at hv
        subst hv
        have hst := (move_pure (σ := (W₀.instW R C).env) (ctx := ctx) (sizeOf e)).1 e st (Nat.le_refl _) hmv.1 ve hve
        rw [hst.2] at hves
        obtain ⟨hlen₁, hdec₁⟩ := ihe e (by simp at hsz; omega) hmv.1 hpe ve hve l
          (by rw [layout_eq R C st hres]; exact hl) (hc.mono fun i hi => by simp [IExprs.fvs, hi])
        obtain ⟨hlen₂, hdec₂⟩ := ihes es (by simp at hsz; omega) hmv.2 hpes ves hves ls' hls'
          (hc.mono fun i hi => by simp [IExprs.fvs, hi])
        simp only [List.map_append]
        refine ⟨by simp [Layout.sizes, hlen₁, hlen₂], fun P a hf => ?_⟩
        rw [fpWOs_cons_append s.mem l ls' _ _ hlen₁] at hf
        rcases hf with hf | hf
        · obtain ⟨j₀, τx, x, lx, lsx, hxf, h1, h2, h3, h4, h5⟩ := hdec₁ P a hf
          refine ⟨j₀, τx, x, lx, lsx, by simp [IExprs.fvs, hxf], h1, h2, h3, fun i la hi => ?_, h5⟩
          have := h4 i la hi
          rw [List.getElem?_append_left (lt_of_getElem?_some this)]
          exact this
        · obtain ⟨j₀, τx, x, lx, lsx, hxf, h1, h2, h3, h4, h5⟩ := hdec₂ _ a hf
          have hl1 : ve.vals.length = l.size := by simpa using hlen₁
          refine ⟨l.size + j₀, τx, x, lx, lsx, by simp [IExprs.fvs, hxf], h1, h2, h3, fun i la hi => ?_, ?_⟩
          · have := h4 i la hi
            rw [List.getElem?_append_right (by omega), show l.size + j₀ + i - ve.vals.length = j₀ + i by omega]
            exact this
          · simpa [Nat.add_assoc] using h5


/-- The owned positions of a moved value: the owned locals it reads once -/
theorem move_ok {st : St N} (hres : st.resolve = subst R C) {ctx : Ctx} {own : Own} {Γ : List (Ty N)}
    {env : Env N (W₀.instW R C).env Γ} {s₀ : L.St} {α : Ty N} (e : IExpr N F G (W₀.instW R C).env Γ α)
    (hmv : e.isMove = true) (hpα : α.plain) {v : Val N} (hv : expr st ctx e = .ok v) {lα : Layout}
    (hlα : layout st.resolve α = .ok lα) {lv : Nat → Prop} (hlv : ∀ i ∈ e.fvs, lv i)
    (hc : CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀) (hown : OwnInv W₀ R C st.resolve ctx own lv env s₀) :
    OutOK own s₀ s₀.mem lα (v.vals.map (pval s₀.loc)) (moveOut own v.vals) := by
  obtain ⟨hlen, hdec⟩ := (move_decomp W₀ R C hres (env := env) (s := s₀) (sizeOf e)).1 e (Nat.le_refl _) hmv hpα v
    hv lα hlα (hc.mono hlv)
  have hws : ∀ j la, v.vals[j]? = some (.var la) → (v.vals.map (pval s₀.loc)).getD j 0 = s₀.loc la := by
    intro j la h; simp [List.getD_eq_getElem?_getD, h, pval]
  have hpos : ∀ j e, outP (moveOut own v.vals) j e → ∃ la e', v.vals[j]? = some (.var la) ∧
      v.vals.count (.var la) = 1 ∧ (la, e') ∈ own ∧ e ≤ e' := by
    rintro j e ⟨e', hm, hle⟩
    obtain ⟨la, h1, h2, h3⟩ := moveOut_mem hm
    exact ⟨la, e', h1, h2, h3, hle⟩
  have hblk : ∀ a, ownW lα (v.vals.map (pval s₀.loc)) (outP (moveOut own v.vals)) a → ∃ j la e', 
      v.vals[j]? = some (.var la) ∧ v.vals.count (.var la) = 1 ∧ (la, e') ∈ own ∧
      blockAt (s₀.loc la).toNat e' a ∧ ∃ e, outP (moveOut own v.vals) j e := by
    intro a ha
    rw [ownW_iff lα _ _ a (by omega)] at ha
    obtain ⟨j, e, hp, -, hb⟩ := ha
    obtain ⟨la, e', h1, h2, h3, hle⟩ := hpos j e hp
    rw [hws j la h1] at hb
    exact ⟨j, la, e', h1, h2, h3, ⟨hb.1, by have := hb.2; omega⟩, e, hp⟩
  refine ⟨fun a ha => ?_, ?_, fun a hf ho => ?_, fun _ => by omega⟩
  · obtain ⟨j, la, e', -, -, hm, hb, -⟩ := hblk a ha
    exact ⟨(hown.2.1 _ hm).2 a hb, Or.inl ⟨_, hm, hb⟩⟩
  · intro j e j' e' hp hp' hne _ _ a hb hb'
    obtain ⟨la, e₁, h1, h2, h3, hle⟩ := hpos j e hp
    obtain ⟨la', e₁', h1', h2', h3', hle'⟩ := hpos j' e' hp'
    rw [hws j la h1] at hb; rw [hws j' la' h1'] at hb'
    have hla : la ≠ la' := fun heq => by subst heq; have := count_ge_two hne h1 h1'; omega
    exact hown.2.2.1 _ h3 _ h3' hla a ⟨hb.1, by dsimp only; have := hb.2; omega⟩
      ⟨hb'.1, by dsimp only; have := hb'.2; omega⟩
  · -- the residual footprint is within that of a variable the value is made of
    obtain ⟨j₀, τx, x, lx, lsx, hxf, hlsx, hlx, hpx, hval, hfx⟩ := hdec _ a hf
    obtain ⟨j₂, la₂, e₂', h1₂, h2₂, hm₂, hb₂, e₂, hp₂⟩ := hblk a ho
    obtain ⟨ls, hls, hpl, -⟩ := hown.2.2.2 τx x lx (hlv _ hxf) hlx
    rw [hlsx] at hls; cases hls
    rcases fpWO_mono s₀.mem lx _ a hfx (P' := ownP own lsx) with hO | hW'
    · exact hpl hpx a hO ⟨_, hm₂, hb₂⟩
    · rw [ownW_iff lx _ _ a (by simpa using CtxRel.len W₀ R C hres hc x (hlv _ hxf) hlx hpx hlsx)] at hW'
      obtain ⟨i₁, e₁, ⟨⟨la₁, e₁', hli, hm₁, hle₁⟩, hn₁⟩, -, hb₁⟩ := hW'
      have hloc₁ : (lsx.map s₀.loc).getD i₁ 0 = s₀.loc la₁ := by simp [List.getD_eq_getElem?_getD, hli]
      rw [hloc₁] at hb₁
      by_cases hla : la₁ = la₂
      · subst hla
        have hv₁ := hval i₁ la₁ hli
        have hj : j₀ + i₁ = j₂ := by
          by_contra hne
          have := count_ge_two hne hv₁ h1₂; omega
        obtain ⟨e'', hm'', hle''⟩ := hp₂
        obtain ⟨la'', h1'', -, h3''⟩ := moveOut_mem hm''
        rw [h1₂] at h1''; cases h1''
        have := own_eq_of_fst hown.1 hm₁ h3'' rfl
        simp only [Prod.mk.injEq] at this
        exact hn₁ ⟨e'', by rw [hj]; exact hm'', by omega⟩
      · exact hown.2.2.1 _ hm₁ _ hm₂ hla a ⟨hb₁.1, by dsimp only; have := hb₁.2; omega⟩ hb₂


/-! ### The bindings -/

set_option maxHeartbeats 4000000 in
include hplat hW hal in
/-- The continuation of a binding of a statement's value (`letStmt`, `bindStmt`), from the
run of the bound statement into the locals `ls` -/
theorem bindS_run {n : Nat} (ihsO : StmtPO (F := F) (G := G) W₀ R C prog summ n) {st st₁ st₂ : St N}
    (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next)
    {own : Own} {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)} {τ α : Ty N} {Δ : List (Ty N)}
    (p : Pat N α Δ) (k : Stmt N F G (W₀.instW R C).env (Δ ++ Γ) τ) (hszk : sizeOf k ≤ n)
    (hdp : ∀ ls, d = .locals ls → τ.value.plain) (hstdk : k.std) (hcalk : k.callees W₀ R C prog summ)
    (hpα : α.plain) {lα : Layout} (hlα : layout st.resolve α = .ok lα) (ls : List Nat) (hnd : ls.Nodup)
    (hrange : ∀ x ∈ ls, st.next ≤ x ∧ x < st₁.next) (hst₁ : StOK st st₁)
    (hst₂ : StOK st₁ st₂) (fvs : List Nat) (outB : Out) {vs : List (List Nat)}
    (hvs : bindPat st₂.resolve p ls = .ok vs) {sk : List L.Stmt} {st' : St N} {out : Out}
    (hk : stmt summ st₂ (vs ++ ctx) (bindOwn own ctx (down Δ.length k.fvs) fvs vs lα ls outB) d k = .ok (sk, st', out))
    (hl : layout st.resolve τ.value = .ok l) :
    StOK st₂ st' ∧ ∀ (env : Env N (W₀.instW R C).env Γ) (x : α.denote (W₀.instW R C).env)
      (v : τ.value.denote (W₀.instW R C).env), k.execU ((p.bindEnv x).append env) = some v → ∃ NK,
      ∀ (fr : Nat → Prop) (s₀ s₁ : L.St) (lv : Nat → Prop), (∀ i ∈ down Δ.length k.fvs, lv i) →
        CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ → OwnInv W₀ R C st.resolve ctx own lv env s₀ →
        MemExtW (OwnBlock (own.unread ctx (down Δ.length k.fvs)) s₀) s₀.mem s₁.mem →
        (∀ ls' ∈ ctx, ∀ y ∈ ls', s₁.loc y = s₀.loc y) → NK ≤ free s₁.mem →
        RepF (W₀.instW R C) fr s₁.mem lα α x (ls.map s₁.loc) →
        (∀ a, OwnBlock (own.kept ctx (down Δ.length k.fvs) fvs lα) s₀ a → ¬ fpW s₁.mem lα (ls.map s₁.loc) a) →
        OutOK (own.unread ctx (down Δ.length k.fvs)) s₀ s₁.mem lα (ls.map s₁.loc) outB →
        DestResW prog (fun y => OwnBlock own s₀ y ∨ top s₀.mem ≤ y) st₂ d sk s₁ NK
          (fun m ws => RepF (W₀.instW R C) fr m l τ.value v ws ∧ OutOK own s₀ m l ws out) := by
  have hst₂' := hst₁.trans hst₂
  have hvsl := (bindPat_length st₂.resolve).1 p ls vs hvs
  have hvs_below : ∀ ls' ∈ vs, ∀ x ∈ ls', st.next ≤ x ∧ x < st₁.next := fun ls' hls' x hx => by
    have hm := (bindPat_mem st₂.resolve).1 p ls vs hvs ls' hls' x hx
    exact hrange x hm
  have hK := ihsO st₂ (hst₂'.res hres) (hst₂'.resC hresC) (vs ++ ctx)
    (CtxBelow.append (fun ls' hls' x hx => by have := (hvs_below ls' hls' x hx).2; have := hst₂.1; omega)
      (hctxb.mono hst₂'.1))
    _ d l ((hd.append (fun ls' hls' x hx => (hvs_below ls' hls' x hx).1)).mono hst₂'.1) k
    hszk hdp hstdk hcalk sk st' out hk (by rw [hst₂'.2.1]; exact hl)
  refine ⟨hK.1, fun env x v hkx => ?_⟩
  obtain ⟨NK, hK'⟩ := hK.2 _ v hkx
  refine ⟨NK, fun fr s₀ s₁ lv hlive hc hown hm hloc hfree hx hxk hxo => ?_⟩
  have hlsl : ls.length = lα.size := by
    rw [← List.length_map (f := s₁.loc)]; exact rep_len W₀ R C hres hpα hlα hx.1
  obtain ⟨hc₂, hown₂, hD⟩ := bind_cont W₀ R C hW hres hctxb p ls (by rw [← hst₂'.2.1]; exact hvs) hpα hlα hlsl hnd
    (fun x hx => (hrange x hx).1) (down Δ.length k.fvs) fvs hlive
    (liveExt_of_down fun j hj => hj) outB x hc hown hm hloc hx hxk hxo
  have hrunK := hK' fr s₁ (by rw [hst₂'.2.1]; exact hc₂) (by rw [hst₂'.2.1]; exact hown₂) hfree
  refine DestResW.weaken prog (Nat.le_refl _) (fun m ws h => ⟨h.1, h.2.weaken hD hm.le_top⟩)
    (DestResW.mono_W prog hD hrunK)

/-! ### Arrays repeated from an element (phase L.5d G6)

An array repeated from an element owns its fresh block, whatever the element: the blocks of the
element, below the block, are shared. -/

include hW hal in
/-- The run of a fresh block filled with copies of the values of a result (`ExprRes.allocBlock`),
with the memory before the allocation: the block at its top, which extends the entry's -/
theorem allocBlock_fresh {Γ : List (Ty N)} {st : St N} {ctx : Ctx} {lv : Nat → Prop} (hctx : CtxBelow ctx st.next)
    {as : Val N} {P : WRel W₀ R C Γ} (hA : ExprRes W₀ R C prog st ctx lv as P)
    (cnt k : Nat) (hfit : cnt * k < 2 ^ 64) (hcnt : cnt < 2 ^ 64)
    (hlenc : ∀ fr env m ws, P fr env m ws → ws.length = k)
    {sa : List L.Stmt} {o : Nat} {st₂ : St N} (halloc : allocTo as.st (word (cnt * k)) = (sa, o, st₂))
    (env : Env N (W₀.instW R C).env Γ) :
    ∃ Nb, ∀ (fr : Nat → Prop) (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ → Nb ≤ free s₀.mem →
      ∃ s₁ m₁ wsA, RunsTo prog (as.stmts ++ sa ++ (List.range cnt).flatMap
          (fun i => storeWords (.var o) (word i) k as.vals)) s₀ .normal s₁ ∧
        P fr env m₁ wsA ∧ MemExt s₀.mem m₁ ∧ MemExt m₁ s₁.mem ∧ s₁.loc o = UInt64.ofNat (top m₁) ∧
        top m₁ + cnt * k ≤ top s₁.mem ∧ ∀ i, i < cnt → heapWords s₁.mem (top m₁ + i * k) k = wsA := by
  obtain ⟨rfl, rfl, hn₂, hr₂, hrC₂⟩ := allocTo_eq halloc
  obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
  obtain ⟨NA, hrunA⟩ := hrunA env
  refine ⟨NA + cnt * k, fun fr s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc (by omega)
  have hok₁ := hfr₁.1.ok
  have hfree₁ := hfr₁.free_le
  have hn : (pval s₁.loc (word (cnt * k))).toNat ≤ free s₁.mem := by
    rw [pval_word, UInt64.toNat_ofNat_of_lt' hfit]; omega
  have hex := exec_alloc prog hal 0 as.st.next (word (cnt * k)) rfl s₁ hok₁ hn
  set s₂ : L.St := { mem := s₁.mem.setG TOP (s₁.mem.glob TOP + pval s₁.loc (word (cnt * k))), loc := fun y => if y = as.st.next then s₁.mem.glob TOP else s₁.loc y } with hs₂
  have hext₂ : MemExt s₁.mem s₂.mem := MemExt.alloc s₁.mem hok₁ _ hn
  have htop₂ : top s₂.mem = top s₁.mem + cnt * k := by
    rw [top_alloc s₁.mem hok₁ _ hn, pval_word, UInt64.toNat_ofNat_of_lt' hfit]
  have hsz₂ : (heap s₂.mem).size = (heap s₁.mem).size := rfl
  have hvals : ∀ e ∈ as.vals, pval s₂.loc e = pval s₁.loc e := by
    intro e he
    refine pval_frame ctx st.next as.st.next s₁.loc s₂.loc (fun ls hls x hx => ?_) (fun x hx1 hx2 => ?_) e (hrA e he)
    · have := hctx ls hls x hx
      have hne : x ≠ as.st.next := by have := hsA.1; omega
      simp only [hs₂, hne, ↓reduceIte]
    · have hne : x ≠ as.st.next := by omega
      simp only [hs₂, hne, ↓reduceIte]
  have hlen₁ := hlenc fr env s₁.mem _ hw₁
  obtain ⟨m₃, hrun₃, hw₃, hwords₃⟩ := exec_storeChunks prog as.st.next k (fun _ => as.vals) cnt
    (fun hpos => Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left k hpos) hfit) s₂ (top s₁.mem) hcnt
    (fun i hi => ⟨hpA, by rw [List.length_map] at hlen₁; exact hlen₁⟩)
    (by simp only [hs₂, ↓reduceIte]; exact (ofNat_top _).symm)
    (by rw [hsz₂]; have := hok₁.1; unfold free at hfree₁ hfree; omega) (by rw [hsz₂]; exact hok₁.2)
  refine ⟨{ mem := m₃, loc := s₂.loc }, s₁.mem, as.vals.map (pval s₁.loc), ?_, hw₁, hfr₁.1,
    MemExt.of_writeAbove hext₂ hw₃, ?_, ?_, fun i hi => ?_⟩
  · exact RunsTo.append (RunsTo.append hrun₁ (RunsTo.cons ⟨2, hex⟩ (RunsTo.nil _ _))) hrun₃
  · show s₂.loc as.st.next = _
    simp only [hs₂, ↓reduceIte]; exact (ofNat_top _).symm
  · show top s₁.mem + cnt * k ≤ top m₃
    rw [hw₃.top_eq, htop₂]
  · show heapWords m₃ _ k = _
    rw [hwords₃ i hi, List.map_congr_left hvals]

set_option maxHeartbeats 8000000 in
include hplat hW hal in
/-- An array repeated from an element (phase L.5d G6) owns its block, fresh: the blocks of the
element, below the block, are shared -/
theorem repeat_owned {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C)
    {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {Γ : List (Ty N)} {α : Ty N}
    (e : IExpr N F G (W₀.instW R C).env Γ α) (hrep : repeatOut st.resolve e ≠ []) {lv : Nat → Prop}
    (hlv : ∀ i ∈ e.fvs, lv i) (hstd : e.std) (hcal : e.callees W₀ R C prog) {v : Val N}
    (hv : expr st ctx e = .ok v) {lα : Layout} (hlα : layout st.resolve α = .ok lα) (own : Own)
    (env : Env N (W₀.instW R C).env Γ) :
    ∃ Nb, ∀ (fr : Nat → Prop) (s₀ s₁ : L.St), CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ →
      Nb ≤ free s₀.mem → RunsTo prog v.stmts s₀ .normal s₁ →
      OutOK own s₀ s₁.mem lα (v.vals.map (pval s₁.loc)) (repeatOut st.resolve e) := by
  cases e with
  | call f targs cargs inputs output h₁ h₂ args =>
    cases f with
    | crate _ => simp [repeatOut] at hrep
    | prim p =>
    by_cases hp : p = .arrayRepeat
    swap
    · exfalso; cases p <;> simp_all [repeatOut]
    subst hp
    simp only [IExpr.std] at hstd
    simp only [IExpr.callees] at hcal
    simp only [expr, Bind.bind, Except.bind] at hv
    split at hv
    · cases hv
    rename_i u hsig
    obtain ⟨hpt, hins, hpins, hpo, hout⟩ := checkSig_ok st _ _ _ _ _ hsig
    split at hv
    · cases hv
    rename_i ls₀ hls₀
    split at hv
    · cases hv
    rename_i as has
    rw [resolveArgs_eq st R C hres hresC] at hins hout
    rw [hres] at hins hls₀
    have hA := (expr_correct_aux W₀ R C prog hW hal hplat (sizeOf args)).2.1 st hres hresC ctx hctxb lv args
      (fun i hi => hlv i (by simpa [IExpr.fvs] using hi)) (Nat.le_refl _) hstd hcal as has ls₀
      (by rw [substs_eq_map]; exact hls₀)
    cases args with
    | nil => simp at hins
    | @cons α₀ tys₀ a args =>
    cases args with
    | cons _ _ => simp at hins
    | nil =>
    simp only [FunRef.sig, FunRef.def, Prim.def, List.map_cons, List.map_nil, List.cons.injEq, and_true,
      subst, substCArg] at hins
    have hl' := hlα
    rw [layout, hout] at hl'
    simp only [FunRef.sig, FunRef.def, Prim.def, subst, substCArg] at hl'
    obtain ⟨n₀, hn₀, le, hK, hle, hfit, rfl⟩ := layoutAt_array (layoutF (maxDepth - 1)) _ _ _ hl'
    simp only [List.map_cons, List.map_nil] at hls₀
    rw [hins] at hls₀
    obtain ⟨l₀, ls₁, rfl, hl₀, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀
    obtain rfl := layoutsAt_nil _ _ hls₁
    rw [hle] at hl₀; cases hl₀
    simp only [CompileL.call, prim, Bind.bind, Except.bind] at hv
    split at hv
    · cases hv
    rename_i kn hkn
    obtain ⟨kk, nn⟩ := kn
    obtain ⟨⟨le₂, hle₂, rfl⟩, hn', hK'⟩ :=
      primArgs_ok as.st R C (hA.1.res hres) (hA.1.resC hresC) targs cargs kk nn hkn
    rw [hK] at hK'; cases hK'
    have hle₂' : layoutAt (layoutF (maxDepth - 1)) ((substs R C targs).getD 0 .unit) = .ok le₂ := hle₂
    rw [hle] at hle₂'; cases hle₂'
    dsimp only at hv
    generalize halloc : allocTo as.st (word (n₀ * le.size)) = q at hv
    obtain ⟨sa, o, st₂⟩ := q
    cases hv
    have hfit' : n₀ * le.size < 2 ^ 64 := by simpa [blockFits] using hfit
    have hlay₀ : layout st.resolve α₀ = .ok le := by rw [layout_eq R C st hres, hins]; exact hle
    have hpa₀ : α₀.plain := hpins 0 (by simp)
    obtain ⟨NA, hrunA⟩ := allocBlock_fresh W₀ R C prog hW hal hctxb hA n₀ le.size hfit'
      (by have h32 : UScalar.cMax .Usize = 4294967295 := (by decide); omega)
      (fun fr env m ws hw => by
        simp only [IExprs.denote, RepEnvF] at hw
        obtain ⟨w₁, w₂, hr₁, hr₂, rfl⟩ := hw
        subst hr₂
        rw [List.append_nil]
        exact rep_len W₀ R C hres hpa₀ hlay₀ hr₁.1)
      halloc env
    refine ⟨NA, fun fr s₀ s₁ hc hfree hrun => ?_⟩
    obtain ⟨s₁', m₁, wsA, hrun', hP, hm₀₁, hm₁₁, hloc, htop₁, hchunks⟩ := hrunA fr s₀ hc hfree
    obtain ⟨-, rfl⟩ := RunsTo.det hrun hrun'
    simp only [IExprs.denote, RepEnvF] at hP
    obtain ⟨w₁, w₂, hr₁, hr₂, rfl⟩ := hP
    subst hr₂
    simp only [List.append_nil] at hchunks
    have hfp₁ := (hr₁.2 hpa₀).1.1
    have ht64 : top m₁ < 2 ^ 64 := by have := hm₁₁.ok.1; have := hm₁₁.ok.2; have := hm₁₁.le_top; omega
    simp only [repeatOut, hlα, List.map_cons, List.map_nil, pval, hloc]
    unfold OutOK OutW
    refine ⟨fun a ha => ?_, fun j e j' e' hp hp' hne _ _ => ?_, fun a hf ho => ?_, fun _ => by simp [Layout.size]⟩
    · rw [ownW_block] at ha
      obtain ⟨-, hb⟩ := ha
      simp only [List.headD_cons, UInt64.toNat_ofNat_of_lt' ht64] at hb
      exact ⟨by have := hb.2; omega, Or.inr (by have := hm₀₁.le_top; have := hb.1; omega)⟩
    · obtain ⟨_, hm, -⟩ := hp
      obtain ⟨_, hm', -⟩ := hp'
      simp only [List.mem_singleton, Prod.mk.injEq] at hm hm'
      omega
    · rw [fpWO_block] at hf
      rcases hf with ⟨hn, -⟩ | ⟨i, hi, hfi⟩
      · exact hn ⟨_, List.mem_singleton_self _, Nat.le_refl _⟩
      · rw [ownW_block] at ho
        obtain ⟨-, hb⟩ := ho
        simp only [List.headD_cons, UInt64.toNat_ofNat_of_lt' ht64] at hb hfi
        rw [hchunks i hi, fpW_extW hm₁₁ hfp₁ (fun _ h => h.elim)] at hfi
        have := hfp₁ a hfi
        have := hb.1
        omega
  | _ => simp [repeatOut] at hrep

/-! ### Element reads (phase L.5d G6)

A binding of an element read out of an array variable (`Array.index a i`) keeps the owned
block of the array: the element's blocks are those of the array's elements, in the residual
footprint of the array (`aliasVars`). -/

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

omit [Repr N] [Repr F] [Repr G] [DecidableEq N] in
theorem aliasVars_sub {σ : TyEnv} {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G σ Γ τ) :
    ∀ i ∈ aliasVars s, i ∈ s.fvs := by
  intro i hi
  unfold aliasVars at hi
  split at hi
  · exact (List.mem_filter.mp hi).1
  · exact hi

omit [Repr N] [Repr F] [Repr G] [DecidableEq N] in
theorem aliasVars_elem {σ : TyEnv} {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G σ Γ τ)
    (h : ∃ i ∈ s.fvs, i ∉ aliasVars s) : ∃ x, s.elemOf = some x := by
  unfold aliasVars at h
  split at h
  · rename_i x hx; exact ⟨x, hx⟩
  · obtain ⟨i, hi, hn⟩ := h; exact absurd hi hn

omit [Repr N] [Repr F] [Repr G] [DecidableEq N] in
/-- A statement whose value is not a result reads no element: it is not a call -/
theorem aliasVars_not_result {σ : TyEnv} {Γ : List (Ty N)} {α : Ty N} (s : Stmt N F G σ Γ α)
    (hα : α.isResult = false) : aliasVars s = s.fvs := by
  unfold aliasVars
  have : s.elemOf = none := by
    cases s <;> first | rfl | simp [Ty.isResult] at hα
  rw [this]

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The owned blocks a binding passes on avoid its value, at the frame of `bound_frame`, and
those of the variables it reads but does not alias (`fvs'`) by `helem` -/
theorem bound_kept_alias {ctx : Ctx} {own : Own} {live fvs fvs' : List Nat} {lα : Layout} {s₀ : L.St}
    {m : L.Mem} {ws : List L.Word} (fresh : Bool)
    (hbelow : ∀ q ∈ own, ∀ a, blockAt (s₀.loc q.1).toNat q.2 a → a < top s₀.mem)
    (hav : ∀ a, (if fresh then (· < top s₀.mem) else fun a => fr a ∨ OwnBlock (own.unread ctx fvs) s₀ a) a →
      ¬ fpW m lα ws a)
    (helem : (∃ i ∈ fvs, i ∉ fvs') → ∀ a, OwnBlock own s₀ a → ¬ fpW m lα ws a) :
    ∀ a, OwnBlock (own.kept ctx live fvs' lα) s₀ a → ¬ fpW m lα ws a := by
  rintro a ⟨q, hq, hb⟩ hf
  obtain ⟨hq, -, hnb⟩ := mem_kept.mp hq
  cases fresh with
  | true => exact hav a (by simp only [↓reduceIte]; exact hbelow q hq a hb) hf
  | false =>
    rcases hnb with hnb | hnl
    · exact fpW_noBlock m lα hnb ws a hf
    · by_cases hfv : q.1 ∈ ctxLocals ctx fvs
      · obtain ⟨i, hi, lsq, hlsq, hql⟩ := mem_ctxLocals.mp hfv
        have hni : i ∉ fvs' := fun hi' => hnl (mem_ctxLocals.mpr ⟨i, hi', lsq, hlsq, hql⟩)
        exact helem ⟨i, hi, hni⟩ a ⟨q, hq, hb⟩ hf
      · exact hav a (by simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inr ⟨q, mem_unread.mpr ⟨hq, hfv⟩, hb⟩) hf

set_option maxHeartbeats 16000000 in
include hplat hW hal in
/-- An element read (phase L.5d G6): `Array.index a i` on a variable `a`, into the locals `ls`;
the words of its value are those of an element of the block of `a`, whose blocks are in the
residual footprint of `a`: they avoid the owned blocks -/
theorem elem_read_avoid {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C)
    {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {Γ : List (Ty N)} {α : Ty N}
    (s : Stmt N F G (W₀.instW R C).env Γ (.result α)) {x : Nat} (hel : s.elemOf = some x) {lα : Layout}
    (hlα : layout st.resolve α = .ok lα) {ls : List Nat} (hd : DestOK ctx st lα (.locals ls)) {own' : Own}
    {ss : List L.Stmt} {st' : St N} {out : Out} (h : stmt summ st ctx own' (.locals ls) s = .ok (ss, st', out))
    (hstd : s.std) (hcal : s.callees W₀ R C prog summ) {lv : Nat → Prop} (hlv : ∀ i ∈ s.fvs, lv i)
    (env : Env N (W₀.instW R C).env Γ) (xv : α.denote (W₀.instW R C).env) (hx : s.execU env = some xv) :
    ∃ Nb, ∀ (fr : Nat → Prop) (own : Own) (s₀ s₁ : L.St), CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ →
      OwnInv W₀ R C st.resolve ctx own lv env s₀ → Nb ≤ free s₀.mem → RunsTo prog ss s₀ .normal s₁ →
      ∀ b, OwnBlock own s₀ b → ¬ fpW s₁.mem lα (ls.map s₁.loc) b := by
  cases s with
  | call f targs cargs inputs τ h₁ h₂ args =>
    cases f with
    | crate _ => simp [Stmt.elemOf] at hel
    | prim p =>
    by_cases hp : p = .arrayIndex
    swap
    · exfalso; cases p <;> simp_all [Stmt.elemOf]
    subst hp
    cases args with
    | nil => simp [Stmt.elemOf] at hel
    | @cons τa tys e rest =>
    cases e <;> try simp [Stmt.elemOf] at hel
    rename_i a
    simp only [Stmt.std] at hstd
    simp only [Stmt.callees] at hcal
    have hlv' : ∀ i ∈ (IExprs.cons (.var a) rest).fvs, lv i := fun i hi => hlv i (by simpa [Stmt.fvs] using hi)
    have hip : inPlaceArgs st.resolve own' ctx (FunRef.prim (F := F) .arrayIndex) α (.cons (.var a) rest) = none := by
      simp only [inPlaceArgs]
    simp only [stmt, hip, callOut_prim, Bind.bind, Except.bind] at h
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
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    obtain ⟨xs', hpt, hpo, hout, hls₀', hA, hmodel, hins⟩ :=
      prim_args W₀ R C prog hW hal hplat hres hresC hctxb .arrayIndex targs cargs _ α h₁ h₂ _ hlv' hstd hcal
        hsig hls₀ has
    have hv' : prim as .arrayIndex targs cargs = .ok v := hv
    simp only [CompileL.prim, Bind.bind, Except.bind] at hv'
    split at hv'
    · cases hv'
    rename_i kn hkn
    obtain ⟨kk, nn⟩ := kn
    obtain ⟨⟨le₀, hle₀, rfl⟩, hn', hK'⟩ := primArgs_ok as.st R C (hA.1.res hres) (hA.1.resC hresC) targs cargs kk nn hkn
    split at hv'
    all_goals first | (cases hv'; done) | contradiction | skip
    rename_i a' i' _ hvals
    generalize hlw : loadWords as.st a' i' le₀.size = q at hv'
    obtain ⟨sl, lsv, st₂⟩ := q
    simp only [Pure.pure, Except.pure] at hv'
    cases hv'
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
    simp only [FunRef.sig, FunRef.def, Prim.def, substs, subst, hsc] at hls₀' hins
    obtain ⟨l₁, ls₁, rfl, hl₁, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀'
    obtain ⟨l₂, ls₂, rfl, hl₂, hls₂⟩ := layoutsAt_cons _ _ _ _ hls₁
    obtain rfl := layoutsAt_nil _ _ hls₂
    have hla₀ : layout st.resolve τa = .ok l₁ := by
      rw [layout_eq R C st hres]
      simp only [substs_eq_map, List.map_cons, List.cons.injEq] at hins
      rw [hins.1]; exact hl₁
    rw [hK] at hl₁
    obtain ⟨_, _, le, hlit, hle, hfit, rfl⟩ := layoutAt_array _ _ _ _ hl₁
    cases hlit
    have hle' : layoutAt (layoutF (maxDepth - 1)) ((substs R C targs).getD 0 .unit) = .ok le₀ := hle₀
    rw [← hT, hle] at hle'
    have hlele : le = le₀ := by injection hle'
    subst hlele
    simp only [FunRef.sig, FunRef.def, Prim.def, subst, Ty.result.injEq] at hout
    have hlτ : lα = le := by
      rw [layout_eq R C st hres, hout, hle] at hlα; injection hlα with hl; exact hl.symm
    subst hlτ
    have hpT : (targs.getD 0 .unit).plain := plains_getD targs 0 hpt
    obtain ⟨-, -, hpins, -, -⟩ := checkSig_ok st _ _ _ _ _ hsig
    have hpa₀ : τa.plain := hpins 0 (by simp)
    have hlva : lv a.toNat := hlv _ (by simp [Stmt.fvs, IExprs.fvs, IExpr.fvs])
    obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
    obtain ⟨NA, hrunA⟩ := hrunA env
    refine ⟨NA, fun fr own s₀ s₁ hc hown hfree hrun b hb hf => ?_⟩
    -- the local of `a`, the offset of its block
    obtain ⟨lsa, hlsa, hpla, -⟩ := hown.2.2.2 τa a (.block lα nn) hlva hla₀
    obtain ⟨lsa', hlsa', hra⟩ := hc.vars τa a (.block lα nn) hlva hla₀
    rw [hlsa] at hlsa'; cases hlsa'
    have hlena := rep_len W₀ R C hres hpa₀ hla₀ hra
    obtain ⟨la, rfl⟩ : ∃ la, lsa = [la] := by
      match lsa, hlena with
      | [la], _ => exact ⟨la, rfl⟩
      | [], h => simp [Layout.size] at h
      | _ :: _ :: _, h => simp [Layout.size] at h
    obtain ⟨vs, hvs, rfl⟩ := exprs_var_cons W₀ R C a rest has hlsa
    simp only [List.cons.injEq] at hvals
    obtain ⟨rfl, hvs1⟩ := hvals
    dsimp only at hsA hrange hn₂ hlsl hnd hpA hrA hrunA ⊢
    have hpa : pureE (L.Expr.var la) = true ∧ pureE i' = true := by
      simp only [hvs1, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hpA; exact hpA
    -- the arguments
    obtain ⟨s₁', hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc hfree
    obtain ⟨ys, hys, hcall⟩ := hmodel env
    simp only [RelEnv] at hw₁
    generalize hxe : xs' env = xe at hys hw₁
    cases xe with | cons x₁ xe =>
    cases xe with | cons x₂ xe =>
    cases xe
    obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, hr₄, rfl⟩, hws⟩ : ∃ w₁ w₂,
        RepF (W₀.instW R C) fr s₁'.mem (.block lα nn)
          (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))) x₁ w₁ ∧
        (∃ w₃ w₄, RepF (W₀.instW R C) fr s₁'.mem l₂ (Ty.scalar (.u .Usize)) x₂ w₃ ∧ w₄ = [] ∧ w₂ = w₃ ++ w₄) ∧
        (L.Expr.var la :: vs.vals).map (pval s₁'.loc) = w₁ ++ w₂ := hw₁
    subst hr₄
    obtain ⟨off, rfl, hlenx, htop, -⟩ := Eq.mp (Rep_block (W₀.instW R C) s₁'.mem w₁ lα nn (targs.getD 0 .unit)
      (cargs.getD 0 (.lit 0 (Nat.zero_le _))) x₁) hr₁.1
    obtain ⟨rfl, -⟩ := layoutAt_scalar _ _ _ hl₂ (by decide)
    have hr₃' := Eq.mp (Rep_scalar (W₀.instW R C) s₁'.mem w₃ (.u .Usize) x₂) hr₃.1
    rw [scalarWord_usize hplat x₂] at hr₃'
    subst hr₃'
    rw [hvs1] at hws
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.cons.injEq,
      and_true] at hws
    obtain ⟨hwa, hwi⟩ := hws
    -- the model: the index in bounds
    have happ := fnApply2 (denote_subst _ targs cargs (Ty.array (.var 0) (.var 0))) rfl
      (T := Result (tyAt (Ty.argEnv (W₀.instW R C).env targs cargs).types 0))
      (FunRef.impl (N := N) (F := F) (.prim .arrayIndex) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys x₁ x₂ hys
    have hm : HEq (callImplR (.prim .arrayIndex) targs cargs (τa :: tys) α h₁ h₂
        ((IExprs.cons (.var a) rest).denote env)) (Std.Array.index_usize x₁ x₂) :=
      hcall.trans (happ.trans (heq_array_index (tyAt_denote _ targs 0) (CArg.getD_map_denote _ cargs 0) _ x₁
        (cast_heq _ _) x₂))
    have hτT : α.denote (W₀.instW R C).env = (targs.getD 0 .unit).denote (W₀.instW R C).env :=
      denote_eq_of_subst W₀ R C hout
    rw [Stmt.execU_call] at hx
    obtain ⟨hi, -⟩ := array_index_ok x₁ x₂ _ (ofResult_heq hτT _ _ hm xv hx)
    have hi' : x₂.val < nn := Nat.lt_of_lt_of_eq hi hlenx
    have hn64 : nn < 2 ^ 64 := by have h32 : UScalar.cMax .Usize = 4294967295 := (by decide); omega
    -- the load of the element
    have hok₁ := hfr₁.1.ok
    have hbd : off + x₂.val * lα.size + lα.size ≤ (heap s₁'.mem).size := by
      have : (x₂.val + 1) * lα.size ≤ nn * lα.size := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; have := hok₁.1; omega
    obtain ⟨s₂', hrun₂, hm₂, hout₂, hmap₂⟩ := exec_loadWords prog (.var la) i' hpa.1 hpa.2 lα.size
      (fresh vs.st lα.size).1 hlsl hnd s₁' off x₂.val hwa hwi (by omega) hbd hok₁.2 (fun loc hloc => by
        have hfr' : ∀ e, readsIn ctx st.next vs.st.next e → pval loc e = pval s₁'.loc e := fun e he =>
          pval_frame ctx st.next vs.st.next s₁'.loc loc
            (fun ls' hls' x hx => hloc x (fun hxl => by
              have := hctxb ls' hls' x hx; have := (hrange x hxl).1; have := hsA.1; omega))
            (fun x _ hx2 => hloc x (fun hxl => by have := (hrange x hxl).1; omega)) e he
        exact ⟨hfr' _ (hrA _ (by simp)), hfr' i' (hrA i' (by simp [hvs1]))⟩)
    -- the value into the locals of the destination
    obtain ⟨hndl, hlsl', hlsr⟩ := hd
    obtain ⟨s₃', hrun₃, hm₃, -, hmap₃⟩ := RunsTo.sets prog ls (vars (fresh vs.st lα.size).1)
      (by simp only [vars, List.length_map]; omega) hndl (vars_pure _) s₂' (fun loc hloc e he => by
        simp only [vars, List.mem_map] at he
        obtain ⟨c, hc', rfl⟩ := he
        show loc c = s₂'.loc c
        exact hloc c (fun hcl => by have := (hlsr c hcl).1; have := (hrange c hc').1; have := hsA.1; omega))
    obtain ⟨-, rfl⟩ := RunsTo.det hrun (RunsTo.append (RunsTo.append hrun₁ hrun₂) hrun₃)
    rw [hmap₃, vars_map_pval, hmap₂, hm₃, hm₂] at hf
    -- the element, in the block of `a` at the entry: in the residual footprint of `a`
    have hla₁ : s₁'.loc la = s₀.loc la :=
      hfr₁.2.2 la (hctxb [la] (List.mem_of_getElem? hlsa) la List.mem_cons_self)
    have hoff64 : off < 2 ^ 64 := by have := hok₁.2; omega
    have hoffeq : (s₀.loc la).toNat = off := by
      rw [← hla₁]; simp only [pval] at hwa; rw [hwa, UInt64.toNat_ofNat_of_lt' hoff64]
    obtain ⟨hfpw, -⟩ := hc.fp τa a (.block lα nn) hlva hla₀ hpa₀ [la] hlsa
    have hel₀ : ∀ c, fpW s₀.mem lα (heapWords s₀.mem (off + x₂.val * lα.size) lα.size) c → c < top s₀.mem :=
      fun c hc' => hfpw.1 c (by
        simp only [List.map_cons, List.map_nil]; rw [fpW_block]
        exact Or.inr ⟨x₂.val, hi', by simpa [hoffeq] using hc'⟩)
    have hwk : heapWords s₁'.mem (off + x₂.val * lα.size) lα.size =
        heapWords s₀.mem (off + x₂.val * lα.size) lα.size := by
      rcases Nat.eq_zero_or_pos lα.size with h0 | hpos
      · rw [h0]; rfl
      · apply heapWords_ext hfr₁.1
        have hkn : (x₂.val + 1) * lα.size ≤ nn * lα.size := Nat.mul_le_mul_right _ hi'
        rw [Nat.succ_mul] at hkn
        have hlast := hfpw.1 (off + nn * lα.size - 1) (by
          simp only [List.map_cons, List.map_nil]; rw [fpW_block]
          refine Or.inl ⟨?_, ?_⟩ <;> simp only [List.headD_cons, hoffeq] <;> omega)
        omega
    rw [hwk, fpW_extW hfr₁.1 hel₀ (fun _ h => h.elim)] at hf
    exact hpla hpa₀ b (by
      simp only [List.map_cons, List.map_nil]; rw [fpWO_block]
      exact Or.inr ⟨x₂.val, hi', by simpa [hoffeq] using hf⟩) hb
  | _ => simp [Stmt.elemOf] at hel


omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem free_of_top {m m' : L.Mem} {N₁ : Nat} (hm : (heap m').size = (heap m).size) (ht : top m' ≤ top m + N₁) :
    free m - N₁ ≤ free m' := by
  unfold free; omega

set_option maxHeartbeats 4000000 in
include hplat hW hal in
/-- `let p := s; k` (a statement computing a value which is not a result) -/
theorem letStmt_case {n : Nat} (ihsO : StmtPO (F := F) (G := G) W₀ R C prog summ n) {st : St N}
    (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next)
    {own : Own} {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)} {τ α : Ty N} {Δ : List (Ty N)}
    {hα : α.isResult = false} (s : Stmt N F G (W₀.instW R C).env Γ α) (p : Pat N α Δ)
    (k : Stmt N F G (W₀.instW R C).env (Δ ++ Γ) τ)
    (hsz : sizeOf (Stmt.letStmt (hα := hα) s p k) ≤ n + 1)
    (hdp : ∀ ls, d = .locals ls → τ.value.plain) (hstd : (Stmt.letStmt (hα := hα) s p k).std)
    (hcal : (Stmt.letStmt (hα := hα) s p k).callees W₀ R C prog summ) (ss : List L.Stmt) (st' : St N) (out : Out)
    (h : stmt summ st ctx own d (Stmt.letStmt (hα := hα) s p k) = .ok (ss, st', out))
    (hl : layout st.resolve τ.value = .ok l) :
    StmtResO W₀ R C prog st ctx own (· ∈ (Stmt.letStmt (hα := hα) s p k).fvs) d ss st' l out
      (Stmt.letStmt (hα := hα) s p k).execU := by
  simp only [Stmt.std] at hstd
  simp only [Stmt.callees] at hcal
  simp only [stmt, Bind.bind, Except.bind] at h
  split at h
  · cases h
  rename_i hpα'
  have hpα : α.plain := by simpa using hpα'
  split at h
  · cases h
  rename_i lα hlα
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
  obtain ⟨ss₁, st₂, outS⟩ := r
  have hdls : DestOK ctx st₁ lα (.locals ls) := ⟨hnd, hlsl, fun x hx =>
    ⟨by have := (hrange x hx).2; omega, fun ls' hls' hxl => by
      have := hctxb ls' hls' x hxl; have := (hrange x hx).1; omega⟩⟩
  have hS := ihsO st₁ (hst₁.res hres) (hst₁.resC hresC) ctx (hctxb.mono hst₁.1) _ (.locals ls) lα hdls s
    (by simp at hsz; omega) (fun _ _ => by rw [Ty.value_of_not_result hα]; exact hpα)
    hstd.1 hcal.1 ss₁ st₂ outS hs (by rw [hst₁.2.1, Ty.value_of_not_result hα]; exact hlα)
  split at h
  · cases h
  rename_i vs hvs
  split at h
  · cases h
  rename_i r hk
  obtain ⟨sk, st₃, outk⟩ := r
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hrange' : ∀ x ∈ ls, st.next ≤ x ∧ x < st₁.next := fun x hx =>
    ⟨(hrange x hx).1, by rw [hn₁]; exact (hrange x hx).2⟩
  rw [aliasVars_not_result s hα] at hk
  obtain ⟨hstK, hK⟩ := bindS_run W₀ R C prog hW hal hplat ihsO hres hresC hctxb hd p k (by simp at hsz; omega) hdp
    hstd.2 hcal.2 hpα hlα ls hnd hrange' hst₁ hS.1 s.fvs _ hvs hk hl
  refine ⟨hst₁.trans (hS.1.trans hstK), fun env v hv => ?_⟩
  simp only [Stmt.execU] at hv
  obtain ⟨x, hx, hkx⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨NS, hS'⟩ := hS.2 env x hx
  obtain ⟨NK, hK'⟩ := hK env (Ty.ofValue hα x) v hkx
  refine ⟨NS + NK, fun fr s₀ hc hown hfree => ?_⟩
  have hlvs : ∀ i ∈ s.fvs, i ∈ (Stmt.letStmt (hα := hα) s p k).fvs := fun i hi => by simp [Stmt.fvs, hi]
  have hlive : ∀ i ∈ down Δ.length k.fvs, i ∈ (Stmt.letStmt (hα := hα) s p k).fvs :=
    fun i hi => by simp [Stmt.fvs, hi]
  -- the bound statement, at the frame of its value
  have hcF := bound_frame W₀ R C hW hres s.fvs hlvs hc hown (outS.isEmpty && flatVars Γ s.fvs)
    (fun h => by simp only [Bool.and_eq_true] at h; exact h.2)
  have hownS : OwnInv W₀ R C st.resolve ctx (own.unread ctx (down Δ.length k.fvs)) (· ∈ s.fvs) env s₀ :=
    (hown.filter W₀ R C hres hc _).mono W₀ R C hlvs
  obtain ⟨s₁, hrun₁, hm₁, ht₁, hout₁, hrep₁, hoo₁⟩ := hS' _ s₀ (by rw [hst₁.2.1]; exact hcF)
    (by rw [hst₁.2.1]; exact hownS) (by omega)
  have hrep : RepF (W₀.instW R C) _ s₁.mem lα α (Ty.ofValue hα x) (ls.map s₁.loc) :=
    (RepF_ofValue _ _ _ _ hα x _).mpr hrep₁
  have hfrF : ∀ a, fr a → (if (outS.isEmpty && flatVars Γ s.fvs) then (· < top s₀.mem) else
      fun a => fr a ∨ OwnBlock (own.unread ctx s.fvs) s₀ a) a := by
    intro a ha; split
    · exact hc.below a ha
    · exact Or.inl ha
  have hloc₁ : ∀ ls' ∈ ctx, ∀ y ∈ ls', s₁.loc y = s₀.loc y := fun ls' hls' y hy => by
    have := hctxb ls' hls' y hy
    exact hout₁ y (by have := hst₁.1; omega) (fun hyl => by have := (hrange y hyl).1; omega)
  have hxo : OutOK (own.unread ctx (down Δ.length k.fvs)) s₀ s₁.mem lα (ls.map s₁.loc)
      (if outS.isEmpty && flatVars Γ s.fvs then freshOut lα else outS) := by
    split
    · rename_i hfr'
      refine freshOut_ok (by rw [List.length_map, hlsl]) (hrep.2 hpα).1.1 fun a ha hf => ?_
      exact (hrep.2 hpα).2 a (by rw [if_pos hfr']; exact ha) hf
    · exact hoo₁
  have hrunK := hK' fr s₀ s₁ _ hlive hc hown (hm₁.mono fun y hy => hy) hloc₁
    (by have := free_of_top hm₁.size ht₁; omega) (hrep.frame hfrF)
    (bound_kept _ (fun q hq a ha => (hown.2.1 q hq).2 a ha) fun a ha hf => (hrep.2 hpα).2 a ha hf) hxo
  have hfr₁ : FrameW (fun y => OwnBlock own s₀ y ∨ top s₀.mem ≤ y) st.next NS s₀ s₁ :=
    ⟨hm₁.mono fun y hy => Or.inl (OwnBlock.sub (fun q hq => (mem_unread.mp hq).1) hy), ht₁, fun y hy =>
      hout₁ y (by have := hst₁.1; omega) (fun hyl => by have := (hrange y hyl).1; omega)⟩
  exact DestResW.dropAbove prog (DestResW.after prog hrun₁ hfr₁ (DestResW.mono prog (hst₁.trans hS.1).1 hrunK))


omit [Repr N] [Repr F] [Repr G] [DecidableEq N] in
theorem Stmt.execU_bindStmt {σ : TyEnv} {Γ : List (Ty N)} {α τ : Ty N} {Δ : List (Ty N)}
    (s : Stmt N F G σ Γ (.result α)) (p : Pat N α Δ) (k : Stmt N F G σ (Δ ++ Γ) (.result τ)) (env : Env N σ Γ) :
    (Stmt.bindStmt s p k).execU env = (s.execU env).bind fun x => k.execU ((p.bindEnv x).append env) := by
  simp only [Stmt.execU]

set_option maxHeartbeats 4000000 in
include hplat hW hal in
/-- `let p ← s; k` -/
theorem bindStmt_case {n : Nat} (ihsO : StmtPO (F := F) (G := G) W₀ R C prog summ n) {st : St N}
    (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next)
    {own : Own} {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)} {τ α : Ty N} {Δ : List (Ty N)}
    (s : Stmt N F G (W₀.instW R C).env Γ (.result α)) (p : Pat N α Δ)
    (k : Stmt N F G (W₀.instW R C).env (Δ ++ Γ) (.result τ))
    (hsz : sizeOf (Stmt.bindStmt s p k) ≤ n + 1)
    (hdp : ∀ ls, d = .locals ls → (Ty.result τ).value.plain) (hstd : (Stmt.bindStmt s p k).std)
    (hcal : (Stmt.bindStmt s p k).callees W₀ R C prog summ) (ss : List L.Stmt) (st' : St N) (out : Out)
    (h : stmt summ st ctx own d (Stmt.bindStmt s p k) = .ok (ss, st', out))
    (hl : layout st.resolve (Ty.result τ).value = .ok l) :
    StmtResO W₀ R C prog st ctx own (· ∈ (Stmt.bindStmt s p k).fvs) d ss st' l out
      (Stmt.bindStmt s p k).execU := by
  simp only [Stmt.std] at hstd
  simp only [Stmt.callees] at hcal
  simp only [stmt, Bind.bind, Except.bind] at h
  split at h
  · cases h
  rename_i hpα'
  have hpα : α.plain := by simpa using hpα'
  split at h
  · cases h
  rename_i lα hlα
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
  obtain ⟨ss₁, st₂, outS⟩ := r
  have hdls : DestOK ctx st₁ lα (.locals ls) := ⟨hnd, hlsl, fun x hx =>
    ⟨by have := (hrange x hx).2; omega, fun ls' hls' hxl => by
      have := hctxb ls' hls' x hxl; have := (hrange x hx).1; omega⟩⟩
  have hS := ihsO st₁ (hst₁.res hres) (hst₁.resC hresC) ctx (hctxb.mono hst₁.1) _ (.locals ls) lα hdls s
    (by simp at hsz; omega) (fun _ _ => hpα) hstd.1 hcal.1 ss₁ st₂ outS hs (by rw [hst₁.2.1]; exact hlα)
  split at h
  · cases h
  rename_i vs hvs
  split at h
  · cases h
  rename_i r hk
  obtain ⟨sk, st₃, outk⟩ := r
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hrange' : ∀ x ∈ ls, st.next ≤ x ∧ x < st₁.next := fun x hx =>
    ⟨(hrange x hx).1, by rw [hn₁]; exact (hrange x hx).2⟩
  obtain ⟨hstK, hK⟩ := bindS_run W₀ R C prog hW hal hplat ihsO hres hresC hctxb hd p k (by simp at hsz; omega) hdp
    hstd.2 hcal.2 hpα hlα ls hnd hrange' hst₁ hS.1 (aliasVars s) _ hvs hk hl
  refine ⟨hst₁.trans (hS.1.trans hstK), fun env v hv => ?_⟩
  rw [Stmt.execU_bindStmt] at hv
  obtain ⟨x, hx, hkx⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨NS, hS'⟩ := hS.2 env x hx
  obtain ⟨NK, hK'⟩ := hK env x v hkx
  have hlvs : ∀ i ∈ s.fvs, i ∈ (Stmt.bindStmt s p k).fvs := fun i hi => by simp [Stmt.fvs, hi]
  -- an element read keeps the owned block of its array (phase L.5d G6)
  obtain ⟨NE, hE⟩ : ∃ NE, ∀ (fr : Nat → Prop) (own : Own) (s₀ s₁ : L.St),
      CtxRel (W₀.instW R C) st.resolve ctx (· ∈ (Stmt.bindStmt s p k).fvs) fr env s₀ →
      OwnInv W₀ R C st.resolve ctx own (· ∈ (Stmt.bindStmt s p k).fvs) env s₀ → NE ≤ free s₀.mem →
      RunsTo prog ss₁ s₀ .normal s₁ → (∃ i ∈ s.fvs, i ∉ aliasVars s) →
      ∀ b, OwnBlock own s₀ b → ¬ fpW s₁.mem lα (ls.map s₁.loc) b := by
    cases hel : s.elemOf with
    | none =>
      refine ⟨0, fun _ _ _ _ _ _ _ _ hex => ?_⟩
      obtain ⟨_, hx'⟩ := aliasVars_elem s hex
      rw [hel] at hx'; cases hx'
    | some xx =>
      obtain ⟨NE, hE⟩ := elem_read_avoid W₀ R C prog hW hal hplat (hst₁.res hres) (hst₁.resC hresC)
        (hctxb.mono hst₁.1) s hel (by rw [hst₁.2.1]; exact hlα) hdls hs hstd.1 hcal.1 hlvs env x hx
      exact ⟨NE, fun fr own s₀ s₁ hc hown hfree hrun _ => hE fr own s₀ s₁ (by rw [hst₁.2.1]; exact hc)
        (by rw [hst₁.2.1]; exact hown) hfree hrun⟩
  refine ⟨NS + NK + NE, fun fr s₀ hc hown hfree => ?_⟩
  have hlive : ∀ i ∈ down Δ.length k.fvs, i ∈ (Stmt.bindStmt s p k).fvs :=
    fun i hi => by simp [Stmt.fvs, hi]
  -- the bound statement, at the frame of its value
  have hcF := bound_frame W₀ R C hW hres s.fvs hlvs hc hown (outS.isEmpty && flatVars Γ s.fvs)
    (fun h => by simp only [Bool.and_eq_true] at h; exact h.2)
  have hownS : OwnInv W₀ R C st.resolve ctx (own.unread ctx (down Δ.length k.fvs)) (· ∈ s.fvs) env s₀ :=
    (hown.filter W₀ R C hres hc _).mono W₀ R C hlvs
  obtain ⟨s₁, hrun₁, hm₁, ht₁, hout₁, hrep₁, hoo₁⟩ := hS' _ s₀ (by rw [hst₁.2.1]; exact hcF)
    (by rw [hst₁.2.1]; exact hownS) (by omega)
  have hrep : RepF (W₀.instW R C) _ s₁.mem lα α x (ls.map s₁.loc) := hrep₁
  have hfrF : ∀ a, fr a → (if (outS.isEmpty && flatVars Γ s.fvs) then (· < top s₀.mem) else
      fun a => fr a ∨ OwnBlock (own.unread ctx s.fvs) s₀ a) a := by
    intro a ha; split
    · exact hc.below a ha
    · exact Or.inl ha
  have hloc₁ : ∀ ls' ∈ ctx, ∀ y ∈ ls', s₁.loc y = s₀.loc y := fun ls' hls' y hy => by
    have := hctxb ls' hls' y hy
    exact hout₁ y (by have := hst₁.1; omega) (fun hyl => by have := (hrange y hyl).1; omega)
  have hxo : OutOK (own.unread ctx (down Δ.length k.fvs)) s₀ s₁.mem lα (ls.map s₁.loc)
      (if outS.isEmpty && flatVars Γ s.fvs then freshOut lα else outS) := by
    split
    · rename_i hfr'
      refine freshOut_ok (by rw [List.length_map, hlsl]) (hrep.2 hpα).1.1 fun a ha hf => ?_
      exact (hrep.2 hpα).2 a (by rw [if_pos hfr']; exact ha) hf
    · exact hoo₁
  have hrunK := hK' fr s₀ s₁ _ hlive hc hown (hm₁.mono fun y hy => hy) hloc₁
    (by have := free_of_top hm₁.size ht₁; omega) (hrep.frame hfrF)
    (bound_kept_alias _ (fun q hq a ha => (hown.2.1 q hq).2 a ha) (fun a ha hf => (hrep.2 hpα).2 a ha hf)
      (hE fr own s₀ s₁ hc hown (by omega) hrun₁)) hxo
  have hfr₁ : FrameW (fun y => OwnBlock own s₀ y ∨ top s₀.mem ≤ y) st.next NS s₀ s₁ :=
    ⟨hm₁.mono fun y hy => Or.inl (OwnBlock.sub (fun q hq => (mem_unread.mp hq).1) hy), ht₁, fun y hy =>
      hout₁ y (by have := hst₁.1; omega) (fun hyl => by have := (hrange y hyl).1; omega)⟩
  exact DestResW.weaken prog (by omega) (fun _ _ h => h)
    (DestResW.dropAbove prog (DestResW.after prog hrun₁ hfr₁ (DestResW.mono prog (hst₁.trans hS.1).1 hrunK)))


/-! ### The setters stored in place -/

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- An array owning its block, whose elements avoid it -/
theorem OutOK_block {own : Own} {s₀ : L.St} {m : L.Mem} {le : Layout} {n : Nat} {w : L.Word}
    (hbelow : ∀ a, blockAt w.toNat (n * le.size) a → a < top m)
    (hown : ∀ a, blockAt w.toNat (n * le.size) a → OwnBlock own s₀ a ∨ top s₀.mem ≤ a)
    (hel : ∀ i, i < n → ∀ a, fpW m le (heapWords m (w.toNat + i * le.size) le.size) a →
      ¬ blockAt w.toNat (n * le.size) a) :
    OutOK own s₀ m (.block le n) [w] [(0, n * le.size)] := by
  refine ⟨fun a ha => ?_, fun j e j' e' _ _ hne ha ha' => ?_, fun a hf ho => ?_, fun _ => by simp [Layout.size]⟩
  · rw [ownW_block_one] at ha
    exact ⟨hbelow a ha.2, hown a ha.2⟩
  · rw [ownAt_block] at ha ha'; omega
  · rw [ownW_block_one] at ho
    rw [fpWO_block_one] at hf
    rcases hf with ⟨hn, -⟩ | ⟨i, hi, hfi⟩
    · exact hn ho.1
    · exact hel i hi a hfi ho.2

set_option maxHeartbeats 8000000 in
include hplat hW hal in
/-- The setter of an owned block applied, stored in place (phase L.5d G3.2): the statements
run, writing within the block only, to the offset of the block, which represents the updated
array and owns the block -/
theorem setter_run {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C)
    {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {own : Own} {Γ : List (Ty N)} {β : Ty N}
    (e : IExpr N F G (W₀.instW R C).env Γ β) (hstd : e.std) (hcal : e.callees W₀ R C prog)
    {ev : E (Val N)} {ext : Nat} (hsip : setterInPlace st own ctx e = some (ev, ext)) {v : Val N}
    (hev : ev = .ok v) {lβ : Layout} (hlβ : layout st.resolve β = .ok lβ) :
    StOK st v.st ∧ v.vals.all pureE = true ∧ (∀ e' ∈ v.vals, readsIn ctx st.next v.st.next e') ∧
    ∃ c0 e₀, v.vals = [.var c0] ∧ (c0, e₀) ∈ own ∧ ext ≤ e₀ ∧ c0 ∈ ctxLocals ctx e.fvs ∧
    ∀ env, ∃ Nb, ∀ (fr : Nat → Prop) (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx (· ∈ e.fvs) fr env s₀ →
      Nb ≤ free s₀.mem →
      ∃ s₁, RunsTo prog v.stmts s₀ .normal s₁ ∧ FrameW (blockAt (s₀.loc c0).toNat ext) st.next Nb s₀ s₁ ∧
        RepF (W₀.instW R C) fr s₁.mem lβ β (e.denote env) [s₀.loc c0] ∧
        (∀ a, fpW s₁.mem lβ [s₀.loc c0] a → blockAt (s₀.loc c0).toNat ext a) ∧
        OutOK own s₀ s₁.mem lβ [s₀.loc c0] [(0, ext)] := by
  cases e
  all_goals try (simp [setterInPlace] at hsip; done)
  rename_i α' a f
  simp only [IExpr.std] at hstd
  simp only [IExpr.callees] at hcal
  simp only [setterInPlace] at hsip
  split at hsip
  rotate_left
  · cases hsip
  rename_i c0 c1 le n hlf hlfun
  split at hsip
  rotate_left
  · cases hsip
  rename_i hcond
  simp only [Option.some.injEq, Prod.mk.injEq] at hsip
  obtain ⟨rfl, rfl⟩ := hsip
  simp only [Bind.bind, Except.bind] at hev
  split at hev
  · cases hev
  rename_i va hva
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hev
  subst hev
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hcond
  obtain ⟨⟨⟨hplain', hnb⟩, q, hq, hq1, hq2⟩, hnr⟩ := hcond
  have hplain : (Ty.arrow α' β).plain := hplain'
  -- the types: the setter of an array, the argument an element
  obtain ⟨hpα, hβ⟩ := plain_arrow α' β hplain
  have hlfun' := hlfun
  rw [layout_eq R C st hres] at hlfun'
  simp only [subst] at hlfun'
  rcases layoutAt_arrow _ _ _ _ hlfun' with
    ⟨τ', n', hn', le', hβ', hle, hfit, ⟨hbeq, hl'⟩ | ⟨-, -, hl'⟩⟩ | ⟨_, _, _, _, _, hl'⟩ | ⟨_, _, _, _, _, hl'⟩
  rotate_left
  · cases hl'
  · cases hl'
  · cases hl'
  cases hl'
  rcases hβ with ⟨τ₀, k₀, rfl, hpτ⟩ | ⟨τ₀, rfl, -⟩ | ⟨τ₀, rfl, -⟩
  rotate_left
  · cases hβ'
  · cases hβ'
  simp only [subst, Ty.array.injEq] at hβ'
  obtain ⟨rfl, hk₀⟩ := hβ'
  have hατ : subst R C α' = subst R C τ₀ := Ty.eq_of_beq hbeq
  have hlα : layout st.resolve α' = .ok le := by rw [layout_eq R C st hres, hατ]; exact hle
  have hlτ : layout st.resolve τ₀ = .ok le := by rw [layout_eq R C st hres]; exact hle
  have hl2 := hlβ
  rw [layout_eq R C st hres] at hl2
  simp only [subst] at hl2
  rw [hk₀] at hl2
  obtain ⟨_, _, le₂, hlit, hle₂, _, rfl⟩ := layoutAt_array _ _ _ _ hl2
  cases hlit
  rw [hle] at hle₂; cases hle₂
  have hE := expr_correct W₀ R C prog hW hal hplat (lv := (· ∈ a.fvs)) st hres hresC ctx hctxb a (fun i hi => hi)
    hstd hcal va hva le hlα
  have hlfmem : [c0, c1] ∈ ctx := List.mem_of_getElem? hlf
  have hc0 : c0 < st.next := hctxb _ hlfmem c0 (by simp)
  have hc1 : c1 < st.next := hctxb _ hlfmem c1 (by simp)
  obtain ⟨hsA, hpA, hrA, hrunA⟩ := hE
  refine ⟨hsA, by simp [pureE], fun e' he' => ?_, c0, q.2, rfl, by rw [← hq1]; exact hq, hq2,
    mem_ctxLocals.mpr ⟨f.toNat, by simp [IExpr.fvs], _, hlf, by simp⟩, fun env => ?_⟩
  · simp only [List.mem_singleton] at he'
    subst he'
    exact Or.inl ⟨[c0, c1], hlfmem, by simp⟩
  obtain ⟨NA, hrunA⟩ := hrunA env
  refine ⟨NA, fun fr s₀ hc hfree => ?_⟩
  -- the setter: the array (its block) and the index
  obtain ⟨ls, hls', hrepF⟩ := hc.repF f (by simp [IExpr.fvs]) hlfun
  rw [hlf] at hls'; cases hls'
  have hrep := hrepF.1
  rw [Rep_setter_array] at hrep
  obtain ⟨vv, i, wv, hf, hi, hrv, hws⟩ := hrep
  rw [Rep_block] at hrv
  obtain ⟨off, rfl, hlen, htop, hel⟩ := hrv
  have hwsO := hws
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq, and_true] at hws
  obtain ⟨hw0, hw1⟩ := hws
  have hok₀ := hc.ok
  have hoffl : off < 2 ^ 64 := by have := hok₀.1; have := hok₀.2; omega
  have hoffv : (s₀.loc c0).toNat = off := by rw [hw0]; exact toNat_ofNat_lt hoffl
  -- the argument, at the frame
  obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ (hc.mono fun i hi => by simp [IExpr.fvs, hi]) hfree
  have hok₁ := hfr₁.1.ok
  have hc0₁ : s₁.loc c0 = s₀.loc c0 := hfr₁.2.2 c0 hc0
  have hc1₁ : s₁.loc c1 = s₀.loc c1 := hfr₁.2.2 c1 hc1
  have hlen₅ : (va.vals.map (pval s₁.loc)).length = le.size := rep_len W₀ R C hres hpα hlα hw₁.1
  have hi' : i.val < n := by omega
  have hx₂ : i.val < 2 ^ 64 := by have := i.hBounds; simpa [hplat] using this
  have hni : (i.val + 1) * le.size ≤ n * le.size := Nat.mul_le_mul_right _ hi'
  rw [Nat.succ_mul] at hni
  have hk64 : le.size < 2 ^ 64 := by have := hok₀.1; have := hok₀.2; omega
  have hbound : off + i.val * le.size + le.size ≤ top s₁.mem := by have := hfr₁.1.le_top; omega
  obtain ⟨m₂, hrun₂, hm₂, hwords₂, htop₂⟩ := exec_storeIn prog (.var c0) (.var c1) rfl rfl le.size hk64 va.vals hpA
    (by rw [← List.length_map (f := pval s₁.loc)]; exact hlen₅) s₁ off i.val
    (by show s₁.loc c0 = _; rw [hc0₁, hw0]) (by show s₁.loc c1 = _; rw [hc1₁, hw1]) hx₂ hbound hok₁
  have hslot : ∀ x, blockAt (off + i.val * le.size) le.size x → blockAt off (n * le.size) x := fun x ⟨h1, h2⟩ =>
    ⟨by omega, by omega⟩
  have hm₂' : MemExtW (blockAt off (n * le.size)) s₁.mem m₂ := hm₂.mono hslot
  -- the footprint of the updated array: its block (elements without blocks)
  have hfpb : ∀ x, fpW m₂ (.block le n) [s₀.loc c0] x → blockAt off (n * le.size) x := by
    intro x hx
    rw [hw0, fpW_block_ofNat _ _ _ _ hoffl] at hx
    rcases hx with hx | ⟨j, -, hx⟩
    · exact hx
    · exact absurd hx (fpW_noBlock _ le hnb _ x)
  refine ⟨{ mem := m₂, loc := s₁.loc }, RunsTo.append hrun₁ hrun₂,
    ⟨(MemExtW.mono hfr₁.1 fun _ h => h.elim).trans (by rw [hoffv]; exact hm₂'), by
      show top m₂ ≤ _; rw [htop₂]; exact hfr₁.2.1, hfr₁.2.2⟩, ?_, fun x hx => by rw [hoffv]; exact hfpb x hx, ?_⟩
  · refine RepF.of_rep W₀ R C hres hlβ hm₂.ok ?_ fun hpl x hx hf' => ?_
    swap
    · -- the block, within the setter's footprint
      refine (hrepF.2 hplain).2 x hx ?_
      rw [hwsO, fpW_setter, List.dropLast_concat, fpW_block_ofNat _ _ _ _ hoffl]
      exact Or.inl (hfpb x hf')
    have hA := denote_eq_of_subst W₀ R C hατ
    simp only [IExpr.denote]
    rw [apply_heq_fn hA (f.get env) (Std.Array.set vv i) hf (a.denote env), hw0]
    refine Rep_set_array_in (W₀.instW R C) s₁.mem m₂ le n τ₀ k₀ vv i off hlen
      (Nat.le_trans htop hfr₁.1.le_top) (S := fun _ => False) (fun j hj _ => ?_) _ (va.vals.map (pval s₁.loc)) ?_
      (fun _ h => h.elim) hm₂ hwords₂
    · -- the other elements: as in `s₀`
      have hj' : (j + 1) * le.size ≤ n * le.size := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at hj'
      rw [heapWords_ext hfr₁.1 (by omega)]
      have hfj := Rep_fpW_inst W₀ R C hres hpτ hlτ hok₀ (hel j hj)
      exact fun D m' hm _ => (hfj.2 D m' ((hfr₁.1.mono fun _ h => h.elim).trans hm)
        fun y _ hy => fpW_noBlock _ le hnb _ y hy).1
    · -- the new element
      have hx5 := (Rep_transport W₀ R C hpα hpτ hατ _ _ (cast_heq hA (a.denote env)).symm s₁.mem le _).mp hw₁.1
      have hf5 := Rep_fpW_inst W₀ R C hres hpτ hlτ hok₁ hx5
      exact fun D m' hm _ => (hf5.2 D m' hm fun y _ hy => fpW_noBlock _ le hnb _ y hy).1
  · -- the value owns the block
    refine OutOK_block (fun x hx => ?_) (fun x hx => Or.inl ⟨q, hq, ?_⟩)
      fun j _ x hx => absurd hx (fpW_noBlock _ le hnb _ x)
    · show x < top m₂
      rw [hoffv] at hx
      have := hfr₁.1.le_top; rw [← htop₂] at this
      have := hx.2; omega
    · rw [hoffv] at hx; rw [hq1, hoffv]; exact ⟨hx.1, by have := hx.2; omega⟩

set_option maxHeartbeats 4000000 in
include hplat hW hal in
/-- `let p := e; k` -/
theorem letVal_case {n : Nat} (ihsO : StmtPO (F := F) (G := G) W₀ R C prog summ n) {st : St N}
    (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next)
    {own : Own} {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)} {τ α : Ty N} {Δ : List (Ty N)}
    (e : IExpr N F G (W₀.instW R C).env Γ α) (p : Pat N α Δ) (k : Stmt N F G (W₀.instW R C).env (Δ ++ Γ) τ)
    (hsz : sizeOf (Stmt.letVal e p k) ≤ n + 1)
    (hdp : ∀ ls, d = .locals ls → τ.value.plain) (hstd : (Stmt.letVal e p k).std)
    (hcal : (Stmt.letVal e p k).callees W₀ R C prog summ) (ss : List L.Stmt) (st' : St N) (out : Out)
    (h : stmt summ st ctx own d (.letVal e p k) = .ok (ss, st', out)) (hl : layout st.resolve τ.value = .ok l) :
    StmtResO W₀ R C prog st ctx own (· ∈ (Stmt.letVal e p k).fvs) d ss st' l out (Stmt.letVal e p k).execU := by
  simp only [Stmt.std] at hstd
  simp only [Stmt.callees] at hcal
  simp only [stmt, Bind.bind, Except.bind] at h
  split at h
  · cases h
  rename_i hpα'
  have hpα : α.plain := by simpa using hpα'
  split at h
  · cases h
  rename_i lα hlα
  split at h
  · cases h
  rename_i vo hvo₀
  obtain ⟨v₀, o⟩ := vo
  rw [materialize_eq] at h
  generalize hf : fresh v₀.st v₀.vals.length = q at h
  obtain ⟨stl, st₁⟩ := q
  simp only at h
  have hf' := fresh_spec v₀.st v₀.vals.length
  rw [hf] at hf'; simp only at hf'
  obtain ⟨hnd, hlsl, hrange, hn₁, hr₁, hrC₁⟩ := hf'
  have hst₁ : StOK v₀.st st₁ := ⟨by omega, hr₁, hrC₁⟩
  split at h
  · cases h
  rename_i vs hvs
  split at h
  · cases h
  rename_i r hk
  obtain ⟨sk, st₂, outk⟩ := r
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hlve : ∀ i ∈ e.fvs, i ∈ (Stmt.letVal e p k).fvs := fun i hi => by simp [Stmt.fvs, hi]
  have hlive : ∀ i ∈ down Δ.length k.fvs, i ∈ (Stmt.letVal e p k).fvs := fun i hi => by simp [Stmt.fvs, hi]
  unfold letValue at hvo₀
  split at hvo₀
  · -- the setter of an owned block applied: stored in place (phase L.5d G3.2)
    rename_i ev ext hsip
    simp only [Bind.bind, Except.bind] at hvo₀
    cases ev with
    | error => cases hvo₀
    | ok v =>
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hvo₀
    obtain ⟨rfl, rfl⟩ := hvo₀
    obtain ⟨hsA, hpA, hrA, c0, e₀, hvals, hq, hext, hc0e, hrunS⟩ :=
      setter_run W₀ R C prog hW hal hplat hres hresC hctxb e hstd.1 hcal.1 hsip rfl hlα
    have hst₁' := hsA.trans hst₁
    have hrange' : ∀ x ∈ stl, st.next ≤ x ∧ x < st₁.next := fun x hx =>
      ⟨Nat.le_trans hsA.1 (hrange x hx).1, by rw [hn₁]; exact (hrange x hx).2⟩
    obtain ⟨hstK, hK⟩ := bindS_run W₀ R C prog hW hal hplat ihsO hres hresC hctxb hd p k (by simp at hsz; omega) hdp
      hstd.2 hcal.2 hpα hlα stl hnd hrange' hst₁' (StOK.refl _) e.fvs _ hvs hk hl
    refine ⟨hst₁'.trans hstK, fun env x hx => ?_⟩
    simp only [Stmt.execU] at hx
    obtain ⟨NK, hK'⟩ := hK env (e.denote env) x hx
    obtain ⟨NA, hrunA⟩ := hrunS env
    refine ⟨NA + NK, fun fr s₀ hc hown hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hrep₁, hfp₁, hoo₁⟩ := hrunA fr s₀ (hc.mono hlve) (by omega)
    -- the materialisation: a local holding the offset of the block
    obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog stl v.vals hlsl hnd hpA s₁
      (fun loc hloc e' he' => pval_frame ctx _ _ s₁.loc loc
        (fun ls' hls' x hx => hloc x (fun hxl => by
          have := hctxb ls' hls' x hx; have := (hrange x hxl).1; have := hsA.1; omega))
        (fun x _ hx2 => hloc x (fun hxl => by have := (hrange x hxl).1; omega)) e' (hrA e' he'))
    have hfr₂ : FrameW (blockAt (s₀.loc c0).toNat ext) st.next NA s₀ s₂ := ⟨hm₂ ▸ hfr₁.1, hm₂ ▸ hfr₁.2.1, fun x hx =>
      (hout₂ x (fun hxl => by have := (hrange x hxl).1; have := hsA.1; omega)).trans (hfr₁.2.2 x hx)⟩
    have hloc₂ : ∀ ls ∈ ctx, ∀ y ∈ ls, s₂.loc y = s₀.loc y := fun ls hls y hy => hfr₂.2.2 y (hctxb ls hls y hy)
    obtain ⟨i₀, -, ls₀, hls₀, hc0l⟩ := mem_ctxLocals.mp hc0e
    have hmap : stl.map s₂.loc = [s₀.loc c0] := by
      rw [hmap₂, hvals]
      show [s₁.loc c0] = _
      rw [hfr₁.2.2 c0 (hctxb ls₀ (List.mem_of_getElem? hls₀) c0 hc0l)]
    -- the block written is owned, and not read after
    have hq' := (mem_unread.mp hq).1
    have hD : ∀ y, blockAt (s₀.loc c0).toNat ext y → OwnBlock (own.unread ctx (down Δ.length k.fvs)) s₀ y :=
      fun y hy => ⟨(c0, e₀), hq, by dsimp only; exact ⟨hy.1, by have := hy.2; omega⟩⟩
    have hrep : RepF (W₀.instW R C) fr s₂.mem lα α (e.denote env) (stl.map s₂.loc) := by
      rw [hmap, hm₂]; exact hrep₁
    have hxk : ∀ a, OwnBlock (own.kept ctx (down Δ.length k.fvs) e.fvs lα) s₀ a →
        ¬ fpW s₂.mem lα (stl.map s₂.loc) a := by
      rintro a ⟨q', hq'k, hbq⟩ hf
      obtain ⟨hq'o, -, hnb⟩ := mem_kept.mp hq'k
      rcases hnb with hnb | hnl
      · exact fpW_noBlock _ lα hnb _ a hf
      · rw [hmap, hm₂] at hf
        have hb := hfp₁ a hf
        have hne : q'.1 ≠ c0 := fun he => hnl (he ▸ hc0e)
        exact hown.2.2.1 q' hq'o (c0, e₀) hq' hne a hbq (by dsimp only; exact ⟨hb.1, by have := hb.2; omega⟩)
    have hxo : OutOK (own.unread ctx (down Δ.length k.fvs)) s₀ s₂.mem lα (stl.map s₂.loc) [(0, ext)] := by
      rw [hmap, hm₂]; exact hoo₁
    have hrunK := hK' fr s₀ s₂ _ hlive hc hown (hfr₂.1.mono hD) hloc₂
      (by have := free_of_top hfr₂.1.size hfr₂.2.1; omega) hrep hxk hxo
    exact DestResW.dropAbove prog (DestResW.after prog (RunsTo.append hrun₁ hrun₂)
      (FrameW.mono_W hfr₂ fun y hy => Or.inl (OwnBlock.sub (fun q hq => (mem_unread.mp hq).1) (hD y hy)))
      (DestResW.mono prog hst₁'.1 hrunK))
  -- a value computed
  simp only [Bind.bind, Except.bind] at hvo₀
  split at hvo₀
  · cases hvo₀
  rename_i v hv
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hvo₀
  obtain ⟨rfl, rfl⟩ := hvo₀
  have hA := expr_correct W₀ R C prog hW hal hplat (lv := (· ∈ e.fvs)) st hres hresC ctx hctxb e
    (fun i hi => hi) hstd.1 hcal.1 v hv lα hlα
  have hst₁' := hA.1.trans hst₁
  have hrange' : ∀ x ∈ stl, st.next ≤ x ∧ x < st₁.next := fun x hx =>
    ⟨Nat.le_trans hA.1.1 (hrange x hx).1, by rw [hn₁]; exact (hrange x hx).2⟩
  -- the owned positions of the value: moved out of variables, or a fresh array when it reads
  -- variables without blocks
  have hpαb : α.plainB = true := by simpa using hpα'
  generalize hmvc : (e.isMove && !(moveOut (own.unread ctx (down Δ.length k.fvs)) v.vals).isEmpty) = mv
  have hvo : valOut st.resolve (own.unread ctx (down Δ.length k.fvs)) e v.vals =
      if mv then moveOut (own.unread ctx (down Δ.length k.fvs)) v.vals
      else if flatVars Γ e.fvs then freshOut lα else [] := by
    rw [valOut_eq W₀ R C, freshOutT, hlα, ← hmvc]
    simp only [hpαb, Bool.and_true]
  rw [hvo] at hk
  obtain ⟨hstK, hK⟩ := bindS_run W₀ R C prog hW hal hplat ihsO hres hresC hctxb hd p k (by simp at hsz; omega) hdp
    hstd.2 hcal.2 hpα hlα stl hnd hrange' hst₁' (StOK.refl _) e.fvs _ hvs hk hl
  refine ⟨hst₁'.trans hstK, fun env x hx => ?_⟩
  simp only [Stmt.execU] at hx
  obtain ⟨NK, hK'⟩ := hK env (e.denote env) x hx
  -- an array repeated owns its block (phase L.5d G6)
  obtain ⟨NR, hR⟩ : ∃ NR, ∀ (fr : Nat → Prop) (s₀ s₁ : L.St),
      CtxRel (W₀.instW R C) st.resolve ctx (· ∈ (Stmt.letVal e p k).fvs) fr env s₀ → NR ≤ free s₀.mem →
      RunsTo prog v.stmts s₀ .normal s₁ →
      OutOK (own.unread ctx (down Δ.length k.fvs)) s₀ s₁.mem lα (v.vals.map (pval s₁.loc)) (repeatOut st.resolve e) := by
    by_cases hr : repeatOut st.resolve e = []
    · exact ⟨0, fun _ _ _ _ _ _ => by rw [hr]; exact OutOK_nil _ _ _ _ _⟩
    · exact repeat_owned W₀ R C prog hW hal hplat hres hresC hctxb e hr hlve hstd.1 hcal.1 hv hlα _ env
  obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
  obtain ⟨NA, hrunA⟩ := hrunA env
  refine ⟨NA + NK + NR, fun fr s₀ hc hown hfree => ?_⟩
  -- the value of `e`, at the frame of the binding
  have hcF := bound_frame W₀ R C hW hres e.fvs hlve hc hown (!mv && flatVars Γ e.fvs)
    (fun h => by simp only [Bool.and_eq_true] at h; exact h.2)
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
  have hrep : RepF (W₀.instW R C) (if (!mv && flatVars Γ e.fvs) then (· < top s₀.mem) else
      fun a => fr a ∨ OwnBlock (own.unread ctx e.fvs) s₀ a) s₂.mem lα α (e.denote env) (stl.map s₂.loc) := by
    rw [hmap₂, hm₂]; exact hw₁
  have hfrF : ∀ a, fr a → (if (!mv && flatVars Γ e.fvs) then (· < top s₀.mem) else
      fun a => fr a ∨ OwnBlock (own.unread ctx e.fvs) s₀ a) a := by
    intro a ha; split
    · exact hc.below a ha
    · exact Or.inl ha
  have hxo₀ : OutOK (own.unread ctx (down Δ.length k.fvs)) s₀ s₂.mem lα (stl.map s₂.loc)
      (if mv then moveOut (own.unread ctx (down Δ.length k.fvs)) v.vals
        else if flatVars Γ e.fvs then freshOut lα else []) := by
    by_cases hm : mv = true
    · -- moved: no statement, the words of variables
      rw [if_pos hm]
      have hmv : e.isMove = true := by rw [← hmvc] at hm; simp only [Bool.and_eq_true] at hm; exact hm.1
      have hst := (move_pure (σ := (W₀.instW R C).env) (ctx := ctx) (sizeOf e)).1 e st (Nat.le_refl _) hmv v hv
      rw [hst.1] at hrun₁
      have hs₁ : s₁ = s₀ := (RunsTo.det hrun₁ (RunsTo.nil prog s₀)).2
      rw [hmap₂, hm₂, hs₁]
      have hownS := (hown.filter W₀ R C hres hc (fun q => !(ctxLocals ctx (down Δ.length k.fvs)).contains q.1))
      exact move_ok W₀ R C hres e hmv hpα hv hlα hlve hc hownS
    rw [if_neg hm]
    split
    · rename_i hfl
      refine freshOut_ok (rep_len W₀ R C hres hpα hlα hrep.1) (hrep.2 hpα).1.1 fun a ha hf => ?_
      exact (hrep.2 hpα).2 a (by rw [if_pos (by simp [hm, hfl])]; exact ha) hf
    · exact OutOK_nil _ _ _ _ _
  have hxo : OutOK (own.unread ctx (down Δ.length k.fvs)) s₀ s₂.mem lα (stl.map s₂.loc)
      (if (if mv then moveOut (own.unread ctx (down Δ.length k.fvs)) v.vals
        else if flatVars Γ e.fvs then freshOut lα else []).isEmpty then repeatOut st.resolve e
      else if mv then moveOut (own.unread ctx (down Δ.length k.fvs)) v.vals
        else if flatVars Γ e.fvs then freshOut lα else []) := by
    by_cases hO : (if mv then moveOut (own.unread ctx (down Δ.length k.fvs)) v.vals
        else if flatVars Γ e.fvs then freshOut lα else []).isEmpty = true
    · rw [if_pos hO, hmap₂, hm₂]; exact hR fr s₀ s₁ hc (by omega) hrun₁
    · rw [if_neg hO]; exact hxo₀
  have hrunK := hK' fr s₀ s₂ _ hlive hc hown (hfr₂.1.mono fun _ h => h.elim) hloc₂
    (by have := hfr₂.free_le; omega) (hrep.frame hfrF)
    (bound_kept _ (fun q hq a ha => (hown.2.1 q hq).2 a ha) fun a ha hf => (hrep.2 hpα).2 a ha hf) hxo
  exact DestResW.weaken prog (by omega) (fun _ _ h => h) (DestResW.dropAbove prog (DestResW.after prog
    (RunsTo.append hrun₁ hrun₂) (FrameW.mono_W hfr₂ fun _ h => h.elim) (DestResW.mono prog hst₁'.1 hrunK)))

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

include hplat hW hal in
/-- The call statement storing in place: the arguments as for a primitive, and the store
compiled in place on them -/
theorem inplace_prelude {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C)
    {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {own : Own} {d : Dest} {Γ : List (Ty N)} {lv : Nat → Prop}
    (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N)) (τ : Ty N) (h₁ : _) (h₂ : _)
    (args : IExprs N F G (W₀.instW R C).env Γ inputs) (hlv : ∀ i ∈ args.fvs, lv i) (hstd : args.std)
    (hcal : args.callees W₀ R C prog) {ext : Nat}
    (hip : inPlaceArgs st.resolve own ctx (FunRef.prim (F := F) .arrayUpdate) τ args = some ext)
    (ss : List L.Stmt) (st' : St N) (out : Out)
    (h : stmt summ st ctx own d (.call (.prim .arrayUpdate) targs cargs inputs τ h₁ h₂ args) = .ok (ss, st', out)) :
    ∃ (as v : Val N) (ls₀ : List Layout)
      (xs' : Env N (W₀.instW R C).env Γ →
        Env N (W₀.instW R C).env (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim .arrayUpdate)).inputs)),
      ss = v.stmts ++ yield d v.vals ∧ st' = v.st ∧ out = [(0, ext)] ∧ exprs st ctx args = .ok as ∧
      primInPlace as targs cargs = .ok v ∧ Tys.plainB targs = true ∧ τ.plain ∧
      subst R C (.result τ) = subst R C (subst targs cargs (FunRef.sig (N := N) (F := F) (.prim .arrayUpdate)).output) ∧
      layoutsAt (layoutF (maxDepth - 1))
        (substs R C (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim .arrayUpdate)).inputs)) = .ok ls₀ ∧
      ExprRes W₀ R C prog st ctx lv as (RelEnv W₀ R C ls₀ _ xs') ∧
      (∀ env, ∃ ys : HList (Tys.denote (Ty.argEnv (W₀.instW R C).env targs cargs)
          (FunRef.sig (N := N) (F := F) (.prim .arrayUpdate)).inputs),
        HEq ys (xs' env).toHList ∧
        HEq (callImplR (.prim .arrayUpdate) targs cargs inputs τ h₁ h₂ (args.denote env))
          (Fn.apply (FunRef.impl (N := N) (F := F) (.prim .arrayUpdate) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys)) ∧
      substs R C inputs = substs R C (substs targs cargs (FunRef.sig (N := N) (F := F) (.prim .arrayUpdate)).inputs) ∧
      Tys.plainB inputs = true := by
  simp only [stmt, hip, Bind.bind, Except.bind] at h
  split at h
  · cases h
  rename_i u hsig
  have hplin : Tys.plainB inputs = true :=
    plainB_of_getElem _ (fun j hj => (checkSig_ok st _ _ _ _ _ hsig).2.2.1 j hj)
  split at h
  · cases h
  rename_i ls₀ hls₀
  split at h
  · cases h
  rename_i as has
  split at h
  · cases h
  rename_i v hv
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨xs', hpt, hpo, hout, hls₀', hA, hmodel, hins⟩ :=
    prim_args W₀ R C prog hW hal hplat hres hresC hctxb .arrayUpdate targs cargs inputs τ h₁ h₂ args hlv hstd hcal hsig
      hls₀ has
  exact ⟨as, v, ls₀, xs', rfl, rfl, rfl, has, hv, hpt, hpo, hout, hls₀', hA, hmodel, hins, hplin⟩

set_option maxHeartbeats 8000000 in
include hplat hW hal in
/-- The store in place (phase L.5d G3.2: of any element): from a state whose variable `a`
holds the offset of its block, whose elements and the value stored avoid the block (the
frame of the other arguments), the statements of the call run to a state where the block
represents the updated array, the memory changed at the stored element only; the value is
the offset, its elements avoid the block -/
theorem inplace_run {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C)
    {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {Γ : List (Ty N)} {tys : List (Ty N)} {lv : Nat → Prop}
    (targs : List (Ty N)) (cargs : List CArg) (τ : Ty N) (h₁ : _) (h₂ : _)
    (a : Var N Γ τ) (rest : IExprs N F G (W₀.instW R C).env Γ tys)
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
        HEq (callImplR (.prim .arrayUpdate) targs cargs (τ :: tys) τ h₁ h₂ ((IExprs.cons (.var a) rest).denote env))
          (Fn.apply (FunRef.impl (N := N) (F := F) (.prim .arrayUpdate) (Ty.argEnv (W₀.instW R C).env targs cargs)) ys))
    {le : Layout} {n : Nat} (hl : layout st.resolve τ = .ok (.block le n)) {la : Nat} (hla : ctx[a.toNat]? = some [la])
    (hav : lv a.toNat)
    {vs : Val N} (hvs : exprs st ctx rest = .ok vs) {lsr : List Layout}
    (hR : ExprRes W₀ R C prog st ctx (· ∈ rest.fvs) vs (RelEnv W₀ R C lsr tys (fun env => rest.denote env)))
    (hpr : Tys.plainB tys = true) (hlsr : layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok lsr)
    (hlsr' : lsr = ls₀.tail) :
    ∀ (env : Env N (W₀.instW R C).env Γ) (y : τ.denote (W₀.instW R C).env),
      (Stmt.call (.prim .arrayUpdate) targs cargs (τ :: tys) τ h₁ h₂ (.cons (.var a) rest)).execU env = some y →
      ∃ Nb, ∀ (fr : Nat → Prop) (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ →
        CtxRel (W₀.instW R C) st.resolve ctx (· ∈ rest.fvs)
          (fun x => fr x ∨ blockAt (s₀.loc la).toNat (n * le.size) x) env s₀ →
        (∀ j, j < n → ∀ x, fpW s₀.mem le (heapWords s₀.mem ((s₀.loc la).toNat + j * le.size) le.size) x →
          ¬ blockAt (s₀.loc la).toNat (n * le.size) x) →
        Nb ≤ free s₀.mem →
        ∃ (s₁ : L.St), RunsTo prog v.stmts s₀ .normal s₁ ∧
          FrameW (blockAt (s₀.loc la).toNat (n * le.size)) st.next Nb s₀ s₁ ∧
          v.vals.map (pval s₁.loc) = [s₀.loc la] ∧ RepF (W₀.instW R C) fr s₁.mem (.block le n) τ y [s₀.loc la] ∧
          ∀ x, fpWO s₁.mem (.block le n) [s₀.loc la] (outP [(0, n * le.size)]) x →
            ¬ blockAt (s₀.loc la).toNat (n * le.size) x := by
  obtain ⟨vs', hvs', rfl⟩ := exprs_var_cons W₀ R C a rest has hla
  rw [hvs] at hvs'; cases hvs'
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
  obtain ⟨_, _, le', hlit, hle, hfit, rfl⟩ := layoutAt_array _ _ _ _ hl₁
  cases hlit
  have hle' : layoutAt (layoutF (maxDepth - 1)) ((substs R C targs).getD 0 .unit) = .ok le₀ := hle₀
  rw [← hT, hle] at hle'
  have hlele : le' = le₀ := by injection hle'
  subst hlele
  rw [hle] at hl₃
  have hl3 : l₃ = le' := by injection hl₃ with h; exact h.symm
  subst hl3
  simp only [FunRef.sig, FunRef.def, Prim.def, subst, hsc, Ty.result.injEq] at hout
  have hlτ : Layout.block le n = .block l₃ nn := by
    rw [layout_eq R C st hres, hout, hK, layoutAt_array_ok _ _ nn hn' l₃ hle hfit] at hl
    injection hl with hl; exact hl.symm
  injection hlτ with hle₃ hn₃
  subst hle₃ hn₃
  have hpT : (targs.getD 0 .unit).plain := plains_getD targs 0 hpt
  have hlT : layout st.resolve (targs.getD 0 .unit) = .ok le := by rw [layout_eq R C st hres]; exact hle
  subst hlsr'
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
  have hm : HEq (callImplR (.prim .arrayUpdate) targs cargs (τ :: tys) τ h₁ h₂ ((IExprs.cons (.var a) rest).denote env))
      (Std.Array.update x₁ x₂ x₃) :=
    hcall.trans (happ.trans (heq_array_update (tyAt_denote _ targs 0) (CArg.getD_map_denote _ cargs 0) _ x₁
      (cast_heq _ _) x₂ _ x₃ (cast_heq _ _)))
  have hτT : τ.denote (W₀.instW R C).env =
      (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))).denote (W₀.instW R C).env :=
    denote_eq_of_subst W₀ R C hout
  obtain ⟨hi, hrv⟩ := array_update_ok x₁ x₂ x₃ _ (ofResult_heq hτT _ _ hm r hr)
  have hx₂ : x₂.val < 2 ^ 64 := by have := x₂.hBounds; simpa [hplat] using this
  have hlen1 : (Std.Array.val x₁).length = n := (Std.Array.property x₁).trans (carg0_val W₀ R C cargs n hn' hK')
  have hi' : x₂.val < n := Nat.lt_of_lt_of_eq hi hlen1
  obtain ⟨NA, hrunA⟩ := hA.2.2.2 env
  obtain ⟨NR, hrunR⟩ := hR.2.2.2 env
  refine ⟨NA + NR, fun fr s₀ hc hcR helem hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc (by omega)
  have hok₁ := hfr₁.1.ok
  -- the arguments at `s₁`: the array (its block), the index, the element
  simp only [RelEnv] at hw₁
  rw [hxe] at hw₁
  obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, ⟨w₅, w₆, hr₅, hr₆, rfl⟩, rfl⟩, hws⟩ : ∃ w₁ w₂,
      RepF (W₀.instW R C) fr s₁.mem (.block le n)
        (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))) x₁ w₁ ∧
      (∃ w₃ w₄, RepF (W₀.instW R C) fr s₁.mem l₂ (Ty.scalar (.u .Usize)) x₂ w₃ ∧
        (∃ w₅ w₆, RepF (W₀.instW R C) fr s₁.mem le (targs.getD 0 .unit) x₃ w₅ ∧ w₆ = [] ∧ w₄ = w₅ ++ w₆) ∧
        w₂ = w₃ ++ w₄) ∧
      (L.Expr.var la :: vs.vals).map (pval s₁.loc) = w₁ ++ w₂ := hw₁
  subst hr₆
  have hr₁c := hr₁
  obtain ⟨off, rfl, hlenx, htop, hel⟩ := Eq.mp (Rep_block (W₀.instW R C) s₁.mem w₁ le n (targs.getD 0 .unit)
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
  rw [hoffv] at hcR helem ⊢
  -- the other arguments at the frame of the block: the element stored avoids it
  obtain ⟨s₁', hrun₁', hfr₁', hwR⟩ := hrunR _ s₀ hcR (by omega)
  obtain ⟨-, rfl⟩ := RunsTo.det hrun₁ hrun₁'
  have hxav : ∀ x, blockAt off (n * le.size) x → ¬ fpW s₁.mem le w₅ x := by
    intro x hx hf
    have hav := RepEnvF.avoid W₀ R C hwR hpr hlsr x (Or.inr hx)
    rw [hvs'] at hav
    simp only [List.map_cons, List.tail_cons, hwi, hxv] at hav
    apply hav
    show fpWs s₁.mem [Layout.word, le] ([UInt64.ofNat x₂.val] ++ w₅) x
    rw [fpWs_cons_append s₁.mem .word [le] [UInt64.ofNat x₂.val] w₅ (by simp [Layout.size]),
      fpWs_one s₁.mem le w₅ hlen₅]
    exact Or.inr hf
  -- the elements avoid the block (as in `s₀`: the arguments write nothing below its top)
  obtain ⟨lsa, hlsa, hra⟩ := hc.vars τ a (.block le n) hav hl
  rw [hla] at hlsa; cases hlsa
  have hfa := Rep_fpW_inst W₀ R C hres hpτ hl hc.ok hra
  simp only [List.map_cons, List.map_nil] at hfa
  have hblk : ∀ x, blockAt off (n * le.size) x → x < top s₀.mem := fun x hx =>
    hfa.1 x (by rw [fpW_block_one, hoffv]; exact Or.inl hx)
  have hhw : ∀ j, j < n → heapWords s₁.mem (off + j * le.size) le.size = heapWords s₀.mem (off + j * le.size) le.size :=
    fun j hj => heapWords_agree hj fun x hx => hfr₁.1.below x (hblk x hx) id
  have helem₁ : ∀ j, j < n → ∀ x, fpW s₁.mem le (heapWords s₁.mem (off + j * le.size) le.size) x →
      ¬ blockAt off (n * le.size) x := by
    intro j hj x hf
    rw [hhw j hj] at hf
    have hb0 : ∀ y, fpW s₀.mem le (heapWords s₀.mem (off + j * le.size) le.size) y → y < top s₀.mem := fun y hy =>
      hfa.1 y (by rw [fpW_block_one, hoffv]; exact Or.inr ⟨j, hj, hy⟩)
    rw [fpW_extW hfr₁.1 hb0 (fun _ h => h.elim)] at hf
    exact helem j hj x hf
  -- the store
  have hk64 : le.size < 2 ^ 64 := by
    have : (x₂.val + 1) * le.size ≤ n * le.size := Nat.mul_le_mul_right _ hi'
    rw [Nat.succ_mul] at this
    have := hok₁.1; have := hok₁.2; omega
  have hbound : off + x₂.val * le.size + le.size ≤ top s₁.mem := by
    have : (x₂.val + 1) * le.size ≤ n * le.size := Nat.mul_le_mul_right _ hi'
    rw [Nat.succ_mul] at this; omega
  obtain ⟨m₂, hrun₂, hm₂, hwords₂, htop₂⟩ := exec_storeIn prog (.var la) i' rfl hpa.2.1 le.size hk64 xv hpa.2.2
    (by rw [← List.length_map (f := pval s₁.loc), hxv]; exact hlen₅) s₁ off x₂.val hwa hwi hx₂ hbound hok₁
  have hslot : ∀ x, blockAt (off + x₂.val * le.size) le.size x → blockAt off (n * le.size) x := fun x ⟨h1, h2⟩ => by
    have : (x₂.val + 1) * le.size ≤ n * le.size := Nat.mul_le_mul_right _ hi'
    rw [Nat.succ_mul] at this
    exact ⟨by omega, by omega⟩
  have hm₂' : MemExtW (blockAt off (n * le.size)) s₁.mem m₂ := hm₂.mono hslot
  -- the elements in the memory after the store: the others unchanged, the new one
  have hel₂ : ∀ j, j < n → ∀ x, fpW m₂ le (heapWords m₂ (off + j * le.size) le.size) x →
      (j = x₂.val ∧ fpW s₁.mem le w₅ x) ∨ (j ≠ x₂.val ∧ fpW s₁.mem le (heapWords s₁.mem (off + j * le.size) le.size) x) := by
    intro j hj x hf
    have hjk : (j + 1) * le.size ≤ n * le.size := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at hjk
    by_cases hji : j = x₂.val
    · subst hji
      rw [hwords₂, hxv] at hf
      have hb5 : ∀ y, fpW s₁.mem le w₅ y → y < top s₁.mem := (hr₅.2 hpT).1.1
      rw [fpW_extW hm₂ hb5 (fun y hy hf' => hxav y (hslot y hy) hf')] at hf
      exact Or.inl ⟨rfl, hf⟩
    · have hw : heapWords m₂ (off + j * le.size) le.size = heapWords s₁.mem (off + j * le.size) le.size :=
        heapWords_extW hm₂ (by omega) fun y h1 h2 ⟨h3, h4⟩ => by
          rcases Nat.lt_or_gt_of_ne hji with h | h
          · have : (j + 1) * le.size ≤ x₂.val * le.size := Nat.mul_le_mul_right _ h
            rw [Nat.succ_mul] at this; omega
          · have : (x₂.val + 1) * le.size ≤ j * le.size := Nat.mul_le_mul_right _ h
            rw [Nat.succ_mul] at this; omega
      rw [hw] at hf
      have hbj : ∀ y, fpW s₁.mem le (heapWords s₁.mem (off + j * le.size) le.size) y → y < top s₁.mem :=
        fun y hy => ((hr₁c.2 (by simpa [Ty.plain, Ty.plainB] using hpT)).1.1 y
          (by rw [fpW_block_ofNat _ _ _ _ hoffl]; exact Or.inr ⟨j, hj, hy⟩))
      rw [fpW_extW hm₂ hbj (fun y hy hf' => helem₁ j hj y hf' (hslot y hy))] at hf
      exact Or.inr ⟨hji, hf⟩
  have hpA : (Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))).plain := by
    simpa [Ty.plain, Ty.plainB] using hpT
  refine ⟨{ mem := m₂, loc := s₁.loc }, RunsTo.append hrun₁ hrun₂,
    ⟨(MemExtW.mono hfr₁.1 fun _ h => h.elim).trans hm₂', by
      show top m₂ ≤ _; rw [htop₂]; have := hfr₁.2.1; omega, hfr₁.2.2⟩,
    by show [s₁.loc la] = [s₀.loc la]; rw [hla₀], ?_, ?_⟩
  · rw [hoff₀]
    refine RepF.of_rep W₀ R C hres hl hm₂.ok ?_ fun _ x hx hf => ?_
    swap
    · rw [fpW_block_ofNat _ _ _ _ hoffl] at hf
      rcases hf with hb | ⟨j, hj, hfj⟩
      · exact (hr₁c.2 hpA).2 x hx ((fpW_block_ofNat _ _ _ _ hoffl x).mpr (Or.inl hb))
      · rcases hel₂ j hj x hfj with ⟨-, hf5⟩ | ⟨-, hfj'⟩
        · exact (hr₅.2 hpT).2 x hx hf5
        · exact (hr₁c.2 hpA).2 x hx ((fpW_block_ofNat _ _ _ _ hoffl x).mpr (Or.inr ⟨j, hj, hfj'⟩))
    refine (Rep_transport W₀ R C (α' := Ty.array (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _))))
      hpτ hpA hout r _ ((cast_heq _ r).symm.trans (heq_of_eq hrv)) m₂ _ _).mpr ?_
    have hlenx' : (Std.Array.val x₁).length = n := hlenx
    refine Rep_set_array_in (W₀.instW R C) s₁.mem m₂ le n (targs.getD 0 .unit) (cargs.getD 0 (.lit 0 (Nat.zero_le _)))
      x₁ x₂ off hlenx' htop (S := fun y => ¬ blockAt off (n * le.size) y) (fun j hj _ => ?_)
      x₃ (xv.map (pval s₁.loc)) ?_ (fun y hy hb => hy (hslot y hb)) hm₂ hwords₂
    · have hfj := Rep_fpW_inst W₀ R C hres hpT hlT hok₁ (hel j hj)
      exact fun D m' hm hD => (hfj.2 D m' hm fun y hy hf => hD y hy (helem₁ j (by omega) y hf)).1
    · rw [hxv]
      have hf5 := (hr₅.2 hpT).1
      exact fun D m' hm hD => (hf5.2 D m' hm fun y hy hf => hD y hy (fun hb => hxav y hb hf)).1
  · intro x hx
    rw [hoff₀, fpWO_block_one, toNat_ofNat_lt hoffl] at hx
    rcases hx with ⟨hn, -⟩ | ⟨j, hj, hfj⟩
    · exact absurd ⟨_, List.mem_singleton_self _, Nat.le_refl _⟩ hn
    · rcases hel₂ j hj x hfj with ⟨-, hf5⟩ | ⟨-, hfj'⟩
      · exact fun hb => hxav x hb hf5
      · exact helem₁ j hj x hfj'

set_option maxHeartbeats 4000000 in
include hplat hW hal in
/-- The call storing in place into an owned block -/
theorem inplace_case {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C)
    {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {own : Own} {d : Dest} {l : Layout} (hd : DestOK ctx st l d)
    {Γ : List (Ty N)} {τ : Ty N} (f : FunRef F) (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N))
    (h₁ : _) (h₂ : _) (args : IExprs N F G (W₀.instW R C).env Γ inputs) {ext : Nat}
    (hip : inPlaceArgs st.resolve own ctx f τ args = some ext)
    (hstd : (Stmt.call f targs cargs inputs τ h₁ h₂ args).std)
    (hcal : (Stmt.call f targs cargs inputs τ h₁ h₂ args).callees W₀ R C prog summ) (ss : List L.Stmt) (st' : St N)
    (out : Out) (h : stmt summ st ctx own d (Stmt.call f targs cargs inputs τ h₁ h₂ args) = .ok (ss, st', out))
    (hl : layout st.resolve (Ty.result τ).value = .ok l) :
    StmtResO W₀ R C prog st ctx own (· ∈ (Stmt.call f targs cargs inputs τ h₁ h₂ args).fvs) d ss st' l out
      (Stmt.call f targs cargs inputs τ h₁ h₂ args).execU := by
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
  simp only [inPlaceArgs] at hip
  split at hip
  rotate_left
  · cases hip
  rename_i la le n hla hlτ
  split at hip
  rotate_left
  · cases hip
  rename_i hcond
  simp only [Option.some.injEq] at hip
  subst hip
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hcond
  obtain ⟨⟨⟨p₀, hp₀, hp₀1, hp₀2⟩, hnr⟩, hbeq⟩ := hcond
  obtain rfl : τa = τ := Ty.eq_of_beq hbeq
  have hnr' : la ∉ ctxLocals ctx rest.fvs := by
    intro hm; rw [List.contains_iff_mem.mpr hm] at hnr; cases hnr
  simp only [Stmt.std] at hstd
  simp only [Stmt.callees] at hcal
  simp only [Ty.value] at hl
  rw [hlτ] at hl; cases hl
  obtain ⟨as, v, ls₀, xs', rfl, rfl, rfl, has, hv, hpt, hpτ, hout, hls₀, hA, hmodel, hins, hplin⟩ :=
    inplace_prelude W₀ R C prog hW hal hplat hres hresC hctxb (lv := (· ∈ (Stmt.call (.prim .arrayUpdate) targs cargs
      (τa :: tys) τa h₁ h₂ (.cons (.var a) rest)).fvs)) targs cargs _ τa h₁ h₂ _ (fun i hi => by simpa [Stmt.fvs] using hi)
      hstd hcal hip' ss st' out h
  -- the value and the state of the store
  obtain ⟨vs, hvs, has'⟩ := exprs_var_cons W₀ R C a rest has hla
  have hv' := hv
  simp only [primInPlace, Bind.bind, Except.bind] at hv'
  split at hv'
  · cases hv'
  split at hv'
  all_goals first | (cases hv'; done) | skip
  rename_i a' i' xv hvals
  simp only [Pure.pure, Except.pure] at hv'
  cases hv'
  have ha' : a' = .var la := by rw [has'] at hvals; simp only [List.cons.injEq] at hvals; exact hvals.1.symm
  subst ha'
  -- the other arguments: their values, at their layouts
  rw [← hins] at hls₀
  simp only [substs] at hls₀
  obtain ⟨l₀, lsr, rfl, -, hlsr⟩ := layoutsAt_cons _ _ _ _ hls₀
  have hlsr' : layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok lsr := by
    simpa [substs] using hlsr
  have hstdr : rest.std := by simp only [IExprs.std] at hstd; exact hstd.2
  have hcalr : rest.callees W₀ R C prog := by simp only [IExprs.callees] at hcal; exact hcal.2
  have hR := (expr_correct_aux W₀ R C prog hW hal hplat (sizeOf rest)).2.1 st hres hresC ctx hctxb (· ∈ rest.fvs)
    rest (fun i hi => hi) (Nat.le_refl _) hstdr hcalr vs hvs lsr hlsr'
  have hpr : Tys.plainB tys = true := by simp only [Tys.plainB, Bool.and_eq_true] at hplin; exact hplin.2
  have hav : (· ∈ (Stmt.call (.prim .arrayUpdate) targs cargs (τa :: tys) τa h₁ h₂ (.cons (.var a) rest)).fvs)
      a.toNat := by simp [Stmt.fvs, IExprs.fvs, IExpr.fvs]
  refine ⟨hA.1, fun env y hy => ?_⟩
  obtain ⟨Nb, hrun⟩ := inplace_run W₀ R C prog hW hal hplat hres hresC hctxb targs cargs τa h₁ h₂ a rest has hv
    hpt hpτ hout (by rw [← hins]; simpa [substs] using hls₀) hA hmodel hlτ hla hav hvs hR hpr hlsr' rfl env y hy
  refine ⟨Nb, fun fr s₀ hc hown hfree => ?_⟩
  have hsub : ∀ x, blockAt (s₀.loc la).toNat (n * le.size) x → blockAt (s₀.loc p₀.1).toNat p₀.2 x :=
    fun x hx => by rw [hp₀1]; exact ⟨hx.1, by have := hx.2; omega⟩
  -- the other arguments do not read the block
  have hcR : CtxRel (W₀.instW R C) st.resolve ctx (· ∈ rest.fvs)
      (fun x => fr x ∨ blockAt (s₀.loc la).toNat (n * le.size) x) env s₀ := by
    have hc' := hc.mono (lv' := (· ∈ rest.fvs)) fun i hi => by simp [Stmt.fvs, IExprs.fvs, hi]
    refine hc'.reframe _ (fun x hx => hx.elim (hc.below x) fun hb => (hown.2.1 p₀ hp₀).2 x (hsub x hb))
      fun τ' v l' hv hl' hpl ls hls x hx hf => ?_
    rcases hx with hx | hx
    · exact (hc'.fp τ' v l' hv hl' hpl ls hls).2 x hx hf
    · exact OwnInv.fpW_avoid W₀ R C hres (hown.mono W₀ R C fun i hi => by simp [Stmt.fvs, IExprs.fvs, hi]) hc' v hv hl'
        hpl hls (D := [p₀]) (fun q hq => by
          simp only [List.mem_singleton] at hq; subst hq
          exact ⟨hp₀, fun hm => hnr' (mem_ctxLocals.mpr ⟨_, hv, ls, hls, by rw [← hp₀1]; exact hm⟩)⟩)
        ⟨p₀, List.mem_singleton_self _, hsub x hx⟩ hf
  -- the elements of the array do not read its block
  have helem : ∀ j, j < n → ∀ x, fpW s₀.mem le (heapWords s₀.mem ((s₀.loc la).toNat + j * le.size) le.size) x →
      ¬ blockAt (s₀.loc la).toNat (n * le.size) x := by
    intro j hj x hf hx
    obtain ⟨ls, hls, hpl, -⟩ := hown.2.2.2 τa a (.block le n) hav hlτ
    rw [hla] at hls; cases hls
    refine hpl hpτ x ?_ ⟨p₀, hp₀, hsub x hx⟩
    rw [List.map_cons, List.map_nil, fpWO_block_one]
    exact Or.inr ⟨j, hj, hf⟩
  obtain ⟨s₁, hrun₁, hfr₁, hvals₁, hrep, hres₁⟩ := hrun fr s₀ hc hcR helem hfree
  -- the block written is owned
  have hD : ∀ x, blockAt (s₀.loc la).toNat (n * le.size) x → OwnBlock own s₀ x :=
    fun x hx => ⟨p₀, hp₀, hsub x hx⟩
  have hdone := DestResW.after prog hrun₁ (FrameW.mono_W hfr₁ hD)
    (yield_ok prog hd [.var la] as.st.next (by simp [pureE]) (fun e he => by
        simp only [List.mem_singleton] at he
        subst he
        exact Or.inl ⟨[la], List.mem_of_getElem? hla, by simp⟩)
      (fun _ _ => rfl) s₁ hfr₁.1.ok
      (fun m ws => RepF (W₀.instW R C) fr m (.block le n) τa y ws ∧
        OutOK own s₀ m (.block le n) ws [(0, n * le.size)])
      (by
        rw [hvals₁]
        refine ⟨hrep, OutOK_block (fun x hx => (hrep.2 hpτ).1.1 x (by rw [fpW_block_one]; exact Or.inl hx))
          (fun x hx => Or.inl (hD x hx)) fun i hi x hf hx => hres₁ x ?_ hx⟩
        rw [fpWO_block_one]; exact Or.inr ⟨i, hi, hf⟩))
  rw [Nat.add_zero] at hdone
  exact hdone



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
    (ss : List L.Stmt) (st' : St N) {out : Out}
    (h : stmt summ st ctx [] d (.call (.prim .arrayUpdate) targs cargs inputs τ h₁ h₂ args) = .ok (ss, st', out))
    {l : Layout} (hl : layout st.resolve τ = .ok l) :
    ∃ v : Val N, ss = v.stmts ++ yield d v.vals ∧ st' = v.st ∧ StOK st v.st ∧ v.vals.all pureE = true ∧
      (∀ e ∈ v.vals, readsIn ctx st.next v.st.next e) ∧ v.vals.length = 1 ∧
      ∀ (env : Env N (W₀.instW R C).env Γ) (r : τ.denote (W₀.instW R C).env),
        (Stmt.call (.prim .arrayUpdate) targs cargs inputs τ h₁ h₂ args).execU env = some r →
        ∃ Nb, ∀ (fr : Nat → Prop) (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ → Nb ≤ free s₀.mem →
        ∃ (s₁ : L.St) (le : Layout) (n off : Nat), l = .block le n ∧ RunsTo prog v.stmts s₀ .normal s₁ ∧
          Frame st.next Nb s₀ s₁ ∧ v.vals.map (pval s₁.loc) = [UInt64.ofNat off] ∧ top s₀.mem ≤ off ∧
          off + n * le.size ≤ top s₁.mem ∧ RepF (W₀.instW R C) fr s₁.mem l τ r [UInt64.ofNat off] ∧
          ∀ j, j < n → ∀ x, fpW s₁.mem le (heapWords s₁.mem (off + j * le.size) le.size) x → x < off := by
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
  obtain ⟨s₁, hrun₁, hfr₁, off, offv, wx, we, hws, hfresh, hoff, ⟨rfl, hlenx, htopv, hel, hrx⟩, hidxw, hothers,
    m₁, hm₁, htm₁, ⟨-, -, htopv₁, hel₁, hrx₁⟩⟩ := hrun' fr s₀ hc hfree
  refine ⟨s₁, l₃, nn, off, rfl, hrun₁, hfr₁, by simpa using hws, hfresh, hoff, ?_, fun j hj x hf => ?_⟩
  swap
  · -- the elements were in the arena before the copy
    have hoffl : off < 2 ^ 64 := by have := hfr₁.1.ok.1; have := hfr₁.1.ok.2; omega
    by_cases hji : j = x₂.val
    · subst hji
      rw [hidxw] at hf
      have hfx := (hrx₁.2 hpT).1
      rw [fpW_extW hm₁ hfx.1 (fun _ h => h.elim)] at hf
      have := hfx.1 x hf; omega
    · have hjk : (j + 1) * l₃.size ≤ nn * l₃.size := Nat.mul_le_mul_right _ hj
      rw [Nat.succ_mul] at hjk
      rw [hothers j hj hji, heapWords_ext hm₁ (by omega)] at hf
      have hfj := (hel₁ j (by omega)).2 hpT
      rw [fpW_extW hm₁ hfj.1.1 (fun _ h => h.elim)] at hf
      have := hfj.1.1 x hf; omega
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

/-- Without a store in place, a call of a primitive compiles as without owned locals -/
theorem stmt_call_none {Γ : List (Ty N)} {st : St N} {ctx : Ctx} {own : Own} {d : Dest} (p : Prim)
    (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N)) (τ : Ty N) (h₁ : _) (h₂ : _)
    (args : IExprs N F G (W₀.instW R C).env Γ inputs) (hip : inPlaceArgs st.resolve own ctx (.prim p) τ args = none) :
    stmt summ st ctx own d (.call (.prim p) targs cargs inputs τ h₁ h₂ args) =
      stmt summ st ctx [] d (.call (.prim p) targs cargs inputs τ h₁ h₂ args) := by
  simp only [stmt, hip, inPlaceArgs_nil]

set_option maxHeartbeats 4000000 in
include hplat hW hal in
/-- The store by copy: a fresh block, owned -/
theorem copy_case {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C)
    {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {own : Own} {d : Dest} {l : Layout} (hd : DestOK ctx st l d)
    {Γ : List (Ty N)} {τ : Ty N} (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N))
    (h₁ : _) (h₂ : _) (args : IExprs N F G (W₀.instW R C).env Γ inputs)
    (hip : inPlaceArgs st.resolve own ctx (.prim .arrayUpdate) τ args = none)
    (hstd : (Stmt.call (.prim .arrayUpdate) targs cargs inputs τ h₁ h₂ args).std)
    (hcal : (Stmt.call (.prim .arrayUpdate) targs cargs inputs τ h₁ h₂ args).callees W₀ R C prog summ)
    (ss : List L.Stmt) (st' : St N) (out : Out)
    (h : stmt summ st ctx own d (Stmt.call (.prim .arrayUpdate) targs cargs inputs τ h₁ h₂ args) = .ok (ss, st', out))
    (hl : layout st.resolve (Ty.result τ).value = .ok l) :
    StmtResO W₀ R C prog st ctx own (· ∈ (Stmt.call (.prim .arrayUpdate) targs cargs inputs τ h₁ h₂ args).fvs) d ss
      st' l out (Stmt.call (.prim .arrayUpdate) targs cargs inputs τ h₁ h₂ args).execU := by
  rw [stmt_call_none W₀ R C _ targs cargs inputs τ h₁ h₂ args hip] at h
  have hout : out = copyOut st.resolve (FunRef.prim (F := F) .arrayUpdate) τ := by
    simp only [stmt, inPlaceArgs_nil, callOut_prim, Bind.bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.2.symm
  simp only [Stmt.std] at hstd
  simp only [Stmt.callees] at hcal
  simp only [Ty.value] at hl
  obtain ⟨v, rfl, rfl, hstv, hpv, hrv, hlen1, hcopy⟩ := copy_run W₀ R C prog hW hal hplat hres hresC hctxb
    targs cargs inputs τ h₁ h₂ args (lv := (· ∈ (Stmt.call (.prim .arrayUpdate) targs cargs inputs τ h₁ h₂ args).fvs))
    (fun i hi => by simpa [Stmt.fvs] using hi) hstd hcal _ _ h hl
  refine ⟨hstv, fun env r hr => ?_⟩
  obtain ⟨Nb, hrun⟩ := hcopy env r hr
  refine ⟨Nb, fun fr s₀ hc _ hfree => ?_⟩
  obtain ⟨s₁, le, n, off, rfl, hrun₁, hfr₁, hvals₁, hfresh, htop₁, hrep, hel⟩ := hrun fr s₀ hc hfree
  have hout' : out = [(0, n * le.size)] := by rw [hout]; simp [copyOut, hl]
  subst hout'
  have hoffl : off < 2 ^ 64 := by have := hfr₁.1.ok.1; have := hfr₁.1.ok.2; omega
  have hdone := DestResW.after prog (D := OwnBlock own s₀) hrun₁ (FrameW.mono_W hfr₁ fun _ h => h.elim)
    (yield_ok prog hd v.vals v.st.next hpv hrv (fun ls _ => by rw [hlen1]; rfl) s₁ hfr₁.1.ok
      (fun m ws => RepF (W₀.instW R C) fr m (.block le n) τ r ws ∧
        OutOK own s₀ m (.block le n) ws [(0, n * le.size)])
      (by
        rw [hvals₁]
        refine ⟨hrep, OutOK_block (by rw [toNat_ofNat_lt hoffl]; exact fun x hx => by have := hx.2; omega)
          (fun x hx => Or.inr (by rw [toNat_ofNat_lt hoffl] at hx; have := hx.1; omega))
          fun i hi x hf hx => ?_⟩
        rw [toNat_ofNat_lt hoffl] at hf hx
        have := hel i hi x hf; have := hx.1; omega))
  rw [Nat.add_zero] at hdone
  exact hdone


/-! ### The borrows -/

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The pair of a borrow of an array of elements without blocks: its setter owns the block of
the array, an owned local's -/
theorem OutOK_borrow {own : Own} {s₀ : L.St} {m : L.Mem} {le₁ le : Layout} {n : Nat} {ws : List L.Word}
    {la e₀ : Nat} (hlen : ws.length = (Layout.tuple [le₁, .setter (.block le n)]).size)
    (hnb₁ : noBlockL le₁ = true) (hnb : noBlockL le = true) (hw : ws.getD le₁.size 0 = s₀.loc la)
    (hq : (la, e₀) ∈ own) (he : n * le.size ≤ e₀) (hbelow : ∀ a, blockAt (s₀.loc la).toNat e₀ a → a < top m) :
    OutOK own s₀ m (.tuple [le₁, .setter (.block le n)]) ws [(le₁.size, n * le.size)] := by
  have hsb : (le₁.size, n * le.size) ∈ staticBlocks (.tuple [le₁, .setter (.block le n)]) := by
    simp [staticBlocks, staticBlockss]
  have hP : ∀ j e, outP [(le₁.size, n * le.size)] j e → j = le₁.size ∧ e ≤ n * le.size := by
    rintro j e ⟨e', he', hle⟩
    simp only [List.mem_singleton, Prod.mk.injEq] at he'
    exact ⟨he'.1, he'.2 ▸ hle⟩
  have hown : ∀ a, ownW (.tuple [le₁, .setter (.block le n)]) ws (outP [(le₁.size, n * le.size)]) a →
      blockAt (s₀.loc la).toNat (n * le.size) a := by
    intro a ha
    rw [ownW_iff _ _ _ a (by omega)] at ha
    obtain ⟨j, e, hpe, hat, hb⟩ := ha
    obtain ⟨rfl, -⟩ := hP j e hpe
    obtain rfl := ownAt_unique _ ws _ e _ hat (staticBlocks_ownAt _ _ _ hsb ws)
    rwa [hw] at hb
  refine ⟨fun a ha => ?_, fun j e j' e' hp hp' hne _ _ => ?_, fun a hf _ => ?_, fun _ => by omega⟩
  · have hb := hown a ha
    have hb' : blockAt (s₀.loc la).toNat e₀ a := ⟨hb.1, by have := hb.2; omega⟩
    exact ⟨hbelow a hb', Or.inl ⟨(la, e₀), hq, hb'⟩⟩
  · exact absurd ((hP j e hp).1.trans (hP j' e' hp').1.symm) hne
  · rw [fpWO_tuple, fpWOs_cons, fpWOs_cons, fpWOs_nil, fpWO_setter, fpWO_block] at hf
    rcases hf with hf | (⟨hn, -⟩ | ⟨i, -, hf⟩) | hf
    · exact fpW_noBlock m le₁ hnb₁ _ a (fpWO_fpW hf)
    · exact hn ⟨_, List.mem_singleton_self _, Nat.le_refl _⟩
    · exact fpW_noBlock m le hnb _ a hf
    · exact hf

/-- The owned positions of a borrow: none, or the setter's, at the block of an array of
elements without blocks, an owned local's, the first word of the arguments -/
theorem borrowOut_cases {Γ : List (Ty N)} {resolve : Ty N → Ty N} {own : Own} {st : St N} {ctx : Ctx}
    (m : MutIndex) (α : Ty N) {inputs : List (Ty N)} (args : IExprs N F G (W₀.instW R C).env Γ inputs) {as : Val N}
    (has : exprs st ctx args = .ok as) :
    borrowOut resolve own ctx m α args = [] ∨
    ∃ le₁ le n la e₀, m = .array ∧ layout resolve α = .ok (.tuple [le₁, .setter (.block le n)]) ∧
      borrowOut resolve own ctx m α args = [(le₁.size, n * le.size)] ∧ noBlockL le₁ = true ∧
      noBlockL le = true ∧ (la, e₀) ∈ own ∧ n * le.size ≤ e₀ ∧ as.vals.head? = some (.var la) := by
  generalize hb : borrowOut resolve own ctx m α args = bo
  cases m with
  | slice => exact Or.inl hb.symm
  | vec => exact Or.inl hb.symm
  | arraySlice => exact Or.inl hb.symm
  | arraySubslice => exact Or.inl hb.symm
  | array =>
  cases args with
  | nil => exact Or.inl hb.symm
  | cons e rest =>
  cases e
  all_goals try exact Or.inl hb.symm
  rename_i τa tys a
  unfold borrowOut at hb
  generalize hL : layout resolve α = L at hb
  cases L with
  | error => exact Or.inl hb.symm
  | ok L =>
  cases L
  all_goals try exact Or.inl hb.symm
  rename_i ls
  cases ls with
  | nil => exact Or.inl hb.symm
  | cons le₁ ls =>
  cases ls with
  | nil => exact Or.inl hb.symm
  | cons L₂ ls =>
  cases ls with
  | cons => cases L₂ <;> (first | exact Or.inl hb.symm | (rename_i c; cases c <;> exact Or.inl hb.symm))
  | nil =>
  cases L₂
  all_goals try exact Or.inl hb.symm
  rename_i lc
  cases lc
  all_goals try exact Or.inl hb.symm
  rename_i le n
  simp only at hb
  split at hb
  rotate_left
  · exact Or.inl hb.symm
  rename_i la hla
  split at hb
  rotate_left
  · exact Or.inl hb.symm
  rename_i hcond
  subst hb
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hcond
  obtain ⟨⟨⟨hnb₁, hnb⟩, q, hq, hq1, hq2⟩, -⟩ := hcond
  obtain ⟨vs, -, rfl⟩ := exprs_var_cons W₀ R C a rest has hla
  exact Or.inr ⟨le₁, le, n, la, q.2, rfl, rfl, rfl, hnb₁, hnb, by rw [← hq1]; exact hq, hq2, rfl⟩

set_option maxHeartbeats 4000000 in
include hplat hW hal in
/-- A borrow (phase L.5d G3.2): its pair at the frame of the owned blocks it does not read,
the setter owning the block of an array of an owned local; then the continuation with the
owned blocks passed on -/
theorem borrow_caseO {n : Nat} (ihsO : StmtPO (F := F) (G := G) W₀ R C prog summ n) {st : St N}
    (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next)
    {own : Own} {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)} {α τ : Ty N} {Δ : List (Ty N)}
    (hdp : ∀ ls, d = .locals ls → τ.plain) (m : MutIndex) (targs : List (Ty N)) (cargs : List CArg)
    (inputs : List (Ty N)) (h₁ : _) (h₂ : _) (args : IExprs N F G (W₀.instW R C).env Γ inputs) (p : Pat N α Δ)
    (k : Stmt N F G (W₀.instW R C).env (Δ ++ Γ) (.result τ)) (hsz : sizeOf k ≤ n)
    (hstd : args.std ∧ k.std) (hcal : args.callees W₀ R C prog ∧ k.callees W₀ R C prog summ)
    (ss : List L.Stmt) (st' : St N) {out : Out}
    (h : stmt summ st ctx own d (.borrow m targs cargs inputs h₁ h₂ args p k) = .ok (ss, st', out))
    (hl : layout st.resolve (Ty.result τ).value = .ok l) :
    StmtResO W₀ R C prog st ctx own (· ∈ (Stmt.borrow m targs cargs inputs h₁ h₂ args p k).fvs) d ss st' l out
      (Stmt.borrow m targs cargs inputs h₁ h₂ args p k).execU := by
  obtain ⟨as, sl, ls, st₃, vs, sk, lα, model, rfl, has, hvs, hk, hpα, hlα, hlen2, hexec, hB⟩ :=
    borrow_val W₀ R C prog hW hal hplat (lv := (· ∈ args.fvs)) hres hresC hctxb m targs cargs inputs h₁ h₂ args p k
      (fun i hi => hi) hstd.1 hcal.1 h
  have hst₃ := hB.1
  have hlα₃ : layout st₃.resolve α = .ok lα := by rw [hst₃.2.1]; exact hlα
  simp only [borrowOwn, hlα₃] at hk
  obtain ⟨hstK, hK⟩ := bindS_run W₀ R C prog hW hal hplat ihsO hres hresC hctxb hd p k hsz hdp
    hstd.2 hcal.2 hpα hlα ls hB.2.1 hB.2.2.1 hst₃ (StOK.refl _) args.fvs _ hvs hk hl
  refine ⟨hst₃.trans hstK, fun env v hv => ?_⟩
  rw [hexec] at hv
  obtain ⟨xr, hxr, hkx⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨NA, hrunA⟩ := hB.2.2.2 env xr hxr
  obtain ⟨NK, hK'⟩ := hK env xr v hkx
  refine ⟨NA + NK, fun fr s₀ hc hown hfree => ?_⟩
  have hlvs : ∀ i ∈ args.fvs, i ∈ (Stmt.borrow m targs cargs inputs h₁ h₂ args p k).fvs :=
    fun i hi => by simp [Stmt.fvs, hi]
  have hlive : ∀ i ∈ down Δ.length k.fvs, i ∈ (Stmt.borrow m targs cargs inputs h₁ h₂ args p k).fvs :=
    fun i hi => by simp [Stmt.fvs, hi]
  -- the pair, at the frame of the owned blocks the arguments do not read
  have hcF := bound_frame W₀ R C hW hres args.fvs hlvs hc hown false (fun h => by cases h)
  obtain ⟨s₂, hrun₂, hfr₂, hws₂, hrep₂⟩ := hrunA _ s₀ hcF (by omega)
  have hloc₂ : ∀ ls' ∈ ctx, ∀ y ∈ ls', s₂.loc y = s₀.loc y := fun ls' hls' y hy => hfr₂.2.2 y (hctxb ls' hls' y hy)
  have hfrF : ∀ a, fr a → (if false = true then (· < top s₀.mem) else
      fun a => fr a ∨ OwnBlock (own.unread ctx args.fvs) s₀ a) a := by
    intro a ha; simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inl ha
  -- the owned positions of the pair: the setter's
  have hxo : OutOK (own.unread ctx (down Δ.length k.fvs)) s₀ s₂.mem lα (ls.map s₂.loc)
      (borrowOut st₃.resolve (own.unread ctx (down Δ.length k.fvs)) ctx m α args) := by
    rcases borrowOut_cases W₀ R C (resolve := st₃.resolve) (own := own.unread ctx (down Δ.length k.fvs)) m α args has
      with h0 | ⟨le₁, le, n', la, e₀, rfl, hlαr, hbo, hnb₁, hnb, hq, he, hhd⟩
    · rw [h0]; exact OutOK_nil _ _ _ _ _
    rw [hbo]
    rw [hlα₃] at hlαr
    cases hlαr
    have hq' := (mem_unread.mp hq).1
    have hlenw : (ls.map s₂.loc).length = (Layout.tuple [le₁, .setter (.block le n')]).size :=
      rep_len W₀ R C hres hpα hlα hrep₂.1
    have hsz2 : (Layout.tuple [le₁, .setter (.block le n')]).size = le₁.size + 2 := rfl
    refine OutOK_borrow hlenw hnb₁ hnb ?_ hq he fun a ha => ?_
    · -- the word of the setter's array: the local of the array, unchanged
      obtain ⟨⟨ls', hls', hla'⟩, -⟩ := hown.2.1 _ hq'
      have hla₀ : s₂.loc la = s₀.loc la := hloc₂ ls' hls' la hla'
      have hl2 := hlen2 rfl
      rw [List.length_map, hsz2] at hlenw
      have hdrop : ls.length - as.vals.length = le₁.size := by omega
      have hws₂' := hws₂ rfl
      rw [hdrop] at hws₂'
      obtain ⟨rest, hrest⟩ : ∃ rest, as.vals = .var la :: rest := by
        cases hv : as.vals with
        | nil => rw [hv] at hhd; cases hhd
        | cons e rest => rw [hv] at hhd; cases hhd; exact ⟨rest, rfl⟩
      rw [← hla₀, ← Nat.add_zero le₁.size, ← getD_drop', ← List.map_drop, hws₂', hrest]
      rfl
    · exact Nat.lt_of_lt_of_le ((hown.2.1 _ hq').2 a ha) hfr₂.1.le_top
  have hrunK := hK' fr s₀ s₂ _ hlive hc hown (hfr₂.1.mono fun y hy => hy.elim) hloc₂
    (by have := free_of_top hfr₂.1.size hfr₂.2.1; omega) (hrep₂.frame hfrF)
    (bound_kept false (fun q hq a ha => (hown.2.1 q hq).2 a ha) fun a ha hf => (hrep₂.2 hpα).2 a ha hf) hxo
  have hfr₁ : FrameW (fun y => OwnBlock own s₀ y ∨ top s₀.mem ≤ y) st.next NA s₀ s₂ :=
    ⟨hfr₂.1.mono fun y hy => hy.elim, hfr₂.2.1, hfr₂.2.2⟩
  exact DestResW.dropAbove prog (DestResW.after prog hrun₂ hfr₁ (DestResW.mono prog hst₃.1 hrunK))

/-! ### Branches -/

/-- The owned locals in an extension of the memory which keeps the locals of the context -/
theorem OwnInv_ext {resolve : Ty N → Ty N} {ctx : Ctx} {own : Own} {lv : Nat → Prop} {Γ : List (Ty N)}
    {env : Env N (W₀.instW R C).env Γ} {s s' : L.St} (h : OwnInv W₀ R C resolve ctx own lv env s)
    (hc : CtxRel (W₀.instW R C) resolve ctx lv fr env s)
    (hm : MemExt s.mem s'.mem) (hloc : ∀ ls ∈ ctx, ∀ y ∈ ls, s'.loc y = s.loc y) :
    OwnInv W₀ R C resolve ctx own lv env s' := by
  obtain ⟨hnd, hent, hdis, hvars⟩ := h
  have hown_loc : ∀ q ∈ own, s'.loc q.1 = s.loc q.1 := fun q hq => by
    obtain ⟨⟨ls, hls, hq'⟩, -⟩ := hent q hq
    exact hloc ls hls q.1 hq'
  have hob : ∀ y, OwnBlock own s' y ↔ OwnBlock own s y := OwnBlock_ext hown_loc
  refine ⟨hnd, fun q hq => ⟨(hent q hq).1, fun y hy => ?_⟩, fun q hq q' hq' hne y hb hb' => ?_,
    fun τ v l hv hl => ?_⟩
  · rw [hown_loc q hq] at hy; exact Nat.lt_of_lt_of_le ((hent q hq).2 y hy) hm.le_top
  · rw [hown_loc q hq] at hb; rw [hown_loc q' hq'] at hb'; exact hdis q hq q' hq' hne y hb hb'
  · obtain ⟨ls, hls, hpl, hnpl⟩ := hvars τ v l hv hl
    have hmapl : ls.map s'.loc = ls.map s.loc := List.map_congr_left fun y hy => hloc ls (List.mem_of_getElem? hls) y hy
    refine ⟨ls, hls, fun hp y hy hob' => ?_, fun hnp => ?_⟩
    · rw [hmapl] at hy
      rw [fpWO_extW hm (hc.fp τ v l hv hl hp ls hls).1.1 (fun _ h => h.elim)] at hy
      exact hpl hp y hy ((hob y).mp hob')
    · obtain ⟨S, hfp, hb, hav⟩ := hnpl hnp
      rw [hmapl]
      exact ⟨S, hfp.stable hm (fun _ h => h.elim), fun y hy => Nat.lt_of_lt_of_le (hb y hy) hm.le_top,
        fun y hy hob' => hav y hy ((hob y).mp hob')⟩

/-- New variables before the context, holding no owned local -/
theorem OwnInv_append_vars {resolve : Ty N → Ty N} {ctx : Ctx} {own : Own} {lv : Nat → Prop} {Γ Δ : List (Ty N)}
    {env : Env N (W₀.instW R C).env Γ} {s : L.St} (h : OwnInv W₀ R C resolve ctx own lv env s)
    (vs : Ctx) (b : Env N (W₀.instW R C).env Δ) (hvsl : vs.length = Δ.length)
    (hb : OwnVars W₀ R C resolve vs own (fun _ => True) b s) :
    OwnInv W₀ R C resolve (vs ++ ctx) own (liveExt Δ.length lv) (b.append env) s :=
  ⟨h.1, fun q hq => ⟨by obtain ⟨ls, hls, hq'⟩ := (h.2.1 q hq).1; exact ⟨ls, List.mem_append_right _ hls, hq'⟩,
    (h.2.1 q hq).2⟩, h.2.2.1, OwnVars_append W₀ R C vs ctx b env hvsl hb h.2.2.2⟩

set_option maxHeartbeats 4000000 in
include hplat hW hal in
/-- `if c then t else e`: both branches with the owned locals, the positions owned by both -/
theorem ite_case {n : Nat} (ihsO : StmtPO (F := F) (G := G) W₀ R C prog summ n) {st : St N}
    (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next)
    {own : Own} {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)} {τ : Ty N}
    (c : ICond N F G (W₀.instW R C).env Γ) (t e : Stmt N F G (W₀.instW R C).env Γ τ)
    (hsz : sizeOf (Stmt.ite c t e) ≤ n + 1) (hdp : ∀ ls, d = .locals ls → τ.value.plain)
    (hstd : (Stmt.ite c t e).std) (hcal : (Stmt.ite c t e).callees W₀ R C prog summ) (ss : List L.Stmt) (st' : St N)
    (out : Out) (h : stmt summ st ctx own d (.ite c t e) = .ok (ss, st', out)) (hl : layout st.resolve τ.value = .ok l) :
    StmtResO W₀ R C prog st ctx own (· ∈ (Stmt.ite c t e).fvs) d ss st' l out (Stmt.ite c t e).execU := by
  simp only [Stmt.std] at hstd
  simp only [Stmt.callees] at hcal
  obtain ⟨hstdc, hstdt, hstde⟩ := hstd
  obtain ⟨hcalc, hcalt, hcale⟩ := hcal
  have hsc : ∀ i ∈ c.fvs, i ∈ (Stmt.ite c t e).fvs := fun i hi => by simp [Stmt.fvs, hi]
  have hst' : ∀ i ∈ t.fvs, i ∈ (Stmt.ite c t e).fvs := fun i hi => by simp [Stmt.fvs, hi]
  have hse : ∀ i ∈ e.fvs, i ∈ (Stmt.ite c t e).fvs := fun i hi => by simp [Stmt.fvs, hi]
  simp only [stmt, Bind.bind, Except.bind] at h
  split at h
  · cases h
  rename_i r hr
  obtain ⟨cnd, st₁, sc⟩ := r
  have hC := (expr_correct_aux W₀ R C prog hW hal hplat (sizeOf c)).2.2.1 st hres hresC ctx hctxb
    (· ∈ (Stmt.ite c t e).fvs) c hsc (Nat.le_refl _) hstdc hcalc cnd st₁ sc hr
  split at h
  · cases h
  rename_i r ht
  obtain ⟨st_, st₂, ot⟩ := r
  have hT := ihsO st₁ (hC.1.res hres) (hC.1.resC hresC) ctx (hctxb.mono hC.1.1) own d l (hd.mono hC.1.1) t
    (by simp at hsz; omega) hdp hstdt hcalt st_ st₂ ot ht (by rw [hC.1.2.1]; exact hl)
  split at h
  · cases h
  rename_i r he
  obtain ⟨se, st₃, oe⟩ := r
  have hst₂ := hC.1.trans hT.1
  have hE := ihsO st₂ (hst₂.res hres) (hst₂.resC hresC) ctx (hctxb.mono hst₂.1) own d l (hd.mono hst₂.1) e
    (by simp at hsz; omega) hdp hstde hcale se st₃ oe he (by rw [hst₂.2.1]; exact hl)
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨hst₂.trans hE.1, fun env v hv => ?_⟩
  obtain ⟨hsC, hpC, hrC, hrunC⟩ := hC
  obtain ⟨NC, hrunC⟩ := hrunC env
  simp only [Stmt.execU] at hv
  -- the condition, then the branch, with the owned locals of the context
  have hbranch : ∀ {s : Stmt N F G (W₀.instW R C).env Γ τ} {stb : St N} {sb : List L.Stmt} {stb' : St N} {ob : Out},
      (∀ i ∈ s.fvs, i ∈ (Stmt.ite c t e).fvs) → StOK st₁ stb →
      StmtResO W₀ R C prog stb ctx own (· ∈ s.fvs) d sb stb' l ob s.execU →
      (∀ j e, outP (outMerge ot oe) j e → outP ob j e) → ∀ v, s.execU env = some v → ∃ NB,
      ∀ (fr : Nat → Prop) (s₀ s₁ : L.St), CtxRel (W₀.instW R C) st.resolve ctx (· ∈ (Stmt.ite c t e).fvs) fr env s₀ →
        OwnInv W₀ R C st.resolve ctx own (· ∈ (Stmt.ite c t e).fvs) env s₀ → Frame st.next NC s₀ s₁ → NB ≤ free s₁.mem →
        DestResW prog (OwnBlock own s₀) st d sb s₁ NB
          (fun m ws => RepF (W₀.instW R C) fr m l τ.value v ws ∧ OutOK own s₀ m l ws (outMerge ot oe)) := by
    intro s stb sb stb' ob hsf hst hS hob v hsv
    obtain ⟨NB, hS'⟩ := hS.2 env v hsv
    refine ⟨NB, fun fr s₀ s₁ hc hown hfr₁ hfree => ?_⟩
    have hloc : ∀ ls ∈ ctx, ∀ y ∈ ls, s₁.loc y = s₀.loc y := fun ls hls y hy => hfr₁.2.2 y (hctxb ls hls y hy)
    have hob' : ∀ y, OwnBlock own s₁ y ↔ OwnBlock own s₀ y := OwnBlock_ext fun q hq => by
      obtain ⟨⟨ls, hls, hq'⟩, -⟩ := hown.2.1 q hq
      exact hloc ls hls q.1 hq'
    have hrun := hS' fr s₁ (by rw [(hsC.trans hst).2.1]; exact (CtxRel_frame W₀ R C hW hctxb hfr₁ hc).mono hsf)
      (by rw [(hsC.trans hst).2.1]; exact (OwnInv_ext W₀ R C hown hc hfr₁.1 hloc).mono W₀ R C hsf) hfree
    exact DestResW.weaken prog (Nat.le_refl _)
      (fun m ws hq => ⟨hq.1, (hq.2.weaken (fun y hy => Or.inl ((hob' y).mp hy)) hfr₁.1.le_top).sub hob⟩)
      (DestResW.mono_W prog (fun y hy => (hob' y).mp hy) (DestResW.mono prog (hsC.trans hst).1 hrun))
  by_cases hp : (c.denote env).prop
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)] at hv
    obtain ⟨NT, hT'⟩ := hbranch hst' (StOK.refl _) hT (fun j e h => (outP_merge h).1) v hv
    refine ⟨NC + NT, fun fr s₀ hc hown hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hcv⟩ := hrunC fr s₀ hc (by omega)
    refine DestResW.after prog hrun₁ (FrameW.mono_W hfr₁ fun _ h => h.elim) ?_
    refine DestResW.ite_true prog hpC (by rw [hcv]; exact @decide_eq_true _ (c.denote env).dec hp) ?_
    exact hT' fr s₀ s₁ hc hown hfr₁ (by have := hfr₁.free_le; omega)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)] at hv
    obtain ⟨NE, hE'⟩ := hbranch hse hT.1 hE (fun j e h => (outP_merge h).2) v hv
    refine ⟨NC + NE, fun fr s₀ hc hown hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hcv⟩ := hrunC fr s₀ hc (by omega)
    refine DestResW.after prog hrun₁ (FrameW.mono_W hfr₁ fun _ h => h.elim) ?_
    refine DestResW.ite_false prog hpC (by rw [hcv]; exact @decide_eq_false _ (c.denote env).dec hp) ?_
    exact hE' fr s₀ s₁ hc hown hfr₁ (by have := hfr₁.free_le; omega)

/-! ### Values -/

include hW in
/-- The value of an expression to the destination: moved out of variables (no statement),
or a fresh array when it reads variables without blocks only -/
theorem val_case {Γ : List (Ty N)} {τ : Ty N} {st : St N} {ctx : Ctx} {own : Own} {d : Dest} {l : Layout}
    (hd : DestOK ctx st l d) {S : Nat → Prop} {fvs : List Nat} (hfvs : ∀ i ∈ fvs, S i) {v : Val N} {P : WRel W₀ R C Γ}
    (hv : ExprRes W₀ R C prog st ctx (· ∈ fvs) v P)
    {val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)}
    (hval : ∀ fr env x m ws, val env = some x → P fr env m ws → RepF (W₀.instW R C) fr m l τ.value x ws)
    (hlen : ∀ ls, d = .locals ls → ∀ m x ws, Rep (W₀.instW R C) m l τ.value x ws → ws.length = l.size)
    (mv : Bool) (outM : Out) (hmv : mv = true → v.stmts = [] ∧ ∀ (fr : Nat → Prop) (env : Env N (W₀.instW R C).env Γ) (s₀ : L.St),
      CtxRel (W₀.instW R C) st.resolve ctx S fr env s₀ → OwnInv W₀ R C st.resolve ctx own S env s₀ →
      OutOK own s₀ s₀.mem l (v.vals.map (pval s₀.loc)) outM)
    (fresh : Bool) (hfl : fresh = true → τ.value.plain ∧ (∀ m x ws, Rep (W₀.instW R C) m l τ.value x ws →
      ws.length = l.size) ∧ ∀ (σ : Ty N) (x : Var N Γ σ), x.toNat ∈ fvs → σ.flatB = true) :
    StmtResO W₀ R C prog st ctx own S d (v.stmts ++ yield d v.vals) v.st l
      (if mv then outM else if fresh then freshOut l else []) val := by
  obtain ⟨hs, hp, hr, hrun⟩ := hv
  refine ⟨hs, fun env x hx => ?_⟩
  obtain ⟨Nb, hrun⟩ := hrun env
  by_cases hm : mv = true
  · -- moved: no statement, the value in the locals of the state
    obtain ⟨hst, hok⟩ := hmv hm
    refine ⟨Nb, fun fr s₀ hc hown hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr, hw⟩ := hrun fr s₀ (hc.mono hfvs) hfree
    have hs₁ : s₁ = s₀ := (RunsTo.det (by rw [hst] at hrun₁; exact hrun₁) (RunsTo.nil prog s₀)).2
    rw [hs₁] at hrun₁ hfr hw
    have hwF := hval fr env x _ _ hx hw
    have := DestResW.after prog (D := OwnBlock own s₀) hrun₁ (FrameW.mono_W hfr fun _ h => h.elim)
      (yield_ok prog hd v.vals _ hp hr
        (fun ls hls => by rw [← List.length_map (f := pval s₀.loc)]; exact hlen ls hls _ _ _ hwF.1) s₀ hfr.1.ok
        (fun m ws => RepF (W₀.instW R C) fr m l τ.value x ws ∧
          OutOK own s₀ m l ws (if mv then outM else if fresh then freshOut l else []))
        ⟨hwF, by rw [if_pos hm]; exact hok fr env s₀ hc hown⟩)
    rw [Nat.add_zero] at this
    exact this
  rw [if_neg hm]
  refine ⟨Nb, fun fr s₀ hc _ hfree => ?_⟩
  have hcF : CtxRel (W₀.instW R C) st.resolve ctx (· ∈ fvs) (if fresh then (· < top s₀.mem) else fr) env s₀ := by
    split
    · rename_i hf; exact (hc.mono hfvs).flat fun σ y hy => (hfl hf).2.2 σ y hy
    · exact hc.mono hfvs
  have hfrF : ∀ a, fr a → (if fresh then (· < top s₀.mem) else fr) a := by
    intro a ha; split
    · exact hc.below a ha
    · exact ha
  obtain ⟨s₁, hrun₁, hfr, hw⟩ := hrun _ s₀ hcF hfree
  have hwF := hval _ env x _ _ hx hw
  have := DestResW.after prog (D := OwnBlock own s₀) hrun₁ (FrameW.mono_W hfr fun _ h => h.elim)
    (yield_ok prog hd v.vals _ hp hr
      (fun ls hls => by rw [← List.length_map (f := pval s₁.loc)]; exact hlen ls hls _ _ _ hwF.1) s₁ hfr.1.ok
      (fun m ws => RepF (W₀.instW R C) fr m l τ.value x ws ∧ OutOK own s₀ m l ws (if fresh then freshOut l else []))
      ⟨hwF.frame hfrF, by
        split
        · rename_i hf
          obtain ⟨hpl, hlen', -⟩ := hfl hf
          refine freshOut_ok (hlen' _ _ _ hwF.1) (hwF.2 hpl).1.1 fun a ha hf' => ?_
          exact (hwF.2 hpl).2 a (by rw [if_pos hf]; exact ha) hf'
        · exact OutOK_nil _ _ _ _ _⟩)
  rw [Nat.add_zero] at this
  exact this


variable (summ) in
/-- The branches of a `switch`, with owned locals: the statement of `BranchesP`, the fields
avoiding the owned blocks -/
def BranchesPO (n : Nat) : Prop :=
  ∀ (st : St N), st.resolve = subst R C → st.resolveC = substCArg C → ∀ (ctx : Ctx), CtxBelow ctx st.next →
    ∀ (own : Own) (d : Dest) (l : Layout) (ls : List Nat), DestOK (ls :: ctx) st l d → (∀ x ∈ ls, x < st.next) →
    ∀ {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N}
    (brs : SBranches N F G (W₀.instW R C).env Γ shape τ), sizeOf brs ≤ n →
    (∀ ls₀, d = .locals ls₀ → τ.value.plain) → brs.std → brs.callees W₀ R C prog summ →
    ∀ (tagged : Bool) (vs : List (List Layout)) (i : Nat), i + shape.length < 2 ^ 64 →
    (tagged = false → i + shape.length ≤ 1) → ∀ (ss : List L.Stmt) (st' : St N) (out : Option Out),
    branches summ st ctx own d tagged vs ls i brs = .ok (ss, st', out) → layout st.resolve τ.value = .ok l →
    StOK st st' ∧ ∀ (k : Nat) (hk : k < shape.length)
      (xs₀ : HList (Tys.denote (W₀.instW R C).env (shape.getD k []))) (env : Env N (W₀.instW R C).env Γ)
      (v : τ.value.denote (W₀.instW R C).env),
      Fn.apply (Alts.getV (W₀.instW R C).env shape k hk (brs.execU env)) xs₀ = some v → ∃ Nb,
      ∀ (fr : Nat → Prop) (s₀ : L.St),
      CtxRel (W₀.instW R C) st.resolve ctx (· ∈ brs.fvs) fr env s₀ →
      OwnInv W₀ R C st.resolve ctx own (· ∈ brs.fvs) env s₀ → Nb ≤ free s₀.mem →
      (tagged = true → s₀.loc ls.head! = UInt64.ofNat (i + k)) →
      (variantOffset tagged vs (i + k)).2.length = (shape.getD k []).length →
      Tys.plainB (shape.getD k []) = true →
      CtxRel (W₀.instW R C) st.resolve
        (fieldLocals ls (variantOffset tagged vs (i + k)).1 (variantOffset tagged vs (i + k)).2) (fun _ => True)
        (fun a => fr a ∨ OwnBlock own s₀ a) (Env.ofHList (shape.getD k []) xs₀) s₀ →
      DestResW prog (OwnBlock own s₀) st d ss s₀ Nb
        (fun m ws => RepF (W₀.instW R C) fr m l τ.value v ws ∧ OutOK own s₀ m l ws (out.getD []))

set_option maxHeartbeats 4000000 in
include hplat hW hal in
theorem switch_caseO {n : Nat} (ihbO : BranchesPO (F := F) (G := G) W₀ R C prog summ n) {st : St N} (hres : st.resolve = subst R C)
    (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {own : Own} {d : Dest} {l : Layout}
    (hd : DestOK ctx st l d) {Γ : List (Ty N)} {τ : Ty N} (hdp : ∀ ls, d = .locals ls → τ.value.plain)
    (T : TypeRef N) [inst : ElimFn N T]
    (targs : List (Ty N)) (cargs : List CArg) (shape : List (List (Ty N))) (hs : _)
    (scrut : IExpr N F G (W₀.instW R C).env Γ (.adt T targs cargs))
    (brs : SBranches N F G (W₀.instW R C).env Γ shape τ) (hsz : sizeOf brs ≤ n)
    {lv : Nat → Prop} (hlv : ∀ i ∈ scrut.fvs ++ brs.fvs, lv i) (hstd : scrut.std ∧ brs.std) (hcal : scrut.callees W₀ R C prog ∧ brs.callees W₀ R C prog summ)
    (ss : List L.Stmt) (st' : St N) (out : Out) (h : stmt summ st ctx own d (.switch T targs cargs shape hs scrut brs) = .ok (ss, st', out))
    (hl : layout st.resolve τ.value = .ok l) :
    StmtResO W₀ R C prog st ctx own lv d ss st' l out (Stmt.switch T targs cargs shape hs scrut brs).execU := by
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
  have hA := expr_correct W₀ R C prog hW hal hplat (lv := (· ∈ scrut.fvs)) st hres hresC ctx hctxb scrut (fun i hi => hi)
    hstd.1 hcal.1 v hv _ hlay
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
  obtain ⟨sb, st₂, ob⟩ := r
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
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
  have hB := ihbO st₁ (hst₁'.res hres) (hst₁'.resC hresC) ctx (hctxb.mono hst₁'.1) (own.unread ctx scrut.fvs) d l ls
    hd₁ hls_below brs hsz hdp
    hstd.2 hcal.2 tagged vs 0 (by omega) (fun ht => by rw [htg] at ht; simp at ht; omega) sb st₂ ob hbr
    (by rw [hst₁'.2.1]; exact hl)
  refine ⟨hst₁'.trans hB.1, fun env r hr => ?_⟩
  simp only [Stmt.execU] at hr
  obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
  obtain ⟨NA, hrunA⟩ := hrunA env
  -- the scrutinee avoids the owned blocks it does not read
  have hcF : ∀ (fr : Nat → Prop) (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ →
      OwnInv W₀ R C st.resolve ctx own lv env s₀ → CtxRel (W₀.instW R C) st.resolve ctx (· ∈ scrut.fvs)
        (fun a => fr a ∨ OwnBlock (own.unread ctx scrut.fvs) s₀ a) env s₀ := fun fr s₀ hc hown => by
    have := bound_frame W₀ R C hW hres scrut.fvs (fun i hi => hlv i (by simp [hi])) hc hown false (fun h => by cases h)
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    exact this
  by_cases hex : ∃ (k : Nat) (hk : k < (TypeRef.variants T).length)
      (fs : HList (Tys.denote (Ty.argEnv (W₀.instW R C).env targs cargs) ((TypeRef.variants T).getD k []))),
      Canon T (Ty.argEnv (W₀.instW R C).env targs cargs) (scrut.denote env) k hk fs
  swap
  · -- without a canonical form, no state represents the scrutinee
    refine ⟨NA, fun fr s₀ hc hown hfree => ?_⟩
    obtain ⟨s₁, -, -, hw₁⟩ := hrunA _ s₀ (hcF fr s₀ hc hown) hfree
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
  refine ⟨NA + NBk, fun fr s₀ hc hown hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA _ s₀ (hcF fr s₀ hc hown) (by omega)
  obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog ls v.vals hlsl hnd hpA s₁
    (fun loc hloc e' he' => pval_frame ctx _ _ s₁.loc loc
      (fun ls' hls' x hx => hloc x (fun hxl => by
        have := hctxb ls' hls' x hx; have := (hrange x hxl).1; have := hsA.1; omega))
      (fun x _ hx2 => hloc x (fun hxl => by have := (hrange x hxl).1; omega)) e' (hrA e' he'))
  have hfr₂ : Frame st.next NA s₀ s₂ := ⟨hm₂ ▸ hfr₁.1, hm₂ ▸ hfr₁.2.1, fun x hx =>
    (hout₂ x (fun hxl => by have := (hrange x hxl).1; have := hsA.1; omega)).trans (hfr₁.2.2 x hx)⟩
  have hc₂ : CtxRel (W₀.instW R C) st₁.resolve ctx lv fr env s₂ := by
    rw [hst₁'.2.1]; exact CtxRel_frame W₀ R C hW hctxb hfr₂ hc
  have hloc₂ : ∀ ls ∈ ctx, ∀ y ∈ ls, s₂.loc y = s₀.loc y := fun ls hls y hy => hfr₂.2.2 y (hctxb ls hls y hy)
  have hob₂ : ∀ y, OwnBlock (own.unread ctx scrut.fvs) s₂ y ↔ OwnBlock (own.unread ctx scrut.fvs) s₀ y :=
    OwnBlock_ext fun q hq => by
      obtain ⟨⟨ls, hls, hq'⟩, -⟩ := hown.2.1 q (mem_unread.mp hq).1
      exact hloc₂ ls hls q.1 hq'
  have hsubo : ∀ q ∈ own.unread ctx scrut.fvs, q ∈ own := fun q hq => (mem_unread.mp hq).1
  refine DestResW.after prog (RunsTo.append hrun₁ hrun₂) (FrameW.mono_W hfr₂ fun _ h => h.elim)
    (DestResW.mono prog hst₁'.1 ?_)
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
      (fieldLocals ls (variantOffset tagged vs (0 + k')).1 (variantOffset tagged vs (0 + k')).2) (fun _ => True)
      (fun a => fr a ∨ OwnBlock (own.unread ctx scrut.fvs) s₂ a) (Env.ofHList (shape.getD k' []) xs₀) s₂ := by
    rw [Nat.zero_add, hst₁'.2.1]
    have hlsk := layoutsAt_of_checked R C hres targs cargs _ _ _ hlenk (fun j hj hj' => (hkj j hj hj').2) hvsk
    -- the fields, within the scrutinee
    have hvlenT := layoutAt_adt_len _ _ _ _ _ _ hlay'
    exact CtxRel_fields W₀ R C hres (shape.getD k' []) (vs.getD k' []) _ ls _ _ wf
      (zeros (Layout.sizess (vs.drop (k' + 1)))) s₂ hc₂.1
      (fun a ha => ha.elim (hc₂.below a) fun hb => Nat.lt_of_lt_of_le
        (hown.below W₀ R C (OwnBlock.sub hsubo ((hob₂ a).mp hb))) hfr₂.1.le_top) hfpl hlsk hoff.symm hrenv
      (fun a ha hf => (hw₁F.2 (by simpa [Ty.plain, Ty.plainB] using hpt)).2 a
        (ha.imp id fun hb => (hob₂ a).mp hb) (by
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
  have hown₂ : OwnInv W₀ R C st₁.resolve ctx (own.unread ctx scrut.fvs) (· ∈ brs.fvs) env s₂ := by
    rw [hst₁'.2.1]
    have hlvb : ∀ i ∈ brs.fvs, lv i := fun i hi => hlv i (by simp [hi])
    exact OwnInv_ext W₀ R C ((hown.filter W₀ R C hres hc _).mono W₀ R C hlvb) (hc.mono hlvb) hfr₂.1 hloc₂
  have hrunB := hBk fr s₂ (by rw [hst₁'.2.1] at hc₂ ⊢; exact hc₂.mono fun i hi => hlv i (by simp [hi])) hown₂
    (by have := hfr₂.free_le; omega) htag
    (by rw [Nat.zero_add]; show ((vs.getD k' []).map Layout.size).length = _; rw [List.length_map, hvk, hlenk])
    hfpl hcf
  exact DestResW.weaken prog (Nat.le_refl _)
    (fun m ws hq => ⟨hq.1, hq.2.weaken (fun y hy => Or.inl (OwnBlock.sub hsubo ((hob₂ y).mp hy))) hfr₂.1.le_top⟩)
    (DestResW.mono_W prog (fun y hy => OwnBlock.sub hsubo ((hob₂ y).mp hy)) hrunB)



/-! ### The arguments of a call, each at its frame (phase L.5d G4.2) -/

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The variables the arguments outside `T` (by index) read -/
def _root_.Aeneas.Deep.IR.IExprs.fvsOff {σ : TyEnv} {Γ tys : List (Ty N)} :
    IExprs N F G σ Γ tys → (Nat → Bool) → List Nat
  | .nil, _ => []
  | .cons e es, T => (if T 0 then [] else e.fvs) ++ es.fvsOff (fun k => T (k + 1))

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The footprint of the words `ws` at the layouts `ls` of the arguments outside `T` -/
def fpWsOff (m : L.Mem) : List Layout → List L.Word → (Nat → Bool) → Nat → Prop
  | [], _, _, _ => False
  | l :: ls, ws, T, a =>
    (T 0 = false ∧ fpW m l (ws.take l.size) a) ∨ fpWsOff m ls (ws.drop l.size) (fun k => T (k + 1)) a

set_option maxHeartbeats 4000000 in
include hplat hW hal in
/-- The arguments of a call, run at the frame `fr`, those outside `T` at the frame `G` too
(the variables they read avoiding it): one run, each argument computed at its frame -/
theorem exprs_mask : ∀ {Γ tys : List (Ty N)} (args : IExprs N F G (W₀.instW R C).env Γ tys) {st : St N},
    st.resolve = subst R C → st.resolveC = substCArg C → ∀ {ctx : Ctx}, CtxBelow ctx st.next →
    args.std → args.callees W₀ R C prog → Tys.plainB tys = true → ∀ {as : Val N}, exprs st ctx args = .ok as →
    ∀ {ls : List Layout}, layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls → ∀ (T : Nat → Bool)
    (env : Env N (W₀.instW R C).env Γ), ∃ Nb, ∀ (fr G : Nat → Prop) (s₀ : L.St),
      CtxRel (W₀.instW R C) st.resolve ctx (· ∈ args.fvs) fr env s₀ →
      CtxRel (W₀.instW R C) st.resolve ctx (· ∈ args.fvsOff T) G env s₀ → Nb ≤ free s₀.mem →
      ∃ s₁, RunsTo prog as.stmts s₀ .normal s₁ ∧ Frame st.next Nb s₀ s₁ ∧
        RepEnvF (W₀.instW R C) fr s₁.mem ls tys (args.denote env) (as.vals.map (pval s₁.loc)) ∧
        ∀ a, G a → ¬ fpWsOff s₁.mem ls (as.vals.map (pval s₁.loc)) T a
  | _, _, .nil, st, _, _, ctx, _, _, _, _, as, h, ls, hls, T, env => by
    simp only [exprs, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain rfl := layoutsAt_nil _ _ hls
    refine ⟨0, fun fr G s₀ hc _ _ => ⟨s₀, RunsTo.nil _ _, Frame.refl _ _ hc.ok, ?_, fun a _ h => h⟩⟩
    simp only [IExprs.denote, RepEnvF, List.map]
  | _, _, .cons e es, st, hres, hresC, ctx, hctxb, hstd, hcal, hpl, as, h, ls, hls, T, env => by
    simp only [IExprs.std] at hstd
    simp only [IExprs.callees] at hcal
    obtain ⟨hpe, hpes⟩ := plains_cons _ _ hpl
    simp only [substs] at hls
    obtain ⟨l, ls', rfl, hl, hls'⟩ := layoutsAt_cons _ _ _ _ hls
    simp only [exprs, Bind.bind, Except.bind] at h
    split at h
    · cases h
    rename_i ve hve
    split at h
    · cases h
    rename_i ves hves
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hlτ := (layout_eq R C st hres _).trans hl
    have hE := expr_correct W₀ R C prog hW hal hplat (lv := (· ∈ e.fvs)) st hres hresC ctx hctxb e (fun i hi => hi)
      hstd.1 hcal.1 ve hve l hlτ
    obtain ⟨hsE, hpE, hrE, hrunE⟩ := hE
    obtain ⟨NE, hrunE⟩ := hrunE env
    obtain ⟨NS, hS⟩ := exprs_mask es (hsE.res hres) (hsE.resC hresC) (hctxb.mono hsE.1) hstd.2 hcal.2 hpes hves hls'
      (fun k => T (k + 1)) env
    refine ⟨NE + NS, fun fr G s₀ hc hcG hfree => ?_⟩
    have hcE : CtxRel (W₀.instW R C) st.resolve ctx (· ∈ e.fvs) fr env s₀ :=
      hc.mono fun i hi => by simp [IExprs.fvs, hi]
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunE fr s₀ hcE (by omega)
    -- the first argument at the frame `G`, when outside `T`
    have hG₁ : T 0 = false → ∀ a, G a → ¬ fpW s₁.mem l (ve.vals.map (pval s₁.loc)) a := by
      intro hT a ha hf
      have hcEG : CtxRel (W₀.instW R C) st.resolve ctx (· ∈ e.fvs) G env s₀ :=
        hcG.mono fun i hi => by simp [IExprs.fvsOff, hT, hi]
      obtain ⟨s₁', hrun₁', -, hw₁'⟩ := hrunE G s₀ hcEG (by omega)
      obtain ⟨-, rfl⟩ := RunsTo.det hrun₁ hrun₁'
      exact (hw₁'.2 hpe).2 a ha hf
    -- the others
    have hc₁ : CtxRel (W₀.instW R C) ve.st.resolve ctx (· ∈ es.fvs) fr env s₁ := by
      rw [hsE.2.1]; exact (CtxRel_frame W₀ R C hW hctxb hfr₁ hc).mono fun i hi => by simp [IExprs.fvs, hi]
    have hcG₁ : CtxRel (W₀.instW R C) ve.st.resolve ctx (· ∈ es.fvsOff (fun k => T (k + 1))) G env s₁ := by
      rw [hsE.2.1]; exact (CtxRel_frame W₀ R C hW hctxb hfr₁ hcG).mono fun i hi => by simp [IExprs.fvsOff, hi]
    obtain ⟨s₂, hrun₂, hfr₂, hw₂, hG₂⟩ := hS fr G s₁ hc₁ hcG₁ (by have := hfr₁.free_le; omega)
    have hmap : ve.vals.map (pval s₂.loc) = ve.vals.map (pval s₁.loc) :=
      List.map_congr_left fun e' he' => pval_of_frame (hctxb.mono hsE.1) (Nat.le_refl _) hfr₂.2.2 e' (hrE e' he')
    have hlen₁ : (ve.vals.map (pval s₁.loc)).length = l.size := rep_len W₀ R C hres hpe hlτ hw₁.1
    refine ⟨s₂, RunsTo.append hrun₁ hrun₂, Frame.trans hfr₁ hfr₂ hsE.1, ?_, fun a ha hf => ?_⟩
    · simp only [IExprs.denote, RepEnvF, List.map_append]
      exact ⟨_, _, by rw [hmap]; exact RepF.mono (instW_mono W₀ hW R C) hw₁ hfr₂.1, hw₂, rfl⟩
    · simp only [List.map_append, fpWsOff] at hf
      rw [hmap, List.take_left' hlen₁, List.drop_left' hlen₁] at hf
      rcases hf with ⟨hT, hf⟩ | hf
      · rw [fpW_extW hfr₂.1 (hw₁.2 hpe).1.1 (fun _ h => h.elim)] at hf
        exact hG₁ hT a ha hf
      · exact hG₂ a ha hf

/-! ### The copies of the arguments of consumed parameters -/

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The copies of the words `cp` (position, extent) of a value into fresh blocks -/
def copyArgs : List (Nat × Nat) → Val N → Val N
  | [], as => as
  | (j, e) :: cp, as =>
    let (sa, o, st) := allocTo as.st (word e)
    let as' : Val N := { stmts := as.stmts ++ sa ++ [copyBlock (.var o) (as.vals.getD j (word 0)) (word e)],
                         vals := as.vals.set j (.var o), st := st }
    copyArgs cp as'

/-- The arguments passed to consumed parameters: the copies of those not transferred -/
theorem passArgs_eq {σ : TyEnv} {Γ tys : List (Ty N)} (own : Own) (ctx : Ctx) (args : IExprs N F G σ Γ tys)
    (ls : List Layout) (vals : List L.Expr) : ∀ (cs : List (Nat × Nat × Nat)) (as : Val N),
    passArgs own ctx args ls vals cs as = copyArgs (cs.filterMap fun c =>
      if transferable own ctx args vals c.1 c.2.1 c.2.2 && transferOK ls ctx args vals c.1 c.2.1 then none
      else some (c.2.1, c.2.2)) as
  | [], _ => rfl
  | (i, j, e) :: cs, as => by
    by_cases ht : (transferable own ctx args vals i j e && transferOK ls ctx args vals i j) = true
    · simp only [passArgs, ht, ↓reduceIte, List.filterMap_cons]
      exact passArgs_eq own ctx args ls vals cs as
    · simp only [passArgs, ht, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, copyArgs]
      exact passArgs_eq own ctx args ls vals cs _

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- Expressions which read the locals below `n` only -/
def ValsBelow (vals : List L.Expr) (n : Nat) : Prop :=
  ∀ e ∈ vals, ∀ loc loc' : L.Locals, (∀ x, x < n → loc' x = loc x) → pval loc' e = pval loc e

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The words `ws'` are the words `ws` with those at the positions of `cp` (with their extents)
copied into fresh blocks: above the top of `m`, below that of `m'`, pairwise disjoint -/
def CopyInv (m m' : L.Mem) (cp : List (Nat × Nat)) (ws ws' : List L.Word) : Prop :=
  ws'.length = ws.length ∧ (∀ j, (∀ p ∈ cp, p.1 ≠ j) → ws'.getD j 0 = ws.getD j 0) ∧
  (∀ p ∈ cp, top m ≤ (ws'.getD p.1 0).toNat ∧ (ws'.getD p.1 0).toNat + p.2 ≤ top m' ∧
    heapWords m' (ws'.getD p.1 0).toNat p.2 = heapWords m (ws.getD p.1 0).toNat p.2) ∧
  (∀ p ∈ cp, ∀ q ∈ cp, p.1 ≠ q.1 → (ws'.getD p.1 0).toNat + p.2 ≤ (ws'.getD q.1 0).toNat ∨
    (ws'.getD q.1 0).toNat + q.2 ≤ (ws'.getD p.1 0).toNat)

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem getD_set_ne {α : Type} (l : List α) (j k : Nat) (x d : α) (h : j ≠ k) : (l.set j x).getD k d = l.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem getD_set_eq {α : Type} (l : List α) (j : Nat) (x d : α) (h : j < l.length) : (l.set j x).getD j d = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

set_option maxHeartbeats 4000000 in
include hal in
/-- The copies of the arguments run: each block allocated and copied, the memory extended,
the locals below the copies unchanged -/
theorem copyArgs_run : ∀ (cp : List (Nat × Nat)) (as : Val N), as.vals.all pureE = true →
    ValsBelow as.vals as.st.next → (cp.map Prod.fst).Nodup →
    ∃ X, (copyArgs cp as).stmts = as.stmts ++ X ∧ as.st.next ≤ (copyArgs cp as).st.next ∧
      (copyArgs cp as).st.resolve = as.st.resolve ∧ (copyArgs cp as).st.resolveC = as.st.resolveC ∧
      (copyArgs cp as).vals.length = as.vals.length ∧ (copyArgs cp as).vals.all pureE = true ∧
      ValsBelow (copyArgs cp as).vals (copyArgs cp as).st.next ∧
      ∀ (s : L.St), (∀ p ∈ cp, p.1 < as.vals.length) → ArenaOK s.mem →
        (∀ p ∈ cp, p.2 < 2 ^ 64 ∧ ((as.vals.map (pval s.loc)).getD p.1 0).toNat + p.2 ≤ top s.mem) →
        (cp.map Prod.snd).sum ≤ free s.mem →
        ∃ s', RunsTo prog X s .normal s' ∧ Frame as.st.next (cp.map Prod.snd).sum s s' ∧
          CopyInv s.mem s'.mem cp (as.vals.map (pval s.loc)) ((copyArgs cp as).vals.map (pval s'.loc))
  | [], as, hp, hb, _ => by
    refine ⟨[], by simp [copyArgs], Nat.le_refl _, rfl, rfl, rfl, hp, hb, fun s _ hok _ _ => ⟨s, RunsTo.nil _ _,
      Frame.refl _ _ hok, rfl, fun _ _ => rfl, fun p hp => by simp at hp, fun p hp => by simp at hp⟩⟩
  | (j, e) :: cp, as, hp, hb, hnd => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    obtain ⟨hjn, hnd⟩ := hnd
    generalize hal' : allocTo as.st (word e) = q
    obtain ⟨sa, o, st₁⟩ := q
    obtain ⟨rfl, rfl, hn₁, hr₁, hrC₁⟩ := allocTo_eq hal'
    let as₁ : Val N := ⟨as.stmts ++ [.call [as.st.next] "__alloc" [word e]] ++ [copyBlock (.var as.st.next) (as.vals.getD j (word 0)) (word e)], as.vals.set j (.var as.st.next), st₁⟩
    have hp₁ : as₁.vals.all pureE = true := by
      simp only [as₁, List.all_eq_true]
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact List.all_eq_true.mp hp x hx
      · rfl
    have hb₁ : ValsBelow as₁.vals as₁.st.next := by
      intro x hx loc loc' hloc
      simp only [as₁] at hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hb x hx loc loc' fun y hy => hloc y (by simp only [as₁]; omega)
      · exact hloc _ (by simp only [as₁]; omega)
    obtain ⟨X₁, hX₁, hn', hr', hrC', hlen', hp', hb', hrun'⟩ := copyArgs_run cp as₁ hp₁ hb₁ hnd
    have hca : copyArgs ((j, e) :: cp) as = copyArgs cp as₁ := by simp only [copyArgs, hal']; rfl
    rw [hca]
    refine ⟨[.call [as.st.next] "__alloc" [word e], copyBlock (.var as.st.next) (as.vals.getD j (word 0)) (word e)]
      ++ X₁, by rw [hX₁]; simp [as₁], Nat.le_trans (by show as.st.next ≤ st₁.next; omega) hn',
      by rw [hr']; exact hr₁, by rw [hrC']; exact hrC₁, by rw [hlen']; simp [as₁], hp', hb', fun s hj hok hcp hfree => ?_⟩
    have hjl : j < as.vals.length := hj _ (List.mem_cons_self)
    have hsrc : as.vals.getD j (word 0) ∈ as.vals := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]; exact List.getElem_mem hjl
    have hpj : pureE (as.vals.getD j (word 0)) = true := List.all_eq_true.mp hp _ hsrc
    obtain ⟨he64, hsrcb⟩ := hcp _ (List.mem_cons_self)
    have hfree' : e + (cp.map Prod.snd).sum ≤ free s.mem := by simpa using hfree
    have hjv : (as.vals.map (pval s.loc)).getD j 0 = pval s.loc (as.vals.getD j (word 0)) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hjl, Option.map_some,
        Option.getD_some]
    rw [hjv] at hsrcb
    -- the allocation
    have hn : (pval s.loc (word e)).toNat ≤ free s.mem := by rw [pval_word, toNat_ofNat_lt he64]; omega
    have hex := exec_alloc prog hal 0 as.st.next (word e) (pureE_word _) s hok hn
    set s₂ : L.St := ⟨s.mem.setG TOP (s.mem.glob TOP + pval s.loc (word e)), fun y => if y = as.st.next then s.mem.glob TOP else s.loc y⟩ with hs₂
    have hext₂ : MemExt s.mem s₂.mem := MemExt.alloc s.mem hok _ hn
    have htop₂ : top s₂.mem = top s.mem + e := by
      rw [top_alloc s.mem hok _ hn, pval_word, toNat_ofNat_lt he64]
    have hloc₂ : ∀ x, x < as.st.next → s₂.loc x = s.loc x := by
      intro x hx
      have hne : x ≠ as.st.next := by omega
      simp only [hs₂, hne, ↓reduceIte]
    have hsrc₂ : pval s₂.loc (as.vals.getD j (word 0)) = pval s.loc (as.vals.getD j (word 0)) :=
      hb _ hsrc s.loc s₂.loc hloc₂
    have hok₂ := hext₂.ok
    have hsz₂ : (heap s₂.mem).size = (heap s.mem).size := hext₂.size
    have htopv : (s.mem.glob TOP).toNat = top s.mem := rfl
    -- the copy
    have hbnd : top s.mem + e ≤ (heap s.mem).size := by have := hok.1; unfold free at hfree'; omega
    have hcopy := exec_copy64 prog 0 (.var as.st.next) (as.vals.getD j (word 0)) (word e) rfl hpj (pureE_word _) s₂
      (by
        simp only [pval, hs₂, ↓reduceIte, pval_word, toNat_ofNat_lt he64, hsz₂]
        rw [hsrc₂]
        exact ⟨by rw [htopv]; exact hbnd, Nat.le_trans (by have := hok.1; omega) (le_of_eq hsz₂.symm)⟩)
    obtain ⟨hw₃, hwords₃, -⟩ := copy64_spec e s₂.mem (s.mem.glob TOP) (pval s.loc (as.vals.getD j (word 0)))
      (by rw [hsz₂]; exact hok.2) (by rw [hsz₂, htopv]; exact hbnd) (by rw [htopv]; exact hsrcb)
    set m₃ := s₂.mem.copy64 (L.TieredArray.t0 HEAP) (s.mem.glob TOP) (L.TieredArray.t0 HEAP)
      (pval s.loc (as.vals.getD j (word 0))) e with hm₃
    have hcopy' : (L.exec prog 1 (copyBlock (.var as.st.next) (as.vals.getD j (word 0)) (word e))).run s₂ =
        .ok (.normal, ⟨m₃, s₂.loc⟩) := by
      have hdv : pval s₂.loc (.var as.st.next) = s.mem.glob TOP := by simp [pval, hs₂]
      have hcv : (pval s₂.loc (word e)).toNat = e := by rw [pval_word, toNat_ofNat_lt he64]
      rw [hcopy, hdv, hcv, hsrc₂]
    rw [htopv] at hw₃
    have hext₃ : MemExt s.mem m₃ := MemExt.of_writeAbove hext₂ hw₃
    have htop₃ : top m₃ = top s.mem + e := by rw [hw₃.top_eq, htop₂]
    set s₃ : L.St := ⟨m₃, s₂.loc⟩ with hs₃
    -- the words after the copy
    have hws₁ : as₁.vals.map (pval s₃.loc) = (as.vals.map (pval s.loc)).set j (s.mem.glob TOP) := by
      simp only [as₁, List.map_set]
      congr 1
      · exact List.map_congr_left fun x hx => hb x hx s.loc s₃.loc hloc₂
      · simp only [pval, hs₃, hs₂, ↓reduceIte]
    -- the other copies
    have hcp₁ : ∀ p ∈ cp, p.2 < 2 ^ 64 ∧ ((as₁.vals.map (pval s₃.loc)).getD p.1 0).toNat + p.2 ≤ top s₃.mem := by
      intro p hp
      obtain ⟨h1, h2⟩ := hcp p (List.mem_cons_of_mem _ hp)
      refine ⟨h1, ?_⟩
      rw [hws₁, getD_set_ne _ _ _ _ _ (fun he => hjn p hp he.symm)]
      show _ ≤ top m₃
      omega
    obtain ⟨s', hrun', hfr', hinv'⟩ := hrun' s₃
      (fun p hp => by simp only [as₁, List.length_set]; exact hj p (List.mem_cons_of_mem _ hp)) hext₃.ok hcp₁ (by
      show _ ≤ free m₃
      have := hext₃.size; unfold free at hfree' ⊢; rw [htop₃]; omega)
    have hcp' : ∀ p ∈ cp, p.1 ≠ j := fun p hp => hjn p hp
    obtain ⟨hl', hun', hcopies', hdisj'⟩ := hinv'
    rw [hws₁] at hl' hun' hcopies'
    have hj' : ((copyArgs cp as₁).vals.map (pval s'.loc)).getD j 0 = s.mem.glob TOP := by
      rw [hun' j (fun p hp => hcp' p hp), getD_set_eq _ _ _ _ (by simpa using hjl)]
    have hext' : MemExt m₃ s'.mem := hfr'.1
    refine ⟨s', RunsTo.cons ⟨2, hex⟩ (RunsTo.cons ⟨1, hcopy'⟩ hrun'), ?_, ?_⟩
    · refine ⟨hext₃.trans hext', ?_, fun x hx => ?_⟩
      · have h1 := hfr'.2.1
        have h2 : top s₃.mem = top s.mem + e := htop₃
        simp only [List.map_cons, List.sum_cons]
        omega
      · rw [hfr'.2.2 x (by show x < st₁.next; omega)]; exact hloc₂ x hx
    refine ⟨by rw [hl', List.length_set], fun k hk => ?_, fun p hp => ?_, fun p hp q hq hne => ?_⟩
    · rw [hun' k (fun p hp => hk p (List.mem_cons_of_mem _ hp)),
        getD_set_ne _ _ _ _ _ (fun he => hk (j, e) (List.mem_cons_self) he)]
    · rcases List.mem_cons.mp hp with rfl | hp
      · rw [hj', htopv]
        refine ⟨Nat.le_refl _, ?_, ?_⟩
        · have := hfr'.1.le_top; show _ ≤ top s'.mem; rw [show top s₃.mem = top m₃ from rfl, htop₃] at this; omega
        · show heapWords s'.mem (top s.mem) e = heapWords s.mem ((as.vals.map (pval s.loc)).getD j 0).toNat e
          rw [heapWords_ext hext' (by rw [htop₃]), hjv]
          have h3 : heapWords m₃ (top s.mem) e = heapWords s₂.mem (pval s.loc (as.vals.getD j (word 0))).toNat e :=
            hwords₃
          rw [h3]
          exact heapWords_ext hext₂ hsrcb
      · obtain ⟨h1, h2, h3⟩ := hcopies' p hp
        rw [getD_set_ne _ _ _ _ _ (fun he => hcp' p hp he.symm)] at h3
        refine ⟨by rw [show top s₃.mem = top m₃ from rfl, htop₃] at h1; omega, h2, ?_⟩
        rw [h3]
        obtain ⟨-, hsb⟩ := hcp p (List.mem_cons_of_mem _ hp)
        exact (heapWords_ext hext₃ hsb)
    · have hmem : ∀ r ∈ (j, e) :: cp, r.1 = j ∨ r ∈ cp := fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact Or.inl rfl
        · exact Or.inr hr
      rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
      · exact absurd rfl hne
      · left; rw [hj', htopv]
        obtain ⟨h1, -, -⟩ := hcopies' q hq
        rw [show top s₃.mem = top m₃ from rfl, htop₃] at h1; omega
      · right; rw [hj', htopv]
        obtain ⟨h1, -, -⟩ := hcopies' p hp
        rw [show top s₃.mem = top m₃ from rfl, htop₃] at h1; omega
      · exact hdisj' p hp q hq hne

/-! ### Positions in the words of the arguments -/

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The position of the words of the argument `i` (at the layouts `ls`) -/
def posOf (ls : List Layout) (i : Nat) : Nat := ((ls.take i).map Layout.size).sum

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem posOf_zero (ls : List Layout) : posOf ls 0 = 0 := by simp [posOf]

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem posOf_succ (l : Layout) (ls : List Layout) (i : Nat) : posOf (l :: ls) (i + 1) = l.size + posOf ls i := by
  simp [posOf]

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The arguments before `j` come before it -/
theorem posOf_lt : ∀ (ls : List Layout) (i j : Nat) (hi : i < j) (hj : j ≤ ls.length),
    posOf ls i + (ls[i]'(by omega)).size ≤ posOf ls j
  | [], _, _, _, hj => by simp at hj; omega
  | l :: ls, 0, j + 1, _, hj => by simp [posOf_zero, posOf_succ]
  | l :: ls, i + 1, j + 1, hi, hj => by
    rw [posOf_succ, posOf_succ]
    have := posOf_lt ls i j (by omega) (by simp at hj; omega)
    simp only [List.getElem_cons_succ]
    omega

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The consumed parameters: arrays of elements without blocks, at their positions -/
theorem mem_consumedArgs {ls : List Layout} {cs : List Nat} {c : Nat × Nat × Nat} (h : c ∈ consumedArgs ls cs) :
    ∃ le n, ls[c.1]? = some (.block le n) ∧ c.2.1 = posOf ls c.1 ∧ c.2.2 = n * le.size := by
  unfold consumedArgs at h
  simp only [List.mem_filterMap, List.mem_range] at h
  obtain ⟨i, -, hf⟩ := h
  split at hf
  · split at hf
    · rename_i le n hli
      simp only [Option.some.injEq] at hf
      subst hf
      exact ⟨le, n, hli, rfl, rfl⟩
    · cases hf
  · cases hf

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The consumed parameters by increasing index and position -/
theorem consumedArgs_pairwise (ls : List Layout) (cs : List Nat) :
    (consumedArgs ls cs).Pairwise fun c d => c.1 < d.1 ∧ c.2.1 < d.2.1 := by
  unfold consumedArgs
  refine List.Pairwise.filterMap _ (fun i j hij c hc d hd => ?_) List.pairwise_lt_range
  have key : ∀ k c, (if cs.contains k then match (ls[k]? : Option Layout) with
      | some (.block le n) => some (k, posOf ls k, n * le.size)
      | _ => none else none) = some c → c.1 = k ∧ c.2.1 = posOf ls k ∧ ∃ le n, ls[k]? = some (.block le n) := by
    intro k c h
    split at h
    · split at h
      · rename_i le n hlk
        simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, le, n, hlk⟩
      · cases h
    · cases h
  obtain ⟨hc1, hc2, le, n, hli⟩ := key i c hc
  obtain ⟨hd1, hd2, le', n', hlj⟩ := key j d hd
  have hjl : j < ls.length := by
    rcases (List.getElem?_eq_some_iff.mp hlj) with ⟨h, -⟩; exact h
  have hlt := posOf_lt ls i j hij (by omega)
  have hsz : (ls[i]'(by omega)).size = 1 := by
    rw [List.getElem?_eq_some_iff] at hli
    obtain ⟨_, h⟩ := hli
    rw [h]; rfl
  refine ⟨by omega, ?_⟩
  rw [hc2, hd2]; omega

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- An array argument is a static block of the tuple of the arguments -/
theorem staticBlocks_tuple_at : ∀ (ls : List Layout) (i : Nat) (le : Layout) (n : Nat),
    ls[i]? = some (.block le n) → (posOf ls i, n * le.size) ∈ staticBlocks (.tuple ls)
  | [], _, _, _, h => by simp at h
  | l :: ls, 0, le, n, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [staticBlocks, staticBlockss, posOf_zero]
  | l :: ls, i + 1, le, n, h => by
    simp only [List.getElem?_cons_succ] at h
    have := staticBlocks_tuple_at ls i le n h
    simp only [staticBlocks] at this ⊢
    simp only [staticBlockss, List.mem_append, List.mem_map]
    exact Or.inr ⟨_, this, by rw [posOf_succ]⟩

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The residual footprint of the tuple of the arguments: that of one of them -/
theorem fpWO_tuple_at (m : L.Mem) : ∀ (ls : List Layout) (ws : List L.Word) (P : Nat → Nat → Prop) (a : Nat),
    fpWOs m ls ws P a → ∃ i, ∃ hi : i < ls.length,
      fpWO m ls[i] ((ws.drop (posOf ls i)).take ls[i].size) (fun j => P (posOf ls i + j)) a
  | [], _, _, _, h => by rw [fpWOs_nil] at h; exact h.elim
  | l :: ls, ws, P, a, h => by
    rw [fpWOs_cons] at h
    rcases h with h | h
    · exact ⟨0, by simp, by simpa [posOf_zero] using h⟩
    · obtain ⟨i, hi, h⟩ := fpWO_tuple_at m ls (ws.drop l.size) (fun j => P (l.size + j)) a h
      refine ⟨i + 1, by simp; omega, ?_⟩
      simp only [List.getElem_cons_succ, posOf_succ]
      rw [List.drop_drop] at h
      simpa [Nat.add_assoc] using h

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The footprint of an argument outside `T` -/
theorem fpWsOff_at (m : L.Mem) : ∀ (ls : List Layout) (ws : List L.Word) (T : Nat → Bool) (a i : Nat)
    (hi : i < ls.length), T i = false → fpW m ls[i] ((ws.drop (posOf ls i)).take ls[i].size) a →
    fpWsOff m ls ws T a
  | [], _, _, _, _, hi, _, _ => by simp at hi
  | l :: ls, ws, T, a, 0, _, hT, h => by
    simp only [fpWsOff]
    exact Or.inl ⟨hT, by simpa [posOf_zero] using h⟩
  | l :: ls, ws, T, a, i + 1, hi, hT, h => by
    simp only [fpWsOff]
    refine Or.inr (fpWsOff_at m ls (ws.drop l.size) (fun k => T (k + 1)) a i (by simp at hi; omega) hT ?_)
    simp only [List.getElem_cons_succ, posOf_succ] at h
    rw [List.drop_drop]; simpa [Nat.add_assoc] using h

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- An array layout: of an array type -/
theorem layoutAt_block_inv (p : Ty N → E Layout) (t : Ty N) (le : Layout) (n : Nat)
    (h : layoutAt p t = .ok (.block le n)) : ∃ τ hn, t = .array τ (.lit n hn) ∧ layoutAt p τ = .ok le := by
  cases t with
  | array τ k =>
    obtain ⟨n', hn', le', hk, hle', -, hl⟩ := layoutAt_array p τ k _ h
    cases hl; subst hk; exact ⟨τ, hn', rfl, hle'⟩
  | tuple tys => obtain ⟨ls, hl, -⟩ := layoutAt_tuple p tys _ h; cases hl
  | controlFlow a b => obtain ⟨_, _, hl, -⟩ := layoutAt_cf p a b _ h; cases hl
  | arrow a b =>
    rcases layoutAt_arrow p a b _ h with ⟨_, _, _, _, _, _, _, ⟨_, hl⟩ | ⟨_, _, hl⟩⟩ | ⟨_, _, _, _, _, hl⟩ | ⟨_, _, _, _, _, hl⟩ <;> cases hl
  | adt T targs cargs =>
    simp only [layoutAt] at h
    split at h
    · unfold layoutVec at h
      split at h
      · simp only [Bind.bind, Except.bind] at h; split at h <;> cases h
      · cases h
    split at h
    · unfold layoutIter at h
      split at h
      · simp only [Bind.bind, Except.bind] at h; split at h <;> cases h
      · cases h
    repeat' (split at h; · cases h)
    simp only [Bind.bind, Except.bind] at h
    split at h <;> cases h
  | slice τ => simp only [layoutAt, Bind.bind, Except.bind] at h; split at h <;> cases h
  | scalar ty =>
    rcases ty with t | t <;> cases t <;> simp [layoutAt, Pure.pure, Except.pure] at h
  | _ => simp [layoutAt, Pure.pure, Except.pure] at h

include hW in
/-- A copy of an array into a fresh block represents it (phase L.5d G6: a shallow copy, the
blocks of the elements shared, which avoid the frame as those of the array did) -/
theorem RepF_copy_block {α : Ty N} (hα : α.plain) {le : Layout} {n : Nat}
    (hl : layoutAt (layoutF (maxDepth - 1)) (subst R C α) = .ok (.block le n))
    {x : α.denote (W₀.instW R C).env} {m m' : L.Mem} {w : L.Word} {o : Nat} (hokm : ArenaOK m)
    (hfrb : ∀ a, fr a → a < top m) (hx : RepF (W₀.instW R C) fr m (.block le n) α x [w]) (hm : MemExt m m')
    (htop : top m ≤ o) (ho : o + n * le.size ≤ top m') (ho64 : o < 2 ^ 64)
    (hw : heapWords m' o (n * le.size) = heapWords m w.toNat (n * le.size)) :
    RepF (W₀.instW R C) fr m' (.block le n) α x [UInt64.ofNat o] := by
  obtain ⟨τ, hn, hα', hle⟩ := layoutAt_block_inv _ _ le n hl
  have hfx := hx.2 hα
  refine RepF.of_rep W₀ R C rfl hl hm.ok ?_ fun _ a ha hf => ?_
  · have hx' := (Rep_instW W₀ R C _ α hα x m [w]).mp hx.1
    refine (Rep_instW W₀ R C _ α hα x m' _).mpr ?_
    generalize cast (denote_subst W₀.env R C α).symm x = y at hx' ⊢
    revert y
    rw [hα']
    intro y hy
    rw [Rep_block] at hy ⊢
    obtain ⟨off, hwoff, hlen, htopo, hel⟩ := hy
    simp only [List.cons.injEq, and_true] at hwoff
    subst hwoff
    have hoff64 : off < 2 ^ 64 := by have := hokm.1; have := hokm.2; omega
    rw [toNat_ofNat_lt hoff64] at hw
    refine ⟨o, rfl, hlen, ho, fun i hi => ?_⟩
    rw [heapWords_chunks hw i (by omega)]
    exact Rep_mono hW hm (hel i hi)
  · rw [fpW_block_ofNat _ _ _ _ ho64] at hf
    rcases hf with hb | ⟨i, hi, hf⟩
    · have := hfrb a ha; have := hb.1; omega
    · -- an element of the copy: an element of the array, whose blocks avoid the frame
      rw [heapWords_chunks hw i hi] at hf
      have hel : ∀ b, fpW m le (heapWords m (w.toNat + i * le.size) le.size) b → b < top m := fun b hb =>
        hfx.1.1 b (by rw [fpW_block]; exact Or.inr ⟨i, hi, hb⟩)
      rw [fpW_extW hm hel (fun _ h => h.elim)] at hf
      exact hfx.2 a ha (by rw [fpW_block]; exact Or.inr ⟨i, hi, hf⟩)

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem getD_take_lt' {α : Type} (l : List α) (k j : Nat) (d : α) (h : j < k) : (l.take k).getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ↓reduceIte]

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem getD_drop'' {α : Type} (l : List α) (k j : Nat) (d : α) : (l.drop k).getD j d = l.getD (k + j) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

include hW in
/-- The arguments after the copies of some of them, arrays, into fresh blocks: they represent
the same values -/
theorem RepEnvF_copies {m m' : L.Mem} (hokm : ArenaOK m) (hm : MemExt m m') (hfrb : ∀ a, fr a → a < top m) :
    ∀ {ls : List Layout} {tys : List (Ty N)} {xs : Env N (W₀.instW R C).env tys} {ws ws' : List L.Word}
      (cpi : List Nat), RepEnvF (W₀.instW R C) fr m ls tys xs ws → Tys.plainB tys = true →
      layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls → ws'.length = ws.length →
      (∀ i ∈ cpi, ∃ le n, ls[i]? = some (.block le n)) →
      (∀ j, (∀ i ∈ cpi, posOf ls i ≠ j) → ws'.getD j 0 = ws.getD j 0) →
      (∀ i ∈ cpi, ∀ le n, ls[i]? = some (.block le n) → top m ≤ (ws'.getD (posOf ls i) 0).toNat ∧
        (ws'.getD (posOf ls i) 0).toNat + n * le.size ≤ top m' ∧ (ws'.getD (posOf ls i) 0).toNat < 2 ^ 64 ∧
        heapWords m' (ws'.getD (posOf ls i) 0).toNat (n * le.size) =
          heapWords m (ws.getD (posOf ls i) 0).toNat (n * le.size)) →
      RepEnvF (W₀.instW R C) fr m' ls tys xs ws'
  | [], [], .nil, ws, ws', _, h, _, _, hlen, _, _, _ => by
    simp only [RepEnvF] at h ⊢; subst h; simpa using hlen
  | _ :: _, [], _, _, _, _, h, _, _, _, _, _, _ => by simp [RepEnvF] at h
  | [], _ :: _, _, _, _, _, h, _, _, _, _, _, _ => by simp [RepEnvF] at h
  | l :: ls, τ :: tys, .cons x xs, ws, ws', cpi, h, hpl, hls, hlen, hcpi, hun, hcp => by
    simp only [RepEnvF] at h ⊢
    obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := h
    obtain ⟨hτ, htys⟩ := plains_cons τ tys hpl
    simp only [substs] at hls
    obtain ⟨l', ls', he, hl', hls'⟩ := layoutsAt_cons _ _ _ _ hls
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hlen₁ : w₁.length = l.size :=
      Rep_length (k := maxDepth - 1 + 1) hl' ((Rep_instW W₀ R C l τ hτ x m w₁).mp h₁.1)
    have hlen₂ := RepEnvF.length W₀ R C h₂ htys hls'
    have hlen' : ws'.length = l.size + w₂.length := by rw [hlen, List.length_append, hlen₁]
    -- no copy in the first argument but at its first word, when it is copied
    have hpos : ∀ i ∈ cpi, i ≠ 0 → l.size ≤ posOf (l :: ls) i := by
      intro i hi hi0
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [posOf_succ]; omega
    refine ⟨ws'.take l.size, ws'.drop l.size, ?_, ?_, (List.take_append_drop _ _).symm⟩
    · by_cases h0 : 0 ∈ cpi
      · obtain ⟨le, n, hl0⟩ := hcpi 0 h0
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hl0
        subst hl0
        obtain ⟨w, rfl⟩ : ∃ w, w₁ = [w] := match w₁, hlen₁ with | [w], _ => ⟨w, rfl⟩
        obtain ⟨h1, h2, h3, h4⟩ := hcp 0 h0 le n rfl
        simp only [posOf_zero] at h1 h2 h3 h4
        have hw' : ws'.take (Layout.block le n).size = [UInt64.ofNat (ws'.getD 0 0).toNat] := by
          have hl1 : (Layout.block le n).size = 1 := rfl
          rw [hl1, UInt64.ofNat_toNat]
          match ws', hlen' with
          | w' :: _, _ => rfl
        rw [hw']
        exact RepF_copy_block W₀ R C hW hτ hl' hokm hfrb h₁ hm h1 h2 h3 (by simpa using h4)
      · have htake : ws'.take l.size = w₁ := by
          apply List.ext_getElem? 
          intro j
          by_cases hj : j < l.size
          · have := hun j (fun i hi he => by
              by_cases hi0 : i = 0
              · subst hi0; exact h0 hi
              · have := hpos i hi hi0; omega)
            simp only [List.getD_eq_getElem?_getD] at this
            rw [List.getElem?_take, if_pos hj]
            rw [List.getElem?_append_left (by omega)] at this
            have hj1 : j < ws'.length := by omega
            have hj2 : j < w₁.length := by omega
            rw [List.getElem?_eq_getElem hj1] at this ⊢
            rw [List.getElem?_eq_getElem hj2] at this ⊢
            simp only [Option.getD_some] at this
            rw [this]
          · rw [List.getElem?_take, if_neg hj, List.getElem?_eq_none (by omega)]
        rw [htake]
        exact RepF.mono (instW_mono W₀ hW R C) h₁ hm
    · refine RepEnvF_copies hokm hm hfrb (cpi.filterMap fun i => if i = 0 then none else some (i - 1)) h₂ htys hls'
        (by simp only [List.length_drop]; omega) (fun i hi => ?_) (fun j hj => ?_) (fun i hi le n hli => ?_)
      · simp only [List.mem_filterMap] at hi
        obtain ⟨i₀, hi₀, hf⟩ := hi
        split at hf
        · cases hf
        · simp only [Option.some.injEq] at hf
          obtain ⟨le, n, hli⟩ := hcpi i₀ hi₀
          obtain ⟨i', rfl⟩ : ∃ i', i₀ = i' + 1 := ⟨i₀ - 1, by omega⟩
          simp only [List.getElem?_cons_succ] at hli
          subst hf
          exact ⟨le, n, by simpa using hli⟩
      · rw [getD_drop'', ← hlen₁]
        have := hun (w₁.length + j) (fun i hi he => by
          by_cases hi0 : i = 0
          · subst hi0
            obtain ⟨le, n, hl0⟩ := hcpi 0 hi
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hl0
            subst hl0
            rw [posOf_zero] at he; simp only [Layout.size] at hlen₁; omega
          · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            rw [posOf_succ, ← hlen₁] at he
            exact hj i' (by simp only [List.mem_filterMap]; exact ⟨i' + 1, hi, by simp⟩) (by omega))
        rw [this]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_drop, Nat.zero_add]
      · simp only [List.mem_filterMap] at hi
        obtain ⟨i₀, hi₀, hf⟩ := hi
        split at hf
        · cases hf
        · simp only [Option.some.injEq] at hf
          obtain ⟨i', rfl⟩ : ∃ i', i₀ = i' + 1 := ⟨i₀ - 1, by omega⟩
          subst hf
          simp only [Nat.add_sub_cancel] at hli ⊢
          obtain ⟨h1, h2, h3, h4⟩ := hcp (i' + 1) hi₀ le n (by simpa using hli)
          rw [posOf_succ] at h1 h2 h3 h4
          have hg : (w₁ ++ w₂).getD (l.size + posOf ls i') 0 = w₂.getD (posOf ls i') 0 := by
            rw [← hlen₁]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left]
          rw [hg] at h4
          try simp only [getD_drop'']
          exact ⟨h1, h2, h3, h4⟩

include hW in
/-- An argument, by position -/
theorem RepEnvF_at : ∀ {ls : List Layout} {tys : List (Ty N)} {xs : Env N (W₀.instW R C).env tys} {ws : List L.Word}
    {m : L.Mem}, RepEnvF (W₀.instW R C) fr m ls tys xs ws → Tys.plainB tys = true →
    layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls → ∀ i (hi : i < ls.length),
    ∃ (τ : Ty N) (x : τ.denote (W₀.instW R C).env), τ.plain ∧
      layoutAt (layoutF (maxDepth - 1)) (subst R C τ) = .ok ls[i] ∧
      RepF (W₀.instW R C) fr m ls[i] τ x ((ws.drop (posOf ls i)).take ls[i].size)
  | [], _, _, _, _, _, _, _, _, hi => by simp at hi
  | _ :: _, [], _, _, _, h, _, _, _, _ => by simp [RepEnvF] at h
  | l :: ls, τ :: tys, .cons x xs, ws, m, h, hpl, hls, i, hi => by
    simp only [RepEnvF] at h
    obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := h
    obtain ⟨hτ, htys⟩ := plains_cons τ tys hpl
    simp only [substs] at hls
    obtain ⟨l', ls', he, hl', hls'⟩ := layoutsAt_cons _ _ _ _ hls
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hlen₁ : w₁.length = l.size :=
      Rep_length (k := maxDepth - 1 + 1) hl' ((Rep_instW W₀ R C l τ hτ x m w₁).mp h₁.1)
    cases i with
    | zero =>
      refine ⟨τ, x, hτ, hl', ?_⟩
      simp only [List.getElem_cons_zero, posOf_zero, List.drop_zero]
      rw [List.take_left' hlen₁]; exact h₁
    | succ i =>
      obtain ⟨τ', x', h1, h2, h3⟩ := RepEnvF_at h₂ htys hls' i (by simp at hi; omega)
      refine ⟨τ', x', h1, by simpa using h2, ?_⟩
      simp only [List.getElem_cons_succ, posOf_succ]
      rw [← List.drop_drop, List.drop_left' hlen₁]; exact h3

/-! ### The call of a function of the crate -/

/-- The name of the summary of a callee: its instance's -/
theorem callOut_name {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) (base : String)
    (targs : List (Ty N)) (cargs : List CArg) :
    funName base (targs.map st.resolve) (cargs.map st.resolveC) = instName R C base targs cargs := by
  rw [instName, hres, hresC, substs_eq_map]


theorem fvsOff_fvs {σ : TyEnv} {Γ : List (Ty N)} : ∀ {tys : List (Ty N)} (args : IExprs N F G σ Γ tys) (T : Nat → Bool),
    ∀ x ∈ args.fvsOff T, x ∈ args.fvs
  | _, .nil, _, x, hx => by simp [IExprs.fvsOff] at hx
  | _, .cons e es, T, x, hx => by
    simp only [IExprs.fvsOff, List.mem_append] at hx
    simp only [IExprs.fvs, List.mem_append]
    rcases hx with hx | hx
    · left; split at hx
      · simp at hx
      · exact hx
    · exact Or.inr (fvsOff_fvs es _ x hx)

/-- The arguments outside `T` are other than one in `T` -/
theorem fvsOff_sub {σ : TyEnv} {Γ : List (Ty N)} : ∀ {tys : List (Ty N)} (args : IExprs N F G σ Γ tys)
    (T : Nat → Bool) (i : Nat), T i = true → ∀ x ∈ args.fvsOff T, x ∈ args.fvsExcept i
  | _, .nil, _, _, _, x, hx => by simp [IExprs.fvsOff] at hx
  | _, .cons e es, T, 0, hT, x, hx => by
    simp only [IExprs.fvsOff, hT, ↓reduceIte, List.nil_append] at hx
    simp only [IExprs.fvsExcept]
    exact fvsOff_fvs es _ x hx
  | _, .cons e es, T, i + 1, hT, x, hx => by
    simp only [IExprs.fvsOff, List.mem_append] at hx
    simp only [IExprs.fvsExcept, List.mem_append]
    rcases hx with hx | hx
    · left; split at hx
      · simp at hx
      · exact hx
    · exact Or.inr (fvsOff_sub es _ i hT x hx)

/-- The word of an array: the offset of its block, below the top -/
theorem Rep_block_word {α : Ty N} (hα : α.plain) {le : Layout} {n : Nat}
    (hl : layoutAt (layoutF (maxDepth - 1)) (subst R C α) = .ok (.block le n)) {x : α.denote (W₀.instW R C).env}
    {m : L.Mem} {w : L.Word} (hokm : ArenaOK m) (hx : Rep (W₀.instW R C) m (.block le n) α x [w]) :
    w.toNat + n * le.size ≤ top m := by
  obtain ⟨τ, hn, hα', -⟩ := layoutAt_block_inv _ _ le n hl
  have hx' := (Rep_instW W₀ R C _ α hα x m [w]).mp hx
  generalize cast (denote_subst W₀.env R C α).symm x = y at hx'
  revert y
  rw [hα']
  intro y hy
  rw [Rep_block] at hy
  obtain ⟨off, hwoff, -, htopo, -⟩ := hy
  simp only [List.cons.injEq, and_true] at hwoff
  subst hwoff
  have hoff64 : off < 2 ^ 64 := by have := hokm.1; have := hokm.2; omega
  rw [toNat_ofNat_lt hoff64]; exact htopo

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The words of an argument which no copy touches -/
theorem slice_unchanged {ws ws' : List L.Word} (cp : List (Nat × Nat)) (hlen : ws'.length = ws.length)
    (hun : ∀ j, (∀ p ∈ cp, p.1 ≠ j) → ws'.getD j 0 = ws.getD j 0) (o k : Nat)
    (hcp : ∀ p ∈ cp, p.1 < o ∨ o + k ≤ p.1) : (ws'.drop o).take k = (ws.drop o).take k := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · rename_i hj
    have := hun (o + j) (fun p hp he => by rcases hcp p hp with h | h <;> omega)
    simp only [List.getD_eq_getElem?_getD] at this
    by_cases hb : o + j < ws.length
    · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hb] at this ⊢
      simp only [Option.getD_some] at this
      rw [this]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rfl

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The positions of the consumed parameters, by index -/
theorem consumedArgs_pos_inj {ls : List Layout} {cs : List Nat} {c d : Nat × Nat × Nat}
    (hc : c ∈ consumedArgs ls cs) (hd : d ∈ consumedArgs ls cs) (h : c.2.1 = d.2.1) : c = d := by
  have hp := consumedArgs_pairwise ls cs
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hc
  by_contra hne
  rw [hsplit] at hp hd
  rw [List.pairwise_append, List.pairwise_cons] at hp
  rcases List.mem_append.mp hd with hd | hd
  · have := hp.2.2 d hd c (List.mem_cons_self); omega
  · rcases List.mem_cons.mp hd with rfl | hd
    · exact hne rfl
    · have := hp.2.1.1 d hd; omega

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- An argument which is not consumed: the consumed positions are outside its words -/
theorem consumedArgs_outside {ls : List Layout} {cs : List Nat} {i : Nat} (hi : i < ls.length)
    (hni : ∀ c ∈ consumedArgs ls cs, c.1 ≠ i) {c : Nat × Nat × Nat} (hc : c ∈ consumedArgs ls cs) :
    c.2.1 < posOf ls i ∨ posOf ls i + ls[i].size ≤ c.2.1 := by
  obtain ⟨le, n, hlc, hpos, -⟩ := mem_consumedArgs hc
  have hcl : c.1 < ls.length := by rcases List.getElem?_eq_some_iff.mp hlc with ⟨h, -⟩; exact h
  have hsz : (ls[c.1]'hcl).size = 1 := by
    rw [List.getElem?_eq_some_iff] at hlc; obtain ⟨_, h⟩ := hlc; rw [h]; rfl
  rcases Nat.lt_or_gt_of_ne (hni c hc) with h | h
  · have := posOf_lt ls c.1 i h (by omega); left; omega
  · have := posOf_lt ls i c.1 h (by omega); right; omega

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem take_one_drop {α : Type} (l : List α) (p : Nat) (d : α) (h : p < l.length) :
    (l.drop p).take 1 = [l.getD p d] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  rw [List.drop_eq_getElem_cons h]; rfl

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem posOf_length (ls : List Layout) : posOf ls ls.length = Layout.sizes ls := by
  simp [posOf]

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- A consumed parameter: its word is among the words of the arguments -/
theorem consumedArgs_lt {ls : List Layout} {cs : List Nat} {c : Nat × Nat × Nat} (hc : c ∈ consumedArgs ls cs) :
    c.1 < ls.length ∧ c.2.1 < Layout.sizes ls := by
  obtain ⟨le, n, hlc, hpos, -⟩ := mem_consumedArgs hc
  have hcl : c.1 < ls.length := by rcases List.getElem?_eq_some_iff.mp hlc with ⟨h, -⟩; exact h
  have hsz : (ls[c.1]'hcl).size = 1 := by
    rw [List.getElem?_eq_some_iff] at hlc; obtain ⟨_, h⟩ := hlc; rw [h]; rfl
  refine ⟨hcl, ?_⟩
  by_cases hlast : c.1 + 1 = ls.length
  · have := posOf_length ls
    have h2 : posOf ls (c.1 + 1) = posOf ls c.1 + 1 := by
      simp only [posOf, List.take_add_one, List.getElem?_eq_getElem hcl, Option.toList_some, List.map_append,
        List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsz]
      omega
    rw [hlast] at h2; omega
  · have := posOf_lt ls c.1 ls.length (by omega) (Nat.le_refl _)
    rw [posOf_length] at this; omega
/-! ### Consumed arrays of elements with blocks (phase L.5d G6)

The argument of a consumed array whose elements have blocks is transferred when it is a
variable holding the block: the residual footprint of the variable, its elements, avoids
the owned blocks. -/

omit [Repr N] [Repr F] [Repr G] [DecidableEq N] in
/-- An argument which is a variable -/
theorem varAt_spec {σ : TyEnv} {Γ : List (Ty N)} : ∀ {tys : List (Ty N)} (args : IExprs N F G σ Γ tys) (i x : Nat),
    args.varAt i = some x → ∃ (τ' : Ty N) (v : Var N Γ τ'), v.toNat = x ∧ tys[i]? = some τ' ∧ x ∈ args.fvs
  | _, .nil, _, _, h => by simp [IExprs.varAt] at h
  | _, .cons e es, 0, x, h => by
    cases e <;> simp only [IExprs.varAt, reduceCtorEq] at h
    rename_i v
    simp only [Option.some.injEq] at h
    exact ⟨_, v, h, rfl, by simp [IExprs.fvs, IExpr.fvs, h]⟩
  | _, .cons e es, i + 1, x, h => by
    simp only [IExprs.varAt] at h
    obtain ⟨τ', v, hv, hτ, hx⟩ := varAt_spec es i x h
    exact ⟨τ', v, hv, by simpa using hτ, by simp [IExprs.fvs, hx]⟩

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The layout of an argument -/
theorem layoutsAt_get (p : Ty N → E Layout) : ∀ (tys : List (Ty N)) (ls : List Layout), layoutsAt p tys = .ok ls →
    ∀ (k : Nat) (τ : Ty N), tys[k]? = some τ → ∃ l, ls[k]? = some l ∧ layoutAt p τ = .ok l
  | [], _, _, _, _, h => by simp at h
  | τ :: tys, ls, h, 0, τ', hk => by
    obtain ⟨l, ls', rfl, hl, -⟩ := layoutsAt_cons _ _ _ _ h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    exact ⟨l, rfl, hl⟩
  | τ :: tys, ls, h, k + 1, τ', hk => by
    obtain ⟨l, ls', rfl, -, hls'⟩ := layoutsAt_cons _ _ _ _ h
    simp only [List.getElem?_cons_succ] at hk ⊢
    exact layoutsAt_get p tys ls' hls' k τ' hk


set_option maxHeartbeats 32000000 in
include hplat hW hal in
/-- The call of a function of the crate (phase L.5d G4): its arguments (each at its frame),
those of its consumed parameters transferred (an owned block, read by no other argument nor
after the call) or copied into fresh blocks, then the call; the callee writes only into the
blocks transferred or copied, and its value owns the positions of its summary, in those or
fresh blocks -/
theorem crate_call_caseO {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C)
    {ctx : Ctx} (hctxb : CtxBelow ctx st.next) {own : Own} {d : Dest} {l : Layout} (hd : DestOK ctx st l d)
    {Γ : List (Ty N)} {τ : Ty N} (fn : F) (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N))
    (h₁ : _) (h₂ : _) (args : IExprs N F G (W₀.instW R C).env Γ inputs)
    (hip : inPlaceArgs st.resolve own ctx (.crate fn) τ args = none)
    (hstd : (Stmt.call (.crate fn) targs cargs inputs τ h₁ h₂ args).std)
    (hcal : (Stmt.call (.crate fn) targs cargs inputs τ h₁ h₂ args).callees W₀ R C prog summ)
    (ss : List L.Stmt) (st' : St N) (out : Out)
    (h : stmt summ st ctx own d (.call (.crate fn) targs cargs inputs τ h₁ h₂ args) = .ok (ss, st', out))
    (hl : layout st.resolve (Ty.result τ).value = .ok l) :
    StmtResO W₀ R C prog st ctx own (· ∈ (Stmt.call (.crate fn) targs cargs inputs τ h₁ h₂ args).fvs) d ss st' l out
      (Stmt.call (.crate fn) targs cargs inputs τ h₁ h₂ args).execU := by
  simp only [Stmt.std] at hstd
  simp only [Stmt.callees] at hcal
  obtain ⟨⟨ls₀, l₀, hls₀, hl₀, hrun⟩, hcala⟩ := hcal
  simp only [Ty.value] at hl
  have hl' := hl
  rw [layout_eq R C st hres, hl₀] at hl'
  simp only [Except.ok.injEq] at hl'
  obtain rfl : l = _ := hl'.symm
  have hname := callOut_name R C hres hresC (ctorName fn) targs cargs
  simp only [stmt, hip, Bind.bind, Except.bind] at h
  split at h
  · cases h
  rename_i u hsig
  obtain ⟨hpt, hins, hpins, hpτ, hout⟩ := checkSig_ok st _ _ _ _ _ hsig
  split at h
  · cases h
  rename_i lsIn hlsIn
  rw [hres, ← substs_eq_map, hls₀] at hlsIn
  cases hlsIn
  split at h
  · cases h
  rename_i o ho
  simp only [callOut, hname, Pure.pure, Except.pure, Except.ok.injEq] at ho
  subst ho
  split at h
  · cases h
  rename_i as has
  simp only [hname] at h
  generalize hsm : summ (instName R C (ctorName fn) targs cargs) = sm at h hrun ⊢
  -- the arguments, and the consumed parameters: transferred or copied
  have hA := (expr_correct_aux W₀ R C prog hW hal hplat (sizeOf args)).2.1 st hres hresC ctx hctxb (· ∈ args.fvs)
    args (fun i hi => hi) (Nat.le_refl _) hstd hcala as has ls₀ hls₀
  obtain ⟨hsA, hpA, hrA, -⟩ := hA
  have hVB : ValsBelow as.vals as.st.next := fun e he loc loc' hloc =>
    pval_of_frame (hctxb.mono hsA.1) (Nat.le_refl _) hloc e (hrA e he)
  set cs := consumedArgs ls₀ sm.consumed with hcs
  set Tr : Nat × Nat × Nat → Bool := fun c =>
    transferable own ctx args as.vals c.1 c.2.1 c.2.2 && transferOK ls₀ ctx args as.vals c.1 c.2.1 with hTr
  set cp : List (Nat × Nat) := cs.filterMap (fun c => if Tr c then none else some (c.2.1, c.2.2)) with hcp
  rw [passArgs_eq own ctx args ls₀ as.vals cs as] at h
  have hcpnd : (cp.map Prod.fst).Nodup := by
    have hpw : cp.Pairwise (fun p q => p.1 < q.1) := by
      refine List.Pairwise.filterMap _ (fun c c' hcc b hb b' hb' => ?_) (consumedArgs_pairwise ls₀ sm.consumed)
      split at hb
      · cases hb
      split at hb'
      · cases hb'
      simp only [Option.some.injEq] at hb hb'
      subst hb hb'
      exact hcc.2
    exact (List.pairwise_map.mpr hpw).imp (fun h => Nat.ne_of_lt h)
  obtain ⟨X, hX, hnX, hrX, hrCX, hlenX, hpX, hbX, hrunX⟩ := copyArgs_run prog hal cp as hpA hVB hcpnd
  have hres'' : (copyArgs cp as).st.resolve = st.resolve := by rw [hrX, hsA.2.1]
  have hres' : (copyArgs cp as).st.resolve = subst R C := by rw [hres'', hres]
  have hresC' : (copyArgs cp as).st.resolveC = substCArg C := by rw [hrCX, hsA.2.2, hresC]
  rw [show List.filterMap (fun c => if (transferable own ctx args as.vals c.1 c.2.1 c.2.2 &&
    transferOK ls₀ ctx args as.vals c.1 c.2.1) = true then none else some (c.2.1, c.2.2)) cs = cp from rfl] at h
  simp only [CompileL.call, slots, hres'', hl, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  generalize hci : crateInst (copyArgs cp as).st (ctorName fn) targs cargs = q at h
  obtain ⟨name, st₁⟩ := q
  simp only [callTo] at h
  generalize hf : fresh st₁ l.size = q at h
  obtain ⟨ls, st₂⟩ := q
  try simp only at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨rfl, hst₁, hn₁⟩ := crateInst_ok R C hres' hresC' _ _ _ hci
  have hf' := fresh_spec st₁ l.size
  rw [hf] at hf'; simp only at hf'
  obtain ⟨hndl, hlsl, hrange, hn₂, hr₂, hrC₂⟩ := hf'
  have hstX : StOK as.st (copyArgs cp as).st := ⟨hnX, hrX, hrCX⟩
  have hst₂ : StOK st₁ st₂ := ⟨by omega, hr₂, hrC₂⟩
  refine ⟨hsA.trans (hstX.trans (hst₁.trans hst₂)), fun env v hv => ?_⟩
  rw [Stmt.execU_call] at hv
  obtain ⟨NF, hrunF⟩ := hrun (args.denote env) v hv
  have hplin : Tys.plainB inputs = true := plainB_of_getElem _ (fun j hj => hpins j hj)
  -- the mask of the transferred arguments
  set T : Nat → Bool := fun i => cs.any fun c => c.1 == i && Tr c with hT
  obtain ⟨NA, hrunA⟩ := exprs_mask W₀ R C prog hW hal hplat args hres hresC hctxb hstd hcala hplin has hls₀ T env
  refine ⟨NA + (cp.map Prod.snd).sum + NF, fun fr s₀ hc hown hfree => ?_⟩
  -- the blocks transferred
  let TrL : Nat → Prop := fun la => ∃ c ∈ cs, Tr c = true ∧ as.vals[c.2.1]? = some (.var la)
  let Gt : Nat → Prop := fun a => ∃ q ∈ own, TrL q.1 ∧ blockAt (s₀.loc q.1).toNat q.2 a
  have hF1 : ∀ la, TrL la → ∀ (τ' : Ty N) (v : Var N Γ τ') (lsv : List Nat), v.toNat ∈ args.fvsOff T →
      ctx[v.toNat]? = some lsv → la ∉ lsv := by
    rintro la ⟨c, hc, htr, hval⟩ τ' v lsv hv hlsv hla
    have hTc : T c.1 = true := by
      simp only [hT, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]; exact ⟨c, hc, rfl, htr⟩
    have hfe := fvsOff_sub args T c.1 hTc _ hv
    replace htr := ((Bool.and_eq_true _ _).mp htr).1
    simp only [transferable, hval, Bool.and_eq_true, Bool.not_eq_true'] at htr
    have hmem : la ∈ ctxLocals ctx (args.fvsExcept c.1) := mem_ctxLocals.mpr ⟨_, hfe, lsv, hlsv, hla⟩
    rw [List.contains_iff_mem.mpr hmem] at htr
    simp at htr
  have hcA : CtxRel (W₀.instW R C) st.resolve ctx (· ∈ args.fvs) fr env s₀ := hc.mono fun i hi => by simpa [Stmt.fvs] using hi
  have hownA : OwnInv W₀ R C st.resolve ctx own (· ∈ args.fvs) env s₀ :=
    hown.mono W₀ R C fun i hi => by simpa [Stmt.fvs] using hi
  have hcG : CtxRel (W₀.instW R C) st.resolve ctx (· ∈ args.fvsOff T) Gt env s₀ := by
    refine (hcA.mono fun i hi => fvsOff_fvs args T i hi).reframe _ (fun a ⟨q, hq, _, hb⟩ => (hown.2.1 q hq).2 a hb) ?_
    intro τ' v l' hv hl' hpl lsv hlsv a ⟨q, hq, htl, hb⟩ hf
    exact OwnInv.fpW_avoid W₀ R C hres hownA hcA v (fvsOff_fvs args T _ hv) hl' hpl hlsv (D := [q])
      (fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp; exact ⟨hq, hF1 _ htl τ' v lsv hv hlsv⟩)
      ⟨q, List.mem_singleton_self _, hb⟩ hf
  -- the arguments
  obtain ⟨s₁, hrun₁, hfr₁, hrep₁, hG₁⟩ := hrunA fr Gt s₀ hcA hcG (by omega)
  have hok₁ := hfr₁.1.ok
  have hlen₁ : (as.vals.map (pval s₁.loc)).length = Layout.sizes ls₀ := RepEnvF.length W₀ R C hrep₁ hplin hls₀
  have hcpP : ∀ p ∈ cp, ∃ c ∈ cs, Tr c = false ∧ p = (c.2.1, c.2.2) := by
    intro p hp
    simp only [hcp, List.mem_filterMap] at hp
    obtain ⟨c, hc, hf⟩ := hp
    split at hf
    · cases hf
    · rename_i htr
      simp only [Option.some.injEq] at hf
      exact ⟨c, hc, by simpa using htr, hf.symm⟩
  have hblk : ∀ c ∈ cs, ∃ le n, ls₀[c.1]? = some (.block le n) ∧ c.2.1 = posOf ls₀ c.1 ∧
      c.2.2 = n * le.size ∧ ((as.vals.map (pval s₁.loc)).getD c.2.1 0).toNat + n * le.size ≤ top s₁.mem := by
    intro c hc
    obtain ⟨le, n, hlc, hpos, hext⟩ := mem_consumedArgs hc
    obtain ⟨hcl, hcs⟩ := consumedArgs_lt hc
    obtain ⟨τi, xi, hpi, hli, hri⟩ := RepEnvF_at W₀ R C hW hrep₁ hplin hls₀ c.1 hcl
    have hle : ls₀[c.1] = .block le n := by rw [List.getElem?_eq_some_iff] at hlc; obtain ⟨_, h⟩ := hlc; exact h
    rw [hle] at hli hri
    have hsl : ((as.vals.map (pval s₁.loc)).drop (posOf ls₀ c.1)).take (Layout.block le n).size =
        [(as.vals.map (pval s₁.loc)).getD (posOf ls₀ c.1) 0] :=
      take_one_drop _ _ _ (by rw [hlen₁]; rw [← hpos]; exact hcs)
    rw [hsl] at hri
    refine ⟨le, n, hlc, hpos, hext, ?_⟩
    rw [hpos]; exact Rep_block_word W₀ R C hpi hli hok₁ hri.1
  -- the copies
  obtain ⟨s₂, hrun₂, hfr₂, hci₂⟩ := hrunX s₁
    (fun p hp => by
      obtain ⟨c, hc, -, rfl⟩ := hcpP p hp
      have := (consumedArgs_lt hc).2
      rw [← List.length_map (f := pval s₁.loc), hlen₁]; exact this)
    hok₁
    (fun p hp => by
      obtain ⟨c, hc, -, rfl⟩ := hcpP p hp
      obtain ⟨le, n, -, -, hext, hb⟩ := hblk c hc
      refine ⟨by have := hok₁.1; have := hok₁.2; dsimp only; omega, by dsimp only; rw [hext]; exact hb⟩)
    (by have := hfr₁.free_le; omega)
  obtain ⟨hl₂, hun₂, hcopies₂, hdisj₂⟩ := hci₂
  have hfrb₁ : ∀ a, fr a → a < top s₁.mem := fun a ha => Nat.lt_of_lt_of_le (hc.below a ha) hfr₁.1.le_top
  -- the arguments after the copies
  set cpi : List Nat := cs.filterMap (fun c => if Tr c then none else some c.1) with hcpi
  have hcpiP : ∀ i ∈ cpi, ∃ c ∈ cs, Tr c = false ∧ c.1 = i := by
    intro i hi
    simp only [hcpi, List.mem_filterMap] at hi
    obtain ⟨c, hc, hf⟩ := hi
    split at hf
    · cases hf
    · rename_i htr
      simp only [Option.some.injEq] at hf
      exact ⟨c, hc, by simpa using htr, hf⟩
  have hcpm : ∀ c ∈ cs, Tr c = false → (c.2.1, c.2.2) ∈ cp := fun c hc htr => by
    simp only [hcp, List.mem_filterMap]; exact ⟨c, hc, by simp [htr]⟩
  have hrep₂ : RepEnvF (W₀.instW R C) fr s₂.mem ls₀ inputs (args.denote env)
      ((copyArgs cp as).vals.map (pval s₂.loc)) := by
    refine RepEnvF_copies W₀ R C hW hok₁ hfr₂.1 hfrb₁ cpi hrep₁ hplin hls₀ hl₂ (fun i hi => ?_) (fun j hj => ?_)
      (fun i hi le n hli => ?_)
    · obtain ⟨c, hc, -, rfl⟩ := hcpiP i hi
      obtain ⟨le, n, hlc, -⟩ := mem_consumedArgs hc
      exact ⟨le, n, hlc⟩
    · refine hun₂ j fun p hp hpj => ?_
      obtain ⟨c, hc, htr, rfl⟩ := hcpP p hp
      obtain ⟨-, -, -, hpos, -⟩ := mem_consumedArgs hc
      refine hj c.1 ?_ (by rw [← hpos]; exact hpj)
      simp only [hcpi, List.mem_filterMap]; exact ⟨c, hc, by simp [htr]⟩
    · obtain ⟨c, hc, htr, rfl⟩ := hcpiP i hi
      obtain ⟨le', n', hlc, hpos, hext⟩ := mem_consumedArgs hc
      rw [hlc] at hli
      simp only [Option.some.injEq, Layout.block.injEq] at hli
      obtain ⟨rfl, rfl⟩ := hli
      obtain ⟨h1, h2, h3⟩ := hcopies₂ _ (hcpm c hc htr)
      dsimp only at h1 h2 h3
      rw [hpos, hext] at *
      exact ⟨h1, h2, UInt64.toNat_lt _, h3⟩
  have hlenT : (Layout.tuple ls₀).size ≤ ((copyArgs cp as).vals.map (pval s₂.loc)).length := by
    rw [hl₂, hlen₁]; exact Nat.le_refl _
  -- the blocks of the consumed positions: transferred, or copied
  have hcb : ∀ j e, outP (consumedPos ls₀ sm.consumed) j e → ∀ a,
      blockAt (((copyArgs cp as).vals.map (pval s₂.loc)).getD j 0).toNat e a →
      (∃ c ∈ cs, Tr c = true ∧ c.2.1 = j ∧ ∃ q ∈ own, as.vals[j]? = some (.var q.1) ∧
        blockAt (s₀.loc q.1).toNat q.2 a ∧ a < top s₀.mem) ∨
      (∃ p ∈ cp, p.1 = j ∧ e ≤ p.2 ∧ top s₁.mem ≤ a ∧ a < top s₂.mem) := by
    rintro j e ⟨e', hje', hle⟩ a hb
    simp only [consumedPos, List.mem_map] at hje'
    obtain ⟨c, hc, hce⟩ := hje'
    simp only [Prod.mk.injEq] at hce
    obtain ⟨rfl, rfl⟩ := hce
    by_cases htr : Tr c = true
    · left
      have hnc : ∀ p ∈ cp, p.1 ≠ c.2.1 := by
        intro p hp hpe
        obtain ⟨c', hc', htr', rfl⟩ := hcpP p hp
        have := consumedArgs_pos_inj hc' hc hpe
        subst this
        rw [htr] at htr'; cases htr'
      rw [hun₂ _ hnc] at hb
      have htr' := ((Bool.and_eq_true _ _).mp htr).1
      simp only [transferable] at htr'
      split at htr'
      · rename_i la hval
        simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at htr'
        obtain ⟨⟨-, q, hq, hq1, hq2⟩, -⟩ := htr'
        obtain ⟨⟨lsq, hlsq, hql⟩, hbq⟩ := hown.2.1 q hq
        have hw : (as.vals.map (pval s₁.loc)).getD c.2.1 0 = s₀.loc q.1 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hval, Option.map_some, Option.getD_some, pval]
          rw [← hq1]; exact hfr₁.2.2 _ (hctxb lsq hlsq _ hql)
        rw [hw] at hb
        have hb' : blockAt (s₀.loc q.1).toNat q.2 a := ⟨hb.1, by have := hb.2; omega⟩
        exact ⟨c, hc, htr, rfl, q, hq, by rw [hval, hq1], hb', hbq a hb'⟩
      · cases htr'
    · right
      have hp := hcpm c hc (by simpa using htr)
      obtain ⟨h1, h2, -⟩ := hcopies₂ _ hp
      dsimp only at h1 h2
      exact ⟨_, hp, rfl, hle, by have := hb.1; omega, by have := hb.2; omega⟩
  -- the owned positions of the arguments of the callee
  have hargs : ArgsOwned s₂.mem (.tuple ls₀) ((copyArgs cp as).vals.map (pval s₂.loc))
      (outP (consumedPos ls₀ sm.consumed)) := by
    refine ⟨fun a ha => ?_, fun j e j' e' hp hp' hne _ _ a hb hb' => ?_, fun a hf ho => ?_⟩
    · rw [ownW_iff _ _ _ a hlenT] at ha
      obtain ⟨j, e, hp, -, hb⟩ := ha
      rcases hcb j e hp a hb with ⟨-, -, -, -, -, -, -, -, h⟩ | ⟨-, -, -, -, -, h⟩
      · exact Nat.lt_of_lt_of_le h (hfr₁.1.le_top.trans hfr₂.1.le_top)
      · exact h
    · rcases hcb j e hp a hb with ⟨c, hc, htr, hcj, q, hq, hval, hbq, -⟩ | ⟨p, hpc, hpj, hle, h1, -⟩ <;>
      rcases hcb j' e' hp' a hb' with ⟨c', hc', htr', hcj', q', hq', hval', hbq', -⟩ | ⟨p', hpc', hpj', hle', h1', -⟩
      · have hne' : q.1 ≠ q'.1 := by
          intro hqq
          have hcnt := ((Bool.and_eq_true _ _).mp htr).1
          simp only [transferable] at hcnt
          rw [hcj, hval] at hcnt
          simp only [Bool.and_eq_true, beq_iff_eq] at hcnt
          have := count_ge_two hne hval (by rw [hqq]; exact hval')
          omega
        exact hown.2.2.1 q hq q' hq' hne' a hbq hbq'
      · have := (hown.2.1 q hq).2 a hbq; have := hfr₁.1.le_top; omega
      · have := (hown.2.1 q' hq').2 a hbq'; have := hfr₁.1.le_top; omega
      · have hpp : p.1 ≠ p'.1 := by rw [hpj, hpj']; exact hne
        rw [← hpj] at hb; rw [← hpj'] at hb'
        rcases hdisj₂ p hpc p' hpc' hpp with h | h
        · have := hb.2; have := hb'.1; omega
        · have := hb.1; have := hb'.2; omega
    · rw [fpWO_tuple] at hf
      obtain ⟨i, hi, hfi⟩ := fpWO_tuple_at s₂.mem ls₀ _ _ a hf
      by_cases hic : ∃ c ∈ cs, c.1 = i
      · obtain ⟨c, hc, rfl⟩ := hic
        obtain ⟨le, n, hlc, hpos, hext⟩ := mem_consumedArgs hc
        have hle : ls₀[c.1] = .block le n := by
          rw [List.getElem?_eq_some_iff] at hlc; obtain ⟨_, h⟩ := hlc; exact h
        simp only [hle] at hfi
        rw [fpWO_block] at hfi
        rcases hfi with ⟨hn, -⟩ | ⟨k, hk, hfk⟩
        · refine hn ⟨c.2.2, ?_, by rw [hext]⟩
          simp only [consumedPos, List.mem_map, Nat.add_zero]
          exact ⟨c, hc, by rw [hpos]⟩
        -- an element of the array (phase L.5d G6): its blocks, below the old top, avoid the owned ones
        have hcl := consumedArgs_lt hc
        have hhead : ∀ (ws : List L.Word), c.2.1 < ws.length →
            ((ws.drop (posOf ls₀ c.1)).take (Layout.block le n).size).headD 0 = ws.getD c.2.1 0 := by
          intro ws hws
          rw [show (Layout.block le n).size = 1 from rfl, ← hpos, take_one_drop ws c.2.1 0 hws]; rfl
        rw [hhead _ (by rw [hl₂, hlen₁]; exact hcl.2)] at hfk
        rw [ownW_iff _ _ _ a hlenT] at ho
        obtain ⟨j, e, hp, -, hb⟩ := ho
        by_cases htr : Tr c = true
        · -- transferred: elements without blocks, or a variable of the context
          have htrT := (Bool.and_eq_true _ _).mp htr
          have hTr1 := htrT.1
          simp only [transferable] at hTr1
          split at hTr1
          · rename_i la hval
            simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hTr1
            obtain ⟨⟨-, q, hq, hq1, hq2⟩, -⟩ := hTr1
            obtain ⟨⟨lsq, hlsq, hql⟩, hbq⟩ := hown.2.1 q hq
            have hnc : ∀ p ∈ cp, p.1 ≠ c.2.1 := by
              intro p hp hpe
              obtain ⟨c', hc', htr', rfl⟩ := hcpP p hp
              have := consumedArgs_pos_inj hc' hc hpe
              subst this
              rw [htr] at htr'; cases htr'
            have hw : ((copyArgs cp as).vals.map (pval s₂.loc)).getD c.2.1 0 = s₀.loc la := by
              rw [hun₂ _ hnc]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hval, Option.map_some, Option.getD_some, pval]
              rw [← hq1]; exact hfr₁.2.2 _ (hctxb lsq hlsq _ hql)
            rw [hw] at hfk
            have hTr2 := htrT.2
            simp only [transferOK, hlc, hval, Bool.or_eq_true] at hTr2
            rcases hTr2 with hnb | hvar
            · exact fpW_noBlock _ le hnb _ a hfk
            · cases hx : args.varAt c.1 with
              | none => simp [hx] at hvar
              | some x =>
                have hxl : ctx[x]? = some [la] := by simpa [hx] using hvar
                obtain ⟨τ', v, rfl, hτ', hvf⟩ := varAt_spec args c.1 _ hx
                obtain ⟨l', hl'c, hl'⟩ := layoutsAt_get _ (substs R C inputs) ls₀ hls₀ c.1 (subst R C τ')
                  (by rw [substs_eq_map, List.getElem?_map, hτ']; rfl)
                rw [hlc] at hl'c
                cases hl'c
                have hlv : layout st.resolve τ' = .ok (.block le n) := by rw [layout_eq R C st hres]; exact hl'
                have hpτ' : τ'.plain := by
                  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hτ'
                  rw [← heq]; exact hpins c.1 hlt
                obtain ⟨ls', hls', hpl', -⟩ := hownA.2.2.2 τ' v (.block le n) hvf hlv
                rw [hxl] at hls'
                cases hls'
                obtain ⟨hfpw, -⟩ := hcA.fp τ' v (.block le n) hvf hlv hpτ' [la] hxl
                have hm₀₂ : MemExt s₀.mem s₂.mem := hfr₁.1.trans hfr₂.1
                have hwk : heapWords s₂.mem ((s₀.loc la).toNat + k * le.size) le.size =
                    heapWords s₀.mem ((s₀.loc la).toNat + k * le.size) le.size := by
                  rcases Nat.eq_zero_or_pos le.size with h0 | hpos'
                  · rw [h0]; rfl
                  · apply heapWords_ext hm₀₂
                    have hkn : (k + 1) * le.size ≤ n * le.size := Nat.mul_le_mul_right _ hk
                    rw [Nat.succ_mul] at hkn
                    have hb₀ := hbq ((s₀.loc q.1).toNat + q.2 - 1) ⟨by omega, by omega⟩
                    rw [hq1] at hb₀
                    omega
                rw [hwk] at hfk
                have hel : ∀ b, fpW s₀.mem le (heapWords s₀.mem ((s₀.loc la).toNat + k * le.size) le.size) b →
                    b < top s₀.mem := fun b hb' => hfpw.1 b (by
                  simp only [List.map_cons, List.map_nil]; rw [fpW_block]; exact Or.inr ⟨k, hk, hb'⟩)
                rw [fpW_extW hm₀₂ hel (fun _ h => h.elim)] at hfk
                have hnob := hpl' hpτ' a (by
                  simp only [List.map_cons, List.map_nil]; rw [fpWO_block]; exact Or.inr ⟨k, hk, hfk⟩)
                rcases hcb j e hp a hb with ⟨-, -, -, -, q', hq', -, hbq', -⟩ | ⟨p, -, -, -, hp1, -⟩
                · exact hnob ⟨q', hq', hbq'⟩
                · have := hel a hfk; have := hfr₁.1.le_top; omega
          · cases hTr1
        · -- copied: an element of the argument, whose blocks avoid the blocks transferred
          have hTc : T c.1 = false := by
            simp only [hT, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
            intro c' hc' he htr'
            obtain ⟨le', n', hlc', hpos', -⟩ := mem_consumedArgs hc'
            have := consumedArgs_pos_inj hc' hc (by rw [hpos', hpos, he])
            subst this
            exact htr htr'
          obtain ⟨h1, h2, h3⟩ := hcopies₂ _ (hcpm c hc (by simpa using htr))
          dsimp only at h1 h2 h3
          rw [hext] at h3
          rw [heapWords_chunks h3 k hk] at hfk
          obtain ⟨τi, xi, hpi, hli, hri⟩ := RepEnvF_at W₀ R C hW hrep₁ hplin hls₀ c.1 hcl.1
          rw [hle] at hri
          rw [show ((as.vals.map (pval s₁.loc)).drop (posOf ls₀ c.1)).take (Layout.block le n).size =
            [(as.vals.map (pval s₁.loc)).getD c.2.1 0] by
              rw [show (Layout.block le n).size = 1 from rfl, ← hpos]
              exact take_one_drop _ _ _ (by rw [hlen₁]; exact hcl.2)] at hri
          have hfx := hri.2 hpi
          have hel : ∀ b, fpW s₁.mem le (heapWords s₁.mem (((as.vals.map (pval s₁.loc)).getD c.2.1 0).toNat +
              k * le.size) le.size) b → b < top s₁.mem := fun b hb' =>
            hfx.1.1 b (by rw [fpW_block]; exact Or.inr ⟨k, hk, by simpa using hb'⟩)
          rw [fpW_extW hfr₂.1 hel (fun _ h => h.elim)] at hfk
          have hf₁ : fpW s₁.mem ls₀[c.1] (((as.vals.map (pval s₁.loc)).drop (posOf ls₀ c.1)).take ls₀[c.1].size) a := by
            rw [hle, show (Layout.block le n).size = 1 from rfl, ← hpos,
              take_one_drop _ _ 0 (by rw [hlen₁]; exact hcl.2), fpW_block]
            exact Or.inr ⟨k, hk, by simpa using hfk⟩
          have hoff := fpWsOff_at s₁.mem ls₀ _ T a c.1 hcl.1 hTc hf₁
          rcases hcb j e hp a hb with ⟨c', hc', htr', hcj, q, hq, hval, hbq, -⟩ | ⟨p, -, -, -, hp1, -⟩
          · exact hG₁ a ⟨q, hq, ⟨c', hc', htr', by rw [hcj]; exact hval⟩, hbq⟩ hoff
          · have := hel a hfk; omega
      · have hic' : ∀ c ∈ cs, c.1 ≠ i := fun c hc he => hic ⟨c, hc, he⟩
        have hTi : T i = false := by
          simp only [hT, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
          intro c hc he; exact absurd he (hic' c hc)
        have hsl := slice_unchanged cp hl₂ hun₂ (posOf ls₀ i) ls₀[i].size (fun p hp => by
          obtain ⟨c, hc, -, rfl⟩ := hcpP p hp; exact consumedArgs_outside hi hic' hc)
        rw [hsl] at hfi
        have hf₁ := fpWO_fpW hfi
        obtain ⟨τi, xi, hpi, hli, hri⟩ := RepEnvF_at W₀ R C hW hrep₁ hplin hls₀ i hi
        have hbnd := (hri.2 hpi).1.1
        rw [fpW_extW hfr₂.1 hbnd (fun _ h => h.elim)] at hf₁
        have hoff := fpWsOff_at s₁.mem ls₀ _ T a i hi hTi hf₁
        rw [ownW_iff _ _ _ a hlenT] at ho
        obtain ⟨j, e, hp, -, hb⟩ := ho
        rcases hcb j e hp a hb with ⟨c, hc, htr, hcj, q, hq, hval, hbq, -⟩ | ⟨p, -, -, -, h1, -⟩
        · exact hG₁ a ⟨q, hq, ⟨c, hc, htr, by rw [hcj]; exact hval⟩, hbq⟩ hoff
        · have := hbnd a hf₁; omega
  -- the call
  have hfrb₂ : ∀ a, fr a → a < top s₂.mem := fun a ha => Nat.lt_of_lt_of_le (hfrb₁ a ha) hfr₂.1.le_top
  obtain ⟨n, mem', ws', hn, hext, htop, hrepR, houtR⟩ := hrunF fr s₂.mem _ hfr₂.1.ok hfrb₂ hrep₂ hargs
    (by have := hfr₂.free_le; have := hfr₁.free_le; omega)
  have hinv := invoke_of_run prog n (instName R C (ctorName fn) targs cargs) _ s₂ _ _ hn
  have hexec := exec_call prog n ls (instName R C (ctorName fn) targs cargs) (copyArgs cp as).vals hpX s₂ _ _ hinv
  have hlen' : ws'.length = ls.length := by rw [hlsl]; exact rep_len W₀ R C hres (τ := τ) hpτ hl hrepR.1
  obtain ⟨hm, hout', hmap⟩ := setLocs_spec ls _ { mem := mem', loc := s₂.loc } hndl hlen'
  -- the owned blocks written: transferred, or copied
  have hwr : ∀ a, ownW (.tuple ls₀) ((copyArgs cp as).vals.map (pval s₂.loc)) (outP (consumedPos ls₀ sm.consumed)) a →
      OwnBlock own s₀ a ∨ top s₀.mem ≤ a := by
    intro a ha
    rw [ownW_iff _ _ _ a hlenT] at ha
    obtain ⟨j, e, hp, -, hb⟩ := ha
    rcases hcb j e hp a hb with ⟨-, -, -, -, q, hq, -, hbq, -⟩ | ⟨-, -, -, -, h1, -⟩
    · exact Or.inl ⟨q, hq, hbq⟩
    · exact Or.inr (Nat.le_trans hfr₁.1.le_top h1)
  have hframe : FrameW (fun y => OwnBlock own s₀ y ∨ top s₀.mem ≤ y) st.next (NA + (cp.map Prod.snd).sum + NF) s₀
      (({ mem := mem', loc := s₂.loc } : L.St).setLocs ls ws') := by
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · rw [hm]
      exact ((hfr₁.1.trans hfr₂.1).mono fun _ h => h.elim).trans (hext.mono hwr)
    · rw [hm]; have := hfr₁.2.1; have := hfr₂.2.1; show top mem' ≤ _; omega
    · rw [hout' x (fun hxl => by have := (hrange x hxl).1; have := hst₁.1; have := hsA.1; have := hnX; omega)]
      show s₂.loc x = s₀.loc x
      rw [hfr₂.2.2 x (by have := hsA.1; omega), hfr₁.2.2 x hx]
  have hdone := DestResW.after prog (D := fun y => OwnBlock own s₀ y ∨ top s₀.mem ≤ y)
    (RunsTo.append (RunsTo.append hrun₁ hrun₂) (RunsTo.cons ⟨n + 1, hexec⟩ (RunsTo.nil _ _))) hframe
    (yield_ok prog hd (vars ls) st₂.next (by simp [vars, List.all_map, pureE])
      (fun e he => by
        simp only [vars, List.mem_map] at he
        obtain ⟨x, hx, rfl⟩ := he
        exact Or.inr ⟨by have := (hrange x hx).1; have := hst₁.1; have := hsA.1; have := hnX; omega, by
          rw [hn₂]; exact (hrange x hx).2⟩)
      (fun ls' _ => by simp only [vars, List.length_map]; exact hlsl) _ (by rw [hm]; exact hext.ok)
      (fun m ws => RepF (W₀.instW R C) fr m l τ v ws ∧ OutOK own s₀ m l ws sm.owned)
      (by
        rw [vars_map_pval, hmap, hm]
        exact ⟨hrepR, houtR.weaken (fun y hy => hwr y hy) (hfr₁.1.le_top.trans hfr₂.1.le_top)⟩))
  rw [Nat.add_zero] at hdone
  rw [hX]
  exact DestResW.dropAbove prog hdone
/-! ### Loop states owning their blocks (phase L.5d G5)

The owned positions of the payloads of a `ControlFlow` value, the vacuous ones of the variant
it is not, and the loop whose state owns blocks across the iterations. -/

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem outP_cfCont (out : Out) (j e : Nat) : outP (cfCont out) j e ↔ outP out (1 + j) e := by
  simp only [outP, cfCont, List.mem_filterMap]
  constructor
  · rintro ⟨e', ⟨⟨a, b⟩, hq, hf⟩, hle⟩
    split at hf
    · rename_i h1
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨b, by rw [show 1 + (a - 1) = a by omega]; exact hq, hle⟩
    · cases hf
  · rintro ⟨e', hq, hle⟩
    exact ⟨e', ⟨(1 + j, e'), hq, by simp⟩, hle⟩

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem outP_cfBreak (na : Nat) (out : Out) (j e : Nat) : outP (cfBreak na out) j e ↔ outP out (1 + na + j) e := by
  simp only [outP, cfBreak, List.mem_filterMap]
  constructor
  · rintro ⟨e', ⟨⟨a, b⟩, hq, hf⟩, hle⟩
    split at hf
    · rename_i h1
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨b, by rw [show 1 + na + (a - (1 + na)) = a by omega]; exact hq, hle⟩
    · cases hf
  · rintro ⟨e', hq, hle⟩
    exact ⟨e', ⟨(1 + na + j, e'), hq, by simp⟩, hle⟩

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- Fewer owned positions where the layout has blocks: those elsewhere are vacuous -/
theorem OutW.sub_at {D : Nat → Prop} {t₀ : Nat} {m : L.Mem} {l : Layout} {ws : List L.Word} {o o' : Out}
    (h : OutW D t₀ m l ws o) (hlen : l.size ≤ ws.length)
    (hP : ∀ j e, ownAt l ws j e → outP o' j e → outP o j e) : OutW D t₀ m l ws o' := by
  have hw : ∀ a, ownW l ws (outP o') a → ownW l ws (outP o) a := by
    intro a ha
    rw [ownW_iff l _ _ a hlen] at ha ⊢
    obtain ⟨j, e, hp, hat, hb⟩ := ha
    exact ⟨j, e, hP j e hat hp, hat, hb⟩
  refine ⟨fun a ha => h.1 a (hw a ha), fun j e j' e' hp hp' hne ha ha' => h.2.1 j e j' e' (hP j e ha hp)
    (hP j' e' ha' hp') hne ha ha', fun a hf hown => ?_, fun _ => hlen⟩
  rcases fpWO_mono m (P' := outP o) l ws a hf with hfo | hwo
  · exact h.2.2.1 a hfo (hw a hown)
  · rw [ownW_iff l _ _ a hlen] at hwo hown
    obtain ⟨j₁, e₁, ⟨hp₁, hn₁⟩, ha₁, hb₁⟩ := hwo
    obtain ⟨j₂, e₂, hp₂, ha₂, hb₂⟩ := hown
    by_cases hj : j₁ = j₂
    · subst hj
      obtain rfl := ownAt_unique l ws j₁ e₁ e₂ ha₁ ha₂
      exact hn₁ hp₂
    · exact h.2.1 j₁ e₁ j₂ e₂ hp₁ (hP j₂ e₂ ha₂ hp₂) hj ha₁ ha₂ a hb₁ hb₂

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem outP_cfCont_fun (out : Out) : (fun j e => outP out (1 + j) e) = outP (cfCont out) := by
  funext j e; exact propext (outP_cfCont out j e).symm

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem outP_cfBreak_fun (na : Nat) (out : Out) : (fun j e => outP out (1 + na + j) e) = outP (cfBreak na out) := by
  funext j e; exact propext (outP_cfBreak na out j e).symm

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The payload of `continue`: its owned positions -/
theorem OutW_cont {D : Nat → Prop} {t₀ : Nat} {m : L.Mem} {la lb : Layout} {ws : List L.Word} {o : Out}
    (h : OutW D t₀ m (.cf la lb) ws o) (htag : ws.headD 0 = 0) (hlen : (Layout.cf la lb).size ≤ ws.length) :
    OutW D t₀ m la ((ws.drop 1).take la.size) (cfCont o) := by
  simp only [Layout.size] at hlen
  have hpl : ((ws.drop 1).take la.size).length = la.size := by simp; omega
  have hw : ∀ a, ownW la ((ws.drop 1).take la.size) (outP (cfCont o)) a → ownW (.cf la lb) ws (outP o) a := by
    intro a ha
    rw [ownW_cf]; left; refine ⟨htag, ?_⟩
    rw [outP_cfCont_fun]; exact ha
  have hat : ∀ j e, ownAt la ((ws.drop 1).take la.size) j e → ownAt (.cf la lb) ws (1 + j) e := by
    intro j e ha
    rw [ownAt_cf]; exact Or.inl ⟨htag, j, rfl, ha⟩
  have hget : ∀ j, j < la.size → ws.getD (1 + j) 0 = ((ws.drop 1).take la.size).getD j 0 := by
    intro j hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
  refine ⟨fun a ha => h.1 a (hw a ha), fun j e j' e' hp hp' hne ha ha' a hb hb' => ?_, fun a hf hown => ?_,
    fun _ => by omega⟩
  · rw [outP_cfCont] at hp hp'
    refine h.2.1 (1 + j) e (1 + j') e' hp hp' (by omega) (hat j e ha) (hat j' e' ha') a ?_ ?_
    · rw [hget j (ownAt_lt la _ j e ha)]; exact hb
    · rw [hget j' (ownAt_lt la _ j' e' ha')]; exact hb'
  · refine h.2.2.1 a ?_ (hw a hown)
    rw [fpWO_cf]; left; refine ⟨htag, ?_⟩
    rw [outP_cfCont_fun]; exact hf

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The payload of `break`: its owned positions -/
theorem OutW_done {D : Nat → Prop} {t₀ : Nat} {m : L.Mem} {la lb : Layout} {ws : List L.Word} {o : Out}
    (h : OutW D t₀ m (.cf la lb) ws o) (htag : ws.headD 0 = 1) (hlen : (Layout.cf la lb).size ≤ ws.length) :
    OutW D t₀ m lb (ws.drop (1 + la.size)) (cfBreak la.size o) := by
  simp only [Layout.size] at hlen
  have hw : ∀ a, ownW lb (ws.drop (1 + la.size)) (outP (cfBreak la.size o)) a → ownW (.cf la lb) ws (outP o) a := by
    intro a ha
    rw [ownW_cf]; right; refine ⟨htag, ?_⟩
    rw [outP_cfBreak_fun]; exact ha
  have hat : ∀ j e, ownAt lb (ws.drop (1 + la.size)) j e → ownAt (.cf la lb) ws (1 + la.size + j) e := by
    intro j e ha
    rw [ownAt_cf]; exact Or.inr ⟨htag, j, rfl, ha⟩
  have hget : ∀ j, ws.getD (1 + la.size + j) 0 = (ws.drop (1 + la.size)).getD j 0 := by
    intro j
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  refine ⟨fun a ha => h.1 a (hw a ha), fun j e j' e' hp hp' hne ha ha' a hb hb' => ?_, fun a hf hown => ?_,
    fun _ => by simp; omega⟩
  · rw [outP_cfBreak] at hp hp'
    refine h.2.1 _ e _ e' hp hp' (by omega) (hat j e ha) (hat j' e' ha') a ?_ ?_
    · rw [hget j]; exact hb
    · rw [hget j']; exact hb'
  · refine h.2.2.1 a ?_ (hw a hown)
    rw [fpWO_cf]; right; refine ⟨htag, ?_⟩
    rw [outP_cfBreak_fun]; exact hf


omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem unread_unread (own : Own) (ctx : Ctx) (xs : List Nat) : (own.unread ctx xs).unread ctx xs = own.unread ctx xs := by
  simp only [Own.unread, List.filter_filter, Bool.and_self]

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem kept_unread (own : Own) (ctx : Ctx) (xs fvs : List Nat) (l : Layout) : (own.unread ctx xs).kept ctx xs fvs l = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro p hp
  obtain ⟨hp1, hp2, -⟩ := mem_kept.mp hp
  exact (mem_unread.mp hp1).2 hp2

set_option maxHeartbeats 8000000 in
omit [Repr F] [Repr G] in
include hW in
/-- The compiled loop with the owned positions `S` of its state (phase L.5d G5): by the partial
correctness of the unchecked loop, from a state whose loop locals hold the words of the
state, owning `S` in blocks owned at the entry of the loop by locals which the body does
not read, or fresh; each iteration gives the body these blocks (`bind_cont`), and the body
gives them back owned when it continues -/
theorem loop_runO {Γ : List (Ty N)} {α β : Ty N} {Δ : List (Ty N)} {st st₁ st₂ st₃ : St N} {ctx : Ctx}
    (hres : st.resolve = subst R C) (hctxb : CtxBelow ctx st.next) {d : Dest} {lb : Layout}
    (hd : DestOK ctx st lb d) (hdp : ∀ ls, d = .locals ls → β.plain) (p : Pat N α Δ)
    (body : Stmt N F G (W₀.instW R C).env (Δ ++ Γ) (.result (.controlFlow α β)))
    {la : Layout} (hla : layout st.resolve α = .ok la) (hlb : layout st.resolve β = .ok lb) (hpα : α.plain)
    (hpcf : (Ty.controlFlow α β).plain)
    {stl : List Nat} (hstl : stl.Nodup)
    (hstlr : ∀ x ∈ stl, st.next ≤ x ∧ x < st₁.next) (hst₁ : StOK st st₁)
    {vs : List (List Nat)} (hvs : bindPat st₁.resolve p stl = .ok vs)
    {cf : List Nat} (hf : fresh st₁ (1 + la.size + lb.size) = (cf, st₂))
    {own : Own} {S ob : Out} (hcov : ∀ j e, outP S j e → outP (cfCont ob) j e)
    {sb : List L.Stmt} (hB : StmtResO W₀ R C prog st₂ (vs ++ ctx) (Own.bound vs la stl S) (· ∈ body.fvs)
      (.locals cf) sb st₃ (.cf la lb) ob body.execU)
    {lv : Nat → Prop} (hlive : ∀ i ∈ down Δ.length body.fvs, lv i)
    (env : Env N (W₀.instW R C).env Γ) :
    ∀ (x : α.denote (W₀.instW R C).env) (r : β.denote (W₀.instW R C).env),
      loopU (fun x => body.execU ((p.bindEnv x).append env)) x = some r →
      ∃ Nb, ∀ (fr : Nat → Prop) (s₀ s : L.St), CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ →
      OwnInv W₀ R C st.resolve ctx own lv env s₀ →
      MemExtW (OwnBlock (own.unread ctx (down Δ.length body.fvs)) s₀) s₀.mem s.mem →
      (∀ y, y < st.next → s.loc y = s₀.loc y) →
      RepF (W₀.instW R C) fr s.mem la α x (stl.map s.loc) →
      OutOK (own.unread ctx (down Δ.length body.fvs)) s₀ s.mem la (stl.map s.loc) S →
      Nb ≤ free s.mem →
      DestResW prog (fun y => OwnBlock (own.unread ctx (down Δ.length body.fvs)) s₀ y ∨ top s₀.mem ≤ y) st d
        [.while (.cmp .eq (word 0) (word 0))
          (seqOf (sb ++ [.ite (.cmp .eq (.var cf.head!) (word 0)) (seqOf (sets stl (vars ((cf.drop 1).take la.size))))
            (seqOf (yield d (vars (cf.drop (1 + la.size))) ++ [.brk]))]))] s Nb
        (fun m ws => RepF (W₀.instW R C) fr m lb β r ws ∧
          OutW (OwnBlock (own.unread ctx (down Δ.length body.fvs)) s₀) (top s₀.mem) m lb ws (cfBreak la.size ob)) := by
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
  have hvs' : bindPat st.resolve p stl = .ok vs := by rw [← hst₁.2.1]; exact hvs
  generalize hlive_def : down Δ.length body.fvs = live at hlive ⊢
  have hbo : bindOwn (own.unread ctx live) ctx live live vs la stl S = Own.bound vs la stl S := by
    simp only [bindOwn, kept_unread, List.nil_append]
  -- the body, from a state of the invariant: its context and owned locals
  have hpre : ∀ (x : α.denote (W₀.instW R C).env) (fr : Nat → Prop) (s₀ s : L.St),
      CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ → OwnInv W₀ R C st.resolve ctx own lv env s₀ →
      MemExtW (OwnBlock (own.unread ctx live) s₀) s₀.mem s.mem → (∀ y, y < st.next → s.loc y = s₀.loc y) →
      RepF (W₀.instW R C) fr s.mem la α x (stl.map s.loc) → OutOK (own.unread ctx live) s₀ s.mem la (stl.map s.loc) S →
      CtxRel (W₀.instW R C) st₂.resolve (vs ++ ctx) (· ∈ body.fvs) fr ((p.bindEnv x).append env) s ∧
      OwnInv W₀ R C st₂.resolve (vs ++ ctx) (Own.bound vs la stl S) (· ∈ body.fvs) ((p.bindEnv x).append env) s ∧
      ∀ y, OwnBlock (Own.bound vs la stl S) s y → OwnBlock (own.unread ctx live) s₀ y ∨ top s₀.mem ≤ y := by
    intro x fr s₀ s hc hown hm hloc hx hxo
    have hstll : stl.length = la.size := by have := rep_len W₀ R C hres hpα hla hx.1; simpa using this
    have hown₁ : OwnInv W₀ R C st.resolve ctx (own.unread ctx live) lv env s₀ := hown.filter W₀ R C hres hc _
    have := bind_cont W₀ R C hW hres hctxb p stl hvs' hpα hla hstll hstl (fun y hy => (hstlr y hy).1) live live
      hlive (fun j hj => by rw [← hlive_def]; exact liveExt_of_down (fun i hi => hi) j hj) S x hc hown₁
      (by rw [unread_unread]; exact hm) (fun ls hls y hy => hloc y (hctxb ls hls y hy)) hx
      (by rw [kept_unread]; intro a ha; exact absurd ha (OwnBlock_nil _ a)) (by rw [unread_unread]; exact hxo)
    rw [hbo] at this
    rw [hst₂'.2.1]
    exact this
  have hcv₀ : ∀ (s : L.St), cval s.loc (.cmp .eq (word 0) (word 0)) = true := fun _ => rfl
  intro x r hloop
  refine IR.loopU.partial_correctness _ (fun x r => ∃ Nb, ∀ (fr : Nat → Prop) (s₀ s : L.St),
    CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ → OwnInv W₀ R C st.resolve ctx own lv env s₀ →
    MemExtW (OwnBlock (own.unread ctx live) s₀) s₀.mem s.mem → (∀ y, y < st.next → s.loc y = s₀.loc y) →
    RepF (W₀.instW R C) fr s.mem la α x (stl.map s.loc) → OutOK (own.unread ctx live) s₀ s.mem la (stl.map s.loc) S →
    Nb ≤ free s.mem →
    DestResW prog (fun y => OwnBlock (own.unread ctx live) s₀ y ∨ top s₀.mem ≤ y) st d
      [.while (.cmp .eq (word 0) (word 0))
        (seqOf (sb ++ [.ite (.cmp .eq (.var (c₀ :: cf').head!) (word 0))
          (seqOf (sets stl (vars (((c₀ :: cf').drop 1).take la.size))))
          (seqOf (yield d (vars ((c₀ :: cf').drop (1 + la.size))) ++ [.brk]))]))] s Nb
      (fun m ws => RepF (W₀.instW R C) fr m lb β r ws ∧
        OutW (OwnBlock (own.unread ctx live) s₀) (top s₀.mem) m lb ws (cfBreak la.size ob)))
    ?_ x r hloop
  intro loopU' _ ihl x r hstep  -- `_`: the approximation hypothesis (Lean 4.38)
  obtain ⟨cfv, hbody, hmatch⟩ := Option.bind_eq_some_iff.mp hstep
  obtain ⟨NB, hB'⟩ := hB.2 _ cfv hbody
  -- the locals below the loop locals, past the body
  have hkeep : ∀ (s s₁ : L.St), (∀ y, y < st₂.next → y ∉ c₀ :: cf' → s₁.loc y = s.loc y) →
      ∀ y, y < st₁.next → s₁.loc y = s.loc y := fun s s₁ hout y hy =>
    hout y (by have := hst₂.1; omega) (fun hyl => by have := (hcfr y hyl).1; omega)
  cases cfv with
  | cont x' =>
    try simp only at hmatch
    obtain ⟨NR, hR⟩ := ihl x' r hmatch
    refine ⟨NB + NR, fun fr s₀ s hc hown hm hloc hx hxo hfree => ?_⟩
    have hstll : stl.length = la.size := by have := rep_len W₀ R C hres hpα hla hx.1; simpa using this
    obtain ⟨hcB, hownB, hD⟩ := hpre x fr s₀ s hc hown hm hloc hx hxo
    obtain ⟨s₁, hrun₁, hm₁, ht₁, hout₁, hmap₁F, hoo₁⟩ := hB' fr s hcB hownB (by omega)
    simp only [Ty.value] at hmap₁F
    have hmap₁ := hmap₁F.1
    rw [Rep_cont] at hmap₁
    obtain ⟨wa, hwa, hcfw⟩ := hmap₁
    have hlwa := rep_len W₀ R C hres hpα hla hwa
    -- the new state, within the value of the body
    have hwaF : RepF (W₀.instW R C) fr s₁.mem la α x' wa := RepF.of_rep W₀ R C hres hla hm₁.ok hwa
      fun _ a ha hf => (hmap₁F.2 hpcf).2 a ha (by rw [hcfw]; exact (fpW_cont_words s₁.mem la lb wa hlwa a).mpr hf)
    -- its owned positions
    have hoo₂ : OutW (OwnBlock (Own.bound vs la stl S) s) (top s.mem) s₁.mem la wa (cfCont ob) := by
      have := OutW_cont hoo₁ (by rw [hcfw]; rfl) (by rw [hcfw]; simp [zeros, Layout.size]; omega)
      rwa [hcfw, List.cons_append, List.drop_succ_cons, List.drop_zero, List.take_left' hlwa] at this
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hcfw
    obtain ⟨hc₀v, hcf'⟩ := hcfw
    simp only [List.drop_succ_cons, List.drop_zero]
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
    have hwords : stl.map s₂.loc = wa := by
      rw [hmap₂, vars_map_pval, List.map_take, hcf', List.take_left' hlwa]
    have hstl₂ : RepF (W₀.instW R C) fr s₂.mem la α x' (stl.map s₂.loc) := by
      rw [hwords, hm₂]; exact hwaF
    have hoo₃ : OutOK (own.unread ctx live) s₀ s₂.mem la (stl.map s₂.loc) S := by
      rw [hwords, hm₂]
      exact (hoo₂.sub fun j e h => hcov j e h).weaken hD hm.le_top
    have hm₂' : MemExtW (OwnBlock (own.unread ctx live) s₀) s₀.mem s₂.mem := by
      rw [hm₂]
      exact MemExtW.dropAbove ((hm.mono fun y h => Or.inl h).trans (hm₁.mono hD))
    have hloc₂ : ∀ y, y < st.next → s₂.loc y = s₀.loc y := fun y hy =>
      (hout₂ y (fun hyl => by have := (hstlr y hyl).1; omega)).trans
        ((hkeep s s₁ hout₁ y (by have := hst₁.1; omega)).trans (hloc y hy))
    have hfr₂ : FrameW (fun y => OwnBlock (own.unread ctx live) s₀ y ∨ top s₀.mem ≤ y) st.next NB s s₂ :=
      ⟨hm₂ ▸ hm₁.mono hD, hm₂ ▸ ht₁, fun y hy =>
        (hout₂ y (fun hyl => by have := (hstlr y hyl).1; omega)).trans (hkeep s s₁ hout₁ y (by have := hst₁.1; omega))⟩
    refine DestResW.while_cont_iter prog rfl rfl (hcv₀ s) hrun₁ ?_ hrun₂ hfr₂
      (hR fr s₀ s₂ hc hown hm₂' hloc₂ hstl₂ hoo₃ (by have := hfr₂.free_le; omega))
    simp only [cval, pval, L.Cmp.eval, word]
    rw [show (c₀ :: cf').head! = c₀ from rfl, hc₀v]
    decide
  | done y =>
    obtain rfl : y = r := Option.some.inj hmatch
    refine ⟨NB, fun fr s₀ s hc hown hm hloc hx hxo hfree => ?_⟩
    obtain ⟨hcB, hownB, hD⟩ := hpre x fr s₀ s hc hown hm hloc hx hxo
    obtain ⟨s₁, hrun₁, hm₁, ht₁, hout₁, hmap₁F, hoo₁⟩ := hB' fr s hcB hownB hfree
    simp only [Ty.value] at hmap₁F
    have hmap₁ := hmap₁F.1
    rw [Rep_done] at hmap₁
    obtain ⟨wb, hwb, hcfw⟩ := hmap₁
    have hwbF : RepF (W₀.instW R C) fr s₁.mem lb β y wb := RepF.of_rep W₀ R C hres hlb hm₁.ok hwb
      fun _ a ha hf => (hmap₁F.2 hpcf).2 a ha (by rw [hcfw]; exact (fpW_done_words s₁.mem la lb wb a).mpr hf)
    have hlwb := rep_len W₀ R C hres (plain_cf α β hpcf).2 hlb hwb
    have hoo₂ : OutW (OwnBlock (own.unread ctx live) s₀) (top s₀.mem) s₁.mem lb wb (cfBreak la.size ob) := by
      have := OutW_done hoo₁ (by rw [hcfw]; rfl) (by rw [hcfw]; simp [zeros, Layout.size]; omega)
      have hd' : List.drop (1 + la.size) (1 :: zeros la.size ++ wb) = wb := by
        rw [Nat.add_comm, List.cons_append, List.drop_succ_cons, List.drop_left' (by simp [zeros])]
      rw [hcfw, hd'] at this
      exact this.weaken hD hm.le_top
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hcfw
    obtain ⟨hc₀v, hcf'⟩ := hcfw
    have hdrop : (cf'.drop la.size).map s₁.loc = wb := by
      rw [List.map_drop, hcf', List.drop_left' (by simp [zeros])]
    have hfr₁ : FrameW (fun y => OwnBlock (own.unread ctx live) s₀ y ∨ top s₀.mem ≤ y) st.next NB s s₁ :=
      ⟨hm₁.mono hD, ht₁, fun y hy => hkeep s s₁ hout₁ y (by have := hst₁.1; omega)⟩
    have hy : DestResW prog (fun y => OwnBlock (own.unread ctx live) s₀ y ∨ top s₀.mem ≤ y) st d
        (yield d (vars (cf'.drop la.size))) s₁ 0
        (fun m ws => RepF (W₀.instW R C) fr m lb β y ws ∧
          OutW (OwnBlock (own.unread ctx live) s₀) (top s₀.mem) m lb ws (cfBreak la.size ob)) := by
      refine yield_ok prog hd _ st₂.next (vars_pure _) ?_ ?_ s₁ hm₁.ok _ ?_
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
      · rw [vars_map_pval, hdrop]; exact ⟨hwbF, hoo₂⟩
    rw [show 1 + la.size = la.size + 1 by omega, List.drop_succ_cons, ← Nat.add_zero NB]
    refine DestResW.while_done prog rfl rfl (hcv₀ s) hrun₁ ?_ hfr₁ hy
    simp only [cval, pval, L.Cmp.eval, word]
    rw [show (c₀ :: cf').head! = c₀ from rfl, hc₀v]
    decide

/-- Other owned positions, following from those of the value -/
theorem StmtResO.out_of {Γ : List (Ty N)} {τ : Ty N} {st st' : St N} {ctx : Ctx} {own : Own} {S : Nat → Prop}
    {d : Dest} {ss : List L.Stmt} {l : Layout} {out out' : Out}
    {val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)}
    (h : StmtResO W₀ R C prog st ctx own S d ss st' l out val)
    (hP : ∀ env v, val env = some v → ∀ fr m ws (D : Nat → Prop) t₀, RepF (W₀.instW R C) fr m l τ.value v ws →
      OutW D t₀ m l ws out → OutW D t₀ m l ws out') :
    StmtResO W₀ R C prog st ctx own S d ss st' l out' val := by
  refine ⟨h.1, fun env v hv => ?_⟩
  obtain ⟨Nb, h'⟩ := h.2 env v hv
  exact ⟨Nb, fun fr s₀ hc hown hfree => DestResW.weaken prog (Nat.le_refl _)
    (fun m ws hq => ⟨hq.1, hP env v hv fr m ws _ _ hq.1 hq.2⟩) (h' fr s₀ hc hown hfree)⟩

omit [Repr F] [Repr G] in
/-- The positions of the payload a `ControlFlow` value does not have, owned vacuously -/
theorem OutW_cfInactive {st : St N} (hres : st.resolve = subst R C) {Γ : List (Ty N)} {τ : Ty N}
    (e : IExpr N F G (W₀.instW R C).env Γ τ) {l : Layout} (hl : layout st.resolve τ = .ok l)
    {env : Env N (W₀.instW R C).env Γ} {m : L.Mem} {ws : List L.Word}
    (hr : Rep (W₀.instW R C) m l τ (e.denote env) ws) {D : Nat → Prop} {t₀ : Nat} {o : Out}
    (h : OutW D t₀ m l ws o) : OutW D t₀ m l ws (o ++ cfInactive st.resolve e) := by
  cases e with
  | continue_ α β e' =>
    simp only [cfInactive]
    split
    · rename_i la lb hpl hla hlb
      have hpcf : (Ty.controlFlow α β).plain := by simpa using hpl
      have hpα := (plain_cf α β hpcf).1
      rw [layout_cf R C hres hla hlb] at hl
      obtain rfl : Layout.cf la lb = l := by simpa using hl
      simp only [IExpr.denote] at hr
      rw [Rep_cont] at hr
      obtain ⟨wa, hwa, rfl⟩ := hr
      have hlwa := rep_len W₀ R C hres hpα hla hwa
      refine OutW.sub_at h (by simp [Layout.size, zeros]; omega) fun j e₁ ha hp => ?_
      rw [ownAt_cf] at ha
      rcases ha with ⟨-, i, rfl, ha⟩ | ⟨h1, -⟩
      · obtain ⟨e', hm, hle⟩ := hp
        rcases List.mem_append.mp hm with hm | hm
        · exact ⟨e', hm, hle⟩
        · obtain ⟨q, -, hq⟩ := List.mem_map.mp hm
          have := ownAt_lt la _ i e₁ ha
          simp only [Prod.mk.injEq] at hq
          omega
      · simp at h1
    · simpa using h
  | break_ α β e' =>
    simp only [cfInactive]
    split
    · rename_i la hpl hla
      have hpcf : (Ty.controlFlow α β).plain := by simpa using hpl
      have hpβ := (plain_cf α β hpcf).2
      obtain ⟨lb, hlb⟩ : ∃ lb, layout st.resolve β = .ok lb := by
        rw [layout_eq R C st hres] at hl ⊢
        simp only [subst, layoutAt, Bind.bind, Except.bind] at hl
        split at hl
        · cases hl
        split at hl
        · cases hl
        rename_i lb' hlb'
        exact ⟨lb', hlb'⟩
      rw [layout_cf R C hres hla hlb] at hl
      obtain rfl : Layout.cf la lb = l := by simpa using hl
      simp only [IExpr.denote] at hr
      rw [Rep_done] at hr
      obtain ⟨wb, hwb, rfl⟩ := hr
      have hlwb := rep_len W₀ R C hres hpβ hlb hwb
      refine OutW.sub_at h (by simp [Layout.size, zeros]; omega) fun j e₁ ha hp => ?_
      rw [ownAt_cf] at ha
      rcases ha with ⟨h0, -⟩ | ⟨-, i, rfl, ha⟩
      · simp at h0
      · obtain ⟨e', hm, hle⟩ := hp
        rcases List.mem_append.mp hm with hm | hm
        · exact ⟨e', hm, hle⟩
        · obtain ⟨q, hq', hq⟩ := List.mem_map.mp hm
          have := ownAt_lt la [] q.1 q.2 (staticBlocks_ownAt la q.1 q.2 hq' [])
          simp only [Prod.mk.injEq] at hq
          omega
    · simpa using h
  | _ => simpa [cfInactive] using h

set_option maxHeartbeats 8000000 in
include hplat hW hal in
/-- `loop` (phase L.5d G5): the initial state into the loop locals, owning the positions of the
blocks moved out of variables which the body does not read; the loop, the state owning
those of them which the body gives back owned when it continues; its value owning what the
body's `break` owns -/
theorem loop_caseO {n : Nat} (ihsO : StmtPO (F := F) (G := G) W₀ R C prog summ n) {st : St N}
    (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next)
    {own : Own} {d : Dest} {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)} {α β : Ty N} {Δ : List (Ty N)}
    (p : Pat N α Δ) (init : IExpr N F G (W₀.instW R C).env Γ α)
    (body : Stmt N F G (W₀.instW R C).env (Δ ++ Γ) (.result (.controlFlow α β))) (hsz : sizeOf body ≤ n)
    (hdp : ∀ ls, d = .locals ls → β.plain) (hstd : (Stmt.loop p init body).std)
    (hcal : (Stmt.loop p init body).callees W₀ R C prog summ) (ss : List L.Stmt) (st' : St N) (out : Out)
    (h : stmt summ st ctx own d (.loop p init body) = .ok (ss, st', out))
    (hl : layout st.resolve (Ty.result β).value = .ok l) :
    StmtResO W₀ R C prog st ctx own (· ∈ (Stmt.loop p init body).fvs) d ss st' l out
      (Stmt.loop p init body).execU := by
  simp only [Stmt.std] at hstd
  simp only [Stmt.callees] at hcal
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
  rename_i la' hla'
  rw [hla] at hla'
  obtain rfl : la = la' := by simpa using hla'
  split at h
  · cases h
  rename_i v hv
  have hlvA : ∀ i ∈ init.fvs, i ∈ (Stmt.loop p init body).fvs := fun i hi => by simp [Stmt.fvs, hi]
  have hA := expr_correct W₀ R C prog hW hal hplat (lv := (· ∈ (Stmt.loop p init body).fvs)) st hres hresC ctx hctxb
    init hlvA hstd.1 hcal.1 v hv la hla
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
  rename_i S hS
  split at h
  · cases h
  rename_i r hb
  obtain ⟨sb, st₃, ob⟩ := r
  generalize hoi : (if init.isMove && α.plainB then moveOut (own.unread ctx (down Δ.length body.fvs)) v.vals else []) = oi at h
  split at h
  · cases h
  rename_i hcheck
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hcheck
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  -- the body, the state owning `S`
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
  have hB := ihsO st₂ (hst₂'.res hres) (hst₂'.resC hresC) (vs ++ ctx)
    (CtxBelow.append (fun ls' hls' x hx => by have := (hvs_below ls' hls' x hx).2; have := hst₂.1; omega)
      (hctxb.mono hst₂'.1))
    _ (.locals cf) (.cf la lb) hdcf body hsz (fun _ _ => hpcf) hstd.2 hcal.2 sb st₃ ob hb
    (by rw [hst₂'.2.1]; exact layout_cf R C hres hla hlb)
  refine ⟨hst₂'.trans hB.1, fun env r hr => ?_⟩
  simp only [Stmt.execU] at hr
  obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
  obtain ⟨NA, hrunA⟩ := hrunA env
  have hlive : ∀ i ∈ down Δ.length body.fvs, i ∈ (Stmt.loop p init body).fvs := fun i hi => by simp [Stmt.fvs, hi]
  obtain ⟨NL, hloop⟩ := loop_runO W₀ R C prog hW hres hctxb hd hdp p body hla hlb hpα hpcf hnd hstlr hst₁' hvs hf₂
    (own := own) (fun j e h => outP_of_covers hcheck.2 j e h) hB hlive env _ r hr
  refine ⟨NA + NL, fun fr s₀ hc hown hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc (by omega)
  -- the owned positions of the initial state: moved out of variables
  have hown₁ : OwnInv W₀ R C st.resolve ctx (own.unread ctx (down Δ.length body.fvs))
      (· ∈ (Stmt.loop p init body).fvs) env s₀ := hown.filter W₀ R C hres hc _
  have hoi' : OutOK (own.unread ctx (down Δ.length body.fvs)) s₀ s₁.mem la (v.vals.map (pval s₁.loc)) oi := by
    rw [← hoi]
    split
    · rename_i hmv
      simp only [Bool.and_eq_true] at hmv
      have hst : v.stmts = [] :=
        ((move_pure (σ := (W₀.instW R C).env) (ctx := ctx) (sizeOf init)).1 init st (Nat.le_refl _) hmv.1 v hv).1
      have hs₁ : s₁ = s₀ := (RunsTo.det (by rw [hst] at hrun₁; exact hrun₁) (RunsTo.nil prog s₀)).2
      rw [hs₁]
      exact move_ok W₀ R C hres init hmv.1 hpα hv hla hlvA hc hown₁
    · exact OutOK_nil _ _ _ _ _
  -- the initial state into the loop locals
  obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := RunsTo.sets prog stl v.vals hstll hnd hpA s₁
    (fun loc hloc e' he' => pval_frame ctx _ _ s₁.loc loc
      (fun ls' hls' x hx => hloc x (fun hxl => by
        have := hctxb ls' hls' x hx; have := (hrange x hxl).1; have := hsA.1; omega))
      (fun x _ hx2 => hloc x (fun hxl => by have := (hrange x hxl).1; omega)) e' (hrA e' he'))
  have hfr₂ : Frame st.next NA s₀ s₂ := ⟨hm₂ ▸ hfr₁.1, hm₂ ▸ hfr₁.2.1, fun x hx =>
    (hout₂ x (fun hxl => by have := (hrange x hxl).1; have := hsA.1; omega)).trans (hfr₁.2.2 x hx)⟩
  have hstl₂ : RepF (W₀.instW R C) fr s₂.mem la α (init.denote env) (stl.map s₂.loc) := by
    rw [hmap₂, hm₂]; exact hw₁
  have hoo₂ : OutOK (own.unread ctx (down Δ.length body.fvs)) s₀ s₂.mem la (stl.map s₂.loc) S := by
    rw [hmap₂, hm₂]; exact hoi'.sub fun j e h => outP_of_covers hcheck.1 j e h
  have hrunL := hloop fr s₀ s₂ hc hown (hfr₂.1.mono fun _ h => h.elim) (fun y hy => hfr₂.2.2 y hy) hstl₂ hoo₂
    (by have := hfr₂.free_le; omega)
  refine DestResW.dropAbove prog (DestResW.after prog (RunsTo.append hrun₁ hrun₂)
    (FrameW.mono_W hfr₂ fun _ h => h.elim) ?_)
  refine DestResW.weaken prog (Q := fun m ws => RepF (W₀.instW R C) fr m lb β r ws ∧
      OutW (OwnBlock (own.unread ctx (down Δ.length body.fvs)) s₀) (top s₀.mem) m lb ws (cfBreak la.size ob))
    (Nat.le_refl _) (fun m ws h => ⟨h.1, h.2.weaken
    (fun y hy => Or.inl (OwnBlock.sub (fun q hq => (mem_unread.mp hq).1) hy)) (Nat.le_refl _)⟩) ?_
  exact DestResW.mono_W prog (fun y hy => hy.imp (OwnBlock.sub fun q hq => (mem_unread.mp hq).1) id) hrunL


/-- The owned positions of a call not storing in place -/
theorem stmt_out_call {Γ : List (Ty N)} {st : St N} {ctx : Ctx} {own : Own} {d : Dest} (f : FunRef F)
    (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N)) (τ : Ty N) (h₁ : _) (h₂ : _)
    (args : IExprs N F G (W₀.instW R C).env Γ inputs) (hip : inPlaceArgs st.resolve own ctx f τ args = none)
    {ss : List L.Stmt} {st' : St N} {out : Out}
    (h : stmt summ st ctx own d (.call f targs cargs inputs τ h₁ h₂ args) = .ok (ss, st', out)) :
    callOut summ st f targs cargs τ = .ok out := by
  simp only [stmt, hip, Bind.bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i o ho
  split at h
  · cases h
  split at h
  · cases h
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [ho, h.2.2]

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- No consumed parameter, no consumed position -/
theorem consumedPos_nil (ls : List Layout) : consumedPos ls [] = [] := by
  simp [consumedPos, consumedArgs]

/-- A run to the words of the value, owning the positions `out` in fresh blocks, to the
destination (phase L.5d G4.1: a call) -/
theorem StmtResO.ofRun {Γ : List (Ty N)} {τ : Ty N} {st st' : St N} {ctx : Ctx} {own : Own} {d : Dest}
    {l : Layout} {S : Nat → Prop} (hd : DestOK ctx st l d) (ss : List L.Stmt) (vals : List L.Expr)
    (hst : StOK st st') (hp : vals.all pureE = true) (hr : ∀ e ∈ vals, readsIn ctx st.next st'.next e) (out : Out)
    {val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)}
    (hlen : ∀ ls, d = .locals ls → ∀ m x ws, Rep (W₀.instW R C) m l τ.value x ws → ws.length = l.size)
    (hrun : ∀ (env : Env N (W₀.instW R C).env Γ) v, val env = some v → ∃ Nb, ∀ (fr : Nat → Prop) (s₀ : L.St),
      CtxRel (W₀.instW R C) st.resolve ctx S fr env s₀ → Nb ≤ free s₀.mem →
      ∃ s₁, RunsTo prog ss s₀ .normal s₁ ∧ Frame st.next Nb s₀ s₁ ∧
        RepF (W₀.instW R C) fr s₁.mem l τ.value v (vals.map (pval s₁.loc)) ∧
        OutW (fun _ => False) (top s₀.mem) s₁.mem l (vals.map (pval s₁.loc)) out) :
    StmtResO W₀ R C prog st ctx own S d (ss ++ yield d vals) st' l out val := by
  refine ⟨hst, fun env v hv => ?_⟩
  obtain ⟨Nb, hrun⟩ := hrun env v hv
  refine ⟨Nb, fun fr s₀ hc _ hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr, hw, ho⟩ := hrun fr s₀ hc hfree
  have := DestResW.after prog (D := OwnBlock own s₀) hrun₁ (FrameW.mono_W hfr fun _ h => h.elim) (yield_ok prog hd vals _ hp hr
    (fun ls hls => by rw [← List.length_map (f := pval s₁.loc)]; exact hlen ls hls _ _ _ hw.1) s₁ hfr.1.ok
    (fun m ws => RepF (W₀.instW R C) fr m l τ.value v ws ∧ OutOK own s₀ m l ws out)
    ⟨hw, ho.weaken (fun _ h => h.elim) (Nat.le_refl _)⟩)
  rw [Nat.add_zero] at this
  exact this

theorem copyOut_ne {resolve : Ty N → Ty N} {f : FunRef F} (hf : f ≠ .prim .arrayUpdate) (τ : Ty N) :
    copyOut resolve f τ = [] := by
  unfold copyOut; split
  · exact absurd rfl hf
  · rfl

/-- Without a store in place nor an owned position, with any owned locals -/
theorem StmtRes.toO' {Γ : List (Ty N)} {τ : Ty N} {st st' : St N} {ctx : Ctx} {d : Dest} {ss : List L.Stmt}
    {l : Layout} {val : Env N (W₀.instW R C).env Γ → Option (τ.value.denote (W₀.instW R C).env)} {S : Nat → Prop}
    {out : Out} (hout : out = []) (h : StmtRes W₀ R C prog st ctx S d ss st' l val) (own : Own) :
    StmtResO W₀ R C prog st ctx own S d ss st' l out val := by
  subst hout; exact StmtRes.toO W₀ R C prog h own

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem outP_mergeO {ob : Out} {orest : Option Out} {j e : Nat}
    (h : outP ((orest.map (outMerge ob)).getD ob) j e) : outP ob j e ∧ ∀ o, orest = some o → outP o j e := by
  cases orest with
  | none => exact ⟨h, fun o h' => by cases h'⟩
  | some o =>
    obtain ⟨h1, h2⟩ := outP_merge h
    exact ⟨h1, fun o' h' => by cases h'; exact h2⟩

/-- Branches compile to owned positions -/
theorem branches_some {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N} {st : St N} {ctx : Ctx}
    {own : Own} {d : Dest} {tagged : Bool} {vs : List (List Layout)} {ls : List Nat} {i : Nat}
    (brs : SBranches N F G (W₀.instW R C).env Γ shape τ) (hne : shape ≠ []) {ss : List L.Stmt} {st' : St N}
    {out : Option Out} (h : branches summ st ctx own d tagged vs ls i brs = .ok (ss, st', out)) : ∃ o, out = some o := by
  cases brs with
  | nil => exact absurd rfl hne
  | cons b bs =>
    simp only [branches, Bind.bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · split at h
      · cases h
      simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨_, h.2.2.symm⟩
    · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨_, h.2.2.symm⟩

/-! ### The cases -/

set_option maxHeartbeats 4000000 in
include hplat hW hal in
theorem stmt_correct_aux (hdiv : DivOK prog) : ∀ (n : Nat),
    StmtPO (F := F) (G := G) W₀ R C prog summ n ∧ BranchesPO (F := F) (G := G) W₀ R C prog summ n
  | 0 => by
    refine ⟨?_, ?_⟩
    · intro st _ _ ctx _ _ d l _ Γ τ s hn; cases s <;> simp at hn
    · intro st _ _ ctx _ _ d l ls _ _ Γ shape τ brs hn; cases brs <;> simp at hn
  | n + 1 => by
    obtain ⟨ihsO, ihbO⟩ := stmt_correct_aux hdiv n
    have ihs := StmtPO.toP W₀ R C prog hW ihsO
    refine ⟨?_, ?_⟩
    · intro st hres hresC ctx hctxb own d l hd Γ τ s hsz hdp hstd hcal ss st' out h hl
      have hlen : ∀ ls, d = .locals ls → ∀ m x ws, Rep (W₀.instW R C) m l τ.value x ws → ws.length = l.size :=
        fun ls hls m x ws hr => rep_len W₀ R C hres (hdp ls hls) hl hr
      -- the statements using the owned locals
      cases s with
      | letVal e p k =>
        exact letVal_case W₀ R C prog hW hal hplat ihsO hres hresC hctxb hd e p k hsz hdp hstd hcal ss st' out h hl
      | letStmt s p k =>
        exact letStmt_case W₀ R C prog hW hal hplat ihsO hres hresC hctxb hd s p k hsz hdp hstd hcal ss st' out h hl
      | bindStmt s p k =>
        exact bindStmt_case W₀ R C prog hW hal hplat ihsO hres hresC hctxb hd s p k hsz hdp hstd hcal ss st' out h hl
      | ite c t e =>
        exact ite_case W₀ R C prog hW hal hplat ihsO hres hresC hctxb hd c t e hsz hdp hstd hcal ss st' out h hl
      | switch T targs cargs shape hs scrut brs =>
        rename_i inst
        exact switch_caseO W₀ R C prog hW hal hplat ihbO hres hresC hctxb hd hdp T targs cargs shape hs scrut brs
          (by simp at hsz; omega) (lv := (· ∈ (Stmt.switch T targs cargs shape hs scrut brs).fvs))
          (fun i hi => by simpa [Stmt.fvs] using hi) hstd hcal ss st' out h hl
      | pure e =>
        simp only [Stmt.std] at hstd
        simp only [Stmt.callees] at hcal
        simp only [stmt, Bind.bind, Except.bind] at h
        split at h
        · cases h
        rename_i hτ
        split at h
        · cases h
        rename_i v hv
        simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hl' : layout st.resolve τ = .ok l := by cases τ <;> first | exact hl | simp [Ty.isResult] at hτ
        have hA := expr_correct W₀ R C prog hW hal hplat (lv := (· ∈ e.fvs)) st hres hresC ctx hctxb e
          (fun i hi => hi) hstd hcal v hv l hl'
        rw [valOut_eq W₀ R C, freshOutT, hl']
        simp only
        refine val_case W₀ R C prog hW hd (S := (· ∈ (Stmt.pure e).fvs)) (fun i hi => by simpa [Stmt.fvs] using hi) hA
          ?_ hlen _ _ (fun hm => ?_) _ fun hf => ?_
        · intro fr env x m ws hx hw
          simp only [Stmt.execU] at hx
          cases τ <;> simp only [Ty.toValue, Option.some.injEq] at hx <;> (try simp [Ty.isResult] at hτ) <;>
            first | (subst hx; exact hw) | (rw [Subsingleton.elim x (e.denote env)]; exact hw)
        · simp only [Bool.and_eq_true] at hm
          have hpτ : τ.plain := hm.1.2
          refine ⟨((move_pure (σ := (W₀.instW R C).env) (ctx := ctx) (sizeOf e)).1 e st (Nat.le_refl _) hm.1.1 v hv).1,
            fun fr env s₀ hc hown => move_ok W₀ R C hres e hm.1.1 hpτ hv hl' (fun i hi => by simp [Stmt.fvs, hi]) hc hown⟩
        · simp only [Bool.and_eq_true] at hf
          have hpv : τ.value.plain := by rw [Ty.value_of_not_result (by simpa using hτ)]; exact hf.2
          exact ⟨hpv, fun m x ws hr => rep_len W₀ R C hres hpv hl hr,
            fun σ y hy => flatVars_mem hf.1 y hy⟩
      | @ret _ τ' e =>
        simp only [Stmt.std] at hstd
        simp only [Stmt.callees] at hcal
        simp only [stmt, Bind.bind, Except.bind] at h
        split at h
        · cases h
        rename_i v hv
        simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        -- the payload of the other variant of a `ControlFlow`, owned vacuously (phase L.5d G5)
        refine StmtResO.out_of W₀ R C prog (out := valOut st.resolve own e v.vals) ?_
          (fun env x hx fr m ws D t₀ hr ho => by
            simp only [Stmt.execU, Option.some.injEq] at hx
            subst hx
            exact OutW_cfInactive W₀ R C hres e hl hr.1 ho)
        have hA := expr_correct W₀ R C prog hW hal hplat (lv := (· ∈ e.fvs)) st hres hresC ctx hctxb e
          (fun i hi => hi) hstd hcal v hv l hl
        rw [valOut_eq W₀ R C, freshOutT, hl]
        simp only
        refine val_case W₀ R C prog hW hd (S := (· ∈ (Stmt.ret e).fvs)) (fun i hi => by simpa [Stmt.fvs] using hi) hA
          ?_ hlen _ _ (fun hm => ?_) _ fun hf => ?_
        · intro fr env x m ws hx hw
          simp only [Stmt.execU, Option.some.injEq] at hx
          subst hx; exact hw
        · simp only [Bool.and_eq_true] at hm
          have hpτ : τ'.plain := hm.1.2
          refine ⟨((move_pure (σ := (W₀.instW R C).env) (ctx := ctx) (sizeOf e)).1 e st (Nat.le_refl _) hm.1.1 v hv).1,
            fun fr env s₀ hc hown => move_ok W₀ R C hres e hm.1.1 hpτ hv hl (fun i hi => by simp [Stmt.fvs, hi]) hc hown⟩
        · simp only [Bool.and_eq_true] at hf
          exact ⟨hf.2, fun m x ws hr => rep_len W₀ R C hres hf.2 hl hr, fun σ y hy => flatVars_mem hf.1 y hy⟩
      | call f targs cargs inputs τ' h₁ h₂ args =>
        cases hip : inPlaceArgs st.resolve own ctx f τ' args with
        | some ext =>
          exact inplace_case W₀ R C prog hW hal hplat hres hresC hctxb hd f targs cargs inputs h₁ h₂ args hip hstd hcal
            ss st' out h hl
        | none =>
        by_cases hau : f = .prim .arrayUpdate
        · subst hau
          exact copy_case W₀ R C prog hW hal hplat hres hresC hctxb hd targs cargs inputs h₁ h₂ args hip hstd hcal
            ss st' out h hl
        have hout₀ := stmt_out_call W₀ R C f targs cargs inputs τ' h₁ h₂ args hip h
        cases f with
          | crate fn =>
            exact crate_call_caseO W₀ R C prog hW hal hplat hres hresC hctxb hd fn targs cargs inputs h₁ h₂ args hip
              hstd hcal ss st' out h hl
          | prim p =>
            rw [stmt_call_none W₀ R C p targs cargs inputs τ' h₁ h₂ args hip] at h
            generalize hS : (· ∈ (Stmt.call (.prim p) targs cargs inputs τ' h₁ h₂ args).fvs) = S
            have hlv : ∀ i ∈ (Stmt.call (.prim p) targs cargs inputs τ' h₁ h₂ args).fvs, S i := fun i hi => hS ▸ hi
            have hout : out = [] := by
              rw [callOut_prim] at hout₀
              cases hout₀
              exact copyOut_ne hau τ'
            refine StmtRes.toO' W₀ R C prog hout ?_ own
            cases p
            case lift =>
              simp only [Stmt.std] at hstd
              simp only [Stmt.callees] at hcal
              exact lift_case W₀ R C prog hW hal hplat hres hresC hctxb hd targs cargs inputs τ' h₁ h₂ args hlv hstd
                hcal hdp ss st' h hl
            case arrayUpdate => exact absurd rfl hau
            all_goals
              simp only [Stmt.std] at hstd
              simp only [Stmt.callees] at hcal
              exact prim_case W₀ R C prog hW hal hplat hdiv hres hresC hctxb hd _ (by simp) targs cargs inputs τ' h₁ h₂
                args hlv hstd hcal hdp ss st' h hl
      | fail τ' err =>
        simp only [stmt, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨StOK.refl _, fun env v hv => by simp [Stmt.execU] at hv⟩
      | loop p init body =>
        exact loop_caseO W₀ R C prog hW hal hplat ihsO hres hresC hctxb hd p init body (by simp at hsz; omega) hdp
          hstd hcal ss st' out h hl
      | borrow m targs cargs inputs h₁ h₂ args p k =>
        simp only [Stmt.std] at hstd
        simp only [Stmt.callees] at hcal
        exact borrow_caseO W₀ R C prog hW hal hplat ihsO hres hresC hctxb hd hdp m targs cargs inputs h₁ h₂ args p k
          (by simp at hsz; omega) hstd hcal ss st' h hl
      | scalarBinop op ty a b =>
        have hout : out = [] := by
          have h' := h
          simp only [stmt, Bind.bind, Except.bind] at h'
          repeat' split at h'
          all_goals first
            | (cases h'; done)
            | (simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h'; exact h'.2.2.symm)
        refine StmtRes.toO' W₀ R C prog hout ?_ own
        exact scalarBinop_case W₀ R C prog hW hal hplat (summ := summ) hdiv hres hresC hctxb hd op ty a b (fun i hi => hi) hstd hcal
          ss st' h hl
      | neg ty a =>
        have hout : out = [] := by
          have h' := h
          simp only [stmt, Bind.bind, Except.bind] at h'
          repeat' split at h'
          all_goals first
            | (cases h'; done)
            | (simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h'; exact h'.2.2.symm)
        refine StmtRes.toO' W₀ R C prog hout ?_ own
        exact neg_case W₀ R C prog hW hal hplat (summ := summ) hres hresC hctxb hd ty a (fun i hi => hi) hstd hcal ss st' h hl
      | assert c =>
        simp only [stmt, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine StmtRes.toO W₀ R C prog ?_ own
        rw [layout_eq R C st hres] at hl
        obtain rfl := layoutAt_unit _ _ hl
        refine StmtRes.ofRun W₀ R C prog hd [] [word 0] (StOK.refl _) rfl (readsIn_word_mem _ _ _ _)
          hlen (fun env v hv => ⟨0, fun fr s₀ hc _ => ⟨s₀, RunsTo.nil _ _, Frame.refl _ _ hc.1, ?_⟩⟩)
        show RepF _ _ _ .word .unit v _
        rw [RepF_unit, Rep_unit]; rfl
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
            (instName R C (ctorName g) targs cargs) _ (by simp [consumedPos, consumedArgs])
            (fun _ => globalImplR g targs cargs τ' hg) l
            (fun m x ws hx => rep_len W₀ R C hres hpτ hl hx) hrun hst₁ hn₁ hf
          refine StmtResO.ofRun W₀ R C prog hd _ (vars ls) hst (by simp [vars, List.all_map, pureE]) hr _
            hlen (fun env v hv => ?_)
          rw [Stmt.execU_global] at hv
          exact hrun' env v hv
    · intro st hres hresC ctx hctxb own d l ls hd hls Γ shape τ brs hsz hdp hstd hcal tagged vs i hi htg ss st' out h hl
      cases brs with
      | nil =>
        simp only [branches, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨StOK.refl _, fun k hk => by simp at hk⟩
      | cons b bs =>
        rename_i Δ shape'
        simp only [SBranches.std] at hstd
        simp only [SBranches.callees] at hcal
        simp only [branches, Bind.bind, Except.bind] at h
        split at h
        · cases h
        rename_i r hb
        obtain ⟨sb, st₁, ob⟩ := r
        have hfl := fieldLocals_mem ls (variantOffset tagged vs i).1 (variantOffset tagged vs i).2
        have hB := ihsO st hres hresC _ (CtxBelow.append (fun ls' hls' x hx => hls x (hfl ls' hls' x hx)) hctxb) own d l
          (hd.fields hfl) b (by simp at hsz; omega) hdp hstd.1 hcal.1 sb st₁ ob hb hl
        have hlvb : ∀ i ∈ b.fvs, liveExt Δ.length (· ∈ (SBranches.cons b bs).fvs) i :=
          liveExt_of_down fun i hi => by simp [SBranches.fvs, hi]
        -- the branch, when its tag is selected
        have hbranch : ∀ (xs₀ : HList (Tys.denote (W₀.instW R C).env Δ)) (env : Env N (W₀.instW R C).env Γ)
            (v : τ.value.denote (W₀.instW R C).env),
            b.execU ((Env.ofHList Δ xs₀).append env) = some v → ∃ Nb, ∀ (fr : Nat → Prop) (s₀ : L.St),
            CtxRel (W₀.instW R C) st.resolve ctx (· ∈ (SBranches.cons b bs).fvs) fr env s₀ →
            OwnInv W₀ R C st.resolve ctx own (· ∈ (SBranches.cons b bs).fvs) env s₀ → Nb ≤ free s₀.mem →
            (variantOffset tagged vs i).2.length = Δ.length → Tys.plainB Δ = true →
            CtxRel (W₀.instW R C) st.resolve (fieldLocals ls (variantOffset tagged vs i).1 (variantOffset tagged vs i).2)
              (fun _ => True) (fun a => fr a ∨ OwnBlock own s₀ a) (Env.ofHList Δ xs₀) s₀ →
            DestResW prog (OwnBlock own s₀) st d sb s₀ Nb
              (fun m ws => RepF (W₀.instW R C) fr m l τ.value v ws ∧ OutOK own s₀ m l ws ob) := by
          intro xs₀ env v hv
          obtain ⟨Nb, hB'⟩ := hB.2 _ v hv
          refine ⟨Nb, fun fr s₀ hc hown hfree hlen hpl hcf => ?_⟩
          have hlenf : (fieldLocals ls (variantOffset tagged vs i).1 (variantOffset tagged vs i).2).length =
              Δ.length := by rw [fieldLocals_length, hlen]
          refine hB' fr s₀ ((CtxRel_append _ _ _ _ hlenf (hcf.frame fun a h => Or.inl h) hc).mono hlvb)
            ((OwnInv_append_vars W₀ R C hown _ _ hlenf (OwnVars_of_frame W₀ R C (hcf.frame fun a h => Or.inr h)
              fun σ y _ => Var.plainB hpl y)).mono W₀ R C hlvb) hfree
        split at h
        · rename_i htag
          split at h
          · cases h
          rename_i r hrest
          obtain ⟨rest, st₂, orest⟩ := r
          simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hREST := ihbO st₁ (hB.1.res hres) (hB.1.resC hresC) ctx (hctxb.mono hB.1.1) own d l ls (hd.mono hB.1.1)
            (fun x hx => by have := hls x hx; have := hB.1.1; omega) bs (by simp at hsz; omega) hdp hstd.2 hcal.2
            tagged vs (i + 1) (by simp at hi; omega) (by intro h; rw [htag] at h; cases h) rest st₂ orest hrest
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
            refine ⟨Nb, fun fr s₀ hc hown hfree htagv hlen hpl hcf => ?_⟩
            refine DestResW.ite_true prog rfl ?_ (DestResW.weaken prog (Nat.le_refl _)
              (fun m ws hq => ⟨hq.1, hq.2.sub fun j e h' => (outP_mergeO h').1⟩)
              (hbr fr s₀ hc hown hfree hlen hpl hcf))
            simp only [cval, pval, L.Cmp.eval, htagv htag, word, Nat.add_zero, beq_self_eq_true]
          | succ k =>
            simp only [SBranches.execU, Alts.getV] at hv
            have hk' : k < shape'.length := by simpa using hk
            obtain ⟨o, ho⟩ := branches_some W₀ R C bs (fun he => by rw [he] at hk'; simp at hk') hrest
            obtain ⟨Nb, hrest'⟩ := hREST.2 k hk' xs₀ env v hv
            refine ⟨Nb, fun fr s₀ hc hown hfree htagv hlen hpl hcf => ?_⟩
            have hlvr : ∀ i, i ∈ bs.fvs → i ∈ (SBranches.cons b bs).fvs := fun i hi => by simp [SBranches.fvs, hi]
            have := hrest' fr s₀ (by rw [hB.1.2.1]; exact hc.mono hlvr) (by rw [hB.1.2.1]; exact hown.mono W₀ R C hlvr)
              hfree (fun ht => by rw [htagv ht]; congr 1; omega)
              (by rw [show i + 1 + k = i + (k + 1) by omega]; exact hlen) (by simpa using hpl)
              (by rw [hB.1.2.1, show i + 1 + k = i + (k + 1) by omega]; exact hcf)
            refine DestResW.ite_false prog rfl ?_ (DestResW.mono prog hB.1.1 (DestResW.weaken prog (Nat.le_refl _)
              (fun m ws hq => ⟨hq.1, hq.2.sub fun j e h' => by rw [ho]; exact (outP_mergeO h').2 o ho⟩) this))
            simp only [cval, pval, L.Cmp.eval, htagv htag, word, beq_eq_false_iff_ne, ne_eq]
            intro heq
            have h1 := congrArg UInt64.toNat heq
            simp only [UInt64.toNat_ofNat'] at h1
            rw [Nat.mod_eq_of_lt (by simp at hi; omega), Nat.mod_eq_of_lt (by simp at hi; omega)] at h1
            omega
        · rename_i htag
          simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨hB.1, fun k hk xs₀ env v hv => ?_⟩
          cases k with
          | zero =>
            simp only [SBranches.execU, Alts.getV] at hv
            have hv' : b.execU ((Env.ofHList Δ xs₀).append env) = some v := by
              rw [← Fn.apply_curry (Tys.denote (W₀.instW R C).env Δ)
                (fun fields => b.execU ((Env.ofHList Δ fields).append env)) xs₀]
              exact hv
            obtain ⟨Nb, hbr⟩ := hbranch xs₀ env v hv'
            exact ⟨Nb, fun fr s₀ hc hown hfree _ hlen hpl hcf => hbr fr s₀ hc hown hfree hlen hpl hcf⟩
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
    (hcal : s.callees W₀ R C prog summ) (ss : List L.Stmt) (st' : St N) (out : Out)
    (h : stmt summ st ctx [] d s = .ok (ss, st', out))
    (hl : layout st.resolve τ.value = .ok l) : StmtRes W₀ R C prog st ctx lv d ss st' l s.execU :=
  StmtRes.mono_lv W₀ R C prog (((stmt_correct_aux W₀ R C prog hW hal hplat hdiv (sizeOf s)).1 st hres hresC ctx hctxb
    [] d l hd s (Nat.le_refl _) hdp hstd hcal ss st' out h hl).toRes W₀ R C prog hW) hlv

include hplat hW hal in
/-- The statement theorem of a body, with owned locals -/
theorem stmt_correctO (hdiv : DivOK prog) {st : St N} (hres : st.resolve = subst R C)
    (hresC : st.resolveC = substCArg C) {ctx : Ctx} (hctxb : CtxBelow ctx st.next) (own : Own) {d : Dest}
    {l : Layout} (hd : DestOK ctx st l d) {Γ : List (Ty N)} {τ : Ty N} (hdp : ∀ ls, d = .locals ls → τ.value.plain)
    (s : Stmt N F G (W₀.instW R C).env Γ τ) (hstd : s.std)
    (hcal : s.callees W₀ R C prog summ) (ss : List L.Stmt) (st' : St N) (out : Out)
    (h : stmt summ st ctx own d s = .ok (ss, st', out))
    (hl : layout st.resolve τ.value = .ok l) :
    StmtResO W₀ R C prog st ctx own (· ∈ s.fvs) d ss st' l out s.execU :=
  (stmt_correct_aux W₀ R C prog hW hal hplat hdiv (sizeOf s)).1 st hres hresC ctx hctxb
    own d l hd s (Nat.le_refl _) hdp hstd hcal ss st' out h hl


end

end Aeneas.Deep.CompileLCorrect

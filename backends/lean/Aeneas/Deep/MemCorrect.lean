module
public import Aeneas.Deep.Mem
public import Aeneas.Deep.MemExec
public import Aeneas.Deep.MemOwn
@[expose] public section

/-! # The memory semantics simulates the functional one (phases M.3, M.5, M.5b and M.5c)

On a body which passes the ownership discipline (`ownStmt`, `Aeneas/Deep/MemOwn.lean`), a run
of the unchecked semantics which returns a value is a run of the memory semantics
(`Stmt.execM`, `Aeneas/Deep/MemExec.lean`) which returns a memory value reading back to it
(`execM_of_execU`).

**The ownership map.** The roots of the discipline are names; the proof gives them a meaning
with a map `ρ` from the cells to the roots: a memory value is *rooted* at some roots when the
cells it refers to belong to them. A cell belongs to one root at most, so two values rooted at
disjoint roots refer to disjoint cells: this is all the discipline is used for. A fresh root
of the check need not be new (in a loop, the roots of the body are those of the previous
iteration): only the cells are.

**A step** of the memory semantics, from a heap and its map to others: the heap grows, the
cells keep their roots, and the cells whose root is not stored into are unchanged. A memory
value valid before the step, rooted away from the stores, is valid after it (`Valid.step`).

**The invariant** relates the environments on the live variables: the entry of a variable the
check has not killed reads back to its value, and is rooted at the roots the check gives it.

**The calls** to the crate are assumed to meet a contract (`CallOK`), which `fnM_ok` proves of
the memory implementation of a function from the check of its body.

**The structures held with their fields** (phase M.5) read back to a value in canonical form
(`Canon`): the eliminator of the type on it is the alternative of its variant on the values of
its fields, which is what a projection and a `switch` of the memory semantics compute from the
memory values of the fields (`ofM_struct_ctor`, `ofM_struct_proj`, and the third part of
`execM_ok_aux` for the branches).

**The cells of memory values** (phase M.5b). The steps and the frames are stated on what a
location holds (`Heap.slot`): a cell of values or a cell of memory values. A view of a cell of
memory values which reads back refers to the cells of its elements (`Heap.segN_locs`), so the
invariants on the cells a memory value refers to need no reachability; the stores of an
element are `Heap.storeN_ok` and `ofML_store`, and the element stored shares no cell with the
container because their roots are disjoint.

**The instances** (phase M.5c). Everything here is about the body of a function at an
instance of its type parameters (`TVars`, any): a value at the type of a parameter which
holds views is a memory value like another, which the body only moves. The contract of a
call is for the summary of the callee at its instance. -/

namespace Aeneas.Deep.Mem

open Aeneas.Std Aeneas.Deep.IR

/-! ## Lists of roots -/

theorem inter_false {a b : List Nat} (h : inter a b = false) : ∀ r ∈ a, r ∉ b := by
  intro r hr hb
  simp only [inter, List.any_eq_false, List.contains_iff_mem] at h
  exact h r hr (by simpa using hb)

theorem inter_true {a b : List Nat} (h : inter a b = true) : ∃ r ∈ a, r ∈ b := by
  simp only [inter, List.any_eq_true, List.contains_iff_mem] at h
  obtain ⟨r, hr, hb⟩ := h
  exact ⟨r, hr, by simpa using hb⟩

/-! ## Stores in the cells -/

/-- The store of an element of a segment: the segment is updated, the other cells are not -/
theorem Heap.store_ok {h : Heap} {α : Type} {ℓ off len i : Nat} {xs : List α} (x : α)
    (hs : h.seg α ℓ off len = some xs) (hi : i < len) :
    ∃ h', h.store α ℓ (off + i) x = some h' ∧ h'.seg α ℓ off len = some (xs.set i x) ∧
      h'.length = h.length ∧ ℓ < h.length ∧ ∀ ℓ', ℓ' ≠ ℓ → h'.slot ℓ' = h.slot ℓ' := by
  unfold Heap.seg at hs
  cases hc : h.cell ℓ with
  | none => simp [hc] at hs
  | some c =>
    have hℓ := Heap.lt_of_cell hc
    simp only [hc, Option.bind_some] at hs
    cases hx : castTo (List α) c.elems with
    | none => simp [hx] at hs
    | some ys =>
      simp only [hx, Option.bind_some] at hs
      split at hs
      · rename_i hle
        simp only [Option.some.injEq] at hs
        subst hs
        have hlt : off + i < ys.length := by omega
        refine ⟨h.put ℓ (some ⟨α, ys.set (off + i) x⟩), ?_, ?_, by simp, hℓ, ?_⟩
        · simp [Heap.store, hc, hx, hlt]
        · rw [Heap.seg_of_cell (Heap.cell_put_self h _ hℓ)]
          simp only [List.length_set, hle, ite_true, Option.some.injEq]
          apply List.ext_getElem?
          intro j
          simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_set]
          by_cases hj : j < len
          · simp only [hj, ite_true]
            by_cases hij : i = j
            · subst hij
              have : i + off < ys.length := by omega
              simp [hlt, hi, this]
            · simp only [hij, ite_false]
              rw [ite_eq_right (by omega)]
          · have : ¬ (i = j ∧ i < len) := fun hh => hj (hh.1 ▸ hi)
            simp [hj]
            intro hij
            exact absurd (hij ▸ hi) hj
        · intro ℓ' hne
          exact Heap.slot_put_ne h _ (Ne.symm hne)
      · contradiction

/-! ## The ownership map -/

/-- The cells a memory value refers to belong to the roots `rs` -/
def Rooted (ρ : Nat → Option Nat) (rs : List Nat) (m : MVal) : Prop :=
  ∀ ℓ ∈ m.locs, ∃ r ∈ rs, ρ ℓ = some r

/-- The cells which belong to a root are allocated -/
def Dom (ρ : Nat → Option Nat) (h : Heap) : Prop := ∀ ℓ r, ρ ℓ = some r → ℓ < h.length

theorem Rooted.mono {ρ : Nat → Option Nat} {rs rs' : List Nat} {m : MVal} (h : Rooted ρ rs m)
    (hs : ∀ r ∈ rs, r ∈ rs') : Rooted ρ rs' m := by
  intro ℓ hℓ
  obtain ⟨r, hr, hρ⟩ := h ℓ hℓ
  exact ⟨r, hs r hr, hρ⟩

theorem Rooted.of_locs_nil {ρ : Nat → Option Nat} {rs : List Nat} {m : MVal} (h : m.locs = []) :
    Rooted ρ rs m := by
  intro ℓ hℓ
  simp [h] at hℓ

theorem Rooted.locs_nil {ρ : Nat → Option Nat} {m : MVal} (h : Rooted ρ [] m) : m.locs = [] := by
  cases hl : m.locs with
  | nil => rfl
  | cons ℓ _ =>
    obtain ⟨r, hr, _⟩ := h ℓ (by simp [hl])
    simp at hr

/-- A step of the memory semantics which stores into the roots `S`: the heap grows, the cells
keep their roots, and the cells whose root is not in `S` are unchanged -/
structure Step (ρ : Nat → Option Nat) (h : Heap) (ρ' : Nat → Option Nat) (h' : Heap) (S : List Nat) :
    Prop where
  len : h.length ≤ h'.length
  own : ∀ ℓ, ℓ < h.length → ρ' ℓ = ρ ℓ
  dom : Dom ρ' h'
  frame : ∀ ℓ, ℓ < h.length → (∀ r ∈ S, ρ ℓ ≠ some r) → h'.slot ℓ = h.slot ℓ

theorem Step.refl {ρ : Nat → Option Nat} {h : Heap} (hd : Dom ρ h) (S : List Nat) : Step ρ h ρ h S :=
  ⟨Nat.le_refl _, fun _ _ => rfl, hd, fun _ _ _ => rfl⟩

theorem Step.mono {ρ ρ' : Nat → Option Nat} {h h' : Heap} {S S' : List Nat} (hs : Step ρ h ρ' h' S)
    (hS : ∀ r ∈ S, r ∈ S') : Step ρ h ρ' h' S' :=
  ⟨hs.len, hs.own, hs.dom, fun ℓ hℓ hr => hs.frame ℓ hℓ fun r hrS => hr r (hS r hrS)⟩

theorem Step.trans {ρ ρ₁ ρ₂ : Nat → Option Nat} {h h₁ h₂ : Heap} {S₁ S₂ : List Nat}
    (h₁₂ : Step ρ h ρ₁ h₁ S₁) (h₂₃ : Step ρ₁ h₁ ρ₂ h₂ S₂) : Step ρ h ρ₂ h₂ (S₁ ++ S₂) := by
  refine ⟨Nat.le_trans h₁₂.len h₂₃.len, fun ℓ hℓ => ?_, h₂₃.dom, fun ℓ hℓ hr => ?_⟩
  · rw [h₂₃.own ℓ (Nat.lt_of_lt_of_le hℓ h₁₂.len), h₁₂.own ℓ hℓ]
  · rw [h₂₃.frame ℓ (Nat.lt_of_lt_of_le hℓ h₁₂.len) (fun r hrS => by
      rw [h₁₂.own ℓ hℓ]; exact hr r (List.mem_append_right _ hrS)),
      h₁₂.frame ℓ hℓ (fun r hrS => hr r (List.mem_append_left _ hrS))]

/-- An allocation: the new cell belongs to the root `r` -/
theorem Step.alloc {ρ : Nat → Option Nat} {h : Heap} (hd : Dom ρ h) (c : Cell) (r : Nat) (S : List Nat) :
    Step ρ h (fun ℓ => if ℓ = h.length then some r else ρ ℓ) (h.alloc c) S := by
  refine ⟨by simp, fun ℓ hℓ => by simp [Nat.ne_of_lt hℓ], fun ℓ r' hρ => ?_, fun ℓ hℓ _ =>
    Heap.slot_alloc_lt h c hℓ⟩
  simp only [Heap.length_alloc]
  split at hρ
  · omega
  · exact Nat.lt_succ_of_lt (hd ℓ r' hρ)

/-- The allocation of a cell of memory values: it belongs to the root `r` -/
theorem Step.allocN {ρ : Nat → Option Nat} {h : Heap} (hd : Dom ρ h) (ms : List MVal) (r : Nat)
    (S : List Nat) :
    Step ρ h (fun ℓ => if ℓ = h.length then some r else ρ ℓ) (h.allocN ms) S := by
  refine ⟨by simp, fun ℓ hℓ => by simp [Nat.ne_of_lt hℓ], fun ℓ r' hρ => ?_, fun ℓ hℓ _ =>
    Heap.slot_allocN_lt h ms hℓ⟩
  simp only [Heap.length_allocN]
  split at hρ
  · omega
  · exact Nat.lt_succ_of_lt (hd ℓ r' hρ)

/-- A store into (or the release of) a cell of a root of `S` -/
theorem Step.put {ρ : Nat → Option Nat} {h : Heap} (hd : Dom ρ h) {ℓ r : Nat} (c : Option Cell)
    (hρ : ρ ℓ = some r) {S : List Nat} (hr : r ∈ S) : Step ρ h ρ (h.put ℓ c) S := by
  refine ⟨by simp, fun _ _ => rfl, fun ℓ' r' h' => by simpa using hd ℓ' r' h', fun ℓ' _ hn => ?_⟩
  by_cases hℓ : ℓ = ℓ'
  · subst hℓ
    exact absurd hρ (hn r hr)
  · exact Heap.slot_put_ne h c hℓ

/-- A store into (or the release of) a cell of memory values of a root of `S` -/
theorem Step.putN {ρ : Nat → Option Nat} {h : Heap} (hd : Dom ρ h) {ℓ r : Nat}
    (ms : Option (List MVal)) (hρ : ρ ℓ = some r) {S : List Nat} (hr : r ∈ S) :
    Step ρ h ρ (h.putN ℓ ms) S := by
  refine ⟨by simp, fun _ _ => rfl, fun ℓ' r' h' => by simpa using hd ℓ' r' h', fun ℓ' _ hn => ?_⟩
  by_cases hℓ : ℓ = ℓ'
  · subst hℓ
    exact absurd hρ (hn r hr)
  · exact Heap.slot_putN_ne h ms hℓ

section
variable {N : Type} [TypeNames N] [TVars N] {σ : TyEnv}

/-- A memory value rooted away from the stores of a step reads back to the same value after
it, and is rooted at the same roots -/
theorem Valid.step {ρ ρ' : Nat → Option Nat} {h h' : Heap} {S rs : List Nat} {τ : Ty N} {m : MVal}
    (hd : Dom ρ h) (hs : Step ρ h ρ' h' S) (hr : Rooted ρ rs m) (hrs : ∀ r ∈ rs, r ∉ S) :
    ofM σ h' τ m = ofM σ h τ m ∧ Rooted ρ' rs m := by
  refine ⟨ofM_congr σ τ m fun ℓ hℓ => ?_, fun ℓ hℓ => ?_⟩
  · obtain ⟨r, hrr, hρ⟩ := hr ℓ hℓ
    exact hs.frame ℓ (hd ℓ r hρ) fun r' hr' hρ' => by
      rw [hρ] at hρ'
      cases hρ'
      exact hrs r hrr hr'
  · obtain ⟨r, hrr, hρ⟩ := hr ℓ hℓ
    exact ⟨r, hrr, by rw [hs.own ℓ (hd ℓ r hρ), hρ]⟩

/-! ## The invariant -/

/-- The environments agree on the live variables: the entry of a variable which is not killed
reads back to its value and is rooted at its roots; it is a cell exactly for the variables of
array type -/
def Inv (ρ : Nat → Option Nat) (h : Heap) : {Γ : List (Ty N)} → Env N σ Γ → List VInfo → List MVal → Prop
  | _, .nil, ctx, me => ctx = [] ∧ me = []
  | _, .cons (τ := τ) x env, ctx, me =>
    ∃ i ctx' m me', ctx = i :: ctx' ∧ me = m :: me' ∧
      (i.killed = false → ofM σ h τ m = some x ∧ Rooted ρ i.roots m ∧ (i.isArr = true ↔ ∃ ℓ, m = .ref ℓ)) ∧
      Inv ρ h env ctx' me'

theorem Inv.lookup {ρ : Nat → Option Nat} {h : Heap} : ∀ {Γ : List (Ty N)} {τ : Ty N} (v : Var N Γ τ)
    {ctx : List VInfo} {env : Env N σ Γ} {me : List MVal} {i : VInfo},
    Inv ρ h env ctx me → ctx[v.toNat]? = some i → i.killed = false →
    ∃ m, me[v.toNat]? = some m ∧ ofM σ h τ m = some (v.get env) ∧ Rooted ρ i.roots m ∧
      (i.isArr = true ↔ ∃ ℓ, m = .ref ℓ)
  | _, _, .zero, ctx, .cons x env, me, i, hinv, hi, hk => by
    obtain ⟨i', ctx', m, me', rfl, rfl, hx, _⟩ := hinv
    simp only [Var.toNat, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact ⟨m, rfl, hx hk⟩
  | _, _, .succ v, ctx, .cons x env, me, i, hinv, hi, hk => by
    obtain ⟨i', ctx', m, me', rfl, rfl, _, hrest⟩ := hinv
    simp only [Var.toNat, List.getElem?_cons_succ] at hi ⊢
    exact Inv.lookup v hrest hi hk

/-- After a step, the variables which the stores of the step do not kill still agree -/
theorem Inv.step {ρ ρ' : Nat → Option Nat} {h h' : Heap} {S : List Nat} (hd : Dom ρ h)
    (hs : Step ρ h ρ' h' S) : ∀ {Γ : List (Ty N)} {env : Env N σ Γ} {ctx : List VInfo} {me : List MVal},
    Inv ρ h env ctx me → Inv ρ' h' env (kill S ctx) me
  | _, .nil, _, _, hinv => by
    obtain ⟨rfl, rfl⟩ := hinv
    exact ⟨rfl, rfl⟩
  | _, .cons (τ := τ) x env, _, _, hinv => by
    obtain ⟨i, ctx', m, me', rfl, rfl, hx, hrest⟩ := hinv
    refine ⟨_, _, m, me', rfl, rfl, fun hk => ?_, Inv.step hd hs hrest⟩
    by_cases hint : inter i.roots S
    · simp [hint] at hk
    · simp only [hint, Bool.false_eq_true, ite_false] at hk ⊢
      obtain ⟨hv, hr, ha⟩ := hx hk
      obtain ⟨hv', hr'⟩ := Valid.step (N := N) (σ := σ) (τ := τ) hd hs hr
        (inter_false (by simpa using hint))
      exact ⟨by rw [hv', hv], hr', ha⟩

theorem Inv.nil {ρ : Nat → Option Nat} {h : Heap} : Inv (N := N) (σ := σ) ρ h .nil [] [] := ⟨rfl, rfl⟩

theorem Inv.cons {ρ : Nat → Option Nat} {h : Heap} {Γ : List (Ty N)} {τ : Ty N} {x : τ.denote σ}
    {env : Env N σ Γ} {i : VInfo} {ctx : List VInfo} {m : MVal} {me : List MVal}
    (hx : i.killed = false →
      ofM σ h τ m = some x ∧ Rooted ρ i.roots m ∧ (i.isArr = true ↔ ∃ ℓ, m = .ref ℓ))
    (hrest : Inv ρ h env ctx me) : Inv ρ h (x ::ₑ env) (i :: ctx) (m :: me) :=
  ⟨i, ctx, m, me, rfl, rfl, hx, hrest⟩

theorem Inv.append {ρ : Nat → Option Nat} {h : Heap} : ∀ {Δ Γ : List (Ty N)} {xs : Env N σ Δ}
    {env : Env N σ Γ} {vs ctx : List VInfo} {es me : List MVal},
    Inv ρ h xs vs es → Inv ρ h env ctx me → Inv ρ h (xs.append env) (vs ++ ctx) (es ++ me)
  | _, _, .nil, _, _, _, _, _, hxs, henv => by
    obtain ⟨rfl, rfl⟩ := hxs
    exact henv
  | _, _, .cons x xs, _, _, _, _, _, hxs, henv => by
    obtain ⟨i, vs', m, es', rfl, rfl, hx, hrest⟩ := hxs
    exact Inv.cons hx (Inv.append hrest henv)

/-- The invariant on a context with more variables killed -/
theorem Inv.weaken {ρ : Nat → Option Nat} {h : Heap} : ∀ {Γ : List (Ty N)} {env : Env N σ Γ}
    {ctx ctx' : List VInfo} {me : List MVal},
    Inv ρ h env ctx me → List.Forall₂ (fun a b : VInfo => b.killed = false → a = b) ctx ctx' →
    Inv ρ h env ctx' me
  | _, .nil, _, _, _, hinv, hf => by
    obtain ⟨rfl, rfl⟩ := hinv
    cases hf
    exact Inv.nil
  | _, .cons x env, _, _, _, hinv, hf => by
    obtain ⟨i, ctx₁, m, me₁, rfl, rfl, hx, hrest⟩ := hinv
    cases hf with
    | cons hab hf =>
      refine Inv.cons (fun hk => ?_) (Inv.weaken hrest hf)
      have := hab hk
      subst this
      exact hx hk

theorem kill_weaken (S : List Nat) : ∀ (ctx : List VInfo),
    List.Forall₂ (fun a b : VInfo => b.killed = false → a = b) ctx (kill S ctx)
  | [] => .nil
  | i :: ctx => by
    refine .cons (fun hk => ?_) (kill_weaken S ctx)
    by_cases hint : inter i.roots S
    · simp [hint] at hk
    · simp [hint]

/-- Killing the variables of stores already killed changes nothing for the live variables -/
theorem kill_kill_weaken {S S' : List Nat} (hS : ∀ r ∈ S', r ∈ S) : ∀ (ctx : List VInfo),
    List.Forall₂ (fun a b : VInfo => b.killed = false → a = b) (kill S' (kill S ctx)) (kill S ctx)
  | [] => .nil
  | i :: ctx => by
    refine .cons (fun hk => ?_) (kill_kill_weaken hS ctx)
    by_cases hint : inter i.roots S
    · simp [hint] at hk
    · have hint' : inter i.roots S' = false := by
        cases hi : inter i.roots S' with
        | false => rfl
        | true =>
          obtain ⟨r, hr, hr'⟩ := inter_true hi
          exact absurd (hS r hr') (inter_false (by simpa using hint) r hr)
      simp [hint, hint']

/-- A step which stores within `S` keeps the invariant on a context where `S` is killed -/
theorem Inv.step_killed {ρ ρ' : Nat → Option Nat} {h h' : Heap} {S S' : List Nat} (hd : Dom ρ h)
    (hs : Step ρ h ρ' h' S') (hS : ∀ r ∈ S', r ∈ S) {Γ : List (Ty N)} {env : Env N σ Γ}
    {ctx : List VInfo} {me : List MVal} (hinv : Inv ρ h env (kill S ctx) me) :
    Inv ρ' h' env (kill S ctx) me :=
  (Inv.step hd hs hinv).weaken (kill_kill_weaken hS ctx)

/-! ## Memory values: tuples, values of statements, flat types -/

variable (h : Heap)

theorem ofMs_cons_inv {τ : Ty N} {tys : List (Ty N)} {m : MVal} {ms : List MVal} {x : τ.denote σ}
    {xs : Env N σ tys} (hx : ofMs σ h (τ :: tys) (m :: ms) = some (x ::ₑ xs)) :
    ofM σ h τ m = some x ∧ ofMs σ h tys ms = some xs := by
  simp only [ofMs] at hx
  cases ha : ofM σ h τ m with
  | none => simp [ha] at hx
  | some a =>
    cases hb : ofMs σ h tys ms with
    | none => simp [ha, hb] at hx
    | some b =>
      simp only [ha, hb, Option.bind_some, Option.map_some, Option.some.injEq, Env.cons.injEq] at hx
      obtain ⟨rfl, hxs⟩ := hx
      exact ⟨rfl, by rw [hxs]⟩

theorem ofMs_length : ∀ {tys : List (Ty N)} {ms : List MVal} {xs : Env N σ tys},
    ofMs σ h tys ms = some xs → ms.length = tys.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, hx => by simp [ofMs] at hx
  | _ :: _, [], _, hx => by simp [ofMs] at hx
  | τ :: tys, m :: ms, .cons x xs, hx => by
    simp [ofMs_length (ofMs_cons_inv h hx).2]

/-- The tuple of memory values reads back to the tuple of the values -/
theorem ofMT_tuple : ∀ {tys : List (Ty N)} {ms : List MVal} {xs : Env N σ tys},
    ofMs σ h tys ms = some xs → ofMT σ h tys (MVal.tuple ms) = some xs.toTuple
  | [], [], .nil, _ => by simp [MVal.tuple, ofMT, Env.toTuple]
  | [], _ :: _, _, hx => by simp [ofMs] at hx
  | _ :: _, [], _, hx => by simp [ofMs] at hx
  | [τ], [m], .cons x .nil, hx => by
    show ofMT σ h [τ] m = some x
    rw [ofMT]
    exact (ofMs_cons_inv h hx).1
  | [_], _ :: _ :: _, .cons _ .nil, hx => by
    have := ofMs_length h hx
    simp at this
  | τ :: τ' :: tys, [m], .cons x xs, hx => by
    have := ofMs_length h hx
    simp at this
  | τ :: τ' :: tys, m :: m' :: ms, .cons x xs, hx => by
    obtain ⟨hm, hrest⟩ := ofMs_cons_inv h hx
    have ih := ofMT_tuple hrest
    cases xs with
    | cons y ys =>
      simp only [MVal.tuple, ofMT, Env.toTuple, hm, Option.bind_some]
      rw [ih]
      rfl

theorem locs_tuple : ∀ (ms : List MVal) (ℓ : Nat), ℓ ∈ (MVal.tuple ms).locs → ∃ m ∈ ms, ℓ ∈ m.locs
  | [], ℓ, hℓ => by simp [MVal.tuple, MVal.locs] at hℓ
  | [m], ℓ, hℓ => ⟨m, by simp, by simpa [MVal.tuple] using hℓ⟩
  | m :: m' :: ms, ℓ, hℓ => by
    simp only [MVal.tuple, MVal.locs, List.mem_append] at hℓ
    rcases hℓ with hℓ | hℓ
    · exact ⟨m, by simp, hℓ⟩
    · obtain ⟨m₁, hm₁, hℓ₁⟩ := locs_tuple (m' :: ms) ℓ hℓ
      exact ⟨m₁, List.mem_cons_of_mem _ hm₁, hℓ₁⟩

/-- The memory values of a list are rooted at the roots of the list, one by one -/
def RootedL (ρ : Nat → Option Nat) : List (List Nat) → List MVal → Prop
  | [], [] => True
  | rs :: rss, m :: ms => Rooted ρ rs m ∧ RootedL ρ rss ms
  | _, _ => False

theorem RootedL.tuple {ρ : Nat → Option Nat} : ∀ {rss : List (List Nat)} {ms : List MVal},
    RootedL ρ rss ms → Rooted ρ rss.flatten (MVal.tuple ms)
  | [], [], _ => fun ℓ hℓ => by simp [MVal.tuple, MVal.locs] at hℓ
  | [], _ :: _, hr => by simp [RootedL] at hr
  | _ :: _, [], hr => by simp [RootedL] at hr
  | [rs], [m], hr => by
    simp only [RootedL] at hr
    exact hr.1.mono (by simp)
  | [_], _ :: _ :: _, hr => by simp [RootedL] at hr
  | _ :: _ :: _, [_], hr => by simp [RootedL] at hr
  | rs :: rs' :: rss, m :: m' :: ms, hr => by
    intro ℓ hℓ
    simp only [RootedL] at hr
    simp only [MVal.tuple, MVal.locs, List.mem_append] at hℓ
    rcases hℓ with hℓ | hℓ
    · obtain ⟨r, hr', hρ⟩ := hr.1 ℓ hℓ
      exact ⟨r, by simp [hr'], hρ⟩
    · obtain ⟨r, hr', hρ⟩ := RootedL.tuple (rss := rs' :: rss) (ms := m' :: ms) (by simpa [RootedL] using hr.2) ℓ hℓ
      exact ⟨r, by
        simp only [List.flatten_cons, List.mem_append] at hr' ⊢
        exact Or.inr hr', hρ⟩

/-- A value of a type which is not a `Result`, read back at the type of its value -/
theorem ofM_ofValue {τ : Ty N} (hτ : τ.isResult = false) {m : MVal} {y : τ.value.denote σ}
    (hy : ofM σ h τ.value m = some y) : ofM σ h τ m = some (Ty.ofValue hτ y) := by
  cases τ <;> first | exact hy | simp [Ty.isResult] at hτ

/-- The value of a statement, from the memory value of an expression of its type -/
theorem valueM_ok {τ : Ty N} {m : MVal} {x : τ.denote σ} {v : τ.value.denote σ}
    (hx : ofM σ h τ m = some x) (hv : Ty.toValue x = some v) :
    ∃ m', valueM σ h τ m = some m' ∧ ofM σ h τ.value m' = some v ∧
      (τ.isResult = true → m'.locs = []) ∧ (τ.isResult = false → m' = m) := by
  cases τ
  case result α =>
    refine ⟨toM σ α v, ?_, ofM_toM σ h α v, fun _ => locs_toM σ α v, fun hr => by simp [Ty.isResult] at hr⟩
    simp only [valueM, hx, Option.bind_some]
    simp only [Ty.toValue] at hv
    rw [hv]
    rfl
  all_goals
    simp only [Ty.toValue] at hv
    cases hv
    exact ⟨m, rfl, hx, fun hr => by simp [Ty.isResult] at hr, fun _ => rfl⟩

/-- The fields of a variant are fields of one of the variants -/
theorem mem_getD_variants {α : Type} {l : List (List α)} {v : Nat} {a : α} (h : a ∈ l.getD v []) :
    ∃ Δ ∈ l, a ∈ Δ := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hl : l[v]? with
  | none => simp [hl] at h
  | some Δ =>
    simp only [hl, Option.getD_some] at h
    exact ⟨Δ, List.mem_of_getElem? hl, h⟩

/-- A tuple of components which hold no view refers to no cell -/
theorem locs_of_flatT (P : Ty N → Prop)
    (hP : ∀ (τ : Ty N) (m : MVal) (x : τ.denote σ), P τ → ofM σ h τ m = some x → m.locs = []) :
    ∀ (tys : List (Ty N)) (m : MVal) (x : Tys.denoteTuple σ tys),
      (∀ τ ∈ tys, P τ) → ofMT σ h tys m = some x → m.locs = []
  | [], m, _, _, hx => by cases m <;> simp only [ofMT] at hx <;> first | rfl | contradiction
  | [τ], m, x, hv, hx => by
    rw [ofMT] at hx
    exact hP τ m x (hv τ (by simp)) hx
  | τ :: τ' :: tys, m, x, hv, hx => by
    cases m <;> simp only [ofMT] at hx <;> try (first | rfl | contradiction)
    case pair a b =>
      cases ha : ofM σ h τ a with
      | none => simp [ha] at hx
      | some y =>
        cases hb : ofMT σ h (τ' :: tys) b with
        | none => simp [ha, hb] at hx
        | some z =>
          simp [MVal.locs, hP τ a y (hv τ (by simp)) ha,
            locs_of_flatT P hP (τ' :: tys) b z (fun t ht => hv t (by simp [ht])) hb]

/-- A list of memory values of types which hold no view refers to no cell -/
theorem locs_of_flatL (P : Ty N → Prop)
    (hP : ∀ (τ : Ty N) (m : MVal) (x : τ.denote σ), P τ → ofM σ h τ m = some x → m.locs = []) :
    ∀ (tys : List (Ty N)) (ms : List MVal) (xs : Env N σ tys),
      (∀ τ ∈ tys, P τ) → ofMs σ h tys ms = some xs → MVal.locsL ms = []
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hx => by simp [ofMs] at hx
  | _ :: _, [], _, _, hx => by simp [ofMs] at hx
  | τ :: tys, m :: ms, .cons x xs, hv, hx => by
    obtain ⟨hx₁, hx₂⟩ := ofMs_cons_inv h hx
    simp [MVal.locsL, hP τ m x (hv τ (by simp)) hx₁,
      locs_of_flatL P hP tys ms xs (fun t ht => hv t (by simp [ht])) hx₂]

omit [TypeNames N] in
/-- A memory value held by value refers to no cell -/
theorem locs_of_isVal {m : MVal} (hr : m.isVal = true) : m.locs = [] := by
  cases m <;> first | rfl | simp [MVal.isVal] at hr

/-- The fields of a structure held with its fields refer to no cell when the types of those
which are not arrays hold no view -/
theorem locs_of_flatS (P : Ty N → Prop)
    (hP : ∀ (τ : Ty N) (m : MVal) (x : τ.denote σ), P τ → ofM σ h τ m = some x → m.locs = []) :
    ∀ (tys : List (Ty N)) (ms : List MVal) (xs : Env N σ tys),
      (∀ τ ∈ tys, isArray τ = false → P τ) → fieldsByVal tys ms = true →
      ofMs σ h tys ms = some xs → MVal.locsL ms = []
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, hx => by simp [ofMs] at hx
  | _ :: _, [], _, _, _, hx => by simp [ofMs] at hx
  | τ :: tys, m :: ms, .cons x xs, hv, hb, hx => by
    obtain ⟨hx₁, hx₂⟩ := ofMs_cons_inv h hx
    simp only [fieldsByVal, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hb
    have hm : m.locs = [] := by
      by_cases ha : isArray τ = true
      · exact locs_of_isVal (by simpa [ha] using hb.1)
      · exact hP τ m x (hv τ (by simp) (by simpa using ha)) hx₁
    simp [MVal.locsL, hm, locs_of_flatS P hP tys ms xs (fun t ht => hv t (by simp [ht])) hb.2 hx₂]

/-- A memory value of a type which holds no view refers to no cell -/
theorem locs_of_flatF : ∀ (f : Nat) (τ : Ty N) (m : MVal) (x : τ.denote σ),
    viewShapeF f τ = false → ofM σ h τ m = some x → m.locs = []
  | f, .slice _, _, _, hv, _ => by cases f <;> simp [viewShapeF] at hv
  | f, .array _ _, _, _, hv, _ => by cases f <;> simp [viewShapeF] at hv
  | f, .arrow α β, m, x, hv, hx => by
    have hv' : (β.isSlice || β.isVec) = false := by cases f <;> simpa [viewShapeF] using hv
    simp only [Bool.or_eq_false_iff] at hv'
    cases m
    case setter c i =>
      cases c <;> (try simp only [ofM, hv'.1, hv'.2, Bool.false_eq_true, ite_false] at hx) <;>
        try contradiction
      case deep c inner =>
        cases c <;> simp only [ofM, hv'.1, hv'.2, Bool.false_eq_true, ite_false] at hx <;>
          contradiction
    all_goals (simp only [ofM] at hx; first | rfl | contradiction)
  | 0, .tuple _, _, _, hv, _ => by simp [viewShapeF] at hv
  | 0, .controlFlow _ _, _, _, hv, _ => by simp [viewShapeF] at hv
  | 0, .adt _ _ _, _, _, hv, _ => by simp [viewShapeF] at hv
  | f + 1, .tuple tys, m, x, hv, hx => by
    rw [ofM] at hx
    simp only [viewShapeF, List.any_eq_false] at hv
    exact locs_of_flatT h (fun τ => viewShapeF f τ = false)
      (fun τ m x hτ hm => locs_of_flatF f τ m x hτ hm) tys m x (fun τ hτ => by simpa using hv τ hτ) hx
  | f + 1, .controlFlow α β, m, x, hv, hx => by
    simp only [viewShapeF, Bool.or_eq_false_iff] at hv
    cases m <;> simp only [ofM] at hx <;> try (first | rfl | contradiction)
    case cont a =>
      cases ha : ofM σ h α a with
      | none => simp [ha] at hx
      | some y => exact locs_of_flatF f α a y hv.1 ha
    case done b =>
      cases hb : ofM σ h β b with
      | none => simp [hb] at hx
      | some y => exact locs_of_flatF f β b y hv.2 hb
  | f + 1, .adt T targs cargs, m, x, hv, hx => by
    simp only [viewShapeF, Bool.or_eq_false_iff, List.any_eq_false] at hv
    obtain ⟨⟨hvec, hiter⟩, hfields⟩ := hv
    cases m <;> (try simp only [ofM, hvec, hiter, Bool.false_eq_true, ite_false] at hx) <;>
      try (first | rfl | contradiction)
    case deep c inner =>
      cases c <;> simp only [ofM, hvec, Bool.false_eq_true, ite_false] at hx <;> contradiction
    case struct v mk ms =>
      split at hx
      · rename_i hbv
        cases hys : ofMs σ h (((TypeRef.variants T).getD v []).map (subst targs cargs)) ms with
        | none => simp [hys] at hx
        | some ys =>
          refine locs_of_flatS h (fun τ => viewShapeF f τ = false)
            (fun τ m x hτ hm => locs_of_flatF f τ m x hτ hm) _ ms ys (fun τ hτ ha => ?_) hbv hys
          obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hτ
          obtain ⟨Δ, hΔ, hφΔ⟩ := mem_getD_variants hφ
          have hΔ' := hfields Δ hΔ
          rw [Bool.not_eq_true, List.any_eq_false] at hΔ'
          simpa [ha] using hΔ' φ hφΔ
      · cases hx
  | f, .var i, m, _, hv, hx => by
    -- a type parameter which holds no view at the instance
    have hh : TVars.holds (N := N) i = false := by cases f <;> simpa [viewShapeF] using hv
    cases m <;> simp only [ofM, hh, Bool.false_eq_true, ite_false] at hx <;>
      first | rfl | contradiction
  | f, .scalar _, m, _, _, hx => by cases m <;> simp only [ofM] at hx <;> first | rfl | contradiction
  | f, .bool, m, _, _, hx => by cases m <;> simp only [ofM] at hx <;> first | rfl | contradiction
  | f, .char, m, _, _, hx => by cases m <;> simp only [ofM] at hx <;> first | rfl | contradiction
  | f, .unit, m, _, _, hx => by cases m <;> simp only [ofM] at hx <;> first | rfl | contradiction
  | f, .str, m, _, _, hx => by cases m <;> simp only [ofM] at hx <;> first | rfl | contradiction
  | f, .result _, m, _, _, hx => by cases m <;> simp only [ofM] at hx <;> first | rfl | contradiction

/-- A memory value of a type which holds no view refers to no cell -/
theorem locs_of_flat (τ : Ty N) (m : MVal) (x : τ.denote σ)
    (hv : viewShape τ = false) (hx : ofM σ h τ m = some x) : m.locs = [] :=
  locs_of_flatF h 64 τ m x hv hx

/-! ## Bindings -/

theorem kill_nil : ∀ (ctx : List VInfo), kill [] ctx = ctx
  | [] => rfl
  | i :: ctx => by simp [kill, inter]

theorem Heap.seg_alloc (α : Type) (xs : List α) :
    (h.alloc ⟨α, xs⟩).seg α h.length 0 xs.length = some xs := by
  rw [Heap.seg_of_cell (Heap.cell_alloc_self h _)]
  simp

/-- The array held by a new cell -/
theorem readArray_alloc {α : Type} {n : Usize} (a : Array α n) :
    readArray (h.alloc ⟨α, a.val⟩) α n h.length = some a := by
  have hlen : a.val.length = n.val := Array.length_eq a
  have := Heap.seg_alloc h α a.val
  rw [hlen] at this
  simp only [readArray, this, Option.bind_some, hlen, dite_true, Option.some.injEq]
  exact Array.val_from a _

/-- The slice of the elements of a new cell -/
theorem readSlice_alloc {α : Type} (xs : List α) (hl : xs.length ≤ Usize.max) :
    readSlice (h.alloc ⟨α, xs⟩) α h.length 0 xs.length = some (Slice.from xs hl) := by
  simp [readSlice, Heap.seg_alloc, hl]

/-- A segment of a new cell -/
theorem readSlice_alloc_at {α : Type} (xs : List α) (off len : Nat) (hol : off + len ≤ xs.length)
    (hl : ((xs.drop off).take len).length ≤ Usize.max) :
    readSlice (h.alloc ⟨α, xs⟩) α h.length off len = some (Slice.from ((xs.drop off).take len) hl) := by
  rw [readSlice, Heap.seg_of_cell (Heap.cell_alloc_self h _)]
  simp only [hol, ↓reduceIte, Option.bind_some, hl, ↓reduceDIte]

theorem bindVar_nonarray {τ : Ty N} (hτ : isArray τ = false) (m : MVal) :
    bindVar σ τ m h =
      match m with
      | .ref _ => (ofM σ h τ m).map fun x => (toM σ τ x, h)
      | m => some (m, h) := by
  cases τ <;> first | rfl | simp [isArray] at hτ

/-- The binding of a variable: its entry reads back to the value, and is rooted at the roots
the check gives the variable -/
theorem bindVar_ok {ρ : Nat → Option Nat} {h : Heap} (hd : Dom ρ h) {τ : Ty N} {m : MVal}
    {x : τ.denote σ} (rs : List Nat) (n : Nat) (hx : ofM σ h τ m = some x)
    (hr : isArray τ = false → Rooted ρ rs m) :
    ∃ e h' ρ', bindVar σ τ m h = some (e, h') ∧ Step ρ h ρ' h' [] ∧ ofM σ h' τ e = some x ∧
      Rooted ρ' (bindVarO τ rs n).1.roots e ∧
      ((bindVarO τ rs n).1.isArr = true ↔ ∃ ℓ, e = .ref ℓ) ∧ (bindVarO τ rs n).1.killed = false := by
  by_cases hτ : isArray τ
  · -- an array: a new cell, of root `n`
    cases τ <;> simp [isArray] at hτ
    rename_i τ' k
    refine ⟨.ref h.length, h.alloc ⟨τ'.denote σ, x.val⟩,
      fun ℓ => if ℓ = h.length then some n else ρ ℓ, ?_, Step.alloc hd _ n [], ?_, ?_, ?_, ?_⟩
    · simp [bindVar, hx]
    · simp only [ofM]
      exact readArray_alloc h x
    · intro ℓ hℓ
      simp only [MVal.locs, List.mem_singleton] at hℓ
      subst hℓ
      exact ⟨n, by simp [bindVarO, isArray], by simp⟩
    · simp [bindVarO, isArray]
    · simp [bindVarO, isArray]
  · have hτ' : isArray τ = false := by simpa using hτ
    have hroots : ∀ m' : MVal, ofM σ h τ m' = some x → Rooted ρ rs m' →
        Rooted ρ (bindVarO τ rs n).1.roots m' := by
      intro m' hm' hr'
      simp only [bindVarO, hτ', Bool.false_eq_true, ite_false]
      by_cases hv : viewShape τ
      · simpa [hv] using hr'
      · exact Rooted.of_locs_nil (locs_of_flat h τ m' x (by simpa using hv) hm')
    have hk : (bindVarO τ rs n).1.killed = false := by simp [bindVarO, hτ']
    have ha : (bindVarO τ rs n).1.isArr = false := by simp [bindVarO, hτ']
    rw [bindVar_nonarray h hτ' m]
    cases m
    case ref ℓ =>
      refine ⟨toM σ τ x, h, ρ, by simp [hx], Step.refl hd [], ofM_toM σ h τ x,
        Rooted.of_locs_nil (locs_toM σ τ x), ?_, hk⟩
      rw [ha]
      refine ⟨fun hf => by simp at hf, fun ⟨ℓ', hℓ'⟩ => ?_⟩
      have := locs_toM σ τ x
      rw [hℓ'] at this
      simp [MVal.locs] at this
    all_goals
      refine ⟨_, h, ρ, rfl, Step.refl hd [], hx, hroots _ hx (hr hτ'), ?_, hk⟩
      rw [ha]
      exact ⟨fun hf => by simp at hf, fun ⟨ℓ', hℓ'⟩ => by cases hℓ'⟩

/-- A step without a store keeps the read-back of a tuple -/
theorem ofMT_step {ρ ρ' : Nat → Option Nat} {h h' : Heap} {rs : List Nat} {tys : List (Ty N)} {m : MVal}
    (hd : Dom ρ h) (hs : Step ρ h ρ' h' []) (hr : Rooted ρ rs m) :
    ofMT σ h' tys m = ofMT σ h tys m := by
  refine ofMT_congr σ tys m fun ℓ hℓ => ?_
  obtain ⟨r, _, hρ⟩ := hr ℓ hℓ
  exact hs.frame ℓ (hd ℓ r hρ) (fun r' hr' => by simp at hr')

mutual
  /-- The binding of a pattern: the entries of its variables agree with the values it binds -/
  theorem Pat.bindM_ok : ∀ {α : Ty N} {Δ : List (Ty N)} (p : Pat N α Δ) {ρ : Nat → Option Nat}
      {h : Heap} (_ : Dom ρ h) {m : MVal} {x : α.denote σ} (rs : List Nat) (n : Nat),
      ofM σ h α m = some x → Rooted ρ rs m →
      ∃ es h' ρ', p.bindM σ m h = some (es, h') ∧ Step ρ h ρ' h' [] ∧
        Inv ρ' h' (p.bindEnv x) (bindPatO p rs n).1 es
    | α, _, .var, ρ, h, hd, m, x, rs, n, hx, hr => by
      obtain ⟨e, h', ρ', hb, hs, hv, hro, ha, hk⟩ := bindVar_ok hd rs n hx (fun _ => hr)
      exact ⟨[e], h', ρ', by simp [Pat.bindM, hb], hs,
        Inv.cons (fun _ => ⟨hv, hro, ha⟩) Inv.nil⟩
    | _, _, .ignore, ρ, h, hd, m, x, rs, n, _, _ =>
      ⟨[], h, ρ, rfl, Step.refl hd [], Inv.nil⟩
    | _, _, .tuple ps, ρ, h, hd, m, x, rs, n, hx, hr => by
      rw [ofM] at hx
      exact Pats.bindM_ok ps hd rs n hx hr
  theorem Pats.bindM_ok : ∀ {tys : List (Ty N)} {Δ : List (Ty N)} (ps : Pats N tys Δ)
      {ρ : Nat → Option Nat} {h : Heap} (_ : Dom ρ h) {m : MVal} {x : Tys.denoteTuple σ tys}
      (rs : List Nat) (n : Nat),
      ofMT σ h tys m = some x → Rooted ρ rs m →
      ∃ es h' ρ', ps.bindM σ m h = some (es, h') ∧ Step ρ h ρ' h' [] ∧
        Inv ρ' h' (ps.bindEnv x) (bindPatsO ps rs n).1 es
    | _, _, .nil, ρ, h, hd, m, x, rs, n, _, _ => ⟨[], h, ρ, rfl, Step.refl hd [], Inv.nil⟩
    | _, _, .cons p .nil, ρ, h, hd, m, x, rs, n, hx, hr => by
      rw [ofMT] at hx
      obtain ⟨es, h', ρ', hb, hs, hinv⟩ := Pat.bindM_ok p hd rs n hx hr
      refine ⟨es, h', ρ', by simpa [Pats.bindM] using hb, hs, ?_⟩
      have := Inv.append hinv (Inv.nil (N := N) (σ := σ) (ρ := ρ') (h := h'))
      simpa [Pats.bindEnv, bindPatsO] using this
    | _, _, .cons (τ := τ) p (.cons (τ := τ') (tys := tys) q ps), ρ, h, hd, m, x, rs, n, hx, hr => by
      -- the first component and the others, from a pair or from a tuple held by value
      have key : ∀ (a b : MVal), ofM σ h τ a = some x.1 → ofMT σ h (τ' :: tys) b = some x.2 →
          Rooted ρ rs a → Rooted ρ rs b →
          ∃ es h' ρ', ((p.bindM σ a h).bind fun r =>
              ((Pats.cons q ps).bindM σ b r.2).map fun r' => (r.1 ++ r'.1, r'.2)) = some (es, h') ∧
            Step ρ h ρ' h' [] ∧
            Inv ρ' h' ((Pats.cons p (.cons q ps)).bindEnv x) (bindPatsO (.cons p (.cons q ps)) rs n).1 es := by
        intro a b ha hb hra hrb
        obtain ⟨es₁, h₁, ρ₁, hb₁, hs₁, hinv₁⟩ := Pat.bindM_ok p hd rs n ha hra
        have hd₁ := hs₁.dom
        have hb' : ofMT σ h₁ (τ' :: tys) b = some x.2 := by rw [ofMT_step hd hs₁ hrb, hb]
        have hrb' : Rooted ρ₁ rs b := fun ℓ hℓ => by
          obtain ⟨r, hr', hρ⟩ := hrb ℓ hℓ
          exact ⟨r, hr', by rw [hs₁.own ℓ (hd ℓ r hρ), hρ]⟩
        obtain ⟨es₂, h₂, ρ₂, hb₂, hs₂, hinv₂⟩ :=
          Pats.bindM_ok (.cons q ps) hd₁ rs (bindPatO p rs n).2 hb' hrb'
        refine ⟨es₁ ++ es₂, h₂, ρ₂, by simp [hb₁, hb₂], by simpa using hs₁.trans hs₂, ?_⟩
        have hinv₁' := Inv.step hd₁ hs₂ hinv₁
        rw [kill_nil] at hinv₁'
        simpa [Pats.bindEnv, bindPatsO] using Inv.append hinv₁' hinv₂
      cases m
      case pair a b =>
        simp only [ofMT] at hx
        cases ha : ofM σ h τ a with
        | none => simp [ha] at hx
        | some x₁ =>
          cases hb : ofMT σ h (τ' :: tys) b with
          | none => simp [ha, hb] at hx
          | some x₂ =>
            simp only [ha, hb, Option.bind_some, Option.map_some, Option.some.injEq] at hx
            subst hx
            obtain ⟨es, h', ρ', he, hs, hinv⟩ := key a b ha hb
              (fun ℓ hℓ => hr ℓ (by simp [MVal.locs, hℓ])) (fun ℓ hℓ => hr ℓ (by simp [MVal.locs, hℓ]))
            exact ⟨es, h', ρ', by simpa [Pats.bindM] using he, hs, hinv⟩
      case val α y =>
        simp only [ofMT] at hx
        obtain ⟨es, h', ρ', he, hs, hinv⟩ := key (toM σ τ x.1) (.val x.2) (ofM_toM σ h τ x.1)
          (by rw [ofMT_val, castTo_self]) (Rooted.of_locs_nil (locs_toM σ τ x.1))
          (Rooted.of_locs_nil rfl)
        exact ⟨es, h', ρ', by simpa [Pats.bindM, hx] using he, hs, hinv⟩
      all_goals simp [ofMT] at hx
end

/-- The binding of the fields of a variant of a structure held by value (the check may give
them the roots `fr` of the structure: they refer to no cell) -/
theorem bindDyns_ok (fr : List Nat) : ∀ (Δ : List (Ty N)) (fields : HList (Tys.denote σ Δ)) {ρ : Nat → Option Nat}
    {h : Heap} (_ : Dom ρ h) (n : Nat),
    ∃ es h' ρ', bindDyns σ (dynOfHList σ Δ fields) h = some (es, h') ∧ Step ρ h ρ' h' [] ∧
      Inv ρ' h' (Env.ofHList Δ fields) (bindFieldsO Δ fr n).1 es
  | [], .nil, ρ, h, hd, n => ⟨[], h, ρ, rfl, Step.refl hd [], Inv.nil⟩
  | τ :: Δ, .cons x xs, ρ, h, hd, n => by
    obtain ⟨e, h₁, ρ₁, hb₁, hs₁, hv₁, hr₁, ha₁, hk₁⟩ :=
      bindVar_ok (σ := σ) hd fr n (ofM_toM σ h τ x) (fun _ => Rooted.of_locs_nil (locs_toM σ τ x))
    have hd₁ := hs₁.dom
    obtain ⟨es, h₂, ρ₂, hb₂, hs₂, hinv₂⟩ := bindDyns_ok fr Δ xs hd₁ (bindVarO τ fr n).2
    obtain ⟨hv₂, hr₂⟩ := Valid.step (σ := σ) (τ := τ) hd₁ hs₂ hr₁ (fun r _ hr => by simp at hr)
    refine ⟨e :: es, h₂, ρ₂, by simp [bindDyns, dynOfHList, hb₁, hb₂], by simpa using hs₁.trans hs₂, ?_⟩
    simp only [Env.ofHList, bindFieldsO]
    exact Inv.cons (fun _ => ⟨by rw [hv₂, hv₁], hr₂, ha₁⟩) hinv₂

/-- The binding of the fields of a structure held with its fields, which are rooted at the
roots `fr` of the structure -/
theorem bindFields_ok (fr : List Nat) : ∀ (Δ : List (Ty N)) {ms : List MVal} {env : Env N σ Δ} (n : Nat)
    {ρ : Nat → Option Nat} {h : Heap}, Dom ρ h → ofMs σ h Δ ms = some env →
    (∀ m ∈ ms, Rooted ρ fr m) →
    ∃ es h₁ ρ₁, bindParams σ Δ ms h = some (es, h₁) ∧ Step ρ h ρ₁ h₁ [] ∧
      Inv ρ₁ h₁ env (bindFieldsO Δ fr n).1 es
  | [], [], .nil, n, ρ, h, hd, _, _ => ⟨[], h, ρ, rfl, Step.refl hd [], Inv.nil⟩
  | [], _ :: _, _, _, _, _, _, hms, _ => by simp [ofMs] at hms
  | _ :: _, [], _, _, _, _, _, hms, _ => by simp [ofMs] at hms
  | τ :: Δ, m :: ms, .cons x env, n, ρ, h, hd, hms, hroot => by
    obtain ⟨hm, hrest⟩ := ofMs_cons_inv h hms
    obtain ⟨e, h₁, ρ₁, hb₁, hs₁, hv₁, hr₁, ha₁, _⟩ := bindVar_ok (σ := σ) hd fr n hm
      (fun _ => hroot m (by simp))
    have hd₁ := hs₁.dom
    -- the other fields are values of the heap before the binding
    have hrest' : ofMs σ h₁ Δ ms = some env := by
      rw [ofMs_congr σ Δ ms (fun ℓ hℓ => by
        obtain ⟨m', hm', hℓ'⟩ := MVal.mem_locsL.mp hℓ
        obtain ⟨r, _, hρ⟩ := hroot m' (by simp [hm']) ℓ hℓ'
        exact hs₁.frame ℓ (hd ℓ r hρ) (fun r hr => by simp at hr)), hrest]
    obtain ⟨es, h₂, ρ₂, hb₂, hs₂, hinv₂⟩ := bindFields_ok fr Δ (bindVarO τ fr n).2 hd₁ hrest'
      (fun m' hm' ℓ hℓ => by
        obtain ⟨r, hr, hρ⟩ := hroot m' (by simp [hm']) ℓ hℓ
        exact ⟨r, hr, by rw [hs₁.own ℓ (hd ℓ r hρ), hρ]⟩)
    obtain ⟨hv₂, hr₂⟩ := Valid.step (σ := σ) (τ := τ) hd₁ hs₂ hr₁ (fun r _ hr => by simp at hr)
    refine ⟨e :: es, h₂, ρ₂, by simp [bindParams, hb₁, hb₂], by simpa using hs₁.trans hs₂, ?_⟩
    simp only [bindFieldsO]
    exact Inv.cons (fun _ => ⟨by rw [hv₂, hv₁], hr₂, ha₁⟩) hinv₂

end

/-! ## The cells of memory values (phase M.5b)

A container whose elements hold views is a view of a cell of memory values: its elements read
back one by one (`ofML`), in a heap which holds the same at the cells they refer to, which are
among the cells of the view (`Heap.segN`). -/

section
variable {N : Type} [TypeNames N] [TVars N] {σ : TyEnv}

theorem sliceOf_of_le {α : Type} {xs : List α} (hl : xs.length ≤ Usize.max) :
    sliceOf xs = some (Slice.from xs hl) := by
  simp [sliceOf, hl]

theorem ofML_cons {h : Heap} {τ : Ty N} {b : Nat} {m : MVal} {ms : List MVal}
    {ys : List (τ.denote σ)} (hx : ofML σ h τ b (m :: ms) = some ys) :
    ∃ x xs, ys = x :: xs ∧ m.locs.length ≤ b ∧ ofM σ h τ m = some x ∧ ofML σ h τ b ms = some xs := by
  simp only [ofML] at hx
  split at hx
  · rename_i hb
    cases hm : ofM σ h τ m with
    | none => simp [hm] at hx
    | some x =>
      cases hr : ofML σ h τ b ms with
      | none => simp [hm, hr] at hx
      | some xs =>
        simp only [hm, hr, Option.bind_some, Option.map_some, Option.some.injEq] at hx
        exact ⟨x, xs, hx.symm, hb, rfl, rfl⟩
  · cases hx

theorem ofML_length {h : Heap} {τ : Ty N} {b : Nat} : ∀ {ms : List MVal} {xs : List (τ.denote σ)},
    ofML σ h τ b ms = some xs → xs.length = ms.length
  | [], xs, hx => by simp only [ofML, Option.some.injEq] at hx; subst hx; rfl
  | m :: ms, ys, hx => by
    obtain ⟨x, xs, rfl, _, _, hr⟩ := ofML_cons hx
    simp [ofML_length hr]

/-- An element of a cell of memory values reads back to the element of the values -/
theorem ofML_getElem {h : Heap} {τ : Ty N} {b : Nat} : ∀ {ms : List MVal} {xs : List (τ.denote σ)},
    ofML σ h τ b ms = some xs → ∀ (i : Nat) (m : MVal), ms[i]? = some m →
    ∃ x, xs[i]? = some x ∧ ofM σ h τ m = some x ∧ m.locs.length ≤ b
  | [], _, _, i, m, hm => by simp at hm
  | m₀ :: ms, ys, hx, 0, m, hm => by
    obtain ⟨x, xs, rfl, hb, hm₀, _⟩ := ofML_cons hx
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
    subst hm
    exact ⟨x, rfl, hm₀, hb⟩
  | m₀ :: ms, ys, hx, i + 1, m, hm => by
    obtain ⟨x, xs, rfl, _, _, hr⟩ := ofML_cons hx
    simp only [List.getElem?_cons_succ] at hm
    simpa using ofML_getElem hr i m hm

theorem ofML_mono {h : Heap} {τ : Ty N} {b b' : Nat} (hb : b ≤ b') : ∀ {ms : List MVal}
    {xs : List (τ.denote σ)}, ofML σ h τ b ms = some xs → ofML σ h τ b' ms = some xs
  | [], xs, hx => by simpa [ofML] using hx
  | m :: ms, ys, hx => by
    obtain ⟨x, xs, rfl, hb₀, hm, hr⟩ := ofML_cons hx
    have : m.locs.length ≤ b' := Nat.le_trans hb₀ hb
    simp [ofML, this, hm, ofML_mono hb hr]

theorem ofML_append {h : Heap} {τ : Ty N} {b : Nat} {m : MVal} {x : τ.denote σ}
    (hb : m.locs.length ≤ b) (hm : ofM σ h τ m = some x) : ∀ {ms : List MVal} {xs : List (τ.denote σ)},
    ofML σ h τ b ms = some xs → ofML σ h τ b (ms ++ [m]) = some (xs ++ [x])
  | [], xs, hx => by
    simp only [ofML, Option.some.injEq] at hx
    subst hx
    simp [ofML, hb, hm]
  | m₀ :: ms, ys, hx => by
    obtain ⟨x₀, xs, rfl, hb₀, hm₀, hr⟩ := ofML_cons hx
    simp [ofML, hb₀, hm₀, ofML_append hb hm hr]

/-- A slice of memory values which reads back -/
theorem ofM_deep_slice {h : Heap} {τ : Ty N} {ℓ off len : Nat} {inner : List Nat} {s : Slice (τ.denote σ)}
    (hx : ofM σ h (.slice τ) (.deep (.view ℓ off len) inner) = some s) :
    ∃ ms, h.segN ℓ off len inner = some ms ∧ ofML σ h τ inner.length ms = some s.val := by
  simp only [ofM] at hx
  cases hseg : h.segN ℓ off len inner with
  | none => simp [hseg] at hx
  | some ms =>
    cases hxs : ofML σ h τ inner.length ms with
    | none => simp [hseg, hxs] at hx
    | some xs =>
      simp only [hseg, hxs, Option.bind_some] at hx
      exact ⟨ms, rfl, by rw [sliceOf_val hx]; exact hxs⟩

/-- A vector of memory values which reads back -/
theorem ofM_deep_vec {h : Heap} {τ : Ty N} {ℓ len cap : Nat} {inner : List Nat}
    {v : alloc.vec.Vec (τ.denote σ)}
    (hx : ofM σ h (.adt (.builtin .vec) [τ] []) (.deep (.vec ℓ len cap) inner) = some v) :
    ∃ ms, h.segN ℓ 0 len inner = some ms ∧ ofML σ h τ inner.length ms = some v.val := by
  simp only [ofM, TypeRef.isVec, ite_true, List.headD_cons] at hx
  cases hseg : h.segN ℓ 0 len inner with
  | none => simp [hseg] at hx
  | some ms =>
    cases hxs : ofML σ h τ inner.length ms with
    | none => simp [hseg, hxs] at hx
    | some xs =>
      simp only [hseg, hxs, Option.bind_some] at hx
      cases hs : sliceOf xs with
      | none => simp [hs] at hx
      | some s =>
        simp only [hs, Option.bind_some] at hx
        rw [castTo_self] at hx
        cases hx
        exact ⟨ms, rfl, by rw [hxs]; congr 1; exact (sliceOf_val hs).symm⟩

/-- The vector of the elements of a cell of memory values -/
theorem ofM_deep_vec_of {h : Heap} {τ : Ty N} {ℓ len cap : Nat} {inner : List Nat} {ms : List MVal}
    {xs : List (τ.denote σ)} (hseg : h.segN ℓ 0 len inner = some ms)
    (hxs : ofML σ h τ inner.length ms = some xs) (hl : xs.length ≤ Usize.max) :
    ofM σ h (.adt (.builtin .vec) [τ] []) (.deep (.vec ℓ len cap) inner) =
      some (⟨Slice.from xs hl⟩ : alloc.vec.Vec (τ.denote σ)) := by
  simp only [ofM, TypeRef.isVec, ite_true, List.headD_cons, hseg, hxs, Option.bind_some,
    sliceOf_of_le hl]
  rw [castTo_self]

/-- The cells an element of a segment refers to are among those of the view -/
theorem Heap.segN_locs {h : Heap} {ℓ off len : Nat} {inner : List Nat} {ms : List MVal}
    (hs : h.segN ℓ off len inner = some ms) {i : Nat} {m : MVal} (hm : ms[i]? = some m) :
    ∀ ℓ' ∈ m.locs, ℓ' ∈ inner := by
  obtain ⟨_, _, _, _, _, hin⟩ := Heap.segN_some hs
  exact fun ℓ' hℓ' => hin ℓ' (MVal.mem_locsL.mpr ⟨m, List.mem_of_getElem? hm, hℓ'⟩)

/-- The elements of a cell of memory values, with one more: they read back in a heap which
holds the same at the cells they refer to -/
theorem ofML_push {h h' : Heap} {τ : Ty N} {inner : List Nat} {ms : List MVal} {mx : MVal}
    {xs : List (τ.denote σ)} {x : τ.denote σ} {ℓ off len : Nat}
    (hseg : h.segN ℓ off len inner = some ms) (hxs : ofML σ h τ inner.length ms = some xs)
    (hx : ofM σ h τ mx = some x)
    (hsame : ∀ ℓ' ∈ inner ++ mx.locs, h'.slot ℓ' = h.slot ℓ') :
    ofML σ h' τ (inner ++ mx.locs).length (ms ++ [mx]) = some (xs ++ [x]) := by
  obtain ⟨_, _, _, _, _, hin⟩ := Heap.segN_some hseg
  have h₁ : ofML σ h' τ inner.length ms = some xs := by
    rw [ofML_congr σ τ inner.length ms (fun ℓ' hℓ' => hsame ℓ' (List.mem_append_left _ (hin ℓ' hℓ'))), hxs]
  have h₂ : ofM σ h' τ mx = some x := by
    rw [ofM_congr σ τ mx (fun ℓ' hℓ' => hsame ℓ' (List.mem_append_right _ hℓ')), hx]
  exact ofML_append (by simp) h₂ (ofML_mono (by simp) h₁)


theorem ofML_set {h : Heap} {τ : Ty N} {b : Nat} {m : MVal} {x : τ.denote σ}
    (hb : m.locs.length ≤ b) (hm : ofM σ h τ m = some x) : ∀ {ms : List MVal} {xs : List (τ.denote σ)},
    ofML σ h τ b ms = some xs → ∀ i, ofML σ h τ b (ms.set i m) = some (xs.set i x)
  | [], xs, hx, i => by
    simp only [ofML, Option.some.injEq] at hx
    subst hx
    simp [ofML]
  | m₀ :: ms, ys, hx, 0 => by
    obtain ⟨x₀, xs, rfl, hb₀, hm₀, hr⟩ := ofML_cons hx
    simp [ofML, hb, hm, hr]
  | m₀ :: ms, ys, hx, i + 1 => by
    obtain ⟨x₀, xs, rfl, hb₀, hm₀, hr⟩ := ofML_cons hx
    simp [ofML, hb₀, hm₀, ofML_set hb hm hr i]

/-- The store of a memory value in a segment of a cell of memory values -/
theorem Heap.storeN_ok {h : Heap} {ℓ off len i : Nat} {inner : List Nat} {ms : List MVal} (m : MVal)
    (hs : h.segN ℓ off len inner = some ms) (hi : i < len) (hℓm : ℓ ∉ m.locs) :
    ∃ h', h.storeN ℓ (off + i) m = some h' ∧
      h'.segN ℓ off len (inner ++ m.locs) = some (ms.set i m) ∧
      h'.length = h.length ∧ ℓ < h.length ∧ ∀ ℓ', ℓ' ≠ ℓ → h'.slot ℓ' = h.slot ℓ' := by
  obtain ⟨all, hnest, hlen, rfl, hℓin, hin⟩ := Heap.segN_some hs
  have hℓ := Heap.lt_of_nest hnest
  have hlt : off + i < all.length := by omega
  refine ⟨h.putN ℓ (some (all.set (off + i) m)), by simp [Heap.storeN, hnest, hlt], ?_, by simp, hℓ,
    fun ℓ' hne => Heap.slot_putN_ne h _ (Ne.symm hne)⟩
  have hseg : ((all.set (off + i) m).drop off).take len = ((all.drop off).take len).set i m := by
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_set]
    by_cases hj : j < len
    · simp only [hj, ite_true]
      by_cases hij : i = j
      · subst hij
        have h₁ : i < all.length - off := by omega
        simp [hlt, h₁, hi]
      · simp [hij]
    · have : ¬ (i = j ∧ i < len) := fun hh => hj (hh.1 ▸ hi)
      simp [hj]
      intro hij
      exact absurd (hij ▸ hi) hj
  have := Heap.segN_of_nest (h := h.putN ℓ (some (all.set (off + i) m))) (off := off) (len := len)
    (inner := inner ++ m.locs) (Heap.nest_putN_self h _ hℓ) (by simpa using hlen)
    (by simp [hℓin, hℓm]) (by
      rw [hseg]
      intro ℓ' hℓ'
      obtain ⟨m', hm', hℓm'⟩ := MVal.mem_locsL.mp hℓ'
      rcases List.mem_or_eq_of_mem_set hm' with hm' | rfl
      · exact List.mem_append_left _ (hin ℓ' (MVal.mem_locsL.mpr ⟨m', hm', hℓm'⟩))
      · exact List.mem_append_right _ hℓm')
  rw [this, hseg]


/-- The elements of a cell of memory values, one of them replaced: they read back in a heap
which holds the same at the cells they refer to -/
theorem ofML_store {h h' : Heap} {τ : Ty N} {inner : List Nat} {ms : List MVal} {mx : MVal}
    {xs : List (τ.denote σ)} {x : τ.denote σ} {ℓ off len : Nat}
    (hseg : h.segN ℓ off len inner = some ms) (hxs : ofML σ h τ inner.length ms = some xs)
    (hx : ofM σ h τ mx = some x)
    (hsame : ∀ ℓ' ∈ inner ++ mx.locs, h'.slot ℓ' = h.slot ℓ') (i : Nat) :
    ofML σ h' τ (inner ++ mx.locs).length (ms.set i mx) = some (xs.set i x) := by
  obtain ⟨_, _, _, _, _, hin⟩ := Heap.segN_some hseg
  have h₁ : ofML σ h' τ inner.length ms = some xs := by
    rw [ofML_congr σ τ inner.length ms (fun ℓ' hℓ' => hsame ℓ' (List.mem_append_left _ (hin ℓ' hℓ'))), hxs]
  have h₂ : ofM σ h' τ mx = some x := by
    rw [ofM_congr σ τ mx (fun ℓ' hℓ' => hsame ℓ' (List.mem_append_right _ hℓ')), hx]
  exact ofML_set (by simp) h₂ (ofML_mono (by simp) h₁) i

theorem sliceOf_slice {α : Type} (s : Slice α) : sliceOf s.val = some s := by
  rw [sliceOf_of_le s.property]
  congr 1
  rw [Slice.eq_iff]
  simp

theorem sliceIndex_ok {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = .ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · exact absurd h fail_not_ok
  · rename_i y hy
    simp only [Result.ok.injEq] at h
    subst h
    exact hy

theorem vecIndex_ok {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x) :
    v.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index, core.slice.index.Usize.index] at h
  exact sliceIndex_ok h

end

/-! ## The check, inverted -/

theorem OM.bind_ok {α β : Type} {x : OM α} {f : α → OM β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- A check which did not refuse -/
theorem OM.else_ok {α : Type} {c : Prop} [Decidable c] {e : Violation} {x : OM α} {a : α}
    (h : (if c then throw e else x) = .ok a) : ¬ c ∧ x = .ok a := by
  split at h
  · cases h
  · exact ⟨‹_›, h⟩

theorem OM.pure_ok {α : Type} {a b : α} (h : (pure a : OM α) = .ok b) : a = b := by
  cases h
  rfl

theorem lookupO_ok {ctx : List VInfo} {v : Nat} {i : VInfo} (h : lookupO ctx v = .ok i) :
    ctx[v]? = some i ∧ i.killed = false := by
  unfold lookupO at h
  split at h
  · rename_i i' hi
    split at h
    · cases h
    · rename_i hk
      cases h
      exact ⟨hi, by simpa using hk⟩
  · cases h

theorem lookupO_kill {S : List Nat} {ctx : List VInfo} {v : Nat} {i : VInfo}
    (h : (kill S ctx)[v]? = some i) (hk : i.killed = false) : ctx[v]? = some i ∧ inter i.roots S = false := by
  simp only [kill, List.getElem?_map] at h
  cases hc : ctx[v]? with
  | none => simp [hc] at h
  | some j =>
    simp only [hc, Option.map_some, Option.some.injEq] at h
    by_cases hint : inter j.roots S
    · simp only [hint, ite_true] at h
      subst h
      simp at hk
    · simp only [hint, Bool.false_eq_true, ite_false] at h
      subst h
      exact ⟨rfl, by simpa using hint⟩

section
variable {N : Type} [DecidableEq N]

theorem isSliceOf_eq {τ t : Ty N} (h : isSliceOf τ t = true) : t = .slice τ := by
  cases t <;> simp only [isSliceOf] at h <;> first | contradiction | rw [Ty.eq_of_beq h]

theorem isVecOf_eq {τ t : Ty N} (h : isVecOf τ t = true) : t = .adt (.builtin .vec) [τ] [] := by
  unfold isVecOf at h
  split at h
  · rw [Ty.eq_of_beq h]
  · contradiction

theorem isIterOf_eq {τ t : Ty N} (h : isIterOf τ t = true) : t = .adt (.builtin .sliceIter) [τ] [] := by
  unfold isIterOf at h
  split at h
  · rw [Ty.eq_of_beq h]
  · contradiction

omit [DecidableEq N] in
theorem isUsize_eq {t : Ty N} (h : isUsize t = true) : t = .scalar (.u .Usize) := by
  unfold isUsize at h
  split at h
  · rfl
  · contradiction

omit [DecidableEq N] in
theorem isRangeUsize_eq {t : Ty N} (h : isRangeUsize t = true) :
    t = .adt (.builtin .range) [.scalar (.u .Usize)] [] := by
  unfold isRangeUsize at h
  split at h
  · rfl
  · contradiction

end

/-! ## The application of a closure -/

section
variable {N : Type} [TypeNames N] [TVars N] [DecidableEq N] {σ : TyEnv}

/-- A store through a view: the step it is, on a heap where only the cell `ℓ` changed -/
theorem Step.of_store {ρ : Nat → Option Nat} {h h' : Heap} {ℓ r : Nat} {S : List Nat} (hd : Dom ρ h)
    (hlen : h'.length = h.length) (hne : ∀ ℓ', ℓ' ≠ ℓ → h'.slot ℓ' = h.slot ℓ') (hρ : ρ ℓ = some r)
    (hr : r ∈ S) : Step ρ h ρ h' S := by
  refine ⟨by omega, fun _ _ => rfl, fun ℓ' r' h'' => by rw [hlen]; exact hd ℓ' r' h'', fun ℓ' _ hn => ?_⟩
  by_cases hℓ : ℓ' = ℓ
  · subst hℓ
    exact absurd hρ (hn r hr)
  · exact hne ℓ' hℓ

omit [DecidableEq N] in
/-- A closure which is not the setter of a view is applied by value -/
theorem applyM_flat {h : Heap} {α β : Ty N} {mf ma : MVal} {g : (Ty.arrow α β).denote σ} {x : α.denote σ}
    (hf : ofM σ h (.arrow α β) mf = some g) (hx : ofM σ h α ma = some x)
    (hflat : mf.locs = [] ∨ (β.isSlice || β.isVec) = false) :
    applyM σ α β mf ma h = some (toM σ β (g x), h) := by
  cases mf
  case setter c i =>
    cases c <;> (try simp only [ofM] at hf) <;> try contradiction
    case view ℓ off len =>
      rcases hflat with hl | hb
      · simp [MVal.locs] at hl
      · simp only [Bool.or_eq_false_iff] at hb
        simp [hb.1] at hf
    case vec ℓ len cap =>
      rcases hflat with hl | hb
      · simp [MVal.locs] at hl
      · simp only [Bool.or_eq_false_iff] at hb
        simp [hb.2] at hf
    case deep c inner =>
      cases c <;> simp only [ofM] at hf <;> try contradiction
      case view ℓ off len =>
        rcases hflat with hl | hb
        · simp [MVal.locs] at hl
        · simp only [Bool.or_eq_false_iff] at hb
          simp [hb.1] at hf
      case vec ℓ len cap =>
        rcases hflat with hl | hb
        · simp [MVal.locs] at hl
        · simp only [Bool.or_eq_false_iff] at hb
          simp [hb.2] at hf
  all_goals simp [applyM, hf, hx]

/-- The application of the setter of a slice or of a vector stores in place: the container is
the updated one -/
theorem applyM_store {ρ : Nat → Option Nat} {h : Heap} (hd : Dom ρ h) {α β : Ty N} {mf ma : MVal}
    {g : (Ty.arrow α β).denote σ} {x : α.denote σ} {rs rsx : List Nat}
    (hf : ofM σ h (.arrow α β) mf = some g) (hrf : Rooted ρ rs mf) (hx : ofM σ h α ma = some x)
    (hrx : Rooted ρ rsx ma) (hdis : deepTy α = true → inter rs rsx = false)
    (hshape : setterShape α β = true) :
    ∃ m h', applyM σ α β mf ma h = some (m, h') ∧ ofM σ h' β m = some (g x) ∧
      Rooted ρ (rs ++ if deepTy α then rsx else []) m ∧ Step ρ h ρ h' rs := by
  have hf₀ := hf
  cases mf
  case setter c i =>
    cases c <;> (try simp only [ofM] at hf) <;> try contradiction
    case deep c inner =>
      -- the setter of an element which holds views: the memory value is stored
      cases c <;> simp only [ofM] at hf <;> try contradiction
      case view ℓ off len =>
        obtain ⟨r, hr, hρ⟩ := hrf ℓ (by simp [MVal.locs])
        split at hf
        swap
        · contradiction
        rename_i hsl
        have hβ : β = .slice α := by
          simp only [setterShape, Bool.or_eq_true] at hshape
          rcases hshape with hs | hv
          · exact isSliceOf_eq hs
          · rw [isVecOf_eq hv] at hsl
            simp [Ty.isSlice] at hsl
        subst hβ
        simp only [Ty.elem] at hf
        cases hseg : h.segN ℓ off len inner with
        | none => simp [hseg] at hf
        | some ms =>
          cases hxs : ofML σ h α inner.length ms with
          | none => simp [hseg, hxs] at hf
          | some xs =>
            simp only [hseg, hxs, Option.bind_some] at hf
            cases hs : sliceOf xs with
            | none => simp [hs] at hf
            | some s =>
              simp only [hs, Option.bind_some] at hf
              split at hf
              swap
              · contradiction
              rename_i hi
              rw [castTo_self] at hf
              cases hf
              have hsv := sliceOf_val hs
              subst hsv
              by_cases hdeep : deepTy α = true
              · have hℓx : ℓ ∉ ma.locs := fun hℓ => by
                  obtain ⟨r₁, hr₁, hρ₁⟩ := hrx ℓ hℓ
                  rw [hρ] at hρ₁
                  cases hρ₁
                  exact inter_false (hdis hdeep) r hr hr₁
                obtain ⟨_, _, _, _, hℓin, _⟩ := Heap.segN_some hseg
                obtain ⟨h', hst, hseg', hlen, _, hne⟩ := Heap.storeN_ok ma hseg hi hℓx
                have hxs' := ofML_store (h' := h') hseg hxs hx (fun ℓ' hℓ' =>
                  hne ℓ' (fun he => by
                    subst he
                    rcases List.mem_append.mp hℓ' with hℓ' | hℓ'
                    · exact hℓin hℓ'
                    · exact hℓx hℓ')) i.val
                refine ⟨.deep (.view ℓ off len) (inner ++ ma.locs), h', by simp [applyM, hdeep, hst],
                  ?_, fun ℓ' hℓ' => ?_, Step.of_store hd hlen hne hρ hr⟩
                · simp only [ofM, hseg', hxs', Option.bind_some]
                  rw [sliceOf_of_le (by simp)]
                  rfl
                · simp only [MVal.locs, List.mem_append, List.mem_singleton] at hℓ'
                  rcases hℓ' with rfl | hℓ' | hℓ'
                  · exact ⟨r, List.mem_append_left _ hr, hρ⟩
                  · obtain ⟨r', hr', hρ'⟩ := hrf ℓ' (by simp [MVal.locs, hℓ'])
                    exact ⟨r', List.mem_append_left _ hr', hρ'⟩
                  · obtain ⟨r', hr', hρ'⟩ := hrx ℓ' hℓ'
                    exact ⟨r', List.mem_append_right _ (by simpa [hdeep] using hr'), hρ'⟩
              · -- at an element type which holds no view, the closure is applied by value
                exact ⟨toM σ _ _, h, by simp [applyM, hdeep, hf₀, hx], ofM_toM σ h _ _,
                  Rooted.of_locs_nil (locs_toM σ _ _), Step.refl hd rs⟩
      case vec ℓ len cap =>
        obtain ⟨r, hr, hρ⟩ := hrf ℓ (by simp [MVal.locs])
        split at hf
        swap
        · contradiction
        rename_i hvc
        have hβ : β = .adt (.builtin .vec) [α] [] := by
          simp only [setterShape, Bool.or_eq_true] at hshape
          rcases hshape with hs | hv
          · rw [isSliceOf_eq hs] at hvc
            simp [Ty.isVec] at hvc
          · exact isVecOf_eq hv
        subst hβ
        simp only [Ty.elem, List.headD_cons] at hf
        cases hseg : h.segN ℓ 0 len inner with
        | none => simp [hseg] at hf
        | some ms =>
          cases hxs : ofML σ h α inner.length ms with
          | none => simp [hseg, hxs] at hf
          | some xs =>
            simp only [hseg, hxs, Option.bind_some] at hf
            cases hs : sliceOf xs with
            | none => simp [hs] at hf
            | some s =>
              simp only [hs, Option.bind_some] at hf
              split at hf
              swap
              · contradiction
              rename_i hi
              rw [castTo_self] at hf
              cases hf
              have hsv := sliceOf_val hs
              subst hsv
              by_cases hdeep : deepTy α = true
              · have hℓx : ℓ ∉ ma.locs := fun hℓ => by
                  obtain ⟨r₁, hr₁, hρ₁⟩ := hrx ℓ hℓ
                  rw [hρ] at hρ₁
                  cases hρ₁
                  exact inter_false (hdis hdeep) r hr hr₁
                obtain ⟨_, _, _, _, hℓin, _⟩ := Heap.segN_some hseg
                obtain ⟨h', hst, hseg', hlen, _, hne⟩ := Heap.storeN_ok ma hseg hi hℓx
                rw [Nat.zero_add] at hst
                have hxs' := ofML_store (h' := h') hseg hxs hx (fun ℓ' hℓ' =>
                  hne ℓ' (fun he => by
                    subst he
                    rcases List.mem_append.mp hℓ' with hℓ' | hℓ'
                    · exact hℓin hℓ'
                    · exact hℓx hℓ')) i.val
                refine ⟨.deep (.vec ℓ len cap) (inner ++ ma.locs), h', by simp [applyM, hdeep, hst],
                  ?_, fun ℓ' hℓ' => ?_, Step.of_store hd hlen hne hρ hr⟩
                · rw [ofM_deep_vec_of hseg' hxs' (by simp)]
                  rfl
                · simp only [MVal.locs, List.mem_append, List.mem_singleton] at hℓ'
                  rcases hℓ' with rfl | hℓ' | hℓ'
                  · exact ⟨r, List.mem_append_left _ hr, hρ⟩
                  · obtain ⟨r', hr', hρ'⟩ := hrf ℓ' (by simp [MVal.locs, hℓ'])
                    exact ⟨r', List.mem_append_left _ hr', hρ'⟩
                  · obtain ⟨r', hr', hρ'⟩ := hrx ℓ' hℓ'
                    exact ⟨r', List.mem_append_right _ (by simpa [hdeep] using hr'), hρ'⟩
              · exact ⟨toM σ _ _, h, by simp [applyM, hdeep, hf₀, hx], ofM_toM σ h _ _,
                  Rooted.of_locs_nil (locs_toM σ _ _), Step.refl hd rs⟩
    case view ℓ off len =>
      split at hf
      · rename_i hsl
        -- the result is a slice of the argument type
        have hβ : β = .slice α := by
          simp only [setterShape, Bool.or_eq_true] at hshape
          rcases hshape with hs | hv
          · exact isSliceOf_eq hs
          · rw [isVecOf_eq hv] at hsl
            simp [Ty.isSlice] at hsl
        subst hβ
        cases hs : readSlice h (α.denote σ) ℓ off len with
        | none => simp [Ty.elem, hs] at hf
        | some s =>
          simp only [Ty.elem, hs, Option.bind_some] at hf
          split at hf
          · rename_i hi
            rw [castTo_self] at hf
            cases hf
            obtain ⟨h', hst, hseg, hlen, _, hne⟩ := Heap.store_ok x (readSlice_val hs) hi
            obtain ⟨r, hr, hρ⟩ := hrf ℓ (by simp [MVal.locs])
            refine ⟨.view ℓ off len, h', by simp [applyM, hx, hst], ?_,
              Rooted.mono (fun ℓ' hℓ' => hrf ℓ' (by simpa [MVal.locs] using hℓ'))
                (fun y hy => List.mem_append_left _ hy), Step.of_store hd hlen hne hρ hr⟩
            simp only [ofM]
            rw [readSlice_of_seg hseg (by simp)]
            rfl
          · contradiction
      · contradiction
    case vec ℓ len cap =>
      split at hf
      · rename_i hvc
        have hβ : β = .adt (.builtin .vec) [α] [] := by
          simp only [setterShape, Bool.or_eq_true] at hshape
          rcases hshape with hs | hv
          · rw [isSliceOf_eq hs] at hvc
            simp [Ty.isVec] at hvc
          · exact isVecOf_eq hv
        subst hβ
        cases hs : readSlice h (α.denote σ) ℓ 0 len with
        | none => simp [Ty.elem, hs] at hf
        | some s =>
          simp only [Ty.elem, List.headD_cons, hs, Option.bind_some] at hf
          split at hf
          · rename_i hi
            rw [castTo_self] at hf
            cases hf
            obtain ⟨h', hst, hseg, hlen, _, hne⟩ := Heap.store_ok x (readSlice_val hs) hi
            rw [Nat.zero_add] at hst
            obtain ⟨r, hr, hρ⟩ := hrf ℓ (by simp [MVal.locs])
            refine ⟨.vec ℓ len cap, h', by simp [applyM, hx, hst], ?_,
              Rooted.mono (fun ℓ' hℓ' => hrf ℓ' (by simpa [MVal.locs] using hℓ'))
                (fun y hy => List.mem_append_left _ hy), Step.of_store hd hlen hne hρ hr⟩
            simp only [ofM, TypeRef.isVec, ite_true, List.headD_cons]
            rw [readSlice_of_seg hseg (by simp)]
            simp only [Option.bind_some]
            rw [castTo_self]
            rfl
          · contradiction
      · contradiction
  case val γ y =>
    -- a closure held by value: no store
    refine ⟨toM σ β (g x), h, by simp [applyM, hf, hx], ofM_toM σ h β (g x),
      Rooted.of_locs_nil (locs_toM σ β (g x)), Step.refl hd rs⟩
  all_goals simp [ofM] at hf

end

/-! ## The calls to the functions of the crate -/

/-- The memory values of a list refer to pairwise disjoint cells -/
def DisjointLocs : List MVal → Prop
  | [] => True
  | m :: ms => (∀ ℓ ∈ m.locs, ∀ m' ∈ ms, ℓ ∉ m'.locs) ∧ DisjointLocs ms

theorem RootedL.mem {ρ : Nat → Option Nat} : ∀ {rss : List (List Nat)} {ms : List MVal},
    RootedL ρ rss ms → ∀ (i : Nat) (m : MVal), ms[i]? = some m → ∃ rs, rss[i]? = some rs ∧ Rooted ρ rs m
  | [], [], _, i, m, hm => by simp at hm
  | [], _ :: _, hr, _, _, _ => by simp [RootedL] at hr
  | _ :: _, [], hr, _, _, _ => by simp [RootedL] at hr
  | rs :: rss, m' :: ms, hr, 0, m, hm => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
    subst hm
    exact ⟨rs, rfl, hr.1⟩
  | rs :: rss, m' :: ms, hr, i + 1, m, hm => by
    simp only [List.getElem?_cons_succ] at hm ⊢
    exact RootedL.mem hr.2 i m hm

theorem RootedL.disjoint {ρ : Nat → Option Nat} : ∀ {rss : List (List Nat)} {ms : List MVal},
    RootedL ρ rss ms → pairwiseDisjoint rss = true → DisjointLocs ms
  | [], [], _, _ => trivial
  | [], _ :: _, hr, _ => by simp [RootedL] at hr
  | _ :: _, [], hr, _ => by simp [RootedL] at hr
  | rs :: rss, m :: ms, hr, hp => by
    simp only [pairwiseDisjoint, Bool.and_eq_true, List.all_eq_true] at hp
    refine ⟨fun ℓ hℓ m' hm' hℓ' => ?_, RootedL.disjoint hr.2 hp.2⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hm'
    obtain ⟨rs', hrs', hroot'⟩ := RootedL.mem hr.2 i m' hi
    obtain ⟨r, hr₁, hρ₁⟩ := hr.1 ℓ hℓ
    obtain ⟨r', hr₂, hρ₂⟩ := hroot' ℓ hℓ'
    rw [hρ₁] at hρ₂
    cases hρ₂
    have := hp.1 rs' (List.mem_of_getElem? hrs')
    have hint : inter rs rs' = true := by
      simp only [inter, List.any_eq_true, List.contains_iff_mem]
      exact ⟨r, hr₁, by simpa using hr₂⟩
    simp [hint] at this

theorem mem_argRoots {may : Nat → Bool} : ∀ {rss : List (List Nat)} (k i : Nat) {rs : List Nat} {r : Nat},
    rss[i]? = some rs → may (k + i) = true → r ∈ rs → r ∈ argRoots may k rss
  | [], _, _, _, _, hi, _, _ => by simp at hi
  | rs' :: rss, k, 0, rs, r, hi, hm, hr => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    simp only [argRoots, List.mem_append]
    exact Or.inl (by simpa [show may k = true by simpa using hm] using hr)
  | rs' :: rss, k, i + 1, rs, r, hi, hm, hr => by
    simp only [List.getElem?_cons_succ] at hi
    simp only [argRoots, List.mem_append]
    exact Or.inr (mem_argRoots (k + 1) i hi (by rw [← hm]; congr 1; omega) hr)

section
variable {N F G : Type} [TypeNames N] [TVars N] [FunNames F N] [GlobalNames G N] {σ : TyEnv}
  (I : Impl N F) (oracle : F → List Bool → Summary)

/-- The contract of the memory implementation of a function of the crate, at a call: on
arguments which read back to values of the model and refer to pairwise disjoint cells of the
heap, when
the function of the model returns a value, the implementation returns a memory value which
reads back to it; it only stores into the cells of the arguments its summary names, and its
value refers to cells of the arguments its summary names or to new cells -/
def CallOK (fn : F) (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N)) (output : Ty N)
    (h₁ : Tys.denote σ inputs =
      Tys.denote (Ty.argEnv σ targs cargs) (FunRef.sig (N := N) (.crate fn)).inputs)
    (h₂ : Ty.denote (Ty.argEnv σ targs cargs) (FunRef.sig (N := N) (.crate fn)).output =
      output.denote σ) : Prop :=
  ∀ (h : Heap) (xs : Env N σ inputs) (ms : List MVal) (v : output.value.denote σ),
    ofMs σ h inputs ms = some xs → DisjointLocs ms → (∀ m ∈ ms, ∀ ℓ ∈ m.locs, ℓ < h.length) →
    Ty.toValue (h₂ ▸ Fn.apply (FunRef.impl (N := N) (.crate fn) (Ty.argEnv σ targs cargs))
      (h₁ ▸ xs.toHList) : output.denote σ) = some v →
    ∃ m h', I.call fn targs cargs ms h = some (m, h') ∧ ofM σ h' output.value m = some v ∧
      h.length ≤ h'.length ∧
      (∀ ℓ, ℓ < h.length →
        (∀ i m', ms[i]? = some m' → (oracle fn (targs.map deepTy)).stores i = true → ℓ ∉ m'.locs) →
        h'.slot ℓ = h.slot ℓ) ∧
      (∀ ℓ ∈ m.locs, ℓ < h'.length ∧
        (ℓ < h.length → ∃ i m', ms[i]? = some m' ∧ (oracle fn (targs.map deepTy)).refers i = true ∧ ℓ ∈ m'.locs))

/-- A call to a function of the crate which meets its contract -/
theorem crateCall_ok {fn : F} {targs : List (Ty N)} {cargs : List CArg} {inputs : List (Ty N)}
    {output : Ty N} {h₁ h₂} (HC : CallOK I oracle fn targs cargs inputs output h₁ h₂)
    {ρ : Nat → Option Nat} {h : Heap} (hd : Dom ρ h) {ms : List MVal} {xs : Env N σ inputs}
    {rss : List (List Nat)} {v : output.value.denote σ} (n : Nat)
    (hms : ofMs σ h inputs ms = some xs) (hr : RootedL ρ rss ms) (hpd : pairwiseDisjoint rss = true)
    (hv : Ty.toValue (h₂ ▸ Fn.apply (FunRef.impl (N := N) (.crate fn) (Ty.argEnv σ targs cargs))
      (h₁ ▸ xs.toHList) : output.denote σ) = some v) :
    ∃ m h' ρ', I.call fn targs cargs ms h = some (m, h') ∧ ofM σ h' output.value m = some v ∧
      Rooted ρ' (argRoots (oracle fn (targs.map deepTy)).refers 0 rss ++ [n]) m ∧
      Step ρ h ρ' h' (argRoots (oracle fn (targs.map deepTy)).stores 0 rss) := by
  have halloc : ∀ m ∈ ms, ∀ ℓ ∈ m.locs, ℓ < h.length := by
    intro m hm ℓ hℓ
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
    obtain ⟨rs, _, hroot⟩ := hr.mem i m hi
    obtain ⟨r, _, hρ⟩ := hroot ℓ hℓ
    exact hd ℓ r hρ
  obtain ⟨m, h', hc, hval, hlen, hframe, hlocs⟩ := HC h xs ms v hms (hr.disjoint hpd) halloc hv
  refine ⟨m, h', fun ℓ => if ℓ < h.length then ρ ℓ else if ℓ < h'.length then some n else none,
    hc, hval, fun ℓ hℓ => ?_, ⟨hlen, fun ℓ hℓ => by simp [hℓ], fun ℓ r hρ => ?_, fun ℓ hℓ hn => ?_⟩⟩
  · obtain ⟨hlt, hold⟩ := hlocs ℓ hℓ
    by_cases hℓh : ℓ < h.length
    · obtain ⟨i, m', hi, href, hℓ'⟩ := hold hℓh
      obtain ⟨rs, hrs, hroot⟩ := hr.mem i m' hi
      obtain ⟨r, hr', hρ⟩ := hroot ℓ hℓ'
      exact ⟨r, List.mem_append.mpr (Or.inl (mem_argRoots 0 i hrs (by simpa using href) hr')),
        by simp [hℓh, hρ]⟩
    · exact ⟨n, by simp, by simp [hℓh, hlt]⟩
  · by_cases hℓh : ℓ < h.length
    · exact Nat.lt_of_lt_of_le hℓh hlen
    · simp only [hℓh, ite_false] at hρ
      split at hρ
      · assumption
      · contradiction
  · refine hframe ℓ hℓ fun i m' hi hmay hℓ' => ?_
    obtain ⟨rs, hrs, hroot⟩ := hr.mem i m' hi
    obtain ⟨r, hr', hρ⟩ := hroot ℓ hℓ'
    exact hn r (mem_argRoots 0 i hrs (by simpa using hmay) hr') hρ

end

/-! ## The structures held with their fields (phase M.5)

A structure held with its fields reads back to the value its constructor gives, which is in
canonical form (`Canon`): the constructors are (the law `CtorFn.elim_ctor`), and a projection
of such a value is one of its fields (`ProjFn.proj_elim`). -/

section
variable {N : Type} [TypeNames N] [TVars N] {σ : TyEnv}

theorem apply_curry {τ : Type} : ∀ (Δ : List Type) (g : HList Δ → τ) (xs : HList Δ),
    Fn.apply (HList.curry Δ g) xs = g xs
  | [], _, .nil => rfl
  | _ :: Δ, _, .cons _ xs => apply_curry Δ _ xs

theorem apply_map {τ τ' : Type} (f : τ → τ') :
    ∀ {Δ : List Type} (g : Fn Δ τ) (xs : HList Δ), Fn.apply (Fn.map f g) xs = f (Fn.apply g xs)
  | [], _, .nil => rfl
  | _ :: _, g, .cons x xs => apply_map f (g x) xs

theorem get_of_eq_some {α : Type u} (o : Option α) (a : α) (h : o = some a) (h' : o.isSome = true) :
    o.get h' = a := by subst h; rfl

omit [TVars N] in
/-- The eliminator of the instance on a value in canonical form -/
theorem Canon.elim {T : TypeRef N} [inst : ElimFn N T] {ρ : TyEnv} {x : TypeRef.denote T ρ} {v : Nat}
    {hv : v < (TypeRef.variants T).length} {fs : HList (Tys.denote ρ ((TypeRef.variants T).getD v []))}
    (h : Canon T ρ x v hv fs) {τ : Type} (A : Alts ((TypeRef.variants T).map (Tys.denote ρ)) τ) :
    inst.elim ρ x A = Fn.apply (Alts.getV ρ (TypeRef.variants T) v hv A) fs := by
  obtain ⟨hs, he⟩ := h
  have := he A
  rw [get_of_eq_some _ _ (inst.elim_canon ρ)] at this
  exact this

omit [TVars N] in
/-- A constructed value is in canonical form (the β-law of the constructor) -/
theorem Canon.ctor (T : TypeRef N) [el : ElimFn N T] (v : Nat) [ct : CtorFn N T v] (ρ : TyEnv)
    (hv : v < (TypeRef.variants T).length) (xs : HList (TypeNames.fieldTys T v ρ)) :
    Canon T ρ (Fn.apply (ct.ctor ρ) xs) v hv xs := by
  refine ⟨by rw [el.elim_canon]; rfl, fun A => ?_⟩
  rw [get_of_eq_some _ _ (el.elim_canon ρ)]
  show el.elim ρ (Fn.apply (ct.ctor ρ) xs) A = _
  rw [← ct.elim_ctor ρ hv A, apply_map]

omit [TVars N] in
/-- The alternative of a structure selecting a field, applied to the fields -/
theorem getV_structAlt (ρ : TyEnv) (V : List (List (Ty N))) (h1 : V.length = 1) (hv : 0 < V.length) (f : Nat)
    (fs : HList (Tys.denote ρ (V.getD 0 []))) :
    Fn.apply (Alts.getV ρ V 0 hv (Alts.structAlt ρ V h1 f)) fs = HList.getD f fs := by
  obtain ⟨Δ₀, rfl⟩ := List.length_eq_one_iff.mp h1
  simp only [Alts.getV]
  exact apply_curry _ _ fs

omit [TVars N] in
/-- The projection of a structure (one variant) in canonical form: its field -/
theorem Canon.proj {T : TypeRef N} [el : ElimFn N T] (f : Nat) [pj : ProjFn N T f] {ρ : TyEnv}
    {x : TypeRef.denote T ρ} (h1 : (TypeRef.variants T).length = 1) {hv : 0 < (TypeRef.variants T).length}
    {fs : HList (Tys.denote ρ ((TypeRef.variants T).getD 0 []))} (hc : Canon T ρ x 0 hv fs) :
    pj.proj ρ x = HList.getD f fs := by
  rw [pj.proj_elim ρ x h1, hc.elim]
  exact getV_structAlt ρ (TypeRef.variants T) h1 hv f fs

theorem HList.getD_cast {Δ Δ' : List Type} (e : Δ = Δ') (xs : HList Δ) (f : Nat) :
    HEq (HList.getD f (e ▸ xs)) (HList.getD f xs) := by
  subst e; rfl

/-- The field `f` of a list of memory values which read back -/
theorem ofMs_getElem (h : Heap) : ∀ {tys : List (Ty N)} {ms : List MVal} {ys : Env N σ tys},
    ofMs σ h tys ms = some ys → ∀ (f : Nat) (τ : Ty N), tys[f]? = some τ →
    ∃ (m : MVal) (y : τ.denote σ), ms[f]? = some m ∧ ofM σ h τ m = some y ∧
      HEq y (HList.getD f ys.toHList)
  | [], _, _, _, f, τ, hf => by simp at hf
  | _ :: _, [], _, hx, _, _, _ => by simp [ofMs] at hx
  | τ₀ :: tys, m :: ms, .cons y ys, hx, 0, τ, hf => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
    subst hf
    exact ⟨m, y, rfl, (ofMs_cons_inv h hx).1, HEq.rfl⟩
  | τ₀ :: tys, m :: ms, .cons y ys, hx, f + 1, τ, hf => by
    simp only [List.getElem?_cons_succ] at hf
    obtain ⟨m', y', hm', hy', he⟩ := ofMs_getElem h (ofMs_cons_inv h hx).2 f τ hf
    exact ⟨m', y', by simpa using hm', hy', he⟩

/-- The cells of a field are cells of the list -/
theorem locs_getElem {ms : List MVal} {f : Nat} {m : MVal} (hm : ms[f]? = some m) :
    ∀ ℓ ∈ m.locs, ℓ ∈ MVal.locsL ms :=
  fun _ hℓ => MVal.mem_locsL.mpr ⟨m, List.mem_of_getElem? hm, hℓ⟩

theorem MVal.fields?_some {m : MVal} {v : Nat} {ms : List MVal} (h : m.fields? = some (v, ms)) :
    (∃ (Δ : List Type) (β : Type) (mk : HList Δ → β), m = .struct v mk ms) ∧ MVal.locsL ms ≠ [] := by
  cases m <;> simp only [MVal.fields?] at h <;> try contradiction
  case struct Δ β v' mk ms' =>
    split at h
    · cases h
    · rename_i hl
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨Δ, β, mk, rfl⟩, by simpa using hl⟩

theorem MVal.fields?_none {m : MVal} (h : m.fields? = none) (hl : m.locs ≠ []) :
    ∀ {Δ : List Type} {β : Type} (v : Nat) (mk : HList Δ → β) (ms : List MVal), m ≠ .struct v mk ms := by
  intro Δ β v mk ms hm
  subst hm
  simp only [MVal.fields?] at h
  split at h
  · rename_i hl'
    exact hl (by simpa [MVal.locs] using hl')
  · cases h

theorem MVal.fields?_of_locs_nil {m : MVal} (h : m.locs = []) : m.fields? = none := by
  cases m <;> simp only [MVal.fields?]
  case struct Δ β v mk ms =>
    simp only [MVal.locs] at h
    simp [h]

omit [TVars N] in
theorem Env.ofHList_toHList : ∀ {Δ : List (Ty N)} (env : Env N σ Δ), Env.ofHList Δ env.toHList = env
  | [], .nil => rfl
  | _ :: _, .cons x env => by simp only [Env.toHList, Env.ofHList, Env.ofHList_toHList env]

theorem HList.cast_heq {Δ Δ' : List Type} (e : Δ = Δ') (xs : HList Δ) : HEq (e ▸ xs) xs := by
  subst e; rfl

/-- The alternative of a variant, over lists of types -/
def Alts.get {A : Type} : (L : List (List Type)) → (k : Nat) → k < L.length → Alts L A → Fn (L.getD k []) A
  | _ :: _, 0, _, (a, _) => a
  | _ :: L, k + 1, h, (_, as) => Alts.get L k (Nat.lt_of_succ_lt_succ h) as

theorem apply_heq {A : Type} {Δ Δ' : List Type} (h : Δ = Δ') {f : Fn Δ A} {f' : Fn Δ' A} (hf : HEq f f')
    {xs : HList Δ} {xs' : HList Δ'} (hx : HEq xs xs') : Fn.apply f xs = Fn.apply f' xs' := by
  subst h; cases hf; cases hx; rfl

omit [TVars N] in
theorem getD_map_tys (ρ : TyEnv) : ∀ (vs : List (List (Ty N))) (k : Nat),
    (vs.map (Tys.denote ρ)).getD k [] = Tys.denote ρ (vs.getD k [])
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: vs, k + 1 => getD_map_tys ρ vs k

omit [TVars N] in
theorem get_getV {A : Type} (ρ : TyEnv) : ∀ (vs : List (List (Ty N))) (k : Nat) (hk : k < (vs.map (Tys.denote ρ)).length)
    (hk' : k < vs.length) (E : Alts (vs.map (Tys.denote ρ)) A),
    HEq (Alts.get (vs.map (Tys.denote ρ)) k hk E) (Alts.getV ρ vs k hk' E)
  | _ :: _, 0, _, _, (_, _) => HEq.rfl
  | _ :: vs, k + 1, hk, hk', (_, as) => get_getV ρ vs k (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hk') as

theorem heq_eqRec_alts {L L' : List (List Type)} {A : Type} (h : L = L') (E : Alts L A) : HEq (h ▸ E) E := by
  subst h; rfl

theorem get_heq {A : Type} {L L' : List (List Type)} (h : L = L') (E : Alts L A) (E' : Alts L' A) (hE : HEq E E')
    (k : Nat) (hk : k < L.length) (hk' : k < L'.length) : HEq (Alts.get L k hk E) (Alts.get L' k hk' E') := by
  subst h; cases hE; rfl

omit [TVars N] in
/-- The alternatives of a `switch`, cast to those of the eliminator of the structure: the
alternative of a variant, on the same fields -/
theorem getV_cast {A : Type} {ρ : TyEnv} {shape vs : List (List (Ty N))}
    (hs : shape.map (Tys.denote σ) = vs.map (Tys.denote ρ)) (E : Alts (shape.map (Tys.denote σ)) A)
    (E' : Alts (vs.map (Tys.denote ρ)) A) (hE : HEq E' E) (k : Nat) (hk : k < vs.length)
    (hk₀ : k < shape.length) (fs : HList (Tys.denote ρ (vs.getD k [])))
    (xs : HList (Tys.denote σ (shape.getD k []))) (hx : HEq xs fs) :
    Fn.apply (Alts.getV ρ vs k hk E') fs = Fn.apply (Alts.getV σ shape k hk₀ E) xs := by
  have hT : Tys.denote σ (shape.getD k []) = Tys.denote ρ (vs.getD k []) := by
    rw [← getD_map_tys, ← getD_map_tys, hs]
  symm
  refine apply_heq hT ?_ hx
  refine (get_getV _ shape k (by simpa using hk₀) hk₀ _).symm.trans ?_
  refine (get_heq hs _ _ hE.symm k (by simpa using hk₀) (by simpa using hk)).trans ?_
  exact get_getV _ vs k (by simpa using hk) hk _

variable [DecidableEq N]

omit [TVars N] [TypeNames N] in
/-- The descriptors of the fields of a branch of a `switch` which passes the check of the
shapes: those of the variant -/
theorem zipWith_beq_getD (targs : List (Ty N)) (cargs : List CArg) :
    ∀ (shape vs : List (List (Ty N))), shape.length = vs.length →
    (List.zipWith (fun Δ Δφ => Tys.beq Δ (Δφ.map (subst targs cargs))) shape vs).all id = true →
    ∀ k, k < vs.length → shape.getD k [] = (vs.getD k []).map (subst targs cargs)
  | [], [], _, _, k, hk => by simp at hk
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | Δ :: shape, Δφ :: vs, _, h, 0, _ => by
    simp only [List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true, id] at h
    simpa using Tys.eq_of_beq h.1
  | Δ :: shape, Δφ :: vs, hl, h, k + 1, hk => by
    simp only [List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true] at h
    simpa using zipWith_beq_getD targs cargs shape vs (by simpa using hl) h.2 k (by simpa using hk)

omit [TVars N] in
theorem switchShape_getD {T : TypeRef N} {targs : List (Ty N)} {cargs : List CArg}
    {shape : List (List (Ty N))} (h : switchShape T targs cargs shape = true) (k : Nat)
    (hk : k < (TypeRef.variants T).length) :
    k < shape.length ∧ shape.getD k [] = ((TypeRef.variants T).getD k []).map (subst targs cargs) := by
  simp only [switchShape, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨by omega, zipWith_beq_getD targs cargs shape _ h.1 h.2 k hk⟩

omit [DecidableEq N] in
/-- The fields of a structure held with its fields, those of array type copied into it: they
read back to the values of the arguments of the constructor -/
theorem fieldVals_ok (h : Heap) : ∀ {tys : List (Ty N)} {ms : List MVal} {xs : Env N σ tys},
    ofMs σ h tys ms = some xs →
    ∃ ms', fieldVals σ h tys ms = some ms' ∧ ofMs σ h tys ms' = some xs ∧ fieldsByVal tys ms' = true
  | [], [], .nil, _ => ⟨[], rfl, by simp [ofMs], rfl⟩
  | [], _ :: _, _, hx => by simp [ofMs] at hx
  | _ :: _, [], _, hx => by simp [ofMs] at hx
  | τ :: tys, m :: ms, .cons x xs, hx => by
    obtain ⟨hx₁, hx₂⟩ := ofMs_cons_inv h hx
    obtain ⟨ms', hf, hv, hb⟩ := fieldVals_ok h hx₂
    by_cases ha : isArray τ = true
    · have hnr : (toM σ τ x).isVal = true := by
        cases τ <;> simp [isArray] at ha
        simp [toM, MVal.isVal]
      exact ⟨toM σ τ x :: ms', by simp [fieldVals, ha, hx₁, hf], by simp [ofMs, ofM_toM, hv],
        by simp [fieldsByVal, hnr, hb]⟩
    · exact ⟨m :: ms', by simp [fieldVals, ha, hf], by simp [ofMs, hx₁, hv],
        by simp [fieldsByVal, ha, hb]⟩

omit [TVars N] [TypeNames N] [DecidableEq N] in
/-- A field of array type of a structure held with its fields is held by value -/
theorem fieldsByVal_getElem : ∀ {tys : List (Ty N)} {ms : List MVal}, fieldsByVal tys ms = true →
    ∀ (f : Nat) (τ : Ty N) (m : MVal), tys[f]? = some τ → ms[f]? = some m → isArray τ = true →
    m.isVal = true
  | [], _, _, f, _, _, hf, _, _ => by simp at hf
  | _ :: _, [], _, f, _, _, _, hm, _ => by simp at hm
  | τ₀ :: tys, m₀ :: ms, hb, 0, τ, m, hf, hm, ha => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hf hm
    subst hf hm
    simp only [fieldsByVal, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hb
    simpa [ha] using hb.1
  | τ₀ :: tys, m₀ :: ms, hb, f + 1, τ, m, hf, hm, ha => by
    simp only [List.getElem?_cons_succ] at hf hm
    simp only [fieldsByVal, Bool.and_eq_true] at hb
    exact fieldsByVal_getElem hb.2 f τ m hf hm ha

omit [DecidableEq N] in
/-- The fields of a structure, from arguments each rooted at its roots, are rooted at the
roots of the structure: those of the fields whose type may refer to a cell, the arrays, which
are copied, apart -/
theorem fieldRoots_rooted (h : Heap) {ρ : Nat → Option Nat} : ∀ {fields : List (Ty N)}
    {ms ms' : List MVal} {xs : Env N σ fields} {rss : List (List Nat)},
    ofMs σ h fields ms = some xs → fieldVals σ h fields ms = some ms' → RootedL ρ rss ms →
    ∀ ℓ ∈ MVal.locsL ms', ∃ r ∈ fieldRoots fields rss, ρ ℓ = some r
  | [], [], _, _, _, _, hf, _, _, hℓ => by
    simp only [fieldVals, Option.some.injEq] at hf
    subst hf
    simp [MVal.locsL] at hℓ
  | [], _ :: _, _, _, _, hx, _, _, _, _ => by simp [ofMs] at hx
  | _ :: _, [], _, _, _, hx, _, _, _, _ => by simp [ofMs] at hx
  | τ :: fields, m :: ms, _, .cons x xs, [], _, _, hr, _, _ => by simp [RootedL] at hr
  | τ :: fields, m :: ms, ms', .cons x xs, rs :: rss, hx, hf, hr, ℓ, hℓ => by
    obtain ⟨hx₁, hx₂⟩ := ofMs_cons_inv h hx
    simp only [fieldVals] at hf
    obtain ⟨m', hm', hf⟩ := Option.bind_eq_some_iff.mp hf
    obtain ⟨ms'', hms'', hf⟩ := Option.map_eq_some_iff.mp hf
    subst hf
    simp only [MVal.locsL, List.mem_append] at hℓ
    simp only [fieldRoots, List.mem_append]
    rcases hℓ with hℓ | hℓ
    · by_cases ha : isArray τ = true
      · -- an array, copied: it refers to no cell
        simp only [ha, ite_true, hx₁, Option.map_some, Option.some.injEq] at hm'
        subst hm'
        rw [locs_toM] at hℓ
        simp at hℓ
      · simp only [ha, Bool.false_eq_true, ite_false, Option.some.injEq] at hm'
        subst hm'
        by_cases hv : viewShape τ
        · obtain ⟨r, hr', hρ⟩ := hr.1 ℓ hℓ
          exact ⟨r, Or.inl (by simpa [hv, ha] using hr'), hρ⟩
        · rw [locs_of_flat h τ m x (by simpa using hv) hx₁] at hℓ
          simp at hℓ
    · obtain ⟨r, hr', hρ⟩ := fieldRoots_rooted h hx₂ hms'' hr.2 ℓ hℓ
      exact ⟨r, Or.inr hr', hρ⟩

/-- A structure built by its constructor from fields which read back, with their memory
values: it reads back to the constructed value -/
theorem ofM_struct_ctor (h : Heap) (T : TypeRef N) [el : ElimFn N T] (v : Nat) [ct : CtorFn N T v]
    (targs : List (Ty N)) (cargs : List CArg) {fields : List (Ty N)}
    (hf : Tys.denote σ fields = TypeNames.fieldTys T v (Ty.argEnv σ targs cargs))
    (hsh : ctorShape T v targs cargs fields = true) {ms : List MVal} {xs : Env N σ fields}
    (hxs : ofMs σ h fields ms = some xs) (hbv : fieldsByVal fields ms = true) :
    ofM σ h (.adt T targs cargs) (.struct v (fun (ys : HList (Tys.denote σ fields)) =>
        Fn.apply (ct.ctor (Ty.argEnv σ targs cargs)) (hf ▸ ys)) ms) =
      some (Fn.apply (ct.ctor (Ty.argEnv σ targs cargs)) (hf ▸ xs.toHList)) := by
  simp only [ctorShape, Bool.and_eq_true, decide_eq_true_eq] at hsh
  obtain ⟨hv, hfields⟩ := hsh
  have hfields := Tys.eq_of_beq hfields
  subst hfields
  simp only [ofM, hbv, ↓reduceIte, hxs, Option.bind_some]
  exact structOf_of_canon hf hv (fun fs => Fn.apply (ct.ctor (Ty.argEnv σ targs cargs)) fs) xs.toHList
    (Canon.ctor T v _ hv _)

/-- The projection of a structure held with its fields: the memory value of the field reads
back to the projection of the value -/
theorem ofM_struct_proj (h : Heap) (T : TypeRef N) [el : ElimFn N T] (f : Nat) [pj : ProjFn N T f]
    (targs : List (Ty N)) (cargs : List CArg) (τ : Ty N)
    (hp : (TypeNames.fieldTys T 0 (Ty.argEnv σ targs cargs)).getD f Unit = τ.denote σ)
    (hsh : projShape T f targs cargs τ = true) {Δ : List Type} {β : Type} {v : Nat} {mk : HList Δ → β}
    {ms : List MVal} {x : (Ty.adt T targs cargs).denote σ}
    (hx : ofM σ h (.adt T targs cargs) (.struct v mk ms) = some x) :
    ∃ m, ms[f]? = some m ∧ ofM σ h τ m = some (hp ▸ pj.proj (Ty.argEnv σ targs cargs) x) ∧
      (isArray τ = true → m.locs = []) := by
  simp only [ofM] at hx
  split at hx
  swap
  · cases hx
  rename_i hbv
  cases hys : ofMs σ h (((TypeRef.variants T).getD v []).map (subst targs cargs)) ms with
  | none => simp [hys] at hx
  | some ys =>
    simp only [hys, Option.bind_some] at hx
    obtain ⟨hΔ, hv, hc⟩ := structOf_some hx
    -- the structure has one variant, and the descriptor is the one of its field
    unfold projShape at hsh
    split at hsh
    · rename_i Δ₀ hvar
      split at hsh
      · rename_i φ hφ
        have hτ := Ty.eq_of_beq hsh
        subst hτ
        have h1 : (TypeRef.variants T).length = 1 := by rw [hvar]; rfl
        have hv0 : v = 0 := by rw [h1] at hv; omega
        subst hv0
        have hty : (((TypeRef.variants T).getD 0 []).map (subst targs cargs))[f]? =
            some (subst targs cargs φ) := by rw [hvar]; simp [hφ]
        obtain ⟨m, y, hm, hy, he⟩ := ofMs_getElem h hys f (subst targs cargs φ) hty
        refine ⟨m, hm, ?_, fun ha => locs_of_isVal (fieldsByVal_getElem hbv f _ m hty hm ha)⟩
        rw [hy, Canon.proj f h1 hc]
        have key : ∀ {A B : Type} (e : A = B) (z : A), HEq z (e ▸ z) := by
          intro A B e z; subst e; rfl
        exact congrArg some (eq_of_heq (he.trans ((HList.getD_cast hΔ ys.toHList f).symm.trans (key hp _))))
      · cases hsh
    · cases hsh

end

/-! ## Expressions -/

section
variable {N F G : Type} [TypeNames N] [TVars N] [FunNames F N] [GlobalNames G N] [DecidableEq N] {σ : TyEnv}
  (I : Impl N F) (oracle : F → List Bool → Summary)

/-- The outcome of the evaluation of an expression of value `x`, from a heap `h` and its
ownership map: a memory value which reads back to `x`, rooted at `rs`, after a step which
stores into `S`, away from the roots `held` -/
def EvalOK (ρ : Nat → Option Nat) (h : Heap) (τ : Ty N) (x : τ.denote σ) (rs S held : List Nat)
    (res : Option (MVal × Heap)) : Prop :=
  ∃ m h' ρ', res = some (m, h') ∧ ofM σ h' τ m = some x ∧ Rooted ρ' rs m ∧ Step ρ h ρ' h' S ∧
    ∀ r ∈ S, r ∉ held

omit [TVars N] [DecidableEq N] in
theorem headVar?_eq {Γ : List (Ty N)} {τ : Ty N} {tys : List (Ty N)} (e : IExpr N F G σ Γ τ)
    (es : IExprs N F G σ Γ tys) {j : Nat} (h : (IExprs.cons e es).headVar? = some j) :
    ∃ v : Var N Γ τ, e = .var v ∧ v.toNat = j := by
  cases e <;> simp [IExprs.headVar?, IExpr.var?] at h
  exact ⟨_, rfl, h⟩

omit [TVars N] [TypeNames N] in
theorem arrayShape_eq {targs : List (Ty N)} {cargs : List CArg} {inputs : List (Ty N)}
    (h : arrayShape targs cargs inputs = true) :
    ∃ τ k, targs = [τ] ∧ cargs = [k] ∧ inputs = [.array τ k] := by
  unfold arrayShape at h
  split at h
  · rename_i τ k τ' k'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hb, rfl⟩ := h
    rw [Ty.eq_of_beq hb]
    exact ⟨τ, k', rfl, rfl, rfl⟩
  · contradiction

/-- A check which adds no store -/
local macro "own_same " ho:ident : tactic =>
  `(tactic| (cases OM.pure_ok $ho; exact ⟨fun x hx => hx, fun x hx => Or.inl hx⟩))

/-- The stores of a call: those of its arguments, and stores away from the held roots -/
theorem ownCall_stored {Γ : List (Ty N)} {inputs : List (Ty N)} {ctx : List VInfo} {held : List Nat}
    {fallible : Bool} {f : FunRef F} {targs : List (Ty N)} {cargs : List CArg} {output : Ty N}
    {args : IExprs N F G σ Γ inputs} {rss : List (List Nat)} {S : List Nat} {n : Nat} {r : Res}
    (ho : ownCall oracle ctx held fallible f targs cargs output args rss S n = .ok r) :
    (∀ x ∈ S, x ∈ r.stored) ∧ (∀ x ∈ r.stored, x ∈ S ∨ x ∉ held) := by
  have hstore : ∀ {St : List Nat}, inter St held = false →
      (∀ x ∈ S, x ∈ S ++ St) ∧ (∀ x ∈ S ++ St, x ∈ S ∨ x ∉ held) := fun hheld =>
    ⟨fun x hx => List.mem_append_left _ hx, fun x hx =>
      (List.mem_append.mp hx).elim Or.inl fun hx' => Or.inr (inter_false hheld x hx')⟩
  unfold ownCall at ho
  split at ho
  · -- a function of the crate
    split at ho
    · cases ho
    · dsimp only at ho
      split at ho
      · cases ho
      · rename_i hheld
        cases OM.pure_ok ho
        exact hstore (by simpa using hheld)
  · split at ho
    -- `arrayToSlice`, `arrayIntoIter`
    iterate 2
      split at ho
      · cases ho
      · split at ho
        · obtain ⟨i, _, ho⟩ := OM.bind_ok ho
          split at ho
          · own_same ho
          · own_same ho
        · own_same ho
    -- `sliceIter`, `sliceIntoIter`, `sliceIterNext`, `sliceIndexRange`
    iterate 4
      split at ho
      · cases ho
      · split at ho
        · cases ho
        · own_same ho
    -- `sliceUpdate`, `vecPush`
    iterate 2
      split at ho
      · cases ho
      · split at ho
        · cases ho
        · rename_i hheld
          split at ho
          · cases ho
          · cases OM.pure_ok ho
            exact hstore (by simpa using hheld)
    -- `vecNew`, `lift`
    iterate 2
      split at ho
      · cases ho
      · own_same ho
    -- `sliceIndex`, `vecIndex`
    iterate 2
      split at ho
      · own_same ho
      · split at ho
        · cases ho
        · own_same ho
    · split at ho
      · cases ho
      · own_same ho

omit [TVars N] [TypeNames N] in
theorem primShape_arrayToSlice {targs : List (Ty N)} {cargs : List CArg} {inputs : List (Ty N)}
    {output : Ty N} (h : primShape .arrayToSlice targs cargs inputs output = true) :
    ∃ τ k, targs = [τ] ∧ cargs = [k] ∧ inputs = [.array τ k] ∧ output = .slice τ := by
  unfold primShape at h
  split at h <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true] at h
    obtain ⟨τ', k, ht, hc, hi⟩ := arrayShape_eq h.1
    cases ht
    exact ⟨_, _, rfl, hc, hi, isSliceOf_eq h.2⟩

omit [TVars N] [TypeNames N] in
theorem primShape_vecNew {targs : List (Ty N)} {cargs : List CArg} {inputs : List (Ty N)}
    {output : Ty N} (h : primShape .vecNew targs cargs inputs output = true) :
    ∃ τ, targs = [τ] ∧ cargs = [] ∧ inputs = [] ∧ output = .adt (.builtin .vec) [τ] [] := by
  unfold primShape at h
  split at h <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨_, rfl, h.2, h.1.1, isVecOf_eq h.1.2⟩

variable (HC : ∀ (fn : F) (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N))
    (output : Ty N) h₁ h₂, CallOK (σ := σ) I oracle fn targs cargs inputs output h₁ h₂)

include HC in
/-- A call in an expression (a function whose result is not a `Result`), from the memory
values of its arguments: a function of the crate, `arrayToSlice` and `Vec::new`, which make a
view, or a function of the model -/
theorem callPure_ok {Γ : List (Ty N)} {inputs : List (Ty N)} (args : IExprs N F G σ Γ inputs)
    (f : FunRef F) (targs : List (Ty N)) (cargs : List CArg) (output : Ty N)
    (h₁ : Tys.denote σ inputs = Tys.denote (Ty.argEnv σ targs cargs) (FunRef.sig (N := N) f).inputs)
    (h₂ : Ty.denote (Ty.argEnv σ targs cargs) (FunRef.sig (N := N) f).output = output.denote σ)
    (hres : output.isResult = false)
    {ctx : List VInfo} {held S : List Nat} {n : Nat} {rss : List (List Nat)} {r : Res}
    (ho : ownCall oracle ctx held false f targs cargs output args rss S n = .ok r)
    {ρ : Nat → Option Nat} {env : Env N σ Γ} {me : List MVal} {h : Heap} {ms : List MVal}
    (hinv : Inv ρ h env ctx me) (hd : Dom ρ h)
    (hms : ofMs σ h inputs ms = some (args.denote env)) (hroot : RootedL ρ rss ms) :
    ∃ m h' ρ',
      callM I σ f targs cargs inputs (args.headVar?.bind (me[·]?)) ms h
          ((ofMs σ h inputs ms).map fun xs =>
            (toM σ output (h₂ ▸ Fn.apply (FunRef.impl (N := N) f (Ty.argEnv σ targs cargs))
              (h₁ ▸ xs.toHList)), h)) = some (m, h') ∧
      ofM σ h' output m = some (h₂ ▸ Fn.apply (FunRef.impl (N := N) f (Ty.argEnv σ targs cargs))
        (h₁ ▸ (args.denote env).toHList)) ∧
      Rooted ρ' r.roots m ∧ Step ρ h ρ' h' r.stored := by
  cases f with
  | crate fn =>
    simp only [callM]
    unfold ownCall at ho
    dsimp only at ho
    split at ho
    · cases ho
    · rename_i hpd
      split at ho
      · cases ho
      · cases OM.pure_ok ho
        obtain ⟨y, hy, hty⟩ := Ty.exists_value hres
          (h₂ ▸ Fn.apply (FunRef.impl (N := N) (.crate fn) (Ty.argEnv σ targs cargs))
            (h₁ ▸ (args.denote env).toHList) : output.denote σ)
        obtain ⟨m, h', ρ', hc, hv, hr, hs⟩ := crateCall_ok I oracle
          (HC fn targs cargs inputs output h₁ h₂) hd n hms hroot (by simpa using hpd) hty
        exact ⟨m, h', ρ', hc, by rw [← hy]; exact ofM_ofValue h' hres hv, hr,
          hs.mono (fun x hx => List.mem_append_right _ hx)⟩
  | prim p =>
    simp only [callM]
    cases hpm : primM σ p targs inputs (args.headVar?.bind (me[·]?)) ms h with
    | none =>
      -- the function of the model, its value held by value
      exact ⟨toM σ output _, h, ρ, by simp [hms], ofM_toM σ h output _,
        Rooted.of_locs_nil (locs_toM σ output _), Step.refl hd _⟩
    | some res =>
      simp only [Option.getD_some]
      unfold primM at hpm
      split at hpm
      · -- `arrayToSlice` on an array variable: the view of its cell
        rename_i τ₀ k₀ ℓ hent
        cases hpm
        unfold ownCall at ho
        dsimp only at ho
        split at ho
        · cases ho
        · rename_i hsh
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hsh
          obtain ⟨τ, k, rfl, rfl, hin, rfl⟩ := primShape_arrayToSlice hsh.1
          cases hin
          cases args with
          | cons e es =>
            cases es with
            | nil =>
              obtain ⟨j, hj, hmj⟩ := Option.bind_eq_some_iff.mp hent
              obtain ⟨v, rfl, rfl⟩ := headVar?_eq e .nil hj
              simp only [IExprs.headVar?, IExpr.var?] at ho
              obtain ⟨i, hi, ho⟩ := OM.bind_ok ho
              obtain ⟨hci, hk⟩ := lookupO_ok hi
              obtain ⟨m, hm, hv, hr, ha⟩ := hinv.lookup v hci hk
              rw [hmj] at hm
              cases hm
              have hia : i.isArr = true := ha.mpr ⟨ℓ, rfl⟩
              simp only [hia, ite_true] at ho
              cases OM.pure_ok ho
              simp only [ofM] at hv
              refine ⟨_, h, ρ, rfl, ?_, fun ℓ' hℓ' => hr ℓ' (by simpa [MVal.locs] using hℓ'),
                Step.refl hd _⟩
              simp only [ofM, IExprs.denote, IExpr.denote, Env.toHList]
              rw [readSlice_of_seg (readArray_val hv) (by simp; scalar_tac)]
              rfl
      · -- `arrayToSlice` on an array held by value: the view of a temporary cell
        rename_i τ₀ k₀ m₀ hnot
        unfold ownCall at ho
        dsimp only at ho
        split at ho
        · cases ho
        · rename_i hsh
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hsh
          obtain ⟨τ, k, rfl, rfl, hin, rfl⟩ := primShape_arrayToSlice hsh.1
          cases hin
          -- the check gives the view a fresh root: the argument is not an array variable
          have hr : r = ⟨[n], S, n + 1⟩ := by
            cases hj : args.headVar? with
            | none => simp only [hj] at ho; exact (OM.pure_ok ho).symm
            | some j =>
              simp only [hj] at ho
              obtain ⟨i, hi, ho⟩ := OM.bind_ok ho
              by_cases hia : i.isArr = true
              · exfalso
                obtain ⟨hci, hk⟩ := lookupO_ok hi
                cases args with
                | cons e es =>
                  obtain ⟨v, rfl, rfl⟩ := headVar?_eq e es hj
                  obtain ⟨m, hm, _, _, ha⟩ := hinv.lookup v hci hk
                  obtain ⟨ℓ, rfl⟩ := ha.mp hia
                  exact hnot ℓ (by simp [IExprs.headVar?, IExpr.var?, hm])
              · simp only [hia, Bool.false_eq_true, ite_false] at ho
                exact (OM.pure_ok ho).symm
          subst hr
          generalize hxs : args.denote env = xs at hms
          cases xs with
          | cons a xs =>
            cases xs with
            | nil =>
              obtain ⟨hma, -⟩ := ofMs_cons_inv h hms
              cases hpm
              refine ⟨.view h.length 0 a.val.length, h.alloc ⟨τ₀.denote σ, a.val⟩,
                fun ℓ => if ℓ = h.length then some n else ρ ℓ, by rw [hma]; rfl, ?_, ?_,
                Step.alloc hd _ n _⟩
              · simp only [ofM, Env.toHList]
                rw [readSlice_alloc h a.val (by simp; scalar_tac)]
                rfl
              · intro ℓ hℓ
                simp only [MVal.locs, List.mem_singleton] at hℓ
                subst hℓ
                exact ⟨n, by simp, by simp⟩
      -- the primitives of the statements are refused in an expression
      iterate 8 simp [ownCall] at ho
      · -- `Vec::new`: an empty cell
        cases hpm
        unfold ownCall at ho
        dsimp only at ho
        split at ho
        · cases ho
        · rename_i hsh
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hsh
          obtain ⟨τ, rfl, rfl, rfl, rfl⟩ := primShape_vecNew hsh.1
          cases OM.pure_ok ho
          cases args
          by_cases hdeep : deepTy τ = true
          · -- the elements hold views: an empty cell of memory values
            refine ⟨.deep (.vec h.length 0 0) [], h.allocN [],
              fun ℓ => if ℓ = h.length then some n else ρ ℓ, by simp [hdeep], ?_, ?_,
              Step.allocN hd _ n _⟩
            · have hseg : (h.allocN []).segN h.length 0 0 [] = some [] := by
                simpa using Heap.segN_of_nest (Heap.nest_allocN_self h []) (off := 0) (len := 0)
                  (inner := []) (by simp) (by simp) (by simp [MVal.locsL])
              rw [ofM_deep_vec_of hseg (xs := []) (by simp [ofML]) (by simp)]
              simp only [IExprs.denote, Env.toHList]
              rfl
            · intro ℓ hℓ
              simp only [MVal.locs, List.append_nil, List.mem_singleton] at hℓ
              subst hℓ
              exact ⟨n, by simp, by simp⟩
          · refine ⟨.vec h.length 0 0, h.alloc ⟨τ.denote σ, []⟩,
              fun ℓ => if ℓ = h.length then some n else ρ ℓ, by simp [hdeep], ?_, ?_,
              Step.alloc hd _ n _⟩
            · simp only [ofM, TypeRef.isVec, ite_true, List.headD_cons]
              have hnew := readSlice_alloc h ([] : List (τ.denote σ)) (by simp)
              simp only [List.length_nil] at hnew
              rw [hnew]
              simp only [Option.bind_some, IExprs.denote, Env.toHList]
              rw [castTo_self]
              rfl
            · intro ℓ hℓ
              simp only [MVal.locs, List.mem_singleton] at hℓ
              subst hℓ
              exact ⟨n, by simp, by simp⟩
      -- `lift` is refused in an expression
      · simp [ownCall] at ho
      -- the element of a slice or of a vector of memory values, `push` on one: statements
      iterate 2
        split at hpm
        · rename_i hdeep
          unfold ownCall at ho
          dsimp only at ho
          simp only [hdeep, Bool.not_true, Bool.false_eq_true, ite_false, Bool.not_false,
            Bool.or_true, ite_true] at ho
          cases ho
        · cases hpm
      iterate 2 simp [ownCall] at ho
      · cases hpm

omit [DecidableEq N] in
/-- The value of a flat operation: held by value, after the steps of its operands -/
theorem EvalOK.val {ρ ρ' : Nat → Option Nat} {h h' : Heap} {τ : Ty N} (x : τ.denote σ) {S held : List Nat}
    {res : Option (MVal × Heap)} (hres : res = some (.val x, h')) (hs : Step ρ h ρ' h' S)
    (hh : ∀ r ∈ S, r ∉ held) : EvalOK ρ h τ x [] S held res :=
  ⟨.val x, h', ρ', hres, ofM_val_self σ h' τ x, Rooted.of_locs_nil rfl, hs, hh⟩

theorem decide_not' {P : Prop} (d : Decidable P) :
    (!@decide P d) = @decide (¬ P) (@instDecidableNot P d) := by
  cases d <;> rfl

theorem mem_append_not {S₁ S₂ held : List Nat} (h₁ : ∀ r ∈ S₁, r ∉ held) (h₂ : ∀ r ∈ S₂, r ∉ held) :
    ∀ r ∈ S₁ ++ S₂, r ∉ held :=
  fun r hr => (List.mem_append.mp hr).elim (h₁ r) (h₂ r)

set_option linter.unusedSectionVars false in
include HC in
mutual
  /-- The evaluation of an expression which passes the check, on environments which agree -/
  theorem evalM_ok {Γ : List (Ty N)} : ∀ {τ : Ty N} (e : IExpr N F G σ Γ τ) {ctx : List VInfo}
      {held : List Nat} {n : Nat} {r : Res}, ownExpr oracle ctx held n e = .ok r →
      ∀ {ρ : Nat → Option Nat} {env : Env N σ Γ} {me : List MVal} {h : Heap},
      Inv ρ h env ctx me → Dom ρ h →
      EvalOK ρ h τ (e.denote env) r.roots r.stored held (e.evalM I me h)
    | τ, .var v, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      obtain ⟨i, hi, ho⟩ := OM.bind_ok ho
      obtain ⟨hci, hk⟩ := lookupO_ok hi
      cases OM.pure_ok ho
      obtain ⟨m, hm, hv, hr, ha⟩ := hinv.lookup v hci hk
      simp only [IExpr.evalM, hm, Option.bind_some, IExpr.denote]
      by_cases hia : i.isArr = true
      · -- an array variable: a copy of the array
        obtain ⟨ℓ, rfl⟩ := ha.mp hia
        exact ⟨toM σ τ (v.get env), h, ρ, by simp [hv], ofM_toM σ h τ _,
          Rooted.of_locs_nil (locs_toM σ τ _), Step.refl hd _, by simp⟩
      · have hnr : ∀ ℓ, m ≠ .ref ℓ := fun ℓ hℓ => hia (ha.mpr ⟨ℓ, hℓ⟩)
        refine ⟨m, h, ρ, ?_, hv, by simpa [hia] using hr, Step.refl hd _, by simp⟩
        cases m <;> first | rfl | exact absurd rfl (hnr _)
    | _, .appVar (α := α) (β := β) f a, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      obtain ⟨ra, hra, ho⟩ := OM.bind_ok ho
      obtain ⟨i, hi, ho⟩ := OM.bind_ok ho
      obtain ⟨hci, hk⟩ := lookupO_ok hi
      obtain ⟨ma, h₁, ρ₁, hea, hva, hra', hs₁, hh₁⟩ := evalM_ok a hra hinv hd
      obtain ⟨mf, hmf, hvf, hrf, _⟩ := (Inv.step hd hs₁ hinv).lookup f hci hk
      simp only [IExpr.evalM, hea, Option.bind_some, hmf, IExpr.denote]
      split at ho
      · -- a closure held by value
        rename_i hflat
        cases OM.pure_ok ho
        have hflat' : mf.locs = [] ∨ (β.isSlice || β.isVec) = false := by
          simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hflat
          rcases hflat with he | hb
          · exact Or.inl (by rw [he] at hrf; exact hrf.locs_nil)
          · exact Or.inr hb
        exact ⟨toM σ β _, h₁, ρ₁, applyM_flat hvf hva hflat', ofM_toM σ h₁ β _,
          Rooted.of_locs_nil (locs_toM σ β _), hs₁, hh₁⟩
      · split at ho
        · cases ho
        · rename_i hshape
          split at ho
          · cases ho
          · rename_i hheld
            replace ho := OM.else_ok ho
            obtain ⟨hali, ho⟩ := ho
            cases OM.pure_ok ho
            obtain ⟨m, h₂, hap, hv, hr, hs₂⟩ :=
              applyM_store hs₁.dom hvf hrf hva hra' (fun hdeep => by simpa [hdeep] using hali)
                (by simpa using hshape)
            exact ⟨m, h₂, ρ₁, hap, hv, hr, hs₁.trans hs₂,
              mem_append_not hh₁ (inter_false (by simpa using hheld))⟩
    | _, .uscalarLit ty k hk, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      cases OM.pure_ok ho
      exact EvalOK.val (τ := .scalar (.u ty)) _ (by simp [IExpr.evalM, IExpr.denote]) (Step.refl hd _)
        (by simp)
    | _, .iscalarLit ty k hk, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      cases OM.pure_ok ho
      exact EvalOK.val (τ := .scalar (.i ty)) _ (by simp [IExpr.evalM, IExpr.denote]) (Step.refl hd _)
        (by simp)
    | _, .boolLit b, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      cases OM.pure_ok ho
      exact EvalOK.val (τ := .bool) _ (by simp [IExpr.evalM, IExpr.denote]) (Step.refl hd _) (by simp)
    | _, .unitLit, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      cases OM.pure_ok ho
      exact EvalOK.val (τ := .unit) _ (by simp [IExpr.evalM, IExpr.denote]) (Step.refl hd _) (by simp)
    | _, .scalarBitop op ty a b, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      obtain ⟨ra, hra, ho⟩ := OM.bind_ok ho
      obtain ⟨rb, hrb, ho⟩ := OM.bind_ok ho
      cases OM.pure_ok ho
      obtain ⟨ma, h₁, ρ₁, hea, hva, _, hs₁, hh₁⟩ := evalM_ok a hra hinv hd
      obtain ⟨mb, h₂, ρ₂, heb, hvb, _, hs₂, hh₂⟩ := evalM_ok b hrb (Inv.step hd hs₁ hinv) hs₁.dom
      exact EvalOK.val (τ := .scalar ty) _ (by simp [IExpr.evalM, hea, hva, heb, hvb, IExpr.denote])
        (hs₁.trans hs₂) (mem_append_not hh₁ hh₂)
    | _, .bitNot ty a, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      obtain ⟨ra, hra, ho⟩ := OM.bind_ok ho
      cases OM.pure_ok ho
      obtain ⟨ma, h₁, ρ₁, hea, hva, _, hs₁, hh₁⟩ := evalM_ok a hra hinv hd
      exact EvalOK.val (τ := .scalar ty) _ (by simp [IExpr.evalM, hea, hva, IExpr.denote]) hs₁ hh₁
    | _, .cast src tgt a, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      obtain ⟨ra, hra, ho⟩ := OM.bind_ok ho
      cases OM.pure_ok ho
      obtain ⟨ma, h₁, ρ₁, hea, hva, _, hs₁, hh₁⟩ := evalM_ok a hra hinv hd
      exact EvalOK.val (τ := .scalar tgt) _ (by simp [IExpr.evalM, hea, hva, IExpr.denote]) hs₁ hh₁
    | _, .castFromBool tgt a, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      obtain ⟨ra, hra, ho⟩ := OM.bind_ok ho
      cases OM.pure_ok ho
      obtain ⟨ma, h₁, ρ₁, hea, hva, _, hs₁, hh₁⟩ := evalM_ok a hra hinv hd
      exact EvalOK.val (τ := .scalar tgt) _ (by simp [IExpr.evalM, hea, hva, IExpr.denote]) hs₁ hh₁
    | _, .boolBinop op a b, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      obtain ⟨ra, hra, ho⟩ := OM.bind_ok ho
      obtain ⟨rb, hrb, ho⟩ := OM.bind_ok ho
      cases OM.pure_ok ho
      obtain ⟨ma, h₁, ρ₁, hea, hva, _, hs₁, hh₁⟩ := evalM_ok a hra hinv hd
      obtain ⟨mb, h₂, ρ₂, heb, hvb, _, hs₂, hh₂⟩ := evalM_ok b hrb (Inv.step hd hs₁ hinv) hs₁.dom
      exact EvalOK.val (τ := .bool) _ (by simp [IExpr.evalM, hea, hva, heb, hvb, IExpr.denote])
        (hs₁.trans hs₂) (mem_append_not hh₁ hh₂)
    | _, .boolNot a, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      obtain ⟨ra, hra, ho⟩ := OM.bind_ok ho
      cases OM.pure_ok ho
      obtain ⟨ma, h₁, ρ₁, hea, hva, _, hs₁, hh₁⟩ := evalM_ok a hra hinv hd
      exact EvalOK.val (τ := .bool) _ (by simp [IExpr.evalM, hea, hva, IExpr.denote]) hs₁ hh₁
    | _, .bne (inst := inst) a b, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      obtain ⟨ra, hra, ho⟩ := OM.bind_ok ho
      obtain ⟨rb, hrb, ho⟩ := OM.bind_ok ho
      cases OM.pure_ok ho
      obtain ⟨ma, h₁, ρ₁, hea, hva, _, hs₁, hh₁⟩ := evalM_ok a hra hinv hd
      obtain ⟨mb, h₂, ρ₂, heb, hvb, _, hs₂, hh₂⟩ := evalM_ok b hrb (Inv.step hd hs₁ hinv) hs₁.dom
      exact EvalOK.val (τ := .bool) _ (by simp [IExpr.evalM, hea, hva, heb, hvb, IExpr.denote])
        (hs₁.trans hs₂) (mem_append_not hh₁ hh₂)
    | _, .decide c, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      obtain ⟨h₁, ρ₁, hec, hs₁, hh₁⟩ := condM_ok c ho hinv hd
      have hden : (IExpr.decide c).denote env = @decide (c.denote env).prop (c.denote env).dec := by
        simp only [IExpr.denote]
      have hev : (IExpr.decide c).evalM I me h =
          some (.val (@decide (c.denote env).prop (c.denote env).dec), h₁) := by
        simp only [IExpr.evalM, hec, Option.map_some]
      rw [hden]
      exact ⟨_, h₁, ρ₁, hev, ofM_val_self σ h₁ (.bool : Ty N) _, Rooted.of_locs_nil rfl, hs₁, hh₁⟩
    | _, .ite c t e, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      obtain ⟨rc, hrc, ho⟩ := OM.bind_ok ho
      obtain ⟨rt, hrt, ho⟩ := OM.bind_ok ho
      obtain ⟨re, hre, ho⟩ := OM.bind_ok ho
      cases OM.pure_ok ho
      obtain ⟨h₁, ρ₁, hec, hs₁, hh₁⟩ := condM_ok c hrc hinv hd
      have hinv₁ := Inv.step hd hs₁ hinv
      simp only [IExpr.evalM, hec, Option.bind_some, IExpr.denote]
      by_cases hp : (c.denote env).prop
      · obtain ⟨m, h₂, ρ₂, he, hv, hr, hs₂, hh₂⟩ := evalM_ok t hrt hinv₁ hs₁.dom
        rw [@decide_eq_true _ (c.denote env).dec hp, @ite_eq_left _ (c.denote env).dec hp]
        exact ⟨m, h₂, ρ₂, by simpa using he, hv, hr.mono (fun x hx => List.mem_append_left _ hx),
          (hs₁.trans hs₂).mono (fun x hx => by
            simp only [List.mem_append] at hx ⊢
            rcases hx with hx | hx
            · exact Or.inl hx
            · exact Or.inr (Or.inl hx)),
          mem_append_not hh₁ (fun x hx => by
            -- the stores of the other branch are away from the held roots too
            have := (evalM_ok e hre hinv₁ hs₁.dom).choose_spec.choose_spec.choose_spec.2.2.2.2
            rcases List.mem_append.mp hx with hx | hx
            · exact hh₂ x hx
            · exact this x hx)⟩
      · obtain ⟨m, h₂, ρ₂, he, hv, hr, hs₂, hh₂⟩ := evalM_ok e hre hinv₁ hs₁.dom
        rw [@decide_eq_false _ (c.denote env).dec hp, @ite_eq_right _ (c.denote env).dec hp]
        exact ⟨m, h₂, ρ₂, by simpa using he, hv, hr.mono (fun x hx => List.mem_append_right _ hx),
          (hs₁.trans hs₂).mono (fun x hx => by
            simp only [List.mem_append] at hx ⊢
            rcases hx with hx | hx
            · exact Or.inl hx
            · exact Or.inr (Or.inr hx)),
          mem_append_not hh₁ (fun x hx => by
            have := (evalM_ok t hrt hinv₁ hs₁.dom).choose_spec.choose_spec.choose_spec.2.2.2.2
            rcases List.mem_append.mp hx with hx | hx
            · exact this x hx
            · exact hh₂ x hx)⟩
    | _, .tuple es, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      obtain ⟨r', hr', ho⟩ := OM.bind_ok ho
      cases OM.pure_ok ho
      obtain ⟨ms, h', ρ', he, hv, hr, hs, hh⟩ := evalMs_ok es hr' hinv hd
      exact ⟨MVal.tuple ms, h', ρ', by simp [IExpr.evalM, he], by
        rw [ofM]; simpa [IExpr.denote] using ofMT_tuple h' hv, hr.tuple, hs, hh⟩
    | _, .array τ k hk es, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      obtain ⟨r', hr', ho⟩ := OM.bind_ok ho
      cases OM.pure_ok ho
      obtain ⟨ms, h', ρ', he, hv, hr, hs, hh⟩ := evalMs_ok es hr' hinv hd
      exact EvalOK.val (τ := .array τ (.lit k hk)) _ (by simp [IExpr.evalM, he, hv, IExpr.denote]) hs hh
    | _, .ctor (T := T) (v := v) (elim := el) (inst := inst) targs cargs fields hf args, ctx, held, n, r,
        ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      obtain ⟨r', hr', ho⟩ := OM.bind_ok ho
      obtain ⟨ms₀, h', ρ', he, hv₀, hr, hs, hh⟩ := evalMs_ok args hr' hinv hd
      -- the fields: the arrays are copied
      obtain ⟨ms, hfv, hv, hbv⟩ := fieldVals_ok h' hv₀
      have hroots := fieldRoots_rooted h' hv₀ hfv hr
      by_cases hl : MVal.locsL ms = []
      · -- no field refers to a cell: the structure is held by value
        have hst : r.stored = r'.2.1 := by
          split at ho
          · cases OM.pure_ok ho; rfl
          · split at ho
            · cases ho
            · cases OM.pure_ok ho; rfl
        rw [hst]
        exact ⟨.val (Fn.apply (inst.ctor (Ty.argEnv σ targs cargs)) (hf ▸ (args.denote env).toHList)), h', ρ',
          by simp [IExpr.evalM, he, hfv, hl, hv], by
          simp only [IExpr.denote]; exact ofM_val_self σ h' (.adt T targs cargs) _,
          Rooted.of_locs_nil rfl, hs, hh⟩
      · -- a field refers to a cell: the structure is held with its fields
        split at ho
        · rename_i hemp
          exfalso
          apply hl
          cases hls : MVal.locsL ms with
          | nil => rfl
          | cons ℓ _ =>
            obtain ⟨r₀, hr₀, -⟩ := hroots ℓ (by rw [hls]; simp)
            rw [List.isEmpty_iff] at hemp
            rw [hemp] at hr₀
            simp at hr₀
        · split at ho
          · cases ho
          · rename_i hsh
            cases OM.pure_ok ho
            refine ⟨.struct v (fun (xs : HList (Tys.denote σ fields)) =>
              Fn.apply (inst.ctor (Ty.argEnv σ targs cargs)) (hf ▸ xs)) ms, h', ρ',
              by simp [IExpr.evalM, he, hfv, hl], ?_, ?_, hs, hh⟩
            · simp only [IExpr.denote]
              exact ofM_struct_ctor h' T v targs cargs hf (by simpa using hsh) hv hbv
            · intro ℓ hℓ
              exact hroots ℓ (by simpa [MVal.locs] using hℓ)
    | _, .proj (T := T) (f := f) (elim := el) (inst := inst) targs cargs τ hp e, ctx, held, n, r, ho, ρ,
        env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      obtain ⟨ra, hra, ho⟩ := OM.bind_ok ho
      obtain ⟨m, h₁, ρ₁, hea, hva, hrm, hs₁, hh₁⟩ := evalM_ok e hra hinv hd
      cases hfs : m.fields? with
      | none =>
        -- a structure held by value: the projection of the model
        have hst : r.stored = ra.stored := by
          split at ho
          · cases OM.pure_ok ho; rfl
          · split at ho
            · cases ho
            · cases OM.pure_ok ho; rfl
        rw [hst]
        exact ⟨toM σ τ _, h₁, ρ₁, by simp [IExpr.evalM, hea, hfs, hva, IExpr.denote], ofM_toM σ h₁ τ _,
          Rooted.of_locs_nil (locs_toM σ τ _), hs₁, hh₁⟩
      | some vms =>
        -- a structure held with its fields, one of which refers to a cell: its field
        obtain ⟨v, ms⟩ := vms
        obtain ⟨⟨Δ, β, mk, rfl⟩, hne⟩ := MVal.fields?_some hfs
        have hlocs : (MVal.struct v mk ms).locs ≠ [] := by simpa [MVal.locs] using hne
        split at ho
        · rename_i hflat
          exfalso
          simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hflat
          rcases hflat with hemp | hvs
          · rw [hemp] at hrm
            exact hlocs hrm.locs_nil
          · exact hlocs (locs_of_flat h₁ _ _ _ hvs hva)
        · split at ho
          · cases ho
          · rename_i hsh
            cases OM.pure_ok ho
            obtain ⟨mf, hmf, hof, harr⟩ :=
              ofM_struct_proj h₁ T f targs cargs τ hp (by simpa using hsh) hva
            refine ⟨mf, h₁, ρ₁, by simp [IExpr.evalM, hea, hfs, hmf], by simpa [IExpr.denote] using hof,
              ?_, hs₁, hh₁⟩
            split
            · exact fun ℓ hℓ => hrm ℓ (by simpa [MVal.locs] using locs_getElem hmf ℓ hℓ)
            · -- a field which is an array, or of a type which holds no view: no cell
              rename_i hvt
              apply Rooted.of_locs_nil
              by_cases ha : isArray τ = true
              · exact harr ha
              · exact locs_of_flat h₁ τ mf _ (by simpa [ha] using hvt) hof
    | _, .global g targs cargs τ hg, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      cases OM.pure_ok ho
      exact ⟨toM σ τ (hg ▸ GlobalNames.impl (N := N) g (Ty.argEnv σ targs cargs)), h, ρ,
        by simp [IExpr.evalM], by simp only [IExpr.denote]; exact ofM_toM σ h τ _,
        Rooted.of_locs_nil (locs_toM σ τ _), Step.refl hd _, by simp⟩
    | _, .call f targs cargs inputs output h₁ h₂ args, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      split at ho
      · cases ho
      · rename_i hres
        obtain ⟨ra, hra, ho⟩ := OM.bind_ok ho
        obtain ⟨ms, h', ρ', he, hv, hr, hs, hh⟩ := evalMs_ok args hra hinv hd
        obtain ⟨m, h'', ρ'', hc, hval, hroot, hs'⟩ := callPure_ok I oracle HC args f targs cargs output
          h₁ h₂ (by simpa using hres) ho (Inv.step hd hs hinv) hs.dom hv hr
        obtain ⟨hsub, hnew⟩ := ownCall_stored oracle ho
        refine ⟨m, h'', ρ'', by simpa [IExpr.evalM, he] using hc, by
            simp only [IExpr.denote]; exact hval, hroot,
          (hs.trans hs').mono (fun x hx => (List.mem_append.mp hx).elim (hsub x) id), fun x hx => ?_⟩
        rcases hnew x hx with hx' | hx'
        · exact hh x hx'
        · exact hx'
    | _, .continue_ α β e, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      obtain ⟨m, h', ρ', he, hv, hr, hs, hh⟩ := evalM_ok e ho hinv hd
      exact ⟨.cont m, h', ρ', by simp [IExpr.evalM, he], by simp [ofM, hv, IExpr.denote],
        fun ℓ hℓ => hr ℓ (by simpa [MVal.locs] using hℓ), hs, hh⟩
    | _, .break_ α β e, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExpr] at ho
      obtain ⟨m, h', ρ', he, hv, hr, hs, hh⟩ := evalM_ok e ho hinv hd
      exact ⟨.done m, h', ρ', by simp [IExpr.evalM, he], by simp [ofM, hv, IExpr.denote],
        fun ℓ hℓ => hr ℓ (by simpa [MVal.locs] using hℓ), hs, hh⟩

  /-- The evaluation of a list of expressions: each memory value still reads back to its
  value after the evaluation of the next ones -/
  theorem evalMs_ok {Γ : List (Ty N)} : ∀ {tys : List (Ty N)} (es : IExprs N F G σ Γ tys)
      {ctx : List VInfo} {held : List Nat} {n : Nat} {r : List (List Nat) × List Nat × Nat},
      ownExprs oracle ctx held n es = .ok r →
      ∀ {ρ : Nat → Option Nat} {env : Env N σ Γ} {me : List MVal} {h : Heap},
      Inv ρ h env ctx me → Dom ρ h →
      ∃ ms h' ρ', es.evalMs I me h = some (ms, h') ∧ ofMs σ h' tys ms = some (es.denote env) ∧
        RootedL ρ' r.1 ms ∧ Step ρ h ρ' h' r.2.1 ∧ ∀ x ∈ r.2.1, x ∉ held
    | _, .nil, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExprs] at ho
      cases OM.pure_ok ho
      exact ⟨[], h, ρ, by simp [IExprs.evalMs], by simp [ofMs, IExprs.denote], trivial, Step.refl hd _,
        by simp⟩
    | _, .cons (τ := τ) e es, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownExprs] at ho
      obtain ⟨re, hre, ho⟩ := OM.bind_ok ho
      obtain ⟨rs, hrs, ho⟩ := OM.bind_ok ho
      cases OM.pure_ok ho
      obtain ⟨m, h₁, ρ₁, he, hv, hr, hs₁, hh₁⟩ := evalM_ok e hre hinv hd
      obtain ⟨ms, h₂, ρ₂, hes, hvs, hrs', hs₂, hh₂⟩ :=
        evalMs_ok es hrs (Inv.step hd hs₁ hinv) hs₁.dom
      -- the first value is held: the others do not store into its roots
      obtain ⟨hv', hr'⟩ := Valid.step (σ := σ) (τ := τ) hs₁.dom hs₂ hr
        (fun x hx hxs => hh₂ x hxs (List.mem_append_right _ hx))
      refine ⟨m :: ms, h₂, ρ₂, by simp [IExprs.evalMs, he, hes], ?_, ⟨hr', hrs'⟩, hs₁.trans hs₂,
        mem_append_not hh₁ (fun x hx hheld => hh₂ x hx (List.mem_append_left _ hheld))⟩
      simp only [ofMs, hv', hv, hvs, Option.bind_some, Option.map_some, IExprs.denote]

  /-- The evaluation of a condition -/
  theorem condM_ok {Γ : List (Ty N)} : ∀ (c : ICond N F G σ Γ) {ctx : List VInfo} {held : List Nat}
      {n : Nat} {r : Res}, ownCond oracle ctx held n c = .ok r →
      ∀ {ρ : Nat → Option Nat} {env : Env N σ Γ} {me : List MVal} {h : Heap},
      Inv ρ h env ctx me → Dom ρ h →
      ∃ h' ρ', c.evalM I me h = some (@decide (c.denote env).prop (c.denote env).dec, h') ∧
        Step ρ h ρ' h' r.stored ∧ ∀ x ∈ r.stored, x ∉ held
    | .bool b, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownCond] at ho
      obtain ⟨ra, hra, ho⟩ := OM.bind_ok ho
      cases OM.pure_ok ho
      obtain ⟨m, h₁, ρ₁, he, hv, _, hs₁, hh₁⟩ := evalM_ok b hra hinv hd
      exact ⟨h₁, ρ₁, by simp [ICond.evalM, he, hv, ICond.denote], hs₁, hh₁⟩
    | .not c, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownCond] at ho
      obtain ⟨h₁, ρ₁, he, hs₁, hh₁⟩ := condM_ok c ho hinv hd
      refine ⟨h₁, ρ₁, ?_, hs₁, hh₁⟩
      have hnot : (ICond.not c).denote env =
          ⟨¬ (c.denote env).prop, @instDecidableNot _ (c.denote env).dec⟩ := by
        simp only [ICond.denote]
      rw [hnot]
      simp only [ICond.evalM, he, Option.map_some]
      rw [decide_not']
    | .eq (inst := inst) a b, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownCond] at ho
      obtain ⟨ra, hra, ho⟩ := OM.bind_ok ho
      obtain ⟨rb, hrb, ho⟩ := OM.bind_ok ho
      cases OM.pure_ok ho
      obtain ⟨ma, h₁, ρ₁, hea, hva, _, hs₁, hh₁⟩ := evalM_ok a hra hinv hd
      obtain ⟨mb, h₂, ρ₂, heb, hvb, _, hs₂, hh₂⟩ := evalM_ok b hrb (Inv.step hd hs₁ hinv) hs₁.dom
      exact ⟨h₂, ρ₂, by simp [ICond.evalM, hea, hva, heb, hvb, ICond.denote], hs₁.trans hs₂,
        mem_append_not hh₁ hh₂⟩
    | .lt (ord := ord) (inst := inst) a b, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownCond] at ho
      obtain ⟨ra, hra, ho⟩ := OM.bind_ok ho
      obtain ⟨rb, hrb, ho⟩ := OM.bind_ok ho
      cases OM.pure_ok ho
      obtain ⟨ma, h₁, ρ₁, hea, hva, _, hs₁, hh₁⟩ := evalM_ok a hra hinv hd
      obtain ⟨mb, h₂, ρ₂, heb, hvb, _, hs₂, hh₂⟩ := evalM_ok b hrb (Inv.step hd hs₁ hinv) hs₁.dom
      exact ⟨h₂, ρ₂, by simp [ICond.evalM, hea, hva, heb, hvb, ICond.denote], hs₁.trans hs₂,
        mem_append_not hh₁ hh₂⟩
    | .le (ord := ord) (inst := inst) a b, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownCond] at ho
      obtain ⟨ra, hra, ho⟩ := OM.bind_ok ho
      obtain ⟨rb, hrb, ho⟩ := OM.bind_ok ho
      cases OM.pure_ok ho
      obtain ⟨ma, h₁, ρ₁, hea, hva, _, hs₁, hh₁⟩ := evalM_ok a hra hinv hd
      obtain ⟨mb, h₂, ρ₂, heb, hvb, _, hs₂, hh₂⟩ := evalM_ok b hrb (Inv.step hd hs₁ hinv) hs₁.dom
      exact ⟨h₂, ρ₂, by simp [ICond.evalM, hea, hva, heb, hvb, ICond.denote], hs₁.trans hs₂,
        mem_append_not hh₁ hh₂⟩
    | .gt (ord := ord) (inst := inst) a b, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownCond] at ho
      obtain ⟨ra, hra, ho⟩ := OM.bind_ok ho
      obtain ⟨rb, hrb, ho⟩ := OM.bind_ok ho
      cases OM.pure_ok ho
      obtain ⟨ma, h₁, ρ₁, hea, hva, _, hs₁, hh₁⟩ := evalM_ok a hra hinv hd
      obtain ⟨mb, h₂, ρ₂, heb, hvb, _, hs₂, hh₂⟩ := evalM_ok b hrb (Inv.step hd hs₁ hinv) hs₁.dom
      exact ⟨h₂, ρ₂, by simp [ICond.evalM, hea, hva, heb, hvb, ICond.denote], hs₁.trans hs₂,
        mem_append_not hh₁ hh₂⟩
    | .ge (ord := ord) (inst := inst) a b, ctx, held, n, r, ho, ρ, env, me, h, hinv, hd => by
      simp only [ownCond] at ho
      obtain ⟨ra, hra, ho⟩ := OM.bind_ok ho
      obtain ⟨rb, hrb, ho⟩ := OM.bind_ok ho
      cases OM.pure_ok ho
      obtain ⟨ma, h₁, ρ₁, hea, hva, _, hs₁, hh₁⟩ := evalM_ok a hra hinv hd
      obtain ⟨mb, h₂, ρ₂, heb, hvb, _, hs₂, hh₂⟩ := evalM_ok b hrb (Inv.step hd hs₁ hinv) hs₁.dom
      exact ⟨h₂, ρ₂, by simp [ICond.evalM, hea, hva, heb, hvb, ICond.denote], hs₁.trans hs₂,
        mem_append_not hh₁ hh₂⟩
end

/-! ## Statements -/

/-- A curried predicate which holds on all its arguments, weakened -/
theorem Fn.all_map_mono {A : Type} {P Q : A → Prop} (hPQ : ∀ a, P a → Q a) :
    ∀ (Δ : List Type) (g : Fn Δ A), Fn.all (Fn.map P g) → Fn.all (Fn.map Q g)
  | [], g, h => hPQ g h
  | _ :: Δ, g, h => fun x => Fn.all_map_mono hPQ Δ (g x) (h x)

theorem Alts.all_map_mono {A : Type} {P Q : A → Prop} (hPQ : ∀ a, P a → Q a) :
    ∀ (shape : List (List Type)) (Z : Alts shape A), Alts.all (Alts.map P Z) → Alts.all (Alts.map Q Z)
  | [], _, _ => trivial
  | Δ :: shape, (a, as), h => ⟨Fn.all_map_mono hPQ Δ a h.1, Alts.all_map_mono hPQ shape as h.2⟩

omit [TVars N] [TypeNames N] in
theorem primShape_arrayIntoIter {targs : List (Ty N)} {cargs : List CArg} {inputs : List (Ty N)}
    {output : Ty N} (h : primShape .arrayIntoIter targs cargs inputs output = true) :
    ∃ τ k, targs = [τ] ∧ cargs = [k] ∧ inputs = [.array τ k] ∧
      output = .adt (.builtin .sliceIter) [τ] [] := by
  unfold primShape at h
  split at h <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true] at h
    obtain ⟨τ', k, ht, hc, hi⟩ := arrayShape_eq h.1
    cases ht
    exact ⟨_, _, rfl, hc, hi, isIterOf_eq h.2⟩

omit [TVars N] [TypeNames N] in
theorem primShape_sliceIter {p : Prim} (hp : p = .sliceIter ∨ p = .sliceIntoIter) {targs : List (Ty N)}
    {cargs : List CArg} {inputs : List (Ty N)} {output : Ty N}
    (h : primShape p targs cargs inputs output = true) :
    ∃ τ, targs = [τ] ∧ cargs = [] ∧ inputs = [.slice τ] ∧ output = .adt (.builtin .sliceIter) [τ] [] := by
  unfold primShape at h
  rcases hp with rfl | rfl <;> split at h <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hi, ho⟩, hc⟩ := h
    split at hi
    · exact ⟨_, rfl, hc, by rw [isSliceOf_eq hi], isIterOf_eq ho⟩
    · contradiction

omit [TVars N] [TypeNames N] in
theorem primShape_sliceIterNext {targs : List (Ty N)} {cargs : List CArg} {inputs : List (Ty N)}
    {output : Ty N} (h : primShape .sliceIterNext targs cargs inputs output = true) :
    ∃ τ, targs = [τ] ∧ cargs = [] ∧ inputs = [.adt (.builtin .sliceIter) [τ] []] ∧
      output = .tuple [.adt (.builtin .option) [τ] [], .adt (.builtin .sliceIter) [τ] []] := by
  unfold primShape at h
  split at h <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hi, hc⟩, ho⟩ := h
    split at hi
    · split at ho
      · simp only [Bool.and_eq_true] at ho
        exact ⟨_, rfl, hc, by rw [isIterOf_eq hi], by rw [Ty.eq_of_beq ho.1, isIterOf_eq ho.2]⟩
      · contradiction
    · contradiction

omit [TVars N] [TypeNames N] in
theorem primShape_sliceIndexRange {targs : List (Ty N)} {cargs : List CArg} {inputs : List (Ty N)}
    {output : Ty N} (h : primShape .sliceIndexRange targs cargs inputs output = true) :
    ∃ τ, targs = [τ] ∧ cargs = [] ∧
      inputs = [.slice τ, .adt (.builtin .range) [.scalar (.u .Usize)] []] ∧ output = .slice τ := by
  unfold primShape at h
  split at h <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hi, ho⟩, hc⟩ := h
    split at hi
    · simp only [Bool.and_eq_true] at hi
      exact ⟨_, rfl, hc, by rw [isSliceOf_eq hi.1, isRangeUsize_eq hi.2], isSliceOf_eq ho⟩
    · contradiction

omit [TVars N] [TypeNames N] in
theorem primShape_sliceUpdate {targs : List (Ty N)} {cargs : List CArg} {inputs : List (Ty N)}
    {output : Ty N} (h : primShape .sliceUpdate targs cargs inputs output = true) :
    ∃ τ, targs = [τ] ∧ cargs = [] ∧ inputs = [.slice τ, .scalar (.u .Usize), τ] ∧ output = .slice τ := by
  unfold primShape at h
  split at h <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hi, ho⟩, hc⟩ := h
    split at hi
    · simp only [Bool.and_eq_true] at hi
      exact ⟨_, rfl, hc, by rw [isSliceOf_eq hi.1.1, isUsize_eq hi.1.2, Ty.eq_of_beq hi.2], isSliceOf_eq ho⟩
    · contradiction

omit [TVars N] [TypeNames N] in
theorem primShape_vecPush {targs : List (Ty N)} {cargs : List CArg} {inputs : List (Ty N)}
    {output : Ty N} (h : primShape .vecPush targs cargs inputs output = true) :
    ∃ τ, targs = [τ] ∧ cargs = [] ∧ inputs = [.adt (.builtin .vec) [τ] [], τ] ∧
      output = .adt (.builtin .vec) [τ] [] := by
  unfold primShape at h
  split at h <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hi, ho⟩, hc⟩ := h
    split at hi
    · simp only [Bool.and_eq_true] at hi
      exact ⟨_, rfl, hc, by rw [isVecOf_eq hi.1, Ty.eq_of_beq hi.2], isVecOf_eq ho⟩
    · contradiction

omit [TVars N] [TypeNames N] in
theorem primShape_sliceIndex {targs : List (Ty N)} {cargs : List CArg} {inputs : List (Ty N)}
    {output : Ty N} (h : primShape .sliceIndex targs cargs inputs output = true) :
    ∃ τ, targs = [τ] ∧ cargs = [] ∧ inputs = [.slice τ, .scalar (.u .Usize)] ∧ output = τ := by
  unfold primShape at h
  split at h <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hi, ho⟩, hc⟩ := h
    split at hi
    · simp only [Bool.and_eq_true] at hi
      exact ⟨_, rfl, hc, by rw [isSliceOf_eq hi.1, isUsize_eq hi.2], Ty.eq_of_beq ho⟩
    · contradiction

omit [TVars N] [TypeNames N] in
theorem primShape_vecIndex {targs : List (Ty N)} {cargs : List CArg} {inputs : List (Ty N)}
    {output : Ty N} (h : primShape .vecIndex targs cargs inputs output = true) :
    ∃ τ, targs = [τ] ∧ cargs = [] ∧ inputs = [.adt (.builtin .vec) [τ] [], .scalar (.u .Usize)] ∧
      output = τ := by
  unfold primShape at h
  split at h <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hi, ho⟩, hc⟩ := h
    split at hi
    · simp only [Bool.and_eq_true] at hi
      exact ⟨_, rfl, hc, by rw [isVecOf_eq hi.1, isUsize_eq hi.2], Ty.eq_of_beq ho⟩
    · contradiction

omit [TypeNames N] [DecidableEq N] in
/-- The second of the roots of a list of rooted memory values -/
theorem RootedL.snd {ρ : Nat → Option Nat} {rss : List (List Nat)} {m m' : MVal} {ms : List MVal}
    (hr : RootedL ρ rss (m :: m' :: ms)) : Rooted ρ (rss.getD 1 []) m' := by
  cases rss with
  | nil => simp [RootedL] at hr
  | cons rs rss =>
    cases rss with
    | nil => simp [RootedL] at hr
    | cons rs' rss => exact hr.2.1

omit [TypeNames N] [DecidableEq N] in
/-- The third of the roots of a list of rooted memory values -/
theorem RootedL.third {ρ : Nat → Option Nat} {rss : List (List Nat)} {m m' m'' : MVal}
    {ms : List MVal} (hr : RootedL ρ rss (m :: m' :: m'' :: ms)) : Rooted ρ (rss.getD 2 []) m'' := by
  cases rss with
  | nil => simp [RootedL] at hr
  | cons rs rss =>
    cases rss with
    | nil => simp [RootedL] at hr
    | cons rs' rss =>
      cases rss with
      | nil => simp [RootedL] at hr
      | cons rs'' rss => exact hr.2.2.1

omit [DecidableEq N] in
theorem usize?_of_ofM {h : Heap} {m : MVal} {i : Usize}
    (hi : ofM (N := N) σ h (.scalar (.u .Usize)) m = some i) : m.usize? = some i := by
  cases m <;> simp only [ofM] at hi <;> first | contradiction | exact hi

theorem Heap.seg_lt {h : Heap} {α : Type} {ℓ off len : Nat} {xs : List α}
    (hs : h.seg α ℓ off len = some xs) : ℓ < h.length := by
  unfold Heap.seg at hs
  cases hc : h.cell ℓ with
  | none => simp [hc] at hs
  | some c => exact Heap.lt_of_cell hc

/-- The head of the roots of a list of rooted memory values -/
theorem RootedL.head {ρ : Nat → Option Nat} {rss : List (List Nat)} {m : MVal} {ms : List MVal}
    (hr : RootedL ρ rss (m :: ms)) : Rooted ρ (rss.headD []) m := by
  cases rss with
  | nil => simp [RootedL] at hr
  | cons rs rss => exact hr.1

omit [TVars N] [TypeNames N] in
theorem primShape_lift {targs : List (Ty N)} {cargs : List CArg} {inputs : List (Ty N)}
    {output : Ty N} (h : primShape .lift targs cargs inputs output = true) :
    ∃ τ, targs = [τ] ∧ cargs = [] ∧ inputs = [τ] ∧ output = τ := by
  unfold primShape at h
  split at h <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hi, ho⟩, hc⟩ := h
    split at hi
    · exact ⟨_, rfl, hc, by rw [Ty.eq_of_beq hi], Ty.eq_of_beq ho⟩
    · contradiction

include HC in
/-- A call which is a statement (a function whose result is a `Result`), from the memory
values of its arguments -/
theorem callStmt_ok {Γ : List (Ty N)} {inputs : List (Ty N)} (args : IExprs N F G σ Γ inputs)
    (f : FunRef F) (targs : List (Ty N)) (cargs : List CArg) (τ : Ty N)
    (h₁ : Tys.denote σ inputs = Tys.denote (Ty.argEnv σ targs cargs) (FunRef.sig (N := N) f).inputs)
    (h₂ : Ty.denote (Ty.argEnv σ targs cargs) (FunRef.sig (N := N) f).output = Ty.denote σ (.result τ))
    {ctx : List VInfo} {held S : List Nat} {n : Nat} {rss : List (List Nat)} {r : Res}
    (ho : ownCall oracle ctx held true f targs cargs τ args rss S n = .ok r)
    {ρ : Nat → Option Nat} {env : Env N σ Γ} {me : List MVal} {h : Heap} {ms : List MVal}
    {v : τ.denote σ} (hinv : Inv ρ h env ctx me) (hd : Dom ρ h)
    (hms : ofMs σ h inputs ms = some (args.denote env)) (hroot : RootedL ρ rss ms)
    (hv : Option.ofResult (h₂ ▸ Fn.apply (FunRef.impl (N := N) f (Ty.argEnv σ targs cargs))
      (h₁ ▸ (args.denote env).toHList) : Ty.denote σ (.result τ)) = some v) :
    ∃ m h' ρ',
      callM I σ f targs cargs inputs (args.headVar?.bind (me[·]?)) ms h
          ((ofMs σ h inputs ms).bind fun xs =>
            (Option.ofResult (h₂ ▸ Fn.apply (FunRef.impl (N := N) f (Ty.argEnv σ targs cargs))
              (h₁ ▸ xs.toHList) : Ty.denote σ (.result τ))).map fun v => (toM σ τ v, h)) = some (m, h') ∧
      ofM σ h' τ m = some v ∧ Rooted ρ' r.roots m ∧ Step ρ h ρ' h' r.stored := by
    cases f with
  | crate fn =>
    simp only [callM]
    unfold ownCall at ho
    dsimp only at ho
    split at ho
    · cases ho
    · rename_i hpd
      split at ho
      · cases ho
      · cases OM.pure_ok ho
        obtain ⟨m, h', ρ', hc, hv', hr, hs⟩ := crateCall_ok I oracle
          (HC fn targs cargs inputs (.result τ) h₁ h₂) hd n hms hroot (by simpa using hpd) hv
        exact ⟨m, h', ρ', hc, hv', hr, hs.mono (fun x hx => List.mem_append_right _ hx)⟩
  | prim p =>
    simp only [callM]
    cases hpm : primM σ p targs inputs (args.headVar?.bind (me[·]?)) ms h with
    | none =>
      -- the function of the model, its value held by value
      exact ⟨toM σ τ v, h, ρ, by simp [hms, hv], ofM_toM σ h τ v,
        Rooted.of_locs_nil (locs_toM σ τ v), Step.refl hd _⟩
    | some res =>
      simp only [Option.getD_some]
      unfold primM at hpm
      split at hpm
      -- `arrayToSlice` is refused as a statement
      iterate 2 simp [ownCall] at ho
      · -- `into_iter` on an array variable: the iterator on the view of its cell
        rename_i τ₀ k₀ ℓ hent
        cases hpm
        unfold ownCall at ho
        dsimp only at ho
        split at ho
        · cases ho
        · rename_i hsh
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hsh
          obtain ⟨τ₁, k, rfl, rfl, hin, rfl⟩ := primShape_arrayIntoIter hsh.1
          cases hin
          cases args with
          | cons e es =>
            cases es with
            | nil =>
              obtain ⟨j, hj, hmj⟩ := Option.bind_eq_some_iff.mp hent
              obtain ⟨x, rfl, rfl⟩ := headVar?_eq e .nil hj
              simp only [IExprs.headVar?, IExpr.var?] at ho
              obtain ⟨i, hi, ho⟩ := OM.bind_ok ho
              obtain ⟨hci, hk⟩ := lookupO_ok hi
              obtain ⟨m, hm, hvx, hr, ha⟩ := hinv.lookup x hci hk
              rw [hmj] at hm
              cases hm
              have hia : i.isArr = true := ha.mpr ⟨ℓ, rfl⟩
              simp only [hia, ite_true] at ho
              cases OM.pure_ok ho
              simp only [ofM] at hvx
              simp only [IExprs.denote, IExpr.denote, Env.toHList] at hv
              have hv' := (ofResult_eq_some _ _).mp hv
              change SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter (x.get env) =
                .ok v at hv'
              simp only [SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
                Result.ok.injEq] at hv'
              subst hv'
              refine ⟨_, h, ρ, rfl, ?_, fun ℓ' hℓ' => hr ℓ' (by simpa [MVal.locs] using hℓ'),
                Step.refl hd _⟩
              simp only [ofM, TypeRef.isSliceIter, ite_true, List.headD_cons]
              rw [readSlice_of_seg (readArray_val hvx) (by simp; scalar_tac)]
              simp only [Option.bind_some]
              rw [castTo_self]
      · -- `into_iter` on an array held by value: the iterator on a temporary cell
        rename_i τ₀ k₀ m₀ hnot
        unfold ownCall at ho
        dsimp only at ho
        split at ho
        · cases ho
        · rename_i hsh
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hsh
          obtain ⟨τ₁, k, rfl, rfl, hin, rfl⟩ := primShape_arrayIntoIter hsh.1
          cases hin
          have hr : r = ⟨[n], S, n + 1⟩ := by
            cases hj : args.headVar? with
            | none => simp only [hj] at ho; exact (OM.pure_ok ho).symm
            | some j =>
              simp only [hj] at ho
              obtain ⟨i, hi, ho⟩ := OM.bind_ok ho
              by_cases hia : i.isArr = true
              · exfalso
                obtain ⟨hci, hk⟩ := lookupO_ok hi
                cases args with
                | cons e es =>
                  obtain ⟨x, rfl, rfl⟩ := headVar?_eq e es hj
                  obtain ⟨m, hm, _, _, ha⟩ := hinv.lookup x hci hk
                  obtain ⟨ℓ, rfl⟩ := ha.mp hia
                  exact hnot ℓ (by simp [IExprs.headVar?, IExpr.var?, hm])
              · simp only [hia, Bool.false_eq_true, ite_false] at ho
                exact (OM.pure_ok ho).symm
          subst hr
          generalize hxs : args.denote env = xs at hms hv
          cases xs with
          | cons a xs =>
            cases xs with
            | nil =>
              obtain ⟨hma, -⟩ := ofMs_cons_inv h hms
              cases hpm
              simp only [Env.toHList] at hv
              have hv' := (ofResult_eq_some _ _).mp hv
              change SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter a =
                .ok v at hv'
              simp only [SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
                Result.ok.injEq] at hv'
              subst hv'
              refine ⟨.iter h.length 0 a.val.length 0, h.alloc ⟨τ₀.denote σ, a.val⟩,
                fun ℓ => if ℓ = h.length then some n else ρ ℓ, by rw [hma]; rfl, ?_, ?_,
                Step.alloc hd _ n _⟩
              · simp only [ofM, TypeRef.isSliceIter, ite_true, List.headD_cons]
                rw [readSlice_alloc h a.val (by simp; scalar_tac)]
                simp only [Option.bind_some]
                rw [castTo_self]
              · intro ℓ hℓ
                simp only [MVal.locs, List.mem_singleton] at hℓ
                subst hℓ
                exact ⟨n, by simp, by simp⟩
      -- `iter` and `into_iter` on a slice: the slice and the index `0`
      iterate 2
        rename_i ℓ off len
        cases hpm
        unfold ownCall at ho
        dsimp only at ho
        split at ho
        · cases ho
        · rename_i hsh
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hsh
          obtain ⟨τ₁, rfl, rfl, rfl, rfl⟩ := primShape_sliceIter (by simp) hsh.1
          replace ho := OM.else_ok ho
          obtain ⟨-, ho⟩ := ho
          cases OM.pure_ok ho
          generalize hxs : args.denote env = xs at hms hv
          cases xs with
          | cons s xs =>
            cases xs with
            | nil =>
              obtain ⟨hms0, -⟩ := ofMs_cons_inv h hms
              simp only [ofM] at hms0
              simp only [Env.toHList] at hv
              have hv' := (ofResult_eq_some _ _).mp hv
              -- both are `ok ⟨s, 0⟩`
              change core.slice.Slice.iter s = .ok v at hv'
              simp only [core.slice.Slice.iter, Result.ok.injEq] at hv'
              subst hv'
              refine ⟨_, h, ρ, rfl, ?_, fun ℓ' hℓ' => hroot.head ℓ' (by simpa [MVal.locs] using hℓ'),
                Step.refl hd _⟩
              simp only [ofM, TypeRef.isSliceIter, ite_true, List.headD_cons, hms0, Option.bind_some]
              rw [castTo_self]
      · -- `next` on a slice iterator: the element at the index, the index stepped
        rename_i it ℓ off len i
        unfold ownCall at ho
        dsimp only at ho
        split at ho
        · cases ho
        · rename_i hsh
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hsh
          obtain ⟨τ₁, rfl, rfl, hin, rfl⟩ := primShape_sliceIterNext hsh.1
          cases hin
          replace ho := OM.else_ok ho
          obtain ⟨-, ho⟩ := ho
          cases OM.pure_ok ho
          generalize hxs : args.denote env = xs at hms hv
          cases xs with
          | cons it xs =>
            cases xs with
            | nil =>
              obtain ⟨hms0, -⟩ := ofMs_cons_inv h hms
              simp only [ofM, TypeRef.isSliceIter, ite_true, List.headD_cons] at hms0
              cases hs : readSlice h (τ₁.denote σ) ℓ off len with
              | none => simp [hs] at hms0
              | some s =>
                simp only [hs, Option.bind_some] at hms0
                rw [castTo_self] at hms0
                cases hms0
                have hseg := readSlice_val hs
                have hlen := Heap.seg_length hseg
                simp only [Env.toHList] at hv
                have hv' := (ofResult_eq_some _ _).mp hv
                change core.slice.iter.IteratorSliceIter.next
                  (⟨s, i⟩ : core.slice.iter.Iter (τ₁.denote σ)) = .ok v at hv'
                simp only [core.slice.iter.IteratorSliceIter.next] at hv'
                simp only [Ty.elem, List.headD_cons, hseg, Option.bind_some] at hpm
                have hroot' : Rooted ρ (rss.headD []) (.iter ℓ off len i) := hroot.head
                by_cases hi : i < len
                · have hi' : i < (s.len).val := by simp; omega
                  simp only [hi', dite_true, Result.ok.injEq] at hv'
                  subst hv'
                  have hget : s.val[i]? = some s.val[i] := List.getElem?_eq_getElem (by omega)
                  simp only [hi, ite_true, Option.some.injEq] at hpm
                  subst hpm
                  refine ⟨.pair (.val (some s.val[i])) (.iter ℓ off len (i + 1)), h, ρ, ?_, ?_,
                    fun ℓ' hℓ' => hroot' ℓ' (by simpa [MVal.locs] using hℓ'), Step.refl hd _⟩
                  · show Option.map (fun y => ((MVal.val (some y)).pair (MVal.iter ℓ off len (i + 1)), h))
                      (s.val[i]?) = _
                    rw [hget]
                    rfl
                  · simp only [ofM, ofMT, TypeRef.isSliceIter, ite_true, List.headD_cons, hs,
                      Option.bind_some]
                    rw [castTo_self, castTo_self]
                    rfl
                · have hi' : ¬ i < (s.len).val := by simp; omega
                  simp only [hi', dite_false, Result.ok.injEq] at hv'
                  subst hv'
                  simp only [hi, ite_false, Option.some.injEq] at hpm
                  subst hpm
                  refine ⟨_, h, ρ, rfl, ?_, fun ℓ' hℓ' => hroot' ℓ' (by simpa [MVal.locs] using hℓ'),
                    Step.refl hd _⟩
                  simp only [ofM, ofMT, TypeRef.isSliceIter, ite_true, List.headD_cons, hs,
                    Option.bind_some]
                  rw [castTo_self, castTo_self]
                  rfl
      · -- a sub-slice: the view of the elements of the range, in the cell of the slice
        rename_i ℓ off len mr
        cases hpm
        unfold ownCall at ho
        dsimp only at ho
        split at ho
        · cases ho
        · rename_i hsh
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hsh
          obtain ⟨τ₁, rfl, rfl, rfl, rfl⟩ := primShape_sliceIndexRange hsh.1
          replace ho := OM.else_ok ho
          obtain ⟨-, ho⟩ := ho
          cases OM.pure_ok ho
          generalize hxs : args.denote env = xs at hms hv
          cases xs with
          | cons s xs =>
            cases xs with
            | cons rg xs =>
              cases xs with
              | nil =>
                obtain ⟨hms0, hms1⟩ := ofMs_cons_inv h hms
                obtain ⟨hmr, -⟩ := ofMs_cons_inv h hms1
                simp only [ofM] at hms0
                have hseg := readSlice_val hms0
                have hlen := Heap.seg_length hseg
                simp only [Env.toHList] at hv
                have hv' := (ofResult_eq_some _ _).mp hv
                change core.slice.index.SliceIndexRangeUsizeSlice.index rg s = .ok v at hv'
                unfold core.slice.index.SliceIndexRangeUsizeSlice.index at hv'
                split at hv'
                · rename_i hb
                  simp only [Result.ok.injEq] at hv'
                  subst hv'
                  have hb' : rg.start.val ≤ rg.end.val ∧ rg.end.val ≤ len := by
                    rw [← hlen]; scalar_tac
                  refine ⟨.view ℓ (off + rg.start.val) (rg.end.val - rg.start.val), h, ρ, ?_, ?_,
                    fun ℓ' hℓ' => hroot.head ℓ' (by simpa [MVal.locs] using hℓ'), Step.refl hd _⟩
                  · simp [hmr, hb']
                  · simp only [ofM]
                    exact readSlice_of_seg (Heap.seg_slice hseg hb'.1 hb'.2) _
                · exact absurd hv' (by simp)
      · -- `sliceUpdate`: the store, in place
        rename_i τx ℓ off len mi mx
        unfold ownCall at ho
        dsimp only at ho
        split at ho
        · cases ho
        · rename_i hsh
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hsh
          obtain ⟨τ₁, rfl, rfl, hin, rfl⟩ := primShape_sliceUpdate hsh.1
          cases hin
          split at ho
          · cases ho
          · replace ho := OM.else_ok ho
            obtain ⟨-, ho⟩ := ho
            cases OM.pure_ok ho
            generalize hxs : args.denote env = xs at hms hv
            cases xs with
            | cons s xs =>
              cases xs with
              | cons i xs =>
                cases xs with
                | cons x xs =>
                  cases xs with
                  | nil =>
                    obtain ⟨hms0, hms'⟩ := ofMs_cons_inv h hms
                    obtain ⟨hmi, hms''⟩ := ofMs_cons_inv h hms'
                    obtain ⟨hmx, -⟩ := ofMs_cons_inv h hms''
                    simp only [ofM] at hms0
                    have hseg := readSlice_val hms0
                    have hlen := Heap.seg_length hseg
                    simp only [Env.toHList] at hv
                    have hv' := (ofResult_eq_some _ _).mp hv
                    change Slice.update s i x = .ok v at hv'
                    unfold Slice.update at hv'
                    split at hv'
                    · exact absurd hv' fail_not_ok
                    · rename_i y hy
                      simp only [Result.ok.injEq] at hv'
                      subst hv'
                      have hi : i.val < len := by
                        have := (List.getElem?_eq_some_iff.mp hy).1
                        omega
                      obtain ⟨h', hst, hseg', hlen', _, hne⟩ := Heap.store_ok x hseg hi
                      simp only [usize?_of_ofM hmi, hmx, Option.bind_some, hi, ite_true, hst,
                        Option.map_some, Option.some.injEq] at hpm
                      subst hpm
                      have hroot' : Rooted ρ (rss.headD []) (.view ℓ off len) := hroot.head
                      obtain ⟨r₀, hr₀, hρ⟩ := hroot' ℓ (by simp [MVal.locs])
                      refine ⟨_, h', ρ, rfl, ?_, hroot'.mono (fun y hy => List.mem_append_left _ hy),
                        Step.of_store hd hlen' hne hρ (List.mem_append_right _ hr₀)⟩
                      simp only [ofM]
                      rw [readSlice_of_seg hseg' (by simp)]
      · -- `Vec::push`: in place, or in a new cell when the buffer is full
        rename_i τx ℓ len cap mx
        unfold ownCall at ho
        dsimp only at ho
        split at ho
        · cases ho
        · rename_i hsh
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hsh
          obtain ⟨τ₁, rfl, rfl, hin, rfl⟩ := primShape_vecPush hsh.1
          cases hin
          split at ho
          · cases ho
          · replace ho := OM.else_ok ho
            obtain ⟨-, ho⟩ := ho
            cases OM.pure_ok ho
            generalize hxs : args.denote env = xs at hms hv
            cases xs with
            | cons w xs =>
              cases xs with
              | cons x xs =>
                cases xs with
                | nil =>
                  obtain ⟨hms0, hms'⟩ := ofMs_cons_inv h hms
                  obtain ⟨hmx, -⟩ := ofMs_cons_inv h hms'
                  simp only [ofM, TypeRef.isVec, ite_true, List.headD_cons] at hms0
                  cases hs : readSlice h (τx.denote σ) ℓ 0 len with
                  | none => simp [hs] at hms0
                  | some s =>
                    simp only [hs, Option.bind_some] at hms0
                    rw [castTo_self] at hms0
                    cases hms0
                    have hseg := readSlice_val hs
                    have hlen := Heap.seg_length hseg
                    have hℓ := Heap.seg_lt hseg
                    simp only [Env.toHList] at hv
                    have hv' := (ofResult_eq_some _ _).mp hv
                    change alloc.vec.Vec.push (⟨s⟩ : alloc.vec.Vec (τx.denote σ)) x = .ok v at hv'
                    unfold alloc.vec.Vec.push at hv'
                    dsimp only at hv'
                    split at hv'
                    · rename_i hbd
                      simp only [Result.ok.injEq] at hv'
                      have hvv : v.val = s.val ++ [x] := by
                        rw [← hv', alloc.vec.Vec.from_val, List.concat_eq_append]
                        rfl
                      have hmax : (s.val ++ [x]).length ≤ Usize.max := by
                        rw [← hvv]
                        exact v.property
                      clear hv' hbd
                      simp only [hmx, Option.bind_some, hseg, Option.map_some, Option.some.injEq] at hpm
                      have hroot' : Rooted ρ (rss.headD []) (.vec ℓ len cap) := hroot.head
                      obtain ⟨r₀, hr₀, hρ⟩ := hroot' ℓ (by simp [MVal.locs])
                      have hfin : ∀ (h' : Heap) (ℓ' : Nat),
                          h'.cell ℓ' = some ⟨τx.denote σ, s.val ++ [x]⟩ →
                          ofM σ h' (.adt (.builtin .vec) [τx] []) (.vec ℓ' (len + 1) cap) = some v ∧
                          ∀ c', ofM σ h' (.adt (.builtin .vec) [τx] []) (.vec ℓ' (len + 1) c') =
                            ofM σ h' (.adt (.builtin .vec) [τx] []) (.vec ℓ' (len + 1) cap) := by
                        intro h' ℓ' hc
                        refine ⟨?_, fun c' => by simp only [ofM]⟩
                        simp only [ofM, TypeRef.isVec, ite_true, List.headD_cons]
                        have hsg : h'.seg (τx.denote σ) ℓ' 0 (len + 1) = some (s.val ++ [x]) := by
                          rw [Heap.seg_of_cell hc]
                          simp [hlen]
                        rw [readSlice_of_seg hsg hmax]
                        simp only [Option.bind_some]
                        rw [castTo_self]
                        congr 1
                        rw [alloc.vec.Vec.eq_iff, hvv]
                        simp [alloc.vec.Vec.val]
                      by_cases hcap : len < cap
                      · simp only [hcap, ite_true] at hpm
                        subst hpm
                        refine ⟨_, _, ρ, rfl, (hfin _ ℓ (Heap.cell_put_self h _ hℓ)).1,
                          fun ℓ' hℓ' => ?_, Step.put hd _ hρ (List.mem_append_right _ hr₀)⟩
                        obtain ⟨r', hr', hρ'⟩ := hroot' ℓ' (by simpa [MVal.locs] using hℓ')
                        exact ⟨r', List.mem_append_left _ hr', hρ'⟩
                      · simp only [hcap, ite_false] at hpm
                        subst hpm
                        have hs₁ := Step.alloc (ρ := ρ) hd ⟨τx.denote σ, s.val ++ [x]⟩ r₀ (S ++ rss.headD [])
                        have hs₂ := Step.put hs₁.dom (ℓ := ℓ) none (by simp [Nat.ne_of_lt hℓ, hρ])
                          (List.mem_append_right S hr₀)
                        have hcell : ((h.alloc ⟨τx.denote σ, s.val ++ [x]⟩).put ℓ none).cell h.length =
                            some ⟨τx.denote σ, s.val ++ [x]⟩ := by
                          rw [Heap.cell_put_ne _ _ (Nat.ne_of_lt hℓ), Heap.cell_alloc_self]
                        obtain ⟨hf₁, hf₂⟩ := hfin _ h.length hcell
                        refine ⟨_, _, _, rfl, by rw [hf₂]; exact hf₁, ?_,
                          (hs₁.trans hs₂).mono (fun y hy => (List.mem_append.mp hy).elim id id)⟩
                        intro ℓ' hℓ'
                        simp only [MVal.locs, List.mem_singleton] at hℓ'
                        subst hℓ'
                        exact ⟨r₀, List.mem_append_left _ hr₀, by simp⟩
                    · exact absurd hv' fail_not_ok
      -- `Vec::new` is refused as a statement
      · simp [ownCall] at ho
      · -- `lift`: the value itself
        cases hpm
        unfold ownCall at ho
        dsimp only at ho
        split at ho
        · cases ho
        · rename_i hsh
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hsh
          obtain ⟨τ₁, rfl, rfl, rfl, rfl⟩ := primShape_lift hsh.1
          cases OM.pure_ok ho
          generalize hxs : args.denote env = xs at hms hv
          cases xs with
          | cons x xs =>
            cases xs with
            | nil =>
              obtain ⟨hms0, -⟩ := ofMs_cons_inv h hms
              simp only [Env.toHList] at hv
              have hv' := (ofResult_eq_some _ _).mp hv
              change Std.lift x = .ok v at hv'
              simp only [Std.lift, Result.ok.injEq] at hv'
              subst hv'
              exact ⟨_, h, ρ, rfl, hms0, hroot.head, Step.refl hd _⟩
      · -- the element of a slice of memory values: its memory value
        rename_i ℓ off len inner mi
        split at hpm
        swap
        · cases hpm
        rename_i hdeep
        unfold ownCall at ho
        dsimp only at ho
        simp only [hdeep, Bool.not_true, Bool.false_eq_true, ite_false] at ho
        replace ho := OM.else_ok ho
        obtain ⟨hsh, ho⟩ := ho
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hsh
        obtain ⟨τ₁, rfl, rfl, hin, rfl⟩ := primShape_sliceIndex hsh.1
        cases hin
        cases OM.pure_ok ho
        generalize hxs : args.denote env = xs at hms hv
        cases xs with
        | cons s xs =>
          cases xs with
          | cons i xs =>
            cases xs with
            | nil =>
              obtain ⟨hms0, hms'⟩ := ofMs_cons_inv h hms
              obtain ⟨hmi, -⟩ := ofMs_cons_inv h hms'
              obtain ⟨ms₀, hseg, hxs'⟩ := ofM_deep_slice hms0
              simp only [Env.toHList] at hv
              have hv' := (ofResult_eq_some _ _).mp hv
              change Slice.index_usize s i = .ok v at hv'
              have hget := sliceIndex_ok hv'
              have hi : i.val < ms₀.length := by
                have := (List.getElem?_eq_some_iff.mp hget).1
                rw [← ofML_length hxs']
                exact this
              obtain ⟨x, hx, hmx, -⟩ := ofML_getElem hxs' i.val ms₀[i.val] (List.getElem?_eq_getElem hi)
              rw [hget] at hx
              cases hx
              simp only [usize?_of_ofM hmi, Option.bind_some, hseg, List.getElem?_eq_getElem hi,
                Option.map_some, Option.some.injEq] at hpm
              subst hpm
              exact ⟨_, h, ρ, rfl, hmx, fun ℓ' hℓ' => hroot.head ℓ' (by
                simp only [MVal.locs, List.mem_append]
                exact Or.inr (Heap.segN_locs hseg (List.getElem?_eq_getElem hi) ℓ' hℓ')),
                Step.refl hd _⟩
      · -- the element of a vector of memory values: its memory value
        rename_i ℓ len cap inner mi
        split at hpm
        swap
        · cases hpm
        rename_i hdeep
        unfold ownCall at ho
        dsimp only at ho
        simp only [hdeep, Bool.not_true, Bool.false_eq_true, ite_false] at ho
        replace ho := OM.else_ok ho
        obtain ⟨hsh, ho⟩ := ho
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hsh
        obtain ⟨τ₁, rfl, rfl, hin, rfl⟩ := primShape_vecIndex hsh.1
        cases hin
        cases OM.pure_ok ho
        generalize hxs : args.denote env = xs at hms hv
        cases xs with
        | cons w xs =>
          cases xs with
          | cons i xs =>
            cases xs with
            | nil =>
              obtain ⟨hms0, hms'⟩ := ofMs_cons_inv h hms
              obtain ⟨hmi, -⟩ := ofMs_cons_inv h hms'
              obtain ⟨ms₀, hseg, hxs'⟩ := ofM_deep_vec hms0
              simp only [Env.toHList] at hv
              have hv' := (ofResult_eq_some _ _).mp hv
              change alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) w i = .ok v at hv'
              have hget := vecIndex_ok hv'
              have hi : i.val < ms₀.length := by
                have := (List.getElem?_eq_some_iff.mp hget).1
                rw [← ofML_length hxs']
                exact this
              obtain ⟨x, hx, hmx, -⟩ := ofML_getElem hxs' i.val ms₀[i.val] (List.getElem?_eq_getElem hi)
              rw [hget] at hx
              cases hx
              simp only [usize?_of_ofM hmi, Option.bind_some, hseg, List.getElem?_eq_getElem hi,
                Option.map_some, Option.some.injEq] at hpm
              subst hpm
              exact ⟨_, h, ρ, rfl, hmx, fun ℓ' hℓ' => hroot.head ℓ' (by
                simp only [MVal.locs, List.mem_append]
                exact Or.inr (Heap.segN_locs hseg (List.getElem?_eq_getElem hi) ℓ' hℓ')),
                Step.refl hd _⟩
      · -- the store of an element which holds views into a slice: its memory value is stored
        rename_i ℓ off len inner mi mx
        split at hpm
        swap
        · cases hpm
        rename_i hdeep
        unfold ownCall at ho
        dsimp only at ho
        replace ho := OM.else_ok ho
        obtain ⟨hsh, ho⟩ := ho
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hsh
        obtain ⟨τ₁, rfl, rfl, hin, rfl⟩ := primShape_sliceUpdate hsh.1
        cases hin
        replace ho := OM.else_ok ho
        obtain ⟨-, ho⟩ := ho
        replace ho := OM.else_ok ho
        obtain ⟨hali, ho⟩ := ho
        cases OM.pure_ok ho
        have hdeep' := hdeep
        simp only [List.headD_cons] at hdeep'
        -- the element shares no cell with the slice
        have hdis : inter (rss.headD []) (rss.getD 2 []) = false := by
          simpa [hdeep', elemPos] using hali
        generalize hxs : args.denote env = xs at hms hv
        cases xs with
        | cons s xs =>
          cases xs with
          | cons i xs =>
            cases xs with
            | cons x xs =>
              cases xs with
              | nil =>
                obtain ⟨hms0, hms'⟩ := ofMs_cons_inv h hms
                obtain ⟨hmi, hms''⟩ := ofMs_cons_inv h hms'
                obtain ⟨hmx, -⟩ := ofMs_cons_inv h hms''
                obtain ⟨ms₀, hseg, hxs'⟩ := ofM_deep_slice hms0
                have hroot0 : Rooted ρ (rss.headD []) (.deep (.view ℓ off len) inner) := hroot.head
                have hroot2 : Rooted ρ (rss.getD 2 []) mx := hroot.third
                obtain ⟨r₀, hr₀, hρ⟩ := hroot0 ℓ (by simp [MVal.locs])
                have hℓx : ℓ ∉ mx.locs := fun hℓ => by
                  obtain ⟨r₁, hr₁, hρ₁⟩ := hroot2 ℓ hℓ
                  rw [hρ] at hρ₁
                  cases hρ₁
                  exact inter_false hdis r₀ hr₀ hr₁
                obtain ⟨_, _, _, _, hℓin, _⟩ := Heap.segN_some hseg
                have hlen := Heap.segN_length hseg
                simp only [Env.toHList] at hv
                have hv' := (ofResult_eq_some _ _).mp hv
                change Slice.update s i x = .ok v at hv'
                unfold Slice.update at hv'
                split at hv'
                · exact absurd hv' fail_not_ok
                · rename_i y hy
                  simp only [Result.ok.injEq] at hv'
                  subst hv'
                  have hi : i.val < len := by
                    have := (List.getElem?_eq_some_iff.mp hy).1
                    rw [← hlen, ← ofML_length hxs']
                    exact this
                  obtain ⟨h', hst, hseg', hlen', _, hne⟩ := Heap.storeN_ok mx hseg hi hℓx
                  simp only [usize?_of_ofM hmi, Option.bind_some, hi, ite_true, hst,
                    Option.map_some, Option.some.injEq] at hpm
                  subst hpm
                  have hxs'' := ofML_store (h' := h') hseg hxs' hmx (fun ℓ' hℓ' =>
                    hne ℓ' (fun he => by
                      subst he
                      rcases List.mem_append.mp hℓ' with hℓ' | hℓ'
                      · exact hℓin hℓ'
                      · exact hℓx hℓ')) i.val
                  refine ⟨_, h', ρ, rfl, ?_, fun ℓ' hℓ' => ?_,
                    Step.of_store hd hlen' hne hρ (List.mem_append_right _ hr₀)⟩
                  · simp only [ofM, hseg', hxs'', Option.bind_some]
                    rw [sliceOf_of_le (by simp)]
                  · simp only [MVal.locs, List.mem_append, List.mem_singleton] at hℓ'
                    rcases hℓ' with rfl | hℓ' | hℓ'
                    · exact ⟨r₀, List.mem_append_left _ hr₀, hρ⟩
                    · obtain ⟨r', hr', hρ'⟩ := hroot0 ℓ' (by simp [MVal.locs, hℓ'])
                      exact ⟨r', List.mem_append_left _ hr', hρ'⟩
                    · obtain ⟨r', hr', hρ'⟩ := hroot2 ℓ' hℓ'
                      exact ⟨r', List.mem_append_right _ (by simpa [hdeep', elemPos] using hr'), hρ'⟩
      · -- `Vec::push` of an element which holds views: its memory value is stored
        rename_i ℓ len cap inner mx
        split at hpm
        swap
        · cases hpm
        rename_i hdeep
        unfold ownCall at ho
        dsimp only at ho
        replace ho := OM.else_ok ho
        obtain ⟨hsh, ho⟩ := ho
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hsh
        obtain ⟨τ₁, rfl, rfl, hin, rfl⟩ := primShape_vecPush hsh.1
        cases hin
        replace ho := OM.else_ok ho
        obtain ⟨-, ho⟩ := ho
        replace ho := OM.else_ok ho
        obtain ⟨hali, ho⟩ := ho
        cases OM.pure_ok ho
        -- the element shares no cell with the vector
        have hdeep' := hdeep
        simp only [List.headD_cons] at hdeep'
        have hdis : inter (rss.headD []) (rss.getD 1 []) = false := by
          simpa [hdeep', elemPos] using hali
        generalize hxs : args.denote env = xs at hms hv
        cases xs with
        | cons w xs =>
          cases xs with
          | cons x xs =>
            cases xs with
            | nil =>
              obtain ⟨hms0, hms'⟩ := ofMs_cons_inv h hms
              obtain ⟨hmx, -⟩ := ofMs_cons_inv h hms'
              obtain ⟨ms₀, hseg, hxs'⟩ := ofM_deep_vec hms0
              have hroot0 : Rooted ρ (rss.headD []) (.deep (.vec ℓ len cap) inner) := hroot.head
              have hroot1 : Rooted ρ (rss.getD 1 []) mx := hroot.snd
              obtain ⟨r₀, hr₀, hρ⟩ := hroot0 ℓ (by simp [MVal.locs])
              have hℓx : ℓ ∉ mx.locs := fun hℓ => by
                obtain ⟨r₁, hr₁, hρ₁⟩ := hroot1 ℓ hℓ
                rw [hρ] at hρ₁
                cases hρ₁
                exact inter_false hdis r₀ hr₀ hr₁
              obtain ⟨all, hnest, -, -, hℓin, hin⟩ := Heap.segN_some hseg
              have hℓ : ℓ < h.length := Heap.lt_of_nest hnest
              have hlen : ms₀.length = len := Heap.segN_length hseg
              -- the cells of the elements are old cells, away from the buffer
              have hold : ∀ ℓ' ∈ inner ++ mx.locs, ℓ' < h.length ∧ ℓ' ≠ ℓ := by
                intro ℓ' hℓ'
                rcases List.mem_append.mp hℓ' with hℓ' | hℓ'
                · obtain ⟨r', _, hρ'⟩ := hroot0 ℓ' (by simp [MVal.locs, hℓ'])
                  exact ⟨hd ℓ' r' hρ', fun he => hℓin (he ▸ hℓ')⟩
                · obtain ⟨r', _, hρ'⟩ := hroot1 ℓ' hℓ'
                  exact ⟨hd ℓ' r' hρ', fun he => hℓx (he ▸ hℓ')⟩
              -- the model
              simp only [Env.toHList] at hv
              have hv' := (ofResult_eq_some _ _).mp hv
              change alloc.vec.Vec.push w x = .ok v at hv'
              unfold alloc.vec.Vec.push at hv'
              dsimp only at hv'
              split at hv'
              swap
              · exact absurd hv' fail_not_ok
              rename_i hbd
              simp only [Result.ok.injEq] at hv'
              have hvv : v.val = w.val ++ [x] := by
                rw [← hv', alloc.vec.Vec.from_val, List.concat_eq_append]
              have hmax : (w.val ++ [x]).length ≤ Usize.max := by
                rw [← hvv]
                exact v.property
              clear hv' hbd
              simp only [hseg, Option.map_some, Option.some.injEq] at hpm
              -- the new vector, in a heap which holds the elements at `ℓ'` and the same at
              -- the cells they refer to
              have hfin : ∀ (h' : Heap) (ℓ' c' : Nat), h'.nest ℓ' = some (ms₀ ++ [mx]) →
                  ℓ' ∉ inner ++ mx.locs → (∀ ℓ'' ∈ inner ++ mx.locs, h'.slot ℓ'' = h.slot ℓ'') →
                  ofM σ h' (.adt (.builtin .vec) [τ₁] [])
                    (.deep (.vec ℓ' (len + 1) c') (inner ++ mx.locs)) = some v := by
                intro h' ℓ' c' hn hnot hsame
                have hseg' : h'.segN ℓ' 0 (len + 1) (inner ++ mx.locs) = some (ms₀ ++ [mx]) := by
                  have := Heap.segN_of_nest hn (off := 0) (len := len + 1) (inner := inner ++ mx.locs)
                    (by simp [hlen]) hnot (by
                      intro ℓ'' hℓ''
                      rw [List.drop_zero, List.take_of_length_le (by simp [hlen])] at hℓ''
                      obtain ⟨m', hm', hℓm⟩ := MVal.mem_locsL.mp hℓ''
                      rcases List.mem_append.mp hm' with hm' | hm'
                      · exact List.mem_append_left _ (hin ℓ'' (MVal.mem_locsL.mpr ⟨m', hm', hℓm⟩))
                      · simp only [List.mem_singleton] at hm'
                        subst hm'
                        exact List.mem_append_right _ hℓm)
                  rwa [List.drop_zero, List.take_of_length_le (by simp [hlen])] at this
                rw [ofM_deep_vec_of hseg' (ofML_push hseg hxs' hmx hsame) hmax]
                congr 1
                rw [alloc.vec.Vec.eq_iff, hvv]
                simp [alloc.vec.Vec.val]
              by_cases hcap : len < cap
              · simp only [hcap, ite_true] at hpm
                subst hpm
                refine ⟨_, _, ρ, rfl, hfin _ ℓ cap (Heap.nest_putN_self h _ hℓ)
                    (fun hℓ' => (hold ℓ hℓ').2 rfl)
                    (fun ℓ'' hℓ'' => Heap.slot_putN_ne h _ (Ne.symm (hold ℓ'' hℓ'').2)),
                  fun ℓ' hℓ' => ?_, Step.putN hd _ hρ (List.mem_append_right _ hr₀)⟩
                -- the buffer and the cells of the old elements, those of the new one
                simp only [MVal.locs, List.mem_append, List.mem_singleton] at hℓ'
                rcases hℓ' with rfl | hℓ' | hℓ'
                · exact ⟨r₀, List.mem_append_left _ hr₀, hρ⟩
                · obtain ⟨r', hr', hρ'⟩ := hroot0 ℓ' (by simp [MVal.locs, hℓ'])
                  exact ⟨r', List.mem_append_left _ hr', hρ'⟩
                · obtain ⟨r', hr', hρ'⟩ := hroot1 ℓ' hℓ'
                  exact ⟨r', List.mem_append_right _ (by simpa [hdeep', elemPos] using hr'), hρ'⟩
              · simp only [hcap, ite_false] at hpm
                subst hpm
                have hs₁ := Step.allocN (ρ := ρ) hd (ms₀ ++ [mx]) r₀ (S ++ rss.headD [])
                have hs₂ := Step.putN hs₁.dom (ℓ := ℓ) none (by simp [Nat.ne_of_lt hℓ, hρ])
                  (List.mem_append_right S hr₀)
                have hnest' : ((h.allocN (ms₀ ++ [mx])).putN ℓ none).nest h.length =
                    some (ms₀ ++ [mx]) := by
                  rw [Heap.nest_putN_ne _ _ (Nat.ne_of_lt hℓ), Heap.nest_allocN_self]
                refine ⟨_, _, _, rfl, hfin _ h.length _ hnest'
                    (fun hℓ' => Nat.lt_irrefl _ (hold _ hℓ').1)
                    (fun ℓ'' hℓ'' => by
                      rw [Heap.slot_putN_ne _ _ (Ne.symm (hold ℓ'' hℓ'').2),
                        Heap.slot_allocN_lt _ _ (hold ℓ'' hℓ'').1]),
                  fun ℓ' hℓ' => ?_,
                  (hs₁.trans hs₂).mono (fun y hy => (List.mem_append.mp hy).elim id id)⟩
                simp only [MVal.locs, List.mem_append, List.mem_singleton] at hℓ'
                rcases hℓ' with rfl | hℓ' | hℓ'
                · exact ⟨r₀, List.mem_append_left _ hr₀, by simp⟩
                · obtain ⟨r', hr', hρ'⟩ := hroot0 ℓ' (by simp [MVal.locs, hℓ'])
                  exact ⟨r', List.mem_append_left _ hr', by
                    simp [Nat.ne_of_lt (hd ℓ' r' hρ'), hρ']⟩
                · obtain ⟨r', hr', hρ'⟩ := hroot1 ℓ' hℓ'
                  exact ⟨r', List.mem_append_right _ (by simpa [hdeep', elemPos] using hr'), by
                    simp [Nat.ne_of_lt (hd ℓ' r' hρ'), hρ']⟩
      · cases hpm

omit [TVars N] [TypeNames N] in
theorem borrowShape_slice {targs : List (Ty N)} {cargs : List CArg} {inputs : List (Ty N)} {α : Ty N}
    (h : borrowShape .slice targs cargs inputs α = true) :
    ∃ τ, targs = [τ] ∧ cargs = [] ∧ inputs = [.slice τ, .scalar (.u .Usize)] ∧
      α = .tuple [τ, .arrow τ (.slice τ)] := by
  unfold borrowShape at h
  split at h <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hi, hc⟩, ha⟩ := h
    split at hi
    · split at ha
      · simp only [Bool.and_eq_true] at hi ha
        exact ⟨_, rfl, hc, by rw [isSliceOf_eq hi.1, isUsize_eq hi.2],
          by rw [Ty.eq_of_beq ha.1.1, Ty.eq_of_beq ha.1.2, isSliceOf_eq ha.2]⟩
      · contradiction
    · contradiction

omit [TVars N] [TypeNames N] in
theorem borrowShape_vec {targs : List (Ty N)} {cargs : List CArg} {inputs : List (Ty N)} {α : Ty N}
    (h : borrowShape .vec targs cargs inputs α = true) :
    ∃ τ, targs = [τ] ∧ cargs = [] ∧ inputs = [.adt (.builtin .vec) [τ] [], .scalar (.u .Usize)] ∧
      α = .tuple [τ, .arrow τ (.adt (.builtin .vec) [τ] [])] := by
  unfold borrowShape at h
  split at h <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hi, hc⟩, ha⟩ := h
    split at hi
    · split at ha
      · simp only [Bool.and_eq_true] at hi ha
        exact ⟨_, rfl, hc, by rw [isVecOf_eq hi.1, isUsize_eq hi.2],
          by rw [Ty.eq_of_beq ha.1.1, Ty.eq_of_beq ha.1.2, isVecOf_eq ha.2]⟩
      · contradiction
    · contradiction

omit [TVars N] [TypeNames N] in
theorem borrowShape_arraySlice {targs : List (Ty N)} {cargs : List CArg} {inputs : List (Ty N)}
    {α : Ty N} (h : borrowShape .arraySlice targs cargs inputs α = true) :
    ∃ τ k, targs = [τ] ∧ cargs = [k] ∧ inputs = [.array τ k] ∧
      α = .tuple [.slice τ, .arrow (.slice τ) (.array τ k)] := by
  unfold borrowShape at h
  split at h <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true] at h
    obtain ⟨hsh, ha⟩ := h
    obtain ⟨τ', k, ht, hc, hi⟩ := arrayShape_eq hsh
    cases ht
    subst hc hi
    split at ha
    · rename_i heq
      simp only [Bool.and_eq_true] at ha
      cases heq
      exact ⟨_, _, rfl, rfl, rfl, by rw [isSliceOf_eq ha.1.1, isSliceOf_eq ha.1.2, Ty.eq_of_beq ha.2]⟩
    · contradiction

omit [TVars N] [TypeNames N] in
theorem borrowShape_arraySubslice {targs : List (Ty N)} {cargs : List CArg} {inputs : List (Ty N)}
    {α : Ty N} (h : borrowShape .arraySubslice targs cargs inputs α = true) :
    ∃ τ k, targs = [τ] ∧ cargs = [k] ∧
      inputs = [.array τ k, .adt (.builtin .range) [.scalar (.u .Usize)] []] ∧
      α = .tuple [.slice τ, .arrow (.slice τ) (.array τ k)] := by
  unfold borrowShape at h
  split at h <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true] at h
    obtain ⟨hsh, ha⟩ := h
    split at hsh
    · rename_i k τ' k' r
      simp only [Bool.and_eq_true, beq_iff_eq] at hsh
      obtain ⟨⟨hb, rfl⟩, hr⟩ := hsh
      rw [Ty.eq_of_beq hb, isRangeUsize_eq hr] at ha ⊢
      split at ha
      · rename_i heq
        simp only [Bool.and_eq_true] at ha
        cases heq
        exact ⟨_, _, rfl, rfl, rfl, by rw [isSliceOf_eq ha.1.1, isSliceOf_eq ha.1.2, Ty.eq_of_beq ha.2]⟩
      · contradiction
    · contradiction

omit [TVars N] [TypeNames N] [DecidableEq N] in
/-- `&mut a[i..j]` in the model: within the array, the elements of the range -/
theorem array_index_range_mut_ok {α : Type} {n : Usize} (a : Std.Array α n) (r : core.ops.range.Range Usize)
    (x : Slice α × (Slice α → Std.Array α n))
    (h : core.array.Array.index_mut
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice α)) a r = .ok x) :
    r.start.val ≤ r.end.val ∧ r.end.val ≤ a.val.length ∧
      x.1.val = (a.val.drop r.start.val).take (r.end.val - r.start.val) := by
  unfold core.array.Array.index_mut at h
  simp only [core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeUsizeSlice, core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at h
  split at h
  · rename_i hb
    simp only [bind_tc_ok, Result.ok.injEq] at h
    subst h
    have hl : (Array.to_slice a).val = a.val := by simp [Array.to_slice]
    refine ⟨by scalar_tac, by simp [Slice.length, hl] at hb; scalar_tac, ?_⟩
    simp [hl, List.slice]
  · simp at h

/-- A mutable borrow, from the memory values of its arguments -/
theorem borrow_ok {Γ : List (Ty N)} {inputs : List (Ty N)} (args : IExprs N F G σ Γ inputs)
    (m : MutIndex) (targs : List (Ty N)) (cargs : List CArg) (α : Ty N)
    (h₁ : Tys.denote σ inputs =
      Tys.denote (Ty.argEnv σ targs cargs) (Prim.def (N := N) m.prim).sig.inputs)
    (h₂ : Ty.denote (Ty.argEnv σ targs cargs) (Prim.def (N := N) m.prim).sig.output =
      Ty.denote σ (.result α))
    {rss : List (List Nat)} {n : Nat} {rb : List Nat × Nat}
    (ho : ownBorrow m targs cargs inputs α rss n = .ok rb)
    {ρ : Nat → Option Nat} {env : Env N σ Γ} {h : Heap} {ms : List MVal} {x : α.denote σ}
    (hd : Dom ρ h) (hms : ofMs σ h inputs ms = some (args.denote env)) (hroot : RootedL ρ rss ms)
    (hx : Option.ofResult (h₂ ▸ m.borrow (Ty.argEnv σ targs cargs) (h₁ ▸ (args.denote env).toHList) :
      Ty.denote σ (.result α)) = some x) :
    ∃ mb h' ρ',
      (borrowM σ m inputs ms h).getD ((ofMs σ h inputs ms).bind fun xs =>
        (Option.ofResult (h₂ ▸ m.borrow (Ty.argEnv σ targs cargs) (h₁ ▸ xs.toHList) :
          Ty.denote σ (.result α))).map fun v => (toM σ α v, h)) = some (mb, h') ∧
      ofM σ h' α mb = some x ∧ Rooted ρ' rb.1 mb ∧ Step ρ h ρ' h' [] := by
    cases hbm : borrowM σ m inputs ms h with
  | none =>
    -- the borrow of the model, held by value
    exact ⟨toM σ α x, h, ρ, by simp [hms, hx], ofM_toM σ h α x, Rooted.of_locs_nil (locs_toM σ α x),
      Step.refl hd _⟩
  | some res =>
    simp only [Option.getD_some]
    unfold borrowM at hbm
    split at hbm
    · -- an element of a slice: the element and its setter
      rename_i ct ity ℓ off len mi
      simp only [ownBorrow] at ho
      split at ho
      · rename_i hsh
        cases OM.pure_ok ho
        obtain ⟨τ, rfl, rfl, hin, rfl⟩ := borrowShape_slice hsh
        cases hin
        generalize hxs : args.denote env = xs at hms hx
        cases xs with
        | cons s xs =>
          cases xs with
          | cons i xs =>
            cases xs with
            | nil =>
              obtain ⟨hms0, hms'⟩ := ofMs_cons_inv h hms
              obtain ⟨hmi, -⟩ := ofMs_cons_inv h hms'
              simp only [ofM] at hms0
              have hseg := readSlice_val hms0
              have hlen := Heap.seg_length hseg
              simp only [Env.toHList] at hx
              have hx' := (ofResult_eq_some _ _).mp hx
              change Std.bind (Slice.index_usize s i) (fun y => Result.ok (y, Slice.set s i)) = .ok x at hx'
              obtain ⟨y, hy, hk⟩ := IR.bind_ok_inv hx'
              simp only [Result.ok.injEq] at hk
              subst hk
              unfold Slice.index_usize at hy
              split at hy
              · exact absurd hy fail_not_ok
              · rename_i z hz
                simp only [Result.ok.injEq] at hy
                subst hy
                have hget : s.val[i.val]? = some z := by simpa using hz
                have hi : i.val < len := by
                  have := (List.getElem?_eq_some_iff.mp hget).1
                  omega
                have hroot' : Rooted ρ (rss.headD []) (.view ℓ off len) := hroot.head
                simp only [usize?_of_ofM hmi, Ty.elem, hseg, Option.bind_some] at hbm
                refine ⟨.pair (.val z) (.setter (.view ℓ off len) i), h, ρ, ?_, ?_,
                  fun ℓ' hℓ' => hroot' ℓ' (by simpa [MVal.locs] using hℓ'), Step.refl hd _⟩
                · rw [← Option.some.inj hbm]
                  show Option.map (fun y => ((MVal.val y).pair ((MVal.view ℓ off len).setter i), h))
                    (s.val[i.val]?) = _
                  rw [hget]
                  rfl
                · simp only [ofM, ofMT, Ty.isSlice, ite_true, Ty.elem, hms0, Option.bind_some, hi]
                  rw [ofM_val_self, castTo_self]
                  rfl
      · cases ho
    · -- an element of a vector
      rename_i ct ity ℓ len cap mi
      simp only [ownBorrow] at ho
      split at ho
      · rename_i hsh
        cases OM.pure_ok ho
        obtain ⟨τ, rfl, rfl, hin, rfl⟩ := borrowShape_vec hsh
        cases hin
        generalize hxs : args.denote env = xs at hms hx
        cases xs with
        | cons w xs =>
          cases xs with
          | cons i xs =>
            cases xs with
            | nil =>
              obtain ⟨hms0, hms'⟩ := ofMs_cons_inv h hms
              obtain ⟨hmi, -⟩ := ofMs_cons_inv h hms'
              simp only [ofM, TypeRef.isVec, ite_true, List.headD_cons] at hms0
              cases hs : readSlice h (τ.denote σ) ℓ 0 len with
              | none => simp [hs] at hms0
              | some s =>
                simp only [hs, Option.bind_some] at hms0
                rw [castTo_self] at hms0
                cases hms0
                have hseg := readSlice_val hs
                have hlen := Heap.seg_length hseg
                simp only [Env.toHList] at hx
                have hx' := (ofResult_eq_some _ _).mp hx
                change Std.bind (Slice.index_usize s i)
                  (fun y => Result.ok (y, alloc.vec.Vec.set (⟨s⟩ : alloc.vec.Vec (τ.denote σ)) i)) = .ok x at hx'
                obtain ⟨y, hy, hk⟩ := IR.bind_ok_inv hx'
                simp only [Result.ok.injEq] at hk
                subst hk
                unfold Slice.index_usize at hy
                split at hy
                · exact absurd hy fail_not_ok
                · rename_i z hz
                  simp only [Result.ok.injEq] at hy
                  subst hy
                  have hget : s.val[i.val]? = some z := by simpa using hz
                  have hi : i.val < len := by
                    have := (List.getElem?_eq_some_iff.mp hget).1
                    omega
                  have hroot' : Rooted ρ (rss.headD []) (.vec ℓ len cap) := hroot.head
                  simp only [usize?_of_ofM hmi, Ty.elem, List.headD_cons, hseg, Option.bind_some] at hbm
                  refine ⟨.pair (.val z) (.setter (.vec ℓ len cap) i), h, ρ, ?_, ?_,
                    fun ℓ' hℓ' => hroot' ℓ' (by simpa [MVal.locs] using hℓ'), Step.refl hd _⟩
                  · rw [← Option.some.inj hbm]
                    show Option.map (fun y => ((MVal.val y).pair ((MVal.vec ℓ len cap).setter i), h))
                      (s.val[i.val]?) = _
                    rw [hget]
                    rfl
                  · simp only [ofM, ofMT, Ty.isVec, TypeRef.isVec, ite_true, Ty.elem, List.headD_cons, hs,
                      Option.bind_some, hi]
                    rw [ofM_val_self, castTo_self]
                    rfl
      · cases ho
    · -- an array as a slice: a view of a new cell, and the function writing a slice back
      rename_i τ₀ k₀ ma
      simp only [ownBorrow] at ho
      replace ho := (OM.else_ok ho).2
      split at ho
      · rename_i hsh
        cases OM.pure_ok ho
        obtain ⟨τ, k, rfl, rfl, hin, rfl⟩ := borrowShape_arraySlice hsh
        cases hin
        generalize hxs : args.denote env = xs at hms hx
        cases xs with
        | cons a xs =>
          cases xs with
          | nil =>
            obtain ⟨hma, -⟩ := ofMs_cons_inv h hms
            simp only [Env.toHList] at hx
            have hx' := (ofResult_eq_some _ _).mp hx
            change Result.ok (Array.to_slice a, Array.from_slice a) = .ok x at hx'
            simp only [Result.ok.injEq] at hx'
            subst hx'
            simp only [hma, Option.map_some, Option.some.injEq] at hbm
            subst hbm
            refine ⟨_, _, fun ℓ => if ℓ = h.length then some n else ρ ℓ, rfl, ?_, ?_,
              Step.alloc hd _ n _⟩
            · simp only [ofM, ofMT]
              rw [readSlice_alloc h a.val (by simp; scalar_tac)]
              simp only [Option.bind_some]
              rw [castTo_self]
              rfl
            · intro ℓ hℓ
              simp only [MVal.locs, List.append_nil, List.mem_singleton] at hℓ
              subst hℓ
              exact ⟨n, by simp, by simp⟩
      · cases ho
    · -- the elements of a range of an array: a view of a new cell at the start of the range,
      -- and the backward function of the model
      rename_i τ₀ k₀ ity ma mr
      simp only [ownBorrow] at ho
      replace ho := (OM.else_ok ho).2
      split at ho
      · rename_i hsh
        cases OM.pure_ok ho
        obtain ⟨τ, k, rfl, rfl, hin, rfl⟩ := borrowShape_arraySubslice hsh
        cases hin
        generalize hxs : args.denote env = xs at hms hx
        cases xs with
        | cons a xs =>
          cases xs with
          | cons r xs =>
            cases xs with
            | nil =>
              obtain ⟨hma, hms'⟩ := ofMs_cons_inv h hms
              obtain ⟨hmr, -⟩ := ofMs_cons_inv h hms'
              simp only [Env.toHList] at hx
              have hx' := (ofResult_eq_some _ _).mp hx
              change core.array.Array.index_mut
                (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice _)) a r =
                  .ok x at hx'
              obtain ⟨hse, hel, hval⟩ := array_index_range_mut_ok a r x hx'
              simp only [hma, hmr, Option.bind_some] at hbm
              rw [(ofResult_eq_some _ _).mpr hx', Option.map_some, Option.some.injEq] at hbm
              subst hbm
              refine ⟨_, _, fun ℓ => if ℓ = h.length then some n else ρ ℓ, rfl, ?_, ?_,
                Step.alloc hd _ n _⟩
              · simp only [ofM, ofMT]
                rw [readSlice_alloc_at h a.val _ _ (by omega) (by
                  have := x.1.property; rw [hval] at this; exact this)]
                simp only [Option.bind_some, castTo_self, Option.map_some]
                congr 1
                obtain ⟨s, f⟩ := x
                congr 1
                exact ((Slice.eq_iff _ _).mpr (by rw [Slice.from_val]; exact hval.symm))
              · intro ℓ hℓ
                simp only [MVal.locs, List.append_nil, List.mem_singleton] at hℓ
                subst hℓ
                exact ⟨n, by simp, by simp⟩
      · cases ho
    · -- an element of a slice of memory values: its memory value, and its setter
      rename_i ct ity ℓ off len inner mi
      split at hbm
      swap
      · cases hbm
      rename_i hdeep
      simp only [ownBorrow] at ho
      split at ho
      swap
      · cases ho
      rename_i hsh
      cases OM.pure_ok ho
      obtain ⟨τ, rfl, rfl, hin, rfl⟩ := borrowShape_slice hsh
      cases hin
      generalize hxs : args.denote env = xs at hms hx
      cases xs with
      | cons s xs =>
        cases xs with
        | cons i xs =>
          cases xs with
          | nil =>
            obtain ⟨hms0, hms'⟩ := ofMs_cons_inv h hms
            obtain ⟨hmi, -⟩ := ofMs_cons_inv h hms'
            obtain ⟨ms₀, hseg, hxs'⟩ := ofM_deep_slice hms0
            simp only [Env.toHList] at hx
            have hx' := (ofResult_eq_some _ _).mp hx
            change Std.bind (Slice.index_usize s i) (fun y => Result.ok (y, Slice.set s i)) = .ok x at hx'
            obtain ⟨y, hy, hk⟩ := IR.bind_ok_inv hx'
            simp only [Result.ok.injEq] at hk
            subst hk
            have hget := sliceIndex_ok hy
            have hlen := Heap.segN_length hseg
            have hi : i.val < ms₀.length := by
              have := (List.getElem?_eq_some_iff.mp hget).1
              rw [← ofML_length hxs']
              exact this
            have hi' : i.val < len := by omega
            obtain ⟨z, hz, hmz, -⟩ := ofML_getElem hxs' i.val ms₀[i.val] (List.getElem?_eq_getElem hi)
            rw [hget] at hz
            cases hz
            have hroot' : Rooted ρ (rss.headD []) (.deep (.view ℓ off len) inner) := hroot.head
            simp only [usize?_of_ofM hmi, Option.bind_some, hseg, List.getElem?_eq_getElem hi,
              Option.map_some, Option.some.injEq] at hbm
            subst hbm
            refine ⟨_, h, ρ, rfl, ?_, fun ℓ' hℓ' => hroot' ℓ' ?_, Step.refl hd _⟩
            · simp only [ofM, ofMT, hmz, Option.bind_some, Ty.isSlice, ite_true, Ty.elem, hseg, hxs',
                sliceOf_slice, hi']
              rw [castTo_self]
              rfl
            · simp only [MVal.locs, List.mem_append, List.mem_singleton] at hℓ' ⊢
              rcases hℓ' with hℓ' | hℓ' | hℓ'
              · exact Or.inr (Heap.segN_locs hseg (List.getElem?_eq_getElem hi) ℓ' hℓ')
              · exact Or.inl hℓ'
              · exact Or.inr hℓ'
    · -- an element of a vector of memory values
      rename_i ct ity ℓ len cap inner mi
      split at hbm
      swap
      · cases hbm
      rename_i hdeep
      simp only [ownBorrow] at ho
      split at ho
      swap
      · cases ho
      rename_i hsh
      cases OM.pure_ok ho
      obtain ⟨τ, rfl, rfl, hin, rfl⟩ := borrowShape_vec hsh
      cases hin
      generalize hxs : args.denote env = xs at hms hx
      cases xs with
      | cons w xs =>
        cases xs with
        | cons i xs =>
          cases xs with
          | nil =>
            obtain ⟨hms0, hms'⟩ := ofMs_cons_inv h hms
            obtain ⟨hmi, -⟩ := ofMs_cons_inv h hms'
            obtain ⟨ms₀, hseg, hxs'⟩ := ofM_deep_vec hms0
            simp only [Env.toHList] at hx
            have hx' := (ofResult_eq_some _ _).mp hx
            change Std.bind (Slice.index_usize w.slice i)
              (fun y => Result.ok (y, alloc.vec.Vec.set w i)) = .ok x at hx'
            obtain ⟨y, hy, hk⟩ := IR.bind_ok_inv hx'
            simp only [Result.ok.injEq] at hk
            subst hk
            have hget : w.val[i.val]? = some y := sliceIndex_ok hy
            have hlen := Heap.segN_length hseg
            have hi : i.val < ms₀.length := by
              have := (List.getElem?_eq_some_iff.mp hget).1
              rw [← ofML_length hxs']
              exact this
            have hi' : i.val < len := by omega
            obtain ⟨z, hz, hmz, -⟩ := ofML_getElem hxs' i.val ms₀[i.val] (List.getElem?_eq_getElem hi)
            rw [hget] at hz
            cases hz
            have hroot' : Rooted ρ (rss.headD []) (.deep (.vec ℓ len cap) inner) := hroot.head
            simp only [usize?_of_ofM hmi, Option.bind_some, hseg, List.getElem?_eq_getElem hi,
              Option.map_some, Option.some.injEq] at hbm
            subst hbm
            have hws : sliceOf w.val = some w.slice := sliceOf_slice w.slice
            refine ⟨_, h, ρ, rfl, ?_, fun ℓ' hℓ' => hroot' ℓ' ?_, Step.refl hd _⟩
            · simp only [ofM, ofMT, hmz, Option.bind_some, Ty.isVec, TypeRef.isVec, ite_true, Ty.elem,
                List.headD_cons, hseg, hxs', hws, hi']
              rw [castTo_self]
              rfl
            · simp only [MVal.locs, List.mem_append, List.mem_singleton] at hℓ' ⊢
              rcases hℓ' with hℓ' | hℓ' | hℓ'
              · exact Or.inr (Heap.segN_locs hseg (List.getElem?_eq_getElem hi) ℓ' hℓ')
              · exact Or.inl hℓ'
              · exact Or.inr hℓ'
    · cases hbm

omit [DecidableEq N] in
/-- The payload of a `ControlFlow` memory value -/
theorem cfM_ok {h : Heap} {α β : Ty N} {m : MVal} {x : (Ty.controlFlow α β).denote σ}
    (hx : ofM σ h (.controlFlow α β) m = some x) :
    match x with
    | .cont a => ∃ m', cfM σ α β m = some (.inl m') ∧ ofM σ h α m' = some a ∧ ∀ ℓ ∈ m'.locs, ℓ ∈ m.locs
    | .done b => ∃ m', cfM σ α β m = some (.inr m') ∧ ofM σ h β m' = some b ∧ ∀ ℓ ∈ m'.locs, ℓ ∈ m.locs := by
  cases m with
  | val y =>
    simp only [ofM] at hx
    have hy := hx
    cases x with
    | cont a =>
      exact ⟨toM σ α a, by simp [cfM, hy], ofM_toM σ h α a, by simp [locs_toM]⟩
    | done b =>
      exact ⟨toM σ β b, by simp [cfM, hy], ofM_toM σ h β b, by simp [locs_toM]⟩
  | cont a =>
    simp only [ofM] at hx
    cases ha : ofM σ h α a with
    | none => simp [ha] at hx
    | some y =>
      simp only [ha, Option.map_some, Option.some.injEq] at hx
      subst hx
      exact ⟨a, rfl, ha, fun ℓ hℓ => by simpa [MVal.locs] using hℓ⟩
  | done b =>
    simp only [ofM] at hx
    cases hb : ofM σ h β b with
    | none => simp [hb] at hx
    | some y =>
      simp only [hb, Option.map_some, Option.some.injEq] at hx
      subst hx
      exact ⟨b, rfl, hb, fun ℓ hℓ => by simpa [MVal.locs] using hℓ⟩
  | _ => simp [ofM] at hx

theorem mem_all_contains {a b : List Nat} (h : a.all b.contains = true) : ∀ r ∈ a, r ∈ b := by
  intro r hr
  simp only [List.all_eq_true, List.contains_iff_mem] at h
  simpa using h r hr

/-- The outcome of a statement of value `v` -/
def ExecOK (ρ : Nat → Option Nat) (h : Heap) (τ : Ty N) (v : τ.denote σ) (rs S : List Nat)
    (res : Option (MVal × Heap)) : Prop :=
  ∃ m h' ρ', res = some (m, h') ∧ ofM σ h' τ m = some v ∧ Rooted ρ' rs m ∧ Step ρ h ρ' h' S

include HC in
theorem execM_ok_aux : ∀ k : Nat,
    (∀ {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G σ Γ τ), sizeOf s ≤ k →
      ∀ {ctx : List VInfo} {n : Nat} {r : Res}, ownStmt oracle ctx n s = .ok r →
      ∀ {ρ : Nat → Option Nat} {env : Env N σ Γ} {me : List MVal} {h : Heap} {v : τ.value.denote σ},
      Inv ρ h env ctx me → Dom ρ h → s.execU env = some v →
      ExecOK ρ h τ.value v r.roots r.stored (s.execM I me h)) ∧
    (∀ {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N}
      (brs : SBranches N F G σ Γ shape τ), sizeOf brs ≤ k →
      ∀ {fr : List Nat} {ctx : List VInfo} {n : Nat} {r : Res}, ownBranches oracle fr ctx n brs = .ok r →
      ∀ (i : Nat) {ρ : Nat → Option Nat} {env : Env N σ Γ} {me : List MVal} {h : Heap}
        (v : τ.value.denote σ), Inv ρ h env ctx me → Dom ρ h →
      Alts.all (Alts.map (fun p : (Nat × List (Dyn N σ)) × Option (τ.value.denote σ) =>
          p.2 = some v → ∃ j, p.1.1 = i + j ∧ ∃ b h₁, bindDyns σ p.1.2 h = some (b, h₁) ∧
            ExecOK ρ h τ.value v r.roots r.stored (brs.execM I j (b ++ me) h₁))
        (Alts.zip (tagAlts σ i shape) (brs.execU env)))) ∧
    -- the branch of a variant, on the fields of a structure held with them
    (∀ {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N}
      (brs : SBranches N F G σ Γ shape τ), sizeOf brs ≤ k →
      ∀ {fr : List Nat} {ctx : List VInfo} {n : Nat} {r : Res}, ownBranches oracle fr ctx n brs = .ok r →
      ∀ (j : Nat) (hj : j < shape.length) {ρ : Nat → Option Nat} {env : Env N σ Γ} {me : List MVal}
        {h : Heap} {v : τ.value.denote σ} {ms : List MVal} {ys : Env N σ (shape.getD j [])},
        ofMs σ h (shape.getD j []) ms = some ys → (∀ m ∈ ms, Rooted ρ fr m) →
        Inv ρ h env ctx me → Dom ρ h →
        Fn.apply (Alts.getV σ shape j hj (brs.execU env)) ys.toHList = some v →
        ∃ b h₁, bindParams σ (shape.getD j []) ms h = some (b, h₁) ∧
          ExecOK ρ h τ.value v r.roots r.stored (brs.execM I j (b ++ me) h₁))
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · intro Γ τ s hn; cases s <;> simp at hn
    · intro Γ shape τ brs hn; cases brs <;> simp at hn
    · intro Γ shape τ brs hn; cases brs <;> simp at hn
  | k + 1 => by
    obtain ⟨ihS, ihB, ihA⟩ := execM_ok_aux k
    refine ⟨?_, ?_, ?_⟩
    · intro Γ τ s hk ctx n r ho ρ env me h v hinv hd hu
      cases s
      case pure e =>
        simp only [ownStmt] at ho
        obtain ⟨re, hre, ho⟩ := OM.bind_ok ho
        cases OM.pure_ok ho
        simp only [Stmt.execU] at hu
        obtain ⟨m, h', ρ', he, hv, hr, hs, _⟩ := evalM_ok I oracle HC e hre hinv hd
        obtain ⟨m', hm', hv', hl, hsame⟩ := valueM_ok h' hv hu
        refine ⟨m', h', ρ', by simp [Stmt.execM, he, hm'], hv', ?_, hs⟩
        by_cases hres : τ.isResult = true
        · simpa [hres] using Rooted.of_locs_nil (ρ := ρ') (rs := []) (hl hres)
        · have := hsame (by simpa using hres)
          subst this
          simpa [hres] using hr
      case ret e =>
        simp only [ownStmt] at ho
        simp only [Stmt.execU, Option.some.injEq] at hu
        subst hu
        obtain ⟨m, h', ρ', he, hv, hr, hs, _⟩ := evalM_ok I oracle HC e ho hinv hd
        exact ⟨m, h', ρ', by simp [Stmt.execM, he], hv, hr, hs⟩
      case fail => simp [Stmt.execU] at hu
      case letVal p e k' =>
        simp only [Stmt.letVal.sizeOf_spec] at hk
        simp only [ownStmt] at ho
        obtain ⟨re, hre, ho⟩ := OM.bind_ok ho
        obtain ⟨rk, hrk, ho⟩ := OM.bind_ok ho
        cases OM.pure_ok ho
        simp only [Stmt.execU] at hu
        obtain ⟨m, h₁, ρ₁, he, hv, hr, hs₁, _⟩ := evalM_ok I oracle HC e hre hinv hd
        obtain ⟨es, h₂, ρ₂, hb, hs₂, hinvp⟩ := Pat.bindM_ok p hs₁.dom re.roots re.n hv hr
        have hinv₂ := Inv.append hinvp (by
          have := Inv.step hs₁.dom hs₂ (Inv.step hd hs₁ hinv)
          rwa [kill_nil] at this)
        obtain ⟨m', h₃, ρ₃, hk', hv', hr', hs₃⟩ := ihS k' (by omega) hrk hinv₂ hs₂.dom hu
        exact ⟨m', h₃, ρ₃, by simp [Stmt.execM, he, hb, hk'], hv', hr',
          ((hs₁.trans hs₂).trans hs₃).mono (fun x hx => by simpa using hx)⟩
      case letStmt hα p s' k' =>
        simp only [Stmt.letStmt.sizeOf_spec] at hk
        simp only [ownStmt] at ho
        obtain ⟨re, hre, ho⟩ := OM.bind_ok ho
        obtain ⟨rk, hrk, ho⟩ := OM.bind_ok ho
        cases OM.pure_ok ho
        simp only [Stmt.execU] at hu
        obtain ⟨x, hx, hu⟩ := Option.bind_eq_some_iff.mp hu
        obtain ⟨m, h₁, ρ₁, he, hv, hr, hs₁⟩ := ihS s' (by omega) hre hinv hd hx
        obtain ⟨es, h₂, ρ₂, hb, hs₂, hinvp⟩ :=
          Pat.bindM_ok p hs₁.dom re.roots re.n (ofM_ofValue h₁ hα hv) hr
        have hinv₂ := Inv.append hinvp (by
          have := Inv.step hs₁.dom hs₂ (Inv.step hd hs₁ hinv)
          rwa [kill_nil] at this)
        obtain ⟨m', h₃, ρ₃, hk', hv', hr', hs₃⟩ := ihS k' (by omega) hrk hinv₂ hs₂.dom hu
        exact ⟨m', h₃, ρ₃, by simp [Stmt.execM, he, hb, hk'], hv', hr',
          ((hs₁.trans hs₂).trans hs₃).mono (fun x hx => by simpa using hx)⟩
      case bindStmt p s' k' =>
        simp only [Stmt.bindStmt.sizeOf_spec] at hk
        simp only [ownStmt] at ho
        obtain ⟨re, hre, ho⟩ := OM.bind_ok ho
        obtain ⟨rk, hrk, ho⟩ := OM.bind_ok ho
        cases OM.pure_ok ho
        simp only [Stmt.execU] at hu
        obtain ⟨x, hx, hu⟩ := Option.bind_eq_some_iff.mp hu
        obtain ⟨m, h₁, ρ₁, he, hv, hr, hs₁⟩ := ihS s' (by omega) hre hinv hd hx
        obtain ⟨es, h₂, ρ₂, hb, hs₂, hinvp⟩ := Pat.bindM_ok p hs₁.dom re.roots re.n hv hr
        have hinv₂ := Inv.append hinvp (by
          have := Inv.step hs₁.dom hs₂ (Inv.step hd hs₁ hinv)
          rwa [kill_nil] at this)
        obtain ⟨m', h₃, ρ₃, hk', hv', hr', hs₃⟩ := ihS k' (by omega) hrk hinv₂ hs₂.dom hu
        exact ⟨m', h₃, ρ₃, by simp [Stmt.execM, he, hb, hk'], hv', hr',
          ((hs₁.trans hs₂).trans hs₃).mono (fun x hx => by simpa using hx)⟩
      case call f targs cargs inputs τ' h₁ h₂ args =>
        simp only [ownStmt] at ho
        obtain ⟨ra, hra, ho⟩ := OM.bind_ok ho
        simp only [Stmt.execU] at hu
        obtain ⟨ms, h', ρ', he, hv, hr, hs, _⟩ := evalMs_ok I oracle HC args hra hinv hd
        obtain ⟨m, h'', ρ'', hc, hval, hroot, hs'⟩ := callStmt_ok I oracle HC args f targs cargs _ h₁ h₂
          ho (Inv.step hd hs hinv) hs.dom hv hr hu
        obtain ⟨hsub, _⟩ := ownCall_stored oracle ho
        exact ⟨m, h'', ρ'', by simpa [Stmt.execM, he] using hc, hval, hroot,
          (hs.trans hs').mono (fun x hx => (List.mem_append.mp hx).elim (hsub x) id)⟩
      case global g targs cargs τ' hg =>
        simp only [ownStmt] at ho
        cases OM.pure_ok ho
        simp only [Stmt.execU] at hu
        exact ⟨toM σ _ v, h, ρ, by simp [Stmt.execM, hu], ofM_toM σ h _ v,
          Rooted.of_locs_nil (locs_toM σ _ v), Step.refl hd _⟩
      case scalarBinop op ty a b =>
        simp only [ownStmt] at ho
        obtain ⟨ra, hra, ho⟩ := OM.bind_ok ho
        obtain ⟨rb, hrb, ho⟩ := OM.bind_ok ho
        cases OM.pure_ok ho
        simp only [Stmt.execU] at hu
        obtain ⟨ma, h₁, ρ₁, hea, hva, _, hs₁, _⟩ := evalM_ok I oracle HC a hra hinv hd
        obtain ⟨mb, h₂, ρ₂, heb, hvb, _, hs₂, _⟩ :=
          evalM_ok I oracle HC b hrb (Inv.step hd hs₁ hinv) hs₁.dom
        exact ⟨.val v, h₂, ρ₂, by simp [Stmt.execM, hea, hva, heb, hvb, hu],
          ofM_val_self σ h₂ (.scalar ty) v, Rooted.of_locs_nil rfl, hs₁.trans hs₂⟩
      case neg ty a =>
        simp only [ownStmt] at ho
        obtain ⟨ra, hra, ho⟩ := OM.bind_ok ho
        cases OM.pure_ok ho
        simp only [Stmt.execU] at hu
        obtain ⟨ma, h₁, ρ₁, hea, hva, _, hs₁, _⟩ := evalM_ok I oracle HC a hra hinv hd
        exact ⟨.val v, h₁, ρ₁, by simp [Stmt.execM, hea, hva, hu],
          ofM_val_self σ h₁ (.scalar (.i ty)) v, Rooted.of_locs_nil rfl, hs₁⟩
      case assert c =>
        simp only [ownStmt] at ho
        simp only [Stmt.execU] at hu
        obtain ⟨h₁, ρ₁, hec, hs₁, _⟩ := condM_ok I oracle HC c ho hinv hd
        by_cases hp : (c.denote env).prop
        · rw [@ite_eq_left _ (c.denote env).dec hp] at hu
          cases hu
          exact ⟨.val (), h₁, ρ₁, by
            simp only [Stmt.execM, hec, Option.bind_some, @decide_eq_true _ (c.denote env).dec hp, ite_true],
            ofM_val_self σ h₁ (.unit : Ty N) (), Rooted.of_locs_nil rfl, hs₁⟩
        · rw [@ite_eq_right _ (c.denote env).dec hp] at hu
          cases hu
      case ite c t e =>
        simp only [Stmt.ite.sizeOf_spec] at hk
        simp only [ownStmt] at ho
        obtain ⟨rc, hrc, ho⟩ := OM.bind_ok ho
        obtain ⟨rt, hrt, ho⟩ := OM.bind_ok ho
        obtain ⟨re, hre, ho⟩ := OM.bind_ok ho
        cases OM.pure_ok ho
        simp only [Stmt.execU] at hu
        obtain ⟨h₁, ρ₁, hec, hs₁, _⟩ := condM_ok I oracle HC c hrc hinv hd
        have hinv₁ := Inv.step hd hs₁ hinv
        by_cases hp : (c.denote env).prop
        · rw [@ite_eq_left _ (c.denote env).dec hp] at hu
          obtain ⟨m, h₂, ρ₂, hex, hv, hr, hs₂⟩ := ihS t (by omega) hrt hinv₁ hs₁.dom hu
          exact ⟨m, h₂, ρ₂, by
            simp only [Stmt.execM, hec, Option.bind_some, @decide_eq_true _ (c.denote env).dec hp, ite_true]
            exact hex, hv, hr.mono (fun x hx => List.mem_append_left _ hx),
            (hs₁.trans hs₂).mono (fun x hx => by
              simp only [List.mem_append] at hx ⊢
              rcases hx with hx | hx
              · exact Or.inl hx
              · exact Or.inr (Or.inl hx))⟩
        · rw [@ite_eq_right _ (c.denote env).dec hp] at hu
          obtain ⟨m, h₂, ρ₂, hex, hv, hr, hs₂⟩ := ihS e (by omega) hre hinv₁ hs₁.dom hu
          exact ⟨m, h₂, ρ₂, by
            simp only [Stmt.execM, hec, Option.bind_some, @decide_eq_false _ (c.denote env).dec hp]
            exact hex, hv, hr.mono (fun x hx => List.mem_append_right _ hx),
            (hs₁.trans hs₂).mono (fun x hx => by
              simp only [List.mem_append] at hx ⊢
              rcases hx with hx | hx
              · exact Or.inl hx
              · exact Or.inr (Or.inr hx))⟩
      case switch T inst targs cargs shape hsh scrut brs =>
        simp only [Stmt.switch.sizeOf_spec] at hk
        simp only [ownStmt] at ho
        obtain ⟨rs, hrs, ho⟩ := OM.bind_ok ho
        simp only [Stmt.execU] at hu
        obtain ⟨m, h₁, ρ₁, he, hv, hroot, hs₁, _⟩ := evalM_ok I oracle HC scrut hrs hinv hd
        -- a structure which is a value of the model: the eliminator gives its variant and fields
        have flat : ∀ (fr : List Nat) (rb : Res),
            ownBranches oracle fr (kill rs.stored ctx) rs.n brs = .ok rb → m.fields? = none →
            ExecOK ρ h τ.value v rb.roots (rs.stored ++ rb.stored)
              ((Stmt.switch T targs cargs shape hsh scrut brs).execM I me h) := by
          intro fr rb hrb hfs
          have hall := ihB brs (by omega) hrb 0 v (Inv.step hd hs₁ hinv) hs₁.dom
          obtain ⟨j, hj, b, h₂, hb, m', h₃, ρ₃, hbr, hv', hr', hs₃⟩ :=
            elim_rel_cast (inst.elim _) (inst.elim_map _) hsh
              (fun (a : Nat × List (Dyn N σ)) (u : Option (τ.value.denote σ)) =>
                u = some v → ∃ j, a.1 = 0 + j ∧ ∃ b h₂, bindDyns σ a.2 h₁ = some (b, h₂) ∧
                  ExecOK ρ₁ h₁ τ.value v rb.roots rb.stored (brs.execM I j (b ++ me) h₂))
              (scrut.denote env) _ _ hall hu
          refine ⟨m', h₃, ρ₃, ?_, hv', hr', hs₁.trans hs₃⟩
          simp only [Stmt.execM, he, Option.bind_some, hfs, hv]
          rw [hb]
          simp only [Option.bind_some]
          rw [hj, Nat.zero_add]
          exact hbr
        split at ho
        · -- no root, or a type which holds no view: the structure refers to no cell
          rename_i hc
          obtain ⟨rb, hrb, ho⟩ := OM.bind_ok ho
          cases OM.pure_ok ho
          refine flat [] rb hrb (MVal.fields?_of_locs_nil ?_)
          simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hc
          rcases hc with hc | hc
          · rw [hc] at hroot
            exact hroot.locs_nil
          · exact locs_of_flat h₁ _ m _ hc hv
        · split at ho
          · cases ho
          · rename_i hc hsw
            obtain ⟨rb, hrb, ho⟩ := OM.bind_ok ho
            cases OM.pure_ok ho
            cases hfs : m.fields? with
            | none => exact flat rs.roots rb hrb hfs
            | some vms =>
              -- a structure held with its fields: the branch of its variant, on its fields
              obtain ⟨v₀, ms⟩ := vms
              obtain ⟨⟨Δm, βm, mk, rfl⟩, -⟩ := MVal.fields?_some hfs
              simp only [ofM] at hv
              split at hv
              swap
              · cases hv
              cases hys : ofMs σ h₁ (((TypeRef.variants T).getD v₀ []).map (subst targs cargs)) ms with
              | none => simp [hys] at hv
              | some ys =>
                simp only [hys, Option.bind_some] at hv
                obtain ⟨hΔ, hv₀, hcan⟩ := structOf_some hv
                rw [hcan.elim] at hu
                simp only [Bool.not_eq_true', Bool.not_eq_false] at hsw
                obtain ⟨hk₀, hshape⟩ := switchShape_getD hsw v₀ hv₀
                obtain ⟨ys', hys', hheq⟩ : ∃ ys' : Env N σ (shape.getD v₀ []),
                    ofMs σ h₁ (shape.getD v₀ []) ms = some ys' ∧ HEq ys'.toHList ys.toHList := by
                  rw [hshape]
                  exact ⟨ys, hys, HEq.rfl⟩
                have hu' : Fn.apply (Alts.getV σ shape v₀ hk₀ (brs.execU env)) ys'.toHList = some v := by
                  rw [← hu]
                  exact (getV_cast hsh _ _ (heq_eqRec_alts hsh _) v₀ hv₀ hk₀ _ _
                    (hheq.trans (HList.cast_heq hΔ _).symm)).symm
                obtain ⟨b, h₂, hb, m', h₃, ρ₃, hbr, hv', hr', hs₃⟩ := ihA brs (by omega) hrb v₀ hk₀ hys'
                  (fun m' hm' ℓ hℓ => hroot ℓ (by
                    simpa [MVal.locs] using MVal.mem_locsL.mpr ⟨m', hm', hℓ⟩))
                  (Inv.step hd hs₁ hinv) hs₁.dom hu'
                refine ⟨m', h₃, ρ₃, ?_, hv', hr', hs₁.trans hs₃⟩
                simp only [Stmt.execM, he, Option.bind_some, hfs]
                rw [hb]
                exact hbr
      case loop α β Δ p init body =>
        simp only [Stmt.loop.sizeOf_spec] at hk
        simp only [ownStmt] at ho
        obtain ⟨r0, hr0, ho⟩ := OM.bind_ok ho
        obtain ⟨rb, hrb, ho⟩ := OM.bind_ok ho
        split at ho
        · cases ho
        · rename_i hchk
          cases OM.pure_ok ho
          simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hchk
          obtain ⟨⟨hsub0, hsubR⟩, hsubS⟩ := hchk
          have hsub0 := mem_all_contains hsub0
          have hsubR := mem_all_contains hsubR
          have hsubS := mem_all_contains hsubS
          simp only [Stmt.execU] at hu
          obtain ⟨m0, h₁, ρ₁, he, hv0, hroot0, hs₁, _⟩ := evalM_ok I oracle HC init hr0 hinv hd
          -- the roots of the state and the stores of the body, as the check guessed them
          generalize hg : loopGuess (fun R S => ownStmt oracle ((bindPatO p R r0.n).1 ++ kill S (kill r0.stored ctx))
            (bindPatO p R r0.n).2 body) 8 r0.roots [] = g at hrb hsub0 hsubR hsubS
          have hinv₁ : Inv ρ₁ h₁ env (kill g.2 (kill r0.stored ctx)) me :=
            Inv.step hs₁.dom (Step.refl hs₁.dom g.2) (Inv.step hd hs₁ hinv)
          have hloop := IR.loopU.partial_correctness
            (fun x => body.execU ((p.bindEnv x).append env))
            (fun x v => ∀ (m : MVal) (h : Heap) (ρ : Nat → Option Nat), ofM σ h α m = some x →
              Rooted ρ g.1 m → Inv ρ h env (kill g.2 (kill r0.stored ctx)) me → Dom ρ h →
              ExecOK ρ h β v rb.roots g.2
                (loopM (fun m h => (p.bindM σ m h).bind fun b => body.execM I (b.1 ++ me) b.2)
                  (cfM σ α β) m h))
            (fun f _ ihf x v hx m h ρ hm hroot hinv hd => by  -- `_`: the approximation hypothesis (Lean 4.38)
              obtain ⟨cf, hcf, hx⟩ := Option.bind_eq_some_iff.mp hx
              obtain ⟨es, h₂, ρ₂, hb, hs₂, hinvp⟩ := Pat.bindM_ok p hd g.1 r0.n hm hroot
              have hinv₂ := Inv.append hinvp (by
                have := Inv.step hd hs₂ hinv
                rwa [kill_nil] at this)
              obtain ⟨mr, h₃, ρ₃, hex, hvr, hrr, hs₃⟩ := ihS body (by omega) hrb hinv₂ hs₂.dom hcf
              have hinv₃ : Inv ρ₃ h₃ env (kill g.2 (kill r0.stored ctx)) me :=
                Inv.step_killed hs₂.dom hs₃ hsubS
                  (Inv.step_killed hd hs₂ (fun r hr => by simp at hr) hinv)
              have hcfm := cfM_ok hvr
              rw [loopM, hb]
              simp only [hex, Bind.bind, Option.bind]
              cases cf with
              | cont x' =>
                obtain ⟨m', hm', hvm', hlocs⟩ := hcfm
                simp only [hm']
                obtain ⟨mo, h₄, ρ₄, hl, hvo, hro, hs₄⟩ := ihf x' v hx m' h₃ ρ₃ hvm'
                  (fun ℓ hℓ => (hrr.mono hsubR) ℓ (hlocs ℓ hℓ)) hinv₃ hs₃.dom
                exact ⟨mo, h₄, ρ₄, hl, hvo, hro, ((hs₂.trans hs₃).trans hs₄).mono (fun r hr => by
                  simp only [List.nil_append, List.mem_append] at hr
                  rcases hr with hr | hr
                  · exact hsubS r hr
                  · exact hr)⟩
              | done y =>
                obtain ⟨m', hm', hvm', hlocs⟩ := hcfm
                simp only [hm']
                simp only [pure, Option.some.injEq] at hx
                subst hx
                exact ⟨m', h₃, ρ₃, rfl, hvm', fun ℓ hℓ => hrr ℓ (hlocs ℓ hℓ),
                  (hs₂.trans hs₃).mono (fun r hr => by
                    simp only [List.nil_append] at hr
                    exact hsubS r hr)⟩)
            (init.denote env) v hu m0 h₁ ρ₁ hv0 (hroot0.mono hsub0) hinv₁ hs₁.dom
          obtain ⟨mo, h₂, ρ₂, hl, hvo, hro, hs₂⟩ := hloop
          exact ⟨mo, h₂, ρ₂, by simp only [Stmt.execM, he, Option.bind_some]; exact hl, hvo, hro,
            hs₁.trans hs₂⟩
      case borrow Δ α τ' m targs cargs inputs h₁ h₂ p args k' =>
        simp only [Stmt.borrow.sizeOf_spec] at hk
        simp only [ownStmt] at ho
        obtain ⟨ra, hra, ho⟩ := OM.bind_ok ho
        obtain ⟨rb, hrb, ho⟩ := OM.bind_ok ho
        obtain ⟨rk, hrk, ho⟩ := OM.bind_ok ho
        cases OM.pure_ok ho
        simp only [Stmt.execU] at hu
        obtain ⟨x, hx, hu⟩ := Option.bind_eq_some_iff.mp hu
        obtain ⟨ms, h', ρ', he, hv, hr, hs, _⟩ := evalMs_ok I oracle HC args hra hinv hd
        obtain ⟨mb, h'', ρ'', hbm, hvb, hrb', hs'⟩ := borrow_ok args m targs cargs α h₁ h₂ hrb hs.dom hv hr hx
        obtain ⟨es, h₃, ρ₃, hb, hs₃, hinvp⟩ := Pat.bindM_ok p hs'.dom rb.1 rb.2 hvb hrb'
        have hinv₃ := Inv.append hinvp (by
          have := Inv.step hs'.dom hs₃ (Inv.step hs.dom hs' (Inv.step hd hs hinv))
          rwa [kill_nil, kill_nil] at this)
        obtain ⟨m', h₄, ρ₄, hk', hv', hr', hs₄⟩ := ihS k' (by omega) hrk hinv₃ hs₃.dom hu
        exact ⟨m', h₄, ρ₄, by simp [Stmt.execM, he, hbm, hb, hk'], hv', hr',
          (((hs.trans hs').trans hs₃).trans hs₄).mono (fun x hx => by simpa using hx)⟩
    · intro Γ shape τ brs hk fr ctx n r ho i ρ env me h v hinv hd
      cases brs
      case nil => trivial
      case cons Δ shape b bs =>
        simp only [SBranches.cons.sizeOf_spec] at hk
        simp only [ownBranches] at ho
        obtain ⟨rb, hrb, ho⟩ := OM.bind_ok ho
        obtain ⟨rs, hrs, ho⟩ := OM.bind_ok ho
        cases OM.pure_ok ho
        simp only [SBranches.execU, tagAlts, Alts.zip, Alts.map, Alts.all, Fn.zip_curry,
          Fn.map_curry, Fn.all_curry]
        refine ⟨fun fields hu => ?_, ?_⟩
        · -- the branch of this variant, on its fields
          obtain ⟨es, h₁, ρ₁, hbd, hs₁, hinvf⟩ := bindDyns_ok fr Δ fields hd n
          have hinv₁ := Inv.append hinvf (by
            have := Inv.step hd hs₁ hinv
            rwa [kill_nil] at this)
          obtain ⟨m, h₂, ρ₂, hex, hv, hr, hs₂⟩ := ihS b (by omega) hrb hinv₁ hs₁.dom hu
          exact ⟨0, rfl, es, h₁, hbd, m, h₂, ρ₂, by simpa [SBranches.execM] using hex, hv,
            hr.mono (fun x hx => List.mem_append_left _ hx),
            (hs₁.trans hs₂).mono (fun x hx => by simpa using Or.inl (by simpa using hx))⟩
        · refine Alts.all_map_mono (fun p hp hu => ?_) _ _ (ihB bs (by omega) hrs (i + 1) v hinv hd)
          obtain ⟨j, hj, b', h₁, hbd, m, h₂, ρ₂, hex, hv, hr, hs⟩ := hp hu
          exact ⟨j + 1, by omega, b', h₁, hbd, m, h₂, ρ₂, by simpa [SBranches.execM] using hex, hv,
            hr.mono (fun x hx => List.mem_append_right _ hx),
            hs.mono (fun x hx => List.mem_append_right _ hx)⟩
    · intro Γ shape τ brs hk fr ctx n r ho j hj ρ env me h v ms
      cases brs
      case nil => simp at hj
      case cons Δ shape b bs =>
        simp only [SBranches.cons.sizeOf_spec] at hk
        simp only [ownBranches] at ho
        obtain ⟨rb, hrb, ho⟩ := OM.bind_ok ho
        obtain ⟨rs, hrs, ho⟩ := OM.bind_ok ho
        cases OM.pure_ok ho
        cases j with
        | zero =>
          intro (ys : Env N σ Δ) hys hroot hinv hd hu
          simp only [SBranches.execU, Alts.getV] at hu
          -- the branch of this variant, on the fields
          have hu' : b.execU (ys.append env) = some v := by
            have e : Fn.apply (HList.curry (Tys.denote σ Δ) (fun fields =>
                  b.execU ((Env.ofHList Δ fields).append env))) (Env.toHList (Γ := Δ) ys) =
                b.execU ((Env.ofHList Δ (Env.toHList (Γ := Δ) ys)).append env) := apply_curry _ _ _
            rw [Env.ofHList_toHList] at e
            exact e.symm.trans hu
          obtain ⟨es, h₁, ρ₁, hbd, hs₁, hinvf⟩ := bindFields_ok fr Δ n hd hys hroot
          have hinv₁ := Inv.append hinvf (by
            have := Inv.step hd hs₁ hinv
            rwa [kill_nil] at this)
          obtain ⟨m, h₂, ρ₂, hex, hv, hr, hs₂⟩ := ihS b (by omega) hrb hinv₁ hs₁.dom hu'
          exact ⟨es, h₁, hbd, m, h₂, ρ₂, by simpa [SBranches.execM] using hex, hv,
            hr.mono (fun x hx => List.mem_append_left _ hx),
            (hs₁.trans hs₂).mono (fun x hx => by simpa using Or.inl (by simpa using hx))⟩
        | succ j =>
          intro ys hys hroot hinv hd hu
          simp only [SBranches.execU, Alts.getV] at hu
          obtain ⟨b', h₁, hbd, m, h₂, ρ₂, hex, hv, hr, hs⟩ :=
            ihA bs (by omega) hrs j (Nat.lt_of_succ_lt_succ hj) hys hroot hinv hd hu
          exact ⟨b', h₁, hbd, m, h₂, ρ₂, by simpa [SBranches.execM] using hex, hv,
            hr.mono (fun x hx => List.mem_append_right _ hx),
            hs.mono (fun x hx => List.mem_append_right _ hx)⟩

include HC in
/-- **The memory semantics simulates the functional one.** On a statement which passes the
ownership discipline, in environments which agree on the live variables (`Inv`), when the
unchecked semantics returns `v`, the memory semantics returns a memory value which reads back
to `v` in the heap it leaves, rooted at the roots the check gives the statement, after a step
which only stores into the roots the check says (`Step`: the heap grows, and the cells of the
other roots are unchanged). The calls to the functions of the crate are assumed to meet
their contracts (`CallOK`). -/
theorem execM_of_execU {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G σ Γ τ) {ctx : List VInfo}
    {n : Nat} {r : Res} (ho : ownStmt oracle ctx n s = .ok r) {ρ : Nat → Option Nat}
    {env : Env N σ Γ} {me : List MVal} {h : Heap} {v : τ.value.denote σ}
    (hinv : Inv ρ h env ctx me) (hd : Dom ρ h) (hu : s.execU env = some v) :
    ∃ m h' ρ', s.execM I me h = some (m, h') ∧ ofM σ h' τ.value m = some v ∧
      Rooted ρ' r.roots m ∧ Step ρ h ρ' h' r.stored :=
  (execM_ok_aux I oracle HC (sizeOf s)).1 s (Nat.le_refl _) ho hinv hd hu

/-! ## The body of a function

The memory implementation of a function, `fnM` of its body, meets the contract of the calls
(`CallOK`, stated on its body: the link with the function of the model is the correctness of
the compiler, `Compile.compile_execU`), with the summary the check of the body returns as the
oracle. -/

/-- The root of a cell of the arguments: the index of the argument which refers to it (not an
array: an array is copied into a local of the callee) -/
def paramOwn : List (Ty N) → List MVal → Nat → Nat → Option Nat
  | τ :: Γ, m :: ms, j, ℓ => if !isArray τ && m.locs.contains ℓ then some j else paramOwn Γ ms (j + 1) ℓ
  | _, _, _, _ => none

omit [TVars N] [TypeNames N] [DecidableEq N] in
theorem paramOwn_some : ∀ {Γ : List (Ty N)} {ms : List MVal} {j ℓ r : Nat}, paramOwn Γ ms j ℓ = some r →
    ∃ i τ m, r = j + i ∧ Γ[i]? = some τ ∧ ms[i]? = some m ∧ isArray τ = false ∧ ℓ ∈ m.locs
  | [], _, _, _, _, h => by simp [paramOwn] at h
  | _ :: _, [], _, _, _, h => by simp [paramOwn] at h
  | τ :: Γ, m :: ms, j, ℓ, r, h => by
    simp only [paramOwn] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hc
      cases h
      exact ⟨0, τ, m, rfl, rfl, rfl, hc.1, by simpa using hc.2⟩
    · obtain ⟨i, τ', m', rfl, hΓ, hms, ha, hℓ⟩ := paramOwn_some h
      exact ⟨i + 1, τ', m', by omega, by simpa using hΓ, by simpa using hms, ha, hℓ⟩

omit [TVars N] [TypeNames N] [DecidableEq N] in
theorem paramOwn_of_disjoint : ∀ {Γ : List (Ty N)} {ms : List MVal} (j : Nat) {i ℓ : Nat} {τ : Ty N}
    {m : MVal}, DisjointLocs ms → Γ[i]? = some τ → ms[i]? = some m → isArray τ = false → ℓ ∈ m.locs →
    paramOwn Γ ms j ℓ = some (j + i)
  | [], _, _, _, _, _, _, _, hΓ, _, _, _ => by simp at hΓ
  | _ :: _, [], _, _, _, _, _, _, _, hms, _, _ => by simp at hms
  | τ₀ :: Γ, m₀ :: ms, j, 0, ℓ, τ, m, _, hΓ, hms, ha, hℓ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hΓ hms
    subst hΓ hms
    simp [paramOwn, ha, hℓ]
  | τ₀ :: Γ, m₀ :: ms, j, i + 1, ℓ, τ, m, hdis, hΓ, hms, ha, hℓ => by
    simp only [List.getElem?_cons_succ] at hΓ hms
    simp only [paramOwn]
    have hne : (!isArray τ₀ && m₀.locs.contains ℓ) = false := by
      cases hc : (!isArray τ₀ && m₀.locs.contains ℓ) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        exact absurd hℓ (hdis.1 ℓ (by simpa using hc.2) m (List.mem_of_getElem? hms))
    rw [hne]
    simp only [Bool.false_eq_true, ite_false]
    rw [paramOwn_of_disjoint (j + 1) hdis.2 hΓ hms ha hℓ]
    have : j + 1 + i = j + (i + 1) := by omega
    rw [this]

omit [DecidableEq N] in
theorem paramInfos_cons (τ : Ty N) (Γ : List (Ty N)) (j : Nat) :
    paramInfos (τ :: Γ) j = (bindVarO τ [j] j).1 :: paramInfos Γ (j + 1) := by
  simp only [paramInfos, bindVarO]
  by_cases ha : isArray τ <;> simp [ha]

omit [DecidableEq N] in
/-- The parameters of a function, bound to the memory values of its arguments -/
theorem bindParams_ok : ∀ (Γ : List (Ty N)) {ms : List MVal} {env : Env N σ Γ} (j : Nat)
    {ρ : Nat → Option Nat} {h : Heap}, Dom ρ h → ofMs σ h Γ ms = some env →
    (∀ m ∈ ms, ∀ ℓ ∈ m.locs, ℓ < h.length) →
    (∀ i τ m, Γ[i]? = some τ → ms[i]? = some m → isArray τ = false → Rooted ρ [j + i] m) →
    ∃ es h₁ ρ₁, bindParams σ Γ ms h = some (es, h₁) ∧ Step ρ h ρ₁ h₁ [] ∧
      Inv ρ₁ h₁ env (paramInfos Γ j) es
  | [], [], .nil, j, ρ, h, hd, _, _, _ => ⟨[], h, ρ, rfl, Step.refl hd [], Inv.nil⟩
  | [], _ :: _, _, _, _, _, _, hms, _, _ => by simp [ofMs] at hms
  | _ :: _, [], _, _, _, _, _, hms, _, _ => by simp [ofMs] at hms
  | τ :: Γ, m :: ms, .cons x env, j, ρ, h, hd, hms, halloc, hroot => by
    obtain ⟨hm, hrest⟩ := ofMs_cons_inv h hms
    obtain ⟨e, h₁, ρ₁, hb₁, hs₁, hv₁, hr₁, ha₁, _⟩ := bindVar_ok (σ := σ) hd [j] j hm
      (fun ha => by simpa using hroot 0 τ m rfl rfl ha)
    have hd₁ := hs₁.dom
    -- the other arguments are values of the heap before the binding
    have hrest' : ofMs σ h₁ Γ ms = some env := by
      rw [ofMs_congr σ Γ ms (fun ℓ hℓ => by
        obtain ⟨m', hm', hℓ'⟩ := MVal.mem_locsL.mp hℓ
        exact hs₁.frame ℓ (halloc m' (by simp [hm']) ℓ hℓ') (fun r hr => by simp at hr)), hrest]
    obtain ⟨es, h₂, ρ₂, hb₂, hs₂, hinv₂⟩ := bindParams_ok Γ (j + 1) hd₁ hrest'
      (fun m' hm' ℓ hℓ => Nat.lt_of_lt_of_le (halloc m' (by simp [hm']) ℓ hℓ) hs₁.len)
      (fun i τ' m' hΓ hmi ha ℓ hℓ => by
        obtain ⟨r, hr, hρ⟩ := hroot (i + 1) τ' m' (by simpa using hΓ) (by simpa using hmi) ha ℓ hℓ
        exact ⟨r, by
          simp only [List.mem_singleton] at hr ⊢
          omega, by rw [hs₁.own ℓ (hd ℓ r hρ), hρ]⟩)
    obtain ⟨hv₂, hr₂⟩ := Valid.step (σ := σ) (τ := τ) hd₁ hs₂ hr₁ (fun r _ hr => by simp at hr)
    refine ⟨e :: es, h₂, ρ₂, by simp [bindParams, hb₁, hb₂], by simpa using hs₁.trans hs₂, ?_⟩
    rw [paramInfos_cons]
    exact Inv.cons (fun _ => ⟨by rw [hv₂, hv₁], hr₂, ha₁⟩) hinv₂

omit [TypeNames N] [DecidableEq N] in
theorem getD_range_map (f : Nat → Bool) {n i : Nat} (hi : i < n) :
    ((List.range n).map f).getD i false = f i := by
  simp [List.getD, hi]

include HC in
/-- **The memory implementation of a function**, from the simulation of its body: on arguments
which read back to values of the model and refer to pairwise disjoint cells of the heap, when
the body returns `v`, the implementation returns a memory value which reads back to `v`; it
stores only into the cells of the arguments the first list of its summary names, and its value
refers to cells of the arguments the second list names or to new cells. This is the contract
`CallOK` of a call to the function, on its body, for the summary the check computes. -/
theorem fnM_ok {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G σ Γ τ) {sm : List Bool × List Bool}
    (ho : ownFn oracle s = .ok sm) {h : Heap} {ms : List MVal} {env : Env N σ Γ}
    {v : τ.value.denote σ} (hms : ofMs σ h Γ ms = some env) (hdis : DisjointLocs ms)
    (halloc : ∀ m ∈ ms, ∀ ℓ ∈ m.locs, ℓ < h.length) (hu : s.execU env = some v) :
    ∃ m h', fnM I s ms h = some (m, h') ∧ ofM σ h' τ.value m = some v ∧ h.length ≤ h'.length ∧
      (∀ ℓ, ℓ < h.length →
        (∀ i m', ms[i]? = some m' → sm.1.getD i false = true → ℓ ∉ m'.locs) → h'.slot ℓ = h.slot ℓ) ∧
      (∀ ℓ ∈ m.locs, ℓ < h'.length ∧
        (ℓ < h.length → ∃ i m', ms[i]? = some m' ∧ sm.2.getD i false = true ∧ ℓ ∈ m'.locs)) := by
  simp only [ownFn] at ho
  obtain ⟨r, hr, ho⟩ := OM.bind_ok ho
  cases OM.pure_ok ho
  -- the cells of the arguments belong to the roots of the parameters
  have hd₀ : Dom (paramOwn Γ ms 0) h := fun ℓ r' hρ => by
    obtain ⟨i, τ', m', _, _, hmi, _, hℓ⟩ := paramOwn_some hρ
    exact halloc m' (List.mem_of_getElem? hmi) ℓ hℓ
  obtain ⟨es, h₁, ρ₁, hb, hs₁, hinv⟩ := bindParams_ok Γ 0 hd₀ hms halloc
    (fun i τ' m' hΓ hmi ha ℓ hℓ => ⟨0 + i, by simp, paramOwn_of_disjoint 0 hdis hΓ hmi ha hℓ⟩)
  obtain ⟨m, h', ρ', hex, hv, hroot, hs₂⟩ := execM_of_execU I oracle HC s hr hinv hs₁.dom hu
  refine ⟨m, h', by simp [fnM, hb, hex], hv, Nat.le_trans hs₁.len hs₂.len, fun ℓ hℓ hmay => ?_,
    fun ℓ hℓ => ?_⟩
  · rw [hs₂.frame ℓ (Nat.lt_of_lt_of_le hℓ hs₁.len) (fun r' hr' hρ => ?_),
      hs₁.frame ℓ hℓ (fun r' hr' => by simp at hr')]
    -- a stored root of an old cell is a parameter the function may store into
    rw [hs₁.own ℓ hℓ] at hρ
    obtain ⟨i, τ', m', rfl, hΓ, hmi, ha, hℓ'⟩ := paramOwn_some hρ
    have hi : i < Γ.length := (List.getElem?_eq_some_iff.mp hΓ).1
    refine hmay i m' hmi ?_ hℓ'
    rw [getD_range_map _ hi]
    simp only [Nat.zero_add] at hr'
    simp [hΓ, ha, hr']
  · obtain ⟨r', hr', hρ⟩ := hroot ℓ hℓ
    refine ⟨hs₂.dom ℓ r' hρ, fun hℓh => ?_⟩
    -- the root of an old cell the value refers to is a parameter of the summary
    rw [hs₂.own ℓ (Nat.lt_of_lt_of_le hℓh hs₁.len), hs₁.own ℓ hℓh] at hρ
    obtain ⟨i, τ', m', rfl, hΓ, hmi, ha, hℓ'⟩ := paramOwn_some hρ
    have hi : i < Γ.length := (List.getElem?_eq_some_iff.mp hΓ).1
    refine ⟨i, m', hmi, ?_, hℓ'⟩
    rw [getD_range_map _ hi]
    simp only [Nat.zero_add] at hr'
    simp [hΓ, ha, hr']

end

end Aeneas.Deep.Mem

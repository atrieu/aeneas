module
public import Aeneas.Deep.CompileLCorrect
@[expose] public section

/-! # The footprints of the representations (phase L.5d, G2)

The words of the arena a representation reads, computed from its layout and its words
(`fpW`): the block of a container and, recursively, the footprints of its elements read
from the block; for a tuple, the fields of the variant of an ADT (selected by its tag), the
payload of a `ControlFlow` (by its tag), the container of a setter, the union of the
footprints of the components. A representation at a layout the compiler computes has
this footprint (`Rep_fpW`): it lies below the top of the arena, and an extension of the
memory which writes outside it keeps the representation and the footprint itself. The
stores in place need it computed rather than as a property (`Fp`, L.5a): the element of a
container read by the code is in the container's footprint, and a value made of other
values has a footprint within theirs, which the theorems of the compiler state of every
value they compute. -/

namespace Aeneas.Deep.CompileLCorrect

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.CompileL

mutual
  /-- The words of the arena the representation at the layout `l` by the words `ws` reads -/
  def fpW (m : L.Mem) : Layout → List L.Word → Nat → Prop
    | .word, _, _ => False
    | .limbs _, _, _ => False
    | .tuple ls, ws, a => fpWs m ls ws a
    | .cf la lb, ws, a => (ws.headD 0 = 0 ∧ fpW m la ((ws.drop 1).take la.size) a) ∨
        (ws.headD 0 = 1 ∧ fpW m lb (ws.drop (1 + la.size)) a)
    | .adt tagged vs, ws, a => ∃ v, v < vs.length ∧ (if tagged then ws.headD 0 = UInt64.ofNat v else v = 0) ∧
        fpWs m (vs.getD v []) (ws.drop ((if tagged then 1 else 0) + Layout.sizess (vs.take v))) a
    | .block le n, ws, a => blockAt (ws.headD 0).toNat (n * le.size) a ∨
        ∃ i, i < n ∧ fpW m le (heapWords m ((ws.headD 0).toNat + i * le.size) le.size) a
    | .slice le, ws, a => blockAt (ws.headD 0).toNat ((ws.getD 1 0).toNat * le.size) a ∨
        ∃ i, i < (ws.getD 1 0).toNat ∧ fpW m le (heapWords m ((ws.headD 0).toNat + i * le.size) le.size) a
    | .iter le, ws, a => blockAt (ws.headD 0).toNat ((ws.getD 1 0).toNat * le.size) a ∨
        ∃ i, i < (ws.getD 1 0).toNat ∧ fpW m le (heapWords m ((ws.headD 0).toNat + i * le.size) le.size) a
    | .setter lc, ws, a => fpW m lc ws.dropLast a
    | .back lb, ws, a => fpW m lb ws.dropLast.dropLast a
  termination_by l _ _ => sizeOf l
  decreasing_by all_goals first
    | decreasing_tactic
    | (simp_wf; have := sizeOf_getD_le vs v; omega)

  /-- The footprints of the components laid out in sequence -/
  def fpWs (m : L.Mem) : List Layout → List L.Word → Nat → Prop
    | [], _, _ => False
    | l :: ls, ws, a => fpW m l (ws.take l.size) a ∨ fpWs m ls (ws.drop l.size) a
  termination_by ls _ _ => sizeOf ls
end

section
variable (m : L.Mem) (ws : List L.Word) (a : Nat)

theorem fpW_word : fpW m .word ws a = False := by rw [fpW]
theorem fpW_limbs (n : Nat) : fpW m (.limbs n) ws a = False := by rw [fpW]
theorem fpW_tuple (ls : List Layout) : fpW m (.tuple ls) ws a = fpWs m ls ws a := by rw [fpW]
theorem fpW_cf (la lb : Layout) : fpW m (.cf la lb) ws a =
    ((ws.headD 0 = 0 ∧ fpW m la ((ws.drop 1).take la.size) a) ∨
      (ws.headD 0 = 1 ∧ fpW m lb (ws.drop (1 + la.size)) a)) := by rw [fpW]
theorem fpW_adt (tagged : Bool) (vs : List (List Layout)) : fpW m (.adt tagged vs) ws a =
    ∃ v, v < vs.length ∧ (if tagged then ws.headD 0 = UInt64.ofNat v else v = 0) ∧
      fpWs m (vs.getD v []) (ws.drop ((if tagged then 1 else 0) + Layout.sizess (vs.take v))) a := by rw [fpW]
theorem fpW_block (le : Layout) (n : Nat) : fpW m (.block le n) ws a =
    (blockAt (ws.headD 0).toNat (n * le.size) a ∨
      ∃ i, i < n ∧ fpW m le (heapWords m ((ws.headD 0).toNat + i * le.size) le.size) a) := by rw [fpW]
theorem fpW_slice (le : Layout) : fpW m (.slice le) ws a =
    (blockAt (ws.headD 0).toNat ((ws.getD 1 0).toNat * le.size) a ∨
      ∃ i, i < (ws.getD 1 0).toNat ∧ fpW m le (heapWords m ((ws.headD 0).toNat + i * le.size) le.size) a) := by
  rw [fpW]
theorem fpW_iter (le : Layout) : fpW m (.iter le) ws a =
    (blockAt (ws.headD 0).toNat ((ws.getD 1 0).toNat * le.size) a ∨
      ∃ i, i < (ws.getD 1 0).toNat ∧ fpW m le (heapWords m ((ws.headD 0).toNat + i * le.size) le.size) a) := by
  rw [fpW]
theorem fpW_setter (lc : Layout) : fpW m (.setter lc) ws a = fpW m lc ws.dropLast a := by rw [fpW]
theorem fpW_back (lb : Layout) : fpW m (.back lb) ws a = fpW m lb ws.dropLast.dropLast a := by rw [fpW]
theorem fpWs_nil : fpWs m [] ws a = False := by rw [fpWs]
theorem fpWs_cons (l : Layout) (ls : List Layout) :
    fpWs m (l :: ls) ws a = (fpW m l (ws.take l.size) a ∨ fpWs m ls (ws.drop l.size) a) := by rw [fpWs]

end

/-- Components followed by other words: their footprints -/
theorem fpWs_append (m : L.Mem) : ∀ (ls : List Layout) (ws ws' : List L.Word), ws.length = Layout.sizes ls →
    ∀ a, fpWs m ls (ws ++ ws') a ↔ fpWs m ls ws a
  | [], _, _, _, a => by simp only [fpWs_nil]
  | l :: ls, ws, ws', hlen, a => by
    simp only [Layout.sizes_eq, List.map_cons, List.sum_cons] at hlen
    rw [fpWs_cons, fpWs_cons, List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      fpWs_append m ls (ws.drop l.size) ws' (by simp [hlen]) a]

/-- Two components in sequence -/
theorem fpWs_cons_append (m : L.Mem) (l : Layout) (ls : List Layout) (w₁ w₂ : List L.Word) (h : w₁.length = l.size)
    (a : Nat) : fpWs m (l :: ls) (w₁ ++ w₂) a ↔ (fpW m l w₁ a ∨ fpWs m ls w₂ a) := by
  rw [fpWs_cons, List.take_left' h, List.drop_left' h]

/-- One component -/
theorem fpWs_one (m : L.Mem) (l : Layout) (ws : List L.Word) (h : ws.length = l.size) (a : Nat) :
    fpWs m [l] ws a ↔ fpW m l ws a := by
  rw [fpWs_cons, fpWs_nil, List.take_of_length_le (by omega)]; simp

/-- A component of a sequence is within its footprint -/
theorem fpWs_get (m : L.Mem) : ∀ (ls : List Layout) (ws : List L.Word) (f : Nat) (hf : f < ls.length) (a : Nat),
    fpW m ls[f] ((ws.drop (Layout.sizes (ls.take f))).take ls[f].size) a → fpWs m ls ws a
  | l :: ls, ws, 0, _, a, h => by rw [fpWs_cons]; left; simpa [Layout.sizes] using h
  | l :: ls, ws, f + 1, hf, a, h => by
    rw [fpWs_cons]; right
    apply fpWs_get m ls (ws.drop l.size) f (by simpa using hf) a
    simpa [List.drop_drop, Layout.sizes, Nat.add_comm] using h

/-- A structure (one variant, untagged): the footprint of its fields -/
theorem fpW_struct (m : L.Mem) (ls : List Layout) (ws : List L.Word) (a : Nat) :
    fpW m (.adt false [ls]) ws a ↔ fpWs m ls ws a := by
  rw [fpW_adt]
  constructor
  · rintro ⟨v, hv, h0, hf⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    subst h0
    simpa [Layout.sizess] using hf
  · intro hf
    exact ⟨0, by simp, by simp, by simpa [Layout.sizess] using hf⟩

/-! ## A representation has its footprint -/

theorem usize_max_lt : Usize.max < 2 ^ 64 := by
  rw [Usize.max_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' h

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : UInt64.ofNat a = UInt64.ofNat b) : a = b := by
  have := congrArg UInt64.toNat h
  rwa [toNat_ofNat_lt ha, toNat_ofNat_lt hb] at this

/-- The block of a container and the footprints of its elements -/
abbrev elemsFp (m : L.Mem) (off len : Nat) (le : Layout) (a : Nat) : Prop :=
  blockAt off (len * le.size) a ∨ ∃ i, i < len ∧ fpW m le (heapWords m (off + i * le.size) le.size) a

/-- An array by its offset -/
theorem fpW_block_ofNat (m : L.Mem) (le : Layout) (n off : Nat) (hoff : off < 2 ^ 64) (a : Nat) :
    fpW m (.block le n) [UInt64.ofNat off] a ↔ elemsFp m off n le a := by
  rw [fpW_block]; simp only [List.headD_cons, toNat_ofNat_lt hoff, elemsFp]

/-- A slice (or a vector) by its offset and its length -/
theorem fpW_slice_ofNat (m : L.Mem) (le : Layout) (off n : Nat) (hoff : off < 2 ^ 64) (hn : n < 2 ^ 64) (a : Nat) :
    fpW m (.slice le) [UInt64.ofNat off, UInt64.ofNat n] a ↔ elemsFp m off n le a := by
  rw [fpW_slice]
  simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, toNat_ofNat_lt hoff, toNat_ofNat_lt hn,
    elemsFp]

/-- An array by its word -/
theorem fpW_block_one (m : L.Mem) (le : Layout) (n : Nat) (w : L.Word) (a : Nat) :
    fpW m (.block le n) [w] a ↔ elemsFp m w.toNat n le a := by
  rw [fpW_block]; rfl

/-- A slice (or a vector) by its words -/
theorem fpW_slice_two (m : L.Mem) (le : Layout) (w : L.Word) (n : Nat) (hn : n < 2 ^ 64) (a : Nat) :
    fpW m (.slice le) [w, UInt64.ofNat n] a ↔ elemsFp m w.toNat n le a := by
  rw [fpW_slice]
  simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, toNat_ofNat_lt hn, elemsFp]

/-- An ADT whose variants have no field reads nothing -/
theorem fpW_adt_nofields (m : L.Mem) (tagged : Bool) (vs : List (List Layout)) (h : ∀ v, vs.getD v [] = [])
    (ws : List L.Word) (a : Nat) : ¬ fpW m (.adt tagged vs) ws a := by
  rw [fpW_adt]; rintro ⟨v, -, -, hf⟩; rw [h v, fpWs_nil] at hf; exact hf

/-- `continue`: the payload -/
theorem fpW_cont_words (m : L.Mem) (la lb : Layout) (wa : List L.Word) (hlen : wa.length = la.size) (a : Nat) :
    fpW m (.cf la lb) (0 :: wa ++ zeros lb.size) a ↔ fpW m la wa a := by
  rw [fpW_cf]
  simp only [List.cons_append, List.headD_cons, List.drop_succ_cons, List.drop_zero, true_and, List.take_left' hlen]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h
    · exact absurd h (by decide)
  · exact Or.inl

/-- `break`: the payload -/
theorem fpW_done_words (m : L.Mem) (la lb : Layout) (wb : List L.Word) (a : Nat) :
    fpW m (.cf la lb) (1 :: zeros la.size ++ wb) a ↔ fpW m lb wb a := by
  rw [fpW_cf]
  have hd : List.drop (1 + la.size) (1 :: zeros la.size ++ wb) = wb := by
    rw [Nat.add_comm, List.cons_append, List.drop_succ_cons, List.drop_left' (by simp [zeros])]
  simp only [List.cons_append, List.headD_cons] at hd ⊢
  rw [hd]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (by decide)
    · exact h
  · exact fun h => Or.inr ⟨trivial, h⟩

/-- An element of a container avoids what the container's elements avoid -/
theorem elemsFp_elem {m : L.Mem} {off len : Nat} {le : Layout} {fr : Nat → Prop}
    (hav : ∀ a, fr a → ¬ elemsFp m off len le a) (i : Nat) (hi : i < len) :
    ∀ a, fr a → ¬ fpW m le (heapWords m (off + i * le.size) le.size) a :=
  fun a ha hf => hav a ha (Or.inr ⟨i, hi, hf⟩)

/-- An element of an array avoids what the array avoids -/
theorem elem_block_avoid {m : L.Mem} {le : Layout} {n off : Nat} {fr : Nat → Prop} (hoff : off < 2 ^ 64)
    (hav : ∀ a, fr a → ¬ fpW m (.block le n) [UInt64.ofNat off] a) (i : Nat) (hi : i < n) :
    ∀ a, fr a → ¬ fpW m le (heapWords m (off + i * le.size) le.size) a := by
  refine elemsFp_elem (fun a ha hf => hav a ha ?_) i hi
  rw [fpW_block_one, toNat_ofNat_lt hoff]; exact hf

/-- An element of a slice (or a vector) avoids what the slice avoids -/
theorem elem_slice_avoid {m : L.Mem} {le : Layout} {len off : Nat} {fr : Nat → Prop} (hoff : off < 2 ^ 64)
    (hlen : len < 2 ^ 64) (hav : ∀ a, fr a → ¬ fpW m (.slice le) [UInt64.ofNat off, UInt64.ofNat len] a) (i : Nat)
    (hi : i < len) : ∀ a, fr a → ¬ fpW m le (heapWords m (off + i * le.size) le.size) a := by
  refine elemsFp_elem (fun a ha hf => hav a ha ?_) i hi
  rw [fpW_slice_two _ _ _ _ hlen, toNat_ofNat_lt hoff]; exact hf

/-- A sub-slice (from the element `a`, of `b - a` elements, within the slice) reads what the slice
reads -/
theorem fpW_subslice {m : L.Mem} {le : Layout} {off len a b : Nat} (hab : a ≤ b) (hb : b ≤ len)
    (hlen : len < 2 ^ 64) (hoff : off + len * le.size < 2 ^ 64) (x : Nat) :
    fpW m (.slice le) [UInt64.ofNat (off + a * le.size), UInt64.ofNat (b - a)] x →
      fpW m (.slice le) [UInt64.ofNat off, UInt64.ofNat len] x := by
  have hk : a * le.size + (b - a) * le.size ≤ len * le.size := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  rw [fpW_slice_two _ _ _ _ (by omega), fpW_slice_two _ _ _ _ hlen, toNat_ofNat_lt (by omega),
    toNat_ofNat_lt (by omega)]
  rintro (⟨h1, h2⟩ | ⟨i, hi, hf⟩)
  · exact Or.inl ⟨by omega, by omega⟩
  · refine Or.inr ⟨a + i, by omega, ?_⟩
    rwa [Nat.add_mul, ← Nat.add_assoc]

theorem noBlockss_getD : ∀ (vs : List (List Layout)), noBlockLss vs = true → ∀ v,
    noBlockLs (vs.getD v []) = true
  | [], _, _ => rfl
  | ls :: vs, h, 0 => by simp only [noBlockLss, Bool.and_eq_true] at h; exact h.1
  | ls :: vs, h, v + 1 => by
    simp only [noBlockLss, Bool.and_eq_true] at h; exact noBlockss_getD vs h.2 v

mutual
  /-- A layout without containers reads nothing -/
  theorem fpW_noBlock (m : L.Mem) : ∀ (l : Layout), noBlockL l = true → ∀ ws a, ¬ fpW m l ws a
    | .word, _, ws, a => by rw [fpW_word]; exact id
    | .limbs n, _, ws, a => by rw [fpW_limbs]; exact id
    | .tuple ls, h, ws, a => by
      rw [fpW_tuple]; exact fpWs_noBlock m ls (by simpa [noBlockL] using h) ws a
    | .adt t vs, h, ws, a => by
      rw [fpW_adt]
      rintro ⟨v, hv, -, hf⟩
      exact fpWs_noBlock m (vs.getD v []) (noBlockss_getD vs (by simpa [noBlockL] using h) v) _ a hf
    | .cf la lb, h, ws, a => by
      simp only [noBlockL, Bool.and_eq_true] at h
      rw [fpW_cf]
      rintro (⟨-, hf⟩ | ⟨-, hf⟩)
      · exact fpW_noBlock m la h.1 _ a hf
      · exact fpW_noBlock m lb h.2 _ a hf
    | .block _ _, h, _, _ => by simp [noBlockL] at h
    | .slice _, h, _, _ => by simp [noBlockL] at h
    | .iter _, h, _, _ => by simp [noBlockL] at h
    | .setter _, h, _, _ => by simp [noBlockL] at h
    | .back _, h, _, _ => by simp [noBlockL] at h
  termination_by l => sizeOf l
  decreasing_by all_goals first
    | decreasing_tactic
    | (simp_wf; have := sizeOf_getD_le vs v; omega)
  theorem fpWs_noBlock (m : L.Mem) : ∀ (ls : List Layout), noBlockLs ls = true → ∀ ws a, ¬ fpWs m ls ws a
    | [], _, ws, a => by rw [fpWs_nil]; exact id
    | l :: ls, h, ws, a => by
      simp only [noBlockLs, Bool.and_eq_true] at h
      rw [fpWs_cons]
      rintro (hf | hf)
      · exact fpW_noBlock m l h.1 _ a hf
      · exact fpWs_noBlock m ls h.2 _ a hf
  termination_by ls => sizeOf ls
end

/-- No element -/
theorem elemsFp_zero (m : L.Mem) (off : Nat) (le : Layout) (a : Nat) : ¬ elemsFp m off 0 le a := by
  rintro (⟨h1, h2⟩ | ⟨i, hi, -⟩)
  · simp at h2; omega
  · exact absurd hi (Nat.not_lt_zero _)

/-- The elements of a fresh block holding the words `chunk i` of values avoiding the frame -/
theorem elemsFp_fresh {m : L.Mem} {off n : Nat} {le : Layout} {fr : Nat → Prop} (hfresh : ∀ a, fr a → a < off)
    (hel : ∀ i, i < n → ∀ a, fr a → ¬ fpW m le (heapWords m (off + i * le.size) le.size) a) :
    ∀ a, fr a → ¬ elemsFp m off n le a := by
  rintro a ha (⟨h1, -⟩ | ⟨i, hi, hf⟩)
  · have := hfresh a ha; omega
  · exact hel i hi a ha hf

/-- An iterator over a slice reads what the slice reads -/
theorem fpW_iter_of_slice (m : L.Mem) (le : Layout) (ws : List L.Word) (hlen : ws.length = 2) (w : L.Word)
    (a : Nat) : fpW m (.iter le) (ws ++ [w]) a ↔ fpW m (.slice le) ws a := by
  match ws, hlen with
  | [_, _], _ => rw [fpW_iter, fpW_slice]; rfl

/-- An iterator over an array reads what the array reads -/
theorem fpW_iter_block (m : L.Mem) (le : Layout) (n : Nat) (w w' : L.Word) (a : Nat) :
    fpW m (.iter le) [w, UInt64.ofNat n, w'] a → fpW m (.block le n) [w] a := by
  rw [fpW_iter, fpW_block]
  simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]
  have h : n % 2 ^ 64 ≤ n := Nat.mod_le _ _
  rintro (⟨h1, h2⟩ | ⟨i, hi, hf⟩)
  · exact Or.inl ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)⟩
  · exact Or.inr ⟨i, Nat.lt_of_lt_of_le hi h, hf⟩

/-- The next element of an iterator, and the iterator: what the iterator reads -/
theorem fpW_iter_some (m : L.Mem) (le : Layout) (off len i : Nat) (hoff : off < 2 ^ 64) (hlen : len < 2 ^ 64)
    (hi : i < len) (w w' : L.Word) (a : Nat) :
    fpW m (.tuple [.adt true [[], [le]], .iter le])
      ((1 :: heapWords m (off + i * le.size) le.size) ++ [UInt64.ofNat off, UInt64.ofNat len, w]) a →
    fpW m (.iter le) [UInt64.ofNat off, UInt64.ofNat len, w'] a := by
  have hs : (1 :: heapWords m (off + i * le.size) le.size).length = (Layout.adt true [[], [le]]).size := by
    simp [Layout.size, Layout.sizess, Layout.sizes]; omega
  rw [fpW_tuple, fpWs_cons_append _ _ _ _ _ hs, fpWs_one _ _ _ (by simp [Layout.size])]
  rintro (h | h)
  · rw [fpW_adt] at h
    obtain ⟨v, hv, htag, hf⟩ := h
    simp only [↓reduceIte, List.headD_cons] at htag
    simp only [List.length_cons, List.length_nil] at hv
    obtain rfl : v = 1 := by
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · exact absurd htag (by decide)
      · rfl
    simp only [↓reduceIte, List.getD_cons_succ, List.getD_cons_zero, List.take_succ_cons, List.take_zero,
      Layout.sizess, Layout.sizes, Nat.add_zero, List.drop_succ_cons, List.drop_zero] at hf
    rw [fpWs_one _ _ _ (by simp)] at hf
    rw [fpW_iter]
    simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, toNat_ofNat_lt hoff, toNat_ofNat_lt hlen]
    exact Or.inr ⟨i, hi, hf⟩
  · rw [fpW_iter] at h ⊢; exact h

/-- No next element, and the iterator: what the iterator reads -/
theorem fpW_iter_none (m : L.Mem) (le : Layout) (wi : List L.Word) (hwi : wi.length = 3) (a : Nat) :
    fpW m (.tuple [.adt true [[], [le]], .iter le]) ((0 :: zeros le.size) ++ wi) a → fpW m (.iter le) wi a := by
  have hs : (0 :: zeros le.size).length = (Layout.adt true [[], [le]]).size := by
    simp [zeros, Layout.size, Layout.sizess, Layout.sizes]; omega
  rw [fpW_tuple, fpWs_cons_append _ _ _ _ _ hs, fpWs_one _ _ _ (by simp [Layout.size, hwi])]
  rintro (h | h)
  · rw [fpW_adt] at h
    obtain ⟨v, hv, htag, hf⟩ := h
    simp only [↓reduceIte, List.headD_cons] at htag
    simp only [List.length_cons, List.length_nil] at hv
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · simp only [List.getD_cons_zero, fpWs_nil] at hf
    · exact absurd htag (by decide)
  · exact h

/-- A borrowed element and its setter: the element, and the container -/
theorem fpW_borrow (m : L.Mem) (le lc : Layout) (we wc : List L.Word) (wi : L.Word) (hwe : we.length = le.size)
    (hwc : wc.length = lc.size) (a : Nat) :
    fpW m (.tuple [le, .setter lc]) (we ++ (wc ++ [wi])) a → fpW m le we a ∨ fpW m lc wc a := by
  rw [fpW_tuple, fpWs_cons_append _ _ _ _ _ hwe, fpWs_one _ _ _ (by simp [Layout.size, hwc]), fpW_setter,
    List.dropLast_concat]
  exact id

/-- The slice of an array and its backward function: the array -/
theorem fpW_to_slice (m : L.Mem) (le : Layout) (n : Nat) (w : L.Word) (a : Nat) :
    fpW m (.tuple [.slice le, .back (.block le n)]) [w, UInt64.ofNat n, w, 0, 0] a → fpW m (.block le n) [w] a := by
  rw [fpW_tuple, fpWs_cons, fpWs_cons, fpWs_nil, fpW_back]
  simp only [Layout.size, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, or_false,
    List.dropLast_cons₂, List.dropLast_singleton]
  rintro (h | h)
  · rw [fpW_slice] at h
    rw [fpW_block]
    simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero] at h ⊢
    have hn : n % 2 ^ 64 ≤ n := Nat.mod_le _ _
    rcases h with ⟨h1, h2⟩ | ⟨i, hi, hf⟩
    · exact Or.inl ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)⟩
    · exact Or.inr ⟨i, Nat.lt_of_lt_of_le hi hn, hf⟩
  · exact h

/-- The sub-slice of an array and its backward function: the array -/
theorem fpW_to_subslice (m : L.Mem) (le : Layout) (n : Nat) (off a b : Nat) (hab : a ≤ b) (hb : b ≤ n)
    (hn : n < 2 ^ 64) (hoff : off + n * le.size < 2 ^ 64) (wlo wsub : L.Word) (x : Nat) :
    fpW m (.tuple [.slice le, .back (.block le n)])
      [UInt64.ofNat (off + a * le.size), UInt64.ofNat (b - a), UInt64.ofNat off, wlo, wsub] x →
      fpW m (.block le n) [UInt64.ofNat off] x := by
  rw [fpW_tuple, fpWs_cons, fpWs_cons, fpWs_nil, fpW_back]
  simp only [Layout.size, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, or_false,
    List.dropLast_cons₂, List.dropLast_singleton]
  rintro (h | h)
  · have := fpW_subslice hab hb hn hoff x h
    rw [fpW_slice_two _ _ _ _ hn] at this
    rw [fpW_block_one]; exact this
  · exact h

/-- The words of an ADT of variant `v` with the fields `wf`: the footprint of the fields -/
theorem fpW_adt_words (m : L.Mem) (tagged : Bool) (vs : List (List Layout)) (v : Nat) (hv : v < vs.length)
    (hlen : vs.length < 2 ^ 64) (htag : tagged = false → vs.length ≤ 1) (wf : List L.Word)
    (hwf : wf.length = Layout.sizes (vs.getD v [])) (a : Nat) :
    fpW m (.adt tagged vs) ((if tagged then [UInt64.ofNat v] else []) ++ zeros (Layout.sizess (vs.take v)) ++ wf ++
      zeros (Layout.sizess (vs.drop (v + 1)))) a ↔ fpWs m (vs.getD v []) wf a := by
  have hdrop : ((if tagged then [UInt64.ofNat v] else []) ++ zeros (Layout.sizess (vs.take v)) ++ wf ++
      zeros (Layout.sizess (vs.drop (v + 1)))).drop ((if tagged then 1 else 0) + Layout.sizess (vs.take v)) =
      wf ++ zeros (Layout.sizess (vs.drop (v + 1))) := by
    have hpre : ((if tagged then [UInt64.ofNat v] else []) ++ zeros (Layout.sizess (vs.take v))).length =
        (if tagged then 1 else 0) + Layout.sizess (vs.take v) := by cases tagged <;> simp [zeros] <;> omega
    rw [List.append_assoc _ wf, List.drop_left' hpre]
  rw [fpW_adt]
  constructor
  · rintro ⟨v', hv', htag', hfp⟩
    obtain rfl : v' = v := by
      cases tagged with
      | true =>
        simp only [↓reduceIte, List.cons_append, List.headD_cons] at htag'
        exact (ofNat_inj (by omega) (by omega) htag').symm
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at htag'; have := htag rfl; omega
    rw [hdrop, fpWs_append m _ _ _ hwf] at hfp
    exact hfp
  · intro hfp
    refine ⟨v, hv, ?_, ?_⟩
    · cases tagged with
      | true => simp
      | false => have := htag rfl; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · rw [hdrop, fpWs_append m _ _ _ hwf]; exact hfp

section
variable {N : Type} [TypeNames N]

/-- The footprint of a representation: below the top of the arena, and an extension which
writes outside it keeps the representation and the footprint -/
def FpW (W : WEnv N) (m : L.Mem) (l : Layout) (τ : Ty N) (x : τ.denote W.env) (ws : List L.Word) : Prop :=
  (∀ a, fpW m l ws a → a < top m) ∧ ∀ (D : Nat → Prop) (m' : L.Mem), MemExtW D m m' →
    (∀ a, D a → ¬ fpW m l ws a) → Rep W m' l τ x ws ∧ ∀ a, fpW m' l ws a ↔ fpW m l ws a

/-- The same for the components of a tuple -/
def FpWT (W : WEnv N) (m : L.Mem) (ls : List Layout) (tys : List (Ty N)) (x : Tys.denoteTuple W.env tys)
    (ws : List L.Word) : Prop :=
  (∀ a, fpWs m ls ws a → a < top m) ∧ ∀ (D : Nat → Prop) (m' : L.Mem), MemExtW D m m' →
    (∀ a, D a → ¬ fpWs m ls ws a) → RepTuple W m' ls tys x ws ∧ ∀ a, fpWs m' ls ws a ↔ fpWs m ls ws a

/-- The same for the fields of a variant -/
def FpWF (W : WEnv N) (m : L.Mem) (ls : List Layout) (Δ : List (Ty N)) (xs : HList (Tys.denote W.env Δ))
    (ws : List L.Word) : Prop :=
  (∀ a, fpWs m ls ws a → a < top m) ∧ ∀ (D : Nat → Prop) (m' : L.Mem), MemExtW D m m' →
    (∀ a, D a → ¬ fpWs m ls ws a) → RepFields W m' ls Δ xs ws ∧ ∀ a, fpWs m' ls ws a ↔ fpWs m ls ws a

/-- A representation which does not read the memory -/
theorem FpW_noread {W : WEnv N} {m : L.Mem} {l : Layout} {τ : Ty N} {x : τ.denote W.env} {ws : List L.Word}
    (hfp : ∀ m' a, ¬ fpW m' l ws a) (hr : ∀ m', Rep W m' l τ x ws) : FpW W m l τ x ws :=
  ⟨fun a ha => (hfp m a ha).elim, fun _ m' _ _ => ⟨hr m', fun a => iff_of_false (hfp m' a) (hfp m a)⟩⟩

/-- The elements of a container in its block -/
theorem elems_FpW {W : WEnv N} {m : L.Mem} {le : Layout} {τ : Ty N} (xs : List (τ.denote W.env)) (off : Nat)
    (hoff : off + xs.length * le.size ≤ top m)
    (hE : ∀ (i : Nat) (hi : i < xs.length), FpW W m le τ xs[i] (heapWords m (off + i * le.size) le.size)) :
    (∀ a, elemsFp m off xs.length le a → a < top m) ∧ ∀ (D : Nat → Prop) (m' : L.Mem), MemExtW D m m' →
      (∀ a, D a → ¬ elemsFp m off xs.length le a) →
      (∀ (i : Nat) (hi : i < xs.length), Rep W m' le τ xs[i] (heapWords m' (off + i * le.size) le.size)) ∧
      ∀ a, elemsFp m' off xs.length le a ↔ elemsFp m off xs.length le a := by
  have hrange : ∀ i, i < xs.length → off + i * le.size + le.size ≤ top m := fun i hi => by
    have : (i + 1) * le.size ≤ xs.length * le.size := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at this; omega
  have hheap : ∀ (D : Nat → Prop) (m' : L.Mem), MemExtW D m m' → (∀ a, D a → ¬ elemsFp m off xs.length le a) →
      ∀ i, i < xs.length → heapWords m' (off + i * le.size) le.size = heapWords m (off + i * le.size) le.size :=
    fun D m' hm hD i hi => heapWords_extW hm (hrange i hi) fun a h1 h2 hd => hD a hd (Or.inl ⟨by omega, by
      have : (i + 1) * le.size ≤ xs.length * le.size := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at this; omega⟩)
  refine ⟨fun a ha => ?_, fun D m' hm hD => ⟨fun i hi => ?_, fun a => ?_⟩⟩
  · rcases ha with ⟨_, h2⟩ | ⟨i, hi, hf⟩
    · omega
    · exact (hE i hi).1 a hf
  · rw [hheap D m' hm hD i hi]
    exact ((hE i hi).2 D m' hm fun a hd hf => hD a hd (Or.inr ⟨i, hi, hf⟩)).1
  · simp only [elemsFp]
    refine or_congr Iff.rfl ⟨fun ⟨i, hi, hf⟩ => ⟨i, hi, ?_⟩, fun ⟨i, hi, hf⟩ => ⟨i, hi, ?_⟩⟩
    · rw [hheap D m' hm hD i hi] at hf
      exact ((((hE i hi).2 D m' hm fun a hd hf' => hD a hd (Or.inr ⟨i, hi, hf'⟩)).2 a).mp hf)
    · rw [hheap D m' hm hD i hi]
      exact ((((hE i hi).2 D m' hm fun a hd hf' => hD a hd (Or.inr ⟨i, hi, hf'⟩)).2 a).mpr hf)

end

section
variable {N : Type} [TypeNames N]

/-- A representation whose footprint is that of an inner one (a payload, a container) -/
theorem FpW.of_inner {W : WEnv N} {m : L.Mem} {l l' : Layout} {τ τ' : Ty N} {x : τ.denote W.env}
    {x' : τ'.denote W.env} {ws ws' : List L.Word} (h : FpW W m l' τ' x' ws')
    (hfp : ∀ m' a, fpW m' l ws a ↔ fpW m' l' ws' a) (hrep : ∀ m', Rep W m' l' τ' x' ws' → Rep W m' l τ x ws) :
    FpW W m l τ x ws :=
  ⟨fun a ha => h.1 a ((hfp m a).mp ha), fun D m' hm hD => by
    obtain ⟨hr, hs⟩ := h.2 D m' hm fun a hd hf => hD a hd ((hfp m a).mpr hf)
    exact ⟨hrep m' hr, fun a => by rw [hfp m', hfp m]; exact hs a⟩⟩

/-- A container: its block and its elements -/
theorem FpW.of_elems {W : WEnv N} {m : L.Mem} {l le : Layout} {τ τe : Ty N} {x : τ.denote W.env}
    {ws : List L.Word} (xs : List (τe.denote W.env)) (off : Nat) (hoff : off + xs.length * le.size ≤ top m)
    (hE : ∀ (i : Nat) (hi : i < xs.length), FpW W m le τe xs[i] (heapWords m (off + i * le.size) le.size))
    (hfp : ∀ m' a, fpW m' l ws a ↔ elemsFp m' off xs.length le a)
    (hrep : ∀ m', top m ≤ top m' →
      (∀ (i : Nat) (hi : i < xs.length), Rep W m' le τe xs[i] (heapWords m' (off + i * le.size) le.size)) →
      Rep W m' l τ x ws) : FpW W m l τ x ws := by
  obtain ⟨hb, he⟩ := elems_FpW xs off hoff hE
  refine ⟨fun a ha => hb a ((hfp m a).mp ha), fun D m' hm hD => ?_⟩
  obtain ⟨hr, hs⟩ := he D m' hm fun a hd hf => hD a hd ((hfp m a).mpr hf)
  exact ⟨hrep m' hm.le_top hr, fun a => by rw [hfp m', hfp m]; exact hs a⟩

end

section
variable {N : Type} [TypeNames N] [Repr N] [DecidableEq N]

set_option maxHeartbeats 1000000 in
/-- The footprints, by induction on the size of the layout (as the lengths, `length_aux`) -/
theorem fp_aux : ∀ (n : Nat),
    (∀ (W : WEnv N) (l : Layout), sizeOf l ≤ n → ∀ (φ : Ty N) (x : φ.denote W.env) (ws : List L.Word)
      (m : L.Mem) (k : Nat), layoutF k φ = .ok l → ArenaOK m → Rep W m l φ x ws → FpW W m l φ x ws) ∧
    (∀ (W : WEnv N) (ls : List Layout), sizeOf ls ≤ n → ∀ (tys : List (Ty N))
      (x : Tys.denoteTuple W.env tys) (ws : List L.Word) (m : L.Mem) (k : Nat),
      layoutsAt (layoutF k) tys = .ok ls → ArenaOK m → RepTuple W m ls tys x ws → FpWT W m ls tys x ws) ∧
    (∀ (W : WEnv N) (targs : List (Ty N)) (cargs : List CArg)
      (f : Layout → (t : Ty N) → L.Mem → t.denote W.env → List L.Word → Prop) (ls : List Layout),
      sizeOf ls ≤ n → FBelow W f (sizeOf ls) →
      ∀ (Δ : List (Ty N)), Tys.plainB Δ = true →
      ∀ (xs : HList (Tys.denote (W.inst targs cargs f).env Δ)) (ws : List L.Word) (m : L.Mem) (k : Nat),
        mapE (fun φ => layoutF k (subst targs cargs φ)) Δ = .ok ls → ArenaOK m →
        RepFields (W.inst targs cargs f) m ls Δ xs ws → FpWF (W.inst targs cargs f) m ls Δ xs ws)
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · intro W l hl; cases l <;> simp at hl
    · intro W ls hl; cases ls <;> simp at hl
    · intro W targs cargs f ls hl; cases ls <;> simp at hl
  | n + 1 => by
    obtain ⟨ihw, iht, ihf⟩ := fp_aux n
    refine ⟨?_, ?_, ?_⟩
    · intro W l hl φ x ws m k h hok hr
      cases k with
      | zero => cases h
      | succ k =>
        rw [layoutF_succ] at h
        cases φ with
        | var i => exact (layoutAt_var _ i l h).elim
        | scalar ty =>
          rcases layoutAt_scalar' _ ty l h with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact FpW_noread (fun m' a => by rw [fpW_word]; exact id) (fun m' => by rw [Rep_scalar] at hr ⊢; exact hr)
          · exact FpW_noread (fun m' a => by rw [fpW_limbs]; exact id) (fun m' => by rw [Rep_limbs] at hr ⊢; exact hr)
        | bool =>
          obtain rfl := layoutAt_bool _ l h
          exact FpW_noread (fun m' a => by rw [fpW_word]; exact id) (fun m' => by rw [Rep_bool] at hr ⊢; exact hr)
        | unit =>
          obtain rfl := layoutAt_unit _ l h
          exact FpW_noread (fun m' a => by rw [fpW_word]; exact id) (fun m' => by rw [Rep_unit] at hr ⊢; exact hr)
        | char =>
          obtain rfl := layoutAt_char _ l h
          exact FpW_noread (fun m' a => by rw [fpW_word]; exact id) (fun m' => by rw [Rep_char] at hr ⊢; exact hr)
        | str => cases h
        | result _ => cases h
        | tuple tys =>
          obtain ⟨ls, rfl, hls⟩ := layoutAt_tuple _ tys l h
          rw [Rep_tuple] at hr
          obtain ⟨hb, he⟩ := iht W ls (by have := Layout.tuple.sizeOf_spec ls; omega) tys x ws m k hls hok hr
          refine ⟨fun a ha => hb a (by rwa [fpW_tuple] at ha), fun D m' hm hD => ?_⟩
          obtain ⟨hr', hs⟩ := he D m' hm fun a hd hf => hD a hd (by rwa [fpW_tuple])
          exact ⟨by rw [Rep_tuple]; exact hr', fun a => by rw [fpW_tuple, fpW_tuple]; exact hs a⟩
        | controlFlow α β =>
          obtain ⟨la, lb, rfl, ha, hb⟩ := layoutAt_cf _ α β l h
          have hsa : sizeOf la ≤ n := by have := Layout.cf.sizeOf_spec la lb; omega
          have hsb : sizeOf lb ≤ n := by have := Layout.cf.sizeOf_spec la lb; omega
          cases x with
          | cont a =>
            rw [Rep_cont] at hr
            obtain ⟨wa, ha', rfl⟩ := hr
            have hlen : wa.length = la.size := Rep_length (k := k + 1) ha ha'
            refine (ihw W la hsa α a wa m (k + 1) ha hok ha').of_inner (fun m' y => ?_)
              (fun m' hr' => by rw [Rep_cont]; exact ⟨wa, hr', rfl⟩)
            rw [fpW_cf]
            simp only [List.cons_append, List.headD_cons, List.drop_succ_cons, List.drop_zero, true_and,
              List.take_left' hlen]
            constructor
            · rintro (h | ⟨h, -⟩)
              · exact h
              · exact absurd h (by decide)
            · exact Or.inl
          | done b =>
            rw [Rep_done] at hr
            obtain ⟨wb, hb', rfl⟩ := hr
            refine (ihw W lb hsb β b wb m (k + 1) hb hok hb').of_inner (fun m' y => ?_)
              (fun m' hr' => by rw [Rep_done]; exact ⟨wb, hr', rfl⟩)
            rw [fpW_cf]
            have hd : List.drop (1 + la.size) (1 :: zeros la.size ++ wb) = wb := by
              rw [Nat.add_comm, List.cons_append, List.drop_succ_cons, List.drop_left' (by simp [zeros])]
            simp only [List.cons_append, List.headD_cons] at hd ⊢
            rw [hd]
            constructor
            · rintro (⟨h, -⟩ | ⟨-, h⟩)
              · exact absurd h (by decide)
              · exact h
            · exact fun h => Or.inr ⟨trivial, h⟩
        | array τ c =>
          obtain ⟨n', hn, le, rfl, hle, hfit, rfl⟩ := layoutAt_array _ τ c l h
          rw [Rep_block] at hr
          obtain ⟨off, rfl, hlen, htop, hel⟩ := hr
          have hoff : (UInt64.ofNat off).toNat = off := toNat_ofNat_lt (by have := hok.1; have := hok.2; omega)
          refine FpW.of_elems (Std.Array.val x) off (by rw [hlen]; exact htop)
            (fun i hi => ihw W le (by have := Layout.block.sizeOf_spec le n'; omega) τ _ _ m (k + 1) hle hok (hel i hi))
            (fun m' y => by rw [fpW_block]; simp only [List.headD_cons, hoff, elemsFp, hlen])
            (fun m' htop' hr' => by rw [Rep_block]; exact ⟨off, rfl, hlen, Nat.le_trans htop htop', hr'⟩)
        | slice τ =>
          obtain ⟨le, hle, rfl⟩ := layoutAt_slice _ τ l h
          rw [Rep_slice] at hr
          obtain ⟨off, rfl, htop, hel⟩ := hr
          have hL : (Slice.val x).length < 2 ^ 64 := Nat.lt_of_le_of_lt (Slice.length_ineq x) usize_max_lt
          have hoff : (UInt64.ofNat off).toNat = off := toNat_ofNat_lt (by have := hok.1; have := hok.2; omega)
          refine FpW.of_elems (Slice.val x) off htop
            (fun i hi => ihw W le (by have := Layout.slice.sizeOf_spec le; omega) τ _ _ m (k + 1) hle hok (hel i hi))
            (fun m' y => by
              rw [fpW_slice]; simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, hoff, elemsFp,
                toNat_ofNat_lt hL])
            (fun m' htop' hr' => by rw [Rep_slice]; exact ⟨off, rfl, Nat.le_trans htop htop', hr'⟩)
        | adt T targs cargs =>
          rcases layoutAt_adt _ T targs cargs l h with ⟨τ, le, rfl, rfl, rfl, hle, rfl⟩ | ⟨τ, le, rfl, rfl, rfl, hle, rfl⟩ |
            ⟨hv, hrep, hpl, hpt, vs, rfl, hvs⟩
          · rw [Rep_vec] at hr
            obtain ⟨off, rfl, htop, hel⟩ := hr
            have hL : (alloc.vec.Vec.val x).length < 2 ^ 64 :=
              Nat.lt_of_le_of_lt (alloc.vec.Vec.property x) usize_max_lt
            have hoff : (UInt64.ofNat off).toNat = off := toNat_ofNat_lt (by have := hok.1; have := hok.2; omega)
            refine FpW.of_elems (alloc.vec.Vec.val x) off htop
              (fun i hi => ihw W le (by have := Layout.slice.sizeOf_spec le; omega) τ _ _ m (k + 1) hle hok (hel i hi))
              (fun m' y => by
                rw [fpW_slice]; simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, hoff, elemsFp,
                  toNat_ofNat_lt hL])
              (fun m' htop' hr' => by rw [Rep_vec]; exact ⟨off, rfl, Nat.le_trans htop htop', hr'⟩)
          · rw [Rep_iter] at hr
            obtain ⟨off, rfl, hi, htop, hel⟩ := hr
            have hL : (Slice.val (core.slice.iter.Iter.slice x)).length < 2 ^ 64 :=
              Nat.lt_of_le_of_lt (Slice.length_ineq _) usize_max_lt
            have hoff : (UInt64.ofNat off).toNat = off := toNat_ofNat_lt (by have := hok.1; have := hok.2; omega)
            refine FpW.of_elems (Slice.val (core.slice.iter.Iter.slice x)) off htop
              (fun i hi => ihw W le (by have := Layout.iter.sizeOf_spec le; omega) τ _ _ m (k + 1) hle hok (hel i hi))
              (fun m' y => by
                rw [fpW_iter]; simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, hoff, elemsFp,
                  toNat_ofNat_lt hL])
              (fun m' htop' hr' => by rw [Rep_iter]; exact ⟨off, rfl, hi, Nat.le_trans htop htop', hr'⟩)
          · have hlenT := layoutAt_adt_len _ T targs cargs _ vs h
            rw [Rep_adt] at hr
            obtain ⟨v, hv', fs, wf, hc, hf, rfl⟩ := hr
            have hlen : vs.length = (TypeRef.variants T).length := mapE_length _ _ _ hvs
            have hvv : v < vs.length := by omega
            have hfk : mapE (fun φ => layoutF k (subst targs cargs φ)) ((TypeRef.variants T).getD v []) =
                .ok (vs.getD v []) := by
              rw [List.getD_eq_getElem _ _ hv', List.getD_eq_getElem _ _ hvv]
              exact mapE_ok_getElem _ _ _ hvs v hv' hvv
            have hpl' : Tys.plainB ((TypeRef.variants T).getD v []) = true :=
              List.all_eq_true.mp hpl _ (getD_mem_of_lt _ _ v hv')
            have hmem := List.sizeOf_lt_of_mem (getD_mem_of_lt vs [] v hvv)
            have hsz : sizeOf (vs.getD v []) ≤ n := by
              have := Layout.adt.sizeOf_spec (decide ((TypeRef.variants T).length > 1)) vs; omega
            have hFB : FBelow W (fun l' t m' y ws' =>
                if _ : sizeOf l' < sizeOf vs then Rep W m' l' t y ws' else False) (sizeOf (vs.getD v [])) :=
              fun l' t m' y ws' hl' => by
                have hlt : sizeOf l' < sizeOf vs := by omega
                simp only [hlt, ↓reduceDIte]
            have hwf : wf.length = Layout.sizes (vs.getD v []) :=
              (length_aux (sizeOf (vs.getD v []))).2.2 W targs cargs _ (vs.getD v []) (Nat.le_refl _) hFB _ hpl'
                fs wf m k hfk hf
            obtain ⟨hbf, hef⟩ := ihf W targs cargs _ (vs.getD v []) hsz hFB _ hpl' fs wf m k hfk hok hf
            have hfp : ∀ m' y, fpW m' (.adt (decide ((TypeRef.variants T).length > 1)) vs)
                ((if decide ((TypeRef.variants T).length > 1) then [UInt64.ofNat v] else []) ++
                  zeros (Layout.sizess (vs.take v)) ++ wf ++ zeros (Layout.sizess (vs.drop (v + 1)))) y ↔
                fpWs m' (vs.getD v []) wf y :=
              fun m' y => fpW_adt_words m' _ vs v hvv (by omega) (fun ht => by simp at ht; omega) wf hwf y
            refine ⟨fun y hy => hbf y ((hfp m y).mp hy), fun D m' hm hD => ?_⟩
            obtain ⟨hr', hs⟩ := hef D m' hm fun y hd hf => hD y hd ((hfp m y).mpr hf)
            exact ⟨by rw [Rep_adt]; exact ⟨v, hv', fs, wf, hc, hr', rfl⟩, fun y => by rw [hfp m', hfp m]; exact hs y⟩
        | arrow a b =>
          rcases layoutAt_arrow _ a b l h with ⟨τ, n', hn, le, rfl, hle, hfit, ⟨hbeq, rfl⟩ | ⟨hbeq, hbeq', rfl⟩⟩ |
            ⟨τ, le, rfl, hbeq, hle, rfl⟩ | ⟨τ, le, rfl, hbeq, hle, rfl⟩
          · rw [Rep_setter_array] at hr
            obtain ⟨v, i, wv, hfv, hb, hv, rfl⟩ := hr
            exact (ihw W (.block le n') (by have := Layout.setter.sizeOf_spec (Layout.block le n'); omega) _ v wv m
              (k + 1) (layoutAt_array_ok _ τ n' hn le hle hfit) hok hv).of_inner
              (fun m' y => by rw [fpW_setter, List.dropLast_concat])
              (fun m' hr' => by rw [Rep_setter_array]; exact ⟨v, i, wv, hfv, hb, hr', rfl⟩)
          · rw [Rep_back] at hr
            obtain ⟨a', lo, sub, wa, hfa, hlo, ha, rfl⟩ := hr
            exact (ihw W (.block le n') (by have := Layout.back.sizeOf_spec (Layout.block le n'); omega) _ a' wa m
              (k + 1) (layoutAt_array_ok _ τ n' hn le hle hfit) hok ha).of_inner
              (fun m' y => by
                rw [fpW_back, show wa ++ [UInt64.ofNat lo, boolWord sub] = (wa ++ [UInt64.ofNat lo]) ++ [boolWord sub]
                  by simp, List.dropLast_concat, List.dropLast_concat])
              (fun m' hr' => by rw [Rep_back]; exact ⟨a', lo, sub, wa, hfa, hlo, hr', rfl⟩)
          · rw [Rep_setter_slice] at hr
            obtain ⟨v, i, wv, hfv, hb, hv, rfl⟩ := hr
            exact (ihw W (.slice le) (by have := Layout.setter.sizeOf_spec (Layout.slice le); omega) _ v wv m
              (k + 1) (layoutAt_slice_ok _ τ le hle) hok hv).of_inner
              (fun m' y => by rw [fpW_setter, List.dropLast_concat])
              (fun m' hr' => by rw [Rep_setter_slice]; exact ⟨v, i, wv, hfv, hb, hr', rfl⟩)
          · rw [Rep_setter_vec] at hr
            obtain ⟨v, i, wv, hfv, hb, hv, rfl⟩ := hr
            exact (ihw W (.slice le) (by have := Layout.setter.sizeOf_spec (Layout.slice le); omega) _ v wv m
              (k + 1) (layoutAt_vec_ok _ τ le hle) hok hv).of_inner
              (fun m' y => by rw [fpW_setter, List.dropLast_concat])
              (fun m' hr' => by rw [Rep_setter_vec]; exact ⟨v, i, wv, hfv, hb, hr', rfl⟩)
    · intro W ls hl tys x ws m k h hok hr
      cases ls with
      | nil =>
        cases tys with
        | nil =>
          rw [RepTuple_nil] at hr; subst hr
          exact ⟨fun a ha => by rw [fpWs_nil] at ha; exact ha.elim, fun D m' _ _ =>
            ⟨by rw [RepTuple_nil], fun a => by simp only [fpWs_nil]⟩⟩
        | cons τ tys => obtain ⟨_, _, h', _⟩ := layoutsAt_cons _ τ tys [] h; cases h'
      | cons l ls =>
        cases tys with
        | nil => cases layoutsAt_nil _ (l :: ls) h
        | cons τ tys =>
          obtain ⟨l', ls', he, hl', hls'⟩ := layoutsAt_cons _ τ tys (l :: ls) h
          simp only [List.cons.injEq] at he
          obtain ⟨h1, h2⟩ := he
          subst l'; subst ls'
          cases tys with
          | nil =>
            obtain rfl := layoutsAt_nil _ ls hls'
            rw [RepTuple_one] at hr
            have hlen : ws.length = l.size := Rep_length (k := k + 1) hl' hr
            obtain ⟨hb, he⟩ := ihw W l (by have := List.cons.sizeOf_spec l ([] : List Layout); omega) τ x ws m (k + 1)
              hl' hok hr
            refine ⟨fun a ha => hb a ((fpWs_one m l ws hlen a).mp ha), fun D m' hm hD => ?_⟩
            obtain ⟨hr', hs⟩ := he D m' hm fun a hd hf => hD a hd ((fpWs_one m l ws hlen a).mpr hf)
            exact ⟨by rw [RepTuple_one]; exact hr', fun a => by
              rw [fpWs_one m' l ws hlen, fpWs_one m l ws hlen]; exact hs a⟩
          | cons τ' tys =>
            obtain ⟨l₂, ls₂, he', _, _⟩ := layoutsAt_cons _ τ' tys ls hls'
            subst he'
            rw [RepTuple_cons] at hr
            obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := hr
            have hlen : w₁.length = l.size := Rep_length (k := k + 1) hl' h₁
            obtain ⟨hb₁, he₁⟩ := ihw W l (by have := List.cons.sizeOf_spec l (l₂ :: ls₂); omega) τ x.1 w₁ m (k + 1)
              hl' hok h₁
            obtain ⟨hb₂, he₂⟩ := iht W _ (by have := List.cons.sizeOf_spec l (l₂ :: ls₂); omega) (τ' :: tys) x.2 w₂ m k
              hls' hok h₂
            refine ⟨fun a ha => ?_, fun D m' hm hD => ?_⟩
            · rcases (fpWs_cons_append m l _ w₁ w₂ hlen a).mp ha with h | h
              · exact hb₁ a h
              · exact hb₂ a h
            · obtain ⟨hr₁, hs₁⟩ := he₁ D m' hm fun a hd hf =>
                hD a hd ((fpWs_cons_append m l _ w₁ w₂ hlen a).mpr (Or.inl hf))
              obtain ⟨hr₂, hs₂⟩ := he₂ D m' hm fun a hd hf =>
                hD a hd ((fpWs_cons_append m l _ w₁ w₂ hlen a).mpr (Or.inr hf))
              exact ⟨by rw [RepTuple_cons]; exact ⟨w₁, w₂, hr₁, hr₂, rfl⟩, fun a => by
                rw [fpWs_cons_append m' l _ w₁ w₂ hlen, fpWs_cons_append m l _ w₁ w₂ hlen, hs₁, hs₂]⟩
    · intro W targs cargs f ls hl hf Δ hpl xs ws m k h hok hr
      cases ls with
      | nil =>
        cases Δ with
        | nil =>
          rw [RepFields_nil] at hr; subst hr
          exact ⟨fun a ha => by rw [fpWs_nil] at ha; exact ha.elim, fun D m' _ _ =>
            ⟨by rw [RepFields_nil], fun a => by simp only [fpWs_nil]⟩⟩
        | cons τ Δ => obtain ⟨_, _, h', _⟩ := mapE_ok_cons _ τ Δ [] h; cases h'
      | cons l ls =>
        cases Δ with
        | nil => cases mapE_ok_nil _ (l :: ls) h
        | cons τ Δ =>
          obtain ⟨l', ls', he, hl', hls'⟩ := mapE_ok_cons _ τ Δ (l :: ls) h
          simp only [List.cons.injEq] at he
          obtain ⟨h1, h2⟩ := he
          subst l'; subst ls'
          obtain ⟨hτ, hΔ⟩ := plains_cons τ Δ hpl
          cases xs with
          | cons x xs =>
            rw [RepFields_cons] at hr
            obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := hr
            have hfl : FBelow W f (sizeOf l) :=
              fun l'' t m' y ws' hl'' => hf l'' t m' y ws' (by have := List.cons.sizeOf_spec l ls; omega)
            have hsub := fun m' => Rep_subst W targs cargs f l τ hτ x
              (cast (denote_subst W.env targs cargs τ).symm x) (cast_heq _ _).symm hfl m' w₁
            have h₁' := (hsub m).mp h₁
            have hlen : w₁.length = l.size := Rep_length (k := k) hl' h₁'
            obtain ⟨hb₁, he₁⟩ := ihw W l (by have := List.cons.sizeOf_spec l ls; omega) _ _ w₁ m k hl' hok h₁'
            obtain ⟨hb₂, he₂⟩ := ihf W targs cargs f ls (by have := List.cons.sizeOf_spec l ls; omega)
              (fun l'' t m' y ws' hl'' => hf l'' t m' y ws' (by have := List.cons.sizeOf_spec l ls; omega))
              Δ hΔ xs w₂ m k hls' hok h₂
            refine ⟨fun a ha => ?_, fun D m' hm hD => ?_⟩
            · rcases (fpWs_cons_append m l _ w₁ w₂ hlen a).mp ha with h | h
              · exact hb₁ a h
              · exact hb₂ a h
            · obtain ⟨hr₁, hs₁⟩ := he₁ D m' hm fun a hd hf =>
                hD a hd ((fpWs_cons_append m l _ w₁ w₂ hlen a).mpr (Or.inl hf))
              obtain ⟨hr₂, hs₂⟩ := he₂ D m' hm fun a hd hf =>
                hD a hd ((fpWs_cons_append m l _ w₁ w₂ hlen a).mpr (Or.inr hf))
              exact ⟨by rw [RepFields_cons]; exact ⟨w₁, w₂, (hsub m').mpr hr₁, hr₂, rfl⟩, fun a => by
                rw [fpWs_cons_append m' l _ w₁ w₂ hlen, fpWs_cons_append m l _ w₁ w₂ hlen, hs₁, hs₂]⟩

end

/-! ## The footprints of the values of the compiler

A value the compiler computes is represented, with its footprint when its descriptor is
plain (`RepF`), avoiding a *frame*: words of the arena below its top which the footprints of
the live variables avoid (`CtxRel`). The theorems of the expressions and statements state it
of every value: a value is made of the values it reads and of fresh blocks. -/

section
variable {N : Type} [TypeNames N] [Repr N] [DecidableEq N]

/-- The footprint of a representation at a layout the compiler computed, at an instance -/
theorem Rep_fpW_inst (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) {resolve : Ty N → Ty N}
    (hres : resolve = subst R C) {τ : Ty N} (hpl : τ.plain) {l : Layout} (hl : layout resolve τ = .ok l)
    {x : τ.denote (W₀.instW R C).env} {m : L.Mem} {ws : List L.Word} (hok : ArenaOK m)
    (hr : Rep (W₀.instW R C) m l τ x ws) : FpW (W₀.instW R C) m l τ x ws := by
  subst hres
  have h := (fp_aux (sizeOf l)).1 W₀ l (Nat.le_refl _) _ _ ws m maxDepth hl hok
    ((Rep_instW W₀ R C l τ hpl x m ws).mp hr)
  refine ⟨h.1, fun D m' hm hD => ?_⟩
  obtain ⟨hr', hs⟩ := h.2 D m' hm hD
  exact ⟨(Rep_instW W₀ R C l τ hpl x m' ws).mpr hr', hs⟩

end

section
variable {N : Type} [TypeNames N]

/-- The footprint stays one after an extension which writes outside it -/
theorem FpW.stable {W : WEnv N} {m m' : L.Mem} {l : Layout} {τ : Ty N} {x : τ.denote W.env} {ws : List L.Word}
    {D : Nat → Prop} (h : FpW W m l τ x ws) (hm : MemExtW D m m') (hD : ∀ a, D a → ¬ fpW m l ws a) :
    FpW W m' l τ x ws := by
  have hs := (h.2 D m' hm hD).2
  refine ⟨fun a ha => Nat.lt_of_lt_of_le (h.1 a ((hs a).mp ha)) hm.le_top, fun D' m'' hm' hD' => ?_⟩
  obtain ⟨hr, hs'⟩ := h.2 (fun a => D a ∨ D' a) m'' ((hm.mono fun _ h => Or.inl h).trans (hm'.mono fun _ h => Or.inr h))
    (fun a ha => ha.elim (hD a) (fun hd hf => hD' a hd ((hs a).mpr hf)))
  exact ⟨hr, fun a => (hs' a).trans (hs a).symm⟩

/-- A representation with, when the descriptor is plain, its footprint avoiding the frame `fr` -/
def RepF (W : WEnv N) (fr : Nat → Prop) (m : L.Mem) (l : Layout) (τ : Ty N) (x : τ.denote W.env)
    (ws : List L.Word) [DecidableEq N] : Prop :=
  Rep W m l τ x ws ∧ (τ.plain → FpW W m l τ x ws ∧ ∀ a, fr a → ¬ fpW m l ws a)

/-- A representation which does not read the memory, avoiding any frame -/
theorem RepF.noread [DecidableEq N] {W : WEnv N} {fr : Nat → Prop} {m : L.Mem} {l : Layout} {τ : Ty N}
    {x : τ.denote W.env} {ws : List L.Word} (hfp : ∀ m' a, ¬ fpW m' l ws a) (hr : ∀ m', Rep W m' l τ x ws) :
    RepF W fr m l τ x ws :=
  ⟨hr m, fun _ => ⟨FpW_noread hfp hr, fun a _ => hfp m a⟩⟩

/-- For a representation which does not read the memory, the footprint is no condition -/
theorem RepF_iff_of_noread [DecidableEq N] {W : WEnv N} {fr : Nat → Prop} {m : L.Mem} {l : Layout} {τ : Ty N}
    {x : τ.denote W.env} {ws : List L.Word} (hfp : ∀ m' a, ¬ fpW m' l ws a)
    (hr : ∀ m m', Rep W m l τ x ws → Rep W m' l τ x ws) : RepF W fr m l τ x ws ↔ Rep W m l τ x ws :=
  ⟨fun h => h.1, fun h => RepF.noread hfp fun m' => hr m m' h⟩

theorem fpW_word_not (m : L.Mem) (ws : List L.Word) (a : Nat) : ¬ fpW m .word ws a := by rw [fpW_word]; exact id

theorem fpW_limbs_not (m : L.Mem) (n : Nat) (ws : List L.Word) (a : Nat) : ¬ fpW m (.limbs n) ws a := by
  rw [fpW_limbs]; exact id

/-- A scalar (a word) -/
theorem RepF_scalar [DecidableEq N] (W : WEnv N) (fr : Nat → Prop) (m : L.Mem) (ty : ScalarTy) (x : ty.denote)
    (ws : List L.Word) : RepF W fr m .word (.scalar ty) x ws ↔ Rep W m .word (.scalar ty) x ws :=
  RepF_iff_of_noread (fun m' a => fpW_word_not m' _ a) fun m m' h => by rw [Rep_scalar] at h ⊢; exact h

/-- A scalar wider than a word (its limbs) -/
theorem RepF_limbs [DecidableEq N] (W : WEnv N) (fr : Nat → Prop) (m : L.Mem) (n : Nat) (ty : ScalarTy) (x : ty.denote)
    (ws : List L.Word) : RepF W fr m (.limbs n) (.scalar ty) x ws ↔ Rep W m (.limbs n) (.scalar ty) x ws :=
  RepF_iff_of_noread (fun m' a => fpW_limbs_not m' n _ a) fun m m' h => by rw [Rep_limbs] at h ⊢; exact h

/-- A boolean -/
theorem RepF_bool [DecidableEq N] (W : WEnv N) (fr : Nat → Prop) (m : L.Mem) (b : Bool) (ws : List L.Word) :
    RepF W fr m .word .bool b ws ↔ Rep W m .word .bool b ws :=
  RepF_iff_of_noread (fun m' a => fpW_word_not m' _ a) fun m m' h => by rw [Rep_bool] at h ⊢; exact h

/-- A unit -/
theorem RepF_unit [DecidableEq N] (W : WEnv N) (fr : Nat → Prop) (m : L.Mem) (u : Unit) (ws : List L.Word) :
    RepF W fr m .word .unit u ws ↔ Rep W m .word .unit u ws :=
  RepF_iff_of_noread (fun m' a => fpW_word_not m' _ a) fun m m' h => by rw [Rep_unit] at h ⊢; exact h

/-- An extension which writes outside the footprint keeps the representation (when its
descriptor is plain) -/
theorem RepF.stable [DecidableEq N] {W : WEnv N} {fr : Nat → Prop} {m m' : L.Mem} {l : Layout} {τ : Ty N}
    {x : τ.denote W.env} {ws : List L.Word} {D : Nat → Prop} (h : RepF W fr m l τ x ws) (hpl : τ.plain)
    (hm : MemExtW D m m') (hD : ∀ a, D a → ¬ fpW m l ws a) : RepF W fr m' l τ x ws := by
  obtain ⟨hfp, hav⟩ := h.2 hpl
  have hs := (hfp.2 D m' hm hD).2
  exact ⟨(hfp.2 D m' hm hD).1, fun _ => ⟨hfp.stable hm hD, fun a ha hf => hav a ha ((hs a).mp hf)⟩⟩

/-- An extension of the memory keeps it -/
theorem RepF.mono [DecidableEq N] {W : WEnv N} (hW : W.mono) {fr : Nat → Prop} {m m' : L.Mem} {l : Layout}
    {τ : Ty N} {x : τ.denote W.env} {ws : List L.Word} (h : RepF W fr m l τ x ws) (hm : MemExt m m') :
    RepF W fr m' l τ x ws :=
  ⟨Rep_mono hW hm h.1, fun hpl => (h.stable hpl hm fun _ h => h.elim).2 hpl⟩

/-- A smaller frame -/
theorem RepF.frame [DecidableEq N] {W : WEnv N} {fr fr' : Nat → Prop} {m : L.Mem} {l : Layout} {τ : Ty N}
    {x : τ.denote W.env} {ws : List L.Word} (h : RepF W fr m l τ x ws) (hfr : ∀ a, fr' a → fr a) :
    RepF W fr' m l τ x ws :=
  ⟨h.1, fun hpl => ⟨(h.2 hpl).1, fun a ha => (h.2 hpl).2 a (hfr a ha)⟩⟩

/-- The values of an environment, each represented with its footprint avoiding the frame -/
def RepEnvF [DecidableEq N] (W : WEnv N) (fr : Nat → Prop) (m : L.Mem) :
    (ls : List Layout) → (tys : List (Ty N)) → Env N W.env tys → List L.Word → Prop
  | [], [], .nil, ws => ws = []
  | l :: ls, τ :: tys, .cons x xs, ws => ∃ w₁ w₂, RepF W fr m l τ x w₁ ∧ RepEnvF W fr m ls tys xs w₂ ∧ ws = w₁ ++ w₂
  | _, _, _, _ => False

theorem RepEnvF.toRepEnv [DecidableEq N] {W : WEnv N} {fr : Nat → Prop} {m : L.Mem} :
    ∀ {ls : List Layout} {tys : List (Ty N)} {xs : Env N W.env tys} {ws : List L.Word},
      RepEnvF W fr m ls tys xs ws → RepEnv W m ls tys xs ws
  | [], [], .nil, _, h => by simp only [RepEnvF] at h; simp only [RepEnv]; exact h
  | _ :: _, _ :: _, .cons _ _, _, h => by
    simp only [RepEnvF] at h
    obtain ⟨w₁, w₂, h₁, h₂, he⟩ := h
    simp only [RepEnv]
    exact ⟨w₁, w₂, h₁.1, h₂.toRepEnv, he⟩

theorem RepEnvF.mono [DecidableEq N] {W : WEnv N} (hW : W.mono) {fr : Nat → Prop} {m m' : L.Mem}
    (hm : MemExt m m') :
    ∀ {ls : List Layout} {tys : List (Ty N)} {xs : Env N W.env tys} {ws : List L.Word},
      RepEnvF W fr m ls tys xs ws → RepEnvF W fr m' ls tys xs ws
  | [], [], .nil, _, h => h
  | _ :: _, _ :: _, .cons _ _, _, h => by
    simp only [RepEnvF] at h ⊢
    obtain ⟨w₁, w₂, h₁, h₂, he⟩ := h
    exact ⟨w₁, w₂, h₁.mono hW hm, RepEnvF.mono hW hm h₂, he⟩

end

section
variable {N : Type} [TypeNames N] [Repr N] [DecidableEq N]

/-- A representation at a computed layout, whose footprint avoids the frame -/
theorem RepF.of_rep (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) {resolve : Ty N → Ty N}
    (hres : resolve = subst R C) {fr : Nat → Prop} {τ : Ty N} {l : Layout} (hl : layout resolve τ = .ok l)
    {x : τ.denote (W₀.instW R C).env} {m : L.Mem} {ws : List L.Word} (hok : ArenaOK m)
    (hr : Rep (W₀.instW R C) m l τ x ws) (hav : τ.plain → ∀ a, fr a → ¬ fpW m l ws a) :
    RepF (W₀.instW R C) fr m l τ x ws :=
  ⟨hr, fun hpl => ⟨Rep_fpW_inst W₀ R C hres hpl hl hok hr, hav hpl⟩⟩

/-- A representation at a computed layout without containers -/
theorem RepF.of_rep_noBlock (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) {resolve : Ty N → Ty N}
    (hres : resolve = subst R C) {fr : Nat → Prop} {τ : Ty N} {l : Layout} (hl : layout resolve τ = .ok l)
    {x : τ.denote (W₀.instW R C).env} {m : L.Mem} {ws : List L.Word} (hok : ArenaOK m)
    (hr : Rep (W₀.instW R C) m l τ x ws) (hnb : noBlockL l = true) : RepF (W₀.instW R C) fr m l τ x ws :=
  RepF.of_rep W₀ R C hres hl hok hr fun _ a _ => fpW_noBlock m l hnb ws a

/-- The words of an environment of plain types at the layouts the compiler computed -/
theorem RepEnvF.length (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) {fr : Nat → Prop} {m : L.Mem} {k : Nat} :
    ∀ {ls : List Layout} {tys : List (Ty N)} {xs : Env N (W₀.instW R C).env tys} {ws : List L.Word},
      RepEnvF (W₀.instW R C) fr m ls tys xs ws → Tys.plainB tys = true →
      layoutsAt (layoutF k) (substs R C tys) = .ok ls → ws.length = Layout.sizes ls
  | [], [], .nil, _, h, _, _ => by simp only [RepEnvF] at h; subst h; rfl
  | l :: ls, τ :: tys, .cons x xs, ws, h, hpl, hls => by
    simp only [RepEnvF] at h
    obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := h
    obtain ⟨hτ, htys⟩ := plains_cons τ tys hpl
    simp only [substs] at hls
    obtain ⟨l', ls', he, hl', hls'⟩ := layoutsAt_cons _ _ _ _ hls
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hlen : w₁.length = l.size := Rep_length (k := k + 1) hl' ((Rep_instW W₀ R C l τ hτ x m w₁).mp h₁.1)
    simp only [List.length_append, hlen, RepEnvF.length W₀ R C h₂ htys hls', Layout.sizes]

/-- The words of an environment of plain types at the layouts the compiler computed (the
representations alone) -/
theorem RepEnv.length_inst (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) {m : L.Mem} {k : Nat} :
    ∀ {ls : List Layout} {tys : List (Ty N)} {xs : Env N (W₀.instW R C).env tys} {ws : List L.Word},
      RepEnv (W₀.instW R C) m ls tys xs ws → Tys.plainB tys = true →
      layoutsAt (layoutF k) (substs R C tys) = .ok ls → ws.length = Layout.sizes ls
  | [], [], .nil, _, h, _, _ => by simp only [RepEnv] at h; subst h; rfl
  | l :: ls, τ :: tys, .cons x xs, ws, h, hpl, hls => by
    simp only [RepEnv] at h
    obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := h
    obtain ⟨hτ, htys⟩ := plains_cons τ tys hpl
    simp only [substs] at hls
    obtain ⟨l', ls', he, hl', hls'⟩ := layoutsAt_cons _ _ _ _ hls
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hlen : w₁.length = l.size := Rep_length (k := k + 1) hl' ((Rep_instW W₀ R C l τ hτ x m w₁).mp h₁)
    simp only [List.length_append, hlen, RepEnv.length_inst W₀ R C h₂ htys hls', Layout.sizes]

/-- The values of an environment of plain types at the layouts the compiler computed, each
avoiding the frame: their words, in sequence, avoid it -/
theorem RepEnvF.avoid (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) {fr : Nat → Prop} {m : L.Mem} {k : Nat} :
    ∀ {ls : List Layout} {tys : List (Ty N)} {xs : Env N (W₀.instW R C).env tys} {ws : List L.Word},
      RepEnvF (W₀.instW R C) fr m ls tys xs ws → Tys.plainB tys = true →
      layoutsAt (layoutF k) (substs R C tys) = .ok ls → ∀ a, fr a → ¬ fpWs m ls ws a
  | [], [], .nil, _, _, _, _, a, _ => by rw [fpWs_nil]; exact id
  | l :: ls, τ :: tys, .cons x xs, ws, h, hpl, hls, a, ha => by
    simp only [RepEnvF] at h
    obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := h
    obtain ⟨hτ, htys⟩ := plains_cons τ tys hpl
    simp only [substs] at hls
    obtain ⟨l', ls', he, hl', hls'⟩ := layoutsAt_cons _ _ _ _ hls
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hlen : w₁.length = l.size := Rep_length (k := k + 1) hl' ((Rep_instW W₀ R C l τ hτ x m w₁).mp h₁.1)
    rw [fpWs_cons_append m l ls w₁ w₂ hlen]
    rintro (hf | hf)
    · exact (h₁.2 hτ).2 a ha hf
    · exact RepEnvF.avoid W₀ R C h₂ htys hls' a ha hf

end

section
variable {N : Type} [TypeNames N] [Repr N] [DecidableEq N]

/-- The locals of the context hold the words of the environment: the arena is well formed
and, for every live variable (`lv`, by index: the variables the rest of the program reads),
its locals are in the context and hold the representation of its value at the layout of its
type, in the memory of the state; the frame `fr` is below the top of the arena, and the
footprints of the live variables (of plain types) avoid it -/
structure CtxRel (W : WEnv N) (resolve : Ty N → Ty N) (ctx : Ctx) (lv fr : Nat → Prop) {Γ : List (Ty N)}
    (env : Env N W.env Γ) (s : L.St) : Prop where
  ok : ArenaOK s.mem
  vars : ∀ (τ : Ty N) (v : Var N Γ τ) (l : Layout), lv v.toNat → layout resolve τ = .ok l →
    ∃ ls, ctx[v.toNat]? = some ls ∧ Rep W s.mem l τ (v.get env) (ls.map s.loc)
  below : ∀ a, fr a → a < top s.mem
  fp : ∀ (τ : Ty N) (v : Var N Γ τ) (l : Layout), lv v.toNat → layout resolve τ = .ok l → τ.plain →
    ∀ ls, ctx[v.toNat]? = some ls →
      FpW W s.mem l τ (v.get env) (ls.map s.loc) ∧ ∀ a, fr a → ¬ fpW s.mem l (ls.map s.loc) a

/-- Fewer live variables -/
theorem CtxRel.mono {W : WEnv N} {resolve : Ty N → Ty N} {ctx : Ctx} {lv lv' fr : Nat → Prop} {Γ : List (Ty N)}
    {env : Env N W.env Γ} {s : L.St} (h : CtxRel W resolve ctx lv fr env s) (hlv : ∀ i, lv' i → lv i) :
    CtxRel W resolve ctx lv' fr env s :=
  ⟨h.ok, fun τ v l hv hl => h.vars τ v l (hlv _ hv) hl, h.below, fun τ v l hv hl => h.fp τ v l (hlv _ hv) hl⟩

/-- A smaller frame -/
theorem CtxRel.frame {W : WEnv N} {resolve : Ty N → Ty N} {ctx : Ctx} {lv fr fr' : Nat → Prop} {Γ : List (Ty N)}
    {env : Env N W.env Γ} {s : L.St} (h : CtxRel W resolve ctx lv fr env s) (hfr : ∀ a, fr' a → fr a) :
    CtxRel W resolve ctx lv fr' env s :=
  ⟨h.ok, h.vars, fun a ha => h.below a (hfr a ha), fun τ v l hv hl hpl ls hls =>
    ⟨(h.fp τ v l hv hl hpl ls hls).1, fun a ha => (h.fp τ v l hv hl hpl ls hls).2 a (hfr a ha)⟩⟩

/-- A live variable, with its footprint -/
theorem CtxRel.repF {W : WEnv N} {resolve : Ty N → Ty N} {ctx : Ctx} {lv fr : Nat → Prop} {Γ : List (Ty N)}
    {env : Env N W.env Γ} {s : L.St} (h : CtxRel W resolve ctx lv fr env s) {τ : Ty N} (v : Var N Γ τ) {l : Layout}
    (hv : lv v.toNat) (hl : layout resolve τ = .ok l) :
    ∃ ls, ctx[v.toNat]? = some ls ∧ RepF W fr s.mem l τ (v.get env) (ls.map s.loc) := by
  obtain ⟨ls, hls, hr⟩ := h.vars τ v l hv hl
  exact ⟨ls, hls, hr, fun hpl => h.fp τ v l hv hl hpl ls hls⟩

end

/-! ## Owned blocks and residual footprints (phase L.5d G3.2)

A value may own some of its blocks: those at the *positions* (the indices of its words) an
ownership predicate `P` holds of (`P j e`: the block of `e` words whose offset is word `j`
is owned). A position is an *active block start* (`ownAt`) when the layout there is a
container's block, in the variants the tags select (a `ControlFlow`, an ADT): its word is
the offset of a block of the layout's extent. The *owned blocks* (`ownW`) are the blocks at
the owned active block starts; the *residual footprint* (`fpWO`) is the footprint without
them, the footprints of their elements kept. The footprint is the union of both
(`fpW_split`); the owned blocks do not read the memory. -/

mutual
  /-- The residual footprint: the footprint without the owned blocks (the positions `P`
  holds of), their elements kept -/
  def fpWO (m : L.Mem) : Layout → List L.Word → (Nat → Nat → Prop) → Nat → Prop
    | .word, _, _, _ => False
    | .limbs _, _, _, _ => False
    | .tuple ls, ws, P, a => fpWOs m ls ws P a
    | .cf la lb, ws, P, a => (ws.headD 0 = 0 ∧ fpWO m la ((ws.drop 1).take la.size) (fun j => P (1 + j)) a) ∨
        (ws.headD 0 = 1 ∧ fpWO m lb (ws.drop (1 + la.size)) (fun j => P (1 + la.size + j)) a)
    | .adt tagged vs, ws, P, a => ∃ v, v < vs.length ∧ (if tagged then ws.headD 0 = UInt64.ofNat v else v = 0) ∧
        fpWOs m (vs.getD v []) (ws.drop ((if tagged then 1 else 0) + Layout.sizess (vs.take v)))
          (fun j => P ((if tagged then 1 else 0) + Layout.sizess (vs.take v) + j)) a
    | .block le n, ws, P, a => (¬ P 0 (n * le.size) ∧ blockAt (ws.headD 0).toNat (n * le.size) a) ∨
        ∃ i, i < n ∧ fpW m le (heapWords m ((ws.headD 0).toNat + i * le.size) le.size) a
    | .slice le, ws, _, a => fpW m (.slice le) ws a
    | .iter le, ws, _, a => fpW m (.iter le) ws a
    | .setter lc, ws, P, a => fpWO m lc ws.dropLast P a
    | .back lb, ws, P, a => fpWO m lb ws.dropLast.dropLast P a
  termination_by l _ _ _ => sizeOf l
  decreasing_by all_goals first
    | decreasing_tactic
    | (simp_wf; have := sizeOf_getD_le vs v; omega)

  /-- The residual footprints of the components laid out in sequence -/
  def fpWOs (m : L.Mem) : List Layout → List L.Word → (Nat → Nat → Prop) → Nat → Prop
    | [], _, _, _ => False
    | l :: ls, ws, P, a => fpWO m l (ws.take l.size) P a ∨ fpWOs m ls (ws.drop l.size) (fun j => P (l.size + j)) a
  termination_by ls _ _ _ => sizeOf ls
end

mutual
  /-- The owned blocks: the blocks at the active block starts `P` holds of -/
  def ownW : Layout → List L.Word → (Nat → Nat → Prop) → Nat → Prop
    | .word, _, _, _ => False
    | .limbs _, _, _, _ => False
    | .tuple ls, ws, P, a => ownWs ls ws P a
    | .cf la lb, ws, P, a => (ws.headD 0 = 0 ∧ ownW la ((ws.drop 1).take la.size) (fun j => P (1 + j)) a) ∨
        (ws.headD 0 = 1 ∧ ownW lb (ws.drop (1 + la.size)) (fun j => P (1 + la.size + j)) a)
    | .adt tagged vs, ws, P, a => ∃ v, v < vs.length ∧ (if tagged then ws.headD 0 = UInt64.ofNat v else v = 0) ∧
        ownWs (vs.getD v []) (ws.drop ((if tagged then 1 else 0) + Layout.sizess (vs.take v)))
          (fun j => P ((if tagged then 1 else 0) + Layout.sizess (vs.take v) + j)) a
    | .block le n, ws, P, a => P 0 (n * le.size) ∧ blockAt (ws.headD 0).toNat (n * le.size) a
    | .slice _, _, _, _ => False
    | .iter _, _, _, _ => False
    | .setter lc, ws, P, a => ownW lc ws.dropLast P a
    | .back lb, ws, P, a => ownW lb ws.dropLast.dropLast P a
  termination_by l _ _ _ => sizeOf l
  decreasing_by all_goals first
    | decreasing_tactic
    | (simp_wf; have := sizeOf_getD_le vs v; omega)

  /-- The owned blocks of the components laid out in sequence -/
  def ownWs : List Layout → List L.Word → (Nat → Nat → Prop) → Nat → Prop
    | [], _, _, _ => False
    | l :: ls, ws, P, a => ownW l (ws.take l.size) P a ∨ ownWs ls (ws.drop l.size) (fun j => P (l.size + j)) a
  termination_by ls _ _ _ => sizeOf ls
end

mutual
  /-- Position `j` is an active block start of `e` words: the layout there is a block of
  `e` words, in the variants the tags select -/
  def ownAt : Layout → List L.Word → Nat → Nat → Prop
    | .word, _, _, _ => False
    | .limbs _, _, _, _ => False
    | .tuple ls, ws, j, e => ownAts ls ws j e
    | .cf la lb, ws, j, e => (ws.headD 0 = 0 ∧ ∃ i, j = 1 + i ∧ ownAt la ((ws.drop 1).take la.size) i e) ∨
        (ws.headD 0 = 1 ∧ ∃ i, j = 1 + la.size + i ∧ ownAt lb (ws.drop (1 + la.size)) i e)
    | .adt tagged vs, ws, j, e => ∃ v, v < vs.length ∧ (if tagged then ws.headD 0 = UInt64.ofNat v else v = 0) ∧
        ∃ i, j = (if tagged then 1 else 0) + Layout.sizess (vs.take v) + i ∧
          ownAts (vs.getD v []) (ws.drop ((if tagged then 1 else 0) + Layout.sizess (vs.take v))) i e
    | .block le n, _, j, e => j = 0 ∧ e = n * le.size
    | .slice _, _, _, _ => False
    | .iter _, _, _, _ => False
    | .setter lc, ws, j, e => ownAt lc ws.dropLast j e
    | .back lb, ws, j, e => ownAt lb ws.dropLast.dropLast j e
  termination_by l _ _ _ => sizeOf l
  decreasing_by all_goals first
    | decreasing_tactic
    | (simp_wf; have := sizeOf_getD_le vs v; omega)

  /-- The active block starts of the components laid out in sequence -/
  def ownAts : List Layout → List L.Word → Nat → Nat → Prop
    | [], _, _, _ => False
    | l :: ls, ws, j, e => ownAt l (ws.take l.size) j e ∨ ∃ i, j = l.size + i ∧ ownAts ls (ws.drop l.size) i e
  termination_by ls _ _ _ => sizeOf ls
end

section
variable (m : L.Mem) (ws : List L.Word) (P : Nat → Nat → Prop) (a : Nat)

theorem fpWO_word : fpWO m .word ws P a = False := by rw [fpWO]
theorem fpWO_limbs (n : Nat) : fpWO m (.limbs n) ws P a = False := by rw [fpWO]
theorem fpWO_tuple (ls : List Layout) : fpWO m (.tuple ls) ws P a = fpWOs m ls ws P a := by rw [fpWO]
theorem fpWO_cf (la lb : Layout) : fpWO m (.cf la lb) ws P a =
    ((ws.headD 0 = 0 ∧ fpWO m la ((ws.drop 1).take la.size) (fun j => P (1 + j)) a) ∨
      (ws.headD 0 = 1 ∧ fpWO m lb (ws.drop (1 + la.size)) (fun j => P (1 + la.size + j)) a)) := by rw [fpWO]
theorem fpWO_adt (tagged : Bool) (vs : List (List Layout)) : fpWO m (.adt tagged vs) ws P a =
    ∃ v, v < vs.length ∧ (if tagged then ws.headD 0 = UInt64.ofNat v else v = 0) ∧
      fpWOs m (vs.getD v []) (ws.drop ((if tagged then 1 else 0) + Layout.sizess (vs.take v)))
        (fun j => P ((if tagged then 1 else 0) + Layout.sizess (vs.take v) + j)) a := by rw [fpWO]
theorem fpWO_block (le : Layout) (n : Nat) : fpWO m (.block le n) ws P a =
    ((¬ P 0 (n * le.size) ∧ blockAt (ws.headD 0).toNat (n * le.size) a) ∨
      ∃ i, i < n ∧ fpW m le (heapWords m ((ws.headD 0).toNat + i * le.size) le.size) a) := by rw [fpWO]
theorem fpWO_slice (le : Layout) : fpWO m (.slice le) ws P a = fpW m (.slice le) ws a := by rw [fpWO]
theorem fpWO_iter (le : Layout) : fpWO m (.iter le) ws P a = fpW m (.iter le) ws a := by rw [fpWO]
theorem fpWO_setter (lc : Layout) : fpWO m (.setter lc) ws P a = fpWO m lc ws.dropLast P a := by rw [fpWO]
theorem fpWO_back (lb : Layout) : fpWO m (.back lb) ws P a = fpWO m lb ws.dropLast.dropLast P a := by rw [fpWO]
theorem fpWOs_nil : fpWOs m [] ws P a = False := by rw [fpWOs]
theorem fpWOs_cons (l : Layout) (ls : List Layout) : fpWOs m (l :: ls) ws P a =
    (fpWO m l (ws.take l.size) P a ∨ fpWOs m ls (ws.drop l.size) (fun j => P (l.size + j)) a) := by rw [fpWOs]

theorem ownW_word : ownW .word ws P a = False := by rw [ownW]
theorem ownW_limbs (n : Nat) : ownW (.limbs n) ws P a = False := by rw [ownW]
theorem ownW_tuple (ls : List Layout) : ownW (.tuple ls) ws P a = ownWs ls ws P a := by rw [ownW]
theorem ownW_cf (la lb : Layout) : ownW (.cf la lb) ws P a =
    ((ws.headD 0 = 0 ∧ ownW la ((ws.drop 1).take la.size) (fun j => P (1 + j)) a) ∨
      (ws.headD 0 = 1 ∧ ownW lb (ws.drop (1 + la.size)) (fun j => P (1 + la.size + j)) a)) := by rw [ownW]
theorem ownW_adt (tagged : Bool) (vs : List (List Layout)) : ownW (.adt tagged vs) ws P a =
    ∃ v, v < vs.length ∧ (if tagged then ws.headD 0 = UInt64.ofNat v else v = 0) ∧
      ownWs (vs.getD v []) (ws.drop ((if tagged then 1 else 0) + Layout.sizess (vs.take v)))
        (fun j => P ((if tagged then 1 else 0) + Layout.sizess (vs.take v) + j)) a := by rw [ownW]
theorem ownW_block (le : Layout) (n : Nat) : ownW (.block le n) ws P a =
    (P 0 (n * le.size) ∧ blockAt (ws.headD 0).toNat (n * le.size) a) := by rw [ownW]
theorem ownW_slice (le : Layout) : ownW (.slice le) ws P a = False := by rw [ownW]
theorem ownW_iter (le : Layout) : ownW (.iter le) ws P a = False := by rw [ownW]
theorem ownW_setter (lc : Layout) : ownW (.setter lc) ws P a = ownW lc ws.dropLast P a := by rw [ownW]
theorem ownW_back (lb : Layout) : ownW (.back lb) ws P a = ownW lb ws.dropLast.dropLast P a := by rw [ownW]
theorem ownWs_nil : ownWs [] ws P a = False := by rw [ownWs]
theorem ownWs_cons (l : Layout) (ls : List Layout) : ownWs (l :: ls) ws P a =
    (ownW l (ws.take l.size) P a ∨ ownWs ls (ws.drop l.size) (fun j => P (l.size + j)) a) := by rw [ownWs]

end

section
variable (ws : List L.Word) (j e : Nat)

theorem ownAt_word : ownAt .word ws j e = False := by rw [ownAt]
theorem ownAt_limbs (n : Nat) : ownAt (.limbs n) ws j e = False := by rw [ownAt]
theorem ownAt_tuple (ls : List Layout) : ownAt (.tuple ls) ws j e = ownAts ls ws j e := by rw [ownAt]
theorem ownAt_cf (la lb : Layout) : ownAt (.cf la lb) ws j e =
    ((ws.headD 0 = 0 ∧ ∃ i, j = 1 + i ∧ ownAt la ((ws.drop 1).take la.size) i e) ∨
      (ws.headD 0 = 1 ∧ ∃ i, j = 1 + la.size + i ∧ ownAt lb (ws.drop (1 + la.size)) i e)) := by rw [ownAt]
theorem ownAt_adt (tagged : Bool) (vs : List (List Layout)) : ownAt (.adt tagged vs) ws j e =
    ∃ v, v < vs.length ∧ (if tagged then ws.headD 0 = UInt64.ofNat v else v = 0) ∧
      ∃ i, j = (if tagged then 1 else 0) + Layout.sizess (vs.take v) + i ∧
        ownAts (vs.getD v []) (ws.drop ((if tagged then 1 else 0) + Layout.sizess (vs.take v))) i e := by rw [ownAt]
theorem ownAt_block (le : Layout) (n : Nat) : ownAt (.block le n) ws j e = (j = 0 ∧ e = n * le.size) := by rw [ownAt]
theorem ownAt_slice (le : Layout) : ownAt (.slice le) ws j e = False := by rw [ownAt]
theorem ownAt_iter (le : Layout) : ownAt (.iter le) ws j e = False := by rw [ownAt]
theorem ownAt_setter (lc : Layout) : ownAt (.setter lc) ws j e = ownAt lc ws.dropLast j e := by rw [ownAt]
theorem ownAt_back (lb : Layout) : ownAt (.back lb) ws j e = ownAt lb ws.dropLast.dropLast j e := by rw [ownAt]
theorem ownAts_nil : ownAts [] ws j e = False := by rw [ownAts]
theorem ownAts_cons (l : Layout) (ls : List Layout) : ownAts (l :: ls) ws j e =
    (ownAt l (ws.take l.size) j e ∨ ∃ i, j = l.size + i ∧ ownAts ls (ws.drop l.size) i e) := by rw [ownAts]

end

mutual
  /-- The footprint: the residual footprint and the owned blocks -/
  theorem fpW_split (m : L.Mem) : ∀ (l : Layout) (ws : List L.Word) (P : Nat → Nat → Prop) (a : Nat),
      fpW m l ws a ↔ fpWO m l ws P a ∨ ownW l ws P a
    | .word, ws, P, a => by rw [fpW_word, fpWO_word, ownW_word]; simp
    | .limbs n, ws, P, a => by rw [fpW_limbs, fpWO_limbs, ownW_limbs]; simp
    | .tuple ls, ws, P, a => by rw [fpW_tuple, fpWO_tuple, ownW_tuple]; exact fpWs_split m ls ws P a
    | .cf la lb, ws, P, a => by
      rw [fpW_cf, fpWO_cf, ownW_cf, fpW_split m la _ (fun j => P (1 + j)) a,
        fpW_split m lb _ (fun j => P (1 + la.size + j)) a]
      constructor
      · rintro (⟨h0, h | h⟩ | ⟨h1, h | h⟩)
        · exact Or.inl (Or.inl ⟨h0, h⟩)
        · exact Or.inr (Or.inl ⟨h0, h⟩)
        · exact Or.inl (Or.inr ⟨h1, h⟩)
        · exact Or.inr (Or.inr ⟨h1, h⟩)
      · rintro ((⟨h0, h⟩ | ⟨h1, h⟩) | (⟨h0, h⟩ | ⟨h1, h⟩))
        · exact Or.inl ⟨h0, Or.inl h⟩
        · exact Or.inr ⟨h1, Or.inl h⟩
        · exact Or.inl ⟨h0, Or.inr h⟩
        · exact Or.inr ⟨h1, Or.inr h⟩
    | .adt tagged vs, ws, P, a => by
      rw [fpW_adt, fpWO_adt, ownW_adt]
      constructor
      · rintro ⟨v, hv, ht, hf⟩
        rcases (fpWs_split m (vs.getD v []) _
          (fun j => P ((if tagged then 1 else 0) + Layout.sizess (vs.take v) + j)) a).mp hf with h | h
        · exact Or.inl ⟨v, hv, ht, h⟩
        · exact Or.inr ⟨v, hv, ht, h⟩
      · rintro (⟨v, hv, ht, h⟩ | ⟨v, hv, ht, h⟩)
        · exact ⟨v, hv, ht, (fpWs_split m (vs.getD v []) _
            (fun j => P ((if tagged then 1 else 0) + Layout.sizess (vs.take v) + j)) a).mpr (Or.inl h)⟩
        · exact ⟨v, hv, ht, (fpWs_split m (vs.getD v []) _
            (fun j => P ((if tagged then 1 else 0) + Layout.sizess (vs.take v) + j)) a).mpr (Or.inr h)⟩
    | .block le n, ws, P, a => by
      rw [fpW_block, fpWO_block, ownW_block]
      by_cases hP : P 0 (n * le.size)
      · constructor
        · rintro (hb | he)
          · exact Or.inr ⟨hP, hb⟩
          · exact Or.inl (Or.inr he)
        · rintro ((⟨hn, -⟩ | he) | ⟨-, hb⟩)
          · exact absurd hP hn
          · exact Or.inr he
          · exact Or.inl hb
      · constructor
        · rintro (hb | he)
          · exact Or.inl (Or.inl ⟨hP, hb⟩)
          · exact Or.inl (Or.inr he)
        · rintro ((⟨-, hb⟩ | he) | ⟨hp, -⟩)
          · exact Or.inl hb
          · exact Or.inr he
          · exact absurd hp hP
    | .slice le, ws, P, a => by rw [fpWO_slice, ownW_slice]; simp
    | .iter le, ws, P, a => by rw [fpWO_iter, ownW_iter]; simp
    | .setter lc, ws, P, a => by rw [fpW_setter, fpWO_setter, ownW_setter]; exact fpW_split m lc _ P a
    | .back lb, ws, P, a => by rw [fpW_back, fpWO_back, ownW_back]; exact fpW_split m lb _ P a
  termination_by l => sizeOf l
  decreasing_by all_goals first
    | decreasing_tactic
    | (simp_wf; have := sizeOf_getD_le vs v; omega)

  theorem fpWs_split (m : L.Mem) : ∀ (ls : List Layout) (ws : List L.Word) (P : Nat → Nat → Prop) (a : Nat),
      fpWs m ls ws a ↔ fpWOs m ls ws P a ∨ ownWs ls ws P a
    | [], ws, P, a => by rw [fpWs_nil, fpWOs_nil, ownWs_nil]; simp
    | l :: ls, ws, P, a => by
      rw [fpWs_cons, fpWOs_cons, ownWs_cons, fpW_split m l _ P a, fpWs_split m ls _ (fun j => P (l.size + j)) a]
      constructor
      · rintro ((h | h) | (h | h))
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
      · rintro ((h | h) | (h | h))
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
  termination_by ls => sizeOf ls
end

/-- The residual footprint is within the footprint -/
theorem fpWO_fpW {m : L.Mem} {l : Layout} {ws : List L.Word} {P : Nat → Nat → Prop} {a : Nat}
    (h : fpWO m l ws P a) : fpW m l ws a := (fpW_split m l ws P a).mpr (Or.inl h)

/-- The owned blocks are within the footprint -/
theorem ownW_fpW (m : L.Mem) {l : Layout} {ws : List L.Word} {P : Nat → Nat → Prop} {a : Nat}
    (h : ownW l ws P a) : fpW m l ws a := (fpW_split m l ws P a).mpr (Or.inr h)

mutual
  /-- More ownership, more owned blocks -/
  theorem ownW_mono {P P' : Nat → Nat → Prop} (hP : ∀ j e, P j e → P' j e) :
      ∀ (l : Layout) (ws : List L.Word) (a : Nat), ownW l ws P a → ownW l ws P' a
    | .word, ws, a, h => by rw [ownW_word] at h; exact h.elim
    | .limbs n, ws, a, h => by rw [ownW_limbs] at h; exact h.elim
    | .tuple ls, ws, a, h => by rw [ownW_tuple] at h ⊢; exact ownWs_mono hP ls ws a h
    | .cf la lb, ws, a, h => by
      rw [ownW_cf] at h ⊢
      rcases h with ⟨h0, h⟩ | ⟨h1, h⟩
      · exact Or.inl ⟨h0, ownW_mono (fun j e => hP (1 + j) e) la _ a h⟩
      · exact Or.inr ⟨h1, ownW_mono (fun j e => hP (1 + la.size + j) e) lb _ a h⟩
    | .adt tagged vs, ws, a, h => by
      rw [ownW_adt] at h ⊢
      obtain ⟨v, hv, ht, h⟩ := h
      exact ⟨v, hv, ht, ownWs_mono (fun j e => hP ((if tagged then 1 else 0) + Layout.sizess (vs.take v) + j) e)
        (vs.getD v []) _ a h⟩
    | .block le n, ws, a, h => by rw [ownW_block] at h ⊢; exact ⟨hP _ _ h.1, h.2⟩
    | .slice le, ws, a, h => by rw [ownW_slice] at h; exact h.elim
    | .iter le, ws, a, h => by rw [ownW_iter] at h; exact h.elim
    | .setter lc, ws, a, h => by rw [ownW_setter] at h ⊢; exact ownW_mono hP lc _ a h
    | .back lb, ws, a, h => by rw [ownW_back] at h ⊢; exact ownW_mono hP lb _ a h
  termination_by l => sizeOf l
  decreasing_by all_goals first
    | decreasing_tactic
    | (simp_wf; have := sizeOf_getD_le vs v; omega)

  theorem ownWs_mono {P P' : Nat → Nat → Prop} (hP : ∀ j e, P j e → P' j e) :
      ∀ (ls : List Layout) (ws : List L.Word) (a : Nat), ownWs ls ws P a → ownWs ls ws P' a
    | [], ws, a, h => by rw [ownWs_nil] at h; exact h.elim
    | l :: ls, ws, a, h => by
      rw [ownWs_cons] at h ⊢
      rcases h with h | h
      · exact Or.inl (ownW_mono hP l _ a h)
      · exact Or.inr (ownWs_mono (fun j e => hP (l.size + j) e) ls _ a h)
  termination_by ls => sizeOf ls
end

mutual
  /-- Less ownership: the residual footprint grows by the blocks no longer owned -/
  theorem fpWO_mono (m : L.Mem) {P P' : Nat → Nat → Prop} :
      ∀ (l : Layout) (ws : List L.Word) (a : Nat), fpWO m l ws P a →
        fpWO m l ws P' a ∨ ownW l ws (fun j e => P' j e ∧ ¬ P j e) a
    | .word, ws, a, h => by rw [fpWO_word] at h; exact h.elim
    | .limbs n, ws, a, h => by rw [fpWO_limbs] at h; exact h.elim
    | .tuple ls, ws, a, h => by
      rw [fpWO_tuple] at h; rw [fpWO_tuple, ownW_tuple]; exact fpWOs_mono m ls ws a h
    | .cf la lb, ws, a, h => by
      rw [fpWO_cf] at h; rw [fpWO_cf, ownW_cf]
      rcases h with ⟨h0, h⟩ | ⟨h1, h⟩
      · rcases fpWO_mono m (P := fun j => P (1 + j)) (P' := fun j => P' (1 + j)) la _ a h with h | h
        · exact Or.inl (Or.inl ⟨h0, h⟩)
        · exact Or.inr (Or.inl ⟨h0, h⟩)
      · rcases fpWO_mono m (P := fun j => P (1 + la.size + j)) (P' := fun j => P' (1 + la.size + j)) lb _ a h
          with h | h
        · exact Or.inl (Or.inr ⟨h1, h⟩)
        · exact Or.inr (Or.inr ⟨h1, h⟩)
    | .adt tagged vs, ws, a, h => by
      rw [fpWO_adt] at h; rw [fpWO_adt, ownW_adt]
      obtain ⟨v, hv, ht, h⟩ := h
      rcases fpWOs_mono m (P := fun j => P ((if tagged then 1 else 0) + Layout.sizess (vs.take v) + j))
        (P' := fun j => P' ((if tagged then 1 else 0) + Layout.sizess (vs.take v) + j)) (vs.getD v []) _ a h with h | h
      · exact Or.inl ⟨v, hv, ht, h⟩
      · exact Or.inr ⟨v, hv, ht, h⟩
    | .block le n, ws, a, h => by
      rw [fpWO_block] at h; rw [fpWO_block, ownW_block]
      rcases h with ⟨hn, hb⟩ | he
      · by_cases hP' : P' 0 (n * le.size)
        · exact Or.inr ⟨⟨hP', hn⟩, hb⟩
        · exact Or.inl (Or.inl ⟨hP', hb⟩)
      · exact Or.inl (Or.inr he)
    | .slice le, ws, a, h => by rw [fpWO_slice] at h; rw [fpWO_slice]; exact Or.inl h
    | .iter le, ws, a, h => by rw [fpWO_iter] at h; rw [fpWO_iter]; exact Or.inl h
    | .setter lc, ws, a, h => by
      rw [fpWO_setter] at h; rw [fpWO_setter, ownW_setter]; exact fpWO_mono m lc _ a h
    | .back lb, ws, a, h => by
      rw [fpWO_back] at h; rw [fpWO_back, ownW_back]; exact fpWO_mono m lb _ a h
  termination_by l => sizeOf l
  decreasing_by all_goals first
    | decreasing_tactic
    | (simp_wf; have := sizeOf_getD_le vs v; omega)

  theorem fpWOs_mono (m : L.Mem) {P P' : Nat → Nat → Prop} :
      ∀ (ls : List Layout) (ws : List L.Word) (a : Nat), fpWOs m ls ws P a →
        fpWOs m ls ws P' a ∨ ownWs ls ws (fun j e => P' j e ∧ ¬ P j e) a
    | [], ws, a, h => by rw [fpWOs_nil] at h; exact h.elim
    | l :: ls, ws, a, h => by
      rw [fpWOs_cons] at h; rw [fpWOs_cons, ownWs_cons]
      rcases h with h | h
      · rcases fpWO_mono m l _ a h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
      · rcases fpWOs_mono m (P := fun j => P (l.size + j)) (P' := fun j => P' (l.size + j)) ls _ a h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
  termination_by ls => sizeOf ls
end

mutual
  /-- No owned position, no owned block -/
  theorem ownW_none {P : Nat → Nat → Prop} (hP : ∀ j e, ¬ P j e) :
      ∀ (l : Layout) (ws : List L.Word) (a : Nat), ¬ ownW l ws P a
    | .word, ws, a, h => by rw [ownW_word] at h; exact h
    | .limbs n, ws, a, h => by rw [ownW_limbs] at h; exact h
    | .tuple ls, ws, a, h => by rw [ownW_tuple] at h; exact ownWs_none hP ls ws a h
    | .cf la lb, ws, a, h => by
      rw [ownW_cf] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · exact ownW_none (fun j e => hP (1 + j) e) la _ a h
      · exact ownW_none (fun j e => hP (1 + la.size + j) e) lb _ a h
    | .adt tagged vs, ws, a, h => by
      rw [ownW_adt] at h
      obtain ⟨v, -, -, h⟩ := h
      exact ownWs_none (fun j e => hP ((if tagged then 1 else 0) + Layout.sizess (vs.take v) + j) e)
        (vs.getD v []) _ a h
    | .block le n, ws, a, h => by rw [ownW_block] at h; exact hP _ _ h.1
    | .slice le, ws, a, h => by rw [ownW_slice] at h; exact h
    | .iter le, ws, a, h => by rw [ownW_iter] at h; exact h
    | .setter lc, ws, a, h => by rw [ownW_setter] at h; exact ownW_none hP lc _ a h
    | .back lb, ws, a, h => by rw [ownW_back] at h; exact ownW_none hP lb _ a h
  termination_by l => sizeOf l
  decreasing_by all_goals first
    | decreasing_tactic
    | (simp_wf; have := sizeOf_getD_le vs v; omega)

  theorem ownWs_none {P : Nat → Nat → Prop} (hP : ∀ j e, ¬ P j e) :
      ∀ (ls : List Layout) (ws : List L.Word) (a : Nat), ¬ ownWs ls ws P a
    | [], ws, a, h => by rw [ownWs_nil] at h; exact h
    | l :: ls, ws, a, h => by
      rw [ownWs_cons] at h
      rcases h with h | h
      · exact ownW_none hP l _ a h
      · exact ownWs_none (fun j e => hP (l.size + j) e) ls _ a h
  termination_by ls => sizeOf ls
end

/-- More ownership, a smaller residual footprint -/
theorem fpWO_anti (m : L.Mem) {P P' : Nat → Nat → Prop} (hP : ∀ j e, P j e → P' j e) {l : Layout}
    {ws : List L.Word} {a : Nat} (h : fpWO m l ws P' a) : fpWO m l ws P a :=
  (fpWO_mono m (P' := P) l ws a h).resolve_right (ownW_none (fun j e ⟨hp, hn⟩ => hn (hP j e hp)) l ws a)

/-- Without ownership, the residual footprint is the footprint -/
theorem fpWO_none (m : L.Mem) {P : Nat → Nat → Prop} (hP : ∀ j e, ¬ P j e) (l : Layout) (ws : List L.Word)
    (a : Nat) : fpWO m l ws P a ↔ fpW m l ws a :=
  ⟨fpWO_fpW, fun h => ((fpW_split m l ws P a).mp h).resolve_right (ownW_none hP l ws a)⟩

theorem getD_take_lt {ws : List L.Word} {k j : Nat} (h : j < k) : (ws.take k).getD j 0 = ws.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ↓reduceIte]

theorem getD_drop' (ws : List L.Word) (k j : Nat) : (ws.drop k).getD j 0 = ws.getD (k + j) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_dropLast_lt {ws : List L.Word} {j : Nat} (h : j + 1 < ws.length) :
    ws.dropLast.getD j 0 = ws.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_dropLast]
  simp only [show j < ws.length - 1 by omega, ↓reduceIte]

theorem getD_zero_headD (ws : List L.Word) : ws.getD 0 0 = ws.headD 0 := by cases ws <;> rfl

/-- The fields of a variant within the words of the variants -/
theorem sizess_take_add_le (vs : List (List Layout)) (v : Nat) (hv : v < vs.length) :
    Layout.sizess (vs.take v) + Layout.sizes (vs.getD v []) ≤ Layout.sizess vs := by
  have := sizess_split vs v hv
  rw [List.getD_eq_getElem vs [] hv]
  omega

mutual
  /-- An active block start is a position of the layout -/
  theorem ownAt_lt : ∀ (l : Layout) (ws : List L.Word) (j e : Nat), ownAt l ws j e → j < l.size
    | .word, _, _, _, h => by rw [ownAt_word] at h; exact h.elim
    | .limbs _, _, _, _, h => by rw [ownAt_limbs] at h; exact h.elim
    | .tuple ls, ws, j, e, h => by
      rw [ownAt_tuple] at h; have := ownAts_lt ls ws j e h; simp only [Layout.size]; exact this
    | .cf la lb, ws, j, e, h => by
      rw [ownAt_cf] at h
      simp only [Layout.size]
      rcases h with ⟨-, i, rfl, h⟩ | ⟨-, i, rfl, h⟩
      · have := ownAt_lt la _ i e h; omega
      · have := ownAt_lt lb _ i e h; omega
    | .adt tagged vs, ws, j, e, h => by
      rw [ownAt_adt] at h
      obtain ⟨v, hv, -, i, rfl, h⟩ := h
      have h1 := ownAts_lt (vs.getD v []) _ i e h
      have h2 := sizess_take_add_le vs v hv
      simp only [Layout.size]
      omega
    | .block le n, _, j, e, h => by rw [ownAt_block] at h; simp [Layout.size, h.1]
    | .slice _, _, _, _, h => by rw [ownAt_slice] at h; exact h.elim
    | .iter _, _, _, _, h => by rw [ownAt_iter] at h; exact h.elim
    | .setter lc, ws, j, e, h => by
      rw [ownAt_setter] at h; have := ownAt_lt lc _ j e h; simp only [Layout.size]; omega
    | .back lb, ws, j, e, h => by rw [ownAt_back] at h; have := ownAt_lt lb _ j e h; simp only [Layout.size]; omega
  termination_by l => sizeOf l
  decreasing_by all_goals first
    | decreasing_tactic
    | (simp_wf; have := sizeOf_getD_le vs v; omega)

  theorem ownAts_lt : ∀ (ls : List Layout) (ws : List L.Word) (j e : Nat), ownAts ls ws j e → j < Layout.sizes ls
    | [], _, _, _, h => by rw [ownAts_nil] at h; exact h.elim
    | l :: ls, ws, j, e, h => by
      rw [ownAts_cons] at h
      simp only [Layout.sizes]
      rcases h with h | ⟨i, rfl, h⟩
      · have := ownAt_lt l _ j e h; omega
      · have := ownAts_lt ls _ i e h; omega
  termination_by ls => sizeOf ls
end

mutual
  /-- The owned blocks, by position: the blocks at the owned active block starts -/
  theorem ownW_iff : ∀ (l : Layout) (ws : List L.Word) (P : Nat → Nat → Prop) (a : Nat), l.size ≤ ws.length →
      (ownW l ws P a ↔ ∃ j e, P j e ∧ ownAt l ws j e ∧ blockAt (ws.getD j 0).toNat e a)
    | .word, ws, P, a, _ => by rw [ownW_word]; simp [ownAt_word]
    | .limbs n, ws, P, a, _ => by rw [ownW_limbs]; simp [ownAt_limbs]
    | .tuple ls, ws, P, a, hlen => by
      rw [ownW_tuple]; simp only [ownAt_tuple]; exact ownWs_iff ls ws P a (by simpa [Layout.size] using hlen)
    | .cf la lb, ws, P, a, hlen => by
      simp only [Layout.size] at hlen
      rw [ownW_cf, ownW_iff la _ _ a (by simp; omega), ownW_iff lb _ _ a (by simp; omega)]
      simp only [ownAt_cf]
      constructor
      · rintro (⟨h0, i, e, hp, ha, hb⟩ | ⟨h1, i, e, hp, ha, hb⟩)
        · have hi := ownAt_lt la _ i e ha
          refine ⟨1 + i, e, hp, Or.inl ⟨h0, i, rfl, ha⟩, ?_⟩
          rw [getD_take_lt hi, getD_drop'] at hb; exact hb
        · refine ⟨1 + la.size + i, e, hp, Or.inr ⟨h1, i, rfl, ha⟩, ?_⟩
          rw [getD_drop'] at hb; exact hb
      · rintro ⟨j, e, hp, (⟨h0, i, rfl, ha⟩ | ⟨h1, i, rfl, ha⟩), hb⟩
        · have hi := ownAt_lt la _ i e ha
          refine Or.inl ⟨h0, i, e, hp, ha, ?_⟩
          rw [getD_take_lt hi, getD_drop']; exact hb
        · refine Or.inr ⟨h1, i, e, hp, ha, ?_⟩
          rw [getD_drop']; exact hb
    | .adt tagged vs, ws, P, a, hlen => by
      simp only [Layout.size] at hlen
      rw [ownW_adt]; simp only [ownAt_adt]
      constructor
      · rintro ⟨v, hv, ht, h⟩
        have h2 := sizess_take_add_le vs v hv
        rw [ownWs_iff (vs.getD v []) _ _ a (by simp only [List.length_drop]; omega)] at h
        obtain ⟨i, e, hp, ha, hb⟩ := h
        exact ⟨_, e, hp, ⟨v, hv, ht, i, rfl, ha⟩, by rw [getD_drop'] at hb; exact hb⟩
      · rintro ⟨j, e, hp, ⟨v, hv, ht, i, rfl, ha⟩, hb⟩
        have h2 := sizess_take_add_le vs v hv
        refine ⟨v, hv, ht, ?_⟩
        rw [ownWs_iff (vs.getD v []) _ _ a (by simp only [List.length_drop]; omega)]
        exact ⟨i, e, hp, ha, by rw [getD_drop']; exact hb⟩
    | .block le n, ws, P, a, _ => by
      rw [ownW_block]; simp only [ownAt_block]
      constructor
      · rintro ⟨hp, hb⟩
        exact ⟨0, _, hp, ⟨rfl, rfl⟩, by rw [getD_zero_headD]; exact hb⟩
      · rintro ⟨j, e, hp, ⟨rfl, rfl⟩, hb⟩
        exact ⟨hp, by rw [← getD_zero_headD]; exact hb⟩
    | .slice le, ws, P, a, _ => by rw [ownW_slice]; simp [ownAt_slice]
    | .iter le, ws, P, a, _ => by rw [ownW_iter]; simp [ownAt_iter]
    | .setter lc, ws, P, a, hlen => by
      simp only [Layout.size] at hlen
      rw [ownW_setter, ownW_iff lc _ P a (by simp; omega)]
      simp only [ownAt_setter]
      constructor
      · rintro ⟨j, e, hp, ha, hb⟩
        have := ownAt_lt lc _ j e ha
        exact ⟨j, e, hp, ha, by rw [getD_dropLast_lt (by omega)] at hb; exact hb⟩
      · rintro ⟨j, e, hp, ha, hb⟩
        have := ownAt_lt lc _ j e ha
        exact ⟨j, e, hp, ha, by rw [getD_dropLast_lt (by omega)]; exact hb⟩
    | .back lb, ws, P, a, hlen => by
      simp only [Layout.size] at hlen
      rw [ownW_back, ownW_iff lb _ P a (by simp; omega)]
      simp only [ownAt_back]
      constructor
      · rintro ⟨j, e, hp, ha, hb⟩
        have := ownAt_lt lb _ j e ha
        exact ⟨j, e, hp, ha, by
          rw [getD_dropLast_lt (by simp; omega), getD_dropLast_lt (by omega)] at hb; exact hb⟩
      · rintro ⟨j, e, hp, ha, hb⟩
        have := ownAt_lt lb _ j e ha
        exact ⟨j, e, hp, ha, by rw [getD_dropLast_lt (by simp; omega), getD_dropLast_lt (by omega)]; exact hb⟩
  termination_by l => sizeOf l
  decreasing_by all_goals first
    | decreasing_tactic
    | (simp_wf; have := sizeOf_getD_le vs v; omega)

  theorem ownWs_iff : ∀ (ls : List Layout) (ws : List L.Word) (P : Nat → Nat → Prop) (a : Nat),
      Layout.sizes ls ≤ ws.length →
      (ownWs ls ws P a ↔ ∃ j e, P j e ∧ ownAts ls ws j e ∧ blockAt (ws.getD j 0).toNat e a)
    | [], ws, P, a, _ => by rw [ownWs_nil]; simp [ownAts_nil]
    | l :: ls, ws, P, a, hlen => by
      simp only [Layout.sizes] at hlen
      rw [ownWs_cons, ownW_iff l _ P a (by simp only [List.length_take]; omega),
        ownWs_iff ls _ _ a (by simp only [List.length_drop]; omega)]
      simp only [ownAts_cons]
      constructor
      · rintro (⟨j, e, hp, ha, hb⟩ | ⟨i, e, hp, ha, hb⟩)
        · have hj := ownAt_lt l _ j e ha
          exact ⟨j, e, hp, Or.inl ha, by rw [getD_take_lt hj] at hb; exact hb⟩
        · exact ⟨l.size + i, e, hp, Or.inr ⟨i, rfl, ha⟩, by rw [getD_drop'] at hb; exact hb⟩
      · rintro ⟨j, e, hp, (ha | ⟨i, rfl, ha⟩), hb⟩
        · have hj := ownAt_lt l _ j e ha
          exact Or.inl ⟨j, e, hp, ha, by rw [getD_take_lt hj]; exact hb⟩
        · exact Or.inr ⟨i, e, hp, ha, by rw [getD_drop']; exact hb⟩
  termination_by ls => sizeOf ls
end

/-- Pairwise disjoint owned blocks: the blocks at two owned active block starts are
disjoint -/
def OwnDisj (l : Layout) (ws : List L.Word) (P : Nat → Nat → Prop) : Prop :=
  ∀ j e j' e', P j e → P j' e' → j ≠ j' → ownAt l ws j e → ownAt l ws j' e' →
    ∀ a, blockAt (ws.getD j 0).toNat e a → ¬ blockAt (ws.getD j' 0).toNat e' a

/-- Less ownership keeps the owned blocks disjoint -/
theorem OwnDisj.mono {l : Layout} {ws : List L.Word} {P P' : Nat → Nat → Prop} (h : OwnDisj l ws P)
    (hP : ∀ j e, P' j e → P j e) : OwnDisj l ws P' :=
  fun j e j' e' hp hp' hne ha ha' => h j e j' e' (hP j e hp) (hP j' e' hp') hne ha ha'

/-- The words of an element of a block, in memories which agree on the block -/
theorem heapWords_agree {m m' : L.Mem} {off n k i : Nat} (hi : i < n)
    (h : ∀ a, blockAt off (n * k) a → (heap m')[a]? = (heap m)[a]?) :
    heapWords m' (off + i * k) k = heapWords m (off + i * k) k := by
  simp only [heapWords]
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  have : (i + 1) * k ≤ n * k := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at this
  rw [h (off + i * k + j) ⟨by omega, by omega⟩]

mutual
  /-- Memories which agree on a footprint give the same footprint -/
  theorem fpW_agree {m m' : L.Mem} : ∀ (l : Layout) (ws : List L.Word),
      (∀ a, fpW m l ws a → (heap m')[a]? = (heap m)[a]?) → ∀ a, fpW m' l ws a ↔ fpW m l ws a
    | .word, ws, _, a => by rw [fpW_word, fpW_word]
    | .limbs n, ws, _, a => by rw [fpW_limbs, fpW_limbs]
    | .tuple ls, ws, h, a => by
      rw [fpW_tuple, fpW_tuple]; exact fpWs_agree ls ws (fun a ha => h a (by rw [fpW_tuple]; exact ha)) a
    | .cf la lb, ws, h, a => by
      rw [fpW_cf, fpW_cf]
      constructor
      · rintro (⟨h0, hf⟩ | ⟨h1, hf⟩)
        · exact Or.inl ⟨h0, (fpW_agree la _ (fun a ha => h a (by rw [fpW_cf]; exact Or.inl ⟨h0, ha⟩)) a).mp hf⟩
        · exact Or.inr ⟨h1, (fpW_agree lb _ (fun a ha => h a (by rw [fpW_cf]; exact Or.inr ⟨h1, ha⟩)) a).mp hf⟩
      · rintro (⟨h0, hf⟩ | ⟨h1, hf⟩)
        · exact Or.inl ⟨h0, (fpW_agree la _ (fun a ha => h a (by rw [fpW_cf]; exact Or.inl ⟨h0, ha⟩)) a).mpr hf⟩
        · exact Or.inr ⟨h1, (fpW_agree lb _ (fun a ha => h a (by rw [fpW_cf]; exact Or.inr ⟨h1, ha⟩)) a).mpr hf⟩
    | .adt tagged vs, ws, h, a => by
      rw [fpW_adt, fpW_adt]
      constructor
      · rintro ⟨v, hv, ht, hf⟩
        exact ⟨v, hv, ht, (fpWs_agree (vs.getD v []) _
          (fun a ha => h a (by rw [fpW_adt]; exact ⟨v, hv, ht, ha⟩)) a).mp hf⟩
      · rintro ⟨v, hv, ht, hf⟩
        exact ⟨v, hv, ht, (fpWs_agree (vs.getD v []) _
          (fun a ha => h a (by rw [fpW_adt]; exact ⟨v, hv, ht, ha⟩)) a).mpr hf⟩
    | .block le n, ws, h, a => by
      rw [fpW_block, fpW_block]
      have hb : ∀ a, blockAt (ws.headD 0).toNat (n * le.size) a → (heap m')[a]? = (heap m)[a]? :=
        fun a ha => h a (by rw [fpW_block]; exact Or.inl ha)
      refine or_congr Iff.rfl ⟨fun ⟨i, hi, hf⟩ => ⟨i, hi, ?_⟩, fun ⟨i, hi, hf⟩ => ⟨i, hi, ?_⟩⟩
      · rw [heapWords_agree hi hb] at hf
        exact (fpW_agree le _ (fun a ha => h a (by rw [fpW_block]; exact Or.inr ⟨i, hi, ha⟩)) a).mp hf
      · rw [heapWords_agree hi hb]
        exact (fpW_agree le _ (fun a ha => h a (by rw [fpW_block]; exact Or.inr ⟨i, hi, ha⟩)) a).mpr hf
    | .slice le, ws, h, a => by
      rw [fpW_slice, fpW_slice]
      have hb : ∀ a, blockAt (ws.headD 0).toNat ((ws.getD 1 0).toNat * le.size) a → (heap m')[a]? = (heap m)[a]? :=
        fun a ha => h a (by rw [fpW_slice]; exact Or.inl ha)
      refine or_congr Iff.rfl ⟨fun ⟨i, hi, hf⟩ => ⟨i, hi, ?_⟩, fun ⟨i, hi, hf⟩ => ⟨i, hi, ?_⟩⟩
      · rw [heapWords_agree hi hb] at hf
        exact (fpW_agree le _ (fun a ha => h a (by rw [fpW_slice]; exact Or.inr ⟨i, hi, ha⟩)) a).mp hf
      · rw [heapWords_agree hi hb]
        exact (fpW_agree le _ (fun a ha => h a (by rw [fpW_slice]; exact Or.inr ⟨i, hi, ha⟩)) a).mpr hf
    | .iter le, ws, h, a => by
      rw [fpW_iter, fpW_iter]
      have hb : ∀ a, blockAt (ws.headD 0).toNat ((ws.getD 1 0).toNat * le.size) a → (heap m')[a]? = (heap m)[a]? :=
        fun a ha => h a (by rw [fpW_iter]; exact Or.inl ha)
      refine or_congr Iff.rfl ⟨fun ⟨i, hi, hf⟩ => ⟨i, hi, ?_⟩, fun ⟨i, hi, hf⟩ => ⟨i, hi, ?_⟩⟩
      · rw [heapWords_agree hi hb] at hf
        exact (fpW_agree le _ (fun a ha => h a (by rw [fpW_iter]; exact Or.inr ⟨i, hi, ha⟩)) a).mp hf
      · rw [heapWords_agree hi hb]
        exact (fpW_agree le _ (fun a ha => h a (by rw [fpW_iter]; exact Or.inr ⟨i, hi, ha⟩)) a).mpr hf
    | .setter lc, ws, h, a => by
      rw [fpW_setter, fpW_setter]; exact fpW_agree lc _ (fun a ha => h a (by rw [fpW_setter]; exact ha)) a
    | .back lb, ws, h, a => by
      rw [fpW_back, fpW_back]; exact fpW_agree lb _ (fun a ha => h a (by rw [fpW_back]; exact ha)) a
  termination_by l => sizeOf l
  decreasing_by all_goals first
    | decreasing_tactic
    | (simp_wf; have := sizeOf_getD_le vs v; omega)

  theorem fpWs_agree {m m' : L.Mem} : ∀ (ls : List Layout) (ws : List L.Word),
      (∀ a, fpWs m ls ws a → (heap m')[a]? = (heap m)[a]?) → ∀ a, fpWs m' ls ws a ↔ fpWs m ls ws a
    | [], ws, _, a => by rw [fpWs_nil, fpWs_nil]
    | l :: ls, ws, h, a => by
      rw [fpWs_cons, fpWs_cons, fpW_agree l _ (fun a ha => h a (by rw [fpWs_cons]; exact Or.inl ha)) a,
        fpWs_agree ls _ (fun a ha => h a (by rw [fpWs_cons]; exact Or.inr ha)) a]
  termination_by ls => sizeOf ls
end

mutual
  /-- Memories which agree on a footprint give the same residual footprint -/
  theorem fpWO_agree {m m' : L.Mem} : ∀ (l : Layout) (ws : List L.Word) (P : Nat → Nat → Prop),
      (∀ a, fpW m l ws a → (heap m')[a]? = (heap m)[a]?) → ∀ a, fpWO m' l ws P a ↔ fpWO m l ws P a
    | .word, ws, P, _, a => by rw [fpWO_word, fpWO_word]
    | .limbs n, ws, P, _, a => by rw [fpWO_limbs, fpWO_limbs]
    | .tuple ls, ws, P, h, a => by
      rw [fpWO_tuple, fpWO_tuple]; exact fpWOs_agree ls ws P (fun a ha => h a (by rw [fpW_tuple]; exact ha)) a
    | .cf la lb, ws, P, h, a => by
      rw [fpWO_cf, fpWO_cf]
      constructor
      · rintro (⟨h0, hf⟩ | ⟨h1, hf⟩)
        · exact Or.inl ⟨h0, (fpWO_agree la _ _ (fun a ha => h a (by rw [fpW_cf]; exact Or.inl ⟨h0, ha⟩)) a).mp hf⟩
        · exact Or.inr ⟨h1, (fpWO_agree lb _ _ (fun a ha => h a (by rw [fpW_cf]; exact Or.inr ⟨h1, ha⟩)) a).mp hf⟩
      · rintro (⟨h0, hf⟩ | ⟨h1, hf⟩)
        · exact Or.inl ⟨h0, (fpWO_agree la _ _ (fun a ha => h a (by rw [fpW_cf]; exact Or.inl ⟨h0, ha⟩)) a).mpr hf⟩
        · exact Or.inr ⟨h1, (fpWO_agree lb _ _ (fun a ha => h a (by rw [fpW_cf]; exact Or.inr ⟨h1, ha⟩)) a).mpr hf⟩
    | .adt tagged vs, ws, P, h, a => by
      rw [fpWO_adt, fpWO_adt]
      constructor
      · rintro ⟨v, hv, ht, hf⟩
        exact ⟨v, hv, ht, (fpWOs_agree (vs.getD v []) _ _
          (fun a ha => h a (by rw [fpW_adt]; exact ⟨v, hv, ht, ha⟩)) a).mp hf⟩
      · rintro ⟨v, hv, ht, hf⟩
        exact ⟨v, hv, ht, (fpWOs_agree (vs.getD v []) _ _
          (fun a ha => h a (by rw [fpW_adt]; exact ⟨v, hv, ht, ha⟩)) a).mpr hf⟩
    | .block le n, ws, P, h, a => by
      rw [fpWO_block, fpWO_block]
      have hb : ∀ a, blockAt (ws.headD 0).toNat (n * le.size) a → (heap m')[a]? = (heap m)[a]? :=
        fun a ha => h a (by rw [fpW_block]; exact Or.inl ha)
      refine or_congr Iff.rfl ⟨fun ⟨i, hi, hf⟩ => ⟨i, hi, ?_⟩, fun ⟨i, hi, hf⟩ => ⟨i, hi, ?_⟩⟩
      · rw [heapWords_agree hi hb] at hf
        exact (fpW_agree le _ (fun a ha => h a (by rw [fpW_block]; exact Or.inr ⟨i, hi, ha⟩)) a).mp hf
      · rw [heapWords_agree hi hb]
        exact (fpW_agree le _ (fun a ha => h a (by rw [fpW_block]; exact Or.inr ⟨i, hi, ha⟩)) a).mpr hf
    | .slice le, ws, P, h, a => by rw [fpWO_slice, fpWO_slice]; exact fpW_agree _ _ h a
    | .iter le, ws, P, h, a => by rw [fpWO_iter, fpWO_iter]; exact fpW_agree _ _ h a
    | .setter lc, ws, P, h, a => by
      rw [fpWO_setter, fpWO_setter]; exact fpWO_agree lc _ _ (fun a ha => h a (by rw [fpW_setter]; exact ha)) a
    | .back lb, ws, P, h, a => by
      rw [fpWO_back, fpWO_back]; exact fpWO_agree lb _ _ (fun a ha => h a (by rw [fpW_back]; exact ha)) a
  termination_by l => sizeOf l
  decreasing_by all_goals first
    | decreasing_tactic
    | (simp_wf; have := sizeOf_getD_le vs v; omega)

  theorem fpWOs_agree {m m' : L.Mem} : ∀ (ls : List Layout) (ws : List L.Word) (P : Nat → Nat → Prop),
      (∀ a, fpWs m ls ws a → (heap m')[a]? = (heap m)[a]?) → ∀ a, fpWOs m' ls ws P a ↔ fpWOs m ls ws P a
    | [], ws, P, _, a => by rw [fpWOs_nil, fpWOs_nil]
    | l :: ls, ws, P, h, a => by
      rw [fpWOs_cons, fpWOs_cons, fpWO_agree l _ _ (fun a ha => h a (by rw [fpWs_cons]; exact Or.inl ha)) a,
        fpWOs_agree ls _ _ (fun a ha => h a (by rw [fpWs_cons]; exact Or.inr ha)) a]
  termination_by ls => sizeOf ls
end

/-- An extension which writes outside a footprint below the old top keeps the footprint -/
theorem fpW_extW {D : Nat → Prop} {m m' : L.Mem} (hm : MemExtW D m m') {l : Layout} {ws : List L.Word}
    (hb : ∀ a, fpW m l ws a → a < top m) (hD : ∀ a, D a → ¬ fpW m l ws a) (a : Nat) :
    fpW m' l ws a ↔ fpW m l ws a :=
  fpW_agree l ws (fun a ha => hm.below a (hb a ha) (fun hd => hD a hd ha)) a

/-- The same for the residual footprint -/
theorem fpWO_extW {D : Nat → Prop} {m m' : L.Mem} (hm : MemExtW D m m') {l : Layout} {ws : List L.Word}
    (hb : ∀ a, fpW m l ws a → a < top m) (hD : ∀ a, D a → ¬ fpW m l ws a) (P : Nat → Nat → Prop) (a : Nat) :
    fpWO m' l ws P a ↔ fpWO m l ws P a :=
  fpWO_agree l ws P (fun a ha => hm.below a (hb a ha) (fun hd => hD a hd ha)) a

/-- Two components in sequence: their residual footprints -/
theorem fpWOs_cons_append (m : L.Mem) (l : Layout) (ls : List Layout) (w₁ w₂ : List L.Word) (h : w₁.length = l.size)
    (P : Nat → Nat → Prop) (a : Nat) :
    fpWOs m (l :: ls) (w₁ ++ w₂) P a ↔ (fpWO m l w₁ P a ∨ fpWOs m ls w₂ (fun j => P (l.size + j)) a) := by
  rw [fpWOs_cons, List.take_left' h, List.drop_left' h]

/-- Components followed by other words: their residual footprints -/
theorem fpWOs_append (m : L.Mem) : ∀ (ls : List Layout) (ws ws' : List L.Word), ws.length = Layout.sizes ls →
    ∀ (P : Nat → Nat → Prop) (a : Nat), fpWOs m ls (ws ++ ws') P a ↔ fpWOs m ls ws P a
  | [], _, _, _, P, a => by simp only [fpWOs_nil]
  | l :: ls, ws, ws', hlen, P, a => by
    simp only [Layout.sizes_eq, List.map_cons, List.sum_cons] at hlen
    rw [fpWOs_cons, fpWOs_cons, List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      fpWOs_append m ls (ws.drop l.size) ws' (by simp [hlen]) _ a]

/-- One component -/
theorem fpWOs_one (m : L.Mem) (l : Layout) (ws : List L.Word) (h : ws.length = l.size) (P : Nat → Nat → Prop)
    (a : Nat) : fpWOs m [l] ws P a ↔ fpWO m l ws P a := by
  rw [fpWOs_cons, fpWOs_nil, List.take_of_length_le (by omega)]; simp

/-- `continue`: the residual footprint of the payload -/
theorem fpWO_cont_words (m : L.Mem) (la lb : Layout) (wa : List L.Word) (hlen : wa.length = la.size)
    (P : Nat → Nat → Prop) (a : Nat) :
    fpWO m (.cf la lb) (0 :: wa ++ zeros lb.size) P a ↔ fpWO m la wa (fun j => P (1 + j)) a := by
  rw [fpWO_cf]
  simp only [List.cons_append, List.headD_cons, List.drop_succ_cons, List.drop_zero, true_and, List.take_left' hlen]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h
    · exact absurd h (by decide)
  · exact Or.inl

/-- `break`: the residual footprint of the payload -/
theorem fpWO_done_words (m : L.Mem) (la lb : Layout) (wb : List L.Word) (P : Nat → Nat → Prop) (a : Nat) :
    fpWO m (.cf la lb) (1 :: zeros la.size ++ wb) P a ↔ fpWO m lb wb (fun j => P (1 + la.size + j)) a := by
  rw [fpWO_cf]
  have hd : List.drop (1 + la.size) (1 :: zeros la.size ++ wb) = wb := by
    rw [Nat.add_comm, List.cons_append, List.drop_succ_cons, List.drop_left' (by simp [zeros])]
  simp only [List.cons_append, List.headD_cons] at hd ⊢
  rw [hd]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (by decide)
    · exact h
  · exact fun h => Or.inr ⟨trivial, h⟩

/-- The words of an ADT of variant `v` with the fields `wf`: the residual footprint of the
fields -/
theorem fpWO_adt_words (m : L.Mem) (tagged : Bool) (vs : List (List Layout)) (v : Nat) (hv : v < vs.length)
    (hlen : vs.length < 2 ^ 64) (htag : tagged = false → vs.length ≤ 1) (wf : List L.Word)
    (hwf : wf.length = Layout.sizes (vs.getD v [])) (P : Nat → Nat → Prop) (a : Nat) :
    fpWO m (.adt tagged vs) ((if tagged then [UInt64.ofNat v] else []) ++ zeros (Layout.sizess (vs.take v)) ++ wf ++
      zeros (Layout.sizess (vs.drop (v + 1)))) P a ↔
      fpWOs m (vs.getD v []) wf (fun j => P ((if tagged then 1 else 0) + Layout.sizess (vs.take v) + j)) a := by
  have hdrop : ((if tagged then [UInt64.ofNat v] else []) ++ zeros (Layout.sizess (vs.take v)) ++ wf ++
      zeros (Layout.sizess (vs.drop (v + 1)))).drop ((if tagged then 1 else 0) + Layout.sizess (vs.take v)) =
      wf ++ zeros (Layout.sizess (vs.drop (v + 1))) := by
    have hpre : ((if tagged then [UInt64.ofNat v] else []) ++ zeros (Layout.sizess (vs.take v))).length =
        (if tagged then 1 else 0) + Layout.sizess (vs.take v) := by cases tagged <;> simp [zeros] <;> omega
    rw [List.append_assoc _ wf, List.drop_left' hpre]
  rw [fpWO_adt]
  constructor
  · rintro ⟨v', hv', htag', hfp⟩
    obtain rfl : v' = v := by
      cases tagged with
      | true =>
        simp only [↓reduceIte, List.cons_append, List.headD_cons] at htag'
        exact (ofNat_inj (by omega) (by omega) htag').symm
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at htag'; have := htag rfl; omega
    rw [hdrop, fpWOs_append m _ _ _ hwf] at hfp
    exact hfp
  · intro hfp
    refine ⟨v, hv, ?_, ?_⟩
    · cases tagged with
      | true => simp
      | false => have := htag rfl; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · rw [hdrop, fpWOs_append m _ _ _ hwf]; exact hfp

/-- An array by its word: the residual footprint (without its block when owned) -/
theorem fpWO_block_one (m : L.Mem) (le : Layout) (n : Nat) (w : L.Word) (P : Nat → Nat → Prop) (a : Nat) :
    fpWO m (.block le n) [w] P a ↔ ((¬ P 0 (n * le.size) ∧ blockAt w.toNat (n * le.size) a) ∨
      ∃ i, i < n ∧ fpW m le (heapWords m (w.toNat + i * le.size) le.size) a) := by
  rw [fpWO_block]; rfl

/-- An array by its word: its owned block -/
theorem ownW_block_one (le : Layout) (n : Nat) (w : L.Word) (P : Nat → Nat → Prop) (a : Nat) :
    ownW (.block le n) [w] P a ↔ (P 0 (n * le.size) ∧ blockAt w.toNat (n * le.size) a) := by
  rw [ownW_block]; rfl

/-- The fields of a variant come before those of the later variants -/
theorem sizess_take_lt : ∀ (vs : List (List Layout)) (v v' : Nat), v < v' → v' ≤ vs.length →
    Layout.sizess (vs.take v) + Layout.sizes (vs.getD v []) ≤ Layout.sizess (vs.take v')
  | [], _, _, h, h' => by simp at h'; omega
  | ls :: vs, 0, v' + 1, _, _ => by
    simp only [List.take_zero, List.getD_cons_zero, List.take_succ_cons, Layout.sizess]; omega
  | ls :: vs, v + 1, v' + 1, h, h' => by
    simp only [List.take_succ_cons, List.getD_cons_succ, Layout.sizess]
    have := sizess_take_lt vs v v' (by omega) (by simpa using h'); omega
  | _ :: _, _ + 1, 0, h, _ => by omega
  | _ :: _, 0, 0, h, _ => by omega

mutual
  /-- The extent of an active block start is that of the layout -/
  theorem ownAt_unique : ∀ (l : Layout) (ws : List L.Word) (j e e' : Nat), ownAt l ws j e → ownAt l ws j e' → e = e'
    | .word, _, _, _, _, h, _ => by rw [ownAt_word] at h; exact h.elim
    | .limbs _, _, _, _, _, h, _ => by rw [ownAt_limbs] at h; exact h.elim
    | .tuple ls, ws, j, e, e', h, h' => by
      rw [ownAt_tuple] at h h'; exact ownAts_unique ls ws j e e' h h'
    | .cf la lb, ws, j, e, e', h, h' => by
      rw [ownAt_cf] at h h'
      rcases h with ⟨h0, i, rfl, h⟩ | ⟨h1, i, rfl, h⟩ <;> rcases h' with ⟨h0', i', hi', h'⟩ | ⟨h1', i', hi', h'⟩
      · obtain rfl : i = i' := by omega
        exact ownAt_unique la _ i e e' h h'
      · rw [h0] at h1'; exact absurd h1' (by decide)
      · rw [h1] at h0'; exact absurd h0' (by decide)
      · obtain rfl : i = i' := by omega
        exact ownAt_unique lb _ i e e' h h'
    | .adt tagged vs, ws, j, e, e', h, h' => by
      rw [ownAt_adt] at h h'
      obtain ⟨v, hv, ht, i, rfl, h⟩ := h
      obtain ⟨v', hv', ht', i', hi', h'⟩ := h'
      have hi := ownAts_lt _ _ i e h
      have hi' := ownAts_lt _ _ i' e' h'
      obtain rfl : v = v' := by
        rcases Nat.lt_trichotomy v v' with hlt | heq | hlt
        · have := sizess_take_lt vs v v' hlt (by omega); omega
        · exact heq
        · have := sizess_take_lt vs v' v hlt (by omega); omega
      obtain rfl : i = i' := by omega
      exact ownAts_unique (vs.getD v []) _ i e e' h h'
    | .block le n, _, j, e, e', h, h' => by rw [ownAt_block] at h h'; omega
    | .slice _, _, _, _, _, h, _ => by rw [ownAt_slice] at h; exact h.elim
    | .iter _, _, _, _, _, h, _ => by rw [ownAt_iter] at h; exact h.elim
    | .setter lc, ws, j, e, e', h, h' => by rw [ownAt_setter] at h h'; exact ownAt_unique lc _ j e e' h h'
    | .back lb, ws, j, e, e', h, h' => by rw [ownAt_back] at h h'; exact ownAt_unique lb _ j e e' h h'
  termination_by l => sizeOf l
  decreasing_by all_goals first
    | decreasing_tactic
    | (simp_wf; have := sizeOf_getD_le vs v; omega)

  theorem ownAts_unique : ∀ (ls : List Layout) (ws : List L.Word) (j e e' : Nat), ownAts ls ws j e → ownAts ls ws j e' →
      e = e'
    | [], _, _, _, _, h, _ => by rw [ownAts_nil] at h; exact h.elim
    | l :: ls, ws, j, e, e', h, h' => by
      rw [ownAts_cons] at h h'
      rcases h with h | ⟨i, rfl, h⟩ <;> rcases h' with h' | ⟨i', hi', h'⟩
      · exact ownAt_unique l _ j e e' h h'
      · have := ownAt_lt l _ _ e h; omega
      · have := ownAt_lt l _ _ e' h'; omega
      · obtain rfl : i = i' := by omega
        exact ownAts_unique ls _ i e e' h h'
  termination_by ls => sizeOf ls
end

mutual
  /-- The static blocks of a layout are positions of it -/
  theorem staticBlocks_lt : ∀ (l : Layout) (j e : Nat), (j, e) ∈ staticBlocks l → j < l.size
    | .block le n, j, e, h => by simp [staticBlocks] at h; simp [Layout.size, h.1]
    | .tuple ls, j, e, h => by
      rw [staticBlocks] at h; have := staticBlockss_lt ls j e h; simpa [Layout.size] using this
    | .adt false [fs], j, e, h => by
      rw [staticBlocks] at h; have := staticBlockss_lt fs j e h
      simp only [Layout.size, Layout.sizess, Bool.false_eq_true, ↓reduceIte]; omega
    | .adt true _, _, _, h => by simp [staticBlocks] at h
    | .adt false [], _, _, h => by simp [staticBlocks] at h
    | .adt false (_ :: _ :: _), _, _, h => by simp [staticBlocks] at h
    | .setter lc, j, e, h => by
      rw [staticBlocks] at h; have := staticBlocks_lt lc j e h; simp only [Layout.size]; omega
    | .back lb, j, e, h => by rw [staticBlocks] at h; have := staticBlocks_lt lb j e h; simp only [Layout.size]; omega
    | .word, _, _, h => by simp [staticBlocks] at h
    | .limbs _, _, _, h => by simp [staticBlocks] at h
    | .cf _ _, _, _, h => by simp [staticBlocks] at h
    | .slice _, _, _, h => by simp [staticBlocks] at h
    | .iter _, _, _, h => by simp [staticBlocks] at h
  termination_by l => sizeOf l
  theorem staticBlockss_lt : ∀ (ls : List Layout) (j e : Nat), (j, e) ∈ staticBlockss ls → j < Layout.sizes ls
    | [], _, _, h => by simp [staticBlockss] at h
    | l :: ls, j, e, h => by
      rw [staticBlockss, List.mem_append, List.mem_map] at h
      simp only [Layout.sizes]
      rcases h with h | ⟨⟨j', e'⟩, h, he⟩
      · have := staticBlocks_lt l j e h; omega
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have := staticBlockss_lt ls j' e' h; omega
  termination_by ls => sizeOf ls
end

mutual
  /-- The static blocks of a layout are active block starts whatever the words -/
  theorem staticBlocks_ownAt : ∀ (l : Layout) (j e : Nat), (j, e) ∈ staticBlocks l → ∀ ws, ownAt l ws j e
    | .block le n, j, e, h, ws => by simp [staticBlocks] at h; rw [ownAt_block]; exact ⟨h.1, h.2⟩
    | .tuple ls, j, e, h, ws => by
      rw [staticBlocks] at h; rw [ownAt_tuple]; exact staticBlockss_ownAts ls j e h ws
    | .adt false [fs], j, e, h, ws => by
      rw [staticBlocks] at h; rw [ownAt_adt]
      exact ⟨0, by simp, rfl, j, by simp [Layout.sizess], by simpa using staticBlockss_ownAts fs j e h ws⟩
    | .adt true _, _, _, h, _ => by simp [staticBlocks] at h
    | .adt false [], _, _, h, _ => by simp [staticBlocks] at h
    | .adt false (_ :: _ :: _), _, _, h, _ => by simp [staticBlocks] at h
    | .setter lc, j, e, h, ws => by rw [staticBlocks] at h; rw [ownAt_setter]; exact staticBlocks_ownAt lc j e h _
    | .back lb, j, e, h, ws => by rw [staticBlocks] at h; rw [ownAt_back]; exact staticBlocks_ownAt lb j e h _
    | .word, _, _, h, _ => by simp [staticBlocks] at h
    | .limbs _, _, _, h, _ => by simp [staticBlocks] at h
    | .cf _ _, _, _, h, _ => by simp [staticBlocks] at h
    | .slice _, _, _, h, _ => by simp [staticBlocks] at h
    | .iter _, _, _, h, _ => by simp [staticBlocks] at h
  termination_by l => sizeOf l
  theorem staticBlockss_ownAts : ∀ (ls : List Layout) (j e : Nat), (j, e) ∈ staticBlockss ls → ∀ ws,
      ownAts ls ws j e
    | [], _, _, h, _ => by simp [staticBlockss] at h
    | l :: ls, j, e, h, ws => by
      rw [staticBlockss, List.mem_append, List.mem_map] at h
      rw [ownAts_cons]
      rcases h with h | ⟨⟨j', e'⟩, h, he⟩
      · exact Or.inl (staticBlocks_ownAt l j e h _)
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact Or.inr ⟨j', rfl, staticBlockss_ownAts ls j' e' h _⟩
  termination_by ls => sizeOf ls
end

mutual
  /-- The positions of the static blocks are distinct -/
  theorem staticBlocks_nodup : ∀ (l : Layout), ((staticBlocks l).map Prod.fst).Nodup
    | .block le n => by simp [staticBlocks]
    | .tuple ls => by rw [staticBlocks]; exact staticBlockss_nodup ls
    | .adt false [fs] => by rw [staticBlocks]; exact staticBlockss_nodup fs
    | .adt true _ => by simp [staticBlocks]
    | .adt false [] => by simp [staticBlocks]
    | .adt false (_ :: _ :: _) => by simp [staticBlocks]
    | .setter lc => by rw [staticBlocks]; exact staticBlocks_nodup lc
    | .back lb => by rw [staticBlocks]; exact staticBlocks_nodup lb
    | .word => by simp [staticBlocks]
    | .limbs _ => by simp [staticBlocks]
    | .cf _ _ => by simp [staticBlocks]
    | .slice _ => by simp [staticBlocks]
    | .iter _ => by simp [staticBlocks]
  termination_by l => sizeOf l
  theorem staticBlockss_nodup : ∀ (ls : List Layout), ((staticBlockss ls).map Prod.fst).Nodup
    | [] => by simp [staticBlockss]
    | l :: ls => by
      rw [staticBlockss, List.map_append, List.nodup_append]
      refine ⟨staticBlocks_nodup l, ?_, ?_⟩
      · have h := (staticBlockss_nodup ls).map (f := (l.size + ·)) (fun a b hab => by simpa using hab)
        rw [List.map_map] at h ⊢
        exact h
      · intro a ha b hb hab
        simp only [List.map_map, List.mem_map, Function.comp] at ha hb
        obtain ⟨⟨j, e⟩, hj, rfl⟩ := ha
        obtain ⟨⟨j', e'⟩, hj', rfl⟩ := hb
        have := staticBlocks_lt l j e hj
        simp at hab; omega
  termination_by ls => sizeOf ls
end

/-- A layout at an offset of another, whatever the words (a component of a tuple, through
tuples): its residual footprints and active block starts are within the other's -/
def PosSub (ly lα : Layout) (o : Nat) : Prop :=
  o + ly.size ≤ lα.size ∧ ∀ (ws : List L.Word), ws.length = lα.size →
    (∀ (m : L.Mem) (Q : Nat → Nat → Prop) (a : Nat),
      fpWO m ly ((ws.drop o).take ly.size) (fun i => Q (o + i)) a → fpWO m lα ws Q a) ∧
    (∀ i e, ownAt ly ((ws.drop o).take ly.size) i e → ownAt lα ws (o + i) e)

theorem PosSub.refl (l : Layout) : PosSub l l 0 := by
  refine ⟨by omega, fun ws hws => ⟨fun m Q a h => ?_, fun i e h => ?_⟩⟩
  · rw [List.drop_zero, List.take_of_length_le (by omega)] at h; simpa using h
  · rw [List.drop_zero, List.take_of_length_le (by omega)] at h; simpa using h

theorem drop_take_drop_take (ws : List L.Word) {o₁ o₂ n k : Nat} (h : o₁ + k ≤ n) :
    (((ws.drop o₂).take n).drop o₁).take k = (ws.drop (o₂ + o₁)).take k := by
  rw [List.drop_take, List.drop_drop, List.take_take]
  congr 1; omega

theorem PosSub.trans {ly lβ lα : Layout} {o₁ o₂ : Nat} (h₁ : PosSub ly lβ o₁) (h₂ : PosSub lβ lα o₂) :
    PosSub ly lα (o₂ + o₁) := by
  refine ⟨by have := h₁.1; have := h₂.1; omega, fun ws hws => ⟨fun m Q a h => ?_, fun i e h => ?_⟩⟩
  · have hwsβ : ((ws.drop o₂).take lβ.size).length = lβ.size := by
      simp only [List.length_take, List.length_drop]; have := h₂.1; omega
    rw [← drop_take_drop_take ws (n := lβ.size) h₁.1] at h
    have h' : fpWO m ly ((((ws.drop o₂).take lβ.size).drop o₁).take ly.size)
        (fun i => (fun j => Q (o₂ + j)) (o₁ + i)) a := by simpa [Nat.add_assoc] using h
    exact (h₂.2 ws hws).1 m Q a ((h₁.2 _ hwsβ).1 m _ a h')
  · have hwsβ : ((ws.drop o₂).take lβ.size).length = lβ.size := by
      simp only [List.length_take, List.length_drop]; have := h₂.1; omega
    rw [← drop_take_drop_take ws (n := lβ.size) h₁.1] at h
    have := (h₂.2 ws hws).2 _ e ((h₁.2 _ hwsβ).2 i e h)
    rwa [← Nat.add_assoc] at this

/-- The first component of a tuple -/
theorem PosSub.head (l : Layout) (ls : List Layout) : PosSub l (.tuple (l :: ls)) 0 := by
  refine ⟨by simp [Layout.size, Layout.sizes], fun ws hws => ⟨fun m Q a h => ?_, fun i e h => ?_⟩⟩
  · rw [fpWO_tuple, fpWOs_cons]
    rw [List.drop_zero] at h
    exact Or.inl (by simpa using h)
  · rw [ownAt_tuple, ownAts_cons]
    rw [List.drop_zero] at h
    exact Or.inl (by simpa using h)

/-- The other components of a tuple -/
theorem PosSub.tail (l : Layout) (ls : List Layout) : PosSub (.tuple ls) (.tuple (l :: ls)) l.size := by
  refine ⟨by simp [Layout.size, Layout.sizes], fun ws hws => ⟨fun m Q a h => ?_, fun i e h => ?_⟩⟩
  · simp only [Layout.size, Layout.sizes] at hws
    rw [fpWO_tuple, List.take_of_length_le (by simp only [List.length_drop, Layout.size]; omega)] at h
    rw [fpWO_tuple, fpWOs_cons]
    exact Or.inr h
  · simp only [Layout.size, Layout.sizes] at hws
    rw [ownAt_tuple, List.take_of_length_le (by simp only [List.length_drop, Layout.size]; omega)] at h
    rw [ownAt_tuple, ownAts_cons]
    exact Or.inr ⟨i, rfl, h⟩

/-! ### Owned positions (phase L.5d G3.2, G4) -/

/-- The owned positions `out` of a value, as a predicate on its positions and extents -/
def outP (out : Out) (j e : Nat) : Prop := ∃ e', (j, e') ∈ out ∧ e ≤ e'

theorem outP_nil (j e : Nat) : ¬ outP [] j e := by
  rintro ⟨_, h, _⟩; simp at h

/-- The owned positions `out` of the words `ws` of a value at the layout `l` in the memory `m`
(phase L.5d G4): their blocks below the top of the arena, in `D` or at or above `t₀` (fresh),
pairwise disjoint, avoided by the residual footprint (and words for all the positions of the
layout) -/
def OutW (D : Nat → Prop) (t₀ : Nat) (m : L.Mem) (l : Layout) (ws : List L.Word) (out : Out) : Prop :=
  (∀ a, ownW l ws (outP out) a → a < top m ∧ (D a ∨ t₀ ≤ a)) ∧
  OwnDisj l ws (outP out) ∧
  (∀ a, fpWO m l ws (outP out) a → ¬ ownW l ws (outP out) a) ∧
  (out ≠ [] → l.size ≤ ws.length)

/-- No owned position -/
theorem OutW_nil (D : Nat → Prop) (t₀ : Nat) (m : L.Mem) (l : Layout) (ws : List L.Word) : OutW D t₀ m l ws [] :=
  ⟨fun a h => absurd h (ownW_none (outP_nil) l ws a), fun _ _ _ _ h => absurd h (outP_nil _ _),
    fun a _ h => ownW_none (outP_nil) l ws a h, fun h => absurd rfl h⟩

/-- Another provenance -/
theorem OutW.weaken {D D' : Nat → Prop} {t₀ t₀' : Nat} {m : L.Mem} {l : Layout} {ws : List L.Word} {out : Out}
    (h : OutW D t₀ m l ws out) (hD : ∀ y, D y → D' y ∨ t₀' ≤ y) (ht : t₀' ≤ t₀) : OutW D' t₀' m l ws out := by
  refine ⟨fun a ha => ⟨(h.1 a ha).1, ?_⟩, h.2.1, h.2.2.1, h.2.2.2⟩
  rcases (h.1 a ha).2 with h1 | h1
  · exact hD a h1
  · exact Or.inr (Nat.le_trans ht h1)

/-- Fewer owned positions -/
theorem OutW.sub {D : Nat → Prop} {t₀ : Nat} {m : L.Mem} {l : Layout} {ws : List L.Word} {o o' : Out}
    (h : OutW D t₀ m l ws o) (hP : ∀ j e, outP o' j e → outP o j e) : OutW D t₀ m l ws o' := by
  by_cases ho' : o' = []
  · subst ho'; exact OutW_nil _ _ _ _ _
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

/-- A summary's positions covered by owned positions -/
theorem outP_of_covers {out sub : Out} (h : outCovers out sub = true) (j e : Nat) (hp : outP sub j e) :
    outP out j e := by
  obtain ⟨e', he', hle⟩ := hp
  simp only [outCovers, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨j', e''⟩, hq, hq1, hq2⟩ := h _ he'
  dsimp only at hq1 hq2
  subst hq1
  exact ⟨e'', hq, by omega⟩

/-- The arguments of a call own the positions `P` (phase L.5d G4): blocks below the top of
the arena, pairwise disjoint, avoided by the residual footprints of all the arguments (the
words `ws` at the layout `l` of their tuple) -/
def ArgsOwned (m : L.Mem) (l : Layout) (ws : List L.Word) (P : Nat → Nat → Prop) : Prop :=
  (∀ a, ownW l ws P a → a < top m) ∧ OwnDisj l ws P ∧ (∀ a, fpWO m l ws P a → ¬ ownW l ws P a)

theorem ArgsOwned_none {P : Nat → Nat → Prop} (hP : ∀ j e, ¬ P j e) (m : L.Mem) (l : Layout) (ws : List L.Word) :
    ArgsOwned m l ws P :=
  ⟨fun a h => absurd h (ownW_none hP l ws a), fun _ _ _ _ h => absurd h (hP _ _),
    fun a _ h => ownW_none hP l ws a h⟩

end Aeneas.Deep.CompileLCorrect

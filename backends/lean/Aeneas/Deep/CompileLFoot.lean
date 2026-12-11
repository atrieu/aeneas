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
    | .back lb, ws, a => fpW m lb ws a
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
theorem fpW_back (lb : Layout) : fpW m (.back lb) ws a = fpW m lb ws a := by rw [fpW]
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

mutual
  /-- A layout without containers -/
  def noBlockL : Layout → Bool
    | .word | .limbs _ => true
    | .tuple ls => noBlockLs ls
    | .adt _ vs => noBlockLss vs
    | .cf a b => noBlockL a && noBlockL b
    | _ => false
  def noBlockLs : List Layout → Bool
    | [] => true
    | l :: ls => noBlockL l && noBlockLs ls
  def noBlockLss : List (List Layout) → Bool
    | [] => true
    | ls :: vs => noBlockLs ls && noBlockLss vs
end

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
    fpW m (.tuple [.slice le, .back (.block le n)]) [w, UInt64.ofNat n, w] a → fpW m (.block le n) [w] a := by
  rw [fpW_tuple, fpWs_cons, fpWs_cons, fpWs_nil, fpW_back]
  simp only [Layout.size, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, or_false]
  rintro (h | h)
  · rw [fpW_slice] at h
    rw [fpW_block]
    simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero] at h ⊢
    have hn : n % 2 ^ 64 ≤ n := Nat.mod_le _ _
    rcases h with ⟨h1, h2⟩ | ⟨i, hi, hf⟩
    · exact Or.inl ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)⟩
    · exact Or.inr ⟨i, Nat.lt_of_lt_of_le hi hn, hf⟩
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
            obtain ⟨a', hfa, ha⟩ := hr
            exact (ihw W (.block le n') (by have := Layout.back.sizeOf_spec (Layout.block le n'); omega) _ a' ws m
              (k + 1) (layoutAt_array_ok _ τ n' hn le hle hfit) hok ha).of_inner
              (fun m' y => by rw [fpW_back])
              (fun m' hr' => by rw [Rep_back]; exact ⟨a', hfa, hr'⟩)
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

end Aeneas.Deep.CompileLCorrect

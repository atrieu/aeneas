module
public import Aeneas.Deep.CompileLCorrect
public import Aeneas.Deep.CompileLRun
@[expose] public section

/-! # The primitives on the words (phase L.4)

The representations of the results of the pure primitives of the containers, from the
representations of their arguments: an array as a slice (`Array.to_slice`), the length
of a slice or of a vector, the empty vector, the repetition of a value (`Array.repeat`),
the comparison of two `i8` (`Ordering`). The primitive is applied in the IR at the
descriptors of the call site, and its implementation at the substituted descriptors of its
signature (`subst targs cargs`): the two have the same resolution at the instance
(`checkSig`), so the representations agree (`Rep_transport`). -/

namespace Aeneas.Deep.CompileLCorrect

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.CompileL

section
variable {N : Type} [TypeNames N] [Repr N] [DecidableEq N]

mutual
  theorem Ty.beq_refl' : ∀ (a : Ty N), Ty.beq a a = true
    | .var _ => by simp [Ty.beq]
    | .scalar _ => by simp [Ty.beq]
    | .bool | .char | .unit | .str => rfl
    | .tuple as => by simp only [Ty.beq]; exact Tys.beq_refl' as
    | .adt T ts cs => by simp only [Ty.beq, Tys.beq_refl' ts]; simp
    | .array a n => by simp only [Ty.beq, Ty.beq_refl' a]; simp
    | .slice a => by simp only [Ty.beq]; exact Ty.beq_refl' a
    | .result a => by simp only [Ty.beq]; exact Ty.beq_refl' a
    | .controlFlow a b => by simp only [Ty.beq, Ty.beq_refl' a, Ty.beq_refl' b]; rfl
    | .arrow a b => by simp only [Ty.beq, Ty.beq_refl' a, Ty.beq_refl' b]; rfl
  theorem Tys.beq_refl' : ∀ (as : List (Ty N)), Tys.beq as as = true
    | [] => rfl
    | a :: as => by simp only [Tys.beq, Ty.beq_refl' a, Tys.beq_refl' as]; rfl
end

theorem Ty.beq_slice_self (τ : Ty N) : Ty.beq (.slice τ) τ = false := by
  cases h : Ty.beq (.slice τ) τ
  · rfl
  · have e := Ty.eq_of_beq h
    have := congrArg sizeOf e
    simp at this

theorem Rep_agree_ty (W : WEnv N) (m : L.Mem) (l : Layout) (D D' : Ty N) (h : D = D') (x : D.denote W.env)
    (x' : D'.denote W.env) (hx : HEq x x') (ws : List L.Word) : Rep W m l D x ws ↔ Rep W m l D' x' ws := by
  subst h; cases hx; exact Iff.rfl

/-- Two plain descriptors with the same resolution at the instance represent the same
values by the same words -/
theorem Rep_transport (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) {α α' : Ty N} (hα : α.plain)
    (hα' : α'.plain) (h : subst R C α = subst R C α') (x : α.denote (W₀.instW R C).env)
    (x' : α'.denote (W₀.instW R C).env) (hx : HEq x x') (m : L.Mem) (l : Layout) (ws : List L.Word) :
    Rep (W₀.instW R C) m l α x ws ↔ Rep (W₀.instW R C) m l α' x' ws := by
  rw [Rep_instW W₀ R C l α hα x m ws, Rep_instW W₀ R C l α' hα' x' m ws]
  exact Rep_agree_ty W₀ m l _ _ h _ _ ((cast_heq _ _).trans (hx.trans (cast_heq _ _).symm)) ws

/-! ### The application of a primitive -/

theorem heq_eqRec_list {Δ Δ' : List Type} (h : Δ = Δ') (e : HList Δ) : HEq (h ▸ e) e := by
  subst h; rfl

theorem heq_eqRec_type {A B : Type} (h : A = B) (x : A) : HEq (h ▸ x) x := by
  subst h; rfl

theorem fnApply0 {T : Type} (f : Fn [] T) (e : HList []) : Fn.apply f e = f := by
  cases e; rfl

theorem fnApply1 {X Y T : Type} (hXY : X = Y) (f : Y → T) (e : HList [Y]) (x : X)
    (hx : HEq e (HList.cons x HList.nil : HList [X])) : HEq (Fn.apply (Δ := [Y]) f e) (f (cast hXY x)) := by
  subst hXY; cases hx; rfl

theorem fnApply2 {X₁ X₂ Y₁ Y₂ T : Type} (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂) (f : Y₁ → Y₂ → T) (e : HList [Y₁, Y₂])
    (x₁ : X₁) (x₂ : X₂) (hx : HEq e (HList.cons x₁ (HList.cons x₂ HList.nil) : HList [X₁, X₂])) :
    HEq (Fn.apply (Δ := [Y₁, Y₂]) f e) (f (cast h₁ x₁) (cast h₂ x₂)) := by
  subst h₁ h₂; cases hx; rfl

theorem fnApply3 {X₁ X₂ X₃ Y₁ Y₂ Y₃ T : Type} (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂) (h₃ : X₃ = Y₃)
    (f : Y₁ → Y₂ → Y₃ → T) (e : HList [Y₁, Y₂, Y₃]) (x₁ : X₁) (x₂ : X₂) (x₃ : X₃)
    (hx : HEq e (HList.cons x₁ (HList.cons x₂ (HList.cons x₃ HList.nil)) : HList [X₁, X₂, X₃])) :
    HEq (Fn.apply (Δ := [Y₁, Y₂, Y₃]) f e) (f (cast h₁ x₁) (cast h₂ x₂) (cast h₃ x₃)) := by
  subst h₁ h₂ h₃; cases hx; rfl

/-! ### The words of the pure primitives -/

variable (hplat : System.Platform.numBits = 64)

include hplat in
/-- The word of a `usize` -/
theorem scalarWord_usize (x : Usize) : scalarWord (.u .Usize) x = UInt64.ofNat x.val := by
  obtain ⟨hw, hb, hle⟩ := width hplat (.u .Usize) (by decide)
  apply ofBitVec_inj.mpr
  apply BitVec.toNat_eq.mpr
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UScalar.bv_toNat]

/-- The word of an unsigned scalar: its value modulo the word -/
theorem scalarWord_u (ty : UScalarTy) (x : UScalar ty) : scalarWord (.u ty) x = UInt64.ofNat x.val := by
  apply ofBitVec_inj.mpr
  apply BitVec.toNat_eq.mpr
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UScalar.bv_toNat]

include hplat in
/-- An unsigned scalar of a type other than `u128` fits a word -/
theorem uscalar_lt_word (ty : UScalarTy) (hty : ty ≠ .U128) (x : UScalar ty) : x.val < 2 ^ 64 := by
  have := x.hBounds
  have h : ty.numBits ≤ 64 := by
    cases ty <;> first | exact absurd rfl hty | simp [UScalarTy.numBits, hplat]
  exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) h)

theorem heq_to_slice {X X' : Type} {n n' : Usize} (hX : X = X') (hn : n = n') (a : Std.Array X n)
    (a' : Std.Array X' n') (h : HEq a a') : HEq (Std.Array.to_slice a) (Std.Array.to_slice a') := by
  subst hX hn; cases h; rfl

theorem to_slice_val {X : Type} {n : Usize} (a : Std.Array X n) :
    Slice.val (Std.Array.to_slice a) = Std.Array.val a := by
  simp [Std.Array.to_slice, Slice.from_val]

/-- An array as a slice: the offset of its block, and its length -/
theorem Rep_to_slice (W : WEnv N) (m : L.Mem) (le : Layout) (n : Nat) (T : Ty N) (K : CArg)
    (a : (Ty.array T K).denote W.env) (ws : List L.Word) (h : Rep W m (.block le n) (.array T K) a ws) :
    ∃ off, ws = [UInt64.ofNat off] ∧
      Rep W m (.slice le) (.slice T) (Std.Array.to_slice a) [UInt64.ofNat off, UInt64.ofNat n] := by
  rw [Rep_block] at h
  obtain ⟨off, rfl, hlen, htop, hel⟩ := h
  refine ⟨off, rfl, ?_⟩
  rw [Rep_slice]
  refine ⟨off, by rw [to_slice_val, hlen], by rw [to_slice_val, hlen]; exact htop, fun i hi => ?_⟩
  have hi' : i < (Std.Array.val a).length := by rw [to_slice_val] at hi; exact hi
  have := hel i hi'
  simp only [to_slice_val]
  exact this

include hplat in
/-- The length of a slice: its second word -/
theorem Rep_slice_len (W : WEnv N) (m : L.Mem) (le : Layout) (T : Ty N) (s : (Ty.slice T).denote W.env)
    (ws : List L.Word) (h : Rep W m (.slice le) (.slice T) s ws) :
    ∃ off, ws = [UInt64.ofNat off, UInt64.ofNat (Slice.val s).length] ∧
      Rep W m .word (.scalar (.u .Usize)) (Slice.len s) [UInt64.ofNat (Slice.val s).length] := by
  rw [Rep_slice] at h
  obtain ⟨off, rfl, -, -⟩ := h
  refine ⟨off, rfl, ?_⟩
  rw [Rep_scalar, scalarWord_usize hplat]
  simp [Slice.len, UScalar.ofNatCore_val_eq]

include hplat in
/-- The length of a vector: its second word -/
theorem Rep_vec_len (W : WEnv N) (m : L.Mem) (le : Layout) (T : Ty N)
    (v : (Ty.adt (.builtin .vec) [T] []).denote W.env) (ws : List L.Word)
    (h : Rep W m (.slice le) (.adt (.builtin .vec) [T] []) v ws) :
    ∃ off, ws = [UInt64.ofNat off, UInt64.ofNat (alloc.vec.Vec.val v).length] ∧
      Rep W m .word (.scalar (.u .Usize)) (alloc.vec.Vec.len v) [UInt64.ofNat (alloc.vec.Vec.val v).length] := by
  rw [Rep_vec] at h
  obtain ⟨off, rfl, -, -⟩ := h
  refine ⟨off, rfl, ?_⟩
  rw [Rep_scalar, scalarWord_usize hplat]
  simp [alloc.vec.Vec.len, UScalar.ofNatCore_val_eq]

/-- The empty vector: two zero words -/
theorem Rep_vec_new (W : WEnv N) (m : L.Mem) (le : Layout) (T : Ty N) :
    Rep W m (.slice le) (.adt (.builtin .vec) [T] []) (alloc.vec.Vec.new (T.denote W.env)) [0, 0] := by
  rw [Rep_vec]
  exact ⟨0, rfl, by simp [alloc.vec.Vec.new], fun i hi => by simp [alloc.vec.Vec.new] at hi⟩

/-- A repeated value: a block whose elements all hold its words -/
theorem Rep_repeat (W : WEnv N) (m : L.Mem) (le : Layout) (n : Nat) (T : Ty N) (K : CArg)
    (hK : (K.denote W.consts).val = n) (x : T.denote W.env) (wx : List L.Word) (off : Nat)
    (hoff : off + n * le.size ≤ top m) (hx : Rep W m le T x wx)
    (hblk : ∀ i, i < n → heapWords m (off + i * le.size) le.size = wx) :
    Rep W m (.block le n) (.array T K) (Std.Array.repeat (K.denote W.consts) x) [UInt64.ofNat off] := by
  rw [Rep_block]
  refine ⟨off, rfl, by simp [hK], hoff, fun i hi => ?_⟩
  have hi' : i < n := by simpa [hK] using hi
  simp only [Std.Array.repeat_val, List.getElem_replicate]
  rw [hblk i hi']
  exact hx

theorem heq_slice_len {X X' : Type} (hX : X = X') (s : Slice X) (s' : Slice X') (h : HEq s s') :
    HEq (Slice.len s) (Slice.len s') := by subst hX; cases h; rfl

theorem heq_vec_len {X X' : Type} (hX : X = X') (s : alloc.vec.Vec X) (s' : alloc.vec.Vec X') (h : HEq s s') :
    HEq (alloc.vec.Vec.len s) (alloc.vec.Vec.len s') := by subst hX; cases h; rfl

theorem heq_vec_new {X X' : Type} (hX : X = X') : HEq (alloc.vec.Vec.new X) (alloc.vec.Vec.new X') := by
  subst hX; rfl

theorem heq_repeat {X X' : Type} {n n' : Usize} (hX : X = X') (hn : n = n') (x : X) (x' : X') (h : HEq x x') :
    HEq (Std.Array.repeat n x) (Std.Array.repeat n' x') := by subst hX hn; cases h; rfl

/-- The length argument of a container primitive, at the instance -/
theorem carg0_val (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) (cargs : List CArg) (n : Nat)
    (hn : n ≤ UScalar.cMax .Usize)
    (h : (cargs.map (substCArg C)).getD 0 (.lit 0 (Nat.zero_le _)) = .lit n hn) :
    (CArg.denote (W₀.instW R C).consts (cargs.getD 0 (.lit 0 (Nat.zero_le _)))).val = n := by
  have h' : substCArg C (cargs.getD 0 (.lit 0 (Nat.zero_le _))) = .lit n hn := by
    rw [← h]; cases cargs <;> rfl
  show (CArg.denote (C.map (CArg.denote W₀.consts)) _).val = n
  rw [← CArg.denote_substCArg, h']
  simp [CArg.denote]

/-- The tag of an ordering: `lt`, `eq`, `gt` are the variants `0`, `1`, `2` -/
def ordTag : Ordering → Nat
  | .lt => 0
  | .eq => 1
  | .gt => 2

/-- An ordering: its tag -/
theorem Rep_ordering (W : WEnv N) (m : L.Mem) (o : Ordering) :
    Rep W m (.adt true [[], [], []]) (.adt (.builtin .ordering) [] []) o [UInt64.ofNat (ordTag o)] := by
  rw [Rep_adt]
  cases o
  · exact ⟨0, by show 0 < 3; decide, .nil, [], ⟨rfl, fun _ => rfl⟩, by show RepFields _ m [] [] _ []; rw [RepFields_nil], rfl⟩
  · exact ⟨1, by show 1 < 3; decide, .nil, [], ⟨rfl, fun _ => rfl⟩, by show RepFields _ m [] [] _ []; rw [RepFields_nil], rfl⟩
  · exact ⟨2, by show 2 < 3; decide, .nil, [], ⟨rfl, fun _ => rfl⟩, by show RepFields _ m [] [] _ []; rw [RepFields_nil], rfl⟩

include hplat in
/-- The comparison of two signed scalars of a word: `(b ≤ a) + (b < a)` is the tag of the
ordering -/
theorem cmp_word (ty : IScalarTy) (hty : ty ≠ .I128) (x y : IScalar ty) :
    boolWord (L.Cmp.eval .sle (scalarWord (.i ty) y) (scalarWord (.i ty) x)) +
      boolWord (L.Cmp.eval .slt (scalarWord (.i ty) y) (scalarWord (.i ty) x)) =
      UInt64.ofNat (ordTag (cmpOfI ty x y)) := by
  have hb : bitsOf (.i ty) < 128 := by
    cases ty <;> first | exact absurd rfl hty | simp [bitsOf, IScalarTy.numBits, hplat]
  rw [← iscalar_le hplat ty hb y x, ← iscalar_lt hplat ty hb y x]
  have hc : cmpOfI ty x y = compare x.val y.val := by cases ty <;> rfl
  rw [hc]
  show boolWord (decide (y.val ≤ x.val)) + boolWord (decide (y.val < x.val)) = UInt64.ofNat (ordTag (compare x.val y.val))
  rcases lt_trichotomy x.val y.val with h | h | h
  · rw [Int.compare_eq_lt.mpr h]
    simp [boolWord, ordTag, show ¬ y.val ≤ x.val by omega, show ¬ y.val < x.val by omega]
  · rw [Int.compare_eq_eq.mpr h]
    simp [boolWord, ordTag, show y.val ≤ x.val by omega, show ¬ y.val < x.val by omega]
  · rw [Int.compare_eq_gt.mpr h]
    simp [boolWord, ordTag, show y.val ≤ x.val by omega, show y.val < x.val by omega]

/-! ### The backward functions of the borrows, applied -/

/-- The setter at an index of an array, applied: a fresh block holding the value at the
index and the elements of the array elsewhere -/
theorem Rep_set_array (W : WEnv N) (m : L.Mem) (le : Layout) (n : Nat) (T : Ty N) (K : CArg)
    (v : (Ty.array T K).denote W.env) (i : Usize) (offv : Nat) (hlen : (Std.Array.val v).length = n)
    (hel : ∀ (j : Nat) (hj : j < (Std.Array.val v).length),
      Rep W m le T (Std.Array.val v)[j] (heapWords m (offv + j * le.size) le.size))
    (x : T.denote W.env) (off : Nat) (hoff : off + n * le.size ≤ top m)
    (hidx : Rep W m le T x (heapWords m (off + i.val * le.size) le.size))
    (hothers : ∀ j, j < n → j ≠ i.val → heapWords m (off + j * le.size) le.size = heapWords m (offv + j * le.size) le.size) :
    Rep W m (.block le n) (.array T K) (Std.Array.set v i x) [UInt64.ofNat off] := by
  rw [Rep_block]
  refine ⟨off, rfl, by simp [Std.Array.set_val_eq, hlen], hoff, fun j hj => ?_⟩
  have hj' : j < (Std.Array.val v).length := by simpa [Std.Array.set_val_eq] using hj
  simp only [Std.Array.set_val_eq, List.getElem_set]
  by_cases hij : i.val = j
  · subst hij; simp only [↓reduceIte]; exact hidx
  · simp only [hij, ↓reduceIte]
    rw [hothers j (by omega) (Ne.symm hij)]
    exact hel j hj'

/-- The setter at an index of a slice, applied -/
theorem Rep_set_slice (W : WEnv N) (m : L.Mem) (le : Layout) (T : Ty N) (v : Slice (T.denote W.env)) (i : Usize)
    (offv : Nat) (hel : ∀ (j : Nat) (hj : j < (Slice.val v).length),
      Rep W m le T (Slice.val v)[j] (heapWords m (offv + j * le.size) le.size))
    (x : T.denote W.env) (off : Nat) (hoff : off + (Slice.val v).length * le.size ≤ top m)
    (hidx : Rep W m le T x (heapWords m (off + i.val * le.size) le.size))
    (hothers : ∀ j, j < (Slice.val v).length → j ≠ i.val →
      heapWords m (off + j * le.size) le.size = heapWords m (offv + j * le.size) le.size) :
    Rep W m (.slice le) (.slice T) (Slice.set v i x) [UInt64.ofNat off, UInt64.ofNat (Slice.val v).length] := by
  rw [Rep_slice]
  refine ⟨off, by simp [Slice.set_val_eq], by simpa [Slice.set_val_eq] using hoff, fun j hj => ?_⟩
  have hj' : j < (Slice.val v).length := by simpa [Slice.set_val_eq] using hj
  simp only [Slice.set_val_eq, List.getElem_set]
  by_cases hij : i.val = j
  · subst hij; simp only [↓reduceIte]; exact hidx
  · simp only [hij, ↓reduceIte]
    rw [hothers j hj' (Ne.symm hij)]
    exact hel j hj'

/-- The setter at an index of a vector, applied -/
theorem Rep_set_vec (W : WEnv N) (m : L.Mem) (le : Layout) (T : Ty N) (v : alloc.vec.Vec (T.denote W.env))
    (i : Usize) (offv : Nat) (hel : ∀ (j : Nat) (hj : j < (alloc.vec.Vec.val v).length),
      Rep W m le T (alloc.vec.Vec.val v)[j] (heapWords m (offv + j * le.size) le.size))
    (x : T.denote W.env) (off : Nat) (hoff : off + (alloc.vec.Vec.val v).length * le.size ≤ top m)
    (hidx : Rep W m le T x (heapWords m (off + i.val * le.size) le.size))
    (hothers : ∀ j, j < (alloc.vec.Vec.val v).length → j ≠ i.val →
      heapWords m (off + j * le.size) le.size = heapWords m (offv + j * le.size) le.size) :
    Rep W m (.slice le) (.adt (.builtin .vec) [T] []) (alloc.vec.Vec.set v i x)
      [UInt64.ofNat off, UInt64.ofNat (alloc.vec.Vec.val v).length] := by
  rw [Rep_vec]
  refine ⟨off, by simp [alloc.vec.Vec.set_val_eq], by simpa [alloc.vec.Vec.set_val_eq] using hoff, fun j hj => ?_⟩
  have hj' : j < (alloc.vec.Vec.val v).length := by simpa [alloc.vec.Vec.set_val_eq] using hj
  simp only [alloc.vec.Vec.set_val_eq, List.getElem_set]
  by_cases hij : i.val = j
  · subst hij; simp only [↓reduceIte]; exact hidx
  · simp only [hij, ↓reduceIte]
    rw [hothers j hj' (Ne.symm hij)]
    exact hel j hj'

/-! ### The stores in place (phase L.5) -/

/-- The elements of a block after a store in place of `x` at the index `i`: the memory
changed only on the slot `i`, which holds the words of `x`; the footprints of the other
elements and of `x` avoid the slot -/
theorem elems_set_in {W : WEnv N} {le : Layout} {τ : Ty N} {m m' : L.Mem} {S : Nat → Prop}
    (xs : List (τ.denote W.env)) (off i : Nat) (hoff : off + xs.length * le.size ≤ top m)
    (hel : ∀ (j : Nat) (hj : j < xs.length), j ≠ i → Fp W m le τ xs[j] (heapWords m (off + j * le.size) le.size) S)
    (x : τ.denote W.env) (wx : List L.Word) (hx : Fp W m le τ x wx S)
    (hS : ∀ a, S a → ¬ blockAt (off + i * le.size) le.size a)
    (hm : MemExtW (blockAt (off + i * le.size) le.size) m m') (hw : heapWords m' (off + i * le.size) le.size = wx) :
    ∀ (j : Nat) (hj : j < (xs.set i x).length),
      Rep W m' le τ (xs.set i x)[j] (heapWords m' (off + j * le.size) le.size) := by
  intro j hj
  have hj' : j < xs.length := by simpa using hj
  simp only [List.getElem_set]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; rw [hw]
    exact hx _ m' hm (fun a ha hs => hS a hs ha)
  · simp only [hij, ↓reduceIte]
    have hle : (j + 1) * le.size ≤ xs.length * le.size := Nat.mul_le_mul_right _ hj'
    rw [Nat.succ_mul] at hle
    have hdis : ∀ a, off + j * le.size ≤ a → a < off + j * le.size + le.size →
        ¬ blockAt (off + i * le.size) le.size a := by
      intro a h1 h2 ⟨h3, h4⟩
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have : (i + 1) * le.size ≤ j * le.size := Nat.mul_le_mul_right _ h
        rw [Nat.succ_mul] at this; omega
      · have : (j + 1) * le.size ≤ i * le.size := Nat.mul_le_mul_right _ h
        rw [Nat.succ_mul] at this; omega
    rw [heapWords_extW hm (by omega) hdis]
    exact hel j hj' (Ne.symm hij) _ m' hm (fun a ha hs => hS a hs ha)

/-- The store in place at an index of an array (the update or the setter of a borrow,
applied): the block of the array holds the value at the index -/
theorem Rep_set_array_in (W : WEnv N) (m m' : L.Mem) (le : Layout) (n : Nat) (T : Ty N) (K : CArg)
    (v : (Ty.array T K).denote W.env) (i : Usize) (off : Nat) (hlen : (Std.Array.val v).length = n)
    (hoff : off + n * le.size ≤ top m) {S : Nat → Prop}
    (hel : ∀ (j : Nat) (hj : j < (Std.Array.val v).length), j ≠ i.val →
      Fp W m le T (Std.Array.val v)[j] (heapWords m (off + j * le.size) le.size) S)
    (x : T.denote W.env) (wx : List L.Word) (hx : Fp W m le T x wx S)
    (hS : ∀ a, S a → ¬ blockAt (off + i.val * le.size) le.size a)
    (hm : MemExtW (blockAt (off + i.val * le.size) le.size) m m')
    (hw : heapWords m' (off + i.val * le.size) le.size = wx) :
    Rep W m' (.block le n) (.array T K) (Std.Array.set v i x) [UInt64.ofNat off] := by
  rw [Rep_block]
  refine ⟨off, rfl, by simp [Std.Array.set_val_eq, hlen], Nat.le_trans hoff hm.le_top, fun j hj => ?_⟩
  have hj' : j < ((Std.Array.val v).set i.val x).length := by simpa [Std.Array.set_val_eq] using hj
  have h := elems_set_in _ off i.val (by rw [hlen]; exact hoff) hel x wx hx hS hm hw j hj'
  simp only [Std.Array.set_val_eq]; exact h

/-- The store in place at an index of a slice -/
theorem Rep_set_slice_in (W : WEnv N) (m m' : L.Mem) (le : Layout) (T : Ty N) (v : Slice (T.denote W.env))
    (i : Usize) (off : Nat) (hoff : off + (Slice.val v).length * le.size ≤ top m) {S : Nat → Prop}
    (hel : ∀ (j : Nat) (hj : j < (Slice.val v).length), j ≠ i.val →
      Fp W m le T (Slice.val v)[j] (heapWords m (off + j * le.size) le.size) S)
    (x : T.denote W.env) (wx : List L.Word) (hx : Fp W m le T x wx S)
    (hS : ∀ a, S a → ¬ blockAt (off + i.val * le.size) le.size a)
    (hm : MemExtW (blockAt (off + i.val * le.size) le.size) m m')
    (hw : heapWords m' (off + i.val * le.size) le.size = wx) :
    Rep W m' (.slice le) (.slice T) (Slice.set v i x) [UInt64.ofNat off, UInt64.ofNat (Slice.val v).length] := by
  rw [Rep_slice]
  refine ⟨off, by simp [Slice.set_val_eq], by simpa [Slice.set_val_eq] using Nat.le_trans hoff hm.le_top,
    fun j hj => ?_⟩
  have hj' : j < ((Slice.val v).set i.val x).length := by simpa [Slice.set_val_eq] using hj
  have h := elems_set_in _ off i.val hoff hel x wx hx hS hm hw j hj'
  simp only [Slice.set_val_eq]; exact h

/-- The store in place at an index of a vector -/
theorem Rep_set_vec_in (W : WEnv N) (m m' : L.Mem) (le : Layout) (T : Ty N) (v : alloc.vec.Vec (T.denote W.env))
    (i : Usize) (off : Nat) (hoff : off + (alloc.vec.Vec.val v).length * le.size ≤ top m) {S : Nat → Prop}
    (hel : ∀ (j : Nat) (hj : j < (alloc.vec.Vec.val v).length), j ≠ i.val →
      Fp W m le T (alloc.vec.Vec.val v)[j] (heapWords m (off + j * le.size) le.size) S)
    (x : T.denote W.env) (wx : List L.Word) (hx : Fp W m le T x wx S)
    (hS : ∀ a, S a → ¬ blockAt (off + i.val * le.size) le.size a)
    (hm : MemExtW (blockAt (off + i.val * le.size) le.size) m m')
    (hw : heapWords m' (off + i.val * le.size) le.size = wx) :
    Rep W m' (.slice le) (.adt (.builtin .vec) [T] []) (alloc.vec.Vec.set v i x)
      [UInt64.ofNat off, UInt64.ofNat (alloc.vec.Vec.val v).length] := by
  rw [Rep_vec]
  refine ⟨off, by simp [alloc.vec.Vec.set_val_eq],
    by simpa [alloc.vec.Vec.set_val_eq] using Nat.le_trans hoff hm.le_top, fun j hj => ?_⟩
  have hj' : j < ((alloc.vec.Vec.val v).set i.val x).length := by simpa [alloc.vec.Vec.set_val_eq] using hj
  have h := elems_set_in _ off i.val hoff hel x wx hx hS hm hw j hj'
  simp only [alloc.vec.Vec.set_val_eq]; exact h

/-- A vector with a value pushed: a fresh block holding the elements of the vector and the
value after them -/
theorem Rep_vec_push (W : WEnv N) (m : L.Mem) (le : Layout) (T : Ty N) (v r : alloc.vec.Vec (T.denote W.env))
    (x : T.denote W.env) (hr : alloc.vec.Vec.val r = alloc.vec.Vec.val v ++ [x]) (offv : Nat)
    (hel : ∀ (j : Nat) (hj : j < (alloc.vec.Vec.val v).length),
      Rep W m le T (alloc.vec.Vec.val v)[j] (heapWords m (offv + j * le.size) le.size))
    (off : Nat) (hoff : off + ((alloc.vec.Vec.val v).length + 1) * le.size ≤ top m)
    (hidx : Rep W m le T x (heapWords m (off + (alloc.vec.Vec.val v).length * le.size) le.size))
    (hothers : ∀ j, j < (alloc.vec.Vec.val v).length →
      heapWords m (off + j * le.size) le.size = heapWords m (offv + j * le.size) le.size) :
    Rep W m (.slice le) (.adt (.builtin .vec) [T] []) r
      [UInt64.ofNat off, UInt64.ofNat ((alloc.vec.Vec.val v).length + 1)] := by
  rw [Rep_vec]
  refine ⟨off, by simp [hr], by simpa [hr] using hoff, fun j hj => ?_⟩
  have hj' : j < (alloc.vec.Vec.val v).length + 1 := by simpa [hr] using hj
  simp only [hr]
  rcases Nat.lt_or_ge j (alloc.vec.Vec.val v).length with hlt | hge
  · rw [List.getElem_append_left hlt, hothers j hlt]
    exact hel j hlt
  · obtain rfl : j = (alloc.vec.Vec.val v).length := by omega
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa using hidx

include hplat in
/-- The length of a slice fits a word -/
theorem slice_length_lt {X : Type} (s : Slice X) : (Slice.val s).length < 2 ^ 64 := by
  have h := s.property
  have hm : Usize.max = 2 ^ 64 - 1 := by
    rw [Usize.max_def]; simp [Usize.numBits, hplat]
  have : (Slice.val s).length ≤ Usize.max := h
  have : 0 < 2 ^ 64 := by decide
  omega

include hplat in
/-- `Array.from_slice`, applied to a slice: the slice when it has the length of the array,
the array otherwise -/
theorem Rep_from_slice (W : WEnv N) (m : L.Mem) (le : Layout) (n : Nat) (T : Ty N) (K : CArg)
    (hK : (K.denote W.consts).val = n) (arr : (Ty.array T K).denote W.env) (wa : List L.Word)
    (harr : Rep W m (.block le n) (.array T K) arr wa) (s : Slice (T.denote W.env)) (so slen : L.Word)
    (hs : Rep W m (.slice le) (.slice T) s [so, slen]) :
    Rep W m (.block le n) (.array T K) (Std.Array.from_slice arr s) (if slen = UInt64.ofNat n then [so] else wa) := by
  rw [Rep_slice] at hs
  obtain ⟨off, hws, htop, hel⟩ := hs
  simp only [List.cons.injEq, and_true] at hws
  obtain ⟨rfl, rfl⟩ := hws
  have hn64 : n < 2 ^ 64 := by
    have := (K.denote W.consts).hBounds
    rw [← hK]; simpa [UScalarTy.numBits, hplat] using this
  have hs64 := slice_length_lt hplat s
  by_cases hl : (Slice.val s).length = n
  · have hc : (Slice.val s).length = (K.denote W.consts).val := by rw [hl, hK]
    rw [if_pos (by rw [hl])]
    simp only [Std.Array.from_slice, hc, ↓reduceDIte]
    rw [Rep_block]
    refine ⟨off, rfl, by simp [Std.Array.from_val, hl], by rw [← hl]; exact htop, fun i hi => ?_⟩
    simp only [Std.Array.from_val] at hi ⊢
    exact hel i hi
  · have hc : ¬ (Slice.val s).length = (K.denote W.consts).val := by rw [hK]; exact hl
    have hw : UInt64.ofNat (Slice.val s).length ≠ UInt64.ofNat n := by
      intro h
      have := congrArg UInt64.toNat h
      rw [UInt64.toNat_ofNat_of_lt' hs64, UInt64.toNat_ofNat_of_lt' hn64] at this
      exact hl this
    simp only [Std.Array.from_slice, hc, ↓reduceDIte, hw, ↓reduceIte]
    exact harr

/-- A closure known up to `HEq`, applied -/
theorem apply_heq_fn {A A' B : Type} (hA : A = A') (f : A → B) (g : A' → B) (hf : HEq f g) (x : A) :
    f x = g (cast hA x) := by
  subst hA; cases hf; rfl

/-- The length of an array type, at the instance -/
theorem carg_val (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) (k : CArg) (n : Nat)
    (hn : n ≤ UScalar.cMax .Usize) (h : substCArg C k = .lit n hn) :
    (CArg.denote (W₀.instW R C).consts k).val = n := by
  show (CArg.denote (C.map (CArg.denote W₀.consts)) k).val = n
  rw [← CArg.denote_substCArg, h]
  simp [CArg.denote]

/-- Two descriptors with the same resolution denote the same type at the instance -/
theorem denote_eq_of_subst (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) {α α' : Ty N}
    (h : subst R C α = subst R C α') : α.denote (W₀.instW R C).env = α'.denote (W₀.instW R C).env :=
  (denote_subst W₀.env R C α).symm.trans ((congrArg (Ty.denote W₀.env) h).trans (denote_subst W₀.env R C α'))

/-! ### The fallible primitives: the runs which return -/

theorem array_index_ok {α : Type} {n : Usize} (v : Std.Array α n) (i : Usize) (r : α)
    (h : Std.Array.index_usize v i = .ok r) : ∃ hi : i.val < (Std.Array.val v).length, r = (Std.Array.val v)[i.val] := by
  unfold Std.Array.index_usize at h
  rw [Std.Array.getElem?_Usize_eq] at h
  split at h
  · exact absurd h fail_not_ok
  · rename_i x hx
    rw [Result.ok.injEq] at h
    subst h
    rw [List.getElem?_eq_some_iff] at hx
    obtain ⟨hi, hx⟩ := hx
    exact ⟨hi, hx.symm⟩

theorem slice_index_ok {α : Type} (v : Slice α) (i : Usize) (r : α)
    (h : Slice.index_usize v i = .ok r) : ∃ hi : i.val < (Slice.val v).length, r = (Slice.val v)[i.val] := by
  unfold Slice.index_usize at h
  rw [Slice.getElem?_Usize_eq] at h
  split at h
  · exact absurd h fail_not_ok
  · rename_i x hx
    rw [Result.ok.injEq] at h
    subst h
    rw [List.getElem?_eq_some_iff] at hx
    obtain ⟨hi, hx⟩ := hx
    exact ⟨hi, hx.symm⟩

theorem vec_index_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (r : α)
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok r) :
    ∃ hi : i.val < (alloc.vec.Vec.val v).length, r = (alloc.vec.Vec.val v)[i.val] :=
  slice_index_ok v.slice i r h

theorem array_update_ok {α : Type} {n : Usize} (v : Std.Array α n) (i : Usize) (x : α) (r : Std.Array α n)
    (h : Std.Array.update v i x = .ok r) : i.val < (Std.Array.val v).length ∧ r = Std.Array.set v i x := by
  unfold Std.Array.update at h
  rw [Std.Array.getElem?_Usize_eq] at h
  split at h
  · exact absurd h fail_not_ok
  · rename_i y hy
    rw [Result.ok.injEq] at h
    subst h
    rw [List.getElem?_eq_some_iff] at hy
    exact ⟨hy.1, rfl⟩

theorem slice_update_ok {α : Type} (v : Slice α) (i : Usize) (x : α) (r : Slice α)
    (h : Slice.update v i x = .ok r) : i.val < (Slice.val v).length ∧ r = Slice.set v i x := by
  unfold Slice.update at h
  split at h
  · exact absurd h fail_not_ok
  · rename_i y hy
    rw [Result.ok.injEq] at h
    subst h
    rw [List.getElem?_eq_some_iff] at hy
    exact ⟨hy.1, rfl⟩

theorem vec_push_ok {α : Type} (v : alloc.vec.Vec α) (x : α) (r : alloc.vec.Vec α)
    (h : alloc.vec.Vec.push v x = .ok r) : alloc.vec.Vec.val r = alloc.vec.Vec.val v ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · rw [Result.ok.injEq] at h
    subst h
    rw [alloc.vec.Vec.from_val, List.concat_eq_append]
  · exact absurd h fail_not_ok

theorem array_index_eq {α : Type} {n : Usize} (v : Std.Array α n) (i : Usize) (hi : i.val < (Std.Array.val v).length) :
    Std.Array.index_usize v i = .ok (Std.Array.val v)[i.val] := by
  unfold Std.Array.index_usize
  rw [Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem hi]

theorem array_index_fail {α : Type} {n : Usize} (v : Std.Array α n) (i : Usize)
    (hi : ¬ i.val < (Std.Array.val v).length) : Std.Array.index_usize v i = .fail .arrayOutOfBounds := by
  unfold Std.Array.index_usize
  rw [Std.Array.getElem?_Usize_eq, List.getElem?_eq_none (by omega)]

theorem slice_index_eq {α : Type} (v : Slice α) (i : Usize) (hi : i.val < (Slice.val v).length) :
    Slice.index_usize v i = .ok (Slice.val v)[i.val] := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi]

theorem slice_index_fail {α : Type} (v : Slice α) (i : Usize) (hi : ¬ i.val < (Slice.val v).length) :
    Slice.index_usize v i = .fail .arrayOutOfBounds := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq, List.getElem?_eq_none (by omega)]

/-- The borrow of an element of an array, which returns: the element and the setter -/
theorem array_borrow_ok {α : Type} {n : Usize} (v : Std.Array α n) (i : Usize) (r : α × (α → Std.Array α n))
    (h : Std.bind (Std.Array.index_usize v i) (fun x => Result.ok (x, Std.Array.set v i)) = .ok r) :
    ∃ hi : i.val < (Std.Array.val v).length, r = ((Std.Array.val v)[i.val], Std.Array.set v i) := by
  by_cases hi : i.val < (Std.Array.val v).length
  · rw [array_index_eq v i hi, bind_ok, Result.ok.injEq] at h
    exact ⟨hi, h.symm⟩
  · rw [array_index_fail v i hi, bind_fail] at h
    exact absurd h fail_not_ok

theorem slice_borrow_ok {α : Type} (v : Slice α) (i : Usize) (r : α × (α → Slice α))
    (h : Std.bind (Slice.index_usize v i) (fun x => Result.ok (x, Slice.set v i)) = .ok r) :
    ∃ hi : i.val < (Slice.val v).length, r = ((Slice.val v)[i.val], Slice.set v i) := by
  by_cases hi : i.val < (Slice.val v).length
  · rw [slice_index_eq v i hi, bind_ok, Result.ok.injEq] at h
    exact ⟨hi, h.symm⟩
  · rw [slice_index_fail v i hi, bind_fail] at h
    exact absurd h fail_not_ok

theorem vec_borrow_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (r : α × (α → alloc.vec.Vec α))
    (h : Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i)
      (fun x => Result.ok (x, alloc.vec.Vec.set v i)) = .ok r) :
    ∃ hi : i.val < (alloc.vec.Vec.val v).length, r = ((alloc.vec.Vec.val v)[i.val], alloc.vec.Vec.set v i) := by
  by_cases hi : i.val < (alloc.vec.Vec.val v).length
  · rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok (Slice.val v.slice)[i.val] from
      slice_index_eq v.slice i hi, bind_ok, Result.ok.injEq] at h
    exact ⟨hi, h.symm⟩
  · rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .fail .arrayOutOfBounds from
      slice_index_fail v.slice i hi, bind_fail] at h
    exact absurd h fail_not_ok

theorem heq_array_borrow {X X' : Type} {n n' : Usize} (hX : X = X') (hn : n = n') (v : Std.Array X n)
    (v' : Std.Array X' n') (hv : HEq v v') (i : Usize) :
    HEq (Std.bind (Std.Array.index_usize v i) (fun x => Result.ok (x, Std.Array.set v i)))
      (Std.bind (Std.Array.index_usize v' i) (fun x => Result.ok (x, Std.Array.set v' i))) := by
  subst hX hn; cases hv; rfl

theorem heq_slice_borrow {X X' : Type} (hX : X = X') (v : Slice X) (v' : Slice X') (hv : HEq v v') (i : Usize) :
    HEq (Std.bind (Slice.index_usize v i) (fun x => Result.ok (x, Slice.set v i)))
      (Std.bind (Slice.index_usize v' i) (fun x => Result.ok (x, Slice.set v' i))) := by
  subst hX; cases hv; rfl

theorem heq_vec_borrow {X X' : Type} (hX : X = X') (v : alloc.vec.Vec X) (v' : alloc.vec.Vec X') (hv : HEq v v')
    (i : Usize) :
    HEq (Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice X) v i)
        (fun x => Result.ok (x, alloc.vec.Vec.set v i)))
      (Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice X') v' i)
        (fun x => Result.ok (x, alloc.vec.Vec.set v' i))) := by
  subst hX; cases hv; rfl

theorem heq_to_slice_mut {X X' : Type} {n n' : Usize} (hX : X = X') (hn : n = n') (v : Std.Array X n)
    (v' : Std.Array X' n') (hv : HEq v v') :
    HEq (Result.ok (Std.Array.to_slice v, Std.Array.from_slice v) : Result (Slice X × (Slice X → Std.Array X n)))
      (Result.ok (Std.Array.to_slice v', Std.Array.from_slice v') :
        Result (Slice X' × (Slice X' → Std.Array X' n'))) := by
  subst hX hn; cases hv; rfl

/-- A result at two equal types, the same run -/
theorem ok_heq {X Y : Type} (hXY : X = Y) (a : Result X) (b : Result Y) (hab : HEq a b) (x : X) (ha : a = .ok x) :
    b = .ok (cast hXY x) := by
  subst hXY; cases hab; exact ha

theorem heq_array_index {X X' : Type} {n n' : Usize} (hX : X = X') (hn : n = n') (v : Std.Array X n)
    (v' : Std.Array X' n') (hv : HEq v v') (i : Usize) :
    HEq (Std.Array.index_usize v i) (Std.Array.index_usize v' i) := by subst hX hn; cases hv; rfl

theorem heq_slice_index {X X' : Type} (hX : X = X') (v : Slice X) (v' : Slice X') (hv : HEq v v') (i : Usize) :
    HEq (Slice.index_usize v i) (Slice.index_usize v' i) := by subst hX; cases hv; rfl

theorem heq_vec_index {X X' : Type} (hX : X = X') (v : alloc.vec.Vec X) (v' : alloc.vec.Vec X') (hv : HEq v v')
    (i : Usize) :
    HEq (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice X) v i)
      (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice X') v' i) := by subst hX; cases hv; rfl

theorem heq_array_update {X X' : Type} {n n' : Usize} (hX : X = X') (hn : n = n') (v : Std.Array X n)
    (v' : Std.Array X' n') (hv : HEq v v') (i : Usize) (x : X) (x' : X') (hx : HEq x x') :
    HEq (Std.Array.update v i x) (Std.Array.update v' i x') := by subst hX hn; cases hv; cases hx; rfl

theorem heq_slice_update {X X' : Type} (hX : X = X') (v : Slice X) (v' : Slice X') (hv : HEq v v') (i : Usize)
    (x : X) (x' : X') (hx : HEq x x') : HEq (Slice.update v i x) (Slice.update v' i x') := by
  subst hX; cases hv; cases hx; rfl

theorem heq_vec_push {X X' : Type} (hX : X = X') (v : alloc.vec.Vec X) (v' : alloc.vec.Vec X') (hv : HEq v v')
    (x : X) (x' : X') (hx : HEq x x') : HEq (alloc.vec.Vec.push v x) (alloc.vec.Vec.push v' x') := by
  subst hX; cases hv; cases hx; rfl

/-! ### The iterators of ranges -/

theorem usize_le_max (x : Usize) : x.val ≤ UScalar.max .Usize := by
  have := x.hBounds; rw [UScalar.max_def]; omega

/-- `Range::next` on `usize`: the start and the advanced range when the range is not empty -/
theorem range_next_ok (r : core.ops.range.Range Usize) (o : Option Usize) (r' : core.ops.range.Range Usize)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize r = .ok (o, r')) :
    (r.start.val < r.end.val ∧ o = some r.start ∧ r'.start.val = r.start.val + 1 ∧ r'.end = r.end) ∨
    (¬ r.start.val < r.end.val ∧ o = none ∧ r' = r) := by
  unfold core.iter.range.IteratorRange.next at h
  rw [show core.iter.range.StepUsize.partialOrdInst.lt r.start r.end = .ok (decide (r.start < r.end)) from rfl,
    bind_ok] at h
  split at h
  · rename_i hlt
    have hlt' : r.start.val < r.end.val := by simpa using hlt
    rw [show core.iter.range.StepUsize.cloneInst.clone r.start = .ok r.start from rfl, bind_ok] at h
    simp only [core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked] at h
    split at h
    · simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine Or.inl ⟨hlt', rfl, ?_, rfl⟩
      simp [UScalar.ofNatCore_val_eq]
    · rename_i hle
      exfalso; apply hle; have := usize_le_max r.end; simp; omega
  · rename_i hlt
    rw [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inr ⟨by simpa using hlt, rfl, rfl⟩

omit [TypeNames N] [Repr N] [DecidableEq N] in
theorem uscalar_le_max {ty : UScalarTy} (x : UScalar ty) : x.val ≤ UScalar.max ty := by
  have := x.hBounds; rw [UScalar.max_def]; omega

omit [TypeNames N] [Repr N] [DecidableEq N] in
/-- `Range::next` at a `Step` instance of an unsigned type (`UScalarStep`): the start and the
advanced range when the range is not empty -/
theorem range_next_step_ok {ty : UScalarTy} (cl : core.clone.Clone (UScalar ty))
    (po : core.cmp.PartialOrd (UScalar ty) (UScalar ty))
    (hlt : ∀ x y, po.lt x y = .ok (decide (x < y))) (hcl : ∀ x, cl.clone x = .ok x)
    (r : core.ops.range.Range (UScalar ty)) (o : Option (UScalar ty)) (r' : core.ops.range.Range (UScalar ty))
    (h : core.iter.range.IteratorRange.next (core.iter.range.UScalarStep ty cl po) r = .ok (o, r')) :
    (r.start.val < r.end.val ∧ o = some r.start ∧ r'.start.val = r.start.val + 1 ∧ r'.end = r.end) ∨
    (¬ r.start.val < r.end.val ∧ o = none ∧ r' = r) := by
  unfold core.iter.range.IteratorRange.next at h
  rw [show (core.iter.range.UScalarStep ty cl po).partialOrdInst.lt r.start r.end =
    .ok (decide (r.start < r.end)) from hlt _ _, bind_ok] at h
  split at h
  · rename_i hlt'
    have hlt'' : r.start.val < r.end.val := by simpa using hlt'
    rw [show (core.iter.range.UScalarStep ty cl po).cloneInst.clone r.start = .ok r.start from hcl _,
      bind_ok] at h
    simp only [core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked] at h
    split at h
    · simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine Or.inl ⟨hlt'', rfl, ?_, rfl⟩
      simp [UScalar.ofNatCore_val_eq]
    · rename_i hle
      exfalso; apply hle; have := uscalar_le_max r.end; simp; omega
  · rename_i hlt'
    rw [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inr ⟨by simpa using hlt', rfl, rfl⟩

omit [TypeNames N] [Repr N] [DecidableEq N] in
/-- `Range::next` at an unsigned type -/
theorem range_next_u_ok (ty : UScalarTy) (r : core.ops.range.Range (UScalar ty)) (o : Option (UScalar ty))
    (r' : core.ops.range.Range (UScalar ty))
    (h : core.iter.range.IteratorRange.next (stepOfU ty) r = .ok (o, r')) :
    (r.start.val < r.end.val ∧ o = some r.start ∧ r'.start.val = r.start.val + 1 ∧ r'.end = r.end) ∨
    (¬ r.start.val < r.end.val ∧ o = none ∧ r' = r) := by
  cases ty <;> exact range_next_step_ok _ _ (fun _ _ => rfl) (fun _ => rfl) r o r' h

/-- `Rev<Range>::next` on `usize`: the end minus one and the shrunk range when the range is
not empty -/
theorem rev_next_ok (r : core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) (o : Option Usize)
    (r' : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (h : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) r = .ok (o, r')) :
    (r.iter.start.val < r.iter.end.val ∧ o = some r'.iter.end ∧ r'.iter.start = r.iter.start ∧
      r'.iter.end.val = r.iter.end.val - 1) ∨
    (¬ r.iter.start.val < r.iter.end.val ∧ o = none ∧ r' = r) := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next at h
  simp only [core.ops.range.Range.Insts.DoubleEndedIterator,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back] at h
  rw [show core.iter.range.StepUsize.partialOrdInst.lt r.iter.start r.iter.end =
    .ok (decide (r.iter.start < r.iter.end)) from rfl, bind_ok] at h
  split at h
  · rename_i hlt
    have hlt' : r.iter.start.val < r.iter.end.val := by simpa using hlt
    simp only [core.iter.range.UScalarStep, core.iter.range.UScalarStep.backward_checked] at h
    split at h
    · simp only [bind_ok, uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine Or.inl ⟨hlt', rfl, rfl, ?_⟩
      simp [UScalar.ofNatCore_val_eq]
    · rename_i hle
      exfalso; apply hle; simp; omega
  · rename_i hlt
    simp only [bind_ok, uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inr ⟨by simpa using hlt, rfl, rfl⟩

/-- Skipping `n` elements of a range of `usize`: the start moves by `n`, at most to the end -/
theorem skipN_range (n : Nat) : ∀ (r r' : core.ops.range.Range Usize), r.start.val ≤ r.end.val →
    core.iter.adapters.step_by.skipN (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) r n = .ok r' →
    r'.start.val = min (r.start.val + n) r.end.val ∧ r'.end = r.end := by
  induction n with
  | zero =>
    intro r r' hle h
    simp only [core.iter.adapters.step_by.skipN, Result.ok.injEq] at h
    subst h; exact ⟨by omega, rfl⟩
  | succ n ih =>
    intro r r' hle h
    simp only [core.iter.adapters.step_by.skipN] at h
    obtain ⟨⟨o, r₁⟩, hnx, hk⟩ := bind_ok_inv h
    rcases range_next_ok r o r₁ hnx with ⟨hlt, rfl, hs, he⟩ | ⟨hlt, rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := ih r₁ r' (by rw [hs, he]; omega) hk
      rw [h1, h2, hs, he]; exact ⟨by omega, rfl⟩
    · obtain rfl : r₁ = r' := by simpa [uncurry] using hk
      exact ⟨by omega, rfl⟩


/-- `StepBy<Range>::next` on `usize`: the start, then the start moved past the step, at most
to the end, when the range is not empty -/
theorem stepBy_next_ok (x : core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize)) (o : Option Usize)
    (x' : core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize))
    (h : core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) x = .ok (o, x')) :
    (x.iter.start.val < x.iter.end.val ∧ o = some x.iter.start ∧
      x'.iter.start.val = min (x.iter.start.val + 1 + (x.step_by.val - 1)) x.iter.end.val ∧
      x'.iter.end = x.iter.end ∧ x'.step_by = x.step_by) ∨
    (¬ x.iter.start.val < x.iter.end.val ∧ o = none ∧ x' = x) := by
  unfold core.iter.adapters.step_by.IteratorStepBy.next at h
  obtain ⟨⟨o₁, r₁⟩, hnx, hk⟩ := bind_ok_inv h
  rcases range_next_ok x.iter o₁ r₁ hnx with ⟨hlt, rfl, hs, he⟩ | ⟨hlt, rfl, rfl⟩
  · simp only [uncurry] at hk
    obtain ⟨r₂, hskip, hk⟩ := bind_ok_inv hk
    simp only [Result.ok.injEq, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    obtain ⟨h1, h2⟩ := skipN_range _ r₁ r₂ (by rw [hs, he]; omega) hskip
    refine Or.inl ⟨hlt, rfl, ?_, ?_, rfl⟩
    · rw [h1, hs, he]
    · rw [h2, he]
  · simp only [uncurry, Result.ok.injEq, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    exact Or.inr ⟨hlt, rfl, rfl⟩
/-- `step_by` on a range of `usize`: the range and the step (the zero step fails) -/
theorem step_by_ok (r : core.ops.range.Range Usize) (k : Usize)
    (x : core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize))
    (h : core.iter.traits.iterator.Iterator.step_by.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) r k = .ok x) : x = ⟨r, k⟩ := by
  unfold core.iter.traits.iterator.Iterator.step_by.trait_default core.iter.traits.iterator.Iterator.step_by.default at h
  split at h
  · simp at h
  · simpa using h.symm

/-- The branch-free minimum of two words (`minE`) -/
theorem minW_eq (a b : L.Word) :
    b ^^^ ((a ^^^ b) &&& (UInt64.ofNat 0 - L.Cmp.evalW .ult a b)) = if a < b then a else b := by
  simp only [L.Cmp.evalW, L.Cmp.eval, decide_eq_true_eq]
  split
  · rw [show UInt64.ofNat 0 - 1 = -1 from rfl, UInt64.and_neg_one, ← UInt64.xor_assoc, UInt64.xor_comm b a,
      UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
  · rw [show UInt64.ofNat 0 - 0 = 0 from rfl, UInt64.and_zero, UInt64.xor_zero]

/-- The value of `stepStart`: the start of the model, past the element and the `k - 1`
skipped, at most the end -/
theorem pval_stepStart (loc : L.Locals) (s e k : L.Expr) (h : (pval loc s).toNat < (pval loc e).toNat) :
    pval loc (stepStart s e k) =
      UInt64.ofNat (min ((pval loc s).toNat + 1 + ((pval loc k).toNat - 1)) (pval loc e).toNat) := by
  simp only [stepStart, minE, pval, L.BinOp.eval, word]
  generalize pval loc s = S at *
  generalize pval loc e = E at *
  generalize pval loc k = K
  rw [minW_eq]
  have hE := E.toNat_lt
  have h1 : (UInt64.ofNat 1).toNat = 1 := rfl
  have hS1 : (S + UInt64.ofNat 1).toNat = S.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  have hD : (K - L.Cmp.evalW .ult (UInt64.ofNat 0) K).toNat = K.toNat - 1 := by
    simp only [L.Cmp.evalW, L.Cmp.eval, decide_eq_true_eq]
    split
    · rename_i hk
      rw [UInt64.lt_iff_toNat_lt] at hk
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp at hk ⊢; omega)]
      rfl
    · rename_i hk
      rw [UInt64.lt_iff_toNat_lt] at hk
      have : K.toNat = 0 := by simpa using hk
      rw [show (K - 0) = K from UInt64.sub_zero K, this]
  have hR : (E - (S + UInt64.ofNat 1)).toNat = E.toNat - (S.toNat + 1) := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hS1]; omega), hS1]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
  split
  · rename_i hlt
    rw [UInt64.lt_iff_toNat_lt, hD, hR] at hlt
    rw [UInt64.toNat_add, hS1, hD, Nat.mod_eq_of_lt (by omega)]
    omega
  · rename_i hlt
    rw [UInt64.lt_iff_toNat_lt, hD, hR] at hlt
    rw [UInt64.toNat_add, hS1, hR, Nat.mod_eq_of_lt (by omega)]
    omega


omit [Repr N] [DecidableEq N] in
/-- Alternatives computed by a function of the variant and its fields -/
def Alts.ofFun (ρ : TyEnv) {τ : Type} : (vs : List (List (Ty N))) →
    ((v : Nat) → v < vs.length → HList (Tys.denote ρ (vs.getD v [])) → τ) → Alts (vs.map (Tys.denote ρ)) τ
  | [], _ => ()
  | Δ :: vs, g => (HList.curry (Tys.denote ρ Δ) (g 0 (Nat.succ_pos _)),
      Alts.ofFun ρ vs (fun v hv fs => g (v + 1) (Nat.succ_lt_succ hv) fs))

omit [Repr N] [DecidableEq N] in
theorem getV_ofFun (ρ : TyEnv) {τ : Type} : ∀ (vs : List (List (Ty N)))
    (g : (v : Nat) → v < vs.length → HList (Tys.denote ρ (vs.getD v [])) → τ) (v : Nat) (hv : v < vs.length)
    (fs : HList (Tys.denote ρ (vs.getD v []))), Fn.apply (Alts.getV ρ vs v hv (Alts.ofFun ρ vs g)) fs = g v hv fs
  | _ :: _, _, 0, _, fs => Fn.apply_curry _ _ fs
  | _ :: vs, g, v + 1, hv, fs => getV_ofFun ρ vs _ v (Nat.lt_of_succ_lt_succ hv) fs

omit [Repr N] [DecidableEq N] in
/-- A value has one canonical form: its variant and its fields -/
theorem Canon_unique (T : TypeRef N) (ρ : TyEnv) (x : TypeRef.denote T ρ) {v v' : Nat}
    {hv : v < (TypeRef.variants T).length} {hv' : v' < (TypeRef.variants T).length}
    {fs : HList (Tys.denote ρ ((TypeRef.variants T).getD v []))}
    {fs' : HList (Tys.denote ρ ((TypeRef.variants T).getD v' []))}
    (h : Canon T ρ x v hv fs) (h' : Canon T ρ x v' hv' fs') : v = v' ∧ HEq fs fs' := by
  obtain ⟨hs, he⟩ := h
  obtain ⟨hs', he'⟩ := h'
  have e1 := he (Alts.ofFun ρ (TypeRef.variants T) (τ := Prop) (fun k _ fk => k = v ∧ HEq fk fs))
  have e2 := he' (Alts.ofFun ρ (TypeRef.variants T) (τ := Prop) (fun k _ fk => k = v ∧ HEq fk fs))
  rw [getV_ofFun] at e1 e2
  have : v' = v ∧ HEq fs' fs := (e1.symm.trans e2) ▸ ⟨rfl, HEq.rfl⟩
  exact ⟨this.1.symm, this.2.symm⟩

/-- A field `var 0` of a builtin type at a scalar argument -/
theorem Rep_inst_scalar (W : WEnv N) (vs : List (List Layout)) (hvs : sizeOf Layout.word < sizeOf vs)
    (ty : ScalarTy) (m : L.Mem) (x : ty.denote) (ws : List L.Word) :
    Rep (W.inst [.scalar ty] [] (fun l' t m' y ws' =>
      if _ : sizeOf l' < sizeOf vs then Rep W m' l' t y ws' else False)) m .word (.var 0) x ws ↔
      ws = [scalarWord ty x] := by
  rw [Rep_var]
  show (if _ : sizeOf Layout.word < sizeOf vs then Rep W m .word (.scalar ty) x ws else False) ↔ _
  rw [dif_pos hvs, Rep_scalar]

include hplat in
/-- A range of `usize`: its bounds -/
theorem Rep_range_usize (W : WEnv N) (m : L.Mem) (r : core.ops.range.Range Usize) (ws : List L.Word) :
    Rep W m (.adt false [[.word, .word]]) (.adt (.builtin .range) [.scalar (.u .Usize)] []) r ws ↔
      ws = [UInt64.ofNat r.start.val, UInt64.ofNat r.end.val] := by
  have hv0 : 0 < (TypeRef.variants (N := N) (.builtin .range)).length := by show 0 < 1; decide
  have hcan : Canon (N := N) (.builtin .range) (Ty.argEnv (N := N) W.env [.scalar (.u .Usize)] []) r 0 hv0
      (HList.cons r.start (HList.cons r.end HList.nil)) :=
    by
    have h := Canon_ctor (N := N) (.builtin .range) 0 (Ty.argEnv (N := N) W.env [.scalar (.u .Usize)] []) hv0 (HList.cons r.start (HList.cons r.end HList.nil))
    have e : Fn.apply (CtorFn.ctor (N := N) (T := .builtin .range) (v := 0) (Ty.argEnv (N := N) W.env [.scalar (.u .Usize)] [])) (HList.cons r.start (HList.cons r.end HList.nil)) = r := rfl
    rw [e] at h
    exact h
  have hvs : sizeOf Layout.word < sizeOf [[Layout.word, Layout.word]] := by decide
  rw [Rep_adt]
  constructor
  · rintro ⟨v, hv, fs, wf, hc, hf, rfl⟩
    obtain ⟨rfl, hfs⟩ := Canon_unique _ _ _ hc hcan
    obtain rfl := eq_of_heq hfs
    obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := Eq.mp (RepFields_cons (N := N) _ m wf .word [.word] (.var 0) [.var 0] _ _) hf
    obtain ⟨w₃, w₄, h₃, h₄, rfl⟩ := Eq.mp (RepFields_cons (N := N) _ m w₂ .word [] (.var 0) [] _ _) h₂
    rw [RepFields_nil] at h₄
    subst h₄
    rw [Rep_inst_scalar W _ hvs] at h₁ h₃
    subst h₁ h₃
    simp [zeros, scalarWord_usize hplat]
  · intro h
    subst h
    refine ⟨0, hv0, _, [UInt64.ofNat r.start.val, UInt64.ofNat r.end.val], hcan, ?_, by simp [zeros]⟩
    refine Eq.mpr (RepFields_cons (N := N) _ m _ .word [.word] (.var 0) [.var 0] _ _)
      ⟨[UInt64.ofNat r.start.val], [UInt64.ofNat r.end.val], ?_, ?_, rfl⟩
    · rw [Rep_inst_scalar W _ hvs, scalarWord_usize hplat]
    · refine Eq.mpr (RepFields_cons (N := N) _ m _ .word [] (.var 0) [] _ _) ⟨[UInt64.ofNat r.end.val], [], ?_, ?_, rfl⟩
      · rw [Rep_inst_scalar W _ hvs, scalarWord_usize hplat]
      · rw [RepFields_nil]

include hplat in
/-- An optional `usize`: its tag, then its value or zero -/
theorem Rep_option_usize (W : WEnv N) (m : L.Mem) (o : Option Usize) (ws : List L.Word) :
    Rep W m (.adt true [[], [.word]]) (.adt (.builtin .option) [.scalar (.u .Usize)] []) o ws ↔
      ws = (match o with | none => [0, 0] | some x => [1, UInt64.ofNat x.val]) := by
  have hvs : sizeOf Layout.word < sizeOf [([] : List Layout), [Layout.word]] := by decide
  rw [Rep_adt]
  cases o with
  | none =>
    have hv0 : 0 < (TypeRef.variants (N := N) (.builtin .option)).length := by show 0 < 2; decide
    have hcan : Canon (N := N) (.builtin .option) (Ty.argEnv (N := N) W.env [.scalar (.u .Usize)] []) none 0 hv0
        HList.nil := by
      have h := Canon_ctor (N := N) (.builtin .option) 0 (Ty.argEnv (N := N) W.env [.scalar (.u .Usize)] []) hv0 (HList.nil)
      have e : Fn.apply (CtorFn.ctor (N := N) (T := .builtin .option) (v := 0) (Ty.argEnv (N := N) W.env [.scalar (.u .Usize)] [])) (HList.nil) = none := rfl
      rw [e] at h
      exact h
    constructor
    · rintro ⟨v, hv, fs, wf, hc, hf, rfl⟩
      obtain ⟨rfl, hfs⟩ := Canon_unique _ _ _ hc hcan
      have hwf : wf = [] := Eq.mp (RepFields_nil (N := N) _ m wf _) hf
      subst hwf
      rfl
    · intro h
      subst h
      exact ⟨0, hv0, HList.nil, [], hcan, Eq.mpr (RepFields_nil (N := N) _ m [] _) rfl, rfl⟩
  | some x =>
    have hv1 : 1 < (TypeRef.variants (N := N) (.builtin .option)).length := by show 1 < 2; decide
    have hcan : Canon (N := N) (.builtin .option) (Ty.argEnv (N := N) W.env [.scalar (.u .Usize)] []) (some x) 1 hv1
        (HList.cons x HList.nil) := by
      have h := Canon_ctor (N := N) (.builtin .option) 1 (Ty.argEnv (N := N) W.env [.scalar (.u .Usize)] []) hv1 (HList.cons x HList.nil)
      have e : Fn.apply (CtorFn.ctor (N := N) (T := .builtin .option) (v := 1) (Ty.argEnv (N := N) W.env [.scalar (.u .Usize)] [])) (HList.cons x HList.nil) = some x := rfl
      rw [e] at h
      exact h
    constructor
    · rintro ⟨v, hv, fs, wf, hc, hf, rfl⟩
      obtain ⟨rfl, hfs⟩ := Canon_unique _ _ _ hc hcan
      obtain rfl := eq_of_heq hfs
      obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := Eq.mp (RepFields_cons (N := N) _ m wf .word [] (.var 0) [] _ _) hf
      rw [RepFields_nil] at h₂
      subst h₂
      rw [Rep_inst_scalar W _ hvs] at h₁
      subst h₁
      simp [zeros, scalarWord_usize hplat]
    · intro h
      subst h
      refine ⟨1, hv1, _, [UInt64.ofNat x.val], hcan, ?_, by simp [zeros]⟩
      refine Eq.mpr (RepFields_cons (N := N) _ m _ .word [] (.var 0) [] _ _) ⟨[UInt64.ofNat x.val], [], ?_, ?_, rfl⟩
      · rw [Rep_inst_scalar W _ hvs, scalarWord_usize hplat]
      · rw [RepFields_nil]

/-- A range of an unsigned type of a word: its bounds -/
theorem Rep_range_u (ty : UScalarTy) (W : WEnv N) (m : L.Mem) (r : core.ops.range.Range (UScalar ty)) (ws : List L.Word) :
    Rep W m (.adt false [[.word, .word]]) (.adt (.builtin .range) [.scalar (.u ty)] []) r ws ↔
      ws = [UInt64.ofNat r.start.val, UInt64.ofNat r.end.val] := by
  have hv0 : 0 < (TypeRef.variants (N := N) (.builtin .range)).length := by show 0 < 1; decide
  have hcan : Canon (N := N) (.builtin .range) (Ty.argEnv (N := N) W.env [.scalar (.u ty)] []) r 0 hv0
      (HList.cons r.start (HList.cons r.end HList.nil)) :=
    by
    have h := Canon_ctor (N := N) (.builtin .range) 0 (Ty.argEnv (N := N) W.env [.scalar (.u ty)] []) hv0 (HList.cons r.start (HList.cons r.end HList.nil))
    have e : Fn.apply (CtorFn.ctor (N := N) (T := .builtin .range) (v := 0) (Ty.argEnv (N := N) W.env [.scalar (.u ty)] [])) (HList.cons r.start (HList.cons r.end HList.nil)) = r := rfl
    rw [e] at h
    exact h
  have hvs : sizeOf Layout.word < sizeOf [[Layout.word, Layout.word]] := by decide
  rw [Rep_adt]
  constructor
  · rintro ⟨v, hv, fs, wf, hc, hf, rfl⟩
    obtain ⟨rfl, hfs⟩ := Canon_unique _ _ _ hc hcan
    obtain rfl := eq_of_heq hfs
    obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := Eq.mp (RepFields_cons (N := N) _ m wf .word [.word] (.var 0) [.var 0] _ _) hf
    obtain ⟨w₃, w₄, h₃, h₄, rfl⟩ := Eq.mp (RepFields_cons (N := N) _ m w₂ .word [] (.var 0) [] _ _) h₂
    rw [RepFields_nil] at h₄
    subst h₄
    rw [Rep_inst_scalar W _ hvs] at h₁ h₃
    subst h₁ h₃
    simp [zeros, scalarWord_u ty]
  · intro h
    subst h
    refine ⟨0, hv0, _, [UInt64.ofNat r.start.val, UInt64.ofNat r.end.val], hcan, ?_, by simp [zeros]⟩
    refine Eq.mpr (RepFields_cons (N := N) _ m _ .word [.word] (.var 0) [.var 0] _ _)
      ⟨[UInt64.ofNat r.start.val], [UInt64.ofNat r.end.val], ?_, ?_, rfl⟩
    · rw [Rep_inst_scalar W _ hvs, scalarWord_u ty]
    · refine Eq.mpr (RepFields_cons (N := N) _ m _ .word [] (.var 0) [] _ _) ⟨[UInt64.ofNat r.end.val], [], ?_, ?_, rfl⟩
      · rw [Rep_inst_scalar W _ hvs, scalarWord_u ty]
      · rw [RepFields_nil]

/-- An optional unsigned scalar of a word: its tag, then its value or zero -/
theorem Rep_option_u (ty : UScalarTy) (W : WEnv N) (m : L.Mem) (o : Option (UScalar ty)) (ws : List L.Word) :
    Rep W m (.adt true [[], [.word]]) (.adt (.builtin .option) [.scalar (.u ty)] []) o ws ↔
      ws = (match o with | none => [0, 0] | some x => [1, UInt64.ofNat x.val]) := by
  have hvs : sizeOf Layout.word < sizeOf [([] : List Layout), [Layout.word]] := by decide
  rw [Rep_adt]
  cases o with
  | none =>
    have hv0 : 0 < (TypeRef.variants (N := N) (.builtin .option)).length := by show 0 < 2; decide
    have hcan : Canon (N := N) (.builtin .option) (Ty.argEnv (N := N) W.env [.scalar (.u ty)] []) none 0 hv0
        HList.nil := by
      have h := Canon_ctor (N := N) (.builtin .option) 0 (Ty.argEnv (N := N) W.env [.scalar (.u ty)] []) hv0 (HList.nil)
      have e : Fn.apply (CtorFn.ctor (N := N) (T := .builtin .option) (v := 0) (Ty.argEnv (N := N) W.env [.scalar (.u ty)] [])) (HList.nil) = none := rfl
      rw [e] at h
      exact h
    constructor
    · rintro ⟨v, hv, fs, wf, hc, hf, rfl⟩
      obtain ⟨rfl, hfs⟩ := Canon_unique _ _ _ hc hcan
      have hwf : wf = [] := Eq.mp (RepFields_nil (N := N) _ m wf _) hf
      subst hwf
      rfl
    · intro h
      subst h
      exact ⟨0, hv0, HList.nil, [], hcan, Eq.mpr (RepFields_nil (N := N) _ m [] _) rfl, rfl⟩
  | some x =>
    have hv1 : 1 < (TypeRef.variants (N := N) (.builtin .option)).length := by show 1 < 2; decide
    have hcan : Canon (N := N) (.builtin .option) (Ty.argEnv (N := N) W.env [.scalar (.u ty)] []) (some x) 1 hv1
        (HList.cons x HList.nil) := by
      have h := Canon_ctor (N := N) (.builtin .option) 1 (Ty.argEnv (N := N) W.env [.scalar (.u ty)] []) hv1 (HList.cons x HList.nil)
      have e : Fn.apply (CtorFn.ctor (N := N) (T := .builtin .option) (v := 1) (Ty.argEnv (N := N) W.env [.scalar (.u ty)] [])) (HList.cons x HList.nil) = some x := rfl
      rw [e] at h
      exact h
    constructor
    · rintro ⟨v, hv, fs, wf, hc, hf, rfl⟩
      obtain ⟨rfl, hfs⟩ := Canon_unique _ _ _ hc hcan
      obtain rfl := eq_of_heq hfs
      obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := Eq.mp (RepFields_cons (N := N) _ m wf .word [] (.var 0) [] _ _) hf
      rw [RepFields_nil] at h₂
      subst h₂
      rw [Rep_inst_scalar W _ hvs] at h₁
      subst h₁
      simp [zeros, scalarWord_u ty]
    · intro h
      subst h
      refine ⟨1, hv1, _, [UInt64.ofNat x.val], hcan, ?_, by simp [zeros]⟩
      refine Eq.mpr (RepFields_cons (N := N) _ m _ .word [] (.var 0) [] _ _) ⟨[UInt64.ofNat x.val], [], ?_, ?_, rfl⟩
      · rw [Rep_inst_scalar W _ hvs, scalarWord_u ty]
      · rw [RepFields_nil]

include hplat in
/-- A reversed range of `usize`: the bounds of the range -/
theorem Rep_rev_range_usize (W : WEnv N) (m : L.Mem) (r : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (ws : List L.Word) :
    Rep W m (.adt false [[.adt false [[.word, .word]]]])
      (.adt (.builtin .rev) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []) r ws ↔
      ws = [UInt64.ofNat r.iter.start.val, UInt64.ofNat r.iter.end.val] := by
  have hv0 : 0 < (TypeRef.variants (N := N) (.builtin .rev)).length := by show 0 < 1; decide
  have hcan : Canon (N := N) (.builtin .rev)
      (Ty.argEnv (N := N) W.env [.adt (.builtin .range) [.scalar (.u .Usize)] []] []) r 0 hv0 (HList.cons r.iter HList.nil) :=
    by
    have h := Canon_ctor (N := N) (.builtin .rev) 0 (Ty.argEnv (N := N) W.env [.adt (.builtin .range) [.scalar (.u .Usize)] []] []) hv0 (HList.cons r.iter HList.nil)
    have e : Fn.apply (CtorFn.ctor (N := N) (T := .builtin .rev) (v := 0) (Ty.argEnv (N := N) W.env [.adt (.builtin .range) [.scalar (.u .Usize)] []] [])) (HList.cons r.iter HList.nil) = r := rfl
    rw [e] at h
    exact h
  have hvs : sizeOf (Layout.adt false [[Layout.word, Layout.word]]) <
      sizeOf [[Layout.adt false [[Layout.word, Layout.word]]]] := by decide
  have hfield : ∀ (y : core.ops.range.Range Usize) (w : List L.Word),
      Rep (W.inst [.adt (.builtin .range) [.scalar (.u .Usize)] []] [] (fun l' t m' y ws' =>
        if _ : sizeOf l' < sizeOf [[Layout.adt false [[Layout.word, Layout.word]]]] then Rep W m' l' t y ws'
        else False)) m (.adt false [[.word, .word]]) (.var 0) y w ↔
        w = [UInt64.ofNat y.start.val, UInt64.ofNat y.end.val] := by
    intro y w
    rw [Rep_var]
    show (if _ : sizeOf (Layout.adt false [[Layout.word, Layout.word]]) <
      sizeOf [[Layout.adt false [[Layout.word, Layout.word]]]] then
        Rep W m (.adt false [[.word, .word]]) (.adt (.builtin .range) [.scalar (.u .Usize)] []) y w else False) ↔ _
    rw [dif_pos hvs, Rep_range_usize hplat]
  rw [Rep_adt]
  constructor
  · rintro ⟨v, hv, fs, wf, hc, hf, rfl⟩
    obtain ⟨rfl, hfs⟩ := Canon_unique _ _ _ hc hcan
    obtain rfl := eq_of_heq hfs
    obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := Eq.mp (RepFields_cons (N := N) _ m wf (.adt false [[.word, .word]]) [] (.var 0) [] _ _) hf
    rw [RepFields_nil] at h₂
    subst h₂
    rw [hfield] at h₁
    subst h₁
    simp [zeros]
  · intro h
    subst h
    refine ⟨0, hv0, _, [UInt64.ofNat r.iter.start.val, UInt64.ofNat r.iter.end.val], hcan, ?_, by simp [zeros]⟩
    refine Eq.mpr (RepFields_cons (N := N) _ m _ (.adt false [[.word, .word]]) [] (.var 0) [] _ _)
      ⟨[UInt64.ofNat r.iter.start.val, UInt64.ofNat r.iter.end.val], [], (hfield _ _).mpr rfl, ?_, rfl⟩
    rw [RepFields_nil]

include hplat in
/-- A `StepBy<Range<usize>>`: the bounds of the range, then the step -/
theorem Rep_stepBy_range_usize (W : WEnv N) (m : L.Mem)
    (r : core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize)) (ws : List L.Word) :
    Rep W m (.adt false [[.adt false [[.word, .word]], .word]])
      (.adt (.builtin .stepBy) [.adt (.builtin .range) [.scalar (.u .Usize)] []] []) r ws ↔
      ws = [UInt64.ofNat r.iter.start.val, UInt64.ofNat r.iter.end.val, UInt64.ofNat r.step_by.val] := by
  have hv0 : 0 < (TypeRef.variants (N := N) (.builtin .stepBy)).length := by show 0 < 1; decide
  have hcan : Canon (N := N) (.builtin .stepBy)
      (Ty.argEnv (N := N) W.env [.adt (.builtin .range) [.scalar (.u .Usize)] []] []) r 0 hv0
      (HList.cons r.iter (HList.cons r.step_by HList.nil)) := by
    have h := Canon_ctor (N := N) (.builtin .stepBy) 0
      (Ty.argEnv (N := N) W.env [.adt (.builtin .range) [.scalar (.u .Usize)] []] []) hv0
      (HList.cons r.iter (HList.cons r.step_by HList.nil))
    have e : Fn.apply (CtorFn.ctor (N := N) (T := .builtin .stepBy) (v := 0)
        (Ty.argEnv (N := N) W.env [.adt (.builtin .range) [.scalar (.u .Usize)] []] []))
        (HList.cons r.iter (HList.cons r.step_by HList.nil)) = r := rfl
    rw [e] at h
    exact h
  have hvs : sizeOf (Layout.adt false [[Layout.word, Layout.word]]) <
      sizeOf [[Layout.adt false [[Layout.word, Layout.word]], Layout.word]] := by decide
  have hfield : ∀ (y : core.ops.range.Range Usize) (w : List L.Word),
      Rep (W.inst [.adt (.builtin .range) [.scalar (.u .Usize)] []] [] (fun l' t m' y ws' =>
        if _ : sizeOf l' < sizeOf [[Layout.adt false [[Layout.word, Layout.word]], Layout.word]] then Rep W m' l' t y ws'
        else False)) m (.adt false [[.word, .word]]) (.var 0) y w ↔
        w = [UInt64.ofNat y.start.val, UInt64.ofNat y.end.val] := by
    intro y w
    rw [Rep_var]
    show (if _ : sizeOf (Layout.adt false [[Layout.word, Layout.word]]) <
      sizeOf [[Layout.adt false [[Layout.word, Layout.word]], Layout.word]] then
        Rep W m (.adt false [[.word, .word]]) (.adt (.builtin .range) [.scalar (.u .Usize)] []) y w else False) ↔ _
    rw [dite_eq_left hvs, Rep_range_usize hplat]
  rw [Rep_adt]
  constructor
  · rintro ⟨v, hv, fs, wf, hc, hf, rfl⟩
    obtain ⟨rfl, hfs⟩ := Canon_unique _ _ _ hc hcan
    obtain rfl := eq_of_heq hfs
    obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := Eq.mp (RepFields_cons (N := N) _ m wf (.adt false [[.word, .word]]) [.word]
      (.var 0) [.scalar (.u .Usize)] _ _) hf
    obtain ⟨w₃, w₄, h₃, h₄, rfl⟩ := Eq.mp (RepFields_cons (N := N) _ m w₂ .word [] (.scalar (.u .Usize)) [] _ _) h₂
    rw [RepFields_nil] at h₄
    subst h₄
    rw [hfield] at h₁
    rw [Rep_scalar] at h₃
    subst h₁ h₃
    simp [zeros, scalarWord_usize hplat]
  · intro h
    subst h
    refine ⟨0, hv0, _, [UInt64.ofNat r.iter.start.val, UInt64.ofNat r.iter.end.val, UInt64.ofNat r.step_by.val],
      hcan, ?_, by simp [zeros]⟩
    refine Eq.mpr (RepFields_cons (N := N) _ m _ (.adt false [[.word, .word]]) [.word] (.var 0)
      [.scalar (.u .Usize)] _ _)
      ⟨[UInt64.ofNat r.iter.start.val, UInt64.ofNat r.iter.end.val], [UInt64.ofNat r.step_by.val],
        (hfield _ _).mpr rfl, ?_, rfl⟩
    refine Eq.mpr (RepFields_cons (N := N) _ m _ .word [] (.scalar (.u .Usize)) [] _ _)
      ⟨[UInt64.ofNat r.step_by.val], [], ?_, ?_, rfl⟩
    · rw [Rep_scalar, scalarWord_usize hplat]
    · rw [RepFields_nil]

/-! ### The slice iterators -/

/-- The runs of `slice::Iter::next` which return: the element at the index and the next
index, or nothing past the end -/
theorem slice_iter_next_ok {α : Type} (it : core.slice.iter.Iter α) (o : Option α) (it' : core.slice.iter.Iter α)
    (h : core.slice.iter.IteratorSliceIter.next it = .ok (o, it')) :
    (∃ hi : core.slice.iter.Iter.i it < (Slice.val (core.slice.iter.Iter.slice it)).length,
      o = some (Slice.val (core.slice.iter.Iter.slice it))[core.slice.iter.Iter.i it] ∧
      it' = ⟨core.slice.iter.Iter.slice it, core.slice.iter.Iter.i it + 1⟩) ∨
    ((Slice.val (core.slice.iter.Iter.slice it)).length ≤ core.slice.iter.Iter.i it ∧ o = none ∧ it' = it) := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · rename_i hlt
    rw [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨by simpa using hlt, rfl, rfl⟩
  · rename_i hlt
    rw [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inr ⟨by simpa using hlt, rfl, rfl⟩

theorem heq_slice_iter {X X' : Type} (hX : X = X') (s : Slice X) (s' : Slice X') (h : HEq s s') :
    HEq (core.slice.Slice.iter s) (core.slice.Slice.iter s') := by subst hX; cases h; rfl

theorem heq_slice_into_iter {X X' : Type} (hX : X = X') (s : Slice X) (s' : Slice X') (h : HEq s s') :
    HEq (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s') := by subst hX; cases h; rfl

theorem heq_array_into_iter {X X' : Type} {n n' : Usize} (hX : X = X') (hn : n = n') (a : Std.Array X n)
    (a' : Std.Array X' n') (h : HEq a a') :
    HEq (SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter a)
      (SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter a') := by subst hX hn; cases h; rfl

theorem heq_slice_iter_next {X X' : Type} (hX : X = X') (it : core.slice.iter.Iter X) (it' : core.slice.iter.Iter X')
    (h : HEq it it') :
    HEq (core.slice.iter.IteratorSliceIter.next it) (core.slice.iter.IteratorSliceIter.next it') := by
  subst hX; cases h; rfl

/-- An iterator over a slice, at an index within it: the words of the slice, then the index -/
theorem Rep_slice_iter (W : WEnv N) (m : L.Mem) (le : Layout) (T : Ty N) (s : (Ty.slice T).denote W.env) (i : Nat)
    (hi : i ≤ (Slice.val s).length) (ws : List L.Word) (h : Rep W m (.slice le) (.slice T) s ws) :
    Rep W m (.iter le) (.adt (.builtin .sliceIter) [T] [])
      (⟨s, i⟩ : core.slice.iter.Iter (T.denote W.env)) (ws ++ [UInt64.ofNat i]) :=
  (Rep_iter_slice W m _ le T _).mpr ⟨hi, ws, h, rfl⟩

theorem heq_slice_index_range {X X' : Type} (hX : X = X') (s : Slice X) (s' : Slice X') (h : HEq s s')
    (r : core.ops.range.Range Usize) :
    HEq (core.slice.index.SliceIndexRangeUsizeSlice.index r s)
      (core.slice.index.SliceIndexRangeUsizeSlice.index r s') := by
  subst hX; cases h; rfl

/-- `&s[a..b]` in the model: the elements `a` to `b`, within the slice -/
theorem slice_index_range_ok {α : Type} (s : Slice α) (r : core.ops.range.Range Usize) (v : Slice α)
    (h : core.slice.index.SliceIndexRangeUsizeSlice.index r s = .ok v) :
    r.start.val ≤ r.end.val ∧ r.end.val ≤ (Slice.val s).length ∧
      Slice.val v = (Slice.val s).slice r.start.val r.end.val := by
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index at h
  split at h
  · rename_i hb
    rw [Result.ok.injEq] at h
    subst h
    refine ⟨?_, ?_, by simp⟩ <;> scalar_tac
  · exact absurd h fail_not_ok

/-- A sub-slice, the elements `a` to `b` of a slice: from the word of the element `a` -/
theorem Rep_subslice (W : WEnv N) (m : L.Mem) (le : Layout) (T : Ty N) (s v : (Ty.slice T).denote W.env)
    (a b : Nat) (hab : a ≤ b) (hb : b ≤ (Slice.val s).length) (hv : Slice.val v = (Slice.val s).slice a b)
    (ws : List L.Word) (h : Rep W m (.slice le) (.slice T) s ws) :
    ∃ off, ws = [UInt64.ofNat off, UInt64.ofNat (Slice.val s).length] ∧
      off + (Slice.val s).length * le.size ≤ top m ∧
      Rep W m (.slice le) (.slice T) v [UInt64.ofNat (off + a * le.size), UInt64.ofNat (b - a)] := by
  rw [Rep_slice] at h
  obtain ⟨off, rfl, htop, hel⟩ := h
  have hvl : (Slice.val v).length = b - a := by rw [hv, List.slice_length]; omega
  refine ⟨off, rfl, htop, ?_⟩
  rw [Rep_slice]
  refine ⟨off + a * le.size, by rw [hvl], ?_, fun i hi => ?_⟩
  · have hk : a * le.size + (b - a) * le.size ≤ (Slice.val s).length * le.size := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    rw [hvl]; omega
  · have hi' : a + i < (Slice.val s).length := by rw [hvl] at hi; omega
    have he := hel (a + i) hi'
    rw [Nat.add_mul, ← Nat.add_assoc] at he
    have hget : (Slice.val v)[i] = (Slice.val s)[a + i] := by
      simp only [hv]; exact List.getElem_slice a b i _ ⟨hb, by rw [hvl] at hi; omega⟩
    rw [hget]; exact he

/-- A slice with the elements of an array: the offset of the array's block, and its length -/
theorem Rep_array_as_slice (W : WEnv N) (m : L.Mem) (le : Layout) (n : Nat) (T : Ty N) (K : CArg)
    (a : (Ty.array T K).denote W.env) (ws : List L.Word) (h : Rep W m (.block le n) (.array T K) a ws)
    (s : (Ty.slice T).denote W.env) (hs : Slice.val s = Std.Array.val a) :
    ∃ off, ws = [UInt64.ofNat off] ∧ Rep W m (.slice le) (.slice T) s [UInt64.ofNat off, UInt64.ofNat n] := by
  rw [Rep_block] at h
  obtain ⟨off, rfl, hlen, htop, hel⟩ := h
  refine ⟨off, rfl, ?_⟩
  rw [Rep_slice]
  refine ⟨off, by rw [hs, hlen], by rw [hs, hlen]; exact htop, fun i hi => ?_⟩
  have hi' : i < (Std.Array.val a).length := by rw [hs] at hi; exact hi
  have := hel i hi'
  simp only [hs]
  exact this

/-- A field `var 0` of a builtin type with one argument -/
theorem Rep_inst_var0 (W : WEnv N) (vs : List (List Layout)) (T : Ty N) (l : Layout) (hvs : sizeOf l < sizeOf vs)
    (m : L.Mem) (x : T.denote W.env) (ws : List L.Word) :
    Rep (W.inst [T] [] (fun l' t m' y ws' =>
      if _ : sizeOf l' < sizeOf vs then Rep W m' l' t y ws' else False)) m l (.var 0) x ws ↔
      Rep W m l T x ws := by
  rw [Rep_var]
  show (if _ : sizeOf l < sizeOf vs then Rep W m l T x ws else False) ↔ _
  rw [dif_pos hvs]

theorem sizeOf_option_layout (le : Layout) : sizeOf le < sizeOf [([] : List Layout), [le]] := by
  simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega

/-- An option: the tag `0`, then zeros -/
theorem Rep_option_none (W : WEnv N) (m : L.Mem) (le : Layout) (T : Ty N) (ws : List L.Word) :
    Rep W m (.adt true [[], [le]]) (.adt (.builtin .option) [T] []) (none : Option (T.denote W.env)) ws ↔
      ws = 0 :: zeros le.size := by
  rw [Rep_adt]
  have hv0 : 0 < (TypeRef.variants (N := N) (.builtin .option)).length := by show 0 < 2; decide
  have hcan : Canon (N := N) (.builtin .option) (Ty.argEnv (N := N) W.env [T] []) none 0 hv0 HList.nil := by
    have h := Canon_ctor (N := N) (.builtin .option) 0 (Ty.argEnv (N := N) W.env [T] []) hv0 HList.nil
    have e : Fn.apply (CtorFn.ctor (N := N) (T := .builtin .option) (v := 0) (Ty.argEnv (N := N) W.env [T] []))
      HList.nil = none := rfl
    rw [e] at h
    exact h
  constructor
  · rintro ⟨v, hv, fs, wf, hc, hf, rfl⟩
    obtain ⟨rfl, -⟩ := Canon_unique _ _ _ hc hcan
    have hwf : wf = [] := Eq.mp (RepFields_nil (N := N) _ m wf _) hf
    subst hwf
    simp only [zeros, List.take, Layout.sizess, List.replicate, List.append_nil, List.nil_append,
      ↓reduceIte, List.cons_append]
    rfl
  · intro h
    subst h
    refine ⟨0, hv0, HList.nil, [], hcan, Eq.mpr (RepFields_nil (N := N) _ m [] _) rfl, ?_⟩
    simp only [zeros, List.take, Layout.sizess, List.replicate, List.append_nil, List.nil_append,
      ↓reduceIte, List.cons_append]
    rfl

/-- An option: the tag `1`, then the words of the value -/
theorem Rep_option_some (W : WEnv N) (m : L.Mem) (le : Layout) (T : Ty N) (x : T.denote W.env) (ws : List L.Word) :
    Rep W m (.adt true [[], [le]]) (.adt (.builtin .option) [T] []) (some x : Option (T.denote W.env)) ws ↔
      ∃ wx, Rep W m le T x wx ∧ ws = 1 :: wx := by
  rw [Rep_adt]
  have hv1 : 1 < (TypeRef.variants (N := N) (.builtin .option)).length := by show 1 < 2; decide
  have hcan : Canon (N := N) (.builtin .option) (Ty.argEnv (N := N) W.env [T] []) (some x) 1 hv1
      (HList.cons x HList.nil) := by
    have h := Canon_ctor (N := N) (.builtin .option) 1 (Ty.argEnv (N := N) W.env [T] []) hv1 (HList.cons x HList.nil)
    have e : Fn.apply (CtorFn.ctor (N := N) (T := .builtin .option) (v := 1) (Ty.argEnv (N := N) W.env [T] []))
      (HList.cons x HList.nil) = some x := rfl
    rw [e] at h
    exact h
  have hvs := sizeOf_option_layout le
  constructor
  · rintro ⟨v, hv, fs, wf, hc, hf, rfl⟩
    obtain ⟨rfl, hfs⟩ := Canon_unique _ _ _ hc hcan
    obtain rfl := eq_of_heq hfs
    obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := Eq.mp (RepFields_cons (N := N) _ m wf le [] (.var 0) [] _ _) hf
    rw [RepFields_nil] at h₂
    subst h₂
    refine ⟨w₁, (Rep_inst_var0 W _ T le hvs m x w₁).mp h₁, ?_⟩
    simp [zeros, Layout.sizes]
  · rintro ⟨wx, hx, rfl⟩
    refine ⟨1, hv1, _, wx, hcan, ?_, by simp [zeros, Layout.sizes]⟩
    refine Eq.mpr (RepFields_cons (N := N) _ m _ le [] (.var 0) [] _ _)
      ⟨wx, [], (Rep_inst_var0 W _ T le hvs m x wx).mpr hx, ?_, by simp⟩
    rw [RepFields_nil]

/-- The arguments of a container primitive at the instance: the words of an element (the
layout of the resolved type argument) and the resolved length -/
theorem primArgs_ok (st : St N) (R : List (Ty N)) (C : List CArg) (hres : st.resolve = subst R C)
    (hresC : st.resolveC = substCArg C) (targs : List (Ty N)) (cargs : List CArg) (k n : Nat)
    (h : primArgs st targs cargs = .ok (k, n)) :
    (∃ le, layoutF maxDepth ((substs R C targs).getD 0 .unit) = .ok le ∧ k = le.size) ∧
    ∃ hn, (cargs.map (substCArg C)).getD 0 (.lit 0 (Nat.zero_le _)) = .lit n hn := by
  simp only [primArgs, resolveArgs, hres, hresC, ← substs_eq_map, slotsR, Bind.bind, Except.bind] at h
  split at h
  · cases h
  rename_i kk hkk
  split at hkk
  · cases hkk
  rename_i le hle
  cases hkk
  split at h
  · rename_i hc
    cases h
    refine ⟨⟨le, hle, rfl⟩, Nat.zero_le _, ?_⟩
    rw [hc]; rfl
  · rename_i n' hn' hc
    cases h
    exact ⟨⟨le, hle, rfl⟩, hn', by rw [hc]; rfl⟩
  · cases h

end

end Aeneas.Deep.CompileLCorrect

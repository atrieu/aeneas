module
public import Aeneas.Deep.CompileLScalars
import Mathlib.Tactic.Ring
@[expose] public section

/-! # Scalars wider than a word: the limbs (phase L.4d)

A scalar of `64 n` bits is represented by `n` words, the least significant first, holding
the two's complement of its value (`limbsOf n v`: the digits of `v` in base `2 ^ 64`). The
compiler renders the operations on such scalars over the lists of their limbs (`addL`,
`subL`, `bitL`, `eqC`, `ltC`, … in `Aeneas/Deep/CompileL.lean`); this module proves them
for any number of limbs: the addition and the subtraction propagate a carry, the bitwise
operations act limb by limb, the comparisons are lexicographic from the most significant
limb. The multiplication and the shifts are proved for two limbs (`u128`, `i128`). -/

namespace Aeneas.Deep.CompileLCorrect

open Aeneas.Std Aeneas.Deep.CompileL

/-- The value of a scalar as a natural number: its two's complement at its width -/
def scalarNat : (ty : ScalarTy) → ty.denote → Nat
  | .u _, x => x.bv.toNat
  | .i _, x => x.bv.toNat

/-- The `n` words of `v` (modulo `2 ^ (64 n)`), the least significant first -/
def limbsOf : Nat → Nat → List L.Word
  | 0, _ => []
  | n + 1, v => UInt64.ofNat v :: limbsOf n (v / 2 ^ 64)

@[simp] theorem limbsOf_length : ∀ (n v : Nat), (limbsOf n v).length = n
  | 0, _ => rfl
  | n + 1, v => by simp [limbsOf, limbsOf_length n]

theorem limbsOf_succ (n v : Nat) : limbsOf (n + 1) v = UInt64.ofNat v :: limbsOf n (v / 2 ^ 64) := rfl

theorem pow_succ64 (n : Nat) : 2 ^ (64 * (n + 1)) = 2 ^ 64 * 2 ^ (64 * n) := by
  rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]

/-- The limbs depend on the value modulo `2 ^ (64 n)` -/
theorem limbsOf_mod : ∀ (n v : Nat), limbsOf n (v % 2 ^ (64 * n)) = limbsOf n v
  | 0, _ => rfl
  | n + 1, v => by
    rw [limbsOf_succ, limbsOf_succ, pow_succ64, ← UInt64.ofNat_mod_size (x := v % _),
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _), UInt64.ofNat_mod_size, Nat.mod_mul_right_div_self,
      limbsOf_mod n]

/-! ## The words of the operations

The value of the expressions the compiler builds over the limbs, as functions of the
values of the limbs (`pval`). -/

/-- The carry out of `a + b + c` -/
def carryW (a b c : L.Word) : L.Word :=
  L.Cmp.evalW .ult (a + b) a ||| L.Cmp.evalW .ult (a + b + c) (a + b)

def addW : List L.Word → List L.Word → L.Word → List L.Word
  | a :: as, b :: bs, c => (a + b + c) :: addW as bs (carryW a b c)
  | _, _, _ => []

def bitW (op : L.BinOp) : List L.Word → List L.Word → List L.Word
  | a :: as, b :: bs => op.eval a b :: bitW op as bs
  | _, _ => []

def notW (as : List L.Word) : List L.Word := as.map fun a => a ^^^ UInt64.ofNat (2 ^ 64 - 1)

def eqB : List L.Word → List L.Word → Bool
  | [a], [b] => a == b
  | a :: as, b :: bs => (a == b) && eqB as bs
  | _, _ => false

def ltB (top : L.Cmp) : List L.Word → List L.Word → Bool
  | [a], [b] => top.eval a b
  | a :: as, b :: bs => ltB top as bs || (eqB as bs && L.Cmp.eval .ult a b)
  | _, _ => false

section
variable (loc : L.Locals)

theorem pval_addL : ∀ (as bs : List L.Expr) (c : L.Expr),
    (addL as bs c).map (pval loc) = addW (as.map (pval loc)) (bs.map (pval loc)) (pval loc c)
  | a :: as, b :: bs, c => by
    simp only [addL, addW, List.map_cons, pval, L.BinOp.eval, carryE, carryW, pval_addL as bs]
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl

theorem pval_bitL (op : L.BinOp) : ∀ (as bs : List L.Expr),
    (bitL op as bs).map (pval loc) = bitW op (as.map (pval loc)) (bs.map (pval loc))
  | a :: as, b :: bs => by simp only [bitL, bitW, List.map_cons, pval, pval_bitL op as bs]
  | [], _ => rfl
  | _ :: _, [] => rfl

theorem pval_notL (as : List L.Expr) : (notL as).map (pval loc) = notW (as.map (pval loc)) := by
  simp [notL, notW, pval, L.BinOp.eval, word]

theorem pval_subL (as bs : List L.Expr) :
    (subL as bs).map (pval loc) = addW (as.map (pval loc)) (notW (bs.map (pval loc))) 1 := by
  simp only [subL, pval_addL, pval_notL]; rfl

theorem pval_litL : ∀ (n v : Nat), (litL n v).map (pval loc) = limbsOf n v
  | 0, _ => rfl
  | n + 1, v => by simp only [litL, limbsOf, List.map_cons, pval_word, pval_litL n]

theorem cval_eqC : ∀ (as bs : List L.Expr), cval loc (eqC as bs) = eqB (as.map (pval loc)) (bs.map (pval loc))
  | [a], [b] => rfl
  | a :: a' :: as, b :: b' :: bs => by
    simp only [eqC, eqB, cval, List.map_cons, L.Cmp.eval, cval_eqC (a' :: as) (b' :: bs)]
  | [], _ => rfl
  | [_], [] => rfl
  | [_], _ :: _ :: _ => rfl
  | _ :: _ :: _, [] => rfl
  | _ :: _ :: _, [_] => by simp [eqC, eqB, cval, word, L.Cmp.eval]

theorem cval_ltC (top : L.Cmp) : ∀ (as bs : List L.Expr),
    cval loc (ltC top as bs) = ltB top (as.map (pval loc)) (bs.map (pval loc))
  | [a], [b] => rfl
  | a :: a' :: as, b :: b' :: bs => by
    simp only [ltC, ltB, cval, List.map_cons, L.Cmp.eval, cval_ltC top (a' :: as) (b' :: bs),
      cval_eqC loc (a' :: as) (b' :: bs)]
  | [], _ => rfl
  | [_], [] => rfl
  | [_], _ :: _ :: _ => rfl
  | _ :: _ :: _, [] => rfl
  | _ :: _ :: _, [_] => by simp [ltC, ltB, eqC, eqB, cval, word, L.Cmp.eval]

/-- The word of a comparison -/
theorem evalW_eq (c : L.Cmp) (a b : L.Word) : c.evalW a b = boolWord (c.eval a b) := rfl

theorem pval_eqW : ∀ (as bs : List L.Expr), as.length = bs.length →
    pval loc (eqW as bs) = boolWord (eqB (as.map (pval loc)) (bs.map (pval loc)))
  | [a], [b], _ => rfl
  | a :: a' :: as, b :: b' :: bs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [eqW, eqB, pval, List.map_cons, L.BinOp.eval, evalW_eq, pval_eqW (a' :: as) (b' :: bs) (by simp [h])]
    rw [← boolWord_and]
    try rfl
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | [_], _ :: _ :: _, h => by simp at h
  | _ :: _ :: _, [_], h => by simp at h

theorem pval_ltW (top : L.Cmp) : ∀ (as bs : List L.Expr), as.length = bs.length →
    pval loc (ltW top as bs) = boolWord (ltB top (as.map (pval loc)) (bs.map (pval loc)))
  | [a], [b], _ => rfl
  | a :: a' :: as, b :: b' :: bs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [ltW, ltB, pval, List.map_cons, L.BinOp.eval, evalW_eq, pval_ltW top (a' :: as) (b' :: bs) (by simp [h]),
      pval_eqW loc (a' :: as) (b' :: bs) (by simp [h])]
    rw [← boolWord_and, ← boolWord_or]
    try rfl
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | [_], _ :: _ :: _, h => by simp at h
  | _ :: _ :: _, [_], h => by simp at h

end

/-! ## The arithmetic of the limbs -/

theorem toNat_ofNat64 (x : Nat) : (UInt64.ofNat x).toNat = x % 2 ^ 64 := UInt64.toNat_ofNat ..

theorem evalW_ult (a b : L.Word) : L.Cmp.evalW .ult a b = if a.toNat < b.toNat then 1 else 0 := by
  simp only [L.Cmp.evalW, L.Cmp.eval, UInt64.lt_iff_toNat_lt, decide_eq_true_eq]

theorem carryW_ofNat (x y c : Nat) (hc : c ≤ 1) :
    carryW (UInt64.ofNat x) (UInt64.ofNat y) (UInt64.ofNat c) =
      UInt64.ofNat ((x % 2 ^ 64 + y % 2 ^ 64 + c) / 2 ^ 64) := by
  simp only [carryW, evalW_ult, UInt64.toNat_add, toNat_ofNat64]
  have hx := Nat.mod_lt x (Nat.two_pow_pos 64)
  have hy := Nat.mod_lt y (Nat.two_pow_pos 64)
  have hc' : c % 2 ^ 64 = c := Nat.mod_eq_of_lt (by omega)
  rw [hc']
  by_cases h1 : x % 2 ^ 64 + y % 2 ^ 64 < 2 ^ 64
  · rw [Nat.mod_eq_of_lt h1]
    by_cases h2 : x % 2 ^ 64 + y % 2 ^ 64 + c < 2 ^ 64
    · rw [Nat.mod_eq_of_lt h2, if_neg (by omega), if_neg (by omega), Nat.div_eq_of_lt h2]; rfl
    · rw [if_neg (by omega), if_pos (by omega)]
      have : (x % 2 ^ 64 + y % 2 ^ 64 + c) / 2 ^ 64 = 1 := by omega
      rw [this]; rfl
  · rw [if_pos (by omega)]
    have : (x % 2 ^ 64 + y % 2 ^ 64 + c) / 2 ^ 64 = 1 := by omega
    rw [this]
    split <;> rfl

/-- The addition: the limbs of the sum -/
theorem addW_limbsOf : ∀ (n x y c : Nat), c ≤ 1 →
    addW (limbsOf n x) (limbsOf n y) (UInt64.ofNat c) = limbsOf n (x + y + c)
  | 0, _, _, _, _ => rfl
  | n + 1, x, y, c, hc => by
    simp only [limbsOf, addW, List.cons.injEq, UInt64.ofNat_add, true_and]
    rw [carryW_ofNat x y c hc, addW_limbsOf n _ _ _ (by omega)]
    congr 1
    omega

theorem xor_ones_eq (a : L.Word) : a ^^^ UInt64.ofNat (2 ^ 64 - 1) = ~~~a := by
  rw [show UInt64.ofNat (2 ^ 64 - 1) = (18446744073709551615 : UInt64) from rfl]; bv_decide

theorem xor_ones (a : L.Word) : (a ^^^ UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 - a.toNat := by
  rw [xor_ones_eq, UInt64.toNat_not]; rfl

theorem pow64_pos (n : Nat) : 0 < 2 ^ (64 * n) := Nat.two_pow_pos _

/-- The complement: the limbs of `2 ^ (64 n) - 1 - v` -/
theorem notW_limbsOf : ∀ (n v : Nat), v < 2 ^ (64 * n) → notW (limbsOf n v) = limbsOf n (2 ^ (64 * n) - 1 - v)
  | 0, _, _ => rfl
  | n + 1, v, hv => by
    rw [pow_succ64] at hv ⊢
    obtain ⟨r, q, hr, rfl⟩ : ∃ r q, r < 2 ^ 64 ∧ v = r + 2 ^ 64 * q :=
      ⟨v % 2 ^ 64, v / 2 ^ 64, Nat.mod_lt _ (Nat.two_pow_pos 64), (Nat.mod_add_div v _).symm⟩
    have hq : q < 2 ^ (64 * n) := Nat.lt_of_mul_lt_mul_left (a := 2 ^ 64) (by omega)
    have ih := notW_limbsOf n q hq
    have hdiv : (r + 2 ^ 64 * q) / 2 ^ 64 = q := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt hr, Nat.zero_add]
    generalize 2 ^ (64 * n) = P at *
    obtain ⟨P', rfl⟩ : ∃ P', P = q + 1 + P' := ⟨P - q - 1, by omega⟩
    have e : 2 ^ 64 * (q + 1 + P') - 1 - (r + 2 ^ 64 * q) = (2 ^ 64 - 1 - r) + 2 ^ 64 * P' := by
      rw [Nat.mul_add, Nat.mul_add]; omega
    have hdiv' : ((2 ^ 64 - 1 - r) + 2 ^ 64 * P') / 2 ^ 64 = P' := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have e' : q + 1 + P' - 1 - q = P' := by omega
    rw [e, limbsOf_succ, limbsOf_succ, hdiv, hdiv']
    simp only [notW, List.map_cons, List.cons.injEq]
    constructor
    · apply UInt64.toNat_inj.mp
      rw [xor_ones, toNat_ofNat64, toNat_ofNat64, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (show 2 ^ 64 - 1 - r < 2 ^ 64 by omega)]
    · simp only [notW] at ih
      rw [ih, e']

/-- The subtraction: the sum with the complement and `1` -/
theorem subW_limbsOf (n x y : Nat) (hy : y < 2 ^ (64 * n)) :
    addW (limbsOf n x) (notW (limbsOf n y)) 1 = limbsOf n (2 ^ (64 * n) - y + x) := by
  rw [notW_limbsOf n y hy, show (1 : L.Word) = UInt64.ofNat 1 from rfl, addW_limbsOf n _ _ 1 (Nat.le_refl _)]
  congr 1
  omega

/-- A bitwise operation of L on the limbs -/
theorem bitW_limbsOf (op : L.BinOp) (f : Nat → Nat → Nat)
    (hf : ∀ x y, UInt64.ofNat (f x y) = op.eval (UInt64.ofNat x) (UInt64.ofNat y))
    (hd : ∀ x y, f x y / 2 ^ 64 = f (x / 2 ^ 64) (y / 2 ^ 64)) :
    ∀ (n x y : Nat), bitW op (limbsOf n x) (limbsOf n y) = limbsOf n (f x y)
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [limbsOf, bitW, List.cons.injEq, hf, hd, true_and]
    exact bitW_limbsOf op f hf hd n _ _

theorem ofNat_land (x y : Nat) : UInt64.ofNat (x &&& y) = UInt64.ofNat x &&& UInt64.ofNat y := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, toNat_ofNat64, toNat_ofNat64, toNat_ofNat64, Nat.and_mod_two_pow]
theorem ofNat_lor (x y : Nat) : UInt64.ofNat (x ||| y) = UInt64.ofNat x ||| UInt64.ofNat y := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, toNat_ofNat64, toNat_ofNat64, toNat_ofNat64, Nat.or_mod_two_pow]
theorem ofNat_lxor (x y : Nat) : UInt64.ofNat (x ^^^ y) = UInt64.ofNat x ^^^ UInt64.ofNat y := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_xor, toNat_ofNat64, toNat_ofNat64, toNat_ofNat64, Nat.xor_mod_two_pow]

theorem andW_limbsOf (n x y : Nat) : bitW .and (limbsOf n x) (limbsOf n y) = limbsOf n (x &&& y) :=
  bitW_limbsOf .and (· &&& ·) ofNat_land (fun _ _ => Nat.and_div_two_pow) n x y
theorem orW_limbsOf (n x y : Nat) : bitW .or (limbsOf n x) (limbsOf n y) = limbsOf n (x ||| y) :=
  bitW_limbsOf .or (· ||| ·) ofNat_lor (fun _ _ => Nat.or_div_two_pow) n x y
theorem xorW_limbsOf (n x y : Nat) : bitW .xor (limbsOf n x) (limbsOf n y) = limbsOf n (x ^^^ y) :=
  bitW_limbsOf .xor (· ^^^ ·) ofNat_lxor (fun _ _ => Nat.xor_div_two_pow) n x y

theorem ofNat_eq_iff (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : UInt64.ofNat x = UInt64.ofNat y ↔ x = y := by
  constructor
  · intro h
    have := congrArg UInt64.toNat h
    rwa [toNat_ofNat64, toNat_ofNat64, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  · rintro rfl; rfl

/-- The equality of the limbs is the equality of the values -/
theorem eqB_limbsOf : ∀ (n x y : Nat), x < 2 ^ (64 * (n + 1)) → y < 2 ^ (64 * (n + 1)) →
    eqB (limbsOf (n + 1) x) (limbsOf (n + 1) y) = decide (x = y)
  | 0, x, y, hx, hy => by
    simp only [limbsOf, eqB, beq_iff_eq]
    exact decide_eq_decide.mpr (ofNat_eq_iff x y (by simpa using hx) (by simpa using hy))
  | n + 1, x, y, hx, hy => by
    rw [limbsOf_succ (n + 1) x, limbsOf_succ (n + 1) y, limbsOf_succ n, limbsOf_succ n]
    simp only [eqB]
    rw [← limbsOf_succ, ← limbsOf_succ]
    rw [pow_succ64] at hx hy
    rw [eqB_limbsOf n _ _ (Nat.div_lt_of_lt_mul hx) (Nat.div_lt_of_lt_mul hy)]
    have h1 := Nat.mod_add_div x (2 ^ 64)
    have h2 := Nat.mod_add_div y (2 ^ 64)
    have := Nat.mod_lt x (Nat.two_pow_pos 64)
    have := Nat.mod_lt y (Nat.two_pow_pos 64)
    rw [← UInt64.ofNat_mod_size (x := x), ← UInt64.ofNat_mod_size (x := y)]
    by_cases e : x % 2 ^ 64 = y % 2 ^ 64
    · rw [e]; simp only [beq_self_eq_true, Bool.true_and]
      apply decide_eq_decide.mpr; omega
    · have : (UInt64.ofNat (x % 2 ^ 64) == UInt64.ofNat (y % 2 ^ 64)) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun h => e ((ofNat_eq_iff _ _ (by omega) (by omega)).mp h)
      rw [this, Bool.false_and]
      exact (decide_eq_false (fun h => e (by rw [h]))).symm

/-- The unsigned order of the limbs is the order of the values -/
theorem ltB_limbsOf : ∀ (n x y : Nat), x < 2 ^ (64 * (n + 1)) → y < 2 ^ (64 * (n + 1)) →
    ltB .ult (limbsOf (n + 1) x) (limbsOf (n + 1) y) = decide (x < y)
  | 0, x, y, hx, hy => by
    simp only [limbsOf, ltB, L.Cmp.eval, UInt64.lt_iff_toNat_lt, toNat_ofNat64]
    have hx' : x < 2 ^ 64 := by simpa using hx
    have hy' : y < 2 ^ 64 := by simpa using hy
    rw [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy']
  | n + 1, x, y, hx, hy => by
    rw [limbsOf_succ (n + 1) x, limbsOf_succ (n + 1) y, limbsOf_succ n, limbsOf_succ n]
    simp only [ltB]
    rw [← limbsOf_succ, ← limbsOf_succ]
    rw [pow_succ64] at hx hy
    rw [ltB_limbsOf n _ _ (Nat.div_lt_of_lt_mul hx) (Nat.div_lt_of_lt_mul hy),
      eqB_limbsOf n _ _ (Nat.div_lt_of_lt_mul hx) (Nat.div_lt_of_lt_mul hy)]
    simp only [L.Cmp.eval, UInt64.lt_iff_toNat_lt, toNat_ofNat64]
    have h1 := Nat.mod_add_div x (2 ^ 64)
    have h2 := Nat.mod_add_div y (2 ^ 64)
    have := Nat.mod_lt x (Nat.two_pow_pos 64)
    have := Nat.mod_lt y (Nat.two_pow_pos 64)
    by_cases hq : x / 2 ^ 64 < y / 2 ^ 64
    · simp only [hq, decide_true, Bool.true_or]
      exact (decide_eq_true (by omega)).symm
    · simp only [hq, decide_false, Bool.false_or]
      by_cases he : x / 2 ^ 64 = y / 2 ^ 64
      · simp only [he, decide_true, Bool.true_and]
        apply decide_eq_decide.mpr; omega
      · simp only [he, decide_false, Bool.false_and]
        exact (decide_eq_false (by omega)).symm

/-! ## Two limbs

The 128-bit scalars: the limbs of a bit vector of 128 bits are its two halves. The
operations specific to two limbs are proved on the halves by `bv_decide` (the casts, the
shifts, the signed order) or on the naturals (the product). -/

theorem limbs2_bv (a : BitVec 128) :
    limbsOf 2 a.toNat = [UInt64.ofBitVec (a.setWidth 64), UInt64.ofBitVec (a.extractLsb' 64 64)] := by
  simp only [limbsOf, List.cons.injEq, and_true]
  constructor
  · apply UInt64.toNat_inj.mp
    rw [toNat_ofNat64, UInt64.toNat_ofBitVec, BitVec.toNat_setWidth]
  · apply UInt64.toNat_inj.mp
    rw [toNat_ofNat64, UInt64.toNat_ofBitVec, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem limbs2_eq (a : BitVec 128) (w₀ w₁ : L.Word) (h₀ : a.setWidth 64 = w₀.toBitVec)
    (h₁ : a.extractLsb' 64 64 = w₁.toBitVec) : limbsOf 2 a.toNat = [w₀, w₁] := by
  rw [limbs2_bv, h₀, h₁]

/-- The product of two limbs -/
def mulW : List L.Word → List L.Word → List L.Word
  | [a₀, a₁], [b₀, b₁] => [a₀ * b₀, L.BinOp.eval .mulhi a₀ b₀ + a₀ * b₁ + a₁ * b₀]
  | _, _ => []

theorem pval_mulL (loc : L.Locals) (as bs : List L.Expr) (ha : as.length = 2) (hb : bs.length = 2) :
    (mulL as bs).map (pval loc) = mulW (as.map (pval loc)) (bs.map (pval loc)) := by
  match as, bs, ha, hb with
  | [a₀, a₁], [b₀, b₁], _, _ => rfl

theorem ofNat_mod_eq (x y : Nat) (h : x % 2 ^ 64 = y % 2 ^ 64) : UInt64.ofNat x = UInt64.ofNat y := by
  rw [← UInt64.ofNat_mod_size (x := x), h, UInt64.ofNat_mod_size]

theorem mulW_limbsOf (x y : Nat) : mulW (limbsOf 2 x) (limbsOf 2 y) = limbsOf 2 (x * y) := by
  simp only [limbsOf, mulW, List.cons.injEq, UInt64.ofNat_mul, and_true, true_and]
  simp only [L.BinOp.eval, toNat_ofNat64]
  rw [← UInt64.ofNat_mul, ← UInt64.ofNat_mul, ← UInt64.ofNat_add, ← UInt64.ofNat_add]
  apply ofNat_mod_eq
  obtain ⟨a, X, ha, rfl⟩ : ∃ a X, a < 2 ^ 64 ∧ x = a + 2 ^ 64 * X :=
    ⟨x % 2 ^ 64, x / 2 ^ 64, Nat.mod_lt _ (Nat.two_pow_pos 64), (Nat.mod_add_div x _).symm⟩
  obtain ⟨b, Y, hb, rfl⟩ : ∃ b Y, b < 2 ^ 64 ∧ y = b + 2 ^ 64 * Y :=
    ⟨y % 2 ^ 64, y / 2 ^ 64, Nat.mod_lt _ (Nat.two_pow_pos 64), (Nat.mod_add_div y _).symm⟩
  have hxm : (a + 2 ^ 64 * X) % 2 ^ 64 = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hym : (b + 2 ^ 64 * Y) % 2 ^ 64 = b := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have hxd : (a + 2 ^ 64 * X) / 2 ^ 64 = X := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt ha, Nat.zero_add]
  have hyd : (b + 2 ^ 64 * Y) / 2 ^ 64 = Y := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt hb, Nat.zero_add]
  have hp : (a + 2 ^ 64 * X) * (b + 2 ^ 64 * Y) = a * b + 2 ^ 64 * (a * Y + X * b + 2 ^ 64 * (X * Y)) := by ring
  have hpd : (a + 2 ^ 64 * X) * (b + 2 ^ 64 * Y) / 2 ^ 64 = a * b / 2 ^ 64 + (a * Y + X * b + 2 ^ 64 * (X * Y)) := by
    rw [hp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64)]
  rw [hxm, hym, hxd, hyd, hpd]
  have e : a * b / 2 ^ 64 + (a + 2 ^ 64 * X) * Y + X * (b + 2 ^ 64 * Y) =
      a * b / 2 ^ 64 + (a * Y + X * b + 2 ^ 64 * (X * Y)) + 2 ^ 64 * (X * Y) := by ring
  rw [e, Nat.add_mul_mod_self_left]

/-! ### The extension of a word, the truncation to a word -/

theorem bv_zext128 (w : Nat) (hw : Width4 w) (a : BitVec w) :
    (a.setWidth 128).setWidth 64 = a.setWidth 64 ∧ (a.setWidth 128).extractLsb' 64 64 = 0#64 := by
  rcases hw with rfl | rfl | rfl | rfl <;> constructor <;> bv_decide

theorem bv_sext128 (w : Nat) (hw : Width4 w) (a : BitVec w) :
    (a.signExtend 128).setWidth 64 = a.signExtend 64 ∧
      (a.signExtend 128).extractLsb' 64 64 = ((0 : UInt64) - (UInt64.ofBitVec (a.signExtend 64) >>> 63)).toBitVec := by
  rcases hw with rfl | rfl | rfl | rfl <;> constructor <;> bv_decide

/-- The word of the sign -/
def signW (a : L.Word) : L.Word := (0 : L.Word) - (a >>> (63 : L.Word))

theorem pval_signE (loc : L.Locals) (a : L.Expr) : pval loc (signE a) = signW (pval loc a) := rfl

theorem pval_extL (loc : L.Locals) (signed : Bool) (a : L.Expr) :
    (extL signed 2 a).map (pval loc) = [pval loc a, if signed then signW (pval loc a) else 0] := by
  cases signed <;> simp [extL, pval_signE, pval_word]

/-! ### The shifts by a constant -/

def sarWord (a : L.Word) (j : Nat) : L.Word :=
  ((a + UInt64.ofNat (2 ^ 63)) >>> UInt64.ofNat j) - UInt64.ofNat (2 ^ 63 / 2 ^ j)

def shlW (k : Nat) : List L.Word → List L.Word
  | [a₀, a₁] =>
    if k = 0 then [a₀, a₁]
    else if k < 64 then [a₀ <<< UInt64.ofNat k, (a₁ <<< UInt64.ofNat k) ||| (a₀ >>> UInt64.ofNat (64 - k))]
    else [UInt64.ofNat 0, a₀ <<< UInt64.ofNat (k - 64)]
  | _ => []

def shrW (k : Nat) : List L.Word → List L.Word
  | [a₀, a₁] =>
    if k = 0 then [a₀, a₁]
    else if k < 64 then [(a₀ >>> UInt64.ofNat k) ||| (a₁ <<< UInt64.ofNat (64 - k)), a₁ >>> UInt64.ofNat k]
    else [a₁ >>> UInt64.ofNat (k - 64), UInt64.ofNat 0]
  | _ => []

def sarW (k : Nat) : List L.Word → List L.Word
  | [a₀, a₁] =>
    if k = 0 then [a₀, a₁]
    else if k < 64 then [(a₀ >>> UInt64.ofNat k) ||| (a₁ <<< UInt64.ofNat (64 - k)), sarWord a₁ k]
    else [sarWord a₁ (k - 64), sarWord a₁ 63]
  | _ => []

theorem pval_shiftL (loc : L.Locals) (k : Nat) (as : List L.Expr) (h : as.length = 2) :
    (shlL k as).map (pval loc) = shlW k (as.map (pval loc)) ∧
    (shrL k as).map (pval loc) = shrW k (as.map (pval loc)) ∧
    (sarL k as).map (pval loc) = sarW k (as.map (pval loc)) := by
  match as, h with
  | [a₀, a₁], _ =>
    refine ⟨?_, ?_, ?_⟩ <;> simp only [shlL, shrL, sarL, shlW, shrW, sarW] <;> split_ifs <;> rfl

theorem shift_eq128 (x : BitVec 128) (k : Nat) (hk : k < 128) :
    x <<< k = x <<< (UInt64.ofNat k).toBitVec ∧ x >>> k = x >>> (UInt64.ofNat k).toBitVec ∧
      x.sshiftRight k = x.sshiftRight' (UInt64.ofNat k).toBitVec := by
  have e : (UInt64.ofNat k).toBitVec.toNat = k := by
    rw [UInt64.toNat_toBitVec, toNat_ofNat64, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.shiftLeft_eq', e]
  · rw [BitVec.ushiftRight_eq', e]
  · rw [BitVec.sshiftRight_eq', e]

theorem ofNat_sub64 (k : Nat) (hk : k ≤ 64) : UInt64.ofNat (64 - k) = 64 - UInt64.ofNat k := by
  rw [UInt64.ofNat_sub hk]; rfl

theorem ofNat_subk (k : Nat) (hk : 64 ≤ k) : UInt64.ofNat (k - 64) = UInt64.ofNat k - 64 := by
  rw [UInt64.ofNat_sub hk]; rfl

theorem bv_shl128 (x : BitVec 128) (k : UInt64) (h0 : 0 < k) (h64 : k < 64) :
    UInt64.ofBitVec ((x <<< k.toBitVec).setWidth 64) = UInt64.ofBitVec (x.setWidth 64) <<< k ∧
    UInt64.ofBitVec ((x <<< k.toBitVec).extractLsb' 64 64) =
      (UInt64.ofBitVec (x.extractLsb' 64 64) <<< k) ||| (UInt64.ofBitVec (x.setWidth 64) >>> (64 - k)) := by
  constructor <;> bv_decide

theorem bv_shl128_hi (x : BitVec 128) (k : UInt64) (h64 : 64 ≤ k) (h128 : k < 128) :
    UInt64.ofBitVec ((x <<< k.toBitVec).setWidth 64) = 0 ∧
    UInt64.ofBitVec ((x <<< k.toBitVec).extractLsb' 64 64) = UInt64.ofBitVec (x.setWidth 64) <<< (k - 64) := by
  constructor <;> bv_decide

theorem bv_shr128 (x : BitVec 128) (k : UInt64) (h0 : 0 < k) (h64 : k < 64) :
    UInt64.ofBitVec ((x >>> k.toBitVec).setWidth 64) =
      (UInt64.ofBitVec (x.setWidth 64) >>> k) ||| (UInt64.ofBitVec (x.extractLsb' 64 64) <<< (64 - k)) ∧
    UInt64.ofBitVec ((x >>> k.toBitVec).extractLsb' 64 64) = UInt64.ofBitVec (x.extractLsb' 64 64) >>> k := by
  constructor <;> bv_decide

theorem bv_shr128_hi (x : BitVec 128) (k : UInt64) (h64 : 64 ≤ k) (h128 : k < 128) :
    UInt64.ofBitVec ((x >>> k.toBitVec).setWidth 64) = UInt64.ofBitVec (x.extractLsb' 64 64) >>> (k - 64) ∧
    UInt64.ofBitVec ((x >>> k.toBitVec).extractLsb' 64 64) = 0 := by
  constructor <;> bv_decide

theorem bv_sar128 (x : BitVec 128) (k : UInt64) (h0 : 0 < k) (h64 : k < 64) :
    UInt64.ofBitVec ((x.sshiftRight' k.toBitVec).setWidth 64) =
      (UInt64.ofBitVec (x.setWidth 64) >>> k) ||| (UInt64.ofBitVec (x.extractLsb' 64 64) <<< (64 - k)) ∧
    UInt64.ofBitVec ((x.sshiftRight' k.toBitVec).extractLsb' 64 64) =
      ((UInt64.ofBitVec (x.extractLsb' 64 64) + 0x8000000000000000) >>> k) - ((0x8000000000000000 : UInt64) >>> k) := by
  constructor <;> bv_decide

theorem bv_sar128_hi (x : BitVec 128) (k : UInt64) (h64 : 64 ≤ k) (h128 : k < 128) :
    UInt64.ofBitVec ((x.sshiftRight' k.toBitVec).setWidth 64) =
      ((UInt64.ofBitVec (x.extractLsb' 64 64) + 0x8000000000000000) >>> (k - 64)) -
        ((0x8000000000000000 : UInt64) >>> (k - 64)) ∧
    UInt64.ofBitVec ((x.sshiftRight' k.toBitVec).extractLsb' 64 64) =
      ((UInt64.ofBitVec (x.extractLsb' 64 64) + 0x8000000000000000) >>> (63 : UInt64)) -
        ((0x8000000000000000 : UInt64) >>> (63 : UInt64)) := by
  constructor <;> bv_decide

theorem sarWord_eq (a : L.Word) (j : Nat) (hj : j < 64) :
    sarWord a j = ((a + 0x8000000000000000) >>> UInt64.ofNat j) -
      ((0x8000000000000000 : UInt64) >>> UInt64.ofNat j) := by
  simp only [sarWord]
  congr 1
  apply UInt64.toNat_inj.mp
  have h1 : 2 ^ 63 / 2 ^ j < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  rw [toNat_ofNat64, Nat.mod_eq_of_lt h1, UInt64.toNat_shiftRight, toNat_ofNat64,
    Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt hj, Nat.shiftRight_eq_div_pow]
  rfl

theorem limbs_shl (x : BitVec 128) (k : Nat) (hk : k < 128) :
    limbsOf 2 (x <<< k).toNat = shlW k (limbsOf 2 x.toNat) := by
  rw [(shift_eq128 x k hk).1, limbs2_bv, limbs2_bv]
  simp only [shlW]
  split_ifs with h0 h64
  · subst h0; simp
  · have hk0 : (0 : UInt64) < UInt64.ofNat k := by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat64, Nat.mod_eq_of_lt (by omega)]; simp; omega
    have hk64 : UInt64.ofNat k < 64 := by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat64, Nat.mod_eq_of_lt (by omega)]; simpa using h64
    obtain ⟨e0, e1⟩ := bv_shl128 x _ hk0 hk64
    rw [e0, e1, ofNat_sub64 k (by omega)]
  · have hk64 : (64 : UInt64) ≤ UInt64.ofNat k := by
      rw [UInt64.le_iff_toNat_le, toNat_ofNat64, Nat.mod_eq_of_lt (by omega)]; simp; omega
    have hk128 : UInt64.ofNat k < 128 := by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat64, Nat.mod_eq_of_lt (by omega)]; simpa using hk
    obtain ⟨e0, e1⟩ := bv_shl128_hi x _ hk64 hk128
    rw [e0, e1, ofNat_subk k (by omega)]; rfl

theorem limbs_shr (x : BitVec 128) (k : Nat) (hk : k < 128) :
    limbsOf 2 (x >>> k).toNat = shrW k (limbsOf 2 x.toNat) := by
  rw [(shift_eq128 x k hk).2.1, limbs2_bv, limbs2_bv]
  simp only [shrW]
  split_ifs with h0 h64
  · subst h0; simp
  · have hk0 : (0 : UInt64) < UInt64.ofNat k := by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat64, Nat.mod_eq_of_lt (by omega)]; simp; omega
    have hk64 : UInt64.ofNat k < 64 := by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat64, Nat.mod_eq_of_lt (by omega)]; simpa using h64
    obtain ⟨e0, e1⟩ := bv_shr128 x _ hk0 hk64
    rw [e0, e1, ofNat_sub64 k (by omega)]
  · have hk64 : (64 : UInt64) ≤ UInt64.ofNat k := by
      rw [UInt64.le_iff_toNat_le, toNat_ofNat64, Nat.mod_eq_of_lt (by omega)]; simp; omega
    have hk128 : UInt64.ofNat k < 128 := by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat64, Nat.mod_eq_of_lt (by omega)]; simpa using hk
    obtain ⟨e0, e1⟩ := bv_shr128_hi x _ hk64 hk128
    rw [e0, e1, ofNat_subk k (by omega)]; rfl

theorem limbs_sar (x : BitVec 128) (k : Nat) (hk : k < 128) :
    limbsOf 2 (x.sshiftRight k).toNat = sarW k (limbsOf 2 x.toNat) := by
  rw [(shift_eq128 x k hk).2.2, limbs2_bv, limbs2_bv]
  simp only [sarW]
  split_ifs with h0 h64
  · subst h0; simp
  · have hk0 : (0 : UInt64) < UInt64.ofNat k := by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat64, Nat.mod_eq_of_lt (by omega)]; simp; omega
    have hk64 : UInt64.ofNat k < 64 := by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat64, Nat.mod_eq_of_lt (by omega)]; simpa using h64
    obtain ⟨e0, e1⟩ := bv_sar128 x _ hk0 hk64
    rw [e0, e1, ofNat_sub64 k (by omega), sarWord_eq _ k h64]
  · have hk64 : (64 : UInt64) ≤ UInt64.ofNat k := by
      rw [UInt64.le_iff_toNat_le, toNat_ofNat64, Nat.mod_eq_of_lt (by omega)]; simp; omega
    have hk128 : UInt64.ofNat k < 128 := by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat64, Nat.mod_eq_of_lt (by omega)]; simpa using hk
    obtain ⟨e0, e1⟩ := bv_sar128_hi x _ hk64 hk128
    rw [e0, e1, sarWord_eq _ (k - 64) (by omega), sarWord_eq _ 63 (by omega), ofNat_subk k (by omega)]
    rfl

/-! ### The signed order on two limbs -/

theorem bv_slt128 (x y : BitVec 128) :
    x.slt y = ((x.extractLsb' 64 64).slt (y.extractLsb' 64 64) ||
      (x.extractLsb' 64 64 == y.extractLsb' 64 64 && (x.setWidth 64).ult (y.setWidth 64))) := by
  bv_decide

theorem bv_ult128 (x y : BitVec 128) :
    x.ult y = ((x.extractLsb' 64 64).ult (y.extractLsb' 64 64) ||
      (x.extractLsb' 64 64 == y.extractLsb' 64 64 && (x.setWidth 64).ult (y.setWidth 64))) := by
  bv_decide


/-! ## The operations of the IR on the wide scalars -/

theorem wide_cases (ty : ScalarTy) (h : wide ty = true) : ty = .u .U128 ∨ ty = .i .I128 := by
  cases ty with
  | u t => cases t <;> simp_all [wide, bitsOf]
  | i t => cases t <;> simp_all [wide, bitsOf]

theorem not_wide (ty : ScalarTy) (h : wide ty = false) : bitsOf ty < 128 := by
  cases ty with
  | u t => cases t <;> simp_all [wide, bitsOf]
  | i t => cases t <;> simp_all [wide, bitsOf]

theorem scalarNat_lt (ty : ScalarTy) (h : wide ty = true) (x : ty.denote) : scalarNat ty x < 2 ^ 128 := by
  rcases wide_cases ty h with rfl | rfl
  · exact x.bv.isLt
  · exact x.bv.isLt

theorem limbs_uLit (ty : UScalarTy) (h : wide (.u ty) = true) (n : Nat) (hn : n ≤ UScalar.cMax ty) :
    limbsOf 2 (scalarNat (.u ty) (UScalar.ofNat n hn)) = limbsOf 2 n := by
  rcases wide_cases _ h with h' | h' <;> cases h'
  show limbsOf 2 (UScalar.ofNat n hn).bv.toNat = _
  rw [UScalar.bv_toNat, UScalar.ofNatCore_val_eq]

theorem limbs_iLit (ty : IScalarTy) (h : wide (.i ty) = true) (n : Int)
    (hn : IScalar.cMin ty ≤ n ∧ n ≤ IScalar.cMax ty) :
    limbsOf 2 (scalarNat (.i ty) (IScalar.ofInt n hn)) = limbsOf 2 (twosOf 128 n) := by
  rcases wide_cases _ h with h' | h' <;> cases h'
  show limbsOf 2 (IScalar.ofInt n hn).bv.toNat = _
  have hv : (IScalar.ofInt n hn).bv.toInt = n := IScalar.ofInt_val_eq _
  have hbv : (IScalar.ofInt n hn).bv = BitVec.ofInt _ n := by
    conv => rhs; rw [← hv]
    rw [BitVec.ofInt_toInt]
  rw [hbv, BitVec.toNat_ofInt]
  rfl

/-- The bitwise operations on the naturals (the others: none, see `ScalarBitop.bitwise`) -/
def bitNat : ScalarBitop → Nat → Nat → Nat
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | _, _, _ => 0

theorem scalarNat_bitop (op : ScalarBitop) (hop : op.bitwise = true) (ty : ScalarTy) (x y : ty.denote) :
    scalarNat ty (op.denote ty x y) = bitNat op (scalarNat ty x) (scalarNat ty y) := by
  cases op <;> simp [ScalarBitop.bitwise] at hop <;>
    cases ty <;> simp [ScalarBitop.denote, scalarNat, bitNat] <;> rfl

theorem limbs_bitop (op : ScalarBitop) (hop : op.bitwise = true) (ty : ScalarTy) (x y : ty.denote) :
    bitW (bitop op) (limbsOf 2 (scalarNat ty x)) (limbsOf 2 (scalarNat ty y)) =
      limbsOf 2 (scalarNat ty (op.denote ty x y)) := by
  rw [scalarNat_bitop op hop]
  cases op
  · exact andW_limbsOf 2 _ _
  · exact orW_limbsOf 2 _ _
  · exact xorW_limbsOf 2 _ _
  all_goals simp [ScalarBitop.bitwise] at hop

theorem limbs_bitNot (ty : ScalarTy) (h : wide ty = true) (x : ty.denote) :
    notW (limbsOf 2 (scalarNat ty x)) = limbsOf 2 (scalarNat ty (ty.bitNot x)) := by
  rw [notW_limbsOf 2 _ (scalarNat_lt ty h x)]
  congr 1
  rcases wide_cases ty h with rfl | rfl
  · show _ = (~~~x.bv).toNat
    rw [BitVec.toNat_not]; rfl
  · show _ = (~~~x.bv).toNat
    rw [BitVec.toNat_not]; rfl

/-- The casts between the wide scalars keep the bits -/
theorem limbs_cast_ww (src tgt : ScalarTy) (hs : wide src = true) (ht : wide tgt = true) (x : src.denote) :
    limbsOf 2 (scalarNat tgt (ScalarTy.cast src tgt x)) = limbsOf 2 (scalarNat src x) := by
  rcases wide_cases src hs with rfl | rfl <;> rcases wide_cases tgt ht with rfl | rfl <;>
    simp [ScalarTy.cast, scalarNat, UScalar.cast, UScalar.hcast, IScalar.cast, IScalar.hcast] <;> rfl

theorem bv_zext128' (w : Nat) (hw : Width4 w) (a : BitVec w) :
    (a.zeroExtend 128).setWidth 64 = a.setWidth 64 ∧ (a.zeroExtend 128).extractLsb' 64 64 = 0#64 :=
  bv_zext128 w hw a

/-- The cast of a word-sized scalar to a wide one: the word, then the extension -/
theorem limbs_cast_nw (hplat : System.Platform.numBits = 64) (src tgt : ScalarTy) (hs : bitsOf src < 128)
    (ht : wide tgt = true) (x : src.denote) :
    limbsOf 2 (scalarNat tgt (ScalarTy.cast src tgt x)) =
      [scalarWord src x, if isSigned src then signW (scalarWord src x) else 0] := by
  have ht' := wide_cases tgt ht
  cases src with
  | u s =>
    obtain ⟨hw, _⟩ := UScalarTy.width4 hplat s hs
    obtain ⟨h₀, h₁⟩ := bv_zext128 _ hw x.bv
    rcases ht' with rfl | rfl
    · show limbsOf 2 (x.bv.zeroExtend 128).toNat = _
      rw [BitVec.zeroExtend_eq_setWidth]
      exact limbs2_eq _ _ _ h₀ (by rw [h₁]; rfl)
    · show limbsOf 2 (x.bv.zeroExtend 128).toNat = _
      rw [BitVec.zeroExtend_eq_setWidth]
      exact limbs2_eq _ _ _ h₀ (by rw [h₁]; rfl)
  | i s =>
    obtain ⟨hw, _⟩ := IScalarTy.width4 hplat s hs
    obtain ⟨h₀, h₁⟩ := bv_sext128 _ hw x.bv
    rcases ht' with rfl | rfl
    · show limbsOf 2 (x.bv.signExtend 128).toNat = _
      exact limbs2_eq _ _ _ h₀ (by rw [h₁]; rfl)
    · show limbsOf 2 (x.bv.signExtend 128).toNat = _
      exact limbs2_eq _ _ _ h₀ (by rw [h₁]; rfl)

/-- The cast of a wide scalar to a word-sized one: the normalisation of the low limb -/
theorem bv_cast_wn (w' : Nat) (hw' : Width4 w') (a : BitVec 128) :
    (a.setWidth w').setWidth 64 = (if w' ≥ 64 then a.setWidth 64 else a.setWidth 64 &&& BitVec.ofNat 64 (2 ^ w' - 1)) ∧
    (a.setWidth w').signExtend 64 = (if w' ≥ 64 then a.setWidth 64 else
        ((a.setWidth 64 &&& BitVec.ofNat 64 (2 ^ w' - 1)) ^^^ BitVec.ofNat 64 (2 ^ (w' - 1))) -
          BitVec.ofNat 64 (2 ^ (w' - 1))) ∧
    (a.signExtend w').setWidth 64 = (if w' ≥ 64 then a.setWidth 64 else a.setWidth 64 &&& BitVec.ofNat 64 (2 ^ w' - 1)) ∧
    (a.signExtend w').signExtend 64 = (if w' ≥ 64 then a.setWidth 64 else
        ((a.setWidth 64 &&& BitVec.ofNat 64 (2 ^ w' - 1)) ^^^ BitVec.ofNat 64 (2 ^ (w' - 1))) -
          BitVec.ofNat 64 (2 ^ (w' - 1))) := by
  rcases hw' with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> bv_decide

theorem limbs_head (v : Nat) : (limbsOf 2 v).headD 0 = UInt64.ofNat v := rfl

theorem word_cast_wn (hplat : System.Platform.numBits = 64) (src tgt : ScalarTy) (hs : wide src = true)
    (ht : bitsOf tgt < 128) (x : src.denote) :
    scalarWord tgt (ScalarTy.cast src tgt x) = normW tgt (UInt64.ofNat (scalarNat src x)) := by
  have hlo : ∀ (a : BitVec 128), UInt64.ofNat a.toNat = UInt64.ofBitVec (a.setWidth 64) := fun a => by
    apply UInt64.toNat_inj.mp
    rw [toNat_ofNat64, UInt64.toNat_ofBitVec, BitVec.toNat_setWidth]
  rcases wide_cases src hs with rfl | rfl
  · cases tgt with
    | u t =>
      obtain ⟨hw, hb⟩ := UScalarTy.width4 hplat t ht
      have := (bv_cast_wn _ hw x.bv).1
      simp only [scalarWord, ScalarTy.cast, UScalar.cast, scalarNat, normW_ofBitVec]
      rw [show x.bv.toNat = (x.bv : BitVec 128).toNat from rfl, hlo, normW_ofBitVec]
      apply ofBitVec_inj.mpr
      show (x.bv.zeroExtend t.numBits).setWidth 64 = _
      rw [BitVec.zeroExtend_eq_setWidth, this]
      simp only [normBV, isSigned, ← hb, Bool.false_eq_true, ↓reduceIte]
    | i t =>
      obtain ⟨hw, hb⟩ := IScalarTy.width4 hplat t ht
      have := (bv_cast_wn _ hw x.bv).2.1
      simp only [scalarWord, ScalarTy.cast, UScalar.hcast, scalarNat]
      rw [show x.bv.toNat = (x.bv : BitVec 128).toNat from rfl, hlo, normW_ofBitVec]
      apply ofBitVec_inj.mpr
      show (x.bv.zeroExtend t.numBits).signExtend 64 = _
      rw [BitVec.zeroExtend_eq_setWidth, this]
      simp only [normBV, isSigned, ← hb, ↓reduceIte]
  · cases tgt with
    | u t =>
      obtain ⟨hw, hb⟩ := UScalarTy.width4 hplat t ht
      have := (bv_cast_wn _ hw x.bv).2.2.1
      simp only [scalarWord, ScalarTy.cast, IScalar.hcast, scalarNat]
      rw [show x.bv.toNat = (x.bv : BitVec 128).toNat from rfl, hlo, normW_ofBitVec]
      apply ofBitVec_inj.mpr
      show (x.bv.signExtend t.numBits).setWidth 64 = _
      rw [this]
      simp only [normBV, isSigned, ← hb, Bool.false_eq_true, ↓reduceIte]
    | i t =>
      obtain ⟨hw, hb⟩ := IScalarTy.width4 hplat t ht
      have := (bv_cast_wn _ hw x.bv).2.2.2
      simp only [scalarWord, ScalarTy.cast, IScalar.cast, scalarNat]
      rw [show x.bv.toNat = (x.bv : BitVec 128).toNat from rfl, hlo, normW_ofBitVec]
      apply ofBitVec_inj.mpr
      show (x.bv.signExtend t.numBits).signExtend 64 = _
      rw [this]
      simp only [normBV, isSigned, ← hb, ↓reduceIte]

theorem limbs_castFromBool (tgt : ScalarTy) (ht : wide tgt = true) (b : Bool) :
    limbsOf 2 (scalarNat tgt (ScalarTy.castFromBool tgt b)) = [boolWord b, 0] := by
  rcases wide_cases tgt ht with rfl | rfl <;> cases b <;> rfl

/-! ### The comparisons of the wide scalars -/

theorem scalarNat_inj (ty : ScalarTy) (x y : ty.denote) : scalarNat ty x = scalarNat ty y ↔ x = y := by
  cases ty with
  | u t =>
    simp only [scalarNat]
    constructor
    · intro h; cases x; cases y; simp only [UScalar.mk.injEq]; exact BitVec.toNat_inj.mp h
    · rintro rfl; rfl
  | i t =>
    simp only [scalarNat]
    constructor
    · intro h; cases x; cases y; simp only [IScalar.mk.injEq]; exact BitVec.toNat_inj.mp h
    · rintro rfl; rfl

theorem wide_eq (ty : ScalarTy) (h : wide ty = true) (x y : ty.denote) :
    eqB (limbsOf 2 (scalarNat ty x)) (limbsOf 2 (scalarNat ty y)) = true ↔ x = y := by
  rw [eqB_limbsOf 1 _ _ (scalarNat_lt ty h x) (scalarNat_lt ty h y), decide_eq_true_eq]
  exact scalarNat_inj ty x y

theorem wide_lt_u (ty : UScalarTy) (h : wide (.u ty) = true) (x y : UScalar ty) :
    ltB .ult (limbsOf 2 (scalarNat (.u ty) x)) (limbsOf 2 (scalarNat (.u ty) y)) = decide (x.val < y.val) := by
  rw [ltB_limbsOf 1 _ _ (scalarNat_lt _ h x) (scalarNat_lt _ h y)]
  rfl

theorem toInt64_lt (a b : L.Word) : L.Cmp.eval .slt a b = a.toBitVec.slt b.toBitVec := by
  simp only [L.Cmp.eval, Int64.lt_iff_toBitVec_slt, UInt64.toBitVec_toInt64, BitVec.slt_eq_decide, decide_eq_true_eq]

theorem ofBitVec_beq (a b : BitVec 64) : (UInt64.ofBitVec a == UInt64.ofBitVec b) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have : UInt64.ofBitVec a ≠ UInt64.ofBitVec b := fun e => h (congrArg UInt64.toBitVec e)
    simp [h, this]

theorem ofBitVec_ult (a b : BitVec 64) : L.Cmp.eval .ult (UInt64.ofBitVec a) (UInt64.ofBitVec b) = a.ult b := by
  simp only [L.Cmp.eval, UInt64.lt_iff_toBitVec_lt, UInt64.toBitVec_ofBitVec, BitVec.ult_eq_decide, BitVec.lt_def]

theorem wide_lt_i (ty : IScalarTy) (h : wide (.i ty) = true) (x y : IScalar ty) :
    ltB .slt (limbsOf 2 (scalarNat (.i ty) x)) (limbsOf 2 (scalarNat (.i ty) y)) = decide (x.val < y.val) := by
  rcases wide_cases _ h with h' | h' <;> cases h'
  have e1 : decide (x.val < y.val) = (x.bv : BitVec 128).slt (y.bv : BitVec 128) := by
    rw [BitVec.slt_eq_decide]; rfl
  rw [e1, bv_slt128]
  show ltB .slt (limbsOf 2 (x.bv : BitVec 128).toNat) (limbsOf 2 (y.bv : BitVec 128).toNat) = _
  rw [limbs2_bv, limbs2_bv]
  simp only [ltB, eqB, toInt64_lt, UInt64.toBitVec_ofBitVec, ofBitVec_beq, ofBitVec_ult]

end Aeneas.Deep.CompileLCorrect

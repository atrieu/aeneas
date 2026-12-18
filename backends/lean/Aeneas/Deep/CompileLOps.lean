module
public import Aeneas.Deep.CompileLScalars
public import Aeneas.Deep.CompileLLimbs
public import Aeneas.Deep.Unchecked
@[expose] public section

/-! # The words of the checked scalar operations (phase L.3)

The statements `scalarBinop` and `neg` of the IR are the checked operations: wrapping
(`+ - *`) or undefined where the checked one fails (the shifts, the divisions, the
negation; `ScalarBinop.denoteU`). On the runs where they return, the word of the result is
the operation the compiler emits on the words (`scalarOp`): the normalised operation, the
division routines on the words, the arithmetic shift of a sign-extended word. -/

namespace Aeneas.Deep.CompileLCorrect

open Aeneas.Std Aeneas.Deep.CompileL

theorem ofResult_fail {α : Type} (e : Error) : Option.ofResult (Result.fail e : Result α) = none := by
  simp [Option.ofResult, Result.match.fail]

theorem ofBitVec_shl (a b : BitVec 64) :
    UInt64.ofBitVec a <<< UInt64.ofBitVec b = UInt64.ofBitVec (a <<< (b % 64#64)) := rfl
theorem ofBitVec_shr (a b : BitVec 64) :
    UInt64.ofBitVec a >>> UInt64.ofBitVec b = UInt64.ofBitVec (a >>> (b % 64#64)) := rfl
theorem ofBitVec_div (a b : BitVec 64) : UInt64.ofBitVec a / UInt64.ofBitVec b = UInt64.ofBitVec (a / b) := rfl
theorem ofBitVec_mod (a b : BitVec 64) : UInt64.ofBitVec a % UInt64.ofBitVec b = UInt64.ofBitVec (a % b) := rfl

/-- The sign of a word as a mask (`sgnMask`) -/
def maskWord (w : L.Word) : L.Word := UInt64.ofNat 0 - w >>> UInt64.ofNat 63

/-- A word with a sign mask applied (`absE`) -/
def absWord (w m : L.Word) : L.Word := (w ^^^ m) - m

theorem pval_sgnMask (loc : L.Locals) (e : L.Expr) : pval loc (sgnMask e) = maskWord (pval loc e) := rfl

theorem pval_absE (loc : L.Locals) (e m : L.Expr) : pval loc (absE e m) = absWord (pval loc e) (pval loc m) := rfl

/-- The sign mask of the result of a signed division (`divSign`) -/
def divSignW (op : ScalarBinop) (a b : L.Word) : L.Word :=
  match op with
  | .div => maskWord a ^^^ maskWord b
  | _ => maskWord a

theorem pval_divSign (loc : L.Locals) (op : ScalarBinop) (a b : L.Expr) :
    pval loc (divSign op a b) = divSignW op (pval loc a) (pval loc b) := by
  cases op <;> rfl

theorem maskWord_ofBitVec (a : BitVec 64) :
    maskWord (UInt64.ofBitVec a) = UInt64.ofBitVec (0#64 - (a >>> (63#64 % 64#64))) := rfl

theorem absWord_ofBitVec (a m : BitVec 64) :
    absWord (UInt64.ofBitVec a) (UInt64.ofBitVec m) = UInt64.ofBitVec ((a ^^^ m) - m) := rfl

/-! ## Bit-vector facts -/

section
variable {w : Nat} (hw : Width4 w)
include hw

theorem bv_shl_u (a : BitVec w) (t : BitVec 64) (ht : t.ult (BitVec.ofNat 64 w) = true) :
    (a <<< t.toNat).setWidth 64 = (a.setWidth 64 <<< (t % 64#64)) &&& BitVec.ofNat 64 (2 ^ w - 1) := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide

theorem bv_shl_i (a : BitVec w) (t : BitVec 64) (ht : t.ult (BitVec.ofNat 64 w) = true) :
    (a <<< t.toNat).signExtend 64 =
      (((a.signExtend 64 <<< (t % 64#64)) &&& BitVec.ofNat 64 (2 ^ w - 1)) ^^^ BitVec.ofNat 64 (2 ^ (w - 1))) -
        BitVec.ofNat 64 (2 ^ (w - 1)) := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide

theorem bv_shr_u (a : BitVec w) (t : BitVec 64) (ht : t.ult (BitVec.ofNat 64 w) = true) :
    (a >>> t.toNat).setWidth 64 = a.setWidth 64 >>> (t % 64#64) := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide

theorem bv_shr_i (a : BitVec w) (t : BitVec 64) (ht : t.ult (BitVec.ofNat 64 w) = true) :
    (a.sshiftRight t.toNat).signExtend 64 =
      ((a.signExtend 64 + BitVec.ofNat 64 (2 ^ 63)) >>> (t % 64#64)) - (BitVec.ofNat 64 (2 ^ 63) >>> (t % 64#64)) := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide


/-- The magnitude of a sign-extended word (phase L.5, the signed divisions): the zero
extension of the magnitude -/
theorem bv_abs_sext (a : BitVec w) :
    (a.signExtend 64 ^^^ (0#64 - (a.signExtend 64 >>> (63#64 % 64#64)))) -
      (0#64 - (a.signExtend 64 >>> (63#64 % 64#64))) = (if a.msb then -a else a).setWidth 64 := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide

theorem bv_abs_ne (a : BitVec w) (h : a ≠ 0#w) : (if a.msb then -a else a).setWidth 64 ≠ 0#64 := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide

/-- The sign of a quotient applied to the word of its magnitude `u`, normalised -/
theorem bv_sdiv_word (a b u : BitVec w) :
    (if a.msb = b.msb then u else -u).signExtend 64 =
      ((((u.setWidth 64 ^^^ ((0#64 - (a.signExtend 64 >>> (63#64 % 64#64))) ^^^
          (0#64 - (b.signExtend 64 >>> (63#64 % 64#64))))) -
        ((0#64 - (a.signExtend 64 >>> (63#64 % 64#64))) ^^^ (0#64 - (b.signExtend 64 >>> (63#64 % 64#64))))) &&&
          BitVec.ofNat 64 (2 ^ w - 1)) ^^^ BitVec.ofNat 64 (2 ^ (w - 1))) - BitVec.ofNat 64 (2 ^ (w - 1)) := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide

/-- The sign of a remainder applied to the word of its magnitude `u`, normalised -/
theorem bv_srem_word (a u : BitVec w) :
    (if a.msb then -u else u).signExtend 64 =
      ((((u.setWidth 64 ^^^ (0#64 - (a.signExtend 64 >>> (63#64 % 64#64)))) -
        (0#64 - (a.signExtend 64 >>> (63#64 % 64#64)))) &&& BitVec.ofNat 64 (2 ^ w - 1)) ^^^
          BitVec.ofNat 64 (2 ^ (w - 1))) - BitVec.ofNat 64 (2 ^ (w - 1)) := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide

end

theorem bv_udiv {w : Nat} (hle : w ≤ 64) (a b : BitVec w) : (a / b).setWidth 64 = a.setWidth 64 / b.setWidth 64 := by
  apply BitVec.toNat_inj.mp
  have h2 : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hle
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_udiv]
  rw [Nat.mod_eq_of_lt (show a.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a.toNat / b.toNat < 2 ^ 64 from Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]

theorem bv_umod {w : Nat} (hle : w ≤ 64) (a b : BitVec w) : (a % b).setWidth 64 = a.setWidth 64 % b.setWidth 64 := by
  apply BitVec.toNat_inj.mp
  have h2 : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hle
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_umod]
  rw [Nat.mod_eq_of_lt (show a.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a.toNat % b.toNat < 2 ^ 64 from Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega))]

theorem toNat_of_toInt_nonneg {n : Nat} (x : BitVec n) (h : 0 ≤ x.toInt) : x.toNat = x.toInt.toNat := by
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  by_cases hlt : 2 * x.toNat < 2 ^ n
  · simp only [eq_true hlt, ↓reduceIte, Int.toNat_natCast]
  · simp only [eq_false hlt, ↓reduceIte] at h
    exfalso
    have := x.isLt
    omega

/-! ## The words of the operations -/

section
variable (hplat : System.Platform.numBits = 64)
include hplat

/-- The wrapping subtraction -/
theorem scalarWord_sub (ty : ScalarTy) (h : bitsOf ty < 128) (x y : ty.denote) :
    scalarWord ty ((ScalarBinop.denoteU .sub ty x y).getD x) = normW ty (scalarWord ty x - scalarWord ty y) := by
  cases ty with
  | u ty =>
    obtain ⟨hw, hb⟩ := UScalarTy.width4 hplat ty h
    simp only [ScalarBinop.denoteU, Option.getD_some, scalarWord, ofBitVec_sub, normW_ofBitVec]
    apply ofBitVec_inj.mpr
    show (x.bv - y.bv).setWidth 64 = normBV (.u ty) (x.bv.setWidth 64 - y.bv.setWidth 64)
    rw [bv_sub_u _ hw x.bv y.bv]
    simp only [normBV, isSigned, ← hb, Bool.false_eq_true, ↓reduceIte]
    rcases hw with h | h | h | h <;> (simp [h]; try bv_decide)
  | i ty =>
    obtain ⟨hw, hb⟩ := IScalarTy.width4 hplat ty h
    simp only [ScalarBinop.denoteU, Option.getD_some, scalarWord, ofBitVec_sub, normW_ofBitVec]
    apply ofBitVec_inj.mpr
    show (x.bv - y.bv).signExtend 64 = normBV (.i ty) (x.bv.signExtend 64 - y.bv.signExtend 64)
    rw [bv_sub_i _ hw x.bv y.bv]
    simp only [normBV, isSigned, ← hb, ↓reduceIte]
    rcases hw with h | h | h | h <;> (simp [h]; try bv_decide)

/-- The wrapping multiplication -/
theorem scalarWord_mul (ty : ScalarTy) (h : bitsOf ty < 128) (x y : ty.denote) :
    scalarWord ty ((ScalarBinop.denoteU .mul ty x y).getD x) = normW ty (scalarWord ty x * scalarWord ty y) := by
  cases ty with
  | u ty =>
    obtain ⟨hw, hb⟩ := UScalarTy.width4 hplat ty h
    simp only [ScalarBinop.denoteU, Option.getD_some, scalarWord, ofBitVec_mul, normW_ofBitVec]
    apply ofBitVec_inj.mpr
    show (x.bv * y.bv).setWidth 64 = normBV (.u ty) (x.bv.setWidth 64 * y.bv.setWidth 64)
    rw [bv_mul_u _ hw x.bv y.bv]
    simp only [normBV, isSigned, ← hb, Bool.false_eq_true, ↓reduceIte]
    rcases hw with h | h | h | h <;> (simp [h]; try bv_decide)
  | i ty =>
    obtain ⟨hw, hb⟩ := IScalarTy.width4 hplat ty h
    simp only [ScalarBinop.denoteU, Option.getD_some, scalarWord, ofBitVec_mul, normW_ofBitVec]
    apply ofBitVec_inj.mpr
    show (x.bv * y.bv).signExtend 64 = normBV (.i ty) (x.bv.signExtend 64 * y.bv.signExtend 64)
    rw [bv_mul_i _ hw x.bv y.bv]
    simp only [normBV, isSigned, ← hb, ↓reduceIte]
    rcases hw with h | h | h | h <;> (simp [h]; try bv_decide)

/-- The wrapping arithmetic of the pure operations (`ScalarBitop.wadd`, …): the operation on the
words, normalised -/
theorem scalarWord_wrap (op : ScalarBitop) (hop : op.bitwise = false) (ty : ScalarTy)
    (h : bitsOf ty < 128) (x y : ty.denote) :
    scalarWord ty (op.denote ty x y) = normW ty ((bitop op).eval (scalarWord ty x) (scalarWord ty y)) := by
  cases op
  case and | or | xor => simp [ScalarBitop.bitwise] at hop
  case wadd => cases ty <;> exact scalarWord_add hplat _ h x y
  case wsub => cases ty <;> exact scalarWord_sub hplat _ h x y
  case wmul => cases ty <;> exact scalarWord_mul hplat _ h x y

/-! ### The shifts -/

/-- The amount of a shift, as a number: the value of the scalar, when it is non-negative -/
def amountR : (rhs : ScalarTy) → rhs.denote → Option Nat
  | .u _, y => some y.val
  | .i _, y => if 0 ≤ y.val then some y.val.toNat else none

omit hplat in
theorem shl_u_eq (t : UScalarTy) (r : ScalarTy) (x : UScalar t) (y : r.denote) :
    ScalarBinop.denote (.shl r) (.u t) x y =
      (match amountR r y with | some s => x.shiftLeft s | none => .fail .integerOverflow) := by
  cases r with
  | u r => rfl
  | i r =>
    show UScalar.shiftLeft_IScalar x y = _
    simp only [UScalar.shiftLeft_IScalar, amountR, IScalar.toNat]
    split <;> rfl

omit hplat in
theorem shl_i_eq (t : IScalarTy) (r : ScalarTy) (x : IScalar t) (y : r.denote) :
    ScalarBinop.denote (.shl r) (.i t) x y =
      (match amountR r y with | some s => x.shiftLeft s | none => .fail .integerOverflow) := by
  cases r with
  | u r => rfl
  | i r =>
    show IScalar.shiftLeft_IScalar x y = _
    simp only [IScalar.shiftLeft_IScalar, amountR, IScalar.toNat]
    split <;> rfl

omit hplat in
theorem shr_u_eq (t : UScalarTy) (r : ScalarTy) (x : UScalar t) (y : r.denote) :
    ScalarBinop.denote (.shr r) (.u t) x y =
      (match amountR r y with | some s => x.shiftRight s | none => .fail .integerOverflow) := by
  cases r with
  | u r => rfl
  | i r =>
    show UScalar.shiftRight_IScalar x y = _
    simp only [UScalar.shiftRight_IScalar, amountR, IScalar.toNat]
    split <;> rfl

omit hplat in
theorem shr_i_eq (t : IScalarTy) (r : ScalarTy) (x : IScalar t) (y : r.denote) :
    ScalarBinop.denote (.shr r) (.i t) x y =
      (match amountR r y with | some s => x.shiftRight s | none => .fail .integerOverflow) := by
  cases r with
  | u r => rfl
  | i r =>
    show IScalar.shiftRight_IScalar x y = _
    simp only [IScalar.shiftRight_IScalar, amountR, IScalar.toNat]
    split <;> rfl

/-- The word of the amount of a shift is the amount -/
theorem amount_word (r : ScalarTy) (hr : bitsOf r < 128) (y : r.denote) (s : Nat) (h : amountR r y = some s) :
    (scalarWord r y).toBitVec.toNat = s := by
  cases r with
  | u r =>
    simp only [amountR, Option.some.injEq] at h
    subst h
    exact uscalar_toNat hplat r hr y
  | i r =>
    simp only [amountR] at h
    split at h
    · rename_i hy
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨_, _, hle⟩ := width hplat (.i r) hr
      have hle' : r.numBits ≤ 64 := hle
      simp only [scalarWord, UInt64.toBitVec_ofBitVec]
      rw [toNat_of_toInt_nonneg _ (by rw [BitVec.toInt_signExtend_of_le hle']; exact hy),
        BitVec.toInt_signExtend_of_le hle']
      rfl
    · cases h

omit hplat in
/-- The bound on the amount, as the comparison of the words -/
theorem amount_ult (w : Nat) (hle : w ≤ 64) (t : BitVec 64) (s : Nat) (hs : t.toNat = s) (hlt : s < w) :
    t.ult (BitVec.ofNat 64 w) = true := by
  rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hle; omega)]
  exact decide_eq_true (hs ▸ hlt)

/-- The checked shift left: the normalised shift of the words -/
theorem scalarWord_shl (ty r : ScalarTy) (h : bitsOf ty < 128) (hr : bitsOf r < 128) (x : ty.denote) (y : r.denote)
    (v : ty.denote) (hv : ScalarBinop.denoteU (.shl r) ty x y = some v) :
    scalarWord ty v = normW ty (scalarWord ty x <<< scalarWord r y) := by
  obtain ⟨hw, hb, hle⟩ := width hplat ty h
  cases ty with
  | u t =>
    have hw' : Width4 t.numBits := hw
    have hle' : t.numBits ≤ 64 := hle
    have hb' : t.numBits = bitsOf (.u t) := hb
    simp only [ScalarBinop.denoteU, shl_u_eq] at hv
    cases ha : amountR r y with
    | none => rw [ha] at hv; simp only [ofResult_fail] at hv; cases hv
    | some s =>
      rw [ha] at hv
      simp only [UScalar.shiftLeft] at hv
      split at hv
      · rename_i hlt
        rw [ofResult_eq_some, Result.ok.injEq] at hv
        subst hv
        have hs := amount_word hplat r hr y s ha
        generalize scalarWord r y = tw at hs ⊢
        rw [← UInt64.ofBitVec_toBitVec tw]
        simp only [scalarWord, BitVec.shiftLeft_eq]
        rw [ofBitVec_shl, normW_ofBitVec]
        apply ofBitVec_inj.mpr
        rw [← hs, bv_shl_u hw' _ _ (amount_ult _ hle' _ _ hs hlt)]
        generalize BitVec.setWidth 64 x.bv <<< (tw.toBitVec % 64#64) = z
        simp only [normBV, isSigned, ← hb', Bool.false_eq_true, ↓reduceIte]
        rcases hw' with h | h | h | h <;> (simp [h]; try bv_decide)
      · rw [ofResult_fail] at hv; cases hv
  | i t =>
    have hw' : Width4 t.numBits := hw
    have hle' : t.numBits ≤ 64 := hle
    have hb' : t.numBits = bitsOf (.i t) := hb
    simp only [ScalarBinop.denoteU, shl_i_eq] at hv
    cases ha : amountR r y with
    | none => rw [ha] at hv; simp only [ofResult_fail] at hv; cases hv
    | some s =>
      rw [ha] at hv
      simp only [IScalar.shiftLeft] at hv
      split at hv
      · rename_i hlt
        rw [ofResult_eq_some, Result.ok.injEq] at hv
        subst hv
        have hs := amount_word hplat r hr y s ha
        generalize scalarWord r y = tw at hs ⊢
        rw [← UInt64.ofBitVec_toBitVec tw]
        simp only [scalarWord, BitVec.shiftLeft_eq]
        rw [ofBitVec_shl, normW_ofBitVec]
        apply ofBitVec_inj.mpr
        rw [← hs, bv_shl_i hw' _ _ (amount_ult _ hle' _ _ hs hlt)]
        generalize BitVec.signExtend 64 x.bv <<< (tw.toBitVec % 64#64) = z
        simp only [normBV, isSigned, ← hb', ↓reduceIte]
        rcases hw' with h | h | h | h <;> (simp [h]; try bv_decide)
      · rw [ofResult_fail] at hv; cases hv

/-- The checked shift right, unsigned: the shift of the words -/
theorem scalarWord_shr_u (t : UScalarTy) (r : ScalarTy) (h : bitsOf (.u t) < 128) (hr : bitsOf r < 128)
    (x : UScalar t) (y : r.denote) (v : UScalar t) (hv : ScalarBinop.denoteU (.shr r) (.u t) x y = some v) :
    scalarWord (.u t) v = scalarWord (.u t) x >>> scalarWord r y := by
  obtain ⟨hw, hb, hle⟩ := width hplat (.u t) h
  have hw' : Width4 t.numBits := hw
  have hle' : t.numBits ≤ 64 := hle
  simp only [ScalarBinop.denoteU, shr_u_eq] at hv
  cases ha : amountR r y with
  | none => rw [ha] at hv; simp only [ofResult_fail] at hv; cases hv
  | some s =>
    rw [ha] at hv
    simp only [UScalar.shiftRight] at hv
    split at hv
    · rename_i hlt
      rw [ofResult_eq_some, Result.ok.injEq] at hv
      subst hv
      have hs := amount_word hplat r hr y s ha
      generalize scalarWord r y = tw at hs ⊢
      rw [← UInt64.ofBitVec_toBitVec tw]
      simp only [scalarWord, BitVec.ushiftRight_eq]
      rw [ofBitVec_shr]
      apply ofBitVec_inj.mpr
      rw [← hs, bv_shr_u hw' _ _ (amount_ult _ hle' _ _ hs hlt)]
    · rw [ofResult_fail] at hv; cases hv

/-- The checked shift right, signed: the arithmetic shift of the sign-extended word -/
theorem scalarWord_shr_i (t : IScalarTy) (r : ScalarTy) (h : bitsOf (.i t) < 128) (hr : bitsOf r < 128)
    (x : IScalar t) (y : r.denote) (v : IScalar t) (hv : ScalarBinop.denoteU (.shr r) (.i t) x y = some v) :
    scalarWord (.i t) v =
      ((scalarWord (.i t) x + UInt64.ofNat (2 ^ 63)) >>> scalarWord r y) - (UInt64.ofNat (2 ^ 63) >>> scalarWord r y) := by
  obtain ⟨hw, hb, hle⟩ := width hplat (.i t) h
  have hw' : Width4 t.numBits := hw
  have hle' : t.numBits ≤ 64 := hle
  simp only [ScalarBinop.denoteU, shr_i_eq] at hv
  cases ha : amountR r y with
  | none => rw [ha] at hv; simp only [ofResult_fail] at hv; cases hv
  | some s =>
    rw [ha] at hv
    simp only [IScalar.shiftRight] at hv
    split at hv
    · rename_i hlt
      rw [ofResult_eq_some, Result.ok.injEq] at hv
      subst hv
      have hs := amount_word hplat r hr y s ha
      generalize scalarWord r y = tw at hs ⊢
      rw [← UInt64.ofBitVec_toBitVec tw]
      simp only [scalarWord]
      rw [ofNat_eq_ofBitVec, ofBitVec_add, ofBitVec_shr, ofBitVec_shr, ofBitVec_sub]
      apply ofBitVec_inj.mpr
      rw [← hs, bv_shr_i hw' _ _ (amount_ult _ hle' _ _ hs hlt)]
    · rw [ofResult_fail] at hv; cases hv

/-! ### The divisions -/

/-- The checked unsigned division: the divisor is not zero, the quotient of the words -/
theorem scalarWord_div (t : UScalarTy) (h : bitsOf (.u t) < 128) (x y v : UScalar t)
    (hv : ScalarBinop.denoteU .div (.u t) x y = some v) :
    scalarWord (.u t) y ≠ 0 ∧ scalarWord (.u t) v = scalarWord (.u t) x / scalarWord (.u t) y := by
  obtain ⟨hw, hb, hle⟩ := width hplat (.u t) h
  have hw' : Width4 t.numBits := hw
  have hle' : t.numBits ≤ 64 := hle
  simp only [ScalarBinop.denoteU] at hv
  change Option.ofResult (UScalar.div x y) = some v at hv
  simp only [UScalar.div] at hv
  split at hv
  · rename_i hne
    rw [ofResult_eq_some, Result.ok.injEq] at hv
    subst hv
    simp only [bne_iff_ne, ne_eq] at hne
    refine ⟨?_, ?_⟩
    · simp only [scalarWord]
      intro heq
      rw [show (0 : L.Word) = UInt64.ofBitVec 0#64 from rfl, ofBitVec_inj] at heq
      exact hne ((bv_setWidth_inj _ hw' _ _).mp (by rw [heq]; simp))
    · simp only [scalarWord, ofBitVec_div]
      apply ofBitVec_inj.mpr
      exact bv_udiv hle' x.bv y.bv
  · rw [ofResult_fail] at hv; cases hv

/-- The checked unsigned remainder -/
theorem scalarWord_rem (t : UScalarTy) (h : bitsOf (.u t) < 128) (x y v : UScalar t)
    (hv : ScalarBinop.denoteU .rem (.u t) x y = some v) :
    scalarWord (.u t) y ≠ 0 ∧ scalarWord (.u t) v = scalarWord (.u t) x % scalarWord (.u t) y := by
  obtain ⟨hw, hb, hle⟩ := width hplat (.u t) h
  have hle' : t.numBits ≤ 64 := hle
  simp only [ScalarBinop.denoteU] at hv
  change Option.ofResult (UScalar.rem x y) = some v at hv
  simp only [UScalar.rem] at hv
  split at hv
  · rename_i hne
    rw [ofResult_eq_some, Result.ok.injEq] at hv
    subst hv
    simp only [bne_iff_ne, ne_eq] at hne
    refine ⟨?_, ?_⟩
    · simp only [scalarWord]
      intro heq
      rw [show (0 : L.Word) = UInt64.ofBitVec 0#64 from rfl, ofBitVec_inj] at heq
      have h1 := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.zero_mod] at h1
      have h2 : 2 ^ t.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hle'
      have := y.bv.isLt
      exact hne (by show y.bv.toNat = 0; rw [← Nat.mod_eq_of_lt (show y.bv.toNat < 2 ^ 64 by omega)]; exact h1)
    · simp only [scalarWord, ofBitVec_mod]
      apply ofBitVec_inj.mpr
      exact bv_umod hle' x.bv y.bv
  · rw [ofResult_fail] at hv; cases hv

/-! ### The negation -/

omit hplat in
/-- The signed quotient of bit vectors by the quotient of their magnitudes -/
theorem sdiv_abs {w : Nat} (a b : BitVec w) : a.sdiv b =
    if a.msb = b.msb then (if a.msb then -a else a) / (if b.msb then -b else b)
    else -((if a.msb then -a else a) / (if b.msb then -b else b)) := by
  unfold BitVec.sdiv
  cases a.msb <;> cases b.msb <;> rfl

omit hplat in
/-- The signed remainder of bit vectors by the remainder of their magnitudes -/
theorem srem_abs {w : Nat} (a b : BitVec w) : a.srem b =
    if a.msb then -((if a.msb then -a else a) % (if b.msb then -b else b))
    else (if a.msb then -a else a) % (if b.msb then -b else b) := by
  unfold BitVec.srem
  cases a.msb <;> cases b.msb <;> rfl

/-- The checked signed division (phase L.5): the unsigned division of the magnitudes, the
sign of the quotient applied, normalised -/
theorem scalarWord_sdiv (t : IScalarTy) (h : bitsOf (.i t) < 128) (x y v : IScalar t)
    (hv : ScalarBinop.denoteU .div (.i t) x y = some v) :
    absWord (scalarWord (.i t) y) (maskWord (scalarWord (.i t) y)) ≠ 0 ∧
    scalarWord (.i t) v = normW (.i t) (absWord
      (absWord (scalarWord (.i t) x) (maskWord (scalarWord (.i t) x)) /
        absWord (scalarWord (.i t) y) (maskWord (scalarWord (.i t) y)))
      (maskWord (scalarWord (.i t) x) ^^^ maskWord (scalarWord (.i t) y))) := by
  obtain ⟨hw, hb, hle⟩ := width hplat (.i t) h
  have hw' : Width4 t.numBits := hw
  have hb' : t.numBits = bitsOf (.i t) := hb
  have hle' : t.numBits ≤ 64 := hle
  simp only [ScalarBinop.denoteU] at hv
  change Option.ofResult (IScalar.div x y) = some v at hv
  simp only [IScalar.div] at hv
  split at hv
  · rename_i hne
    split at hv
    · rw [ofResult_eq_some, Result.ok.injEq] at hv
      subst hv
      have hy0 : y.bv ≠ 0#t.numBits := by
        intro heq
        simp only [bne_iff_ne, ne_eq] at hne
        exact hne (by show y.bv.toInt = 0; rw [heq]; simp)
      simp only [scalarWord, maskWord_ofBitVec, absWord_ofBitVec, ofBitVec_xor, bv_abs_sext hw', ofBitVec_div,
        ← bv_udiv hle', normW_ofBitVec]
      refine ⟨fun heq => bv_abs_ne hw' _ hy0 (ofBitVec_inj.mp (heq.trans rfl)), ?_⟩
      apply ofBitVec_inj.mpr
      rw [sdiv_abs, bv_sdiv_word hw']
      simp only [normBV, isSigned, ← hb', ↓reduceIte]
      rcases hw' with h | h | h | h <;> (simp [h]; try bv_decide)
    · rw [ofResult_fail] at hv; cases hv
  · rw [ofResult_fail] at hv; cases hv

/-- The checked signed remainder (phase L.5): the unsigned remainder of the magnitudes, the
sign of the dividend applied, normalised -/
theorem scalarWord_srem (t : IScalarTy) (h : bitsOf (.i t) < 128) (x y v : IScalar t)
    (hv : ScalarBinop.denoteU .rem (.i t) x y = some v) :
    absWord (scalarWord (.i t) y) (maskWord (scalarWord (.i t) y)) ≠ 0 ∧
    scalarWord (.i t) v = normW (.i t) (absWord
      (absWord (scalarWord (.i t) x) (maskWord (scalarWord (.i t) x)) %
        absWord (scalarWord (.i t) y) (maskWord (scalarWord (.i t) y)))
      (maskWord (scalarWord (.i t) x))) := by
  obtain ⟨hw, hb, hle⟩ := width hplat (.i t) h
  have hw' : Width4 t.numBits := hw
  have hb' : t.numBits = bitsOf (.i t) := hb
  have hle' : t.numBits ≤ 64 := hle
  simp only [ScalarBinop.denoteU] at hv
  change Option.ofResult (IScalar.rem x y) = some v at hv
  simp only [IScalar.rem] at hv
  split at hv
  · rename_i hne
    rw [ofResult_eq_some, Result.ok.injEq] at hv
    subst hv
    have hy0 : y.bv ≠ 0#t.numBits := by
      intro heq
      simp only [bne_iff_ne, ne_eq] at hne
      exact hne (by show y.bv.toInt = 0; rw [heq]; simp)
    simp only [scalarWord, maskWord_ofBitVec, absWord_ofBitVec, bv_abs_sext hw', ofBitVec_mod,
      ← bv_umod hle', normW_ofBitVec]
    refine ⟨fun heq => bv_abs_ne hw' _ hy0 (ofBitVec_inj.mp (heq.trans rfl)), ?_⟩
    apply ofBitVec_inj.mpr
    rw [srem_abs, bv_srem_word hw']
    simp only [normBV, isSigned, ← hb', ↓reduceIte]
    rcases hw' with h | h | h | h <;> (simp [h]; try bv_decide)
  · rw [ofResult_fail] at hv; cases hv

/-- The checked negation: the normalised negation of the word -/
theorem scalarWord_neg (t : IScalarTy) (h : bitsOf (.i t) < 128) (x v : IScalar t)
    (hv : Option.ofResult (-. x) = some v) :
    scalarWord (.i t) v = normW (.i t) (UInt64.ofNat 0 - scalarWord (.i t) x) := by
  obtain ⟨hw, hb, hle⟩ := width hplat (.i t) h
  have hw' : Width4 t.numBits := hw
  have hb' : t.numBits = bitsOf (.i t) := hb
  change Option.ofResult (IScalar.neg x) = some v at hv
  simp only [IScalar.neg] at hv
  rw [ofResult_eq_some] at hv
  have hmk := IScalar.tryMk_eq t (-x.val)
  rw [hv, Result.match.ok] at hmk
  obtain ⟨hval, hin⟩ := hmk
  simp only [IScalar.inBounds] at hin
  have hpos : 0 < t.numBits := by rcases hw' with h | h | h | h <;> omega
  have hmin : x.bv ≠ BitVec.intMin t.numBits := by
    intro heq
    have := congrArg BitVec.toInt heq
    rw [BitVec.toInt_intMin_of_pos hpos] at this
    have hx : x.val = x.bv.toInt := rfl
    omega
  have hbv : v.bv = -x.bv := by
    apply BitVec.toInt_inj.mp
    rw [BitVec.toInt_neg_of_ne_intMin hmin]
    exact hval
  rw [ofNat_eq_ofBitVec]
  simp only [scalarWord, ofBitVec_sub, normW_ofBitVec, hbv]
  apply ofBitVec_inj.mpr
  rw [bv_neg_i _ hw']
  simp only [normBV, isSigned, ← hb', ↓reduceIte]
  rcases hw' with h | h | h | h <;> (simp [h]; try bv_decide)


/-! ### The wide scalars

The checked operations of the IR on the 128-bit scalars, which return, as the operations on
their limbs (`addW`, `mulW`, `shlW`, …: `Aeneas.Deep.CompileLCorrect` in `CompileLLimbs`). -/

theorem wide_add (ty : ScalarTy) (hw : wide ty = true) (x y v : ty.denote)
    (hv : ScalarBinop.denoteU .add ty x y = some v) :
    limbsOf 2 (scalarNat ty v) = addW (limbsOf 2 (scalarNat ty x)) (limbsOf 2 (scalarNat ty y)) (UInt64.ofNat 0) := by
  rw [addW_limbsOf 2 _ _ 0 (Nat.zero_le _), Nat.add_zero]
  rcases wide_cases ty hw with rfl | rfl
  · simp only [ScalarBinop.denoteU, Option.some.injEq] at hv
    subst hv
    show limbsOf 2 (x.bv + y.bv).toNat = _
    rw [BitVec.toNat_add]; exact limbsOf_mod 2 _
  · simp only [ScalarBinop.denoteU, Option.some.injEq] at hv
    subst hv
    show limbsOf 2 (x.bv + y.bv).toNat = _
    rw [BitVec.toNat_add]; exact limbsOf_mod 2 _

theorem wide_sub (ty : ScalarTy) (hw : wide ty = true) (x y v : ty.denote)
    (hv : ScalarBinop.denoteU .sub ty x y = some v) :
    limbsOf 2 (scalarNat ty v) = addW (limbsOf 2 (scalarNat ty x)) (notW (limbsOf 2 (scalarNat ty y))) 1 := by
  rw [subW_limbsOf 2 _ _ (scalarNat_lt ty hw y)]
  rcases wide_cases ty hw with rfl | rfl
  · simp only [ScalarBinop.denoteU, Option.some.injEq] at hv
    subst hv
    show limbsOf 2 (x.bv - y.bv).toNat = _
    rw [BitVec.toNat_sub]; exact limbsOf_mod 2 _
  · simp only [ScalarBinop.denoteU, Option.some.injEq] at hv
    subst hv
    show limbsOf 2 (x.bv - y.bv).toNat = _
    rw [BitVec.toNat_sub]; exact limbsOf_mod 2 _

theorem wide_mul (ty : ScalarTy) (hw : wide ty = true) (x y v : ty.denote)
    (hv : ScalarBinop.denoteU .mul ty x y = some v) :
    limbsOf 2 (scalarNat ty v) = mulW (limbsOf 2 (scalarNat ty x)) (limbsOf 2 (scalarNat ty y)) := by
  rw [mulW_limbsOf]
  rcases wide_cases ty hw with rfl | rfl
  · simp only [ScalarBinop.denoteU, Option.some.injEq] at hv
    subst hv
    show limbsOf 2 (x.bv * y.bv).toNat = _
    rw [BitVec.toNat_mul]; exact limbsOf_mod 2 _
  · simp only [ScalarBinop.denoteU, Option.some.injEq] at hv
    subst hv
    show limbsOf 2 (x.bv * y.bv).toNat = _
    rw [BitVec.toNat_mul]; exact limbsOf_mod 2 _

/-- The pure operations on wide scalars: on the limbs, limb by limb (bitwise) or with the
carries (the wrapping arithmetic) -/
theorem limbs_bitopL (op : ScalarBitop) (ty : ScalarTy) (hw : wide ty = true) (x y : ty.denote)
    (loc : L.Locals) (as bs : List L.Expr)
    (ha : as.map (pval loc) = limbsOf 2 (scalarNat ty x))
    (hb : bs.map (pval loc) = limbsOf 2 (scalarNat ty y)) :
    (bitopL op as bs).map (pval loc) = limbsOf 2 (scalarNat ty (op.denote ty x y)) := by
  cases op
  case wadd =>
    rw [bitopL, pval_addL, ha, hb, pval_word]
    exact (wide_add hplat ty hw x y _ (by cases ty <;> rfl)).symm
  case wsub =>
    rw [bitopL, pval_subL, ha, hb]
    exact (wide_sub hplat ty hw x y _ (by cases ty <;> rfl)).symm
  case wmul =>
    have hla : as.length = 2 := by simpa using congrArg List.length ha
    have hlb : bs.length = 2 := by simpa using congrArg List.length hb
    rw [bitopL, pval_mulL loc _ _ hla hlb, ha, hb]
    exact (wide_mul hplat ty hw x y _ (by cases ty <;> rfl)).symm
  all_goals
    simp only [bitopL]
    rw [pval_bitL, ha, hb, limbs_bitop _ rfl]

/-- The amount of a shift of a wide scalar: below `128`, the value of the word of the
amount -/
theorem wide_amount (r : ScalarTy) (hr : bitsOf r < 128) (y : r.denote) (s : Nat) (h : amountR r y = some s) :
    (scalarWord r y).toNat = s := by
  rw [← UInt64.toNat_toBitVec]; exact amount_word hplat r hr y s h

theorem wide_shl (ty r : ScalarTy) (hw : wide ty = true) (hr : bitsOf r < 128) (x : ty.denote) (y : r.denote)
    (v : ty.denote) (hv : ScalarBinop.denoteU (.shl r) ty x y = some v) :
    (scalarWord r y).toNat < 128 ∧
      limbsOf 2 (scalarNat ty v) = shlW (scalarWord r y).toNat (limbsOf 2 (scalarNat ty x)) := by
  rcases wide_cases ty hw with rfl | rfl
  · simp only [ScalarBinop.denoteU, shl_u_eq] at hv
    cases ha : amountR r y with
    | none => rw [ha] at hv; simp only [ofResult_fail] at hv; cases hv
    | some s =>
      rw [ha] at hv
      simp only [UScalar.shiftLeft] at hv
      split at hv
      · rename_i hlt
        rw [ofResult_eq_some, Result.ok.injEq] at hv
        subst hv
        rw [wide_amount hplat r hr y s ha]
        exact ⟨hlt, limbs_shl x.bv s hlt⟩
      · rw [ofResult_fail] at hv; cases hv
  · simp only [ScalarBinop.denoteU, shl_i_eq] at hv
    cases ha : amountR r y with
    | none => rw [ha] at hv; simp only [ofResult_fail] at hv; cases hv
    | some s =>
      rw [ha] at hv
      simp only [IScalar.shiftLeft] at hv
      split at hv
      · rename_i hlt
        rw [ofResult_eq_some, Result.ok.injEq] at hv
        subst hv
        rw [wide_amount hplat r hr y s ha]
        exact ⟨hlt, limbs_shl x.bv s hlt⟩
      · rw [ofResult_fail] at hv; cases hv

theorem wide_shr (ty r : ScalarTy) (hw : wide ty = true) (hr : bitsOf r < 128) (x : ty.denote) (y : r.denote)
    (v : ty.denote) (hv : ScalarBinop.denoteU (.shr r) ty x y = some v) :
    (scalarWord r y).toNat < 128 ∧
      limbsOf 2 (scalarNat ty v) = (if isSigned ty then sarW else shrW) (scalarWord r y).toNat
        (limbsOf 2 (scalarNat ty x)) := by
  rcases wide_cases ty hw with rfl | rfl
  · simp only [ScalarBinop.denoteU, shr_u_eq] at hv
    cases ha : amountR r y with
    | none => rw [ha] at hv; simp only [ofResult_fail] at hv; cases hv
    | some s =>
      rw [ha] at hv
      simp only [UScalar.shiftRight] at hv
      split at hv
      · rename_i hlt
        rw [ofResult_eq_some, Result.ok.injEq] at hv
        subst hv
        rw [wide_amount hplat r hr y s ha]
        exact ⟨hlt, limbs_shr x.bv s hlt⟩
      · rw [ofResult_fail] at hv; cases hv
  · simp only [ScalarBinop.denoteU, shr_i_eq] at hv
    cases ha : amountR r y with
    | none => rw [ha] at hv; simp only [ofResult_fail] at hv; cases hv
    | some s =>
      rw [ha] at hv
      simp only [IScalar.shiftRight] at hv
      split at hv
      · rename_i hlt
        rw [ofResult_eq_some, Result.ok.injEq] at hv
        subst hv
        rw [wide_amount hplat r hr y s ha]
        exact ⟨hlt, limbs_sar x.bv s hlt⟩
      · rw [ofResult_fail] at hv; cases hv

theorem wide_neg (t : IScalarTy) (hw : wide (.i t) = true) (x v : IScalar t)
    (hv : Option.ofResult (-. x) = some v) :
    limbsOf 2 (scalarNat (.i t) v) = addW (limbsOf 2 0) (notW (limbsOf 2 (scalarNat (.i t) x))) 1 := by
  rw [subW_limbsOf 2 _ _ (scalarNat_lt _ hw x), Nat.add_zero]
  rcases wide_cases _ hw with h | h <;> cases h
  change Option.ofResult (IScalar.neg x) = some v at hv
  simp only [IScalar.neg] at hv
  rw [ofResult_eq_some] at hv
  have hmk := IScalar.tryMk_eq .I128 (-x.val)
  rw [hv, Result.match.ok] at hmk
  obtain ⟨hval, hin⟩ := hmk
  simp only [IScalar.inBounds] at hin
  have hmin : x.bv ≠ BitVec.intMin IScalarTy.I128.numBits := by
    intro heq
    have := congrArg BitVec.toInt heq
    rw [BitVec.toInt_intMin_of_pos (by decide)] at this
    have hx : x.val = x.bv.toInt := rfl
    simp only [IScalar.min, IScalarTy.numBits] at hin this
    omega
  have hbv : v.bv = -x.bv := by
    apply BitVec.toInt_inj.mp
    rw [BitVec.toInt_neg_of_ne_intMin hmin]
    exact hval
  show limbsOf 2 v.bv.toNat = _
  rw [hbv, BitVec.toNat_neg]
  exact limbsOf_mod 2 _

end

end Aeneas.Deep.CompileLCorrect

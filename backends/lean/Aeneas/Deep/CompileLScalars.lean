module
public import Aeneas.Deep.Basic
public import Aeneas.Deep.Unchecked
public import Aeneas.Deep.CompileL
public import Aeneas.Deep.L.Syntax
public import Aeneas.Deep.L.Semantics
import Std.Tactic.BVDecide
@[expose] public section

/-! # The words of scalars and the pure expressions of L (phase L.2)

The word of a scalar is its bit vector zero-extended (unsigned) or sign-extended (signed)
to 64 bits, the word of a boolean `0` or `1`. The lemmas relate the operations of the IR on
scalars (`Aeneas/Deep/Basic.lean`, `Aeneas/Deep/Unchecked.lean`) to the operations of L on
the words, as the compiler renders them (`Aeneas/Deep/CompileL.lean`): the widths being
fixed, they are decided by `bv_decide`. The platform is 64-bit (`System.Platform.numBits =
64`, the hypothesis `hplat` of the lemmas on `usize`/`isize`).

The pure expressions of L (constants, locals, operations) read no memory and cannot fail:
their value is a function of the locals (`pval`). -/

namespace Aeneas.Deep.CompileLCorrect

open Aeneas.Std Aeneas.Deep.CompileL

/-! ## The pure expressions of L -/

/-- The expressions which read no memory -/
def pureE : L.Expr → Bool
  | .const _ | .var _ => true
  | .bin _ a b | .cmpw _ a b => pureE a && pureE b
  | _ => false

def pureC : L.Cond → Bool
  | .cmp _ a b => pureE a && pureE b
  | .and p q | .or p q => pureC p && pureC q
  | .not p => pureC p

/-- The value of a pure expression in the locals -/
def pval (loc : L.Locals) : L.Expr → L.Word
  | .const w => w
  | .var x => loc x
  | .bin op a b => op.eval (pval loc a) (pval loc b)
  | .cmpw c a b => c.evalW (pval loc a) (pval loc b)
  | _ => 0

def cval (loc : L.Locals) : L.Cond → Bool
  | .cmp c a b => c.eval (pval loc a) (pval loc b)
  | .and p q => cval loc p && cval loc q
  | .or p q => cval loc p || cval loc q
  | .not p => !cval loc p

theorem evalE_pure : ∀ (e : L.Expr), pureE e = true → ∀ (s : L.St),
    L.evalE e s = .ok (pval s.loc e, s)
  | .const _, _, _ => rfl
  | .var _, _, _ => rfl
  | .bin op a b, h, s => by
    simp only [pureE, Bool.and_eq_true] at h
    simp only [L.evalE, pval, Bind.bind, StateT.bind, evalE_pure a h.1 s, evalE_pure b h.2 s,
      Except.bind, Pure.pure, StateT.pure, Except.pure]
  | .cmpw c a b, h, s => by
    simp only [pureE, Bool.and_eq_true] at h
    simp only [L.evalE, pval, Bind.bind, StateT.bind, evalE_pure a h.1 s, evalE_pure b h.2 s,
      Except.bind, Pure.pure, StateT.pure, Except.pure]

theorem evalC_pure : ∀ (c : L.Cond), pureC c = true → ∀ (s : L.St),
    L.evalC c s = .ok (cval s.loc c, s)
  | .cmp c a b, h, s => by
    simp only [pureC, Bool.and_eq_true] at h
    simp only [L.evalC, cval, Bind.bind, StateT.bind, evalE_pure a h.1 s, evalE_pure b h.2 s,
      Except.bind, Pure.pure, StateT.pure, Except.pure]
  | .and p q, h, s => by
    simp only [pureC, Bool.and_eq_true] at h
    simp only [L.evalC, cval, Bind.bind, StateT.bind, evalC_pure p h.1 s, Except.bind]
    cases cval s.loc p
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]; rfl
    · simp only [↓reduceIte, evalC_pure q h.2 s, Bool.true_and]
  | .or p q, h, s => by
    simp only [pureC, Bool.and_eq_true] at h
    simp only [L.evalC, cval, Bind.bind, StateT.bind, evalC_pure p h.1 s, Except.bind]
    cases cval s.loc p
    · simp only [Bool.false_eq_true, ↓reduceIte, evalC_pure q h.2 s, Bool.false_or]
    · simp only [↓reduceIte, Bool.true_or]; rfl
  | .not p, h, s => by
    simp only [pureC] at h
    simp only [L.evalC, cval, Bind.bind, StateT.bind, evalC_pure p h s, Except.bind, Pure.pure,
      StateT.pure, Except.pure]

theorem evalArgs_pure : ∀ (es : List L.Expr), es.all pureE = true → ∀ (s : L.St),
    L.evalArgs es s = .ok (es.map (pval s.loc), s)
  | [], _, _ => rfl
  | e :: es, h, s => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [L.evalArgs, Bind.bind, StateT.bind, evalE_pure e h.1 s, Except.bind,
      evalArgs_pure es h.2 s, Pure.pure, StateT.pure, Except.pure, List.map]

/-! ## The words of scalars and booleans -/

/-- The word of a scalar: zero-extended (unsigned) or sign-extended (signed) to 64 bits -/
def scalarWord : (ty : ScalarTy) → ty.denote → L.Word
  | .u _, x => UInt64.ofBitVec (x.bv.setWidth 64)
  | .i _, x => UInt64.ofBitVec (x.bv.signExtend 64)

def boolWord (b : Bool) : L.Word := if b then 1 else 0

/-- The normalisation the compiler emits after an operation, on the word: the mask
(unsigned) or the sign extension (signed) to the width -/
def normW (ty : ScalarTy) (w : L.Word) : L.Word :=
  let n := bitsOf ty
  if n ≥ 64 then w
  else
    let mask : L.Word := UInt64.ofNat (2 ^ n - 1)
    if isSigned ty then
      let sign : L.Word := UInt64.ofNat (2 ^ (n - 1))
      ((w &&& mask) ^^^ sign) - sign
    else w &&& mask

theorem pval_word (loc : L.Locals) (n : Nat) : pval loc (word n) = UInt64.ofNat n := rfl

theorem pval_norm (loc : L.Locals) (ty : ScalarTy) (e : L.Expr) :
    pval loc (norm ty e) = normW ty (pval loc e) := by
  simp only [norm, normW]
  split
  · rfl
  · split <;> rfl

theorem pureE_norm (ty : ScalarTy) (e : L.Expr) (h : pureE e = true) : pureE (norm ty e) = true := by
  simp only [norm]
  split
  · exact h
  · split <;> simp [pureE, word, h]

/-! ## The widths

The widths of the scalars the compiler accepts are `8`, `16`, `32` or `64` (`usize` and
`isize` on a 64-bit platform). -/

/-- The widths the words represent -/
def Width4 (w : Nat) : Prop := w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64

theorem UScalarTy.width4 (hplat : System.Platform.numBits = 64) (ty : UScalarTy)
    (h : bitsOf (.u ty) < 128) : Width4 ty.numBits ∧ ty.numBits = bitsOf (.u ty) := by
  cases ty <;> simp_all [Width4, bitsOf, UScalarTy.numBits]

theorem IScalarTy.width4 (hplat : System.Platform.numBits = 64) (ty : IScalarTy)
    (h : bitsOf (.i ty) < 128) : Width4 ty.numBits ∧ ty.numBits = bitsOf (.i ty) := by
  cases ty <;> simp_all [Width4, bitsOf, IScalarTy.numBits]

/-- The width of a scalar type -/
def _root_.Aeneas.Deep.ScalarTy.numBits : ScalarTy → Nat
  | .u ty => ty.numBits
  | .i ty => ty.numBits

/-- The width of a scalar type the compiler accepts -/
theorem ScalarTy.width4 (hplat : System.Platform.numBits = 64) : (ty : ScalarTy) →
    bitsOf ty < 128 → Width4 ty.numBits ∧ ty.numBits = bitsOf ty
  | .u ty, h => UScalarTy.width4 hplat ty h
  | .i ty, h => IScalarTy.width4 hplat ty h

/-! ## Bit vectors

The lemmas on bit vectors of the four widths, decided by `bv_decide`. -/

section BitVec
variable (w : Nat) (hw : Width4 w)
include hw

/-- The mask of the compiler's `norm` on an unsigned scalar -/
theorem bv_mask (a : BitVec w) : a.setWidth 64 &&& BitVec.ofNat 64 (2 ^ w - 1) = a.setWidth 64 := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide

/-- The sign extension of the compiler's `norm` on a signed scalar -/
theorem bv_sext (a : BitVec w) :
    ((a.signExtend 64 &&& BitVec.ofNat 64 (2 ^ w - 1)) ^^^ BitVec.ofNat 64 (2 ^ (w - 1))) -
      BitVec.ofNat 64 (2 ^ (w - 1)) = a.signExtend 64 := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide

theorem bv_and_u (a b : BitVec w) : (a &&& b).setWidth 64 = a.setWidth 64 &&& b.setWidth 64 := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide
theorem bv_or_u (a b : BitVec w) : (a ||| b).setWidth 64 = a.setWidth 64 ||| b.setWidth 64 := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide
theorem bv_xor_u (a b : BitVec w) : (a ^^^ b).setWidth 64 = a.setWidth 64 ^^^ b.setWidth 64 := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide
theorem bv_and_i (a b : BitVec w) : (a &&& b).signExtend 64 = a.signExtend 64 &&& b.signExtend 64 := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide
theorem bv_or_i (a b : BitVec w) : (a ||| b).signExtend 64 = a.signExtend 64 ||| b.signExtend 64 := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide
theorem bv_xor_i (a b : BitVec w) : (a ^^^ b).signExtend 64 = a.signExtend 64 ^^^ b.signExtend 64 := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide

theorem bv_not_u (a : BitVec w) : (~~~a).setWidth 64 = a.setWidth 64 ^^^ BitVec.ofNat 64 (2 ^ w - 1) := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide
theorem bv_not_i (a : BitVec w) : (~~~a).signExtend 64 = a.signExtend 64 ^^^ BitVec.ofNat 64 (2 ^ 64 - 1) := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide

/-- The arithmetic, wrapping at the width: the operation on the words, normalised -/
theorem bv_add_u (a b : BitVec w) :
    (a + b).setWidth 64 = (a.setWidth 64 + b.setWidth 64) &&& BitVec.ofNat 64 (2 ^ w - 1) := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide
theorem bv_sub_u (a b : BitVec w) :
    (a - b).setWidth 64 = (a.setWidth 64 - b.setWidth 64) &&& BitVec.ofNat 64 (2 ^ w - 1) := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide
theorem bv_mul_u (a b : BitVec w) :
    (a * b).setWidth 64 = (a.setWidth 64 * b.setWidth 64) &&& BitVec.ofNat 64 (2 ^ w - 1) := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide
theorem bv_add_i (a b : BitVec w) :
    (a + b).signExtend 64 =
      (((a.signExtend 64 + b.signExtend 64) &&& BitVec.ofNat 64 (2 ^ w - 1)) ^^^ BitVec.ofNat 64 (2 ^ (w - 1))) -
        BitVec.ofNat 64 (2 ^ (w - 1)) := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide
theorem bv_sub_i (a b : BitVec w) :
    (a - b).signExtend 64 =
      (((a.signExtend 64 - b.signExtend 64) &&& BitVec.ofNat 64 (2 ^ w - 1)) ^^^ BitVec.ofNat 64 (2 ^ (w - 1))) -
        BitVec.ofNat 64 (2 ^ (w - 1)) := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide
theorem bv_mul_i (a b : BitVec w) :
    (a * b).signExtend 64 =
      (((a.signExtend 64 * b.signExtend 64) &&& BitVec.ofNat 64 (2 ^ w - 1)) ^^^ BitVec.ofNat 64 (2 ^ (w - 1))) -
        BitVec.ofNat 64 (2 ^ (w - 1)) := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide
theorem bv_neg_i (a : BitVec w) :
    (-a).signExtend 64 =
      (((0#64 - a.signExtend 64) &&& BitVec.ofNat 64 (2 ^ w - 1)) ^^^ BitVec.ofNat 64 (2 ^ (w - 1))) -
        BitVec.ofNat 64 (2 ^ (w - 1)) := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide

/-- The extensions are injective -/
theorem bv_setWidth_inj (a b : BitVec w) : a.setWidth 64 = b.setWidth 64 ↔ a = b := by
  rcases hw with rfl | rfl | rfl | rfl <;> constructor <;> intro h <;> bv_decide
theorem bv_signExtend_inj (a b : BitVec w) : a.signExtend 64 = b.signExtend 64 ↔ a = b := by
  rcases hw with rfl | rfl | rfl | rfl <;> constructor <;> intro h <;> bv_decide

/-- The comparisons -/
theorem bv_ult (a b : BitVec w) : (a.setWidth 64).ult (b.setWidth 64) = a.ult b := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide
theorem bv_ule (a b : BitVec w) : (a.setWidth 64).ule (b.setWidth 64) = a.ule b := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide
theorem bv_slt (a b : BitVec w) : (a.signExtend 64).slt (b.signExtend 64) = a.slt b := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide
theorem bv_sle (a b : BitVec w) : (a.signExtend 64).sle (b.signExtend 64) = a.sle b := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide

end BitVec

/-! The casts between the widths: the extension of the cast is the normalisation of the
extension -/
section Casts
variable (w w' : Nat) (hw : Width4 w) (hw' : Width4 w')
include hw hw'

theorem bv_cast_uu (a : BitVec w) :
    (a.setWidth w').setWidth 64 =
      (if w' ≥ 64 then a.setWidth 64 else a.setWidth 64 &&& BitVec.ofNat 64 (2 ^ w' - 1)) := by
  rcases hw with rfl | rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl | rfl <;> simp <;> bv_decide
theorem bv_cast_ui (a : BitVec w) :
    (a.setWidth w').signExtend 64 =
      (if w' ≥ 64 then a.setWidth 64 else
        ((a.setWidth 64 &&& BitVec.ofNat 64 (2 ^ w' - 1)) ^^^ BitVec.ofNat 64 (2 ^ (w' - 1))) -
          BitVec.ofNat 64 (2 ^ (w' - 1))) := by
  rcases hw with rfl | rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl | rfl <;> simp <;> bv_decide
theorem bv_cast_ii (a : BitVec w) :
    (a.signExtend w').signExtend 64 =
      (if w' ≥ 64 then a.signExtend 64 else
        ((a.signExtend 64 &&& BitVec.ofNat 64 (2 ^ w' - 1)) ^^^ BitVec.ofNat 64 (2 ^ (w' - 1))) -
          BitVec.ofNat 64 (2 ^ (w' - 1))) := by
  rcases hw with rfl | rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl | rfl <;> simp <;> bv_decide
theorem bv_cast_iu (a : BitVec w) :
    (a.signExtend w').setWidth 64 =
      (if w' ≥ 64 then a.signExtend 64 else a.signExtend 64 &&& BitVec.ofNat 64 (2 ^ w' - 1)) := by
  rcases hw with rfl | rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl | rfl <;> simp <;> bv_decide

end Casts

/-! ## The words of the operations

The lemmas on the scalars, from the lemmas on the bit vectors: a word is `UInt64.ofBitVec`
of the extended bit vector of the scalar, and the operations of L on words are the
operations on their bit vectors. -/

theorem ofBitVec_inj {a b : BitVec 64} : UInt64.ofBitVec a = UInt64.ofBitVec b ↔ a = b :=
  ⟨fun h => by simpa using congrArg UInt64.toBitVec h, fun h => h ▸ rfl⟩

theorem ofNat_eq_ofBitVec (n : Nat) : UInt64.ofNat n = UInt64.ofBitVec (BitVec.ofNat 64 n) := rfl
theorem ofBitVec_and (a b : BitVec 64) :
    UInt64.ofBitVec a &&& UInt64.ofBitVec b = UInt64.ofBitVec (a &&& b) := rfl
theorem ofBitVec_or (a b : BitVec 64) :
    UInt64.ofBitVec a ||| UInt64.ofBitVec b = UInt64.ofBitVec (a ||| b) := rfl
theorem ofBitVec_xor (a b : BitVec 64) :
    UInt64.ofBitVec a ^^^ UInt64.ofBitVec b = UInt64.ofBitVec (a ^^^ b) := rfl
theorem ofBitVec_add (a b : BitVec 64) :
    UInt64.ofBitVec a + UInt64.ofBitVec b = UInt64.ofBitVec (a + b) := rfl
theorem ofBitVec_sub (a b : BitVec 64) :
    UInt64.ofBitVec a - UInt64.ofBitVec b = UInt64.ofBitVec (a - b) := rfl
theorem ofBitVec_mul (a b : BitVec 64) :
    UInt64.ofBitVec a * UInt64.ofBitVec b = UInt64.ofBitVec (a * b) := rfl

/-- The normalisation, on the bit vector -/
def normBV (ty : ScalarTy) (a : BitVec 64) : BitVec 64 :=
  let n := bitsOf ty
  if n ≥ 64 then a
  else if isSigned ty then
    ((a &&& BitVec.ofNat 64 (2 ^ n - 1)) ^^^ BitVec.ofNat 64 (2 ^ (n - 1))) - BitVec.ofNat 64 (2 ^ (n - 1))
  else a &&& BitVec.ofNat 64 (2 ^ n - 1)

theorem normW_ofBitVec (ty : ScalarTy) (a : BitVec 64) :
    normW ty (UInt64.ofBitVec a) = UInt64.ofBitVec (normBV ty a) := by
  unfold normW normBV
  dsimp only
  by_cases h64 : bitsOf ty ≥ 64
  · simp only [h64, ↓reduceIte]
  · by_cases hs : isSigned ty = true
    · simp only [h64, hs, ↓reduceIte, ofNat_eq_ofBitVec, ofBitVec_and, ofBitVec_xor, ofBitVec_sub]
    · simp only [h64, hs, ↓reduceIte, Bool.false_eq_true, ofNat_eq_ofBitVec, ofBitVec_and]

theorem bv_one_u (w : Nat) (hw : Width4 w) : (1#w).setWidth 64 = 1#64 := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide
theorem bv_zero_u (w : Nat) (hw : Width4 w) : (0#w).setWidth 64 = 0#64 := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide
theorem bv_one_i (w : Nat) (hw : Width4 w) : (1#w).signExtend 64 = 1#64 := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide
theorem bv_zero_i (w : Nat) (hw : Width4 w) : (0#w).signExtend 64 = 0#64 := by
  rcases hw with rfl | rfl | rfl | rfl <;> bv_decide

section Ops
variable (hplat : System.Platform.numBits = 64)
include hplat

/-- The width of a scalar type the compiler accepts, and its bound -/
theorem width (ty : ScalarTy) (h : bitsOf ty < 128) :
    Width4 ty.numBits ∧ ty.numBits = bitsOf ty ∧ ty.numBits ≤ 64 := by
  obtain ⟨hw, hb⟩ := ScalarTy.width4 hplat ty h
  exact ⟨hw, hb, by rcases hw with h | h | h | h <;> omega⟩

/-- The bitwise operations: the operation on the words -/
theorem scalarWord_bitop (op : ScalarBitop) (hop : op.bitwise = true) (ty : ScalarTy)
    (h : bitsOf ty < 128) (x y : ty.denote) :
    scalarWord ty (op.denote ty x y) = (bitop op).eval (scalarWord ty x) (scalarWord ty y) := by
  cases ty with
  | u ty =>
    obtain ⟨hw, _⟩ := UScalarTy.width4 hplat ty h
    cases op
    · exact ofBitVec_inj.mpr (bv_and_u _ hw x.bv y.bv)
    · exact ofBitVec_inj.mpr (bv_or_u _ hw x.bv y.bv)
    · exact ofBitVec_inj.mpr (bv_xor_u _ hw x.bv y.bv)
    all_goals simp [ScalarBitop.bitwise] at hop
  | i ty =>
    obtain ⟨hw, _⟩ := IScalarTy.width4 hplat ty h
    cases op
    · exact ofBitVec_inj.mpr (bv_and_i _ hw x.bv y.bv)
    · exact ofBitVec_inj.mpr (bv_or_i _ hw x.bv y.bv)
    · exact ofBitVec_inj.mpr (bv_xor_i _ hw x.bv y.bv)
    all_goals simp [ScalarBitop.bitwise] at hop

theorem scalarWord_bitNot (ty : ScalarTy) (h : bitsOf ty < 128) (x : ty.denote) :
    scalarWord ty (ty.bitNot x) =
      scalarWord ty x ^^^ UInt64.ofNat (if isSigned ty then 2 ^ 64 - 1 else 2 ^ (bitsOf ty) - 1) := by
  cases ty with
  | u ty =>
    obtain ⟨hw, hb⟩ := UScalarTy.width4 hplat ty h
    simp only [isSigned, Bool.false_eq_true, ↓reduceIte, ← hb]
    exact ofBitVec_inj.mpr (bv_not_u _ hw x.bv)
  | i ty =>
    obtain ⟨hw, _⟩ := IScalarTy.width4 hplat ty h
    simp only [isSigned, ↓reduceIte]
    exact ofBitVec_inj.mpr (bv_not_i _ hw x.bv)

/-- The casts: the word of the cast is the normalisation of the word -/
theorem scalarWord_cast (src tgt : ScalarTy) (hs : bitsOf src < 128) (ht : bitsOf tgt < 128)
    (x : src.denote) : scalarWord tgt (ScalarTy.cast src tgt x) = normW tgt (scalarWord src x) := by
  cases src with
  | u src =>
    obtain ⟨hw, _⟩ := UScalarTy.width4 hplat src hs
    cases tgt with
    | u tgt =>
      obtain ⟨hw', hb'⟩ := UScalarTy.width4 hplat tgt ht
      simp only [scalarWord, normW_ofBitVec]
      apply ofBitVec_inj.mpr
      show (x.bv.setWidth tgt.numBits).setWidth 64 = normBV (.u tgt) (x.bv.setWidth 64)
      rw [bv_cast_uu _ _ hw hw']
      simp only [normBV, isSigned, ← hb', Bool.false_eq_true, ↓reduceIte]
    | i tgt =>
      obtain ⟨hw', hb'⟩ := IScalarTy.width4 hplat tgt ht
      simp only [scalarWord, normW_ofBitVec]
      apply ofBitVec_inj.mpr
      show (x.bv.setWidth tgt.numBits).signExtend 64 = normBV (.i tgt) (x.bv.setWidth 64)
      rw [bv_cast_ui _ _ hw hw']
      simp only [normBV, isSigned, ← hb', ↓reduceIte]
  | i src =>
    obtain ⟨hw, _⟩ := IScalarTy.width4 hplat src hs
    cases tgt with
    | u tgt =>
      obtain ⟨hw', hb'⟩ := UScalarTy.width4 hplat tgt ht
      simp only [scalarWord, normW_ofBitVec]
      apply ofBitVec_inj.mpr
      show (x.bv.signExtend tgt.numBits).setWidth 64 = normBV (.u tgt) (x.bv.signExtend 64)
      rw [bv_cast_iu _ _ hw hw']
      simp only [normBV, isSigned, ← hb', Bool.false_eq_true, ↓reduceIte]
    | i tgt =>
      obtain ⟨hw', hb'⟩ := IScalarTy.width4 hplat tgt ht
      simp only [scalarWord, normW_ofBitVec]
      apply ofBitVec_inj.mpr
      show (x.bv.signExtend tgt.numBits).signExtend 64 = normBV (.i tgt) (x.bv.signExtend 64)
      rw [bv_cast_ii _ _ hw hw']
      simp only [normBV, isSigned, ← hb', ↓reduceIte]

theorem scalarWord_castFromBool (tgt : ScalarTy) (h : bitsOf tgt < 128) (b : Bool) :
    scalarWord tgt (ScalarTy.castFromBool tgt b) = boolWord b := by
  cases tgt with
  | u tgt =>
    obtain ⟨hw, _⟩ := UScalarTy.width4 hplat tgt h
    cases b
    · exact ofBitVec_inj.mpr (bv_zero_u _ hw)
    · exact ofBitVec_inj.mpr (bv_one_u _ hw)
  | i tgt =>
    obtain ⟨hw, _⟩ := IScalarTy.width4 hplat tgt h
    cases b
    · exact ofBitVec_inj.mpr (bv_zero_i _ hw)
    · exact ofBitVec_inj.mpr (bv_one_i _ hw)

/-- The literals -/
theorem scalarWord_uscalarLit (ty : UScalarTy) (h : bitsOf (.u ty) < 128) (n : Nat)
    (hn : n ≤ UScalar.cMax ty) : scalarWord (.u ty) (UScalar.ofNat n hn) = UInt64.ofNat n := by
  obtain ⟨hw, hb, hle⟩ := width hplat (.u ty) h
  apply ofBitVec_inj.mpr
  apply BitVec.toNat_eq.mpr
  have hv : (UScalar.ofNat n hn).val = n := UScalar.ofNatCore_val_eq _
  have hlt : n < 2 ^ ty.numBits := hv ▸ UScalar.hBounds _
  have h64 : 2 ^ ty.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hle
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UScalar.bv_toNat, hv]

theorem scalarWord_iscalarLit (ty : IScalarTy) (h : bitsOf (.i ty) < 128) (n : Int)
    (hn : IScalar.cMin ty ≤ n ∧ n ≤ IScalar.cMax ty) :
    scalarWord (.i ty) (IScalar.ofInt n hn) = UInt64.ofNat (wordOfInt n) := by
  obtain ⟨hw, _, hle⟩ := width hplat (.i ty) h
  simp only [ScalarTy.numBits] at hw hle
  apply ofBitVec_inj.mpr
  apply BitVec.toInt_inj.mp
  have hv : (IScalar.ofInt n hn).val = n := IScalar.ofInt_val_eq _
  have hbnd := IScalar.hBounds (IScalar.ofInt n hn)
  rw [hv] at hbnd
  rw [BitVec.toInt_signExtend, show (IScalar.ofInt n hn).bv.toInt = n from hv, Nat.min_eq_right hle]
  have e2 : BitVec.ofNat 64 (wordOfInt n) = BitVec.ofInt 64 n := by
    apply BitVec.toNat_eq.mpr
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    simp only [wordOfInt]
    have : (n % 2 ^ 64 + 2 ^ 64) % 2 ^ 64 = n % 2 ^ 64 := by omega
    rw [this]
    apply Nat.mod_eq_of_lt
    have : n % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos n (by decide)
    omega
  rw [e2, BitVec.toInt_ofInt]
  rcases hw with h | h | h | h <;> rw [h] at hbnd ⊢ <;> simp at hbnd <;>
    rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]

/-- The wrapping arithmetic: the operation on the words, normalised -/
theorem scalarWord_add (ty : ScalarTy) (h : bitsOf ty < 128) (x y : ty.denote) :
    scalarWord ty ((ScalarBinop.denoteU .add ty x y).getD x) = normW ty (scalarWord ty x + scalarWord ty y) := by
  cases ty with
  | u ty =>
    obtain ⟨hw, hb⟩ := UScalarTy.width4 hplat ty h
    simp only [ScalarBinop.denoteU, Option.getD_some, scalarWord, ofBitVec_add, normW_ofBitVec]
    apply ofBitVec_inj.mpr
    show (x.bv + y.bv).setWidth 64 = normBV (.u ty) (x.bv.setWidth 64 + y.bv.setWidth 64)
    rw [bv_add_u _ hw x.bv y.bv]
    simp only [normBV, isSigned, ← hb, Bool.false_eq_true, ↓reduceIte]
    rcases hw with h | h | h | h <;> simp [h] <;> try bv_decide
  | i ty =>
    obtain ⟨hw, hb⟩ := IScalarTy.width4 hplat ty h
    simp only [ScalarBinop.denoteU, Option.getD_some, scalarWord, ofBitVec_add, normW_ofBitVec]
    apply ofBitVec_inj.mpr
    show (x.bv + y.bv).signExtend 64 = normBV (.i ty) (x.bv.signExtend 64 + y.bv.signExtend 64)
    rw [bv_add_i _ hw x.bv y.bv]
    simp only [normBV, isSigned, ← hb, ↓reduceIte]
    rcases hw with h | h | h | h <;> simp [h] <;> try bv_decide

/-! ### Comparisons -/

theorem uscalarWord_inj (ty : UScalarTy) (h : bitsOf (.u ty) < 128) (x y : UScalar ty) :
    scalarWord (.u ty) x = scalarWord (.u ty) y ↔ x = y := by
  obtain ⟨hw, _⟩ := UScalarTy.width4 hplat ty h
  simp only [scalarWord, ofBitVec_inj, bv_setWidth_inj _ hw]
  exact ⟨fun e => by cases x; cases y; cases e; rfl, fun e => e ▸ rfl⟩

theorem iscalarWord_inj (ty : IScalarTy) (h : bitsOf (.i ty) < 128) (x y : IScalar ty) :
    scalarWord (.i ty) x = scalarWord (.i ty) y ↔ x = y := by
  obtain ⟨hw, _⟩ := IScalarTy.width4 hplat ty h
  simp only [scalarWord, ofBitVec_inj, bv_signExtend_inj _ hw]
  exact ⟨fun e => by cases x; cases y; cases e; rfl, fun e => e ▸ rfl⟩

theorem uscalar_toNat (ty : UScalarTy) (h : bitsOf (.u ty) < 128) (x : UScalar ty) :
    (scalarWord (.u ty) x).toNat = x.val := by
  obtain ⟨hw, hb, hle⟩ := width hplat (.u ty) h
  have h64 : 2 ^ ty.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hle
  simp only [scalarWord, UInt64.toNat_ofBitVec, BitVec.toNat_setWidth, UScalar.bv_toNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (UScalar.hBounds x) h64)

theorem uscalar_lt (ty : UScalarTy) (h : bitsOf (.u ty) < 128) (x y : UScalar ty) :
    decide (x < y) = L.Cmp.eval .ult (scalarWord (.u ty) x) (scalarWord (.u ty) y) := by
  simp only [L.Cmp.eval, decide_eq_decide, UInt64.lt_iff_toNat_lt, uscalar_toNat hplat ty h]
  exact Iff.rfl

theorem uscalar_le (ty : UScalarTy) (h : bitsOf (.u ty) < 128) (x y : UScalar ty) :
    decide (x ≤ y) = L.Cmp.eval .ule (scalarWord (.u ty) x) (scalarWord (.u ty) y) := by
  simp only [L.Cmp.eval, decide_eq_decide, UInt64.le_iff_toNat_le, uscalar_toNat hplat ty h]
  exact Iff.rfl

theorem iscalar_lt (ty : IScalarTy) (h : bitsOf (.i ty) < 128) (x y : IScalar ty) :
    decide (x < y) = L.Cmp.eval .slt (scalarWord (.i ty) x) (scalarWord (.i ty) y) := by
  obtain ⟨hw, _⟩ := IScalarTy.width4 hplat ty h
  simp only [L.Cmp.eval, decide_eq_decide, Int64.lt_iff_toBitVec_slt, UInt64.toBitVec_toInt64,
    scalarWord, UInt64.toBitVec_ofBitVec, bv_slt _ hw, BitVec.slt_eq_decide, decide_eq_true_eq]
  exact Iff.rfl

theorem iscalar_le (ty : IScalarTy) (h : bitsOf (.i ty) < 128) (x y : IScalar ty) :
    decide (x ≤ y) = L.Cmp.eval .sle (scalarWord (.i ty) x) (scalarWord (.i ty) y) := by
  obtain ⟨hw, _⟩ := IScalarTy.width4 hplat ty h
  simp only [L.Cmp.eval, decide_eq_decide, Int64.le_iff_toBitVec_sle, UInt64.toBitVec_toInt64,
    scalarWord, UInt64.toBitVec_ofBitVec, bv_sle _ hw, BitVec.sle_eq_decide, decide_eq_true_eq]
  exact Iff.rfl

end Ops

/-! ### Booleans and characters -/

theorem boolWord_inj (a b : Bool) : boolWord a = boolWord b ↔ a = b := by
  cases a <;> cases b <;> simp [boolWord]

theorem boolWord_and (a b : Bool) : boolWord (a && b) = boolWord a &&& boolWord b := by
  cases a <;> cases b <;> rfl
theorem boolWord_or (a b : Bool) : boolWord (a || b) = boolWord a ||| boolWord b := by
  cases a <;> cases b <;> rfl
theorem boolWord_xor (a b : Bool) : boolWord (a ^^ b) = boolWord a ^^^ boolWord b := by
  cases a <;> cases b <;> rfl
theorem boolWord_not (a : Bool) : boolWord (!a) = boolWord a ^^^ 1 := by
  cases a <;> rfl

theorem bool_lt (a b : Bool) : decide (a < b) = L.Cmp.eval .ult (boolWord a) (boolWord b) := by
  cases a <;> cases b <;> decide
theorem bool_le (a b : Bool) : decide (a ≤ b) = L.Cmp.eval .ule (boolWord a) (boolWord b) := by
  cases a <;> cases b <;> decide

/-- The word of a character -/
def charWord (c : Char) : L.Word := UInt64.ofNat c.val.toNat

theorem charWord_toNat (c : Char) : (charWord c).toNat = c.val.toNat := by
  simp only [charWord, UInt64.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans c.val.toNat_lt (by decide))

theorem charWord_inj (c d : Char) : charWord c = charWord d ↔ c = d := by
  constructor
  · intro h
    have := congrArg UInt64.toNat h
    simp only [charWord_toNat] at this
    exact Char.ext (UInt32.toNat_inj.mp this)
  · intro h; rw [h]

theorem char_lt (c d : Char) : decide (c < d) = L.Cmp.eval .ult (charWord c) (charWord d) := by
  simp only [L.Cmp.eval, decide_eq_decide, UInt64.lt_iff_toNat_lt, charWord_toNat]
  exact ⟨fun h => UInt32.lt_iff_toNat_lt.mp h, fun h => UInt32.lt_iff_toNat_lt.mpr h⟩
theorem char_le (c d : Char) : decide (c ≤ d) = L.Cmp.eval .ule (charWord c) (charWord d) := by
  simp only [L.Cmp.eval, decide_eq_decide, UInt64.le_iff_toNat_le, charWord_toNat]
  exact ⟨fun h => UInt32.le_iff_toNat_le.mp h, fun h => UInt32.le_iff_toNat_le.mpr h⟩

end Aeneas.Deep.CompileLCorrect

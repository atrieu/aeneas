module
public import Curve25519Dalek.Deep
public import Aeneas.Deep.Replace
import Aeneas.Tactic.Misc.FCongr.FCongr
@[expose] public section

/-! # The replacements of deep terms of curve25519-dalek

`FieldElement51::square2` (the 64-bit backend) and `FieldElement2625::square2` (the 32-bit one)
double the limbs of a square through an `IterMut` (`for limb in &mut square { *limb *= 2 }`):
the state of the loop holds the composition of the backward functions of the limbs, which the
IR does not have. Each is given a replacement (`Aeneas/Deep/Replace.lean`): the doubling written
out with the primitives of arrays, the limbs read and doubled in order, then written. Its
theorem follows from the unrolling of the loop (`IterMut.loop_updateBody_eq`), then the kernel
(the replacement denotes the code written out). No assumption. `#deep_replace` records the
replacements; the generators take them.

`pipeline.sh` copies this file to `Curve25519Dalek/Replacements.lean` in the clone; the variants
(`VariantsDalek.lean`) import it. -/

open Aeneas Aeneas.Std Result Aeneas.Deep

namespace Curve25519Dalek

local notation "U64T" => Ty.scalar (ScalarTy.u UScalarTy.U64)
local notation "UsizeT" => Ty.scalar (ScalarTy.u UScalarTy.Usize)
local notation "DeepExpr" => Expr TypeName FunName GlobalName

/-- The variable of index `i` of a context -/
def replVar {Γ : List (Ty TypeName)} {τ : Ty TypeName} : (i : Nat) → Γ[i]? = some τ → Var TypeName Γ τ :=
  fun i h => match Γ, i, h with
    | _ :: _, 0, h => by cases h; exact .zero
    | _ :: _, i + 1, h => .succ (replVar i h)

/-- An array of `n` words -/
@[reducible] def wordsT (n : Nat) (hn : n ≤ UScalar.cMax .Usize) : Ty TypeName := .array U64T (.lit n hn)

/-- The element `i` of the array at `a`, then its double by `op` (`x * 2` or `x + x`) -/
def replDouble {Γ : List (Ty TypeName)} {β : Ty TypeName} {n : Nat} {hn : n ≤ UScalar.cMax .Usize}
    (op : DeepExpr ⟨[], []⟩ (U64T :: Γ) (.result U64T)) (a : Var TypeName Γ (wordsT n hn)) (i : Nat)
    (hi : i ≤ UScalar.cMax .Usize) (k : DeepExpr ⟨[], []⟩ (U64T :: U64T :: Γ) (.result β)) :
    DeepExpr ⟨[], []⟩ Γ (.result β) :=
  .bind (.call (.prim .arrayIndex) [U64T] [.lit n hn] [wordsT n hn, UsizeT] (.result U64T) rfl rfl
      (.cons (.var a) (.cons (.uscalarLit .Usize i hi) .nil))) .var
    (.bind op .var k)

/-- `x * 2` -/
def replMul2 {Γ : List (Ty TypeName)} : DeepExpr ⟨[], []⟩ (U64T :: Γ) (.result U64T) :=
  .scalarBinop .mul (.u .U64) (.var .zero) (.uscalarLit .U64 2 (by decide))

/-- `x + x` -/
def replAddSelf {Γ : List (Ty TypeName)} : DeepExpr ⟨[], []⟩ (U64T :: Γ) (.result U64T) :=
  .scalarBinop .add (.u .U64) (.var .zero) (.var .zero)

/-- The write of the element `i` of the array at `a`, the value at `d` -/
def replWrite {Γ : List (Ty TypeName)} {β : Ty TypeName} {n : Nat} {hn : n ≤ UScalar.cMax .Usize}
    (a : Var TypeName Γ (wordsT n hn)) (d : Var TypeName Γ U64T) (i : Nat) (hi : i ≤ UScalar.cMax .Usize)
    (k : DeepExpr ⟨[], []⟩ (wordsT n hn :: Γ) (.result β)) : DeepExpr ⟨[], []⟩ Γ (.result β) :=
  .bind (.call (.prim .arrayUpdate) [U64T] [.lit n hn] [wordsT n hn, UsizeT, U64T] (.result (wordsT n hn))
      rfl rfl (.cons (.var a) (.cons (.uscalarLit .Usize i hi) (.cons (.var d) .nil)))) .var k

/-! ## `FieldElement51::square2` -/

namespace backend.serial.u64.field

/-- `square2` with the doubling of the limbs written out -/
def FieldElement51.square2_alt (self : FieldElement51) : Result FieldElement51 := do
  let sq ← square_limbs self
  let l0 ← Array.index_usize sq 0#usize
  let d0 ← l0 * 2#u64
  let l1 ← Array.index_usize sq 1#usize
  let d1 ← l1 * 2#u64
  let l2 ← Array.index_usize sq 2#usize
  let d2 ← l2 * 2#u64
  let l3 ← Array.index_usize sq 3#usize
  let d3 ← l3 * 2#u64
  let l4 ← Array.index_usize sq 4#usize
  let d4 ← l4 * 2#u64
  let a4 ← Array.update sq 4#usize d4
  let a3 ← Array.update a4 3#usize d3
  let a2 ← Array.update a3 2#usize d2
  let a1 ← Array.update a2 1#usize d1
  let a0 ← Array.update a1 0#usize d0
  ok a0

theorem FieldElement51.square2_loop_eq (it back) : FieldElement51.square2_loop it back =
    loop (fun (p : core.slice.iter.IterMut U64 × (core.slice.iter.IterMut U64 → core.slice.iter.IterMut U64)) =>
      core.slice.iter.IterMut.updateBody (fun x => x * 2#u64) p.1 p.2) (it, back) := by
  unfold FieldElement51.square2_loop
  have hbody : ∀ it back, FieldElement51.square2_loop.body it back =
      core.slice.iter.IterMut.updateBody (fun x => x * 2#u64) it back := by iter_mut_update_body
  simp only [hbody]

/-- `square2` is its doubling written out: the loop unrolled -/
theorem FieldElement51.square2_eq_alt (self : FieldElement51) :
    FieldElement51.square2 self = FieldElement51.square2_alt self := by
  unfold FieldElement51.square2 FieldElement51.square2_alt
  simp only [FieldElement51.square2_loop_eq]
  generalize (2#u64 : U64) = two
  congr 1
  funext sq
  simp only [MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter, bind_ok, uncurry]
  rw [IterMut.loop_updateBody_eq _ _ 5 0 _ (by simp)]
  simp only [IterMut.updFrom]
  simp [Array.index_usize, Array.update, Array.to_slice, Slice.setAtNat, Array.from_slice]

def FieldElement51.square2.deep_replace :
    DeepExpr ⟨[], []⟩ [wordsT 5 (by decide)] (.result (wordsT 5 (by decide))) :=
  .bind (.call (.crate FunName.backend_serial_u64_field_square_limbs) [] [] [wordsT 5 (by decide)]
      (.result (wordsT 5 (by decide))) rfl rfl (.cons (.var .zero) .nil)) .var <|
  -- the limbs, doubled: sq = 0, then d0 = 0, l0 = 1, sq = 2, …
  replDouble replMul2 (replVar 0 rfl) 0 (by decide) <|
  replDouble replMul2 (replVar 2 rfl) 1 (by decide) <|
  replDouble replMul2 (replVar 4 rfl) 2 (by decide) <|
  replDouble replMul2 (replVar 6 rfl) 3 (by decide) <|
  replDouble replMul2 (replVar 8 rfl) 4 (by decide) <|
  -- then written: the array (sq = 10, then the last written), the doubles at 0, 3, 6, …
  replWrite (replVar 10 rfl) (replVar 0 rfl) 4 (by decide) <|
  replWrite (replVar 0 rfl) (replVar 3 rfl) 3 (by decide) <|
  replWrite (replVar 0 rfl) (replVar 6 rfl) 2 (by decide) <|
  replWrite (replVar 0 rfl) (replVar 9 rfl) 1 (by decide) <|
  replWrite (replVar 0 rfl) (replVar 12 rfl) 0 (by decide) <|
  .ok (.var .zero)

theorem FieldElement51.square2.deep_replace_eq (self : FieldElement51) :
    FieldElement51.square2 self = FieldElement51.square2.deep_replace.denote (self ::ₑ .nil) := by
  rw [FieldElement51.square2_eq_alt]
  deep_rfl

end backend.serial.u64.field

/-! ## `FieldElement2625::square2` -/

namespace backend.serial.u32.field

/-- `square2` with the doubling of the coefficients written out -/
def FieldElement2625.square2_alt (self : FieldElement2625) : Result FieldElement2625 := do
  let coeffs ← FieldElement2625.square_inner self
  let c0 ← Array.index_usize coeffs 0#usize
  let d0 ← c0 + c0
  let c1 ← Array.index_usize coeffs 1#usize
  let d1 ← c1 + c1
  let c2 ← Array.index_usize coeffs 2#usize
  let d2 ← c2 + c2
  let c3 ← Array.index_usize coeffs 3#usize
  let d3 ← c3 + c3
  let c4 ← Array.index_usize coeffs 4#usize
  let d4 ← c4 + c4
  let c5 ← Array.index_usize coeffs 5#usize
  let d5 ← c5 + c5
  let c6 ← Array.index_usize coeffs 6#usize
  let d6 ← c6 + c6
  let c7 ← Array.index_usize coeffs 7#usize
  let d7 ← c7 + c7
  let c8 ← Array.index_usize coeffs 8#usize
  let d8 ← c8 + c8
  let c9 ← Array.index_usize coeffs 9#usize
  let d9 ← c9 + c9
  let a9 ← Array.update coeffs 9#usize d9
  let a8 ← Array.update a9 8#usize d8
  let a7 ← Array.update a8 7#usize d7
  let a6 ← Array.update a7 6#usize d6
  let a5 ← Array.update a6 5#usize d5
  let a4 ← Array.update a5 4#usize d4
  let a3 ← Array.update a4 3#usize d3
  let a2 ← Array.update a3 2#usize d2
  let a1 ← Array.update a2 1#usize d1
  let a0 ← Array.update a1 0#usize d0
  FieldElement2625.reduce a0

theorem FieldElement2625.square2_loop_eq (it back) : FieldElement2625.square2_loop it back =
    loop (fun (p : core.slice.iter.IterMut U64 × (core.slice.iter.IterMut U64 → core.slice.iter.IterMut U64)) =>
      core.slice.iter.IterMut.updateBody (fun x => x + x) p.1 p.2) (it, back) := by
  unfold FieldElement2625.square2_loop
  have hbody : ∀ it back, FieldElement2625.square2_loop.body it back =
      core.slice.iter.IterMut.updateBody (fun x => x + x) it back := by iter_mut_update_body
  simp only [hbody]

/-- `square2` is its doubling written out: the loop unrolled -/
theorem FieldElement2625.square2_eq_alt (self : FieldElement2625) :
    FieldElement2625.square2 self = FieldElement2625.square2_alt self := by
  unfold FieldElement2625.square2 FieldElement2625.square2_alt
  simp only [FieldElement2625.square2_loop_eq]
  congr 1
  funext coeffs
  simp only [MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter, bind_ok, uncurry]
  rw [IterMut.loop_updateBody_eq _ _ 10 0 _ (by simp)]
  simp only [IterMut.updFrom]
  simp [Array.index_usize, Array.update, Array.to_slice, Slice.setAtNat, Array.from_slice]

def FieldElement2625.square2.deep_replace :
    DeepExpr ⟨[], []⟩ [.array (.scalar (.u .U32)) (.lit 10 (by decide))]
      (.result (.array (.scalar (.u .U32)) (.lit 10 (by decide)))) :=
  .bind (.call (.crate FunName.backend_serial_u32_field_FieldElement2625_square_inner) [] []
      [.array (.scalar (.u .U32)) (.lit 10 (by decide))] (.result (wordsT 10 (by decide))) rfl rfl
      (.cons (.var .zero) .nil)) .var <|
  -- the coefficients, doubled: coeffs = 0, then d0 = 0, c0 = 1, coeffs = 2, …
  replDouble replAddSelf (replVar 0 rfl) 0 (by decide) <|
  replDouble replAddSelf (replVar 2 rfl) 1 (by decide) <|
  replDouble replAddSelf (replVar 4 rfl) 2 (by decide) <|
  replDouble replAddSelf (replVar 6 rfl) 3 (by decide) <|
  replDouble replAddSelf (replVar 8 rfl) 4 (by decide) <|
  replDouble replAddSelf (replVar 10 rfl) 5 (by decide) <|
  replDouble replAddSelf (replVar 12 rfl) 6 (by decide) <|
  replDouble replAddSelf (replVar 14 rfl) 7 (by decide) <|
  replDouble replAddSelf (replVar 16 rfl) 8 (by decide) <|
  replDouble replAddSelf (replVar 18 rfl) 9 (by decide) <|
  -- then written: the array (coeffs = 20, then the last written), the doubles at 0, 3, 6, …
  replWrite (replVar 20 rfl) (replVar 0 rfl) 9 (by decide) <|
  replWrite (replVar 0 rfl) (replVar 3 rfl) 8 (by decide) <|
  replWrite (replVar 0 rfl) (replVar 6 rfl) 7 (by decide) <|
  replWrite (replVar 0 rfl) (replVar 9 rfl) 6 (by decide) <|
  replWrite (replVar 0 rfl) (replVar 12 rfl) 5 (by decide) <|
  replWrite (replVar 0 rfl) (replVar 15 rfl) 4 (by decide) <|
  replWrite (replVar 0 rfl) (replVar 18 rfl) 3 (by decide) <|
  replWrite (replVar 0 rfl) (replVar 21 rfl) 2 (by decide) <|
  replWrite (replVar 0 rfl) (replVar 24 rfl) 1 (by decide) <|
  replWrite (replVar 0 rfl) (replVar 27 rfl) 0 (by decide) <|
  .call (.crate FunName.backend_serial_u32_field_FieldElement2625_reduce) [] [] [wordsT 10 (by decide)]
    (.result (.array (.scalar (.u .U32)) (.lit 10 (by decide)))) rfl rfl (.cons (.var .zero) .nil)

theorem FieldElement2625.square2.deep_replace_eq (self : FieldElement2625) :
    FieldElement2625.square2 self = FieldElement2625.square2.deep_replace.denote (self ::ₑ .nil) := by
  rw [FieldElement2625.square2_eq_alt]
  deep_rfl

end backend.serial.u32.field

end Curve25519Dalek

#deep_replace Curve25519Dalek.backend.serial.u64.field.FieldElement51.square2
#deep_replace Curve25519Dalek.backend.serial.u32.field.FieldElement2625.square2

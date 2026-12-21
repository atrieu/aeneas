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

/-! ## `read_le_u64_into`

The loop converts each chunk of eight bytes of `src` to an array (`TryFrom<&[u8]> for [u8; 8]`,
then `Result::expect`), which the IR does not have (the `Result` of Rust as a value, the message
of `expect` a string). The chunk is the range `8 * i .. 8 * i + 8` of `src`, of eight bytes when
it is taken: the conversion is the array of its bytes, read one by one (`tryFrom_expect8`). The
function itself formats the message of its assertion before it panics (`fmt::Arguments::new`,
whose model is a unit value): the replacement panics. -/

namespace scalar

/-- A bind on a computation which returns or fails: the continuations need only agree on its
values -/
theorem bind_congr_okOrFail {α β : Type} (m : Result α) (hm : (∃ v, m = ok v) ∨ ∃ e, m = fail e)
    (f g : α → Result β) (h : ∀ v, m = ok v → f v = g v) : Std.bind m f = Std.bind m g := by
  rcases hm with ⟨v, rfl⟩ | ⟨e, rfl⟩
  · simp only [bind_ok]; exact h v rfl
  · simp only [bind_fail]

theorem usize_add_okOrFail (x y : Usize) : (∃ v, x + y = ok v) ∨ ∃ e, x + y = fail e := by
  have h := UScalar.add_equiv x y
  generalize x + y = r at h
  cases r with
  | ret v => exact .inl ⟨v, rfl⟩
  | vis i k =>
    cases i with
    | fail e =>
      right; refine ⟨e, ?_⟩
      rw [Result.fail_eq_vis]; congr; funext o; exact o.elim
  | div => simp at h

theorem usize_add_ok (x y z : Usize) (h : x + y = ok z) : z.val = x.val + y.val := by
  have h' := UScalar.add_equiv x y
  rw [h] at h'
  simp only [Result.match.ok] at h'
  exact h'.2.1

theorem index_range_okOrFail {T : Type} (s : Slice T) (r : core.ops.range.Range Usize) :
    (∃ v, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s r = ok v) ∨
      ∃ e, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s r = fail e := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
  split <;> simp

/-- The sub-slice of a range has the length of the range -/
theorem index_range_len {T : Type} (s : Slice T) (r : core.ops.range.Range Usize) (v : Slice T)
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s r = ok v) :
    v.length = r.end.val - r.start.val := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · rename_i hc
    rw [Result.ok.injEq] at h; subst h
    simp only [Slice.length]
    simp [List.slice] at hc ⊢
    omega
  · simp at h

/-- `TryFrom<&[u8]> for [u8; 8]`, then `expect`, on a slice of eight bytes: the array of its
bytes, read one by one -/
theorem tryFrom_expect8 {β : Type} (bytes : Slice U8) (h : bytes.length = 8) (msg : Str)
    (k : Array U8 8#usize → Result β) :
    (Std.bind (core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 bytes) fun r =>
      Std.bind (core.result.Result.expect core.fmt.DebugTryFromSliceError r msg) k) =
    (Std.bind (Slice.index_usize bytes 0#usize) fun b0 =>
      Std.bind (Slice.index_usize bytes 1#usize) fun b1 =>
      Std.bind (Slice.index_usize bytes 2#usize) fun b2 =>
      Std.bind (Slice.index_usize bytes 3#usize) fun b3 =>
      Std.bind (Slice.index_usize bytes 4#usize) fun b4 =>
      Std.bind (Slice.index_usize bytes 5#usize) fun b5 =>
      Std.bind (Slice.index_usize bytes 6#usize) fun b6 =>
      Std.bind (Slice.index_usize bytes 7#usize) fun b7 =>
      k (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])) := by
  have : ∃ b0 b1 b2 b3 b4 b5 b6 b7, bytes.val = [b0, b1, b2, b3, b4, b5, b6, b7] := by
    simp only [Slice.length] at h
    generalize bytes.val = l at h ⊢
    rcases l with _|⟨b0,_|⟨b1,_|⟨b2,_|⟨b3,_|⟨b4,_|⟨b5,_|⟨b6,_|⟨b7,_|⟨b8,l⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h ⊢
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hv⟩ := this
  have hn : bytes.length = (8#usize : Usize).val := h
  simp only [core.array.TryFromArrayCopySlice.try_from, hn, _root_.dite_true,
    core.result.Result.expect, Slice.index_usize, Slice.getElem?_Usize_eq, hv]
  simp
  rfl

/-- The body of the loop, the chunk converted byte by byte -/
def read_le_u64_into_loop.body_alt (src : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
    (dst : Slice Std.U64) :
    Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64)) (Slice Std.U64)) := do
  let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (ControlFlow.done dst)
  | some i =>
    let i1 ← 8#usize * i
    let i2 ← i1 + 8#usize
    let bytes ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) src
      { start := i1, «end» := i2 }
    let b0 ← Slice.index_usize bytes 0#usize
    let b1 ← Slice.index_usize bytes 1#usize
    let b2 ← Slice.index_usize bytes 2#usize
    let b3 ← Slice.index_usize bytes 3#usize
    let b4 ← Slice.index_usize bytes 4#usize
    let b5 ← Slice.index_usize bytes 5#usize
    let b6 ← Slice.index_usize bytes 6#usize
    let b7 ← Slice.index_usize bytes 7#usize
    let val ← lift (core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7]))
    let s ← Slice.update dst i val
    ok (ControlFlow.cont (iter1, s))

theorem read_le_u64_into_loop.body_eq_alt (src iter dst) :
    read_le_u64_into_loop.body src iter dst = read_le_u64_into_loop.body_alt src iter dst := by
  unfold read_le_u64_into_loop.body read_le_u64_into_loop.body_alt
  apply congrArg (Std.bind _); funext p; obtain ⟨o, iter1⟩ := p
  cases o with
  | none => rfl
  | some i =>
    apply congrArg (Std.bind _); funext i1
    apply bind_congr_okOrFail _ (usize_add_okOrFail _ _)
    intro i2 hi2
    apply bind_congr_okOrFail _ (index_range_okOrFail _ _)
    intro bytes hb
    have hlen : bytes.length = 8 := by
      rw [index_range_len _ _ _ hb, usize_add_ok _ _ _ hi2]; simp
    rw [tryFrom_expect8 bytes hlen]

local notation "U8T" => Ty.scalar (ScalarTy.u UScalarTy.U8)
/-- `Range<usize>` -/
@[reducible] def RangeT : Ty TypeName := .adt (.builtin .range) [UsizeT] []
local notation "SliceU8" => Ty.slice (Ty.scalar (ScalarTy.u UScalarTy.U8))
local notation "SliceU64" => Ty.slice (Ty.scalar (ScalarTy.u UScalarTy.U64))
/-- The state of the loop: the range and the slice of words -/
@[reducible] def StateT : Ty TypeName := .tuple [RangeT, .slice U64T]

/-- The read of the byte `k` of the slice at `bytes` -/
def replByte {Γ : List (Ty TypeName)} {β : Ty TypeName} (bytes : Var TypeName Γ SliceU8) (k : Nat)
    (hk : k ≤ UScalar.cMax .Usize) (c : DeepExpr ⟨[], []⟩ (U8T :: Γ) (.result β)) :
    DeepExpr ⟨[], []⟩ Γ (.result β) :=
  .bind (.call (.prim .sliceIndex) [U8T] [] [SliceU8, UsizeT] (.result U8T) rfl rfl
      (.cons (.var bytes) (.cons (.uscalarLit .Usize k hk) .nil))) .var c

def read_le_u64_into_loop.body.deep_replace :
    DeepExpr ⟨[], []⟩ [SliceU8, RangeT, SliceU64] (.result (.controlFlow StateT SliceU64)) :=
  -- src = 0, iter = 1, dst = 2
  .bind (.call (.prim (.rangeNext .Usize)) [] [] [RangeT]
      (.result (.tuple [.adt (.builtin .option) [UsizeT] [], RangeT])) rfl rfl
      (.cons (.var (replVar 1 rfl)) .nil)) (.tuple (.cons .var (.cons .var .nil))) <|
  -- o = 0, iter1 = 1, src = 2, iter = 3, dst = 4
  .match_ (.builtin .option) [UsizeT] [] [[], [UsizeT]] rfl (.var .zero)
    (.cons (.ok (.break_ StateT SliceU64 (.var (replVar 4 rfl))))
    (.cons
      -- i = 0, o = 1, iter1 = 2, src = 3, iter = 4, dst = 5
      (.bind (.scalarBinop .mul (.u .Usize) (.uscalarLit .Usize 8 (by decide)) (.var .zero)) .var <|
       .bind (.scalarBinop .add (.u .Usize) (.var .zero) (.uscalarLit .Usize 8 (by decide))) .var <|
       -- i2 = 0, i1 = 1, i = 2, o = 3, iter1 = 4, src = 5
       .bind (.call (.prim .sliceIndexRange) [U8T] [] [SliceU8, RangeT] (.result SliceU8) rfl rfl
           (.cons (.var (replVar 5 rfl))
             (.cons (.ctor (.builtin .range) 0 [UsizeT] [] [UsizeT, UsizeT] rfl
               (.cons (.var (replVar 1 rfl)) (.cons (.var .zero) .nil))) .nil))) .var <|
       -- bytes = 0, then the bytes b0 … b7 (b7 = 0, …, b0 = 7, bytes = 8)
       replByte (replVar 0 rfl) 0 (by decide) <| replByte (replVar 1 rfl) 1 (by decide) <|
       replByte (replVar 2 rfl) 2 (by decide) <| replByte (replVar 3 rfl) 3 (by decide) <|
       replByte (replVar 4 rfl) 4 (by decide) <| replByte (replVar 5 rfl) 5 (by decide) <|
       replByte (replVar 6 rfl) 6 (by decide) <| replByte (replVar 7 rfl) 7 (by decide) <|
       .bind (.call (.prim .lift) [U64T] [] [U64T] (.result U64T) rfl rfl
           (.cons (.call (.prim (.fromLeBytes .U64)) [] [] [.array U8T (.lit 8 (by decide))] U64T rfl rfl
             (.cons (.array U8T 8 (by decide)
               (.cons (.var (replVar 7 rfl)) (.cons (.var (replVar 6 rfl)) (.cons (.var (replVar 5 rfl))
               (.cons (.var (replVar 4 rfl)) (.cons (.var (replVar 3 rfl)) (.cons (.var (replVar 2 rfl))
               (.cons (.var (replVar 1 rfl)) (.cons (.var .zero) .nil))))))))) .nil)) .nil)) .var <|
       -- val = 0, b7 … b0 = 1 … 8, bytes = 9, i2 = 10, i1 = 11, i = 12, o = 13, iter1 = 14,
       -- src = 15, iter = 16, dst = 17
       .bind (.call (.prim .sliceUpdate) [U64T] [] [SliceU64, UsizeT, U64T] (.result SliceU64) rfl rfl
           (.cons (.var (replVar 17 rfl)) (.cons (.var (replVar 12 rfl)) (.cons (.var .zero) .nil)))) .var <|
       -- s = 0, …, iter1 = 15
       .ok (.continue_ StateT SliceU64 (.tuple (.cons (.var (replVar 15 rfl)) (.cons (.var .zero) .nil)))))
    .nil))

theorem read_le_u64_into_loop.body.deep_replace_eq (src : Slice Std.U8)
    (iter : core.ops.range.Range Std.Usize) (dst : Slice Std.U64) :
    read_le_u64_into_loop.body src iter dst =
      read_le_u64_into_loop.body.deep_replace.denote (src ::ₑ iter ::ₑ dst ::ₑ .nil) := by
  rw [read_le_u64_into_loop.body_eq_alt]
  deep_rfl

/-- The function, its panic without the formatting of the message -/
def read_le_u64_into_alt (src : Slice Std.U8) (dst : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len src
  let i1 := Slice.len dst
  let i2 ← 8#usize * i1
  if i = i2
  then
    let i3 := Slice.len dst
    read_le_u64_into_loop { start := 0#usize, «end» := i3 } src dst
  else fail .panic

theorem read_le_u64_into_eq_alt (src dst) : read_le_u64_into src dst = read_le_u64_into_alt src dst := by
  unfold read_le_u64_into read_le_u64_into_alt
  simp only [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new]
  congr 1; funext i2
  split
  · rfl
  · erw [Aeneas.Std.bind_ok, Aeneas.Std.bind_ok, Aeneas.Std.bind_ok]

def read_le_u64_into.deep_replace :
    DeepExpr ⟨[], []⟩ [SliceU8, SliceU64] (.result SliceU64) :=
  -- src = 0, dst = 1
  .let_ (.call (.prim .sliceLen) [U8T] [] [SliceU8] UsizeT rfl rfl (.cons (.var .zero) .nil)) .var <|
  .let_ (.call (.prim .sliceLen) [U64T] [] [SliceU64] UsizeT rfl rfl
    (.cons (.var (replVar 2 rfl)) .nil)) .var <|
  .bind (.scalarBinop .mul (.u .Usize) (.uscalarLit .Usize 8 (by decide)) (.var .zero)) .var <|
  -- i2 = 0, i1 = 1, i = 2, src = 3, dst = 4
  .ite (.eq (.var (replVar 2 rfl)) (.var .zero))
    (.let_ (.call (.prim .sliceLen) [U64T] [] [SliceU64] UsizeT rfl rfl
        (.cons (.var (replVar 4 rfl)) .nil)) .var <|
      .call (.crate FunName.scalar_read_le_u64_into_loop) [] [] [RangeT, SliceU8, SliceU64]
        (.result SliceU64) rfl rfl
        (.cons (.ctor (.builtin .range) 0 [UsizeT] [] [UsizeT, UsizeT] rfl
            (.cons (.uscalarLit .Usize 0 (by decide)) (.cons (.var .zero) .nil)))
          (.cons (.var (replVar 4 rfl)) (.cons (.var (replVar 5 rfl)) .nil))))
    (.fail SliceU64 .panic)

theorem read_le_u64_into.deep_replace_eq (src : Slice Std.U8) (dst : Slice Std.U64) :
    read_le_u64_into src dst = read_le_u64_into.deep_replace.denote (src ::ₑ dst ::ₑ .nil) := by
  rw [read_le_u64_into_eq_alt]
  deep_rfl

end scalar

end Curve25519Dalek

#deep_replace Curve25519Dalek.backend.serial.u64.field.FieldElement51.square2
#deep_replace Curve25519Dalek.backend.serial.u32.field.FieldElement2625.square2
#deep_replace Curve25519Dalek.scalar.read_le_u64_into_loop.body
#deep_replace Curve25519Dalek.scalar.read_le_u64_into

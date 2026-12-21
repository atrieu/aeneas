module
public import Aeneas.Std
public import Aeneas.Do.Elab
@[expose] public section

/-! Shallow definitions copied from the generated tests (`tests/lean/Demo/Demo.lean` and
`tests/lean/Loops.lean`), in a module of their own so that the deep terms and theorems in
`Aeneas.Deep.Tests` exercise the cross-module situation of the real generated code. -/

open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.unusedVariables false

namespace Aeneas.Deep.Tests.Shallow

def choose
  {T : Type _} (b : Bool) (x : T) (y : T) :
  Result (T × (T → (T × T)))
  := do
  if b
  then let back := fun x1 => (x1, y)
       ok (x, back)
  else let back := fun y1 => (x, y1)
       ok (y, back)

def mul2_add1 (x : Std.U32) : Result Std.U32 := do
  let i ← x + x
  i + 1#u32

def use_mul2_add1 (x : Std.U32) (y : Std.U32) : Result Std.U32 := do
  let i ← mul2_add1 x
  i + y

def incr (x : Std.U32) : Result Std.U32 := do
  x + 1#u32

def use_incr : Result Unit := do
  let x ← incr 0#u32
  let x1 ← incr x
  let _ ← incr x1
  ok ()

inductive CList (T : Type _) where
| CCons : T → CList T → CList T
| CNil : CList T

def list_nth {T : Type _} (l : CList T) (i : Std.U32) : Result T := do
  match l with
  | CList.CCons x tl =>
    if i = 0#u32
    then ok x
    else let i1 ← i - 1#u32
         list_nth tl i1
  | CList.CNil => fail panic
partial_fixpoint

def list_nth_mut
  {T : Type _} (l : CList T) (i : Std.U32) :
  Result (T × (T → CList T))
  := do
  match l with
  | CList.CCons x tl =>
    if i = 0#u32
    then let back := fun t => CList.CCons t tl
         ok (x, back)
    else
      let i1 ← i - 1#u32
      let (x1, list_nth_mut_back) ← list_nth_mut tl i1
      let back := fun t => let tl1 := list_nth_mut_back t
                           CList.CCons x tl1
      ok (x1, back)
  | CList.CNil => fail panic
partial_fixpoint

def i32_id (i : Std.I32) : Result Std.I32 := do
  if i = 0#i32
  then ok 0#i32
  else let i1 ← i - 1#i32
       let i2 ← i32_id i1
       i2 + 1#i32
partial_fixpoint

mutual
def is_even (n : Std.U32) : Result Bool := do
  if n = 0#u32
  then ok true
  else let m ← n - 1#u32
       is_odd m
partial_fixpoint

def is_odd (n : Std.U32) : Result Bool := do
  if n = 0#u32
  then ok false
  else let m ← n - 1#u32
       is_even m
partial_fixpoint
end

def sum_loop.body
  (max : Std.U32) (i : Std.U32) (s : Std.U32) :
  Result (ControlFlow (Std.U32 × Std.U32) Std.U32)
  := do
  if i < max
  then let s1 ← s + i
       let i1 ← i + 1#u32
       ok (cont (i1, s1))
  else ok (done s)

def sum_loop (max : Std.U32) (i : Std.U32) (s : Std.U32) : Result Std.U32 := do
  loop
    (fun (i1, s1) => sum_loop.body max i1 s1)
    (i, s)

def sum (max : Std.U32) : Result Std.U32 := do
  let s ← sum_loop max 0#u32 0#u32
  s * 2#u32

/-! Struct patterns -/

structure Pair (T1 : Type _) (T2 : Type _) where
  x : T1
  y : T2

def pair_sum (p : Pair Std.U32 Std.U32) : Result Std.U32 := do
  let ⟨ a, b ⟩ := p
  a + b

def pair_sum_mono (p : Pair Std.U32 Std.U32) : Result Std.U32 := do
  let ⟨ a, b ⟩ ← ok p
  a + b

/-! Constructors and projections -/

def pair_fst (p : Pair Std.U32 Std.U32) : Std.U32 := p.x

def mk_pair (x : Std.U32) (y : Std.U32) : Pair Std.U32 Std.U32 := { x := x, y := y }

def mk_cons {T : Type _} (x : T) (tl : CList T) : CList T := CList.CCons x tl

/-! Primitives and builtin types -/

def arr_get (a : Array Std.U32 4#usize) (i : Std.Usize) : Result Std.U32 :=
  Array.index_usize a i

def lift_add (x : Std.U32) (y : Std.U32) : Result Std.U32 := lift (x &&& y)

/-- The wrapping arithmetic: a word, a narrow unsigned and a narrow signed scalar (normalised to
the width), a wide scalar (on the limbs) -/
def wrap_u64 (x : Std.U64) (y : Std.U64) : Result Std.U64 := lift (core.num.U64.wrapping_mul x y)
def wrap_u8 (x : Std.U8) (y : Std.U8) : Result Std.U8 := lift (core.num.U8.wrapping_sub x y)
def wrap_i8 (x : Std.I8) (y : Std.I8) : Result Std.I8 := lift (core.num.I8.wrapping_add x y)
def wrap_u128 (x : Std.U128) (y : Std.U128) : Result Std.U128 := lift (core.num.U128.wrapping_sub x y)

def opt_or (o : Option Std.U32) (d : Std.U32) : Std.U32 :=
  match o with
  | none => d
  | some x => x

def mk_some {T : Type _} (x : T) : Option T := some x

def vec_len {T : Type _} (v : alloc.vec.Vec T) : Std.Usize := alloc.vec.Vec.len v

/-- The borrow idiom of the translation: `a[i] += 1` -/
def arr_incr (a : Array Std.U32 4#usize) (i : Std.Usize) : Result (Array Std.U32 4#usize) := do
  let (x, index_mut_back) ← Array.index_mut_usize a i
  let x1 ← x + 1#u32
  ok (index_mut_back x1)

/-- A store into a parameter, by copy: the result owns its block (phase L.5d G4) -/
def arr_mk (a : Array Std.U32 4#usize) : Result (Array Std.U32 4#usize) :=
  Array.update a 1#usize 9#u32

/-- A store into an array of arrays (phase L.5d G6) -/
def arr2_set (a : Array (Array Std.U32 4#usize) 2#usize) (b : Array Std.U32 4#usize) :
    Result (Array (Array Std.U32 4#usize) 2#usize) :=
  Array.update a 1#usize b

/-- `v[i] = x` on a vector -/
def vec_set (v : alloc.vec.Vec Std.U32) (i : Std.Usize) (x : Std.U32) :
    Result (alloc.vec.Vec Std.U32) := do
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
  ok (index_mut_back x)

/-- A generic function, printed by the C printer at the instances reachable from the
closed functions (`use_pair_swap`) -/
def pair_swap {T : Type _} (p : Pair T T) : Pair T T := { x := p.y, y := p.x }

def use_pair_swap (p : Pair Std.U32 Std.U32) : Std.U32 := (pair_swap p).x

/-- An array literal, as the shallow printer prints it -/
def arr_lit (x y : Std.U32) : Array Std.U32 2#usize := Array.make 2#usize [ x, y ]

/-! The iterators over ranges: the primitives, as the shallow printer calls them -/

def range_next (r : core.ops.range.Range Std.Usize) :
    Result (Option Std.Usize × core.ops.range.Range Std.Usize) :=
  core.iter.range.IteratorRange.next core.iter.range.StepUsize r

/-- `Range<u32>::next`: the same primitive, at `u32` -/
def range_next_u32 (r : core.ops.range.Range Std.U32) :
    Result (Option Std.U32 × core.ops.range.Range Std.U32) :=
  core.iter.range.IteratorRange.next core.iter.range.StepU32 r

def range_rev (r : core.ops.range.Range Std.Usize) :
    Result (core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)) :=
  core.iter.traits.iterator.Iterator.rev.trait_default
    (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
    (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) r

def rev_next (r : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)) :
    Result (Option Std.Usize × core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)) :=
  core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
    (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) r

def range_step_by (r : core.ops.range.Range Std.Usize) (n : Std.Usize) :
    Result (core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize)) :=
  core.iter.traits.iterator.Iterator.step_by.trait_default
    (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) r n

def step_by_next (s : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize)) :
    Result (Option Std.Usize × core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize)) :=
  core.iter.adapters.step_by.IteratorStepBy.next
    (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) s

/-! The slice iterators: the primitives, as the shallow printer calls them -/

def slice_iter (s : Slice Std.U32) : Result (core.slice.iter.Iter Std.U32) :=
  core.slice.Slice.iter s

def slice_into_iter (s : Slice Std.U32) : Result (core.slice.iter.Iter Std.U32) :=
  SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s

def array_into_iter (a : Array Std.U32 2#usize) : Result (core.slice.iter.Iter Std.U32) :=
  SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter a

def slice_iter_next (it : core.slice.iter.Iter Std.U32) :
    Result (Option Std.U32 × core.slice.iter.Iter Std.U32) :=
  core.slice.iter.IteratorSliceIter.next it

/-- `Ord::cmp` on `i8` -/
def cmp_i8 (a b : Std.I8) : Ordering := core.cmp.impls.OrdI8.cmp a b

/-- `Ord::cmp` on `i16` -/
def cmp_i16 (a b : Std.I16) : Ordering := core.cmp.impls.OrdI16.cmp a b

/-- The mutable slice of an array: `a.as_mut_slice()[0] = x` -/
def arr_slice_set (a : Array Std.U32 4#usize) (x : Std.U32) : Result (Array Std.U32 4#usize) := do
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
  let s1 ← Slice.update s 0#usize x
  ok (to_slice_mut_back s1)

/-- `(&mut a[1..3])[0] = x`: the mutable sub-slice of an array, and its backward function -/
def arr_sub_set (a : Array Std.U32 4#usize) (x : Std.U32) : Result (Array Std.U32 4#usize) := do
  let (s, index_mut_back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)) a { start := 1#usize, «end» := 3#usize }
  let s1 ← Slice.update s 0#usize x
  ok (index_mut_back s1)

/-- `&s[i..j]`: the sub-slice -/
def sub_slice (s : Slice Std.U32) (i j : Std.Usize) : Result (Slice Std.U32) :=
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) s
    { start := i, «end» := j }

/-- `r.copy_from_slice(&a[1..3])` into an array of two elements, as the translation does: the
array as a mutable slice, the sub-slice of the array `a`, the model of `copy_from_slice` -/
def arr_copy_mid (a : Array Std.U32 4#usize) : Result (Array Std.U32 2#usize) := do
  let r := Array.repeat 2#usize 0#u32
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut r)
  let s1 ← core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)) a { start := 1#usize, «end» := 3#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
  ok (to_slice_mut_back s2)

/-- `(&a[..])[1]`: the array as a slice -/
def arr_full_get (a : Array Std.U32 4#usize) : Result Std.U32 := do
  let s ← core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice Std.U32)) a ()
  Slice.index_usize s 1#usize

/-- A borrow whose backward function escapes: not in the fragment of the compiler -/
def arr_borrow (a : Array Std.U32 4#usize) (i : Std.Usize) :
    Result (Std.U32 × (Std.U32 → Array Std.U32 4#usize)) :=
  Array.index_mut_usize a i

/-- `a.div_ceil(b)` on `usize` -/
def div_ceil_usize (a b : Std.Usize) : Result Std.Usize := core.num.Usize.div_ceil a b

/-- `x.to_le_bytes()` on `u32` -/
def le_bytes_u32 (x : Std.U32) : Array Std.U8 4#usize := core.num.U32.to_le_bytes x

/-- `u64::from_le_bytes(a)` -/
def from_le_u64 (a : Array Std.U8 8#usize) : Std.U64 := core.num.U64.from_le_bytes a

/-- `match w { 8 => x, 9 => x + 1, _ => 0 }`, as the translation writes it: a match on the
value of the scalar -/
def match_val (w : Std.Usize) (x : Std.U32) : Result Std.U32 :=
  match w.val with
  | 8 => ok x
  | 9 => x + 1#u32
  | _ => ok 0#u32

end Aeneas.Deep.Tests.Shallow

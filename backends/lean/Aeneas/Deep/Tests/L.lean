module
public import Aeneas.Deep.Tests
public import Aeneas.Deep.CompileL
public import Aeneas.Deep.LPrint
public import Aeneas.Deep.L.Semantics
public import Aeneas.Deep.L.Ser
public meta import Aeneas.Deep.Tests
public meta import Aeneas.Deep.CompileL
public meta import Aeneas.Deep.LPrint
public meta import Aeneas.Deep.L.Semantics
public meta import Aeneas.Deep.L.Ser
public import Aeneas.Deep.CDriver
public meta import Aeneas.Deep.CDriver
public meta import Aeneas.Deep.CPrint
@[expose] public section

/-! # The L compiler, run inside Lean

The hand-written terms of `Aeneas/Deep/Tests.lean` in the scalar fragment are compiled to L
(`Aeneas/Deep/CompileL.lean`) and run with the vendored semantics of L (`L.run`,
`Aeneas/Deep/L/Semantics.lean`); the values are those of the `reducesOn`/`execOn` checks of
`Tests.lean`. The text form (`LPrint.serProg`) is checked to parse back to the program,
and the signature tables the driver reads off a crate's instances agree with them. -/

namespace Aeneas.Deep.Tests.L

open Aeneas.Deep.Tests Compile CompileL LPrint

/-- The L function of a deep term (a closed one) -/
def compileTo {Γ : List (Ty TypeName)} {τ : Ty TypeName} (name : String)
    (e : Expr TypeName FunName GlobalName ⟨[], []⟩ Γ τ) : Option (String × _root_.L.FunDecl) :=
  match compile e with
  | .error _ => none
  | .ok s =>
    match compileFn (fun _ => {}) name id id s with
    | .ok (fd, _, _) => some (name, fd)
    | .error _ => none

/-- The same, with summaries of the callees (phase L.5d G4) -/
def compileToS {Γ : List (Ty TypeName)} {τ : Ty TypeName} (summ : Summs) (name : String)
    (e : Expr TypeName FunName GlobalName ⟨[], []⟩ Γ τ) : Option (String × _root_.L.FunDecl) :=
  match compile e with
  | .error _ => none
  | .ok s =>
    match compileFn summ name id id s with
    | .ok (fd, _, _) => some (name, fd)
    | .error _ => none

def fns : List (Option (String × _root_.L.FunDecl)) := [
  compileTo "mul2_add1" mul2_add1.deep,
  compileTo "use_mul2_add1" use_mul2_add1.deep,
  compileTo "i32_id" i32_id.deep,
  compileTo "is_even" is_even.deep,
  compileTo "is_odd" is_odd.deep,
  compileTo "sum_loop_body" sum_loop.body.deep,
  compileTo "sum_loop" sum_loop.deep,
  compileTo "sum" sum.deep,
  compileTo "pair_sum" pair_sum.deep,
  compileTo "pair_fst" pair_fst.deep,
  compileTo "mk_pair" mk_pair.deep,
  compileTo "lift_add" lift_add.deep,
  compileTo "wrap_u64" wrap_u64.deep,
  compileTo "wrap_u8" wrap_u8.deep,
  compileTo "wrap_i8" wrap_i8.deep,
  compileTo "wrap_u128" wrap_u128.deep,
  compileTo "opt_or" opt_or.deep,
  compileTo "match_val" match_val.deep]

-- every function of the fragment compiles
#guard fns.all (·.isSome)

def prog : _root_.L.Prog := fns.filterMap id

-- the text form parses back to the program (what `#deep_l` writes is what con-agua's
-- `e2e-l` reads)
#guard roundTrip prog

/-- Run a function of the program (the memory is empty: no arrays) -/
def runL (f : String) (args : List _root_.L.Word) : Option (List _root_.L.Word) :=
  (_root_.L.run prog 100000 f args {}).toOption.map (·.1)

#guard runL "mul2_add1" [3] == some [7]
-- `2 · 2³¹ + 1` wraps to `1` on `u32` (the model overflows: outside the contract)
#guard runL "mul2_add1" [2147483648] == some [1]
#guard runL "use_mul2_add1" [3, 4] == some [11]
#guard runL "i32_id" [2] == some [2]
-- mutual recursion: the functions call each other
#guard runL "is_even" [4] == some [1]
#guard runL "is_odd" [4] == some [0]
#guard runL "is_odd" [7] == some [1]
#guard runL "sum" [4] == some [12]
#guard runL "sum" [0] == some [0]
-- a pair is two words
#guard runL "pair_sum" [1, 2] == some [3]
#guard runL "pair_fst" [1, 2] == some [1]
#guard runL "mk_pair" [1, 2] == some [1, 2]
#guard runL "lift_add" [6, 3] == some [2]
-- the wrapping arithmetic: modulo the width; a signed scalar sign-extended in its word; a
-- `u128` in two words, the least significant first
#guard runL "wrap_u64" [2 ^ 63, 3] == some [2 ^ 63]
#guard runL "wrap_u8" [1, 2] == some [255]
#guard runL "wrap_i8" [127, 1] == some [2 ^ 64 - 128]
#guard runL "wrap_u128" [0, 0, 1, 0] == some [2 ^ 64 - 1, 2 ^ 64 - 1]
-- an option is a tag and a word
#guard runL "opt_or" [0, 0, 5] == some [5]
#guard runL "opt_or" [1, 1, 5] == some [1]
-- the match on the value of a scalar: the comparisons with the literals in order
#guard runL "match_val" [8, 5] == some [5]
#guard runL "match_val" [9, 5] == some [6]
#guard runL "match_val" [10, 5] == some [0]

/-! ## The arena

The containers: an array is the offset of its block in `HEAP`, a slice or a vector the
offset and the length; the updates allocate and copy. -/

def fnsA : List (Option (String × _root_.L.FunDecl)) := [
  compileTo "arr_get" arr_get.deep,
  compileTo "arr_incr" arr_incr.deep,
  compileTo "arr_lit" arr_lit.deep,
  compileTo "arr_slice_set" arr_slice_set.deep,
  compileTo "vec_set" vec_set.deep,
  compileTo "range_next" range_next.deep,
  compileTo "range_rev" range_rev.deep,
  compileTo "rev_next" rev_next.deep,
  compileTo "range_step_by" range_step_by.deep,
  compileTo "step_by_next" step_by_next.deep,
  compileTo "cmp_i8" cmp_i8.deep,
  compileTo "cmp_i16" cmp_i16.deep,
  compileTo "range_next_u32" range_next_u32.deep,
  compileTo "slice_iter" slice_iter.deep,
  compileTo "slice_into_iter" slice_into_iter.deep,
  compileTo "array_into_iter" array_into_iter.deep,
  compileTo "slice_iter_next" slice_iter_next.deep,
  compileTo "sub_slice" sub_slice.deep,
  compileTo "arr_copy_mid" arr_copy_mid.deep,
  compileTo "arr_full_get" arr_full_get.deep,
  compileTo "arr_sub_set" arr_sub_set.deep,
  compileTo "le_bytes_u32" le_bytes_u32.deep,
  compileTo "from_le_u64" from_le_u64.deep]

#guard fnsA.all (·.isSome)


def progA : _root_.L.Prog := fnsA.filterMap id ++ [("__alloc", allocFn)]

#guard roundTrip progA

/-- A memory whose arena holds the words `init` (`TOP` past them) with room for 64 more -/
def arena (init : List _root_.L.Word) : _root_.L.Mem :=
  (_root_.L.Mem.ofWords [(_root_.L.TieredArray.t0 HEAP, (init ++ List.replicate 64 0).toArray)]).setG TOP
    (UInt64.ofNat init.length)

/-- Run a function on an arena holding `init`: the results, and the arena up to `TOP` -/
def runA (f : String) (args : List _root_.L.Word) (init : List _root_.L.Word) :
    Option (List _root_.L.Word × List _root_.L.Word) :=
  match _root_.L.run progA 100000 f args (arena init) with
  | .ok (r, m) => some (r, (m.words (_root_.L.TieredArray.t0 HEAP)).toList.take (m.glob TOP).toNat)
  | .error _ => none

-- a read leaves the arena as it is
#guard runA "arr_get" [0, 2] [10, 20, 30, 40] == some ([30], [10, 20, 30, 40])
-- `a[i] += 1`: the borrow reads the element, its backward function copies the block
#guard runA "arr_incr" [0, 1] [10, 20, 30, 40] == some ([4], [10, 20, 30, 40, 10, 21, 30, 40])
-- an array literal is a fresh block
#guard runA "arr_lit" [7, 8] [] == some ([0], [7, 8])
-- `a.as_mut_slice()[0] = x`: the slice update copies, the backward function of the
-- borrow of the array as a slice returns the slice's block (it has the length)
#guard runA "arr_slice_set" [0, 9] [1, 2, 3, 4] == some ([4], [1, 2, 3, 4, 9, 2, 3, 4])
-- `(&mut a[1..3])[0] = x`: the sub-slice from the element 1, updated (a copy of its two
-- elements), then written back into a copy of the array from the element 1
#guard runA "arr_sub_set" [0, 9] [1, 2, 3, 4] == some ([6], [1, 2, 3, 4, 9, 3, 1, 9, 3, 4])
-- `v[i] = x` on a vector of three elements
#guard runA "vec_set" [0, 3, 1, 42] [5, 6, 7] == some ([3, 3], [5, 6, 7, 5, 42, 7])
-- the exhausted arena aborts
#guard (_root_.L.run progA 100000 "arr_lit" [7, 8] {}).toOption.isNone
-- `Range::next`: the option (tag, payload) and the range
#guard runA "range_next" [2, 5] [] == some ([1, 2, 3, 5], [])
#guard runA "range_next" [5, 5] [] == some ([0, 0, 5, 5], [])
-- at `u32`: the same words (the start stays below the end, so below `2^32`)
#guard runA "range_next_u32" [7, 2 ^ 32 - 1] [] == some ([1, 7, 8, 2 ^ 32 - 1], [])
#guard runA "range_next_u32" [9, 9] [] == some ([0, 0, 9, 9], [])
#guard runA "range_rev" [2, 5] [] == some ([2, 5], [])
#guard runA "rev_next" [2, 5] [] == some ([1, 4, 2, 4], [])
#guard runA "rev_next" [5, 5] [] == some ([0, 0, 5, 5], [])
-- `step_by`: the range and the step; `next` moves the start past the step, at most to the end
-- (on a zero step, past the element only; `start + step` may not fit a word)
#guard runA "range_step_by" [2, 10, 3] [] == some ([2, 10, 3], [])
#guard runA "step_by_next" [2, 10, 3] [] == some ([1, 2, 5, 10, 3], [])
#guard runA "step_by_next" [8, 10, 3] [] == some ([1, 8, 10, 10, 3], [])
#guard runA "step_by_next" [10, 10, 3] [] == some ([0, 0, 10, 10, 3], [])
#guard runA "step_by_next" [2, 10, 0] [] == some ([1, 2, 3, 10, 0], [])
#guard runA "step_by_next" [2 ^ 64 - 3, 2 ^ 64 - 1, 2 ^ 64 - 1] [] ==
  some ([1, 2 ^ 64 - 3, 2 ^ 64 - 1, 2 ^ 64 - 1, 2 ^ 64 - 1], [])
-- `Ordering`: `lt`, `eq`, `gt` are `0`, `1`, `2`; the `i8` are sign-extended
#guard runA "cmp_i8" [1, 2] [] == some ([0], [])
#guard runA "cmp_i8" [2, 2] [] == some ([1], [])
#guard runA "cmp_i8" [2, 1] [] == some ([2], [])
#guard runA "cmp_i8" [18446744073709551615, 1] [] == some ([0], [])
-- `i16`: sign-extended too
#guard runA "cmp_i16" [2 ^ 64 - 300, 2] [] == some ([0], [])
#guard runA "cmp_i16" [300, 300] [] == some ([1], [])
#guard runA "cmp_i16" [300, 2 ^ 64 - 2] [] == some ([2], [])
-- the slice iterators: the slice (offset, length), then the index
#guard runA "slice_iter" [1, 3] [] == some ([1, 3, 0], [])
#guard runA "slice_into_iter" [1, 3] [] == some ([1, 3, 0], [])
#guard runA "array_into_iter" [1] [] == some ([1, 2, 0], [])
-- `next`: the option (tag, payload) and the iterator; the element is read from the arena
#guard runA "slice_iter_next" [1, 3, 0] [9, 10, 20, 30] == some ([1, 10, 1, 3, 1], [9, 10, 20, 30])
-- the bytes of a scalar: a fresh block, the least significant first
#guard runA "le_bytes_u32" [0x04030201] [] == some ([0], [1, 2, 3, 4])
#guard runA "le_bytes_u32" [0xffffffff] [7] == some ([1], [7, 255, 255, 255, 255])
-- the scalar of the bytes of a block
#guard runA "from_le_u64" [0] [1, 2, 3, 4, 5, 6, 7, 0x80] == some ([0x8007060504030201], [1, 2, 3, 4, 5, 6, 7, 0x80])
#guard runA "from_le_u64" [1] [9, 255, 0, 0, 0, 0, 0, 0, 0] == some ([255], [9, 255, 0, 0, 0, 0, 0, 0, 0])
#guard runA "slice_iter_next" [1, 3, 2] [9, 10, 20, 30] == some ([1, 30, 1, 3, 3], [9, 10, 20, 30])
#guard runA "slice_iter_next" [1, 3, 3] [9, 10, 20, 30] == some ([0, 0, 1, 3, 3], [9, 10, 20, 30])
-- a sub-slice: the offset of its first element, the length of the range
#guard runA "sub_slice" [1, 4, 1, 3] [9, 10, 20, 30, 40] == some ([2, 2], [9, 10, 20, 30, 40])
-- `copy_from_slice` of a sub-slice of the array: the backward function of the borrow returns the
-- block of the slice (it has the length), the elements `1` and `2` of the argument
#guard runA "arr_copy_mid" [0] [10, 20, 30, 40] == some ([1], [10, 20, 30, 40, 0, 0])
#guard runA "arr_full_get" [0] [10, 20, 30, 40] == some ([20], [10, 20, 30, 40])

/-! ## Scalars wider than a word

A `u128` or an `i128` is two words, the least significant first. -/

local notation "U32W" => Ty.scalar (ScalarTy.u Aeneas.Std.UScalarTy.U32)
local notation "U64W" => Ty.scalar (ScalarTy.u Aeneas.Std.UScalarTy.U64)
local notation "I64W" => Ty.scalar (ScalarTy.i Aeneas.Std.IScalarTy.I64)
local notation "U128W" => Ty.scalar (ScalarTy.u Aeneas.Std.UScalarTy.U128)
local notation "I128W" => Ty.scalar (ScalarTy.i Aeneas.Std.IScalarTy.I128)
local notation "Deep" => Expr TypeName FunName GlobalName ⟨[], []⟩

/-- `(x as u128) * (y as u128)` (dalek's `m`) -/
def wmul.deep : Deep [U64W, U64W] (.result U128W) :=
  .scalarBinop .mul (.u .U128) (.cast (.u .U64) (.u .U128) (.var .zero)) (.cast (.u .U64) (.u .U128) (.var (.succ .zero)))
def wadd.deep : Deep [U128W, U128W] (.result U128W) := .scalarBinop .add (.u .U128) (.var .zero) (.var (.succ .zero))
def wsub.deep : Deep [U128W, U128W] (.result U128W) := .scalarBinop .sub (.u .U128) (.var .zero) (.var (.succ .zero))
/-- `(a >> 51) as u64` -/
def wshr.deep : Deep [U128W] (.result U64W) :=
  .bind (.scalarBinop (.shr (.i .I32)) (.u .U128) (.var .zero) (.iscalarLit .I32 51 (by decide))) .var
    (.ok (.cast (.u .U128) (.u .U64) (.var .zero)))
def wshl.deep : Deep [U128W] (.result U128W) :=
  .scalarBinop (.shl (.u .U32)) (.u .U128) (.var .zero) (.uscalarLit .U32 70 (by decide))
def wsar.deep : Deep [I128W] (.result I128W) :=
  .scalarBinop (.shr (.u .U32)) (.i .I128) (.var .zero) (.uscalarLit .U32 70 (by decide))
def wsar5.deep : Deep [I128W] (.result I128W) :=
  .scalarBinop (.shr (.u .U32)) (.i .I128) (.var .zero) (.uscalarLit .U32 5 (by decide))
def wneg.deep : Deep [I128W] (.result I128W) := .neg .I128 (.var .zero)
def wlt.deep : Deep [U128W, U128W] (.result .bool) := .ok (.decide (.lt (.var .zero) (.var (.succ .zero))))
def wslt.deep : Deep [I128W, I128W] (.result .bool) := .ok (.decide (.lt (.var .zero) (.var (.succ .zero))))
def wle.deep : Deep [I128W, I128W] (.result .bool) := .ok (.decide (.le (.var .zero) (.var (.succ .zero))))
def weq.deep : Deep [U128W, U128W] (.result .bool) := .ok (.decide (.eq (.var .zero) (.var (.succ .zero))))
def wlit.deep : Deep [] (.result U128W) := .ok (.uscalarLit .U128 (2 ^ 100 + 5) (by decide))
def wilit.deep : Deep [] (.result I128W) := .ok (.iscalarLit .I128 (-3) (by decide))
def wxor.deep : Deep [U128W, U128W] (.result U128W) :=
  .ok (.scalarBitop .xor (.u .U128) (.var .zero) (.var (.succ .zero)))
def wnot.deep : Deep [U128W] (.result U128W) := .ok (.bitNot (.u .U128) (.var .zero))
def wext.deep : Deep [I64W] (.result I128W) := .ok (.cast (.i .I64) (.i .I128) (.var .zero))
def wtrunc.deep : Deep [U128W] (.result U32W) := .ok (.cast (.u .U128) (.u .U32) (.var .zero))

def fnsW : List (Option (String × _root_.L.FunDecl)) := [
  compileTo "wmul" wmul.deep, compileTo "wadd" wadd.deep, compileTo "wsub" wsub.deep,
  compileTo "wshr" wshr.deep, compileTo "wshl" wshl.deep, compileTo "wsar" wsar.deep,
  compileTo "wsar5" wsar5.deep, compileTo "wneg" wneg.deep, compileTo "wlt" wlt.deep,
  compileTo "wslt" wslt.deep, compileTo "wle" wle.deep, compileTo "weq" weq.deep,
  compileTo "wlit" wlit.deep, compileTo "wilit" wilit.deep, compileTo "wxor" wxor.deep,
  compileTo "wnot" wnot.deep, compileTo "wext" wext.deep, compileTo "wtrunc" wtrunc.deep]

#guard fnsW.all (·.isSome)

def progW : _root_.L.Prog := fnsW.filterMap id

#guard roundTrip progW

def runW (f : String) (args : List _root_.L.Word) : Option (List _root_.L.Word) :=
  match _root_.L.run progW 10000 f args {} with
  | .ok (r, _) => some r
  | .error _ => none

-- `(2^64 - 1)^2 = 2^128 - 2^65 + 1`
#guard runW "wmul" [18446744073709551615, 18446744073709551615] == some [1, 18446744073709551614]
-- the carry, and the borrow
#guard runW "wadd" [18446744073709551615, 0, 1, 0] == some [0, 1]
#guard runW "wsub" [0, 0, 1, 0] == some [18446744073709551615, 18446744073709551615]
#guard runW "wsub" [0, 5, 1, 0] == some [18446744073709551615, 4]
-- `(2^100 + 5) >> 51 = 2^49`, truncated to a `u64`
#guard runW "wshr" [5, 68719476736] == some [562949953421312]
-- `3 << 70`
#guard runW "wshl" [3, 0] == some [0, 192]
-- `-2^100 >> 70 = -2^30`, `-2^100 >> 5 = -2^95`
#guard runW "wsar" [0, 18446744004990074880] == some [18446744072635809792, 18446744073709551615]
#guard runW "wsar5" [0, 18446744004990074880] == some [0, 18446744071562067968]
#guard runW "wneg" [5, 0] == some [18446744073709551611, 18446744073709551615]
-- unsigned: `1 < 2^64`; signed: `-1 < 1`, `1 ≤ -1` is false
#guard runW "wlt" [1, 0, 0, 1] == some [1]
#guard runW "wlt" [0, 1, 1, 0] == some [0]
#guard runW "wslt" [18446744073709551615, 18446744073709551615, 1, 0] == some [1]
#guard runW "wle" [1, 0, 18446744073709551615, 18446744073709551615] == some [0]
#guard runW "weq" [7, 9, 7, 9] == some [1]
#guard runW "weq" [7, 9, 7, 8] == some [0]
#guard runW "wlit" [] == some [5, 68719476736]
#guard runW "wilit" [] == some [18446744073709551613, 18446744073709551615]
#guard runW "wxor" [12, 3, 10, 5] == some [6, 6]
#guard runW "wnot" [0, 18446744073709551615] == some [18446744073709551615, 0]
-- `-1i64 as i128`, `(2^33 + 7 + 9·2^64) as u32`
#guard runW "wext" [18446744073709551615] == some [18446744073709551615, 18446744073709551615]
#guard runW "wtrunc" [8589934599, 9] == some [7]

/-! ## The stores in place: the analysis (phase L.5b)

The decisions of `CompileLOwn.analyze` on small terms: a store into a fresh block, read
through a variable dead after it, is in place within the function; a store into a block
another live variable references, or through a variable read after it, is a copy; a
store into a parameter is in place only when the parameter is consumed (phase L.5d). -/

local notation "Arr4" => Ty.array U32W (CArg.lit 4 (by decide))

/-- The decisions of the analysis on a closed term, and the parameters it consumes -/
def storesOf {Γ : List (Ty TypeName)} {τ : Ty TypeName} (mode : CompileLOwn.Mode)
    (e : Expr TypeName FunName GlobalName ⟨[], []⟩ Γ τ) : Option (List String × List Nat) :=
  match compile e with
  | .error _ => none
  | .ok s =>
    let (sites, sm) := CompileLOwn.analyze mode id id (fun _ => none) (fun _ => false) s
    some (sites.toList.map fun s => match s.decision with
      | .inPlace => s!"{s.kind}:in-place"
      | .copy why => s!"{s.kind}:copy({why})", sm.consumed)

/-- `let a := [x; 4]` -/
def repeat4 {Γ : List (Ty TypeName)} (x : Var TypeName Γ U32W) : Deep Γ Arr4 :=
  .call (.prim .arrayRepeat) [U32W] [.lit 4 (by decide)] [U32W] Arr4 rfl rfl (.cons (.var x) .nil)

/-- `a.index_mut(i)` -/
def borrow4 {Γ : List (Ty TypeName)} (a : Var TypeName Γ Arr4) (i : Nat) (h : i ≤ Std.UScalar.cMax .Usize) :
    Deep Γ (.result (.tuple [U32W, .arrow U32W Arr4])) :=
  .call (.prim .arrayIndexMut) [U32W] [.lit 4 (by decide)] [Arr4, .scalar (.u .Usize)]
    (.result (.tuple [U32W, .arrow U32W Arr4])) rfl rfl (.cons (.var a) (.cons (.uscalarLit .Usize i h) .nil))

/-- `a.update(i, x)` -/
def update4 {Γ : List (Ty TypeName)} (a : Var TypeName Γ Arr4) (i : Nat) (h : i ≤ Std.UScalar.cMax .Usize)
    (x : Var TypeName Γ U32W) : Deep Γ (.result Arr4) :=
  .call (.prim .arrayUpdate) [U32W] [.lit 4 (by decide)] [Arr4, .scalar (.u .Usize), U32W] (.result Arr4)
    rfl rfl (.cons (.var a) (.cons (.uscalarLit .Usize i h) (.cons (.var x) .nil)))

/-- `let mut a = [x; 4]; a[1] = x; a` through the borrow -/
def fresh_set.deep : Deep [U32W] (.result Arr4) :=
  .let_ (repeat4 .zero) .var
    -- a=0, x=1
    (.bind (borrow4 .zero 1 (by decide)) (.tuple (.cons .ignore (.cons .var .nil)))
      -- back=0, a=1, x=2
      (.ok (.app (.var .zero) (.var (.succ (.succ .zero))))))

/-- The same, returning the array before the store too -/
def fresh_set_live.deep : Deep [U32W] (.result (.tuple [Arr4, Arr4])) :=
  .let_ (repeat4 .zero) .var
    (.bind (borrow4 .zero 1 (by decide)) (.tuple (.cons .ignore (.cons .var .nil)))
      (.ok (.tuple (.cons (.app (.var .zero) (.var (.succ (.succ .zero)))) (.cons (.var (.succ .zero)) .nil)))))

/-- Two updates of a fresh array -/
def fresh_update2.deep : Deep [U32W] (.result Arr4) :=
  .let_ (repeat4 .zero) .var
    -- a=0, x=1
    (.bind (update4 .zero 0 (by decide) (.succ .zero)) .var
      -- b=0, a=1, x=2
      (update4 .zero 1 (by decide) (.succ (.succ .zero))))

/-- `a.update(i, n)`, a literal -/
def update4L {Γ : List (Ty TypeName)} (a : Var TypeName Γ Arr4) (i : Nat) (h : i ≤ Std.UScalar.cMax .Usize)
    (n : Nat) (hn : n ≤ Std.UScalar.cMax .U32) : Deep Γ (.result Arr4) :=
  .call (.prim .arrayUpdate) [U32W] [.lit 4 (by decide)] [Arr4, .scalar (.u .Usize), U32W] (.result Arr4)
    rfl rfl (.cons (.var a) (.cons (.uscalarLit .Usize i h) (.cons (.uscalarLit .U32 n hn) .nil)))

/-- `let mut a = [x; 4]; a[0] = 1; a[1] = 2; a[2] = 3; a` -/
def fill3.deep : Deep [U32W] (.result Arr4) :=
  .let_ (repeat4 .zero) .var
    (.bind (update4L .zero 0 (by decide) 1 (by decide)) .var
      (.bind (update4L .zero 1 (by decide) 2 (by decide)) .var
        (update4L .zero 2 (by decide) 3 (by decide))))

/-- An update, the array before it read after -/
def update_keep.deep : Deep [U32W] (.result (.tuple [Arr4, Arr4])) :=
  .let_ (repeat4 .zero) .var
    (.bind (update4 .zero 0 (by decide) (.succ .zero)) .var
      (.ok (.tuple (.cons (.var (.succ .zero)) (.cons (.var .zero) .nil)))))

/-- Two names of one block: the store through one, the other read after -/
def alias_update.deep : Deep [U32W] (.result (.tuple [Arr4, Arr4])) :=
  .let_ (repeat4 .zero) .var
    -- a=0, x=1
    (.let_ (.var .zero) .var
      -- b=0, a=1, x=2
      (.bind (update4 .zero 0 (by decide) (.succ (.succ .zero))) .var
        -- c=0, b=1, a=2, x=3
        (.ok (.tuple (.cons (.var .zero) (.cons (.var (.succ (.succ .zero))) .nil))))))

local notation "Arr2" => Ty.array Arr4 (CArg.lit 2 (by decide))

/-- `[a; 2]`, an array of arrays -/
def repeat2 {Γ : List (Ty TypeName)} (a : Var TypeName Γ Arr4) : Deep Γ Arr2 :=
  .call (.prim .arrayRepeat) [Arr4] [.lit 2 (by decide)] [Arr4] Arr2 rfl rfl (.cons (.var a) .nil)

/-- `a.update(i, x)`, an array of arrays -/
def update2 {Γ : List (Ty TypeName)} (a : Var TypeName Γ Arr2) (i : Nat) (h : i ≤ Std.UScalar.cMax .Usize)
    (x : Var TypeName Γ Arr4) : Deep Γ (.result Arr2) :=
  .call (.prim .arrayUpdate) [Arr4] [.lit 2 (by decide)] [Arr2, .scalar (.u .Usize), Arr4] (.result Arr2)
    rfl rfl (.cons (.var a) (.cons (.uscalarLit .Usize i h) (.cons (.var x) .nil)))

/-- Two updates of an array of arrays, both in place: `[r; 2]` owns its fresh block, its elements
shared (phase L.5d G6) -/
def nested_update2.deep : Deep [U32W] (.result Arr2) :=
  .let_ (repeat4 .zero) .var
    -- r=0, x=1
    (.let_ (repeat2 .zero) .var
      -- a=0, r=1, x=2
      (.let_ (repeat4 (.succ (.succ .zero))) .var
        -- s=0, a=1, r=2, x=3
        (.bind (update2 (.succ .zero) 0 (by decide) .zero) .var
          -- b=0, s=1, a=2, r=3, x=4
          (update2 .zero 1 (by decide) (.succ .zero)))))

/-- A rename moves the owned block: the update after it is in place -/
def move_update.deep : Deep [U32W] (.result Arr4) :=
  .let_ (repeat4 .zero) .var
    -- a=0, x=1
    (.let_ (.var .zero) .var
      -- b=0, a=1, x=2
      (update4L .zero 0 (by decide) 7 (by decide)))

/-- Both branches store in place into `a`; their value owns the block, the update after too -/
def branch_update.deep : Deep [U32W] (.result Arr4) :=
  .let_ (repeat4 .zero) .var
    -- a=0, x=1
    (.bind (.ite (.eq (.var (.succ .zero)) (.uscalarLit .U32 5 (by decide)))
        (update4L .zero 0 (by decide) 1 (by decide)) (update4L .zero 1 (by decide) 2 (by decide))) .var
      -- b=0, a=1, x=2
      (update4L .zero 2 (by decide) 3 (by decide)))

/-- A tuple pattern binds the owned block of the tuple's component: the update after it is in
place -/
def tuple_update.deep : Deep [U32W] (.result Arr4) :=
  .let_ (repeat4 .zero) .var
    -- a=0, x=1
    (.let_ (.tuple (.cons (.var .zero) (.cons (.var (.succ .zero)) .nil))) (.tuple (.cons .var (.cons .var .nil)))
      -- b=0, y=1, a=2, x=3
      (update4L .zero 0 (by decide) 7 (by decide)))

/-- `let mut a = [x; 4]; a[1] = 7; a` through the borrow, the setter applied in a binding:
the borrow gives the setter the owned block of `a`, the setter stores in place -/
def borrow_set.deep : Deep [U32W] (.result Arr4) :=
  .let_ (repeat4 .zero) .var
    -- a=0, x=1
    (.bind (borrow4 .zero 1 (by decide)) (.tuple (.cons .ignore (.cons .var .nil)))
      -- back=0, a=1, x=2
      (.let_ (.app (.var .zero) (.uscalarLit .U32 7 (by decide))) .var
        -- b=0, back=1, a=2, x=3
        (.ok (.var .zero))))

/-- Two stores through borrows, both in place -/
def borrow_set2.deep : Deep [U32W] (.result Arr4) :=
  .let_ (repeat4 .zero) .var
    (.bind (borrow4 .zero 1 (by decide)) (.tuple (.cons .ignore (.cons .var .nil)))
      (.let_ (.app (.var .zero) (.uscalarLit .U32 7 (by decide))) .var
        -- b=0, back=1, a=2, x=3
        (.bind (borrow4 .zero 2 (by decide)) (.tuple (.cons .ignore (.cons .var .nil)))
          -- back'=0, b=1, ...
          (.let_ (.app (.var .zero) (.uscalarLit .U32 8 (by decide))) .var (.ok (.var .zero))))))

/-- The array read after the store through the borrow: a copy -/
def borrow_set_live.deep : Deep [U32W] (.result (.tuple [Arr4, Arr4])) :=
  .let_ (repeat4 .zero) .var
    (.bind (borrow4 .zero 1 (by decide)) (.tuple (.cons .ignore (.cons .var .nil)))
      (.let_ (.app (.var .zero) (.uscalarLit .U32 7 (by decide))) .var
        -- b=0, back=1, a=2, x=3
        (.ok (.tuple (.cons (.var .zero) (.cons (.var (.succ (.succ .zero))) .nil))))))

#guard storesOf {} fresh_set.deep == some (["setter:in-place"], [])
#guard storesOf {} fresh_set_live.deep == some (["setter:copy(aliased)"], [])
#guard storesOf {} fresh_update2.deep == some (["arrayUpdate:in-place", "arrayUpdate:in-place"], [])
#guard storesOf {} update_keep.deep == some (["arrayUpdate:copy(live after)"], [])
#guard storesOf {} alias_update.deep == some (["arrayUpdate:copy(aliased)"], [])
-- a parameter: a copy within the function; in place when it is consumed
#guard storesOf {} arr_incr.deep == some (["setter:copy(parameter)"], [])
#guard storesOf { params := true, calls := true } arr_incr.deep == some (["setter:in-place"], [0])
-- the borrow of an array as a slice: its backward function references the block
#guard storesOf { params := true, calls := true } arr_slice_set.deep == some (["sliceUpdate:copy(aliased)"], [])
-- the compiler stores in place into the block of an array it owns (a fresh array, or the
-- result of a store), read nowhere after (phases L.5c, L.5d G3); the terms run as their models
def fnsO : List (Option (String × _root_.L.FunDecl)) := [
  compileTo "fresh_set" fresh_set.deep,
  compileTo "fresh_update2" fresh_update2.deep,
  compileTo "fill3" fill3.deep,
  compileTo "update_keep" update_keep.deep,
  compileTo "alias_update" alias_update.deep,
  compileTo "nested_update2" nested_update2.deep,
  compileTo "move_update" move_update.deep,
  compileTo "branch_update" branch_update.deep,
  compileTo "tuple_update" tuple_update.deep,
  compileTo "borrow_set" borrow_set.deep,
  compileTo "borrow_set2" borrow_set2.deep,
  compileTo "borrow_set_live" borrow_set_live.deep]

#guard fnsO.all (·.isSome)

def progO : _root_.L.Prog := fnsO.filterMap id ++ [("__alloc", allocFn)]

def runO (f : String) (args : List _root_.L.Word) : Option (List _root_.L.Word × List _root_.L.Word) :=
  match _root_.L.run progO 100000 f args (arena []) with
  | .ok (r, m) => some (r, (m.words (_root_.L.TieredArray.t0 HEAP)).toList.take (m.glob TOP).toNat)
  | .error _ => none

#guard runO "fresh_set" [5] == some ([4], [5, 5, 5, 5, 5, 5, 5, 5])
-- the block of `[x; 4]` is fresh (its element has no block, phase L.5d G3): both updates
-- store into it, no copy
#guard runO "fresh_update2" [5] == some ([0], [5, 5, 5, 5])
-- the three stores into the block of `[x; 4]`: `[1, 2, 3, 5]`
#guard runO "fill3" [5] == some ([0], [1, 2, 3, 5])
-- the array before the update is read after it: a copy
#guard runO "update_keep" [5] == some ([0, 4], [5, 5, 5, 5, 5, 5, 5, 5])
#guard runO "alias_update" [5] == some ([4, 0], [5, 5, 5, 5, 5, 5, 5, 5])
-- an array of arrays: `r` at 0, `[r; 2]` at 4, `s` at 6; `[r; 2]` owns its block (phase L.5d
-- G6), both updates store into it in place (`[6, 6]`)
#guard runO "nested_update2" [5] == some ([4], [5, 5, 5, 5, 6, 6, 5, 5, 5, 5])
-- a rename moves the owned block: the update stores into it
#guard runO "move_update" [5] == some ([0], [7, 5, 5, 5])
-- both branches store into the block of `a`, and so does the update after them
#guard runO "branch_update" [5] == some ([0], [1, 5, 3, 5])
#guard runO "branch_update" [4] == some ([0], [4, 2, 3, 4])
-- a tuple pattern gives its variable the owned block of the component: the update stores into it
#guard runO "tuple_update" [5] == some ([0], [7, 5, 5, 5])
-- the borrow passes the owned block of `a` to its setter, which stores into it
#guard runO "borrow_set" [5] == some ([0], [5, 7, 5, 5])
#guard runO "borrow_set2" [5] == some ([0], [5, 7, 8, 5])
-- `a` read after the store: the setter copies
#guard runO "borrow_set_live" [5] == some ([4, 0], [5, 5, 5, 5, 5, 7, 5, 5])

/-! ## Calls whose results own their blocks (phase L.5d G4.1)

The summary of a callee gives the owned positions of its result; the compiler checks them
on the callee's body (`compileFn`) and gives them to the value of the call. -/

/-- A store into a parameter, by copy: the result owns its (fresh) block -/
def arr_mk.deep : Deep [Arr4] (.result Arr4) :=
  update4L .zero 1 (by decide) 9 (by decide)

/-- A call whose result owns its block (the callee's summary): the update after it stores in
place, and the array passed is intact -/
def use_arr_mk.deep : Deep [U32W] (.result (.tuple [Arr4, Arr4])) :=
  .let_ (repeat4 .zero) .var
    -- a=0, x=1
    (.bind (.call (.crate FunName.arr_mk) [] [] [Arr4] (.result Arr4) rfl rfl (.cons (.var .zero) .nil)) .var
      -- b=0, a=1, x=2
      (.bind (update4L .zero 0 (by decide) 7 (by decide)) .var
        -- c=0, b=1, a=2, x=3
        (.ok (.tuple (.cons (.var .zero) (.cons (.var (.succ (.succ .zero))) .nil))))))

def summG4 : Summs := fun n => if n == "arr_mk" then { owned := [(0, 4)] } else {}

def fnsG4 (summ : Summs) : List (Option (String × _root_.L.FunDecl)) := [
  compileToS summ "arr_mk" arr_mk.deep,
  compileToS summ "use_arr_mk" use_arr_mk.deep]

#guard (fnsG4 summG4).all (·.isSome)
-- a summary claiming more than the body owns is refused
#guard (compileToS (fun _ => { owned := [(0, 4), (1, 4)] }) "arr_mk" arr_mk.deep).isNone

def runG4 (summ : Summs) (f : String) (args : List _root_.L.Word) :
    Option (List _root_.L.Word × List _root_.L.Word) :=
  match _root_.L.run ((fnsG4 summ).filterMap id ++ [("__alloc", allocFn)]) 100000 f args (arena []) with
  | .ok (r, m) => some (r, (m.words (_root_.L.TieredArray.t0 HEAP)).toList.take (m.glob TOP).toNat)
  | .error _ => none

-- with the summary, the result of `arr_mk` (its copy of `a` at 4) is owned: the update stores
-- into it
#guard runG4 summG4 "use_arr_mk" [5] == some ([4, 0], [5, 5, 5, 5, 7, 9, 5, 5])
-- without, a copy
#guard runG4 (fun _ => {}) "use_arr_mk" [5] == some ([8, 0], [5, 5, 5, 5, 5, 9, 5, 5, 7, 9, 5, 5])

/-! ## Consumed parameters (phase L.5d G4.2)

A callee consuming its array parameter stores into it in place; the caller transfers its
owned block when the argument is dead after the call, and copies it otherwise. -/

/-- The same callee, consuming its parameter: the store is in place -/
def summG4c : Summs := fun n => if n == "arr_mk" then { consumed := [0], owned := [(0, 4)] } else {}

/-- The argument dead after the call: transferred -/
def use_arr_mk2.deep : Deep [U32W] (.result Arr4) :=
  .let_ (repeat4 .zero) .var
    -- a=0, x=1
    (.bind (.call (.crate FunName.arr_mk) [] [] [Arr4] (.result Arr4) rfl rfl (.cons (.var .zero) .nil)) .var
      -- b=0, a=1, x=2
      (update4L .zero 0 (by decide) 7 (by decide)))

def fnsG4c : List (Option (String × _root_.L.FunDecl)) := [
  compileToS summG4c "arr_mk" arr_mk.deep,
  compileToS summG4c "use_arr_mk" use_arr_mk.deep,
  compileToS summG4c "use_arr_mk2" use_arr_mk2.deep]

#guard fnsG4c.all (·.isSome)

def runG4c (f : String) (args : List _root_.L.Word) : Option (List _root_.L.Word × List _root_.L.Word) :=
  match _root_.L.run (fnsG4c.filterMap id ++ [("__alloc", allocFn)]) 100000 f args (arena []) with
  | .ok (r, m) => some (r, (m.words (_root_.L.TieredArray.t0 HEAP)).toList.take (m.glob TOP).toNat)
  | .error _ => none

-- `a` read after the call: the caller copies it (at 4), the callee stores into the copy, the
-- caller's update into the result, both in place
#guard runG4c "use_arr_mk" [5] == some ([4, 0], [5, 5, 5, 5, 7, 9, 5, 5])
-- `a` dead after the call: its block is transferred, no copy at all
#guard runG4c "use_arr_mk2" [5] == some ([0], [7, 9, 5, 5])

/-! ## The summaries of a crate (phase L.5d G4.3)

`compileCrate` infers the summaries, callees first: `arr_mk` consumes its parameter (which
saves the copy of its update) and owns its result, and its caller transfers its block. -/

def crateG4 : Outcome TypeName := compileCrate [
  ⟨"use_arr_mk2", 0, 0, ⟨[], []⟩, [U32W], .result Arr4, use_arr_mk2.deep⟩,
  ⟨"arr_mk", 0, 0, ⟨[], []⟩, [Arr4], .result Arr4, arr_mk.deep⟩]

#guard crateG4.failures.isEmpty
#guard (crateG4.summaries.lookup "arr_mk").map (fun s => (s.consumed, s.owned)) == some ([0], [(0, 4)])
#guard (match _root_.L.run crateG4.prog 100000 "use_arr_mk2" [5] (arena []) with
  | .ok (r, m) => some (r, (m.words (_root_.L.TieredArray.t0 HEAP)).toList.take (m.glob TOP).toNat)
  | .error _ => none) == some ([0], [7, 9, 5, 5])

/-! ## Loop states owning their blocks (phase L.5d G5)

The state of a loop owns the blocks of its initial value moved out of variables which the
body does not read, when the body gives them back owned when it continues: each iteration
stores into the state in place, and the loop's result owns what the body's `break` owns. -/

local notation "UsizeW" => Ty.scalar (ScalarTy.u Aeneas.Std.UScalarTy.Usize)

/-- `while i < 4 { a[i] = 7; i += 1 }; a`, the state `(i, a)` initialised from the parameters -/
def loop_fill.deep : Deep [UsizeW, Arr4] (.result Arr4) :=
  .loop
    (.lam (.tuple [UsizeW, Arr4]) (.tuple (.cons .var (.cons .var .nil)))
      -- i=0, a=1, i0=2, a0=3
      (.ite (.lt (.var .zero) (.uscalarLit .Usize 4 (by decide)))
        (.bind (.call (.prim .arrayUpdate) [U32W] [.lit 4 (by decide)] [Arr4, UsizeW, U32W] (.result Arr4)
            rfl rfl (.cons (.var (.succ .zero)) (.cons (.var .zero) (.cons (.uscalarLit .U32 7 (by decide)) .nil)))) .var
          -- a'=0, i=1, a=2, i0=3, a0=4
          (.bind (.scalarBinop .add (.u .Usize) (.var (.succ .zero)) (.uscalarLit .Usize 1 (by decide))) .var
            -- i'=0, a'=1, i=2, a=3, i0=4, a0=5
            (.ok (.continue_ (.tuple [UsizeW, Arr4]) Arr4 (.pair (.var .zero) (.var (.succ .zero)))))))
        (.ok (.break_ (.tuple [UsizeW, Arr4]) Arr4 (.var (.succ .zero))))))
    (.pair (.var .zero) (.var (.succ .zero)))

def summG5 (c : List Nat) : Summs := fun n => if n == "loop_fill" then { consumed := c } else {}

/-- Run `loop_fill` with a summary consuming `c`, on an arena holding `[5, 5, 5, 5]` -/
def runG5 (c : List Nat) (args : List _root_.L.Word) : Option (List _root_.L.Word × List _root_.L.Word) :=
  match _root_.L.run ([compileToS (summG5 c) "loop_fill" loop_fill.deep].filterMap id ++ [("__alloc", allocFn)])
      100000 "loop_fill" args (arena [5, 5, 5, 5]) with
  | .ok (r, m) => some (r, (m.words (_root_.L.TieredArray.t0 HEAP)).toList.take (m.glob TOP).toNat)
  | .error _ => none

-- the array consumed: the state owns its block, the four stores are in place, the result is it
#guard runG5 [1] [0, 0] == some ([0], [7, 7, 7, 7])
-- not consumed: the state does not own it, every iteration copies it
#guard runG5 [] [0, 0] == some ([16], [5, 5, 5, 5, 7, 5, 5, 5, 7, 7, 5, 5, 7, 7, 7, 5, 7, 7, 7, 7])

/-- `compileCrate` infers the summary: the array consumed, the result owning its block -/
def crateG5 : Outcome TypeName := compileCrate [⟨"loop_fill", 0, 0, ⟨[], []⟩, [UsizeW, Arr4], .result Arr4, loop_fill.deep⟩]

#guard crateG5.failures.isEmpty
#guard (crateG5.summaries.lookup "loop_fill").map (fun s => (s.consumed, s.owned)) == some ([1], [(0, 4)])

/-! ## Consumed arrays of arrays (phase L.5d G6)

A callee consumes an array whose elements have blocks: its store replaces an element in the
block of the array, in place, the blocks of the elements shared. A caller transfers its
array when it is a variable dead after the call, and otherwise copies the block of the array
(not those of its elements). -/

/-- `a[1] = b` on an array of arrays -/
def arr2_set.deep : Deep [Arr2, Arr4] (.result Arr2) := update2 .zero 1 (by decide) (.succ .zero)

/-- `let r = [x; 4]; let a = [r; 2]; let s = [x; 4]; let b = a.update(0, s); arr2_set(b, s)`:
`b` (stored in place into `[r; 2]`, which owns its block) owns it, transferred -/
def use_arr2_set.deep : Deep [U32W] (.result Arr2) :=
  .let_ (repeat4 .zero) .var
    (.let_ (repeat2 .zero) .var
      (.let_ (repeat4 (.succ (.succ .zero))) .var
        -- s=0, a=1, r=2, x=3
        (.bind (update2 (.succ .zero) 0 (by decide) .zero) .var
          -- b=0, s=1, a=2, r=3, x=4
          (.call (.crate FunName.arr2_set) [] [] [Arr2, Arr4] (.result Arr2) rfl rfl
            (.cons (.var .zero) (.cons (.var (.succ .zero)) .nil))))))

/-- The same, returning `b` too: its block copied -/
def use_arr2_set_live.deep : Deep [U32W] (.result (.tuple [Arr2, Arr2])) :=
  .let_ (repeat4 .zero) .var
    (.let_ (repeat2 .zero) .var
      (.let_ (repeat4 (.succ (.succ .zero))) .var
        (.bind (update2 (.succ .zero) 0 (by decide) .zero) .var
          (.bind (.call (.crate FunName.arr2_set) [] [] [Arr2, Arr4] (.result Arr2) rfl rfl
              (.cons (.var .zero) (.cons (.var (.succ .zero)) .nil))) .var
            -- c=0, b=1, s=2, a=3, r=4, x=5
            (.ok (.tuple (.cons (.var .zero) (.cons (.var (.succ .zero)) .nil))))))))

def crateG6 : Outcome TypeName := compileCrate [
  ⟨"use_arr2_set", 0, 0, ⟨[], []⟩, [U32W], .result Arr2, use_arr2_set.deep⟩,
  ⟨"use_arr2_set_live", 0, 0, ⟨[], []⟩, [U32W], .result (.tuple [Arr2, Arr2]), use_arr2_set_live.deep⟩,
  ⟨"arr2_set", 0, 0, ⟨[], []⟩, [Arr2, Arr4], .result Arr2, arr2_set.deep⟩]

def runG6 (f : String) (args : List _root_.L.Word) : Option (List _root_.L.Word × List _root_.L.Word) :=
  match _root_.L.run crateG6.prog 100000 f args (arena []) with
  | .ok (r, m) => some (r, (m.words (_root_.L.TieredArray.t0 HEAP)).toList.take (m.glob TOP).toNat)
  | .error _ => none

#guard crateG6.failures.isEmpty
-- the array of arrays consumed, its result owning the block (two words)
#guard (crateG6.summaries.lookup "arr2_set").map (fun s => (s.consumed, s.owned)) == some ([0], [(0, 2)])
-- `r` at 0, `a` at 4 (its elements `r`), `s` at 6; `b` is `a` (`[s, r]`): the store in place
-- puts `s` in `b`
#guard runG6 "use_arr2_set" [5] == some ([4], [5, 5, 5, 5, 6, 6, 5, 5, 5, 5])
-- `b` read after the call: its two words copied at 10, the store into the copy
#guard runG6 "use_arr2_set_live" [5] == some ([10, 4], [5, 5, 5, 5, 6, 0, 5, 5, 5, 5, 6, 6])

/-! ## Element reads (phase L.5d G6)

Binding an element read out of an array variable keeps the array's block owned: the
element's blocks are those of the array's elements. -/

/-- `a[i]` on an array of arrays -/
def index2 {Γ : List (Ty TypeName)} (a : Var TypeName Γ Arr2) (i : Nat) (h : i ≤ Std.UScalar.cMax .Usize) :
    Deep Γ (.result Arr4) :=
  .call (.prim .arrayIndex) [Arr4] [.lit 2 (by decide)] [Arr2, .scalar (.u .Usize)] (.result Arr4) rfl rfl
    (.cons (.var a) (.cons (.uscalarLit .Usize i h) .nil))

/-- `let b = a.update(0, s); let e = b[0]; b.update(1, e)`: `b` owns its block, the read of `e`
keeps it, the second update is in place -/
def elem_then_set.deep : Deep [U32W] (.result Arr2) :=
  .let_ (repeat4 .zero) .var
    (.let_ (repeat2 .zero) .var
      (.let_ (repeat4 (.succ (.succ .zero))) .var
        -- s=0, a=1, r=2, x=3
        (.bind (update2 (.succ .zero) 0 (by decide) .zero) .var
          -- b=0, s=1, a=2, r=3, x=4
          (.bind (index2 .zero 0 (by decide)) .var
            -- e=0, b=1, ...
            (update2 (.succ .zero) 1 (by decide) .zero)))))

-- `r` at 0, `a` (then `b`) at 4, `s` at 6: `b[1] = s` in place, no copy
#guard (match compileTo "elem_then_set" elem_then_set.deep with
  | some f => (match _root_.L.run [f, ("__alloc", allocFn)] 100000 "elem_then_set" [5] (arena []) with
    | .ok (r, m) => some (r, (m.words (_root_.L.TieredArray.t0 HEAP)).toList.take (m.glob TOP).toNat)
    | .error _ => none)
  | none => none) == some ([4], [5, 5, 5, 5, 6, 6, 5, 5, 5, 5])

/-! ## Divisions (phase L.5)

The unsigned divisions call the division routines on the words; the signed ones call them on
the magnitudes and apply the sign of the result (truncated towards zero; the remainder has the
sign of the dividend). -/

local notation "I8W" => Ty.scalar (ScalarTy.i Aeneas.Std.IScalarTy.I8)
local notation "I32W" => Ty.scalar (ScalarTy.i Aeneas.Std.IScalarTy.I32)

def udiv32.deep : Deep [U32W, U32W] (.result U32W) := .scalarBinop .div (.u .U32) (.var .zero) (.var (.succ .zero))
def urem32.deep : Deep [U32W, U32W] (.result U32W) := .scalarBinop .rem (.u .U32) (.var .zero) (.var (.succ .zero))
def sdiv32.deep : Deep [I32W, I32W] (.result I32W) := .scalarBinop .div (.i .I32) (.var .zero) (.var (.succ .zero))
def srem32.deep : Deep [I32W, I32W] (.result I32W) := .scalarBinop .rem (.i .I32) (.var .zero) (.var (.succ .zero))
def sdiv8.deep : Deep [I8W, I8W] (.result I8W) := .scalarBinop .div (.i .I8) (.var .zero) (.var (.succ .zero))
def srem8.deep : Deep [I8W, I8W] (.result I8W) := .scalarBinop .rem (.i .I8) (.var .zero) (.var (.succ .zero))
def sdiv64.deep : Deep [I64W, I64W] (.result I64W) := .scalarBinop .div (.i .I64) (.var .zero) (.var (.succ .zero))

def fnsDiv : List (Option (String × _root_.L.FunDecl)) := [
  compileTo "udiv32" udiv32.deep, compileTo "urem32" urem32.deep,
  compileTo "sdiv32" sdiv32.deep, compileTo "srem32" srem32.deep,
  compileTo "sdiv8" sdiv8.deep, compileTo "srem8" srem8.deep, compileTo "sdiv64" sdiv64.deep,
  compileTo "div_ceil_usize" div_ceil_usize.deep]

#guard fnsDiv.all (·.isSome)

def runDiv (f : String) (a b : _root_.L.Word) : Option (List _root_.L.Word) :=
  match _root_.L.run (fnsDiv.filterMap id ++ [("__udiv64", udiv), ("__urem64", urem)]) 100000 f [a, b] (arena []) with
  | .ok (r, _) => some r
  | .error _ => none

/-- The word of a signed value (sign-extended) -/
def sw (z : Int) : _root_.L.Word := UInt64.ofInt z

#guard runDiv "udiv32" 4000000000 7 == some [571428571]
#guard runDiv "urem32" 4000000000 7 == some [3]
-- the four signs: the quotient truncated, the remainder of the sign of the dividend
#guard runDiv "sdiv32" (sw (-7)) 2 == some [sw (-3)]
#guard runDiv "srem32" (sw (-7)) 2 == some [sw (-1)]
#guard runDiv "sdiv32" 7 (sw (-2)) == some [sw (-3)]
#guard runDiv "srem32" 7 (sw (-2)) == some [1]
#guard runDiv "sdiv32" (sw (-7)) (sw (-2)) == some [3]
#guard runDiv "srem32" (sw (-7)) (sw (-2)) == some [sw (-1)]
-- the extremes of the narrow widths, the result normalised
#guard runDiv "sdiv8" (sw (-128)) 3 == some [sw (-42)]
#guard runDiv "srem8" (sw (-128)) 3 == some [sw (-2)]
#guard runDiv "sdiv8" (sw (-128)) 1 == some [sw (-128)]
#guard runDiv "sdiv64" (sw (-(2 ^ 63))) 2 == some [sw (-(2 ^ 62))]
-- `div_ceil`: the quotient, plus one when there is a remainder; the largest dividend
#guard runDiv "div_ceil_usize" 256 5 == some [52]
#guard runDiv "div_ceil_usize" 256 8 == some [32]
#guard runDiv "div_ceil_usize" 0 3 == some [0]
#guard runDiv "div_ceil_usize" (2 ^ 64 - 1) 1 == some [2 ^ 64 - 1]
#guard runDiv "div_ceil_usize" (2 ^ 64 - 1) 2 == some [2 ^ 63]

/-! ## The signature tables of the driver

The driver compiles a crate whose function or global instance is noncomputable (axiomatized
externals) with a computable copy of its signatures, read off the instance by reduction
(`sigFunNamesOf`, a `FunSigs`, and `sigGlobalNamesOf`). On the test crate, whose instances are computable,
the copies evaluate to the signatures of the instances. -/

open Lean Meta in
run_meta do
  let N := mkConst ``TypeName
  let F := mkConst ``FunName
  let G := mkConst ``GlobalName
  let instN ← synthInstance (← mkAppM ``TypeNames #[N])
  let instF ← synthInstance (← mkAppOptM ``FunNames #[F, N, instN])
  let instG ← synthInstance (← mkAppOptM ``GlobalNames #[G, N, instN])
  let some dF ← sigFunNamesOf F N instN instF | throwError "no signature table"
  let some dG ← sigGlobalNamesOf G N instN instG | throwError "no type table"
  let some (.inductInfo fi) := (← getEnv).find? ``FunName | throwError "no FunName"
  let some (.inductInfo gi) := (← getEnv).find? ``GlobalName | throwError "no GlobalName"
  let mut checks := #[]
  for c in fi.ctors do
    let s₁ ← mkAppOptM ``FunSigs.sig #[F, N, instN, dF, mkConst c]
    let s₂ ← mkAppOptM ``FunNames.sig #[F, N, instN, instF, mkConst c]
    checks := checks.push (← mkAppM ``Tys.beq #[← mkAppM ``Sig.inputs #[s₁], ← mkAppM ``Sig.inputs #[s₂]])
    checks := checks.push (← mkAppM ``Ty.beq #[← mkAppM ``Sig.output #[s₁], ← mkAppM ``Sig.output #[s₂]])
  for c in gi.ctors do
    let t₁ ← mkAppOptM ``GlobalSigs.ty #[G, N, instN, dG, mkConst c]
    let t₂ ← mkAppOptM ``GlobalNames.ty #[G, N, instN, instG, mkConst c]
    checks := checks.push (← mkAppM ``Ty.beq #[t₁, t₂])
  let all ← checks.foldlM (fun acc b => mkAppM ``and #[acc, b]) (mkConst ``true)
  let ok ← unsafe evalExpr' Bool ``Bool all (safety := .unsafe)
  unless ok && checks.size == 2 * fi.ctors.length + gi.ctors.length && fi.ctors.length == 12 do
    throwError "the signature tables differ from the instances"

end Aeneas.Deep.Tests.L

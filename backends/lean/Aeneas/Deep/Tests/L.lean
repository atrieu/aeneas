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
@[expose] public section

/-! # The L compiler, run inside Lean

The hand-written terms of `Aeneas/Deep/Tests.lean` in the scalar fragment are compiled to L
(`Aeneas/Deep/CompileL.lean`) and run with the vendored semantics of L (`L.run`,
`Aeneas/Deep/L/Semantics.lean`); the values are those of the `reducesOn`/`execOn` checks of
`Tests.lean`. The text form (`LPrint.serProg`) is checked to parse back to the program. -/

namespace Aeneas.Deep.Tests.L

open Aeneas.Deep.Tests Compile CompileL LPrint

/-- The L function of a deep term (a closed one) -/
def compileTo {Γ : List (Ty TypeName)} {τ : Ty TypeName} (name : String)
    (e : Expr TypeName FunName GlobalName ⟨[], []⟩ Γ τ) : Option (String × _root_.L.FunDecl) :=
  match compile e with
  | .error _ => none
  | .ok s =>
    match compileFn id id s with
    | .ok (fd, _) => some (name, fd)
    | .error _ => none

def fns : List (Option (String × _root_.L.FunDecl)) := [
  compileTo "mul2_add1" mul2_add1.deep,
  compileTo "use_mul2_add1" use_mul2_add1.deep,
  compileTo "i32_id" i32_id.deep,
  compileTo "sum_loop_body" sum_loop.body.deep,
  compileTo "sum_loop" sum_loop.deep,
  compileTo "sum" sum.deep,
  compileTo "pair_sum" pair_sum.deep,
  compileTo "pair_fst" pair_fst.deep,
  compileTo "mk_pair" mk_pair.deep,
  compileTo "lift_add" lift_add.deep,
  compileTo "opt_or" opt_or.deep]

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
#guard runL "sum" [4] == some [12]
#guard runL "sum" [0] == some [0]
-- a pair is two words
#guard runL "pair_sum" [1, 2] == some [3]
#guard runL "pair_fst" [1, 2] == some [1]
#guard runL "mk_pair" [1, 2] == some [1, 2]
#guard runL "lift_add" [6, 3] == some [2]
-- an option is a tag and a word
#guard runL "opt_or" [0, 0, 5] == some [5]
#guard runL "opt_or" [1, 1, 5] == some [1]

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
  compileTo "cmp_i8" cmp_i8.deep]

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
-- `v[i] = x` on a vector of three elements
#guard runA "vec_set" [0, 3, 1, 42] [5, 6, 7] == some ([3, 3], [5, 6, 7, 5, 42, 7])
-- the exhausted arena aborts
#guard (_root_.L.run progA 100000 "arr_lit" [7, 8] {}).toOption.isNone
-- `Range::next`: the option (tag, payload) and the range
#guard runA "range_next" [2, 5] [] == some ([1, 2, 3, 5], [])
#guard runA "range_next" [5, 5] [] == some ([0, 0, 5, 5], [])
#guard runA "range_rev" [2, 5] [] == some ([2, 5], [])
#guard runA "rev_next" [2, 5] [] == some ([1, 4, 2, 4], [])
#guard runA "rev_next" [5, 5] [] == some ([0, 0, 5, 5], [])
-- `Ordering`: `lt`, `eq`, `gt` are `0`, `1`, `2`; the `i8` are sign-extended
#guard runA "cmp_i8" [1, 2] [] == some ([0], [])
#guard runA "cmp_i8" [2, 2] [] == some ([1], [])
#guard runA "cmp_i8" [2, 1] [] == some ([2], [])
#guard runA "cmp_i8" [18446744073709551615, 1] [] == some ([0], [])

end Aeneas.Deep.Tests.L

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
  compileTo "cmp_i8" cmp_i8.deep,
  compileTo "slice_iter" slice_iter.deep,
  compileTo "slice_into_iter" slice_into_iter.deep,
  compileTo "array_into_iter" array_into_iter.deep,
  compileTo "slice_iter_next" slice_iter_next.deep]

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
-- the slice iterators: the slice (offset, length), then the index
#guard runA "slice_iter" [1, 3] [] == some ([1, 3, 0], [])
#guard runA "slice_into_iter" [1, 3] [] == some ([1, 3, 0], [])
#guard runA "array_into_iter" [1] [] == some ([1, 2, 0], [])
-- `next`: the option (tag, payload) and the iterator; the element is read from the arena
#guard runA "slice_iter_next" [1, 3, 0] [9, 10, 20, 30] == some ([1, 10, 1, 3, 1], [9, 10, 20, 30])
#guard runA "slice_iter_next" [1, 3, 2] [9, 10, 20, 30] == some ([1, 30, 1, 3, 3], [9, 10, 20, 30])
#guard runA "slice_iter_next" [1, 3, 3] [9, 10, 20, 30] == some ([0, 0, 1, 3, 3], [9, 10, 20, 30])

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

/-! ## The signature tables of the driver

The driver compiles a crate whose function or global instance is noncomputable (axiomatized
externals) with a computable copy of its signatures, read off the instance by reduction
(`sigFunNamesOf`, `sigGlobalNamesOf`). On the test crate, whose instances are computable,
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
    let s₁ ← mkAppOptM ``FunNames.sig #[F, N, instN, dF, mkConst c]
    let s₂ ← mkAppOptM ``FunNames.sig #[F, N, instN, instF, mkConst c]
    checks := checks.push (← mkAppM ``Tys.beq #[← mkAppM ``Sig.inputs #[s₁], ← mkAppM ``Sig.inputs #[s₂]])
    checks := checks.push (← mkAppM ``Ty.beq #[← mkAppM ``Sig.output #[s₁], ← mkAppM ``Sig.output #[s₂]])
  for c in gi.ctors do
    let t₁ ← mkAppOptM ``GlobalNames.ty #[G, N, instN, dG, mkConst c]
    let t₂ ← mkAppOptM ``GlobalNames.ty #[G, N, instN, instG, mkConst c]
    checks := checks.push (← mkAppM ``Ty.beq #[t₁, t₂])
  let all ← checks.foldlM (fun acc b => mkAppM ``and #[acc, b]) (mkConst ``true)
  let ok ← unsafe evalExpr' Bool ``Bool all (safety := .unsafe)
  unless ok && checks.size == 2 * fi.ctors.length + gi.ctors.length && fi.ctors.length == 8 do
    throwError "the signature tables differ from the instances"

end Aeneas.Deep.Tests.L

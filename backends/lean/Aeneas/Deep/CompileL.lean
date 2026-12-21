module
public import Aeneas.Deep.Basic
public import Aeneas.Deep.IR
public import Aeneas.Deep.Unchecked
public import Aeneas.Deep.Compile
public import Aeneas.Deep.CPrint
public import Aeneas.Deep.L.Syntax
public import Aeneas.Deep.IRFree
@[expose] public section

/-! # The compiler of the IR to L (phase L.1)

A pure function from the IR to the syntax of L (`Aeneas/Deep/L/Syntax.lean`, vendored from
con-agua), for the scalar fragment: scalars, booleans, tuples, ADTs without containers,
loops, calls. It is the object of the correctness theorem of phase L (`PLAN-compiler.md`,
§7d): `Stmt.execU env = some v → ∃ fuel, L.run prog fuel f (words env) mem = ok (words v, …)`.
The text form `#deep_l` writes (`Aeneas/Deep/LPrint.lean`) is the vendored serialisation of
the program this compiler produces, checked per program by a round trip.

**Values.** L has one type, the 64-bit word, and no structs: a value of the IR is a list of
words, one per *slot* of the layout of its type (`Layout`, `layout`): a scalar, a boolean,
a unit are one slot; a tuple the concatenation of its components; an ADT a tag (when it
has several variants) then the fields of every variant in order; a `ControlFlow` a tag then
both payloads. The layout depends on the descriptor of the type, not only on its
denotation: where the IR only states that two denotations are equal (the fields of a
constructor, the arguments of a call, the shape of a `switch`), the compiler checks that
the descriptors agree (`checkTy`), and refuses the function otherwise.

**Scalars.** The unsigned scalars of a width below 64 are masked after `+ - * <<` and
casts (`norm`); the signed ones are kept sign-extended to 64 bits (L's signed comparisons
apply) and re-extended; `>>` on a signed scalar is the arithmetic shift, computed as
`((x + 2^63) >> k) - (2^63 >> k)`; `/` and `%` call `__udiv64`/`__urem64`, binary long
divisions emitted with every program (`LPrint`). This is `Stmt.execU`: wrapping arithmetic,
no checks; `assert` compiles to nothing, `fail` to `abort`.

**Functions.** The parameters are the first locals, one per slot; every binding gets fresh
locals (the state `next`); a pure call of the IR (L calls are statements) is hoisted into a
`call` with fresh result locals before the expression; a function returns the slots of its
value; a loop is `while true` over the state's locals, the body's `ControlFlow` in locals of
its own, `brk` on `done`. A generic function is compiled at each instance the crate reaches
(`insts`), with the type variables resolved (`resolve`), and named after its arguments as
the C printer names them. -/

namespace Aeneas.Deep.CompileL

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.Compile
open CPrint (AnyDeep ctorName funName)

abbrev E := Except String

/-! ## Layouts

The words of a value of a type: one per *slot*, the leaves of the layout. The compiler
computes the layout of the (resolved, closed) type with a fuel bounding the nesting of
the ADTs (a recursive type is unrepresentable), and the word representation of the
correctness theorem (`Aeneas/Deep/CompileLCorrect.lean`) is defined by recursion on the
layout. -/

/-- The layout of a value in words -/
inductive Layout where
  /-- A scalar, a boolean, a unit, a character: one word -/
  | word
  /-- The components of a tuple, in order -/
  | tuple (ls : List Layout)
  /-- An ADT: the tag (when `tagged`, i.e. the type has several variants), then the
  fields of every variant in order -/
  | adt (tagged : Bool) (vs : List (List Layout))
  /-- A `ControlFlow`: the tag (`0` for `continue`), then both payloads -/
  | cf (a b : Layout)
  /-- An array `[T; n]`: one word, the offset in the arena of a block of `n` elements of
  the layout `elem`, `n * elem.size` words -/
  | block (elem : Layout) (n : Nat)
  /-- A slice, or a vector: two words, the offset in the arena of a block of as many
  elements of the layout `elem` as the second word, the length -/
  | slice (elem : Layout)
  /-- The backward function of a mutable borrow of an element (`IR.MutIndex`): the setter
  at an index, represented by the words of the container it captured, then the index -/
  | setter (container : Layout)
  /-- The backward function of the borrow of an array as a slice (`Array.from_slice`), or of a
  sub-slice of it (the slice written back from its start): the words of the array it captured,
  the start of the sub-slice, and `1` for a sub-slice (`0` for the whole array) -/
  | back (array : Layout)
  /-- A slice iterator (`slice::Iter<T>`): three words, the slice (the offset and the
  length) then the index of the next element -/
  | iter (elem : Layout)
  /-- A scalar wider than a word (`u128`, `i128`): `n` words, the least significant first,
  holding the two's complement of its value -/
  | limbs (n : Nat)
  deriving Repr, Inhabited

mutual
  /-- The number of words -/
  def Layout.size : Layout → Nat
    | .word => 1
    | .tuple ls => Layout.sizes ls
    | .adt tagged vs => (if tagged then 1 else 0) + Layout.sizess vs
    | .cf a b => 1 + a.size + b.size
    | .block _ _ => 1
    | .slice _ => 2
    | .setter c => c.size + 1
    | .back b => b.size + 2
    | .iter _ => 3
    | .limbs n => n
  def Layout.sizes : List Layout → Nat
    | [] => 0
    | l :: ls => l.size + Layout.sizes ls
  def Layout.sizess : List (List Layout) → Nat
    | [] => 0
    | ls :: vs => Layout.sizes ls + Layout.sizess vs
end

@[simp] theorem Layout.sizes_eq : ∀ (ls : List Layout), Layout.sizes ls = (ls.map Layout.size).sum
  | [] => rfl
  | _ :: ls => by simp [Layout.sizes, Layout.sizes_eq ls]

@[simp] theorem Layout.sizess_eq : ∀ (vs : List (List Layout)),
    Layout.sizess vs = (vs.map Layout.sizes).sum
  | [] => rfl
  | _ :: vs => by simp [Layout.sizess, Layout.sizess_eq vs]

/-- `List.mapM` in `E`, by structural recursion (for the proofs) -/
def mapE {α β : Type} (f : α → E β) : List α → E (List β)
  | [] => pure []
  | x :: xs => do pure ((← f x) :: (← mapE f xs))

/-! The containers live in the arena (`HEAP`, below): an array is the offset of its block,
a slice or a vector the offset and the length. The backward function of a mutable borrow
(`IR.MutIndex`: the setter at an index, `Array.set v i`, or `Array.from_slice a` for the
borrow of an array as a slice) is a closure the IR applies with `appVar`; it is represented
by the words of the container it captured, then the index. -/

section
variable {N : Type} [TypeNames N] [Repr N] [DecidableEq N]

/-- The words of a block of `n` elements of `k` words fit a word -/
def blockFits (n k : Nat) : Bool := n * k < 2 ^ 64

mutual
  /-- A *plain* descriptor: the containers of its closures (the backward functions of the
  borrows, `IR.MutIndex`) are explicit, an array, a slice or a vector, not a type variable,
  so that its representation is stable under the substitution of an instance
  (`CompileLCorrect.Rep_subst`). The compiler checks it on the descriptors it relates
  across environments (`checkTy`, `paramCtx`). -/
  def _root_.Aeneas.Deep.Ty.plainB : Ty N → Bool
    | .var _ | .scalar _ | .bool | .char | .unit | .str => true
    | .tuple tys => Tys.plainB tys
    | .adt _ ts _ => Tys.plainB ts
    | .array τ _ | .slice τ | .result τ => τ.plainB
    | .controlFlow a b => a.plainB && b.plainB
    | .arrow α (.array τ _) => α.plainB && τ.plainB
    | .arrow α (.slice τ) => α.plainB && τ.plainB
    | .arrow α (.adt (.builtin .vec) [τ] []) => α.plainB && τ.plainB
    | .arrow _ _ => false
  def _root_.Aeneas.Deep.Tys.plainB : List (Ty N) → Bool
    | [] => true
    | τ :: tys => τ.plainB && Tys.plainB tys
end

mutual
  /-- The layout of a closed type, `prev` being the layout of the fields of an ADT (one
  level of nesting less) -/
  def layoutAt (prev : Ty N → E Layout) : Ty N → E Layout
    | .scalar (.u .U128) | .scalar (.i .I128) => pure (.limbs 2)
    | .scalar _ | .bool | .unit | .char => pure .word
    | .tuple tys => do pure (.tuple (← layoutsAt prev tys))
    | .controlFlow a b => do pure (.cf (← layoutAt prev a) (← layoutAt prev b))
    | t@(.adt T targs cargs) =>
      if T = .builtin .vec then layoutVec prev targs cargs
      else if T = .builtin .sliceIter then layoutIter prev targs cargs
      else if !T.representable then throw s!"unrepresentable type {reprStr t}"
      else if !(TypeRef.variants T).all Tys.plainB then throw s!"a field of {reprStr t} is not plain"
      else if !Tys.plainB targs then throw s!"an argument of {reprStr t} is not plain"
      -- the tag of a variant is a word (the footprints read it, phase L.5d)
      else if (TypeRef.variants T).length ≥ 2 ^ 64 then throw s!"{reprStr t} has too many variants"
      else do
        let fields ← mapE (fun fs => mapE (fun φ => prev (subst targs cargs φ)) fs) (TypeRef.variants T)
        pure (.adt ((TypeRef.variants T).length > 1) fields)
    | .var i => throw s!"type variable T{i}"
    -- the values of a `Result` type are never represented: a statement of that type
    -- yields the words of its value (`Ty.value`)
    | .result _ => throw "Result type"
    | .array τ (.lit n _) => do
      let le ← layoutAt prev τ
      if blockFits n le.size then pure (.block le n) else throw "the array does not fit the arena"
    | .array _ (.var _) => throw "unresolved array length"
    | .slice τ => do pure (.slice (← layoutAt prev τ))
    | .str => throw "strings are not supported"
    -- the backward functions of the borrows (`IR.MutIndex`): the setter at an index of an
    -- array, a slice or a vector, and the array from the slice borrowed from it
    | .arrow a b =>
      match b with
      | .array τ (.lit n _) => do
        let le ← layoutAt prev τ
        if !blockFits n le.size then throw "the array does not fit the arena"
        if Ty.beq a τ then pure (.setter (.block le n))
        else if Ty.beq a (.slice τ) then pure (.back (.block le n))
        else throw "closure"
      | .slice τ => do
        if !Ty.beq a τ then throw "closure"
        pure (.setter (.slice (← layoutAt prev τ)))
      | .adt (.builtin .vec) [τ] [] => do
        if !Ty.beq a τ then throw "closure"
        pure (.setter (.slice (← layoutAt prev τ)))
      | _ => throw "closures are not supported"
  def layoutsAt (prev : Ty N → E Layout) : List (Ty N) → E (List Layout)
    | [] => pure []
    | τ :: tys => do pure ((← layoutAt prev τ) :: (← layoutsAt prev tys))
  /-- The layout of a vector (`Vec<T>`, one type argument): two words, the elements at the
  layout of the argument -/
  def layoutVec (prev : Ty N → E Layout) : List (Ty N) → List CArg → E Layout
    | [τ], [] => do pure (.slice (← layoutAt prev τ))
    | _, _ => throw "a vector with the wrong arguments"
  /-- The layout of a slice iterator (`slice::Iter<T>`, one type argument): three words, the
  elements at the layout of the argument -/
  def layoutIter (prev : Ty N → E Layout) : List (Ty N) → List CArg → E Layout
    | [τ], [] => do pure (.iter (← layoutAt prev τ))
    | _, _ => throw "a slice iterator with the wrong arguments"
end

/-- The layout of a closed type, with a fuel bounding the nesting of the ADTs -/
def layoutF : Nat → Ty N → E Layout
  | 0, t => throw s!"recursive type {reprStr t}"
  | fuel + 1, t => layoutAt (layoutF fuel) t

/-- The nesting of ADTs the compiler accepts -/
def maxDepth : Nat := 8

/-- The layout of a type, at the instance `resolve` -/
def layout (resolve : Ty N → Ty N) (t : Ty N) : E Layout := layoutF maxDepth (resolve t)

/-- The number of words of a value of this type -/
def slots (resolve : Ty N → Ty N) (t : Ty N) : E Nat := do pure (← layout resolve t).size

/-- The layout of an ADT: whether it is tagged, and the layouts of the fields of its
variants -/
def adtLayout (resolve : Ty N → Ty N) (T : TypeRef N) (targs : List (Ty N)) (cargs : List CArg) :
    E (Bool × List (List Layout)) := do
  if !Tys.plainB targs then throw "the arguments of the type are not plain"
  match ← layout resolve (.adt T targs cargs) with
  | .adt tagged vs => pure (tagged, vs)
  | _ => throw "not an ADT"

/-- The offset of the fields of variant `v` in the words of an ADT, and their sizes -/
def variantOffset (tagged : Bool) (vs : List (List Layout)) (v : Nat) : Nat × List Nat :=
  ((if tagged then 1 else 0) + ((vs.take v).map Layout.sizes).sum, (vs.getD v []).map Layout.size)

end

/-! ## Scalars -/

def bitsOf : ScalarTy → Nat
  | .u .U8 | .i .I8 => 8
  | .u .U16 | .i .I16 => 16
  | .u .U32 | .i .I32 => 32
  | .u .U64 | .i .I64 | .u .Usize | .i .Isize => 64
  | .u .U128 | .i .I128 => 128

def isSigned : ScalarTy → Bool
  | .i _ => true
  | .u _ => false

def word (n : Nat) : L.Expr := .const (UInt64.ofNat n)

/-- The word of `e` as a value of the scalar type `ty`: masked (unsigned) or sign-extended
(signed) to the width -/
def norm (ty : ScalarTy) (e : L.Expr) : L.Expr :=
  let w := bitsOf ty
  if w ≥ 64 then e
  else
    let mask := word (2 ^ w - 1)
    if isSigned ty then
      let sign := word (2 ^ (w - 1))
      .bin .sub (.bin .xor (.bin .and e mask) sign) sign
    else .bin .and e mask

/-- The 64-bit two's complement word of an integer -/
def wordOfInt (n : Int) : Nat := ((n % 2 ^ 64 + 2 ^ 64) % 2 ^ 64).toNat

/-- The unchecked scalar operation (`ScalarBinop.denoteU`) as an L expression; the
divisions are calls (`divCall`) -/
def scalarOp (op : ScalarBinop) (ty : ScalarTy) (a b : L.Expr) : E L.Expr := do
  if bitsOf ty ≥ 128 then throw "128-bit scalars are not supported"
  match op with
  | .add => pure (norm ty (.bin .add a b))
  | .sub => pure (norm ty (.bin .sub a b))
  | .mul => pure (norm ty (.bin .mul a b))
  | .shl _ => pure (norm ty (.bin .shl a b))
  | .shr _ =>
    if isSigned ty then
      -- the arithmetic shift of a sign-extended word
      let h := word (2 ^ 63)
      pure (.bin .sub (.bin .shr (.bin .add a h) b) (.bin .shr h b))
    else pure (.bin .shr a b)
  | .div | .rem => throw "division is a call"

/-! ### Scalars wider than a word

A scalar of `64 n` bits (`u128`, `i128`: `n = 2`) is `n` words, the least significant
first, holding the two's complement of its value (`Layout.limbs`). Its operations are
rendered over the lists of its limbs: the addition propagates a carry (the subtraction adds
the complement and `1`), the bitwise operations act limb by limb, the comparisons are
lexicographic from the most significant limb (compared signed for a signed type); the
multiplication and the shifts by a constant are written for two limbs. -/

/-- The scalars wider than a word -/
def wide (ty : ScalarTy) : Bool := 128 ≤ bitsOf ty

/-- The carry out of `a + b + c`, `c` being `0` or `1` -/
def carryE (a b c : L.Expr) : L.Expr :=
  .bin .or (.cmpw .ult (.bin .add a b) a) (.cmpw .ult (.bin .add (.bin .add a b) c) (.bin .add a b))

/-- The limbs of `as + bs + c`, wrapping -/
def addL : List L.Expr → List L.Expr → L.Expr → List L.Expr
  | a :: as, b :: bs, c => .bin .add (.bin .add a b) c :: addL as bs (carryE a b c)
  | _, _, _ => []

/-- A bitwise operation, limb by limb -/
def bitL (op : L.BinOp) : List L.Expr → List L.Expr → List L.Expr
  | a :: as, b :: bs => .bin op a b :: bitL op as bs
  | _, _ => []

/-- The complement, limb by limb -/
def notL (as : List L.Expr) : List L.Expr := as.map fun a => .bin .xor a (word (2 ^ 64 - 1))

/-- `as - bs`, wrapping: `as + ~bs + 1` -/
def subL (as bs : List L.Expr) : List L.Expr := addL as (notL bs) (word 1)

/-- The `n` limbs of the constant `v` -/
def litL : Nat → Nat → List L.Expr
  | 0, _ => []
  | n + 1, v => word v :: litL n (v / 2 ^ 64)

/-- Equality, limb by limb, as a condition -/
def eqC : List L.Expr → List L.Expr → L.Cond
  | [a], [b] => .cmp .eq a b
  | a :: as, b :: bs => .and (.cmp .eq a b) (eqC as bs)
  | _, _ => .cmp .ne (word 0) (word 0)

/-- `as < bs`, lexicographic from the most significant limb, compared with `top` (`ult`, or
`slt` for a signed type), the others unsigned -/
def ltC (top : L.Cmp) : List L.Expr → List L.Expr → L.Cond
  | [a], [b] => .cmp top a b
  | a :: as, b :: bs => .or (ltC top as bs) (.and (eqC as bs) (.cmp .ult a b))
  | _, _ => .cmp .ne (word 0) (word 0)

/-- Equality, limb by limb, as a word -/
def eqW : List L.Expr → List L.Expr → L.Expr
  | [a], [b] => .cmpw .eq a b
  | a :: as, b :: bs => .bin .and (.cmpw .eq a b) (eqW as bs)
  | _, _ => word 0

/-- `as < bs` as a word -/
def ltW (top : L.Cmp) : List L.Expr → List L.Expr → L.Expr
  | [a], [b] => .cmpw top a b
  | a :: as, b :: bs => .bin .or (ltW top as bs) (.bin .and (eqW as bs) (.cmpw .ult a b))
  | _, _ => word 0

/-- A comparison of the IR on wide scalars, as a condition -/
def cmpWideC (signed : Bool) (c : String) (as bs : List L.Expr) : L.Cond :=
  let top := if signed then L.Cmp.slt else .ult
  match c with
  | "lt" => ltC top as bs
  | "le" => .not (ltC top bs as)
  | "ne" => .not (eqC as bs)
  | _ => eqC as bs

/-- A comparison of the IR on wide scalars, as a word -/
def cmpWideW (signed : Bool) (c : String) (as bs : List L.Expr) : L.Expr :=
  let top := if signed then L.Cmp.slt else .ult
  match c with
  | "lt" => ltW top as bs
  | "le" => .bin .xor (ltW top bs as) (word 1)
  | "ne" => .bin .xor (eqW as bs) (word 1)
  | _ => eqW as bs

/-- The product of two-limb scalars, wrapping -/
def mulL : List L.Expr → List L.Expr → List L.Expr
  | [a₀, a₁], [b₀, b₁] =>
    [.bin .mul a₀ b₀, .bin .add (.bin .add (.bin .mulhi a₀ b₀) (.bin .mul a₀ b₁)) (.bin .mul a₁ b₀)]
  | _, _ => []

/-- The arithmetic shift of a word by `j < 64` (L shifts logically) -/
def sarE (a : L.Expr) (j : Nat) : L.Expr :=
  .bin .sub (.bin .shr (.bin .add a (word (2 ^ 63))) (word j)) (word (2 ^ 63 / 2 ^ j))

/-- The shift left of a two-limb scalar by a constant `k < 128` -/
def shlL (k : Nat) : List L.Expr → List L.Expr
  | [a₀, a₁] =>
    if k = 0 then [a₀, a₁]
    else if k < 64 then [.bin .shl a₀ (word k), .bin .or (.bin .shl a₁ (word k)) (.bin .shr a₀ (word (64 - k)))]
    else [word 0, .bin .shl a₀ (word (k - 64))]
  | _ => []

/-- The logical shift right of a two-limb scalar by a constant `k < 128` -/
def shrL (k : Nat) : List L.Expr → List L.Expr
  | [a₀, a₁] =>
    if k = 0 then [a₀, a₁]
    else if k < 64 then [.bin .or (.bin .shr a₀ (word k)) (.bin .shl a₁ (word (64 - k))), .bin .shr a₁ (word k)]
    else [.bin .shr a₁ (word (k - 64)), word 0]
  | _ => []

/-- The arithmetic shift right of a two-limb scalar by a constant `k < 128` -/
def sarL (k : Nat) : List L.Expr → List L.Expr
  | [a₀, a₁] =>
    if k = 0 then [a₀, a₁]
    else if k < 64 then [.bin .or (.bin .shr a₀ (word k)) (.bin .shl a₁ (word (64 - k))), sarE a₁ k]
    else [sarE a₁ (k - 64), sarE a₁ 63]
  | _ => []

/-- The sign of a word: all ones if negative, zero otherwise -/
def signE (a : L.Expr) : L.Expr := .bin .sub (word 0) (.bin .shr a (word 63))

/-- A word (zero- or sign-extended to 64 bits) extended to `n` limbs -/
def extL (signed : Bool) (n : Nat) (a : L.Expr) : List L.Expr :=
  a :: List.replicate (n - 1) (if signed then signE a else word 0)

/-- The two's complement of an integer, at `bits` bits -/
def twosOf (bits : Nat) (n : Int) : Nat := (n % (2 ^ bits : Int)).toNat

/-- A resolved descriptor of a wide scalar, and its signedness -/
def wideT {N : Type} : Ty N → Bool
  | .scalar ty => wide ty
  | _ => false

def wideSigned {N : Type} : Ty N → Bool
  | .scalar ty => isSigned ty
  | _ => false

/-- The type of the amount of a shift (a word-sized type for the other operations) -/
def shiftRhs : ScalarBinop → ScalarTy
  | .shl r | .shr r => r
  | _ => .u .U64

/-- A checked operation of the IR on wide scalars (unchecked: wrapping; the shifts by a
constant amount, the divisions refused) -/
def wideOp (op : ScalarBinop) (ty : ScalarTy) (as bs : List L.Expr) : E (List L.Expr) :=
  match op, bs with
  | .add, _ => pure (addL as bs (word 0))
  | .sub, _ => pure (subL as bs)
  | .mul, _ => pure (mulL as bs)
  | .shl _, [.const k] =>
    if k.toNat < 128 then pure (shlL k.toNat as) else throw "shift amount out of range"
  | .shr _, [.const k] =>
    if k.toNat < 128 then pure (if isSigned ty then sarL k.toNat as else shrL k.toNat as)
    else throw "shift amount out of range"
  | .shl _, _ | .shr _, _ => throw "the shift of a 128-bit scalar by a variable amount is not supported"
  | .div, _ | .rem, _ => throw "the division of 128-bit scalars is not supported"

/-- The name of the division routine of an operation, if it is one -/
def divCall : ScalarBinop → Option String
  | .div => some "__udiv64"
  | .rem => some "__urem64"
  | _ => none

/-- The sign of a word as a mask: all ones when it is negative, zero otherwise -/
def sgnMask (e : L.Expr) : L.Expr := .bin .sub (word 0) (.bin .shr e (word 63))

/-- The word `e` with the sign mask `m` applied: its magnitude for its own mask, and the
negation of a magnitude for an all-ones mask -/
def absE (e m : L.Expr) : L.Expr := .bin .sub (.bin .xor e m) m

/-- The mask of the sign of the result of a signed division of `a` by `b`: the signs differ
for the quotient, the sign of `a` for the remainder -/
def divSign (op : ScalarBinop) (a b : L.Expr) : L.Expr :=
  match op with
  | .div => .bin .xor (sgnMask a) (sgnMask b)
  | _ => sgnMask a

/-- The comparison of L for a comparison of the IR on a scalar type -/
def cmpOf (signed : Bool) : String → L.Cmp
  | "lt" => if signed then .slt else .ult
  | "le" => if signed then .sle else .ule
  | "ne" => .ne
  | _ => .eq

def seqOf : List L.Stmt → L.Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (seqOf ss)

/-! ## The arena

The containers live in one word array, `HEAP`, bump-allocated by the routine `__alloc`
(emitted with every program, as the divisions are): the global `TOP` is the first free
word, a block is never freed, and no block below `TOP` is ever written again, the updates
of the containers copying their block (value semantics). An exhausted arena aborts the
program with the code `OOM`. -/

def HEAP : L.ArrId := 0
def TOP : L.GVar := ⟨0⟩
/-- The abort code of an exhausted arena (class `0`, reason `1`) -/
def OOM : Nat := 4

/-- `__alloc(n)`: the offset of a fresh block of `n` words. Locals: `0` the size, `1` the
offset. -/
def allocFn : L.FunDecl := {
  nparams := 1, nlocals := 2,
  body := .seq (.set 1 (.glob TOP))
    (.seq (.ite (.cmp .ult (.bin .sub (.len64 HEAP) (.var 1)) (.var 0)) (.abort (word OOM)) .skip)
    (.seq (.gset TOP (.bin .add (.var 1) (.var 0))) (.ret [.var 1]))) }

/-- The address of word `j` of element `i` of the block at `base`, the elements being `k`
words -/
def addr (base i : L.Expr) (k j : Nat) : L.Expr :=
  .bin .add (.bin .add base (.bin .mul i (word k))) (word j)

/-- The stores of the `k` words `vs` of element `i` of the block at `base` -/
def storeWords (base i : L.Expr) (k : Nat) (vs : List L.Expr) : List L.Stmt :=
  ((List.range k).zip vs).map fun (j, e) => L.Stmt.st64 HEAP (addr base i k j) e

/-- The copy of `n` words from the block at `src` to the block at `dst` -/
def copyBlock (dst src n : L.Expr) : L.Stmt := .copy64 (.plain HEAP) dst (.plain HEAP) src n

/-- The number of the bytes `ws` (one per word), the least significant first -/
def bytesL : List L.Expr → L.Expr
  | [] => word 0
  | w :: ws => .bin .add w (.bin .shl (bytesL ws) (word 8))

/-- The bytes of the word `x`, the least significant first -/
def byteL (x : L.Expr) (i : Nat) : L.Expr := .bin .and (.bin .shr x (word (8 * i))) (word 255)

/-! ## The compiler -/

section
variable {N F G : Type} [TypeNames N] [FunSigs F N] [GlobalSigs G N] {σ : TyEnv}
  [Repr N] [Repr F] [Repr G] [DecidableEq N]

/-- The naming context: the locals of every variable of `Γ`, innermost first -/
abbrev Ctx := List (List Nat)

/-- The state threaded through the compilation of a body: the next free local, and the
instances of the functions of the crate called so far (base name, arguments) -/
structure St (N : Type) where
  next : Nat := 0
  insts : List (String × List (Ty N) × List CArg) := []
  /-- The interpretation of the type and const-generic variables at the instance -/
  resolve : Ty N → Ty N := id
  resolveC : CArg → CArg := id

/-- The compilation of an expression: the statements hoisted before it (the calls), its
value (one L expression per slot), the state -/
structure Val (N : Type) where
  stmts : List L.Stmt := []
  vals : List L.Expr
  st : St N

def fresh (st : St N) (n : Nat) : List Nat × St N :=
  ((List.range n).map (· + st.next), { st with next := st.next + n })

def vars (ls : List Nat) : List L.Expr := ls.map L.Expr.var

/-- The slots of `v` stored into fresh locals -/
def materialize (st : St N) (v : List L.Expr) : List L.Stmt × List Nat × St N :=
  let (ls, st) := fresh st v.length
  ((ls.zip v).map fun (l, e) => .set l e, ls, st)

/-- `v` stored into the locals `ls` -/
def sets (ls : List Nat) (v : List L.Expr) : List L.Stmt :=
  (ls.zip v).map fun (l, e) => L.Stmt.set l e

def lookup (ctx : Ctx) {Γ : List (Ty N)} {τ : Ty N} (v : Var N Γ τ) : E (List Nat) :=
  match ctx[v.toNat]? with
  | some ls => pure ls
  | none => throw "unbound variable"

/-- A call of `f` with the arguments `as`, the results in fresh locals -/
def callTo (st : St N) (f : String) (nres : Nat) (as : List L.Expr) : List L.Stmt × List Nat × St N :=
  let (ls, st) := fresh st nres
  ([.call ls f as], ls, st)

/-- The L name of an instance of a function (or global) of the crate, recorded for the
worklist -/
def crateInst (st : St N) (base : String) (targs : List (Ty N)) (cargs : List CArg) :
    String × St N :=
  let targs := targs.map st.resolve
  let cargs := cargs.map st.resolveC
  let name := funName base targs cargs
  (name, if st.insts.any (fun (b, ts, cs) => funName b ts cs == name) then st
    else { st with insts := (base, targs, cargs) :: st.insts })

/-- One fresh local -/
def fresh1 (st : St N) : Nat × St N := (st.next, { st with next := st.next + 1 })

/-- A fresh block of `n` words (`n` an expression), its offset in a fresh local -/
def allocTo (st : St N) (n : L.Expr) : List L.Stmt × Nat × St N :=
  let (o, st) := fresh1 st
  ([.call [o] "__alloc" [n]], o, st)

/-- The `k` words of element `i` of the block at `base`, loaded into fresh locals -/
def loadWords (st : St N) (base i : L.Expr) (k : Nat) : List L.Stmt × List Nat × St N :=
  let (ls, st) := fresh st k
  (((List.range k).zip ls).map fun (j, l) => L.Stmt.set l (.ld64 HEAP (addr base i k j)), ls, st)

/-- The number of words of a value of a resolved type -/
def slotsR (t : Ty N) : E Nat := do pure (← layoutF maxDepth t).size

/-- The signedness of the comparison of two values of a type: scalars of a width the
words represent, booleans and characters (unsigned) -/
def cmpSigned (resolve : Ty N → Ty N) (α : Ty N) : E Bool :=
  match resolve α with
  | .scalar ty => if bitsOf ty ≥ 128 then throw "128-bit scalars are not supported" else pure (isSigned ty)
  | .bool | .char => pure false
  | _ => throw "comparison of a non-scalar value"

/-- The scalars of a width the words represent -/
def check64 (ty : ScalarTy) : E Unit :=
  if bitsOf ty ≥ 128 then throw "128-bit scalars are not supported" else pure ()

/-! ### Descriptors

The IR states that the denotations of the types it relates (the fields of a constructor,
the arguments of a call, …) are equal; the layout depends on the descriptor, so the
compiler checks that the descriptors themselves agree once resolved at the instance. -/

/-- The resolved descriptors of the arguments of a type, a function or a global -/
def resolveArgs (st : St N) (targs : List (Ty N)) (cargs : List CArg) :
    List (Ty N) × List CArg :=
  (targs.map st.resolve, cargs.map st.resolveC)

/-- The arguments of a container primitive: the words of an element, and the length of
the array (`0` for a slice) -/
def primArgs (st : St N) (targs : List (Ty N)) (cargs : List CArg) : E (Nat × Nat) := do
  let (targs, cargs) := resolveArgs st targs cargs
  let k ← slotsR (targs.getD 0 .unit)
  match cargs with
  | [] => pure (k, 0)
  | [.lit n _] => pure (k, n)
  | _ => throw "unresolved array length"

/-- `resolve a` is the (resolved) descriptor `b`, and `a` is plain -/
def checkTy (st : St N) (a b : Ty N) : E Unit :=
  if !a.plainB then throw s!"the descriptor {reprStr a} is not plain"
  else if Ty.beq (st.resolve a) b then pure ()
  else throw s!"the descriptors {reprStr (st.resolve a)} and {reprStr b} differ"

def checkTys (st : St N) : List (Ty N) → List (Ty N) → E Unit
  | [], [] => pure ()
  | a :: as, b :: bs => do checkTy st a b; checkTys st as bs
  | _, _ => throw "the numbers of descriptors differ"

/-- The field descriptors of variant `v` of `T`, at the resolved arguments -/
def fieldsOf (T : TypeRef N) (targs : List (Ty N)) (cargs : List CArg) (v : Nat) : List (Ty N) :=
  ((TypeRef.variants T).getD v []).map (subst targs cargs)

/-- The inputs and the output of a call agree with the signature of the callee -/
def checkSig (st : St N) (f : FunRef F) (targs : List (Ty N)) (cargs : List CArg)
    (inputs : List (Ty N)) (output : Ty N) : E Unit := do
  if !Tys.plainB targs then throw "the type arguments of the call are not plain"
  let (targs, cargs) := resolveArgs st targs cargs
  let sg := FunRef.sig (N := N) f
  checkTys st inputs (sg.inputs.map (subst targs cargs))
  checkTy st output (subst targs cargs sg.output)

/-- The shape of a `switch` agrees with the variants of the type -/
def checkShape (st : St N) (T : TypeRef N) (targs : List (Ty N)) (cargs : List CArg) :
    List (List (Ty N)) → Nat → E Unit
  | [], v =>
    if v == (TypeRef.variants T).length ∧ v < 2 ^ 64 then pure () else throw "the shape differs"
  | Δ :: shape, v => do
    let (targs', cargs') := resolveArgs st targs cargs
    checkTys st Δ (fieldsOf T targs' cargs' v)
    checkShape st T targs cargs shape (v + 1)

/-! ### Expressions -/

/-- The values of two scalar sub-expressions, in order (their statements first) -/
def two (va vb : Val N) : E (L.Expr × L.Expr × St N × List L.Stmt) := do
  let [a] := va.vals | throw "scalar expected"
  let [b] := vb.vals | throw "scalar expected"
  pure (a, b, vb.st, va.stmts ++ vb.stmts)

def one (va : Val N) : E (L.Expr × St N × List L.Stmt) := do
  let [a] := va.vals | throw "scalar expected"
  pure (a, va.st, va.stmts)

/-- A comparison of the IR on the values of its operands -/
def cmpVals (resolve : Ty N → Ty N) (α : Ty N) (c : String) (va vb : Val N) (swap : Bool) :
    E (L.Cond × St N × List L.Stmt) := do
  if wideT (resolve α) then
    let (as, bs) := if swap then (vb.vals, va.vals) else (va.vals, vb.vals)
    pure (cmpWideC (wideSigned (resolve α)) c as bs, vb.st, va.stmts ++ vb.stmts)
  else
  let signed ← cmpSigned resolve α
  let (a, b, st, ss) ← two va vb
  let (a, b) := if swap then (b, a) else (a, b)
  pure (.cmp (cmpOf signed c) a b, st, ss)

/-- A comparison as a word -/
def cmpW (resolve : Ty N → Ty N) (α : Ty N) (c : String) (va vb : Val N) (swap : Bool) :
    E (L.Expr × St N × List L.Stmt) := do
  if wideT (resolve α) then
    let (as, bs) := if swap then (vb.vals, va.vals) else (va.vals, vb.vals)
    pure (cmpWideW (wideSigned (resolve α)) c as bs, vb.st, va.stmts ++ vb.stmts)
  else
  let signed ← cmpSigned resolve α
  let (a, b, st, ss) ← two va vb
  let (a, b) := if swap then (b, a) else (a, b)
  pure (.cmpw (cmpOf signed c) a b, st, ss)

/-- The words of a constructed value: the tag, zeros for the variants before `v`, the
values of the fields, zeros for the variants after -/
def ctorVals (tagged : Bool) (vs : List (List Layout)) (v : Nat) (fields : List L.Expr) : List L.Expr :=
  (if tagged then [word v] else []) ++ List.replicate (Layout.sizess (vs.take v)) (word 0) ++
    fields ++ List.replicate (Layout.sizess (vs.drop (v + 1))) (word 0)

/-- The operation of L on words of a pure operation on scalars -/
def bitop : ScalarBitop → L.BinOp
  | .and => .and
  | .or => .or
  | .xor => .xor
  | .wadd => .add
  | .wsub => .sub
  | .wmul => .mul

/-- A pure operation on the words of two scalars of type `ty` (up to 64 bits): the bitwise
operation, or the wrapping arithmetic normalised to the width -/
def bitopE (op : ScalarBitop) (ty : ScalarTy) (a b : L.Expr) : L.Expr :=
  if op.bitwise then .bin (bitop op) a b else norm ty (.bin (bitop op) a b)

/-- A pure operation on the limbs of two wide scalars: limb by limb (bitwise), or the
arithmetic of the limbs (the carries) -/
def bitopL (op : ScalarBitop) (as bs : List L.Expr) : List L.Expr :=
  match op with
  | .wadd => addL as bs (word 0)
  | .wsub => subL as bs
  | .wmul => mulL as bs
  | op => bitL (bitop op) as bs

def boolop : BoolBinop → L.BinOp
  | .and => .and
  | .or => .or
  | .xor => .xor

/-- The smaller of two words, without a branch: `b ^ ((a ^ b) & -(a < b))` -/
def minE (a b : L.Expr) : L.Expr :=
  .bin .xor b (.bin .and (.bin .xor a b) (.bin .sub (word 0) (.cmpw .ult a b)))

/-- The start of a `StepBy<Range<usize>>` after `next` on a range from `s` to `e` with
`s < e`: past the element and the `k - 1` skipped (none on a zero step), at most `e` -/
def stepStart (s e k : L.Expr) : L.Expr :=
  .bin .add (.bin .add s (word 1))
    (minE (.bin .sub k (.cmpw .ult (word 0) k)) (.bin .sub e (.bin .add s (word 1))))

/-- A primitive on the values `as` of its arguments. The containers: an index reads the
words of the element; an update, a push allocate a block, copy the container's and store
the element (the `index_mut` primitives are the `borrow` statement). The iterators of
ranges: `next` tests the bounds and builds the option and the range (with `step_by`, the
start moves past the step, `stepStart`); of the slices: an
iterator is the slice and an index, and `next` loads the element when the index is in
bounds. -/
def prim (as : Val N) (p : Prim) (targs : List (Ty N)) (cargs : List CArg) : E (Val N) := do
  let (k, n) ← primArgs as.st targs cargs
  let st := as.st
  match p, as.vals with
  | .arrayIndex, [a, i] | .sliceIndex, [a, _, i] | .vecIndex, [a, _, i] =>
    let (ss, ls, st) := loadWords st a i k
    pure { stmts := as.stmts ++ ss, vals := vars ls, st }
  | .arrayUpdate, a :: i :: x =>
    let (sa, o, st) := allocTo st (word (n * k))
    pure { stmts := as.stmts ++ sa ++ [copyBlock (.var o) a (word (n * k))] ++ storeWords (.var o) i k x,
           vals := [.var o], st }
  | .sliceUpdate, a :: len :: i :: x =>
    let (sa, o, st) := allocTo st (.bin .mul len (word k))
    pure { stmts := as.stmts ++ sa ++ [copyBlock (.var o) a (.bin .mul len (word k))] ++ storeWords (.var o) i k x,
           vals := [.var o, len], st }
  | .vecPush, a :: len :: x =>
    let (sa, o, st) := allocTo st (.bin .mul (.bin .add len (word 1)) (word k))
    pure { stmts := as.stmts ++ sa ++ [copyBlock (.var o) a (.bin .mul len (word k))] ++ storeWords (.var o) len k x,
           vals := [.var o, .bin .add len (word 1)], st }
  | .arrayRepeat, x =>
    let (sa, o, st) := allocTo st (word (n * k))
    pure { stmts := as.stmts ++ sa ++ (List.range n).flatMap (fun i => storeWords (.var o) (word i) k x),
           vals := [.var o], st }
  | .arrayToSlice, [a] => pure { as with vals := [a, word n] }
  | .sliceLen, [_, len] | .vecLen, [_, len] => pure { as with vals := [len] }
  | .vecNew, [] => pure { as with vals := [word 0, word 0] }
  | .rangeNext ty, [s, e] =>
    -- `(Option T, Range T)`: the tag and the payload, then the bounds (`T` a word: a range
    -- of `u128` has two words per bound)
    if ty = .U128 then throw "a range of u128" else
    let (ls, st) := fresh st 4
    pure { stmts := as.stmts ++ [.ite (.cmp .ult s e) (seqOf (sets ls [word 1, s, .bin .add s (word 1), e]))
             (seqOf (sets ls [word 0, word 0, s, e]))], vals := vars ls, st }
  | .rangeRevUsize, [s, e] => pure { as with vals := [s, e] }
  | .revRangeNextUsize, [s, e] =>
    let (ls, st) := fresh st 4
    pure { stmts := as.stmts ++ [.ite (.cmp .ult s e)
             (seqOf (sets ls [word 1, .bin .sub e (word 1), s, .bin .sub e (word 1)]))
             (seqOf (sets ls [word 0, word 0, s, e]))], vals := vars ls, st }
  -- `StepBy<Range<usize>>`: the bounds, then the step (the zero step fails in the model)
  | .rangeStepByUsize, [s, e, k] => pure { as with vals := [s, e, k] }
  | .stepByRangeNextUsize, [s, e, k] =>
    -- `(Option usize, StepBy (Range usize))`: the tag and the payload, then the iterator
    let (ls, st) := fresh st 5
    pure { stmts := as.stmts ++ [.ite (.cmp .ult s e) (seqOf (sets ls [word 1, s, stepStart s e k, e, k]))
             (seqOf (sets ls [word 0, word 0, s, e, k]))], vals := vars ls, st }
  -- the slice iterators: the slice, then the index
  | .sliceIter, [s, len] | .sliceIntoIter, [s, len] => pure { as with vals := [s, len, word 0] }
  | .arrayIntoIter, [a] => pure { as with vals := [a, word n, word 0] }
  | .sliceIterNext, [a, len, i] =>
    -- `(Option T, Iter T)`: the tag, the element (loaded when the index is in bounds), then
    -- the iterator
    let (t, st) := fresh1 st
    let (sl, le, st) := loadWords st a i k
    let (lo, st) := fresh st 3
    pure { stmts := as.stmts ++ [.ite (.cmp .ult i len)
             (seqOf (sl ++ sets (t :: lo) [word 1, a, len, .bin .add i (word 1)]))
             (seqOf (sets (t :: le ++ lo) (word 0 :: List.replicate k (word 0) ++ [a, len, i])))],
           vals := .var t :: vars le ++ vars lo, st }
  -- a sub-slice: the address of its first element, the length of the range (the model fails
  -- out of the bounds)
  | .sliceIndexRange, [a, _, s, e] =>
    pure { as with vals := [.bin .add a (.bin .mul s (word k)), .bin .sub e s] }
  -- `Ordering`: `lt`, `eq`, `gt` are the tags `0`, `1`, `2`
  | .cmp ty, [a, b] =>
    if ty = .I128 then throw "Ord::cmp on i128" else
    pure { as with vals := [.bin .add (.cmpw .sle b a) (.cmpw .slt b a)] }
  -- `to_le_bytes`: a fresh block of the bytes, the least significant first (`u128` and `usize`
  -- are not generated)
  | .toLeBytes ty, [x] =>
    if ty = .U128 ∨ ty = .Usize then throw "to_le_bytes on u128 or usize" else
    let bs := (List.range (bytesOf ty)).map (byteL x)
    let (sa, o, st) := allocTo st (word (bytesOf ty * 1))
    pure { stmts := as.stmts ++ sa ++ (List.range (bytesOf ty)).flatMap
             (fun i => storeWords (.var o) (word i) 1 ((bs.drop i).take 1)), vals := [.var o], st }
  -- `from_le_bytes`: the bytes loaded, then their number
  | .fromLeBytes ty, [a] =>
    if ty = .U128 ∨ ty = .Usize then throw "from_le_bytes on u128 or usize" else
    let (sl, ls, st) := loadWords st a (word 0) (bytesOf ty)
    pure { stmts := as.stmts ++ sl, vals := [bytesL (vars ls)], st }
  -- `div_ceil`: the quotient (`__udiv64`), plus one when it times the divisor is not the
  -- dividend (the model fails on a zero divisor)
  | .divCeil ty, [a, b] =>
    if ty = .U128 then throw "div_ceil on u128" else
    let (sc, ls, st) := callTo st "__udiv64" 1 [a, b]
    pure { stmts := as.stmts ++ sc,
           vals := [.bin .add (.var ls.head!) (.cmpw .ne a (.bin .mul (.var ls.head!) b))], st }
  | _, _ => throw s!"the primitive {reprStr p} is not supported"

/-- A call on the values `as` of its arguments: the crate functions and the primitives of
the fragment -/
def call (as : Val N) (f : FunRef F) (targs : List (Ty N)) (cargs : List CArg) (output : Ty N) :
    E (Val N) :=
  match f with
  | .crate fn => do
    let n ← slots as.st.resolve output
    let (name, st) := crateInst as.st (ctorName fn) targs cargs
    let (ss, ls, st) := callTo st name n as.vals
    pure { stmts := as.stmts ++ ss, vals := vars ls, st }
  | .prim .lift => pure as
  | .prim p => prim as p targs cargs

mutual
  /-- The value of a pure expression -/
  def expr {Γ : List (Ty N)} {τ : Ty N} (st : St N) (ctx : Ctx) :
      IExpr N F G σ Γ τ → E (Val N)
    | .var v => do pure { vals := vars (← lookup ctx v), st }
    | .appVar (α := α) (β := β) f a => do
      -- the backward function of a borrow (`IR.MutIndex`), applied: the updated container
      if !(Ty.arrow α β).plainB then throw "the closure is not plain"
      let lf ← lookup ctx f
      -- the layout of the closure (the context relates its locals to its value at it)
      let lfun ← layout st.resolve (.arrow α β)
      let va ← expr st ctx a
      let st := va.st
      match lfun with
      | .back (.block le n) =>
        -- `Array.from_slice` (the whole array borrowed): the slice when it has the length, the
        -- captured array otherwise; a sub-slice from `lo`: a copy of the array, the slice
        -- written from the element `lo`, as many elements as the array holds from there
        let [a, lo, sub] := lf | throw "closure"
        let [so, slen] := va.vals | throw "closure"
        let (c, st) := fresh1 st
        let (sa, o, st) := allocTo st (word (n * le.size))
        pure { stmts := va.stmts ++ [.ite (.cmp .eq (.var sub) (word 0))
                 (seqOf [.set o (.var a), .ite (.cmp .eq slen (word n)) (.set o so) .skip])
                 (seqOf (sa ++ [copyBlock (.var o) (.var a) (word (n * le.size)),
                   .set c (.bin .sub (word n) (.var lo)), .ite (.cmp .ult slen (.var c)) (.set c slen) .skip,
                   copyBlock (.bin .add (.var o) (.bin .mul (.var lo) (word le.size))) so
                     (.bin .mul (.var c) (word le.size))]))],
               vals := [.var o], st }
      | .setter (.block le n) =>
        let [a, i] := lf | throw "closure"
        let (sa, o, st) := allocTo st (word (n * le.size))
        pure { stmts := va.stmts ++ sa ++ [copyBlock (.var o) (.var a) (word (n * le.size))] ++
                 storeWords (.var o) (.var i) le.size va.vals, vals := [.var o], st }
      | .setter (.slice le) =>
        let [a, len, i] := lf | throw "closure"
        let (sa, o, st) := allocTo st (.bin .mul (.var len) (word le.size))
        pure { stmts := va.stmts ++ sa ++ [copyBlock (.var o) (.var a) (.bin .mul (.var len) (word le.size))] ++
                 storeWords (.var o) (.var i) le.size va.vals, vals := [.var o, .var len], st }
      | _ => throw "closures are not supported"
    | .uscalarLit ty n _ =>
      if wide (.u ty) then pure { vals := litL 2 n, st }
      else do check64 (.u ty); pure { vals := [word n], st }
    | .iscalarLit ty n _ =>
      if wide (.i ty) then pure { vals := litL 2 (twosOf 128 n), st }
      else do check64 (.i ty); pure { vals := [word (wordOfInt n)], st }
    | .boolLit b => pure { vals := [word (if b then 1 else 0)], st }
    | .unitLit => pure { vals := [word 0], st }
    | .scalarBitop op ty a b =>
      if wide ty then do
        let va ← expr st ctx a
        let vb ← expr va.st ctx b
        pure { stmts := va.stmts ++ vb.stmts, vals := bitopL op va.vals vb.vals, st := vb.st }
      else do
      check64 ty
      let va ← expr st ctx a
      let vb ← expr va.st ctx b
      let (a, b, st, ss) ← two va vb
      pure { stmts := ss, vals := [bitopE op ty a b], st }
    | .bitNot ty a =>
      if wide ty then do
        let va ← expr st ctx a
        pure { stmts := va.stmts, vals := notL va.vals, st := va.st }
      else do
      check64 ty
      let (a, st, ss) ← one (← expr st ctx a)
      let all := if isSigned ty then 2 ^ 64 - 1 else 2 ^ (bitsOf ty) - 1
      pure { stmts := ss, vals := [.bin .xor a (word all)], st }
    | .cast src tgt a =>
      if wide src then do
        let va ← expr st ctx a
        if wide tgt then pure va
        else do
          check64 tgt
          let a₀ :: _ := va.vals | throw "limbs expected"
          pure { stmts := va.stmts, vals := [norm tgt a₀], st := va.st }
      else if wide tgt then do
        check64 src
        let (a, st, ss) ← one (← expr st ctx a)
        pure { stmts := ss, vals := extL (isSigned src) 2 a, st }
      else do
      check64 src; check64 tgt
      let (a, st, ss) ← one (← expr st ctx a)
      pure { stmts := ss, vals := [norm tgt a], st }
    | .castFromBool tgt a =>
      if wide tgt then do
        let (b, st, ss) ← one (← expr st ctx a)
        pure { stmts := ss, vals := extL false 2 b, st }
      else do check64 tgt; expr st ctx a
    | .boolBinop op a b => do
      let va ← expr st ctx a
      let vb ← expr va.st ctx b
      let (a, b, st, ss) ← two va vb
      pure { stmts := ss, vals := [.bin (boolop op) a b], st }
    | .boolNot a => do
      let (a, st, ss) ← one (← expr st ctx a)
      pure { stmts := ss, vals := [.bin .xor a (word 1)], st }
    | .bne (α := α) (inst := _) a b =>
      if wideT (st.resolve α) then do
        let va ← expr st ctx a
        let vb ← expr va.st ctx b
        pure { stmts := va.stmts ++ vb.stmts, vals := [cmpWideW false "ne" va.vals vb.vals], st := vb.st }
      else do
      let _ ← cmpSigned st.resolve α
      let va ← expr st ctx a
      let vb ← expr va.st ctx b
      let (a, b, st, ss) ← two va vb
      pure { stmts := ss, vals := [.cmpw .ne a b], st }
    | .decide c => do
      let (c, st, ss) ← condW st ctx c
      pure { stmts := ss, vals := [c], st }
    | .ite (τ := τ) c t e => do
      let (c, st, ss) ← cond st ctx c
      if !τ.plainB then throw s!"the descriptor {reprStr τ} is not plain"
      let n ← slots st.resolve τ
      let (ls, st) := fresh st n
      let vt ← expr st ctx t
      let ve ← expr vt.st ctx e
      pure { stmts := ss ++ [.ite c (seqOf (vt.stmts ++ sets ls vt.vals)) (seqOf (ve.stmts ++ sets ls ve.vals))],
             vals := vars ls, st := ve.st }
    | .tuple es => exprs st ctx es
    | .array τ n _ es => do
      if !τ.plainB then throw s!"the descriptor {reprStr τ} is not plain"
      let k ← slots st.resolve τ
      if !blockFits n k then throw "the array does not fit the arena"
      let as ← exprs st ctx es
      let (sa, o, st) := allocTo as.st (word (n * k))
      let stores := (List.range n).flatMap fun i => storeWords (.var o) (word i) k ((as.vals.drop (i * k)).take k)
      pure { stmts := as.stmts ++ sa ++ stores, vals := [.var o], st }
    | .ctor T v (elim := _) (inst := _) targs cargs fields _ args => do
      let as ← exprs st ctx args
      let (tagged, vs) ← adtLayout st.resolve T targs cargs
      if v ≥ vs.length then throw "no such variant"
      let (targs', cargs') := resolveArgs st targs cargs
      checkTys st fields (fieldsOf T targs' cargs' v)
      pure { as with vals := ctorVals tagged vs v as.vals }
    | .proj T f (elim := _) (inst := _) targs cargs τ _ e => do
      let v ← expr st ctx e
      let (tagged, vs) ← adtLayout st.resolve T targs cargs
      if tagged then throw "projection on an enumeration"
      if f ≥ (vs.getD 0 []).length then throw "no such field"
      let (targs', cargs') := resolveArgs st targs cargs
      checkTy st τ ((fieldsOf T targs' cargs' 0).getD f .unit)
      let (off, sizes) := variantOffset tagged vs 0
      pure { v with vals := (v.vals.drop (off + (sizes.take f).sum)).take (sizes.getD f 0) }
    | .global g targs cargs τ _ => do
      let n ← slots st.resolve τ
      let (targs', cargs') := resolveArgs st targs cargs
      checkTy st τ (subst targs' cargs' (GlobalSigs.ty (N := N) g))
      let (name, st) := crateInst st (ctorName g) targs cargs
      let (ss, ls, st) := callTo st name n []
      pure { stmts := ss, vals := vars ls, st }
    | .call f targs cargs inputs output _ _ args => do
      checkSig st f targs cargs inputs output
      -- the arguments have layouts (their words are related to their values)
      let _ ← layoutsAt (layoutF (maxDepth - 1)) (inputs.map st.resolve)
      call (← exprs st ctx args) f targs cargs output
    | .continue_ _ β e => do
      let v ← expr st ctx e
      pure { v with vals := word 0 :: v.vals ++ List.replicate (← slots st.resolve β) (word 0) }
    | .break_ α _ e => do
      let v ← expr st ctx e
      pure { v with vals := word 1 :: List.replicate (← slots st.resolve α) (word 0) ++ v.vals }
  termination_by structural e => e

  def exprs {Γ : List (Ty N)} {tys : List (Ty N)} (st : St N) (ctx : Ctx) :
      IExprs N F G σ Γ tys → E (Val N)
    | .nil => pure { vals := [], st }
    | .cons e es => do
      let v ← expr st ctx e
      let vs ← exprs v.st ctx es
      pure { stmts := v.stmts ++ vs.stmts, vals := v.vals ++ vs.vals, st := vs.st }
  termination_by structural es => es

  /-- A condition of L -/
  def cond {Γ : List (Ty N)} (st : St N) (ctx : Ctx) :
      ICond N F G σ Γ → E (L.Cond × St N × List L.Stmt)
    | .bool b => do
      let (b, st, ss) ← one (← expr st ctx b)
      pure (.cmp .ne b (word 0), st, ss)
    | .not c => do
      let (c, st, ss) ← cond st ctx c
      pure (.not c, st, ss)
    | .eq (α := α) (inst := _) a b => do
      let va ← expr st ctx a
      cmpVals st.resolve α "eq" va (← expr va.st ctx b) false
    | .lt (α := α) (ord := _) (inst := _) a b => do
      let va ← expr st ctx a
      cmpVals st.resolve α "lt" va (← expr va.st ctx b) false
    | .le (α := α) (ord := _) (inst := _) a b => do
      let va ← expr st ctx a
      cmpVals st.resolve α "le" va (← expr va.st ctx b) false
    | .gt (α := α) (ord := _) (inst := _) a b => do
      let va ← expr st ctx a
      cmpVals st.resolve α "lt" va (← expr va.st ctx b) true
    | .ge (α := α) (ord := _) (inst := _) a b => do
      let va ← expr st ctx a
      cmpVals st.resolve α "le" va (← expr va.st ctx b) true
  termination_by structural c => c

  /-- A condition as a word (`decide`) -/
  def condW {Γ : List (Ty N)} (st : St N) (ctx : Ctx) :
      ICond N F G σ Γ → E (L.Expr × St N × List L.Stmt)
    | .bool b => do one (← expr st ctx b)
    | .not c => do
      let (c, st, ss) ← condW st ctx c
      pure (.bin .xor c (word 1), st, ss)
    | .eq (α := α) (inst := _) a b => do
      let va ← expr st ctx a
      cmpW st.resolve α "eq" va (← expr va.st ctx b) false
    | .lt (α := α) (ord := _) (inst := _) a b => do
      let va ← expr st ctx a
      cmpW st.resolve α "lt" va (← expr va.st ctx b) false
    | .le (α := α) (ord := _) (inst := _) a b => do
      let va ← expr st ctx a
      cmpW st.resolve α "le" va (← expr va.st ctx b) false
    | .gt (α := α) (ord := _) (inst := _) a b => do
      let va ← expr st ctx a
      cmpW st.resolve α "lt" va (← expr va.st ctx b) true
    | .ge (α := α) (ord := _) (inst := _) a b => do
      let va ← expr st ctx a
      cmpW st.resolve α "le" va (← expr va.st ctx b) true
  termination_by structural c => c

end

/-! ### Statements -/

/-- The destination of the value of a statement -/
inductive Dest where
  | ret
  | locals (ls : List Nat)
  | discard

def yield (d : Dest) (v : List L.Expr) : List L.Stmt :=
  match d with
  | .ret => [.ret v]
  | .locals ls => sets ls v
  | .discard => []

mutual
  /-- Bind the variables of a pattern over a value, slot by slot: the locals of each -/
  def bindPat (resolve : Ty N → Ty N) : {α : Ty N} → {Δ : List (Ty N)} → Pat N α Δ →
      List Nat → E (List (List Nat))
    | _, _, .var, ls => pure [ls]
    | _, _, .ignore, _ => pure []
    | .tuple tys, _, .tuple ps, ls => bindPats resolve tys ps ls
  termination_by structural p => p
  def bindPats (resolve : Ty N → Ty N) : (tys : List (Ty N)) → {Δ : List (Ty N)} → Pats N tys Δ →
      List Nat → E (List (List Nat))
    | _, _, .nil, _ => pure []
    | τ :: tys, _, .cons p ps, ls => do
      let n ← slots resolve τ
      let a ← bindPat resolve (α := τ) p (ls.take n)
      let b ← bindPats resolve tys ps (ls.drop n)
      pure (a ++ b)
  termination_by structural ps => ps
end

/-- The fields of a variant, as slices of the locals `ls` of the scrutinee: the first at
`off`, each of the `sizes` -/
def fieldLocals (ls : List Nat) (off : Nat) : List Nat → List (List Nat)
  | [] => []
  | n :: sizes => (ls.drop off).take n :: fieldLocals ls (off + n) sizes

/-- The owned blocks of a context (phases L.5c, L.5d G3): locals, each with the extent of
the block whose offset it holds, a block which no representation of a live variable reads
but through the local -/
abbrev Own := List (Nat × Nat)

/-- The owned positions of a value (phase L.5d G3.2): words, each with an extent, whose
blocks (when the layout has one there, within the extent) the value owns -/
abbrev Out := List (Nat × Nat)

/-- The summary of a function (phase L.5d G4): the parameters it consumes (by index: arrays
whose blocks it may write and return) and the owned positions of its result -/
structure Summ where
  consumed : List Nat := []
  owned : Out := []
  deriving Inhabited, Repr

/-- The summaries of the instances, by name -/
abbrev Summs := String → Summ

/-- Every position of `sub` is one of `out`, with an extent at least as large -/
def outCovers (out sub : Out) : Bool :=
  sub.all fun p => out.any fun q => q.1 == p.1 && p.2 ≤ q.2

/-! ### The stores in place (phase L.5c) -/

mutual
  /-- A descriptor whose values reference no block of the arena (their representation does
  not read the memory) -/
  def _root_.Aeneas.Deep.Ty.flatB : Ty N → Bool
    | .scalar _ | .bool | .unit | .char => true
    | .tuple tys => Tys.flatB tys
    | _ => false
  def _root_.Aeneas.Deep.Tys.flatB : List (Ty N) → Bool
    | [] => true
    | t :: ts => Ty.flatB t && Tys.flatB ts
end

mutual
  /-- A layout without containers -/
  def noBlockL : Layout → Bool
    | .word | .limbs _ => true
    | .tuple ls => noBlockLs ls
    | .adt _ vs => noBlockLss vs
    | .cf a b => noBlockL a && noBlockL b
    | _ => false
  def noBlockLs : List Layout → Bool
    | [] => true
    | l :: ls => noBlockL l && noBlockLs ls
  def noBlockLss : List (List Layout) → Bool
    | [] => true
    | ls :: vs => noBlockLs ls && noBlockLss vs
end

/-- The consumed parameters (phase L.5d G4.2), at the layouts `ls` of the parameters: those
of `consumed` which are arrays (of any element, phase L.5d G6: the block of the array is
owned, those of its elements are shared), each with the position of its word in the words of
the arguments and the extent of its block -/
def consumedArgs (ls : List Layout) (consumed : List Nat) : List (Nat × Nat × Nat) :=
  (List.range ls.length).filterMap fun i =>
    if consumed.contains i then
      match (ls[i]? : Option Layout) with
      | some (.block le n) => some (i, ((ls.take i).map Layout.size).sum, n * le.size)
      | _ => none
    else none

/-- The positions in the words of the arguments of the consumed parameters, with the extents
of their blocks -/
def consumedPos (ls : List Layout) (consumed : List Nat) : Out :=
  (consumedArgs ls consumed).map fun p => (p.2.1, p.2.2)


/-- The locals of the variables `xs` -/
def ctxLocals (ctx : Ctx) (xs : List Nat) : List Nat := xs.flatMap fun i => ctx[i]?.getD []

/-- The owned blocks whose locals none of the variables `xs` holds -/
def Own.unread (own : Own) (ctx : Ctx) (xs : List Nat) : Own :=
  own.filter fun p => !(ctxLocals ctx xs).contains p.1

/-- A call storing in place: `Array.update` on a variable whose local holds an owned block
covering the array, the local read nowhere else in the call; the extent of the block of
the array -/
def inPlaceArgs {Γ : List (Ty N)} (resolve : Ty N → Ty N) (own : Own) (ctx : Ctx) (f : FunRef F)
    {inputs : List (Ty N)} (τ : Ty N) (args : IExprs N F G σ Γ inputs) : Option Nat :=
  match f, args with
  | .prim .arrayUpdate, .cons (τ := τ₁) (.var a) rest =>
    match ctx[a.toNat]?, layout resolve τ with
    | some [la], .ok (.block le n) =>
      if (own.any fun p => p.1 == la && n * le.size ≤ p.2) && !(ctxLocals ctx rest.fvs).contains la &&
        Ty.beq τ₁ τ then some (n * le.size) else none
    | _, _ => none
  | _, _ => none

@[simp] theorem Own.unread_nil (ctx : Ctx) (xs : List Nat) : Own.unread [] ctx xs = [] := rfl

theorem inPlaceArgs_nil {Γ : List (Ty N)} (resolve : Ty N → Ty N) (ctx : Ctx) (f : FunRef F)
    {inputs : List (Ty N)} (τ : Ty N) (args : IExprs N F G σ Γ inputs) : inPlaceArgs resolve [] ctx f τ args = none := by
  unfold inPlaceArgs; split
  · split <;> simp
  · rfl

/-- The owned positions of the value of a call: the fresh block of a store by copy -/
def copyOut (resolve : Ty N → Ty N) (f : FunRef F) (τ : Ty N) : Out :=
  match f, layout resolve τ with
  | .prim .arrayUpdate, .ok (.block le n) => [(0, n * le.size)]
  | _, _ => []

/-- The variables of a list read by a term, of descriptors without blocks: its value is in
blocks the run allocates (phase L.5d G3) -/
def flatVars (Γ : List (Ty N)) (xs : List Nat) : Bool :=
  xs.all fun i => (Γ[i]?.map Ty.flatB).getD false

/-- A fresh array whose elements have no block: its block is owned -/
def freshOut : Layout → Out
  | .block le n => if noBlockL le then [(0, n * le.size)] else []
  | _ => []

/-- The same, at the layout of a type -/
def freshOutT (resolve : Ty N → Ty N) (τ : Ty N) : Out :=
  match layout resolve τ with
  | .ok l => freshOut l
  | .error _ => []

mutual
  /-- The positions of the blocks a value of the layout has whatever its tags (tuples,
  structures, the container a setter captured), with their extents -/
  def staticBlocks : Layout → List (Nat × Nat)
    | .block le n => [(0, n * le.size)]
    | .tuple ls => staticBlockss ls
    | .adt false [fs] => staticBlockss fs
    | .setter lc => staticBlocks lc
    | .back lb => staticBlocks lb
    | _ => []
  def staticBlockss : List Layout → List (Nat × Nat)
    | [] => []
    | l :: ls => staticBlocks l ++ (staticBlockss ls).map fun p => (l.size + p.1, p.2)
end

/-- The owned blocks a binding passes on: those its continuation reads (their locals held
by its live variables, `live`) and its value does not (`fvs`), all of them when the value has
no block (its layout `lα`) -/
def Own.kept (own : Own) (ctx : Ctx) (live fvs : List Nat) (lα : Layout) : Own :=
  own.filter fun p => (ctxLocals ctx live).contains p.1 && (noBlockL lα || !(ctxLocals ctx fvs).contains p.1)

/-- The owned blocks the variables of a pattern bound to a value get: the owned positions of
the value (`out`) at the blocks its layout `lα` has whatever its tags, at the locals `ls` of
the value which the pattern binds (`vs`, the locals of its variables) -/
def Own.bound (vs : List (List Nat)) (lα : Layout) (ls : List Nat) (out : Out) : Own :=
  (staticBlocks lα).filterMap fun p =>
    if out.any (fun q => q.1 == p.1 && p.2 ≤ q.2) then
      (ls[p.1]?).bind fun l => if vs.any (·.contains l) then some (l, p.2) else none
    else none

/-- The variable whose element a statement reads (phase L.5d G6): `Array.index a i` on a
variable `a` which the index does not read; the element's blocks are those of `a`'s
elements, so that the binding of the element keeps `a`'s block owned -/
def _root_.Aeneas.Deep.IR.Stmt.elemOf {Γ : List (Ty N)} {τ : Ty N} : Stmt N F G σ Γ τ → Option Nat
  | .call (.prim .arrayIndex) _ _ _ _ _ _ args =>
    match args with
    | .cons (.var a) rest => if rest.fvs.contains a.toNat then none else some a.toNat
    | _ => none
  | _ => none

/-- The variables a bound statement may alias in its value: those it reads but the array of
an element read -/
def aliasVars {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G σ Γ τ) : List Nat :=
  match s.elemOf with
  | some a => s.fvs.filter (· != a)
  | none => s.fvs

/-- The owned blocks of the continuation of a binding -/
def bindOwn (own : Own) (ctx : Ctx) (live fvs : List Nat) (vs : List (List Nat)) (lα : Layout) (ls : List Nat)
    (out : Out) : Own :=
  own.kept ctx live fvs lα ++ Own.bound vs lα ls out

/-- The owned positions of a value moved out of variables: its words read off a local
holding an owned block, once -/
def moveOut (own : Own) (vals : List L.Expr) : Out :=
  (List.range vals.length).filterMap fun j =>
    match vals[j]? with
    | some (L.Expr.var la) =>
      if vals.count (L.Expr.var la) == 1 then (own.find? (·.1 == la)).map fun p => (j, p.2) else none
    | _ => none

mutual
  /-- A term whose value is made of the values of variables: variables, and tuples and
  `ControlFlow`s of such terms -/
  def _root_.Aeneas.Deep.IR.IExpr.isMove {Γ : List (Ty N)} {τ : Ty N} : IExpr N F G σ Γ τ → Bool
    | .var _ => true
    | .tuple es => es.isMove
    | .continue_ _ _ e => e.isMove
    | .break_ _ _ e => e.isMove
    | _ => false
  def _root_.Aeneas.Deep.IR.IExprs.isMove {Γ : List (Ty N)} {tys : List (Ty N)} : IExprs N F G σ Γ tys → Bool
    | .nil => true
    | .cons e es => e.isMove && es.isMove
end

/-- The owned positions of the value of a term (of a plain descriptor): moved out of
variables, or a fresh array -/
def valOut {Γ : List (Ty N)} {τ : Ty N} (resolve : Ty N → Ty N) (own : Own) (e : IExpr N F G σ Γ τ)
    (vals : List L.Expr) : Out :=
  let o := if e.isMove && τ.plainB then moveOut own vals else []
  if o.isEmpty && flatVars Γ e.fvs && τ.plainB then freshOutT resolve τ else o

/-- The positions of the payload of the variant of a `ControlFlow` value other than its own
(phase L.5d G5): owned vacuously, so that the branches of a loop body which continue and
those which break agree on them -/
def cfInactive {Γ : List (Ty N)} {τ : Ty N} (resolve : Ty N → Ty N) : IExpr N F G σ Γ τ → Out
  | .continue_ α β _ => match (Ty.controlFlow α β).plainB, layout resolve α, layout resolve β with
    | true, .ok la, .ok lb => (staticBlocks lb).map fun q => (1 + la.size + q.1, q.2)
    | _, _, _ => []
  | .break_ α β _ => match (Ty.controlFlow α β).plainB, layout resolve α with
    | true, .ok la => (staticBlocks la).map fun q => (1 + q.1, q.2)
    | _, _ => []
  | _ => []

/-- The positions of the blocks a value of the layout may have, those of both payloads of a
`ControlFlow` (the owned positions of a statement which never returns) -/
def allOut : Layout → Out
  | .cf la lb => (staticBlocks la).map (fun q => (1 + q.1, q.2)) ++
      (staticBlocks lb).map fun q => (1 + la.size + q.1, q.2)
  | l => staticBlocks l

/-- The owned positions of the payload of `continue` among those of a `ControlFlow` -/
def cfCont (out : Out) : Out := out.filterMap fun q => if 1 ≤ q.1 then some (q.1 - 1, q.2) else none

/-- The owned positions of the payload of `break` among those of a `ControlFlow` whose state
has `na` words -/
def cfBreak (na : Nat) (out : Out) : Out :=
  out.filterMap fun q => if 1 + na ≤ q.1 then some (q.1 - (1 + na), q.2) else none

/-- Iterate `step` on the owned positions until it keeps their number, at most `n` times -/
def iterOut (step : Out → E Out) : Out → Nat → E Out
  | o, 0 => pure o
  | o, n + 1 => do
    let o' ← step o
    if o'.length == o.length then pure o else iterOut step o' n

/-- The owned positions of an array repeated from an element (phase L.5d G6): its fresh block,
whatever the element (whose blocks are shared) -/
def repeatOut {Γ : List (Ty N)} {τ : Ty N} (resolve : Ty N → Ty N) : IExpr N F G σ Γ τ → Out
  | .call (.prim .arrayRepeat) _ _ _ τ' _ _ _ => match layout resolve τ' with
    | .ok (.block le n) => [(0, n * le.size)]
    | _ => []
  | _ => []

/-- The owned positions of the value of either of two statements -/
def outMerge (o₁ o₂ : Out) : Out :=
  o₁.filterMap fun p => (o₂.find? (·.1 == p.1)).map fun q => (p.1, min p.2 q.2)

/-- The owned positions of the pair a borrow binds (phase L.5d G3.2): the setter at an index
of an array of elements without blocks owns the block of the array when the array is a
variable whose local holds an owned block covering it, read nowhere else in the borrow -/
def borrowOut {Γ : List (Ty N)} (resolve : Ty N → Ty N) (own : Own) (ctx : Ctx) (m : MutIndex) (α : Ty N)
    {inputs : List (Ty N)} (args : IExprs N F G σ Γ inputs) : Out :=
  match m, args, layout resolve α with
  | .array, .cons (.var a) rest, .ok (.tuple [le₁, .setter (.block le n)]) =>
    match ctx[a.toNat]? with
    | some [la] =>
      if noBlockL le₁ && noBlockL le && (own.any fun p => p.1 == la && n * le.size ≤ p.2) &&
        !(ctxLocals ctx rest.fvs).contains la then [(le₁.size, n * le.size)] else []
    | _ => []
  | _, _, _ => []

/-- The owned blocks of the continuation of a borrow, binding the pair in the locals `ls` -/
def borrowOwn {Γ : List (Ty N)} (resolve : Ty N → Ty N) (own : Own) (ctx : Ctx) (live : List Nat) (m : MutIndex)
    (α : Ty N) {inputs : List (Ty N)} (args : IExprs N F G σ Γ inputs) (vs : List (List Nat)) (ls : List Nat) : Own :=
  match layout resolve α with
  | .ok lα => bindOwn own ctx live args.fvs vs lα ls (borrowOut resolve (own.unread ctx live) ctx m α args)
  | .error _ => []

/-- The store in place of `x` at the index `i` of the block whose offset is `a` -/
def primInPlace (as : Val N) (targs : List (Ty N)) (cargs : List CArg) : E (Val N) := do
  let (k, _) ← primArgs as.st targs cargs
  match as.vals with
  | a :: i :: x => pure { stmts := as.stmts ++ storeWords a i k x, vals := [a], st := as.st }
  | _ => throw "the arguments of the update"

/-- The application of the setter at an index of an array stored in place (phase L.5d G3.2):
the setter's local `c0` holds an owned block covering the array, of elements without blocks,
read nowhere else in the argument; the value (the offset of the block) and the extent of the
block -/
def setterInPlace {Γ : List (Ty N)} {α : Ty N} (st : St N) (own : Own) (ctx : Ctx) :
    IExpr N F G σ Γ α → Option (E (Val N) × Nat)
  | .appVar (α := α') (β := β) f a =>
    match ctx[f.toNat]?, layout st.resolve (.arrow α' β) with
    | some [c0, c1], .ok (.setter (.block le n)) =>
      if (Ty.arrow α' β).plainB && noBlockL le && (own.any fun p => p.1 == c0 && n * le.size ≤ p.2) &&
        !(ctxLocals ctx a.fvs).contains c0 then
        some ((do
          let va ← expr st ctx a
          pure { stmts := va.stmts ++ storeWords (.var c0) (.var c1) le.size va.vals, vals := [.var c0],
                 st := va.st }), n * le.size)
      else none
    | _, _ => none
  | _ => none

/-- The value a `let` binds, and its owned positions: the setter of an owned block stored in
place, or the value of the term (`own`, the owned locals not read after the binding) -/
def letValue {Γ : List (Ty N)} {α : Ty N} (st : St N) (own : Own) (ctx : Ctx) (e : IExpr N F G σ Γ α) :
    E (Val N × Out) :=
  match setterInPlace st own ctx e with
  | some (ev, ext) => do pure (← ev, [(0, ext)])
  | none => do
    let v ← expr st ctx e
    let o := valOut st.resolve own e v.vals
    pure (v, if o.isEmpty then repeatOut st.resolve e else o)

/-- The owned positions of the value of a call: a fresh block (a store by copy), or the
owned positions of the summary of the callee (phase L.5d G4) -/
def callOut (summ : Summs) (st : St N) (f : FunRef F) (targs : List (Ty N)) (cargs : List CArg) (τ : Ty N) :
    E Out :=
  match f with
  | .crate fn => pure (summ (funName (ctorName fn) (targs.map st.resolve) (cargs.map st.resolveC))).owned
  | .prim _ => pure (copyOut st.resolve f τ)

/-- The variables the arguments other than the `i`-th read -/
def _root_.Aeneas.Deep.IR.IExprs.fvsExcept {Γ tys : List (Ty N)} : IExprs N F G σ Γ tys → Nat → List Nat
  | .nil, _ => []
  | .cons _ es, 0 => es.fvs
  | .cons e es, i + 1 => e.fvs ++ es.fvsExcept i

/-- The argument `i`, whose word `j` in the words `vals` of the arguments is the offset of the
block of `e` words of a consumed parameter, is transferred (phase L.5d G4.2): the word is a
local holding an owned block covering it, once among the words, read by no other argument -/
def transferable {Γ tys : List (Ty N)} (own : Own) (ctx : Ctx) (args : IExprs N F G σ Γ tys) (vals : List L.Expr)
    (i j e : Nat) : Bool :=
  match vals[j]? with
  | some (.var la) => vals.count (.var la) == 1 && (own.any fun p => p.1 == la && e ≤ p.2) &&
      !(ctxLocals ctx (args.fvsExcept i)).contains la
  | _ => false

/-- The variable which is the argument `i`, if any -/
def _root_.Aeneas.Deep.IR.IExprs.varAt {Γ tys : List (Ty N)} : IExprs N F G σ Γ tys → Nat → Option Nat
  | .nil, _ => none
  | .cons (.var v) _, 0 => some v.toNat
  | .cons _ _, 0 => none
  | .cons _ es, i + 1 => es.varAt i

/-- The argument `i` of a consumed parameter, of layout `ls[i]` and word `j` among the words
`vals` of the arguments, may be transferred (phase L.5d G6): an array of elements without
blocks, or a variable whose local is the word, whose representation gives the blocks of its
elements avoiding the owned ones -/
def transferOK {Γ tys : List (Ty N)} (ls : List Layout) (ctx : Ctx) (args : IExprs N F G σ Γ tys)
    (vals : List L.Expr) (i j : Nat) : Bool :=
  (match ls[i]? with | some (.block le _) => noBlockL le | _ => false) ||
    match args.varAt i, vals[j]? with
    | some x, some (.var la) => ctx[x]? == some [la]
    | _, _ => false

/-- The arguments of a call passed to its consumed parameters `cs` (index, position, extent):
transferred, or copied into a fresh block (the decisions on the words `vals` of the arguments,
of layouts `ls`) -/
def passArgs {Γ tys : List (Ty N)} (own : Own) (ctx : Ctx) (args : IExprs N F G σ Γ tys) (ls : List Layout)
    (vals : List L.Expr) : List (Nat × Nat × Nat) → Val N → Val N
  | [], as => as
  | (i, j, e) :: cs, as =>
    if transferable own ctx args vals i j e && transferOK ls ctx args vals i j then passArgs own ctx args ls vals cs as
    else
      let (sa, o, st) := allocTo as.st (word e)
      let as' : Val N := { stmts := as.stmts ++ sa ++ [copyBlock (.var o) (as.vals.getD j (word 0)) (word e)],
                           vals := as.vals.set j (.var o), st := st }
      passArgs own ctx args ls vals cs as'

omit [FunSigs F N] in
theorem callOut_prim (summ : Summs) (st : St N) (p : Prim) (targs : List (Ty N)) (cargs : List CArg) (τ : Ty N) :
    callOut summ st (.prim p : FunRef F) targs cargs τ = .ok (copyOut st.resolve (.prim p : FunRef F) τ) := rfl

variable (summ : Summs)

mutual
  /-- The statements of a statement of the IR, its value going to `d`, and the owned
  positions of its value; `own`, the owned blocks of the context not read after the
  statement -/
  def stmt {Γ : List (Ty N)} {τ : Ty N} (st : St N) (ctx : Ctx) (own : Own) (d : Dest) :
      Stmt N F G σ Γ τ → E (List L.Stmt × St N × Out)
    | .pure (τ := τ) e => do
      -- a `Result`-typed pure expression would be a value without a layout
      if τ.isResult then throw "a pure expression in Result"
      let v ← expr st ctx e
      pure (v.stmts ++ yield d v.vals, v.st, valOut st.resolve own e v.vals)
    | .ret e => do
      let v ← expr st ctx e
      pure (v.stmts ++ yield d v.vals, v.st, valOut st.resolve own e v.vals ++ cfInactive st.resolve e)
    | .fail τ' _ => pure ([.abort (word 0)], st, match layout st.resolve τ' with | .ok l => allOut l | .error _ => [])
    | .letVal (α := α) (Δ := Δ) e p k => do
      -- the bound value has a layout (its variables are related to their locals), at a
      -- plain descriptor (the words of its components have the sizes of their layouts)
      if !α.plainB then throw s!"the bound type {reprStr α} is not plain"
      let lα ← layout st.resolve α
      let live := down Δ.length k.fvs
      -- the setter of an owned block applied: a store in place (phase L.5d G3.2)
      let (v, o) ← letValue st (own.unread ctx live) ctx e
      let (ss, ls, st) := materialize v.st v.vals
      let vs ← bindPat st.resolve p ls
      let (sk, st, out) ← stmt st (vs ++ ctx) (bindOwn own ctx live e.fvs vs lα ls o) d k
      pure (v.stmts ++ ss ++ sk, st, out)
    | .letStmt (α := α) (Δ := Δ) s p k | .bindStmt (α := α) (Δ := Δ) s p k => do
      if !α.plainB then throw s!"the bound type {reprStr α} is not plain"
      let lα ← layout st.resolve α
      let (ls, st) := fresh st lα.size
      let live := down Δ.length k.fvs
      let (ss, st, out) ← stmt st ctx (own.unread ctx live) (.locals ls) s
      let out := if out.isEmpty && flatVars Γ s.fvs then freshOut lα else out
      let vs ← bindPat st.resolve p ls
      let (sk, st, out) ← stmt st (vs ++ ctx) (bindOwn own ctx live (aliasVars s) vs lα ls out) d k
      pure (ss ++ sk, st, out)
    | .call f targs cargs inputs τ _ _ args =>
      match inPlaceArgs st.resolve own ctx f τ args with
      | some ext => do
        checkSig st f targs cargs inputs (.result τ)
        let _ ← layoutsAt (layoutF (maxDepth - 1)) (inputs.map st.resolve)
        let v ← primInPlace (← exprs st ctx args) targs cargs
        pure (v.stmts ++ yield d v.vals, v.st, [(0, ext)])
      | none => do
        checkSig st f targs cargs inputs (.result τ)
        let lsIn ← layoutsAt (layoutF (maxDepth - 1)) (inputs.map st.resolve)
        let o ← callOut summ st f targs cargs τ
        let as ← exprs st ctx args
        -- the arguments of the consumed parameters: transferred or copied (phase L.5d G4.2)
        let as := match f with
          | .crate fn => passArgs own ctx args lsIn as.vals (consumedArgs lsIn
              (summ (funName (ctorName fn) (targs.map st.resolve) (cargs.map st.resolveC))).consumed) as
          | .prim _ => as
        let v ← call as f targs cargs τ
        pure (v.stmts ++ yield d v.vals, v.st, o)
    | .global g targs cargs τ _ => do
      let n ← slots st.resolve τ
      let (targs', cargs') := resolveArgs st targs cargs
      checkTy st (.result τ) (subst targs' cargs' (GlobalSigs.ty (N := N) g))
      let (name, st) := crateInst st (ctorName g) targs cargs
      let (ss, ls, st) := callTo st name n []
      pure (ss ++ yield d (vars ls), st, (summ name).owned)
    | .scalarBinop op ty a b =>
      if wide ty then do
        check64 (shiftRhs op)
        let va ← expr st ctx a
        let vb ← expr va.st ctx b
        let vs ← wideOp op ty va.vals vb.vals
        pure (va.stmts ++ vb.stmts ++ yield d vs, vb.st, [])
      else do
      check64 ty
      check64 (op.rhsTy ty)
      let va ← expr st ctx a
      let vb ← expr va.st ctx b
      let (a, b, st, ss) ← two va vb
      match divCall op with
      | some f =>
        if isSigned ty then
          -- the magnitudes to the unsigned routine, then the sign of the result (phase L.5)
          let (sc, ls, st) := callTo st f 1 [absE a (sgnMask a), absE b (sgnMask b)]
          pure (ss ++ sc ++ yield d [norm ty (absE (.var ls.head!) (divSign op a b))], st, [])
        else
        let (sc, ls, st) := callTo st f 1 [a, b]
        pure (ss ++ sc ++ yield d (vars ls), st, [])
      | none => pure (ss ++ yield d [← scalarOp op ty a b], st, [])
    | .neg ty a =>
      if wide (.i ty) then do
        let va ← expr st ctx a
        pure (va.stmts ++ yield d (subL (litL 2 0) va.vals), va.st, [])
      else do
      check64 (.i ty)
      let (a, st, ss) ← one (← expr st ctx a)
      pure (ss ++ yield d [norm (.i ty) (.bin .sub (word 0) a)], st, [])
    | .assert _ => pure (yield d [word 0], st, [])
    | .ite c t e => do
      let (c, st, ss) ← cond st ctx c
      let (st', st, ot) ← stmt st ctx own d t
      let (se, st, oe) ← stmt st ctx own d e
      pure (ss ++ [.ite c (seqOf st') (seqOf se)], st, outMerge ot oe)
    | .switch T (inst := _) targs cargs shape _ scrut brs => do
      checkShape st T targs cargs shape 0
      let (tagged, vs) ← adtLayout st.resolve T targs cargs
      let v ← expr st ctx scrut
      let (ss, ls, st) := materialize v.st v.vals
      let (sb, st, out) ← branches st ctx (own.unread ctx scrut.fvs) d tagged vs ls 0 brs
      pure (v.stmts ++ ss ++ sb, st, out.getD [])
    | .loop (α := α) (β := β) (Δ := Δ) p init body => do
      if !(Ty.controlFlow α β).plainB then throw "the types of the loop are not plain"
      let na ← slots st.resolve α
      let nb ← slots st.resolve β
      let la ← layout st.resolve α
      let v ← expr st ctx init
      -- the owned positions of the state (phase L.5d G5): those of the initial state (moved
      -- out of variables the body does not read) which the body gives back owned when it
      -- continues, a fixpoint
      let oi := if init.isMove && α.plainB then moveOut (own.unread ctx (down Δ.length body.fvs)) v.vals else []
      let (ss, stl, st) := materialize v.st v.vals
      let vs ← bindPat st.resolve p stl
      let (cf, st) := fresh st (1 + na + nb)
      let S ← iterOut (fun S => do
          let (_, _, ob) ← stmt st (vs ++ ctx) (Own.bound vs la stl S) (.locals cf) body
          pure (S.filter fun q => outCovers (cfCont ob) [q])) oi (oi.length + 1)
      let (sb, st, ob) ← stmt st (vs ++ ctx) (Own.bound vs la stl S) (.locals cf) body
      if !(outCovers oi S && outCovers (cfCont ob) S) then throw "the owned positions of the loop state"
      let update := sets stl (vars ((cf.drop 1).take na))
      let done := yield d (vars (cf.drop (1 + na))) ++ [.brk]
      let w : L.Stmt := .while (.cmp .eq (word 0) (word 0))
        (seqOf (sb ++ [.ite (.cmp .eq (.var cf.head!) (word 0)) (seqOf update) (seqOf done)]))
      pure (v.stmts ++ ss ++ [w], st, cfBreak na ob)
    | .borrow (α := α) (Δ := Δ) m targs cargs inputs _ _ args p k => do
      -- the element, and the backward function as the container's words then the index
      checkSig st (FunRef.prim (F := F) m.prim) targs cargs inputs (.result α)
      let _ ← layoutsAt (layoutF (maxDepth - 1)) (inputs.map st.resolve)
      let as ← exprs st ctx args
      let (ke, n) ← primArgs as.st targs cargs
      let (sl, ls, st) ← match m, as.vals with
        | .array, [a, i] | .slice, [a, _, i] | .vec, [a, _, i] =>
          let (sl, el, st) := loadWords as.st a i ke
          let (sc, cl, st) := materialize st as.vals
          pure (sl ++ sc, el ++ cl, st)
        | .arraySlice, [a] =>
          -- the slice (the array, its length), the backward function (the array, the start
          -- `0`, the whole array)
          let (sc, cl, st) := materialize as.st [a, word n, a, word 0, word 0]
          pure (sc, cl, st)
        | .arraySubslice, [a, s, e] =>
          -- the sub-slice (from the element `s`, of the length of the range), the backward
          -- function (the array, the start `s`, a sub-slice; the model fails out of the bounds)
          let (sc, cl, st) := materialize as.st [.bin .add a (.bin .mul s (word ke)), .bin .sub e s, a, s, word 1]
          pure (sc, cl, st)
        | _, _ => throw "borrow"
      let vs ← bindPat st.resolve p ls
      -- the continuation gets the owned blocks, the setter that of the array (phase L.5d G3.2)
      let (sk, st, out) ← stmt st (vs ++ ctx) (borrowOwn st.resolve own ctx (down Δ.length k.fvs) m α args vs ls) d k
      pure (as.stmts ++ sl ++ sk, st, out)
  termination_by structural s => s

  /-- The branches of a `switch` on the locals `ls` of the scrutinee, whose layout is
  `(tagged, vs)`, from variant `i` on; the owned positions of their values (none without
  a branch) -/
  def branches {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N}
      (st : St N) (ctx : Ctx) (own : Own) (d : Dest) (tagged : Bool) (vs : List (List Layout))
      (ls : List Nat) (i : Nat) : SBranches N F G σ Γ shape τ → E (List L.Stmt × St N × Option Out)
    | .nil => pure ([], st, none)
    | .cons b bs => do
      let (off, sizes) := variantOffset tagged vs i
      let (sb, st, ob) ← stmt st (fieldLocals ls off sizes ++ ctx) own d b
      if tagged then
        let (rest, st, orest) ← branches st ctx own d tagged vs ls (i + 1) bs
        pure ([.ite (.cmp .eq (.var ls.head!) (word i)) (seqOf sb) (seqOf rest)], st,
          some ((orest.map (outMerge ob)).getD ob))
      else pure (sb, st, some ob)
  termination_by structural brs => brs
end

/-- The context of the parameters of a function: the first locals, the slots of each
parameter in order; and their number -/
def paramCtx (resolve : Ty N → Ty N) (Γ : List (Ty N)) : E (Ctx × Nat × List Layout) := do
  let ls ← mapE (fun τ => do
    if !τ.plainB then throw s!"the parameter type {reprStr τ} is not plain"
    layout resolve τ) Γ
  pure (fieldLocals (List.range (Layout.sizes ls)) 0 (ls.map Layout.size), Layout.sizes ls, ls)

/-- The L function of a compiled body (the instance `name`, whose summary it checks), the
instances it calls, and the owned positions of its result -/
def compileFn (name : String) (resolve : Ty N → Ty N) (resolveC : CArg → CArg) {Γ : List (Ty N)} {τ : Ty N}
    (s : Stmt N F G σ Γ τ) : E (L.FunDecl × List (String × List (Ty N) × List CArg) × Out) := do
  let (ctx, np, ls) ← paramCtx resolve Γ
  -- the consumed parameters, owned (their locals are the words of the arguments)
  let (body, st, out) ← stmt summ { next := np, resolve, resolveC } ctx (consumedPos ls (summ name).consumed) .ret s
  if !outCovers out (summ name).owned then throw "the owned positions of the summary"
  pure ({ nparams := np, nlocals := st.next, body := seqOf body }, st.insts, out)

end

/-! ## The division routines

Binary long divisions on words (`a / b`, `a % b`; a zero divisor is outside the contract:
the model fails). Locals: `0` the dividend, `1` the divisor, `2` the bit, `3` the remainder,
`4` the quotient. -/

def udiv : L.FunDecl := {
  nparams := 2, nlocals := 5,
  body := .seq (.set 2 (word 64)) (.seq (.set 3 (word 0)) (.seq (.set 4 (word 0))
    (.seq (.while (.cmp .ne (.var 2) (word 0))
      (.seq (.set 2 (.bin .sub (.var 2) (word 1)))
      (.seq (.set 3 (.bin .or (.bin .shl (.var 3) (word 1)) (.bin .and (.bin .shr (.var 0) (.var 2)) (word 1))))
      (.seq (.set 4 (.bin .or (.bin .shl (.var 4) (word 1)) (.cmpw .ule (.var 1) (.var 3))))
        (.ite (.cmp .ule (.var 1) (.var 3)) (.set 3 (.bin .sub (.var 3) (.var 1))) .skip)))))
    (.ret [.var 4])))) }

def urem : L.FunDecl := {
  nparams := 2, nlocals := 4,
  body := .seq (.set 2 (word 64)) (.seq (.set 3 (word 0))
    (.seq (.while (.cmp .ne (.var 2) (word 0))
      (.seq (.set 2 (.bin .sub (.var 2) (word 1)))
      (.seq (.set 3 (.bin .or (.bin .shl (.var 3) (word 1)) (.bin .and (.bin .shr (.var 0) (.var 2)) (word 1))))
        (.ite (.cmp .ule (.var 1) (.var 3)) (.set 3 (.bin .sub (.var 3) (.var 1))) .skip))))
    (.ret [.var 3]))) }

/-! ## The crate -/

section
variable {N F G : Type} [TypeNames N] [FunSigs F N] [GlobalSigs G N]
  [Repr N] [Repr F] [Repr G] [DecidableEq N]

/-- The outcome of compiling a crate: the program, the functions not compiled (with the
reason), and the instances which are recursive (outside `crate_correct`, which follows the
order of the call graph; in `crate_correct_rec`, alone or in mutually recursive groups) -/
structure Outcome (N : Type) where
  prog : L.Prog
  failures : List String
  recursive : List String
  /-- The instances compiled (name, base name, arguments), in the order of `prog` -/
  insts : List (String × String × List (Ty N) × List CArg) := []
  /-- The summaries the program was compiled with (phase L.5d G4), the others empty -/
  summaries : List (String × Summ) := []

/-- The block copies of a body (static count) -/
def copiesIn : L.Stmt → Nat
  | .seq s t => copiesIn s + copiesIn t
  | .ite _ s t => copiesIn s + copiesIn t
  | .while _ s => copiesIn s
  | .copy64 .. => 1
  | _ => 0

/-- Compile the functions of a crate: the closed ones, then the instances they reach (a
worklist, as the C printer) -/
partial def compileCrate (fns : List (AnyDeep N F G)) : Outcome N := Id.run do
  let closed := fns.filter fun f => f.nTypes == 0 && f.nConsts == 0
  let mut work : List (String × List (Ty N) × List CArg) := closed.map fun f => (f.name, [], [])
  let mut seen : List String := []
  let mut prog : L.Prog := []
  let mut failures : List String := []
  let mut compiled : List (String × String × List (Ty N) × List CArg) := []
  -- the call graph, by instance name
  let mut edges : List (String × List String) := []
  repeat
    match work with
    | [] => break
    | (base, targs, cargs) :: rest =>
      work := rest
      let name := funName base targs cargs
      if seen.contains name then continue
      seen := name :: seen
      let some f := fns.find? (·.name == base) | continue
      if targs.length != f.nTypes || cargs.length != f.nConsts then
        failures := failures ++ [s!"{name}: wrong number of arguments"]
        continue
      let resolve := subst targs cargs
      let resolveC := substCArg cargs
      match compile f.e with
      | .error u => failures := failures ++ [s!"{name}: not compiled ({reprStr u})"]
      | .ok s =>
        match compileFn (fun _ => {}) name resolve resolveC s with
        | .error m => failures := failures ++ [s!"{name}: not compiled to L ({m})"]
        | .ok (fd, insts, _) =>
          prog := prog ++ [(name, fd)]
          compiled := compiled ++ [(name, base, targs, cargs)]
          edges := edges ++ [(name, insts.map fun (b, ts, cs) => funName b ts cs)]
          work := work ++ insts
  -- the recursive instances: on a cycle of the call graph
  let reach (from_ : String) : List String := Id.run do
    let mut out : List String := []
    let mut stack := (edges.lookup from_).getD []
    while !stack.isEmpty do
      let n := stack.head!
      stack := stack.tail
      if out.contains n then continue
      out := n :: out
      stack := ((edges.lookup n).getD []) ++ stack
    pure out
  let recursive := (edges.map (·.1)).filter fun n => (reach n).contains n
  -- the summaries (phase L.5d G4), callees first: each instance compiled with the summaries of
  -- its callees, the recursive ones empty; its consumed parameters the arrays whose ownership
  -- saves a copy in its body without adding copies to it and its callers together (a caller
  -- which cannot transfer its argument copies it), and the owned positions of its result
  let mut order : List String := []
  let mut visited : List String := []
  for (root, _) in edges do
    let mut stack : List (String × Bool) := [(root, false)]
    while !stack.isEmpty do
      let (n, post) := stack.head!
      stack := stack.tail
      if post then
        order := order ++ [n]
        continue
      if visited.contains n then continue
      visited := n :: visited
      stack := ((edges.lookup n).getD []).map (·, false) ++ (n, true) :: stack
  -- the copies in the body of an instance compiled with the summaries `summ`
  let copiesOf (summ : Summs) (name : String) : Nat := Id.run do
    let some (base, targs, cargs) := compiled.lookup name | pure 0
    let some f := fns.find? (·.name == base) | pure 0
    let .ok s := compile f.e | pure 0
    let .ok (fd, _, _) := compileFn summ name (subst targs cargs) (substCArg cargs) s | pure 0
    pure (copiesIn fd.body)
  let mut table : List (String × Summ) := []
  let mut bodies : List (String × L.FunDecl) := []
  for name in order do
    let some (base, targs, cargs) := compiled.lookup name | continue
    let some f := fns.find? (·.name == base) | continue
    match compile f.e with
    | .error _ => continue
    | .ok s =>
      let resolve := subst targs cargs
      let resolveC := substCArg cargs
      let summAt (sm : Summ) : Summs := fun n => if n == name then sm else (table.lookup n).getD {}
      let summOf (c : List Nat) : Summ :=
        match compileFn (summAt { consumed := c }) name resolve resolveC s with
        | .ok (_, _, out) => { consumed := c, owned := out }
        | .error _ => { consumed := c }
      let callers := (edges.filter fun e => e.1 != name && e.2.contains name).map (·.1)
      -- the copies of the instance and of its callers, with the consumed parameters `c`
      let cost (c : List Nat) : Nat × Nat :=
        let summ := summAt (summOf c)
        (copiesOf summ name, (callers.map (copiesOf summ)).sum)
      let mut kept : List Nat := []
      if !recursive.contains name then
        let cands := match paramCtx resolve f.Γ with
          | .ok (_, _, ls) => consumedArgs ls (List.range ls.length)
          | .error _ => []
        if !cands.isEmpty then
          let (own₀, callers₀) := cost []
          for (i, _, _) in cands do
            let (own₁, callers₁) := cost [i]
            if own₁ < own₀ && own₁ + callers₁ ≤ own₀ + callers₀ then kept := kept ++ [i]
      match compileFn (summAt { consumed := kept }) name resolve resolveC s with
      | .error m => failures := failures ++ [s!"{name}: not compiled to L with the summaries ({m})"]
      | .ok (fd, _, out) =>
        bodies := (name, fd) :: bodies
        if !recursive.contains name then table := (name, { consumed := kept, owned := out }) :: table
  let prog' := prog.map fun (name, fd) => (name, (bodies.lookup name).getD fd)
  pure { prog := prog' ++ [("__udiv64", udiv), ("__urem64", urem), ("__alloc", allocFn)], failures, recursive,
         insts := compiled, summaries := table }

end

end Aeneas.Deep.CompileL

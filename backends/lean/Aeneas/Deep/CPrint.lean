module
public import Aeneas.Deep.Basic
public import Aeneas.Deep.IR
public import Aeneas.Deep.Unchecked
public import Aeneas.Deep.Own
public import Aeneas.Deep.Compile
public import Aeneas.Deep.Blockers
public import Aeneas.Deep.MemOwn
public import Aeneas.Deep.MemLife
@[expose] public section

/-! # The trusted C printer

A function from the IR (`Aeneas.Deep.IR`) to C text. Nothing here is verified: the printer
is the trusted part of the pipeline of `PLAN-compiler.md` (section 7), kept small and
written as plainly as possible so that it can be reviewed, and checked by differential
testing.

**The contract.** The printer renders the *memory* semantics of the IR, `Stmt.execM`
(`Aeneas.Deep.MemExec`), clause for clause: the unchecked semantics `Stmt.execU`
(`Aeneas.Deep.Unchecked`) over a heap of buffers, in which a slice, a vector and a slice
iterator are views of a buffer and the stores through them are in place. On a body which
passes the ownership discipline `Mem.ownFn` (`Aeneas.Deep.MemOwn`), which the printer runs on
every body, the two agree (`Mem.execM_of_execU`, and `Mem.fnM_ok` for a function): when
`s.execU env = some v`, the memory semantics returns a memory value which reads back to `v`,
and the C function returns `v`. The checks of the model (overflow, bounds, assertions,
failures) are not rendered: on a run where the model fails, `execU` is `none` and the C
computes anything. The theorems `Stmt.execU_of_exec` and `Compile.compile_execU` relate this
to the model: a run of the Rust model which returns a value is a run of the C which returns
it, which is what the specifications proven about the model guarantee. Consequently a panic
of the Rust source is a bug the proof excludes, not a way to validate an input: an input
validation returns a value (`Option`, `Result`).

**The memory of the C and the heap of the memory semantics.** The correspondence the printer
is trusted for:

- *Cells.* A cell of the heap is the storage of a C local of array type (a variable of array
  type, a parameter of array type, which the callee holds a copy of, the temporary an array
  which is not a variable is viewed through, the copy of `as_mut_slice`), or the `malloc`ed
  buffer of a vector. A view (`view`, `vec`, `iter`, the setter of a borrow) is a pointer into
  it with a length (and a capacity, an index); a store of the heap is an assignment through
  the pointer; every other memory value is a C value (`val`), copied on assignment.
- *Lifetimes.* The memory semantics frees no cell but the buffer a full vector leaves; a C
  local dies with its block. The printer runs `Mem.lifeFn` (`Aeneas.Deep.MemLife`, not
  proved) on every body: no view of a local leaves the block which declares it (a branch, a
  loop body, the function). The buffers of the vectors are never freed.
- *The types.* The memory semantics holds the elements of an array *by value*: a view there
  would be a snapshot in the model and a pointer in the C. The printer refuses the types
  which hold one there (`noViewIn`: an array or a slice iterator with elements, a global
  holding a slice, a vector or an iterator). A tuple and a `ControlFlow` hold views as they
  are, and so does a
  structure or an enumeration (phase M.5: a structure one of whose fields refers to a cell is
  held with its fields, `MVal.struct`, as the C `struct` holds the pointer). The buffer of a
  vector or of a slice whose elements hold views is a buffer of memory values (phase M.5b,
  `MVal.deep`): it holds the views, as the C buffer holds the pointers, and the discipline
  refuses the operations which the memory semantics does not render on such a buffer (the
  slice iterators). A function is printed, and checked, once per instance: the discipline and
  the memory semantics are those of the body at the instance (phase M.5c, `Mem.TVars`: the
  type parameters which the instance instantiates with a type which holds views), where a
  value at the type of such a parameter is a view like another. With `lift` on a view the
  view itself, every value of a slice, vector or iterator type is then a view in the model,
  as it is in the C.
- *The order.* The memory semantics evaluates the operands of an operation in order, each
  having its value before the stores of the next. C does not order them: a call to the crate
  in an expression is a statement of its own, and an operand is bound to a variable before
  the statements of the operands after it (`hold`).
- *The callees.* The discipline knows a callee by its summary at its instance (the arguments
  it may store into, those its value may refer to; one summary for each choice of the type
  parameters which hold views), computed as a fixpoint of `Mem.ownFn` over the bodies of the
  crate at these instances (`memOracle`); nothing is assumed of a function without an
  accepted body. The
  theorem of a function assumes the contract of its callees (`Mem.CallOK`), which `Mem.fnM_ok`
  proves on their bodies: the induction over the calls of the crate is not a theorem yet.

What else the printer decides, and is trusted for:

- **Types.** Scalars to the `<stdint.h>` types (`usize` to `size_t`, `isize` to
  `ptrdiff_t`, 128-bit scalars to the `__int128` extension); `Bool` to `bool`; `Unit` to
  `unit_t` (a byte); tuples and the ADTs of the closed world to `struct`s (a tag and a
  union of field structs for the types with several variants); `Array α n` to a struct
  holding a C array (so that assignment copies); `Slice α` and `Vec α` to a pointer and a
  length (and a capacity): **views**, updated in place; `ControlFlow` to a tagged union.
  The target is assumed 64-bit (`size_t` is 64 bits). The opaque types of the closed
  world (external types) are defined by the table `externals` given to the printer, or
  refused. Recursive types, strings and closures as values are not supported.
- **Instances.** A generic function is printed once per instance reachable from the
  closed functions (and the requested entries): the type and const-generic parameters
  (`Ty.var i`, `CArg.var i`) are resolved through the environment of the instance, and the
  instance is named after its arguments (`list_nth__u32`). The discipline is checked on the
  generic body, which is what the theorem is about.
- **Calling convention.** A function returns its value (`Ty.value` of its type: the
  value of a `Result τ` function is a `τ`); a `Result Unit` function returns a `unit_t`.
  Globals are nullary functions.
- **Primitives.** The checked `+ - *` are computed in the unsigned type of the width
  and converted back (`ScalarBinop.denoteU`: they wrap, and no signed overflow occurs in
  the C); `/ % << >>` and the negation are C's (undefined where the model fails: a zero
  divisor, `MIN / -1`, a shift by the width or more); the casts are C casts (two's
  complement); `index`/`update`/`push` read, copy the container (arrays) or write in place
  (slices, vectors) with no bounds check; `assert` is not rendered; `fail` (a panic of the
  source) is `abort()`; the iterators over ranges (`Range<T>::next`, `rev`, `Rev::next`,
  `step_by`, `StepBy::next`) compare the bounds and step the start or the end; the slice
  iterators (`iter`, `into_iter`, `Iter::next`) are the slice view and an index; a sub-slice
  (`&s[i..j]`) is the view from the start, of the length of the range (no bounds check).
- **Borrows.** A `borrow` reads the element and records the container and the index; the
  application of the backward function (`appVar`) copies the container (arrays) and stores
  the new element, or stores in place (slices and vectors: `Mem.applyM`). The borrow of a
  whole array as a slice (`as_mut_slice`) is a view of a copy of the array, and its backward
  function is `Array.from_slice` on the array of the borrow: the elements of the slice when
  it has the length of the array.
- **Memory.** Vectors grow with `realloc` (`abort()` when it fails) and are never freed.

The driver (`#deep_c`, `Aeneas.Deep.CDriver`) packages the deep terms of a crate
(`AnyDeep`) and runs `program`, which prints the reachable instances and assembles the
translation unit. -/

namespace Aeneas.Deep.CPrint

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.Compile

instance {N : Type} : Inhabited (Ty N) := ⟨.unit⟩

/-! ## Names -/

/-- A C identifier from the name of a constructor of one of the generated enumerations
(`FunName.foo` → `foo`; the quote of Lean identifiers becomes `_q`) -/
def ctorName {α : Type} [Repr α] (x : α) : String :=
  let s := reprStr x
  let s := (s.splitOn ".").getLastD s
  String.join (s.toList.map fun c => if c == '\'' then "_q" else c.toString)

def mangleU : UScalarTy → String
  | .U8 => "u8" | .U16 => "u16" | .U32 => "u32" | .U64 => "u64" | .U128 => "u128"
  | .Usize => "usize"

def mangleI : IScalarTy → String
  | .I8 => "i8" | .I16 => "i16" | .I32 => "i32" | .I64 => "i64" | .I128 => "i128"
  | .Isize => "isize"

def mangleScalar : ScalarTy → String
  | .u t => mangleU t
  | .i t => mangleI t

def mangleBuiltin : BuiltinTy → String
  | .option => "option" | .vec => "vec" | .range => "range" | .ordering => "ordering"
  | .rev => "rev" | .stepBy => "stepBy" | .sliceIter => "sliceIter"

def mangleCArg : CArg → String
  | .lit n _ => toString n
  | .var i => s!"N{i}"

/-- The C name of a type (and of its `struct`) -/
partial def mangle {N : Type} [Repr N] : Ty N → String
  | .var i => s!"T{i}"
  | .scalar t => mangleScalar t
  | .bool => "bool"
  | .char => "char32"
  | .unit => "unit"
  | .str => "str"
  | .tuple tys => s!"tup{tys.length}_" ++ "_".intercalate (tys.map mangle)
  | .adt T targs cargs =>
    let base := match T with
      | .builtin b => mangleBuiltin b
      | .crate n => ctorName n
    if targs.isEmpty && cargs.isEmpty then base
    else base ++ "__" ++ "_".intercalate (targs.map mangle ++ cargs.map mangleCArg)
  | .array τ n => s!"arr_{mangle τ}_{mangleCArg n}"
  | .slice τ => s!"slice_{mangle τ}"
  | .result τ => s!"res_{mangle τ}"
  | .controlFlow a b => s!"cf_{mangle a}_{mangle b}"
  | .arrow a b => s!"fn_{mangle a}_{mangle b}"

/-- The C name of a function instance -/
def funName {N : Type} [Repr N] (base : String) (targs : List (Ty N)) (cargs : List CArg) :
    String :=
  if targs.isEmpty && cargs.isEmpty then base
  else base ++ "__" ++ "_".intercalate (targs.map mangle ++ cargs.map mangleCArg)

/-! ## Scalars -/

def cNameU : UScalarTy → String
  | .U8 => "uint8_t" | .U16 => "uint16_t" | .U32 => "uint32_t" | .U64 => "uint64_t"
  | .U128 => "u128_t" | .Usize => "size_t"

def cNameI : IScalarTy → String
  | .I8 => "int8_t" | .I16 => "int16_t" | .I32 => "int32_t" | .I64 => "int64_t"
  | .I128 => "i128_t" | .Isize => "ptrdiff_t"

def cNameScalar : ScalarTy → String
  | .u t => cNameU t
  | .i t => cNameI t

/-- The unsigned type of the same width -/
def unsignedOf : ScalarTy → UScalarTy
  | .u t => t
  | .i .I8 => .U8 | .i .I16 => .U16 | .i .I32 => .U32 | .i .I64 => .U64 | .i .I128 => .U128
  | .i .Isize => .Usize

/-- The C expression of the minimum of a signed type -/
def minI : IScalarTy → String
  | .I8 => "INT8_MIN" | .I16 => "INT16_MIN" | .I32 => "INT32_MIN" | .I64 => "INT64_MIN"
  | .I128 => "AENEAS_I128_MIN" | .Isize => "PTRDIFF_MIN"

def uLit (ty : UScalarTy) (n : Nat) : String :=
  match ty with
  | .U128 =>
    if n < 2 ^ 64 then s!"((u128_t)UINT64_C({n}))"
    else s!"((((u128_t)UINT64_C({n / 2 ^ 64})) << 64) | (u128_t)UINT64_C({n % 2 ^ 64}))"
  | .U64 => s!"UINT64_C({n})"
  | .Usize => s!"((size_t)UINT64_C({n}))"
  | t => s!"(({cNameU t}){n})"

def iLit (ty : IScalarTy) (n : Int) : String :=
  if n < 0 && n == IScalar.cMin ty then minI ty
  else
    let m := n.natAbs
    let pos := match ty with
      | .I128 =>
        if m < 2 ^ 64 then s!"((i128_t)INT64_C({m}))"
        else s!"((i128_t)((((u128_t)UINT64_C({m / 2 ^ 64})) << 64) | (u128_t)UINT64_C({m % 2 ^ 64})))"
      | .I64 => s!"INT64_C({m})"
      | .Isize => s!"((ptrdiff_t)INT64_C({m}))"
      | t => s!"(({cNameI t}){m})"
    if n < 0 then s!"(-{pos})" else pos

/-- The prelude of every translation unit -/
def prelude : String := "\
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

typedef uint8_t unit_t;
typedef unsigned __int128 u128_t;
typedef __int128 i128_t;
#define AENEAS_I128_MIN (-(i128_t)(((u128_t)1 << 127) - 1) - 1)
"

/-! ## Type descriptors -/

def isUnit {N : Type} : Ty N → Bool
  | .unit => true
  | _ => false

/-- The types C compares with `==` -/
def isComparable {N : Type} : Ty N → Bool
  | .scalar _ | .bool | .char => true
  | _ => false

/-! ## The printing monad -/

/-- What a closure variable stands for: the backward function of a borrow -/
structure BorrowInfo where
  kind : MutIndex
  /-- The C variable holding the container at the borrow -/
  cont : String
  /-- The C variable holding the index (an element borrow), the C expression of the start of
  the range (the elements of a range) -/
  idx : String := ""
  /-- The C type of the container -/
  contTy : String
  /-- For the borrow of a whole array as a slice, or of a range of it: the length, the C types
  of the elements and of the slice -/
  len : String := ""
  elemTy : String := ""
  sliceTy : String := ""

structure VarInfo where
  name : String
  borrow : Option BorrowInfo := none

/-- The naming context: one entry per variable of `Γ`, innermost first -/
structure Ctx where
  vars : List VarInfo := []

def Ctx.extend (ctx : Ctx) (vs : List VarInfo) : Ctx := { vars := vs ++ ctx.vars }

/-- A function instance: the base name and the arguments -/
structure Instance (N : Type) where
  base : String
  targs : List (Ty N)
  cargs : List CArg

structure PState (N : Type) where
  fresh : Nat := 0
  /-- The instance being printed: the interpretation of `Ty.var i` and `CArg.var i` -/
  tenv : List (Ty N) := []
  cenv : List CArg := []
  /-- The C definitions of the opaque types (by C name) -/
  externals : List (String × String) := []
  /-- The type definitions needed so far, in dependency order (C name, definition) -/
  types : Array (String × String) := #[]
  /-- The names of the types defined so far, and of those being defined -/
  defined : List String := []
  inProgress : List String := []
  /-- The prototypes of the callees (C name, prototype) -/
  protos : Array (String × String) := #[]
  /-- The instances of the functions of the crate called by the body -/
  instances : Array (Instance N) := #[]
  /-- The lines of the body being printed -/
  lines : Array String := #[]
  indent : Nat := 1

abbrev M (N : Type) := StateT (PState N) (Except String)

section
variable {N : Type}

def fresh (base : String) : M N String :=
  modifyGet fun s => (s!"{base}{s.fresh}", { s with fresh := s.fresh + 1 })

def emit (l : String) : M N Unit :=
  modify fun s => { s with lines := s.lines.push ("".pushn ' ' (2 * s.indent) ++ l) }

def indented {α : Type} (x : M N α) : M N α := do
  modify fun s => { s with indent := s.indent + 1 }
  let r ← x
  modify fun s => { s with indent := s.indent - 1 }
  pure r

/-- Run `x`, returning the lines it emits instead of emitting them -/
def capture {α : Type} (x : M N α) : M N (Array String × α) := do
  let saved := (← get).lines
  modify fun s => { s with lines := #[] }
  let r ← x
  let ls := (← get).lines
  modify fun s => { s with lines := saved }
  pure (ls, r)

def replay (ls : Array String) : M N Unit :=
  modify fun s => { s with lines := s.lines ++ ls }

/-- A descriptor at the instance being printed -/
def resolve (t : Ty N) : M N (Ty N) := do
  let s ← get
  pure (subst s.tenv s.cenv t)

def resolveCArg (c : CArg) : M N CArg := do
  pure (substCArg (← get).cenv c)

end

/-- Is this C expression a plain identifier (safe to duplicate)? -/
def isIdent (e : String) : Bool :=
  !e.isEmpty && e.all fun c => c.isAlphanum || c == '_'

/-! ## Types -/

section
variable {N : Type} [TypeNames N] [Repr N]

/-- May a value of this type hold a view (a slice, a vector, a slice iterator; a closure, a
type parameter)? `fuel` bounds the nesting of the structures: a type too deep is taken to
hold one. -/
partial def holdsView (t : Ty N) (fuel : Nat := 32) : M N Bool := do
  match ← resolve t with
  | .slice _ | .arrow _ _ | .var _ => pure true
  | .adt (.builtin .vec) _ _ | .adt (.builtin .sliceIter) _ _ => pure true
  | .tuple tys => tys.anyM (holdsView · fuel)
  | .array τ _ => holdsView τ fuel
  | .controlFlow a b => do pure ((← holdsView a fuel) || (← holdsView b fuel))
  | .result τ => holdsView τ fuel
  | .adt T targs cargs =>
    if fuel = 0 then pure true
    else (TypeRef.variants T).anyM (·.anyM fun f => holdsView (subst targs cargs f) (fuel - 1))
  | _ => pure false

/-- The types the memory model (`Aeneas/Deep/Mem.lean`) holds by value must hold no view: a
view in an element of an array would be a value of the model there (a snapshot), and a
pointer in the C -/
def noViewIn (what : String) (t : Ty N) : M N Unit := do
  if ← holdsView t then
    throw s!"{what} holding a view (a slice, a vector, an iterator) is not supported"

mutual
  /-- The C type of a descriptor (resolved at the instance); the struct types are defined
  on demand -/
  partial def cType (t : Ty N) : M N String := do
    match ← resolve t with
    | .scalar s => pure (cNameScalar s)
    | .bool => pure "bool"
    | .unit => pure "unit_t"
    | .char => pure "uint32_t"
    | .var i => throw s!"unresolved type variable T{i}"
    | .str => throw "strings are not supported"
    | .result _ => throw "a Result as a value is not supported"
    | .arrow _ _ => throw "a closure as a value is not supported"
    | t => do needType t; pure (mangle t)

  /-- Define the struct of a (resolved) composite type, after the types of its
  components -/
  partial def needType (t : Ty N) : M N Unit := do
    let m := mangle t
    if (← get).defined.contains m then return
    if (← get).inProgress.contains m then throw s!"recursive type {m} is not supported"
    modify fun s => { s with inProgress := m :: s.inProgress }
    let body ← match t with
      | .tuple tys => do pure s!"struct {m} \{ {← fields tys} };"
      | .adt T targs cargs =>
        match T with
        | .builtin .vec => do
          -- (the elements may hold views: a buffer of memory values, phase M.5b)
          let e ← cType (targs.getD 0 .unit)
          pure s!"struct {m} \{ {e} *ptr; size_t len; size_t cap; };"
        | _ => do
          let variants := (TypeRef.variants T).map (·.map (subst targs cargs))
          -- a slice iterator is a view of elements held by value
          match T with
          | .builtin .sliceIter => noViewIn "a slice iterator on elements" (targs.getD 0 .unit)
          | _ => pure ()
          let body ← match variants with
          | [] =>
            match (← get).externals.lookup m with
            | some d => pure d
            | none => throw s!"opaque type {m} is not supported (no external definition)"
          | [fs] => do pure s!"struct {m} \{ {← fields fs} };"
          | _ => do
            let mut vs := #[]
            for h : i in [0:variants.length] do
              vs := vs.push s!"struct \{ {← fields variants[i]} } v{i};"
            pure s!"struct {m} \{ uint32_t tag; union \{ {" ".intercalate vs.toList} } u; };"
          -- (a structure holds the views of its fields as they are: `Mem.MVal.struct`)
          pure body
      | .array τ n => do
        let e ← cType τ
        noViewIn "an array of elements" τ
        match n with
        | .lit k _ => pure s!"struct {m} \{ {e} data[{max k 1}]; };"
        | .var i => throw s!"unresolved const-generic variable N{i}"
      | .slice τ => do
        let e ← cType τ
        pure s!"struct {m} \{ {e} *ptr; size_t len; };"
      | .controlFlow a b => do
        let a ← cType a
        let b ← cType b
        pure s!"struct {m} \{ uint32_t tag; union \{ {a} cont; {b} done; } u; };"
      | _ => throw s!"unexpected type {m}"
    modify fun s => { s with
      inProgress := s.inProgress.erase m, defined := m :: s.defined,
      types := s.types.push (m, s!"typedef struct {m} {m};\n{body}") }

  /-- The members `f0 …` of a struct (a dummy member for an empty one) -/
  partial def fields (tys : List (Ty N)) : M N String := do
    if tys.isEmpty then return "unit_t _dummy;"
    let mut out := #[]
    for h : i in [0:tys.length] do
      out := out.push s!"{← cType tys[i]} f{i};"
    pure (" ".intercalate out.toList)
end

end

/-! ## Expressions and statements -/

section
variable {N F G : Type} [TypeNames N] [FunSigs F N] [GlobalNames G N] {σ : TyEnv}
  [Repr N] [Repr F] [Repr G]

/-- The prototype of a function instance (registered for the translation unit): the
function returns its value (`Ty.value`) -/
def protoOf (name : String) (inputs : List (Ty N)) (output : Ty N) : M N String := do
  let mut ps := #[]
  for h : i in [0:inputs.length] do
    ps := ps.push s!"{← cType inputs[i]} p{i}"
  pure s!"{← cType output.value} {name}({if ps.isEmpty then "void" else ", ".intercalate ps.toList});"

def needProto (name : String) (inputs : List (Ty N)) (output : Ty N) : M N Unit := do
  if (← get).protos.any (·.1 == name) then return
  let p ← protoOf name inputs output
  modify fun s => { s with protos := s.protos.push (name, p) }

/-- Record an instance of a function of the crate for the worklist of `program` -/
def needInstance (base : String) (targs : List (Ty N)) (cargs : List CArg) : M N Unit := do
  let name := funName base targs cargs
  unless (← get).instances.any (fun i => funName i.base i.targs i.cargs == name) do
    modify fun s => { s with instances := s.instances.push ⟨base, targs, cargs⟩ }

/-- The C name of a function of the crate at an instance, with its prototype. The
signature comes from the call node (the instantiated `inputs` and `output`), not from
the `FunSigs` table: the printer never evaluates the tables of the crate, whose
implementations may be noncomputable. -/
def crateFun (f : F) (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N))
    (output : Ty N) : M N String := do
  let targs ← targs.mapM resolve
  let cargs ← cargs.mapM resolveCArg
  let base := ctorName f
  needProto (funName base targs cargs) inputs output
  needInstance base targs cargs
  pure (funName base targs cargs)

def crateGlobal (g : G) (targs : List (Ty N)) (cargs : List CArg) (τ : Ty N) : M N String := do
  -- the value of a global is a value of the model
  noViewIn "a global" τ
  let targs ← targs.mapM resolve
  let cargs ← cargs.mapM resolveCArg
  let base := ctorName g
  needProto (funName base targs cargs) [] τ
  needInstance base targs cargs
  pure (funName base targs cargs)

/-- Bind a C expression to a fresh variable unless it is an identifier -/
def atom (ty : Ty N) (e : String) : M N String := do
  if isIdent e then pure e
  else
    let x ← fresh "a"
    emit s!"{← cType ty} {x} = {e};"
    pure x

/-- A literal: its C expression is a constant -/
def isLit {Γ : List (Ty N)} {τ : Ty N} : IExpr N F G σ Γ τ → Bool
  | .uscalarLit .. | .iscalarLit .. | .boolLit _ | .unitLit => true
  | _ => false

/-- The value `e` of an operand, kept while the statements `later` of the operands after it
run (the model evaluates the operands in order, `IExprs.evalMs`: an operand has its value
before the stores of the next ones). Bound to a variable before them, unless it is a constant,
or a variable which is not an array: the variables of the C are assigned once, but the storage
of an array variable is stored into through the views of it. -/
def hold (ty : Ty N) (lit : Bool) (e : String) (later : Array String) : M N String := do
  if later.isEmpty || lit then pure e
  else
    let isArr := match ← resolve ty with
      | .array _ _ => true
      | _ => false
    if isIdent e && !isArr then pure e
    else
      let x ← fresh "a"
      emit s!"{← cType ty} {x} = {e};"
      pure x

def lookup (ctx : Ctx) {Γ : List (Ty N)} {τ : Ty N} (v : Var N Γ τ) : M N VarInfo :=
  match ctx.vars[v.toNat]? with
  | some i => pure i
  | none => throw "unbound variable"

/-- The element type of a container -/
def elemOf (t : Ty N) : M N (Ty N) := do
  match ← resolve t with
  | .array e _ | .slice e | .adt (.builtin .vec) [e] [] => pure e
  | _ => throw "not a container"

/-- The element type of a slice iterator -/
def iterElemOf (t : Ty N) : M N (Ty N) := do
  match ← resolve t with
  | .adt (.builtin .sliceIter) [e] [] => pure e
  | _ => throw "not a slice iterator"

/-- The C expression of the length of a container held in `c` -/
def lenOf (t : Ty N) (c : String) : M N String := do
  match ← resolve t with
  | .array _ (.lit n _) => pure (toString n)
  | .array _ (.var i) => throw s!"unresolved const-generic variable N{i}"
  | .slice _ | .adt (.builtin .vec) _ _ => pure s!"{c}.len"
  | _ => throw "not a container"

/-- The member holding the elements of a container -/
def dataOf (t : Ty N) : M N String := do
  match ← resolve t with
  | .array _ _ => pure "data"
  | _ => pure "ptr"

/-- The destination of the value of a statement -/
inductive Dest where
  /-- The result of the function -/
  | ret
  /-- The declaration of the variable `x`, of C type `ty`, initialised with the value -/
  | declare (ty : String) (x : String)
  | assign (x : String)
  | discard

def yield (d : Dest) (v : String) : M N Unit :=
  match d with
  | .ret => emit s!"return {v};"
  | .declare ty x => emit s!"{ty} {x} = {v};"
  | .assign x => emit s!"{x} = {v};"
  | .discard => pure ()

/-- Before a statement which yields in several blocks (`if`, `switch`, `loop`): a
declaration is emitted first, and the blocks assign -/
def Dest.settle (d : Dest) : M N Dest := do
  match d with
  | .declare ty x => do emit s!"{ty} {x};"; pure (.assign x)
  | d => pure d

/-- The unchecked scalar operations (`ScalarBinop.denoteU`): `+ - *` wrap, computed in the
unsigned type of the width so that no signed overflow occurs in the C; `/ % << >>` are
C's (undefined where the model fails) -/
def uncheckedOp (op : ScalarBinop) (ty : ScalarTy) (a b : String) : String :=
  let T := cNameScalar ty
  let U := cNameU (unsignedOf ty)
  match op with
  | .add => s!"(({T})(({U}){a} + ({U}){b}))"
  | .sub => s!"(({T})(({U}){a} - ({U}){b}))"
  | .mul => s!"(({T})(({U}){a} * ({U}){b}))"
  | .div => s!"({a} / {b})"
  | .rem => s!"({a} % {b})"
  | .shl _ => s!"(({T})(({U}){a} << {b}))"
  | .shr _ => s!"({a} >> {b})"

mutual
  /-- The C expression of a pure expression; the statements it needs are emitted first -/
  partial def expr {Γ : List (Ty N)} {τ : Ty N} (ctx : Ctx) : IExpr N F G σ Γ τ → M N String
    | .var v => do
      let i ← lookup ctx v
      if i.borrow.isSome then throw "a closure used as a value"
      pure i.name
    | .appVar f a => do
      let i ← lookup ctx f
      let some b := i.borrow | throw "application of a variable which is not a borrow"
      let x ← expr ctx a
      let r ← fresh "r"
      emit s!"{b.contTy} {r} = {b.cont};"
      match b.kind with
      | .arraySlice =>
        -- `Array.from_slice a s`: the elements of the slice when it has the length of the
        -- array, the array `a` of the borrow otherwise
        let xs ← fresh "s"
        emit s!"{b.sliceTy} {xs} = {x};"
        emit s!"if ({xs}.len == {b.len}) memmove({r}.data, {xs}.ptr, {b.len} * sizeof({b.elemTy}));"
      | .arraySubslice =>
        -- the backward function of `&mut a[i..j]` (`List.setSlice!`): the elements of the
        -- slice written from the start of the range, as many as the array holds from there
        let xs ← fresh "s"
        emit s!"{b.sliceTy} {xs} = {x};"
        emit s!"\{ size_t ae_k = {b.len} - {b.idx}; if ({xs}.len < ae_k) ae_k = {xs}.len; memmove({r}.data + {b.idx}, {xs}.ptr, ae_k * sizeof({b.elemTy})); }"
      | _ => emit s!"{r}.{if b.kind == .array then "data" else "ptr"}[{b.idx}] = {x};"
      pure r
    | .uscalarLit ty n _ => pure (uLit ty n)
    | .iscalarLit ty n _ => pure (iLit ty n)
    | .boolLit b => pure (if b then "true" else "false")
    | .unitLit => pure "((unit_t)0)"
    | .scalarBitop op ty a b => do
      let (a, b) ← expr2 ctx a b
      match op with
      -- the wrapping arithmetic, as the unchecked one
      | .wadd => pure (uncheckedOp .add ty a b)
      | .wsub => pure (uncheckedOp .sub ty a b)
      | .wmul => pure (uncheckedOp .mul ty a b)
      | _ =>
        let sym := match op with | .and => "&" | .or => "|" | _ => "^"
        pure s!"(({cNameScalar ty})({a} {sym} {b}))"
    | .bitNot ty a => do pure s!"(({cNameScalar ty})(~{← expr ctx a}))"
    | .cast _ tgt a => do pure s!"(({cNameScalar tgt}){← expr ctx a})"
    | .castFromBool tgt a => do pure s!"(({cNameScalar tgt})({← expr ctx a} ? 1 : 0))"
    | .boolBinop op a b => do
      let (a, b) ← expr2 ctx a b
      pure (match op with
        | .and => s!"({a} && {b})"
        | .or => s!"({a} || {b})"
        | .xor => s!"({a} != {b})")
    | .boolNot a => do pure s!"(!{← expr ctx a})"
    | .bne (α := α) (inst := _) a b => do
      unless isComparable (← resolve α) do throw "`!=` on a non-scalar type"
      let (a, b) ← expr2 ctx a b
      pure s!"({a} != {b})"
    | .decide c => cond ctx c
    | .ite (τ := τ) c t e => do
      let c ← cond ctx c
      let (lt, t) ← indented (capture (expr ctx t))
      let (le, e) ← indented (capture (expr ctx e))
      if lt.isEmpty && le.isEmpty then pure s!"({c} ? {t} : {e})"
      else
        let r ← fresh "r"
        emit s!"{← cType τ} {r};"
        emit s!"if ({c}) \{"
        replay lt
        emit s!"  {r} = {t};"
        emit "} else {"
        replay le
        emit s!"  {r} = {e};"
        emit "}"
        pure r
    | .tuple (tys := tys) es => do
      let ty ← cType (.tuple tys)
      let as ← exprs ctx es
      pure s!"(({ty})\{ {if as.isEmpty then "0" else ", ".intercalate as} })"
    | .array τ n h es => do
      let ty ← cType (.array τ (.lit n h))
      let as ← exprs ctx es
      pure s!"(({ty})\{ \{ {if as.isEmpty then "0" else ", ".intercalate as} } })"
    | .ctor T v (elim := _) (inst := _) targs cargs _ _ args => do
      let ty ← cType (.adt T targs cargs)
      let as ← exprs ctx args
      if (TypeRef.variants T).length == 1 then
        pure s!"(({ty})\{ {if as.isEmpty then "0" else ", ".intercalate as} })"
      else if as.isEmpty then pure s!"(({ty})\{ .tag = {v} })"
      else pure s!"(({ty})\{ .tag = {v}, .u.v{v} = \{ {", ".intercalate as} } })"
    | .proj _ f (elim := _) (inst := _) _ _ _ _ e => do pure s!"({← expr ctx e}).f{f}"
    | .global g targs cargs τ _ => do pure s!"{← crateGlobal g targs cargs τ}()"
    | .call f targs cargs inputs output _ _ args => do
      let as ← exprs ctx args
      match f with
      | .crate fn => do
        -- a statement of its own: C does not order the calls of an expression
        let name ← crateFun fn targs cargs inputs output
        let x ← fresh "a"
        emit s!"{← cType output} {x} = {name}({", ".intercalate as});"
        pure x
      | .prim p => purePrim p inputs output as
    | .continue_ α β e => do
      let ty ← cType (.controlFlow α β)
      pure s!"(({ty})\{ .tag = 0, .u.cont = {← expr ctx e} })"
    | .break_ α β e => do
      let ty ← cType (.controlFlow α β)
      pure s!"(({ty})\{ .tag = 1, .u.done = {← expr ctx e} })"

  /-- The C expressions of the operands of an operation, evaluated in order: an operand is
  held (`hold`) while the statements of the next ones run -/
  partial def exprs {Γ : List (Ty N)} {tys : List (Ty N)} (ctx : Ctx) :
      IExprs N F G σ Γ tys → M N (List String)
    | .nil => pure []
    | .cons (τ := τ) e es => do
      let v ← expr ctx e
      let (later, vs) ← capture (exprs ctx es)
      let v ← hold τ (isLit e) v later
      replay later
      pure (v :: vs)

  /-- Two operands, in order -/
  partial def expr2 {Γ : List (Ty N)} {α β : Ty N} (ctx : Ctx) (a : IExpr N F G σ Γ α)
      (b : IExpr N F G σ Γ β) : M N (String × String) := do
    let va ← expr ctx a
    let (later, vb) ← capture (expr ctx b)
    let va ← hold α (isLit a) va later
    replay later
    pure (va, vb)

  partial def cond {Γ : List (Ty N)} (ctx : Ctx) : ICond N F G σ Γ → M N String
    | .bool b => expr ctx b
    | .not c => do pure s!"(!{← cond ctx c})"
    | .eq (α := α) (inst := _) a b => do
      unless isComparable (← resolve α) do throw "`==` on a non-scalar type"
      let (a, b) ← expr2 ctx a b
      pure s!"({a} == {b})"
    | .lt (α := α) (ord := _) (inst := _) a b => do
      unless isComparable (← resolve α) do throw "`<` on a non-scalar type"
      let (a, b) ← expr2 ctx a b
      pure s!"({a} < {b})"
    | .le (α := α) (ord := _) (inst := _) a b => do
      unless isComparable (← resolve α) do throw "`<=` on a non-scalar type"
      let (a, b) ← expr2 ctx a b
      pure s!"({a} <= {b})"
    | .gt (α := α) (ord := _) (inst := _) a b => do
      unless isComparable (← resolve α) do throw "`>` on a non-scalar type"
      let (a, b) ← expr2 ctx a b
      pure s!"({a} > {b})"
    | .ge (α := α) (ord := _) (inst := _) a b => do
      unless isComparable (← resolve α) do throw "`>=` on a non-scalar type"
      let (a, b) ← expr2 ctx a b
      pure s!"({a} >= {b})"

  /-- The pure primitives -/
  partial def purePrim (p : Prim) (inputs : List (Ty N)) (output : Ty N) (as : List String) :
      M N String := do
    match p, as with
    | .arrayRepeat, [x] => do
      let ty ← cType output
      let n ← lenOf output ""
      let r ← fresh "r"
      emit s!"{ty} {r};"
      emit s!"for (size_t k = 0; k < {n}; k++) {r}.data[k] = {x};"
      pure r
    | .arrayToSlice, [a] => do
      let arrTy := inputs.getD 0 .unit
      let a ← atom arrTy a
      let ty ← cType output
      let n ← lenOf arrTy a
      pure s!"(({ty})\{ {a}.data, {n} })"
    | .sliceLen, [s] => pure s!"({s}).len"
    | .vecLen, [v] => pure s!"({v}).len"
    | .vecNew, [] => do pure s!"(({← cType output})\{ NULL, 0, 0 })"
    | .cmp _, [a, b] => do
      -- `Ordering`: `lt`, `eq`, `gt` are the variants 0, 1, 2
      let ty ← cType output
      pure s!"(({ty})\{ .tag = (({a} < {b}) ? 0 : (({a} == {b}) ? 1 : 2)) })"
    | .toLeBytes ty, [x] => do
      -- the bytes, the least significant first
      let x ← atom (inputs.getD 0 .unit) x
      let r ← fresh "r"
      emit s!"{← cType output} {r};"
      emit s!"for (size_t k = 0; k < {bytesOf ty}; k++) {r}.data[k] = (uint8_t)({x} >> (8 * k));"
      pure r
    | .fromLeBytes ty, [a] => do
      -- the bytes, from the most significant
      let a ← atom (inputs.getD 0 .unit) a
      let T ← cType output
      let r ← fresh "r"
      emit s!"{T} {r} = 0;"
      emit s!"for (size_t k = {bytesOf ty}; k-- > 0; ) {r} = ({T})(({r} << 8) | {a}.data[k]);"
      pure r
    | _, _ => throw s!"the primitive {reprStr p} is not a pure expression"
end

/-- The primitives in `Result`, unchecked (`Prim.def` through `Option.ofResult` in
`Stmt.execU`): their value where the model does not fail -/
def fallPrim (d : Dest) (p : Prim) (inputs : List (Ty N)) (τ : Ty N) (as : List String) :
    M N Unit := do
  match p, as, inputs with
  | .lift, [x], _ => yield d x
  | .arrayIndex, [c, i], [ct, _] | .sliceIndex, [c, i], [ct, _] | .vecIndex, [c, i], [ct, _] => do
    let c ← atom ct c
    yield d s!"{c}.{← dataOf ct}[{i}]"
  | .arrayUpdate, [c, i, x], [ct, _, _] | .sliceUpdate, [c, i, x], [ct, _, _] => do
    let r ← fresh "r"
    emit s!"{← cType ct} {r} = {c};"
    emit s!"{r}.{← dataOf ct}[{i}] = {x};"
    yield d r
  | .vecPush, [v, x], [vt, et] => do
    let r ← fresh "r"
    emit s!"{← cType vt} {r} = {v};"
    emit s!"if ({r}.len == {r}.cap) \{ size_t ncap = {r}.cap ? 2 * {r}.cap : 8; void *np = realloc({r}.ptr, ncap * sizeof({← cType et})); if (!np) abort(); {r}.ptr = np; {r}.cap = ncap; }"
    emit s!"{r}.ptr[{r}.len++] = {x};"
    yield d r
  | .rangeNext ty, [r], [rt] => do
    -- `Range<T>::next`: the start if it is below the end, stepping the start (the model only
    -- fails on a `Step` invariant, impossible for the unsigned types)
    let r ← atom rt r
    let rangeTy ← cType rt
    let outTy ← cType τ
    let optTy ← cType (.adt (.builtin .option) [.scalar (.u ty)] [] : Ty N)
    let res ← fresh "r"
    emit s!"{outTy} {res};"
    emit s!"if ({r}.f0 < {r}.f1) \{ {res} = (({outTy})\{ (({optTy})\{ .tag = 1, .u.v1 = \{ {r}.f0 } }), (({rangeTy})\{ {r}.f0 + 1, {r}.f1 }) }); }"
    emit s!"else \{ {res} = (({outTy})\{ (({optTy})\{ .tag = 0 }), {r} }); }"
    yield d res
  | .divCeil ty, [a, b], [at_, bt] => do
    -- `div_ceil`: the quotient, plus one if the remainder is not zero (the model fails on a
    -- zero divisor)
    let a ← atom at_ a
    let b ← atom bt b
    yield d s!"(({← cType (.scalar (.u ty) : Ty N)})(({a} / {b}) + (({a} % {b}) != 0)))"
  | .rangeRevUsize, [r], _ => do
    -- `Iterator::rev`: `Rev { iter: r }` (the model never fails)
    yield d s!"(({← cType τ})\{ {r} })"
  | .revRangeNextUsize, [rv], [rt] => do
    -- `Rev<Range<usize>>::next`: `next_back` of the range, the end stepped down
    let rv ← atom rt rv
    let revTy ← cType rt
    let rangeTy ← cType (.adt (.builtin .range) [.scalar (.u .Usize)] [] : Ty N)
    let outTy ← cType τ
    let optTy ← cType (.adt (.builtin .option) [.scalar (.u .Usize)] [] : Ty N)
    let res ← fresh "r"
    emit s!"{outTy} {res};"
    emit s!"if ({rv}.f0.f0 < {rv}.f0.f1) \{ size_t ae_e = {rv}.f0.f1 - 1; {res} = (({outTy})\{ (({optTy})\{ .tag = 1, .u.v1 = \{ ae_e } }), (({revTy})\{ (({rangeTy})\{ {rv}.f0.f0, ae_e }) }) }); }"
    emit s!"else \{ {res} = (({outTy})\{ (({optTy})\{ .tag = 0 }), {rv} }); }"
    yield d res
  | .rangeStepByUsize, [r, n], _ => do
    -- `Iterator::step_by`: `StepBy { iter: r, step }` (the model panics on a zero step)
    yield d s!"(({← cType τ})\{ {r}, {n} })"
  | .stepByRangeNextUsize, [sb], [st] => do
    -- `StepBy<Range<usize>>::next`: the start, then the start advanced by the step
    -- (bounded by the end, as the repeated `next` of the model)
    let sb ← atom st sb
    let sbTy ← cType st
    let rangeTy ← cType (.adt (.builtin .range) [.scalar (.u .Usize)] [] : Ty N)
    let outTy ← cType τ
    let optTy ← cType (.adt (.builtin .option) [.scalar (.u .Usize)] [] : Ty N)
    let res ← fresh "r"
    emit s!"{outTy} {res};"
    emit s!"if ({sb}.f0.f0 < {sb}.f0.f1) \{ size_t ae_s = {sb}.f0.f0; size_t ae_e = {sb}.f0.f1; size_t ae_n = ({sb}.f1 >= ae_e - ae_s) ? ae_e : ae_s + {sb}.f1; {res} = (({outTy})\{ (({optTy})\{ .tag = 1, .u.v1 = \{ ae_s } }), (({sbTy})\{ (({rangeTy})\{ ae_n, ae_e }), {sb}.f1 }) }); }"
    emit s!"else \{ {res} = (({outTy})\{ (({optTy})\{ .tag = 0 }), {sb} }); }"
    yield d res
  | .sliceIter, [s], _ | .sliceIntoIter, [s], _ => do
    -- `[T]::iter` / `into_iter` on a slice: the slice and the index `0`
    yield d s!"(({← cType τ})\{ {s}, 0 })"
  | .arrayIntoIter, [a], [at_] => do
    -- `into_iter` on an array: the array viewed as a slice, and the index `0`
    let a ← atom at_ a
    let n ← lenOf at_ a
    let sliceTy ← cType (.slice (← elemOf at_))
    yield d s!"(({← cType τ})\{ (({sliceTy})\{ {a}.data, {n} }), 0 })"
  | .sliceIterNext, [it], [itTy] => do
    -- `Iter<T>::next`: the element at the index if below the length, the index stepped
    let it ← atom itTy it
    let iterTy ← cType itTy
    let outTy ← cType τ
    let optTy ← cType (.adt (.builtin .option) [← iterElemOf itTy] [] : Ty N)
    let res ← fresh "r"
    emit s!"{outTy} {res};"
    emit s!"if ({it}.f1 < {it}.f0.len) \{ {res} = (({outTy})\{ (({optTy})\{ .tag = 1, .u.v1 = \{ {it}.f0.ptr[{it}.f1] } }), (({iterTy})\{ {it}.f0, {it}.f1 + 1 }) }); }"
    emit s!"else \{ {res} = (({outTy})\{ (({optTy})\{ .tag = 0 }), {it} }); }"
    yield d res
  | .sliceIndexRange, [s, r], [st, rt] => do
    -- `&s[start..end]`: the view from the start, of the length of the range
    let s ← atom st s
    let r ← atom rt r
    yield d s!"(({← cType st})\{ {s}.ptr + {r}.f0, {r}.f1 - {r}.f0 })"
  | .arrayIndexMut, _, _ | .sliceIndexMut, _, _ | .vecIndexMut, _, _ =>
    throw "an `index_mut` primitive outside a borrow"
  | _, _, _ => throw s!"the primitive {reprStr p} is not a statement (type {reprStr τ})"

mutual
  /-- Bind the variables of a pattern to the components of the C value `v` -/
  partial def bindPat : {α : Ty N} → {Δ : List (Ty N)} → Pat N α Δ → String → M N (List VarInfo)
    | α, _, .var, v => do
      let x ← fresh "x"
      emit s!"{← cType α} {x} = {v};"
      pure [{ name := x }]
    | _, _, .ignore, _ => pure []
    | _, _, .tuple ps, v => bindPats ps v 0

  partial def bindPats : {tys : List (Ty N)} → {Δ : List (Ty N)} →
      Pats N tys Δ → String → Nat → M N (List VarInfo)
    | _, _, .nil, _, _ => pure []
    | _, _, .cons p ps, v, i => do
      let a ← bindPat p s!"{v}.f{i}"
      let b ← bindPats ps v (i + 1)
      pure (a ++ b)
end

/-- Bind the fields of a variant (`pre.f0 …`) to fresh variables -/
def bindFields (tys : List (Ty N)) (pre : String) : M N (List VarInfo) := do
  let mut out := []
  for h : i in [0:tys.length] do
    let x ← fresh "x"
    emit s!"{← cType tys[i]} {x} = {pre}.f{i};"
    out := out ++ [{ name := x }]
  pure out

/-- `some true` for `.var`, `some false` for `.ignore`, `none` for a tuple pattern -/
def patIsVar : {α : Ty N} → {Δ : List (Ty N)} → Pat N α Δ → Option Bool
  | _, _, .var => some true
  | _, _, .ignore => some false
  | _, _, .tuple _ => none

/-- Bind the pattern of a borrow: the element to `x`, the backward function to its
borrow information -/
def bindBorrowPat : {α : Ty N} → {Δ : List (Ty N)} → Pat N α Δ → String → BorrowInfo →
    M N (List VarInfo)
  | _, _, .tuple (.cons px (.cons pb .nil)), x, b => do
    let vs ← bindPat px x
    match patIsVar pb with
    | some true => pure (vs ++ [{ name := "<closure>", borrow := some b }])
    | some false => pure vs
    | none => throw "unexpected pattern for the backward function of a borrow"
  | _, _, .ignore, _, _ => pure []
  | _, _, _, _, _ => throw "unexpected pattern for a borrow"

mutual
  /-- Print a statement, its value going to `d` (`Stmt.execM`, clause for clause) -/
  partial def stmt {Γ : List (Ty N)} {τ : Ty N} (ctx : Ctx) (d : Dest) :
      Stmt N F G σ Γ τ → M N Unit
    | .pure e => do yield d (← expr ctx e)
    | .ret e => do yield d (← expr ctx e)
    -- a failure of the model: outside the contract (a panic of the source)
    | .fail _ _ => emit "abort();"
    | .letVal e p k => do
      let v ← expr ctx e
      let vs ← bindPat p v
      stmt (ctx.extend vs) d k
    | .letStmt (α := α) s p k => do
      let t ← fresh "t"
      stmt ctx (.declare (← cType α) t) s
      let vs ← bindPat p t
      stmt (ctx.extend vs) d k
    | .bindStmt (α := α) s p k => do
      let t ← fresh "t"
      stmt ctx (.declare (← cType α) t) s
      let vs ← bindPat p t
      stmt (ctx.extend vs) d k
    | .call f targs cargs inputs τ _ _ args => do
      let as ← exprs ctx args
      match f with
      | .crate fn => do
        let name ← crateFun fn targs cargs inputs (.result τ)
        yield d s!"{name}({", ".intercalate as})"
      | .prim p => fallPrim d p inputs τ as
    | .global g targs cargs τ _ => do
      let name ← crateGlobal g targs cargs (.result τ)
      yield d s!"{name}()"
    | .scalarBinop op ty a b => do
      let (a, b) ← expr2 ctx a b
      yield d (uncheckedOp op ty a b)
    | .neg ty a => do
      let a ← expr ctx a
      yield d s!"(({cNameI ty})(-({cNameU (unsignedOf (.i ty))}){a}))"
    -- an assertion of the model: outside the contract when it fails
    | .assert _ => yield d "((unit_t)0)"
    | .ite c t e => do
      let d ← d.settle
      let c ← cond ctx c
      emit s!"if ({c}) \{"
      indented (stmt ctx d t)
      emit "} else {"
      indented (stmt ctx d e)
      emit "}"
    | .switch T (inst := _) targs cargs shape _ scrut brs => do
      let d ← d.settle
      let s ← expr ctx scrut
      let t ← fresh "s"
      emit s!"{← cType (.adt T targs cargs)} {t} = {s};"
      if shape.length == 1 then
        branches ctx d t false 0 brs
      else
        emit s!"switch ({t}.tag) \{"
        branches ctx d t true 0 brs
        emit "default: abort();"
        emit "}"
    | .loop (α := α) (β := β) p init body => do
      let d ← d.settle
      let st ← fresh "st"
      emit s!"{← cType α} {st} = {← expr ctx init};"
      emit "for (;;) {"
      indented do
        let vs ← bindPat p st
        let cf ← fresh "cf"
        emit s!"{← cType (.controlFlow α β)} {cf};"
        stmt (ctx.extend vs) (.assign cf) body
        emit s!"if ({cf}.tag == 0) \{ {st} = {cf}.u.cont; } else \{"
        indented do
          yield d s!"{cf}.u.done"
          emit "break;"
        emit "}"
      emit "}"
    | .borrow m _ _ inputs _ _ args p k => do
      let as ← exprs ctx args
      match m, as, inputs with
      | .arraySlice, [a], [at_] => do
        -- the whole array as a slice (`borrowM`): a view of a new cell holding a copy of the
        -- array; the backward function holds the array itself, by value
        let contTy ← cType at_
        let a0 ← fresh "c"
        emit s!"{contTy} {a0} = {a};"
        let cv ← fresh "c"
        emit s!"{contTy} {cv} = {a0};"
        let n ← lenOf at_ cv
        let e ← elemOf at_
        let elemTy ← cType e
        let sliceTy ← cType (.slice e)
        let x ← fresh "x"
        emit s!"{sliceTy} {x} = (({sliceTy})\{ {cv}.data, {n} });"
        let vs ← bindBorrowPat p x { kind := m, cont := a0, contTy, len := n, elemTy, sliceTy }
        stmt (ctx.extend vs) d k
      | .arraySubslice, [a, r], [at_, rt] => do
        -- the elements of a range of an array (`borrowM`): a view of a new cell holding a copy
        -- of the array, at the start of the range; the backward function holds the array and
        -- the start, by value
        let contTy ← cType at_
        let a0 ← fresh "c"
        emit s!"{contTy} {a0} = {a};"
        let cv ← fresh "c"
        emit s!"{contTy} {cv} = {a0};"
        let rv ← atom rt r
        let n ← lenOf at_ cv
        let e ← elemOf at_
        let elemTy ← cType e
        let sliceTy ← cType (.slice e)
        let x ← fresh "x"
        emit s!"{sliceTy} {x} = (({sliceTy})\{ {cv}.data + {rv}.f0, {rv}.f1 - {rv}.f0 });"
        let vs ← bindBorrowPat p x
          { kind := m, cont := a0, idx := s!"{rv}.f0", contTy, len := n, elemTy, sliceTy }
        stmt (ctx.extend vs) d k
      | _, [c, i], [ct, _] => do
        let contTy ← cType ct
        let cv ← fresh "c"
        emit s!"{contTy} {cv} = {c};"
        let iv ← fresh "i"
        emit s!"size_t {iv} = {i};"
        let x ← fresh "x"
        emit s!"{← cType (← elemOf ct)} {x} = {cv}.{← dataOf ct}[{iv}];"
        let vs ← bindBorrowPat p x { kind := m, cont := cv, idx := iv, contTy }
        stmt (ctx.extend vs) d k
      | _, _, _ => throw "unexpected arguments of a borrow"

  partial def branches {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N}
      (ctx : Ctx) (d : Dest) (scrut : String) (tagged : Bool) (i : Nat) :
      SBranches N F G σ Γ shape τ → M N Unit
    | .nil => pure ()
    | .cons (Δ := Δ) b bs => do
      if tagged then emit s!"case {i}: \{"
      indented do
        let vs ← bindFields Δ (if tagged then s!"{scrut}.u.v{i}" else scrut)
        stmt (ctx.extend vs) d b
        if tagged then emit "break;"
      if tagged then emit "}"
      branches ctx d scrut tagged (i + 1) bs
end

/-! ## Functions and programs -/

/-- The output of the printer for one function instance -/
structure FnOut (N : Type) where
  name : String
  /-- The definition, or a comment when the function is not printed -/
  text : String
  proto : String := ""
  types : Array (String × String) := #[]
  protos : Array (String × String) := #[]
  /-- The instances of the functions of the crate called by the body -/
  instances : Array (Instance N) := #[]
  ok : Bool
  /-- When the function is not printed: the stage which refuses it, and every cause (all the
  blockers of a body which does not compile, `Compile.blockers`): for the measure of the
  closure of the output (`Closure.lean`) -/
  refusal : String := ""
  causes : List String := []

/-- The definition of the function `name` with the compiled body `s` -/
def functionText {Γ : List (Ty N)} {τ : Ty N} (name : String) (s : Stmt N F G σ Γ τ) :
    M N (String × String) := do
  let mut ps := #[]
  let mut vars := []
  for h : i in [0:Γ.length] do
    ps := ps.push s!"{← cType Γ[i]} p{i}"
    vars := vars ++ [({ name := s!"p{i}" } : VarInfo)]
  let retTy ← cType τ.value
  let params := if ps.isEmpty then "void" else ", ".intercalate ps.toList
  let sig := s!"{retTy} {name}({params})"
  modify fun st => { st with lines := #[], indent := 1 }
  stmt { vars } .ret s
  let body := (← get).lines
  pure (sig ++ " {\n" ++ "\n".intercalate body.toList ++ "\n}\n", sig ++ ";")

/-- Which type parameters hold views at an instance, from the (closed) descriptors they are
instantiated with -/
def instBits (tenv : List (Ty N)) : List Bool :=
  tenv.map fun t => @Mem.deepTy N _ Mem.TVars.flat t

/-- The type parameters of an instance (phase M.5c), for the checks of the memory semantics:
which hold views (`bits`), and the descriptors they are instantiated with -/
@[instance_reducible] def tvarsOf (bits : List Bool) (tenv : List (Ty N) := []) : Mem.TVars N :=
  ⟨fun i => bits.getD i false, fun i => tenv[i]?⟩

/-- Compile and print one function instance: `e` is the deep term, `tenv`/`cenv` the
interpretation of its type and const-generic parameters, `externals` the C definitions
of the opaque types, `summ` the summaries of the functions of the crate at their instances
(`memOracle`). A body is not printed when it fails the ownership discipline of the memory
semantics (`Mem.ownFn`, on the generic body at the instance, `Mem.TVars`: what the theorem
`Mem.fnM_ok` is about) or the check of the lifetime of its locals (`Mem.lifeFn`), or when a
type it uses is not one the memory model renders. -/
def printFunction [DecidableEq N] {Γ : List (Ty N)} {τ : Ty N} (summ : F → List Bool → Mem.Summary)
    (tenv : List (Ty N)) (cenv : List CArg) (externals : List (String × String)) (name : String)
    (e : Expr N F G σ Γ τ) : FnOut N :=
  match compile e with
  | .error u =>
    { name, text := s!"/* {name}: not compiled ({reprStr u}) */", ok := false,
      refusal := "not compiled", causes := ((blockers e).map (·.cause)).eraseDups }
  | .ok s =>
    -- the instance: the type parameters which hold views
    letI : Mem.TVars N := tvarsOf (instBits tenv) tenv
    match Mem.ownFn summ s with
    | .error v =>
      { name, text := s!"/* {name}: not printed (ownership: {reprStr v}) */", ok := false,
        refusal := "not printed", causes := [s!"ownership: {reprStr v}"] }
    | .ok _ =>
    if !Mem.lifeFn summ s then
      { name, text := s!"/* {name}: not printed (lifetime: a view of a local outlives it) */",
        ok := false, refusal := "not printed",
        causes := ["lifetime: a view of a local outlives it"] }
    else
    match (functionText name s).run { tenv, cenv, externals } with
    | .ok ((text, proto), st) =>
      { name, text, proto, types := st.types, protos := st.protos, instances := st.instances,
        ok := true }
    | .error msg =>
      { name, text := s!"/* {name}: not printed ({msg}) */", ok := false,
        refusal := "not printed", causes := [msg] }

/-- A deep term of the crate, packaged for `program`: its C base name, the numbers of its
type and const-generic parameters (the term is given at some interpretation of them,
which the printer ignores), and the term -/
structure AnyDeep (N F G : Type) [TypeNames N] [FunSigs F N] [GlobalNames G N] where
  name : String
  nTypes : Nat
  nConsts : Nat
  σ : TyEnv
  Γ : List (Ty N)
  τ : Ty N
  e : Expr N F G σ Γ τ

/-- The instances of the functions and of the globals of the crate which a deep term refers
to, at an instance of the term (`tenv`, `cenv`): the edges of the graph of the measure
(`Closure.lean`), read off the deep term, so that a body which is refused has its edges too.
For a body which is printed, they are the instances the printer records. -/
def refInstances {Γ : List (Ty N)} {τ : Ty N} (e : Expr N F G σ Γ τ) (tenv : List (Ty N))
    (cenv : List CArg) : List (Instance N) := Id.run do
  let mut out : List (Instance N) := []
  let mut seen : List String := []
  for r in refs e do
    let inst : Instance N := match r with
      | .fn f ts cs => ⟨ctorName f, ts.map (subst tenv cenv), cs.map (substCArg cenv)⟩
      | .global g ts cs => ⟨ctorName g, ts.map (subst tenv cenv), cs.map (substCArg cenv)⟩
    let key := funName inst.base inst.targs inst.cargs
    unless seen.contains key do
      seen := key :: seen
      out := out ++ [inst]
  pure out

/-- The summary of a function at an instance in a table (by C base name, and which of its type
parameters hold views): nothing is known of a function which is not there -/
def summaryOf (table : List ((String × List Bool) × List Bool × List Bool)) (f : F)
    (bits : List Bool) : Mem.Summary :=
  match table.lookup (ctorName f, bits) with
  | some sm => ⟨fun i => sm.1.getD i true, fun i => sm.2.getD i true⟩
  | none => Mem.Summary.any

/-- A body of the crate, compiled once: its check at an instance (the summary it has there,
against the summaries of its callees), and the instances of its callees there -/
structure MemBody (F : Type) where
  name : String
  nTypes : Nat
  arity : Nat
  check : List Bool → (F → List Bool → Mem.Summary) → List Bool × List Bool
  callees : List Bool → List (String × List Bool)

/-- The summaries of the functions of the crate for the ownership discipline of the memory
semantics (`Mem.ownFn`): the arguments each may store into, and those its value may refer to,
at each instance: a generic function has one summary for each choice of the type parameters
which hold views (phase M.5c). The instances are those with no such parameter, and the ones
their bodies call, transitively. A fixpoint over the bodies at these instances (each body,
checked against the table, has the summary the table gives it), iterated from the summary
which stores into nothing and refers to nothing. Nothing is known of a function without a
compiled body, or whose body is refused. When no fixpoint is reached (the second component),
the table is empty: nothing is known of any function. -/
def memOracle [DecidableEq N] (fns : List (AnyDeep N F G)) :
    List ((String × List Bool) × List Bool × List Bool) × Bool := Id.run do
  let bodies : List (MemBody F) := fns.map fun f =>
    let all := (f.Γ.map fun _ => true, f.Γ.map fun _ => true)
    match compile f.e with
    | .error _ =>
      { name := f.name, nTypes := f.nTypes, arity := f.Γ.length, check := fun _ _ => all,
        callees := fun _ => [] }
    | .ok s =>
      { name := f.name, nTypes := f.nTypes, arity := f.Γ.length,
        check := fun bits o =>
          letI : Mem.TVars N := tvarsOf bits
          match Mem.ownFn o s with
          | .ok sm => sm
          | .error _ => all,
        callees := fun bits =>
          letI : Mem.TVars N := tvarsOf bits
          s.calls.filterMap fun c =>
            match c.f with
            | .crate g => some (ctorName g, c.targs.map Mem.deepTy)
            | .prim _ => none }
  let flat (b : MemBody F) : String × List Bool := (b.name, List.replicate b.nTypes false)
  -- the instances with a type parameter which holds views, from the calls
  let mut extra : List (String × List Bool) := []
  let mut work : List (String × List Bool) :=
    bodies.flatMap fun b => (b.callees (flat b).2).filter (·.2.any id)
  for _ in [0:4096] do
    match work with
    | [] => break
    | k :: rest =>
      work := rest
      if extra.contains k then continue
      extra := extra ++ [k]
      if let some b := bodies.find? (·.name == k.1) then
        work := work ++ (b.callees k.2).filter (·.2.any id)
  let entries : List ((String × List Bool) × Nat ×
      ((F → List Bool → Mem.Summary) → List Bool × List Bool)) :=
    (bodies.map fun b => (flat b, b.arity, b.check (flat b).2)) ++
    extra.filterMap fun k =>
      (bodies.find? (·.name == k.1)).map fun b => (k, b.arity, b.check k.2)
  let mut table : List ((String × List Bool) × List Bool × List Bool) :=
    entries.map fun (k, n, _) => (k, List.replicate n false, List.replicate n false)
  for _ in [0:64] do
    let next := entries.map fun (k, _, c) => (k, c (summaryOf table))
    if next == table then return (table, true)
    table := next
  pure ([], false)

/-- The oracle of the former check of the printer (`Own.check`, phase M.0), kept to compare
the two disciplines: the arguments each function of the crate may store into (by C base
name), a fixpoint over the generic bodies. Functions outside the table (no deep term) may
store into every argument. -/
partial def ownOracle (fns : List (AnyDeep N F G)) : List (String × List Bool) := Id.run do
  let lookup (table : List (String × List Bool)) (f : F) (i : Nat) : Bool :=
    match table.lookup (ctorName f) with
    | some flags => flags.getD i true
    | none => true
  let mut table : List (String × List Bool) := fns.map fun f => (f.name, f.Γ.map fun _ => false)
  for _ in [0:32] do
    let mut next : List (String × List Bool) := []
    for f in fns do
      let flags := match compile f.e with
        | .error _ => f.Γ.map fun _ => true
        | .ok s =>
          match Own.check (lookup table) id s with
          | .ok sm => sm.mayStore
          | .error _ => f.Γ.map fun _ => true
      next := next ++ [(f.name, flags)]
    if next == table then break
    table := next
  pure table

/-- The output of `program` -/
structure Report where
  text : String
  printed : Nat
  total : Nat
  failures : Array String
  /-- The instances refused by the ownership discipline (`Mem.ownFn`) -/
  ownRefused : Nat := 0
  /-- The instances refused by the check of the lifetime of the locals (`Mem.lifeFn`) -/
  lifeRefused : Nat := 0
  /-- Summary lines for the log -/
  notes : Array String := #[]
  /-- The graph of the output, for the measure of its closure (`Closure.lean`): every
  instance reached, in the output or not, with the causes of its refusal and the instances
  its deep term refers to -/
  nodes : Array Closure.Node := #[]

/-- Print the instances of the functions of the crate reachable from the closed ones and
from `entries` (base name, arguments), with the external types `externals`, and
assemble the translation unit -/
partial def program [DecidableEq N] (fns : List (AnyDeep N F G)) (externals : List (String × String))
    (entries : List (String × List (Ty N) × List CArg)) : Report := Id.run do
  let closed := fns.filter fun f => f.nTypes == 0 && f.nConsts == 0
  let mut work : List (Instance N) :=
    closed.map (fun f => ⟨f.name, [], []⟩) ++ entries.map (fun (n, ts, cs) => ⟨n, ts, cs⟩)
  let mut seen : List String := []
  let mut outs : Array (FnOut N) := #[]
  let mut failures : Array String := #[]
  let (table, stable) := memOracle fns
  let summ : F → List Bool → Mem.Summary := summaryOf table
  -- the graph of the output (the measure of its closure), and the instances which only
  -- refused functions refer to
  let mut nodes : Array Closure.Node := #[]
  let mut later : List (Instance N) := []
  let mut differ : Nat := 0
  let keyOf (i : Instance N) : String := funName i.base i.targs i.cargs
  repeat
    match work with
    | [] => break
    | inst :: rest =>
      work := rest
      let key := funName inst.base inst.targs inst.cargs
      if seen.contains key then continue
      seen := key :: seen
      -- a callee outside the deep terms of the crate gets a prototype only
      let some f := fns.find? (·.name == inst.base) | continue
      if inst.targs.length != f.nTypes || inst.cargs.length != f.nConsts then
        failures := failures.push s!"/* {key}: wrong number of arguments for {f.name} */"
        nodes := nodes.push { name := key, refusal := "not printed",
                              causes := ["wrong number of arguments"] }
        continue
      let o := printFunction summ inst.targs inst.cargs externals key f.e
      outs := outs.push o
      let callees := refInstances f.e inst.targs inst.cargs
      nodes := nodes.push { name := key, refusal := o.refusal, causes := o.causes,
                            callees := callees.map keyOf }
      if o.ok then
        work := work ++ o.instances.toList
        -- the references of the deep term are the instances the printer recorded
        unless (o.instances.toList.map keyOf).all (callees.map keyOf).contains &&
            o.instances.size == callees.length do
          differ := differ + 1
      else
        failures := failures.push o.text
        later := later ++ callees
  -- for the measure only: the instances which the refused functions refer to and the loop
  -- above did not reach are checked as the others, and not printed
  repeat
    match later with
    | [] => break
    | inst :: rest =>
      later := rest
      let key := keyOf inst
      if seen.contains key then continue
      seen := key :: seen
      let some f := fns.find? (·.name == inst.base) | continue
      if inst.targs.length != f.nTypes || inst.cargs.length != f.nConsts then
        nodes := nodes.push { name := key, refusal := "not printed",
                              causes := ["wrong number of arguments"], emitted := false }
        continue
      let o := printFunction summ inst.targs inst.cargs externals key f.e
      let callees := refInstances f.e inst.targs inst.cargs
      nodes := nodes.push { name := key, refusal := o.refusal, causes := o.causes,
                            callees := callees.map keyOf, emitted := false }
      later := later ++ callees
  -- the translation unit
  let mut types : Array (String × String) := #[]
  let mut protos : Array (String × String) := #[]
  for o in outs do
    for t in o.types do
      unless types.any (·.1 == t.1) do types := types.push t
    for p in o.protos do
      unless protos.any (·.1 == p.1) do protos := protos.push p
  for o in outs do
    if o.ok then
      unless protos.any (·.1 == o.name) do protos := protos.push (o.name, o.proto)
  let mut text := prelude
  text := text ++ "\n/* Types */\n" ++ "\n".intercalate (types.map (·.2)).toList ++ "\n"
  text := text ++ "\n/* Prototypes */\n" ++ "\n".intercalate (protos.map (·.2)).toList ++ "\n"
  text := text ++ "\n/* Functions */\n" ++ "\n".intercalate (outs.map (·.text)).toList
  let ownRefused := (failures.filter fun f => (f.splitOn "(ownership:").length > 1).size
  let lifeRefused := (failures.filter fun f => (f.splitOn "(lifetime:").length > 1).size
  let notes := (if stable then #[] else
    #["the summaries of the functions reached no fixpoint: nothing is assumed of the callees"]) ++
    (if differ == 0 then #[] else
    #[s!"the measure: the references of {differ} deep terms are not the instances their printed bodies call"])
  pure { text, printed := (outs.filter (·.ok)).size, total := outs.size, failures, ownRefused,
         lifeRefused, notes, nodes }

end

/-! Computable stand-ins for the tables of a crate: the driver substitutes them for the
instances of the deep terms, whose implementations may be noncomputable (a crate with
axiomatized external functions). The C printer never consults the tables (it reads the
signatures from the call nodes); the L compiler reads the signatures of the callees, so the
driver gives it the crate's own signatures (read off its instances by reduction) when it
can, and the dummies below otherwise. Neither printer evaluates an implementation. -/

set_option warn.classDefReducibility false in
/-- The signatures of a function table, given (the terms need nothing else) -/
def sigFunSigs (F N : Type) [TypeNames N] (sig : F → Sig N) : FunSigs F N :=
  ⟨sig⟩

set_option warn.classDefReducibility false in
/-- A global table with the given types and no values -/
unsafe def sigGlobalNames (G N : Type) [TypeNames N] (ty : G → Ty N) : GlobalNames G N :=
  ⟨fun g => ⟨ty g, fun _ => unsafeCast ()⟩⟩

set_option warn.classDefReducibility false in
def dummyFunSigs (F N : Type) [TypeNames N] : FunSigs F N :=
  ⟨fun _ => ⟨[], .unit⟩⟩

set_option warn.classDefReducibility false in
def dummyGlobalNames (G N : Type) [TypeNames N] : GlobalNames G N :=
  ⟨fun _ => ⟨.unit, fun _ => ()⟩⟩

end Aeneas.Deep.CPrint

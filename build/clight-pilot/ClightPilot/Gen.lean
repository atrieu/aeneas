import Aeneas.Deep.CPrint
import CompCert4Lean.Cfrontend.Clight
import CompCert4Lean.Cfrontend.ClightOk
import CompCert4Lean.Cfrontend.ClightTy

/-! # The generator: from the IR to Clight (phase K, stage 1)

A function from the IR (`Aeneas.Deep.IR`) to compcert4lean's Clight, the analogue of the trusted
C printer (`Aeneas.Deep.CPrint`), which it mirrors node for node: the memory semantics of the IR
(`Stmt.execM`, `Aeneas.Deep.MemExec`) rendered as Clight statements, on a body which passes the
ownership discipline `Mem.ownFn` and the lifetime check `Mem.lifeFn`, as the printer does. Where
the printer writes C text whose compiler decides the layout, the generator decides it, in the
form `transf_clight2_program` takes (*semantics2*: the scalars are temporaries, there is no
`fn_vars`):

- **the scalars** (`UScalar`, `IScalar`, `Bool`, `Unit`, `Char`) are values of the C integer
  types, held in temporaries (`Etempvar`) and in the members of the composites; 128-bit scalars
  are not supported (stage 4);
- **every other value** (a tuple, an ADT, an array, a slice, a vector, an iterator, a
  `ControlFlow`) is a *pointer* to a block allocated with `EF_malloc` and never freed, holding a
  C `struct` whose members are the scalars by value and the composites by pointer; an array is
  `struct { T data[n]; }`, a slice `{ T *ptr; u64 len; }`, a vector `{ T *ptr; u64 len; u64 cap; }`,
  a tuple `{ f0; f1; … }`, an enumeration `{ u32 tag; struct v0; struct v1; … }` (the payloads
  inline), a `ControlFlow` `{ u32 tag; cont; done; }`;
- **the heap of the memory semantics**: a cell (the storage of a variable of array type, a
  temporary an array is viewed through, the buffer of a vector) is a block, written through the
  views only (`MVal.view ℓ off len` is a slice block whose `ptr` points into the cell); the
  block of any other value is never written after its construction, so that two variables may
  share it (binding a value which is not an array shares it, `Mem.bindVar`; binding an array
  copies it into a fresh cell, and reading an array variable copies it out, as the memory
  semantics does);
- **the evaluation order**: the operands of an operation are evaluated into temporaries in
  order, each before the statements of the next (`IExprs.evalMs`); a load is a `Sset` of its
  own, so that the expressions of the Clight are arithmetic over temporaries and constants;
- **the primitives** render `Mem.primM`, `Mem.borrowM`, `Mem.applyM` and the functions of the
  model for the rest, as `CPrint.fallPrim`/`purePrim`; the checked operations wrap (CompCert's
  integer arithmetic is modular; the narrow types through a cast); `fail` calls `abort`;
  `assert` is not rendered; the globals are nullary functions.

The output of a function is a `Clight.function` with the composites, the callees and the
instances it needs; `program` assembles a `Clight.program` from the instances reachable from
the closed functions (as `CPrint.program`), with `malloc`, `abort` and CompCert's 15 runtime
helpers declared. -/

namespace ClightPilot.Gen

open Aeneas.Std Aeneas.Deep Aeneas.Deep.IR Aeneas.Deep.Compile Aeneas.Deep.CPrint
open CompCert4Lean
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (zOfInt posToNat)
open CompCert4Lean.Common.AST
open CompCert4Lean.Cfrontend
open CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Cfrontend.Clight

/-! ## Clight: the types, the literals, the idents -/

def tvoid : type := .Tvoid
def tu8 : type := .Tint .I8 .Unsigned noattr
def tu16 : type := .Tint .I16 .Unsigned noattr
def tu32 : type := .Tint .I32 .Unsigned noattr
def tu64 : type := .Tlong .Unsigned noattr
def ti8 : type := .Tint .I8 .Signed noattr
def ti16 : type := .Tint .I16 .Signed noattr
def ti32 : type := .Tint .I32 .Signed noattr
def ti64 : type := .Tlong .Signed noattr
/-- `int` -/
def tint : type := type_int32s
/-- `_Bool` -/
def tbool : type := type_bool
/-- `void *` -/
def tvoidp : type := .Tpointer .Tvoid noattr
def tptr (t : type) : type := .Tpointer t noattr

def zOfNat (n : Nat) := zOfInt n

/-- An ident from a number -/
def ident_ (n : Nat) : ident := CompCert4Lean.Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.of_nat n

def identNat (i : ident) : Nat := posToNat i

/-- A `long` literal -/
def clong (ty : type) (n : Int) : expr := .Econst_long (Lib.Integers.Int64.repr (zOfInt n)) ty
/-- An `int` literal -/
def cint (ty : type) (n : Int) : expr := .Econst_int (Lib.Integers.Int.repr (zOfInt n)) ty

/-- A literal of the integer type `ty` -/
def lit (ty : type) (n : Int) : expr :=
  match ty with
  | .Tlong _ _ => clong ty n
  | _ => cint ty n

/-- A `u64` literal -/
def u64 (n : Nat) : expr := clong tu64 n

def isLong : type → Bool
  | .Tlong _ _ => true
  | _ => false

/-- The C type of a scalar (128-bit scalars are not supported) -/
def scalarTy : ScalarTy → Except String type
  | .u .U8 => pure tu8 | .u .U16 => pure tu16 | .u .U32 => pure tu32
  | .u .U64 | .u .Usize => pure tu64
  | .i .I8 => pure ti8 | .i .I16 => pure ti16 | .i .I32 => pure ti32
  | .i .I64 | .i .Isize => pure ti64
  | .u .U128 | .i .I128 => throw "128-bit scalars are not supported (stage 4)"

/-- The type an arithmetic operation on scalars of type `ty` computes in: C's integer
promotion (the types below `int` to `int`), so that the annotation of the operation is the
one its classification gives -/
def promoTy : ScalarTy → type
  | .u .U32 => tu32
  | .u .U64 | .u .Usize | .u .U128 => tu64
  | .i .I64 | .i .Isize | .i .I128 => ti64
  | _ => tint

/-- The types below `int`, whose operations are computed at `int` and cast back -/
def narrow : ScalarTy → Bool
  | .u .U8 | .u .U16 | .i .I8 | .i .I16 => true
  | _ => false

/-- The member idents of the composites: `tag`, `data`, `ptr`, `len`, `cap`, the fields
`f0 …` and the payloads of the variants `v0 …` -/
def mTag : ident := ident_ 1
def mData : ident := ident_ 2
def mPtr : ident := ident_ 3
def mLen : ident := ident_ 4
def mCap : ident := ident_ 5
def mCont : ident := ident_ 6
def mDone : ident := ident_ 7
def mField (i : Nat) : ident := ident_ (10 + i)
def mVariant (i : Nat) : ident := ident_ (1000 + i)

/-- The names of the members, for the C text -/
def memberName (i : ident) : String :=
  match identNat i with
  | 1 => "tag" | 2 => "data" | 3 => "ptr" | 4 => "len" | 5 => "cap" | 6 => "cont" | 7 => "done"
  | n => if n ≥ 1000 then s!"v{n - 1000}" else s!"f{n - 10}"

/-- The idents of the globals the program always declares -/
def gMalloc : Nat := 1
def gAbort : Nat := 2
/-- The `main` of a harness (`withMain`) -/
def gMain : Nat := 18
/-- The runtime helpers are `3 … 17`; the functions of the crate from `firstCrateGid` -/
def firstCrateGid : Nat := 20

def seqs : List statement → statement
  | [] => .Sskip
  | [s] => s
  | s :: ss => .Ssequence s (seqs ss)

/-! ## The state of the generator -/

/-- What a closure variable stands for: the backward function of a borrow -/
structure BorrowInfo where
  kind : MutIndex
  /-- The temporary holding the container: the cell of an array (its block), a slice or a
  vector (its struct) -/
  cont : expr
  /-- The temporary holding the index (an element borrow), the start of the range (the
  elements of a range) -/
  idx : expr := u64 0
  /-- The C type of the elements -/
  elemTy : type := tvoid
  /-- The number of elements of the array (the borrow of an array) -/
  len : Nat := 0
  /-- The C struct type of the array (`struct arr`) and of the slice -/
  arrTy : type := tvoid
  sliceTy : type := tvoid

/-- A variable of the IR: a scalar in a temporary, a composite as a pointer in a temporary
(for an array variable, the pointer to its cell), or the backward function of a borrow -/
inductive VarInfo where
  | temp (e : expr)
  | borrow (b : BorrowInfo)

/-- The context: one entry per variable of `Γ`, innermost first -/
structure Ctx where
  vars : List VarInfo := []

def Ctx.extend (ctx : Ctx) (vs : List VarInfo) : Ctx := { vars := vs ++ ctx.vars }

/-- A composite type of the program: its C name, its ident and its definition -/
structure CompDef where
  name : String
  id : ident
  def_ : composite_definition

/-- A callee of the program: its C name, its ident and its signature -/
structure Proto where
  name : String
  id : ident
  args : List type
  ret : type

/-- The program-wide tables, threaded through the generation of the functions -/
structure Tables (N : Type) where
  /-- The idents of the globals (by C name) -/
  gids : List (String × Nat) := []
  nextGid : Nat := firstCrateGid
  /-- The composites, in dependency order -/
  comps : Array CompDef := #[]
  nextComp : Nat := 1
  /-- The prototypes of the callees -/
  protos : Array Proto := #[]
  /-- The instances of the functions of the crate called by the bodies -/
  instances : Array (Instance N) := #[]

structure GState (N : Type) where
  tables : Tables N
  /-- The instance being generated: the interpretation of `Ty.var i` and `CArg.var i` -/
  tenv : List (Ty N) := []
  cenv : List CArg := []
  /-- The composites being defined -/
  inProgress : List String := []
  /-- The temporaries of the function (the parameters first), and the next ident -/
  temps : Array (ident × type) := #[]
  nextTemp : Nat := 1
  /-- The statements of the block being generated -/
  stmts : Array statement := #[]
  /-- The return type of the function -/
  retTy : type := tvoid

abbrev M (N : Type) := StateT (GState N) (Except String)

section
variable {N : Type}

/-- A fresh temporary of type `ty` -/
def fresh (ty : type) : M N expr :=
  modifyGet fun s =>
    let i := ident_ s.nextTemp
    (.Etempvar i ty, { s with temps := s.temps.push (i, ty), nextTemp := s.nextTemp + 1 })

def tempId : expr → M N ident
  | .Etempvar i _ => pure i
  | _ => throw "not a temporary"

def emit (s : statement) : M N Unit :=
  modify fun s' => { s' with stmts := s'.stmts.push s }

/-- Run `x`, returning the statements it emits instead of emitting them -/
def capture {α : Type} (x : M N α) : M N (Array statement × α) := do
  let saved := (← get).stmts
  modify fun s => { s with stmts := #[] }
  let r ← x
  let ss := (← get).stmts
  modify fun s => { s with stmts := saved }
  pure (ss, r)

def replay (ss : Array statement) : M N Unit :=
  modify fun s => { s with stmts := s.stmts ++ ss }

/-- A descriptor at the instance being generated -/
def resolve (t : Ty N) : M N (Ty N) := do
  let s ← get
  pure (subst s.tenv s.cenv t)

def resolveCArg (c : CArg) : M N CArg := do
  pure (substCArg (← get).cenv c)

/-- `x := e` -/
def set_ (x : expr) (e : expr) : M N Unit := do
  emit (.Sset (← tempId x) e)

/-- The value of an expression in a fresh temporary of type `ty` -/
def bindTemp (ty : type) (e : expr) : M N expr := do
  let x ← fresh ty
  set_ x e
  pure x

/-- The ident of a global, allocated on demand -/
def gidOf (name : String) : M N ident := do
  let s ← get
  match s.tables.gids.lookup name with
  | some g => pure (ident_ g)
  | none =>
    let g := s.tables.nextGid
    set { s with tables := { s.tables with gids := (name, g) :: s.tables.gids, nextGid := g + 1 } }
    pure (ident_ g)

/-! ### The blocks -/

/-- The struct type of a composite descriptor, and the expression of the size of its block -/
def sizeOfStruct (sty : type) : expr := .Esizeof sty tu64

/-- `malloc(size)`: a fresh block, as a pointer of type `ty` -/
def malloc (ty : type) (size : expr) : M N expr := do
  let p ← fresh ty
  emit (.Scall (some (← tempId p)) (.Evar (ident_ gMalloc) (.Tfunction [tu64] tvoidp cc_default)) [size])
  pure p

/-- `*p` for a pointer `p` to a struct of type `sty` -/
def deref (p : expr) (sty : type) : expr := .Ederef p sty

/-- The member `f` of type `fty` of the struct at `p` -/
def field (p : expr) (sty : type) (f : ident) (fty : type) : expr := .Efield (deref p sty) f fty

/-- A load: the value of an lvalue of scalar or pointer type in a fresh temporary -/
def load (e : expr) (ty : type) : M N expr := bindTemp ty e

/-- The struct type a pointer type points to -/
def pointee : type → M N type
  | .Tpointer t _ => pure t
  | _ => throw "not a pointer"

/-- `p->f`, loaded -/
def loadField (p : expr) (f : ident) (fty : type) : M N expr := do
  load (field p (← pointee (typeof p)) f fty) fty

/-- `p->f = e` -/
def storeField (p : expr) (f : ident) (fty : type) (e : expr) : M N Unit := do
  emit (.Sassign (field p (← pointee (typeof p)) f fty) e)

/-- `*dst = *src` for two pointers to blocks of the struct type `sty` (a copy) -/
def copyStruct (sty : type) (dst src : expr) : M N Unit :=
  emit (.Sassign (deref dst sty) (deref src sty))

/-- The pointer to the elements of an array block: `&a->data[0]` (the array decays) -/
def arrayData (a : expr) (elemTy : type) (n : Nat) : M N expr := do
  let sty ← pointee (typeof a)
  pure (.Efield (deref a sty) mData (.Tarray elemTy (zOfNat (max n 1)) noattr))

/-- `p + i`, for a pointer `p` to elements of type `elemTy` -/
def ptrAdd (p : expr) (i : expr) (elemTy : type) : expr := .Ebinop .Oadd p i (tptr elemTy)

/-- The element `i` of the elements at `p`, as an lvalue -/
def elemAt (p : expr) (i : expr) (elemTy : type) : expr := .Ederef (ptrAdd p i elemTy) elemTy

end

/-! ## Types -/

section
variable {N : Type} [TypeNames N] [Repr N]

/-- Does a value of this type live in a block (every type but the scalars)? -/
def isComposite (t : Ty N) : M N Bool := do
  match ← resolve t with
  | .scalar _ | .bool | .unit | .char => pure false
  | .var i => throw s!"unresolved type variable T{i}"
  | .str => throw "strings are not supported"
  | .result _ => throw "a Result as a value is not supported"
  | .arrow _ _ => throw "a closure as a value is not supported"
  | _ => pure true

/-- The number of elements of an array type -/
def arrayLen (t : Ty N) : M N Nat := do
  match ← resolve t with
  | .array _ (.lit n _) => pure n
  | .array _ (.var i) => throw s!"unresolved const-generic variable N{i}"
  | _ => throw "not an array"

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

mutual
  /-- The C type of a value of a descriptor (resolved at the instance): the scalars by value,
  the composites as pointers to their struct (defined on demand) -/
  partial def cType (t : Ty N) : M N type := do
    match ← resolve t with
    | .scalar s => liftExcept (scalarTy s)
    | .bool => pure tbool
    | .unit => pure tu8
    | .char => pure tu32
    | .var i => throw s!"unresolved type variable T{i}"
    | .str => throw "strings are not supported"
    | .result _ => throw "a Result as a value is not supported"
    | .arrow _ _ => throw "a closure as a value is not supported"
    | t => do pure (tptr (← structTy t))

  /-- The struct type of a (resolved) composite type -/
  partial def structTy (t : Ty N) : M N type := do
    let id ← needType t
    pure (.Tstruct id noattr)

  /-- The ident of the struct of a (resolved) composite type, after the structs of its
  components -/
  partial def needType (t : Ty N) : M N ident := do
    let m := mangle t
    if let some c := (← get).tables.comps.find? (·.name == m) then return c.id
    if (← get).inProgress.contains m then throw s!"recursive type {m} is not supported"
    modify fun s => { s with inProgress := m :: s.inProgress }
    let ms : List member ← match t with
      | .tuple tys => genFields tys
      | .adt T targs cargs =>
        match T with
        | .builtin .vec => do
          let e ← cType (targs.getD 0 .unit)
          pure [Member_plain mPtr (tptr e), Member_plain mLen tu64, Member_plain mCap tu64]
        | _ => do
          let variants := (TypeRef.variants T).map (·.map (subst targs cargs))
          match variants with
          | [] => throw s!"opaque type {m} is not supported"
          | [fs] => genFields fs
          | _ => do
            -- the payloads of the variants are structs of their own, inline
            let mut ms : List member := [Member_plain mTag tu32]
            for h : i in [0:variants.length] do
              let vid ← payloadType s!"{m}__v{i}" variants[i]
              ms := ms ++ [Member_plain (mVariant i) (.Tstruct vid noattr)]
            pure ms
      | .array τ n => do
        let e ← cType τ
        match n with
        | .lit k _ => pure [Member_plain mData (.Tarray e (zOfNat (max k 1)) noattr)]
        | .var i => throw s!"unresolved const-generic variable N{i}"
      | .slice τ => do
        let e ← cType τ
        pure [Member_plain mPtr (tptr e), Member_plain mLen tu64]
      | .controlFlow a b => do
        let a ← cType a
        let b ← cType b
        pure [Member_plain mTag tu32, Member_plain mCont a, Member_plain mDone b]
      | _ => throw s!"unexpected type {m}"
    defineComp m ms

  /-- The struct of the payload of a variant -/
  partial def payloadType (name : String) (fs : List (Ty N)) : M N ident := do
    if let some c := (← get).tables.comps.find? (·.name == name) then return c.id
    defineComp name (← genFields fs)

  /-- Define a composite, with a dummy byte when it has no member (so that it has a size) -/
  partial def defineComp (name : String) (ms : List member) : M N ident := do
    let ms := if ms.isEmpty then [Member_plain (mField 0) tu8] else ms
    let st ← get
    let cid := ident_ st.tables.nextComp
    let c : CompDef := CompDef.mk name cid (composite_definition.Composite cid struct_or_union.Struct ms noattr)
    let tables := { st.tables with nextComp := st.tables.nextComp + 1, comps := st.tables.comps.push c }
    set { st with inProgress := st.inProgress.erase name, tables := tables }
    pure cid

  /-- The members `f0 …` of a struct -/
  partial def genFields (tys : List (Ty N)) : M N (List member) := do
    let mut out := []
    for h : i in [0:tys.length] do
      out := out ++ [Member_plain (mField i) (← cType tys[i])]
    pure out
end

/-- A fresh block for a value of the composite type `t`, as a pointer -/
def allocBlock (t : Ty N) : M N expr := do
  let sty ← structTy (← resolve t)
  malloc (tptr sty) (sizeOfStruct sty)

/-- A copy of the block at `p` (of the composite type `t`) in a fresh block -/
def copyBlock (t : Ty N) (p : expr) : M N expr := do
  let sty ← structTy (← resolve t)
  let q ← malloc (tptr sty) (sizeOfStruct sty)
  copyStruct sty q p
  pure q

/-- A new slice block `{ ptr, len }` -/
def mkSlice (sliceT : Ty N) (ptr len : expr) : M N expr := do
  let s ← allocBlock sliceT
  let e ← cType (← elemOf sliceT)
  storeField s mPtr (tptr e) ptr
  storeField s mLen tu64 len
  pure s

/-- A new tuple block of the components `es` (at the types `tys`) -/
def mkTuple (tys : List (Ty N)) (es : List expr) : M N expr := do
  match tys, es with
  | [], [] => pure (lit tu8 0)
  | [_], [e] => pure e
  | _, _ =>
    let p ← allocBlock (.tuple tys)
    for h : i in [0:tys.length] do
      storeField p (mField i) (← cType tys[i]) (es.getD i (lit tu8 0))
    pure p

/-- The component `i` of a tuple block -/
def tupleProj (tys : List (Ty N)) (p : expr) (i : Nat) : M N expr := do
  match tys with
  | [_] => pure p
  | _ => loadField p (mField i) (← cType (tys.getD i .unit))

/-- A new block of the ADT `t` of the variant `v`, with the fields `es` -/
def mkCtor (t : Ty N) (v : Nat) (ftys : List (Ty N)) (es : List expr) : M N expr := do
  let p ← allocBlock t
  match ← resolve t with
  | .adt T _ _ =>
    if (TypeRef.variants T).length == 1 then
      for h : i in [0:ftys.length] do
        storeField p (mField i) (← cType ftys[i]) (es.getD i (lit tu8 0))
    else
      storeField p mTag tu32 (lit tu32 v)
      let sty ← pointee (typeof p)
      let vid ← payloadType s!"{mangle (← resolve t)}__v{v}" ftys
      for h : i in [0:ftys.length] do
        let fty ← cType ftys[i]
        emit (.Sassign (.Efield (.Efield (deref p sty) (mVariant v) (.Tstruct vid noattr)) (mField i) fty)
          (es.getD i (lit tu8 0)))
    pure p
  | _ => throw "not an ADT"

/-- A new `ControlFlow` block -/
def mkCF (α β : Ty N) (isCont : Bool) (e : expr) : M N expr := do
  let p ← allocBlock (.controlFlow α β)
  storeField p mTag tu32 (lit tu32 (if isCont then 0 else 1))
  if isCont then storeField p mCont (← cType α) e else storeField p mDone (← cType β) e
  pure p

end

/-! ## Expressions and statements -/

section
variable {N F G : Type} [TypeNames N] [FunSigs F N] [GlobalSigs G N] {σ : TyEnv}
  [Repr N] [Repr F] [Repr G]

/-- The prototype of a callee, registered for the program -/
def needProto (name : String) (args : List type) (ret : type) : M N ident := do
  let id ← gidOf name
  unless (← get).tables.protos.any (·.name == name) do
    modify fun s => { s with tables := { s.tables with protos := s.tables.protos.push ⟨name, id, args, ret⟩ } }
  pure id

/-- Record an instance of a function of the crate for the worklist of `program` -/
def needInstance (base : String) (targs : List (Ty N)) (cargs : List CArg) : M N Unit := do
  let name := funName base targs cargs
  unless (← get).tables.instances.any (fun i => funName i.base i.targs i.cargs == name) do
    modify fun s => { s with tables := { s.tables with instances := s.tables.instances.push ⟨base, targs, cargs⟩ } }

/-- The call of a function of the crate at an instance: the function returns its value
(`Ty.value`); the signature comes from the call node -/
def callCrate (f : F) (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N))
    (output : Ty N) (args : List expr) : M N expr := do
  let targs ← targs.mapM resolve
  let cargs ← cargs.mapM resolveCArg
  let base := ctorName f
  let name := funName base targs cargs
  let argTys ← inputs.mapM cType
  let ret ← cType output.value
  let id ← needProto name argTys ret
  needInstance base targs cargs
  let r ← fresh ret
  emit (.Scall (some (← tempId r)) (.Evar id (.Tfunction argTys ret cc_default)) args)
  pure r

/-- The value of a global of the crate at an instance: a nullary function -/
def callGlobal (g : G) (targs : List (Ty N)) (cargs : List CArg) (τ : Ty N) : M N expr := do
  let targs ← targs.mapM resolve
  let cargs ← cargs.mapM resolveCArg
  let base := ctorName g
  let name := funName base targs cargs
  let ret ← cType τ.value
  let id ← needProto name [] ret
  needInstance base targs cargs
  let r ← fresh ret
  emit (.Scall (some (← tempId r)) (.Evar id (.Tfunction [] ret cc_default)) [])
  pure r

/-- `abort()` -/
def abort : M N Unit := do
  emit (.Scall none (.Evar (ident_ gAbort) (.Tfunction [] tvoid cc_default)) [])

/-- A literal: its expression is a constant -/
def isLitE {Γ : List (Ty N)} {τ : Ty N} : IExpr N F G σ Γ τ → Bool
  | .uscalarLit .. | .iscalarLit .. | .boolLit _ | .unitLit => true
  | _ => false

def isConstOrTemp : expr → Bool
  | .Econst_int _ _ | .Econst_long _ _ | .Etempvar _ _ => true
  | _ => false

/-- The value `e` of an operand, kept while the statements `later` of the operands after it
run: bound to a temporary unless it is one, or a constant -/
def hold (e : expr) (later : Array statement) : M N expr := do
  if later.isEmpty || isConstOrTemp e then pure e
  else bindTemp (typeof e) e

def lookup (ctx : Ctx) {Γ : List (Ty N)} {τ : Ty N} (v : Var N Γ τ) : M N VarInfo :=
  match ctx.vars[v.toNat]? with
  | some i => pure i
  | none => throw "unbound variable"

/-- The destination of the value of a statement -/
inductive Dest where
  /-- The result of the function -/
  | ret
  /-- A temporary -/
  | assign (x : expr)
  | discard

def yield (d : Dest) (v : expr) : M N Unit :=
  match d with
  | .ret => emit (.Sreturn (some v))
  | .assign x => set_ x v
  | .discard => pure ()

/-- The arithmetic `op` on scalars of type `ty`: computed at the promoted type, cast to the
type of the result when it is narrower (the result wraps) -/
def arith (op : binary_operation) (ty : ScalarTy) (a b : expr) : M N expr := do
  let p := promoTy ty
  let r ← liftExcept (scalarTy ty)
  let e : expr := .Ebinop op a b p
  pure (if narrow ty then .Ecast e r else e)

/-- The unchecked scalar operations (`ScalarBinop.denoteU`): `+ - *` wrap; `/ % << >>` are
C's (undefined where the model fails) -/
def uncheckedOp (op : ScalarBinop) (ty : ScalarTy) (a b : expr) : M N expr :=
  match op with
  | .add => arith .Oadd ty a b
  | .sub => arith .Osub ty a b
  | .mul => arith .Omul ty a b
  | .div => arith .Odiv ty a b
  | .rem => arith .Omod ty a b
  | .shl _ => arith .Oshl ty a b
  | .shr _ => arith .Oshr ty a b

/-- A comparison, of type `int` -/
def cmpE (op : binary_operation) (a b : expr) : expr := .Ebinop op a b tint

/-- The array a borrow of an array holds, as `BorrowInfo` needs it -/
def borrowArrayInfo (m : MutIndex) (at_ : Ty N) (cont idx : expr) : M N BorrowInfo := do
  let e ← elemOf at_
  let elemTy ← cType e
  let len ← arrayLen at_
  let arrTy ← structTy (← resolve at_)
  let sliceTy ← structTy (.slice e)
  pure { kind := m, cont, idx, elemTy, len, arrTy, sliceTy }

/-- `for (i = 0; i < n; i++) body(i)`, on a `u64` counter -/
def forLoop (n : expr) (body : expr → M N Unit) : M N Unit := do
  let i ← fresh tu64
  set_ i (u64 0)
  let (bs, _) ← capture (body i)
  emit (.Sloop (seqs ([.Sifthenelse (cmpE .Oge i n) .Sbreak .Sskip] ++ bs.toList ++
    [.Sset (← tempId i) (.Ebinop .Oadd i (u64 1) tu64)])) .Sskip)

/-- The copy of `n` elements of type `elemTy` (of the descriptor `e`) from `src` to `dst` -/
def copyElems (elemTy : type) (dst src n : expr) : M N Unit :=
  forLoop n fun i => emit (.Sassign (elemAt dst i elemTy) (elemAt src i elemTy))

/-- A fresh cell holding a copy of the array at `a` (`Mem.bindVar` on an array, the temporary
cell of a view) -/
def copyArray (at_ : Ty N) (a : expr) : M N expr := copyBlock at_ a

mutual
  /-- The Clight expression of a pure expression; the statements it needs are emitted first.
  The expression is a constant, a temporary, or arithmetic over those. -/
  partial def genExpr {Γ : List (Ty N)} {τ : Ty N} (ctx : Ctx) : IExpr N F G σ Γ τ → M N expr
    | .var v => do
      match ← lookup ctx v with
      | .borrow _ => throw "a closure used as a value"
      | .temp e =>
        -- an array variable is a cell: reading it copies the array out
        match ← resolve τ with
        | .array _ _ => copyArray τ e
        | _ => pure e
    | .appVar (α := α) f a => do
      let some b ← (do match ← lookup ctx f with | .borrow b => pure (some b) | _ => pure none)
        | throw "application of a variable which is not a borrow"
      let x ← genExpr ctx a
      match b.kind with
      | .array =>
        -- the backward function of the borrow of an element of an array: the array with the
        -- element set (a copy: the array of the borrow is a value)
        let r ← malloc (tptr b.arrTy) (sizeOfStruct b.arrTy)
        copyStruct b.arrTy r b.cont
        let data ← arrayData r b.elemTy b.len
        emit (.Sassign (elemAt data b.idx b.elemTy) x)
        pure r
      | .slice | .vec =>
        -- the store in place through the view; the value is the view
        let ptr ← loadField b.cont mPtr (tptr b.elemTy)
        emit (.Sassign (elemAt ptr b.idx b.elemTy) x)
        pure b.cont
      | .arraySlice =>
        -- `Array.from_slice a s`: the elements of the slice when it has the length of the
        -- array, the array `a` of the borrow otherwise (a copy either way)
        let r ← malloc (tptr b.arrTy) (sizeOfStruct b.arrTy)
        copyStruct b.arrTy r b.cont
        let slen ← loadField x mLen tu64
        let sptr ← loadField x mPtr (tptr b.elemTy)
        let data ← arrayData r b.elemTy b.len
        let (cp, _) ← capture (copyElems b.elemTy data sptr (u64 b.len))
        emit (.Sifthenelse (cmpE .Oeq slen (u64 b.len)) (seqs cp.toList) .Sskip)
        pure r
      | .arraySubslice =>
        -- the backward function of `&mut a[i..j]`: the elements of the slice written from the
        -- start of the range, as many as the array holds from there
        let r ← malloc (tptr b.arrTy) (sizeOfStruct b.arrTy)
        copyStruct b.arrTy r b.cont
        let slen ← loadField x mLen tu64
        let sptr ← loadField x mPtr (tptr b.elemTy)
        let data ← arrayData r b.elemTy b.len
        let k ← fresh tu64
        set_ k (.Ebinop .Osub (u64 b.len) b.idx tu64)
        emit (.Sifthenelse (cmpE .Olt slen k) (.Sset (← tempId k) slen) .Sskip)
        copyElems b.elemTy (ptrAdd data b.idx b.elemTy) sptr k
        pure r
    | .uscalarLit ty n _ => do pure (lit (← liftExcept (scalarTy (.u ty))) n)
    | .iscalarLit ty n _ => do pure (lit (← liftExcept (scalarTy (.i ty))) n)
    | .boolLit b => pure (lit tbool (if b then 1 else 0))
    | .unitLit => pure (lit tu8 0)
    | .scalarBitop op ty a b => do
      let (a, b) ← genExpr2 ctx a b
      match op with
      | .wadd => arith .Oadd ty a b
      | .wsub => arith .Osub ty a b
      | .wmul => arith .Omul ty a b
      | .and => arith .Oand ty a b
      | .or => arith .Oor ty a b
      | .xor => arith .Oxor ty a b
    | .bitNot ty a => do
      let a ← genExpr ctx a
      let p := promoTy ty
      let r ← liftExcept (scalarTy ty)
      let e : expr := .Eunop .Onotint a p
      pure (if narrow ty then .Ecast e r else e)
    | .cast _ tgt a => do pure (.Ecast (← genExpr ctx a) (← liftExcept (scalarTy tgt)))
    | .castFromBool tgt a => do pure (.Ecast (← genExpr ctx a) (← liftExcept (scalarTy tgt)))
    | .boolBinop op a b => do
      let (a, b) ← genExpr2 ctx a b
      pure (.Ecast (match op with
        | .and => .Ebinop .Oand a b tint
        | .or => .Ebinop .Oor a b tint
        | .xor => .Ebinop .One a b tint) tbool)
    | .boolNot a => do pure (.Ecast (.Eunop .Onotbool (← genExpr ctx a) tint) tbool)
    | .bne (α := α) (inst := _) a b => do
      unless isComparable (← resolve α) do throw "`!=` on a non-scalar type"
      let (a, b) ← genExpr2 ctx a b
      pure (.Ecast (cmpE .One a b) tbool)
    | .decide c => do pure (.Ecast (← genCond ctx c) tbool)
    | .ite (τ := τ) c t e => do
      let c ← genCond ctx c
      let r ← fresh (← cType τ)
      let (lt, t) ← capture (genExpr ctx t)
      let (le, e) ← capture (genExpr ctx e)
      emit (.Sifthenelse c (seqs (lt.toList ++ [.Sset (← tempId r) t]))
        (seqs (le.toList ++ [.Sset (← tempId r) e])))
      pure r
    | .tuple (tys := tys) es => do mkTuple tys (← genExprs ctx es)
    | .array τ n h es => do
      let as ← genExprs ctx es
      let a ← allocBlock (.array τ (.lit n h))
      let elemTy ← cType τ
      let data ← arrayData a elemTy n
      for h : i in [0:as.length] do
        emit (.Sassign (elemAt data (u64 i) elemTy) as[i])
      pure a
    | .ctor T v (elim := _) (inst := _) targs cargs fields _ args => do
      mkCtor (.adt T targs cargs) v (fields.map (subst targs cargs)) (← genExprs ctx args)
    | .proj T f (elim := _) (inst := _) targs cargs τ _ e => do
      let p ← genExpr ctx e
      let variants := (TypeRef.variants T).map (·.map (subst targs cargs))
      match variants with
      | [_] => loadField p (mField f) (← cType τ)
      | _ => throw "a projection of a type with several variants"
    | .global g targs cargs τ _ => callGlobal g targs cargs τ
    | .call f targs cargs inputs output _ _ args => do
      let as ← genExprs ctx args
      match f with
      | .crate fn => callCrate fn targs cargs inputs output as
      | .prim p => purePrim p inputs output as
    | .continue_ α β e => do mkCF α β true (← genExpr ctx e)
    | .break_ α β e => do mkCF α β false (← genExpr ctx e)

  /-- The operands of an operation, evaluated in order: an operand is held while the
  statements of the next ones run -/
  partial def genExprs {Γ : List (Ty N)} {tys : List (Ty N)} (ctx : Ctx) :
      IExprs N F G σ Γ tys → M N (List expr)
    | .nil => pure []
    | .cons e es => do
      let v ← genExpr ctx e
      let (later, vs) ← capture (genExprs ctx es)
      let v ← hold v later
      replay later
      pure (v :: vs)

  /-- Two operands, in order -/
  partial def genExpr2 {Γ : List (Ty N)} {α β : Ty N} (ctx : Ctx) (a : IExpr N F G σ Γ α)
      (b : IExpr N F G σ Γ β) : M N (expr × expr) := do
    let va ← genExpr ctx a
    let (later, vb) ← capture (genExpr ctx b)
    let va ← hold va later
    replay later
    pure (va, vb)

  /-- A condition, as an expression of type `int` -/
  partial def genCond {Γ : List (Ty N)} (ctx : Ctx) : ICond N F G σ Γ → M N expr
    | .bool b => do pure (cmpE .One (← genExpr ctx b) (lit tbool 0))
    | .not c => do pure (.Eunop .Onotbool (← genCond ctx c) tint)
    | .eq (α := α) (inst := _) a b => do
      unless isComparable (← resolve α) do throw "`==` on a non-scalar type"
      let (a, b) ← genExpr2 ctx a b
      pure (cmpE .Oeq a b)
    | .lt (α := α) (ord := _) (inst := _) a b => do
      unless isComparable (← resolve α) do throw "`<` on a non-scalar type"
      let (a, b) ← genExpr2 ctx a b
      pure (cmpE .Olt a b)
    | .le (α := α) (ord := _) (inst := _) a b => do
      unless isComparable (← resolve α) do throw "`<=` on a non-scalar type"
      let (a, b) ← genExpr2 ctx a b
      pure (cmpE .Ole a b)
    | .gt (α := α) (ord := _) (inst := _) a b => do
      unless isComparable (← resolve α) do throw "`>` on a non-scalar type"
      let (a, b) ← genExpr2 ctx a b
      pure (cmpE .Ogt a b)
    | .ge (α := α) (ord := _) (inst := _) a b => do
      unless isComparable (← resolve α) do throw "`>=` on a non-scalar type"
      let (a, b) ← genExpr2 ctx a b
      pure (cmpE .Oge a b)

  /-- The pure primitives -/
  partial def purePrim (p : Prim) (inputs : List (Ty N)) (output : Ty N) (as : List expr) :
      M N expr := do
    match p, as with
    | .arrayRepeat, [x] => do
      let n ← arrayLen output
      let e ← elemOf output
      let elemTy ← cType e
      let a ← allocBlock output
      let data ← arrayData a elemTy n
      forLoop (u64 n) fun i => emit (.Sassign (elemAt data i elemTy) x)
      pure a
    | .arrayToSlice, [a] => do
      -- a view of a fresh cell holding a copy of the array (the view of the cell of an array
      -- variable is made by `stmt`/`exprs` before: here the operand is a value)
      let at_ := inputs.getD 0 .unit
      let n ← arrayLen at_
      let e ← elemOf at_
      let elemTy ← cType e
      let c ← copyArray at_ a
      mkSlice (.slice e) (← arrayData c elemTy n) (u64 n)
    | .sliceLen, [s] => loadField s mLen tu64
    | .vecLen, [v] => loadField v mLen tu64
    | .vecNew, [] => do
      let v ← allocBlock output
      let e ← cType (← elemOf output)
      storeField v mPtr (tptr e) (.Ecast (u64 0) (tptr e))
      storeField v mLen tu64 (u64 0)
      storeField v mCap tu64 (u64 0)
      pure v
    | .cmp _, [a, b] => do
      -- `Ordering`: `lt`, `eq`, `gt` are the variants 0, 1, 2
      let o ← allocBlock output
      let t ← fresh tu32
      emit (.Sifthenelse (cmpE .Olt a b) (.Sset (← tempId t) (lit tu32 0))
        (.Sifthenelse (cmpE .Oeq a b) (.Sset (← tempId t) (lit tu32 1)) (.Sset (← tempId t) (lit tu32 2))))
      storeField o mTag tu32 t
      pure o
    | .toLeBytes ty, [x] => do
      -- the bytes, the least significant first
      let x ← bindTemp (typeof x) x
      let a ← allocBlock output
      let data ← arrayData a tu8 (bytesOf ty)
      let p := promoTy (.u ty)
      for i in [0:bytesOf ty] do
        emit (.Sassign (elemAt data (u64 i) tu8)
          (.Ecast (.Ebinop .Oshr x (lit p (8 * i)) p) tu8))
      pure a
    | .fromLeBytes ty, [a] => do
      -- the bytes, from the most significant
      let T ← liftExcept (scalarTy (.u ty))
      let p := promoTy (.u ty)
      let r ← fresh T
      set_ r (lit T 0)
      let data ← arrayData a tu8 (bytesOf ty)
      for k in [0:bytesOf ty] do
        let i := bytesOf ty - 1 - k
        let b ← load (elemAt data (u64 i) tu8) tu8
        set_ r (.Ecast (.Ebinop .Oor (.Ebinop .Oshl r (lit p 8) p) (.Ecast b p) p) T)
      pure r
    | _, _ => throw s!"the primitive {reprStr p} is not a pure expression"
end

/-- The vector, slice or array `c` (of type `ct`): the pointer to its elements and its length -/
def elemsOf (ct : Ty N) (c : expr) : M N (expr × expr × type) := do
  let e ← elemOf ct
  let elemTy ← cType e
  match ← resolve ct with
  | .array _ _ => do
    let n ← arrayLen ct
    pure (← arrayData c elemTy n, u64 n, elemTy)
  | _ => do pure (← loadField c mPtr (tptr elemTy), ← loadField c mLen tu64, elemTy)

/-- `Option<T>`: `None` is the variant 0, `Some` the variant 1 -/
def optionTy (τ : Ty N) : Ty N := .adt (.builtin .option) [τ] []

/-- `Some x` -/
def mkSome (τ : Ty N) (x : expr) : M N expr := mkCtor (optionTy τ) 1 [τ] [x]
/-- `None` -/
def mkNone (τ : Ty N) : M N expr := mkCtor (optionTy τ) 0 [] []

/-- A new block holding `{ f0, f1 }` of the (two-field, single-variant) ADT `t` -/
def mkPair2 (t : Ty N) (ftys : List (Ty N)) (a b : expr) : M N expr := mkCtor t 0 ftys [a, b]

/-- The primitives in `Result`, unchecked (`Mem.primM`, and `Prim.def` through
`Option.ofResult` for the rest): their value where the model does not fail. `ent` is the cell
of the first argument when it is an array variable (viewed in place). -/
def fallPrim (d : Dest) (p : Prim) (targs inputs : List (Ty N)) (τ : Ty N) (ent : Option expr)
    (as : List expr) : M N Unit := do
  match p, as, inputs with
  | .lift, [x], _ => yield d x
  | .arrayIndex, [c, i], [ct, _] | .sliceIndex, [c, i], [ct, _] | .vecIndex, [c, i], [ct, _] => do
    let (ptr, _, elemTy) ← elemsOf ct c
    yield d (← load (elemAt ptr i elemTy) elemTy)
  | .arrayUpdate, [c, i, x], [ct, _, _] => do
    -- a new array with the element set
    let r ← copyBlock ct c
    let (ptr, _, elemTy) ← elemsOf ct r
    emit (.Sassign (elemAt ptr i elemTy) x)
    yield d r
  | .sliceUpdate, [s, i, x], [st, _, _] => do
    -- the store in place; the value is the view
    let (ptr, _, elemTy) ← elemsOf st s
    emit (.Sassign (elemAt ptr i elemTy) x)
    yield d s
  | .vecPush, [v, x], [vt, et] => do
    -- a new vector value: the buffer grows when it is full (a new cell, the elements copied),
    -- the element is stored at the end
    let elemTy ← cType et
    let ptr ← loadField v mPtr (tptr elemTy)
    let len ← loadField v mLen tu64
    let cap ← loadField v mCap tu64
    let nptr ← fresh (tptr elemTy)
    let ncap ← fresh tu64
    let (grow, _) ← capture do
      set_ ncap (.Ebinop .Omul cap (u64 2) tu64)
      emit (.Sifthenelse (cmpE .Oeq cap (u64 0)) (.Sset (← tempId ncap) (u64 8)) .Sskip)
      let np ← malloc (tptr elemTy) (.Ebinop .Omul ncap (.Esizeof elemTy tu64) tu64)
      set_ nptr np
      copyElems elemTy nptr ptr len
    emit (.Sifthenelse (cmpE .Oeq len cap) (seqs grow.toList)
      (seqs [.Sset (← tempId nptr) ptr, .Sset (← tempId ncap) cap]))
    emit (.Sassign (elemAt nptr len elemTy) x)
    let r ← allocBlock vt
    storeField r mPtr (tptr elemTy) nptr
    storeField r mLen tu64 (.Ebinop .Oadd len (u64 1) tu64)
    storeField r mCap tu64 ncap
    yield d r
  | .rangeNext ty, [r], [rt] => do
    -- `Range<T>::next`: the start if it is below the end, stepping the start
    let T ← liftExcept (scalarTy (.u ty))
    let s ← loadField r (mField 0) T
    let e ← loadField r (mField 1) T
    let res ← fresh (← cType τ)
    let (lt, _) ← capture do
      let o ← mkSome (.scalar (.u ty)) s
      let r' ← mkPair2 rt [.scalar (.u ty), .scalar (.u ty)] (← arith .Oadd (.u ty) s (lit T 1)) e
      set_ res (← mkTuple [optionTy (.scalar (.u ty)), rt] [o, r'])
    let (ge, _) ← capture do
      let o ← mkNone (.scalar (.u ty))
      set_ res (← mkTuple [optionTy (.scalar (.u ty)), rt] [o, r])
    emit (.Sifthenelse (cmpE .Olt s e) (seqs lt.toList) (seqs ge.toList))
    yield d res
  | .divCeil ty, [a, b], _ => do
    -- `div_ceil`: the quotient, plus one if the remainder is not zero
    let T ← liftExcept (scalarTy (.u ty))
    let q ← arith .Odiv (.u ty) a b
    let m ← arith .Omod (.u ty) a b
    let q ← bindTemp T q
    let m ← bindTemp T m
    yield d (← arith .Oadd (.u ty) q (.Ecast (cmpE .One m (lit T 0)) T))
  | .rangeRevUsize, [r], [rt] => do
    -- `Iterator::rev`: `Rev { iter: r }`
    yield d (← mkCtor τ 0 [rt] [r])
  | .revRangeNextUsize, [rv], [rt] => do
    -- `Rev<Range<usize>>::next`: `next_back` of the range, the end stepped down
    let rangeT : Ty N := .adt (.builtin .range) [.scalar (.u .Usize)] []
    let r ← loadField rv (mField 0) (← cType rangeT)
    let s ← loadField r (mField 0) tu64
    let e ← loadField r (mField 1) tu64
    let res ← fresh (← cType τ)
    let (lt, _) ← capture do
      let e' ← bindTemp tu64 (.Ebinop .Osub e (u64 1) tu64)
      let o ← mkSome (.scalar (.u .Usize)) e'
      let r' ← mkPair2 rangeT [.scalar (.u .Usize), .scalar (.u .Usize)] s e'
      let rv' ← mkCtor rt 0 [rangeT] [r']
      set_ res (← mkTuple [optionTy (.scalar (.u .Usize)), rt] [o, rv'])
    let (ge, _) ← capture do
      let o ← mkNone (.scalar (.u .Usize))
      set_ res (← mkTuple [optionTy (.scalar (.u .Usize)), rt] [o, rv])
    emit (.Sifthenelse (cmpE .Olt s e) (seqs lt.toList) (seqs ge.toList))
    yield d res
  | .rangeStepByUsize, [r, n], [rt, _] => do
    -- `Iterator::step_by`: `StepBy { iter: r, step }`
    yield d (← mkCtor τ 0 [rt, .scalar (.u .Usize)] [r, n])
  | .stepByRangeNextUsize, [sb], [st] => do
    -- `StepBy<Range<usize>>::next`: the start, then the start advanced by the step (bounded
    -- by the end)
    let rangeT : Ty N := .adt (.builtin .range) [.scalar (.u .Usize)] []
    let r ← loadField sb (mField 0) (← cType rangeT)
    let step ← loadField sb (mField 1) tu64
    let s ← loadField r (mField 0) tu64
    let e ← loadField r (mField 1) tu64
    let res ← fresh (← cType τ)
    let (lt, _) ← capture do
      let n ← fresh tu64
      set_ n (.Ebinop .Oadd s step tu64)
      emit (.Sifthenelse (cmpE .Oge step (.Ebinop .Osub e s tu64)) (.Sset (← tempId n) e) .Sskip)
      let o ← mkSome (.scalar (.u .Usize)) s
      let r' ← mkPair2 rangeT [.scalar (.u .Usize), .scalar (.u .Usize)] n e
      let sb' ← mkCtor st 0 [rangeT, .scalar (.u .Usize)] [r', step]
      set_ res (← mkTuple [optionTy (.scalar (.u .Usize)), st] [o, sb'])
    let (ge, _) ← capture do
      let o ← mkNone (.scalar (.u .Usize))
      set_ res (← mkTuple [optionTy (.scalar (.u .Usize)), st] [o, sb])
    emit (.Sifthenelse (cmpE .Olt s e) (seqs lt.toList) (seqs ge.toList))
    yield d res
  | .sliceIter, [s], [st] | .sliceIntoIter, [s], [st] => do
    -- `[T]::iter` / `into_iter` on a slice: the slice and the index `0`
    yield d (← mkCtor τ 0 [st, .scalar (.u .Usize)] [s, u64 0])
  | .arrayIntoIter, [a], [at_] => do
    -- `into_iter` on an array: a view of its cell (the cell of the variable, or a fresh cell
    -- holding a copy), and the index `0`
    let n ← arrayLen at_
    let e ← elemOf at_
    let elemTy ← cType e
    let c ← match ent with
      | some c => pure c
      | none => copyArray at_ a
    let s ← mkSlice (.slice e) (← arrayData c elemTy n) (u64 n)
    yield d (← mkCtor τ 0 [.slice e, .scalar (.u .Usize)] [s, u64 0])
  | .sliceIterNext, [it], [itTy] => do
    -- `Iter<T>::next`: the element at the index if below the length, the index stepped
    let e ← iterElemOf itTy
    let elemTy ← cType e
    let sliceT : Ty N := .slice e
    let s ← loadField it (mField 0) (← cType sliceT)
    let i ← loadField it (mField 1) tu64
    let ptr ← loadField s mPtr (tptr elemTy)
    let len ← loadField s mLen tu64
    let res ← fresh (← cType τ)
    let (lt, _) ← capture do
      let x ← load (elemAt ptr i elemTy) elemTy
      let o ← mkSome e x
      let it' ← mkCtor itTy 0 [sliceT, .scalar (.u .Usize)] [s, .Ebinop .Oadd i (u64 1) tu64]
      set_ res (← mkTuple [optionTy e, itTy] [o, it'])
    let (ge, _) ← capture do
      let o ← mkNone e
      set_ res (← mkTuple [optionTy e, itTy] [o, it])
    emit (.Sifthenelse (cmpE .Olt i len) (seqs lt.toList) (seqs ge.toList))
    yield d res
  | .sliceIndexRange, [s, r], [st, _] => do
    -- `&s[start..end]`: the view from the start, of the length of the range
    let e ← elemOf st
    let elemTy ← cType e
    let ptr ← loadField s mPtr (tptr elemTy)
    let a ← loadField r (mField 0) tu64
    let b ← loadField r (mField 1) tu64
    yield d (← mkSlice st (ptrAdd ptr a elemTy) (.Ebinop .Osub b a tu64))
  | .arrayToSlice, [a], [at_] => do
    -- the view of the cell of an array variable, or of a fresh cell holding a copy
    let n ← arrayLen at_
    let e ← elemOf at_
    let elemTy ← cType e
    let c ← match ent with
      | some c => pure c
      | none => copyArray at_ a
    yield d (← mkSlice (.slice e) (← arrayData c elemTy n) (u64 n))
  | .arrayIndexMut, _, _ | .sliceIndexMut, _, _ | .vecIndexMut, _, _ =>
    throw "an `index_mut` primitive outside a borrow"
  | _, _, _ => throw s!"the primitive {reprStr p} is not a statement (type {reprStr τ})"

/-- The entry of a variable of type `τ` bound to the value `v` (`Mem.bindVar`): a fresh cell
holding a copy for an array, the value in a fresh temporary otherwise -/
def bindVar (τ : Ty N) (v : expr) : M N VarInfo := do
  match ← resolve τ with
  | .array _ _ => do pure (.temp (← copyArray τ v))
  | _ => do pure (.temp (← bindTemp (← cType τ) v))

mutual
  /-- Bind the variables of a pattern to the components of the value `v` -/
  partial def bindPat : {α : Ty N} → {Δ : List (Ty N)} → Pat N α Δ → expr → M N (List VarInfo)
    | α, _, .var, v => do pure [← bindVar α v]
    | _, _, .ignore, _ => pure []
    | _, _, .tuple (tys := tys) ps, v => bindPats tys ps v 0

  partial def bindPats (all : List (Ty N)) : {tys : List (Ty N)} → {Δ : List (Ty N)} →
      Pats N tys Δ → expr → Nat → M N (List VarInfo)
    | _, _, .nil, _, _ => pure []
    | _, _, .cons p ps, v, i => do
      let a ← bindPat p (← tupleProj all v i)
      let b ← bindPats all ps v (i + 1)
      pure (a ++ b)
end

/-- Bind the fields of the variant `v` of the ADT at `p` (of type `t`) to fresh variables -/
def bindFields (t : Ty N) (v : Nat) (tys : List (Ty N)) (p : expr) : M N (List VarInfo) := do
  let mut out := []
  let single ← (do
    match ← resolve t with
    | .adt T _ _ => pure ((TypeRef.variants T).length == 1)
    | _ => pure true)
  let sty ← pointee (typeof p)
  for h : i in [0:tys.length] do
    let fty ← cType tys[i]
    let e ← if single then pure (field p sty (mField i) fty)
      else do
        let vid ← payloadType s!"{mangle (← resolve t)}__v{v}" tys
        pure (.Efield (.Efield (deref p sty) (mVariant v) (.Tstruct vid noattr)) (mField i) fty)
    out := out ++ [← bindVar tys[i] (← load e fty)]
  pure out

/-- Bind the pattern of a borrow: the element to `x`, the backward function to its borrow
information -/
def bindBorrowPat : {α : Ty N} → {Δ : List (Ty N)} → Pat N α Δ → expr → BorrowInfo →
    M N (List VarInfo)
  | _, _, .tuple (.cons px (.cons pb .nil)), x, b => do
    let vs ← bindPat px x
    match patIsVar pb with
    | some true => pure (vs ++ [.borrow b])
    | some false => pure vs
    | none => throw "unexpected pattern for the backward function of a borrow"
  | _, _, .ignore, _, _ => pure []
  | _, _, _, _, _ => throw "unexpected pattern for a borrow"

/-- The cases `0 …` of a switch, each a branch; `default: abort()` -/
def labeled : List statement → Nat → labeled_statements
  | [], _ => .LScons none (.Scall none (.Evar (ident_ gAbort) (.Tfunction [] tvoid cc_default)) []) .LSnil
  | s :: ss, i => .LScons (some (zOfNat i)) s (labeled ss (i + 1))

/-- The cell of the first argument of a call, when it is an array variable: the primitives
`arrayToSlice` and `arrayIntoIter` view it in place (`Mem.primM`, `ent`) -/
def cellOfHead {Γ : List (Ty N)} {tys : List (Ty N)} (ctx : Ctx) : IExprs N F G σ Γ tys → M N (Option expr)
  | .cons (τ := τ) (.var v) _ => do
    match ← lookup ctx v with
    | .temp e =>
      match ← resolve τ with
      | .array _ _ => pure (some e)
      | _ => pure none
    | _ => pure none
  | _ => pure none

/-- The operands of a primitive which views its first argument in place: the array variable
is not copied out -/
def exprsForPrim {Γ : List (Ty N)} {tys : List (Ty N)} (ctx : Ctx) (p : Prim) (es : IExprs N F G σ Γ tys) :
    M N (Option expr × List expr) := do
  match p with
  | .arrayToSlice | .arrayIntoIter =>
    match ← cellOfHead ctx es with
    | some c => pure (some c, [c])
    | none => do pure (none, ← genExprs ctx es)
  | _ => do pure (none, ← genExprs ctx es)

mutual
  /-- Generate a statement, its value going to `d` (`Stmt.execM`, clause for clause) -/
  partial def genStmt {Γ : List (Ty N)} {τ : Ty N} (ctx : Ctx) (d : Dest) :
      Stmt N F G σ Γ τ → M N Unit
    | .pure e => do yield d (← genExpr ctx e)
    | .ret e => do yield d (← genExpr ctx e)
    -- a failure of the model: outside the contract (a panic of the source)
    | .fail _ _ => abort
    | .letVal e p k => do
      let v ← genExpr ctx e
      let vs ← bindPat p v
      genStmt (ctx.extend vs) d k
    | .letStmt (α := α) s p k => do
      let t ← fresh (← cType α)
      genStmt ctx (.assign t) s
      let vs ← bindPat p t
      genStmt (ctx.extend vs) d k
    | .bindStmt (α := α) s p k => do
      let t ← fresh (← cType α)
      genStmt ctx (.assign t) s
      let vs ← bindPat p t
      genStmt (ctx.extend vs) d k
    | .call f targs cargs inputs τ _ _ args => do
      match f with
      | .crate fn => do
        let as ← genExprs ctx args
        yield d (← callCrate fn targs cargs inputs (.result τ) as)
      | .prim p => do
        let (ent, as) ← exprsForPrim ctx p args
        fallPrim d p targs inputs τ ent as
    | .global g targs cargs τ _ => do yield d (← callGlobal g targs cargs (.result τ))
    | .scalarBinop op ty a b => do
      let (a, b) ← genExpr2 ctx a b
      yield d (← uncheckedOp op ty a b)
    | .neg ty a => do
      let a ← genExpr ctx a
      let p := promoTy (.i ty)
      let r ← liftExcept (scalarTy (.i ty))
      let e : expr := .Eunop .Oneg a p
      yield d (if narrow (.i ty) then .Ecast e r else e)
    -- an assertion of the model: outside the contract when it fails
    | .assert _ => yield d (lit tu8 0)
    | .ite c t e => do
      let c ← genCond ctx c
      let (st, _) ← capture (genStmt ctx d t)
      let (se, _) ← capture (genStmt ctx d e)
      emit (.Sifthenelse c (seqs st.toList) (seqs se.toList))
    | .switch T (inst := _) targs cargs shape _ scrut brs => do
      let s ← genExpr ctx scrut
      let t : Ty N := .adt T targs cargs
      if shape.length == 1 then
        genBranches ctx d t s false 0 brs
      else
        let tag ← loadField s mTag tu32
        let (cases, _) ← capture (genBranches ctx d t s true 0 brs)
        emit (.Sswitch tag (labeled cases.toList 0))
    | .loop (α := α) (β := β) p init body => do
      let st ← fresh (← cType α)
      set_ st (← genExpr ctx init)
      let cf ← fresh (← cType (.controlFlow α β))
      let (bs, _) ← capture do
        let vs ← bindPat p st
        genStmt (ctx.extend vs) (.assign cf) body
        let tag ← loadField cf mTag tu32
        let (exit, _) ← capture do
          yield d (← loadField cf mDone (← cType β))
          emit .Sbreak
        let cfS ← pointee (typeof cf)
        emit (.Sifthenelse (cmpE .Oeq tag (lit tu32 0))
          (.Sset (← tempId st) (field cf cfS mCont (← cType α))) (seqs exit.toList))
      emit (.Sloop (seqs bs.toList) .Sskip)
    | .borrow m _ _ inputs _ _ args p k => do
      match m, inputs with
      | .arraySlice, [at_] => do
        -- the whole array as a slice (`borrowM`): a view of a new cell holding a copy of the
        -- array; the backward function holds the array itself, by value
        let as ← genExprs ctx args
        let a := as.getD 0 (u64 0)
        let c ← copyArray at_ a
        let n ← arrayLen at_
        let e ← elemOf at_
        let elemTy ← cType e
        let x ← mkSlice (.slice e) (← arrayData c elemTy n) (u64 n)
        let vs ← bindBorrowPat p x (← borrowArrayInfo m at_ a (u64 0))
        genStmt (ctx.extend vs) d k
      | .arraySubslice, [at_, _] => do
        -- the elements of a range of an array: a view of a new cell holding a copy of the
        -- array, at the start of the range; the backward function holds the array and the start
        let as ← genExprs ctx args
        let a := as.getD 0 (u64 0)
        let r := as.getD 1 (u64 0)
        let c ← copyArray at_ a
        let n ← arrayLen at_
        let e ← elemOf at_
        let elemTy ← cType e
        let s ← loadField r (mField 0) tu64
        let e' ← loadField r (mField 1) tu64
        let x ← mkSlice (.slice e) (ptrAdd (← arrayData c elemTy n) s elemTy) (.Ebinop .Osub e' s tu64)
        let vs ← bindBorrowPat p x (← borrowArrayInfo m at_ a s)
        genStmt (ctx.extend vs) d k
      | _, [ct, _] => do
        -- the element and its setter: for an array, the array of the borrow is a value (a
        -- copy); for a slice or a vector, the view
        let as ← genExprs ctx args
        let c := as.getD 0 (u64 0)
        let i ← bindTemp tu64 (as.getD 1 (u64 0))
        let (ptr, _, elemTy) ← elemsOf ct c
        let x ← load (elemAt ptr i elemTy) elemTy
        let b ← match m with
          | .array => borrowArrayInfo m ct c i
          | _ => pure { kind := m, cont := c, idx := i, elemTy }
        let vs ← bindBorrowPat p x b
        genStmt (ctx.extend vs) d k
      | _, _ => throw "unexpected arguments of a borrow"

  /-- The branches of a `switch` on the ADT at `scrut` (of type `t`): the fields of the variant
  `i` bound, then the branch -/
  partial def genBranches {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N}
      (ctx : Ctx) (d : Dest) (t : Ty N) (scrut : expr) (tagged : Bool) (i : Nat) :
      SBranches N F G σ Γ shape τ → M N Unit
    | .nil => pure ()
    | .cons (Δ := Δ) b bs => do
      let (ss, _) ← capture do
        let vs ← bindFields t i Δ scrut
        genStmt (ctx.extend vs) d b
        if tagged then emit .Sbreak
      if tagged then emit (seqs ss.toList) else replay ss
      genBranches ctx d t scrut tagged (i + 1) bs

end

/-! ## Functions and programs -/

/-- The output of the generator for one function instance -/
structure FnOut where
  name : String
  /-- The function, when it is generated -/
  fn : Option (ident × Clight.function) := none
  ok : Bool
  /-- When the function is not generated: the stage which refuses it, and every cause -/
  refusal : String := ""
  causes : List String := []

/-- The function `name` with the compiled body `s`: the parameters are temporaries; a parameter
of array type is copied into a cell of the callee (`Mem.bindParams`) -/
def functionOf {Γ : List (Ty N)} {τ : Ty N} (name : String) (s : Stmt N F G σ Γ τ) :
    M N (ident × Clight.function) := do
  let mut params : List (ident × type) := []
  let mut vars : List VarInfo := []
  modify fun st => { st with stmts := #[], temps := #[], nextTemp := 1 }
  for h : i in [0:Γ.length] do
    let ty ← cType Γ[i]
    let p ← fresh ty
    params := params ++ [(← tempId p, ty)]
    vars := vars ++ [← bindVar Γ[i] p]
  let retTy ← cType τ.value
  modify fun st => { st with retTy }
  let id ← needProto name (params.map (·.2)) retTy
  genStmt { vars } .ret s
  let st ← get
  let body := seqs st.stmts.toList
  -- the temporaries: those after the parameters
  let temps := st.temps.toList.filter fun (i, _) => !params.any (·.1 == i)
  let fn : Clight.function :=
    { fn_return := retTy, fn_callconv := cc_default, fn_params := params, fn_vars := [], fn_temps := temps, fn_body := body }
  pure (id, fn)

/-- Compile and generate one function instance (as `CPrint.printFunction`): `e` is the deep
term, `tenv`/`cenv` the interpretation of its parameters, `summ` the summaries of the functions
of the crate. The tables are threaded through. -/
def genFunction [DecidableEq N] {Γ : List (Ty N)} {τ : Ty N} (summ : F → List Bool → Mem.Summary)
    (tables : Tables N) (tenv : List (Ty N)) (cenv : List CArg) (name : String)
    (e : Expr N F G σ Γ τ) : FnOut × Tables N :=
  match compile e with
  | .error _ =>
    ({ name, ok := false, refusal := "not compiled", causes := ((blockers e).map (·.cause)).eraseDups },
     tables)
  | .ok s =>
    letI : Mem.TVars N := tvarsOf (instBits tenv) tenv
    match Mem.ownFn summ s with
    | .error v =>
      ({ name, ok := false, refusal := "not printed", causes := [s!"ownership: {reprStr v}"] }, tables)
    | .ok _ =>
    if !Mem.lifeFn summ s then
      ({ name, ok := false, refusal := "not printed", causes := ["lifetime: a view of a local outlives it"] }, tables)
    else
    match (functionOf name s).run { tables, tenv, cenv } with
    | .ok (fn, st) => ({ name, fn := some fn, ok := true }, st.tables)
    | .error msg => ({ name, ok := false, refusal := "not printed", causes := [msg] }, tables)

/-- The runtime helpers CompCert's instruction selection requires every program to declare -/
def helperDecls : List (ident × String × List type × type) :=
  let tdouble : type := .Tfloat .F64 noattr
  let tfloat : type := .Tfloat .F32 noattr
  [(ident_ 3, "__compcert_i64_dtos", [tdouble], ti64),
   (ident_ 4, "__compcert_i64_dtou", [tdouble], ti64),
   (ident_ 5, "__compcert_i64_stod", [ti64], tdouble),
   (ident_ 6, "__compcert_i64_utod", [ti64], tdouble),
   (ident_ 7, "__compcert_i64_stof", [ti64], tfloat),
   (ident_ 8, "__compcert_i64_utof", [ti64], tfloat),
   (ident_ 9, "__compcert_i64_sdiv", [ti64, ti64], ti64),
   (ident_ 10, "__compcert_i64_udiv", [ti64, ti64], ti64),
   (ident_ 11, "__compcert_i64_smod", [ti64, ti64], ti64),
   (ident_ 12, "__compcert_i64_umod", [ti64, ti64], ti64),
   (ident_ 13, "__compcert_i64_shl", [ti64, tint], ti64),
   (ident_ 14, "__compcert_i64_shr", [ti64, tint], ti64),
   (ident_ 15, "__compcert_i64_sar", [ti64, tint], ti64),
   (ident_ 16, "__compcert_i64_umulh", [ti64, ti64], ti64),
   (ident_ 17, "__compcert_i64_smulh", [ti64, ti64], ti64)]

/-- A Coq string -/
def rocqOfString (s : String) : Foundation.RocqString.Rocq.Coq.Strings.String.string :=
  s.toList.foldr (fun c acc => .String c.toNat.toUInt8 acc) .EmptyString

abbrev GDef := ident × globdef Clight.fundef type

/-- The declarations every program has: `malloc`, `abort`, the helpers -/
def fixedDecls : List GDef :=
  [(ident_ gMalloc, .Gfun (.External .EF_malloc [tu64] tvoidp cc_default)),
   (ident_ gAbort, .Gfun (.External (.EF_external (rocqOfString "abort")
      (signature_of_type [] tvoid cc_default)) [] tvoid cc_default))] ++
  helperDecls.map fun (id, name, args, res) =>
    (id, .Gfun (.External (.EF_runtime (rocqOfString name) (signature_of_type args res cc_default))
      args res cc_default))

/-- The names of the fixed globals, for the bridge and the C text -/
def fixedNames : List (Nat × String) :=
  [(gMalloc, "malloc"), (gAbort, "abort"), (gMain, "main")] ++ helperDecls.map fun (id, name, _, _) => (identNat id, name)

/-- The output of `program` -/
structure Report where
  /-- The program, when its composites build -/
  prog : Option Clight.program
  /-- The definitions, the composites and the public functions, for a harness to extend -/
  defs : List GDef
  types : List composite_definition
  /-- The idents of the globals, by C name (the fixed ones included) -/
  names : List (Nat × String)
  /-- The prototypes of the functions (by C name): the argument and result types -/
  protos : List Proto
  generated : Nat
  total : Nat
  failures : Array String
  notes : Array String := #[]
  nodes : Array Closure.Node := #[]

/-- The Clight program of the definitions `defs` with the composites `types` -/
def mkProgram (defs : List GDef) (types : List composite_definition) (main : ident) (pub : List ident) :
    Except String Clight.program :=
  match h : build_composite_env types with
  | .OK env => pure { prog_defs := defs, prog_public := pub, prog_main := main, prog_types := types, prog_comp_env := env, prog_comp_env_eq := h }
  | .Error e => throw s!"the composites do not build: {PrintCErr e}"
where
  PrintCErr (e : List Common.Errors.errcode) : String :=
    String.join (e.map fun
      | .MSG s => String.join ((rocqChars s).map fun c => c.toString)
      | .CTX p => s!"<{posToNat p}>"
      | .POS p => s!"@{posToNat p}")
  rocqChars : Foundation.RocqString.Rocq.Coq.Strings.String.string → List Char
    | .EmptyString => []
    | .String c rest => Char.ofNat c.toNat :: rocqChars rest

/-- Generate the instances of the functions of the crate reachable from the closed ones and
from `entries`, and assemble the program (as `CPrint.program`); `main` is the ident of a
`main` a harness provides (`0` for none: the program then has no main, for the checks only) -/
partial def genProgram [DecidableEq N] (fns : List (AnyDeep N F G))
    (entries : List (String × List (Ty N) × List CArg)) : Report := Id.run do
  let closed := fns.filter fun f => f.nTypes == 0 && f.nConsts == 0
  let mut work : List (Instance N) :=
    closed.map (fun f => ⟨f.name, [], []⟩) ++ entries.map (fun (n, ts, cs) => ⟨n, ts, cs⟩)
  let mut seen : List String := []
  let mut outs : Array FnOut := #[]
  let mut failures : Array String := #[]
  let (table, stable) := memOracle fns
  let summ : F → List Bool → Mem.Summary := summaryOf table
  let mut tables : Tables N := {}
  let mut nodes : Array Closure.Node := #[]
  let keyOf (i : Instance N) : String := funName i.base i.targs i.cargs
  repeat
    match work with
    | [] => break
    | inst :: rest =>
      work := rest
      let key := keyOf inst
      if seen.contains key then continue
      seen := key :: seen
      let some f := fns.find? (·.name == inst.base) | continue
      if inst.targs.length != f.nTypes || inst.cargs.length != f.nConsts then
        failures := failures.push s!"{key}: wrong number of arguments for {f.name}"
        nodes := nodes.push { name := key, refusal := "not printed", causes := ["wrong number of arguments"] }
        continue
      let before := tables.instances.size
      let (o, t) := genFunction summ tables inst.targs inst.cargs key f.e
      tables := t
      outs := outs.push o
      let callees := refInstances f.e inst.targs inst.cargs
      nodes := nodes.push { name := key, refusal := o.refusal, causes := o.causes,
                            callees := callees.map keyOf }
      if o.ok then
        work := work ++ (tables.instances.toList.drop before)
      else
        failures := failures.push s!"{o.name}: {o.refusal} ({", ".intercalate o.causes})"
  let defs : List GDef := fixedDecls ++ (outs.toList.filterMap fun o => o.fn.map fun (id, fn) => (id, .Gfun (.Internal fn)))
  -- the callees without a body: declared as externals (the program then links nothing for them)
  let defined := defs.map (·.1)
  let externs : List GDef := tables.protos.toList.filterMap fun p =>
    if defined.contains p.id then none
    else some (p.id, .Gfun (.External (.EF_external (rocqOfString p.name) (signature_of_type p.args p.ret cc_default))
      p.args p.ret cc_default))
  let defs := defs ++ externs
  let types := tables.comps.toList.map (·.def_)
  let names := fixedNames ++ tables.gids.map fun (n, g) => (g, n)
  let notes := if stable then #[] else
    #["the summaries of the functions reached no fixpoint: nothing is assumed of the callees"]
  let prog := match mkProgram defs types (ident_ gAbort) [] with
    | .ok p => some p
    | .error _ => none
  pure { prog, defs, types, names, protos := tables.protos.toList, generated := (outs.filter (·.ok)).size, total := outs.size, failures, notes, nodes }

end

/-! ## A harness: a `main` checking the values of calls

For the differential tests: `main` calls the functions on values built from `TVal`s, compares
the results with the expected values, and returns the number of failures. The values are built
and compared from the Clight types of the prototypes and the composites of the program. -/

/-- A value: a scalar; the elements of an array; the fields of a tuple, a structure or an
enumeration (the tag first, then the payloads; the fields past the list are neither built nor
checked); the result of an earlier check, at a path of member indices -/
inductive TVal where
  | nat (n : Nat)
  | arr (xs : List TVal)
  | tup (xs : List TVal)
  | ref (k : Nat) (path : List Nat)
  deriving Repr

structure Check where
  fn : String
  args : List TVal
  expect : TVal
  deriving Repr

section
/-- The composite of a struct type -/
def compOf (ty : type) : M Unit CompDef := do
  match ty with
  | .Tstruct id _ =>
    match (← get).tables.comps.find? (fun c => identNat c.id == identNat id) with
    | some c => pure c
    | none => throw s!"unknown composite s{identNat id}"
  | _ => throw "not a struct type"

def membersOf (c : CompDef) : List member :=
  match c.def_ with
  | .Composite _ _ ms _ => ms

/-- The member `i` of the struct at the lvalue `lv` (of type `sty`): its lvalue and its type -/
def memberAt (lv : expr) (sty : type) (i : Nat) : M Unit (expr × type) := do
  let c ← compOf sty
  match (membersOf c)[i]? with
  | some (.Member_plain f fty) => pure (.Efield lv f fty, fty)
  | some _ => throw "unexpected member"
  | none => throw s!"no member {i} in s{identNat c.id}"

/-- The value at a path of member indices from the value `e` of type `ty`: through the
pointers, into the inline structs -/
def atPath (ty : type) (e : expr) : List Nat → M Unit (type × expr)
  | [] => pure (ty, e)
  | i :: path => do
    let (lv, sty) ← match ty with
      | .Tpointer sty _ => pure (deref e sty, sty)
      | .Tstruct _ _ => pure (e, ty)
      | _ => throw "a path into a scalar"
    let (m, mty) ← memberAt lv sty i
    match mty with
    | .Tstruct _ _ => atPath mty m path
    | .Tarray elemTy _ _ =>
      match path with
      | j :: rest => atPath elemTy (← load (elemAt m (u64 j) elemTy) elemTy) rest
      | [] => throw "a path ending at an array"
    | _ => atPath mty (← load m mty) path

mutual
  /-- The expression of a value of type `ty` (a block for the composites) -/
  partial def buildVal (results : List (type × expr)) (ty : type) (v : TVal) : M Unit expr := do
    match ty, v with
    | _, .ref k path =>
      let some (rty, r) := results[k]? | throw s!"no result {k} yet"
      let (_, e) ← atPath rty r path
      pure e
    | .Tpointer sty _, _ =>
      let p ← malloc ty (sizeOfStruct sty)
      buildInto results (deref p sty) sty v
      pure p
    | _, .nat n => pure (lit ty n)
    | _, _ => throw s!"a composite value at a scalar type: {reprStr v}"

  /-- Build the value `v` into the struct at the lvalue `lv` -/
  partial def buildInto (results : List (type × expr)) (lv : expr) (sty : type) (v : TVal) : M Unit Unit := do
    let c ← compOf sty
    match membersOf c, v with
    | [.Member_plain f (.Tarray elemTy _ _)], .arr xs =>
      let data : expr := .Efield lv f (.Tarray elemTy (zOfNat (max xs.length 1)) noattr)
      for h : i in [0:xs.length] do
        emit (.Sassign (elemAt data (u64 i) elemTy) (← buildVal results elemTy xs[i]))
    | ms, .tup xs =>
      for h : i in [0:xs.length] do
        match ms[i]? with
        | some (.Member_plain f (.Tstruct vid a)) => buildInto results (.Efield lv f (.Tstruct vid a)) (.Tstruct vid a) xs[i]
        | some (.Member_plain f fty) => emit (.Sassign (.Efield lv f fty) (← buildVal results fty xs[i]))
        | _ => throw s!"no member {i} in s{identNat c.id}"
    | _, _ => throw s!"a value of the wrong shape for s{identNat c.id}: {reprStr v}"

  /-- An expression of type `int`, `1` when the value `e` of type `ty` is `v` -/
  partial def checkVal (results : List (type × expr)) (ty : type) (e : expr) (v : TVal) : M Unit expr := do
    match ty, v with
    | .Tpointer sty _, _ => checkAt results (deref e sty) sty v
    | _, .nat n => pure (cmpE .Oeq e (lit ty n))
    | _, _ => throw s!"a composite value at a scalar type: {reprStr v}"

  /-- `1` when the struct at the lvalue `lv` holds `v` -/
  partial def checkAt (results : List (type × expr)) (lv : expr) (sty : type) (v : TVal) : M Unit expr := do
    let c ← compOf sty
    let ok ← fresh tint
    set_ ok (lit tint 1)
    let fail (r : expr) : M Unit Unit := do
      emit (.Sifthenelse (.Eunop .Onotbool r tint) (.Sset (← tempId ok) (lit tint 0)) .Sskip)
    match membersOf c, v with
    | [.Member_plain f (.Tarray elemTy _ _)], .arr xs =>
      let data : expr := .Efield lv f (.Tarray elemTy (zOfNat (max xs.length 1)) noattr)
      for h : i in [0:xs.length] do
        let x ← load (elemAt data (u64 i) elemTy) elemTy
        fail (← checkVal results elemTy x xs[i])
    | ms, .tup xs =>
      for h : i in [0:xs.length] do
        match ms[i]? with
        | some (.Member_plain f (.Tstruct vid a)) => fail (← checkAt results (.Efield lv f (.Tstruct vid a)) (.Tstruct vid a) xs[i])
        | some (.Member_plain f fty) => fail (← checkVal results fty (← load (.Efield lv f fty) fty) xs[i])
        | _ => throw s!"no member {i} in s{identNat c.id}"
    | _, _ => throw s!"a value of the wrong shape for s{identNat c.id}: {reprStr v}"
    pure ok
end

/-- `main`: the checks, the number of failures returned -/
def mainOf (protos : List Proto) (checks : List Check) : M Unit Clight.function := do
  let fails ← fresh tint
  set_ fails (lit tint 0)
  let mut results : List (type × expr) := []
  for ch in checks do
    let some pr := protos.find? (·.name == ch.fn) | throw s!"no function {ch.fn} in the program"
    unless pr.args.length == ch.args.length do throw s!"{ch.fn}: {pr.args.length} arguments expected"
    let mut args := []
    for h : i in [0:pr.args.length] do
      args := args ++ [← buildVal results pr.args[i] (ch.args.getD i (.nat 0))]
    let r ← fresh pr.ret
    emit (.Scall (some (← tempId r)) (.Evar pr.id (.Tfunction pr.args pr.ret cc_default)) args)
    results := results ++ [(pr.ret, r)]
    let ok ← checkVal results pr.ret r ch.expect
    emit (.Sifthenelse (.Eunop .Onotbool ok tint) (.Sset (← tempId fails) (.Ebinop .Oadd fails (lit tint 1) tint)) .Sskip)
  emit (.Sreturn (some fails))
  let st ← get
  pure { fn_return := tint, fn_callconv := cc_default, fn_params := [], fn_vars := [], fn_temps := st.temps.toList, fn_body := seqs st.stmts.toList }

/-- The program of a report with a `main` running the checks -/
def withMain (r : Report) (checks : List Check) : Except String Clight.program := do
  let tables : Tables Unit := { comps := r.types.toArray.mapIdx fun i d => ⟨s!"c{i}", (match d with | .Composite id _ _ _ => id), d⟩ }
  let (fn, _) ← (mainOf r.protos checks).run { tables }
  mkProgram (r.defs ++ [(ident_ gMain, .Gfun (.Internal fn))]) r.types (ident_ gMain) [ident_ gMain]

end

end ClightPilot.Gen

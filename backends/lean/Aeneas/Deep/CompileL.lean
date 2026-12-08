module
public import Aeneas.Deep.Basic
public import Aeneas.Deep.IR
public import Aeneas.Deep.Unchecked
public import Aeneas.Deep.Compile
public import Aeneas.Deep.CPrint
public import Aeneas.Deep.L.Syntax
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
  deriving Repr, Inhabited

mutual
  /-- The number of words -/
  def Layout.size : Layout → Nat
    | .word => 1
    | .tuple ls => Layout.sizes ls
    | .adt tagged vs => (if tagged then 1 else 0) + Layout.sizess vs
    | .cf a b => 1 + a.size + b.size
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

section
variable {N : Type} [TypeNames N] [Repr N]

mutual
  /-- The layout of a closed type, `prev` being the layout of the fields of an ADT (one
  level of nesting less) -/
  def layoutAt (prev : Ty N → E Layout) : Ty N → E Layout
    | .scalar (.u .U128) | .scalar (.i .I128) => throw "128-bit scalars are not supported"
    | .scalar _ | .bool | .unit | .char => pure .word
    | .tuple tys => do pure (.tuple (← layoutsAt prev tys))
    | .controlFlow a b => do pure (.cf (← layoutAt prev a) (← layoutAt prev b))
    | t@(.adt T targs cargs) =>
      if !T.representable then throw s!"unrepresentable type {reprStr t}"
      else do
        let fields ← mapE (fun fs => mapE (fun φ => prev (subst targs cargs φ)) fs) (TypeRef.variants T)
        pure (.adt ((TypeRef.variants T).length > 1) fields)
    | .var i => throw s!"type variable T{i}"
    -- the values of a `Result` type are never represented: a statement of that type
    -- yields the words of its value (`Ty.value`)
    | .result _ => throw "Result type"
    | .array _ _ | .slice _ => throw "arrays and slices are not supported (phase L.4)"
    | .str => throw "strings are not supported"
    | .arrow _ _ => throw "closures are not supported"
  def layoutsAt (prev : Ty N → E Layout) : List (Ty N) → E (List Layout)
    | [] => pure []
    | τ :: tys => do pure ((← layoutAt prev τ) :: (← layoutsAt prev tys))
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

/-- The name of the division routine of an operation, if it is one -/
def divCall : ScalarBinop → Option String
  | .div => some "__udiv64"
  | .rem => some "__urem64"
  | _ => none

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

/-! ## The compiler -/

section
variable {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] {σ : TyEnv}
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

/-- `resolve a` is the (resolved) descriptor `b` -/
def checkTy (st : St N) (a b : Ty N) : E Unit :=
  if Ty.beq (st.resolve a) b then pure ()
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
  let signed ← cmpSigned resolve α
  let (a, b, st, ss) ← two va vb
  let (a, b) := if swap then (b, a) else (a, b)
  pure (.cmp (cmpOf signed c) a b, st, ss)

/-- A comparison as a word -/
def cmpW (resolve : Ty N → Ty N) (α : Ty N) (c : String) (va vb : Val N) (swap : Bool) :
    E (L.Expr × St N × List L.Stmt) := do
  let signed ← cmpSigned resolve α
  let (a, b, st, ss) ← two va vb
  let (a, b) := if swap then (b, a) else (a, b)
  pure (.cmpw (cmpOf signed c) a b, st, ss)

/-- The words of a constructed value: the tag, zeros for the variants before `v`, the
values of the fields, zeros for the variants after -/
def ctorVals (tagged : Bool) (vs : List (List Layout)) (v : Nat) (fields : List L.Expr) : List L.Expr :=
  (if tagged then [word v] else []) ++ List.replicate (Layout.sizess (vs.take v)) (word 0) ++
    fields ++ List.replicate (Layout.sizess (vs.drop (v + 1))) (word 0)

def bitop : ScalarBitop → L.BinOp
  | .and => .and
  | .or => .or
  | .xor => .xor

def boolop : BoolBinop → L.BinOp
  | .and => .and
  | .or => .or
  | .xor => .xor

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
  | .prim p => throw s!"the primitive {reprStr p} is not in the scalar fragment"

mutual
  /-- The value of a pure expression -/
  def expr {Γ : List (Ty N)} {τ : Ty N} (st : St N) (ctx : Ctx) :
      IExpr N F G σ Γ τ → E (Val N)
    | .var v => do pure { vals := vars (← lookup ctx v), st }
    | .appVar _ _ => throw "closures are not supported"
    | .uscalarLit ty n _ => do check64 (.u ty); pure { vals := [word n], st }
    | .iscalarLit ty n _ => do check64 (.i ty); pure { vals := [word (wordOfInt n)], st }
    | .boolLit b => pure { vals := [word (if b then 1 else 0)], st }
    | .unitLit => pure { vals := [word 0], st }
    | .scalarBitop op ty a b => do
      check64 ty
      let va ← expr st ctx a
      let vb ← expr va.st ctx b
      let (a, b, st, ss) ← two va vb
      pure { stmts := ss, vals := [.bin (bitop op) a b], st }
    | .bitNot ty a => do
      check64 ty
      let (a, st, ss) ← one (← expr st ctx a)
      let all := if isSigned ty then 2 ^ 64 - 1 else 2 ^ (bitsOf ty) - 1
      pure { stmts := ss, vals := [.bin .xor a (word all)], st }
    | .cast src tgt a => do
      check64 src; check64 tgt
      let (a, st, ss) ← one (← expr st ctx a)
      pure { stmts := ss, vals := [norm tgt a], st }
    | .castFromBool tgt a => do check64 tgt; expr st ctx a
    | .boolBinop op a b => do
      let va ← expr st ctx a
      let vb ← expr va.st ctx b
      let (a, b, st, ss) ← two va vb
      pure { stmts := ss, vals := [.bin (boolop op) a b], st }
    | .boolNot a => do
      let (a, st, ss) ← one (← expr st ctx a)
      pure { stmts := ss, vals := [.bin .xor a (word 1)], st }
    | .bne (α := α) (inst := _) a b => do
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
      let n ← slots st.resolve τ
      let (ls, st) := fresh st n
      let vt ← expr st ctx t
      let ve ← expr vt.st ctx e
      pure { stmts := ss ++ [.ite c (seqOf (vt.stmts ++ sets ls vt.vals)) (seqOf (ve.stmts ++ sets ls ve.vals))],
             vals := vars ls, st := ve.st }
    | .tuple es => exprs st ctx es
    | .array .. => throw "arrays are not supported (phase L.4)"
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
      checkTy st τ (subst targs' cargs' (GlobalNames.ty (N := N) g))
      let (name, st) := crateInst st (ctorName g) targs cargs
      let (ss, ls, st) := callTo st name n []
      pure { stmts := ss, vals := vars ls, st }
    | .call f targs cargs inputs output _ _ args => do
      checkSig st f targs cargs inputs output
      match f with
      | .crate _ => call (← exprs st ctx args) f targs cargs output
      | .prim _ => throw "a primitive as a pure call"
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

mutual
  /-- The statements of a statement of the IR, its value going to `d` -/
  def stmt {Γ : List (Ty N)} {τ : Ty N} (st : St N) (ctx : Ctx) (d : Dest) :
      Stmt N F G σ Γ τ → E (List L.Stmt × St N)
    | .pure (τ := τ) e => do
      -- a `Result`-typed pure expression would be a value without a layout
      if τ.isResult then throw "a pure expression in Result"
      let v ← expr st ctx e
      pure (v.stmts ++ yield d v.vals, v.st)
    | .ret e => do
      let v ← expr st ctx e
      pure (v.stmts ++ yield d v.vals, v.st)
    | .fail _ _ => pure ([.abort (word 0)], st)
    | .letVal (α := α) e p k => do
      -- the bound value has a layout (its variables are related to their locals)
      let _ ← slots st.resolve α
      let v ← expr st ctx e
      let (ss, ls, st) := materialize v.st v.vals
      let vs ← bindPat st.resolve p ls
      let (sk, st) ← stmt st (vs ++ ctx) d k
      pure (v.stmts ++ ss ++ sk, st)
    | .letStmt (α := α) s p k | .bindStmt (α := α) s p k => do
      let (ls, st) := fresh st (← slots st.resolve α)
      let (ss, st) ← stmt st ctx (.locals ls) s
      let vs ← bindPat st.resolve p ls
      let (sk, st) ← stmt st (vs ++ ctx) d k
      pure (ss ++ sk, st)
    | .call f targs cargs inputs τ _ _ args => do
      checkSig st f targs cargs inputs (.result τ)
      let v ← call (← exprs st ctx args) f targs cargs τ
      pure (v.stmts ++ yield d v.vals, v.st)
    | .global g targs cargs τ _ => do
      let n ← slots st.resolve τ
      let (targs', cargs') := resolveArgs st targs cargs
      checkTy st (.result τ) (subst targs' cargs' (GlobalNames.ty (N := N) g))
      let (name, st) := crateInst st (ctorName g) targs cargs
      let (ss, ls, st) := callTo st name n []
      pure (ss ++ yield d (vars ls), st)
    | .scalarBinop op ty a b => do
      check64 ty
      check64 (op.rhsTy ty)
      let va ← expr st ctx a
      let vb ← expr va.st ctx b
      let (a, b, st, ss) ← two va vb
      match divCall op with
      | some f =>
        if isSigned ty then throw "signed division is not supported"
        let (sc, ls, st) := callTo st f 1 [a, b]
        pure (ss ++ sc ++ yield d (vars ls), st)
      | none => pure (ss ++ yield d [← scalarOp op ty a b], st)
    | .neg ty a => do
      check64 (.i ty)
      let (a, st, ss) ← one (← expr st ctx a)
      pure (ss ++ yield d [norm (.i ty) (.bin .sub (word 0) a)], st)
    | .assert _ => pure (yield d [word 0], st)
    | .ite c t e => do
      let (c, st, ss) ← cond st ctx c
      let (st', st) ← stmt st ctx d t
      let (se, st) ← stmt st ctx d e
      pure (ss ++ [.ite c (seqOf st') (seqOf se)], st)
    | .switch T (inst := _) targs cargs shape _ scrut brs => do
      checkShape st T targs cargs shape 0
      let (tagged, vs) ← adtLayout st.resolve T targs cargs
      let v ← expr st ctx scrut
      let (ss, ls, st) := materialize v.st v.vals
      let (sb, st) ← branches st ctx d tagged vs ls 0 brs
      pure (v.stmts ++ ss ++ sb, st)
    | .loop (α := α) (β := β) p init body => do
      let na ← slots st.resolve α
      let nb ← slots st.resolve β
      let v ← expr st ctx init
      let (ss, stl, st) := materialize v.st v.vals
      let vs ← bindPat st.resolve p stl
      let (cf, st) := fresh st (1 + na + nb)
      let (sb, st) ← stmt st (vs ++ ctx) (.locals cf) body
      let update := sets stl (vars ((cf.drop 1).take na))
      let done := yield d (vars (cf.drop (1 + na))) ++ [.brk]
      let w : L.Stmt := .while (.cmp .eq (word 0) (word 0))
        (seqOf (sb ++ [.ite (.cmp .eq (.var cf.head!) (word 0)) (seqOf update) (seqOf done)]))
      pure (v.stmts ++ ss ++ [w], st)
    | .borrow .. => throw "borrows are not supported (phase L.4)"
  termination_by structural s => s

  /-- The branches of a `switch` on the locals `ls` of the scrutinee, whose layout is
  `(tagged, vs)`, from variant `i` on -/
  def branches {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N}
      (st : St N) (ctx : Ctx) (d : Dest) (tagged : Bool) (vs : List (List Layout))
      (ls : List Nat) (i : Nat) : SBranches N F G σ Γ shape τ → E (List L.Stmt × St N)
    | .nil => pure ([], st)
    | .cons b bs => do
      let (off, sizes) := variantOffset tagged vs i
      let (sb, st) ← stmt st (fieldLocals ls off sizes ++ ctx) d b
      if tagged then
        let (rest, st) ← branches st ctx d tagged vs ls (i + 1) bs
        pure ([.ite (.cmp .eq (.var ls.head!) (word i)) (seqOf sb) (seqOf rest)], st)
      else pure (sb, st)
  termination_by structural brs => brs
end

/-- The context of the parameters of a function: the first locals, the slots of each
parameter in order; and their number -/
def paramCtx (resolve : Ty N → Ty N) (Γ : List (Ty N)) : E (Ctx × Nat) := do
  let ls ← mapE (layout resolve) Γ
  pure (fieldLocals (List.range (Layout.sizes ls)) 0 (ls.map Layout.size), Layout.sizes ls)

/-- The L function of a compiled body, and the instances it calls -/
def compileFn (resolve : Ty N → Ty N) (resolveC : CArg → CArg) {Γ : List (Ty N)} {τ : Ty N}
    (s : Stmt N F G σ Γ τ) : E (L.FunDecl × List (String × List (Ty N) × List CArg)) := do
  let (ctx, np) ← paramCtx resolve Γ
  let (body, st) ← stmt { next := np, resolve, resolveC } ctx .ret s
  pure ({ nparams := np, nlocals := st.next, body := seqOf body }, st.insts)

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
variable {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N]
  [Repr N] [Repr F] [Repr G] [DecidableEq N]

/-- The outcome of compiling a crate: the program, the functions not compiled (with the
reason), and the instances which are recursive (the correctness theorem of phase L excludes
them, by the order of its call graph) -/
structure Outcome where
  prog : L.Prog
  failures : List String
  recursive : List String

/-- Compile the functions of a crate: the closed ones, then the instances they reach (a
worklist, as the C printer) -/
partial def compileCrate (fns : List (AnyDeep N F G)) : Outcome := Id.run do
  let closed := fns.filter fun f => f.nTypes == 0 && f.nConsts == 0
  let mut work : List (String × List (Ty N) × List CArg) := closed.map fun f => (f.name, [], [])
  let mut seen : List String := []
  let mut prog : L.Prog := []
  let mut failures : List String := []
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
        match compileFn resolve resolveC s with
        | .error m => failures := failures ++ [s!"{name}: not compiled to L ({m})"]
        | .ok (fd, insts) =>
          prog := prog ++ [(name, fd)]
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
  pure { prog := prog ++ [("__udiv64", udiv), ("__urem64", urem)], failures, recursive }

end

end Aeneas.Deep.CompileL

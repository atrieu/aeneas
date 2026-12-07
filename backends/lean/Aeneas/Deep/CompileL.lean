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
words, one per *slot* of its type (`slots`): a scalar, a boolean, a unit are one slot; a
tuple the concatenation of its components; an ADT a tag (when it has several variants)
then the fields of every variant in order; a `ControlFlow` a tag then both payloads.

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

/-! ## Slots -/

section
variable {N : Type} [TypeNames N] [Repr N] (resolve : Ty N → Ty N)

/-- The number of words of a value of this type (`fuel` bounds the nesting of the ADTs: a
recursive type is unrepresentable) -/
partial def slotsF (fuel : Nat) (t : Ty N) : E Nat :=
  match resolve t with
  | .scalar (.u .U128) | .scalar (.i .I128) => throw "128-bit scalars are not supported"
  | .scalar _ | .bool | .unit | .char => pure 1
  | .tuple tys => do pure (← tys.mapM (slotsF fuel)).sum
  | .controlFlow a b => do pure (1 + (← slotsF fuel a) + (← slotsF fuel b))
  | .result τ => slotsF fuel τ
  | .adt T targs cargs =>
    match T with
    | .builtin .vec | .builtin .sliceIter => throw "vectors and slice iterators are not supported"
    | _ => do
      if fuel == 0 then throw s!"recursive type {reprStr t}"
      let variants := (TypeRef.variants T).map (·.map (subst targs cargs))
      if variants.isEmpty then throw s!"opaque type {reprStr t}"
      let sizes ← variants.mapM fun fs => do pure (← fs.mapM (slotsF (fuel - 1))).sum
      pure ((if variants.length > 1 then 1 else 0) + sizes.sum)
  | .var i => throw s!"type variable T{i}"
  | .array _ _ | .slice _ => throw "arrays and slices are not supported (phase L.4)"
  | .str => throw "strings are not supported"
  | .arrow _ _ => throw "closures are not supported"

def slots (t : Ty N) : E Nat := slotsF resolve 8 t

/-- The offset of the fields of variant `v` of an ADT in its words, and their sizes -/
def variantLayout (T : TypeRef N) (targs : List (Ty N)) (cargs : List CArg) (v : Nat) :
    E (Nat × List Nat) := do
  let variants := (TypeRef.variants T).map (·.map (subst targs cargs))
  let sizes ← variants.mapM fun fs => fs.mapM (slotsF resolve 7)
  let before := (sizes.take v).map (·.sum)
  pure ((if variants.length > 1 then 1 else 0) + before.sum, sizes.getD v [])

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
  [Repr N] [Repr F] [Repr G]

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

/-- The scalar type of a comparison, or `none` for a boolean -/
def cmpSigned (resolve : Ty N → Ty N) (α : Ty N) : E Bool :=
  match resolve α with
  | .scalar ty => pure (isSigned ty)
  | .bool | .char => pure false
  | _ => throw "comparison of a non-scalar value"

mutual
  /-- The value of a pure expression -/
  partial def expr {Γ : List (Ty N)} {τ : Ty N} (st : St N) (ctx : Ctx) :
      IExpr N F G σ Γ τ → E (Val N)
    | .var v => do pure { vals := vars (← lookup ctx v), st }
    | .appVar _ _ => throw "closures are not supported"
    | .uscalarLit _ n _ => pure { vals := [word n], st }
    | .iscalarLit _ n _ => pure { vals := [word (wordOfInt n)], st }
    | .boolLit b => pure { vals := [word (if b then 1 else 0)], st }
    | .unitLit => pure { vals := [word 0], st }
    | .scalarBitop op _ a b => do
      let (a, b, st, ss) ← two st ctx a b
      pure { stmts := ss, vals := [.bin (match op with | .and => .and | .or => .or | .xor => .xor) a b], st }
    | .bitNot ty a => do
      let (a, st, ss) ← one st ctx a
      let all := if isSigned ty then 2 ^ 64 - 1 else 2 ^ (bitsOf ty) - 1
      pure { stmts := ss, vals := [.bin .xor a (word all)], st }
    | .cast _ tgt a => do
      let (a, st, ss) ← one st ctx a
      if bitsOf tgt ≥ 128 then throw "128-bit scalars are not supported"
      pure { stmts := ss, vals := [norm tgt a], st }
    | .castFromBool _ a => expr st ctx a
    | .boolBinop op a b => do
      let (a, b, st, ss) ← two st ctx a b
      pure { stmts := ss, vals := [.bin (match op with | .and => .and | .or => .or | .xor => .xor) a b], st }
    | .boolNot a => do
      let (a, st, ss) ← one st ctx a
      pure { stmts := ss, vals := [.bin .xor a (word 1)], st }
    | .bne (inst := _) a b => do
      let (a, b, st, ss) ← two st ctx a b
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
      let sets (v : Val N) := v.stmts ++ (ls.zip v.vals).map fun (l, e) => L.Stmt.set l e
      pure { stmts := ss ++ [.ite c (seqOf (sets vt)) (seqOf (sets ve))], vals := vars ls, st := ve.st }
    | .tuple es => exprs st ctx es
    | .array .. => throw "arrays are not supported (phase L.4)"
    | .ctor T v (elim := _) (inst := _) targs cargs _ _ args => do
      let as ← exprs st ctx args
      let variants := (TypeRef.variants T).map (·.map (subst targs cargs))
      let mut out : List L.Expr := if variants.length > 1 then [word v] else []
      for u in List.range variants.length do
        if u == v then out := out ++ as.vals
        else
          let (_, sizes) ← variantLayout st.resolve T targs cargs u
          out := out ++ (List.replicate sizes.sum (word 0))
      pure { as with vals := out }
    | .proj T f (elim := _) (inst := _) targs cargs τ _ e => do
      let v ← expr st ctx e
      let (off, sizes) ← variantLayout st.resolve T targs cargs 0
      let start := off + (sizes.take f).sum
      let n ← slots st.resolve τ
      pure { v with vals := (v.vals.drop start).take n }
    | .global g targs cargs τ _ => do
      let n ← slots st.resolve τ
      let (name, st) := crateInst st (ctorName g) targs cargs
      let (ss, ls, st) := callTo st name n []
      pure { stmts := ss, vals := vars ls, st }
    | .call f targs cargs _ output _ _ args => call st ctx f targs cargs output args
    | .continue_ α β e => do
      let v ← expr st ctx e
      let _ := α
      pure { v with vals := word 0 :: v.vals ++ List.replicate (← slots st.resolve β) (word 0) }
    | .break_ α β e => do
      let v ← expr st ctx e
      let _ := β
      pure { v with vals := word 1 :: List.replicate (← slots st.resolve α) (word 0) ++ v.vals }

  /-- Two sub-expressions in order (their statements first) -/
  partial def two {Γ : List (Ty N)} {α β : Ty N} (st : St N) (ctx : Ctx)
      (a : IExpr N F G σ Γ α) (b : IExpr N F G σ Γ β) : E (L.Expr × L.Expr × St N × List L.Stmt) := do
    let va ← expr st ctx a
    let vb ← expr va.st ctx b
    let [a] := va.vals | throw "scalar expected"
    let [b] := vb.vals | throw "scalar expected"
    pure (a, b, vb.st, va.stmts ++ vb.stmts)

  partial def one {Γ : List (Ty N)} {α : Ty N} (st : St N) (ctx : Ctx)
      (a : IExpr N F G σ Γ α) : E (L.Expr × St N × List L.Stmt) := do
    let va ← expr st ctx a
    let [a] := va.vals | throw "scalar expected"
    pure (a, va.st, va.stmts)

  partial def exprs {Γ : List (Ty N)} {tys : List (Ty N)} (st : St N) (ctx : Ctx) :
      IExprs N F G σ Γ tys → E (Val N)
    | .nil => pure { vals := [], st }
    | .cons e es => do
      let v ← expr st ctx e
      let vs ← exprs v.st ctx es
      pure { stmts := v.stmts ++ vs.stmts, vals := v.vals ++ vs.vals, st := vs.st }

  /-- A condition of L -/
  partial def cond {Γ : List (Ty N)} (st : St N) (ctx : Ctx) :
      ICond N F G σ Γ → E (L.Cond × St N × List L.Stmt)
    | .bool b => do
      let (b, st, ss) ← one st ctx b
      pure (.cmp .ne b (word 0), st, ss)
    | .not c => do
      let (c, st, ss) ← cond st ctx c
      pure (.not c, st, ss)
    | .eq (α := α) (inst := _) a b => scalarCmp st ctx α "eq" a b false
    | .lt (α := α) (ord := _) (inst := _) a b => scalarCmp st ctx α "lt" a b false
    | .le (α := α) (ord := _) (inst := _) a b => scalarCmp st ctx α "le" a b false
    | .gt (α := α) (ord := _) (inst := _) a b => scalarCmp st ctx α "lt" a b true
    | .ge (α := α) (ord := _) (inst := _) a b => scalarCmp st ctx α "le" a b true

  partial def scalarCmp {Γ : List (Ty N)} {α : Ty N} (st : St N) (ctx : Ctx) (α' : Ty N)
      (c : String) (a b : IExpr N F G σ Γ α) (swap : Bool) : E (L.Cond × St N × List L.Stmt) := do
    let signed ← cmpSigned st.resolve α'
    let (a, b, st, ss) ← two st ctx a b
    let (a, b) := if swap then (b, a) else (a, b)
    pure (.cmp (cmpOf signed c) a b, st, ss)

  /-- A condition as a word (`decide`) -/
  partial def condW {Γ : List (Ty N)} (st : St N) (ctx : Ctx) :
      ICond N F G σ Γ → E (L.Expr × St N × List L.Stmt)
    | .bool b => one st ctx b
    | .not c => do
      let (c, st, ss) ← condW st ctx c
      pure (.bin .xor c (word 1), st, ss)
    | c => do
      let (c, st, ss) ← cond st ctx c
      match c with
      | .cmp cm a b => pure (.cmpw cm a b, st, ss)
      | _ => throw "unexpected condition"

  /-- A call: the crate functions and the primitives of the fragment -/
  partial def call {Γ : List (Ty N)} {inputs : List (Ty N)} (st : St N) (ctx : Ctx) (f : FunRef F)
      (targs : List (Ty N)) (cargs : List CArg) (output : Ty N) (args : IExprs N F G σ Γ inputs) :
      E (Val N) := do
    let as ← exprs st ctx args
    match f with
    | .crate fn => do
      let n ← slots st.resolve output
      let (name, st) := crateInst as.st (ctorName fn) targs cargs
      let (ss, ls, st) := callTo st name n as.vals
      pure { stmts := as.stmts ++ ss, vals := vars ls, st }
    | .prim .lift => pure as
    | .prim p => throw s!"the primitive {reprStr p} is not in the scalar fragment"
end

/-- The destination of the value of a statement -/
inductive Dest where
  | ret
  | locals (ls : List Nat)
  | discard

def yield (d : Dest) (v : List L.Expr) : List L.Stmt :=
  match d with
  | .ret => [.ret v]
  | .locals ls => (ls.zip v).map fun (l, e) => .set l e
  | .discard => []

/-- Bind the variables of a pattern over a value, slot by slot: the locals of each -/
partial def bindPat (resolve : Ty N → Ty N) : {α : Ty N} → {Δ : List (Ty N)} → Pat N α Δ →
    List Nat → E (List (List Nat))
  | _, _, .var, ls => pure [ls]
  | _, _, .ignore, _ => pure []
  | .tuple tys, _, .tuple ps, ls => bindPats resolve tys ps ls
where
  bindPats (resolve : Ty N → Ty N) : (tys : List (Ty N)) → {Δ : List (Ty N)} → Pats N tys Δ →
      List Nat → E (List (List Nat))
    | _, _, .nil, _ => pure []
    | τ :: tys, _, .cons p ps, ls => do
      let n ← slots resolve τ
      let a ← bindPat resolve (α := τ) p (ls.take n)
      let b ← bindPats resolve tys ps (ls.drop n)
      pure (a ++ b)

mutual
  /-- The statements of a statement of the IR, its value going to `d` -/
  partial def stmt {Γ : List (Ty N)} {τ : Ty N} (st : St N) (ctx : Ctx) (d : Dest) :
      Stmt N F G σ Γ τ → E (List L.Stmt × St N)
    | .pure e | .ret e => do
      let v ← expr st ctx e
      pure (v.stmts ++ yield d v.vals, v.st)
    | .fail _ _ => pure ([.abort (word 0)], st)
    | .letVal e p k => do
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
    | .call f targs cargs _ τ _ _ args => do
      let v ← call st ctx f targs cargs τ args
      pure (v.stmts ++ yield d v.vals, v.st)
    | .global g targs cargs τ _ => do
      let n ← slots st.resolve τ
      let (name, st) := crateInst st (ctorName g) targs cargs
      let (ss, ls, st) := callTo st name n []
      pure (ss ++ yield d (vars ls), st)
    | .scalarBinop op ty a b => do
      let (a, b, st, ss) ← two st ctx a b
      match divCall op with
      | some f =>
        if isSigned ty then throw "signed division is not supported"
        let (sc, ls, st) := callTo st f 1 [a, b]
        pure (ss ++ sc ++ yield d (vars ls), st)
      | none => pure (ss ++ yield d [← scalarOp op ty a b], st)
    | .neg ty a => do
      let (a, st, ss) ← one st ctx a
      pure (ss ++ yield d [norm (.i ty) (.bin .sub (word 0) a)], st)
    | .assert _ => pure (yield d [word 0], st)
    | .ite c t e => do
      let (c, st, ss) ← cond st ctx c
      let (st', st) ← stmt st ctx d t
      let (se, st) ← stmt st ctx d e
      pure (ss ++ [.ite c (seqOf st') (seqOf se)], st)
    | .switch T (inst := _) targs cargs shape _ scrut brs => do
      let v ← expr st ctx scrut
      let (ss, ls, st) := materialize v.st v.vals
      let (sb, st) ← branches st ctx d T targs cargs ls (shape.length > 1) 0 brs
      pure (v.stmts ++ ss ++ sb, st)
    | .loop (α := α) (β := β) p init body => do
      let v ← expr st ctx init
      let (ss, stl, st) := materialize v.st v.vals
      let vs ← bindPat st.resolve p stl
      let na ← slots st.resolve α
      let nb ← slots st.resolve β
      let (cf, st) := fresh st (1 + na + nb)
      let (sb, st) ← stmt st (vs ++ ctx) (.locals cf) body
      let update := (stl.zip ((cf.drop 1).take na)).map fun (l, c) => L.Stmt.set l (.var c)
      let done := yield d (vars (cf.drop (1 + na))) ++ [.brk]
      let w : L.Stmt := .while (.cmp .eq (word 0) (word 0))
        (seqOf (sb ++ [.ite (.cmp .eq (.var cf.head!) (word 0)) (seqOf update) (seqOf done)]))
      pure (v.stmts ++ ss ++ [w], st)
    | .borrow .. => throw "borrows are not supported (phase L.4)"

  partial def branches {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N}
      (st : St N) (ctx : Ctx) (d : Dest) (T : TypeRef N) (targs : List (Ty N)) (cargs : List CArg)
      (ls : List Nat) (tagged : Bool) (i : Nat) :
      SBranches N F G σ Γ shape τ → E (List L.Stmt × St N)
    | .nil => pure ([], st)
    | .cons (Δ := Δ) b bs => do
      let (off, sizes) ← variantLayout st.resolve T targs cargs i
      -- the fields of the variant, as locals of the scrutinee
      let mut vs : List (List Nat) := []
      let mut pos := off
      for n in sizes do
        vs := vs ++ [(ls.drop pos).take n]
        pos := pos + n
      let _ := Δ
      let (sb, st) ← stmt st (vs ++ ctx) d b
      if tagged then
        let (rest, st) ← branches st ctx d T targs cargs ls tagged (i + 1) bs
        pure ([.ite (.cmp .eq (.var ls.head!) (word i)) (seqOf sb) (seqOf rest)], st)
      else pure (sb, st)
end

/-- The L function of a compiled body, and the instances it calls -/
def compileFn (resolve : Ty N → Ty N) (resolveC : CArg → CArg) {Γ : List (Ty N)} {τ : Ty N}
    (s : Stmt N F G σ Γ τ) : E (L.FunDecl × List (String × List (Ty N) × List CArg)) := do
  let mut ctx : Ctx := []
  let mut np := 0
  for t in Γ do
    let n ← slots resolve t
    ctx := ctx ++ [(List.range n).map (· + np)]
    np := np + n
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
  [Repr N] [Repr F] [Repr G]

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

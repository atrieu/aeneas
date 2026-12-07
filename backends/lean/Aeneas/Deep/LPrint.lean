module
public import Aeneas.Deep.Basic
public import Aeneas.Deep.IR
public import Aeneas.Deep.Unchecked
public import Aeneas.Deep.Compile
public import Aeneas.Deep.CPrint
@[expose] public section

/-! # A printer of the IR to L (the con-agua pilot)

L is the low-level language of con-agua (https://github.com/leanprover/con-agua), whose
compiler to x86-64 is verified against the Kraken x64 semantics. This printer renders the
scalar fragment of the IR as L text, in the program-file format of con-agua's `e2e-l`
(`ConAgua/E2E/Ser.lean`: one `fn NAME NPARAMS NLOCALS BODY` per line, bodies as
S-expressions), which `e2e-l run` interprets with L's reference semantics and
`e2e-l asm` compiles to x64. It is the pilot of `PLAN-compiler.md`, §7b (the con-agua
alternative to phase M): what it covers, what it costs, what is missing.

**Values.** L has one type, the 64-bit word, and no structs: a value of the IR is a list
of words, one per *slot* of its type: a scalar, a boolean, a unit are one slot; a tuple
the concatenation of its components; an ADT a tag (when it has several variants) then the
fields of every variant in order (a sum laid out as a product; `Option<u64>` is `[tag, v]`);
a `ControlFlow` a tag then both payloads. Arrays, slices, vectors, strings and 128-bit
scalars are outside the fragment (they need the arena of phase M).

**Scalars.** Unsigned scalars of a width `w < 64` are masked after `+ - * <<` and casts;
signed ones are kept sign-extended to 64 bits (so that L's signed comparisons apply) and
re-extended after the same operations; `>>` on a signed scalar is the arithmetic shift,
computed as `((x + 2^63) >> k) - (2^63 >> k)`. L has no division: `/` and `%` call
`__udiv64`/`__urem64`, binary long divisions emitted with the program (signed division
is outside the fragment). This is `Stmt.execU`: wrapping arithmetic, no checks; `assert`
prints nothing, `fail` prints `abort`.

**Functions.** The parameters are the first locals, one per slot; every binding gets
fresh locals; a function returns the slots of its value (`ret` of several words, L's
several results); a call is a statement whose results go to fresh locals. A loop is
`while true` over the state's locals, the body's `ControlFlow` value in locals of its own,
`brk` on `done`. Only the closed functions are printed (no instances). -/

namespace Aeneas.Deep.LPrint

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.Compile
open CPrint (AnyDeep Report ctorName)

/-! ## Slots -/

section
variable {N : Type} [TypeNames N] [Repr N]

/-- The number of words of a value of this type (closed types only; `fuel` bounds the
nesting of the ADTs, a recursive type being unrepresentable) -/
partial def slotsF (fuel : Nat) (t : Ty N) : Except String Nat :=
  match t with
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
  | .array _ _ | .slice _ => throw "arrays and slices are not supported (phase M)"
  | .str => throw "strings are not supported"
  | .arrow _ _ => throw "closures are not supported"

def slots (t : Ty N) : Except String Nat := slotsF 8 t

/-- The offset of the fields of variant `v` of an ADT, and their sizes -/
def variantLayout (T : TypeRef N) (targs : List (Ty N)) (cargs : List CArg) (v : Nat) :
    Except String (Nat × List Nat) := do
  let variants := (TypeRef.variants T).map (·.map (subst targs cargs))
  let sizes ← variants.mapM fun fs => fs.mapM (slotsF 7)
  let before := (sizes.take v).map (·.sum)
  pure ((if variants.length > 1 then 1 else 0) + before.sum, sizes.getD v [])

end

/-! ## The printing monad -/

structure PState where
  /-- The next free local -/
  next : Nat := 0
  /-- The statements emitted so far (S-expressions), in order -/
  stmts : Array String := #[]
  usesDiv : Bool := false
  usesRem : Bool := false

abbrev M := StateT PState (Except String)

/-- A value: one L expression per slot -/
abbrev Val := List String

def fresh (n : Nat) : M (List Nat) :=
  modifyGet fun s => ((List.range n).map (· + s.next), { s with next := s.next + n })

def emit (st : String) : M Unit := modify fun s => { s with stmts := s.stmts.push st }

/-- Run `x`, returning the statements it emits as one statement -/
def capture {α : Type} (x : M α) : M (String × α) := do
  let saved := (← get).stmts
  modify fun s => { s with stmts := #[] }
  let r ← x
  let ss := (← get).stmts
  modify fun s => { s with stmts := saved }
  pure (seqOf ss.toList, r)
where
  seqOf : List String → String
    | [] => "skip"
    | [s] => s
    | s :: ss => s!"(seq {s} {seqOf ss})"

def vars (ls : List Nat) : Val := ls.map fun i => s!"(v {i})"

/-- The slots of `v` stored into fresh locals -/
def materialize (v : Val) : M (List Nat) := do
  let ls ← fresh v.length
  for (l, e) in ls.zip v do emit s!"(set {l} {e})"
  pure ls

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

/-- The word of `e` as a value of the scalar type `ty`: masked (unsigned) or sign-extended
(signed) to the width -/
def norm (ty : ScalarTy) (e : String) : String :=
  let w := bitsOf ty
  if w ≥ 64 then e
  else
    let mask := 2 ^ w - 1
    if isSigned ty then
      let sign := 2 ^ (w - 1)
      s!"(b sub (b xor (b and {e} (c {mask})) (c {sign})) (c {sign}))"
    else s!"(b and {e} (c {mask}))"

/-- The 64-bit two's complement word of an integer -/
def wordOfInt (n : Int) : Nat := ((n % 2 ^ 64 + 2 ^ 64) % 2 ^ 64).toNat

section
variable {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] {σ : TyEnv}
  [Repr N] [Repr F] [Repr G]

/-- The naming context: the locals of every variable of `Γ`, innermost first -/
abbrev Ctx := List (List Nat)

def lookup (ctx : Ctx) {Γ : List (Ty N)} {τ : Ty N} (v : Var N Γ τ) : M (List Nat) :=
  match ctx[v.toNat]? with
  | some ls => pure ls
  | none => throw "unbound variable"

def liftE {α : Type} (x : Except String α) : M α :=
  match x with
  | .ok a => pure a
  | .error e => throw e

/-- Call `f` with the arguments `as`, the results in fresh locals -/
def callTo (f : String) (nres : Nat) (as : Val) : M (List Nat) := do
  let ls ← fresh nres
  emit s!"(call ({" ".intercalate (ls.map toString)}) {f} ({" ".intercalate as}))"
  pure ls

/-- The scalar comparison of L for a type -/
def cmpTok (signed : Bool) : String → String
  | "lt" => if signed then "slt" else "ult"
  | "le" => if signed then "sle" else "ule"
  | s => s

mutual
  /-- The value of a pure expression; the statements it needs (calls) are emitted first -/
  partial def expr {Γ : List (Ty N)} {τ : Ty N} (ctx : Ctx) : IExpr N F G σ Γ τ → M Val
    | .var v => do pure (vars (← lookup ctx v))
    | .appVar _ _ => throw "closures are not supported"
    | .uscalarLit _ n _ => pure [s!"(c {n})"]
    | .iscalarLit _ n _ => pure [s!"(c {wordOfInt n})"]
    | .boolLit b => pure [if b then "(c 1)" else "(c 0)"]
    | .unitLit => pure ["(c 0)"]
    | .scalarBitop op ty a b => do
      let [a] ← expr ctx a | throw "scalar expected"
      let [b] ← expr ctx b | throw "scalar expected"
      let _ := ty
      pure [s!"(b {match op with | .and => "and" | .or => "or" | .xor => "xor"} {a} {b})"]
    | .bitNot ty a => do
      let [a] ← expr ctx a | throw "scalar expected"
      let all := if isSigned ty then 2 ^ 64 - 1 else 2 ^ (bitsOf ty) - 1
      pure [s!"(b xor {a} (c {all}))"]
    | .cast _ tgt a => do
      let [a] ← expr ctx a | throw "scalar expected"
      if bitsOf tgt ≥ 128 then throw "128-bit scalars are not supported"
      pure [norm tgt a]
    | .castFromBool _ a => expr ctx a
    | .boolBinop op a b => do
      let [a] ← expr ctx a | throw "boolean expected"
      let [b] ← expr ctx b | throw "boolean expected"
      pure [s!"(b {match op with | .and => "and" | .or => "or" | .xor => "xor"} {a} {b})"]
    | .boolNot a => do
      let [a] ← expr ctx a | throw "boolean expected"
      pure [s!"(b xor {a} (c 1))"]
    | .bne (inst := _) a b => do
      let [a] ← expr ctx a | throw "`!=` on a non-scalar value"
      let [b] ← expr ctx b | throw "`!=` on a non-scalar value"
      pure [s!"(w ne {a} {b})"]
    | .decide c => do pure [← condW ctx c]
    | .ite (τ := τ) c t e => do
      let c ← cond ctx c
      let n ← liftE (slots τ)
      let ls ← fresh n
      let (st, _) ← capture do
        let v ← expr ctx t
        for (l, e) in ls.zip v do emit s!"(set {l} {e})"
      let (se, _) ← capture do
        let v ← expr ctx e
        for (l, e) in ls.zip v do emit s!"(set {l} {e})"
      emit s!"(if {c} {st} {se})"
      pure (vars ls)
    | .tuple es => do pure (← exprs ctx es).flatten
    | .array .. => throw "arrays are not supported (phase M)"
    | .ctor T v (elim := _) (inst := _) targs cargs fields _ args => do
      let as ← exprs ctx args
      let variants := (TypeRef.variants T).map (·.map (subst targs cargs))
      let mut out : Val := if variants.length > 1 then [s!"(c {v})"] else []
      for u in List.range variants.length do
        if u == v then out := out ++ as.flatten
        else
          let n ← liftE (variantLayout T targs cargs u)
          out := out ++ (List.replicate n.2.sum "(c 0)")
      let _ := fields
      pure out
    | .proj T f (elim := _) (inst := _) targs cargs τ _ e => do
      let v ← expr ctx e
      let (off, sizes) ← liftE (variantLayout T targs cargs 0)
      let start := off + (sizes.take f).sum
      let n ← liftE (slots τ)
      pure ((v.drop start).take n)
    | .global g targs cargs τ _ => do
      let _ := (targs, cargs)
      let n ← liftE (slots τ)
      pure (vars (← callTo (ctorName g) n []))
    | .call f _ _ _ output _ _ args => call ctx f output args
    | .continue_ α β e => do
      let v ← expr ctx e
      pure ("(c 0)" :: v ++ List.replicate (← liftE (slots β)) "(c 0)")
    | .break_ α β e => do
      let v ← expr ctx e
      pure ("(c 1)" :: List.replicate (← liftE (slots α)) "(c 0)" ++ v)

  partial def exprs {Γ : List (Ty N)} {tys : List (Ty N)} (ctx : Ctx) :
      IExprs N F G σ Γ tys → M (List Val)
    | .nil => pure []
    | .cons e es => do
      let v ← expr ctx e
      let vs ← exprs ctx es
      pure (v :: vs)

  /-- A condition of L -/
  partial def cond {Γ : List (Ty N)} (ctx : Ctx) : ICond N F G σ Γ → M String
    | .bool b => do
      let [b] ← expr ctx b | throw "boolean expected"
      pure s!"(cmp ne {b} (c 0))"
    | .not c => do pure s!"(not {← cond ctx c})"
    | .eq (α := α) (inst := _) a b => do scalarCmp ctx α "eq" a b false
    | .lt (α := α) (ord := _) (inst := _) a b => do scalarCmp ctx α "lt" a b false
    | .le (α := α) (ord := _) (inst := _) a b => do scalarCmp ctx α "le" a b false
    | .gt (α := α) (ord := _) (inst := _) a b => do scalarCmp ctx α "lt" a b true
    | .ge (α := α) (ord := _) (inst := _) a b => do scalarCmp ctx α "le" a b true

  partial def scalarCmp {Γ : List (Ty N)} {α : Ty N} (ctx : Ctx) (α' : Ty N) (c : String)
      (a b : IExpr N F G σ Γ α) (swap : Bool) : M String := do
    let signed ← match α' with
      | .scalar ty => pure (isSigned ty)
      | .bool | .char => pure false
      | _ => throw "comparison of a non-scalar value"
    let [a] ← expr ctx a | throw "scalar expected"
    let [b] ← expr ctx b | throw "scalar expected"
    let (a, b) := if swap then (b, a) else (a, b)
    pure s!"(cmp {cmpTok signed c} {a} {b})"

  /-- A condition as a word (`decide`) -/
  partial def condW {Γ : List (Ty N)} (ctx : Ctx) : ICond N F G σ Γ → M String
    | .bool b => do
      let [b] ← expr ctx b | throw "boolean expected"
      pure b
    | .not c => do pure s!"(b xor {← condW ctx c} (c 1))"
    | c => do
      -- a comparison: `(cmp C a b)` as `(w C a b)`
      let s ← cond ctx c
      pure ("(w" ++ s.drop "(cmp".length)

  /-- A call: the crate functions and the primitives of the fragment -/
  partial def call {Γ : List (Ty N)} {inputs : List (Ty N)} (ctx : Ctx) (f : FunRef F)
      (output : Ty N) (args : IExprs N F G σ Γ inputs) : M Val := do
    let as := (← exprs ctx args).flatten
    match f with
    | .crate fn => do
      let n ← liftE (slots output)
      pure (vars (← callTo (ctorName fn) n as))
    | .prim .lift => pure as
    | .prim p => throw s!"the primitive {reprStr p} is not in the scalar fragment"
end

/-- The destination of the value of a statement -/
inductive Dest where
  | ret
  | locals (ls : List Nat)
  | discard

def yield (d : Dest) (v : Val) : M Unit :=
  match d with
  | .ret => emit s!"(ret {" ".intercalate v})"
  | .locals ls => do for (l, e) in ls.zip v do emit s!"(set {l} {e})"
  | .discard => pure ()

/-- Bind the variables of a pattern over a value, slot by slot -/
partial def bindPat : {α : Ty N} → {Δ : List (Ty N)} → Pat N α Δ → List Nat → M (List (List Nat))
  | _, _, .var, ls => pure [ls]
  | _, _, .ignore, _ => pure []
  | .tuple tys, _, .tuple ps, ls => bindPats tys ps ls
where
  bindPats : (tys : List (Ty N)) → {Δ : List (Ty N)} → Pats N tys Δ → List Nat → M (List (List Nat))
    | _, _, .nil, _ => pure []
    | τ :: tys, _, .cons p ps, ls => do
      let n ← liftE (slots τ)
      let a ← bindPat (α := τ) p (ls.take n)
      let b ← bindPats tys ps (ls.drop n)
      pure (a ++ b)

/-- The unchecked scalar operation as an L expression, or (division) a call -/
def scalarOp (op : ScalarBinop) (ty : ScalarTy) (a b : String) : M String := do
  if bitsOf ty ≥ 128 then throw "128-bit scalars are not supported"
  match op with
  | .add => pure (norm ty s!"(b add {a} {b})")
  | .sub => pure (norm ty s!"(b sub {a} {b})")
  | .mul => pure (norm ty s!"(b mul {a} {b})")
  | .shl _ => pure (norm ty s!"(b shl {a} {b})")
  | .shr _ =>
    if isSigned ty then
      -- the arithmetic shift of a sign-extended word
      let h := 2 ^ 63
      pure s!"(b sub (b shr (b add {a} (c {h})) {b}) (b shr (c {h}) {b}))"
    else pure s!"(b shr {a} {b})"
  | .div =>
    if isSigned ty then throw "signed division is not supported"
    modify fun s => { s with usesDiv := true }
    pure (vars (← callTo "__udiv64" 1 [a, b])).head!
  | .rem =>
    if isSigned ty then throw "signed division is not supported"
    modify fun s => { s with usesRem := true }
    pure (vars (← callTo "__urem64" 1 [a, b])).head!

mutual
  /-- Print a statement, its value going to `d` -/
  partial def stmt {Γ : List (Ty N)} {τ : Ty N} (ctx : Ctx) (d : Dest) :
      Stmt N F G σ Γ τ → M Unit
    | .pure e | .ret e => do yield d (← expr ctx e)
    | .fail _ _ => emit "abort"
    | .letVal e p k => do
      let ls ← materialize (← expr ctx e)
      let vs ← bindPat p ls
      stmt (vs ++ ctx) d k
    | .letStmt (α := α) s p k | .bindStmt (α := α) s p k => do
      let ls ← fresh (← liftE (slots α))
      stmt ctx (.locals ls) s
      let vs ← bindPat p ls
      stmt (vs ++ ctx) d k
    | .call f _ _ _ τ _ _ args => do yield d (← call ctx f τ args)
    | .global g _ _ τ _ => do
      let n ← liftE (slots τ)
      yield d (vars (← callTo (ctorName g) n []))
    | .scalarBinop op ty a b => do
      let [a] ← expr ctx a | throw "scalar expected"
      let [b] ← expr ctx b | throw "scalar expected"
      yield d [← scalarOp op ty a b]
    | .neg ty a => do
      let [a] ← expr ctx a | throw "scalar expected"
      yield d [norm (.i ty) s!"(b sub (c 0) {a})"]
    | .assert _ => yield d ["(c 0)"]
    | .ite c t e => do
      let c ← cond ctx c
      let (st, _) ← capture (stmt ctx d t)
      let (se, _) ← capture (stmt ctx d e)
      emit s!"(if {c} {st} {se})"
    | .switch T (inst := _) targs cargs shape _ scrut brs => do
      let ls ← materialize (← expr ctx scrut)
      let tagged := shape.length > 1
      branches ctx d T targs cargs ls tagged 0 brs
    | .loop (α := α) (β := β) p init body => do
      let st ← materialize (← expr ctx init)
      let vs ← bindPat p st
      let na ← liftE (slots α)
      let nb ← liftE (slots β)
      let cf ← fresh (1 + na + nb)
      let (sb, _) ← capture do
        stmt (vs ++ ctx) (.locals cf) body
        let (sc, _) ← capture do
          for (l, c) in st.zip ((cf.drop 1).take na) do emit s!"(set {l} (v {c}))"
        let (sd, _) ← capture do
          yield d (vars (cf.drop (1 + na)))
          emit "brk"
        emit s!"(if (cmp eq (v {cf.head!}) (c 0)) {sc} {sd})"
      emit s!"(while (cmp eq (c 0) (c 0)) {sb})"
    | .borrow .. => throw "borrows are not supported (phase M)"

  partial def branches {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N}
      (ctx : Ctx) (d : Dest) (T : TypeRef N) (targs : List (Ty N)) (cargs : List CArg)
      (ls : List Nat) (tagged : Bool) (i : Nat) : SBranches N F G σ Γ shape τ → M Unit
    | .nil => pure ()
    | .cons (Δ := Δ) b bs => do
      let (off, sizes) ← liftE (variantLayout T targs cargs i)
      -- the fields of the variant, as locals of the scrutinee
      let mut vs : List (List Nat) := []
      let mut pos := off
      for n in sizes do
        vs := vs ++ [(ls.drop pos).take n]
        pos := pos + n
      let _ := Δ
      if tagged then
        let (sb, _) ← capture (stmt (vs ++ ctx) d b)
        let (rest, _) ← capture (branches ctx d T targs cargs ls tagged (i + 1) bs)
        emit s!"(if (cmp eq (v {ls.head!}) (c {i})) {sb} {rest})"
      else
        stmt (vs ++ ctx) d b
end

/-- The L function of a compiled body: `fn name nparams nlocals body` -/
def functionText {Γ : List (Ty N)} {τ : Ty N} (name : String) (s : Stmt N F G σ Γ τ) :
    M String := do
  let mut ctx : Ctx := []
  let mut np := 0
  for t in Γ do
    let n ← liftE (slots t)
    ctx := ctx ++ [(List.range n).map (· + np)]
    np := np + n
  modify fun st => { st with next := np, stmts := #[] }
  -- the first parameter is the variable `.zero`
  stmt ctx .ret s
  let body := capture.seqOf (← get).stmts.toList
  pure s!"fn {name} {np} {(← get).next} {body}"

/-- The binary long divisions (`a / b`, `a % b` on words; a zero divisor is outside the
contract: the model fails) -/
def udivText : String :=
  "fn __udiv64 2 5 (seq (set 2 (c 64)) (seq (set 3 (c 0)) (seq (set 4 (c 0)) (seq (while (cmp ne (v 2) (c 0)) (seq (set 2 (b sub (v 2) (c 1))) (seq (set 3 (b or (b shl (v 3) (c 1)) (b and (b shr (v 0) (v 2)) (c 1)))) (seq (set 4 (b or (b shl (v 4) (c 1)) (w ule (v 1) (v 3)))) (if (cmp ule (v 1) (v 3)) (set 3 (b sub (v 3) (v 1))) skip))))) (ret (v 4))))))"

def uremText : String :=
  "fn __urem64 2 4 (seq (set 2 (c 64)) (seq (set 3 (c 0)) (seq (while (cmp ne (v 2) (c 0)) (seq (set 2 (b sub (v 2) (c 1))) (seq (set 3 (b or (b shl (v 3) (c 1)) (b and (b shr (v 0) (v 2)) (c 1)))) (if (cmp ule (v 1) (v 3)) (set 3 (b sub (v 3) (v 1))) skip)))) (ret (v 3)))))"

/-- Compile and print the closed deep terms of a crate as an L program file -/
def program (fns : List (AnyDeep N F G)) : Report := Id.run do
  let mut lines : Array String := #[]
  let mut failures : Array String := #[]
  let mut st : PState := {}
  for f in fns do
    if f.nTypes != 0 || f.nConsts != 0 then continue
    match compile f.e with
    | .error u => failures := failures.push s!"# {f.name}: not compiled ({reprStr u})"
    | .ok s =>
      match (functionText f.name s).run st with
      | .ok (text, st') =>
        st := { st' with stmts := #[] }
        lines := lines.push text
      | .error msg => failures := failures.push s!"# {f.name}: not printed ({msg})"
  let printed := lines.size
  let total := lines.size + failures.size
  if st.usesDiv then lines := lines.push udivText
  if st.usesRem then lines := lines.push uremText
  let text := "\n".intercalate (lines.toList ++ failures.toList) ++ "\n"
  pure { text, printed, total, failures }

end

end Aeneas.Deep.LPrint

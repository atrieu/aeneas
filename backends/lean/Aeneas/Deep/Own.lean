module
public import Aeneas.Deep.Basic
public import Aeneas.Deep.IR
public import Aeneas.Deep.Unchecked
@[expose] public section

/-! # The ownership discipline of the views (phase M.0)

*Since phase M.4 the printer no longer runs this check*: it runs the discipline of the memory
semantics (`Mem.ownFn`, `Aeneas/Deep/MemOwn.lean`), which is proved sufficient for the stores
in place (`Mem.execM_of_execU`), and `Mem.lifeFn` (`Aeneas/Deep/MemLife.lean`) for the views
of the locals. This file is kept as the reference the two are compared with
(`build/dalek-trial/MemOwnDalek.lean`). What follows describes the check as the printer ran
it.

The C printer renders slices and vectors as views (a pointer and a length) and the stores
of the IR (the application of the backward function of a `borrow`, `sliceUpdate`,
`vecPush`, a call to a function which stores into one of its arguments) in place. The
semantics of the IR is functional: the old container is still a value after the store.
The two agree only if no variable aliasing the stored buffer is read after the store.
Rust's borrow checker guarantees it on the source and the translation preserves it; this
module checks it on the IR (`PLAN-compiler.md`, phase M.0), so that the printer refuses
the bodies on which its rendering is not justified instead of assuming the property.

The check is a conservative alias analysis over the A-normal form: every variable whose
type may hold a view or an array gets a set of *roots*, the buffers its value may alias
(a fresh root for a parameter, an allocation or a local array, the roots of the sources
for a view built from them, the union for a tuple or a structure). A store on a set of
roots *kills* every live variable aliasing them for the rest of the body; a read of a
killed variable is a violation (`useAfterStore`). A loop body is analysed with the
variables it stores into killed from the start, since it re-executes. The discipline
also catches a view of a local array flowing out of the function (`escape`: the C would
return a pointer to a local), and refuses containers of containers (`nested`), which
phase M.5 covers.

Calls need to know which arguments the callee stores into: `check` takes an oracle
`FunRef F → Nat → Bool`, which the printer computes as a fixpoint over the deep terms of
the crate (`CPrint.ownOracle`); the arguments a callee may store into are killed after
the call, and its result may alias any of its arguments. -/

namespace Aeneas.Deep.Own

open Aeneas.Std Aeneas.Deep.IR

/-- Why a body fails the discipline -/
inductive Violation where
  /-- A variable aliasing a buffer stored into is read after the store (the index of the
  variable, innermost first, at the read) -/
  | useAfterStore (v : Nat)
  /-- The same, inside the expression performing the store -/
  | readInStore (v : Nat)
  /-- A view of a local array flows out of the function -/
  | escape
  /-- The element of a container is itself a container -/
  | nested
  /-- A closure used otherwise than as the backward function of a borrow (the compiler's
  `borrowsOk` rejects it first) -/
  | closureValue
  | unbound
  deriving Repr, Inhabited

def inter (a b : List Nat) : Bool := a.any (b.contains ·)
def union (a b : List Nat) : List Nat := a ++ b.filter (!a.contains ·)

/-- The buffers a value may alias: through the views it holds (`views`), and the storage
of the arrays it holds (`storage`, copied on assignment, so a callee can not store into it
and it can not escape, but a view of it can) -/
structure Roots where
  views : List Nat := []
  storage : List Nat := []
  deriving Inhabited

def Roots.all (r : Roots) : List Nat := union r.views r.storage
def Roots.union (a b : Roots) : Roots := ⟨Own.union a.views b.views, Own.union a.storage b.storage⟩
def Roots.unions (rs : List Roots) : Roots := rs.foldl Roots.union {}

/-- What the analysis knows about a variable -/
structure VarInfo where
  roots : Roots := {}
  /-- Dead after a store into a buffer it aliases -/
  killed : Bool := false
  /-- The backward function of a borrow: the roots of the buffer its application stores
  into (`[]` for an array, whose application copies) -/
  storeRoots : Option (List Nat) := none

structure St where
  fresh : Nat := 0
  /-- The roots which are the storage of a local array (a view of them must not escape) -/
  localRoots : List Nat := []
  /-- The stores performed so far by the expressions of the statement being analysed -/
  storedNow : List Nat := []
  /-- The roots of the values of `continue_` in the loop body being analysed -/
  contRoots : Roots := {}

abbrev M := StateT St (Except Violation)

def freshRoot (isLocal : Bool) : M Nat :=
  modifyGet fun s =>
    let ls := if isLocal then s.fresh :: s.localRoots else s.localRoots
    (s.fresh, { s with fresh := s.fresh + 1, localRoots := ls })

/-- The stores of the expressions analysed since the last call, and reset -/
def takeStored : M (List Nat) :=
  modifyGet fun s => (s.storedNow, { s with storedNow := [] })

def recordStore (rs : List Nat) : M Unit :=
  modify fun s => { s with storedNow := union s.storedNow rs }

section
variable {N : Type} [TypeNames N]

/-- May a value of this type hold a view (a slice, a vector, a slice iterator)? Unresolved
type variables may. -/
partial def hasView (resolve : Ty N → Ty N) (fuel : Nat) (t : Ty N) : Bool :=
  match resolve t with
  | .var _ => true
  | .slice _ => true
  | .adt (.builtin .vec) _ _ => true
  | .adt (.builtin .sliceIter) _ _ => true
  | .tuple tys => tys.any (hasView resolve fuel)
  | .array τ _ => hasView resolve fuel τ
  | .controlFlow a b => hasView resolve fuel a || hasView resolve fuel b
  | .result τ => hasView resolve fuel τ
  | .adt T targs cargs =>
    fuel > 0 && (TypeRef.variants T).any (·.any fun f =>
      hasView resolve (fuel - 1) (subst targs cargs f))
  | _ => false

/-- May a value of this type hold an array (storage of its own, copied on assignment)? -/
partial def hasArray (resolve : Ty N → Ty N) (fuel : Nat) (t : Ty N) : Bool :=
  match resolve t with
  | .array _ _ => true
  | .slice _ | .adt (.builtin .vec) _ _ | .adt (.builtin .sliceIter) _ _ => false
  | .tuple tys => tys.any (hasArray resolve fuel)
  | .controlFlow a b => hasArray resolve fuel a || hasArray resolve fuel b
  | .result τ => hasArray resolve fuel τ
  | .adt (.builtin _) targs _ => targs.any (hasArray resolve fuel)
  | .adt T targs cargs =>
    fuel > 0 && (TypeRef.variants T).any (·.any fun f =>
      hasArray resolve (fuel - 1) (subst targs cargs f))
  | _ => false

end

section
variable {N F G : Type} [TypeNames N] [FunSigs F N] [GlobalNames G N] {σ : TyEnv}
  (oracle : F → Nat → Bool) (resolve : Ty N → Ty N)

/-- The roots of a variable of type `τ` bound to a value with roots `r`: the views it
holds alias what the value aliases (a fresh buffer when nothing is known: a parameter),
the arrays it holds are a copy -/
def rootsFor (τ : Ty N) (r : Roots) : M Roots := do
  let views ← if hasView resolve 8 τ then
      if r.views.isEmpty then pure [← freshRoot false] else pure r.views
    else pure []
  let storage ← if hasArray resolve 8 τ then pure [← freshRoot true] else pure []
  pure { views, storage }

def lookup (ctx : List VarInfo) (v : Nat) : M VarInfo :=
  match ctx[v]? with
  | some i => pure i
  | none => throw .unbound

/-- A read of a variable: its roots, unless it is dead -/
def readVar (ctx : List VarInfo) (v : Nat) : M Roots := do
  let i ← lookup ctx v
  if i.killed then throw (.useAfterStore v)
  if i.storeRoots.isSome then throw .closureValue
  if inter i.roots.all (← get).storedNow then throw (.readInStore v)
  pure i.roots

/-- The variables aliasing the buffers `S` are dead -/
def kill (S : List Nat) (ctx : List VarInfo) : List VarInfo :=
  if S.isEmpty then ctx
  else ctx.map fun i =>
    if inter i.roots.all S || (i.storeRoots.map (inter · S)).getD false then { i with killed := true }
    else i

mutual
  /-- Bind the variables of a pattern over a value of type `α` aliasing `rs` -/
  partial def bindPat : {α : Ty N} → {Δ : List (Ty N)} → Pat N α Δ → Roots → M (List VarInfo)
    | α, _, .var, rs => do pure [{ roots := ← rootsFor resolve α rs }]
    | _, _, .ignore, _ => pure []
    | _, _, .tuple ps, rs => bindPats ps rs

  partial def bindPats : {tys : List (Ty N)} → {Δ : List (Ty N)} → Pats N tys Δ → Roots →
      M (List VarInfo)
    | _, _, .nil, _ => pure []
    | τ :: _, _, .cons p ps, rs => do
      let a ← bindPat (α := τ) p rs
      let b ← bindPats ps rs
      pure (a ++ b)
end

/-- `some true` for `.var`, `some false` for `.ignore`, `none` for a tuple pattern -/
def patIsVar : {α : Ty N} → {Δ : List (Ty N)} → Pat N α Δ → Option Bool
  | _, _, .var => some true
  | _, _, .ignore => some false
  | _, _, .tuple _ => none

/-- Bind the pattern of a borrow: the element (a fresh local for the view of a copy of an
array, `as_mut_slice`) and the backward function with the roots it stores into -/
partial def bindBorrowPat : {α : Ty N} → {Δ : List (Ty N)} → Pat N α Δ → Roots →
    List Nat → M (List VarInfo)
  | _, _, .tuple (.cons px (.cons pb .nil)), elemRoots, storeRoots => do
    let xs ← bindPat resolve px elemRoots
    let bs : List VarInfo ← match patIsVar pb with
      | some true => pure [{ storeRoots := some storeRoots }]
      | some false => pure []
      | none => throw .closureValue
    pure (xs ++ bs)
  | _, _, .ignore, _, _ => pure []
  | _, _, _, _, _ => throw .closureValue

/-- A call, with the roots of its arguments: the stores it performs and the roots of its
value -/
partial def call (f : FunRef F) (output : Ty N) (rss : List Roots) : M Roots := do
  let arg (i : Nat) : Roots := rss.getD i {}
  match f with
  -- a store through the view
  | .prim .sliceUpdate | .prim .vecPush => do recordStore (arg 0).views; pure (arg 0)
  -- a copy
  | .prim .arrayUpdate | .prim .arrayRepeat => do pure { storage := [← freshRoot true] }
  | .prim .vecNew => do pure { views := [← freshRoot false] }
  -- a view of the array: of its storage, or of what it is a view of
  | .prim .arrayToSlice | .prim .arrayIntoIter => pure { views := (arg 0).all }
  | .prim .arrayIndex | .prim .sliceIndex | .prim .vecIndex => do
    if hasView resolve 8 output then throw .nested
    -- an element of an array is copied (a fresh local), the others are scalars
    rootsFor resolve output {}
  | .prim .arrayIndexMut | .prim .sliceIndexMut | .prim .vecIndexMut
  | .prim .arrayToSliceMut | .prim .arrayIndexRangeMut => throw .closureValue
  | .prim _ => pure (Roots.unions rss)
  | .crate fn => do
    -- the callee stores into the buffers its arguments are views of (the arrays are its
    -- own copies); its value may be a view of any of them. A function storing into a
    -- container returns it (the backward functions of the translation make the outputs):
    -- a callee whose output holds no view stores into nothing, whatever the oracle says.
    if hasView resolve 8 output then
      for h : i in [0:rss.length] do
        if oracle fn i then recordStore rss[i].views
    pure (Roots.union (Roots.unions rss) { views := [← freshRoot false] })

mutual
  /-- The roots of the value of a pure expression; the reads are checked and the stores
  (`appVar`) recorded -/
  partial def expr {Γ : List (Ty N)} {τ : Ty N} (ctx : List VarInfo) :
      IExpr N F G σ Γ τ → M Roots
    | .var v => readVar ctx v.toNat
    | .appVar f a => do
      let i ← lookup ctx f.toNat
      let some rs := i.storeRoots | throw .closureValue
      if i.killed then throw (.useAfterStore f.toNat)
      let _ ← expr ctx a
      recordStore rs
      pure { views := rs }
    | .uscalarLit .. | .iscalarLit .. | .boolLit _ | .unitLit => pure {}
    | .scalarBitop _ _ a b => do let _ ← expr ctx a; let _ ← expr ctx b; pure {}
    | .bitNot _ a | .cast _ _ a | .castFromBool _ a | .boolNot a => do let _ ← expr ctx a; pure {}
    | .boolBinop _ a b => do let _ ← expr ctx a; let _ ← expr ctx b; pure {}
    | .bne (inst := _) a b => do let _ ← expr ctx a; let _ ← expr ctx b; pure {}
    | .decide c => do cond ctx c; pure {}
    | .ite c t e => do
      cond ctx c
      let r1 ← expr ctx t
      let r2 ← expr ctx e
      pure (r1.union r2)
    | .tuple es => do pure (Roots.unions (← exprs ctx es))
    | .array _ _ _ es => do
      let rs ← exprs ctx es
      pure (Roots.union (Roots.unions rs) { storage := [← freshRoot true] })
    | .ctor _ _ (elim := _) (inst := _) _ _ _ _ args => do pure (Roots.unions (← exprs ctx args))
    | .proj _ _ (elim := _) (inst := _) _ _ _ _ e => expr ctx e
    | .global .. => pure {}
    | .call f _ _ _ output _ _ args => do call oracle resolve f output (← exprs ctx args)
    | .continue_ _ _ e => do
      let r ← expr ctx e
      modify fun s => { s with contRoots := s.contRoots.union r }
      pure r
    | .break_ _ _ e => expr ctx e

  partial def exprs {Γ : List (Ty N)} {tys : List (Ty N)} (ctx : List VarInfo) :
      IExprs N F G σ Γ tys → M (List Roots)
    | .nil => pure []
    | .cons e es => do
      let r ← expr ctx e
      let rs ← exprs ctx es
      pure (r :: rs)

  partial def cond {Γ : List (Ty N)} (ctx : List VarInfo) : ICond N F G σ Γ → M Unit
    | .bool b => do let _ ← expr ctx b
    | .not c => cond ctx c
    | .eq (inst := _) a b | .lt (ord := _) (inst := _) a b | .le (ord := _) (inst := _) a b
    | .gt (ord := _) (inst := _) a b | .ge (ord := _) (inst := _) a b => do
      let _ ← expr ctx a; let _ ← expr ctx b

end

/-- The roots of the state of a loop, the body being analysed as often as the roots of
its `continue_` values grow (bounded by the number of roots) -/
partial def loopRoots {Γ : List (Ty N)} {α β : Ty N} {Δ : List (Ty N)}
    (stmt : List VarInfo → Stmt N F G σ (Δ ++ Γ) (.result (.controlFlow α β)) →
      M (Roots × List Nat))
    (ctx : List VarInfo) (p : Pat N α Δ) (body : Stmt N F G σ (Δ ++ Γ) (.result (.controlFlow α β)))
    (R : Roots) (fuel : Nat) : M (Roots × Roots × List Nat) := do
  let saved ← get
  let vs ← bindPat resolve p R
  modify fun s => { s with contRoots := {} }
  let (rb, Sb) ← stmt (vs ++ ctx) body
  let Rc := (← get).contRoots
  let fresh := (← get).fresh
  let locals := (← get).localRoots
  set { saved with fresh, localRoots := locals }
  let R' := R.union Rc
  if R'.all.length == R.all.length || fuel == 0 then pure (R, rb, Sb)
  else loopRoots stmt ctx p body R' (fuel - 1)

mutual
  /-- The roots of the value of a statement and the roots it stores into -/
  partial def stmt {Γ : List (Ty N)} {τ : Ty N} (ctx : List VarInfo) :
      Stmt N F G σ Γ τ → M (Roots × List Nat)
    | .pure e | .ret e => do
      let rs ← expr oracle resolve ctx e
      pure (rs, ← takeStored)
    | .fail _ _ => pure ({}, [])
    | .letVal e p k => do
      let rs ← expr oracle resolve ctx e
      let S ← takeStored
      let vs ← bindPat resolve p rs
      let (rk, Sk) ← stmt (vs ++ kill S ctx) k
      pure (rk, union S Sk)
    | .letStmt s p k | .bindStmt s p k => do
      let (rs, S) ← stmt ctx s
      let vs ← bindPat resolve p rs
      let (rk, Sk) ← stmt (vs ++ kill S ctx) k
      pure (rk, union S Sk)
    | .call f _ _ _ τ _ _ args => do
      let rs ← call oracle resolve f τ (← exprs oracle resolve ctx args)
      pure (rs, ← takeStored)
    | .global .. => pure ({}, [])
    | .scalarBinop _ _ a b => do
      let _ ← expr oracle resolve ctx a; let _ ← expr oracle resolve ctx b
      pure ({}, ← takeStored)
    | .neg _ a => do let _ ← expr oracle resolve ctx a; pure ({}, ← takeStored)
    | .assert c => do cond oracle resolve ctx c; pure ({}, ← takeStored)
    | .ite c t e => do
      cond oracle resolve ctx c
      let S0 ← takeStored
      let (r1, S1) ← stmt ctx t
      let (r2, S2) ← stmt ctx e
      pure (r1.union r2, union S0 (union S1 S2))
    | .switch _ (inst := _) _ _ _ _ scrut brs => do
      let rs ← expr oracle resolve ctx scrut
      let S0 ← takeStored
      let (rb, Sb) ← branches ctx rs brs
      pure (rb, union S0 Sb)
    | .loop (α := α) p init body => do
      let r0 ← expr oracle resolve ctx init
      let S0 ← takeStored
      let R0 ← rootsFor resolve α r0
      let (R, rb, Sb) ← loopRoots resolve stmt ctx p body R0 16
      -- the body re-executes: the variables it stores into must not be read in it at all
      if !Sb.isEmpty then
        let vs ← bindPat resolve p R
        let _ ← stmt (vs ++ kill Sb ctx) body
      pure (rb, union S0 Sb)
    | .borrow (α := α) m _ _ _ _ _ args p k => do
      let rss ← exprs oracle resolve ctx args
      let S0 ← takeStored
      let rc := (rss.getD 0 {}).views
      -- the element and the backward function
      let (elemTy, storeRoots) ← match m, α with
        | .arraySlice, .tuple [e, _] | .arraySubslice, .tuple [e, _] => pure (e, [])
        | .array, .tuple [e, _] => pure (e, [])
        | _, .tuple [e, _] => pure (e, rc)
        | _, _ => throw .closureValue
      -- the "element" of `as_mut_slice` is the slice itself
      let wholeOrSub := m == .arraySlice || m == .arraySubslice
      if !wholeOrSub && hasView resolve 8 elemTy then throw .nested
      -- (`as_mut_slice`, `&mut a[i..j]`: a view of a copy of the array, a fresh local)
      let elemRoots : Roots ← if wholeOrSub then pure { views := [← freshRoot true] } else pure {}
      let vs ← bindBorrowPat resolve p elemRoots storeRoots
      let (rk, Sk) ← stmt (vs ++ ctx) k
      pure (rk, union S0 Sk)

  partial def branches {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N}
      (ctx : List VarInfo) (rs : Roots) :
      SBranches N F G σ Γ shape τ → M (Roots × List Nat)
    | .nil => pure ({}, [])
    | .cons (Δ := Δ) b bs => do
      let mut vs := []
      for t in Δ do
        vs := vs ++ [({ roots := ← rootsFor resolve t rs } : VarInfo)]
      let (r1, S1) ← stmt (vs ++ ctx) b
      let (r2, S2) ← branches ctx rs bs
      pure (r1.union r2, union S1 S2)
end

/-- The result of the check: the arguments the function may store into -/
structure Summary where
  mayStore : List Bool

/-- Check the body `s` of a function with parameters `Γ`; `resolve` interprets the type
variables at the instance (identity for the generic body, in which they are treated as
views) -/
def check {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G σ Γ τ) : Except Violation Summary := do
  let run : M Summary := do
    let mut ctx : List VarInfo := []
    let mut params : List (List Nat) := []
    for t in Γ do
      let rs ← rootsFor resolve t {}
      -- the first parameter is the variable `.zero`
      ctx := ctx ++ [({ roots := rs } : VarInfo)]
      params := params ++ [rs.views]
    let (rs, S) ← stmt oracle resolve ctx s
    -- a view of a local array returned: a pointer to a local in the C
    if hasView resolve 8 τ.value && inter rs.views (← get).localRoots then throw Violation.escape
    pure { mayStore := params.map (inter · S) }
  let (r, _) ← run.run {}
  pure r

end

end Aeneas.Deep.Own

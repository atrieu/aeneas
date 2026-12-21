module
public import Aeneas.Deep.Mem
public import Aeneas.Deep.MemOwn
@[expose] public section

/-! # The lifetime of the locals of the C (phase M.4)

In the memory semantics (`Stmt.execM`, `Aeneas/Deep/MemExec.lean`) a cell is never freed but
by `Vec::push`. In the C the printer writes, the cell of a variable of array type and the
cells of the temporaries (the copy an array which is not a variable is viewed through, the
copy of `as_mut_slice`) are *locals* of the block which declares them: they die with it. The
two agree only if no view of a local is used after its block. This file is the check: no
value which leaves a block (the value of a branch of a conditional or of a `switch`, of the
body of a loop, of the function) may be a view of a local of that block.

Nothing here is proved: the lifetime of the locals is part of the correspondence between the
heap of the memory semantics and the memory of the C, which the printer is trusted for
(`Aeneas/Deep/CPrint.lean`). The check is a total function by structural recursion.

**Levels.** A value has a level: `0` when it is a view of no local of the function, `d + 1`
when it may be a view of a local declared in a block of depth `d` (the body of the function
has depth `0`, a branch or a loop body one more than its statement), the deepest one. A value
which leaves a block of depth `d` must have a level of `d` at most. Only the values whose type
may hold a view have a level (`viewShape`, as in the ownership discipline), and the value of
a call to the crate has the levels of the arguments its summary says it may refer to. A
structure has the deepest level of its fields, and its fields have its level (phase M.5: a
structure is held with its fields when one of them refers to a cell). A container has the
deepest level of the elements stored into it, and an element read from it has its level
(phase M.5b). The check is the one of an instance of the body (`TVars`, phase M.5c): a value
at the type of a type parameter which holds views has a level. -/

namespace Aeneas.Deep.Mem

open Aeneas.Std Aeneas.Deep.IR

/-- What the check knows about a variable -/
structure LInfo where
  /-- The level of its value -/
  lv : Nat := 0
  /-- A variable of array type declared at depth `d`: `d + 1` (a local, a view of which has
  this level); `0` for the other variables -/
  cell : Nat := 0
  deriving Repr, Inhabited

/-- A value of level `l` leaves a block of depth `d` -/
def leave (d l : Nat) : Option Nat := if l ≤ d then some l else none

/-- The deepest level of the arguments a predicate on their positions selects -/
def argLevels (sel : Nat → Bool) : Nat → List Nat → Nat
  | _, [] => 0
  | i, l :: ls => max (if sel i then l else 0) (argLevels sel (i + 1) ls)

section
variable {N : Type} [TypeNames N] [TVars N]

/-- The variable of type `α` bound, at depth `d`, to a value of level `l` -/
def bindVarL (α : Ty N) (l d : Nat) : LInfo :=
  if isArray α then { cell := d + 1 } else { lv := if viewShape α then l else 0 }

mutual
  /-- The variables of a pattern matched against a value of level `l`, at depth `d` -/
  def bindPatL : {α : Ty N} → {Δ : List (Ty N)} → Pat N α Δ → Nat → Nat → List LInfo
    | α, _, .var, l, d => [bindVarL α l d]
    | _, _, .ignore, _, _ => []
    | _, _, .tuple ps, l, d => bindPatsL ps l d
  def bindPatsL : {tys : List (Ty N)} → {Δ : List (Ty N)} → Pats N tys Δ → Nat → Nat → List LInfo
    | _, _, .nil, _, _ => []
    | _, _, .cons p ps, l, d => bindPatL p l d ++ bindPatsL ps l d
end

/-- The variables bound, at depth `d`, to the fields of a variant of a structure of level `l`:
a field which may hold a view has the level of the structure (it is held with its fields,
phase M.5), and an array is a local -/
def bindFieldsL (Δ : List (Ty N)) (l d : Nat) : List LInfo := Δ.map fun τ => bindVarL τ l d

/-- The parameters of a function: an array is a local of the function, a view is a view of
cells of the caller -/
def paramsL (Γ : List (Ty N)) : List LInfo := Γ.map fun τ => bindVarL τ 0 0

end

section
variable {N F G : Type} [TypeNames N] [TVars N] [FunSigs F N] [GlobalNames G N] {σ : TyEnv}
  (oracle : F → List Bool → Summary)

/-- The level of the value of a call, from the levels `ls` of its arguments, at depth `d` -/
def lifeCall {Γ : List (Ty N)} {inputs : List (Ty N)} (ctx : List LInfo) (d : Nat) (f : FunRef F)
    (targs : List (Ty N)) (output : Ty N) (args : IExprs N F G σ Γ inputs) (ls : List Nat) :
    Option Nat :=
  match f with
  | .crate fn =>
    some (if viewShape output then argLevels (oracle fn (targs.map deepTy)).refers 0 ls else 0)
  | .prim p =>
    match p with
    -- a view of an array variable, or of a temporary of the current block
    | .arrayToSlice | .arrayIntoIter =>
      match args.headVar? with
      | some j => (ctx[j]?).map fun i => if i.cell = 0 then d + 1 else i.cell
      | none => some (d + 1)
    -- the view itself
    | .sliceIter | .sliceIntoIter | .sliceIterNext | .sliceIndexRange | .lift => some (ls.headD 0)
    -- the container, and the element stored into it, which may hold views (phase M.5b)
    | .sliceUpdate | .vecPush => some (ls.foldl max 0)
    -- an element which holds views is a view of what the container refers to
    | .sliceIndex | .vecIndex => some (if deepTy output then ls.headD 0 else 0)
    | _ => some 0

mutual
  /-- The level of the value of a pure expression, at depth `d`; `none` when a view outlives
  a local -/
  def lifeExpr {Γ : List (Ty N)} : {τ : Ty N} → List LInfo → Nat → IExpr N F G σ Γ τ → Option Nat
    -- the value of an array variable is a copy of the array
    | _, ctx, _, .var v => (ctx[v.toNat]?).map fun i => if i.cell = 0 then i.lv else 0
    -- the setter of a borrow gives the container back, with the element stored into it
    -- (which may hold views, phase M.5b)
    | _, ctx, d, .appVar (α := α) (β := β) f a => do
      let la ← lifeExpr ctx d a
      (ctx[f.toNat]?).map fun i => max i.lv (if (β.isSlice || β.isVec) && deepTy α then la else 0)
    | _, _, _, .uscalarLit .. => some 0
    | _, _, _, .iscalarLit .. => some 0
    | _, _, _, .boolLit _ => some 0
    | _, _, _, .unitLit => some 0
    | _, ctx, d, .scalarBitop _ _ a b => do
      let _ ← lifeExpr ctx d a
      let _ ← lifeExpr ctx d b
      pure 0
    | _, ctx, d, .bitNot _ a => do let _ ← lifeExpr ctx d a; pure 0
    | _, ctx, d, .cast _ _ a => do let _ ← lifeExpr ctx d a; pure 0
    | _, ctx, d, .castFromBool _ a => do let _ ← lifeExpr ctx d a; pure 0
    | _, ctx, d, .boolBinop _ a b => do
      let _ ← lifeExpr ctx d a
      let _ ← lifeExpr ctx d b
      pure 0
    | _, ctx, d, .boolNot a => do let _ ← lifeExpr ctx d a; pure 0
    | _, ctx, d, .bne (inst := _) a b => do
      let _ ← lifeExpr ctx d a
      let _ ← lifeExpr ctx d b
      pure 0
    | _, ctx, d, .decide c => do lifeCond ctx d c; pure 0
    -- the branches may be printed as blocks
    | _, ctx, d, .ite c t e => do
      lifeCond ctx d c
      let lt ← (lifeExpr ctx (d + 1) t).bind (leave (d + 1))
      let le ← (lifeExpr ctx (d + 1) e).bind (leave (d + 1))
      pure (max lt le)
    | _, ctx, d, .tuple es => do pure ((← lifeExprs ctx d es).foldl max 0)
    | _, ctx, d, .array _ _ _ es => do pure ((← lifeExprs ctx d es).foldl max 0)
    | _, ctx, d, .ctor _ _ (elim := _) (inst := _) _ _ _ _ args => do
      pure ((← lifeExprs ctx d args).foldl max 0)
    -- a field which may hold a view has the level of the structure
    | _, ctx, d, .proj _ _ (elim := _) (inst := _) _ _ τ _ e => do
      let l ← lifeExpr ctx d e
      pure (if viewShape τ && !isArray τ then l else 0)
    | _, _, _, .global .. => some 0
    | _, ctx, d, .call f targs _ _ output _ _ args => do
      let ls ← lifeExprs ctx d args
      lifeCall oracle ctx d f targs output args ls
    | _, ctx, d, .continue_ _ _ e => lifeExpr ctx d e
    | _, ctx, d, .break_ _ _ e => lifeExpr ctx d e

  def lifeExprs {Γ : List (Ty N)} : {tys : List (Ty N)} → List LInfo → Nat →
      IExprs N F G σ Γ tys → Option (List Nat)
    | _, _, _, .nil => some []
    | _, ctx, d, .cons e es => do
      let l ← lifeExpr ctx d e
      let ls ← lifeExprs ctx d es
      pure (l :: ls)

  def lifeCond {Γ : List (Ty N)} : List LInfo → Nat → ICond N F G σ Γ → Option Unit
    | ctx, d, .bool b => do let _ ← lifeExpr ctx d b
    | ctx, d, .not c => lifeCond ctx d c
    | ctx, d, .eq (inst := _) a b => do let _ ← lifeExpr ctx d a; let _ ← lifeExpr ctx d b
    | ctx, d, .lt (ord := _) (inst := _) a b => do let _ ← lifeExpr ctx d a; let _ ← lifeExpr ctx d b
    | ctx, d, .le (ord := _) (inst := _) a b => do let _ ← lifeExpr ctx d a; let _ ← lifeExpr ctx d b
    | ctx, d, .gt (ord := _) (inst := _) a b => do let _ ← lifeExpr ctx d a; let _ ← lifeExpr ctx d b
    | ctx, d, .ge (ord := _) (inst := _) a b => do let _ ← lifeExpr ctx d a; let _ ← lifeExpr ctx d b
end

mutual
  /-- The level of the value of a statement, at depth `d` -/
  def lifeStmt : {Γ : List (Ty N)} → {τ : Ty N} → List LInfo → Nat → Stmt N F G σ Γ τ → Option Nat
    | _, _, ctx, d, .pure e => lifeExpr oracle ctx d e
    | _, _, ctx, d, .ret e => lifeExpr oracle ctx d e
    | _, _, _, _, .fail _ _ => some 0
    | _, _, ctx, d, .letVal e p k => do
      let l ← lifeExpr oracle ctx d e
      lifeStmt (bindPatL p l d ++ ctx) d k
    | _, _, ctx, d, .letStmt s p k => do
      let l ← lifeStmt ctx d s
      lifeStmt (bindPatL p l d ++ ctx) d k
    | _, _, ctx, d, .bindStmt s p k => do
      let l ← lifeStmt ctx d s
      lifeStmt (bindPatL p l d ++ ctx) d k
    | _, _, ctx, d, .call f targs _ _ τ _ _ args => do
      let ls ← lifeExprs oracle ctx d args
      lifeCall oracle ctx d f targs τ args ls
    | _, _, _, _, .global .. => some 0
    | _, _, ctx, d, .scalarBinop _ _ a b => do
      let _ ← lifeExpr oracle ctx d a
      let _ ← lifeExpr oracle ctx d b
      pure 0
    | _, _, ctx, d, .neg _ a => do let _ ← lifeExpr oracle ctx d a; pure 0
    | _, _, ctx, d, .assert c => do lifeCond oracle ctx d c; pure 0
    -- the branches are blocks
    | _, _, ctx, d, .ite c t e => do
      lifeCond oracle ctx d c
      let lt ← (lifeStmt ctx (d + 1) t).bind (leave (d + 1))
      let le ← (lifeStmt ctx (d + 1) e).bind (leave (d + 1))
      pure (max lt le)
    | _, _, ctx, d, .switch _ (inst := _) _ _ _ _ scrut brs => do
      let l ← lifeExpr oracle ctx d scrut
      lifeBranches ctx l (d + 1) brs
    -- the body is a block, run on a state of the level of the initial state, then on one of
    -- the level of the states it gives: it must give no deeper one
    | _, _, ctx, d, .loop p init body => do
      let l0 ← lifeExpr oracle ctx d init
      let fb := fun (l : Nat) =>
        (lifeStmt (bindPatL p l (d + 1) ++ ctx) (d + 1) body).bind (leave (d + 1))
      let l1 ← fb l0
      let l2 ← fb (max l0 l1)
      if l2 ≤ max l0 l1 then pure (max l0 l1) else none
    -- the element and its setter: a view of the container; `as_mut_slice`, `&mut a[i..j]`: a
    -- view of a copy of the array, a local of the current block
    | _, _, ctx, d, .borrow m _ _ _ _ _ args p k => do
      let ls ← lifeExprs oracle ctx d args
      let l := match m with
        | .slice | .vec => ls.headD 0
        | .arraySlice | .arraySubslice => d + 1
        | .array => 0
      lifeStmt (bindPatL p l d ++ ctx) d k

  /-- The deepest level of the values of the branches of a `switch` on a structure of level
  `l`, each a block of depth `d` -/
  def lifeBranches : {Γ : List (Ty N)} → {shape : List (List (Ty N))} → {τ : Ty N} →
      List LInfo → Nat → Nat → SBranches N F G σ Γ shape τ → Option Nat
    | _, _, _, _, _, _, .nil => some 0
    | _, _, _, ctx, l, d, .cons (Δ := Δ) b bs => do
      let lb ← (lifeStmt (bindFieldsL Δ l d ++ ctx) d b).bind (leave d)
      let ls ← lifeBranches ctx l d bs
      pure (max lb ls)
end

/-- No view of a local of the function outlives it, the function included: the value of the
body is a view of no local -/
def lifeFn {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G σ Γ τ) : Bool :=
  lifeStmt oracle (paramsL Γ) 0 s == some 0

end

end Aeneas.Deep.Mem

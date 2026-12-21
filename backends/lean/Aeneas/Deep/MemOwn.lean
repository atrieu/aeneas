module
public import Aeneas.Deep.Mem
public import Aeneas.Deep.MemExec
@[expose] public section

/-! # The ownership discipline of the memory semantics (phases M.3, M.5, M.5b and M.5c)

The memory semantics (`Stmt.execM`) stores in place through the views. It computes what the
functional semantics (`Stmt.execU`) computes only if no value which refers to a stored cell is
read after the store: this file is the check, `ownStmt`, a total and pure function on the IR
(the discipline of phase M.0, `Aeneas/Deep/Own.lean`, is a `partial` function the printer
ran before phase M.4; this one is the one `Aeneas/Deep/MemCorrect.lean` proves sufficient,
and the one the printer runs).

**Roots.** Every value gets a list of *roots*, names for the cells it may refer to: a
parameter which may hold a view has its own root; a variable of array type has the root of
its cell; an allocation (a temporary an array is viewed through, an empty vector, the result
of a call) a fresh one; a value built from others the roots of what it is built from. Only the
variables whose type may hold a view keep roots (`viewShape`: slices, vectors, slice
iterators, the closures to a slice or a vector, which may be the setter of a borrow, the
tuples and `ControlFlow`s of those, and the structures and enumerations with a field of
those, at the arguments of the type; a type parameter when the instance of the body which is
checked instantiates it with a type which holds views, `TVars`, phase M.5c; everything else
is held by value in the memory model).

**Structures** (phase M.5). A structure has the roots of its fields which may hold a view; a
projection and the fields a `switch` binds have the roots of the structure, when their type
may hold a view. A field of array type is held by value: a structure of arrays and scalars
has no root, as before. The memory
semantics holds such a structure with its fields, read at the types of the fields of its
variant: where the structure has roots, the descriptors of the constructor, of the
projection and of the branches of the `switch` are checked to be those of the variants at the
arguments of the type (`ctorShape`, `projShape`, `switchShape`).

**Containers of containers** (phase M.5b). An element read from a vector or a slice whose
elements hold views (`deepTy`) has the roots of the container. An element stored into one
(`push`, `sliceUpdate`, the setter of a borrow) is moved into it: its roots are disjoint from
those of the container (`aliasedArgs`), which then has the roots of both. The operations the
memory semantics does not render on memory values are refused there (`nested`): the slice
iterators, the primitives and the borrows on arrays.

**Stores.** A store (`sliceUpdate`, `vecPush`, the application of the backward function of a
borrow on a slice or a vector, a call to a function which stores into an argument) *kills*
the variables which have one of its roots: a killed variable can not be read. Within an
expression, a value held while its siblings are evaluated (a component of a tuple, an
argument of a call) must not have a root they store into.

**Calls.** The arguments of a call to a function of the crate must have pairwise disjoint
roots. The callee is known by its summary (`Summary`, from the oracle): it stores into the
arguments the summary names, and its value may refer to the cells of those it names, or to
new ones. `ownFn` returns the summary of the body it checks. A generic function has a summary
for each instance: the oracle is asked for the callee at the type parameters which hold views
at the call (phase M.5c; `pair_swap<T>` returns a value of the model when `T` holds no view,
and a value which refers to its argument when it does).

**Loops.** The state has roots `R` and the body stores into `S`, a guess the check verifies:
the body, analysed with its state at `R` and the variables of `S` killed from the start
(it runs again), gives back a state within `R` and stores within `S`.

The descriptors of the primitives on views are checked to have the shape of their signatures
(`*_shape`): the proof reads the casts of the IR off them. -/

namespace Aeneas.Deep.Mem

open Aeneas.Std Aeneas.Deep.IR

/-- Why a body fails the discipline -/
inductive Violation where
  /-- A variable which may refer to a stored cell is read after the store (its index) -/
  | useAfterStore (v : Nat)
  /-- A store into a cell a value held by the enclosing expression may refer to -/
  | storeHeld
  /-- Two arguments of a call may refer to the same cell -/
  | aliasedArgs
  /-- The descriptors of a primitive on views do not have the shape of its signature -/
  | shape (p : String)
  /-- The roots of the state of a loop, or its stores, are not within the guess -/
  | loop
  /-- An operation on a container whose elements hold views which the memory semantics does
  not render on memory values (phase M.5b) -/
  | nested (p : String)
  | unbound
  deriving Repr, Inhabited

/-- What the check knows about a variable -/
structure VInfo where
  /-- The cells its value may refer to -/
  roots : List Nat
  /-- A variable of array type: a cell (its root), whose value is the array -/
  isArr : Bool := false
  /-- Dead after a store into a cell it may refer to -/
  killed : Bool := false
  deriving Repr, Inhabited

def inter (a b : List Nat) : Bool := a.any (b.contains ·)

/-- The variables which may refer to a cell of `S` are dead -/
def kill (S : List Nat) (ctx : List VInfo) : List VInfo :=
  ctx.map fun i => if inter i.roots S then { i with killed := true } else i

section
variable {N : Type} [TypeNames N] [TVars N]

/-- May a memory value of this type refer to a cell? An array as the cell of a variable. A
closure only as the setter of a borrow of a slice or of a vector: any other one is held by
value (the function writing back an array borrowed as a slice, for one). A structure when one
of its fields, at the arguments of the type, may (phase M.5), a field of array type apart:
a structure holds it by value. `fuel` bounds the nesting of the structures and of the tuples:
a type deeper than that is taken to. -/
def viewShapeF : Nat → Ty N → Bool
  -- a type parameter, at the instance (phase M.5c)
  | _, .var i => TVars.holds (N := N) i
  | _, .slice _ => true
  | _, .array _ _ => true
  | _, .arrow _ β => β.isSlice || β.isVec
  | 0, .adt _ _ _ => true
  | 0, .tuple _ => true
  | 0, .controlFlow _ _ => true
  | f + 1, .adt T targs cargs =>
    T.isVec || T.isSliceIter ||
      (TypeRef.variants T).any fun Δ => Δ.any fun φ =>
        !isArray (subst targs cargs φ) && viewShapeF f (subst targs cargs φ)
  | f + 1, .tuple tys => tys.any (viewShapeF f)
  | f + 1, .controlFlow a b => viewShapeF f a || viewShapeF f b
  | _, _ => false

/-- May a memory value of this type refer to a cell? -/
def viewShape (τ : Ty N) : Bool := viewShapeF 64 τ

/-- The information on a variable of type `α` bound to a value of roots `rs`: a variable of
array type is a new cell, of root `n` -/
def bindVarO (α : Ty N) (rs : List Nat) (n : Nat) : VInfo × Nat :=
  if isArray α then ({ roots := [n], isArr := true }, n + 1)
  else ({ roots := if viewShape α then rs else [] }, n)

mutual
  /-- The variables of a pattern matched against a value of roots `rs` -/
  def bindPatO : {α : Ty N} → {Δ : List (Ty N)} → Pat N α Δ → List Nat → Nat → List VInfo × Nat
    | α, _, .var, rs, n => ([(bindVarO α rs n).1], (bindVarO α rs n).2)
    | _, _, .ignore, _, n => ([], n)
    | _, _, .tuple ps, rs, n => bindPatsO ps rs n
  def bindPatsO : {tys : List (Ty N)} → {Δ : List (Ty N)} → Pats N tys Δ → List Nat → Nat →
      List VInfo × Nat
    | _, _, .nil, _, n => ([], n)
    | _, _, .cons p ps, rs, n =>
      ((bindPatO p rs n).1 ++ (bindPatsO ps rs (bindPatO p rs n).2).1, (bindPatsO ps rs (bindPatO p rs n).2).2)
end

/-- The variables bound to the fields of a variant of a structure of roots `rs` (`[]` for a
structure held by value, whose fields are values of the model: only the arrays, which are
cells, have a root then) -/
def bindFieldsO : List (Ty N) → List Nat → Nat → List VInfo × Nat
  | [], _, n => ([], n)
  | τ :: Δ, rs, n =>
    ((bindVarO τ rs n).1 :: (bindFieldsO Δ rs (bindVarO τ rs n).2).1, (bindFieldsO Δ rs (bindVarO τ rs n).2).2)

/-! ## The shapes of the primitives on views -/

variable [DecidableEq N]

/-- `arrayToSlice` and `arrayIntoIter`: an array of `τ`, the type and const-generic arguments
of the primitive being `τ` and the length -/
def arrayShape (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N)) : Bool :=
  match targs, cargs, inputs with
  | [τ], [k], [.array τ' k'] => Ty.beq τ' τ && k' == k
  | _, _, _ => false

def isSliceOf (τ : Ty N) : Ty N → Bool
  | .slice τ' => Ty.beq τ' τ
  | _ => false

def isVecOf (τ : Ty N) : Ty N → Bool
  | .adt (.builtin .vec) [τ'] [] => Ty.beq τ' τ
  | _ => false

def isIterOf (τ : Ty N) : Ty N → Bool
  | .adt (.builtin .sliceIter) [τ'] [] => Ty.beq τ' τ
  | _ => false

def isUsize : Ty N → Bool
  | .scalar (.u .Usize) => true
  | _ => false

def isRangeUsize : Ty N → Bool
  | .adt (.builtin .range) [.scalar (.u .Usize)] [] => true
  | _ => false

/-- The descriptors of a primitive on views have the shape of its signature -/
def primShape (p : Prim) (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N))
    (output : Ty N) : Bool :=
  match p, targs with
  | .arrayToSlice, [τ] => arrayShape targs cargs inputs && isSliceOf τ output
  | .arrayIntoIter, [τ] => arrayShape targs cargs inputs && isIterOf τ output
  | .sliceIter, [τ] | .sliceIntoIter, [τ] =>
    (match inputs with | [s] => isSliceOf τ s | _ => false) && isIterOf τ output && cargs.isEmpty
  | .sliceIterNext, [τ] =>
    (match inputs with | [it] => isIterOf τ it | _ => false) && cargs.isEmpty &&
      (match output with
        | .tuple [.adt (.builtin .option) [τ'] [], it] => Ty.beq τ' τ && isIterOf τ it
        | _ => false)
  | .sliceIndexRange, [τ] =>
    (match inputs with | [s, r] => isSliceOf τ s && isRangeUsize r | _ => false) &&
      isSliceOf τ output && cargs.isEmpty
  | .sliceUpdate, [τ] =>
    (match inputs with | [s, i, x] => isSliceOf τ s && isUsize i && Ty.beq x τ | _ => false) &&
      isSliceOf τ output && cargs.isEmpty
  | .vecPush, [τ] =>
    (match inputs with | [v, x] => isVecOf τ v && Ty.beq x τ | _ => false) &&
      isVecOf τ output && cargs.isEmpty
  | .vecNew, [τ] => inputs.isEmpty && isVecOf τ output && cargs.isEmpty
  | .lift, [τ] => (match inputs with | [x] => Ty.beq x τ | _ => false) && Ty.beq output τ && cargs.isEmpty
  | .sliceIndex, [τ] =>
    (match inputs with | [s, i] => isSliceOf τ s && isUsize i | _ => false) && Ty.beq output τ &&
      cargs.isEmpty
  | .vecIndex, [τ] =>
    (match inputs with | [v, i] => isVecOf τ v && isUsize i | _ => false) && Ty.beq output τ &&
      cargs.isEmpty
  | _, _ => false

/-- The primitives the memory semantics renders on a container whose elements hold views
(phase M.5b); the others are refused there -/
def deepPrim : Prim → Bool
  | .lift | .vecNew | .vecPush | .sliceUpdate | .sliceIndex | .vecIndex | .sliceLen | .vecLen => true
  | _ => false

/-- The descriptors of a borrow on a view have the shape of its signature: the container and
the index, the element and its setter -/
def borrowShape (m : MutIndex) (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N))
    (α : Ty N) : Bool :=
  match m, targs with
  | .slice, [τ] =>
    (match inputs with | [s, i] => isSliceOf τ s && isUsize i | _ => false) && cargs.isEmpty &&
      (match α with | .tuple [e, .arrow a s] => Ty.beq e τ && Ty.beq a τ && isSliceOf τ s | _ => false)
  | .vec, [τ] =>
    (match inputs with | [v, i] => isVecOf τ v && isUsize i | _ => false) && cargs.isEmpty &&
      (match α with | .tuple [e, .arrow a v] => Ty.beq e τ && Ty.beq a τ && isVecOf τ v | _ => false)
  | .arraySlice, [τ] =>
    arrayShape targs cargs inputs &&
      (match α, inputs with
        | .tuple [s, .arrow s' a], [a'] => isSliceOf τ s && isSliceOf τ s' && Ty.beq a a'
        | _, _ => false)
  | .arraySubslice, [τ] =>
    (match cargs, inputs with
      | [k], [.array τ' k', r] => Ty.beq τ' τ && k' == k && isRangeUsize r
      | _, _ => false) &&
      (match α, inputs with
        | .tuple [s, .arrow s' a], [a', _] => isSliceOf τ s && isSliceOf τ s' && Ty.beq a a'
        | _, _ => false)
  | _, _ => false

/-- The type of a closure which may be the setter of a slice or of a vector: it takes the
element of its result -/
def setterShape (α β : Ty N) : Bool := isSliceOf α β || isVecOf α β

/-- The roots of a structure, from those of its fields: of the fields whose type may refer to
a cell (not an array: it is copied into the structure) -/
def fieldRoots : List (Ty N) → List (List Nat) → List Nat
  | τ :: tys, rs :: rss => (if viewShape τ && !isArray τ then rs else []) ++ fieldRoots tys rss
  | _, _ => []

/-- The descriptors of the fields of a constructor are those of its variant, at the arguments
of the type -/
def ctorShape (T : TypeRef N) (v : Nat) (targs : List (Ty N)) (cargs : List CArg) (fields : List (Ty N)) :
    Bool :=
  decide (v < (TypeRef.variants T).length) &&
    Tys.beq fields (((TypeRef.variants T).getD v []).map (subst targs cargs))

/-- The descriptor of a projection is the one of the field of the structure (one variant), at
the arguments of the type -/
def projShape (T : TypeRef N) (f : Nat) (targs : List (Ty N)) (cargs : List CArg) (τ : Ty N) : Bool :=
  match TypeRef.variants T with
  | [Δ] =>
    match Δ[f]? with
    | some φ => Ty.beq τ (subst targs cargs φ)
    | none => false
  | _ => false

/-- The descriptors of the fields of the branches of a `switch` are those of the variants, at
the arguments of the type -/
def switchShape (T : TypeRef N) (targs : List (Ty N)) (cargs : List CArg) : List (List (Ty N)) → Bool
  | shape => shape.length == (TypeRef.variants T).length &&
    (List.zipWith (fun Δ Δφ => Tys.beq Δ (Δφ.map (subst targs cargs))) shape (TypeRef.variants T)).all id

end

/-! ## The check -/

/-- The result of the check of an expression or of a statement: the roots of its value, the
roots it stores into, the next fresh root -/
structure Res where
  roots : List Nat
  stored : List Nat
  n : Nat
  deriving Repr, Inhabited

abbrev OM := Except Violation

def lookupO (ctx : List VInfo) (v : Nat) : OM VInfo :=
  match ctx[v]? with
  | some i => if i.killed then throw (.useAfterStore v) else pure i
  | none => throw .unbound

/-- The roots of a list of lists are pairwise disjoint -/
def pairwiseDisjoint : List (List Nat) → Bool
  | [] => true
  | r :: rs => rs.all (fun r' => !inter r r') && pairwiseDisjoint rs

/-- The roots of the arguments a predicate on their positions selects -/
def argRoots (sel : Nat → Bool) : Nat → List (List Nat) → List Nat
  | _, [] => []
  | i, r :: rs => (if sel i then r else []) ++ argRoots sel (i + 1) rs

/-- What a function of the crate may do with the cells of its arguments, by position -/
structure Summary where
  /-- May it store into the cells of the argument? -/
  stores : Nat → Bool
  /-- May its value refer to them? -/
  refers : Nat → Bool

/-- The position of the element among the arguments of a store into a container -/
def elemPos : Prim → Nat
  | .vecPush => 1
  | _ => 2

/-- A function nothing is known about -/
def Summary.any : Summary := ⟨fun _ => true, fun _ => true⟩

section
variable {N F G : Type} [TypeNames N] [TVars N] [FunSigs F N] [GlobalNames G N] [DecidableEq N] {σ : TyEnv}
  (oracle : F → List Bool → Summary)

/-- A call, from the roots `rss` of its arguments (already checked, their stores `S`): the
primitives on views, the functions of the crate; any other primitive is the one of the model,
whose value is held by value. `fallible`: the call is a statement, of a `Result` type, whose
value has the type `output`. -/
def ownCall {Γ : List (Ty N)} {inputs : List (Ty N)} (ctx : List VInfo) (held : List Nat)
    (fallible : Bool) (f : FunRef F) (targs : List (Ty N)) (cargs : List CArg) (output : Ty N)
    (args : IExprs N F G σ Γ inputs) (rss : List (List Nat)) (S : List Nat) (n : Nat) : OM Res :=
  match f with
  | .crate fn =>
    if !pairwiseDisjoint rss then throw .aliasedArgs
    else
      -- the summary of the callee at its instance: which of its type parameters hold views
      let St := argRoots (oracle fn (targs.map deepTy)).stores 0 rss
      if inter St held then throw .storeHeld
      -- its value refers to cells of the arguments its summary names, or to new cells
      else pure ⟨argRoots (oracle fn (targs.map deepTy)).refers 0 rss ++ [n], S ++ St, n + 1⟩
  | .prim p =>
    match p with
    | .arrayToSlice | .arrayIntoIter =>
      if !primShape p targs cargs inputs output || fallible != (p == .arrayIntoIter) then
        throw (.shape (reprStr p))
      else
        -- an array variable is viewed in place: the view has the root of its cell
        match args.headVar? with
        | some j => do
          let i ← lookupO ctx j
          if i.isArr then pure ⟨i.roots, S, n⟩ else pure ⟨[n], S, n + 1⟩
        | none => pure ⟨[n], S, n + 1⟩
    -- an iterator on a view, a sub-slice: a view of the cells of the slice
    | .sliceIter | .sliceIntoIter | .sliceIterNext | .sliceIndexRange =>
      if !primShape p targs cargs inputs output || !fallible then throw (.shape (reprStr p))
      else if deepTy (targs.headD .unit) then throw (.nested (reprStr p))
      else pure ⟨rss.headD [], S, n⟩
    | .sliceUpdate | .vecPush =>
      if !primShape p targs cargs inputs output || !fallible then throw (.shape (reprStr p))
      else if inter (rss.headD []) held then throw .storeHeld
      -- an element which holds views is moved into the container: it shares no cell with it,
      -- and the container then refers to its cells too (phase M.5b)
      else if deepTy (targs.headD .unit) && inter (rss.headD []) (rss.getD (elemPos p) []) then
        throw .aliasedArgs
      else pure ⟨rss.headD [] ++ (if deepTy (targs.headD .unit) then rss.getD (elemPos p) [] else []),
        S ++ rss.headD [], n⟩
    | .vecNew =>
      if !primShape p targs cargs inputs output || fallible then throw (.shape (reprStr p))
      else pure ⟨[n], S, n + 1⟩
    -- the value itself: a view stays a view
    | .lift =>
      if !primShape p targs cargs inputs output || !fallible then throw (.shape (reprStr p))
      else pure ⟨rss.headD [], S, n⟩
    -- an element which holds views is its memory value: it refers to what the container
    -- refers to (phase M.5b)
    | .sliceIndex | .vecIndex =>
      if !deepTy (targs.headD .unit) then pure ⟨[], S, n⟩
      else if !primShape p targs cargs inputs output || !fallible then throw (.shape (reprStr p))
      else pure ⟨rss.headD [], S, n⟩
    | _ =>
      if deepTy (targs.headD .unit) && !deepPrim p then throw (.nested (reprStr p))
      else pure ⟨[], S, n⟩

mutual
  /-- The check of a pure expression, in a context `ctx`, the enclosing expression holding
  values of roots `held` -/
  def ownExpr {Γ : List (Ty N)} : {τ : Ty N} → List VInfo → List Nat → Nat →
      IExpr N F G σ Γ τ → OM Res
    | _, ctx, _, n, .var v => do
      let i ← lookupO ctx v.toNat
      -- the value of an array variable is a copy of the array
      pure ⟨if i.isArr then [] else i.roots, [], n⟩
    | _, ctx, held, n, .appVar (α := α) (β := β) f a => do
      let ra ← ownExpr ctx held n a
      let i ← lookupO (kill ra.stored ctx) f.toNat
      -- a closure with roots to a slice or a vector may be the setter of a borrow: it stores.
      -- Any other closure is held by value and applied.
      if i.roots.isEmpty || !(β.isSlice || β.isVec) then pure ⟨[], ra.stored, ra.n⟩
      else if !setterShape α β then throw (.shape "appVar")
      else if inter i.roots held then throw .storeHeld
      -- an element which holds views is moved into the container: it shares no cell with it,
      -- and the container then refers to its cells too (phase M.5b)
      else if deepTy α && inter i.roots ra.roots then throw .aliasedArgs
      else pure ⟨i.roots ++ (if deepTy α then ra.roots else []), ra.stored ++ i.roots, ra.n⟩
    | _, _, _, n, .uscalarLit .. => pure ⟨[], [], n⟩
    | _, _, _, n, .iscalarLit .. => pure ⟨[], [], n⟩
    | _, _, _, n, .boolLit _ => pure ⟨[], [], n⟩
    | _, _, _, n, .unitLit => pure ⟨[], [], n⟩
    | _, ctx, held, n, .scalarBitop _ _ a b => do
      let ra ← ownExpr ctx held n a
      let rb ← ownExpr (kill ra.stored ctx) held ra.n b
      pure ⟨[], ra.stored ++ rb.stored, rb.n⟩
    | _, ctx, held, n, .bitNot _ a => do
      let ra ← ownExpr ctx held n a
      pure ⟨[], ra.stored, ra.n⟩
    | _, ctx, held, n, .cast _ _ a => do
      let ra ← ownExpr ctx held n a
      pure ⟨[], ra.stored, ra.n⟩
    | _, ctx, held, n, .castFromBool _ a => do
      let ra ← ownExpr ctx held n a
      pure ⟨[], ra.stored, ra.n⟩
    | _, ctx, held, n, .boolBinop _ a b => do
      let ra ← ownExpr ctx held n a
      let rb ← ownExpr (kill ra.stored ctx) held ra.n b
      pure ⟨[], ra.stored ++ rb.stored, rb.n⟩
    | _, ctx, held, n, .boolNot a => do
      let ra ← ownExpr ctx held n a
      pure ⟨[], ra.stored, ra.n⟩
    | _, ctx, held, n, .bne (inst := _) a b => do
      let ra ← ownExpr ctx held n a
      let rb ← ownExpr (kill ra.stored ctx) held ra.n b
      pure ⟨[], ra.stored ++ rb.stored, rb.n⟩
    | _, ctx, held, n, .decide c => ownCond ctx held n c
    | _, ctx, held, n, .ite c t e => do
      let rc ← ownCond ctx held n c
      let rt ← ownExpr (kill rc.stored ctx) held rc.n t
      let re ← ownExpr (kill rc.stored ctx) held rt.n e
      pure ⟨rt.roots ++ re.roots, rc.stored ++ (rt.stored ++ re.stored), re.n⟩
    | _, ctx, held, n, .tuple es => do
      let r ← ownExprs ctx held n es
      pure ⟨r.1.flatten, r.2.1, r.2.2⟩
    | _, ctx, held, n, .array _ _ _ es => do
      let r ← ownExprs ctx held n es
      pure ⟨[], r.2.1, r.2.2⟩
    -- a structure has the roots of its fields; when it has some, it is held with its fields
    | _, ctx, held, n, .ctor (T := T) (v := v) (elim := _) (inst := _) targs cargs fields _ args => do
      let r ← ownExprs ctx held n args
      if (fieldRoots fields r.1).isEmpty then pure ⟨[], r.2.1, r.2.2⟩
      else if !ctorShape T v targs cargs fields then throw (.shape "ctor")
      else pure ⟨fieldRoots fields r.1, r.2.1, r.2.2⟩
    -- a field of a structure held with its fields has the roots of the structure
    | _, ctx, held, n, .proj (T := T) (f := f) (elim := _) (inst := _) targs cargs τ _ e => do
      let r ← ownExpr ctx held n e
      if r.roots.isEmpty || !viewShape (.adt T targs cargs) then pure ⟨[], r.stored, r.n⟩
      else if !projShape T f targs cargs τ then throw (.shape "proj")
      else pure ⟨if viewShape τ && !isArray τ then r.roots else [], r.stored, r.n⟩
    | _, _, _, n, .global .. => pure ⟨[], [], n⟩
    | _, ctx, held, n, .call f targs cargs _ output _ _ args => do
      if output.isResult then throw (.shape "a pure call of a Result type")
      let r ← ownExprs ctx held n args
      ownCall oracle (kill r.2.1 ctx) held false f targs cargs output args r.1 r.2.1 r.2.2
    | _, ctx, held, n, .continue_ _ _ e => ownExpr ctx held n e
    | _, ctx, held, n, .break_ _ _ e => ownExpr ctx held n e

  /-- The check of a list of expressions: each is held while the next ones are evaluated.
  The roots of each, the stores, the next fresh root. -/
  def ownExprs {Γ : List (Ty N)} : {tys : List (Ty N)} → List VInfo → List Nat → Nat →
      IExprs N F G σ Γ tys → OM (List (List Nat) × List Nat × Nat)
    | _, _, _, n, .nil => pure ([], [], n)
    | _, ctx, held, n, .cons e es => do
      let r ← ownExpr ctx held n e
      let rs ← ownExprs (kill r.stored ctx) (held ++ r.roots) r.n es
      pure (r.roots :: rs.1, r.stored ++ rs.2.1, rs.2.2)

  /-- The check of a condition: its operands are read, its value is a boolean -/
  def ownCond {Γ : List (Ty N)} : List VInfo → List Nat → Nat → ICond N F G σ Γ → OM Res
    | ctx, held, n, .bool b => do
      let r ← ownExpr ctx held n b
      pure ⟨[], r.stored, r.n⟩
    | ctx, held, n, .not c => ownCond ctx held n c
    | ctx, held, n, .eq (inst := _) a b => do
      let ra ← ownExpr ctx held n a
      let rb ← ownExpr (kill ra.stored ctx) held ra.n b
      pure ⟨[], ra.stored ++ rb.stored, rb.n⟩
    | ctx, held, n, .lt (ord := _) (inst := _) a b => do
      let ra ← ownExpr ctx held n a
      let rb ← ownExpr (kill ra.stored ctx) held ra.n b
      pure ⟨[], ra.stored ++ rb.stored, rb.n⟩
    | ctx, held, n, .le (ord := _) (inst := _) a b => do
      let ra ← ownExpr ctx held n a
      let rb ← ownExpr (kill ra.stored ctx) held ra.n b
      pure ⟨[], ra.stored ++ rb.stored, rb.n⟩
    | ctx, held, n, .gt (ord := _) (inst := _) a b => do
      let ra ← ownExpr ctx held n a
      let rb ← ownExpr (kill ra.stored ctx) held ra.n b
      pure ⟨[], ra.stored ++ rb.stored, rb.n⟩
    | ctx, held, n, .ge (ord := _) (inst := _) a b => do
      let ra ← ownExpr ctx held n a
      let rb ← ownExpr (kill ra.stored ctx) held ra.n b
      pure ⟨[], ra.stored ++ rb.stored, rb.n⟩
end

/-- A guess of the roots of the state of a loop and of the stores of its body: the body is
analysed (`fb`, on the state at the roots `R` and the variables of the stores `S` killed)
until its state and its stores are within the guess. The check verifies the guess. -/
def loopGuess (fb : List Nat → List Nat → OM Res) : Nat → List Nat → List Nat → List Nat × List Nat
  | 0, R, S => (R, S)
  | fuel + 1, R, S =>
    match fb R S with
    | .ok r =>
      if r.roots.all R.contains && r.stored.all S.contains then (R, S)
      else loopGuess fb fuel (R ++ r.roots.filter (!R.contains ·)) (S ++ r.stored.filter (!S.contains ·))
    | .error _ => (R, S)

/-- The roots of the value of a borrow (the element and its setter), from the roots `rss` of its
arguments: those of the container for a slice or a vector; a new cell for an array viewed as a
slice; none for an element of an array, whose setter copies. With the next fresh root. -/
def ownBorrow {N : Type} [TypeNames N] [TVars N] [DecidableEq N] (m : MutIndex) (targs : List (Ty N)) (cargs : List CArg)
    (inputs : List (Ty N)) (α : Ty N) (rss : List (List Nat)) (n : Nat) : OM (List Nat × Nat) :=
  match m with
  | .slice | .vec =>
    if borrowShape m targs cargs inputs α then pure (rss.headD [], n) else throw (.shape "borrow")
  -- the arrays of elements which hold views are not rendered on memory values
  | .arraySlice | .arraySubslice =>
    if deepTy (targs.headD .unit) then throw (.nested "borrow")
    else if borrowShape m targs cargs inputs α then pure ([n], n + 1) else throw (.shape "borrow")
  | .array => if deepTy (targs.headD .unit) then throw (.nested "borrow") else pure ([], n)

mutual
  /-- The check of a statement -/
  def ownStmt : {Γ : List (Ty N)} → {τ : Ty N} → List VInfo → Nat → Stmt N F G σ Γ τ → OM Res
    | _, τ, ctx, n, .pure e => do
      let r ← ownExpr oracle ctx [] n e
      pure ⟨if τ.isResult then [] else r.roots, r.stored, r.n⟩
    | _, _, ctx, n, .ret e => ownExpr oracle ctx [] n e
    | _, _, _, n, .fail _ _ => pure ⟨[], [], n⟩
    | _, _, ctx, n, .letVal e p k => do
      let r ← ownExpr oracle ctx [] n e
      let vs := bindPatO p r.roots r.n
      let rk ← ownStmt (vs.1 ++ kill r.stored ctx) vs.2 k
      pure ⟨rk.roots, r.stored ++ rk.stored, rk.n⟩
    | _, _, ctx, n, .letStmt s p k => do
      let r ← ownStmt ctx n s
      let vs := bindPatO p r.roots r.n
      let rk ← ownStmt (vs.1 ++ kill r.stored ctx) vs.2 k
      pure ⟨rk.roots, r.stored ++ rk.stored, rk.n⟩
    | _, _, ctx, n, .bindStmt s p k => do
      let r ← ownStmt ctx n s
      let vs := bindPatO p r.roots r.n
      let rk ← ownStmt (vs.1 ++ kill r.stored ctx) vs.2 k
      pure ⟨rk.roots, r.stored ++ rk.stored, rk.n⟩
    | _, _, ctx, n, .call f targs cargs _ τ _ _ args => do
      let r ← ownExprs oracle ctx [] n args
      ownCall oracle (kill r.2.1 ctx) [] true f targs cargs τ args r.1 r.2.1 r.2.2
    | _, _, _, n, .global .. => pure ⟨[], [], n⟩
    | _, _, ctx, n, .scalarBinop _ _ a b => do
      let ra ← ownExpr oracle ctx [] n a
      let rb ← ownExpr oracle (kill ra.stored ctx) [] ra.n b
      pure ⟨[], ra.stored ++ rb.stored, rb.n⟩
    | _, _, ctx, n, .neg _ a => do
      let ra ← ownExpr oracle ctx [] n a
      pure ⟨[], ra.stored, ra.n⟩
    | _, _, ctx, n, .assert c => ownCond oracle ctx [] n c
    | _, _, ctx, n, .ite c t e => do
      let rc ← ownCond oracle ctx [] n c
      let rt ← ownStmt (kill rc.stored ctx) rc.n t
      let re ← ownStmt (kill rc.stored ctx) rt.n e
      pure ⟨rt.roots ++ re.roots, rc.stored ++ (rt.stored ++ re.stored), re.n⟩
    -- the fields of a structure held with its fields have its roots
    | _, _, ctx, n, .switch (T := T) (inst := _) targs cargs shape _ scrut brs => do
      let rs ← ownExpr oracle ctx [] n scrut
      if rs.roots.isEmpty || !viewShape (.adt T targs cargs) then do
        let rb ← ownBranches [] (kill rs.stored ctx) rs.n brs
        pure ⟨rb.roots, rs.stored ++ rb.stored, rb.n⟩
      else if !switchShape T targs cargs shape then throw (.shape "switch")
      else do
        let rb ← ownBranches rs.roots (kill rs.stored ctx) rs.n brs
        pure ⟨rb.roots, rs.stored ++ rb.stored, rb.n⟩
    | _, _, ctx, n, .loop p init body => do
      let r0 ← ownExpr oracle ctx [] n init
      let ctx0 := kill r0.stored ctx
      -- the body on a state of roots `R`, the variables of `S` killed
      let fb := fun (R S : List Nat) =>
        ownStmt ((bindPatO p R r0.n).1 ++ kill S ctx0) (bindPatO p R r0.n).2 body
      let g := loopGuess fb 8 r0.roots []
      let rb ← fb g.1 g.2
      if !(r0.roots.all g.1.contains && rb.roots.all g.1.contains && rb.stored.all g.2.contains) then
        throw .loop
      else pure ⟨rb.roots, r0.stored ++ g.2, rb.n⟩
    | _, _, ctx, n, .borrow (α := α) m targs cargs inputs _ _ args p k => do
      let r ← ownExprs oracle ctx [] n args
      let ctx' := kill r.2.1 ctx
      let rb ← ownBorrow m targs cargs inputs α r.1 r.2.2
      let vs := bindPatO p rb.1 rb.2
      let rk ← ownStmt (vs.1 ++ ctx') vs.2 k
      pure ⟨rk.roots, r.2.1 ++ rk.stored, rk.n⟩

  /-- The check of the branches of a `switch` on a structure of roots `fr` (`[]`: the fields
  are values of the model) -/
  def ownBranches : {Γ : List (Ty N)} → {shape : List (List (Ty N))} → {τ : Ty N} →
      List Nat → List VInfo → Nat → SBranches N F G σ Γ shape τ → OM Res
    | _, _, _, _, _, n, .nil => pure ⟨[], [], n⟩
    | _, _, _, fr, ctx, n, .cons (Δ := Δ) b bs => do
      let vs := bindFieldsO Δ fr n
      let r ← ownStmt (vs.1 ++ ctx) vs.2 b
      let rs ← ownBranches fr ctx r.n bs
      pure ⟨r.roots ++ rs.roots, r.stored ++ rs.stored, rs.n⟩
end

/-- The parameters of a function: the parameter `j` has the root `j` (its own cell for an
array, a local of the callee) -/
def paramInfos : List (Ty N) → Nat → List VInfo
  | [], _ => []
  | τ :: Γ, j =>
    { roots := if isArray τ || viewShape τ then [j] else [], isArr := isArray τ } :: paramInfos Γ (j + 1)

/-- The check of the body of a function, and its summary: the arguments it may store into, and
those its value may refer to (an argument of array type is copied into a local of the
function: neither) -/
def ownFn {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G σ Γ τ) : OM (List Bool × List Bool) := do
  let r ← ownStmt oracle (paramInfos Γ 0) Γ.length s
  pure ((List.range Γ.length).map fun j => r.stored.contains j && !isArray (Γ.getD j .unit),
    (List.range Γ.length).map fun j => r.roots.contains j && !isArray (Γ.getD j .unit))

end

end Aeneas.Deep.Mem

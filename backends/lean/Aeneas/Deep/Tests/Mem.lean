module
public import Aeneas.Deep.Tests
public import Aeneas.Deep.Compile
public import Aeneas.Deep.MemCorrect
public meta import Aeneas.Deep.Tests
public meta import Aeneas.Deep.Compile
public meta import Aeneas.Deep.MemOwn
@[expose] public section

/-! # The memory semantics of the views: tests (phase M)

The ownership discipline `Mem.ownFn` (`Aeneas/Deep/MemOwn.lean`) on the hand-written terms,
compiled to the IR, and on two statements written by hand: a store through a slice whose old
value is read afterwards (refused) and one whose old value is dropped (accepted, with the
argument it stores into). The heap operations the memory semantics is made of, on a cell. -/

namespace Aeneas.Deep.Tests.Mem

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.Mem Aeneas.Deep.Tests

local notation "U32T" => Ty.scalar (ScalarTy.u UScalarTy.U32)
local notation "UsizeT" => Ty.scalar (ScalarTy.u UScalarTy.Usize)
local notation "TStmt" => Stmt TypeName FunName GlobalName

/-- Is the term compiled to the IR, and its body accepted by the discipline? Nothing is known
of the callees (`Summary.any`). -/
def accepted {σ : TyEnv} {Γ : List (Ty TypeName)} {τ : Ty TypeName}
    (e : Expr TypeName FunName GlobalName σ Γ τ) : Bool :=
  match Compile.compile e with
  | .ok s => (ownFn (fun _ => Summary.any) s).toOption.isSome
  | .error _ => false

/-- The arguments the body may store into -/
def mayStore {σ : TyEnv} {Γ : List (Ty TypeName)} {τ : Ty TypeName}
    (e : Expr TypeName FunName GlobalName σ Γ τ) : Option (List Bool) :=
  match Compile.compile e with
  | .ok s => (ownFn (fun _ => Summary.any) s).toOption.map (·.1)
  | .error _ => none

/-- The arguments the value of the body may refer to -/
def mayRefer {σ : TyEnv} {Γ : List (Ty TypeName)} {τ : Ty TypeName}
    (e : Expr TypeName FunName GlobalName σ Γ τ) : Option (List Bool) :=
  match Compile.compile e with
  | .ok s => (ownFn (fun _ => Summary.any) s).toOption.map (·.2)
  | .error _ => none

/-! ## The hand-written terms -/

-- scalars, calls, loops, ADTs: nothing refers to a cell
#guard accepted mul2_add1.deep
#guard accepted sum_loop.deep
#guard accepted pair_sum.deep
#guard mayStore mul2_add1.deep == some [false]

-- arrays are held by value: a read, a literal, an update through the borrow of an element
-- store into nothing
#guard accepted arr_get.deep
#guard accepted arr_lit.deep
#guard mayStore arr_incr.deep == some [false, false]

-- views: the iterators on a slice and on an array, `next`
#guard accepted slice_iter.deep
#guard accepted slice_into_iter.deep
#guard accepted array_into_iter.deep
#guard accepted slice_iter_next.deep

-- a store through the borrow of an element of a vector: into the argument, which the value
-- (the vector) refers to
#guard mayStore vec_set.deep == some [true, false, false]
#guard mayRefer vec_set.deep == some [true, false, false]

-- an iterator on a slice refers to it, and stores into nothing
#guard mayStore slice_iter.deep == some [false]
#guard mayRefer slice_iter.deep == some [true]

-- an array borrowed as a slice, stored into, and written back: the store is into a cell of
-- the function, and the function writing the slice back, held by value, is read after it
#guard mayStore arr_slice_set.deep == some [false, false]

/-! ## A store and its old value -/

/-- `let s1 ← s.update 0 x; ok s1`: the slice is stored into, and returned -/
def updateDrop : TStmt ⟨[], []⟩ [.slice U32T, U32T] (.result (.slice U32T)) :=
  .bindStmt
    (.call (.prim .sliceUpdate) [U32T] [] [.slice U32T, UsizeT, U32T] (.slice U32T) rfl rfl
      (.cons (.var .zero) (.cons (.uscalarLit .Usize 0 (by decide)) (.cons (.var (.succ .zero)) .nil))))
    .var (.ret (.var .zero))

/-- `let s1 ← s.update 0 x; ok (s, s1)`: the old slice is read after the store. In the model
it is the slice before the update; through the view it is the updated one. -/
def updateKeep : TStmt ⟨[], []⟩ [.slice U32T, U32T] (.result (.tuple [.slice U32T, .slice U32T])) :=
  .bindStmt
    (.call (.prim .sliceUpdate) [U32T] [] [.slice U32T, UsizeT, U32T] (.slice U32T) rfl rfl
      (.cons (.var .zero) (.cons (.uscalarLit .Usize 0 (by decide)) (.cons (.var (.succ .zero)) .nil))))
    .var (.ret (.tuple (.cons (.var (.succ .zero)) (.cons (.var .zero) .nil))))

#guard (ownFn (fun _ => Summary.any) updateDrop).toOption == some ([true, false], [true, false])

#guard match ownFn (fun _ => Summary.any) updateKeep with
  | .error (.useAfterStore 1) => true
  | _ => false

/-! ## The heap: a store through a view is seen through every view of the cell -/

/-- A cell of two elements -/
def cell12 : Heap := [some ⟨Nat, [1, 2]⟩]

theorem cell12_seg : cell12.seg Nat 0 0 2 = some [1, 2] := by
  rw [Heap.seg_of_cell (xs := [1, 2]) rfl]
  rfl

-- the store of `7` at the index `0`: the two elements read through the cell are `[7, 2]`
example : ∃ h', cell12.store Nat 0 0 7 = some h' ∧ h'.seg Nat 0 0 2 = some [7, 2] := by
  obtain ⟨h', hst, hseg, -⟩ := Heap.store_ok (i := 0) 7 cell12_seg (by decide)
  exact ⟨h', hst, hseg⟩

end Aeneas.Deep.Tests.Mem

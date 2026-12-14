module
public import Aeneas.Deep.Tests
public import Aeneas.Deep.Compile
public import Aeneas.Deep.MemCorrect
public import Aeneas.Deep.MemLife
public import Aeneas.Deep.CPrint
public meta import Aeneas.Deep.Tests
public meta import Aeneas.Deep.Compile
public meta import Aeneas.Deep.MemOwn
public meta import Aeneas.Deep.MemLife
public meta import Aeneas.Deep.CPrint
@[expose] public section

/-! # The memory semantics of the views: tests (phase M)

The ownership discipline `Mem.ownFn` (`Aeneas/Deep/MemOwn.lean`) on the hand-written terms,
compiled to the IR, and on two statements written by hand: a store through a slice whose old
value is read afterwards (refused) and one whose old value is dropped (accepted, with the
argument it stores into). The heap operations the memory semantics is made of, on a cell.

The checks of the printer which the memory semantics does not prove (phase M.4): the lifetime
of the locals (`Mem.lifeFn`), the types which hold a view (`CPrint.holdsView`). Two deep terms
for the differential test of the C (`Tests/C/harness.c`): the order of the operands
(`arr_hold`) and the function writing a slice back into an array (`arr_from_slice`). -/

namespace Aeneas.Deep.Tests.Mem

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.Mem Aeneas.Deep.Tests

local notation "U32T" => Ty.scalar (ScalarTy.u UScalarTy.U32)
local notation "UsizeT" => Ty.scalar (ScalarTy.u UScalarTy.Usize)
local notation "TStmt" => Stmt TypeName FunName GlobalName
local notation "Arr4" => Ty.array (Ty.scalar (ScalarTy.u UScalarTy.U32)) (CArg.lit 4 (by decide))
local notation "SliceT" => Ty.slice (Ty.scalar (ScalarTy.u UScalarTy.U32))
local notation "DeepExpr" => Expr TypeName FunName GlobalName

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

/-! ## The order of the operands, the function writing a slice back (phase M.4)

Two deep terms for the differential test of the C printer (`Mem_arr_hold` and
`Mem_arr_from_slice` in `Tests/C/harness.c`). -/

/-- `let s = &mut a[..]; let (_, back) = index_mut(s, 0); (a, back(x).len())`: the first
operand of the pair is the array before the store of the second, which is into the cell of
`a` (the C must copy `a` before the store) -/
def arr_hold.deep : DeepExpr ⟨[], []⟩ [Arr4, U32T] (.result (.tuple [Arr4, UsizeT])) :=
  .let_ (.call (.prim .arrayToSlice) [U32T] [.lit 4 (by decide)] [Arr4] SliceT rfl rfl
          (.cons (.var .zero) .nil)) .var
    -- s=0, a=1, x=2
    (.bind (.call (.prim .sliceIndexMut) [U32T] [] [SliceT, UsizeT]
             (.result (.tuple [U32T, .arrow U32T SliceT])) rfl rfl
             (.cons (.var .zero) (.cons (.uscalarLit .Usize 0 (by decide)) .nil)))
      (.tuple (.cons .ignore (.cons .var .nil)))
      -- back=0, s=1, a=2, x=3
      (.ok (.tuple (.cons (.var (.succ (.succ .zero)))
        (.cons (.call (.prim .sliceLen) [U32T] [] [SliceT] UsizeT rfl rfl
          (.cons (.app (.var .zero) (.var (.succ (.succ (.succ .zero))))) .nil)) .nil)))))

/-- `let (_, back) = a.as_mut_slice(); back(t)`: `Array.from_slice a t`, the elements of `t`
when it has the length of `a`, and `a` otherwise -/
def arr_from_slice.deep : DeepExpr ⟨[], []⟩ [Arr4, SliceT] (.result Arr4) :=
  .bind (.call (.prim .arrayToSliceMut) [U32T] [.lit 4 (by decide)] [Arr4]
          (.result (.tuple [SliceT, .arrow SliceT Arr4])) rfl rfl (.cons (.var .zero) .nil))
    (.tuple (.cons .ignore (.cons .var .nil)))
    -- back=0, a=1, t=2
    (.ok (.app (.var .zero) (.var (.succ (.succ .zero)))))

-- the store of `arr_hold` is into the cell of the parameter, a local of the function
#guard mayStore arr_hold.deep == some [false, false]
#guard accepted arr_from_slice.deep

/-! ## The lifetime of the locals (phase M.4) -/

/-- Is the term compiled to the IR, with no view of a local outliving it? -/
def lives {σ : TyEnv} {Γ : List (Ty TypeName)} {τ : Ty TypeName}
    (e : Expr TypeName FunName GlobalName σ Γ τ) : Bool :=
  match Compile.compile e with
  | .ok s => lifeFn (fun _ => Summary.any) s
  | .error _ => false

-- the iterator on an array parameter is a view of a local of the function: it is returned
#guard accepted array_into_iter.deep
#guard !lives array_into_iter.deep
-- the views of the cells of the caller, and those which stay in the function
#guard lives slice_iter.deep
#guard lives vec_set.deep
#guard lives arr_slice_set.deep
#guard lives arr_hold.deep

/-- `let s ← if c then (let b := a; ok (&b[..])) else ok s; ok s.len()`: the view of `b`, a
local of the branch, leaves the branch. The value of the function is a scalar. -/
def branchLocal : TStmt ⟨[], []⟩ [.bool, Arr4, SliceT] (.result UsizeT) :=
  .bindStmt
    (.ite (.bool (.var .zero))
      (.letVal (.var (.succ .zero)) .var
        (.ret (.call (.prim .arrayToSlice) [U32T] [.lit 4 (by decide)] [Arr4] SliceT rfl rfl
          (.cons (.var .zero) .nil))))
      (.ret (.var (.succ (.succ .zero)))))
    .var
    (.ret (.call (.prim .sliceLen) [U32T] [] [SliceT] UsizeT rfl rfl (.cons (.var .zero) .nil)))

/-- The same with the view of the parameter `a`, a local of the function -/
def branchParam : TStmt ⟨[], []⟩ [.bool, Arr4, SliceT] (.result UsizeT) :=
  .bindStmt
    (.ite (.bool (.var .zero))
      (.ret (.call (.prim .arrayToSlice) [U32T] [.lit 4 (by decide)] [Arr4] SliceT rfl rfl
        (.cons (.var (.succ .zero)) .nil)))
      (.ret (.var (.succ (.succ .zero)))))
    .var
    (.ret (.call (.prim .sliceLen) [U32T] [] [SliceT] UsizeT rfl rfl (.cons (.var .zero) .nil)))

-- both pass the ownership discipline: no cell is stored into
#guard (ownFn (fun _ => Summary.any) branchLocal).toOption.isSome
#guard (ownFn (fun _ => Summary.any) branchParam).toOption.isSome
#guard !lifeFn (fun _ => Summary.any) branchLocal
#guard lifeFn (fun _ => Summary.any) branchParam

/-! ## The types which hold a view (phase M.4)

The printer refuses a structure with such a field, and a container of such elements: the
memory model holds them by value. A tuple of views is a tuple of views. -/

#guard (CPrint.holdsView (N := TypeName) SliceT).run' {} == .ok true
#guard (CPrint.holdsView (N := TypeName) (.adt (.builtin .option) [SliceT] [])).run' {} == .ok true
#guard (CPrint.holdsView (N := TypeName) (.tuple [U32T, .adt (.builtin .vec) [U32T] []])).run' {} == .ok true
#guard (CPrint.holdsView (N := TypeName) (.adt (.builtin .option) [Arr4] [])).run' {} == .ok false

end Aeneas.Deep.Tests.Mem

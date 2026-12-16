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
(`arr_hold`) and the function writing a slice back into an array (`arr_from_slice`).

The structures which hold a view (phase M.5): a structure and an option of a slice, built,
projected, matched and stored through (`pair_view_set`, `opt_view_set`, also in the
differential test of the C), and read after a store into the cell of their field (refused). -/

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

/-! ## The types which hold a view (phases M.4 and M.5)

The printer refuses a container of elements which hold a view: the memory model holds the
elements by value. A tuple of views is a tuple of views, and a structure with a field which
is a view holds the view (phase M.5). -/

#guard (CPrint.holdsView (N := TypeName) SliceT).run' {} == .ok true
#guard (CPrint.holdsView (N := TypeName) (.adt (.builtin .option) [SliceT] [])).run' {} == .ok true
#guard (CPrint.holdsView (N := TypeName) (.tuple [U32T, .adt (.builtin .vec) [U32T] []])).run' {} == .ok true
#guard (CPrint.holdsView (N := TypeName) (.adt (.builtin .option) [Arr4] [])).run' {} == .ok false

/-- Is the type one the printer renders? -/
def rendered (t : Ty TypeName) : Bool := ((CPrint.cType t).run' {}).toOption.isSome

-- a structure and an option holding a slice are rendered; an array of them is not
#guard rendered (.adt (.crate TypeName.Pair) [SliceT, U32T] [])
#guard rendered (.adt (.builtin .option) [SliceT] [])
#guard !rendered (.array (.adt (.builtin .option) [SliceT] []) (.lit 2 (by decide)))
#guard !rendered (.adt (.builtin .vec) [.adt (.crate TypeName.Pair) [SliceT, U32T] []] [])

/-! ## The structures which hold a view (phase M.5)

A structure one of whose fields refers to a cell is held with its fields (`MVal.struct`): its
roots are those of its fields, a projection and the branch of a `switch` give the field
itself, and a store through it is a store into the cell. -/

local notation "PairSU" => Ty.adt (TypeRef.crate TypeName.Pair) [SliceT, U32T] []
local notation "OptS" => Ty.adt (TypeRef.builtin BuiltinTy.option) [SliceT] []

/-- `let p = Pair { x: s, y: v }; p.x.update(0, p.y)`: the store is through the field of the
structure, into the cell of the argument -/
def pair_view_set.deep : DeepExpr ⟨[], []⟩ [SliceT, U32T] (.result SliceT) :=
  .let_ (.ctor (.crate TypeName.Pair) 0 [SliceT, U32T] [] [SliceT, U32T] rfl
          (.cons (.var .zero) (.cons (.var (.succ .zero)) .nil))) .var
    -- p=0, s=1, v=2
    (.call (.prim .sliceUpdate) [U32T] [] [SliceT, UsizeT, U32T] (.result SliceT) rfl rfl
      (.cons (.proj (.crate TypeName.Pair) 0 [SliceT, U32T] [] SliceT rfl (.var .zero))
        (.cons (.uscalarLit .Usize 0 (by decide))
          (.cons (.proj (.crate TypeName.Pair) 1 [SliceT, U32T] [] U32T rfl (.var .zero)) .nil))))

/-- `match o { None => None, Some(s) => Some(s.update(0, v)) }`: the branch is on the view the
option holds, and the option it returns holds the view -/
def opt_view_set.deep : DeepExpr ⟨[], []⟩ [OptS, U32T] (.result OptS) :=
  .match_ (.builtin .option) [SliceT] [] [[], [SliceT]] rfl (.var .zero)
    (.cons (.ok (.ctor (.builtin .option) 0 [SliceT] [] [] rfl .nil))
    -- s=0, o=1, v=2
    (.cons (.bind (.call (.prim .sliceUpdate) [U32T] [] [SliceT, UsizeT, U32T] (.result SliceT) rfl rfl
                    (.cons (.var .zero) (.cons (.uscalarLit .Usize 0 (by decide))
                      (.cons (.var (.succ (.succ .zero))) .nil)))) .var
             -- s1=0, s=1, o=2, v=3
             (.ok (.ctor (.builtin .option) 1 [SliceT] [] [SliceT] rfl (.cons (.var .zero) .nil))))
    .nil))

/-- `let p = Pair { x: s, y: v }; let s1 = s.update(0, v); (p.x, s1)`: the structure is read
after the store into the cell of its field -/
def pair_view_keep.deep : DeepExpr ⟨[], []⟩ [SliceT, U32T] (.result (.tuple [SliceT, SliceT])) :=
  .let_ (.ctor (.crate TypeName.Pair) 0 [SliceT, U32T] [] [SliceT, U32T] rfl
          (.cons (.var .zero) (.cons (.var (.succ .zero)) .nil))) .var
    -- p=0, s=1, v=2
    (.bind (.call (.prim .sliceUpdate) [U32T] [] [SliceT, UsizeT, U32T] (.result SliceT) rfl rfl
             (.cons (.var (.succ .zero)) (.cons (.uscalarLit .Usize 0 (by decide))
               (.cons (.var (.succ (.succ .zero))) .nil)))) .var
      -- s1=0, p=1, s=2, v=3
      (.ok (.tuple (.cons (.proj (.crate TypeName.Pair) 0 [SliceT, U32T] [] SliceT rfl (.var (.succ .zero)))
        (.cons (.var .zero) .nil)))))

/-- `let p = Pair { x: s, y: v }; let s1 = s.update(0, v); (p.y, s1)`: the scalar field of the
structure, read after the store into the cell of its other field. The memory semantics would
agree with the model; the discipline gives a structure one set of roots, and refuses. -/
def pair_view_scalar.deep : DeepExpr ⟨[], []⟩ [SliceT, U32T] (.result (.tuple [U32T, SliceT])) :=
  .let_ (.ctor (.crate TypeName.Pair) 0 [SliceT, U32T] [] [SliceT, U32T] rfl
          (.cons (.var .zero) (.cons (.var (.succ .zero)) .nil))) .var
    -- p=0, s=1, v=2
    (.bind (.call (.prim .sliceUpdate) [U32T] [] [SliceT, UsizeT, U32T] (.result SliceT) rfl rfl
             (.cons (.var (.succ .zero)) (.cons (.uscalarLit .Usize 0 (by decide))
               (.cons (.var (.succ (.succ .zero))) .nil)))) .var
      -- s1=0, p=1, s=2, v=3
      (.ok (.tuple (.cons (.proj (.crate TypeName.Pair) 1 [SliceT, U32T] [] U32T rfl (.var (.succ .zero)))
        (.cons (.var .zero) .nil)))))

/-- `Pair { x: &a[..], y: v }`: the structure holds a view of the array, a local of the
function -/
def pair_local.deep : DeepExpr ⟨[], []⟩ [Arr4, U32T] PairSU :=
  .ctor (.crate TypeName.Pair) 0 [SliceT, U32T] [] [SliceT, U32T] rfl
    (.cons (.call (.prim .arrayToSlice) [U32T] [.lit 4 (by decide)] [Arr4] SliceT rfl rfl
      (.cons (.var .zero) .nil)) (.cons (.var (.succ .zero)) .nil))

-- the stores through the field of a structure are into the argument the field is a view of,
-- which the value refers to
#guard mayStore pair_view_set.deep == some [true, false]
#guard mayRefer pair_view_set.deep == some [true, false]
#guard mayStore opt_view_set.deep == some [true, false]
#guard mayRefer opt_view_set.deep == some [true, false]
#guard lives pair_view_set.deep
#guard lives opt_view_set.deep

-- a structure is killed by a store into the cell of its field
#guard match Compile.compile pair_view_keep.deep with
  | .ok s => match ownFn (fun _ => Summary.any) s with
    | .error (.useAfterStore _) => true
    | _ => false
  | .error _ => false

-- as a whole: its fields which refer to no cell too
#guard !accepted pair_view_scalar.deep

-- a structure has the level of its fields: the view of a local does not leave the function
#guard accepted pair_local.deep
#guard !lives pair_local.deep

-- the structures of scalars are values of the model, as before
#guard mayStore mk_pair.deep == some [false, false]
#guard mayRefer mk_pair.deep == some [false, false]

-- the types which may hold a view: a structure with a slice field; not a structure of arrays
-- and scalars, which holds its arrays by value (a tuple of an array is a tuple of a cell when
-- its component is bound to a variable)
#guard viewShape (N := TypeName) PairSU
#guard viewShape (N := TypeName) OptS
#guard !viewShape (N := TypeName) (.adt (.crate TypeName.Pair) [Arr4, U32T] [])
#guard !viewShape (N := TypeName) (.adt (.builtin .option) [Arr4] [])
#guard !viewShape (N := TypeName)
  (.adt (.crate TypeName.Pair) [.adt (.crate TypeName.Pair) [Arr4, Arr4] [], U32T] [])
#guard viewShape (N := TypeName) (.adt (.crate TypeName.Pair) [Arr4, OptS] [])
#guard viewShape (N := TypeName) (.tuple [Arr4, U32T])

/-- `Pair { x: a, y: a }` on an array: the structure holds two copies -/
def pair_arr.deep : DeepExpr ⟨[], []⟩ [Arr4] (.adt (.crate TypeName.Pair) [Arr4, Arr4] []) :=
  .ctor (.crate TypeName.Pair) 0 [Arr4, Arr4] [] [Arr4, Arr4] rfl
    (.cons (.var .zero) (.cons (.var .zero) .nil))

#guard mayRefer pair_arr.deep == some [false]
#guard lives pair_arr.deep

end Aeneas.Deep.Tests.Mem

module
public import Aeneas.Deep.Basic
public import Aeneas.Deep.IR
public import Aeneas.Deep.Unchecked
@[expose] public section

/-! # A memory model for the views (phases M.1 and M.5)

The semantics of the IR is functional: a slice is a list, and the store through a mutable
borrow returns a new slice, the old one still being a value. The C printer renders slices,
vectors and slice iterators as *views* (a pointer and a length) and the stores through them
in place: the buffer the old view points to changes too. This file is the ground of the
memory semantics which makes that explicit (`Aeneas/Deep/MemExec.lean`, `execM`) and of its
simulation by the functional semantics (`Aeneas/Deep/MemCorrect.lean`): the heap, the memory
values, and how a memory value reads back to a value of the model.

**The heap** is a list of *cells*, each a buffer of elements of one type: the storage of a
vector, of a variable of array type, of a temporary an array is viewed through. A location is
an index in the list; a freed cell is `none`.

**The memory values** (`MVal`) are *flat by default*: a value which is not a view is the value
of the model itself (`val x`), the scalars as the structures and the arrays, which C holds by
value. The other constructors are the views and what holds them:

- `view ℓ off len`, a slice: `len` elements at `off` of the cell `ℓ`;
- `vec ℓ len cap`, a vector: the first `len` elements of the cell `ℓ`;
- `iter ℓ off len i`, a slice iterator: the slice and the index of the next element;
- `setter c i`, the backward function of the mutable borrow of the element `i` of the slice
  or the vector `c` (the application of which stores in place);
- `ref ℓ`, a *variable* of array type: the array held by the cell `ℓ` (a C local, which
  `arrayToSlice` takes a view of); this is an entry of an environment only, the value of the
  variable is the array;
- `pair`, `cont`, `done`: the tuples and the `ControlFlow` values, which may hold views;
- `struct v mk ms` (phase M.5), a structure or an enumeration *held with its fields*: its
  variant, the memory values of its fields, one of which at least refers to a cell, and the
  constructor of the variant (a ghost: the C holds the tag and the fields). A field of array
  type is held by value (`fieldsByVal`), as the C `struct` holds the array.

**Read-back** (`ofM h τ m`) is a function: the value of type `τ` the memory value `m` stands
for in the heap `h`, when there is one. A `val` reads back to itself at any type; a view reads
the elements of its cell; a structure held with its fields reads back to the value its
constructor gives from the values of the fields, read at the types of the fields of the
variant, provided this value is the variant with these fields (`Canon`, a property of the
constructors by the law of their instance). `toM` is its section on the values of the model:
tuples and `ControlFlow` values structurally, anything else by value. The read-back is a
recursion on the memory value, then on the type.

What this model does *not* represent is a view held inside a cell or at the type of a type
parameter of a function: a slice of slices, a vector of structures holding a slice, a type
parameter instantiated with a slice. Such a value is its functional value (a snapshot), which
a C pointer is not: the printer refuses these types. -/

namespace Aeneas.Deep.Mem

open Aeneas.Std Aeneas.Deep.IR

/-! ## Cells and heaps -/

/-- A buffer of elements of one type -/
structure Cell : Type 1 where
  α : Type
  elems : List α

/-- The heap: the cells, by location (`none` for a freed cell) -/
abbrev Heap : Type 1 := List (Option Cell)

/-- The cell at a location, when it is allocated and live -/
def Heap.cell (h : Heap) (ℓ : Nat) : Option Cell := (h[ℓ]?).join

/-- Allocation: the new cell is at the location `h.length` -/
def Heap.alloc (h : Heap) (c : Cell) : Heap := h ++ [some c]

/-- The update (or the release) of a cell -/
def Heap.put (h : Heap) (ℓ : Nat) (c : Option Cell) : Heap := h.set ℓ c

@[simp] theorem Heap.length_alloc (h : Heap) (c : Cell) : (h.alloc c).length = h.length + 1 := by
  simp [Heap.alloc]

@[simp] theorem Heap.length_put (h : Heap) (ℓ : Nat) (c : Option Cell) :
    (h.put ℓ c).length = h.length := by
  simp [Heap.put]

theorem Heap.cell_alloc_lt (h : Heap) (c : Cell) {ℓ : Nat} (hℓ : ℓ < h.length) :
    (h.alloc c).cell ℓ = h.cell ℓ := by
  simp [Heap.cell, Heap.alloc, List.getElem?_append_left hℓ]

@[simp] theorem Heap.cell_alloc_self (h : Heap) (c : Cell) : (h.alloc c).cell h.length = some c := by
  simp [Heap.cell, Heap.alloc]

theorem Heap.cell_put_self (h : Heap) (c : Option Cell) {ℓ : Nat} (hℓ : ℓ < h.length) :
    (h.put ℓ c).cell ℓ = c := by
  simp [Heap.cell, Heap.put, hℓ]

theorem Heap.cell_put_ne (h : Heap) (c : Option Cell) {ℓ ℓ' : Nat} (hne : ℓ ≠ ℓ') :
    (h.put ℓ c).cell ℓ' = h.cell ℓ' := by
  simp [Heap.cell, Heap.put, List.getElem?_set_ne hne]

/-- A live cell is allocated -/
theorem Heap.lt_of_cell {h : Heap} {ℓ : Nat} {c : Cell} (hc : h.cell ℓ = some c) : ℓ < h.length := by
  rcases Nat.lt_or_ge ℓ h.length with hlt | hge
  · exact hlt
  · simp [Heap.cell, List.getElem?_eq_none hge] at hc

/-! ## Casts

The cells and the values held by value carry their Lean type. A reader which expects a type
tests the equality of the two (classically: the test always succeeds on a well-typed program,
and is not part of what the C does). -/

/-- The value `x`, at the type `β`, when it is the type of `x` -/
noncomputable def castTo (β : Type) {α : Type} (x : α) : Option β :=
  @dite _ (α = β) (Classical.propDecidable _) (fun h => some (cast h x)) (fun _ => none)

@[simp] theorem castTo_self {α : Type} (x : α) : castTo α x = some x := by
  simp [castTo]

theorem castTo_eq_some {α β : Type} {x : α} {y : β} (h : castTo β x = some y) : HEq x y := by
  unfold castTo at h
  split at h
  · rename_i hαβ
    subst hαβ
    simp only [cast_eq, Option.some.injEq] at h
    rw [h]
  · contradiction

/-! ## Reading the cells -/

/-- The `len` elements at `off` of the cell `ℓ`, at the type `α` -/
noncomputable def Heap.seg (h : Heap) (α : Type) (ℓ off len : Nat) : Option (List α) :=
  (h.cell ℓ).bind fun c => (castTo (List α) c.elems).bind fun xs =>
    if off + len ≤ xs.length then some ((xs.drop off).take len) else none

theorem Heap.seg_congr {h h' : Heap} {ℓ : Nat} (hc : h'.cell ℓ = h.cell ℓ) (α : Type) (off len : Nat) :
    h'.seg α ℓ off len = h.seg α ℓ off len := by
  simp [Heap.seg, hc]

theorem Heap.seg_of_cell {h : Heap} {ℓ : Nat} {α : Type} {xs : List α} (hc : h.cell ℓ = some ⟨α, xs⟩)
    (off len : Nat) :
    h.seg α ℓ off len = if off + len ≤ xs.length then some ((xs.drop off).take len) else none := by
  simp [Heap.seg, hc]

theorem Heap.seg_length {h : Heap} {α : Type} {ℓ off len : Nat} {xs : List α}
    (hs : h.seg α ℓ off len = some xs) : xs.length = len := by
  unfold Heap.seg at hs
  cases hc : h.cell ℓ with
  | none => simp [hc] at hs
  | some c =>
    simp only [hc, Option.bind_some] at hs
    cases hx : castTo (List α) c.elems with
    | none => simp [hx] at hs
    | some ys =>
      simp only [hx, Option.bind_some] at hs
      split at hs
      · simp only [Option.some.injEq] at hs
        subst hs
        simp only [List.length_take, List.length_drop]
        omega
      · contradiction

/-- The slice of `len` elements at `off` of the cell `ℓ` -/
noncomputable def readSlice (h : Heap) (α : Type) (ℓ off len : Nat) : Option (Slice α) :=
  (h.seg α ℓ off len).bind fun xs =>
    if hl : xs.length ≤ Usize.max then some (Slice.from xs hl) else none

/-- The array of length `n` held by the cell `ℓ` -/
noncomputable def readArray (h : Heap) (α : Type) (n : Usize) (ℓ : Nat) : Option (Array α n) :=
  (h.seg α ℓ 0 n.val).bind fun xs =>
    if hl : xs.length = n.val then some (Array.from xs hl) else none

theorem readSlice_congr {h h' : Heap} {ℓ : Nat} (hc : h'.cell ℓ = h.cell ℓ) (α : Type) (off len : Nat) :
    readSlice h' α ℓ off len = readSlice h α ℓ off len := by
  simp [readSlice, Heap.seg_congr hc]

theorem readArray_congr {h h' : Heap} {ℓ : Nat} (hc : h'.cell ℓ = h.cell ℓ) (α : Type) (n : Usize) :
    readArray h' α n ℓ = readArray h α n ℓ := by
  simp [readArray, Heap.seg_congr hc]

theorem readSlice_val {h : Heap} {α : Type} {ℓ off len : Nat} {s : Slice α}
    (hs : readSlice h α ℓ off len = some s) : h.seg α ℓ off len = some s.val := by
  unfold readSlice at hs
  cases hx : h.seg α ℓ off len with
  | none => simp [hx] at hs
  | some xs =>
    simp only [hx, Option.bind_some] at hs
    split at hs
    · simp only [Option.some.injEq] at hs
      subst hs
      simp
    · contradiction

theorem readSlice_of_seg {h : Heap} {α : Type} {ℓ off len : Nat} {xs : List α}
    (hs : h.seg α ℓ off len = some xs) (hl : xs.length ≤ Usize.max) :
    readSlice h α ℓ off len = some (Slice.from xs hl) := by
  simp [readSlice, hs, hl]

theorem readArray_val {h : Heap} {α : Type} {n : Usize} {ℓ : Nat} {a : Array α n}
    (ha : readArray h α n ℓ = some a) : h.seg α ℓ 0 n.val = some a.val := by
  unfold readArray at ha
  cases hx : h.seg α ℓ 0 n.val with
  | none => simp [hx] at ha
  | some xs =>
    simp only [hx, Option.bind_some] at ha
    split at ha
    · simp only [Option.some.injEq] at ha
      subst ha
      simp
    · contradiction

/-! ## Memory values -/

/-- A memory value: the value of the model itself, unless it is a view (see the header) -/
inductive MVal : Type 1 where
  /-- A value held by value -/
  | val {α : Type} (x : α)
  /-- A variable of array type: the array held by the cell -/
  | ref (ℓ : Nat)
  /-- A slice: `len` elements at `off` of the cell -/
  | view (ℓ off len : Nat)
  /-- A vector: the first `len` elements of the cell, of capacity `cap` -/
  | vec (ℓ len cap : Nat)
  /-- A tuple of two components at least: the first, and the tuple of the others -/
  | pair (a b : MVal)
  | cont (m : MVal)
  | done (m : MVal)
  /-- A slice iterator: the slice and the index of the next element -/
  | iter (ℓ off len i : Nat)
  /-- The backward function of the borrow of the element `i` of a slice or a vector -/
  | setter (c : MVal) (i : Usize)
  /-- A structure or an enumeration held with its fields, one of which at least is not held by
  value (phase M.5): the variant, the memory values of its fields, and the constructor of the
  variant, which gives the value of the model from those of the fields. The C holds the tag
  and the fields; the constructor is the type's. -/
  | struct {Δ : List Type} {β : Type} (v : Nat) (mk : HList Δ → β) (ms : List MVal)

mutual
  /-- The cells a memory value refers to -/
  def MVal.locs : MVal → List Nat
    | .val _ => []
    | .ref ℓ => [ℓ]
    | .view ℓ _ _ => [ℓ]
    | .vec ℓ _ _ => [ℓ]
    | .pair a b => a.locs ++ b.locs
    | .cont m => m.locs
    | .done m => m.locs
    | .iter ℓ _ _ _ => [ℓ]
    | .setter c _ => c.locs
    | .struct _ _ ms => MVal.locsL ms
  /-- The cells the memory values of a list refer to -/
  def MVal.locsL : List MVal → List Nat
    | [] => []
    | m :: ms => m.locs ++ MVal.locsL ms
end

theorem MVal.mem_locsL {ms : List MVal} {ℓ : Nat} : ℓ ∈ MVal.locsL ms ↔ ∃ m ∈ ms, ℓ ∈ m.locs := by
  induction ms with
  | nil => simp [MVal.locsL]
  | cons m ms ih => simp [MVal.locsL, ih]

/-- The tuple of the memory values of the components -/
def MVal.tuple : List MVal → MVal
  | [] => .val ()
  | [m] => m
  | m :: ms => .pair m (MVal.tuple ms)

/-- Is this the type of the vectors? -/
def _root_.Aeneas.Deep.TypeRef.isVec {N : Type} : TypeRef N → Bool
  | .builtin .vec => true
  | _ => false

/-- Is this the type of the slice iterators? -/
def _root_.Aeneas.Deep.TypeRef.isSliceIter {N : Type} : TypeRef N → Bool
  | .builtin .sliceIter => true
  | _ => false

/-- Is this a slice type? -/
def _root_.Aeneas.Deep.Ty.isSlice {N : Type} : Ty N → Bool
  | .slice _ => true
  | _ => false

/-- Is this a vector type? -/
def _root_.Aeneas.Deep.Ty.isVec {N : Type} : Ty N → Bool
  | .adt T _ _ => T.isVec
  | _ => false

/-- The element type of a container (`Unit` for the other types) -/
def _root_.Aeneas.Deep.Ty.elem {N : Type} : Ty N → Ty N
  | .slice τ => τ
  | .array τ _ => τ
  | .adt _ targs _ => targs.headD .unit
  | _ => .unit

/-- Is this an array type? -/
def isArray {N : Type} : Ty N → Bool
  | .array _ _ => true
  | _ => false

/-- The entry of a variable of array type: its cell -/
def MVal.isRef : MVal → Bool
  | .ref _ => true
  | _ => false

/-- The fields of array type of a structure held with its fields are held by value (the C
`struct` holds the array): the cell of a variable of array type is an entry of an environment
only -/
def fieldsByVal {N : Type} : List (Ty N) → List MVal → Bool
  | τ :: tys, m :: ms => !(isArray τ && m.isRef) && fieldsByVal tys ms
  | _, _ => true

section
variable {N : Type} [TypeNames N]

/-! ## The values of the structures, from their fields

A structure held with its fields (`MVal.struct`) reads back to the value its constructor gives
from the values of the fields, provided this value *is* the variant with these fields: every
elimination of it applies the alternative of the variant to the fields (`Canon`; the same
notion as the one of the compiler to L, `CompileLCorrect.Canon`, restated here, upstream of
it). The constructor of a type has this property by the law of its instance
(`CtorFn.elim_ctor`), and a projection or a `switch` of such a value is one of the fields. -/

/-- The canonical form of a value of an ADT: of variant `v`, with the fields `fs`; every
elimination applies the alternative of `v` to `fs` -/
def Canon (T : TypeRef N) (ρ : TyEnv) (x : TypeRef.denote T ρ) (v : Nat)
    (hv : v < (TypeRef.variants T).length)
    (fs : HList (Tys.denote ρ ((TypeRef.variants T).getD v []))) : Prop :=
  ∃ h : (TypeRef.elim? T ρ).isSome = true,
    ∀ {τ : Type} (A : Alts ((TypeRef.variants T).map (Tys.denote ρ)) τ),
      (TypeRef.elim? T ρ).get h x A = Fn.apply (Alts.getV ρ (TypeRef.variants T) v hv A) fs

/-- The value `mk` builds from the fields `ys`, when it is a value of `T` of the variant `v`
with these fields -/
noncomputable def structOf (T : TypeRef N) (ρ : TyEnv) (v : Nat) {Δ : List Type} {β : Type}
    (mk : HList Δ → β) {Δ' : List Type} (ys : HList Δ') : Option (TypeRef.denote T ρ) :=
  open Classical in
  if h : Δ' = Tys.denote ρ ((TypeRef.variants T).getD v []) ∧ Δ' = Δ ∧ β = TypeRef.denote T ρ ∧
      v < (TypeRef.variants T).length then
    if Canon T ρ (cast h.2.2.1 (mk (h.2.1 ▸ ys))) v h.2.2.2 (h.1 ▸ ys) then
      some (cast h.2.2.1 (mk (h.2.1 ▸ ys)))
    else none
  else none

theorem structOf_some {T : TypeRef N} {ρ : TyEnv} {v : Nat} {Δ : List Type} {β : Type}
    {mk : HList Δ → β} {Δ' : List Type} {ys : HList Δ'} {x : TypeRef.denote T ρ}
    (h : structOf T ρ v mk ys = some x) :
    ∃ (hΔ : Δ' = Tys.denote ρ ((TypeRef.variants T).getD v [])) (hv : v < (TypeRef.variants T).length),
      Canon T ρ x v hv (hΔ ▸ ys) := by
  unfold structOf at h
  split at h
  · rename_i hc
    split at h
    · rename_i hcanon
      cases h
      exact ⟨hc.1, hc.2.2.2, hcanon⟩
    · cases h
  · cases h

/-- The value a constructor gives from fields is a value of the structure with these fields,
when it is in canonical form -/
theorem structOf_of_canon {T : TypeRef N} {ρ : TyEnv} {v : Nat} {Δ' : List Type}
    (hf : Δ' = Tys.denote ρ ((TypeRef.variants T).getD v [])) (hv : v < (TypeRef.variants T).length)
    (mk : HList (Tys.denote ρ ((TypeRef.variants T).getD v [])) → TypeRef.denote T ρ) (ys : HList Δ')
    (hc : Canon T ρ (mk (hf ▸ ys)) v hv (hf ▸ ys)) :
    structOf T ρ v (fun (xs : HList Δ') => mk (hf ▸ xs)) ys = some (mk (hf ▸ ys)) := by
  subst hf
  unfold structOf
  rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl, rfl, hv⟩)]
  exact ite_eq_left hc

/-! ## Read-back -/

mutual
  /-- The value of type `τ` a memory value stands for in the heap `h` -/
  noncomputable def ofM (σ : TyEnv) (h : Heap) : (τ : Ty N) → MVal → Option (τ.denote σ)
    | .tuple tys, m => ofMT σ h tys m
    | .controlFlow α β, m =>
      match m with
      | .cont a => (ofM σ h α a).map ControlFlow.cont
      | .done b => (ofM σ h β b).map ControlFlow.done
      | .val x => castTo (ControlFlow (α.denote σ) (β.denote σ)) x
      | _ => none
    | .slice τ, m =>
      match m with
      | .view ℓ off len => readSlice h (τ.denote σ) ℓ off len
      | .val x => castTo (Slice (τ.denote σ)) x
      | _ => none
    | .array τ n, m =>
      match m with
      | .ref ℓ => readArray h (τ.denote σ) (n.denote σ.consts) ℓ
      | .val x => castTo (Array (τ.denote σ) (n.denote σ.consts)) x
      | _ => none
    -- a vector and a slice iterator: the elements are read at the type of the first type
    -- argument, and the value is cast to the type of the descriptor
    | .adt T targs cargs, m =>
      match m with
      | .val x => castTo ((Ty.adt T targs cargs).denote σ) x
      | .vec ℓ len _ =>
        if T.isVec then
          (readSlice h ((targs.headD .unit).denote σ) ℓ 0 len).bind fun s =>
            castTo ((Ty.adt T targs cargs).denote σ) (⟨s⟩ : alloc.vec.Vec _)
        else none
      | .iter ℓ off len i =>
        if T.isSliceIter then
          (readSlice h ((targs.headD .unit).denote σ) ℓ off len).bind fun s =>
            castTo ((Ty.adt T targs cargs).denote σ) (⟨s, i⟩ : core.slice.iter.Iter _)
        else none
      -- a structure held with its fields: the fields are read at the descriptors of the
      -- variant, at the arguments of the type
      | .struct v mk ms =>
        if fieldsByVal (((TypeRef.variants T).getD v []).map (subst targs cargs)) ms then
          (ofMs σ h (((TypeRef.variants T).getD v []).map (subst targs cargs)) ms).bind fun ys =>
            structOf T (Ty.argEnv σ targs cargs) v mk ys.toHList
        else none
      | _ => none
    -- the setter at an index (within the container: the borrow read it) of a slice or of a
    -- vector, read at the element type of the result
    | .arrow α β, m =>
      match m with
      | .val x => castTo (α.denote σ → β.denote σ) x
      | .setter (.view ℓ off len) i =>
        if β.isSlice then
          (readSlice h (β.elem.denote σ) ℓ off len).bind fun s =>
            if i.val < len then castTo (α.denote σ → β.denote σ) (Slice.set s i) else none
        else none
      | .setter (.vec ℓ len _) i =>
        if β.isVec then
          (readSlice h (β.elem.denote σ) ℓ 0 len).bind fun s =>
            if i.val < len then castTo (α.denote σ → β.denote σ) (alloc.vec.Vec.set ⟨s⟩ i) else none
        else none
      | _ => none
    | .var i, m => match m with | .val x => castTo (tyAt σ.types i) x | _ => none
    | .scalar ty, m => match m with | .val x => castTo ty.denote x | _ => none
    | .bool, m => match m with | .val x => castTo Bool x | _ => none
    | .char, m => match m with | .val x => castTo Char x | _ => none
    | .unit, m => match m with | .val x => castTo Unit x | _ => none
    | .str, m => match m with | .val x => castTo Str x | _ => none
    | .result τ, m => match m with | .val x => castTo (Result (τ.denote σ)) x | _ => none
  termination_by τ m => (sizeOf m, sizeOf τ)
  /-- The value of a tuple -/
  noncomputable def ofMT (σ : TyEnv) (h : Heap) : (tys : List (Ty N)) → MVal → Option (Tys.denoteTuple σ tys)
    | [], m => match m with | .val x => castTo Unit x | _ => none
    | [τ], m => ofM σ h τ m
    | τ :: τ' :: tys, m =>
      match m with
      | .pair a b =>
        (ofM σ h τ a).bind fun x => (ofMT σ h (τ' :: tys) b).map fun y => (x, y)
      | .val x => castTo (τ.denote σ × Tys.denoteTuple σ (τ' :: tys)) x
      | _ => none
  termination_by tys m => (sizeOf m, sizeOf tys)
  /-- The values of a list of memory values, at their types -/
  noncomputable def ofMs (σ : TyEnv) (h : Heap) : (tys : List (Ty N)) → List MVal → Option (Env N σ tys)
    | [], [] => some .nil
    | τ :: tys, m :: ms => (ofM σ h τ m).bind fun x => (ofMs σ h tys ms).map fun xs => x ::ₑ xs
    | _, _ => none
  termination_by tys ms => (sizeOf ms, sizeOf tys)
end

mutual
  /-- The memory value of a value of the model: a tuple and a `ControlFlow` structurally,
  anything else by value -/
  def toM (σ : TyEnv) : (τ : Ty N) → τ.denote σ → MVal
    | .tuple tys, x => toMT σ tys x
    | .controlFlow α β, x =>
      match x with
      | .cont a => .cont (toM σ α a)
      | .done b => .done (toM σ β b)
    | .var _, x => .val x
    | .scalar _, x => .val x
    | .bool, x => .val x
    | .char, x => .val x
    | .unit, x => .val x
    | .str, x => .val x
    | .adt _ _ _, x => .val x
    | .array _ _, x => .val x
    | .slice _, x => .val x
    | .result _, x => .val x
    | .arrow _ _, x => .val x
  def toMT (σ : TyEnv) : (tys : List (Ty N)) → Tys.denoteTuple σ tys → MVal
    | [], x => .val x
    | [τ], x => toM σ τ x
    | τ :: τ' :: tys, x => .pair (toM σ τ x.1) (toMT σ (τ' :: tys) x.2)
end

/-! ### The clauses of the read-back -/

variable (σ : TyEnv) (h : Heap)

mutual
  /-- A value held by value reads back at its type, whatever the type -/
  theorem ofM_val : ∀ (τ : Ty N) {α : Type} (x : α), ofM σ h τ (.val x) = castTo (τ.denote σ) x
    | .tuple tys, _, x => by rw [ofM]; exact ofMT_val tys x
    | .controlFlow _ _, _, _ => by simp [ofM]
    | .slice _, _, _ => by simp [ofM]
    | .array _ _, _, _ => by simp [ofM]
    | .adt _ _ _, _, _ => by simp [ofM]
    | .arrow _ _, _, _ => by simp [ofM]
    | .var _, _, _ => by simp [ofM]
    | .scalar _, _, _ => by simp [ofM]
    | .bool, _, _ => by simp [ofM]
    | .char, _, _ => by simp [ofM]
    | .unit, _, _ => by simp [ofM]
    | .str, _, _ => by simp [ofM]
    | .result _, _, _ => by simp [ofM]
  theorem ofMT_val : ∀ (tys : List (Ty N)) {α : Type} (x : α),
      ofMT σ h tys (.val x) = castTo (Tys.denoteTuple σ tys) x
    | [], _, _ => by simp [ofMT]
    | [τ], _, x => by rw [ofMT]; exact ofM_val τ x
    | _ :: _ :: _, _, _ => by simp [ofMT]
end

@[simp] theorem ofM_val_self (τ : Ty N) (x : τ.denote σ) : ofM σ h τ (.val x) = some x := by
  rw [ofM_val, castTo_self]

mutual
  /-- The memory value of a value reads back to it -/
  theorem ofM_toM : ∀ (τ : Ty N) (x : τ.denote σ), ofM σ h τ (toM σ τ x) = some x
    | .tuple tys, x => by rw [toM, ofM]; exact ofMT_toMT tys x
    | .controlFlow α β, x => by
      cases x with
      | cont a => simp [toM, ofM, ofM_toM α a]
      | done b => simp [toM, ofM, ofM_toM β b]
    | .var _, x => by rw [toM]; exact ofM_val_self σ h _ x
    | .scalar _, x => by rw [toM]; exact ofM_val_self σ h _ x
    | .bool, x => by rw [toM]; exact ofM_val_self σ h _ x
    | .char, x => by rw [toM]; exact ofM_val_self σ h _ x
    | .unit, x => by rw [toM]; exact ofM_val_self σ h _ x
    | .str, x => by rw [toM]; exact ofM_val_self σ h _ x
    | .adt _ _ _, x => by rw [toM]; exact ofM_val_self σ h _ x
    | .array _ _, x => by rw [toM]; exact ofM_val_self σ h _ x
    | .slice _, x => by rw [toM]; exact ofM_val_self σ h _ x
    | .result _, x => by rw [toM]; exact ofM_val_self σ h _ x
    | .arrow _ _, x => by rw [toM]; exact ofM_val_self σ h _ x
  theorem ofMT_toMT : ∀ (tys : List (Ty N)) (x : Tys.denoteTuple σ tys),
      ofMT σ h tys (toMT σ tys x) = some x
    | [], x => by simp [toMT, ofMT]
    | [τ], x => by rw [toMT, ofMT]; exact ofM_toM τ x
    | τ :: τ' :: tys, x => by
      simp [toMT, ofMT, ofM_toM τ x.1, ofMT_toMT (τ' :: tys) x.2]
end

mutual
  /-- The memory value of a value of the model refers to no cell -/
  theorem locs_toM : ∀ (τ : Ty N) (x : τ.denote σ), (toM σ τ x).locs = []
    | .tuple tys, x => by rw [toM]; exact locs_toMT tys x
    | .controlFlow α β, x => by
      cases x with
      | cont a => simp [toM, MVal.locs, locs_toM α a]
      | done b => simp [toM, MVal.locs, locs_toM β b]
    | .var _, _ => by simp [toM, MVal.locs]
    | .scalar _, _ => by simp [toM, MVal.locs]
    | .bool, _ => by simp [toM, MVal.locs]
    | .char, _ => by simp [toM, MVal.locs]
    | .unit, _ => by simp [toM, MVal.locs]
    | .str, _ => by simp [toM, MVal.locs]
    | .adt _ _ _, _ => by simp [toM, MVal.locs]
    | .array _ _, _ => by simp [toM, MVal.locs]
    | .slice _, _ => by simp [toM, MVal.locs]
    | .result _, _ => by simp [toM, MVal.locs]
    | .arrow _ _, _ => by simp [toM, MVal.locs]
  theorem locs_toMT : ∀ (tys : List (Ty N)) (x : Tys.denoteTuple σ tys), (toMT σ tys x).locs = []
    | [], _ => by simp [toMT, MVal.locs]
    | [τ], x => by rw [toMT]; exact locs_toM τ x
    | τ :: τ' :: tys, x => by
      simp [toMT, MVal.locs, locs_toM τ x.1, locs_toMT (τ' :: tys) x.2]
end

/-! ### The frame

The read-back of a memory value only depends on the cells it refers to. -/

mutual
  theorem ofM_congr {h h' : Heap} : ∀ (τ : Ty N) (m : MVal),
      (∀ ℓ ∈ m.locs, h'.cell ℓ = h.cell ℓ) → ofM σ h' τ m = ofM σ h τ m
    | .tuple tys, m, hm => by rw [ofM, ofM]; exact ofMT_congr tys m hm
    | .controlFlow α β, m, hm => by
      cases m <;> simp only [ofM]
      case cont a => rw [ofM_congr α a hm]
      case done b => rw [ofM_congr β b hm]
    | .slice τ, m, hm => by
      cases m <;> simp only [ofM]
      case view ℓ off len => exact readSlice_congr (hm ℓ (by simp [MVal.locs])) _ _ _
    | .array τ n, m, hm => by
      cases m <;> simp only [ofM]
      case ref ℓ => exact readArray_congr (hm ℓ (by simp [MVal.locs])) _ _
    | .adt T targs cargs, m, hm => by
      cases m <;> simp only [ofM]
      case vec ℓ len cap => rw [readSlice_congr (hm ℓ (by simp [MVal.locs]))]
      case iter ℓ off len i => rw [readSlice_congr (hm ℓ (by simp [MVal.locs]))]
      case struct v mk ms => rw [ofMs_congr _ ms (fun ℓ hℓ => hm ℓ (by simpa [MVal.locs] using hℓ))]
    | .arrow α β, m, hm => by
      cases m
      case setter c i =>
        cases c <;> simp only [ofM]
        case view ℓ off len => rw [readSlice_congr (hm ℓ (by simp [MVal.locs]))]
        case vec ℓ len cap => rw [readSlice_congr (hm ℓ (by simp [MVal.locs]))]
      all_goals simp only [ofM]
    | .var _, m, _ => by cases m <;> simp [ofM]
    | .scalar _, m, _ => by cases m <;> simp [ofM]
    | .bool, m, _ => by cases m <;> simp [ofM]
    | .char, m, _ => by cases m <;> simp [ofM]
    | .unit, m, _ => by cases m <;> simp [ofM]
    | .str, m, _ => by cases m <;> simp [ofM]
    | .result _, m, _ => by cases m <;> simp [ofM]
  termination_by τ m => (sizeOf m, sizeOf τ)
  theorem ofMT_congr {h h' : Heap} : ∀ (tys : List (Ty N)) (m : MVal),
      (∀ ℓ ∈ m.locs, h'.cell ℓ = h.cell ℓ) → ofMT σ h' tys m = ofMT σ h tys m
    | [], m, _ => by cases m <;> simp [ofMT]
    | [τ], m, hm => by rw [ofMT, ofMT]; exact ofM_congr τ m hm
    | τ :: τ' :: tys, m, hm => by
      cases m <;> simp only [ofMT]
      case pair a b =>
        rw [ofM_congr τ a (fun ℓ hℓ => hm ℓ (by simp [MVal.locs, hℓ])),
          ofMT_congr (τ' :: tys) b (fun ℓ hℓ => hm ℓ (by simp [MVal.locs, hℓ]))]
  termination_by tys m => (sizeOf m, sizeOf tys)
  /-- The values of a list of memory values only depend on the cells they refer to -/
  theorem ofMs_congr {h h' : Heap} : ∀ (tys : List (Ty N)) (ms : List MVal),
      (∀ ℓ ∈ MVal.locsL ms, h'.cell ℓ = h.cell ℓ) → ofMs σ h' tys ms = ofMs σ h tys ms
    | [], [], _ => by simp [ofMs]
    | [], _ :: _, _ => by simp [ofMs]
    | _ :: _, [], _ => by simp [ofMs]
    | τ :: tys, m :: ms, hm => by
      rw [ofMs, ofMs, ofM_congr τ m (fun ℓ hℓ => hm ℓ (by simp [MVal.locsL, hℓ])),
        ofMs_congr tys ms (fun ℓ hℓ => hm ℓ (by simp [MVal.locsL, hℓ]))]
  termination_by tys ms => (sizeOf ms, sizeOf tys)
end

end

section
variable {N F G : Type} [TypeNames N] [FunSigs F N] [GlobalNames G N] {σ : TyEnv}

/-- The index of the variable an expression is, if it is one -/
def _root_.Aeneas.Deep.IR.IExpr.var? {Γ : List (Ty N)} {τ : Ty N} : IExpr N F G σ Γ τ → Option Nat
  | .var v => some v.toNat
  | _ => none

/-- The index of the variable the first of a list of expressions is -/
def _root_.Aeneas.Deep.IR.IExprs.headVar? {Γ : List (Ty N)} {tys : List (Ty N)} :
    IExprs N F G σ Γ tys → Option Nat
  | .cons e _ => e.var?
  | .nil => none

end

end Aeneas.Deep.Mem

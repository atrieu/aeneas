module
public import Aeneas.Deep.Mem
@[expose] public section

/-! # The memory semantics of the IR (phases M.2, M.5, M.5b and M.5c)

`Stmt.execM` interprets a statement of the IR over the heap of `Aeneas/Deep/Mem.lean`, on
memory values: it is the unchecked semantics `Stmt.execU` (`Aeneas/Deep/Unchecked.lean`) with
the views made explicit. An operation which neither makes a view nor stores is the operation
of the model on the values its operands read back to (`ofM`), its result held by value
(`toM`): for those the two semantics are the same by construction. What differs is:

- **the variables of array type** are cells (the C locals): binding one allocates a cell which
  holds a copy of the array, reading one copies the array out, and `arrayToSlice a`,
  `into_iter` on `&a` are views of the cell (of a temporary cell when the array is not a
  variable);
- **the slice iterators** are the view of their slice and an index;
- **the stores** are in place: `sliceUpdate`, `vecPush` (which moves the buffer when it is
  full: the old cell is freed), and the application of the backward function of a mutable
  borrow of an element of a slice or of a vector. Their value is the view they stored through;
- **the borrow of an array as a slice** (`as_mut_slice`) is a view of a fresh cell holding a
  copy of the array, with the function writing a slice back into the array;
- **the calls** to the functions of the crate go through a table of memory implementations
  (`Impl`): the views are passed as they are, and the callee may store through them;
- **the structures which hold a view** (phase M.5) are held with their fields: a constructor
  one of whose arguments refers to a cell gives a `struct` of the memory values of its
  arguments (those of array type copied into it, `fieldVals`), a projection of a `struct` is
  the memory value of the field, and a `switch` on one binds the fields of its variant to
  their memory values (`MVal.fields?`);
- **the vectors and the slices whose elements hold views** (phase M.5b: `deepTy` of the
  element type) are views of cells of memory values (`MVal.deep`): `Vec::new` allocates one,
  `push` and the store of an element (`sliceUpdate`, the setter of a borrow) store the memory
  value of the element, and an element read (`[i]`, a borrow) is its memory value, a view of
  what the container refers to. The slice iterators and the arrays of such elements are not
  rendered on memory values: the discipline refuses them;
- **the type parameters** (phase M.5c): the semantics is the one of an instance of the body
  (`TVars`). A value at the type of a type parameter is passed as it is, a view when the
  parameter is instantiated with a type which holds views, and a container of such values is
  then a buffer of memory values (`deepTy` of a type variable is its instance's).

Everything else (the scalar operations, the ADTs none of whose fields refers to a cell, the
arrays held by value, the range iterators, the borrows of the elements of an array, whose
backward function copies) is the functional semantics. A `switch` on a structure held by
value takes its scrutinee apart with the eliminator of its type, at a result type which names
the variant and its fields (the eliminators of the closed world only eliminate into small
types), and runs the branch of the variant.

The semantics is not executable: reading a cell or a value held by value at a type is a
(classical) test of the equality of two Lean types (`castTo`). -/

namespace Aeneas.Deep.Mem

open Aeneas.Std Aeneas.Deep.IR

noncomputable section

/-! ## Stores -/

/-- The store of `x` at the index `i` of the cell `ℓ` (in place) -/
def Heap.store (h : Heap) (α : Type) (ℓ i : Nat) (x : α) : Option Heap :=
  (h.cell ℓ).bind fun c => (castTo (List α) c.elems).bind fun xs =>
    if i < xs.length then some (h.put ℓ (some ⟨α, xs.set i x⟩)) else none

/-- The store of the memory value `m` at the index `i` of the cell of memory values `ℓ` (in
place: the buffer holds the view, as the C holds the pointer) -/
def Heap.storeN (h : Heap) (ℓ i : Nat) (m : MVal) : Option Heap :=
  (h.nest ℓ).bind fun ms => if i < ms.length then some (h.putN ℓ (some (ms.set i m))) else none

/-- The `usize` held by a memory value -/
def MVal.usize? : MVal → Option Usize
  | .val x => castTo Usize x
  | _ => none

section
variable {N : Type} [TypeNames N] [TVars N]


/-! ## Bindings

A variable of array type is a cell holding a copy of the array (the local of the C, which a
view may point into); the other variables hold their memory value. -/

/-- The entry of the environment for a variable of type `τ` bound to `m`: a new cell for an
array; the value otherwise (a copy, were it the cell of an array) -/
def bindVar (σ : TyEnv) (τ : Ty N) (m : MVal) (h : Heap) : Option (MVal × Heap) :=
  match τ with
  | .array τ' n =>
    (ofM σ h (.array τ' n) m).map fun a => (.ref h.length, h.alloc ⟨τ'.denote σ, a.val⟩)
  | τ =>
    match m with
    | .ref _ => (ofM σ h τ m).map fun x => (toM σ τ x, h)
    | m => some (m, h)

mutual
  /-- The entries of the variables of a pattern matched against a memory value -/
  def _root_.Aeneas.Deep.Pat.bindM (σ : TyEnv) :
      {α : Ty N} → {Δ : List (Ty N)} → Pat N α Δ → MVal → Heap → Option (List MVal × Heap)
    | α, _, .var, m, h => (bindVar σ α m h).map fun r => ([r.1], r.2)
    | _, _, .ignore, _, h => some ([], h)
    | _, _, .tuple ps, m, h => ps.bindM σ m h
  def _root_.Aeneas.Deep.Pats.bindM (σ : TyEnv) :
      {tys : List (Ty N)} → {Δ : List (Ty N)} → Pats N tys Δ → MVal → Heap → Option (List MVal × Heap)
    | _, _, .nil, _, h => some ([], h)
    | _, _, .cons p .nil, m, h => p.bindM σ m h
    | _, _, .cons (τ := τ) p (.cons (τ := τ') (tys := tys) q ps), m, h =>
      match m with
      | .pair a b =>
        (p.bindM σ a h).bind fun r => ((Pats.cons q ps).bindM σ b r.2).map fun r' => (r.1 ++ r'.1, r'.2)
      -- a tuple held by value is taken apart as a value
      | .val y =>
        (castTo (τ.denote σ × Tys.denoteTuple σ (τ' :: tys)) y).bind fun z =>
          (p.bindM σ (toM σ τ z.1) h).bind fun r =>
            ((Pats.cons q ps).bindM σ (.val z.2) r.2).map fun r' => (r.1 ++ r'.1, r'.2)
      | _ => none
end

/-- The entries of the variables bound to a list of memory values, at their types: the
parameters of a function from its arguments (the parameters of array type are locals of the
callee), the fields of a structure held with its fields -/
def bindParams (σ : TyEnv) : (Γ : List (Ty N)) → List MVal → Heap → Option (List MVal × Heap)
  | [], [], h => some ([], h)
  | τ :: Γ, m :: ms, h =>
    (bindVar σ τ m h).bind fun r => (bindParams σ Γ ms r.2).map fun r' => (r.1 :: r'.1, r'.2)
  | _, _, _ => none

/-- The fields of a structure held with its fields, from the memory values of the arguments of
its constructor: a field of array type is copied into the structure -/
def fieldVals (σ : TyEnv) (h : Heap) : List (Ty N) → List MVal → Option (List MVal)
  | [], [] => some []
  | τ :: tys, m :: ms =>
    (if isArray τ then (ofM σ h τ m).map (toM σ τ) else some m).bind fun m' =>
      (fieldVals σ h tys ms).map fun ms' => m' :: ms'
  | _, _ => none

/-- The variant and the fields of a structure held with its fields, one of which refers to a
cell (a structure none of whose fields does is a value of the model) -/
def MVal.fields? : MVal → Option (Nat × List MVal)
  | .struct v _ ms => if (MVal.locsL ms).isEmpty then none else some (v, ms)
  | _ => none

/-- A value of the model with its descriptor -/
abbrev Dyn (N : Type) [TypeNames N] (σ : TyEnv) : Type := (τ : Ty N) × τ.denote σ

/-- The fields of a variant, with their descriptors -/
def dynOfHList (σ : TyEnv) : (Δ : List (Ty N)) → HList (Tys.denote σ Δ) → List (Dyn N σ)
  | [], .nil => []
  | τ :: Δ, .cons x xs => ⟨τ, x⟩ :: dynOfHList σ Δ xs

/-- The alternatives naming the variant (from `i`) and its fields: the eliminators of the
closed world eliminate into small types, which the results of the memory semantics are not -/
def tagAlts (σ : TyEnv) : (i : Nat) → (shape : List (List (Ty N))) →
    Alts (shape.map (Tys.denote σ)) (Nat × List (Dyn N σ))
  | _, [] => ()
  | i, Δ :: shape =>
    (HList.curry (Tys.denote σ Δ) (fun fields => (i, dynOfHList σ Δ fields)), tagAlts σ (i + 1) shape)

/-- The entries of the variables bound to the fields of a variant -/
def bindDyns (σ : TyEnv) : List (Dyn N σ) → Heap → Option (List MVal × Heap)
  | [], h => some ([], h)
  | d :: ds, h =>
    (bindVar σ d.1 (toM σ d.1 d.2) h).bind fun r => (bindDyns σ ds r.2).map fun r' => (r.1 :: r'.1, r'.2)

/-! ## The primitives which make a view or store -/

/-- The primitives on views: `none` when the primitive, on these arguments, is the one of the
model (a container held by value). `ent` is the entry of the first argument when it is a
variable: an array variable is viewed in place. -/
def primM (σ : TyEnv) (p : Prim) (targs inputs : List (Ty N)) (ent : Option MVal) (ms : List MVal)
    (h : Heap) : Option (Option (MVal × Heap)) :=
  match p, inputs, ent, ms with
  -- the view of an array variable, or of a temporary holding the array
  | .arrayToSlice, [.array _ n], some (.ref ℓ), _ => some (some (.view ℓ 0 (n.denote σ.consts).val, h))
  | .arrayToSlice, [.array τ n], _, [m] =>
    some ((ofM σ h (.array τ n) m).map fun a =>
      (.view h.length 0 a.val.length, h.alloc ⟨τ.denote σ, a.val⟩))
  | .arrayIntoIter, [.array _ n], some (.ref ℓ), _ =>
    some (some (.iter ℓ 0 (n.denote σ.consts).val 0, h))
  | .arrayIntoIter, [.array τ n], _, [m] =>
    some ((ofM σ h (.array τ n) m).map fun a =>
      (.iter h.length 0 a.val.length 0, h.alloc ⟨τ.denote σ, a.val⟩))
  -- the iterators: the slice and the index
  | .sliceIter, _, _, [.view ℓ off len] => some (some (.iter ℓ off len 0, h))
  | .sliceIntoIter, _, _, [.view ℓ off len] => some (some (.iter ℓ off len 0, h))
  | .sliceIterNext, [it], _, [.iter ℓ off len i] =>
    some ((h.seg (it.elem.denote σ) ℓ off len).bind fun xs =>
      if i < len then
        (xs[i]?).map fun x => (.pair (.val (some x)) (.iter ℓ off len (i + 1)), h)
      else some (.pair (.val (none : Option (it.elem.denote σ))) (.iter ℓ off len i), h))
  -- a sub-slice: the view of the elements of the range (none out of bounds, where the model
  -- fails)
  | .sliceIndexRange, _, _, [.view ℓ off len, mr] =>
    some ((ofM σ h (.adt (.builtin .range) [.scalar (.u .Usize)] [] : Ty N) mr).bind
      fun (r : core.ops.range.Range Usize) =>
        if r.start.val ≤ r.end.val ∧ r.end.val ≤ len then
          some (.view ℓ (off + r.start.val) (r.end.val - r.start.val), h)
        else none)
  -- the stores, in place
  | .sliceUpdate, [_, _, τx], _, [.view ℓ off len, mi, mx] =>
    some (mi.usize?.bind fun i => (ofM σ h τx mx).bind fun x =>
      if i.val < len then
        (h.store (τx.denote σ) ℓ (off + i.val) x).map fun h' => (.view ℓ off len, h')
      else none)
  | .vecPush, [_, τx], _, [.vec ℓ len cap, mx] =>
    some ((ofM σ h τx mx).bind fun x => (h.seg (τx.denote σ) ℓ 0 len).map fun xs =>
      if len < cap then (.vec ℓ (len + 1) cap, h.put ℓ (some ⟨τx.denote σ, xs ++ [x]⟩))
      -- the buffer is full: it moves, and the old one is freed
      else (.vec h.length (len + 1) (if cap = 0 then 8 else 2 * cap),
        (h.alloc ⟨τx.denote σ, xs ++ [x]⟩).put ℓ none))
  -- an empty buffer: of memory values when the elements hold views (phase M.5b)
  | .vecNew, _, _, [] =>
    some (some (if deepTy (targs.headD .unit) then (.deep (.vec h.length 0 0) [], h.allocN [])
      else (.vec h.length 0 0, h.alloc ⟨(targs.headD .unit).denote σ, []⟩)))
  -- `lift` (a value as a `Result`): the value itself, a view as it is
  | .lift, _, _, [m] => some (some (m, h))
  -- the containers of memory values (phase M.5b): an element is its memory value, a view of
  -- what it refers to, and `push` stores the memory value
  | .sliceIndex, _, _, [.deep (.view ℓ off len) inner, mi] =>
    if deepTy (targs.headD .unit) then
      some (mi.usize?.bind fun i => (h.segN ℓ off len inner).bind fun ms =>
        (ms[i.val]?).map fun m => (m, h))
    else none
  | .vecIndex, _, _, [.deep (.vec ℓ len _) inner, mi] =>
    if deepTy (targs.headD .unit) then
      some (mi.usize?.bind fun i => (h.segN ℓ 0 len inner).bind fun ms =>
        (ms[i.val]?).map fun m => (m, h))
    else none
  | .sliceUpdate, _, _, [.deep (.view ℓ off len) inner, mi, mx] =>
    if deepTy (targs.headD .unit) then
      some (mi.usize?.bind fun i =>
        if i.val < len then
          (h.storeN ℓ (off + i.val) mx).map fun h' => (.deep (.view ℓ off len) (inner ++ mx.locs), h')
        else none)
    else none
  | .vecPush, _, _, [.deep (.vec ℓ len cap) inner, mx] =>
    if deepTy (targs.headD .unit) then
      some ((h.segN ℓ 0 len inner).map fun ms =>
        if len < cap then
          (.deep (.vec ℓ (len + 1) cap) (inner ++ mx.locs), h.putN ℓ (some (ms ++ [mx])))
        -- the buffer is full: it moves, and the old one is freed
        else (.deep (.vec h.length (len + 1) (if cap = 0 then 8 else 2 * cap)) (inner ++ mx.locs),
          (h.allocN (ms ++ [mx])).putN ℓ none))
    else none
  | _, _, _, _ => none

/-- The borrows on views: the element of a slice or of a vector with its setter, an array as a
slice (a view of a fresh cell holding a copy of the array, and the function writing a slice
back), the elements of a range of an array (likewise, the view at the start of the range). `none` when the borrow is the one of the model (an element of an array, a container
held by value). -/
def borrowM (σ : TyEnv) (m : MutIndex) (inputs : List (Ty N)) (ms : List MVal) (h : Heap) :
    Option (Option (MVal × Heap)) :=
  match m, inputs, ms with
  | .slice, [ct, _], [.view ℓ off len, mi] =>
    some (mi.usize?.bind fun i => (h.seg (ct.elem.denote σ) ℓ off len).bind fun xs =>
      (xs[i.val]?).map fun x => (.pair (.val x) (.setter (.view ℓ off len) i), h))
  | .vec, [ct, _], [.vec ℓ len cap, mi] =>
    some (mi.usize?.bind fun i => (h.seg (ct.elem.denote σ) ℓ 0 len).bind fun xs =>
      (xs[i.val]?).map fun x => (.pair (.val x) (.setter (.vec ℓ len cap) i), h))
  | .arraySlice, [.array τ n], [ma] =>
    some ((ofM σ h (.array τ n) ma).map fun a =>
      (.pair (.view h.length 0 a.val.length) (.val (Array.from_slice a)),
        h.alloc ⟨τ.denote σ, a.val⟩))
  -- the elements of a range of an array: a view of a new cell holding a copy of the array, at
  -- the start of the range; the backward function of the model, by value
  | .arraySubslice, [.array τ n, _], [ma, mr] =>
    some ((ofM σ h (.array τ n) ma).bind fun a =>
      (ofM σ h (.adt (.builtin .range) [.scalar (.u .Usize)] [] : Ty N) mr).bind
        fun (r : core.ops.range.Range Usize) =>
        (Option.ofResult (core.array.Array.index_mut
          (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice (τ.denote σ))) a r)).map
          fun p => (.pair (.view h.length r.start.val (r.end.val - r.start.val)) (.val p.2),
            h.alloc ⟨τ.denote σ, a.val⟩))
  -- an element of a slice or of a vector of memory values (phase M.5b): its memory value, and
  -- its setter
  | .slice, [ct, _], [.deep (.view ℓ off len) inner, mi] =>
    if deepTy ct.elem then
      some (mi.usize?.bind fun i => (h.segN ℓ off len inner).bind fun ms =>
        (ms[i.val]?).map fun m => (.pair m (.setter (.deep (.view ℓ off len) inner) i), h))
    else none
  | .vec, [ct, _], [.deep (.vec ℓ len cap) inner, mi] =>
    if deepTy ct.elem then
      some (mi.usize?.bind fun i => (h.segN ℓ 0 len inner).bind fun ms =>
        (ms[i.val]?).map fun m => (.pair m (.setter (.deep (.vec ℓ len cap) inner) i), h))
    else none
  | _, _, _ => none

/-- The application of a closure: the setter of a slice or of a vector stores in place, and
its value is the container; any other closure is held by value and applied -/
def applyM (σ : TyEnv) (α β : Ty N) (mf ma : MVal) (h : Heap) : Option (MVal × Heap) :=
  -- a closure held by value
  let byVal : Option (MVal × Heap) :=
    (ofM σ h (.arrow α β) mf).bind fun g => (ofM σ h α ma).map fun x => (toM σ β (g x), h)
  match mf with
  | .setter (.view ℓ off len) i =>
    (ofM σ h α ma).bind fun x =>
      (h.store (α.denote σ) ℓ (off + i.val) x).map fun h' => (.view ℓ off len, h')
  | .setter (.vec ℓ len cap) i =>
    (ofM σ h α ma).bind fun x =>
      (h.store (α.denote σ) ℓ i.val x).map fun h' => (.vec ℓ len cap, h')
  -- the setter of an element which holds views: the memory value is stored (phase M.5b)
  | .setter (.deep (.view ℓ off len) inner) i =>
    if deepTy α then
      (h.storeN ℓ (off + i.val) ma).map fun h' => (.deep (.view ℓ off len) (inner ++ ma.locs), h')
    else byVal
  | .setter (.deep (.vec ℓ len cap) inner) i =>
    if deepTy α then
      (h.storeN ℓ i.val ma).map fun h' => (.deep (.vec ℓ len cap) (inner ++ ma.locs), h')
    else byVal
  | _ => byVal

/-! ## Loops -/

/-- The payload of a `ControlFlow` memory value: `inl` to continue, `inr` to break -/
def cfM (σ : TyEnv) (α β : Ty N) : MVal → Option (MVal ⊕ MVal)
  | .cont m => some (.inl m)
  | .done m => some (.inr m)
  | .val x =>
    (castTo (ControlFlow (α.denote σ) (β.denote σ)) x).map fun
      | .cont a => .inl (toM σ α a)
      | .done b => .inr (toM σ β b)
  | _ => none

/-- The value of a statement of type `τ`, from the memory value of type `τ`: the value of a
`Result` held by value (`none` for a failure) -/
def valueM (σ : TyEnv) (h : Heap) : (τ : Ty N) → MVal → Option MVal
  | .result α, m => (ofM σ h (.result α) m).bind fun r => (Option.ofResult r).map (toM σ α)
  | _, m => some m

end

/-- The memory loop: the body is iterated on the state and the heap -/
def loopM (body : MVal → Heap → Option (MVal × Heap)) (cf : MVal → Option (MVal ⊕ MVal))
    (m : MVal) (h : Heap) : Option (MVal × Heap) := do
  let r ← body m h
  match ← cf r.1 with
  | .inl m' => loopM body cf m' r.2
  | .inr m' => pure (m', r.2)
partial_fixpoint

/-! ## The semantics -/

/-- The memory implementations of the functions of the crate: the function `f` at the type
and const-generic arguments, on the memory values of its arguments -/
structure Impl (N F : Type) : Type 1 where
  call : F → List (Ty N) → List CArg → List MVal → Heap → Option (MVal × Heap)

/-- A call, on the memory values of its arguments: the memory implementation of a function of
the crate; a primitive on views, or else the function of the model (`flat`: its value on the
values of the arguments) -/
def callM {N F : Type} [TypeNames N] [TVars N] (I : Impl N F) (σ : TyEnv) (f : FunRef F) (targs : List (Ty N))
    (cargs : List CArg) (inputs : List (Ty N)) (ent : Option MVal) (ms : List MVal) (h : Heap)
    (flat : Option (MVal × Heap)) : Option (MVal × Heap) :=
  match f with
  | .crate fn => I.call fn targs cargs ms h
  | .prim p => (primM σ p targs inputs ent ms h).getD flat

section
variable {N F G : Type} [TypeNames N] [TVars N] [FunNames F N] [GlobalNames G N] {σ : TyEnv}

variable (I : Impl N F)

mutual
  /-- The memory value of a pure expression, and the heap after its allocations and stores -/
  def _root_.Aeneas.Deep.IR.IExpr.evalM {Γ : List (Ty N)} : {τ : Ty N} →
      IExpr N F G σ Γ τ → List MVal → Heap → Option (MVal × Heap)
    -- the value of a variable; of an array variable, a copy of the array
    | τ, .var v, me, h =>
      (me[v.toNat]?).bind fun m =>
        match m with
        | .ref _ => (ofM σ h τ m).map fun x => (toM σ τ x, h)
        | m => some (m, h)
    | _, .appVar (α := α) (β := β) f a, me, h =>
      (a.evalM me h).bind fun r => (me[f.toNat]?).bind fun mf => applyM σ α β mf r.1 r.2
    | _, .uscalarLit _ n hn, _, h => some (.val (UScalar.ofNat n hn), h)
    | _, .iscalarLit _ n hn, _, h => some (.val (IScalar.ofInt n hn), h)
    | _, .boolLit b, _, h => some (.val b, h)
    | _, .unitLit, _, h => some (.val (), h)
    | _, .scalarBitop op ty a b, me, h =>
      (a.evalM me h).bind fun ra => (ofM σ ra.2 (.scalar ty : Ty N) ra.1).bind fun x =>
        (b.evalM me ra.2).bind fun rb => (ofM σ rb.2 (.scalar ty : Ty N) rb.1).map fun y =>
          (.val (op.denote ty x y), rb.2)
    | _, .bitNot ty a, me, h =>
      (a.evalM me h).bind fun r => (ofM σ r.2 (.scalar ty : Ty N) r.1).map fun x => (.val (ty.bitNot x), r.2)
    | _, .cast src tgt a, me, h =>
      (a.evalM me h).bind fun r => (ofM σ r.2 (.scalar src : Ty N) r.1).map fun x =>
        (.val (ScalarTy.cast src tgt x), r.2)
    | _, .castFromBool tgt a, me, h =>
      (a.evalM me h).bind fun r => (ofM σ r.2 (.bool : Ty N) r.1).map fun x =>
        (.val (ScalarTy.castFromBool tgt x), r.2)
    | _, .boolBinop op a b, me, h =>
      (a.evalM me h).bind fun ra => (ofM σ ra.2 (.bool : Ty N) ra.1).bind fun x =>
        (b.evalM me ra.2).bind fun rb => (ofM σ rb.2 (.bool : Ty N) rb.1).map fun y =>
          (.val (op.denote x y), rb.2)
    | _, .boolNot a, me, h =>
      (a.evalM me h).bind fun r => (ofM σ r.2 (.bool : Ty N) r.1).map fun x =>
        (.val (decide (¬ x = true)), r.2)
    | _, .bne (α := α) (inst := inst) a b, me, h =>
      (a.evalM me h).bind fun ra => (ofM σ ra.2 α ra.1).bind fun x =>
        (b.evalM me ra.2).bind fun rb => (ofM σ rb.2 α rb.1).map fun y =>
          (.val (@bne _ inst x y), rb.2)
    | _, .decide c, me, h => (c.evalM me h).map fun r => (.val r.1, r.2)
    | _, .ite c t e, me, h =>
      (c.evalM me h).bind fun r => if r.1 then t.evalM me r.2 else e.evalM me r.2
    | _, .tuple es, me, h => (es.evalMs me h).map fun r => (MVal.tuple r.1, r.2)
    | _, .array τ n hn es, me, h =>
      (es.evalMs me h).bind fun r => (ofMs σ r.2 (List.replicate n τ) r.1).map fun xs =>
        (.val (Env.toArray hn xs), r.2)
    -- a structure is held by value when none of its fields refers to a cell, and with its
    -- fields otherwise (the constructor is kept to read it back)
    | _, .ctor (T := _) (v := v) (elim := _) (inst := inst) targs cargs fields hf args, me, h =>
      (args.evalMs me h).bind fun r =>
        -- the fields: those of array type are copied into the structure
        (fieldVals σ r.2 fields r.1).bind fun ms =>
          if (MVal.locsL ms).isEmpty then
            (ofMs σ r.2 fields ms).map fun xs =>
              (.val (Fn.apply (inst.ctor (Ty.argEnv σ targs cargs)) (hf ▸ xs.toHList)), r.2)
          else
            some (.struct v (fun (xs : HList (Tys.denote σ fields)) =>
              Fn.apply (inst.ctor (Ty.argEnv σ targs cargs)) (hf ▸ xs)) ms, r.2)
    -- the field of a structure held with its fields is its memory value
    | _, .proj (T := _) (f := f) (elim := _) (inst := inst) targs cargs τ hp e, me, h =>
      (e.evalM me h).bind fun r =>
        match r.1.fields? with
        | some vms => (vms.2[f]?).map fun m => (m, r.2)
        | none =>
          (ofM σ r.2 (.adt _ targs cargs) r.1).map fun x =>
            (toM σ τ (hp ▸ inst.proj (Ty.argEnv σ targs cargs) x), r.2)
    | _, .global g targs cargs τ hg, _, h =>
      some (toM σ τ (hg ▸ GlobalNames.impl (N := N) g (Ty.argEnv σ targs cargs)), h)
    | _, .call f targs cargs inputs output h₁ h₂ args, me, h =>
      (args.evalMs me h).bind fun r =>
        -- the function of the model, on the values of the arguments
        let flat : Option (MVal × Heap) := (ofMs σ r.2 inputs r.1).map fun xs =>
          (toM σ output (h₂ ▸ Fn.apply (FunRef.impl (N := N) f (Ty.argEnv σ targs cargs))
            (h₁ ▸ xs.toHList)), r.2)
        callM I σ f targs cargs inputs (args.headVar?.bind (me[·]?)) r.1 r.2 flat
    | _, .continue_ _ _ e, me, h => (e.evalM me h).map fun r => (.cont r.1, r.2)
    | _, .break_ _ _ e, me, h => (e.evalM me h).map fun r => (.done r.1, r.2)

  /-- The memory values of a list of expressions, in order -/
  def _root_.Aeneas.Deep.IR.IExprs.evalMs {Γ : List (Ty N)} : {tys : List (Ty N)} →
      IExprs N F G σ Γ tys → List MVal → Heap → Option (List MVal × Heap)
    | _, .nil, _, h => some ([], h)
    | _, .cons e es, me, h =>
      (e.evalM me h).bind fun r => (es.evalMs me r.2).map fun rs => (r.1 :: rs.1, rs.2)

  /-- The truth of a condition, on the values its operands read back to -/
  def _root_.Aeneas.Deep.IR.ICond.evalM {Γ : List (Ty N)} :
      ICond N F G σ Γ → List MVal → Heap → Option (Bool × Heap)
    | .bool b, me, h =>
      (b.evalM me h).bind fun r => (ofM σ r.2 (.bool : Ty N) r.1).map fun x => (x, r.2)
    | .not c, me, h => (c.evalM me h).map fun r => (!r.1, r.2)
    | .eq (α := α) (inst := inst) a b, me, h =>
      (a.evalM me h).bind fun ra => (ofM σ ra.2 α ra.1).bind fun x =>
        (b.evalM me ra.2).bind fun rb => (ofM σ rb.2 α rb.1).map fun y =>
          (@Decidable.decide (x = y) (inst x y), rb.2)
    | .lt (α := α) (ord := ord) (inst := inst) a b, me, h =>
      (a.evalM me h).bind fun ra => (ofM σ ra.2 α ra.1).bind fun x =>
        (b.evalM me ra.2).bind fun rb => (ofM σ rb.2 α rb.1).map fun y =>
          (@Decidable.decide (@LT.lt _ ord x y) (inst x y), rb.2)
    | .le (α := α) (ord := ord) (inst := inst) a b, me, h =>
      (a.evalM me h).bind fun ra => (ofM σ ra.2 α ra.1).bind fun x =>
        (b.evalM me ra.2).bind fun rb => (ofM σ rb.2 α rb.1).map fun y =>
          (@Decidable.decide (@LE.le _ ord x y) (inst x y), rb.2)
    | .gt (α := α) (ord := ord) (inst := inst) a b, me, h =>
      (a.evalM me h).bind fun ra => (ofM σ ra.2 α ra.1).bind fun x =>
        (b.evalM me ra.2).bind fun rb => (ofM σ rb.2 α rb.1).map fun y =>
          (@Decidable.decide (@GT.gt _ ord x y) (inst y x), rb.2)
    | .ge (α := α) (ord := ord) (inst := inst) a b, me, h =>
      (a.evalM me h).bind fun ra => (ofM σ ra.2 α ra.1).bind fun x =>
        (b.evalM me ra.2).bind fun rb => (ofM σ rb.2 α rb.1).map fun y =>
          (@Decidable.decide (@GE.ge _ ord x y) (inst y x), rb.2)
end

mutual
  /-- The memory semantics: the memory value of the value of a statement (of type
  `τ.value`), and the heap after it; `none` where the unchecked semantics is undefined -/
  def _root_.Aeneas.Deep.IR.Stmt.execM : {Γ : List (Ty N)} → {τ : Ty N} →
      Stmt N F G σ Γ τ → List MVal → Heap → Option (MVal × Heap)
    | _, τ, .pure e, me, h =>
      (e.evalM I me h).bind fun r => (valueM σ r.2 τ r.1).map fun m => (m, r.2)
    | _, _, .ret e, me, h => e.evalM I me h
    | _, _, .fail _ _, _, _ => none
    | _, _, .letVal e p k, me, h =>
      (e.evalM I me h).bind fun r => (p.bindM σ r.1 r.2).bind fun b => k.execM (b.1 ++ me) b.2
    | _, _, .letStmt s p k, me, h =>
      (s.execM me h).bind fun r => (p.bindM σ r.1 r.2).bind fun b => k.execM (b.1 ++ me) b.2
    | _, _, .bindStmt s p k, me, h =>
      (s.execM me h).bind fun r => (p.bindM σ r.1 r.2).bind fun b => k.execM (b.1 ++ me) b.2
    | _, _, .call f targs cargs inputs τ h₁ h₂ args, me, h =>
      (args.evalMs I me h).bind fun r =>
        let flat : Option (MVal × Heap) := (ofMs σ r.2 inputs r.1).bind fun xs =>
          (Option.ofResult (h₂ ▸ Fn.apply (FunRef.impl (N := N) f (Ty.argEnv σ targs cargs))
            (h₁ ▸ xs.toHList) : Ty.denote σ (.result τ))).map fun v => (toM σ τ v, r.2)
        callM I σ f targs cargs inputs (args.headVar?.bind (me[·]?)) r.1 r.2 flat
    | _, _, .global g targs cargs τ hg, _, h =>
      (Option.ofResult (hg ▸ GlobalNames.impl (N := N) g (Ty.argEnv σ targs cargs) :
        Ty.denote σ (.result τ))).map fun v => (toM σ τ v, h)
    | _, _, .scalarBinop op ty a b, me, h =>
      (a.evalM I me h).bind fun ra => (ofM σ ra.2 (.scalar ty : Ty N) ra.1).bind fun x =>
        (b.evalM I me ra.2).bind fun rb => (ofM σ rb.2 (.scalar (op.rhsTy ty) : Ty N) rb.1).bind fun y =>
          (op.denoteU ty x y).map fun v => (.val v, rb.2)
    | _, _, .neg ty a, me, h =>
      (a.evalM I me h).bind fun r => (ofM σ r.2 (.scalar (.i ty) : Ty N) r.1).bind fun x =>
        (Option.ofResult (-. x)).map fun v => (.val v, r.2)
    | _, _, .assert c, me, h =>
      (c.evalM I me h).bind fun r => if r.1 then some (.val (), r.2) else none
    | _, _, .ite c t e, me, h =>
      (c.evalM I me h).bind fun r => if r.1 then t.execM me r.2 else e.execM me r.2
    | _, _, .switch _ (inst := inst) targs cargs shape hs scrut brs, me, h =>
      (scrut.evalM I me h).bind fun r =>
        match r.1.fields? with
        -- a structure held with its fields: the branch of its variant, on its fields
        | some vms =>
          (bindParams σ (shape.getD vms.1 []) vms.2 r.2).bind fun b => brs.execM vms.1 (b.1 ++ me) b.2
        | none =>
          (ofM σ r.2 (.adt _ targs cargs) r.1).bind fun x =>
            -- the variant and its fields, then the branch of the variant on the fields
            let vd := inst.elim (Ty.argEnv σ targs cargs) x (hs ▸ tagAlts σ 0 shape)
            (bindDyns σ vd.2 r.2).bind fun b => brs.execM vd.1 (b.1 ++ me) b.2
    | _, _, .loop (α := α) (β := β) p init body, me, h =>
      (init.evalM I me h).bind fun r =>
        loopM (fun m h => (p.bindM σ m h).bind fun b => body.execM (b.1 ++ me) b.2) (cfM σ α β) r.1 r.2
    | _, _, .borrow (α := α) m targs cargs inputs h₁ h₂ args p k, me, h =>
      (args.evalMs I me h).bind fun r =>
        let flat : Option (MVal × Heap) := (ofMs σ r.2 inputs r.1).bind fun xs =>
          (Option.ofResult (h₂ ▸ m.borrow (Ty.argEnv σ targs cargs) (h₁ ▸ xs.toHList) :
            Ty.denote σ (.result α))).map fun v => (toM σ α v, r.2)
        ((borrowM σ m inputs r.1 r.2).getD flat).bind fun rb =>
          (p.bindM σ rb.1 rb.2).bind fun b => k.execM (b.1 ++ me) b.2

  /-- The branch of the variant `v`, on the environment extended with its fields -/
  def _root_.Aeneas.Deep.IR.SBranches.execM : {Γ : List (Ty N)} → {shape : List (List (Ty N))} →
      {τ : Ty N} → SBranches N F G σ Γ shape τ → Nat → List MVal → Heap → Option (MVal × Heap)
    | _, _, _, .nil, _, _, _ => none
    | _, _, _, .cons b bs, v, me, h =>
      match v with
      | 0 => b.execM me h
      | v + 1 => bs.execM v me h
end

/-- The memory implementation of the function of body `s`: its parameters are bound to the
arguments, and the body runs -/
def fnM {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G σ Γ τ) (ms : List MVal) (h : Heap) :
    Option (MVal × Heap) :=
  (bindParams σ Γ ms h).bind fun r => s.execM I r.1 r.2

end

end

end Aeneas.Deep.Mem

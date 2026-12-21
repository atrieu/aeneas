module
public import Aeneas.Deep.Basic
public import Aeneas.Deep.IR
public import Aeneas.Deep.Unchecked
public import Aeneas.Deep.CompileL
public import Aeneas.Deep.CompileLScalars
public import Aeneas.Deep.CompileLLimbs
public import Aeneas.Deep.L.Syntax
public import Aeneas.Deep.L.Semantics
@[expose] public section

/-! # The correctness of the L compiler: the representation of the values (phases L.2 and L.4)

The compiler of `Aeneas/Deep/CompileL.lean` represents a value of the IR by a list of
words, one per slot of the layout of its type, the containers living in the arena of the
memory. This file defines that representation, a relation `Rep` between a value, a memory
and its words, and its properties: it is monotone under the extension of the arena
(`Rep_mono`), the words have as many entries as the layout has slots (`Rep_length`), and
the representation at the instance of a generic definition is the representation of the
substituted descriptor at the base (`Rep_subst`).

**The word environment.** The IR of an instance of a generic function is typed at the
environment `Ty.argEnv σ₀ targs cargs` of its arguments, and the compiler resolves the type
variables by substitution (`subst targs cargs`). The representation of a value of a type
variable is that of the argument: `WEnv` is a type environment which records, for every
level of instantiation, the arguments, so that `Rep` is defined on the descriptors over any
environment the IR is typed at.

**The ADTs.** A value of an ADT is represented through its *canonical form* (`Canon`): a
variant and its fields, such that every elimination of the value applies the alternative of
the variant to the fields. A constructed value has one by the β-law of its constructor
(`CtorFn.elim_ctor`), and a `switch` or a projection of a value in canonical form computes
with its fields. -/

namespace Aeneas.Deep.CompileLCorrect

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.CompileL

section
variable {N : Type} [TypeNames N]

/-! ## Word environments -/

/-- A type environment with the representation of the values of its type parameters: the
relation between a value, in a memory, and its words at a layout -/
structure WEnv (N : Type) [TypeNames N] : Type 1 where
  types : List Type
  consts : List Usize
  rep : (i : Nat) → Layout → L.Mem → tyAt types i → List L.Word → Prop

/-- The type environment -/
abbrev WEnv.env (W : WEnv N) : TyEnv := ⟨W.types, W.consts⟩

/-- The environment of a closed definition -/
def WEnv.closed : WEnv N := ⟨[], [], fun _ _ _ _ _ => False⟩

/-- A value of the `i`-th parameter of an instantiation is a value of the `i`-th argument
(the same type, by computation of `tyAt`) -/
def conv {σ : TyEnv} : (targs : List (Ty N)) → (i : Nat) → tyAt (Tys.denote σ targs) i →
    (targs.getD i .unit).denote σ
  | [], _, x => x
  | _ :: _, 0, x => x
  | _ :: ts, i + 1, x => conv ts i x

theorem conv_heq {σ : TyEnv} : ∀ (targs : List (Ty N)) (i : Nat) (x : tyAt (Tys.denote σ targs) i),
    HEq (conv targs i x) x
  | [], _, _ => HEq.rfl
  | _ :: _, 0, _ => HEq.rfl
  | _ :: ts, i + 1, x => conv_heq ts i x

/-- The representation of a value of the `i`-th of the arguments `targs`, by `f` -/
def repAt {σ : TyEnv} (f : Layout → (t : Ty N) → L.Mem → t.denote σ → List L.Word → Prop) :
    (targs : List (Ty N)) → (i : Nat) → Layout → L.Mem → tyAt (Tys.denote σ targs) i → List L.Word → Prop
  | [], _, l, m, x, ws => f l .unit m x ws
  | t :: _, 0, l, m, x, ws => f l t m x ws
  | _ :: ts, i + 1, l, m, x, ws => repAt f ts i l m x ws

/-- `repAt` is `f` at the `i`-th argument -/
theorem repAt_eq {σ : TyEnv} (f : Layout → (t : Ty N) → L.Mem → t.denote σ → List L.Word → Prop)
    (l : Layout) (m : L.Mem) (ws : List L.Word) :
    ∀ (targs : List (Ty N)) (i : Nat) (x : tyAt (Tys.denote σ targs) i),
      repAt f targs i l m x ws = f l (targs.getD i .unit) m (conv targs i x) ws
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: ts, i + 1, x => repAt_eq f l m ws ts i x

/-- The instantiation of an environment at some arguments (`Ty.argEnv`): the representation
of the `i`-th parameter is that of the `i`-th argument, by `f` -/
@[reducible] def WEnv.inst (W : WEnv N) (targs : List (Ty N)) (cargs : List CArg)
    (f : Layout → (t : Ty N) → L.Mem → t.denote W.env → List L.Word → Prop) : WEnv N :=
  ⟨Tys.denote W.env targs, cargs.map (CArg.denote W.consts), repAt f targs⟩

@[simp] theorem WEnv.env_inst (W : WEnv N) (targs : List (Ty N)) (cargs : List CArg) f :
    (W.inst targs cargs f).env = Ty.argEnv W.env targs cargs := rfl

/-! ## The arena

The containers live in the word array `HEAP` of the memory, below the global `TOP`
(`CompileL`): the memory of a run *extends* the memory it started from (`MemExt`), the
blocks below the old `TOP` unchanged, and everything outside the arena too. -/

def heap (m : L.Mem) : Array L.Word := m.words (L.TieredArray.t0 HEAP)
def top (m : L.Mem) : Nat := (m.glob TOP).toNat
/-- The free words of the arena -/
def free (m : L.Mem) : Nat := (heap m).size - top m

/-- A well-formed arena: `TOP` within the heap, whose size is a word -/
def ArenaOK (m : L.Mem) : Prop := top m ≤ (heap m).size ∧ (heap m).size < 2 ^ 64

/-- The `k` words at `off` of the heap (`0` past its end) -/
def heapWords (m : L.Mem) (off k : Nat) : List L.Word :=
  (List.range k).map fun j => (heap m)[off + j]?.getD 0

@[simp] theorem heapWords_length (m : L.Mem) (off k : Nat) : (heapWords m off k).length = k := by
  simp [heapWords]

/-- `m'` extends `m` except on the write set `W`: the same outside the arena, the arena
grown and well formed, the words below the old `TOP` unchanged outside `W` (the words of
the heap a store in place writes, phase L.5) -/
structure MemExtW (W : Nat → Prop) (m m' : L.Mem) : Prop where
  bytes : m'.bytes = m.bytes
  words : ∀ a, a ≠ L.TieredArray.t0 HEAP → m'.words a = m.words a
  glob : ∀ g, g ≠ TOP → m'.glob g = m.glob g
  size : (heap m').size = (heap m).size
  le_top : top m ≤ top m'
  ok : ArenaOK m'
  below : ∀ i, i < top m → ¬ W i → (heap m')[i]? = (heap m)[i]?

/-- `m'` extends `m`: the arena grown, nothing below the old `TOP` written (the empty
write set) -/
abbrev MemExt (m m' : L.Mem) : Prop := MemExtW (fun _ => False) m m'

theorem MemExt.refl {m : L.Mem} (h : ArenaOK m) : MemExt m m :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, Nat.le_refl _, h, fun _ _ _ => rfl⟩

theorem MemExt.trans {m₁ m₂ m₃ : L.Mem} (h₁ : MemExt m₁ m₂) (h₂ : MemExt m₂ m₃) : MemExt m₁ m₃ :=
  ⟨h₂.bytes.trans h₁.bytes, fun a ha => (h₂.words a ha).trans (h₁.words a ha),
   fun g hg => (h₂.glob g hg).trans (h₁.glob g hg), h₂.size.trans h₁.size, Nat.le_trans h₁.le_top h₂.le_top, h₂.ok,
   fun i hi hw => (h₂.below i (Nat.lt_of_lt_of_le hi h₁.le_top) hw).trans (h₁.below i hi hw)⟩

/-- The words below the old `TOP` are unchanged -/
theorem heapWords_ext {m m' : L.Mem} (h : MemExt m m') {off k : Nat} (hk : off + k ≤ top m) :
    heapWords m' off k = heapWords m off k := by
  simp only [heapWords]
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  rw [h.below (off + j) (by omega) id]

/-! ### Write sets -/

/-- A smaller write set is a stronger extension -/
theorem MemExtW.mono {W W' : Nat → Prop} {m m' : L.Mem} (h : MemExtW W m m') (hW : ∀ a, W a → W' a) :
    MemExtW W' m m' :=
  ⟨h.bytes, h.words, h.glob, h.size, h.le_top, h.ok, fun i hi hw => h.below i hi (fun h' => hw (hW i h'))⟩

theorem MemExt.toW {W : Nat → Prop} {m m' : L.Mem} (h : MemExt m m') : MemExtW W m m' :=
  MemExtW.mono h (fun _ h => h.elim)

theorem MemExtW.refl {W : Nat → Prop} {m : L.Mem} (h : ArenaOK m) : MemExtW W m m :=
  (MemExt.refl h).toW

/-- Two extensions with the same write set (for two write sets, `mono` to their union) -/
theorem MemExtW.trans {W : Nat → Prop} {m₁ m₂ m₃ : L.Mem} (h₁ : MemExtW W m₁ m₂) (h₂ : MemExtW W m₂ m₃) :
    MemExtW W m₁ m₃ :=
  ⟨h₂.bytes.trans h₁.bytes, fun a ha => (h₂.words a ha).trans (h₁.words a ha),
   fun g hg => (h₂.glob g hg).trans (h₁.glob g hg), h₂.size.trans h₁.size, Nat.le_trans h₁.le_top h₂.le_top, h₂.ok,
   fun i hi hw => (h₂.below i (Nat.lt_of_lt_of_le hi h₁.le_top) hw).trans (h₁.below i hi hw)⟩

/-- A write set at or above the old `TOP` writes nothing below it -/
theorem MemExtW.toExt {W : Nat → Prop} {m m' : L.Mem} (h : MemExtW W m m') (hW : ∀ a, W a → top m ≤ a) :
    MemExt m m' :=
  ⟨h.bytes, h.words, h.glob, h.size, h.le_top, h.ok,
   fun i hi _ => h.below i hi (fun hw => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hi (hW i hw)))⟩

/-- The words of a block below the old `TOP` and outside the write set are unchanged -/
theorem heapWords_extW {W : Nat → Prop} {m m' : L.Mem} (h : MemExtW W m m') {off k : Nat} (hk : off + k ≤ top m)
    (hW : ∀ a, off ≤ a → a < off + k → ¬ W a) :
    heapWords m' off k = heapWords m off k := by
  simp only [heapWords]
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  rw [h.below (off + j) (by omega) (hW _ (by omega) (by omega))]

/-! ## The representation of a value -/

def zeros (n : Nat) : List L.Word := List.replicate n 0

/-- The canonical form of a value of an ADT: of variant `v`, with the fields `fs`; every
elimination applies the alternative of `v` to `fs` -/
def Canon (T : TypeRef N) (ρ : TyEnv) (x : TypeRef.denote T ρ) (v : Nat)
    (hv : v < (TypeRef.variants T).length)
    (fs : HList (Tys.denote ρ ((TypeRef.variants T).getD v []))) : Prop :=
  ∃ h : (TypeRef.elim? T ρ).isSome = true,
    ∀ {τ : Type} (A : Alts ((TypeRef.variants T).map (Tys.denote ρ)) τ),
      (TypeRef.elim? T ρ).get h x A = Fn.apply (Alts.getV ρ (TypeRef.variants T) v hv A) fs

/-- The layouts of a variant are no larger than the layouts of the variants -/
theorem sizeOf_getD_le : ∀ (vs : List (List Layout)) (v : Nat), sizeOf (vs[v]?.getD []) ≤ sizeOf vs
  | [], _ => Nat.le_refl _
  | l :: vs, 0 => by simp; omega
  | l :: vs, v + 1 => by
    have := sizeOf_getD_le vs v
    simp only [List.getElem?_cons_succ, List.cons.sizeOf_spec]
    omega

/-- The backward function of the borrow of an array as a slice (`Array.from_slice`), or, when
`sub`, of the borrow of its sub-slice from `lo`: the slice written back from `lo`
(`List.setSlice!`, as many elements as the array holds from there) -/
def backFn {α : Type} {n : Usize} (a : Std.Array α n) (lo : Nat) (sub : Bool) : Slice α → Std.Array α n :=
  if sub then fun s => Std.Array.from (List.setSlice! (Std.Array.val a) lo (Slice.val s))
    (by rw [List.length_setSlice!, Std.Array.length_eq])
  else Std.Array.from_slice a

mutual
  /-- A value `x` of the type `τ`, at the layout `l`, is represented in the memory `m` by
  the words `ws`. A scalar, a boolean, a unit, a character is its word; a tuple the
  concatenation; a `ControlFlow` a tag then both payloads (the other zero); an ADT in
  canonical form its tag (when tagged), zeros for the variants before, the words of its
  fields, zeros for the variants after, the fields at the instance of the environment at
  the arguments of the type (whose representation is `Rep` at the layouts below those of
  the variants, which is what makes the recursion well-founded); an array the offset of
  its block in the arena, below `TOP`, which holds the words of its elements; a slice or a
  vector the offset and the length; the backward function of a mutable borrow (the setter
  at an index, within the container: the borrow read it; `HEq` as the descriptor of its
  argument may differ from the element's, the compiler checks that they agree when it lays
  the closure out) the words of the container then the index, and that of the borrow of an
  array as a slice or of a sub-slice of it (`backFn`) the words of the array, the start of the
  sub-slice and whether it is one; a slice iterator the words
  of its slice then its index, within the slice; a scalar wider than a word its limbs. -/
  def Rep (W : WEnv N) (m : L.Mem) : (l : Layout) → (τ : Ty N) → τ.denote W.env → List L.Word → Prop
    | l, .var i, x, ws => W.rep i l m x ws
    | .word, .scalar ty, x, ws => ws = [scalarWord ty x]
    | .word, .bool, b, ws => ws = [boolWord b]
    | .word, .unit, _, ws => ws = [0]
    | .word, .char, c, ws => ws = [charWord c]
    | .tuple ls, .tuple tys, x, ws => RepTuple W m ls tys x ws
    | .cf la lb, .controlFlow α _, .cont a, ws => ∃ wa, Rep W m la α a wa ∧ ws = 0 :: wa ++ zeros lb.size
    | .cf la lb, .controlFlow _ β, .done b, ws => ∃ wb, Rep W m lb β b wb ∧ ws = 1 :: zeros la.size ++ wb
    | .adt tagged vs, .adt T targs cargs, x, ws =>
      ∃ (v : Nat) (hv : v < (TypeRef.variants T).length)
        (fs : HList (Tys.denote (Ty.argEnv W.env targs cargs) ((TypeRef.variants T).getD v [])))
        (wf : List L.Word),
        Canon T (Ty.argEnv W.env targs cargs) x v hv fs ∧
        RepFields (W.inst targs cargs (fun l' t m' y ws' =>
            if _ : sizeOf l' < sizeOf vs then Rep W m' l' t y ws' else False))
          m (vs.getD v []) ((TypeRef.variants T).getD v []) fs wf ∧
        ws = (if tagged then [UInt64.ofNat v] else []) ++ zeros (Layout.sizess (vs.take v)) ++ wf ++
          zeros (Layout.sizess (vs.drop (v + 1)))
    | .block le n, .array τ k, a, ws =>
      ∃ off : Nat, ws = [UInt64.ofNat off] ∧ (Std.Array.val a).length = n ∧ off + n * le.size ≤ top m ∧
        ∀ (i : Nat) (hi : i < (Std.Array.val a).length),
          Rep W m le τ (Std.Array.val a)[i] (heapWords m (off + i * le.size) le.size)
    | .slice le, .slice τ, s, ws =>
      ∃ off : Nat, ws = [UInt64.ofNat off, UInt64.ofNat (Slice.val s).length] ∧
        off + (Slice.val s).length * le.size ≤ top m ∧
        ∀ (i : Nat) (hi : i < (Slice.val s).length),
          Rep W m le τ (Slice.val s)[i] (heapWords m (off + i * le.size) le.size)
    | .slice le, .adt (.builtin .vec) [τ] [], v, ws =>
      ∃ off : Nat, ws = [UInt64.ofNat off, UInt64.ofNat (alloc.vec.Vec.val v).length] ∧
        off + (alloc.vec.Vec.val v).length * le.size ≤ top m ∧
        ∀ (i : Nat) (hi : i < (alloc.vec.Vec.val v).length),
          Rep W m le τ (alloc.vec.Vec.val v)[i] (heapWords m (off + i * le.size) le.size)
    | .setter lc, .arrow _ (.array τ k), f, ws =>
      ∃ (v : Std.Array (τ.denote W.env) (k.denote W.consts)) (i : Usize) (wv : List L.Word),
        HEq f (Std.Array.set v i) ∧ i.val < (Std.Array.val v).length ∧ Rep W m lc (.array τ k) v wv ∧
        ws = wv ++ [UInt64.ofNat i.val]
    | .setter lc, .arrow _ (.slice τ), f, ws =>
      ∃ (v : Slice (τ.denote W.env)) (i : Usize) (wv : List L.Word),
        HEq f (Slice.set v i) ∧ i.val < (Slice.val v).length ∧ Rep W m lc (.slice τ) v wv ∧
        ws = wv ++ [UInt64.ofNat i.val]
    | .setter lc, .arrow _ (.adt (.builtin .vec) [τ] []), f, ws =>
      ∃ (v : alloc.vec.Vec (τ.denote W.env)) (i : Usize) (wv : List L.Word),
        HEq f (alloc.vec.Vec.set v i) ∧ i.val < (alloc.vec.Vec.val v).length ∧
        Rep W m lc (.adt (.builtin .vec) [τ] []) v wv ∧ ws = wv ++ [UInt64.ofNat i.val]
    | .back lb, .arrow _ (.array τ k), f, ws =>
      ∃ (a : Std.Array (τ.denote W.env) (k.denote W.consts)) (lo : Nat) (sub : Bool) (wa : List L.Word),
        HEq f (backFn a lo sub) ∧ lo ≤ (Std.Array.val a).length ∧ Rep W m lb (.array τ k) a wa ∧
        ws = wa ++ [UInt64.ofNat lo, boolWord sub]
    | .limbs n, .scalar ty, x, ws => ws = limbsOf n (scalarNat ty x)
    | .iter le, .adt (.builtin .sliceIter) [τ] [], it, ws =>
      ∃ off : Nat, ws = [UInt64.ofNat off, UInt64.ofNat (Slice.val (core.slice.iter.Iter.slice it)).length,
          UInt64.ofNat (core.slice.iter.Iter.i it)] ∧
        core.slice.iter.Iter.i it ≤ (Slice.val (core.slice.iter.Iter.slice it)).length ∧
        off + (Slice.val (core.slice.iter.Iter.slice it)).length * le.size ≤ top m ∧
        ∀ (i : Nat) (hi : i < (Slice.val (core.slice.iter.Iter.slice it)).length),
          Rep W m le τ (Slice.val (core.slice.iter.Iter.slice it))[i] (heapWords m (off + i * le.size) le.size)
    | _, _, _, _ => False
  termination_by l τ _ _ => (sizeOf l, sizeOf τ)
  decreasing_by all_goals first
    | decreasing_tactic
    | (simp_wf; (try apply Prod.Lex.left); have := sizeOf_getD_le vs v; omega)

  /-- The components of a tuple -/
  def RepTuple (W : WEnv N) (m : L.Mem) : (ls : List Layout) → (tys : List (Ty N)) →
      Tys.denoteTuple W.env tys → List L.Word → Prop
    | [], [], _, ws => ws = []
    | [l], [τ], x, ws => Rep W m l τ x ws
    | l :: ls, τ :: τ' :: tys, x, ws =>
      ∃ w₁ w₂, Rep W m l τ x.1 w₁ ∧ RepTuple W m ls (τ' :: tys) x.2 w₂ ∧ ws = w₁ ++ w₂
    | _, _, _, _ => False
  termination_by ls tys _ _ => (sizeOf ls, sizeOf tys)

  /-- The fields of a variant -/
  def RepFields (W : WEnv N) (m : L.Mem) : (ls : List Layout) → (Δ : List (Ty N)) →
      HList (Tys.denote W.env Δ) → List L.Word → Prop
    | [], [], _, ws => ws = []
    | l :: ls, τ :: Δ, .cons x xs, ws => ∃ w₁ w₂, Rep W m l τ x w₁ ∧ RepFields W m ls Δ xs w₂ ∧ ws = w₁ ++ w₂
    | _, _, _, _ => False
  termination_by ls Δ _ _ => (sizeOf ls, sizeOf Δ)
end

/-- Unfold `Rep` (the goal may close on the way) -/
syntax "unfold_rep" : tactic
macro_rules
  | `(tactic| unfold_rep) => `(tactic| (try simp only [subst, substs, Rep]))

syntax "unfold_repTuple" : tactic
macro_rules
  | `(tactic| unfold_repTuple) => `(tactic| (try simp only [subst, substs, RepTuple]))

syntax "unfold_repFields" : tactic
macro_rules
  | `(tactic| unfold_repFields) => `(tactic| (try simp only [subst, substs, RepFields]))

/-! ### The clauses of the representation

`Rep` is defined by well-founded recursion: these are its equations, one per clause, to
rewrite with (`simp only [Rep]` would unfold the inner occurrences as well). -/

section
variable (W : WEnv N) (m : L.Mem) (ws : List L.Word)

theorem Rep_var (l : Layout) (i : Nat) (x : (Ty.var i).denote W.env) :
    Rep W m l (.var i) x ws = W.rep i l m x ws := by rw [Rep]
theorem Rep_scalar (ty : ScalarTy) (x : ty.denote) : Rep W m .word (.scalar ty) x ws = (ws = [scalarWord ty x]) := by
  rw [Rep]
theorem Rep_bool (b : Bool) : Rep W m .word .bool b ws = (ws = [boolWord b]) := by rw [Rep]
theorem Rep_unit (u : Unit) : Rep W m .word .unit u ws = (ws = [0]) := by rw [Rep]
theorem Rep_char (c : Char) : Rep W m .word .char c ws = (ws = [charWord c]) := by rw [Rep]
theorem Rep_limbs (n : Nat) (ty : ScalarTy) (x : ty.denote) :
    Rep W m (.limbs n) (.scalar ty) x ws = (ws = limbsOf n (scalarNat ty x)) := by rw [Rep]
theorem Rep_tuple (ls : List Layout) (tys : List (Ty N)) (x : Tys.denoteTuple W.env tys) :
    Rep W m (.tuple ls) (.tuple tys) x ws = RepTuple W m ls tys x ws := by rw [Rep]
theorem Rep_cont (la lb : Layout) (α β : Ty N) (a : α.denote W.env) :
    Rep W m (.cf la lb) (.controlFlow α β) (.cont a) ws =
      ∃ wa, Rep W m la α a wa ∧ ws = 0 :: wa ++ zeros lb.size := by rw [Rep]
theorem Rep_done (la lb : Layout) (α β : Ty N) (b : β.denote W.env) :
    Rep W m (.cf la lb) (.controlFlow α β) (.done b) ws =
      ∃ wb, Rep W m lb β b wb ∧ ws = 1 :: zeros la.size ++ wb := by rw [Rep]
theorem Rep_adt (tagged : Bool) (vs : List (List Layout)) (T : TypeRef N) (targs : List (Ty N))
    (cargs : List CArg) (x : (Ty.adt T targs cargs).denote W.env) :
    Rep W m (.adt tagged vs) (.adt T targs cargs) x ws =
      ∃ (v : Nat) (hv : v < (TypeRef.variants T).length)
        (fs : HList (Tys.denote (Ty.argEnv W.env targs cargs) ((TypeRef.variants T).getD v [])))
        (wf : List L.Word),
        Canon T (Ty.argEnv W.env targs cargs) x v hv fs ∧
        RepFields (W.inst targs cargs (fun l' t m' y ws' =>
            if _ : sizeOf l' < sizeOf vs then Rep W m' l' t y ws' else False))
          m (vs.getD v []) ((TypeRef.variants T).getD v []) fs wf ∧
        ws = (if tagged then [UInt64.ofNat v] else []) ++ zeros (Layout.sizess (vs.take v)) ++ wf ++
          zeros (Layout.sizess (vs.drop (v + 1))) := by rw [Rep]
theorem Rep_block (le : Layout) (n : Nat) (τ : Ty N) (k : CArg) (a : (Ty.array τ k).denote W.env) :
    Rep W m (.block le n) (.array τ k) a ws =
      ∃ off : Nat, ws = [UInt64.ofNat off] ∧ (Std.Array.val a).length = n ∧ off + n * le.size ≤ top m ∧
        ∀ (i : Nat) (hi : i < (Std.Array.val a).length),
          Rep W m le τ (Std.Array.val a)[i] (heapWords m (off + i * le.size) le.size) := by rw [Rep]
theorem Rep_slice (le : Layout) (τ : Ty N) (s : (Ty.slice τ).denote W.env) :
    Rep W m (.slice le) (.slice τ) s ws =
      ∃ off : Nat, ws = [UInt64.ofNat off, UInt64.ofNat (Slice.val s).length] ∧
        off + (Slice.val s).length * le.size ≤ top m ∧
        ∀ (i : Nat) (hi : i < (Slice.val s).length),
          Rep W m le τ (Slice.val s)[i] (heapWords m (off + i * le.size) le.size) := by rw [Rep]
theorem Rep_vec (le : Layout) (τ : Ty N) (v : (Ty.adt (.builtin .vec) [τ] []).denote W.env) :
    Rep W m (.slice le) (.adt (.builtin .vec) [τ] []) v ws =
      ∃ off : Nat, ws = [UInt64.ofNat off, UInt64.ofNat (alloc.vec.Vec.val v).length] ∧
        off + (alloc.vec.Vec.val v).length * le.size ≤ top m ∧
        ∀ (i : Nat) (hi : i < (alloc.vec.Vec.val v).length),
          Rep W m le τ (alloc.vec.Vec.val v)[i] (heapWords m (off + i * le.size) le.size) := by rw [Rep]
theorem Rep_setter_array (lc : Layout) (α τ : Ty N) (k : CArg) (f : (Ty.arrow α (.array τ k)).denote W.env) :
    Rep W m (.setter lc) (.arrow α (.array τ k)) f ws =
      ∃ (v : Std.Array (τ.denote W.env) (k.denote W.consts)) (i : Usize) (wv : List L.Word),
        HEq f (Std.Array.set v i) ∧ i.val < (Std.Array.val v).length ∧ Rep W m lc (.array τ k) v wv ∧
        ws = wv ++ [UInt64.ofNat i.val] := by
  rw [Rep]
theorem Rep_setter_slice (lc : Layout) (α τ : Ty N) (f : (Ty.arrow α (.slice τ)).denote W.env) :
    Rep W m (.setter lc) (.arrow α (.slice τ)) f ws =
      ∃ (v : Slice (τ.denote W.env)) (i : Usize) (wv : List L.Word),
        HEq f (Slice.set v i) ∧ i.val < (Slice.val v).length ∧ Rep W m lc (.slice τ) v wv ∧
        ws = wv ++ [UInt64.ofNat i.val] := by rw [Rep]
theorem Rep_setter_vec (lc : Layout) (α τ : Ty N) (f : (Ty.arrow α (.adt (.builtin .vec) [τ] [])).denote W.env) :
    Rep W m (.setter lc) (.arrow α (.adt (.builtin .vec) [τ] [])) f ws =
      ∃ (v : alloc.vec.Vec (τ.denote W.env)) (i : Usize) (wv : List L.Word),
        HEq f (alloc.vec.Vec.set v i) ∧ i.val < (alloc.vec.Vec.val v).length ∧
        Rep W m lc (.adt (.builtin .vec) [τ] []) v wv ∧ ws = wv ++ [UInt64.ofNat i.val] := by rw [Rep]
theorem Rep_back (lb : Layout) (α τ : Ty N) (k : CArg) (f : (Ty.arrow α (.array τ k)).denote W.env) :
    Rep W m (.back lb) (.arrow α (.array τ k)) f ws =
      ∃ (a : Std.Array (τ.denote W.env) (k.denote W.consts)) (lo : Nat) (sub : Bool) (wa : List L.Word),
        HEq f (backFn a lo sub) ∧ lo ≤ (Std.Array.val a).length ∧ Rep W m lb (.array τ k) a wa ∧
        ws = wa ++ [UInt64.ofNat lo, boolWord sub] := by rw [Rep]
theorem Rep_iter (le : Layout) (τ : Ty N) (it : (Ty.adt (.builtin .sliceIter) [τ] []).denote W.env) :
    Rep W m (.iter le) (.adt (.builtin .sliceIter) [τ] []) it ws =
      ∃ off : Nat, ws = [UInt64.ofNat off, UInt64.ofNat (Slice.val (core.slice.iter.Iter.slice it)).length,
          UInt64.ofNat (core.slice.iter.Iter.i it)] ∧
        core.slice.iter.Iter.i it ≤ (Slice.val (core.slice.iter.Iter.slice it)).length ∧
        off + (Slice.val (core.slice.iter.Iter.slice it)).length * le.size ≤ top m ∧
        ∀ (i : Nat) (hi : i < (Slice.val (core.slice.iter.Iter.slice it)).length),
          Rep W m le τ (Slice.val (core.slice.iter.Iter.slice it))[i] (heapWords m (off + i * le.size) le.size) := by
  rw [Rep]
/-- A slice iterator is its slice and its index -/
theorem Rep_iter_slice (le : Layout) (τ : Ty N) (it : (Ty.adt (.builtin .sliceIter) [τ] []).denote W.env) :
    Rep W m (.iter le) (.adt (.builtin .sliceIter) [τ] []) it ws ↔
      core.slice.iter.Iter.i it ≤ (Slice.val (core.slice.iter.Iter.slice it)).length ∧
      ∃ wsl, Rep W m (.slice le) (.slice τ) (core.slice.iter.Iter.slice it) wsl ∧
        ws = wsl ++ [UInt64.ofNat (core.slice.iter.Iter.i it)] := by
  rw [Rep_iter]
  constructor
  · rintro ⟨off, rfl, hi, hoff, he⟩
    exact ⟨hi, _, (Rep_slice W m _ le τ _).mpr ⟨off, rfl, hoff, he⟩, rfl⟩
  · rintro ⟨hi, wsl, hs, rfl⟩
    obtain ⟨off, rfl, hoff, he⟩ := (Rep_slice W m _ le τ _).mp hs
    exact ⟨off, rfl, hi, hoff, he⟩
/-- The shapes of the descriptors the nested clauses accept -/
theorem Rep_slice_adt_shape {le : Layout} {T : TypeRef N} {ts : List (Ty N)} {cs : List CArg}
    {x : (Ty.adt T ts cs).denote W.env} (h : Rep W m (.slice le) (.adt T ts cs) x ws) :
    T = .builtin .vec ∧ ts.length = 1 ∧ cs = [] := by
  cases T with
  | crate _ => simp only [Rep] at h
  | builtin b =>
    cases b <;> (try (simp only [Rep] at h; done))
    cases ts with
    | nil => simp only [Rep] at h
    | cons τ ts =>
      cases ts with
      | cons _ _ => simp only [Rep] at h
      | nil =>
        cases cs with
        | cons _ _ => simp only [Rep] at h
        | nil => exact ⟨rfl, rfl, rfl⟩

theorem Rep_setter_arrow_shape {lc : Layout} {α β : Ty N} {f : (Ty.arrow α β).denote W.env}
    (h : Rep W m (.setter lc) (.arrow α β) f ws) :
    (∃ τ k, β = .array τ k) ∨ (∃ τ, β = .slice τ) ∨ (∃ τ, β = .adt (.builtin .vec) [τ] []) := by
  cases β <;> (try (simp only [Rep] at h; done))
  · rename_i T ts cs
    cases T with
    | crate _ => simp only [Rep] at h
    | builtin b =>
      cases b <;> (try (simp only [Rep] at h; done))
      cases ts with
      | nil => simp only [Rep] at h
      | cons τ ts =>
        cases ts with
        | cons _ _ => simp only [Rep] at h
        | nil =>
          cases cs with
          | cons _ _ => simp only [Rep] at h
          | nil => exact Or.inr (Or.inr ⟨τ, rfl⟩)
  · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inr (Or.inl ⟨_, rfl⟩)

theorem Rep_back_arrow_shape {lb : Layout} {α β : Ty N} {f : (Ty.arrow α β).denote W.env}
    (h : Rep W m (.back lb) (.arrow α β) f ws) : ∃ τ k, β = .array τ k := by
  cases β <;> (try (simp only [Rep] at h; done))
  exact ⟨_, _, rfl⟩

theorem Rep_iter_adt_shape {le : Layout} {T : TypeRef N} {ts : List (Ty N)} {cs : List CArg}
    {x : (Ty.adt T ts cs).denote W.env} (h : Rep W m (.iter le) (.adt T ts cs) x ws) :
    T = .builtin .sliceIter ∧ ts.length = 1 ∧ cs = [] := by
  cases T with
  | crate _ => simp only [Rep] at h
  | builtin b =>
    cases b <;> (try (simp only [Rep] at h; done))
    cases ts with
    | nil => simp only [Rep] at h
    | cons τ ts =>
      cases ts with
      | cons _ _ => simp only [Rep] at h
      | nil =>
        cases cs with
        | cons _ _ => simp only [Rep] at h
        | nil => exact ⟨rfl, rfl, rfl⟩

/-- Plain descriptors (`Ty.plainB`): the containers of the closures are explicit -/
abbrev _root_.Aeneas.Deep.Ty.plain [DecidableEq N] (τ : Ty N) : Prop := τ.plainB = true

theorem plain_tuple [DecidableEq N] (tys : List (Ty N)) (h : (Ty.tuple tys).plain) : Tys.plainB tys = true := h
theorem plain_adt [DecidableEq N] (T : TypeRef N) (ts : List (Ty N)) (cs : List CArg) (h : (Ty.adt T ts cs).plain) :
    Tys.plainB ts = true := h
theorem plain_array [DecidableEq N] (τ : Ty N) (k : CArg) (h : (Ty.array τ k).plain) : τ.plain := h
theorem plain_slice [DecidableEq N] (τ : Ty N) (h : (Ty.slice τ).plain) : τ.plain := h
theorem plain_cf [DecidableEq N] (a b : Ty N) (h : (Ty.controlFlow a b).plain) : a.plain ∧ b.plain := by
  simp only [Ty.plain, Ty.plainB, Bool.and_eq_true] at h; exact h
theorem plain_arrow [DecidableEq N] (α β : Ty N) (h : (Ty.arrow α β).plain) :
    α.plain ∧ ((∃ τ k, β = .array τ k ∧ τ.plain) ∨ (∃ τ, β = .slice τ ∧ τ.plain) ∨
      (∃ τ, β = .adt (.builtin .vec) [τ] [] ∧ τ.plain)) := by
  cases β <;> (try (simp [Ty.plain, Ty.plainB] at h; done))
  case adt T ts cs =>
    cases T with
    | crate _ => simp [Ty.plain, Ty.plainB] at h
    | builtin b =>
      cases b <;> (try (simp [Ty.plain, Ty.plainB] at h; done))
      cases ts with
      | nil => simp [Ty.plain, Ty.plainB] at h
      | cons τ ts =>
        cases ts with
        | cons _ _ => simp [Ty.plain, Ty.plainB] at h
        | nil =>
          cases cs with
          | cons _ _ => simp [Ty.plain, Ty.plainB] at h
          | nil =>
            simp only [Ty.plain, Ty.plainB, Bool.and_eq_true] at h
            exact ⟨h.1, Or.inr (Or.inr ⟨τ, rfl, h.2⟩)⟩
  case array τ k =>
    simp only [Ty.plain, Ty.plainB, Bool.and_eq_true] at h
    exact ⟨h.1, Or.inl ⟨_, _, rfl, h.2⟩⟩
  case slice τ =>
    simp only [Ty.plain, Ty.plainB, Bool.and_eq_true] at h
    exact ⟨h.1, Or.inr (Or.inl ⟨_, rfl, h.2⟩)⟩
theorem plains_cons [DecidableEq N] (τ : Ty N) (tys : List (Ty N)) (h : Tys.plainB (τ :: tys) = true) :
    τ.plain ∧ Tys.plainB tys = true := by
  simp only [Tys.plainB, Bool.and_eq_true] at h; exact h

theorem RepTuple_nil (x : Tys.denoteTuple W.env []) : RepTuple W m [] [] x ws = (ws = []) := by rw [RepTuple]
theorem RepTuple_one (l : Layout) (τ : Ty N) (x : Tys.denoteTuple W.env [τ]) :
    RepTuple W m [l] [τ] x ws = Rep W m l τ x ws := by rw [RepTuple]
theorem RepTuple_cons (l : Layout) (ls : List Layout) (τ τ' : Ty N) (tys : List (Ty N))
    (x : Tys.denoteTuple W.env (τ :: τ' :: tys)) :
    RepTuple W m (l :: ls) (τ :: τ' :: tys) x ws =
      ∃ w₁ w₂, Rep W m l τ x.1 w₁ ∧ RepTuple W m ls (τ' :: tys) x.2 w₂ ∧ ws = w₁ ++ w₂ := by rw [RepTuple]
theorem RepFields_nil (xs : HList (Tys.denote W.env [])) : RepFields W m [] [] xs ws = (ws = []) := by rw [RepFields]
theorem RepFields_cons (l : Layout) (ls : List Layout) (τ : Ty N) (Δ : List (Ty N)) (x : τ.denote W.env)
    (xs : HList (Tys.denote W.env Δ)) :
    RepFields W m (l :: ls) (τ :: Δ) (.cons x xs) ws =
      ∃ w₁ w₂, Rep W m l τ x w₁ ∧ RepFields W m ls Δ xs w₂ ∧ ws = w₁ ++ w₂ := by rw [RepFields]

end

/-! ## Monotonicity under the extension of the memory

A value represented in a memory is represented in every extension: the blocks of the
containers lie below the old `TOP`, where the extension changes nothing. -/

/-- The representation of the type parameters is monotone -/
abbrev WEnv.mono (W : WEnv N) : Prop :=
  ∀ (i : Nat) (l : Layout) (m m' : L.Mem) (x : tyAt W.types i) (ws : List L.Word),
    MemExt m m' → W.rep i l m x ws → W.rep i l m' x ws

/-- `f` is monotone -/
abbrev FMono {σ : TyEnv} (f : Layout → (t : Ty N) → L.Mem → t.denote σ → List L.Word → Prop) : Prop :=
  ∀ (l : Layout) (t : Ty N) (m m' : L.Mem) (y : t.denote σ) (ws : List L.Word),
    MemExt m m' → f l t m y ws → f l t m' y ws

/-- Close a goal whose hypothesis `h` is a representation which reduces to `False` (the
layout and the descriptor are concrete and no clause of `Rep` matches) -/
macro "rep_absurd" h:ident : tactic =>
  `(tactic| first
    | (simp only [Rep] at $h:ident; done)
    | (unfold RepTuple at $h:ident; simp only at $h:ident; done)
    | (unfold RepFields at $h:ident; simp only at $h:ident; done)
    | (simp only [RepTuple] at $h:ident; done)
    | (simp only [RepFields] at $h:ident; done)
    | exact ($h:ident).elim)

/-- The cases of `Rep` on a value of a type variable or of a word type: the representation
does not involve the memory -/
macro "rep_trivial" hW:ident hm:ident hr:ident : tactic =>
  `(tactic| first
    | (rw [Rep_var] at $hr:ident ⊢; exact $hW:ident _ _ _ _ _ _ $hm:ident $hr:ident)
    | (rw [Rep_scalar] at $hr:ident ⊢; exact $hr:ident)
    | (rw [Rep_bool] at $hr:ident ⊢; exact $hr:ident)
    | (rw [Rep_unit] at $hr:ident ⊢; exact $hr:ident)
    | (rw [Rep_char] at $hr:ident ⊢; exact $hr:ident)
    | (rw [Rep_limbs] at $hr:ident ⊢; exact $hr:ident))

theorem repAt_mono {σ : TyEnv} (f : Layout → (t : Ty N) → L.Mem → t.denote σ → List L.Word → Prop)
    (hf : FMono f) : ∀ (targs : List (Ty N)) (i : Nat) (l : Layout) (m m' : L.Mem)
      (x : tyAt (Tys.denote σ targs) i) (ws : List L.Word),
      MemExt m m' → repAt f targs i l m x ws → repAt f targs i l m' x ws
  | [], _, l, m, m', x, ws, h, hr => hf l .unit m m' x ws h hr
  | t :: _, 0, l, m, m', x, ws, h, hr => hf l t m m' x ws h hr
  | _ :: ts, i + 1, l, m, m', x, ws, h, hr => repAt_mono f hf ts i l m m' x ws h hr

theorem WEnv.inst_mono (W : WEnv N) (targs : List (Ty N)) (cargs : List CArg)
    (f : Layout → (t : Ty N) → L.Mem → t.denote W.env → List L.Word → Prop) (hf : FMono f) :
    (W.inst targs cargs f).mono :=
  fun i l m m' x ws h hr => repAt_mono f hf targs i l m m' x ws h hr

/-- The elements of a block, in an extension -/
theorem elems_mono {W : WEnv N} {le : Layout} {τ : Ty N} {m m' : L.Mem} (hm : MemExt m m')
    (ih : ∀ (x : τ.denote W.env) (ws : List L.Word), Rep W m le τ x ws → Rep W m' le τ x ws)
    (xs : List (τ.denote W.env)) (off : Nat) (hoff : off + xs.length * le.size ≤ top m)
    (h : ∀ (i : Nat) (hi : i < xs.length), Rep W m le τ xs[i] (heapWords m (off + i * le.size) le.size)) :
    ∀ (i : Nat) (hi : i < xs.length), Rep W m' le τ xs[i] (heapWords m' (off + i * le.size) le.size) := by
  intro i hi
  rw [heapWords_ext hm (by
    have : (i + 1) * le.size ≤ xs.length * le.size := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at this
    omega)]
  exact ih _ _ (h i hi)

theorem mono_aux : ∀ (n : Nat),
    (∀ (W : WEnv N), W.mono → ∀ (l : Layout), sizeOf l ≤ n → ∀ (τ : Ty N) (x : τ.denote W.env)
      (ws : List L.Word) (m m' : L.Mem), MemExt m m' → Rep W m l τ x ws → Rep W m' l τ x ws) ∧
    (∀ (W : WEnv N), W.mono → ∀ (ls : List Layout), sizeOf ls ≤ n → ∀ (tys : List (Ty N))
      (x : Tys.denoteTuple W.env tys) (ws : List L.Word) (m m' : L.Mem), MemExt m m' →
      RepTuple W m ls tys x ws → RepTuple W m' ls tys x ws) ∧
    (∀ (W : WEnv N), W.mono → ∀ (ls : List Layout), sizeOf ls ≤ n → ∀ (Δ : List (Ty N))
      (xs : HList (Tys.denote W.env Δ)) (ws : List L.Word) (m m' : L.Mem), MemExt m m' →
      RepFields W m ls Δ xs ws → RepFields W m' ls Δ xs ws)
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ l hl; cases l <;> simp at hl
    · intro _ _ ls hl; cases ls <;> simp at hl
    · intro _ _ ls hl; cases ls <;> simp at hl
  | n + 1 => by
    obtain ⟨ihR, ihT, ihF⟩ := mono_aux n
    refine ⟨?_, ?_, ?_⟩
    · intro W hW l hl τ x ws m m' hm hr
      cases l <;> cases τ <;> (try rep_trivial hW hm hr) <;> (try rep_absurd hr)
      -- a tuple
      · rename_i ls tys
        rw [Rep_tuple] at hr ⊢
        exact ihT W hW ls (by have := Layout.tuple.sizeOf_spec ls; omega) tys x ws m m' hm hr
      -- an ADT: the fields at the environment of the arguments, itself monotone
      · rename_i tagged vs T targs cargs
        rw [Rep_adt] at hr ⊢
        obtain ⟨v, hv, fs, wf, hc, hf, rfl⟩ := hr
        refine ⟨v, hv, fs, wf, hc, ?_, rfl⟩
        have hmono : (W.inst targs cargs (fun l' t m' y ws' =>
            if _ : sizeOf l' < sizeOf vs then Rep W m' l' t y ws' else False)).mono := by
          apply WEnv.inst_mono
          intro l' t m₁ m₂ y ws' h₁₂ h
          split at h
          · rename_i hlt
            split
            · exact ihR W hW l' (by have := Layout.adt.sizeOf_spec tagged vs; omega) t y ws' m₁ m₂ h₁₂ h
            · contradiction
          · exact h.elim
        exact ihF _ hmono (vs.getD v [])
          (by have := sizeOf_getD_le vs v; have := Layout.adt.sizeOf_spec tagged vs; simp only [List.getD_eq_getElem?_getD] at *; omega)
          _ fs wf m m' hm hf
      -- a `ControlFlow`
      · rename_i la lb α β
        cases x with
        | cont a =>
          rw [Rep_cont] at hr ⊢
          obtain ⟨wa, ha, rfl⟩ := hr
          exact ⟨wa, ihR W hW la (by have := Layout.cf.sizeOf_spec la lb; omega) α a wa m m' hm ha, rfl⟩
        | done b =>
          rw [Rep_done] at hr ⊢
          obtain ⟨wb, hb, rfl⟩ := hr
          exact ⟨wb, ihR W hW lb (by have := Layout.cf.sizeOf_spec la lb; omega) β b wb m m' hm hb, rfl⟩
      -- an array
      · rename_i le k τ c
        rw [Rep_block] at hr ⊢
        obtain ⟨off, rfl, hlen, hoff, he⟩ := hr
        refine ⟨off, rfl, hlen, Nat.le_trans hoff hm.le_top, ?_⟩
        exact elems_mono hm (fun y ws => ihR W hW le (by have := Layout.block.sizeOf_spec le k; omega) τ y ws m m' hm)
          _ off (by rw [hlen]; exact hoff) he
      -- a vector
      · rename_i le T targs cargs
        cases T with
        | crate _ => rep_absurd hr
        | builtin b =>
          cases b <;> (try rep_absurd hr)
          cases targs with
          | nil => rep_absurd hr
          | cons τ targs =>
            cases targs with
            | cons _ _ => rep_absurd hr
            | nil =>
              cases cargs with
              | cons _ _ => rep_absurd hr
              | nil =>
                rw [Rep_vec] at hr ⊢
                obtain ⟨off, rfl, hoff, he⟩ := hr
                refine ⟨off, rfl, Nat.le_trans hoff hm.le_top, ?_⟩
                exact elems_mono hm (fun y ws => ihR W hW le (by have := Layout.slice.sizeOf_spec le; omega) τ y ws m m' hm)
                  _ off hoff he
      -- a slice
      · rename_i le τ
        rw [Rep_slice] at hr ⊢
        obtain ⟨off, rfl, hoff, he⟩ := hr
        refine ⟨off, rfl, Nat.le_trans hoff hm.le_top, ?_⟩
        exact elems_mono hm (fun y ws => ihR W hW le (by have := Layout.slice.sizeOf_spec le; omega) τ y ws m m' hm)
          _ off hoff he
      -- a setter
      · rename_i lc α β
        have ihc := ihR W hW lc (by have := Layout.setter.sizeOf_spec lc; omega)
        cases β <;> (try rep_absurd hr)
        · rename_i T targs cargs
          cases T with
          | crate _ => rep_absurd hr
          | builtin b =>
            cases b <;> (try rep_absurd hr)
            cases targs with
            | nil => rep_absurd hr
            | cons τ targs =>
              cases targs with
              | cons _ _ => rep_absurd hr
              | nil =>
                cases cargs with
                | cons _ _ => rep_absurd hr
                | nil =>
                  rw [Rep_setter_vec] at hr ⊢
                  obtain ⟨v, i, wv, hf, hb, hv, rfl⟩ := hr
                  refine ⟨v, i, wv, hf, hb, ?_, rfl⟩
                  exact ihc (.adt (.builtin .vec) [τ] []) v wv m m' hm hv
        · rename_i τ k
          rw [Rep_setter_array] at hr ⊢
          obtain ⟨v, i, wv, hf, hb, hv, rfl⟩ := hr
          refine ⟨v, i, wv, hf, hb, ?_, rfl⟩
          exact ihc (.array τ k) v wv m m' hm hv
        · rename_i τ
          rw [Rep_setter_slice] at hr ⊢
          obtain ⟨v, i, wv, hf, hb, hv, rfl⟩ := hr
          refine ⟨v, i, wv, hf, hb, ?_, rfl⟩
          exact ihc (.slice τ) v wv m m' hm hv
      -- the backward function of a borrow as a slice
      · rename_i lb α β
        cases β <;> (try rep_absurd hr)
        rename_i τ k
        rw [Rep_back] at hr ⊢
        obtain ⟨a, lo, sub, wa, hf, hlo, ha, rfl⟩ := hr
        refine ⟨a, lo, sub, wa, hf, hlo, ?_, rfl⟩
        exact ihR W hW lb (by have := Layout.back.sizeOf_spec lb; omega) (.array τ k) a wa m m' hm ha
      -- a slice iterator
      · rename_i le T targs cargs
        cases T with
        | crate _ => rep_absurd hr
        | builtin b =>
          cases b <;> (try rep_absurd hr)
          cases targs with
          | nil => rep_absurd hr
          | cons τ targs =>
            cases targs with
            | cons _ _ => rep_absurd hr
            | nil =>
              cases cargs with
              | cons _ _ => rep_absurd hr
              | nil =>
                rw [Rep_iter] at hr ⊢
                obtain ⟨off, rfl, hi, hoff, he⟩ := hr
                refine ⟨off, rfl, hi, Nat.le_trans hoff hm.le_top, ?_⟩
                exact elems_mono hm (fun y ws => ihR W hW le (by have := Layout.iter.sizeOf_spec le; omega) τ y ws m m' hm)
                  _ off hoff he
    · intro W hW ls hls tys x ws m m' hm hr
      cases ls with
      | nil => cases tys <;> (try rep_absurd hr); rw [RepTuple_nil] at hr ⊢; exact hr
      | cons l ls =>
        have ihl := ihR W hW l (by have := List.cons.sizeOf_spec l ls; omega)
        cases tys with
        | nil => rep_absurd hr
        | cons τ tys =>
          cases tys with
          | nil =>
            cases ls with
            | nil => rw [RepTuple_one] at hr ⊢; exact ihl τ x ws m m' hm hr
            | cons _ _ => rep_absurd hr
          | cons τ' tys =>
            rw [RepTuple_cons] at hr ⊢
            obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := hr
            exact ⟨w₁, w₂, ihl τ x.1 w₁ m m' hm h₁,
              ihT W hW ls (by have := List.cons.sizeOf_spec l ls; omega) (τ' :: tys) x.2 w₂ m m' hm h₂, rfl⟩
    · intro W hW ls hls Δ xs ws m m' hm hr
      cases ls with
      | nil => cases Δ <;> (try rep_absurd hr); rw [RepFields_nil] at hr ⊢; exact hr
      | cons l ls =>
        cases Δ with
        | nil => rep_absurd hr
        | cons τ Δ =>
          cases xs with
          | cons x xs =>
            rw [RepFields_cons] at hr ⊢
            obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := hr
            exact ⟨w₁, w₂, ihR W hW l (by have := List.cons.sizeOf_spec l ls; omega) τ x w₁ m m' hm h₁,
              ihF W hW ls (by have := List.cons.sizeOf_spec l ls; omega) Δ xs w₂ m m' hm h₂, rfl⟩

/-- A value represented in a memory is represented in its extensions -/
theorem Rep_mono {W : WEnv N} (hW : W.mono) {m m' : L.Mem} (hm : MemExt m m') {l : Layout} {τ : Ty N}
    {x : τ.denote W.env} {ws : List L.Word} (h : Rep W m l τ x ws) : Rep W m' l τ x ws :=
  (mono_aux (sizeOf l)).1 W hW l (Nat.le_refl _) τ x ws m m' hm h

theorem RepFields_mono {W : WEnv N} (hW : W.mono) {m m' : L.Mem} (hm : MemExt m m') {ls : List Layout}
    {Δ : List (Ty N)} {xs : HList (Tys.denote W.env Δ)} {ws : List L.Word} (h : RepFields W m ls Δ xs ws) :
    RepFields W m' ls Δ xs ws :=
  (mono_aux (sizeOf ls)).2.2 W hW ls (Nat.le_refl _) Δ xs ws m m' hm h

/-! ## The words at an instance

The compiler resolves the type variables of an instance by substitution (`subst`); the
words of a value at the instantiated environment are the words of the substituted
descriptor at the base environment (the value is the same, its types at the two
environments being equal, `denote_subst`). -/

theorem tyAt_denote (σ : TyEnv) : ∀ (targs : List (Ty N)) (i : Nat),
    tyAt (Tys.denote σ targs) i = (targs.getD i .unit).denote σ
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ts, i + 1 => tyAt_denote σ ts i

theorem CArg.getD_map_denote (κ : List Usize) : ∀ (cargs : List CArg) (i : Nat),
    (cargs.map (CArg.denote κ)).getD i (Usize.ofNat 0) =
      CArg.denote κ (cargs.getD i (.lit 0 (Nat.zero_le _)))
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: cargs, i + 1 => CArg.getD_map_denote κ cargs i

theorem CArg.denote_substCArg (κ : List Usize) (cargs : List CArg) : ∀ (c : CArg),
    CArg.denote κ (substCArg cargs c) = CArg.denote (cargs.map (CArg.denote κ)) c
  | .lit _ _ => rfl
  | .var i => (CArg.getD_map_denote κ cargs i).symm

theorem consts_subst (κ : List Usize) (cargs cs : List CArg) :
    (cs.map (substCArg cargs)).map (CArg.denote κ) = cs.map (CArg.denote (cargs.map (CArg.denote κ))) := by
  rw [List.map_map]
  exact List.map_congr_left (fun c _ => CArg.denote_substCArg κ cargs c)

mutual
  theorem denote_subst (σ : TyEnv) (targs : List (Ty N)) (cargs : List CArg) :
      ∀ (φ : Ty N), (subst targs cargs φ).denote σ = φ.denote (Ty.argEnv σ targs cargs)
    | .var i => (tyAt_denote σ targs i).symm
    | .scalar _ => rfl
    | .bool => rfl
    | .char => rfl
    | .unit => rfl
    | .str => rfl
    | .tuple tys => denoteTuple_subst σ targs cargs tys
    | .adt T ts cs => by
      show TypeRef.denote T ⟨Tys.denote σ (substs targs cargs ts), (cs.map (substCArg cargs)).map (CArg.denote σ.consts)⟩ =
        TypeRef.denote T ⟨Tys.denote (Ty.argEnv σ targs cargs) ts, cs.map (CArg.denote (cargs.map (CArg.denote σ.consts)))⟩
      rw [denotes_subst σ targs cargs ts, consts_subst]
    | .array τ n => by
      show Array ((subst targs cargs τ).denote σ) ((substCArg cargs n).denote σ.consts) =
        Array (τ.denote (Ty.argEnv σ targs cargs)) (n.denote (cargs.map (CArg.denote σ.consts)))
      rw [denote_subst σ targs cargs τ, CArg.denote_substCArg]
    | .slice τ => by
      show Slice ((subst targs cargs τ).denote σ) = Slice (τ.denote (Ty.argEnv σ targs cargs))
      rw [denote_subst σ targs cargs τ]
    | .result τ => by
      show Result ((subst targs cargs τ).denote σ) = Result (τ.denote (Ty.argEnv σ targs cargs))
      rw [denote_subst σ targs cargs τ]
    | .controlFlow a b => by
      show ControlFlow ((subst targs cargs a).denote σ) ((subst targs cargs b).denote σ) =
        ControlFlow (a.denote (Ty.argEnv σ targs cargs)) (b.denote (Ty.argEnv σ targs cargs))
      rw [denote_subst σ targs cargs a, denote_subst σ targs cargs b]
    | .arrow a b => by
      show ((subst targs cargs a).denote σ → (subst targs cargs b).denote σ) =
        (a.denote (Ty.argEnv σ targs cargs) → b.denote (Ty.argEnv σ targs cargs))
      rw [denote_subst σ targs cargs a, denote_subst σ targs cargs b]
  termination_by structural φ => φ

  theorem denotes_subst (σ : TyEnv) (targs : List (Ty N)) (cargs : List CArg) :
      ∀ (tys : List (Ty N)), Tys.denote σ (substs targs cargs tys) = Tys.denote (Ty.argEnv σ targs cargs) tys
    | [] => rfl
    | τ :: tys => by
      show (subst targs cargs τ).denote σ :: Tys.denote σ (substs targs cargs tys) =
        τ.denote (Ty.argEnv σ targs cargs) :: Tys.denote (Ty.argEnv σ targs cargs) tys
      rw [denote_subst σ targs cargs τ, denotes_subst σ targs cargs tys]
  termination_by structural tys => tys

  theorem denoteTuple_subst (σ : TyEnv) (targs : List (Ty N)) (cargs : List CArg) :
      ∀ (tys : List (Ty N)),
        Tys.denoteTuple σ (substs targs cargs tys) = Tys.denoteTuple (Ty.argEnv σ targs cargs) tys
    | [] => rfl
    | [τ] => denote_subst σ targs cargs τ
    | τ :: τ' :: tys => by
      show ((subst targs cargs τ).denote σ × Tys.denoteTuple σ (substs targs cargs (τ' :: tys))) =
        (τ.denote (Ty.argEnv σ targs cargs) × Tys.denoteTuple (Ty.argEnv σ targs cargs) (τ' :: tys))
      rw [denote_subst σ targs cargs τ, denoteTuple_subst σ targs cargs (τ' :: tys)]
  termination_by structural tys => tys
end

theorem argEnv_subst (σ : TyEnv) (targs : List (Ty N)) (cargs : List CArg) (ts : List (Ty N))
    (cs : List CArg) :
    Ty.argEnv σ (substs targs cargs ts) (cs.map (substCArg cargs)) =
      Ty.argEnv (Ty.argEnv σ targs cargs) ts cs := by
  simp only [Ty.argEnv, TyEnv.mk.injEq]
  exact ⟨denotes_subst σ targs cargs ts, consts_subst σ.consts cargs cs⟩


/-! ## The representation at two environments

`Rep` reads its environment through the type environment (the types of the values) and
the representation of the type parameters: two environments with the same type
environment whose representations agree agree on every value. -/

/-- The representations of the type parameters of two environments agree -/
abbrev RepsAgree (T : List Type) (r₁ r₂ : (i : Nat) → Layout → L.Mem → tyAt T i → List L.Word → Prop) : Prop :=
  ∀ (i : Nat) (l : Layout) (m : L.Mem) (x : tyAt T i) (ws : List L.Word), r₁ i l m x ws ↔ r₂ i l m x ws

theorem repAt_iff {σ : TyEnv} (f g : Layout → (t : Ty N) → L.Mem → t.denote σ → List L.Word → Prop)
    (h : ∀ l t m y ws, f l t m y ws ↔ g l t m y ws) :
    ∀ (targs : List (Ty N)) (i : Nat) (l : Layout) (m : L.Mem) (x : tyAt (Tys.denote σ targs) i)
      (ws : List L.Word), repAt f targs i l m x ws ↔ repAt g targs i l m x ws
  | [], _, l, m, x, ws => h l .unit m x ws
  | t :: _, 0, l, m, x, ws => h l t m x ws
  | _ :: ts, i + 1, l, m, x, ws => repAt_iff f g h ts i l m x ws

theorem agree_aux : ∀ (n : Nat),
    (∀ (T : List Type) (C : List Usize) (r₁ r₂ : (i : Nat) → Layout → L.Mem → tyAt T i → List L.Word → Prop),
      RepsAgree T r₁ r₂ → ∀ (l : Layout), sizeOf l ≤ n → ∀ (τ : Ty N) (x : τ.denote (WEnv.env ⟨T, C, r₁⟩))
      (ws : List L.Word) (m : L.Mem), Rep ⟨T, C, r₁⟩ m l τ x ws ↔ Rep ⟨T, C, r₂⟩ m l τ x ws) ∧
    (∀ (T : List Type) (C : List Usize) (r₁ r₂ : (i : Nat) → Layout → L.Mem → tyAt T i → List L.Word → Prop),
      RepsAgree T r₁ r₂ → ∀ (ls : List Layout), sizeOf ls ≤ n → ∀ (tys : List (Ty N))
      (x : Tys.denoteTuple (WEnv.env ⟨T, C, r₁⟩) tys) (ws : List L.Word) (m : L.Mem),
      RepTuple ⟨T, C, r₁⟩ m ls tys x ws ↔ RepTuple ⟨T, C, r₂⟩ m ls tys x ws) ∧
    (∀ (T : List Type) (C : List Usize) (r₁ r₂ : (i : Nat) → Layout → L.Mem → tyAt T i → List L.Word → Prop),
      RepsAgree T r₁ r₂ → ∀ (ls : List Layout), sizeOf ls ≤ n → ∀ (Δ : List (Ty N))
      (xs : HList (Tys.denote (WEnv.env ⟨T, C, r₁⟩) Δ)) (ws : List L.Word) (m : L.Mem),
      RepFields ⟨T, C, r₁⟩ m ls Δ xs ws ↔ RepFields ⟨T, C, r₂⟩ m ls Δ xs ws)
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ l hl; cases l <;> simp at hl
    · intro _ _ _ _ _ ls hl; cases ls <;> simp at hl
    · intro _ _ _ _ _ ls hl; cases ls <;> simp at hl
  | n + 1 => by
    obtain ⟨ihR, ihT, ihF⟩ := agree_aux n
    refine ⟨?_, ?_, ?_⟩
    · intro T C r₁ r₂ hr l hl τ x ws m
      cases l <;> cases τ <;>
        (try (rw [Rep_var, Rep_var]; exact hr _ _ _ _ _)) <;>
        (try (rw [Rep_scalar, Rep_scalar])) <;> (try (rw [Rep_bool, Rep_bool])) <;>
        (try (rw [Rep_unit, Rep_unit])) <;> (try (rw [Rep_char, Rep_char])) <;>
        (try (simp only [Rep]; done))
      · rename_i ls tys
        rw [Rep_tuple, Rep_tuple]
        exact ihT T C r₁ r₂ hr ls (by have := Layout.tuple.sizeOf_spec ls; omega) tys x ws m
      · rename_i tagged vs T' targs cargs
        rw [Rep_adt, Rep_adt]
        refine exists_congr fun v => exists_congr fun hv => exists_congr fun fs => exists_congr fun wf =>
          and_congr_right fun _ => and_congr_left fun _ => ?_
        apply ihF _ _ _ _ _ (vs.getD v [])
          (by have := sizeOf_getD_le vs v; have := Layout.adt.sizeOf_spec tagged vs
              simp only [List.getD_eq_getElem?_getD] at *; omega)
        apply repAt_iff
        intro l' t m' y ws'
        split
        · exact ihR T C r₁ r₂ hr l' (by have := Layout.adt.sizeOf_spec tagged vs; omega) t y ws' m'
        · exact Iff.rfl
      · rename_i la lb α β
        cases x with
        | cont a =>
          rw [Rep_cont, Rep_cont]
          exact exists_congr fun wa => and_congr_left fun _ =>
            ihR T C r₁ r₂ hr la (by have := Layout.cf.sizeOf_spec la lb; omega) α a wa m
        | done b =>
          rw [Rep_done, Rep_done]
          exact exists_congr fun wb => and_congr_left fun _ =>
            ihR T C r₁ r₂ hr lb (by have := Layout.cf.sizeOf_spec la lb; omega) β b wb m
      · rename_i le k τ c
        rw [Rep_block, Rep_block]
        exact exists_congr fun off => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
          forall_congr' fun i => forall_congr' fun hi =>
            ihR T C r₁ r₂ hr le (by have := Layout.block.sizeOf_spec le k; omega) τ _ _ m
      · rename_i le T' targs cargs
        cases T' with
        | crate _ => simp only [Rep]
        | builtin b =>
          cases b <;> (try (simp only [Rep]; done))
          cases targs with
          | nil => simp only [Rep]
          | cons τ targs =>
            cases targs with
            | cons _ _ => simp only [Rep]
            | nil =>
              cases cargs with
              | cons _ _ => simp only [Rep]
              | nil =>
                rw [Rep_vec, Rep_vec]
                exact exists_congr fun off => and_congr_right fun _ => and_congr_right fun _ =>
                  forall_congr' fun i => forall_congr' fun hi =>
                    ihR T C r₁ r₂ hr le (by have := Layout.slice.sizeOf_spec le; omega) τ _ _ m
      · rename_i le τ
        rw [Rep_slice, Rep_slice]
        exact exists_congr fun off => and_congr_right fun _ => and_congr_right fun _ =>
          forall_congr' fun i => forall_congr' fun hi =>
            ihR T C r₁ r₂ hr le (by have := Layout.slice.sizeOf_spec le; omega) τ _ _ m
      · rename_i lc α β
        have ihc := ihR T C r₁ r₂ hr lc (by have := Layout.setter.sizeOf_spec lc; omega)
        cases β <;> (try (simp only [Rep]; done))
        · rename_i T' targs cargs
          cases T' with
          | crate _ => simp only [Rep]
          | builtin b =>
            cases b <;> (try (simp only [Rep]; done))
            cases targs with
            | nil => simp only [Rep]
            | cons τ targs =>
              cases targs with
              | cons _ _ => simp only [Rep]
              | nil =>
                cases cargs with
                | cons _ _ => simp only [Rep]
                | nil =>
                  rw [Rep_setter_vec, Rep_setter_vec]
                  exact exists_congr fun v => exists_congr fun i => exists_congr fun wv =>
                    and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
                      ihc (.adt (.builtin .vec) [τ] []) v wv m
        · rename_i τ k
          rw [Rep_setter_array, Rep_setter_array]
          exact exists_congr fun v => exists_congr fun i => exists_congr fun wv =>
            and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ihc (.array τ k) v wv m
        · rename_i τ
          rw [Rep_setter_slice, Rep_setter_slice]
          exact exists_congr fun v => exists_congr fun i => exists_congr fun wv =>
            and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ihc (.slice τ) v wv m
      · rename_i lb α β
        cases β <;> (try (simp only [Rep]; done))
        rename_i τ k
        rw [Rep_back, Rep_back]
        exact exists_congr fun a => exists_congr fun lo => exists_congr fun sub => exists_congr fun wa =>
          and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
          ihR T C r₁ r₂ hr lb (by have := Layout.back.sizeOf_spec lb; omega) (.array τ k) a wa m
      · rename_i le T' targs cargs
        cases T' with
        | crate _ => simp only [Rep]
        | builtin b =>
          cases b <;> (try (simp only [Rep]; done))
          cases targs with
          | nil => simp only [Rep]
          | cons τ targs =>
            cases targs with
            | cons _ _ => simp only [Rep]
            | nil =>
              cases cargs with
              | cons _ _ => simp only [Rep]
              | nil =>
                rw [Rep_iter, Rep_iter]
                exact exists_congr fun off => and_congr_right fun _ => and_congr_right fun _ =>
                  and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi =>
                    ihR T C r₁ r₂ hr le (by have := Layout.iter.sizeOf_spec le; omega) τ _ _ m
    · intro T C r₁ r₂ hr ls hls tys x ws m
      cases ls with
      | nil => cases tys <;> (try (simp only [RepTuple]; done)) <;> simp only [RepTuple_nil]
      | cons l ls =>
        have ihl := ihR T C r₁ r₂ hr l (by have := List.cons.sizeOf_spec l ls; omega)
        cases tys with
        | nil => simp only [RepTuple]
        | cons τ tys =>
          cases tys with
          | nil =>
            cases ls with
            | nil => rw [RepTuple_one, RepTuple_one]; exact ihl τ x ws m
            | cons _ _ => simp only [RepTuple]
          | cons τ' tys =>
            rw [RepTuple_cons, RepTuple_cons]
            exact exists_congr fun w₁ => exists_congr fun w₂ => and_congr (ihl τ x.1 w₁ m)
              (and_congr_left fun _ => ihT T C r₁ r₂ hr ls (by have := List.cons.sizeOf_spec l ls; omega) (τ' :: tys) x.2 w₂ m)
    · intro T C r₁ r₂ hr ls hls Δ xs ws m
      cases ls with
      | nil => cases Δ <;> (try (simp only [RepFields]; done)) <;> simp only [RepFields_nil]
      | cons l ls =>
        cases Δ with
        | nil => simp only [RepFields]
        | cons τ Δ =>
          cases xs with
          | cons x xs =>
            rw [RepFields_cons, RepFields_cons]
            exact exists_congr fun w₁ => exists_congr fun w₂ =>
              and_congr (ihR T C r₁ r₂ hr l (by have := List.cons.sizeOf_spec l ls; omega) τ x w₁ m)
                (and_congr_left fun _ => ihF T C r₁ r₂ hr ls (by have := List.cons.sizeOf_spec l ls; omega) Δ xs w₂ m)

theorem Rep_agree (T : List Type) (C : List Usize) (r₁ r₂ : (i : Nat) → Layout → L.Mem → tyAt T i → List L.Word → Prop)
    (hr : RepsAgree T r₁ r₂) (l : Layout) (τ : Ty N) (x : τ.denote (WEnv.env ⟨T, C, r₁⟩)) (ws : List L.Word)
    (m : L.Mem) : Rep ⟨T, C, r₁⟩ m l τ x ws ↔ Rep ⟨T, C, r₂⟩ m l τ x ws :=
  (agree_aux (sizeOf l)).1 T C r₁ r₂ hr l (Nat.le_refl _) τ x ws m

theorem RepFields_agree (T : List Type) (C : List Usize) (r₁ r₂ : (i : Nat) → Layout → L.Mem → tyAt T i → List L.Word → Prop)
    (hr : RepsAgree T r₁ r₂) (ls : List Layout) (Δ : List (Ty N)) (xs : HList (Tys.denote (WEnv.env ⟨T, C, r₁⟩) Δ))
    (ws : List L.Word) (m : L.Mem) : RepFields ⟨T, C, r₁⟩ m ls Δ xs ws ↔ RepFields ⟨T, C, r₂⟩ m ls Δ xs ws :=
  (agree_aux (sizeOf ls)).2.2 T C r₁ r₂ hr ls (Nat.le_refl _) Δ xs ws m

/-! ### Heterogeneous equalities between values at equal types -/

theorem heq_fst {A A' B B' : Type} (hA : A = A') (hB : B = B') {p : A × B} {p' : A' × B'}
    (h : HEq p p') : HEq p.1 p'.1 := by subst hA; subst hB; cases h; rfl

theorem heq_snd {A A' B B' : Type} (hA : A = A') (hB : B = B') {p : A × B} {p' : A' × B'}
    (h : HEq p p') : HEq p.2 p'.2 := by subst hA; subst hB; cases h; rfl

theorem heq_cont {A A' B B' : Type} (hA : A = A') (hB : B = B') {a : A} {x' : ControlFlow A' B'}
    (h : HEq (ControlFlow.cont a : ControlFlow A B) x') : ∃ a', x' = .cont a' ∧ HEq a a' := by
  subst hA; subst hB; cases h; exact ⟨a, rfl, HEq.rfl⟩

theorem heq_done {A A' B B' : Type} (hA : A = A') (hB : B = B') {b : B} {x' : ControlFlow A' B'}
    (h : HEq (ControlFlow.done b : ControlFlow A B) x') : ∃ b', x' = .done b' ∧ HEq b b' := by
  subst hA; subst hB; cases h; exact ⟨b, rfl, HEq.rfl⟩

/-- The elements of two lists which are heterogeneously equal (at equal types) -/
theorem heq_elems {A A' : Type} (hA : A = A') {xs : List A} {xs' : List A'} (h : HEq xs xs') :
    xs.length = xs'.length ∧ ∀ (i : Nat) (hi : i < xs.length) (hi' : i < xs'.length), HEq xs[i] xs'[i] := by
  subst hA; cases h; exact ⟨rfl, fun _ _ _ => HEq.rfl⟩

theorem heq_array {A A' : Type} (hA : A = A') {n n' : Usize} (hn : n = n') {a : Std.Array A n}
    {a' : Std.Array A' n'} (h : HEq a a') : HEq (Std.Array.val a) (Std.Array.val a') := by
  subst hA; subst hn; cases h; rfl

theorem heq_slice {A A' : Type} (hA : A = A') {s : Slice A} {s' : Slice A'} (h : HEq s s') :
    HEq (Slice.val s) (Slice.val s') := by subst hA; cases h; rfl

theorem heq_vec {A A' : Type} (hA : A = A') {v : alloc.vec.Vec A} {v' : alloc.vec.Vec A'} (h : HEq v v') :
    HEq (alloc.vec.Vec.val v) (alloc.vec.Vec.val v') := by subst hA; cases h; rfl

theorem heq_iter {A A' : Type} (hA : A = A') {x : core.slice.iter.Iter A} {x' : core.slice.iter.Iter A'}
    (h : HEq x x') :
    HEq (Slice.val (core.slice.iter.Iter.slice x)) (Slice.val (core.slice.iter.Iter.slice x')) ∧
      core.slice.iter.Iter.i x = core.slice.iter.Iter.i x' := by
  subst hA; cases h; exact ⟨HEq.rfl, rfl⟩

theorem heq_array_set {A A' : Type} (hA : A = A') {n n' : Usize} (hn : n = n') {a : Std.Array A n}
    {a' : Std.Array A' n'} (h : HEq a a') (i : Usize) : HEq (Std.Array.set a i) (Std.Array.set a' i) := by
  subst hA; subst hn; cases h; rfl

theorem heq_slice_set {A A' : Type} (hA : A = A') {s : Slice A} {s' : Slice A'} (h : HEq s s') (i : Usize) :
    HEq (Slice.set s i) (Slice.set s' i) := by subst hA; cases h; rfl

theorem heq_vec_set {A A' : Type} (hA : A = A') {v : alloc.vec.Vec A} {v' : alloc.vec.Vec A'} (h : HEq v v')
    (i : Usize) : HEq (alloc.vec.Vec.set v i) (alloc.vec.Vec.set v' i) := by subst hA; cases h; rfl

theorem heq_from_slice {A A' : Type} (hA : A = A') {n n' : Usize} (hn : n = n') {a : Std.Array A n}
    {a' : Std.Array A' n'} (h : HEq a a') : HEq (Std.Array.from_slice a) (Std.Array.from_slice a') := by
  subst hA; subst hn; cases h; rfl

theorem heq_backFn {A A' : Type} (hA : A = A') {n n' : Usize} (hn : n = n') {a : Std.Array A n}
    {a' : Std.Array A' n'} (h : HEq a a') (lo : Nat) (sub : Bool) : HEq (backFn a lo sub) (backFn a' lo sub) := by
  subst hA; subst hn; cases h; rfl

theorem heq_array_length {A A' : Type} (hA : A = A') {n n' : Usize} (hn : n = n') {a : Std.Array A n}
    {a' : Std.Array A' n'} (h : HEq a a') : (Std.Array.val a).length = (Std.Array.val a').length := by
  subst hA; subst hn; cases h; rfl

/-- Two bounded quantifications over the elements of two lists, pointwise equivalent -/
theorem forall_elems_congr {A A' : Type} (P : Nat → A → Prop) (P' : Nat → A' → Prop)
    (xs : List A) (xs' : List A') (hlen : xs.length = xs'.length)
    (h : ∀ (i : Nat) (hi : i < xs.length) (hi' : i < xs'.length), P i xs[i] ↔ P' i xs'[i]) :
    (∀ (i : Nat) (hi : i < xs.length), P i xs[i]) ↔ (∀ (i : Nat) (hi : i < xs'.length), P' i xs'[i]) :=
  ⟨fun hp i hi' => (h i (hlen ▸ hi') hi').mp (hp i _), fun hp i hi => (h i hi (hlen ▸ hi)).mpr (hp i _)⟩

/-- The representation of an ADT at two equal type environments and agreeing
representations of the parameters -/
theorem adt_congr (T : TypeRef N) (tagged : Bool) (vs : List (List Layout)) (m : L.Mem) (ws : List L.Word)
    {ρ₁ ρ₂ : TyEnv} (hρ : ρ₁ = ρ₂) {x₁ : TypeRef.denote T ρ₁} {x₂ : TypeRef.denote T ρ₂} (hx : HEq x₁ x₂)
    (r₁ : (i : Nat) → Layout → L.Mem → tyAt ρ₁.types i → List L.Word → Prop)
    (r₂ : (i : Nat) → Layout → L.Mem → tyAt ρ₂.types i → List L.Word → Prop)
    (hr : ∀ (i : Nat) (l : Layout) (m : L.Mem) (y₁ : tyAt ρ₁.types i) (y₂ : tyAt ρ₂.types i) (ws : List L.Word),
      HEq y₁ y₂ → (r₁ i l m y₁ ws ↔ r₂ i l m y₂ ws)) :
    (∃ (v : Nat) (hv : v < (TypeRef.variants T).length)
        (fs : HList (Tys.denote ρ₁ ((TypeRef.variants T).getD v []))) (wf : List L.Word),
        Canon T ρ₁ x₁ v hv fs ∧ RepFields ⟨ρ₁.types, ρ₁.consts, r₁⟩ m (vs.getD v []) ((TypeRef.variants T).getD v []) fs wf ∧
        ws = (if tagged then [UInt64.ofNat v] else []) ++ zeros (Layout.sizess (vs.take v)) ++ wf ++
          zeros (Layout.sizess (vs.drop (v + 1)))) ↔
    (∃ (v : Nat) (hv : v < (TypeRef.variants T).length)
        (fs : HList (Tys.denote ρ₂ ((TypeRef.variants T).getD v []))) (wf : List L.Word),
        Canon T ρ₂ x₂ v hv fs ∧ RepFields ⟨ρ₂.types, ρ₂.consts, r₂⟩ m (vs.getD v []) ((TypeRef.variants T).getD v []) fs wf ∧
        ws = (if tagged then [UInt64.ofNat v] else []) ++ zeros (Layout.sizess (vs.take v)) ++ wf ++
          zeros (Layout.sizess (vs.drop (v + 1)))) := by
  subst hρ
  cases hx
  exact exists_congr fun v => exists_congr fun hv => exists_congr fun fs => exists_congr fun wf =>
    and_congr_right fun _ => and_congr_left fun _ =>
      RepFields_agree ρ₁.types ρ₁.consts r₁ r₂ (fun i l m y ws => hr i l m y y ws HEq.rfl) _ _ fs wf m

/-! ## The representation at an instance

The compiler resolves the type variables of an instance by substitution (`subst`); the
representation of a value at the instantiated environment is that of the substituted
descriptor at the base environment (the value is the same, its types at the two
environments being equal, `denote_subst`). -/

section
variable [DecidableEq N] (W : WEnv N) (targs : List (Ty N)) (cargs : List CArg)
  (f : Layout → (t : Ty N) → L.Mem → t.denote W.env → List L.Word → Prop)

/-- `f` is `Rep W` at the layouts of size at most `n` -/
abbrev FBelow (n : Nat) : Prop :=
  ∀ (l : Layout) (t : Ty N) (m : L.Mem) (y : t.denote W.env) (ws : List L.Word), sizeOf l ≤ n →
    (f l t m y ws ↔ Rep W m l t y ws)

/-- The case of a type variable (at any layout) -/
theorem var_subst (l : Layout) (i : Nat) (x : (Ty.var i).denote (W.inst targs cargs f).env)
    (x' : (targs.getD i .unit).denote W.env) (hx : HEq x x') (hf : FBelow W f (sizeOf l)) (m : L.Mem)
    (ws : List L.Word) : Rep (W.inst targs cargs f) m l (.var i) x ws ↔ Rep W m l (targs.getD i .unit) x' ws := by
  rw [Rep_var]
  show repAt f targs i l m x ws ↔ _
  rw [repAt_eq, hf l _ m _ ws (Nat.le_refl _),
    show conv targs i x = x' from eq_of_heq ((conv_heq targs i x).trans hx)]

/-- The statement for a value (with the substituted descriptor as a variable, so that the
cases of the descriptor rewrite it); the descriptor is plain (`Ty.plainB`) -/
def SubstP (l : Layout) (φ : Ty N) : Prop :=
  φ.plain → ∀ (φ' : Ty N), subst targs cargs φ = φ' →
    ∀ (x : φ.denote (W.inst targs cargs f).env) (x' : φ'.denote W.env), HEq x x' →
    FBelow W f (sizeOf l) → ∀ (m : L.Mem) (ws : List L.Word),
    (Rep (W.inst targs cargs f) m l φ x ws ↔ Rep W m l φ' x' ws)

/-- The statement for a tuple -/
def SubstT (ls : List Layout) (tys : List (Ty N)) : Prop :=
  Tys.plainB tys = true → ∀ (tys' : List (Ty N)), substs targs cargs tys = tys' →
    ∀ (x : Tys.denoteTuple (W.inst targs cargs f).env tys) (x' : Tys.denoteTuple W.env tys'),
    HEq x x' → FBelow W f (sizeOf ls) → ∀ (m : L.Mem) (ws : List L.Word),
    (RepTuple (W.inst targs cargs f) m ls tys x ws ↔ RepTuple W m ls tys' x' ws)

/-- The statement for the arguments of an ADT, at the two environments of its fields -/
def SubstA (vs : List (List Layout)) (ts : List (Ty N)) : Prop :=
  Tys.plainB ts = true → FBelow W f (sizeOf vs) → ∀ (ts' : List (Ty N)), substs targs cargs ts = ts' →
    ∀ (i : Nat) (l : Layout) (m : L.Mem) (y₁ : tyAt (Tys.denote (W.inst targs cargs f).env ts) i)
      (y₂ : tyAt (Tys.denote W.env ts') i) (ws : List L.Word), HEq y₁ y₂ →
      (repAt (fun l' t m' y ws' => if _ : sizeOf l' < sizeOf vs then Rep (W.inst targs cargs f) m' l' t y ws' else False)
          ts i l m y₁ ws ↔
        repAt (fun l' t m' y ws' => if _ : sizeOf l' < sizeOf vs then Rep W m' l' t y ws' else False) ts' i l m y₂ ws)

/-- The elements of a container, at the two environments -/
theorem elems_subst (le : Layout) (τ : Ty N) (hτ : τ.plain) (hf : FBelow W f (sizeOf le))
    (ih : SubstP W targs cargs f le τ) (xs : List (τ.denote (W.inst targs cargs f).env))
    (xs' : List ((subst targs cargs τ).denote W.env)) (hx : HEq xs xs') (m : L.Mem) :
    xs.length = xs'.length ∧ ∀ (off : Nat),
    ((∀ (i : Nat) (hi : i < xs.length), Rep (W.inst targs cargs f) m le τ xs[i] (heapWords m (off + i * le.size) le.size)) ↔
      (∀ (i : Nat) (hi : i < xs'.length), Rep W m le (subst targs cargs τ) xs'[i] (heapWords m (off + i * le.size) le.size))) := by
  obtain ⟨hlen, he⟩ := heq_elems (denote_subst W.env targs cargs τ).symm hx
  exact ⟨hlen, fun off => forall_elems_congr
    (fun i y => Rep (W.inst targs cargs f) m le τ y (heapWords m (off + i * le.size) le.size))
    (fun i y => Rep W m le (subst targs cargs τ) y (heapWords m (off + i * le.size) le.size))
    xs xs' hlen fun i hi hi' => ih hτ _ rfl _ _ (he i hi hi') hf m _⟩

/-- The nested shapes (a vector, the closures): stated with the concrete descriptors, so
that the substituted descriptor computes -/
theorem vec_subst (le : Layout) (τ : Ty N) (hf : FBelow W f (sizeOf le)) (ih : SubstP W targs cargs f le τ) :
    SubstP W targs cargs f (.slice le) (.adt (.builtin .vec) [τ] []) := by
  intro hp φ' hφ x x' hx _ m ws
  have hτ : τ.plain := (plains_cons τ [] hp).1
  simp only [subst, substs, List.map] at hφ; subst hφ
  rw [Rep_vec, Rep_vec]
  obtain ⟨hlen, he⟩ := elems_subst W targs cargs f le τ hτ hf ih _ _
    (heq_vec (denote_subst W.env targs cargs τ).symm hx) m
  exact exists_congr fun off => and_congr (by rw [hlen]) (and_congr (by rw [hlen]) (he off))

theorem iter_subst (le : Layout) (τ : Ty N) (hf : FBelow W f (sizeOf le)) (ih : SubstP W targs cargs f le τ) :
    SubstP W targs cargs f (.iter le) (.adt (.builtin .sliceIter) [τ] []) := by
  intro hp φ' hφ x x' hx _ m ws
  have hτ : τ.plain := (plains_cons τ [] hp).1
  simp only [subst, substs, List.map] at hφ; subst hφ
  rw [Rep_iter, Rep_iter]
  obtain ⟨hs, hi⟩ := heq_iter (denote_subst W.env targs cargs τ).symm hx
  obtain ⟨hlen, he⟩ := elems_subst W targs cargs f le τ hτ hf ih _ _ hs m
  exact exists_congr fun off => and_congr (by rw [hlen, hi]) (and_congr (by rw [hlen, hi])
    (and_congr (by rw [hlen]) (he off)))

theorem setter_array_subst (lc : Layout) (α τ : Ty N) (k : CArg) (hτ : τ.plain) (hf : FBelow W f (sizeOf lc))
    (ih : SubstP W targs cargs f lc (.array τ k)) :
    SubstP W targs cargs f (.setter lc) (.arrow α (.array τ k)) := by
  intro _ φ' hφ x x' hx _ m ws
  simp only [subst] at hφ; subst hφ
  rw [Rep_setter_array, Rep_setter_array]
  have hA := (denote_subst W.env targs cargs τ).symm
  have hn : CArg.denote (W.inst targs cargs f).consts k = CArg.denote W.consts (substCArg cargs k) := by
    show CArg.denote _ k = CArg.denote _ (substCArg cargs k); rw [CArg.denote_substCArg]
  constructor
  · rintro ⟨v, i, wv, hfv, hb, hv, rfl⟩
    refine ⟨cast (by rw [hA, hn]) v, i, wv, ?_, ?_, ?_, rfl⟩
    · exact (hx.symm.trans hfv).trans (heq_array_set hA hn (cast_heq _ _).symm i)
    · rw [← (heq_elems hA (heq_array hA hn (cast_heq _ _).symm)).1]; exact hb
    · exact (ih hτ _ rfl v _ (cast_heq _ _).symm hf m wv).mp hv
  · rintro ⟨v', i, wv, hfv, hb, hv, rfl⟩
    refine ⟨cast (by rw [hA, hn]) v', i, wv, ?_, ?_, ?_, rfl⟩
    · exact (hx.trans hfv).trans (heq_array_set hA.symm hn.symm (cast_heq _ _).symm i)
    · rw [← (heq_elems hA.symm (heq_array hA.symm hn.symm (cast_heq _ _).symm)).1]; exact hb
    · exact (ih hτ _ rfl _ v' (cast_heq _ _) hf m wv).mpr hv

theorem setter_slice_subst (lc : Layout) (α τ : Ty N) (hτ : τ.plain) (hf : FBelow W f (sizeOf lc))
    (ih : SubstP W targs cargs f lc (.slice τ)) :
    SubstP W targs cargs f (.setter lc) (.arrow α (.slice τ)) := by
  intro _ φ' hφ x x' hx _ m ws
  simp only [subst] at hφ; subst hφ
  rw [Rep_setter_slice, Rep_setter_slice]
  have hA := (denote_subst W.env targs cargs τ).symm
  constructor
  · rintro ⟨v, i, wv, hfv, hb, hv, rfl⟩
    refine ⟨cast (congrArg Slice hA) v, i, wv, ?_, ?_, ?_, rfl⟩
    · exact (hx.symm.trans hfv).trans (heq_slice_set hA (cast_heq _ _).symm i)
    · rw [← (heq_elems hA (heq_slice hA (cast_heq _ _).symm)).1]; exact hb
    · exact (ih hτ _ rfl v _ (cast_heq _ _).symm hf m wv).mp hv
  · rintro ⟨v', i, wv, hfv, hb, hv, rfl⟩
    refine ⟨cast (congrArg Slice hA).symm v', i, wv, ?_, ?_, ?_, rfl⟩
    · exact (hx.trans hfv).trans (heq_slice_set hA.symm (cast_heq _ _).symm i)
    · rw [← (heq_elems hA.symm (heq_slice hA.symm (cast_heq _ _).symm)).1]; exact hb
    · exact (ih hτ _ rfl _ v' (cast_heq _ _) hf m wv).mpr hv

theorem setter_vec_subst (lc : Layout) (α τ : Ty N) (hτ : τ.plain) (hf : FBelow W f (sizeOf lc))
    (ih : SubstP W targs cargs f lc (.adt (.builtin .vec) [τ] [])) :
    SubstP W targs cargs f (.setter lc) (.arrow α (.adt (.builtin .vec) [τ] [])) := by
  intro _ φ' hφ x x' hx _ m ws
  simp only [subst, substs, List.map] at hφ; subst hφ
  rw [Rep_setter_vec, Rep_setter_vec]
  have hA := (denote_subst W.env targs cargs τ).symm
  have hp : (Ty.adt (.builtin .vec) [τ] []).plain := by
    simp only [Ty.plain, Ty.plainB, Tys.plainB, Bool.and_true]; exact hτ
  constructor
  · rintro ⟨v, i, wv, hfv, hb, hv, rfl⟩
    refine ⟨cast (congrArg alloc.vec.Vec hA) v, i, wv, ?_, ?_, ?_, rfl⟩
    · exact (hx.symm.trans hfv).trans (heq_vec_set hA (cast_heq _ _).symm i)
    · rw [← (heq_elems hA (heq_vec hA (cast_heq _ _).symm)).1]; exact hb
    · exact (ih hp _ rfl v _ (cast_heq _ _).symm hf m wv).mp hv
  · rintro ⟨v', i, wv, hfv, hb, hv, rfl⟩
    refine ⟨cast (congrArg alloc.vec.Vec hA).symm v', i, wv, ?_, ?_, ?_, rfl⟩
    · exact (hx.trans hfv).trans (heq_vec_set hA.symm (cast_heq _ _).symm i)
    · rw [← (heq_elems hA.symm (heq_vec hA.symm (cast_heq _ _).symm)).1]; exact hb
    · exact (ih hp _ rfl _ v' (cast_heq _ _) hf m wv).mpr hv

theorem back_subst (lb : Layout) (α τ : Ty N) (k : CArg) (hτ : τ.plain) (hf : FBelow W f (sizeOf lb))
    (ih : SubstP W targs cargs f lb (.array τ k)) :
    SubstP W targs cargs f (.back lb) (.arrow α (.array τ k)) := by
  intro _ φ' hφ x x' hx _ m ws
  simp only [subst] at hφ; subst hφ
  rw [Rep_back, Rep_back]
  have hA := (denote_subst W.env targs cargs τ).symm
  have hn : CArg.denote (W.inst targs cargs f).consts k = CArg.denote W.consts (substCArg cargs k) := by
    show CArg.denote _ k = CArg.denote _ (substCArg cargs k); rw [CArg.denote_substCArg]
  constructor
  · rintro ⟨a, lo, sub, wa, hfa, hlo, ha, rfl⟩
    refine ⟨cast (by rw [hA, hn]) a, lo, sub, wa, ?_, ?_, ?_, rfl⟩
    · exact (hx.symm.trans hfa).trans (heq_backFn hA hn (cast_heq _ _).symm lo sub)
    · rw [← heq_array_length hA hn (cast_heq _ _).symm]; exact hlo
    · exact (ih hτ _ rfl a _ (cast_heq _ _).symm hf m wa).mp ha
  · rintro ⟨a', lo, sub, wa, hfa, hlo, ha, rfl⟩
    refine ⟨cast (by rw [hA, hn]) a', lo, sub, wa, ?_, ?_, ?_, rfl⟩
    · exact (hx.trans hfa).trans (heq_backFn hA.symm hn.symm (cast_heq _ _).symm lo sub)
    · rw [← heq_array_length hA.symm hn.symm (cast_heq _ _).symm]; exact hlo
    · exact (ih hτ _ rfl _ a' (cast_heq _ _) hf m wa).mpr ha

/-- Close a goal whose hypothesis `h` is a representation at a descriptor of the wrong
shape (possibly with the substitution of the instance applied) -/
macro "shape_absurd" h:ident : tactic =>
  `(tactic| first
    | (simp only [subst, substs, List.map, Rep] at $h:ident; done)
    | (have hh := Rep_slice_adt_shape _ _ _ $h:ident; simp [substs] at hh; done)
    | (have hh := Rep_iter_adt_shape _ _ _ $h:ident; simp [substs] at hh; done)
    | (have hh := Rep_setter_arrow_shape _ _ _ $h:ident; simp [subst, substs] at hh; done)
    | (have hh := Rep_back_arrow_shape _ _ _ $h:ident; simp [subst, substs] at hh; done))

/-- The substitution lemma, by induction on the size of the layouts -/
theorem subst_aux : ∀ (n : Nat),
    (∀ (l : Layout), sizeOf l ≤ n → ∀ (φ : Ty N), SubstP W targs cargs f l φ) ∧
    (∀ (ls : List Layout), sizeOf ls ≤ n → ∀ (tys : List (Ty N)), SubstT W targs cargs f ls tys) ∧
    (∀ (vs : List (List Layout)), sizeOf vs ≤ n → ∀ (ts : List (Ty N)), SubstA W targs cargs f vs ts)
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · intro l hl; cases l <;> simp at hl
    · intro ls hl; cases ls <;> simp at hl
    · intro vs hl; cases vs <;> simp at hl
  | n + 1 => by
    obtain ⟨ihw', iht, iha⟩ := subst_aux n
    refine ⟨?_, ?_, ?_⟩
    · intro l hl φ hplain φ' hφ x x' hx hf m ws
      cases l <;> cases φ <;> simp only [subst] at hφ <;> subst hφ <;>
        (try exact var_subst W targs cargs f _ _ x x' hx hf m ws) <;>
        (try (first
          | (rw [Rep_scalar, Rep_scalar]; have e : x = x' := eq_of_heq hx; subst e; exact Iff.rfl)
          | (rw [Rep_bool, Rep_bool]; have e : x = x' := eq_of_heq hx; subst e; exact Iff.rfl)
          | (rw [Rep_unit, Rep_unit]; have e : x = x' := eq_of_heq hx; subst e; exact Iff.rfl)
          | (rw [Rep_char, Rep_char]; have e : x = x' := eq_of_heq hx; subst e; exact Iff.rfl)
          | (rw [Rep_limbs, Rep_limbs]; have e : x = x' := eq_of_heq hx; subst e; exact Iff.rfl))) <;>
        (try (simp only [Rep]; done))
      -- a tuple
      · rename_i ls tys
        rw [Rep_tuple, Rep_tuple]
        exact iht ls (by have := Layout.tuple.sizeOf_spec ls; omega) tys (plain_tuple tys hplain) _ rfl x x' hx
          (fun l' t m' y ws' h => hf l' t m' y ws' (by have := Layout.tuple.sizeOf_spec ls; omega)) m ws
      -- an ADT: the fields at the environments of the arguments, which agree (`SubstA`)
      · rename_i tagged vs T ts cs
        rw [Rep_adt, Rep_adt]
        refine adt_congr T tagged vs m ws (argEnv_subst W.env targs cargs ts cs).symm hx _ _ ?_
        intro i l m' y₁ y₂ ws' hy
        exact iha vs (by have := Layout.adt.sizeOf_spec tagged vs; omega) ts (plain_adt T ts cs hplain)
          (fun l' t m' y ws' h => hf l' t m' y ws' (by have := Layout.adt.sizeOf_spec tagged vs; omega))
          _ rfl i l m' y₁ y₂ ws' hy
      -- a `ControlFlow`
      · rename_i la lb α β
        obtain ⟨hα, hβ⟩ := plain_cf α β hplain
        cases x with
        | cont a =>
          obtain ⟨a', rfl, ha⟩ := heq_cont (denote_subst W.env targs cargs α).symm
            (denote_subst W.env targs cargs β).symm hx
          rw [Rep_cont, Rep_cont]
          exact exists_congr fun wa => and_congr_left fun _ =>
            ihw' la (by have := Layout.cf.sizeOf_spec la lb; omega) α hα _ rfl a a' ha
              (fun l' t m' y ws' h => hf l' t m' y ws' (by have := Layout.cf.sizeOf_spec la lb; omega)) m wa
        | done b =>
          obtain ⟨b', rfl, hb⟩ := heq_done (denote_subst W.env targs cargs α).symm
            (denote_subst W.env targs cargs β).symm hx
          rw [Rep_done, Rep_done]
          exact exists_congr fun wb => and_congr_left fun _ =>
            ihw' lb (by have := Layout.cf.sizeOf_spec la lb; omega) β hβ _ rfl b b' hb
              (fun l' t m' y ws' h => hf l' t m' y ws' (by have := Layout.cf.sizeOf_spec la lb; omega)) m wb
      -- an array
      · rename_i le k τ c
        rw [Rep_block, Rep_block]
        obtain ⟨hlen, he⟩ := elems_subst W targs cargs f le τ (plain_array τ c hplain)
          (fun l' t m' y ws' h => hf l' t m' y ws' (by have := Layout.block.sizeOf_spec le k; omega))
          (ihw' le (by have := Layout.block.sizeOf_spec le k; omega) τ) _ _
          (heq_array (denote_subst W.env targs cargs τ).symm
            (by show CArg.denote _ c = CArg.denote _ (substCArg cargs c); rw [CArg.denote_substCArg]) hx) m
        exact exists_congr fun off => and_congr_right fun _ => and_congr (by rw [hlen]) (and_congr_right fun _ => he off)
      -- a vector
      · rename_i le T ts cs
        cases T with
        | crate _ => constructor <;> intro h <;> shape_absurd h
        | builtin b =>
          cases b <;> (try (constructor <;> intro h <;> shape_absurd h; done))
          cases ts with
          | nil => constructor <;> intro h <;> shape_absurd h
          | cons τ ts =>
            cases ts with
            | cons _ _ => constructor <;> intro h <;> shape_absurd h
            | nil =>
              cases cs with
              | cons _ _ => constructor <;> intro h <;> shape_absurd h
              | nil =>
                exact vec_subst W targs cargs f le τ
                  (fun l' t m' y ws' h => hf l' t m' y ws' (by have := Layout.slice.sizeOf_spec le; omega))
                  (ihw' le (by have := Layout.slice.sizeOf_spec le; omega) τ) hplain _ rfl x x' hx hf m ws
      -- a slice
      · rename_i le τ
        rw [Rep_slice, Rep_slice]
        obtain ⟨hlen, he⟩ := elems_subst W targs cargs f le τ (plain_slice τ hplain)
          (fun l' t m' y ws' h => hf l' t m' y ws' (by have := Layout.slice.sizeOf_spec le; omega))
          (ihw' le (by have := Layout.slice.sizeOf_spec le; omega) τ) _ _
          (heq_slice (denote_subst W.env targs cargs τ).symm hx) m
        exact exists_congr fun off => and_congr (by rw [hlen]) (and_congr (by rw [hlen]) (he off))
      -- a setter: the container is explicit (`plain`)
      · rename_i lc α β
        have ihc := ihw' lc (by have := Layout.setter.sizeOf_spec lc; omega)
        have hfc : FBelow W f (sizeOf lc) :=
          fun l' t m' y ws' h => hf l' t m' y ws' (by have := Layout.setter.sizeOf_spec lc; omega)
        obtain ⟨-, hβ⟩ := plain_arrow α β hplain
        rcases hβ with ⟨τ, k, rfl, hτ⟩ | ⟨τ, rfl, hτ⟩ | ⟨τ, rfl, hτ⟩
        · exact setter_array_subst W targs cargs f lc α τ k hτ hfc (ihc _) hplain _ rfl x x' hx hf m ws
        · exact setter_slice_subst W targs cargs f lc α τ hτ hfc (ihc _) hplain _ rfl x x' hx hf m ws
        · exact setter_vec_subst W targs cargs f lc α τ hτ hfc (ihc _) hplain _ rfl x x' hx hf m ws
      -- the backward function of a borrow as a slice
      · rename_i lb α β
        have ihb := ihw' lb (by have := Layout.back.sizeOf_spec lb; omega)
        have hfb : FBelow W f (sizeOf lb) :=
          fun l' t m' y ws' h => hf l' t m' y ws' (by have := Layout.back.sizeOf_spec lb; omega)
        obtain ⟨-, hβ⟩ := plain_arrow α β hplain
        rcases hβ with ⟨τ, k, rfl, hτ⟩ | ⟨τ, rfl, hτ⟩ | ⟨τ, rfl, hτ⟩
        · exact back_subst W targs cargs f lb α τ k hτ hfb (ihb _) hplain _ rfl x x' hx hf m ws
        · constructor <;> intro h <;> shape_absurd h
        · constructor <;> intro h <;> shape_absurd h
      -- a slice iterator
      · rename_i le T ts cs
        cases T with
        | crate _ => constructor <;> intro h <;> shape_absurd h
        | builtin b =>
          cases b <;> (try (constructor <;> intro h <;> shape_absurd h; done))
          cases ts with
          | nil => constructor <;> intro h <;> shape_absurd h
          | cons τ ts =>
            cases ts with
            | cons _ _ => constructor <;> intro h <;> shape_absurd h
            | nil =>
              cases cs with
              | cons _ _ => constructor <;> intro h <;> shape_absurd h
              | nil =>
                exact iter_subst W targs cargs f le τ
                  (fun l' t m' y ws' h => hf l' t m' y ws' (by have := Layout.iter.sizeOf_spec le; omega))
                  (ihw' le (by have := Layout.iter.sizeOf_spec le; omega) τ) hplain _ rfl x x' hx hf m ws
    · intro ls hls tys hplain tys' htys x x' hx hf m ws
      cases ls with
      | nil =>
        cases tys with
        | nil => simp only [substs] at htys; subst htys; simp only [RepTuple_nil]
        | cons _ _ => simp only [substs] at htys; subst htys; simp only [RepTuple]
      | cons l ls =>
        cases tys with
        | nil => simp only [substs] at htys; subst htys; simp only [RepTuple]
        | cons τ tys =>
          obtain ⟨hτ, htys'⟩ := plains_cons τ tys hplain
          cases tys with
          | nil =>
            simp only [substs] at htys; subst htys
            cases ls with
            | nil =>
              rw [RepTuple_one, RepTuple_one]
              exact ihw' l (by have := List.cons.sizeOf_spec l ([] : List Layout); omega) τ hτ _ rfl x x' hx
                (fun l' t m' y ws' h => hf l' t m' y ws' (by have := List.cons.sizeOf_spec l ([] : List Layout); omega)) m ws
            | cons _ _ => simp only [RepTuple]
          | cons τ' tys =>
            simp only [substs] at htys; subst htys
            rw [RepTuple_cons, RepTuple_cons]
            exact exists_congr fun w₁ => exists_congr fun w₂ => and_congr
              (ihw' l (by have := List.cons.sizeOf_spec l ls; omega) τ hτ _ rfl x.1 x'.1
                (heq_fst (denote_subst W.env targs cargs τ).symm
                  (denoteTuple_subst W.env targs cargs (τ' :: tys)).symm hx)
                (fun l' t m' y ws' h => hf l' t m' y ws' (by have := List.cons.sizeOf_spec l ls; omega)) m w₁)
              (and_congr_left fun _ => iht ls (by have := List.cons.sizeOf_spec l ls; omega) (τ' :: tys) htys'
                (subst targs cargs τ' :: substs targs cargs tys) rfl x.2 x'.2
                (heq_snd (denote_subst W.env targs cargs τ).symm
                  (denoteTuple_subst W.env targs cargs (τ' :: tys)).symm hx)
                (fun l' t m' y ws' h => hf l' t m' y ws' (by have := List.cons.sizeOf_spec l ls; omega)) m w₂)
    · intro vs hvs ts hplain hf ts' hts i l m y₁ y₂ ws hy
      induction ts generalizing i ts' with
      | nil =>
        simp only [substs] at hts; subst hts
        show (if _ : sizeOf l < sizeOf vs then Rep (W.inst targs cargs f) m l .unit y₁ ws else False) ↔
          (if _ : sizeOf l < sizeOf vs then Rep W m l .unit y₂ ws else False)
        split
        · exact ihw' l (by omega) .unit rfl _ rfl y₁ y₂ hy (fun l' t m' y ws' h => hf l' t m' y ws' (by omega)) m ws
        · exact Iff.rfl
      | cons t ts ih =>
        obtain ⟨ht, hts'⟩ := plains_cons t ts hplain
        simp only [substs] at hts; subst hts
        cases i with
        | zero =>
          show (if _ : sizeOf l < sizeOf vs then Rep (W.inst targs cargs f) m l t y₁ ws else False) ↔
            (if _ : sizeOf l < sizeOf vs then Rep W m l (subst targs cargs t) y₂ ws else False)
          split
          · exact ihw' l (by omega) t ht _ rfl y₁ y₂ hy (fun l' t m' y ws' h => hf l' t m' y ws' (by omega)) m ws
          · exact Iff.rfl
        | succ i =>
          simp only [repAt]
          exact ih hts' _ rfl i y₁ y₂ hy

/-- The representation at the instance is that of the substituted descriptor at the base -/
theorem Rep_subst (l : Layout) (φ : Ty N) (hφ : φ.plain) (x : φ.denote (W.inst targs cargs f).env)
    (x' : (subst targs cargs φ).denote W.env) (hx : HEq x x') (hf : FBelow W f (sizeOf l)) (m : L.Mem)
    (ws : List L.Word) : Rep (W.inst targs cargs f) m l φ x ws ↔ Rep W m l (subst targs cargs φ) x' ws :=
  (subst_aux W targs cargs f (sizeOf l)).1 l (Nat.le_refl _) φ hφ _ rfl x x' hx hf m ws

end
/-! ## Layouts

The layouts the compiler computes (`layoutF`) are stable under more fuel, and determine
the lengths of the words. -/

theorem mapE_ok_cons {α β : Type} (f : α → E β) (x : α) (xs : List α) (ys : List β)
    (h : mapE f (x :: xs) = .ok ys) : ∃ y ys', ys = y :: ys' ∧ f x = .ok y ∧ mapE f xs = .ok ys' := by
  simp only [mapE, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h
  · cases h
  · rename_i y hy
    split at h
    · cases h
    · rename_i ys' hys
      cases h
      exact ⟨y, ys', rfl, hy, hys⟩

theorem mapE_ok_nil {α β : Type} (f : α → E β) (ys : List β) (h : mapE f [] = .ok ys) : ys = [] := by
  simp only [mapE, Pure.pure, Except.pure] at h
  cases h; rfl

theorem mapE_mono {α β : Type} (f g : α → E β) (hfg : ∀ x y, f x = .ok y → g x = .ok y) :
    ∀ (xs : List α) (ys : List β), mapE f xs = .ok ys → mapE g xs = .ok ys
  | [], ys, h => by rw [mapE_ok_nil f ys h]; rfl
  | x :: xs, ys, h => by
    obtain ⟨y, ys', rfl, hy, hys⟩ := mapE_ok_cons f x xs ys h
    simp only [mapE, Bind.bind, Except.bind, hfg x y hy, mapE_mono f g hfg xs ys' hys, Pure.pure, Except.pure]

theorem mapE_length {α β : Type} (f : α → E β) :
    ∀ (xs : List α) (ys : List β), mapE f xs = .ok ys → ys.length = xs.length
  | [], ys, h => by rw [mapE_ok_nil f ys h]; rfl
  | x :: xs, ys, h => by
    obtain ⟨y, ys', rfl, _, hys⟩ := mapE_ok_cons f x xs ys h
    simp only [List.length_cons, mapE_length f xs ys' hys]


section
variable [Repr N] [DecidableEq N]

/-! ### The inversion of the layouts -/

/-- The layout of a scalar: a word, or two limbs for the 128-bit scalars -/
theorem layoutAt_scalar' (p : Ty N → E Layout) (ty : ScalarTy) (l : Layout)
    (h : layoutAt p (.scalar ty) = .ok l) :
    (l = .word ∧ bitsOf ty < 128) ∨ (l = .limbs 2 ∧ bitsOf ty = 128) := by
  cases ty with
  | u ty => cases ty <;> simp_all [layoutAt, bitsOf, Pure.pure, Except.pure]
  | i ty => cases ty <;> simp_all [layoutAt, bitsOf, Pure.pure, Except.pure]

theorem layoutAt_scalar (p : Ty N → E Layout) (ty : ScalarTy) (l : Layout)
    (h : layoutAt p (.scalar ty) = .ok l) (hb : bitsOf ty < 128) : l = .word ∧ bitsOf ty < 128 := by
  rcases layoutAt_scalar' p ty l h with h' | ⟨-, h'⟩
  · exact h'
  · omega

theorem layoutAt_scalar_wide (p : Ty N → E Layout) (ty : ScalarTy) (hb : 128 ≤ bitsOf ty) :
    layoutAt p (.scalar ty) = .ok (.limbs 2) := by
  cases ty with
  | u ty => cases ty <;> simp_all [layoutAt, bitsOf, Pure.pure, Except.pure]
  | i ty => cases ty <;> simp_all [layoutAt, bitsOf, Pure.pure, Except.pure]

theorem layoutAt_scalar_ok (p : Ty N → E Layout) (ty : ScalarTy) (h : bitsOf ty < 128) :
    layoutAt p (.scalar ty) = .ok .word := by
  cases ty with
  | u ty => cases ty <;> simp_all [layoutAt, bitsOf, Pure.pure, Except.pure]
  | i ty => cases ty <;> simp_all [layoutAt, bitsOf, Pure.pure, Except.pure]

theorem layoutAt_bool (p : Ty N → E Layout) (l : Layout) (h : layoutAt p .bool = .ok l) : l = .word := by
  simp only [layoutAt, Pure.pure, Except.pure] at h; cases h; rfl
theorem layoutAt_unit (p : Ty N → E Layout) (l : Layout) (h : layoutAt p .unit = .ok l) : l = .word := by
  simp only [layoutAt, Pure.pure, Except.pure] at h; cases h; rfl
theorem layoutAt_char (p : Ty N → E Layout) (l : Layout) (h : layoutAt p .char = .ok l) : l = .word := by
  simp only [layoutAt, Pure.pure, Except.pure] at h; cases h; rfl

theorem layoutAt_tuple (p : Ty N → E Layout) (tys : List (Ty N)) (l : Layout)
    (h : layoutAt p (.tuple tys) = .ok l) : ∃ ls, l = .tuple ls ∧ layoutsAt p tys = .ok ls := by
  simp only [layoutAt, Bind.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i ls hls; simp only [Pure.pure, Except.pure] at h; cases h; exact ⟨ls, rfl, hls⟩

theorem layoutAt_cf (p : Ty N → E Layout) (a b : Ty N) (l : Layout)
    (h : layoutAt p (.controlFlow a b) = .ok l) :
    ∃ la lb, l = .cf la lb ∧ layoutAt p a = .ok la ∧ layoutAt p b = .ok lb := by
  simp only [layoutAt, Bind.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i la hla
    split at h
    · cases h
    · rename_i lb hlb; simp only [Pure.pure, Except.pure] at h; cases h; exact ⟨la, lb, rfl, hla, hlb⟩

theorem layoutAt_result (p : Ty N → E Layout) (τ : Ty N) (l : Layout)
    (h : layoutAt p (.result τ) = .ok l) : False := by cases h

theorem layoutAt_var (p : Ty N → E Layout) (i : Nat) (l : Layout) (h : layoutAt p (.var i) = .ok l) :
    False := by cases h

theorem layoutAt_str (p : Ty N → E Layout) (l : Layout) (h : layoutAt p .str = .ok l) : False := by cases h

theorem layoutAt_array (p : Ty N → E Layout) (τ : Ty N) (k : CArg) (l : Layout)
    (h : layoutAt p (.array τ k) = .ok l) :
    ∃ n hn le, k = .lit n hn ∧ layoutAt p τ = .ok le ∧ blockFits n le.size = true ∧ l = .block le n := by
  cases k with
  | var _ => cases h
  | lit n hn =>
    simp only [layoutAt, Bind.bind, Except.bind] at h
    split at h
    · cases h
    · rename_i le hle
      split at h
      · simp only [Pure.pure, Except.pure] at h; cases h; exact ⟨n, hn, le, rfl, hle, by assumption, rfl⟩
      · cases h

theorem layoutAt_array_ok (p : Ty N → E Layout) (τ : Ty N) (n : Nat) (hn : n ≤ UScalar.cMax .Usize)
    (le : Layout) (hle : layoutAt p τ = .ok le) (hfit : blockFits n le.size = true) :
    layoutAt p (.array τ (.lit n hn)) = .ok (.block le n) := by
  simp only [layoutAt, Bind.bind, Except.bind, hle, hfit, ↓reduceIte]; rfl

theorem layoutAt_slice (p : Ty N → E Layout) (τ : Ty N) (l : Layout) (h : layoutAt p (.slice τ) = .ok l) :
    ∃ le, layoutAt p τ = .ok le ∧ l = .slice le := by
  simp only [layoutAt, Bind.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i le hle; simp only [Pure.pure, Except.pure] at h; cases h; exact ⟨le, hle, rfl⟩

theorem layoutAt_slice_ok (p : Ty N → E Layout) (τ : Ty N) (le : Layout) (hle : layoutAt p τ = .ok le) :
    layoutAt p (.slice τ) = .ok (.slice le) := by
  simp only [layoutAt, Bind.bind, Except.bind, hle]; rfl

/-- The layout of an ADT: a vector (two words), or a representable type with plain fields -/
theorem layoutAt_adt (p : Ty N → E Layout) (T : TypeRef N) (targs : List (Ty N)) (cargs : List CArg)
    (l : Layout) (h : layoutAt p (.adt T targs cargs) = .ok l) :
    (∃ τ le, T = .builtin .vec ∧ targs = [τ] ∧ cargs = [] ∧ layoutAt p τ = .ok le ∧ l = .slice le) ∨
    (∃ τ le, T = .builtin .sliceIter ∧ targs = [τ] ∧ cargs = [] ∧ layoutAt p τ = .ok le ∧ l = .iter le) ∨
    (T ≠ .builtin .vec ∧ T.representable = true ∧ (TypeRef.variants T).all Tys.plainB = true ∧
      Tys.plainB targs = true ∧
      ∃ vs, l = .adt ((TypeRef.variants T).length > 1) vs ∧
        mapE (fun fs => mapE (fun φ => p (subst targs cargs φ)) fs) (TypeRef.variants T) = .ok vs) := by
  simp only [layoutAt] at h
  by_cases hv : T = .builtin .vec
  · subst hv
    simp only [↓reduceIte] at h
    match targs, cargs, h with
    | [τ], [], h =>
      simp only [layoutVec, Bind.bind, Except.bind] at h
      split at h
      · cases h
      · rename_i le hle; simp only [Pure.pure, Except.pure] at h; cases h
        exact Or.inl ⟨τ, le, rfl, rfl, rfl, hle, rfl⟩
    | [], _, h => simp only [layoutVec] at h; cases h
    | _ :: _ :: _, _, h => simp only [layoutVec] at h; cases h
    | [_], _ :: _, h => simp only [layoutVec] at h; cases h
  · rw [if_neg hv] at h
    by_cases hi : T = .builtin .sliceIter
    · subst hi
      simp only [↓reduceIte] at h
      match targs, cargs, h with
      | [τ], [], h =>
        simp only [layoutIter, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i le hle; simp only [Pure.pure, Except.pure] at h; cases h
          exact Or.inr (Or.inl ⟨τ, le, rfl, rfl, rfl, hle, rfl⟩)
      | [], _, h => simp only [layoutIter] at h; cases h
      | _ :: _ :: _, _, h => simp only [layoutIter] at h; cases h
      | [_], _ :: _, h => simp only [layoutIter] at h; cases h
    rw [if_neg hi] at h
    split at h
    · cases h
    · rename_i hrep
      split at h
      · cases h
      · rename_i hpl
        split at h
        · cases h
        · rename_i hpt
          split at h
          · cases h
          simp only [Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i vs hvs
            simp only [Pure.pure, Except.pure] at h
            cases h
            exact Or.inr (Or.inr ⟨hv, by simpa using hrep, by simpa using hpl, by simpa using hpt, vs, rfl, hvs⟩)

/-- The variants of a laid out ADT are fewer than the words (its tag is a word) -/
theorem layoutAt_adt_len (p : Ty N → E Layout) (T : TypeRef N) (targs : List (Ty N)) (cargs : List CArg)
    (tagged : Bool) (vs : List (List Layout)) (h : layoutAt p (.adt T targs cargs) = .ok (.adt tagged vs)) :
    (TypeRef.variants T).length < 2 ^ 64 := by
  simp only [layoutAt] at h
  split at h
  · rename_i hv; subst hv
    match targs, cargs, h with
    | [τ], [], h => simp only [layoutVec, Bind.bind, Except.bind] at h; split at h <;> cases h
    | [], _, h => simp only [layoutVec] at h; cases h
    | _ :: _ :: _, _, h => simp only [layoutVec] at h; cases h
    | [_], _ :: _, h => simp only [layoutVec] at h; cases h
  split at h
  · rename_i hi; subst hi
    match targs, cargs, h with
    | [τ], [], h => simp only [layoutIter, Bind.bind, Except.bind] at h; split at h <;> cases h
    | [], _, h => simp only [layoutIter] at h; cases h
    | _ :: _ :: _, _, h => simp only [layoutIter] at h; cases h
    | [_], _ :: _, h => simp only [layoutIter] at h; cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i hlen; exact Nat.lt_of_not_le hlen

theorem layoutAt_vec_ok (p : Ty N → E Layout) (τ : Ty N) (le : Layout) (hle : layoutAt p τ = .ok le) :
    layoutAt p (.adt (.builtin .vec) [τ] []) = .ok (.slice le) := by
  simp only [layoutAt, ↓reduceIte, layoutVec, Bind.bind, Except.bind, hle]; rfl

theorem layoutAt_iter_ok (p : Ty N → E Layout) (τ : Ty N) (le : Layout) (hle : layoutAt p τ = .ok le) :
    layoutAt p (.adt (.builtin .sliceIter) [τ] []) = .ok (.iter le) := by
  simp only [layoutAt, reduceCtorEq, ↓reduceIte, layoutIter, Bind.bind, Except.bind, hle]; rfl

theorem layoutAt_adt_ok (p : Ty N → E Layout) (T : TypeRef N) (targs : List (Ty N)) (cargs : List CArg)
    (hv : T ≠ .builtin .vec) (hrep : T.representable = true) (hpl : (TypeRef.variants T).all Tys.plainB = true)
    (hpt : Tys.plainB targs = true) (hlen : (TypeRef.variants T).length < 2 ^ 64) (vs : List (List Layout))
    (hvs : mapE (fun fs => mapE (fun φ => p (subst targs cargs φ)) fs) (TypeRef.variants T) = .ok vs) :
    layoutAt p (.adt T targs cargs) = .ok (.adt ((TypeRef.variants T).length > 1) vs) := by
  have hi : T ≠ .builtin .sliceIter := by rintro rfl; cases hrep
  have hlen' : ¬ (TypeRef.variants T).length ≥ 2 ^ 64 := Nat.not_le_of_lt hlen
  simp only [layoutAt, hv, hi, ↓reduceIte, hrep, hpl, hpt, hlen', Bool.not_true, Bind.bind, Except.bind, hvs]; rfl

/-- The layouts of the closures (`IR.MutIndex`): the setter at an index of an array, a
slice or a vector, or the array from the slice borrowed from it -/
theorem layoutAt_arrow (p : Ty N → E Layout) (a b : Ty N) (l : Layout) (h : layoutAt p (.arrow a b) = .ok l) :
    (∃ τ n hn le, b = .array τ (.lit n hn) ∧ layoutAt p τ = .ok le ∧ blockFits n le.size = true ∧
      ((Ty.beq a τ = true ∧ l = .setter (.block le n)) ∨
        (Ty.beq a τ = false ∧ Ty.beq a (.slice τ) = true ∧ l = .back (.block le n)))) ∨
    (∃ τ le, b = .slice τ ∧ Ty.beq a τ = true ∧ layoutAt p τ = .ok le ∧ l = .setter (.slice le)) ∨
    (∃ τ le, b = .adt (.builtin .vec) [τ] [] ∧ Ty.beq a τ = true ∧ layoutAt p τ = .ok le ∧
      l = .setter (.slice le)) := by
  cases b <;> (try (simp only [layoutAt] at h; cases h; done))
  · rename_i T ts cs
    cases T with
    | crate _ => simp only [layoutAt] at h; cases h
    | builtin bt =>
      cases bt <;> (try (simp only [layoutAt] at h; cases h; done))
      cases ts with
      | nil => simp only [layoutAt] at h; cases h
      | cons τ ts =>
        cases ts with
        | cons _ _ => simp only [layoutAt] at h; cases h
        | nil =>
          cases cs with
          | cons _ _ => simp only [layoutAt] at h; cases h
          | nil =>
            simp only [layoutAt] at h
            split at h
            · cases h
            · rename_i hbeq
              simp only [Bind.bind, Except.bind] at h
              split at h
              · cases h
              · rename_i le hle; simp only [Pure.pure, Except.pure] at h; cases h
                exact Or.inr (Or.inr ⟨τ, le, rfl, by simpa using hbeq, hle, rfl⟩)
  · rename_i τ k
    cases k with
    | var _ => simp only [layoutAt] at h; cases h
    | lit n hn =>
      simp only [layoutAt, Bind.bind, Except.bind] at h
      split at h
      · cases h
      · rename_i le hle
        split at h
        · cases h
        · rename_i hfit
          split at h
          · rename_i hbeq; simp only [Pure.pure, Except.pure] at h; cases h
            exact Or.inl ⟨τ, n, hn, le, rfl, hle, by simpa using hfit, Or.inl ⟨hbeq, rfl⟩⟩
          · rename_i hbeq
            split at h
            · rename_i hbeq'; simp only [Pure.pure, Except.pure] at h; cases h
              exact Or.inl ⟨τ, n, hn, le, rfl, hle, by simpa using hfit,
                Or.inr ⟨by simpa using hbeq, hbeq', rfl⟩⟩
            · cases h
  · rename_i τ
    simp only [layoutAt] at h
    split at h
    · cases h
    · rename_i hbeq
      simp only [Bind.bind, Except.bind] at h
      split at h
      · cases h
      · rename_i le hle; simp only [Pure.pure, Except.pure] at h; cases h
        exact Or.inr (Or.inl ⟨τ, le, rfl, by simpa using hbeq, hle, rfl⟩)

theorem layoutAt_setter_array_ok (p : Ty N → E Layout) (a τ : Ty N) (n : Nat) (hn : n ≤ UScalar.cMax .Usize)
    (le : Layout) (hle : layoutAt p τ = .ok le) (hfit : blockFits n le.size = true) (hbeq : Ty.beq a τ = true) :
    layoutAt p (.arrow a (.array τ (.lit n hn))) = .ok (.setter (.block le n)) := by
  simp only [layoutAt, Bind.bind, Except.bind, hle, hfit, hbeq, Bool.not_true, ↓reduceIte]; rfl

theorem layoutAt_back_ok (p : Ty N → E Layout) (a τ : Ty N) (n : Nat) (hn : n ≤ UScalar.cMax .Usize)
    (le : Layout) (hle : layoutAt p τ = .ok le) (hfit : blockFits n le.size = true) (hbeq : Ty.beq a τ = false)
    (hbeq' : Ty.beq a (.slice τ) = true) :
    layoutAt p (.arrow a (.array τ (.lit n hn))) = .ok (.back (.block le n)) := by
  simp only [layoutAt, Bind.bind, Except.bind, hle, hfit, hbeq, hbeq', Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]; rfl

theorem layoutAt_setter_slice_ok (p : Ty N → E Layout) (a τ : Ty N) (le : Layout) (hle : layoutAt p τ = .ok le)
    (hbeq : Ty.beq a τ = true) : layoutAt p (.arrow a (.slice τ)) = .ok (.setter (.slice le)) := by
  simp only [layoutAt, Bind.bind, Except.bind, hle, hbeq, Bool.not_true, ↓reduceIte]; rfl

theorem layoutAt_setter_vec_ok (p : Ty N → E Layout) (a τ : Ty N) (le : Layout) (hle : layoutAt p τ = .ok le)
    (hbeq : Ty.beq a τ = true) :
    layoutAt p (.arrow a (.adt (.builtin .vec) [τ] [])) = .ok (.setter (.slice le)) := by
  simp only [layoutAt, Bind.bind, Except.bind, hle, hbeq, Bool.not_true, ↓reduceIte]; rfl

theorem layoutsAt_cons (p : Ty N → E Layout) (τ : Ty N) (tys : List (Ty N)) (ls : List Layout)
    (h : layoutsAt p (τ :: tys) = .ok ls) :
    ∃ l ls', ls = l :: ls' ∧ layoutAt p τ = .ok l ∧ layoutsAt p tys = .ok ls' := by
  simp only [layoutsAt, Bind.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i l hl
    split at h
    · cases h
    · rename_i ls' hls; simp only [Pure.pure, Except.pure] at h; cases h; exact ⟨l, ls', rfl, hl, hls⟩

theorem layoutsAt_nil (p : Ty N → E Layout) (ls : List Layout) (h : layoutsAt p [] = .ok ls) : ls = [] := by
  simp only [layoutsAt, Pure.pure, Except.pure] at h; cases h; rfl

/-! ### Monotonicity in the fuel -/

mutual
  theorem layoutAt_mono (p q : Ty N → E Layout) (hpq : ∀ t l, p t = .ok l → q t = .ok l) :
      ∀ (t : Ty N) (l : Layout), layoutAt p t = .ok l → layoutAt q t = .ok l
    | .scalar ty, l, h => by cases ty <;> rename_i t <;> cases t <;> exact h
    | .bool, l, h => h
    | .unit, l, h => h
    | .char, l, h => h
    | .tuple tys, l, h => by
      obtain ⟨ls, rfl, hls⟩ := layoutAt_tuple p tys l h
      simp only [layoutAt, Bind.bind, Except.bind, layoutsAt_mono p q hpq tys ls hls]; rfl
    | .controlFlow a b, l, h => by
      obtain ⟨la, lb, rfl, ha, hb⟩ := layoutAt_cf p a b l h
      simp only [layoutAt, Bind.bind, Except.bind, layoutAt_mono p q hpq a la ha, layoutAt_mono p q hpq b lb hb]; rfl
    | .result _, _, h => by cases h
    | .adt T targs cargs, l, h => by
      rcases layoutAt_adt p T targs cargs l h with ⟨τ, le, rfl, rfl, rfl, hle, rfl⟩ | ⟨τ, le, rfl, rfl, rfl, hle, rfl⟩ |
        ⟨hv, hrep, hpl, hpt, vs, rfl, hvs⟩
      · exact layoutAt_vec_ok q τ le (layoutAt_mono p q hpq τ le hle)
      · exact layoutAt_iter_ok q τ le (layoutAt_mono p q hpq τ le hle)
      · exact layoutAt_adt_ok q T targs cargs hv hrep hpl hpt (layoutAt_adt_len p T targs cargs _ vs h) vs
          (mapE_mono _ _ (fun fs ls hls => mapE_mono _ _ (fun φ l' => hpq _ l') fs ls hls) _ vs hvs)
    | .var _, _, h => by cases h
    | .array τ k, l, h => by
      obtain ⟨n, hn, le, rfl, hle, hfit, rfl⟩ := layoutAt_array p τ k l h
      exact layoutAt_array_ok q τ n hn le (layoutAt_mono p q hpq τ le hle) hfit
    | .slice τ, l, h => by
      obtain ⟨le, hle, rfl⟩ := layoutAt_slice p τ l h
      exact layoutAt_slice_ok q τ le (layoutAt_mono p q hpq τ le hle)
    | .str, _, h => by cases h
    | .arrow a b, l, h => by
      rcases layoutAt_arrow p a b l h with ⟨τ, n, hn, le, rfl, hle, hfit, ⟨hbeq, rfl⟩ | ⟨hbeq, hbeq', rfl⟩⟩ |
        ⟨τ, le, rfl, hbeq, hle, rfl⟩ | ⟨τ, le, rfl, hbeq, hle, rfl⟩
      · exact layoutAt_setter_array_ok q a τ n hn le (layoutAt_mono p q hpq τ le hle) hfit hbeq
      · exact layoutAt_back_ok q a τ n hn le (layoutAt_mono p q hpq τ le hle) hfit hbeq hbeq'
      · exact layoutAt_setter_slice_ok q a τ le (layoutAt_mono p q hpq τ le hle) hbeq
      · exact layoutAt_setter_vec_ok q a τ le (layoutAt_mono p q hpq τ le hle) hbeq
  termination_by t => sizeOf t

  theorem layoutsAt_mono (p q : Ty N → E Layout) (hpq : ∀ t l, p t = .ok l → q t = .ok l) :
      ∀ (tys : List (Ty N)) (ls : List Layout), layoutsAt p tys = .ok ls → layoutsAt q tys = .ok ls
    | [], ls, h => h
    | τ :: tys, ls, h => by
      obtain ⟨l, ls', rfl, hl, hls⟩ := layoutsAt_cons p τ tys ls h
      simp only [layoutsAt, Bind.bind, Except.bind, layoutAt_mono p q hpq τ l hl, layoutsAt_mono p q hpq tys ls' hls]
      rfl
  termination_by tys => sizeOf tys
end

theorem layoutF_mono : ∀ (n : Nat) (t : Ty N) (l : Layout), layoutF n t = .ok l → layoutF (n + 1) t = .ok l
  | 0, _, _, h => by cases h
  | n + 1, t, l, h => layoutAt_mono _ _ (layoutF_mono n) t l h

theorem layoutF_le (n m : Nat) (hnm : n ≤ m) (t : Ty N) (l : Layout) (h : layoutF n t = .ok l) :
    layoutF m t = .ok l := by
  induction m with
  | zero => cases Nat.le_zero.mp hnm; exact h
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hnm with hlt | rfl
    · exact layoutF_mono m t l (ih (Nat.le_of_lt_succ hlt))
    · exact h

/-- `layoutF` at a positive fuel is `layoutAt` -/
theorem layoutF_succ (n : Nat) (t : Ty N) : layoutF (n + 1) t = layoutAt (layoutF n) t := rfl

theorem mapE_ok_getElem {α β : Type} (f : α → E β) :
    ∀ (xs : List α) (ys : List β), mapE f xs = .ok ys →
      ∀ (k : Nat) (hk : k < xs.length) (hk' : k < ys.length), f xs[k] = .ok ys[k]
  | [], _, _, _, hk, _ => by simp at hk
  | x :: xs, ys, h, k, hk, hk' => by
    obtain ⟨y, ys', rfl, hy, hys⟩ := mapE_ok_cons f x xs ys h
    cases k with
    | zero => exact hy
    | succ k => exact mapE_ok_getElem f xs ys' hys k (by simpa using hk) (by simpa using hk')

theorem layoutsAt_length (p : Ty N → E Layout) :
    ∀ (tys : List (Ty N)) (ls : List Layout), layoutsAt p tys = .ok ls → ls.length = tys.length
  | [], ls, h => by rw [layoutsAt_nil p ls h]; rfl
  | τ :: tys, ls, h => by
    obtain ⟨l, ls', rfl, _, hls⟩ := layoutsAt_cons p τ tys ls h
    simp [layoutsAt_length p tys ls' hls]

end

/-! ## The lengths of the words

The words of a value have as many entries as the layout the compiler computed for its
type has slots. -/

section
variable [Repr N] [DecidableEq N]

theorem sizess_split : ∀ (vs : List (List Layout)) (v : Nat) (hv : v < vs.length),
    Layout.sizess (vs.take v) + Layout.sizes vs[v] + Layout.sizess (vs.drop (v + 1)) = Layout.sizess vs
  | [], _, h => by simp at h
  | l :: vs, 0, _ => by simp [Layout.sizess]
  | l :: vs, v + 1, h => by
    simp only [List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ, Layout.sizess]
    have := sizess_split vs v (by simpa using h)
    omega

theorem getD_mem_of_lt {α : Type} (xs : List α) (d : α) (i : Nat) (h : i < xs.length) : xs.getD i d ∈ xs := by
  rw [List.getD_eq_getElem xs d h]; exact List.getElem_mem h

/-- The lengths, by induction on the size of the layout; the fields of an ADT are at the
instance of the environment, and their representation is that of the substituted (closed)
descriptors at the environment (`Rep_subst`, the fields being plain) -/
theorem length_aux : ∀ (n : Nat),
    (∀ (W : WEnv N) (l : Layout), sizeOf l ≤ n → ∀ (φ : Ty N) (x : φ.denote W.env) (ws : List L.Word)
      (m : L.Mem) (k : Nat), layoutF k φ = .ok l → Rep W m l φ x ws → ws.length = l.size) ∧
    (∀ (W : WEnv N) (ls : List Layout), sizeOf ls ≤ n → ∀ (tys : List (Ty N))
      (x : Tys.denoteTuple W.env tys) (ws : List L.Word) (m : L.Mem) (k : Nat),
      layoutsAt (layoutF k) tys = .ok ls → RepTuple W m ls tys x ws → ws.length = Layout.sizes ls) ∧
    (∀ (W : WEnv N) (targs : List (Ty N)) (cargs : List CArg)
      (f : Layout → (t : Ty N) → L.Mem → t.denote W.env → List L.Word → Prop) (ls : List Layout),
      sizeOf ls ≤ n → FBelow W f (sizeOf ls) →
      ∀ (Δ : List (Ty N)), Tys.plainB Δ = true →
      ∀ (xs : HList (Tys.denote (W.inst targs cargs f).env Δ)) (ws : List L.Word) (m : L.Mem) (k : Nat),
        mapE (fun φ => layoutF k (subst targs cargs φ)) Δ = .ok ls →
        RepFields (W.inst targs cargs f) m ls Δ xs ws → ws.length = Layout.sizes ls)
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · intro W l hl; cases l <;> simp at hl
    · intro W ls hl; cases ls <;> simp at hl
    · intro W targs cargs f ls hl; cases ls <;> simp at hl
  | n + 1 => by
    obtain ⟨ihw, iht, ihf⟩ := length_aux n
    refine ⟨?_, ?_, ?_⟩
    · intro W l hl φ x ws m k h hr
      cases k with
      | zero => cases h
      | succ k =>
        rw [layoutF_succ] at h
        cases φ with
        | var i => exact (layoutAt_var _ i l h).elim
        | scalar ty =>
          rcases layoutAt_scalar' _ ty l h with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · rw [Rep_scalar] at hr; subst hr; rfl
          · rw [Rep_limbs] at hr; subst hr; simp [Layout.size]
        | bool => obtain rfl := layoutAt_bool _ l h; rw [Rep_bool] at hr; subst hr; rfl
        | unit => obtain rfl := layoutAt_unit _ l h; rw [Rep_unit] at hr; subst hr; rfl
        | char => obtain rfl := layoutAt_char _ l h; rw [Rep_char] at hr; subst hr; rfl
        | str => cases h
        | result _ => cases h
        | tuple tys =>
          obtain ⟨ls, rfl, hls⟩ := layoutAt_tuple _ tys l h
          rw [Rep_tuple] at hr
          rw [iht W ls (by have := Layout.tuple.sizeOf_spec ls; omega) tys x ws m k hls hr]
          rfl
        | controlFlow α β =>
          obtain ⟨la, lb, rfl, ha, hb⟩ := layoutAt_cf _ α β l h
          cases x with
          | cont a =>
            rw [Rep_cont] at hr
            obtain ⟨wa, ha', rfl⟩ := hr
            simp only [List.length_cons, List.length_append, zeros, List.length_replicate,
              ihw W la (by have := Layout.cf.sizeOf_spec la lb; omega) α a wa m (k + 1) ha ha', Layout.size]
            omega
          | done b =>
            rw [Rep_done] at hr
            obtain ⟨wb, hb', rfl⟩ := hr
            simp only [List.length_cons, List.length_append, zeros, List.length_replicate,
              ihw W lb (by have := Layout.cf.sizeOf_spec la lb; omega) β b wb m (k + 1) hb hb', Layout.size]
            omega
        | array τ c =>
          obtain ⟨n', hn, le, rfl, hle, hfit, rfl⟩ := layoutAt_array _ τ c l h
          rw [Rep_block] at hr
          obtain ⟨off, rfl, -⟩ := hr
          rfl
        | slice τ =>
          obtain ⟨le, hle, rfl⟩ := layoutAt_slice _ τ l h
          rw [Rep_slice] at hr
          obtain ⟨off, rfl, -⟩ := hr
          rfl
        | adt T targs cargs =>
          rcases layoutAt_adt _ T targs cargs l h with ⟨τ, le, rfl, rfl, rfl, hle, rfl⟩ | ⟨τ, le, rfl, rfl, rfl, hle, rfl⟩ |
            ⟨hv, hrep, hpl, hpt, vs, rfl, hvs⟩
          · rw [Rep_vec] at hr
            obtain ⟨off, rfl, -⟩ := hr
            rfl
          · rw [Rep_iter] at hr
            obtain ⟨off, rfl, -⟩ := hr
            rfl
          · rw [Rep_adt] at hr
            obtain ⟨v, hv', fs, wf, -, hf, rfl⟩ := hr
            have hlen : vs.length = (TypeRef.variants T).length := mapE_length _ _ _ hvs
            have hvv : v < vs.length := by omega
            have hfk : mapE (fun φ => layoutF k (subst targs cargs φ)) ((TypeRef.variants T).getD v []) = .ok (vs.getD v []) := by
              rw [List.getD_eq_getElem _ _ hv', List.getD_eq_getElem _ _ hvv]
              exact mapE_ok_getElem _ _ _ hvs v hv' hvv
            have hpl' : Tys.plainB ((TypeRef.variants T).getD v []) = true :=
              List.all_eq_true.mp hpl _ (getD_mem_of_lt _ _ v hv')
            have hmem := List.sizeOf_lt_of_mem (getD_mem_of_lt vs [] v hvv)
            have hwf := ihf W targs cargs _ (vs.getD v [])
              (by have := Layout.adt.sizeOf_spec (decide ((TypeRef.variants T).length > 1)) vs; omega)
              (fun l' t m' y ws' hl' => by
                have hlt : sizeOf l' < sizeOf vs := by omega
                simp only [hlt, ↓reduceDIte])
              _ hpl' fs wf m k hfk hf
            simp only [List.length_append, zeros, List.length_replicate, hwf, Layout.size]
            rw [List.getD_eq_getElem _ _ hvv]
            have := sizess_split vs v hvv
            cases decide ((TypeRef.variants T).length > 1) <;>
              simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_singleton] <;> omega
        | arrow a b =>
          rcases layoutAt_arrow _ a b l h with ⟨τ, n', hn, le, rfl, hle, hfit, ⟨hbeq, rfl⟩ | ⟨hbeq, hbeq', rfl⟩⟩ |
            ⟨τ, le, rfl, hbeq, hle, rfl⟩ | ⟨τ, le, rfl, hbeq, hle, rfl⟩
          · rw [Rep_setter_array] at hr
            obtain ⟨v, i, wv, -, -, hv, rfl⟩ := hr
            have := ihw W (.block le n') (by have := Layout.setter.sizeOf_spec (Layout.block le n'); omega) _ v wv m (k + 1)
              (layoutAt_array_ok _ τ n' hn le hle hfit) hv
            simp only [List.length_append, List.length_singleton, this, Layout.size]
          · rw [Rep_back] at hr
            obtain ⟨a', lo, sub, wa, -, -, ha, rfl⟩ := hr
            have := ihw W (.block le n') (by have := Layout.back.sizeOf_spec (Layout.block le n'); omega) _ a' wa m (k + 1)
              (layoutAt_array_ok _ τ n' hn le hle hfit) ha
            simp only [List.length_append, List.length_cons, List.length_nil, this, Layout.size]
          · rw [Rep_setter_slice] at hr
            obtain ⟨v, i, wv, -, -, hv, rfl⟩ := hr
            have := ihw W (.slice le) (by have := Layout.setter.sizeOf_spec (Layout.slice le); omega) _ v wv m (k + 1)
              (layoutAt_slice_ok _ τ le hle) hv
            simp only [List.length_append, List.length_singleton, this, Layout.size]
          · rw [Rep_setter_vec] at hr
            obtain ⟨v, i, wv, -, -, hv, rfl⟩ := hr
            have := ihw W (.slice le) (by have := Layout.setter.sizeOf_spec (Layout.slice le); omega) _ v wv m (k + 1)
              (layoutAt_vec_ok _ τ le hle) hv
            simp only [List.length_append, List.length_singleton, this, Layout.size]
    · intro W ls hl tys x ws m k h hr
      cases ls with
      | nil =>
        cases tys with
        | nil => rw [RepTuple_nil] at hr; subst hr; rfl
        | cons τ tys => obtain ⟨_, _, h', _⟩ := layoutsAt_cons _ τ tys [] h; cases h'
      | cons l ls =>
        cases tys with
        | nil => cases layoutsAt_nil _ (l :: ls) h
        | cons τ tys =>
          obtain ⟨l', ls', he, hl', hls'⟩ := layoutsAt_cons _ τ tys (l :: ls) h
          simp only [List.cons.injEq] at he
          obtain ⟨h1, h2⟩ := he
          subst l'; subst ls'
          cases tys with
          | nil =>
            obtain rfl := layoutsAt_nil _ ls hls'
            rw [RepTuple_one] at hr
            exact ihw W l (by have := List.cons.sizeOf_spec l ([] : List Layout); omega) τ x ws m (k + 1) hl' hr
          | cons τ' tys =>
            obtain ⟨l₂, ls₂, he', _, _⟩ := layoutsAt_cons _ τ' tys ls hls'
            subst he'
            rw [RepTuple_cons] at hr
            obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := hr
            simp only [List.length_append,
              ihw W l (by have := List.cons.sizeOf_spec l (l₂ :: ls₂); omega) τ x.1 w₁ m (k + 1) hl' h₁,
              iht W _ (by have := List.cons.sizeOf_spec l (l₂ :: ls₂); omega) (τ' :: tys) x.2 w₂ m k hls' h₂,
              Layout.sizes]
    · intro W targs cargs f ls hl hf Δ hpl xs ws m k h hr
      cases ls with
      | nil =>
        cases Δ with
        | nil => rw [RepFields_nil] at hr; subst hr; rfl
        | cons τ Δ => obtain ⟨_, _, h', _⟩ := mapE_ok_cons _ τ Δ [] h; cases h'
      | cons l ls =>
        cases Δ with
        | nil => cases mapE_ok_nil _ (l :: ls) h
        | cons τ Δ =>
          obtain ⟨l', ls', he, hl', hls'⟩ := mapE_ok_cons _ τ Δ (l :: ls) h
          simp only [List.cons.injEq] at he
          obtain ⟨h1, h2⟩ := he
          subst l'; subst ls'
          obtain ⟨hτ, hΔ⟩ := plains_cons τ Δ hpl
          cases xs with
          | cons x xs =>
            rw [RepFields_cons] at hr
            obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := hr
            have hsub := (Rep_subst W targs cargs f l τ hτ x
              (cast (denote_subst W.env targs cargs τ).symm x) (cast_heq _ _).symm
              (fun l'' t m' y ws' hl'' => hf l'' t m' y ws' (by have := List.cons.sizeOf_spec l ls; omega)) m w₁).mp h₁
            rw [List.length_append,
              ihw W l (by have := List.cons.sizeOf_spec l ls; omega) _ _ w₁ m k hl' hsub,
              ihf W targs cargs f ls (by have := List.cons.sizeOf_spec l ls; omega)
                (fun l'' t m' y ws' hl'' => hf l'' t m' y ws' (by have := List.cons.sizeOf_spec l ls; omega))
                Δ hΔ xs w₂ m k hls' h₂]
            rfl

/-- The words of a value of a closed type have the size of its layout -/
theorem Rep_length {W : WEnv N} {l : Layout} {φ : Ty N} {x : φ.denote W.env} {ws : List L.Word} {m : L.Mem}
    {k : Nat} (h : layoutF k φ = .ok l) (hr : Rep W m l φ x ws) : ws.length = l.size :=
  (length_aux (sizeOf l)).1 W l (Nat.le_refl _) φ x ws m k h hr

end

/-! ## The representation of environments and of constructed values -/

/-- The values of an environment, each at its layout, concatenated -/
def RepEnv (W : WEnv N) (m : L.Mem) : (ls : List Layout) → (tys : List (Ty N)) → Env N W.env tys →
    List L.Word → Prop
  | [], [], .nil, ws => ws = []
  | l :: ls, τ :: tys, .cons x xs, ws => ∃ w₁ w₂, Rep W m l τ x w₁ ∧ RepEnv W m ls tys xs w₂ ∧ ws = w₁ ++ w₂
  | _, _, _, _ => False

theorem RepTuple_toTuple (W : WEnv N) (m : L.Mem) : ∀ (ls : List Layout) (tys : List (Ty N))
    (env : Env N W.env tys) (ws : List L.Word), ls.length = tys.length →
    (RepTuple W m ls tys env.toTuple ws ↔ RepEnv W m ls tys env ws)
  | [], [], .nil, ws, _ => by rw [RepTuple_nil]; simp [RepEnv]
  | [l], [τ], .cons x .nil, ws, _ => by rw [RepTuple_one]; simp [RepEnv, Env.toTuple]
  | l :: l' :: ls, τ :: τ' :: tys, .cons x xs, ws, h => by
    rw [RepTuple_cons]
    simp only [Env.toTuple, RepEnv]
    exact exists_congr fun w₁ => exists_congr fun w₂ => and_congr_right fun _ => and_congr_left fun _ =>
      RepTuple_toTuple W m (l' :: ls) (τ' :: tys) xs w₂ (by simpa using h)
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | [_], _ :: _ :: _, _, _, h => by simp at h
  | _ :: _ :: _, [_], _, _, h => by simp at h

theorem RepFields_toHList (W : WEnv N) (m : L.Mem) : ∀ (ls : List Layout) (tys : List (Ty N))
    (env : Env N W.env tys) (ws : List L.Word), (RepFields W m ls tys env.toHList ws ↔ RepEnv W m ls tys env ws)
  | [], [], .nil, ws => by rw [RepFields_nil]; simp [RepEnv]
  | [], _ :: _, .cons _ _, ws => by simp only [RepEnv, iff_false]; intro h; simp only [RepFields] at h
  | _ :: _, [], .nil, ws => by simp only [RepEnv, iff_false]; intro h; simp only [RepFields] at h
  | l :: ls, τ :: tys, .cons x xs, ws => by
    simp only [Env.toHList]
    rw [RepFields_cons]
    simp only [RepEnv]
    exact exists_congr fun w₁ => exists_congr fun w₂ => and_congr_right fun _ => and_congr_left fun _ =>
      RepFields_toHList W m ls tys xs w₂

section
variable [Repr N] [DecidableEq N]

theorem RepEnv_length (W : WEnv N) (m : L.Mem) (k : Nat) : ∀ (ls : List Layout) (tys : List (Ty N))
    (env : Env N W.env tys) (ws : List L.Word), layoutsAt (layoutF k) tys = .ok ls →
    RepEnv W m ls tys env ws → ws.length = Layout.sizes ls
  | [], [], .nil, ws, _, h => by simp only [RepEnv] at h; subst h; rfl
  | [], _ :: _, _, _, h, _ => by obtain ⟨_, _, h', _⟩ := layoutsAt_cons _ _ _ [] h; cases h'
  | _ :: _, [], _, _, h, _ => by cases layoutsAt_nil _ _ h
  | l :: ls, τ :: tys, .cons x xs, ws, h, hr => by
    obtain ⟨l', ls', he, hl', hls'⟩ := layoutsAt_cons _ τ tys (l :: ls) h
    simp only [List.cons.injEq] at he
    obtain ⟨h1, h2⟩ := he
    subst l'; subst ls'
    simp only [RepEnv] at hr
    obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := hr
    have e := Rep_length (k := k + 1) hl' h₁
    simp only [List.length_append, e, RepEnv_length W m k ls tys xs w₂ hls' h₂, Layout.sizes]

end

theorem RepEnv_mono {W : WEnv N} (hW : W.mono) {m m' : L.Mem} (hm : MemExt m m') :
    ∀ {ls : List Layout} {tys : List (Ty N)} {env : Env N W.env tys} {ws : List L.Word},
    RepEnv W m ls tys env ws → RepEnv W m' ls tys env ws
  | [], [], .nil, ws, h => h
  | [], _ :: _, .cons _ _, _, h => h.elim
  | _ :: _, [], .nil, _, h => h.elim
  | l :: ls, τ :: tys, .cons x xs, ws, h => by
    simp only [RepEnv] at h ⊢
    obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := h
    exact ⟨w₁, w₂, Rep_mono hW hm h₁, RepEnv_mono hW hm h₂, rfl⟩

/-! ## Footprints (phase L.5)

A footprint of a representation is a set of addresses of the heap outside which the memory
may change, within an extension, without changing what the words represent. A store in
place writes the block of a container: the values whose footprints avoid the block keep
their representations. A footprint is a set with this property (`Fp`), not computed:
every representation has the footprint "below `TOP`" (`Rep_fp`, from `Rep_mono`), so a
fresh block avoids the footprints of the values before it; a container has the union of
its block and of footprints of its elements (`Fp_block`, `Fp_slice`, `Fp_vec`, `Fp_iter`);
a representation independent of the memory has the empty one (`Fp_indep`). -/

/-- `S` is a footprint of the representation of `x` by `ws` in `m`: every extension
which writes outside `S` keeps it -/
def Fp (W : WEnv N) (m : L.Mem) (l : Layout) (τ : Ty N) (x : τ.denote W.env) (ws : List L.Word)
    (S : Nat → Prop) : Prop :=
  ∀ (D : Nat → Prop) (m' : L.Mem), MemExtW D m m' → (∀ a, D a → ¬ S a) → Rep W m' l τ x ws

section
variable {W : WEnv N} {m : L.Mem} {l : Layout} {τ : Ty N} {x : τ.denote W.env} {ws : List L.Word}
  {S : Nat → Prop}

theorem Fp.rep (h : Fp W m l τ x ws S) (hok : ArenaOK m) : Rep W m l τ x ws :=
  h (fun _ => False) m (MemExt.refl hok) (fun _ h => h.elim)

/-- A larger footprint -/
theorem Fp.mono {S' : Nat → Prop} (h : Fp W m l τ x ws S) (hS : ∀ a, S a → S' a) : Fp W m l τ x ws S' :=
  fun D m' hm hD => h D m' hm (fun a ha hs => hD a ha (hS a hs))

/-- A footprint stays one after an extension which writes outside it -/
theorem Fp.stable {D : Nat → Prop} {m' : L.Mem} (h : Fp W m l τ x ws S) (hm : MemExtW D m m')
    (hD : ∀ a, D a → ¬ S a) : Fp W m' l τ x ws S :=
  fun D' m'' hm' hD' => h (fun a => D a ∨ D' a) m'' ((hm.mono fun _ h => Or.inl h).trans (hm'.mono fun _ h => Or.inr h))
    (fun a ha => ha.elim (hD a) (hD' a))

/-- A representation reads the heap below `TOP` only -/
theorem Rep_fp (hW : W.mono) (h : Rep W m l τ x ws) : Fp W m l τ x ws (fun a => a < top m) :=
  fun _ _ hm hD => Rep_mono hW (hm.toExt fun a ha => Nat.le_of_not_lt (hD a ha)) h

/-- A representation independent of the memory has the empty footprint -/
theorem Fp_indep (h : ∀ m', Rep W m' l τ x ws) : Fp W m l τ x ws S :=
  fun _ m' _ _ => h m'

end

/-- The block `[off, off + k)` -/
abbrev blockAt (off k : Nat) : Nat → Prop := fun a => off ≤ a ∧ a < off + k

/-- The elements of a block, in an extension which writes neither the block nor their
footprints -/
theorem elems_fp {W : WEnv N} {le : Layout} {τ : Ty N} {m m' : L.Mem} {D S : Nat → Prop}
    (xs : List (τ.denote W.env)) (off : Nat) (hoff : off + xs.length * le.size ≤ top m)
    (h : ∀ (i : Nat) (hi : i < xs.length), Fp W m le τ xs[i] (heapWords m (off + i * le.size) le.size) S)
    (hm : MemExtW D m m') (hD : ∀ a, D a → ¬ (blockAt off (xs.length * le.size) a ∨ S a)) :
    ∀ (i : Nat) (hi : i < xs.length), Rep W m' le τ xs[i] (heapWords m' (off + i * le.size) le.size) := by
  intro i hi
  have hle : (i + 1) * le.size ≤ xs.length * le.size := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at hle
  rw [heapWords_extW hm (by omega) (fun a h1 h2 hd => hD a hd (Or.inl ⟨by omega, by omega⟩))]
  exact h i hi D m' hm (fun a hd hs => hD a hd (Or.inr hs))

/-- An array: its block and the footprints of its elements -/
theorem Fp_block {W : WEnv N} {m : L.Mem} {le : Layout} {n : Nat} {τ : Ty N} {k : CArg} {S : Nat → Prop}
    (a : (Ty.array τ k).denote W.env) (off : Nat) (hlen : (Std.Array.val a).length = n)
    (hoff : off + n * le.size ≤ top m)
    (h : ∀ (i : Nat) (hi : i < (Std.Array.val a).length),
      Fp W m le τ (Std.Array.val a)[i] (heapWords m (off + i * le.size) le.size) S) :
    Fp W m (.block le n) (.array τ k) a [UInt64.ofNat off] (fun x => blockAt off (n * le.size) x ∨ S x) :=
  fun _ _ hm hD => by
    rw [Rep_block]
    subst hlen
    exact ⟨off, rfl, rfl, Nat.le_trans hoff hm.le_top, elems_fp _ off hoff h hm hD⟩

/-- A slice: its block and the footprints of its elements -/
theorem Fp_slice {W : WEnv N} {m : L.Mem} {le : Layout} {τ : Ty N} {S : Nat → Prop}
    (s : (Ty.slice τ).denote W.env) (off : Nat) (hoff : off + (Slice.val s).length * le.size ≤ top m)
    (h : ∀ (i : Nat) (hi : i < (Slice.val s).length),
      Fp W m le τ (Slice.val s)[i] (heapWords m (off + i * le.size) le.size) S) :
    Fp W m (.slice le) (.slice τ) s [UInt64.ofNat off, UInt64.ofNat (Slice.val s).length]
      (fun x => blockAt off ((Slice.val s).length * le.size) x ∨ S x) :=
  fun _ _ hm hD => by
    rw [Rep_slice]
    exact ⟨off, rfl, Nat.le_trans hoff hm.le_top, elems_fp _ off hoff h hm hD⟩

/-- A vector: its block and the footprints of its elements -/
theorem Fp_vec {W : WEnv N} {m : L.Mem} {le : Layout} {τ : Ty N} {S : Nat → Prop}
    (v : (Ty.adt (.builtin .vec) [τ] []).denote W.env) (off : Nat)
    (hoff : off + (alloc.vec.Vec.val v).length * le.size ≤ top m)
    (h : ∀ (i : Nat) (hi : i < (alloc.vec.Vec.val v).length),
      Fp W m le τ (alloc.vec.Vec.val v)[i] (heapWords m (off + i * le.size) le.size) S) :
    Fp W m (.slice le) (.adt (.builtin .vec) [τ] []) v [UInt64.ofNat off, UInt64.ofNat (alloc.vec.Vec.val v).length]
      (fun x => blockAt off ((alloc.vec.Vec.val v).length * le.size) x ∨ S x) :=
  fun _ _ hm hD => by
    rw [Rep_vec]
    exact ⟨off, rfl, Nat.le_trans hoff hm.le_top, elems_fp _ off hoff h hm hD⟩

/-- A slice iterator: the block of its slice and the footprints of its elements -/
theorem Fp_iter {W : WEnv N} {m : L.Mem} {le : Layout} {τ : Ty N} {S : Nat → Prop}
    (it : (Ty.adt (.builtin .sliceIter) [τ] []).denote W.env) (off : Nat)
    (hi : core.slice.iter.Iter.i it ≤ (Slice.val (core.slice.iter.Iter.slice it)).length)
    (hoff : off + (Slice.val (core.slice.iter.Iter.slice it)).length * le.size ≤ top m)
    (h : ∀ (i : Nat) (hi : i < (Slice.val (core.slice.iter.Iter.slice it)).length),
      Fp W m le τ (Slice.val (core.slice.iter.Iter.slice it))[i] (heapWords m (off + i * le.size) le.size) S) :
    Fp W m (.iter le) (.adt (.builtin .sliceIter) [τ] []) it
      [UInt64.ofNat off, UInt64.ofNat (Slice.val (core.slice.iter.Iter.slice it)).length,
        UInt64.ofNat (core.slice.iter.Iter.i it)]
      (fun x => blockAt off ((Slice.val (core.slice.iter.Iter.slice it)).length * le.size) x ∨ S x) :=
  fun _ _ hm hD => by
    rw [Rep_iter]
    exact ⟨off, rfl, hi, Nat.le_trans hoff hm.le_top, elems_fp _ off hoff h hm hD⟩

/-! ## The canonical form and the laws of the instances -/

theorem Option.get_eq {α : Type u} (o : Option α) (a : α) (h : o = some a) (h' : o.isSome = true) :
    o.get h' = a := by subst h; rfl

theorem Fn.apply_curry {τ : Type} : ∀ (Δ : List Type) (g : HList Δ → τ) (xs : HList Δ),
    Fn.apply (HList.curry Δ g) xs = g xs
  | [], _, .nil => rfl
  | _ :: Δ, g, .cons x xs => Fn.apply_curry Δ _ xs

theorem Fn.apply_map {τ τ' : Type} (f : τ → τ') :
    ∀ {Δ : List Type} (g : Fn Δ τ) (xs : HList Δ), Fn.apply (Fn.map f g) xs = f (Fn.apply g xs)
  | [], _, .nil => rfl
  | _ :: _, g, .cons x xs => Fn.apply_map f (g x) xs

/-- The eliminator on a constructed value: the alternative of the variant, on the fields
(the β-law `CtorFn.elim_ctor`) -/
theorem elim_apply_ctor (T : TypeRef N) [el : ElimFn N T] (v : Nat) [ct : CtorFn N T v] (ρ : TyEnv)
    (hv : v < (TypeRef.variants T).length) {τ : Type}
    (A : Alts ((TypeRef.variants T).map (Tys.denote ρ)) τ) (xs : HList (TypeNames.fieldTys T v ρ)) :
    el.elim ρ (Fn.apply (ct.ctor ρ) xs) A = Fn.apply (Alts.getV ρ (TypeRef.variants T) v hv A) xs := by
  rw [← ct.elim_ctor ρ hv A, Fn.apply_map]

/-- The eliminator of the instance on a value in canonical form -/
theorem Canon_elim (T : TypeRef N) [inst : ElimFn N T] (ρ : TyEnv) (x : TypeRef.denote T ρ) (v : Nat)
    (hv : v < (TypeRef.variants T).length) (fs : HList (Tys.denote ρ ((TypeRef.variants T).getD v [])))
    (h : Canon T ρ x v hv fs) {τ : Type} (A : Alts ((TypeRef.variants T).map (Tys.denote ρ)) τ) :
    inst.elim ρ x A = Fn.apply (Alts.getV ρ (TypeRef.variants T) v hv A) fs := by
  obtain ⟨hs, he⟩ := h
  have := he A
  rw [Option.get_eq _ _ (inst.elim_canon ρ)] at this
  exact this

/-- A constructed value is in canonical form (the β-law) -/
theorem Canon_ctor (T : TypeRef N) [el : ElimFn N T] (v : Nat) [ct : CtorFn N T v] (ρ : TyEnv)
    (hv : v < (TypeRef.variants T).length) (xs : HList (TypeNames.fieldTys T v ρ)) :
    Canon T ρ (Fn.apply (ct.ctor ρ) xs) v hv xs :=
  ⟨by rw [el.elim_canon]; rfl, fun A => by
    rw [Option.get_eq _ _ (el.elim_canon ρ)]; exact elim_apply_ctor T v ρ hv A xs⟩

/-- The alternative of a structure selecting a field, applied to the fields -/
theorem getV_structAlt (ρ : TyEnv) (V : List (List (Ty N))) (h1 : V.length = 1) (hv : 0 < V.length) (f : Nat)
    (fs : HList (Tys.denote ρ (V.getD 0 []))) :
    Fn.apply (Alts.getV ρ V 0 hv (Alts.structAlt ρ V h1 f)) fs = HList.getD f fs := by
  obtain ⟨Δ₀, rfl⟩ := List.length_eq_one_iff.mp h1
  simp only [Alts.structAlt, Alts.getV]
  exact Fn.apply_curry _ _ fs

/-- The projection of a structure (one variant) in canonical form: its field -/
theorem Canon_proj (T : TypeRef N) [el : ElimFn N T] (f : Nat) [pj : ProjFn N T f] (ρ : TyEnv)
    (x : TypeRef.denote T ρ) (h1 : (TypeRef.variants T).length = 1) (hv : 0 < (TypeRef.variants T).length)
    (fs : HList (Tys.denote ρ ((TypeRef.variants T).getD 0 []))) (hc : Canon T ρ x 0 hv fs) :
    pj.proj ρ x = HList.getD f fs := by
  rw [pj.proj_elim ρ x h1, Canon_elim T ρ x 0 hv fs hc]
  exact getV_structAlt ρ (TypeRef.variants T) h1 hv f fs

/-! ## The environment of an instance and the context relation -/

/-- The environment of the instance of a definition: the representation of the type
arguments is their representation at the base -/
def WEnv.instW (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) : WEnv N :=
  W₀.inst R C (fun l t m y ws => Rep W₀ m l t y ws)

theorem FBelow_instW (W₀ : WEnv N) (n : Nat) : FBelow W₀ (fun l t m y ws => Rep W₀ m l t y ws) n :=
  fun _ _ _ _ _ _ => Iff.rfl

theorem instW_mono (W₀ : WEnv N) (hW : W₀.mono) (R : List (Ty N)) (C : List CArg) : (W₀.instW R C).mono :=
  W₀.inst_mono R C _ (fun _ _ _ _ _ _ h hr => Rep_mono hW h hr)

theorem closed_mono : (WEnv.closed (N := N)).mono := fun _ _ _ _ _ _ _ h => h.elim

/-! ## The substitutions of the compiler -/

theorem getD_substs (targs : List (Ty N)) (cargs : List CArg) :
    ∀ (ts : List (Ty N)) (i : Nat), (substs targs cargs ts).getD i .unit = subst targs cargs (ts.getD i .unit)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ts, i + 1 => getD_substs targs cargs ts i

theorem substCArg_substCArg (C cargs : List CArg) : ∀ (c : CArg),
    substCArg C (substCArg cargs c) = substCArg (cargs.map (substCArg C)) c
  | .lit _ _ => rfl
  | .var i => by
    induction cargs generalizing i with
    | nil => rfl
    | cons c cargs ih => cases i with
      | zero => rfl
      | succ i => exact ih i

mutual
  /-- The composition of two instantiations -/
  theorem subst_subst (R : List (Ty N)) (C : List CArg) (targs : List (Ty N)) (cargs : List CArg) :
      ∀ (φ : Ty N), subst R C (subst targs cargs φ) =
        subst (substs R C targs) (cargs.map (substCArg C)) φ
    | .var i => by
      show subst R C (targs.getD i .unit) = (substs R C targs).getD i .unit
      exact (getD_substs R C targs i).symm
    | .scalar _ => rfl
    | .bool => rfl
    | .char => rfl
    | .unit => rfl
    | .str => rfl
    | .tuple tys => by simp only [subst, substs_subst R C targs cargs tys]
    | .adt T ts cs => by
      simp only [subst, substs_subst R C targs cargs ts, List.map_map]
      congr 1
      exact List.map_congr_left (fun c _ => substCArg_substCArg C cargs c)
    | .array τ n => by simp only [subst, subst_subst R C targs cargs τ, substCArg_substCArg]
    | .slice τ => by simp only [subst, subst_subst R C targs cargs τ]
    | .result τ => by simp only [subst, subst_subst R C targs cargs τ]
    | .controlFlow a b => by
      simp only [subst, subst_subst R C targs cargs a, subst_subst R C targs cargs b]
    | .arrow a b => by
      simp only [subst, subst_subst R C targs cargs a, subst_subst R C targs cargs b]
  termination_by structural φ => φ

  theorem substs_subst (R : List (Ty N)) (C : List CArg) (targs : List (Ty N)) (cargs : List CArg) :
      ∀ (tys : List (Ty N)), substs R C (substs targs cargs tys) =
        substs (substs R C targs) (cargs.map (substCArg C)) tys
    | [] => rfl
    | τ :: tys => by
      simp only [substs, subst_subst R C targs cargs τ, substs_subst R C targs cargs tys]
  termination_by structural tys => tys
end

section
variable {F G : Type} [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G] [DecidableEq N]

/-- A checked descriptor is plain, and resolves to the other -/
theorem checkTy_ok (st : St N) (a b : Ty N) (h : checkTy st a b = .ok ()) : a.plain ∧ st.resolve a = b := by
  simp only [checkTy] at h
  split at h
  · cases h
  · rename_i hp
    split at h
    · exact ⟨by simpa using hp, Ty.eq_of_beq (by assumption)⟩
    · cases h

theorem checkTys_ok (st : St N) : ∀ (as bs : List (Ty N)), checkTys st as bs = .ok () →
    as.length = bs.length ∧ ∀ (k : Nat) (hk : k < as.length) (hk' : k < bs.length),
      as[k].plain ∧ st.resolve as[k] = bs[k]
  | [], [], _ => ⟨rfl, fun k hk _ => by simp at hk⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    simp only [checkTys, Bind.bind, Except.bind] at h
    split at h
    · cases h
    · rename_i hab
      have ⟨hlen, hk⟩ := checkTys_ok st as bs h
      refine ⟨by simp [hlen], fun k hk' hk'' => ?_⟩
      cases k with
      | zero => exact checkTy_ok st a b hab
      | succ k => exact hk k (by simpa using hk') (by simpa using hk'')

/-- The arguments of a type at the instance, resolved: the substitution of the instance -/
theorem resolveArgs_eq (st : St N) (R : List (Ty N)) (C : List CArg) (hres : st.resolve = subst R C)
    (hresC : st.resolveC = substCArg C) (targs : List (Ty N)) (cargs : List CArg) :
    resolveArgs st targs cargs = (substs R C targs, cargs.map (substCArg C)) := by
  simp only [resolveArgs, hres, hresC, substs_eq_map]

/-- A checked call: plain type arguments; the inputs and the output plain, resolving to the
signature of the callee at the resolved arguments -/
theorem checkSig_ok (st : St N) (f : FunRef F) (targs : List (Ty N)) (cargs : List CArg)
    (inputs : List (Ty N)) (output : Ty N) (h : checkSig st f targs cargs inputs output = .ok ()) :
    Tys.plainB targs = true ∧
    inputs.map st.resolve = (FunRef.sig (N := N) f).inputs.map
      (subst (resolveArgs st targs cargs).1 (resolveArgs st targs cargs).2) ∧
    (∀ (k : Nat) (hk : k < inputs.length), inputs[k].plain) ∧
    output.plain ∧ st.resolve output =
      subst (resolveArgs st targs cargs).1 (resolveArgs st targs cargs).2 (FunRef.sig (N := N) f).output := by
  simp only [checkSig, Bind.bind, Except.bind] at h
  split at h
  · cases h
  rename_i hpt
  split at h
  · cases h
  rename_i u hins
  obtain ⟨hlen, hk⟩ := checkTys_ok st _ _ hins
  obtain ⟨hpo, ho⟩ := checkTy_ok st _ _ h
  refine ⟨by simpa using hpt, ?_, fun k hk' => (hk k hk' (by rw [← hlen]; exact hk')).1, hpo, ho⟩
  apply List.ext_getElem (by simp [hlen])
  intro k h₁ h₂
  simp only [List.getElem_map]
  have := (hk k (by simpa using h₁) (by simpa [hlen] using h₁)).2
  simpa using this

end

section
variable {F G : Type} [FunSigs F N] [GlobalSigs G N] [Repr N] [Repr F] [Repr G] [DecidableEq N]

/-! ## Towards the expression theorem

The expression theorem (`Aeneas/Deep/CompileLExpr.lean`) is about the expressions with
the comparisons at scalars, booleans and characters. The IR carries the instances of its
comparisons (`BEq`, `LT`, `LE`): the theorem assumes they are the standard ones. The
lemmas below are the cases of the theorem on the nodes of the IR. -/

/-- The types the comparisons of the theorem are at: scalars, booleans and characters (a
comparison at a type parameter is outside the theorem, the relation of its instance to the
instantiated type being unknown) -/
def CmpTy : Ty N → Prop
  | .scalar _ | .bool | .char => True
  | _ => False

/-- A lawful equality instance -/
def StdBEq {σ : TyEnv} (α : Ty N) (inst : BEq (α.denote σ)) : Prop :=
  ∀ x y, (@BEq.beq _ inst x y = true) ↔ x = y

/-- The standard order on a scalar, a boolean or a character (stated on the values, as the
instance of the node is a local instance in these definitions) -/
def StdLT {σ : TyEnv} : (α : Ty N) → LT (α.denote σ) → Prop
  | .scalar (.u ty), ord => ∀ x y : UScalar ty, @LT.lt _ ord x y ↔ x.val < y.val
  | .scalar (.i ty), ord => ∀ x y : IScalar ty, @LT.lt _ ord x y ↔ x.val < y.val
  | .bool, ord => ∀ x y : Bool, @LT.lt _ ord x y ↔ ((!x) && y) = true
  | .char, ord => ∀ x y : Char, @LT.lt _ ord x y ↔ x.val < y.val
  | _, _ => True

def StdLE {σ : TyEnv} : (α : Ty N) → LE (α.denote σ) → Prop
  | .scalar (.u ty), ord => ∀ x y : UScalar ty, @LE.le _ ord x y ↔ x.val ≤ y.val
  | .scalar (.i ty), ord => ∀ x y : IScalar ty, @LE.le _ ord x y ↔ x.val ≤ y.val
  | .bool, ord => ∀ x y : Bool, @LE.le _ ord x y ↔ ((!x) || y) = true
  | .char, ord => ∀ x y : Char, @LE.le _ ord x y ↔ x.val ≤ y.val
  | _, _ => True

mutual
  /-- The comparisons use the standard instances -/
  def _root_.Aeneas.Deep.IR.IExpr.std {σ : TyEnv} {Γ : List (Ty N)} {τ : Ty N} : IExpr N F G σ Γ τ → Prop
    | .var _ | .uscalarLit .. | .iscalarLit .. | .boolLit _ | .unitLit => True
    | .scalarBitop _ _ a b | .boolBinop _ a b => a.std ∧ b.std
    | .bne (α := α) (inst := inst) a b => CmpTy α ∧ StdBEq α inst ∧ a.std ∧ b.std
    | .bitNot _ a | .cast _ _ a | .castFromBool _ a | .boolNot a => a.std
    | .decide c => c.std
    | .tuple es => es.std
    | .ctor (elim := _) (inst := _) _ _ _ _ _ _ args => args.std
    | .proj (elim := _) (inst := _) _ _ _ _ _ _ e => e.std
    | .continue_ _ _ e | .break_ _ _ e => e.std
    | .ite c t e => c.std ∧ t.std ∧ e.std
    | .call _ _ _ _ _ _ _ args => args.std
    | .appVar _ a => a.std
    | .array _ _ _ es => es.std
    | .global .. => True
  termination_by structural e => e
  def _root_.Aeneas.Deep.IR.IExprs.std {σ : TyEnv} {Γ : List (Ty N)} {tys : List (Ty N)} : IExprs N F G σ Γ tys → Prop
    | .nil => True
    | .cons e es => e.std ∧ es.std
  termination_by structural es => es
  def _root_.Aeneas.Deep.IR.ICond.std {σ : TyEnv} {Γ : List (Ty N)} : ICond N F G σ Γ → Prop
    | .bool b => b.std
    | .not c => c.std
    | .eq (α := α) (inst := _) a b => CmpTy α ∧ a.std ∧ b.std
    | .lt (α := α) (ord := ord) (inst := _) a b | .gt (α := α) (ord := ord) (inst := _) a b =>
      CmpTy α ∧ StdLT α ord ∧ a.std ∧ b.std
    | .le (α := α) (ord := ord) (inst := _) a b | .ge (α := α) (ord := ord) (inst := _) a b =>
      CmpTy α ∧ StdLE α ord ∧ a.std ∧ b.std
  termination_by structural c => c
end

end

section
variable {F G : Type} [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G] [DecidableEq N]

/-! ### Facts about the compiler -/

theorem check64_ok (ty : ScalarTy) (h : check64 ty = .ok ()) : bitsOf ty < 128 := by
  simp only [check64] at h
  split at h
  · cases h
  · omega

theorem two_ok (va vb : Val N) (a b : L.Expr) (st' : St N) (ss : List L.Stmt)
    (h : two va vb = .ok (a, b, st', ss)) :
    va.vals = [a] ∧ vb.vals = [b] ∧ st' = vb.st ∧ ss = va.stmts ++ vb.stmts := by
  simp only [two] at h
  split at h
  · split at h
    · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨by assumption, by assumption, rfl, rfl⟩
    · cases h
  · cases h

theorem one_ok (va : Val N) (a : L.Expr) (st' : St N) (ss : List L.Stmt)
    (h : one va = .ok (a, st', ss)) : va.vals = [a] ∧ st' = va.st ∧ ss = va.stmts := by
  simp only [one] at h
  split at h
  · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by assumption, rfl, rfl⟩
  · cases h

theorem cmpSigned_ok (resolve : Ty N → Ty N) (α : Ty N) (b : Bool) (h : cmpSigned resolve α = .ok b) :
    (∃ ty, resolve α = .scalar ty ∧ bitsOf ty < 128 ∧ b = isSigned ty) ∨
      (resolve α = .bool ∧ b = false) ∨ (resolve α = .char ∧ b = false) := by
  simp only [cmpSigned] at h
  split at h
  · rename_i ty hty
    split at h
    · cases h
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl ⟨ty, hty, by omega, h.symm⟩
  · rename_i hb; simp only [Pure.pure, Except.pure, Except.ok.injEq] at h; exact Or.inr (Or.inl ⟨hb, h.symm⟩)
  · rename_i hc; simp only [Pure.pure, Except.pure, Except.ok.injEq] at h; exact Or.inr (Or.inr ⟨hc, h.symm⟩)
  · cases h

theorem map_eq_singleton {α β : Type} (f : α → β) (l : List α) (y : β) (h : l.map f = [y]) :
    ∃ x, l = [x] ∧ f x = y := by
  cases l with
  | nil => cases h
  | cons x l =>
    cases l with
    | nil => exact ⟨x, rfl, by simpa using h⟩
    | cons _ _ => simp at h

end

/-! ### The comparisons

The IR is typed at the environment of an instance (`WEnv.instW W₀ R C`), the compiler
resolving the type variables by the substitution of the instance. The comparisons of the
expression theorem are at scalars, booleans and characters: one word each. -/

section
variable {F G : Type} [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G] [DecidableEq N]
  (hplat : System.Platform.numBits = 64) (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg)
  (st : St N) (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C)
  (ctx : Ctx) (loc : L.Locals)

include hres in
/-- The layout at the instance: of the substituted descriptor -/
theorem layout_eq (t : Ty N) : layout st.resolve t = layoutAt (layoutF (maxDepth - 1)) (subst R C t) := by
  rw [hres]; rfl

/-- The representation at the instance is that of the substituted descriptor at the base -/
theorem Rep_instW (l : Layout) (α : Ty N) (hα : α.plain) (x : α.denote (W₀.instW R C).env) (m : L.Mem)
    (ws : List L.Word) :
    Rep (W₀.instW R C) m l α x ws ↔ Rep W₀ m l (subst R C α) (cast (denote_subst W₀.env R C α).symm x) ws :=
  Rep_subst W₀ R C _ l α hα x _ (cast_heq _ _).symm (FBelow_instW W₀ _) m ws

theorem pureE_word (n : Nat) : pureE (word n) = true := rfl

theorem evalW_eq_boolWord (c : L.Cmp) (a b : L.Word) : L.Cmp.evalW c a b = boolWord (c.eval a b) := rfl

include hres in
theorem cmpSigned_scalar (ty : ScalarTy) (b : Bool) (h : cmpSigned st.resolve (.scalar ty) = .ok b) :
    bitsOf ty < 128 := by
  rw [hres] at h
  simp only [cmpSigned, subst] at h
  split at h
  · cases h
  · omega

include hres in
/-- The layout of the type of a comparison is a word -/
theorem cmpTy_layout (α : Ty N) (hcmp : CmpTy α) (b : Bool) (h : cmpSigned st.resolve α = .ok b) :
    layout st.resolve α = .ok .word := by
  rw [layout_eq R C st hres]
  cases α <;> simp only [CmpTy] at hcmp
  · exact layoutAt_scalar_ok _ _ (cmpSigned_scalar R C st hres _ b h)
  · rfl
  · rfl

theorem beq_eq_decide {A : Type} [DecidableEq A] (inst : BEq A)
    (h : ∀ x y, (@BEq.beq _ inst x y = true) ↔ x = y) (x y : A) :
    @BEq.beq _ inst x y = decide (x = y) := by
  by_cases hxy : x = y
  · simp only [hxy, decide_true]; exact (h y y).mpr rfl
  · simp only [hxy, decide_false]
    cases hb : @BEq.beq _ inst x y
    · rfl
    · exact absurd ((h x y).mp hb) hxy

/-- The word of a comparison of two words which are the words of two values: it is the
word of the comparison of the values -/
theorem evalW_ne_of_inj (p q : L.Word) {A : Type} [DecidableEq A] (f : A → L.Word)
    (hf : ∀ x y, f x = f y ↔ x = y) (x y : A) (hp : p = f x) (hq : q = f y) :
    L.Cmp.evalW .ne p q = boolWord (!decide (x = y)) := by
  subst hp; subst hq
  simp only [L.Cmp.evalW, L.Cmp.eval, boolWord]
  by_cases hxy : x = y
  · simp [hxy]
  · have : f x ≠ f y := fun e => hxy ((hf x y).mp e)
    simp [this, hxy]

include hplat hres in
/-- The `bne` of two values whose words are known -/
theorem bne_words (α : Ty N) (hcmp : CmpTy α) (inst : BEq (α.denote (W₀.instW R C).env))
    (hbeq : StdBEq α inst) (sg : Bool) (hsg : cmpSigned st.resolve α = .ok sg)
    (x y : α.denote (W₀.instW R C).env) (p q : L.Word)
    (m : L.Mem) (hp : Rep (W₀.instW R C) m .word α x [p]) (hq : Rep (W₀.instW R C) m .word α y [q]) :
    L.Cmp.evalW .ne p q = boolWord (@bne _ inst x y) := by
  cases α <;> simp only [CmpTy] at hcmp
  · rename_i ty
    have hb := cmpSigned_scalar R C st hres ty sg hsg
    rw [Rep_scalar] at hp hq; simp only [List.cons.injEq, and_true] at hp hq
    cases ty with
    | u ty =>
      rw [show @bne _ inst x y = !decide (x = y) by simp only [bne, beq_eq_decide inst hbeq]]
      exact evalW_ne_of_inj p q _ (uscalarWord_inj hplat ty hb) x y hp hq
    | i ty =>
      rw [show @bne _ inst x y = !decide (x = y) by simp only [bne, beq_eq_decide inst hbeq]]
      exact evalW_ne_of_inj p q _ (iscalarWord_inj hplat ty hb) x y hp hq
  · rw [Rep_bool] at hp hq; simp only [List.cons.injEq, and_true] at hp hq
    rw [show @bne _ inst x y = !decide (x = y) by simp only [bne, beq_eq_decide inst hbeq]]
    exact evalW_ne_of_inj p q _ boolWord_inj x y hp hq
  · rw [Rep_char] at hp hq; simp only [List.cons.injEq, and_true] at hp hq
    rw [show @bne _ inst x y = !decide (x = y) by simp only [bne, beq_eq_decide inst hbeq]]
    exact evalW_ne_of_inj p q _ charWord_inj x y hp hq

include hres in
theorem cmpSigned_scalar_eq (ty : ScalarTy) (sg : Bool) (h : cmpSigned st.resolve (.scalar ty) = .ok sg) :
    sg = isSigned ty := by
  rw [hres] at h
  simp only [cmpSigned, subst] at h
  split at h
  · cases h
  · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h; exact h.symm

include hres in
theorem cmpSigned_bool (sg : Bool) (h : cmpSigned st.resolve .bool = .ok sg) : sg = false := by
  rw [hres] at h
  simp only [cmpSigned, subst, Pure.pure, Except.pure, Except.ok.injEq] at h; exact h.symm

include hres in
theorem cmpSigned_char (sg : Bool) (h : cmpSigned st.resolve .char = .ok sg) : sg = false := by
  rw [hres] at h
  simp only [cmpSigned, subst, Pure.pure, Except.pure, Except.ok.injEq] at h; exact h.symm

theorem cmpOf_eq (sg : Bool) : cmpOf sg "eq" = .eq := by cases sg <;> rfl
theorem cmpOf_lt (sg : Bool) : cmpOf sg "lt" = if sg then .slt else .ult := by cases sg <;> rfl
theorem cmpOf_le (sg : Bool) : cmpOf sg "le" = if sg then .sle else .ule := by cases sg <;> rfl

theorem eval_eq_of_inj (p q : L.Word) {A : Type} [DecidableEq A] (f : A → L.Word)
    (hf : ∀ x y, f x = f y ↔ x = y) (x y : A) (hp : p = f x) (hq : q = f y) :
    L.Cmp.eval .eq p q = decide (x = y) := by
  subst hp; subst hq
  simp only [L.Cmp.eval]
  by_cases hxy : x = y
  · simp [hxy]
  · have : f x ≠ f y := fun e => hxy ((hf x y).mp e)
    simp [this, hxy]

include hplat hres in
/-- The equality of two values whose words are known, as L compares the words -/
theorem cmp_eq_words (α : Ty N) (hcmp : CmpTy α) (sg : Bool) (hsg : cmpSigned st.resolve α = .ok sg)
    (x y : α.denote (W₀.instW R C).env) (d : Decidable (x = y)) (p q : L.Word)
    (m : L.Mem) (hp : Rep (W₀.instW R C) m .word α x [p]) (hq : Rep (W₀.instW R C) m .word α y [q]) :
    L.Cmp.eval (cmpOf sg "eq") p q = @decide (x = y) d := by
  rw [cmpOf_eq]
  cases α <;> simp only [CmpTy] at hcmp
  · rename_i ty
    have hb := cmpSigned_scalar R C st hres ty sg hsg
    rw [Rep_scalar] at hp hq; simp only [List.cons.injEq, and_true] at hp hq
    cases ty with
    | u ty => rw [eval_eq_of_inj p q _ (uscalarWord_inj hplat ty hb) x y hp hq]; exact decide_eq_decide.mpr Iff.rfl
    | i ty => rw [eval_eq_of_inj p q _ (iscalarWord_inj hplat ty hb) x y hp hq]; exact decide_eq_decide.mpr Iff.rfl
  · rw [Rep_bool] at hp hq; simp only [List.cons.injEq, and_true] at hp hq
    rw [eval_eq_of_inj p q _ boolWord_inj x y hp hq]; exact decide_eq_decide.mpr Iff.rfl
  · rw [Rep_char] at hp hq; simp only [List.cons.injEq, and_true] at hp hq
    rw [eval_eq_of_inj p q _ charWord_inj x y hp hq]; exact decide_eq_decide.mpr Iff.rfl

include hplat hres in
/-- The strict order of two values whose words are known -/
theorem cmp_lt_words (α : Ty N) (hcmp : CmpTy α) (ord : LT (α.denote (W₀.instW R C).env))
    (hord : StdLT α ord) (sg : Bool) (hsg : cmpSigned st.resolve α = .ok sg)
    (x y : α.denote (W₀.instW R C).env) (d : Decidable (@LT.lt _ ord x y)) (p q : L.Word)
    (m : L.Mem) (hp : Rep (W₀.instW R C) m .word α x [p]) (hq : Rep (W₀.instW R C) m .word α y [q]) :
    L.Cmp.eval (cmpOf sg "lt") p q = @decide (@LT.lt _ ord x y) d := by
  rw [cmpOf_lt]
  cases α <;> simp only [CmpTy] at hcmp
  · rename_i ty
    have hb := cmpSigned_scalar R C st hres ty sg hsg
    obtain rfl := cmpSigned_scalar_eq R C st hres ty sg hsg
    rw [Rep_scalar] at hp hq; simp only [List.cons.injEq, and_true] at hp hq
    subst hp; subst hq
    cases ty with
    | u ty =>
      simp only [isSigned, Bool.false_eq_true, ↓reduceIte]
      rw [← uscalar_lt hplat ty hb]; exact decide_eq_decide.mpr (hord x y).symm
    | i ty =>
      simp only [isSigned, ↓reduceIte]
      rw [← iscalar_lt hplat ty hb]; exact decide_eq_decide.mpr (hord x y).symm
  · obtain rfl := cmpSigned_bool R C st hres sg hsg
    rw [Rep_bool] at hp hq; simp only [List.cons.injEq, and_true] at hp hq
    subst hp; subst hq
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [StdLT, StdLE] at hord
    cases x <;> cases y <;> simp [hord, L.Cmp.eval, boolWord]
  · obtain rfl := cmpSigned_char R C st hres sg hsg
    rw [Rep_char] at hp hq; simp only [List.cons.injEq, and_true] at hp hq
    subst hp; subst hq
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← char_lt]; exact decide_eq_decide.mpr (hord x y).symm

include hplat hres in
theorem cmp_le_words (α : Ty N) (hcmp : CmpTy α) (ord : LE (α.denote (W₀.instW R C).env))
    (hord : StdLE α ord) (sg : Bool) (hsg : cmpSigned st.resolve α = .ok sg)
    (x y : α.denote (W₀.instW R C).env) (d : Decidable (@LE.le _ ord x y)) (p q : L.Word)
    (m : L.Mem) (hp : Rep (W₀.instW R C) m .word α x [p]) (hq : Rep (W₀.instW R C) m .word α y [q]) :
    L.Cmp.eval (cmpOf sg "le") p q = @decide (@LE.le _ ord x y) d := by
  rw [cmpOf_le]
  cases α <;> simp only [CmpTy] at hcmp
  · rename_i ty
    have hb := cmpSigned_scalar R C st hres ty sg hsg
    obtain rfl := cmpSigned_scalar_eq R C st hres ty sg hsg
    rw [Rep_scalar] at hp hq; simp only [List.cons.injEq, and_true] at hp hq
    subst hp; subst hq
    cases ty with
    | u ty =>
      simp only [isSigned, Bool.false_eq_true, ↓reduceIte]
      rw [← uscalar_le hplat ty hb]; exact decide_eq_decide.mpr (hord x y).symm
    | i ty =>
      simp only [isSigned, ↓reduceIte]
      rw [← iscalar_le hplat ty hb]; exact decide_eq_decide.mpr (hord x y).symm
  · obtain rfl := cmpSigned_bool R C st hres sg hsg
    rw [Rep_bool] at hp hq; simp only [List.cons.injEq, and_true] at hp hq
    subst hp; subst hq
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [StdLT, StdLE] at hord
    cases x <;> cases y <;> simp [hord, L.Cmp.eval, boolWord]
  · obtain rfl := cmpSigned_char R C st hres sg hsg
    rw [Rep_char] at hp hq; simp only [List.cons.injEq, and_true] at hp hq
    subst hp; subst hq
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← char_le]; exact decide_eq_decide.mpr (hord x y).symm


/-! ### The comparisons of the wide scalars -/

include hres in
theorem cmpWide_ty (α : Ty N) (hcmp : CmpTy α) (hw : wideT (st.resolve α) = true) :
    ∃ ty, α = .scalar ty ∧ wide ty = true ∧ wideSigned (st.resolve α) = isSigned ty := by
  rw [hres] at hw ⊢
  cases α <;> simp only [CmpTy] at hcmp <;> simp_all [wideT, wideSigned, subst]

theorem wide_eq_words (ty : ScalarTy) (hw : wide ty = true) (x y : ty.denote) (d : Decidable (x = y))
    (ps qs : List L.Word) (hp : ps = limbsOf 2 (scalarNat ty x)) (hq : qs = limbsOf 2 (scalarNat ty y)) :
    eqB ps qs = @decide (x = y) d := by
  subst hp hq
  apply Bool.eq_iff_iff.mpr
  rw [wide_eq ty hw x y, @decide_eq_true_iff _ d]

theorem wide_lt_words (ty : ScalarTy) (hw : wide ty = true) (ord : LT ty.denote)
    (hord : StdLT (N := N) (σ := (W₀.instW R C).env) (.scalar ty) ord) (x y : ty.denote) (d : Decidable (@LT.lt _ ord x y))
    (ps qs : List L.Word) (hp : ps = limbsOf 2 (scalarNat ty x)) (hq : qs = limbsOf 2 (scalarNat ty y)) :
    ltB (if isSigned ty then .slt else .ult) ps qs = @decide (@LT.lt _ ord x y) d := by
  subst hp hq
  cases ty with
  | u t =>
    simp only [isSigned, Bool.false_eq_true, ↓reduceIte]
    rw [wide_lt_u t hw x y]
    exact decide_eq_decide.mpr (hord x y).symm
  | i t =>
    simp only [isSigned, ↓reduceIte]
    rw [wide_lt_i t hw x y]
    exact decide_eq_decide.mpr (hord x y).symm

theorem wide_le_words (ty : ScalarTy) (hw : wide ty = true) (ord : LE ty.denote)
    (hord : StdLE (N := N) (σ := (W₀.instW R C).env) (.scalar ty) ord) (x y : ty.denote) (d : Decidable (@LE.le _ ord x y))
    (ps qs : List L.Word) (hp : ps = limbsOf 2 (scalarNat ty x)) (hq : qs = limbsOf 2 (scalarNat ty y)) :
    (!ltB (if isSigned ty then .slt else .ult) qs ps) = @decide (@LE.le _ ord x y) d := by
  subst hp hq
  cases ty with
  | u t =>
    simp only [isSigned, Bool.false_eq_true, ↓reduceIte]
    rw [wide_lt_u t hw y x]
    rw [show (@decide (@LE.le _ ord x y) d) = decide (x.val ≤ y.val) from decide_eq_decide.mpr (hord x y)]
    by_cases hyx : y.val < x.val
    · rw [decide_eq_true hyx, decide_eq_false (Nat.not_le.mpr hyx)]; rfl
    · rw [decide_eq_false hyx, decide_eq_true (Nat.le_of_not_lt hyx)]; rfl
  | i t =>
    simp only [isSigned, ↓reduceIte]
    rw [wide_lt_i t hw y x]
    rw [show (@decide (@LE.le _ ord x y) d) = decide (x.val ≤ y.val) from decide_eq_decide.mpr (hord x y)]
    by_cases hyx : y.val < x.val
    · rw [decide_eq_true hyx, decide_eq_false (Int.not_le.mpr hyx)]; rfl
    · rw [decide_eq_false hyx, decide_eq_true (Int.not_lt.mp hyx)]; rfl

end

end

end Aeneas.Deep.CompileLCorrect

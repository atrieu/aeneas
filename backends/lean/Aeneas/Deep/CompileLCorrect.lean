module
public import Aeneas.Deep.Basic
public import Aeneas.Deep.IR
public import Aeneas.Deep.Unchecked
public import Aeneas.Deep.CompileL
public import Aeneas.Deep.CompileLScalars
public import Aeneas.Deep.L.Syntax
public import Aeneas.Deep.L.Semantics
@[expose] public section

/-! # The correctness of the L compiler (phase L.2: the word representation and the pure
expressions)

The compiler of `Aeneas/Deep/CompileL.lean` represents a value of the IR by a list of
words, one per slot of the layout of its type. This file defines that representation
(`words`) and proves the expression theorem: the L expressions the compiler produces for a
pure expression of the IR evaluate, in a state whose locals hold the words of the
environment, to the words of its value.

**The word environment.** The IR of an instance of a generic function is typed at the
environment `Ty.argEnv σ₀ targs cargs` of its arguments, and the compiler resolves the type
variables by substitution (`subst targs cargs`). The words of a value of a type variable are
those of the argument: `WEnv` is a type environment which records, for every level of
instantiation, the arguments, so that `words` is defined on the descriptors over any
environment the IR is typed at, and `words_subst` relates the words at the instance to the
words of the substituted descriptor at the base. -/

namespace Aeneas.Deep.CompileLCorrect

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.CompileL

section
variable {N : Type} [TypeNames N]

/-! ## Word environments -/

/-- A type environment with the words of the values of its type parameters -/
structure WEnv (N : Type) [TypeNames N] : Type 1 where
  types : List Type
  consts : List Usize
  words : (i : Nat) → Layout → tyAt types i → List L.Word

/-- The type environment -/
abbrev WEnv.env (W : WEnv N) : TyEnv := ⟨W.types, W.consts⟩

/-- The environment of a closed definition -/
def WEnv.closed : WEnv N := ⟨[], [], fun _ _ _ => []⟩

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

/-- The words of a value of the `i`-th of the arguments `targs`, computed by `f` -/
def wordsAt {σ : TyEnv} (f : Layout → (t : Ty N) → t.denote σ → List L.Word) :
    (targs : List (Ty N)) → (i : Nat) → Layout → tyAt (Tys.denote σ targs) i → List L.Word
  | [], _, l, x => f l .unit x
  | t :: _, 0, l, x => f l t x
  | _ :: ts, i + 1, l, x => wordsAt f ts i l x

theorem wordsAt_congr {σ : TyEnv} (f g : Layout → (t : Ty N) → t.denote σ → List L.Word)
    (h : ∀ l t y, f l t y = g l t y) :
    ∀ (targs : List (Ty N)) (i : Nat) (l : Layout) (x : tyAt (Tys.denote σ targs) i),
      wordsAt f targs i l x = wordsAt g targs i l x
  | [], _, l, x => h l .unit x
  | t :: _, 0, l, x => h l t x
  | _ :: ts, i + 1, l, x => wordsAt_congr f g h ts i l x

/-- `wordsAt` is `f` at the `i`-th argument -/
theorem wordsAt_eq {σ : TyEnv} (f : Layout → (t : Ty N) → t.denote σ → List L.Word) (l : Layout) :
    ∀ (targs : List (Ty N)) (i : Nat) (x : tyAt (Tys.denote σ targs) i),
      wordsAt f targs i l x = f l (targs.getD i .unit) (conv targs i x)
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: ts, i + 1, x => wordsAt_eq f l ts i x

/-- The instantiation of an environment at some arguments (`Ty.argEnv`): the words of the
`i`-th parameter are the words of the `i`-th argument, computed by `f` -/
@[reducible] def WEnv.inst (W : WEnv N) (targs : List (Ty N)) (cargs : List CArg)
    (f : Layout → (t : Ty N) → t.denote W.env → List L.Word) : WEnv N :=
  ⟨Tys.denote W.env targs, cargs.map (CArg.denote W.consts), wordsAt f targs⟩

@[simp] theorem WEnv.env_inst (W : WEnv N) (targs : List (Ty N)) (cargs : List CArg) f :
    (W.inst targs cargs f).env = Ty.argEnv W.env targs cargs := rfl

/-! ## The words of a value

The representation is a specification: it is not compiled (its recursion is bounded by
`sizeOf`, which is not executable). -/

noncomputable section

def zeros (n : Nat) : List L.Word := List.replicate n 0

/-- The words of an ADT through its eliminator (`[]` without one) -/
def elimWords (T : TypeRef N) (ρ : TyEnv) (x : TypeRef.denote T ρ)
    (A : Alts ((TypeRef.variants T).map (Tys.denote ρ)) (List L.Word)) : List L.Word :=
  match h : (TypeRef.elim? T ρ).isSome with
  | false => []
  | true => (TypeRef.elim? T ρ).get h x A

mutual
  /-- The words of a value, at the layout of its type (`[]` when the layout does not fit
  the type, which the compiler rules out). The environment of the fields of an ADT computes
  the words of the arguments at the layouts below the layouts of the variants (every layout
  of a field is), which is what makes the recursion well-founded. -/
  def words (W : WEnv N) : (l : Layout) → (τ : Ty N) → τ.denote W.env → List L.Word
    | l, .var i, x => W.words i l x
    | .word, .scalar ty, x => [scalarWord ty x]
    | .word, .bool, b => [boolWord b]
    | .word, .unit, _ => [0]
    | .word, .char, c => [charWord c]
    | .tuple ls, .tuple tys, x => wordsTuple W ls tys x
    | .cf la lb, .controlFlow α _, .cont a => 0 :: words W la α a ++ zeros lb.size
    | .cf la lb, .controlFlow _ β, .done b => 1 :: zeros la.size ++ words W lb β b
    | .adt tagged vs, .adt T targs cargs, x =>
      elimWords T (Ty.argEnv W.env targs cargs) x
        (alts (W.inst targs cargs (fun l' t y =>
          if _ : sizeOf l' < sizeOf vs then words W l' t y else []))
          tagged 0 0 (TypeRef.variants T) vs)
    | _, _, _ => []
  termination_by l τ _ => (sizeOf l, sizeOf τ)

  /-- The words of the components of a tuple -/
  def wordsTuple (W : WEnv N) : (ls : List Layout) → (tys : List (Ty N)) →
      Tys.denoteTuple W.env tys → List L.Word
    | l :: _, [τ], x => words W l τ x
    | l :: ls, τ :: τ' :: tys, x => words W l τ x.1 ++ wordsTuple W ls (τ' :: tys) x.2
    | _, _, _ => []
  termination_by ls tys _ => (sizeOf ls, sizeOf tys)

  /-- The words of the fields of a variant -/
  def wordsFields (W : WEnv N) : (ls : List Layout) → (Δ : List (Ty N)) →
      HList (Tys.denote W.env Δ) → List L.Word
    | l :: ls, τ :: Δ, .cons x xs => words W l τ x ++ wordsFields W ls Δ xs
    | _, _, _ => []
  termination_by ls Δ _ => (sizeOf ls, sizeOf Δ)

  /-- The alternatives of the eliminator computing the words of an ADT: the alternative of
  variant `v` (whose fields have the layouts `l`, the variants before it having `pre` slots)
  returns the tag, zeros for the variants before, the words of the fields, zeros for the
  variants after -/
  def alts (W : WEnv N) (tagged : Bool) (v pre : Nat) : (shape : List (List (Ty N))) →
      (vs : List (List Layout)) → Alts (shape.map (Tys.denote W.env)) (List L.Word)
    | [], _ => ()
    | Δ :: shape, [] =>
      (HList.curry (Tys.denote W.env Δ) (fun _ => []), alts W tagged (v + 1) pre shape [])
    | Δ :: shape, l :: vs =>
      (HList.curry (Tys.denote W.env Δ) (fun fields =>
        (if tagged then [UInt64.ofNat v] else []) ++ zeros pre ++ wordsFields W l Δ fields ++
          zeros (Layout.sizess vs)),
       alts W tagged (v + 1) (pre + Layout.sizes l) shape vs)
  termination_by shape vs => (sizeOf vs, sizeOf shape)
end

end

/-! ## The words at two environments

`words` reads its environment through the type environment (the types of the values) and
the words of the type parameters at the layouts of the values: two environments with the
same type environment which agree on the latter agree on every value. The proofs mirror the
recursion of the definition. -/

/-- Unfold `words` (the goal may close on the way) -/
syntax "unfold_words" : tactic
macro_rules
  | `(tactic| unfold_words) => `(tactic| (try simp only [subst, substs, words]))

syntax "unfold_wordsTuple" : tactic
macro_rules
  | `(tactic| unfold_wordsTuple) => `(tactic| (try simp only [subst, substs, wordsTuple]))

syntax "unfold_wordsFields" : tactic
macro_rules
  | `(tactic| unfold_wordsFields) => `(tactic| (try simp only [subst, substs, wordsFields]))

syntax "unfold_alts" : tactic
macro_rules
  | `(tactic| unfold_alts) => `(tactic| (try simp only [subst, substs, alts]))

/-- The words functions of two environments agree -/
abbrev WsAgree (T : List Type) (ws₁ ws₂ : (i : Nat) → Layout → tyAt T i → List L.Word) : Prop :=
  ∀ (i : Nat) (l : Layout) (x : tyAt T i), ws₁ i l x = ws₂ i l x

mutual
  theorem words_agree (T : List Type) (C : List Usize)
      (ws₁ ws₂ : (i : Nat) → Layout → tyAt T i → List L.Word) (hws : WsAgree T ws₁ ws₂) :
      ∀ (l : Layout) (τ : Ty N) (x : τ.denote (WEnv.env ⟨T, C, ws₁⟩)),
      words ⟨T, C, ws₁⟩ l τ x = words ⟨T, C, ws₂⟩ l τ x
    | .word, τ, x => by
      cases τ <;> unfold_words
      · exact hws _ _ _
    | .tuple ls, τ, x => by
      cases τ <;> unfold_words
      · exact hws _ _ _
      · exact wordsTuple_agree T C ws₁ ws₂ hws ls _ x
    | .adt tagged vs, τ, x => by
      cases τ <;> unfold_words
      · exact hws _ _ _
      · rename_i T' targs cargs
        congr 1
        exact alts_agree' T C ws₁ ws₂ hws tagged vs T' targs cargs
    | .cf la lb, τ, x => by
      cases τ <;> unfold_words
      · exact hws _ _ _
      · cases x with
        | cont a => unfold_words; rw [words_agree T C ws₁ ws₂ hws la _ a]
        | done b => unfold_words; rw [words_agree T C ws₁ ws₂ hws lb _ b]
  termination_by l τ _ => (sizeOf l, sizeOf τ)

  /-- The environments of the fields of an ADT agree -/
  theorem alts_agree' (T : List Type) (C : List Usize)
      (ws₁ ws₂ : (i : Nat) → Layout → tyAt T i → List L.Word) (hws : WsAgree T ws₁ ws₂)
      (tagged : Bool) (vs : List (List Layout)) (T' : TypeRef N)
      (targs : List (Ty N)) (cargs : List CArg) :
      alts (WEnv.inst ⟨T, C, ws₁⟩ targs cargs (fun l' t y =>
          if _ : sizeOf l' < sizeOf vs then words ⟨T, C, ws₁⟩ l' t y else []))
        tagged 0 0 (TypeRef.variants T') vs =
      alts (WEnv.inst ⟨T, C, ws₂⟩ targs cargs (fun l' t y =>
          if _ : sizeOf l' < sizeOf vs then words ⟨T, C, ws₂⟩ l' t y else []))
        tagged 0 0 (TypeRef.variants T') vs := by
    apply alts_agree
    intro i l x
    apply wordsAt_congr
    intro l t y
    split
    · exact words_agree T C ws₁ ws₂ hws l _ _
    · rfl
  termination_by (sizeOf vs, sizeOf (TypeRef.variants T') + 1)

  theorem alts_agree (T : List Type) (C : List Usize)
      (ws₁ ws₂ : (i : Nat) → Layout → tyAt T i → List L.Word) (hws : WsAgree T ws₁ ws₂)
      (tagged : Bool) (v pre : Nat) :
      ∀ (shape : List (List (Ty N))) (vs : List (List Layout)),
      alts ⟨T, C, ws₁⟩ tagged v pre shape vs = alts ⟨T, C, ws₂⟩ tagged v pre shape vs
    | [], _ => rfl
    | Δ :: shape, [] => by
      unfold_alts
      rw [alts_agree T C ws₁ ws₂ hws tagged (v + 1) pre shape []]
    | Δ :: shape, l :: vs => by
      unfold_alts
      rw [alts_agree T C ws₁ ws₂ hws tagged (v + 1) (pre + Layout.sizes l) shape vs]
      congr 1
      congr 1
      funext fields
      rw [wordsFields_agree T C ws₁ ws₂ hws l Δ fields]
  termination_by shape vs => (sizeOf vs, sizeOf shape)

  theorem wordsTuple_agree (T : List Type) (C : List Usize)
      (ws₁ ws₂ : (i : Nat) → Layout → tyAt T i → List L.Word) (hws : WsAgree T ws₁ ws₂) :
      ∀ (ls : List Layout) (tys : List (Ty N)) (x : Tys.denoteTuple (WEnv.env ⟨T, C, ws₁⟩) tys),
      wordsTuple ⟨T, C, ws₁⟩ ls tys x = wordsTuple ⟨T, C, ws₂⟩ ls tys x
    | [], tys, x => by unfold_wordsTuple
    | l :: ls, [], x => by unfold_wordsTuple
    | l :: ls, [τ], x => by
      unfold_wordsTuple
      exact words_agree T C ws₁ ws₂ hws l τ x
    | l :: ls, τ :: τ' :: tys, x => by
      unfold_wordsTuple
      rw [words_agree T C ws₁ ws₂ hws l τ x.1, wordsTuple_agree T C ws₁ ws₂ hws ls (τ' :: tys) x.2]
  termination_by ls tys _ => (sizeOf ls, sizeOf tys)

  theorem wordsFields_agree (T : List Type) (C : List Usize)
      (ws₁ ws₂ : (i : Nat) → Layout → tyAt T i → List L.Word) (hws : WsAgree T ws₁ ws₂) :
      ∀ (ls : List Layout) (Δ : List (Ty N)) (x : HList (Tys.denote (WEnv.env ⟨T, C, ws₁⟩) Δ)),
      wordsFields ⟨T, C, ws₁⟩ ls Δ x = wordsFields ⟨T, C, ws₂⟩ ls Δ x
    | [], Δ, x => by unfold_wordsFields
    | l :: ls, [], x => by unfold_wordsFields
    | l :: ls, τ :: Δ, .cons x xs => by
      unfold_wordsFields
      rw [words_agree T C ws₁ ws₂ hws l τ x, wordsFields_agree T C ws₁ ws₂ hws ls Δ xs]
  termination_by ls Δ _ => (sizeOf ls, sizeOf Δ)
end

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

/-! ### Heterogeneous equalities between values at equal types -/

theorem heq_ofResult {A A' : Type} (h : A = A') {r : Result A} {r' : Result A'} (hr : HEq r r') :
    HEq (Option.ofResult r) (Option.ofResult r') := by subst h; cases hr; rfl

theorem heq_fst {A A' B B' : Type} (hA : A = A') (hB : B = B') {p : A × B} {p' : A' × B'}
    (hp : HEq p p') : HEq p.1 p'.1 := by subst hA; subst hB; cases hp; rfl

theorem heq_snd {A A' B B' : Type} (hA : A = A') (hB : B = B') {p : A × B} {p' : A' × B'}
    (hp : HEq p p') : HEq p.2 p'.2 := by subst hA; subst hB; cases hp; rfl

theorem heq_cont {A A' B B' : Type} (hA : A = A') (hB : B = B') {a : A} {x' : ControlFlow A' B'}
    (h : HEq (ControlFlow.cont a : ControlFlow A B) x') : ∃ a', x' = .cont a' ∧ HEq a a' := by
  subst hA; subst hB; cases h; exact ⟨a, rfl, HEq.rfl⟩

theorem heq_done {A A' B B' : Type} (hA : A = A') (hB : B = B') {b : B} {x' : ControlFlow A' B'}
    (h : HEq (ControlFlow.done b : ControlFlow A B) x') : ∃ b', x' = .done b' ∧ HEq b b' := by
  subst hA; subst hB; cases h; exact ⟨b, rfl, HEq.rfl⟩

theorem heq_option {A A' : Type} (h : A = A') {o : Option A} {o' : Option A'} (ho : HEq o o') :
    (o = none ∧ o' = none) ∨ ∃ v v', o = some v ∧ o' = some v' ∧ HEq v v' := by
  subst h; cases ho
  cases o with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some v => exact Or.inr ⟨v, v, rfl, rfl, HEq.rfl⟩

theorem elimWords_congr (T : TypeRef N) {ρ₁ ρ₂ : TyEnv} (h : ρ₁ = ρ₂)
    {x₁ : TypeRef.denote T ρ₁} {x₂ : TypeRef.denote T ρ₂} (hx : HEq x₁ x₂)
    {A₁ : Alts ((TypeRef.variants T).map (Tys.denote ρ₁)) (List L.Word)}
    {A₂ : Alts ((TypeRef.variants T).map (Tys.denote ρ₂)) (List L.Word)} (hA : HEq A₁ A₂) :
    elimWords T ρ₁ x₁ A₁ = elimWords T ρ₂ x₂ A₂ := by
  subst h; cases hx; cases hA; rfl

/-- The alternatives at two environments with equal types and agreeing words -/
theorem alts_heq {T₁ T₂ : List Type} (hT : T₁ = T₂) {C₁ C₂ : List Usize} (hC : C₁ = C₂)
    {ws₁ : (i : Nat) → Layout → tyAt T₁ i → List L.Word}
    {ws₂ : (i : Nat) → Layout → tyAt T₂ i → List L.Word}
    (hws : ∀ (i : Nat) (l : Layout) (x₁ : tyAt T₁ i) (x₂ : tyAt T₂ i), HEq x₁ x₂ →
      ws₁ i l x₁ = ws₂ i l x₂)
    (tagged : Bool) (v pre : Nat) (shape : List (List (Ty N))) (vs : List (List Layout)) :
    HEq (alts ⟨T₁, C₁, ws₁⟩ tagged v pre shape vs) (alts ⟨T₂, C₂, ws₂⟩ tagged v pre shape vs) := by
  subst hT; subst hC
  exact heq_of_eq (alts_agree T₁ C₁ ws₁ ws₂ (fun i l x => hws i l x x HEq.rfl) tagged v pre shape vs)

/-! ### The substitution lemma -/

section
variable (W : WEnv N) (targs : List (Ty N)) (cargs : List CArg)
  (f : Layout → (t : Ty N) → t.denote W.env → List L.Word)

/-- `f` is `words W` at the layouts of size at most `n` -/
abbrev FBelow (n : Nat) : Prop :=
  ∀ (l : Layout) (t : Ty N) (y : t.denote W.env), sizeOf l ≤ n → f l t y = words W l t y

/-- The case of a type variable (at any layout) -/
theorem var_subst (l : Layout) (i : Nat) (x : (Ty.var i).denote (W.inst targs cargs f).env)
    (x' : (targs.getD i .unit).denote W.env) (hx : HEq x x') (hf : FBelow W f (sizeOf l)) :
    words (W.inst targs cargs f) l (.var i) x = words W l (targs.getD i .unit) x' := by
  unfold_words
  show wordsAt f targs i l x = _
  rw [show wordsAt f targs i l x = f l (targs.getD i .unit) (conv targs i x) from wordsAt_eq f l targs i x,
    hf l _ _ (Nat.le_refl _), show conv targs i x = x' from eq_of_heq ((conv_heq targs i x).trans hx)]

/-- The statement for a value (with the substituted descriptor as a variable, so that the
cases of the descriptor rewrite it) -/
def SubstP (l : Layout) (φ : Ty N) : Prop :=
  ∀ (φ' : Ty N), subst targs cargs φ = φ' →
    ∀ (x : φ.denote (W.inst targs cargs f).env) (x' : φ'.denote W.env), HEq x x' →
    FBelow W f (sizeOf l) → words (W.inst targs cargs f) l φ x = words W l φ' x'

/-- The statement for a tuple -/
def SubstT (ls : List Layout) (tys : List (Ty N)) : Prop :=
  ∀ (tys' : List (Ty N)), substs targs cargs tys = tys' →
    ∀ (x : Tys.denoteTuple (W.inst targs cargs f).env tys) (x' : Tys.denoteTuple W.env tys'),
    HEq x x' → FBelow W f (sizeOf ls) →
    wordsTuple (W.inst targs cargs f) ls tys x = wordsTuple W ls tys' x'

/-- The statement for the arguments of an ADT, at the two environments of its fields -/
def SubstA (vs : List (List Layout)) (ts : List (Ty N)) : Prop :=
  FBelow W f (sizeOf vs) → ∀ (ts' : List (Ty N)), substs targs cargs ts = ts' →
    ∀ (i : Nat) (l : Layout) (y₁ : tyAt (Tys.denote (W.inst targs cargs f).env ts) i)
      (y₂ : tyAt (Tys.denote W.env ts') i), HEq y₁ y₂ →
      wordsAt (fun l' t y => if _ : sizeOf l' < sizeOf vs then words (W.inst targs cargs f) l' t y else [])
          ts i l y₁ =
        wordsAt (fun l' t y => if _ : sizeOf l' < sizeOf vs then words W l' t y else []) ts' i l y₂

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
    · intro l hl φ φ' hφ x x' hx hf
      cases l <;> cases φ <;> simp only [subst] at hφ <;> subst hφ
      all_goals first
        | exact var_subst W targs cargs f _ _ x x' hx hf
        | (unfold_words; have e : x = x' := eq_of_heq hx; subst e; rfl)
        | (rename_i ls tys
           unfold_words
           exact iht ls (by have := Layout.tuple.sizeOf_spec ls; omega) tys _ rfl x x' hx
             (fun l' t y h => hf l' t y (by have := Layout.tuple.sizeOf_spec ls; omega)))
        | (rename_i tagged vs T ts cs
           unfold_words
           apply elimWords_congr T (argEnv_subst W.env targs cargs ts cs).symm hx
           apply alts_heq (denotes_subst W.env targs cargs ts).symm (consts_subst W.consts cargs cs).symm
           intro i l y₁ y₂ hy
           exact iha vs (by have := Layout.adt.sizeOf_spec tagged vs; omega) ts
             (fun l' t y h => hf l' t y (by have := Layout.adt.sizeOf_spec tagged vs; omega))
             _ rfl i l y₁ y₂ hy)
        | (rename_i la lb α β
           cases x with
           | cont a =>
             obtain ⟨a', rfl, ha⟩ := heq_cont (denote_subst W.env targs cargs α).symm
               (denote_subst W.env targs cargs β).symm hx
             unfold_words
             rw [ihw' la (by have := Layout.cf.sizeOf_spec la lb; omega) α _ rfl a a' ha
               (fun l' t y h => hf l' t y (by have := Layout.cf.sizeOf_spec la lb; omega))]
           | done b =>
             obtain ⟨b', rfl, hb⟩ := heq_done (denote_subst W.env targs cargs α).symm
               (denote_subst W.env targs cargs β).symm hx
             unfold_words
             rw [ihw' lb (by have := Layout.cf.sizeOf_spec la lb; omega) β _ rfl b b' hb
               (fun l' t y h => hf l' t y (by have := Layout.cf.sizeOf_spec la lb; omega))])
        | unfold_words
    · intro ls hls tys tys' htys x x' hx hf
      cases ls with
      | nil => subst htys; unfold_wordsTuple
      | cons l ls =>
        cases tys with
        | nil => simp only [substs] at htys; subst htys; unfold_wordsTuple
        | cons τ tys =>
          cases tys with
          | nil =>
            simp only [substs] at htys; subst htys
            unfold_wordsTuple
            exact ihw' l (by have := List.cons.sizeOf_spec l ls; omega) τ _ rfl x x' hx
              (fun l' t y h => hf l' t y (by have := List.cons.sizeOf_spec l ls; omega))
          | cons τ' tys =>
            simp only [substs] at htys; subst htys
            unfold_wordsTuple
            rw [ihw' l (by have := List.cons.sizeOf_spec l ls; omega) τ _ rfl x.1 x'.1
                (heq_fst (denote_subst W.env targs cargs τ).symm
                  (denoteTuple_subst W.env targs cargs (τ' :: tys)).symm hx)
                (fun l' t y h => hf l' t y (by have := List.cons.sizeOf_spec l ls; omega)),
              iht ls (by have := List.cons.sizeOf_spec l ls; omega) (τ' :: tys)
                (subst targs cargs τ' :: substs targs cargs tys) rfl x.2 x'.2
                (heq_snd (denote_subst W.env targs cargs τ).symm
                  (denoteTuple_subst W.env targs cargs (τ' :: tys)).symm hx)
                (fun l' t y h => hf l' t y (by have := List.cons.sizeOf_spec l ls; omega))]
    · intro vs hvs ts hf ts' hts i l y₁ y₂ hy
      induction ts generalizing i ts' with
      | nil =>
        simp only [substs] at hts; subst hts
        show (if _ : sizeOf l < sizeOf vs then words (W.inst targs cargs f) l .unit y₁ else []) =
          (if _ : sizeOf l < sizeOf vs then words W l .unit y₂ else [])
        split
        · exact ihw' l (by omega) .unit _ rfl y₁ y₂ hy (fun l' t y h => hf l' t y (by omega))
        · rfl
      | cons t ts ih =>
        simp only [substs] at hts; subst hts
        cases i with
        | zero =>
          show (if _ : sizeOf l < sizeOf vs then words (W.inst targs cargs f) l t y₁ else []) =
            (if _ : sizeOf l < sizeOf vs then words W l (subst targs cargs t) y₂ else [])
          split
          · exact ihw' l (by omega) t _ rfl y₁ y₂ hy (fun l' t y h => hf l' t y (by omega))
          · rfl
        | succ i =>
          simp only [wordsAt]
          exact ih _ rfl i y₁ y₂ hy

/-- The words at the instance are the words of the substituted descriptor at the base -/
theorem words_subst (l : Layout) (φ : Ty N) (x : φ.denote (W.inst targs cargs f).env)
    (x' : (subst targs cargs φ).denote W.env) (hx : HEq x x') (hf : FBelow W f (sizeOf l)) :
    words (W.inst targs cargs f) l φ x = words W l (subst targs cargs φ) x' :=
  (subst_aux W targs cargs f (sizeOf l)).1 l (Nat.le_refl _) φ _ rfl x x' hx hf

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
variable [Repr N]

mutual
  theorem layoutAt_mono (p q : Ty N → E Layout) (hpq : ∀ t l, p t = .ok l → q t = .ok l) :
      ∀ (t : Ty N) (l : Layout), layoutAt p t = .ok l → layoutAt q t = .ok l
    | .scalar ty, l, h => by cases ty <;> rename_i t <;> cases t <;> exact h
    | .bool, l, h => h
    | .unit, l, h => h
    | .char, l, h => h
    | .tuple tys, l, h => by
      simp only [layoutAt, Bind.bind, Except.bind] at h ⊢
      split at h
      · cases h
      · rw [layoutsAt_mono p q hpq tys _ (by assumption)]; exact h
    | .controlFlow a b, l, h => by
      simp only [layoutAt, Bind.bind, Except.bind] at h ⊢
      split at h
      · cases h
      · rename_i la hla
        split at h
        · cases h
        · rename_i lb hlb
          rw [layoutAt_mono p q hpq a la hla, layoutAt_mono p q hpq b lb hlb]; exact h
    | .result _, _, h => by cases h
    | .adt T targs cargs, l, h => by
      simp only [layoutAt] at h ⊢
      split at h
      · cases h
      · rename_i hrep
        rw [if_neg hrep]
        simp only [Bind.bind, Except.bind] at h ⊢
        split at h
        · cases h
        · rename_i vs hvs
          rw [mapE_mono _ _ (fun fs ls hls => mapE_mono _ _ (fun φ l' => hpq _ l') fs ls hls) _ vs hvs]
          exact h
    | .var _, _, h => by cases h
    | .array _ _, _, h => by cases h
    | .slice _, _, h => by cases h
    | .str, _, h => by cases h
    | .arrow _ _, _, h => by cases h
  termination_by structural t => t

  theorem layoutsAt_mono (p q : Ty N → E Layout) (hpq : ∀ t l, p t = .ok l → q t = .ok l) :
      ∀ (tys : List (Ty N)) (ls : List Layout), layoutsAt p tys = .ok ls → layoutsAt q tys = .ok ls
    | [], ls, h => h
    | τ :: tys, ls, h => by
      simp only [layoutsAt, Bind.bind, Except.bind] at h ⊢
      split at h
      · cases h
      · rename_i l hl
        split at h
        · cases h
        · rename_i ls' hls
          rw [layoutAt_mono p q hpq τ l hl, layoutsAt_mono p q hpq tys ls' hls]; exact h
  termination_by structural tys => tys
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

/-! ### The inversion of the layouts -/

theorem layoutAt_scalar (p : Ty N → E Layout) (ty : ScalarTy) (l : Layout)
    (h : layoutAt p (.scalar ty) = .ok l) : l = .word ∧ bitsOf ty < 128 := by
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

theorem layoutAt_adt (p : Ty N → E Layout) (T : TypeRef N) (targs : List (Ty N)) (cargs : List CArg)
    (l : Layout) (h : layoutAt p (.adt T targs cargs) = .ok l) :
    T.representable = true ∧ ∃ vs, l = .adt ((TypeRef.variants T).length > 1) vs ∧
      mapE (fun fs => mapE (fun φ => p (subst targs cargs φ)) fs) (TypeRef.variants T) = .ok vs := by
  simp only [layoutAt] at h
  split at h
  · cases h
  · rename_i hrep
    simp only [Bind.bind, Except.bind] at h
    split at h
    · cases h
    · rename_i vs hvs
      simp only [Pure.pure, Except.pure] at h
      cases h
      exact ⟨by simpa using hrep, vs, rfl, hvs⟩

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

theorem layoutAt_var (p : Ty N → E Layout) (i : Nat) (l : Layout) (h : layoutAt p (.var i) = .ok l) :
    False := by cases h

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

end

/-! ## The lengths of the words

The words of a value have as many words as the layout the compiler computed for its type
has slots. The length of the words of an ADT goes through the naturality of its eliminator
(`TypeRef.elim_map`): the eliminator applied to alternatives which all return `n` returns
`n`. -/

theorem elimWords_eq (T : TypeRef N) (ρ : TyEnv) (x : TypeRef.denote T ρ)
    (A : Alts ((TypeRef.variants T).map (Tys.denote ρ)) (List L.Word))
    (h : (TypeRef.elim? T ρ).isSome = true) : elimWords T ρ x A = (TypeRef.elim? T ρ).get h x A := by
  unfold elimWords
  split
  · rename_i h'; rw [h'] at h; cases h
  · rfl

theorem Fn.apply_curry {τ : Type} : ∀ (Δ : List Type) (g : HList Δ → τ) (xs : HList Δ),
    Fn.apply (HList.curry Δ g) xs = g xs
  | [], _, .nil => rfl
  | _ :: Δ, g, .cons x xs => Fn.apply_curry Δ _ xs

theorem Fn.apply_map {τ τ' : Type} (f : τ → τ') :
    ∀ {Δ : List Type} (g : Fn Δ τ) (xs : HList Δ), Fn.apply (Fn.map f g) xs = f (Fn.apply g xs)
  | [], _, .nil => rfl
  | _ :: _, g, .cons x xs => Fn.apply_map f (g x) xs

/-- The alternatives computing the words, post-composed with the length, are constant -/
theorem alts_map_length (W : WEnv N) (tagged : Bool) :
    ∀ (shape : List (List (Ty N))) (vs : List (List Layout)) (v pre : Nat),
      shape.length = vs.length →
      (∀ (k : Nat) (hk : k < vs.length) (fields : HList (Tys.denote W.env (shape.getD k []))),
        (wordsFields W vs[k] (shape.getD k []) fields).length = Layout.sizes vs[k]) →
      Alts.map List.length (alts W tagged v pre shape vs) =
        Alts.map (fun _ => (if tagged then 1 else 0) + pre + Layout.sizess vs) (alts W tagged v pre shape vs)
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | Δ :: shape, l :: vs, v, pre, hlen, hf => by
    unfold_alts
    apply Prod.ext
    · simp only [Alts.map, Fn.map_curry]
      congr 1
      funext fields
      have this : (wordsFields W l Δ fields).length = Layout.sizes l := hf 0 (by simp) fields
      simp only [List.length_append, this, zeros, List.length_replicate, Layout.sizess]
      cases tagged <;> simp <;> omega
    · simp only [Alts.map]
      rw [alts_map_length W tagged shape vs (v + 1) (pre + Layout.sizes l) (by simpa using hlen)
        (fun k hk fields => hf (k + 1) (by simpa using hk) fields)]
      congr 1
      funext _
      simp only [Layout.sizess]
      omega

section
variable [Repr N]

/-- The lengths, by induction on the size of the layout; the fields of an ADT are at the
instance of the environment, and their words are those of the substituted (closed)
descriptors at the environment (`words_subst`) -/
theorem words_length_aux : ∀ (n : Nat),
    (∀ (W : WEnv N) (l : Layout), sizeOf l ≤ n → ∀ (φ : Ty N) (x : φ.denote W.env) (m : Nat),
      layoutF m φ = .ok l → (words W l φ x).length = l.size) ∧
    (∀ (W : WEnv N) (ls : List Layout), sizeOf ls ≤ n → ∀ (tys : List (Ty N))
      (x : Tys.denoteTuple W.env tys) (m : Nat), layoutsAt (layoutF m) tys = .ok ls →
      (wordsTuple W ls tys x).length = Layout.sizes ls) ∧
    (∀ (W : WEnv N) (targs : List (Ty N)) (cargs : List CArg)
      (f : Layout → (t : Ty N) → t.denote W.env → List L.Word) (ls : List Layout),
      sizeOf ls ≤ n → FBelow W f (sizeOf ls) →
      ∀ (Δ : List (Ty N)) (xs : HList (Tys.denote (W.inst targs cargs f).env Δ)) (m : Nat),
        mapE (fun φ => layoutF m (subst targs cargs φ)) Δ = .ok ls →
        (wordsFields (W.inst targs cargs f) ls Δ xs).length = Layout.sizes ls)
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · intro W l hl; cases l <;> simp at hl
    · intro W ls hl; cases ls <;> simp at hl
    · intro W targs cargs f ls hl; cases ls <;> simp at hl
  | n + 1 => by
    obtain ⟨ihw, iht, ihf⟩ := words_length_aux n
    refine ⟨?_, ?_, ?_⟩
    · intro W l hl φ x m h
      cases m with
      | zero => cases h
      | succ m =>
        rw [layoutF_succ] at h
        cases φ with
        | var i => exact (layoutAt_var _ i l h).elim
        | scalar ty =>
          obtain ⟨rfl, _⟩ := layoutAt_scalar _ ty l h
          unfold_words; rfl
        | bool => obtain rfl := layoutAt_bool _ l h; unfold_words; rfl
        | unit => obtain rfl := layoutAt_unit _ l h; unfold_words; rfl
        | char => obtain rfl := layoutAt_char _ l h; unfold_words; rfl
        | str => cases h
        | array _ _ => cases h
        | slice _ => cases h
        | result _ => cases h
        | arrow _ _ => cases h
        | tuple tys =>
          obtain ⟨ls, rfl, hls⟩ := layoutAt_tuple _ tys l h
          unfold_words
          rw [iht W ls (by have := Layout.tuple.sizeOf_spec ls; omega) tys x m hls]
          rfl
        | controlFlow α β =>
          obtain ⟨la, lb, rfl, ha, hb⟩ := layoutAt_cf _ α β l h
          cases x with
          | cont a =>
            unfold_words
            simp only [List.length_cons, List.length_append, zeros, List.length_replicate,
              ihw W la (by have := Layout.cf.sizeOf_spec la lb; omega) α a (m + 1) ha, Layout.size]
            omega
          | done b =>
            unfold_words
            simp only [List.length_cons, List.length_append, zeros, List.length_replicate,
              ihw W lb (by have := Layout.cf.sizeOf_spec la lb; omega) β b (m + 1) hb, Layout.size]
            omega
        | adt T targs cargs =>
          obtain ⟨hrep, vs, rfl, hvs⟩ := layoutAt_adt _ T targs cargs l h
          unfold_words
          rw [elimWords_eq T _ x _ (TypeRef.elim_some T _ hrep)]
          have hnat := TypeRef.elim_map T (Ty.argEnv W.env targs cargs) List.length x
            (alts (W.inst targs cargs fun l' t y =>
              if _ : sizeOf l' < sizeOf vs then words W l' t y else []) (decide (T.variants.length > 1)) 0 0
              T.variants vs) (TypeRef.elim_some T _ hrep)
          rw [← hnat]
          rw [alts_map_length _ _ _ _ _ _ (mapE_length _ _ _ hvs).symm (fun k hk fields => by
            have hk' : k < T.variants.length := by rw [mapE_length _ _ _ hvs] at hk; exact hk
            have hfk : mapE (fun φ => layoutF m (subst targs cargs φ)) (T.variants.getD k []) = .ok vs[k] := by
              rw [List.getD_eq_getElem _ _ hk']; exact mapE_ok_getElem _ _ _ hvs k hk' hk
            exact ihf W targs cargs _ vs[k]
              (by have := Layout.adt.sizeOf_spec (decide (T.variants.length > 1)) vs
                  have := List.sizeOf_lt_of_mem (List.getElem_mem hk); omega)
              (fun l' t y hl' => by
                have hlt : sizeOf l' < sizeOf vs := by
                  have := List.sizeOf_lt_of_mem (List.getElem_mem hk); omega
                simp only [hlt, ↓reduceDIte])
              _ fields m hfk)]
          rw [TypeRef.elim_map T _ _ x _ (TypeRef.elim_some T _ hrep)]
          simp only [Layout.size, Nat.add_zero]
    · intro W ls hl tys x m h
      cases ls with
      | nil =>
        cases tys with
        | nil => unfold_wordsTuple; rfl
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
            unfold_wordsTuple
            exact ihw W l (by have := List.cons.sizeOf_spec l ([] : List Layout); omega) τ x (m + 1) hl'
          | cons τ' tys =>
            obtain ⟨l₂, ls₂, he', _, _⟩ := layoutsAt_cons _ τ' tys ls hls'
            subst he'
            unfold_wordsTuple
            simp only [List.length_append,
              ihw W l (by have := List.cons.sizeOf_spec l (l₂ :: ls₂); omega) τ x.1 (m + 1) hl',
              iht W _ (by have := List.cons.sizeOf_spec l (l₂ :: ls₂); omega) (τ' :: tys) x.2 m hls',
              Layout.sizes]
    · intro W targs cargs f ls hl hf Δ xs m h
      cases ls with
      | nil =>
        cases Δ with
        | nil => unfold_wordsFields; rfl
        | cons τ Δ => obtain ⟨_, _, h', _⟩ := mapE_ok_cons _ τ Δ [] h; cases h'
      | cons l ls =>
        cases Δ with
        | nil => cases mapE_ok_nil _ (l :: ls) h
        | cons τ Δ =>
          obtain ⟨l', ls', he, hl', hls'⟩ := mapE_ok_cons _ τ Δ (l :: ls) h
          simp only [List.cons.injEq] at he
          obtain ⟨h1, h2⟩ := he
          subst l'; subst ls'
          cases xs with
          | cons x xs =>
            unfold_wordsFields
            have hsub := words_subst W targs cargs f l τ x
              (cast (denote_subst W.env targs cargs τ).symm x) (cast_heq _ _).symm
              (fun l'' t y hl'' => hf l'' t y (by have := List.cons.sizeOf_spec l ls; omega))
            rw [List.length_append, hsub,
              ihw W l (by have := List.cons.sizeOf_spec l ls; omega) _ _ m hl',
              ihf W targs cargs f ls (by have := List.cons.sizeOf_spec l ls; omega)
                (fun l'' t y hl'' => hf l'' t y (by have := List.cons.sizeOf_spec l ls; omega))
                Δ xs m hls']
            rfl

/-- The words of a value of a closed type have the size of its layout -/
theorem words_length (W : WEnv N) (l : Layout) (φ : Ty N) (x : φ.denote W.env) (m : Nat)
    (h : layoutF m φ = .ok l) : (words W l φ x).length = l.size :=
  (words_length_aux (sizeOf l)).1 W l (Nat.le_refl _) φ x m h

end

/-! ## The words of environments and of constructed values -/

/-- The words of the values of an environment, each at its layout -/
noncomputable def wordsEnvL (W : WEnv N) : (ls : List Layout) → (tys : List (Ty N)) → Env N W.env tys → List L.Word
  | l :: ls, _ :: tys, .cons x xs => words W l _ x ++ wordsEnvL W ls tys xs
  | _, _, _ => []

theorem wordsTuple_toTuple (W : WEnv N) : ∀ (ls : List Layout) (tys : List (Ty N))
    (env : Env N W.env tys), ls.length = tys.length →
    wordsTuple W ls tys env.toTuple = wordsEnvL W ls tys env
  | [], [], .nil, _ => by unfold_wordsTuple; rfl
  | [l], [τ], .cons x .nil, _ => by unfold_wordsTuple; simp [wordsEnvL, Env.toTuple]
  | l :: l' :: ls, τ :: τ' :: tys, .cons x xs, h => by
    unfold_wordsTuple
    simp only [Env.toTuple, wordsEnvL]
    rw [wordsTuple_toTuple W (l' :: ls) (τ' :: tys) xs (by simpa using h)]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | [_], _ :: _ :: _, _, h => by simp at h
  | _ :: _ :: _, [_], _, h => by simp at h

theorem wordsFields_toHList (W : WEnv N) : ∀ (ls : List Layout) (tys : List (Ty N))
    (env : Env N W.env tys), wordsFields W ls tys env.toHList = wordsEnvL W ls tys env
  | [], _, _ => by unfold_wordsFields; cases ‹Env N W.env _› <;> rfl
  | _ :: _, [], .nil => by unfold_wordsFields; rfl
  | l :: ls, τ :: tys, .cons x xs => by
    simp only [Env.toHList, wordsEnvL]
    unfold_wordsFields
    rw [wordsFields_toHList W ls tys xs]

theorem wordsEnvL_length (W : WEnv N) [Repr N] (m : Nat) : ∀ (ls : List Layout) (tys : List (Ty N))
    (env : Env N W.env tys), layoutsAt (layoutF m) tys = .ok ls →
    (wordsEnvL W ls tys env).length = Layout.sizes ls
  | [], [], .nil, _ => rfl
  | [], _ :: _, _, h => by obtain ⟨_, _, h', _⟩ := layoutsAt_cons _ _ _ [] h; cases h'
  | _ :: _, [], _, h => by cases layoutsAt_nil _ _ h
  | l :: ls, τ :: tys, .cons x xs, h => by
    obtain ⟨l', ls', he, hl', hls'⟩ := layoutsAt_cons _ τ tys (l :: ls) h
    simp only [List.cons.injEq] at he
    obtain ⟨h1, h2⟩ := he
    subst l'; subst ls'
    simp only [wordsEnvL, List.length_append, words_length W l τ x (m + 1) hl',
      wordsEnvL_length W m ls tys xs hls', Layout.sizes]

/-- The alternative of a variant of the alternatives computing the words -/
theorem getV_alts (W : WEnv N) (tagged : Bool) :
    ∀ (shape : List (List (Ty N))) (vs : List (List Layout)) (v₀ pre v : Nat)
      (hv : v < shape.length), shape.length = vs.length →
      Alts.getV W.env shape v hv (alts W tagged v₀ pre shape vs) =
        HList.curry (Tys.denote W.env (shape.getD v [])) (fun fields =>
          (if tagged then [UInt64.ofNat (v₀ + v)] else []) ++ zeros (pre + Layout.sizess (vs.take v)) ++
            wordsFields W (vs.getD v []) (shape.getD v []) fields ++
            zeros (Layout.sizess (vs.drop (v + 1))))
  | [], _, _, _, _, hv, _ => by simp at hv
  | _ :: _, [], _, _, _, _, h => by simp at h
  | Δ :: shape, l :: vs, v₀, pre, 0, _, _ => by
    unfold_alts
    simp only [Alts.getV]
    try rfl
  | Δ :: shape, l :: vs, v₀, pre, v + 1, hv, h => by
    unfold_alts
    simp only [Alts.getV]
    rw [getV_alts W tagged shape vs (v₀ + 1) (pre + Layout.sizes l) v (by simpa using hv) (by simpa using h),
      show v₀ + 1 + v = v₀ + (v + 1) by omega, Nat.add_assoc]
    rfl

/-- `elimWords` with the instance of a node of the IR -/
theorem Option.get_eq {α : Type u} (o : Option α) (a : α) (h : o = some a) (h' : o.isSome = true) :
    o.get h' = a := by subst h; rfl

theorem elimWords_canon (T : TypeRef N) [inst : ElimFn N T] (ρ : TyEnv) (x : TypeRef.denote T ρ)
    (A : Alts ((TypeRef.variants T).map (Tys.denote ρ)) (List L.Word)) :
    elimWords T ρ x A = inst.elim ρ x A := by
  have h := inst.elim_canon ρ
  rw [elimWords_eq T ρ x A (by rw [h]; rfl)]
  exact congrArg (fun (e : Elim (TypeRef.denote T ρ) ((TypeRef.variants T).map (Tys.denote ρ))) => e x A)
    (Option.get_eq _ _ h _)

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

theorem checkTy_ok (st : St N) (a b : Ty N) (h : checkTy st a b = .ok ()) : st.resolve a = b := by
  simp only [checkTy] at h
  split at h
  · exact Ty.eq_of_beq (by assumption)
  · cases h

theorem checkTys_ok (st : St N) : ∀ (as bs : List (Ty N)), checkTys st as bs = .ok () →
    as.length = bs.length ∧ ∀ (k : Nat) (hk : k < as.length) (hk' : k < bs.length), st.resolve as[k] = bs[k]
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

/-! ## The expression theorem

The simple expressions are those the compiler translates to pure expressions of L (no
hoisted statement: no conditional, no call, no global, no closure, no array), with the
comparisons at scalars, booleans and characters. The IR carries the instances of its
comparisons (`BEq`, `LT`, `LE`): the theorem assumes they are the standard ones. -/

mutual
  /-- The simple expressions -/
  def _root_.Aeneas.Deep.IR.IExpr.simple {σ : TyEnv} {Γ : List (Ty N)} {τ : Ty N} : IExpr N F G σ Γ τ → Bool
    | .var _ | .uscalarLit .. | .iscalarLit .. | .boolLit _ | .unitLit => true
    | .scalarBitop _ _ a b | .boolBinop _ a b | .bne (inst := _) a b => a.simple && b.simple
    | .bitNot _ a | .cast _ _ a | .castFromBool _ a | .boolNot a => a.simple
    | .decide c => c.simple
    | .tuple es => es.simple
    | .ctor (elim := _) (inst := _) _ _ _ _ _ _ args => args.simple
    | .proj (elim := _) (inst := _) _ _ _ _ _ _ e => e.simple
    | .continue_ _ _ e | .break_ _ _ e => e.simple
    | .appVar .. | .ite .. | .array .. | .global .. | .call .. => false
  termination_by structural e => e
  def _root_.Aeneas.Deep.IR.IExprs.simple {σ : TyEnv} {Γ : List (Ty N)} {tys : List (Ty N)} : IExprs N F G σ Γ tys → Bool
    | .nil => true
    | .cons e es => e.simple && es.simple
  termination_by structural es => es
  def _root_.Aeneas.Deep.IR.ICond.simple {σ : TyEnv} {Γ : List (Ty N)} : ICond N F G σ Γ → Bool
    | .bool b => b.simple
    | .not c => c.simple
    | .eq (inst := _) a b | .lt (ord := _) (inst := _) a b | .le (ord := _) (inst := _) a b
    | .gt (ord := _) (inst := _) a b | .ge (ord := _) (inst := _) a b => a.simple && b.simple
  termination_by structural c => c
end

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
    | .appVar .. | .ite .. | .array .. | .global .. | .call .. => True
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

/-- The environment of the instance of a definition: the words of the type arguments are
their words at the base -/
noncomputable def WEnv.instW (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) : WEnv N :=
  W₀.inst R C (CompileLCorrect.words W₀)

theorem FBelow_instW (W₀ : WEnv N) (n : Nat) : FBelow W₀ (words W₀) n := fun _ _ _ _ => rfl

section
variable {F G : Type} [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G] [DecidableEq N]

/-- The locals of the context hold the words of the environment: for every variable, its
locals are in the context and hold the words of its value at the layout of its type -/
def CtxRel (W : WEnv N) (resolve : Ty N → Ty N) (ctx : Ctx) {Γ : List (Ty N)}
    (env : Env N W.env Γ) (loc : L.Locals) : Prop :=
  ∀ {τ : Ty N} (v : Var N Γ τ) (l : Layout), layout resolve τ = .ok l →
    ∃ ls, ctx[v.toNat]? = some ls ∧ ls.map loc = words W l τ (v.get env)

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

theorem layoutsAt_length (p : Ty N → E Layout) :
    ∀ (tys : List (Ty N)) (ls : List Layout), layoutsAt p tys = .ok ls → ls.length = tys.length
  | [], ls, h => by rw [layoutsAt_nil p ls h]; rfl
  | τ :: tys, ls, h => by
    obtain ⟨l, ls', rfl, _, hls⟩ := layoutsAt_cons p τ tys ls h
    simp [layoutsAt_length p tys ls' hls]

end

/-! ### The theorem

The compiled expressions of a simple expression are pure, hoist no statement, leave the
state unchanged and evaluate to the words of the value of the expression. The IR is typed
at the environment of an instance (`WEnv.instW W₀ R C`), the compiler resolving the type
variables by the substitution of the instance. -/

section
variable {F G : Type} [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G] [DecidableEq N]
  (hplat : System.Platform.numBits = 64) (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg)
  (st : St N) (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C)
  (ctx : Ctx) (loc : L.Locals)

include hres in
/-- The layout at the instance: of the substituted descriptor -/
theorem layout_eq (t : Ty N) : layout st.resolve t = layoutAt (layoutF (maxDepth - 1)) (subst R C t) := by
  rw [hres]; rfl

/-- The words at the instance are the words of the substituted descriptor at the base -/
theorem words_instW (l : Layout) (α : Ty N) (x : α.denote (W₀.instW R C).env) :
    words (W₀.instW R C) l α x =
      words W₀ l (subst R C α) (cast (denote_subst W₀.env R C α).symm x) :=
  words_subst W₀ R C _ l α x _ (cast_heq _ _).symm (FBelow_instW W₀ _)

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
    (hp : [p] = words (W₀.instW R C) .word α x) (hq : [q] = words (W₀.instW R C) .word α y) :
    L.Cmp.evalW .ne p q = boolWord (@bne _ inst x y) := by
  cases α <;> simp only [CmpTy] at hcmp
  · rename_i ty
    have hb := cmpSigned_scalar R C st hres ty sg hsg
    simp only [words, List.cons.injEq, and_true] at hp hq
    cases ty with
    | u ty =>
      rw [show @bne _ inst x y = !decide (x = y) by simp only [bne, beq_eq_decide inst hbeq]]
      exact evalW_ne_of_inj p q _ (uscalarWord_inj hplat ty hb) x y hp hq
    | i ty =>
      rw [show @bne _ inst x y = !decide (x = y) by simp only [bne, beq_eq_decide inst hbeq]]
      exact evalW_ne_of_inj p q _ (iscalarWord_inj hplat ty hb) x y hp hq
  · simp only [words, List.cons.injEq, and_true] at hp hq
    rw [show @bne _ inst x y = !decide (x = y) by simp only [bne, beq_eq_decide inst hbeq]]
    exact evalW_ne_of_inj p q _ boolWord_inj x y hp hq
  · simp only [words, List.cons.injEq, and_true] at hp hq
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
    (hp : [p] = words (W₀.instW R C) .word α x) (hq : [q] = words (W₀.instW R C) .word α y) :
    L.Cmp.eval (cmpOf sg "eq") p q = @decide (x = y) d := by
  rw [cmpOf_eq]
  cases α <;> simp only [CmpTy] at hcmp
  · rename_i ty
    have hb := cmpSigned_scalar R C st hres ty sg hsg
    simp only [words, List.cons.injEq, and_true] at hp hq
    cases ty with
    | u ty => rw [eval_eq_of_inj p q _ (uscalarWord_inj hplat ty hb) x y hp hq]; exact decide_eq_decide.mpr Iff.rfl
    | i ty => rw [eval_eq_of_inj p q _ (iscalarWord_inj hplat ty hb) x y hp hq]; exact decide_eq_decide.mpr Iff.rfl
  · simp only [words, List.cons.injEq, and_true] at hp hq
    rw [eval_eq_of_inj p q _ boolWord_inj x y hp hq]; exact decide_eq_decide.mpr Iff.rfl
  · simp only [words, List.cons.injEq, and_true] at hp hq
    rw [eval_eq_of_inj p q _ charWord_inj x y hp hq]; exact decide_eq_decide.mpr Iff.rfl

include hplat hres in
/-- The strict order of two values whose words are known -/
theorem cmp_lt_words (α : Ty N) (hcmp : CmpTy α) (ord : LT (α.denote (W₀.instW R C).env))
    (hord : StdLT α ord) (sg : Bool) (hsg : cmpSigned st.resolve α = .ok sg)
    (x y : α.denote (W₀.instW R C).env) (d : Decidable (@LT.lt _ ord x y)) (p q : L.Word)
    (hp : [p] = words (W₀.instW R C) .word α x) (hq : [q] = words (W₀.instW R C) .word α y) :
    L.Cmp.eval (cmpOf sg "lt") p q = @decide (@LT.lt _ ord x y) d := by
  rw [cmpOf_lt]
  cases α <;> simp only [CmpTy] at hcmp
  · rename_i ty
    have hb := cmpSigned_scalar R C st hres ty sg hsg
    obtain rfl := cmpSigned_scalar_eq R C st hres ty sg hsg
    simp only [words, List.cons.injEq, and_true] at hp hq
    subst hp; subst hq
    cases ty with
    | u ty =>
      simp only [isSigned, Bool.false_eq_true, ↓reduceIte]
      rw [← uscalar_lt hplat ty hb]; exact decide_eq_decide.mpr (hord x y).symm
    | i ty =>
      simp only [isSigned, ↓reduceIte]
      rw [← iscalar_lt hplat ty hb]; exact decide_eq_decide.mpr (hord x y).symm
  · obtain rfl := cmpSigned_bool R C st hres sg hsg
    simp only [words, List.cons.injEq, and_true] at hp hq
    subst hp; subst hq
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [StdLT, StdLE] at hord
    cases x <;> cases y <;> simp [hord, L.Cmp.eval, boolWord]
  · obtain rfl := cmpSigned_char R C st hres sg hsg
    simp only [words, List.cons.injEq, and_true] at hp hq
    subst hp; subst hq
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← char_lt]; exact decide_eq_decide.mpr (hord x y).symm

include hplat hres in
theorem cmp_le_words (α : Ty N) (hcmp : CmpTy α) (ord : LE (α.denote (W₀.instW R C).env))
    (hord : StdLE α ord) (sg : Bool) (hsg : cmpSigned st.resolve α = .ok sg)
    (x y : α.denote (W₀.instW R C).env) (d : Decidable (@LE.le _ ord x y)) (p q : L.Word)
    (hp : [p] = words (W₀.instW R C) .word α x) (hq : [q] = words (W₀.instW R C) .word α y) :
    L.Cmp.eval (cmpOf sg "le") p q = @decide (@LE.le _ ord x y) d := by
  rw [cmpOf_le]
  cases α <;> simp only [CmpTy] at hcmp
  · rename_i ty
    have hb := cmpSigned_scalar R C st hres ty sg hsg
    obtain rfl := cmpSigned_scalar_eq R C st hres ty sg hsg
    simp only [words, List.cons.injEq, and_true] at hp hq
    subst hp; subst hq
    cases ty with
    | u ty =>
      simp only [isSigned, Bool.false_eq_true, ↓reduceIte]
      rw [← uscalar_le hplat ty hb]; exact decide_eq_decide.mpr (hord x y).symm
    | i ty =>
      simp only [isSigned, ↓reduceIte]
      rw [← iscalar_le hplat ty hb]; exact decide_eq_decide.mpr (hord x y).symm
  · obtain rfl := cmpSigned_bool R C st hres sg hsg
    simp only [words, List.cons.injEq, and_true] at hp hq
    subst hp; subst hq
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [StdLT, StdLE] at hord
    cases x <;> cases y <;> simp [hord, L.Cmp.eval, boolWord]
  · obtain rfl := cmpSigned_char R C st hres sg hsg
    simp only [words, List.cons.injEq, and_true] at hp hq
    subst hp; subst hq
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← char_le]; exact decide_eq_decide.mpr (hord x y).symm

/-! ### Constructed values and projections -/

theorem adtLayout_ok (resolve : Ty N → Ty N) (T : TypeRef N) (targs : List (Ty N)) (cargs : List CArg)
    (tagged : Bool) (vs : List (List Layout)) (h : adtLayout resolve T targs cargs = .ok (tagged, vs)) :
    layout resolve (.adt T targs cargs) = .ok (.adt tagged vs) := by
  simp only [adtLayout, Bind.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i l hl
    split at h
    · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hl
    · cases h

theorem ctorVals_map (loc : L.Locals) (tagged : Bool) (vs : List (List Layout)) (v : Nat)
    (fields : List L.Expr) :
    (ctorVals tagged vs v fields).map (pval loc) =
      (if tagged then [UInt64.ofNat v] else []) ++ zeros (Layout.sizess (vs.take v)) ++
        fields.map (pval loc) ++ zeros (Layout.sizess (vs.drop (v + 1))) := by
  simp only [ctorVals, List.map_append, List.map_replicate, pval_word, zeros]
  cases tagged <;> rfl

theorem ctorVals_pure (tagged : Bool) (vs : List (List Layout)) (v : Nat) (fields : List L.Expr)
    (h : fields.all pureE = true) : (ctorVals tagged vs v fields).all pureE = true := by
  simp only [ctorVals, List.all_append, h, List.all_replicate, pureE_word]
  cases tagged <;> simp [pureE_word]

/-- The eliminator on a constructed value: the alternative of the variant, on the fields
(the β-law `CtorFn.elim_ctor`) -/
theorem elim_apply_ctor (T : TypeRef N) [el : ElimFn N T] (v : Nat) [ct : CtorFn N T v] (ρ : TyEnv)
    (hv : v < (TypeRef.variants T).length) {τ : Type}
    (A : Alts ((TypeRef.variants T).map (Tys.denote ρ)) τ) (xs : HList (TypeNames.fieldTys T v ρ)) :
    el.elim ρ (Fn.apply (ct.ctor ρ) xs) A = Fn.apply (Alts.getV ρ (TypeRef.variants T) v hv A) xs := by
  rw [← ct.elim_ctor ρ hv A, Fn.apply_map]

/-- `words` with equal descriptors -/
theorem words_congr (W : WEnv N) (l : Layout) (D D' : Ty N) (h : D = D') (x : D.denote W.env)
    (x' : D'.denote W.env) (hx : HEq x x') : words W l D x = words W l D' x' := by
  subst h; cases hx; rfl

include hres in
/-- The words of a field of an ADT: the field is at the instance of the environment at the
arguments of the ADT, its descriptor over the parameters of the type; the compiler checked
that, resolved, it is the descriptor of the value given (`checkTy`) -/
theorem words_field (targs : List (Ty N)) (cargs : List CArg)
    (f : Layout → (t : Ty N) → t.denote (W₀.instW R C).env → List L.Word) (l : Layout)
    (hf : FBelow (W₀.instW R C) f (sizeOf l)) (δ φ : Ty N)
    (hδ : st.resolve φ = subst (substs R C targs) (cargs.map (substCArg C)) δ)
    (x : φ.denote (W₀.instW R C).env) (y : δ.denote ((W₀.instW R C).inst targs cargs f).env)
    (hxy : HEq x y) : words ((W₀.instW R C).inst targs cargs f) l δ y = words (W₀.instW R C) l φ x := by
  rw [words_subst (W₀.instW R C) targs cargs f l δ y (cast (denote_subst _ targs cargs δ).symm y)
    (cast_heq _ _).symm hf]
  rw [words_instW W₀ R C l, words_instW W₀ R C l φ x]
  apply words_congr
  · rw [subst_subst, ← hδ, hres]
  · exact (cast_heq _ _).trans ((cast_heq _ _).trans (hxy.symm.trans (cast_heq _ _).symm))

/-- The heads and tails of two heterogeneous lists -/
theorem heq_hcons {A A' : Type} {Δ Δ' : List Type} (hA : A = A') (hΔ : Δ = Δ') {x : A} {xs : HList Δ}
    {x' : A'} {xs' : HList Δ'} (h : HEq (HList.cons x xs) (HList.cons x' xs')) : HEq x x' ∧ HEq xs xs' := by
  subst hA; subst hΔ
  have := eq_of_heq h
  cases this
  exact ⟨HEq.rfl, HEq.rfl⟩

theorem Tys.denote_eq_map (ρ : TyEnv) : ∀ (Δ : List (Ty N)), Tys.denote ρ Δ = Δ.map (Ty.denote ρ)
  | [] => rfl
  | τ :: Δ => by show τ.denote ρ :: Tys.denote ρ Δ = _; rw [Tys.denote_eq_map ρ Δ]; rfl

include hres in
/-- The denotation of the descriptors of two lists which agree once resolved -/
theorem denote_fields_eq (targs : List (Ty N)) (cargs : List CArg) :
    ∀ (fields Δ : List (Ty N)), fields.length = Δ.length →
      (∀ (k : Nat) (hk : k < fields.length) (hk' : k < Δ.length),
        st.resolve fields[k] = subst (substs R C targs) (cargs.map (substCArg C)) Δ[k]) →
      Tys.denote (W₀.instW R C).env fields = Tys.denote (Ty.argEnv (W₀.instW R C).env targs cargs) Δ
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | φ :: fields, δ :: Δ, hlen, hk => by
    show φ.denote _ :: Tys.denote _ fields = δ.denote _ :: Tys.denote _ Δ
    rw [denote_fields_eq targs cargs fields Δ (by simpa using hlen)
      (fun k hk1 hk2 => hk (k + 1) (by simpa using hk1) (by simpa using hk2))]
    congr 1
    have h0 := hk 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    rw [hres] at h0
    have e1 : φ.denote (W₀.instW R C).env = (subst R C φ).denote W₀.env := (denote_subst _ R C φ).symm
    rw [e1, h0, denote_subst, argEnv_subst]
    rfl

include hres in
/-- The words of the fields of a constructed value, at the environment of the fields, are
the words of the arguments of the constructor -/
theorem wordsFields_ctor (targs : List (Ty N)) (cargs : List CArg)
    (f : Layout → (t : Ty N) → t.denote (W₀.instW R C).env → List L.Word) :
    ∀ (ls : List Layout) (fields Δ : List (Ty N)), fields.length = Δ.length →
      (∀ (k : Nat) (hk : k < fields.length) (hk' : k < Δ.length),
        st.resolve fields[k] = subst (substs R C targs) (cargs.map (substCArg C)) Δ[k]) →
      FBelow (W₀.instW R C) f (sizeOf ls) →
      ∀ (xs : Env N (W₀.instW R C).env fields)
        (ys : HList (Tys.denote ((W₀.instW R C).inst targs cargs f).env Δ)), HEq xs.toHList ys →
        wordsFields ((W₀.instW R C).inst targs cargs f) ls Δ ys = wordsEnvL (W₀.instW R C) ls fields xs
  | [], _, _, _, _, _, xs, ys, _ => by unfold_wordsFields; cases xs <;> rfl
  | _ :: _, [], [], _, _, _, .nil, .nil, _ => by unfold_wordsFields; rfl
  | _ :: _, [], _ :: _, h, _, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], h, _, _, _, _, _ => by simp at h
  | l :: ls, φ :: fields, δ :: Δ, hlen, hk, hf, .cons x xs, .cons y ys, hxy => by
    simp only [Env.toHList] at hxy
    have hT := denote_fields_eq W₀ R C st hres targs cargs (φ :: fields) (δ :: Δ) hlen hk
    simp only [Tys.denote, Tys.denoteD, List.cons.injEq] at hT
    obtain ⟨hx, hxs⟩ := heq_hcons hT.1 hT.2 hxy
    unfold_wordsFields
    simp only [wordsEnvL]
    rw [wordsFields_ctor targs cargs f ls fields Δ (by simpa using hlen)
        (fun k hk1 hk2 => hk (k + 1) (by simpa using hk1) (by simpa using hk2))
        (fun l' t y h => hf l' t y (by have := List.cons.sizeOf_spec l ls; omega)) xs ys hxs,
      words_field W₀ R C st hres targs cargs f l
        (fun l' t y h => hf l' t y (by have := List.cons.sizeOf_spec l ls; omega)) δ φ
        (by have := hk 0 (by simp) (by simp); simpa using this) x y hx]

include hres in
/-- The layouts of the arguments of a constructor, from the layouts of the fields of the
variant (the descriptors agree once resolved) -/
theorem layoutsAt_of_checked (targs : List (Ty N)) (cargs : List CArg) :
    ∀ (fields Δ : List (Ty N)) (ls : List Layout), fields.length = Δ.length →
      (∀ (k : Nat) (hk : k < fields.length) (hk' : k < Δ.length),
        st.resolve fields[k] = subst (substs R C targs) (cargs.map (substCArg C)) Δ[k]) →
      mapE (fun φ => layoutF (maxDepth - 1) (subst (substs R C targs) (cargs.map (substCArg C)) φ)) Δ = .ok ls →
      layoutsAt (layoutF (maxDepth - 1)) (substs R C fields) = .ok ls
  | [], [], ls, _, _, h => by rw [mapE_ok_nil _ _ h]; rfl
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | φ :: fields, δ :: Δ, ls, hlen, hk, h => by
    obtain ⟨l, ls', rfl, hl, hls⟩ := mapE_ok_cons _ δ Δ ls h
    have h0 := hk 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    rw [hres] at h0
    simp only [substs, layoutsAt, Bind.bind, Except.bind, h0]
    rw [show layoutAt (layoutF (maxDepth - 1)) (subst (substs R C targs) (List.map (substCArg C) cargs) δ) = .ok l
      from layoutF_mono _ _ _ hl]
    rw [layoutsAt_of_checked targs cargs fields Δ ls' (by simpa using hlen)
      (fun k hk1 hk2 => hk (k + 1) (by simpa using hk1) (by simpa using hk2)) hls]
    rfl

include hres in
/-- The length of the words of a field of an ADT (its descriptor, resolved, is closed: the
layout of the ADT gives it) -/
theorem words_field_length (targs : List (Ty N)) (cargs : List CArg)
    (f : Layout → (t : Ty N) → t.denote (W₀.instW R C).env → List L.Word) (l : Layout)
    (hf : FBelow (W₀.instW R C) f (sizeOf l)) (δ : Ty N) (m : Nat)
    (hl : layoutF m (subst (substs R C targs) (cargs.map (substCArg C)) δ) = .ok l)
    (y : δ.denote ((W₀.instW R C).inst targs cargs f).env) :
    (words ((W₀.instW R C).inst targs cargs f) l δ y).length = l.size := by
  rw [words_subst (W₀.instW R C) targs cargs f l δ y (cast (denote_subst _ targs cargs δ).symm y)
    (cast_heq _ _).symm hf, words_instW W₀ R C l]
  rw [← subst_subst R C targs cargs δ] at hl
  exact words_length W₀ l _ _ m hl

/-- The words of one field, from the words of the fields of a variant -/
theorem wordsFields_drop_take (W : WEnv N) :
    ∀ (ls : List Layout) (Δ : List (Ty N)) (fs : HList (Tys.denote W.env Δ)) (f : Nat)
      (hf : f < ls.length) (hΔ : f < Δ.length),
      (∀ (k : Nat) (hk : k < ls.length) (hk' : k < Δ.length) (y : Δ[k].denote W.env),
        (words W ls[k] Δ[k] y).length = ls[k].size) →
      ∀ (y : Δ[f].denote W.env), HEq (HList.getD f fs) y →
        ((wordsFields W ls Δ fs).drop (Layout.sizes (ls.take f))).take ls[f].size = words W ls[f] Δ[f] y
  | [], _, _, _, hf, _, _, _, _ => by simp at hf
  | _ :: _, [], _, _, _, hΔ, _, _, _ => by simp at hΔ
  | l :: ls, δ :: Δ, .cons x xs, 0, _, _, hlen, y, hy => by
    unfold_wordsFields
    simp only [List.take_zero, Layout.sizes, List.drop_zero, List.getElem_cons_zero]
    have hx : x = y := eq_of_heq hy
    subst hx
    exact List.take_left' (hlen 0 (by simp) (by simp) x)
  | l :: ls, δ :: Δ, .cons x xs, f + 1, hf, hΔ, hlen, y, hy => by
    unfold_wordsFields
    simp only [List.take_succ_cons, Layout.sizes, List.getElem_cons_succ]
    have h0 : (words W l δ x).length = l.size := hlen 0 (by simp) (by simp) x
    rw [← List.drop_drop, List.drop_left' h0]
    exact wordsFields_drop_take W ls Δ xs f (by simpa using hf) (by simpa using hΔ)
      (fun k hk hk' y => hlen (k + 1) (by simpa using hk) (by simpa using hk') y) y hy

theorem tys_getD_eq (ρ : TyEnv) : ∀ (Δ : List (Ty N)) (f : Nat) (hf : f < Δ.length),
    (Tys.denote ρ Δ).getD f Unit = Δ[f].denote ρ
  | [], _, hf => by simp at hf
  | _ :: _, 0, _ => rfl
  | _ :: Δ, f + 1, hf => tys_getD_eq ρ Δ f (by simpa using hf)

/-- The relation of the two alternatives of a single variant, pointwise on the fields -/
theorem alts_all_single_iff {A B : Type} (Δ : List Type) (F₁ : HList Δ → A) (F₂ : HList Δ → B)
    (Q : A → B → Prop) :
    Alts.all (shape := [Δ]) (Alts.map (shape := [Δ]) (fun p => Q p.1 p.2)
      (Alts.zip (shape := [Δ]) ⟨HList.curry Δ F₁, ()⟩ ⟨HList.curry Δ F₂, ()⟩)) ↔
    ∀ xs, Q (F₁ xs) (F₂ xs) := by
  show Fn.all (Fn.map (fun p => Q p.1 p.2) (Fn.zip (HList.curry Δ F₁) (HList.curry Δ F₂))) ∧ True ↔ _
  rw [Fn.zip_curry, Fn.map_curry, Fn.all_curry, and_true]

/-- `h ▸ x` is `x` -/
theorem heq_cast_eq {A B : Type} (h : A = B) (x : A) : HEq (h ▸ x) x := by subst h; rfl

/-- The alternatives computing the words of a structure and the alternatives of its
projection, related pointwise: the one field is a slice of the words of the fields -/
theorem alts_all_single (W' : WEnv N) (vs₀ : List Layout) (f n start : Nat) :
    ∀ (V : List (List (Ty N))) (h1 : V.length = 1)
      (g : (Tys.denote W'.env (V.getD 0 [])).getD f Unit → List L.Word),
      (∀ fs : HList (Tys.denote W'.env (V.getD 0 [])),
        ((wordsFields W' vs₀ (V.getD 0 []) fs).drop start).take n = g (HList.getD f fs)) →
      Alts.all (Alts.map (fun p => (p.1.drop start).take n = g p.2)
        (Alts.zip (alts W' false 0 0 V [vs₀]) (Alts.structAlt W'.env V h1 f))) := by
  intro V h1 g hpt
  obtain ⟨Δ₀, rfl⟩ := List.length_eq_one_iff.mp h1
  unfold_alts
  simp only [Alts.structAlt]
  refine (alts_all_single_iff (Tys.denote W'.env Δ₀) _ _ (fun (a : List L.Word) b => (a.drop start).take n = g b)).mpr
    (fun fs => ?_)
  simp only [zeros, List.replicate_zero, List.nil_append, Layout.sizess, List.append_nil,
    Bool.false_eq_true, ↓reduceIte]
  exact hpt fs

/-- The words of the projection of a structure, from the words of the structure: both go
through the eliminator (the projection by `ProjFn.proj_elim`, the words by definition),
whose alternatives are related pointwise (naturality, `elim_rel`) -/
theorem proj_words_single (T : TypeRef N) [el : ElimFn N T] (f : Nat)
    (W' : WEnv N) (vs₀ : List Layout) (h1 : (TypeRef.variants T).length = 1)
    (x : TypeRef.denote T W'.env) (n start : Nat)
    (g : (Tys.denote W'.env ((TypeRef.variants T).getD 0 [])).getD f Unit → List L.Word)
    (hpt : ∀ fs : HList (Tys.denote W'.env ((TypeRef.variants T).getD 0 [])),
      ((wordsFields W' vs₀ ((TypeRef.variants T).getD 0 []) fs).drop start).take n = g (HList.getD f fs)) :
    ((el.elim W'.env x (alts W' false 0 0 (TypeRef.variants T) [vs₀])).drop start).take n =
      g (el.elim W'.env x (Alts.structAlt W'.env (TypeRef.variants T) h1 f)) :=
  elim_rel (el.elim W'.env) (el.elim_map W'.env) (fun (a : List L.Word) b => (a.drop start).take n = g b) x _ _
    (alts_all_single W' vs₀ f n start (TypeRef.variants T) h1 g hpt)

/-- The statement of the expression theorem, for the expressions of size at most `n` -/
def ExprP (n : Nat) : Prop :=
  ∀ {Γ : List (Ty N)} {τ : Ty N} (e : IExpr N F G (W₀.instW R C).env Γ τ), sizeOf e ≤ n →
    ∀ (env : Env N (W₀.instW R C).env Γ), CtxRel (W₀.instW R C) st.resolve ctx env loc →
    e.simple = true → e.std → ∀ (v : Val N), expr st ctx e = .ok v →
    ∀ (l : Layout), layout st.resolve τ = .ok l →
    v.stmts = [] ∧ v.st = st ∧ v.vals.all pureE = true ∧
      v.vals.map (pval loc) = words (W₀.instW R C) l τ (e.denote env)

def ExprsP (n : Nat) : Prop :=
  ∀ {Γ : List (Ty N)} {tys : List (Ty N)} (es : IExprs N F G (W₀.instW R C).env Γ tys), sizeOf es ≤ n →
    ∀ (env : Env N (W₀.instW R C).env Γ), CtxRel (W₀.instW R C) st.resolve ctx env loc →
    es.simple = true → es.std → ∀ (v : Val N), exprs st ctx es = .ok v →
    ∀ (ls : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls →
    v.stmts = [] ∧ v.st = st ∧ v.vals.all pureE = true ∧
      v.vals.map (pval loc) = wordsEnvL (W₀.instW R C) ls tys (es.denote env)

def CondP (n : Nat) : Prop :=
  ∀ {Γ : List (Ty N)} (c : ICond N F G (W₀.instW R C).env Γ), sizeOf c ≤ n →
    ∀ (env : Env N (W₀.instW R C).env Γ), CtxRel (W₀.instW R C) st.resolve ctx env loc →
    c.simple = true → c.std → ∀ (cnd : L.Cond) (st' : St N) (ss : List L.Stmt),
    cond st ctx c = .ok (cnd, st', ss) →
    ss = [] ∧ st' = st ∧ pureC cnd = true ∧
      cval loc cnd = @decide (c.denote env).prop (c.denote env).dec

def CondWP (n : Nat) : Prop :=
  ∀ {Γ : List (Ty N)} (c : ICond N F G (W₀.instW R C).env Γ), sizeOf c ≤ n →
    ∀ (env : Env N (W₀.instW R C).env Γ), CtxRel (W₀.instW R C) st.resolve ctx env loc →
    c.simple = true → c.std → ∀ (e : L.Expr) (st' : St N) (ss : List L.Stmt),
    condW st ctx c = .ok (e, st', ss) →
    ss = [] ∧ st' = st ∧ pureE e = true ∧
      pval loc e = boolWord (@decide (c.denote env).prop (c.denote env).dec)

include hplat hres hresC in
theorem expr_correct_aux : ∀ (n : Nat),
    ExprP (F := F) (G := G) W₀ R C st ctx loc n ∧ ExprsP (F := F) (G := G) W₀ R C st ctx loc n ∧
      CondP (F := F) (G := G) W₀ R C st ctx loc n ∧ CondWP (F := F) (G := G) W₀ R C st ctx loc n
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Γ τ e hn; cases e <;> simp at hn
    · intro Γ tys es hn; cases es <;> simp at hn
    · intro Γ c hn; cases c <;> simp at hn
    · intro Γ c hn; cases c <;> simp at hn
  | n + 1 => by
    obtain ⟨ihe, ihes, ihc, ihcw⟩ := expr_correct_aux n
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Γ τ e hsz env hctx hs hstd v h l hl
      cases e with
      | var x =>
          obtain ⟨ls, hls, hw⟩ := hctx x l hl
          simp only [expr, lookup, hls, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
          cases h
          refine ⟨rfl, rfl, ?_, ?_⟩
          · simp [vars, List.all_map, pureE]
          · simp only [vars, List.map_map, IExpr.denote]
            rw [← hw]; rfl
      | uscalarLit ty n hn =>
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i hc
            simp only [Pure.pure, Except.pure] at h
            cases h
            have hb := check64_ok _ hc
            rw [layout_eq R C st hres] at hl
            obtain ⟨rfl, _⟩ := layoutAt_scalar _ _ _ hl
            refine ⟨rfl, rfl, rfl, ?_⟩
            unfold_words
            simp only [List.map, pval_word, IExpr.denote, scalarWord_uscalarLit hplat ty hb n hn]
      | iscalarLit ty n hn =>
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i hc
            simp only [Pure.pure, Except.pure] at h
            cases h
            have hb := check64_ok _ hc
            rw [layout_eq R C st hres] at hl
            obtain ⟨rfl, _⟩ := layoutAt_scalar _ _ _ hl
            refine ⟨rfl, rfl, rfl, ?_⟩
            unfold_words
            simp only [List.map, pval_word, IExpr.denote, scalarWord_iscalarLit hplat ty hb n hn]
      | boolLit b =>
          simp only [expr, Pure.pure, Except.pure] at h
          cases h
          rw [layout_eq R C st hres] at hl
          obtain rfl := layoutAt_bool _ _ hl
          refine ⟨rfl, rfl, rfl, ?_⟩
          unfold_words
          cases b <;> simp [IExpr.denote, pval, word, boolWord]
      | unitLit =>
          simp only [expr, Pure.pure, Except.pure] at h
          cases h
          rw [layout_eq R C st hres] at hl
          obtain rfl := layoutAt_unit _ _ hl
          refine ⟨rfl, rfl, rfl, ?_⟩
          unfold_words; rfl
      | scalarBitop op ty a b =>
          simp only [IExpr.simple, Bool.and_eq_true] at hs
          simp only [IExpr.std] at hstd
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i hc
            have hb := check64_ok _ hc
            split at h
            · cases h
            · rename_i va hva
              obtain ⟨hsa, hsta, hpa, hwa⟩ := ihe a (by simp at hsz; omega) env hctx hs.1 hstd.1 va hva .word
                (by rw [layout_eq R C st hres]; exact layoutAt_scalar_ok _ _ hb)
              rw [hsta] at h
              split at h
              · cases h
              · rename_i vb hvb
                obtain ⟨hsb, hstb, hpb, hwb⟩ := ihe b (by simp at hsz; omega) env hctx hs.2 hstd.2 vb hvb .word
                  (by rw [layout_eq R C st hres]; exact layoutAt_scalar_ok _ _ hb)
                split at h
                · cases h
                · rename_i r hr
                  obtain ⟨a', b', st', ss⟩ := r
                  obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st' ss hr
                  simp only [Pure.pure, Except.pure] at h
                  cases h
                  rw [layout_eq R C st hres] at hl
                  obtain ⟨rfl, _⟩ := layoutAt_scalar _ _ _ hl
                  rw [ha'] at hwa hpa; rw [hb'] at hwb hpb
                  simp only [List.map, List.all_cons, List.all_nil, Bool.and_true] at hwa hwb hpa hpb
                  simp only [words] at hwa hwb ⊢
                  simp only [List.cons.injEq, and_true] at hwa hwb
                  refine ⟨by rw [hsa, hsb]; rfl, hstb, by simp [pureE, hpa, hpb], ?_⟩
                  simp only [List.map, pval, hwa, hwb, IExpr.denote, scalarWord_bitop hplat op ty hb]
      | bitNot ty a =>
          simp only [IExpr.simple] at hs
          simp only [IExpr.std] at hstd
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i hc
            have hb := check64_ok _ hc
            split at h
            · cases h
            · rename_i va hva
              obtain ⟨hsa, hsta, hpa, hwa⟩ := ihe a (by simp at hsz; omega) env hctx hs hstd va hva .word
                (by rw [layout_eq R C st hres]; exact layoutAt_scalar_ok _ _ hb)
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', st', ss⟩ := r
                obtain ⟨ha', rfl, rfl⟩ := one_ok va a' st' ss hr
                simp only [Pure.pure, Except.pure] at h
                cases h
                rw [layout_eq R C st hres] at hl
                obtain ⟨rfl, _⟩ := layoutAt_scalar _ _ _ hl
                rw [ha'] at hwa hpa
                simp only [List.map, List.all_cons, List.all_nil, Bool.and_true] at hwa hpa
                simp only [words] at hwa ⊢
                simp only [List.cons.injEq, and_true] at hwa
                refine ⟨hsa, hsta, by simp [pureE, hpa, pureE_word], ?_⟩
                simp only [List.map, pval, hwa, pval_word, IExpr.denote, scalarWord_bitNot hplat ty hb]
                rfl
      | cast src tgt a =>
          simp only [IExpr.simple] at hs
          simp only [IExpr.std] at hstd
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i hcs
            have hbs := check64_ok _ hcs
            split at h
            · cases h
            · rename_i hct
              have hbt := check64_ok _ hct
              split at h
              · cases h
              · rename_i va hva
                obtain ⟨hsa, hsta, hpa, hwa⟩ := ihe a (by simp at hsz; omega) env hctx hs hstd va hva .word
                  (by rw [layout_eq R C st hres]; exact layoutAt_scalar_ok _ _ hbs)
                split at h
                · cases h
                · rename_i r hr
                  obtain ⟨a', st', ss⟩ := r
                  obtain ⟨ha', rfl, rfl⟩ := one_ok va a' st' ss hr
                  simp only [Pure.pure, Except.pure] at h
                  cases h
                  rw [layout_eq R C st hres] at hl
                  obtain ⟨rfl, _⟩ := layoutAt_scalar _ _ _ hl
                  rw [ha'] at hwa hpa
                  simp only [List.map, List.all_cons, List.all_nil, Bool.and_true] at hwa hpa
                  simp only [words] at hwa ⊢
                  simp only [List.cons.injEq, and_true] at hwa
                  refine ⟨hsa, hsta, by simp [pureE_norm _ _ hpa], ?_⟩
                  simp only [List.map, pval_norm, hwa, IExpr.denote, scalarWord_cast hplat src tgt hbs hbt]
      | castFromBool tgt a =>
          simp only [IExpr.simple] at hs
          simp only [IExpr.std] at hstd
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i hct
            have hbt := check64_ok _ hct
            obtain ⟨hsa, hsta, hpa, hwa⟩ := ihe a (by simp at hsz; omega) env hctx hs hstd v h .word
              (by rw [layout_eq R C st hres]; rfl)
            rw [layout_eq R C st hres] at hl
            obtain ⟨rfl, _⟩ := layoutAt_scalar _ _ _ hl
            refine ⟨hsa, hsta, hpa, ?_⟩
            rw [hwa]
            unfold_words
            simp only [IExpr.denote, scalarWord_castFromBool hplat tgt hbt]
      | boolBinop op a b =>
          simp only [IExpr.simple, Bool.and_eq_true] at hs
          simp only [IExpr.std] at hstd
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i va hva
            obtain ⟨hsa, hsta, hpa, hwa⟩ := ihe a (by simp at hsz; omega) env hctx hs.1 hstd.1 va hva .word
              (by rw [layout_eq R C st hres]; rfl)
            rw [hsta] at h
            split at h
            · cases h
            · rename_i vb hvb
              obtain ⟨hsb, hstb, hpb, hwb⟩ := ihe b (by simp at hsz; omega) env hctx hs.2 hstd.2 vb hvb .word
                (by rw [layout_eq R C st hres]; rfl)
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st', ss⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st' ss hr
                simp only [Pure.pure, Except.pure] at h
                cases h
                rw [layout_eq R C st hres] at hl
                obtain rfl := layoutAt_bool _ _ hl
                rw [ha'] at hwa hpa; rw [hb'] at hwb hpb
                simp only [List.map, List.all_cons, List.all_nil, Bool.and_true] at hwa hwb hpa hpb
                simp only [words] at hwa hwb ⊢
                simp only [List.cons.injEq, and_true] at hwa hwb
                refine ⟨by rw [hsa, hsb]; rfl, hstb, by simp [pureE, hpa, hpb], ?_⟩
                simp only [List.map, pval, hwa, hwb, IExpr.denote]
                cases op <;> simp only [BoolBinop.denote, boolop, L.BinOp.eval, boolWord_and, boolWord_or,
                  boolWord_xor]
      | boolNot a =>
          simp only [IExpr.simple] at hs
          simp only [IExpr.std] at hstd
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i va hva
            obtain ⟨hsa, hsta, hpa, hwa⟩ := ihe a (by simp at hsz; omega) env hctx hs hstd va hva .word
              (by rw [layout_eq R C st hres]; rfl)
            split at h
            · cases h
            · rename_i r hr
              obtain ⟨a', st', ss⟩ := r
              obtain ⟨ha', rfl, rfl⟩ := one_ok va a' st' ss hr
              simp only [Pure.pure, Except.pure] at h
              cases h
              rw [layout_eq R C st hres] at hl
              obtain rfl := layoutAt_bool _ _ hl
              rw [ha'] at hwa hpa
              simp only [List.map, List.all_cons, List.all_nil, Bool.and_true] at hwa hpa
              simp only [words] at hwa ⊢
              simp only [List.cons.injEq, and_true] at hwa
              refine ⟨hsa, hsta, by simp [pureE, hpa, pureE_word], ?_⟩
              simp only [List.map, pval, hwa, pval_word, IExpr.denote, L.BinOp.eval, decide_not, boolWord_not]
              rfl
      | bne a b =>
          rename_i α inst
          simp only [IExpr.simple, Bool.and_eq_true] at hs
          obtain ⟨hcmp, hbeq, hstda, hstdb⟩ := hstd
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i sg hsg
            have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
            split at h
            · cases h
            · rename_i va hva
              obtain ⟨hsa, hsta, hpa, hwa⟩ := ihe a (by simp at hsz; omega) env hctx hs.1 hstda va hva .word hlα
              rw [hsta] at h
              split at h
              · cases h
              · rename_i vb hvb
                obtain ⟨hsb, hstb, hpb, hwb⟩ := ihe b (by simp at hsz; omega) env hctx hs.2 hstdb vb hvb .word hlα
                split at h
                · cases h
                · rename_i r hr
                  obtain ⟨a', b', st', ss⟩ := r
                  obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st' ss hr
                  simp only [Pure.pure, Except.pure] at h
                  cases h
                  rw [layout_eq R C st hres] at hl
                  obtain rfl := layoutAt_bool _ _ hl
                  rw [ha'] at hwa hpa; rw [hb'] at hwb hpb
                  simp only [List.map, List.all_cons, List.all_nil, Bool.and_true] at hwa hwb hpa hpb
                  refine ⟨by rw [hsa, hsb]; rfl, hstb, by simp [pureE, hpa, hpb], ?_⟩
                  simp only [List.map, pval, IExpr.denote]
                  unfold_words
                  rw [bne_words hplat W₀ R C st hres α hcmp inst hbeq sg hsg (a.denote env) (b.denote env)
                    (pval loc a') (pval loc b') hwa hwb]
      | decide c =>
          simp only [IExpr.simple] at hs
          simp only [IExpr.std] at hstd
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i r hr
            obtain ⟨e', st', ss⟩ := r
            obtain ⟨hss, hst', hp, hw⟩ := ihcw c (by simp at hsz; omega) env hctx hs hstd e' st' ss hr
            simp only [Pure.pure, Except.pure] at h
            cases h
            rw [layout_eq R C st hres] at hl
            obtain rfl := layoutAt_bool _ _ hl
            refine ⟨hss, hst', by simp [hp], ?_⟩
            unfold_words
            simp only [List.map, hw, IExpr.denote]
      | tuple es =>
          rename_i tys
          simp only [IExpr.simple] at hs
          simp only [IExpr.std] at hstd
          rw [layout_eq R C st hres] at hl
          simp only [subst] at hl
          obtain ⟨ls, rfl, hls⟩ := layoutAt_tuple _ _ _ hl
          obtain ⟨hss, hst', hp, hw⟩ := ihes es (by simp at hsz; omega) env hctx hs hstd v (by simpa [expr] using h) ls hls
          refine ⟨hss, hst', hp, ?_⟩
          unfold_words
          simp only [IExpr.denote, hw]
          rw [wordsTuple_toTuple _ ls _ _ (by rw [layoutsAt_length _ _ _ hls, substs_eq_map, List.length_map])]
      | ctor T vi targs cargs fields hf args =>
          rename_i el ct
          simp only [IExpr.simple] at hs
          simp only [IExpr.std] at hstd
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i as has
            split at h
            · cases h
            · rename_i r hadt
              obtain ⟨tagged, vs⟩ := r
              have hlay := adtLayout_ok _ _ _ _ _ _ hadt
              rw [hlay] at hl
              simp only [Except.ok.injEq] at hl
              subst hl
              rw [layout_eq R C st hres] at hlay
              simp only [subst] at hlay
              obtain ⟨hrep, vs, he, hvs⟩ := layoutAt_adt _ _ _ _ _ hlay
              simp only [Layout.adt.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              split at h
              · cases h
              · rename_i hvi
                simp only [resolveArgs_eq st R C hres hresC] at h
                split at h
                · cases h
                · rename_i u hchk
                  simp only [Pure.pure, Except.pure] at h
                  cases h
                  have hvlen := mapE_length _ _ _ hvs
                  have hvi' : vi < T.variants.length := by rw [hvlen] at hvi; omega
                  have hvi'' : vi < vs.length := by omega
                  obtain ⟨hlen, hk⟩ := checkTys_ok st _ _ hchk
                  simp only [fieldsOf, List.length_map] at hlen
                  have hk' : ∀ (k : Nat) (hk : k < fields.length) (hk' : k < (T.variants.getD vi []).length),
                      st.resolve fields[k] = subst (substs R C targs) (cargs.map (substCArg C)) (T.variants.getD vi [])[k] := by
                    intro k hk1 hk2
                    have := hk k hk1 (by simp only [fieldsOf, List.length_map]; exact hk2)
                    simpa [fieldsOf] using this
                  have hvsk : mapE (fun φ => layoutF (maxDepth - 1) (subst (substs R C targs) (cargs.map (substCArg C)) φ))
                      (T.variants.getD vi []) = .ok vs[vi] := by
                    rw [List.getD_eq_getElem _ _ hvi']
                    exact mapE_ok_getElem _ _ _ hvs vi hvi' hvi''
                  obtain ⟨hsa, hsta, hpa, hwa⟩ := ihes args (by simp at hsz; omega) env hctx hs hstd as has vs[vi]
                    (layoutsAt_of_checked R C st hres targs cargs fields _ _ hlen hk' hvsk)
                  refine ⟨hsa, hsta, ctorVals_pure _ _ _ _ hpa, ?_⟩
                  rw [ctorVals_map, hwa]
                  simp only [IExpr.denote]
                  unfold_words
                  rw [elimWords_canon T, elim_apply_ctor T vi _ hvi']
                  erw [getV_alts ((W₀.instW R C).inst targs cargs (fun l' t y =>
                      if _ : sizeOf l' < sizeOf vs then words (W₀.instW R C) l' t y else []))
                    _ _ _ _ _ _ hvi' hvlen.symm, Fn.apply_curry]
                  rw [List.getD_eq_getElem _ _ hvi'', Nat.zero_add, Nat.zero_add]
                  congr 1
                  congr 1
                  exact (wordsFields_ctor W₀ R C st hres targs cargs _ vs[vi] fields _ hlen hk'
                    (fun l' t y hl' => by
                      have hlt : sizeOf l' < sizeOf vs := by
                        have := List.sizeOf_lt_of_mem (List.getElem_mem hvi''); omega
                      simp only [hlt, ↓reduceDIte])
                    (args.denote env) _ (eqRec_heq _ _).symm).symm
      | proj T f targs cargs τ hp e =>
          rename_i el pj
          simp only [IExpr.simple] at hs
          simp only [IExpr.std] at hstd
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i ve hve
            split at h
            · cases h
            · rename_i r hadt
              obtain ⟨tagged, vs⟩ := r
              have hlay := adtLayout_ok _ _ _ _ _ _ hadt
              have hlay' := hlay
              rw [layout_eq R C st hres] at hlay'
              simp only [subst] at hlay'
              obtain ⟨hrep, vs', he, hvs⟩ := layoutAt_adt _ _ _ _ _ hlay'
              simp only [Layout.adt.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              split at h
              · cases h
              · rename_i hnt
                split at h
                · cases h
                · rename_i hfl
                  simp only [resolveArgs_eq st R C hres hresC] at h
                  split at h
                  · cases h
                  · rename_i u hchk
                    simp only [Pure.pure, Except.pure] at h
                    cases h
                    -- a structure: one variant
                    have hne : T.variants ≠ [] := by
                      intro hnil
                      cases T with
                      | builtin b => cases b <;> simp_all [TypeRef.representable, TypeRef.variants, BuiltinTy.variants]
                      | crate T => simp_all [TypeRef.representable, TypeRef.variants]
                    have h1 : T.variants.length = 1 := by
                      simp only [decide_eq_true_eq, not_lt] at hnt
                      have := List.length_pos_of_ne_nil hne
                      omega
                    have hvlen := mapE_length _ _ _ hvs
                    obtain ⟨vs₀, rfl⟩ := List.length_eq_one_iff.mp (by rw [hvlen, h1] : vs.length = 1)
                    have hvs₀ : mapE (fun φ => layoutF (maxDepth - 1) (subst (substs R C targs) (cargs.map (substCArg C)) φ))
                        (T.variants.getD 0 []) = .ok vs₀ := by
                      rw [List.getD_eq_getElem _ _ (by omega)]
                      exact mapE_ok_getElem _ _ _ hvs 0 (by omega) (by simp)
                    have hvs₀len := mapE_length _ _ _ hvs₀
                    simp only [List.getD_cons_zero] at hfl
                    have hf' : f < vs₀.length := by omega
                    have hΔ' : f < (T.variants.getD 0 []).length := by omega
                    have hchk' := checkTy_ok st _ _ hchk
                    simp only [fieldsOf, List.getD_eq_getElem _ _ (by simpa using hΔ' : f < ((T.variants.getD 0 []).map _).length),
                      List.getElem_map] at hchk'
                    have hlf : layoutF (maxDepth - 1) (subst (substs R C targs) (cargs.map (substCArg C)) (T.variants.getD 0 [])[f]) = .ok vs₀[f] :=
                      mapE_ok_getElem _ _ _ hvs₀ f hΔ' hf'
                    have hl' : l = vs₀[f] := by
                      rw [hres] at hchk'
                      rw [layout_eq R C st hres, hchk', show layoutAt (layoutF (maxDepth - 1)) _ = .ok vs₀[f] from layoutF_mono _ _ _ hlf] at hl
                      simp only [Except.ok.injEq] at hl; exact hl.symm
                    subst hl'
                    obtain ⟨hse, hste, hpe, hwe⟩ := ihe e (by simp at hsz; omega) env hctx hs hstd ve hve _ hlay
                    refine ⟨hse, hste, List.all_eq_true.mpr (fun e' he' => List.all_eq_true.mp hpe e'
                      (List.mem_of_mem_drop (List.mem_of_mem_take he'))), ?_⟩
                    rw [List.map_take, List.map_drop, hwe]
                    simp only [IExpr.denote, variantOffset, List.take_zero, List.map_nil, List.sum_nil,
                      Nat.add_zero, List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                    rw [pj.proj_elim _ _ h1]
                    simp only [words]
                    rw [elimWords_canon T]
                    rw [show decide (T.variants.length > 1) = false by simp [h1]]
                    rw [List.getD_eq_getElem _ _ (by simpa using hf' : f < (vs₀.map Layout.size).length), List.getElem_map,
                      ← List.map_take, ← Layout.sizes_eq]
                    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                    erw [proj_words_single T f ((W₀.instW R C).inst targs cargs (fun l' t y =>
                        if _ : sizeOf l' < sizeOf [vs₀] then words (W₀.instW R C) l' t y else [])) vs₀ h1
                      (e.denote env) vs₀[f].size (Layout.sizes (vs₀.take f)) (fun y => words (W₀.instW R C) vs₀[f] τ (hp ▸ y))
                      (fun fs => ?_)]
                    rw [wordsFields_drop_take _ vs₀ _ fs f hf' hΔ'
                      (fun k hk hk' y => words_field_length W₀ R C st hres targs cargs _ vs₀[k]
                        (fun l' t y hl' => by
                          have hlt : sizeOf l' < sizeOf [vs₀] := by
                            have := List.sizeOf_lt_of_mem (List.getElem_mem hk); simp; omega
                          simp only [hlt, ↓reduceDIte]) _ _ (mapE_ok_getElem _ _ _ hvs₀ k hk' hk) y)
                      (cast (tys_getD_eq _ _ f hΔ') (HList.getD f fs)) (cast_heq _ _).symm]
                    exact words_field W₀ R C st hres targs cargs _ vs₀[f]
                      (fun l' t y hl' => by
                        have hlt : sizeOf l' < sizeOf [vs₀] := by
                          have := List.sizeOf_lt_of_mem (List.getElem_mem hf'); simp; omega
                        simp only [hlt, ↓reduceDIte]) _ τ hchk' (hp ▸ HList.getD f fs) _
                      ((heq_cast_eq hp (HList.getD f fs)).trans (cast_heq _ _).symm)
      | continue_ α β e =>
          simp only [IExpr.simple] at hs
          simp only [IExpr.std] at hstd
          rw [layout_eq R C st hres] at hl
          simp only [subst] at hl
          obtain ⟨la, lb, rfl, ha, hb⟩ := layoutAt_cf _ _ _ _ hl
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i ve hve
            obtain ⟨hss, hst', hp, hw⟩ := ihe e (by simp at hsz; omega) env hctx hs hstd ve hve la (by rw [layout_eq R C st hres]; exact ha)
            simp only [slots, layout_eq R C st hres, hb, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
            cases h
            refine ⟨hss, hst', by simp [hp, List.all_replicate, pureE_word], ?_⟩
            simp only [IExpr.denote, List.map_cons, List.map_append, List.map_replicate, hw, pval_word]
            simp only [words, zeros]
            try rfl
      | break_ α β e =>
          simp only [IExpr.simple] at hs
          simp only [IExpr.std] at hstd
          rw [layout_eq R C st hres] at hl
          simp only [subst] at hl
          obtain ⟨la, lb, rfl, ha, hb⟩ := layoutAt_cf _ _ _ _ hl
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i ve hve
            obtain ⟨hss, hst', hp, hw⟩ := ihe e (by simp at hsz; omega) env hctx hs hstd ve hve lb (by rw [layout_eq R C st hres]; exact hb)
            simp only [slots, layout_eq R C st hres, ha, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
            cases h
            refine ⟨hss, hst', by simp [hp, List.all_replicate, pureE_word], ?_⟩
            simp only [IExpr.denote, List.map_cons, List.map_append, List.map_replicate, hw, pval_word]
            simp only [words, zeros]
            try rfl
      | appVar f a => simp [IExpr.simple] at hs
      | ite c t e => simp [IExpr.simple] at hs
      | array τ k hk es => simp [IExpr.simple] at hs
      | global g targs cargs τ hg => simp [IExpr.simple] at hs
      | call f targs cargs inputs output h₁ h₂ args => simp [IExpr.simple] at hs
    · intro Γ tys es hsz env hctx hs hstd v h ls hls
      cases es with
      | nil =>
        simp only [exprs, Pure.pure, Except.pure] at h
        cases h
        obtain rfl := layoutsAt_nil _ _ hls
        exact ⟨rfl, rfl, rfl, rfl⟩
      | cons e es =>
        simp only [IExprs.simple, Bool.and_eq_true] at hs
        simp only [IExprs.std] at hstd
        simp only [substs] at hls
        obtain ⟨l, ls', rfl, hl, hls'⟩ := layoutsAt_cons _ _ _ _ hls
        simp only [exprs, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i ve hve
          obtain ⟨hse, hste, hpe, hwe⟩ := ihe e (by simp at hsz; omega) env hctx hs.1 hstd.1 ve hve l
            (by rw [layout_eq R C st hres]; exact hl)
          rw [hste] at h
          split at h
          · cases h
          · rename_i ves hves
            obtain ⟨hses, hstes, hpes, hwes⟩ := ihes es (by simp at hsz; omega) env hctx hs.2 hstd.2 ves hves ls' hls'
            simp only [Pure.pure, Except.pure] at h
            cases h
            refine ⟨by rw [hse, hses]; rfl, hstes, by simp [hpe, hpes], ?_⟩
            simp only [List.map_append, hwe, hwes, IExprs.denote, wordsEnvL]
    · intro Γ c hsz env hctx hs hstd cnd st' ss h
      cases c with
      | bool b =>
        simp only [ICond.simple] at hs
        simp only [ICond.std] at hstd
        simp only [CompileL.cond, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i vb hvb
          obtain ⟨hsb, hstb, hpb, hwb⟩ := ihe b (by simp at hsz; omega) env hctx hs hstd vb hvb .word
            (by rw [layout_eq R C st hres]; rfl)
          split at h
          · cases h
          · rename_i r hr
            obtain ⟨b', st₁, ss₁⟩ := r
            obtain ⟨hb', rfl, rfl⟩ := one_ok vb b' st₁ ss₁ hr
            simp only [Pure.pure, Except.pure] at h
            cases h
            rw [hb'] at hwb hpb
            simp only [List.map, List.all_cons, List.all_nil, Bool.and_true, words, List.cons.injEq,
              and_true] at hwb hpb
            refine ⟨hsb, hstb, by simp [pureC, hpb, pureE_word], ?_⟩
            simp only [cval, L.Cmp.eval, hwb, pval_word, ICond.denote]
            cases b.denote env <;> rfl
      | not c =>
        simp only [ICond.simple] at hs
        simp only [ICond.std] at hstd
        simp only [CompileL.cond, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i r hr
          obtain ⟨c', st₁, ss₁⟩ := r
          obtain ⟨hss, hst₁, hp, hw⟩ := ihc c (by simp at hsz; omega) env hctx hs hstd c' st₁ ss₁ hr
          simp only [Pure.pure, Except.pure] at h
          cases h
          refine ⟨hss, hst₁, by simp [pureC, hp], ?_⟩
          simp only [cval, hw]
          rw [show (ICond.not c).denote env = ⟨¬ (c.denote env).prop, @instDecidableNot _ (c.denote env).dec⟩
            from by simp only [ICond.denote]]
          exact (@decide_not _ (c.denote env).dec (@instDecidableNot _ (c.denote env).dec)).symm
      | eq a b =>
        rename_i α inst
        simp only [ICond.simple, Bool.and_eq_true] at hs
        obtain ⟨hcmp, hstda, hstdb⟩ := hstd
        simp only [CompileL.cond, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i va hva
          split at h
          · cases h
          · rename_i vb hvb
            simp only [cmpVals, Bind.bind, Except.bind] at h
            split at h
            · cases h
            · rename_i sg hsg
              have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
              obtain ⟨hsa, hsta, hpa, hwa⟩ := ihe a (by simp at hsz; omega) env hctx hs.1 hstda va hva .word hlα
              rw [hsta] at hvb
              obtain ⟨hsb, hstb, hpb, hwb⟩ := ihe b (by simp at hsz; omega) env hctx hs.2 hstdb vb hvb .word hlα
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st₁, ss₁⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                rw [ha'] at hwa hpa; rw [hb'] at hwb hpb
                simp only [List.map, List.all_cons, List.all_nil, Bool.and_true] at hwa hwb hpa hpb
                refine ⟨by rw [hsa, hsb]; rfl, hstb, by simp [pureC, hpa, hpb], ?_⟩
                simp only [cval, ICond.denote]
                exact cmp_eq_words hplat W₀ R C st hres α hcmp sg hsg _ _ _ _ _ hwa hwb
      | lt a b =>
        rename_i α ord inst
        simp only [ICond.simple, Bool.and_eq_true] at hs
        obtain ⟨hcmp, hord, hstda, hstdb⟩ := hstd
        simp only [CompileL.cond, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i va hva
          split at h
          · cases h
          · rename_i vb hvb
            simp only [cmpVals, Bind.bind, Except.bind] at h
            split at h
            · cases h
            · rename_i sg hsg
              have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
              obtain ⟨hsa, hsta, hpa, hwa⟩ := ihe a (by simp at hsz; omega) env hctx hs.1 hstda va hva .word hlα
              rw [hsta] at hvb
              obtain ⟨hsb, hstb, hpb, hwb⟩ := ihe b (by simp at hsz; omega) env hctx hs.2 hstdb vb hvb .word hlα
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st₁, ss₁⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                rw [ha'] at hwa hpa; rw [hb'] at hwb hpb
                simp only [List.map, List.all_cons, List.all_nil, Bool.and_true] at hwa hwb hpa hpb
                refine ⟨by rw [hsa, hsb]; rfl, hstb, by simp [pureC, hpa, hpb], ?_⟩
                simp only [cval, ICond.denote]
                exact cmp_lt_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ hwa hwb
      | le a b =>
        rename_i α ord inst
        simp only [ICond.simple, Bool.and_eq_true] at hs
        obtain ⟨hcmp, hord, hstda, hstdb⟩ := hstd
        simp only [CompileL.cond, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i va hva
          split at h
          · cases h
          · rename_i vb hvb
            simp only [cmpVals, Bind.bind, Except.bind] at h
            split at h
            · cases h
            · rename_i sg hsg
              have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
              obtain ⟨hsa, hsta, hpa, hwa⟩ := ihe a (by simp at hsz; omega) env hctx hs.1 hstda va hva .word hlα
              rw [hsta] at hvb
              obtain ⟨hsb, hstb, hpb, hwb⟩ := ihe b (by simp at hsz; omega) env hctx hs.2 hstdb vb hvb .word hlα
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st₁, ss₁⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                rw [ha'] at hwa hpa; rw [hb'] at hwb hpb
                simp only [List.map, List.all_cons, List.all_nil, Bool.and_true] at hwa hwb hpa hpb
                refine ⟨by rw [hsa, hsb]; rfl, hstb, by simp [pureC, hpa, hpb], ?_⟩
                simp only [cval, ICond.denote]
                exact cmp_le_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ hwa hwb
      | gt a b =>
        rename_i α ord inst
        simp only [ICond.simple, Bool.and_eq_true] at hs
        obtain ⟨hcmp, hord, hstda, hstdb⟩ := hstd
        simp only [CompileL.cond, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i va hva
          split at h
          · cases h
          · rename_i vb hvb
            simp only [cmpVals, Bind.bind, Except.bind] at h
            split at h
            · cases h
            · rename_i sg hsg
              have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
              obtain ⟨hsa, hsta, hpa, hwa⟩ := ihe a (by simp at hsz; omega) env hctx hs.1 hstda va hva .word hlα
              rw [hsta] at hvb
              obtain ⟨hsb, hstb, hpb, hwb⟩ := ihe b (by simp at hsz; omega) env hctx hs.2 hstdb vb hvb .word hlα
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st₁, ss₁⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                simp only [↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                rw [ha'] at hwa hpa; rw [hb'] at hwb hpb
                simp only [List.map, List.all_cons, List.all_nil, Bool.and_true] at hwa hwb hpa hpb
                refine ⟨by rw [hsa, hsb]; rfl, hstb, by simp [pureC, hpa, hpb], ?_⟩
                simp only [cval, ICond.denote, GT.gt]
                exact cmp_lt_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ hwb hwa
      | ge a b =>
        rename_i α ord inst
        simp only [ICond.simple, Bool.and_eq_true] at hs
        obtain ⟨hcmp, hord, hstda, hstdb⟩ := hstd
        simp only [CompileL.cond, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i va hva
          split at h
          · cases h
          · rename_i vb hvb
            simp only [cmpVals, Bind.bind, Except.bind] at h
            split at h
            · cases h
            · rename_i sg hsg
              have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
              obtain ⟨hsa, hsta, hpa, hwa⟩ := ihe a (by simp at hsz; omega) env hctx hs.1 hstda va hva .word hlα
              rw [hsta] at hvb
              obtain ⟨hsb, hstb, hpb, hwb⟩ := ihe b (by simp at hsz; omega) env hctx hs.2 hstdb vb hvb .word hlα
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st₁, ss₁⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                simp only [↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                rw [ha'] at hwa hpa; rw [hb'] at hwb hpb
                simp only [List.map, List.all_cons, List.all_nil, Bool.and_true] at hwa hwb hpa hpb
                refine ⟨by rw [hsa, hsb]; rfl, hstb, by simp [pureC, hpa, hpb], ?_⟩
                simp only [cval, ICond.denote, GE.ge]
                exact cmp_le_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ hwb hwa
    · intro Γ c hsz env hctx hs hstd e st' ss h
      cases c with
      | bool b =>
        simp only [ICond.simple] at hs
        simp only [ICond.std] at hstd
        simp only [condW, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i vb hvb
          obtain ⟨hsb, hstb, hpb, hwb⟩ := ihe b (by simp at hsz; omega) env hctx hs hstd vb hvb .word
            (by rw [layout_eq R C st hres]; rfl)
          obtain ⟨hb', rfl, rfl⟩ := one_ok vb e st' ss h
          rw [hb'] at hwb hpb
          simp only [List.map, List.all_cons, List.all_nil, Bool.and_true, words, List.cons.injEq,
            and_true] at hwb hpb
          refine ⟨hsb, hstb, hpb, ?_⟩
          rw [hwb]
          simp only [ICond.denote]
          cases b.denote env <;> rfl
      | not c =>
        simp only [ICond.simple] at hs
        simp only [ICond.std] at hstd
        simp only [condW, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i r hr
          obtain ⟨c', st₁, ss₁⟩ := r
          obtain ⟨hss, hst₁, hp, hw⟩ := ihcw c (by simp at hsz; omega) env hctx hs hstd c' st₁ ss₁ hr
          simp only [Pure.pure, Except.pure] at h
          cases h
          refine ⟨hss, hst₁, by simp [pureE, hp, pureE_word], ?_⟩
          simp only [pval, hw, pval_word, L.BinOp.eval]
          rw [show (ICond.not c).denote env = ⟨¬ (c.denote env).prop, @instDecidableNot _ (c.denote env).dec⟩
            from by simp only [ICond.denote]]
          rw [show @decide (¬ (c.denote env).prop) (@instDecidableNot _ (c.denote env).dec) =
            !@decide _ (c.denote env).dec from
              @decide_not _ (c.denote env).dec (@instDecidableNot _ (c.denote env).dec)]
          exact (boolWord_not _).symm
      | eq a b =>
        rename_i α inst
        simp only [ICond.simple, Bool.and_eq_true] at hs
        obtain ⟨hcmp, hstda, hstdb⟩ := hstd
        simp only [condW, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i va hva
          split at h
          · cases h
          · rename_i vb hvb
            simp only [cmpW, Bind.bind, Except.bind] at h
            split at h
            · cases h
            · rename_i sg hsg
              have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
              obtain ⟨hsa, hsta, hpa, hwa⟩ := ihe a (by simp at hsz; omega) env hctx hs.1 hstda va hva .word hlα
              rw [hsta] at hvb
              obtain ⟨hsb, hstb, hpb, hwb⟩ := ihe b (by simp at hsz; omega) env hctx hs.2 hstdb vb hvb .word hlα
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st₁, ss₁⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                rw [ha'] at hwa hpa; rw [hb'] at hwb hpb
                simp only [List.map, List.all_cons, List.all_nil, Bool.and_true] at hwa hwb hpa hpb
                refine ⟨by rw [hsa, hsb]; rfl, hstb, by simp [pureE, hpa, hpb], ?_⟩
                simp only [pval, ICond.denote, evalW_eq_boolWord]
                rw [cmp_eq_words hplat W₀ R C st hres α hcmp sg hsg _ _ _ _ _ hwa hwb]
      | lt a b =>
        rename_i α ord inst
        simp only [ICond.simple, Bool.and_eq_true] at hs
        obtain ⟨hcmp, hord, hstda, hstdb⟩ := hstd
        simp only [condW, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i va hva
          split at h
          · cases h
          · rename_i vb hvb
            simp only [cmpW, Bind.bind, Except.bind] at h
            split at h
            · cases h
            · rename_i sg hsg
              have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
              obtain ⟨hsa, hsta, hpa, hwa⟩ := ihe a (by simp at hsz; omega) env hctx hs.1 hstda va hva .word hlα
              rw [hsta] at hvb
              obtain ⟨hsb, hstb, hpb, hwb⟩ := ihe b (by simp at hsz; omega) env hctx hs.2 hstdb vb hvb .word hlα
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st₁, ss₁⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                rw [ha'] at hwa hpa; rw [hb'] at hwb hpb
                simp only [List.map, List.all_cons, List.all_nil, Bool.and_true] at hwa hwb hpa hpb
                refine ⟨by rw [hsa, hsb]; rfl, hstb, by simp [pureE, hpa, hpb], ?_⟩
                simp only [pval, ICond.denote, evalW_eq_boolWord]
                rw [cmp_lt_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ hwa hwb]
      | le a b =>
        rename_i α ord inst
        simp only [ICond.simple, Bool.and_eq_true] at hs
        obtain ⟨hcmp, hord, hstda, hstdb⟩ := hstd
        simp only [condW, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i va hva
          split at h
          · cases h
          · rename_i vb hvb
            simp only [cmpW, Bind.bind, Except.bind] at h
            split at h
            · cases h
            · rename_i sg hsg
              have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
              obtain ⟨hsa, hsta, hpa, hwa⟩ := ihe a (by simp at hsz; omega) env hctx hs.1 hstda va hva .word hlα
              rw [hsta] at hvb
              obtain ⟨hsb, hstb, hpb, hwb⟩ := ihe b (by simp at hsz; omega) env hctx hs.2 hstdb vb hvb .word hlα
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st₁, ss₁⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                rw [ha'] at hwa hpa; rw [hb'] at hwb hpb
                simp only [List.map, List.all_cons, List.all_nil, Bool.and_true] at hwa hwb hpa hpb
                refine ⟨by rw [hsa, hsb]; rfl, hstb, by simp [pureE, hpa, hpb], ?_⟩
                simp only [pval, ICond.denote, evalW_eq_boolWord]
                rw [cmp_le_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ hwa hwb]
      | gt a b =>
        rename_i α ord inst
        simp only [ICond.simple, Bool.and_eq_true] at hs
        obtain ⟨hcmp, hord, hstda, hstdb⟩ := hstd
        simp only [condW, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i va hva
          split at h
          · cases h
          · rename_i vb hvb
            simp only [cmpW, Bind.bind, Except.bind] at h
            split at h
            · cases h
            · rename_i sg hsg
              have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
              obtain ⟨hsa, hsta, hpa, hwa⟩ := ihe a (by simp at hsz; omega) env hctx hs.1 hstda va hva .word hlα
              rw [hsta] at hvb
              obtain ⟨hsb, hstb, hpb, hwb⟩ := ihe b (by simp at hsz; omega) env hctx hs.2 hstdb vb hvb .word hlα
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st₁, ss₁⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                simp only [↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                rw [ha'] at hwa hpa; rw [hb'] at hwb hpb
                simp only [List.map, List.all_cons, List.all_nil, Bool.and_true] at hwa hwb hpa hpb
                refine ⟨by rw [hsa, hsb]; rfl, hstb, by simp [pureE, hpa, hpb], ?_⟩
                simp only [pval, ICond.denote, GT.gt, evalW_eq_boolWord]
                rw [cmp_lt_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ hwb hwa]
      | ge a b =>
        rename_i α ord inst
        simp only [ICond.simple, Bool.and_eq_true] at hs
        obtain ⟨hcmp, hord, hstda, hstdb⟩ := hstd
        simp only [condW, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i va hva
          split at h
          · cases h
          · rename_i vb hvb
            simp only [cmpW, Bind.bind, Except.bind] at h
            split at h
            · cases h
            · rename_i sg hsg
              have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
              obtain ⟨hsa, hsta, hpa, hwa⟩ := ihe a (by simp at hsz; omega) env hctx hs.1 hstda va hva .word hlα
              rw [hsta] at hvb
              obtain ⟨hsb, hstb, hpb, hwb⟩ := ihe b (by simp at hsz; omega) env hctx hs.2 hstdb vb hvb .word hlα
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st₁, ss₁⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                simp only [↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                rw [ha'] at hwa hpa; rw [hb'] at hwb hpb
                simp only [List.map, List.all_cons, List.all_nil, Bool.and_true] at hwa hwb hpa hpb
                refine ⟨by rw [hsa, hsb]; rfl, hstb, by simp [pureE, hpa, hpb], ?_⟩
                simp only [pval, ICond.denote, GE.ge, evalW_eq_boolWord]
                rw [cmp_le_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ hwb hwa]

include hplat hres hresC in
/-- The expression theorem: the L expressions compiled from a simple expression of the IR
are pure (no hoisted statement, the state unchanged) and evaluate, in locals holding the
words of the environment, to the words of the value of the expression -/
theorem expr_correct {Γ : List (Ty N)} {τ : Ty N} (e : IExpr N F G (W₀.instW R C).env Γ τ)
    (env : Env N (W₀.instW R C).env Γ) (hctx : CtxRel (W₀.instW R C) st.resolve ctx env loc)
    (hs : e.simple = true) (hstd : e.std) (v : Val N) (h : expr st ctx e = .ok v)
    (l : Layout) (hl : layout st.resolve τ = .ok l) :
    v.stmts = [] ∧ v.st = st ∧ v.vals.all pureE = true ∧
      v.vals.map (pval loc) = words (W₀.instW R C) l τ (e.denote env) :=
  (expr_correct_aux hplat W₀ R C st hres hresC ctx loc (sizeOf e)).1 e (Nat.le_refl _) env hctx hs hstd v h l hl

end

end

end Aeneas.Deep.CompileLCorrect

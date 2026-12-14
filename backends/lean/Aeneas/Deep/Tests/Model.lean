module
public import Aeneas.Deep.Tests
public import Aeneas.Deep.Model
public import Aeneas.Deep.CompileL
@[expose] public section

/-! # Deep terms from Lean models (`Aeneas/Deep/Model.lean`)

The elaborators the printer of the deep terms emits where it only knows a name: the
descriptor of an external type from its Lean model (`deep_model_ty%`), a call to a function
with trait clauses at trait instances, unfolded to the calls of the closed world its Lean
definition makes (`deep_unfold%`) or the call of the function of the closed world for these
instances, and the variants, eliminator and instances of an external type whose Lean model is
an inductive type (`deep_model_variants%`, `deep_model_elim%`, `deep_model_instances%`). -/

namespace Aeneas.Deep.Tests.Model

open Aeneas.Std Result Aeneas.Deep.Tests Aeneas.Deep.Tests.Shallow

local notation "U32T" => Ty.scalar (ScalarTy.u UScalarTy.U32)
local notation "DeepExpr" => Expr TypeName FunName GlobalName

/-! ## The descriptor of an external type -/

/-- An external type whose Lean model is a definition of a scalar type (a tuple struct with
one field, as Aeneas translates it) -/
@[reducible] def Choice : Type := Std.U8

/-- An external type whose Lean model is a structure -/
structure Opaque where
  x : Nat

def choiceTy : Ty TypeName := deep_model_ty% Choice (.adt (.crate TypeName.CList) [.unit] [])
def opaqueTy : Ty TypeName := deep_model_ty% Opaque (.adt (.crate TypeName.CList) [.unit] [])
def unknownTy : Ty TypeName := deep_model_ty% NoSuchType (.adt (.crate TypeName.CList) [.unit] [])

-- the descriptor of the model
example : choiceTy = .scalar (.u .U8) := rfl
-- no described model: the fallback
example : opaqueTy = .adt (.crate TypeName.CList) [.unit] [] := rfl
example : unknownTy = .adt (.crate TypeName.CList) [.unit] [] := rfl

/-! ## A call at trait instances -/

/-- A trait with a required method and a provided one -/
structure Bump (T : Type) where
  bump : T → Result T
  twice : T → Result T

/-- The provided method: two calls of the required one -/
def Bump.twice.default {T : Type} (inst : Bump T) (x : T) : Result T := do
  let y ← inst.bump x
  let z ← inst.bump y
  ok z

/-- An instance: `bump` is the function `incr` of the closed world -/
def U32.Insts.Bump : Bump Std.U32 := { bump := incr, twice := Bump.twice.default ⟨incr, fun x => ok x⟩ }

/-- A generic function calling the methods of its clause -/
def both {T : Type} (inst : Bump T) (x : T) : Result (T × T) := do
  let a ← inst.twice x
  let b ← inst.bump x
  ok (a, b)

def use_both (x : Std.U32) : Result (Std.U32 × Std.U32) := both U32.Insts.Bump x

/-- Unfolded: `both` at the instance is three calls of `incr` -/
def use_both.deep : DeepExpr ⟨[], []⟩ [U32T] (.result (.tuple [U32T, U32T])) :=
  deep_unfold% (.fn "both") (.arrow U32T (.result (.tuple [U32T, U32T])))
    (fun (x : Std.U32) => (both U32.Insts.Bump x : Result (Std.U32 × Std.U32))) [(.var .zero)]

theorem use_both.deep_eq (x : Std.U32) : use_both x = use_both.deep.denote (x ::ₑ .nil) := by
  unfold use_both; deep_rfl

example : use_both.deep =
    .bind (.bind (.call (.crate FunName.incr) [] [] [U32T] (.result U32T) rfl rfl (.cons (.var .zero) .nil)) .var
        (.bind (.call (.crate FunName.incr) [] [] [U32T] (.result U32T) rfl rfl (.cons (.var .zero) .nil)) .var
          (.ok (.var .zero)))) .var
      (.bind (.call (.crate FunName.incr) [] [] [U32T] (.result U32T) rfl rfl (.cons (.var (.succ .zero)) .nil)) .var
        (.ok (.tuple (.cons (.var (.succ .zero)) (.cons (.var .zero) .nil))))) := rfl

-- it compiles (a leaf does not)
example : (Compile.compile use_both.deep).toBool = true := by decide

/-- An opaque function: no Lean definition to unfold -/
opaque mystery {T : Type} (inst : Bump T) (x : T) : Result T

/-- Not unfolded: the leaf -/
def use_mystery.deep : DeepExpr ⟨[], []⟩ [U32T] (.result U32T) :=
  deep_unfold% (.fn "mystery") (.arrow U32T (.result U32T))
    (fun (x : Std.U32) => (mystery U32.Insts.Bump x : Result Std.U32)) [(.var .zero)]

example : use_mystery.deep =
    .app (.leaf (.fn "mystery") (.arrow U32T (.result U32T))
      (fun (x : Std.U32) => (mystery U32.Insts.Bump x : Result Std.U32))) (.var .zero) := rfl

example : (Compile.compile use_mystery.deep).toBool = false := by decide

/-- A definition which is not made of calls only (a scalar operation): the leaf -/
def bump_add {T : Type} (inst : Bump T) (x : T) (n : Std.U32) : Result (T × Std.U32) := do
  let y ← inst.bump x
  let m ← n + 1#u32
  ok (y, m)

def use_bump_add.deep : DeepExpr ⟨[], []⟩ [U32T] (.result (.tuple [U32T, U32T])) :=
  deep_unfold% (.fn "bump_add") (.arrow U32T (.arrow U32T (.result (.tuple [U32T, U32T]))))
    (fun (x : Std.U32) (n : Std.U32) => (bump_add U32.Insts.Bump x n : Result (Std.U32 × Std.U32)))
    [(.var .zero), (.var .zero)]

example : (Compile.compile use_bump_add.deep).toBool = false := by decide

/-! ## A closed world with external types and a function at an instance

What the printer writes for a crate using the types and the functions of another crate: the
external types are described from their Lean models, and a function without a body with trait
clauses has one entry per instance it is called at. -/

namespace World

/-- An external structure with a type parameter (as `subtle::CtOption<T>`) -/
structure CtOpt (T : Type) where
  value : T
  is_some : Choice

/-- An external enumeration -/
inductive Either (A B : Type) where
  | left (a : A)
  | right (b : B) (flag : Bool)

/-- An external type without a Lean definition -/
axiom Hidden (T : Type) : Type

/-- An external structure with a field the elaborator does not describe -/
structure Words (T : Type) where
  words : List T

inductive TypeName where
  | CtOpt
  | Either
  | Hidden
  | Words
  deriving Repr, DecidableEq

instance : TypeNames TypeName where
  denote
    | .CtOpt, ρ => CtOpt (tyAt ρ.types 0)
    | .Either, ρ => Either (tyAt ρ.types 0) (tyAt ρ.types 1)
    | .Hidden, ρ => Hidden (tyAt ρ.types 0)
    | .Words, ρ => Words (tyAt ρ.types 0)
  variants
    | .CtOpt => deep_model_variants% CtOpt
    | .Either => deep_model_variants% Either
    | .Hidden => deep_model_variants% Hidden
    | .Words => deep_model_variants% Words
  elim?
    | .CtOpt, _ => deep_model_elim% CtOpt
    | .Either, _ => deep_model_elim% Either
    | .Hidden, _ => deep_model_elim% Hidden
    | .Words, _ => deep_model_elim% Words

deep_model_instances% TypeName (.crate TypeName.CtOpt) CtOpt
deep_model_instances% TypeName (.crate TypeName.Either) Either
deep_model_instances% TypeName (.crate TypeName.Hidden) Hidden
deep_model_instances% TypeName (.crate TypeName.Words) Words

local notation "U8T" => Ty.scalar (ScalarTy.u UScalarTy.U8)

-- the variants of the models: the parameters, the scalars (through the definition `Choice`)
example : TypeNames.variants TypeName.CtOpt = [[.var 0, U8T]] := rfl
example : TypeNames.variants TypeName.Either = [[.var 0], [.var 1, .bool]] := rfl
-- no described model: an opaque type
example : TypeNames.variants TypeName.Hidden = [] := rfl
example : TypeNames.variants TypeName.Words = [] := rfl
example : (TypeNames.elim? TypeName.Hidden ⟨[], []⟩).isSome = false := rfl

/-- An opaque function with a trait clause: one function of the closed world per instance -/
inductive FunName where
  | incr
  | mystery__u32__U32_Insts_Bump
  | CtOpt_new
  deriving DecidableEq, Repr

/-- An external function on the external structure (opaque for the crate) -/
opaque CtOpt.new {T : Type} (value : T) (c : Choice) : Result (CtOpt T)

instance : FunNames FunName TypeName where
  defs
    | .incr => ⟨⟨[U32T], .result U32T⟩, fun _ => incr⟩
    | .mystery__u32__U32_Insts_Bump =>
      ⟨⟨[U32T], .result U32T⟩, fun _ => fun (x : Std.U32) => (mystery U32.Insts.Bump x : Result Std.U32)⟩
    | .CtOpt_new =>
      ⟨⟨[.var 0, U8T], .result (.adt (.crate TypeName.CtOpt) [.var 0] [])⟩,
       fun ρ => @CtOpt.new (tyAt ρ.types 0)⟩

inductive GlobalName where
  deriving Repr

instance : GlobalNames GlobalName TypeName where
  defs g := nomatch g

local notation "WExpr" => Expr TypeName FunName GlobalName

def use_mystery (x : Std.U32) : Result Std.U32 := mystery U32.Insts.Bump x

/-- Not unfolded (no definition): the call of the function for this instance -/
def use_mystery.deep : WExpr ⟨[], []⟩ [U32T] (.result U32T) :=
  deep_unfold% (.fn "mystery") (.arrow U32T (.result U32T))
    (fun (x : Std.U32) => (mystery U32.Insts.Bump x : Result Std.U32)) [(.var .zero)]
    FunName.mystery__u32__U32_Insts_Bump

example : use_mystery.deep =
    .call (.crate FunName.mystery__u32__U32_Insts_Bump) [] [] [U32T] (.result U32T) rfl rfl
      (.cons (.var .zero) .nil) := rfl

theorem use_mystery.deep_eq (x : Std.U32) : use_mystery x = use_mystery.deep.denote (x ::ₑ .nil) := by
  unfold use_mystery; deep_rfl

example : (Compile.compile use_mystery.deep).toBool = true := by decide

/-- A model of the external function, as a deep term: the constructor of the external
structure, from the instances of its Lean model -/
def CtOpt.new.deep {T : Type} :
    WExpr ⟨[T], []⟩ [.var 0, U8T] (.result (.adt (.crate TypeName.CtOpt) [.var 0] [])) :=
  .ok (.ctor (.crate TypeName.CtOpt) 0 [.var 0] [] [.var 0, U8T] rfl
    (.cons (.var .zero) (.cons (.var (.succ .zero)) .nil)))

example {T : Type} (value : T) (c : Choice) :
    (CtOpt.new.deep (T := T)).denote (value ::ₑ c ::ₑ .nil) = ok ⟨value, c⟩ := rfl

/-- The projections of the external structure -/
def CtOpt.is_some.deep {T : Type} :
    WExpr ⟨[T], []⟩ [.adt (.crate TypeName.CtOpt) [.var 0] []] U8T :=
  .proj (.crate TypeName.CtOpt) 1 [.var 0] [] U8T rfl (.var .zero)

example {T : Type} (o : CtOpt T) : (CtOpt.is_some.deep (T := T)).denote (o ::ₑ .nil) = o.is_some := rfl

-- the external structure has a layout at an instance: its two fields
example : ((CompileL.layout (N := TypeName) id (.adt (.crate TypeName.CtOpt) [U32T] [])).toOption.map
    (·.size)) = some 2 := by decide
-- an opaque type has none
example : (CompileL.layout (N := TypeName) id (.adt (.crate TypeName.Hidden) [U32T] [])).toOption.isNone := by
  decide

end World

end Aeneas.Deep.Tests.Model

module
public import Aeneas.Deep.Tests
public import Aeneas.Deep.Model
@[expose] public section

/-! # Deep terms from Lean models (`Aeneas/Deep/Model.lean`)

The two elaborators the printer of the deep terms emits where it only knows a name: the
descriptor of an external type from its Lean model (`deep_model_ty%`), and a call to a function
with trait clauses at trait instances, unfolded to the calls of the closed world its Lean
definition makes (`deep_unfold%`). -/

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

end Aeneas.Deep.Tests.Model

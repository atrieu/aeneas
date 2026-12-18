module
public import Curve25519Dalek.Deep
public import Proofs.External.Zeroize.Contract
@[expose] public section

/-! # Models of the other external functions: `core::array::from_fn`, `zeroize` on `bool`

The bodies of two kinds of functions of the closed world which have no deep term of their own
(`SubtleModels.lean` gives those of `subtle`):

- `core::array::from_fn` at the closures of `FieldElement51::sub` and `negate` (64-bit
  backend), which fill the five limbs of the result. A builtin which takes a closure is, at a
  closed closure, a function of the closed world of its own (`f__types__instances`: its Lean
  model, a loop in a state monad, does not unfold to code). Its model is the five calls of the
  closure, in order, threading its state, and then the array: `from_fn_five` proves the
  definition of Aeneas equal to that, for any closure; the deep terms below are the calls of
  `call_mut` of the closure, a function of the crate, and `deep_eq` states that each denotes the
  function. No assumption.
- `zeroize` on `bool` (the blanket implementation of `zeroize` for the types whose default is
  zero), which X25519 calls on the last bit of the ladder. The repository declares the function
  opaque, with the contract that it returns the default value (`RustAx.zeroize`, by
  `zeroize.Zeroize.Blanket.zeroize_eq`): the model is `false`, and its theorem follows from that
  contract, part of the trusted base of the repository. The model is the value: the C stores
  `false`, and nothing keeps a C compiler from removing the store, which the volatile write of
  `zeroize` is for.

`pipeline.sh` copies this file to `Curve25519Dalek/Models.lean` in the clone; the generators
import it (through `VariantsDalek.lean`). -/

open Aeneas Aeneas.Std Result Aeneas.Deep

-- the functions of the closed world for the instances of generic functions are named
-- `f__types__instances`, and so are their models: long names
set_option linter.style.nameCheck false
set_option linter.style.longLine false

namespace Curve25519Dalek

local notation "U64T" => Ty.scalar (ScalarTy.u UScalarTy.U64)
local notation "UsizeT" => Ty.scalar (ScalarTy.u UScalarTy.Usize)
local notation "LimbsT" => Ty.array (Ty.scalar (ScalarTy.u UScalarTy.U64)) (CArg.lit 5 (by decide))
local notation "DeepExpr" => Expr TypeName FunName GlobalName
-- the variables of a context, the most recently bound first
local notation "x0" => Expr.var Var.zero
local notation "x1" => Expr.var (Var.succ Var.zero)
local notation "x3" => Expr.var (Var.succ (Var.succ (Var.succ Var.zero)))
local notation "x5" => Expr.var (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ Var.zero)))))
local notation "x7" =>
  Expr.var (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ Var.zero)))))))

/-! ## `core::array::from_fn` at five elements -/

/-- `from_fn` at five elements: the five calls of the closure, in order, threading its state -/
theorem from_fn_five {T F : Type} (inst : core.ops.function.FnMut F Usize T) (c : F) :
    core.array.from_fn 5#usize inst c = (do
      let (y0, c1) ← inst.call_mut c 0#usize
      let (y1, c2) ← inst.call_mut c1 1#usize
      let (y2, c3) ← inst.call_mut c2 2#usize
      let (y3, c4) ← inst.call_mut c3 3#usize
      let (y4, _) ← inst.call_mut c4 4#usize
      ok (Array.make 5#usize [y0, y1, y2, y3, y4])) := by
  simp only [core.array.from_fn, Vector.ofFnM_succ, Vector.ofFnM_zero, StateT.run_bind,
    StateT.run_pure, bind_assoc, pure_bind, Fin.val_castSucc, Fin.val_last]
  deep_rfl

/-- The deep term of `from_fn` at five limbs, at a closure whose `call_mut` is the function
`callMut` of the closed world, with the state `st`: the five calls (each binds the limb and the
next state), then the limbs. `h₁ h₂` are the proofs of the calls (`rfl` at an instance). -/
def fromFnLimbs (callMut : FunName) (st : Ty TypeName)
    (h₁ : Tys.denote ⟨[], []⟩ [st, UsizeT] = Tys.denote (Ty.argEnv (N := TypeName) ⟨[], []⟩ [] [])
      (FunRef.sig (N := TypeName) (FunRef.crate callMut)).inputs)
    (h₂ : Ty.denote (Ty.argEnv (N := TypeName) ⟨[], []⟩ [] [])
      (FunRef.sig (N := TypeName) (FunRef.crate callMut)).output =
      Ty.denote ⟨[], []⟩ (.result (.tuple [U64T, st]))) :
    DeepExpr ⟨[], []⟩ [st] (.result LimbsT) :=
  let call {Γ : List (Ty TypeName)} (c : DeepExpr ⟨[], []⟩ Γ st) (i : Nat) (hi : i ≤ UScalar.cMax .Usize) :
      DeepExpr ⟨[], []⟩ Γ (.result (.tuple [U64T, st])) :=
    .call (.crate callMut) [] [] [st, UsizeT] (.result (.tuple [U64T, st])) h₁ h₂
      (.cons c (.cons (.uscalarLit .Usize i hi) .nil))
  let both : Pat TypeName (.tuple [U64T, st]) [U64T, st] := .tuple (.cons .var (.cons .var .nil))
  .bind (call x0 0 (by decide)) both
    (.bind (call x1 1 (by decide)) both
      (.bind (call x1 2 (by decide)) both
        (.bind (call x1 3 (by decide)) both
          (.bind (call x1 4 (by decide)) (.tuple (.cons .var (.cons .ignore .nil)))
            (.ok (.array U64T 5 (by decide)
              (.cons x7 (.cons x5 (.cons x3 (.cons x1 (.cons x0 .nil)))))))))))

/-- `&FieldElement51 - &FieldElement51`: the limbs `self + 16p - rhs` -/
def core.array.from_fn__u64_backend_serial_u64_field_SubShared0FieldElement51SharedAFieldElement51FieldElement51_sub_closure_5__backend_serial_u64_field_SubShared0FieldElement51SharedAFieldElement51FieldElement51_sub_closure_Insts_CoreOpsFunctionFnMutTupleUsizeU64.deep :
    DeepExpr ⟨[], []⟩ [.tuple [LimbsT, LimbsT]] (.result LimbsT) :=
  fromFnLimbs
    FunName.backend_serial_u64_field_SubShared0FieldElement51SharedAFieldElement51FieldElement51_sub_closure_Insts_CoreOpsFunctionFnMutTupleUsizeU64_call_mut
    (.tuple [LimbsT, LimbsT]) rfl rfl

theorem core.array.from_fn__u64_backend_serial_u64_field_SubShared0FieldElement51SharedAFieldElement51FieldElement51_sub_closure_5__backend_serial_u64_field_SubShared0FieldElement51SharedAFieldElement51FieldElement51_sub_closure_Insts_CoreOpsFunctionFnMutTupleUsizeU64.deep_eq
    (c : backend.serial.u64.field.SubShared0FieldElement51SharedAFieldElement51FieldElement51.sub.closure) :
    core.array.from_fn 5#usize
        backend.serial.u64.field.SubShared0FieldElement51SharedAFieldElement51FieldElement51.sub.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64 c =
      core.array.from_fn__u64_backend_serial_u64_field_SubShared0FieldElement51SharedAFieldElement51FieldElement51_sub_closure_5__backend_serial_u64_field_SubShared0FieldElement51SharedAFieldElement51FieldElement51_sub_closure_Insts_CoreOpsFunctionFnMutTupleUsizeU64.deep.denote
        (c ::ₑ .nil) := by
  rw [from_fn_five]; deep_rfl

/-- `FieldElement51::negate`: the limbs `16p - self` -/
def core.array.from_fn__u64_backend_serial_u64_field_FieldElement51_negate_closure_5__backend_serial_u64_field_FieldElement51_negate_closure_Insts_CoreOpsFunctionFnMutTupleUsizeU64.deep :
    DeepExpr ⟨[], []⟩ [LimbsT] (.result LimbsT) :=
  fromFnLimbs
    FunName.backend_serial_u64_field_FieldElement51_negate_closure_Insts_CoreOpsFunctionFnMutTupleUsizeU64_call_mut
    LimbsT rfl rfl

theorem core.array.from_fn__u64_backend_serial_u64_field_FieldElement51_negate_closure_5__backend_serial_u64_field_FieldElement51_negate_closure_Insts_CoreOpsFunctionFnMutTupleUsizeU64.deep_eq
    (c : backend.serial.u64.field.FieldElement51.negate.closure) :
    core.array.from_fn 5#usize
        backend.serial.u64.field.FieldElement51.negate.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64 c =
      core.array.from_fn__u64_backend_serial_u64_field_FieldElement51_negate_closure_5__backend_serial_u64_field_FieldElement51_negate_closure_Insts_CoreOpsFunctionFnMutTupleUsizeU64.deep.denote
        (c ::ₑ .nil) := by
  rw [from_fn_five]; deep_rfl

/-! ## `zeroize` on `bool` -/

def zeroize.Zeroize.Blanket.zeroize__bool__Bool_Insts_ZeroizeDefaultIsZeroes.deep :
    DeepExpr ⟨[], []⟩ [.bool] (.result .bool) :=
  .ok (.boolLit false)

/-- By the contract of the repository (`RustAx.zeroize`): the default value -/
theorem zeroize.Zeroize.Blanket.zeroize__bool__Bool_Insts_ZeroizeDefaultIsZeroes.deep_eq (b : Bool) :
    zeroize.Zeroize.Blanket.zeroize Bool.Insts.ZeroizeDefaultIsZeroes b =
      zeroize.Zeroize.Blanket.zeroize__bool__Bool_Insts_ZeroizeDefaultIsZeroes.deep.denote
        (b ::ₑ .nil) := by
  rw [_root_.zeroize.Zeroize.Blanket.zeroize_eq]; rfl

/-! The signatures of the models are those of the functions of the closed world -/

/-- The signature of a deep term -/
def sigOfModel {σ : TyEnv} {Γ : List (Ty TypeName)} {τ : Ty TypeName} (_ : DeepExpr σ Γ τ) :
    Sig TypeName := ⟨Γ, τ⟩

example : FunNames.sig (N := TypeName) FunName.core_array_from_fn__u64_backend_serial_u64_field_SubShared0FieldElement51SharedAFieldElement51FieldElement51_sub_closure_5__backend_serial_u64_field_SubShared0FieldElement51SharedAFieldElement51FieldElement51_sub_closure_Insts_CoreOpsFunctionFnMutTupleUsizeU64 =
    sigOfModel core.array.from_fn__u64_backend_serial_u64_field_SubShared0FieldElement51SharedAFieldElement51FieldElement51_sub_closure_5__backend_serial_u64_field_SubShared0FieldElement51SharedAFieldElement51FieldElement51_sub_closure_Insts_CoreOpsFunctionFnMutTupleUsizeU64.deep := rfl
example : FunNames.sig (N := TypeName) FunName.core_array_from_fn__u64_backend_serial_u64_field_FieldElement51_negate_closure_5__backend_serial_u64_field_FieldElement51_negate_closure_Insts_CoreOpsFunctionFnMutTupleUsizeU64 =
    sigOfModel core.array.from_fn__u64_backend_serial_u64_field_FieldElement51_negate_closure_5__backend_serial_u64_field_FieldElement51_negate_closure_Insts_CoreOpsFunctionFnMutTupleUsizeU64.deep := rfl
example : FunNames.sig (N := TypeName) FunName.zeroize_Zeroize_Blanket_zeroize__bool__Bool_Insts_ZeroizeDefaultIsZeroes =
    sigOfModel zeroize.Zeroize.Blanket.zeroize__bool__Bool_Insts_ZeroizeDefaultIsZeroes.deep := rfl

end Curve25519Dalek

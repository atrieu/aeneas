module
public import Aeneas.Deep.Basic
public import Aeneas.Deep.Tactic
public import Aeneas.Deep.Compile
public import Aeneas.Deep.Inline
public import Aeneas.Deep.CDriver
public meta import Aeneas.Deep.CDriver
@[expose] public section

/-! # The functions of a crate which are a borrow primitive

A crate in the shape of the translation of a type wrapping an array, with its `IndexMut`
(`Limbs.index_mut`: the borrow primitive, wrapped) and a caller which stores through the
backward function it returns (`set2`). The deep term of the caller does not compile (a
backward function which does not come from a primitive); `#deep_inline` gives it a term with
the call of the primitive, which compiles, with its denotation theorem. -/

open Aeneas Aeneas.Std Result

namespace Aeneas.Deep.Tests.Inline

@[reducible] def Limbs := Std.Array U32 4#usize

def Limbs.index_mut (self : Limbs) (i : Usize) : Result (U32 × (U32 → Limbs)) := do
  let (x, index_mut_back) ← Array.index_mut_usize self i
  let back := fun y => let a := index_mut_back y; a
  ok (x, back)

def set2 (a : Limbs) (x : U32) : Result Limbs := do
  let (_, index_mut_back) ← Limbs.index_mut a 2#usize
  let a1 := index_mut_back x
  ok a1

/-! ## The closed world -/

inductive TypeName where
  deriving Repr, DecidableEq

instance : TypeNames TypeName where
  denote t _ := nomatch t
  variants t := nomatch t
  elim? t _ := nomatch t

local notation "U32T" => Ty.scalar (ScalarTy.u UScalarTy.U32)
local notation "UsizeT" => Ty.scalar (ScalarTy.u UScalarTy.Usize)
local notation "LimbsT" => Ty.array (Ty.scalar (ScalarTy.u UScalarTy.U32)) (CArg.lit 4 (by decide))

inductive FunName where
  | Limbs_index_mut
  | set2
  deriving DecidableEq, Repr

instance : FunNames FunName TypeName where
  defs
    | .Limbs_index_mut => ⟨⟨[LimbsT, UsizeT], .result (.tuple [U32T, .arrow U32T LimbsT])⟩,
        fun _ => Limbs.index_mut⟩
    | .set2 => ⟨⟨[LimbsT, U32T], .result LimbsT⟩, fun _ => set2⟩

inductive GlobalName where
  deriving Repr

instance : GlobalNames GlobalName TypeName where
  defs g := nomatch g

local notation "DeepExpr" => Expr TypeName FunName GlobalName

/-! ## The deep terms, as the printer generates them -/

def Limbs.index_mut.deep : DeepExpr ⟨[], []⟩ [LimbsT, UsizeT] (.result (.tuple [U32T, .arrow U32T LimbsT])) :=
  .bind
    (.call (.prim .arrayIndexMut) [U32T] [.lit 4 (by decide)] [LimbsT, UsizeT]
      (.result (.tuple [U32T, .arrow U32T LimbsT])) rfl rfl (.cons (.var .zero) (.cons (.var (.succ .zero)) .nil)))
    (.tuple (.cons .var (.cons .var .nil)))
    (.let_ (.lam U32T .var (.let_ (.app (.var (.succ (.succ .zero))) (.var .zero)) .var (.var .zero))) .var
      (.ok (.tuple (.cons (.var (.succ .zero)) (.cons (.var .zero) .nil)))))

theorem Limbs.index_mut.deep_eq (self : Limbs) (i : Usize) :
    Limbs.index_mut self i = Limbs.index_mut.deep.denote (self ::ₑ i ::ₑ .nil) := by deep_rfl

def set2.deep : DeepExpr ⟨[], []⟩ [LimbsT, U32T] (.result LimbsT) :=
  .bind
    (.call (.crate FunName.Limbs_index_mut) [] [] [LimbsT, UsizeT] (.result (.tuple [U32T, .arrow U32T LimbsT]))
      rfl rfl (.cons (.var .zero) (.cons (.uscalarLit .Usize 2 (by decide)) .nil)))
    (.tuple (.cons .ignore (.cons .var .nil)))
    (.let_ (.app (.var .zero) (.var (.succ (.succ .zero)))) .var (.ok (.var .zero)))

theorem set2.deep_eq (a : Limbs) (x : U32) : set2 a x = set2.deep.denote (a ::ₑ x ::ₑ .nil) := by deep_rfl

-- the caller does not compile: the backward function comes from a function of the crate
example : (match Compile.compile set2.deep with
    | .error .closureVar => true
    | _ => false) = true := by decide

end Aeneas.Deep.Tests.Inline

#deep_inline Aeneas.Deep.Tests.Inline

namespace Aeneas.Deep.Tests.Inline

local notation "U32T" => Ty.scalar (ScalarTy.u UScalarTy.U32)
local notation "UsizeT" => Ty.scalar (ScalarTy.u UScalarTy.Usize)
local notation "LimbsT" => Ty.array (Ty.scalar (ScalarTy.u UScalarTy.U32)) (CArg.lit 4 (by decide))
local notation "DeepExpr" => Expr TypeName FunName GlobalName

-- `index_mut` is its primitive
example : Limbs.index_mut.deep_prim = (.call (.prim .arrayIndexMut) [U32T] [.lit 4 (by decide)]
    [LimbsT, UsizeT] (.result (.tuple [U32T, .arrow U32T LimbsT])) rfl rfl
    (.cons (.var .zero) (.cons (.var (.succ .zero)) .nil)) :
      DeepExpr ⟨[], []⟩ [LimbsT, UsizeT] (.result (.tuple [U32T, .arrow U32T LimbsT]))) := rfl
example (s : Limbs) (i : Usize) : Limbs.index_mut s i = Array.index_mut_usize s i :=
  Limbs.index_mut.deep_prim_eq s i

-- the caller calls the primitive, and compiles: the call is a borrow
example : (Compile.compile set2.deep_inline).toBool = true := by decide
example (a : Limbs) (x : U32) : set2 a x = set2.deep_inline.denote (a ::ₑ x ::ₑ .nil) :=
  set2.deep_inline_eq a x

end Aeneas.Deep.Tests.Inline

-- the drivers take the variant, under the name of the caller
open Lean Elab Command Aeneas.Deep in
run_cmd do
  let terms ← liftTermElabM (crateDeepTerms (some `Aeneas.Deep.Tests.Inline))
  unless terms.contains (`Aeneas.Deep.Tests.Inline.set2.deep_inline, "set2") do
    throwError "the caller: {terms}"

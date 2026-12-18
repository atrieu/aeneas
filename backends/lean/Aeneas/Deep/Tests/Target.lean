module
public import Aeneas.Deep.Basic
public import Aeneas.Deep.Tactic
public import Aeneas.Deep.Compile
public import Aeneas.Deep.Blockers
public import Aeneas.Deep.Target
public import Aeneas.Deep.CDriver
public meta import Aeneas.Deep.CDriver
@[expose] public section

/-! # A crate translated for two targets: the dispatchers at a configuration

A crate in the shape Aeneas translates a crate for several targets (Charon's `--targets`):
`inc` has a body per configuration (`inc_a`, `inc_b`) and dispatches on `get_target`;
`inc_twice` calls the dispatcher. The deep term of `inc` is the one the printer generates
(the leaf `get_target`, the literals of the configurations), which does not compile.
`#deep_targets` gives `inc` a term at each configuration, with its denotation theorem under
`target = t`, and the drivers take the configuration (`target := "a"`). As in a translated
crate, the dispatcher and the table of the functions are noncomputable (`get_target` is). -/

open Aeneas Aeneas.Std Result

namespace Aeneas.Deep.Tests.Target

def inc_a (x : U32) : Result U32 := x + 1#u32

def inc_b (x : U32) : Result U32 := x + 2#u32

noncomputable def inc (x : U32) : Result U32 := do
  let tgt ← get_target
  if tgt = "a" then inc_a x else inc_b x

noncomputable def inc_twice (x : U32) : Result U32 := do
  let y ← inc x
  inc y

/-! ## The closed world -/

inductive TypeName where
  deriving Repr, DecidableEq

instance : TypeNames TypeName where
  denote t _ := nomatch t
  variants t := nomatch t
  elim? t _ := nomatch t

local notation "U32T" => Ty.scalar (ScalarTy.u UScalarTy.U32)

inductive FunName where
  | inc_a
  | inc_b
  | inc
  | inc_twice
  deriving DecidableEq, Repr

noncomputable instance : FunNames FunName TypeName where
  defs
    | .inc_a => ⟨⟨[U32T], .result U32T⟩, fun _ => inc_a⟩
    | .inc_b => ⟨⟨[U32T], .result U32T⟩, fun _ => inc_b⟩
    | .inc => ⟨⟨[U32T], .result U32T⟩, fun _ => inc⟩
    | .inc_twice => ⟨⟨[U32T], .result U32T⟩, fun _ => inc_twice⟩

inductive GlobalName where
  deriving Repr

instance : GlobalNames GlobalName TypeName where
  defs g := nomatch g

local notation "DeepExpr" => Expr TypeName FunName GlobalName

/-! ## The deep terms, as the printer generates them -/

def inc_a.deep : DeepExpr ⟨[], []⟩ [U32T] (.result U32T) :=
  .scalarBinop .add (.u .U32) (.var .zero) (.uscalarLit .U32 1 (by decide))

theorem inc_a.deep_eq (x : U32) : inc_a x = inc_a.deep.denote (x ::ₑ .nil) := by deep_rfl

def inc_b.deep : DeepExpr ⟨[], []⟩ [U32T] (.result U32T) :=
  .scalarBinop .add (.u .U32) (.var .zero) (.uscalarLit .U32 2 (by decide))

theorem inc_b.deep_eq (x : U32) : inc_b x = inc_b.deep.denote (x ::ₑ .nil) := by deep_rfl

/-- The dispatcher: the target, a string, is the type variable of the term -/
noncomputable def inc.deep : DeepExpr ⟨[String], []⟩ [U32T] (.result U32T) :=
  .bind (.leaf (.fn "@getTarget") (.result (.var 0)) (get_target : Result String)) .var
    (.ite (.eq (.var .zero) (.lit (.var 0) "a"))
      (.call (.crate FunName.inc_a) [] [] [U32T] (.result U32T) rfl rfl (.cons (.var (.succ .zero)) .nil))
      (.call (.crate FunName.inc_b) [] [] [U32T] (.result U32T) rfl rfl (.cons (.var (.succ .zero)) .nil)))

theorem inc.deep_eq (x : U32) : inc x = inc.deep.denote (x ::ₑ .nil) := by deep_rfl

def inc_twice.deep : DeepExpr ⟨[], []⟩ [U32T] (.result U32T) :=
  .bind (.call (.crate FunName.inc) [] [] [U32T] (.result U32T) rfl rfl (.cons (.var .zero) .nil)) .var
    (.call (.crate FunName.inc) [] [] [U32T] (.result U32T) rfl rfl (.cons (.var .zero) .nil))

theorem inc_twice.deep_eq (x : U32) : inc_twice x = inc_twice.deep.denote (x ::ₑ .nil) := by deep_rfl

-- the dispatcher does not compile: the target, and the literal it is compared with
example : Compile.blockers inc.deep = [.leaf (.fn "@getTarget"), .leaf .lit] := rfl

end Aeneas.Deep.Tests.Target

/-! ## The dispatcher at its configurations -/

#deep_targets Aeneas.Deep.Tests.Target ["a", "b"]

namespace Aeneas.Deep.Tests.Target

local notation "U32T" => Ty.scalar (ScalarTy.u UScalarTy.U32)
local notation "DeepExpr" => Expr TypeName FunName GlobalName

-- at each configuration, the call of its branch, in the closed type environment (without the
-- type of the target), which compiles
example : inc.deep_target.«b» = (.call (.crate FunName.inc_b) [] [] [U32T] (.result U32T) rfl rfl
    (.cons (.var .zero) .nil) : DeepExpr ⟨[], []⟩ [U32T] (.result U32T)) := rfl
example : (Compile.compile inc.deep_target.«a»).toBool = true := by decide
example : (Compile.compile inc.deep_target.«b»).toBool = true := by decide

-- the denotation theorems, under the hypothesis on the target
example (h : target = "a") (x : U32) : inc x = inc_a x := by
  rw [inc.deep_target_eq.«a» h x]; rfl
example (h : target = "b") (x : U32) : inc x = inc_b x := by
  rw [inc.deep_target_eq.«b» h x]; rfl

end Aeneas.Deep.Tests.Target

/-! ## The drivers at a configuration

The drivers take the term of the dispatcher at the configuration, under the name of the
dispatcher; without a configuration, its term (not evaluable). -/

open Lean Elab Command Aeneas.Deep in
run_cmd do
  let at_a ← liftTermElabM (crateDeepTerms (some `Aeneas.Deep.Tests.Target) (some "a"))
  unless at_a.contains (`Aeneas.Deep.Tests.Target.inc.deep_target.a, "inc") do
    throwError "the dispatcher at a: {at_a}"
  let plain ← liftTermElabM (crateDeepTerms (some `Aeneas.Deep.Tests.Target))
  unless plain.contains (`Aeneas.Deep.Tests.Target.inc.deep, "inc") do
    throwError "the dispatcher: {plain}"
  -- a configuration without terms changes nothing
  let at_c ← liftTermElabM (crateDeepTerms (some `Aeneas.Deep.Tests.Target) (some "c"))
  unless at_c == plain do throwError "at c: {at_c}"

module
public import Aeneas.Deep.Tests
public import Aeneas.Deep.CompileLRec
@[expose] public section

/-! # A self-recursive function compiled to L, correct (phase L.5, recursion)

`i32_id` (`Tests.lean`) is a `partial_fixpoint` calling itself. Its function compiled to L is
correct in any program holding it (`i32_id_correct`), by `rec_inst_correct`: its only callee
is itself, read as the approximant (`FunNames.override`); the fixpoint induction is that of its
definition (`i32_id.fixpoint_induct`, with the admissible postconditions `admissible_post`),
each step the term read under the approximant, by `deep_rfl` (the functional is not
restated); the model is the term by the denotation theorem `i32_id.deep_eq`. -/

namespace Aeneas.Deep.Tests.LRec

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.Compile Aeneas.Deep.CompileL Aeneas.Deep.CompileLCorrect
open Aeneas.Deep.Tests Aeneas.Deep.Tests.Shallow
open CPrint (ctorName)

local notation "I32T" => Ty.scalar (ScalarTy.i IScalarTy.I32)

/-- The IR of `i32_id` -/
def i32_id.ir : Stmt TypeName FunName GlobalName ⟨[], []⟩ [I32T] (.result I32T) :=
  .ite (.eq (.var .zero) (.iscalarLit .I32 0 (by decide)))
    (.ret (.iscalarLit .I32 0 (by decide)))
    (.bindStmt (.scalarBinop .sub (.i .I32) (.var .zero) (.iscalarLit .I32 1 (by decide))) .var
      (.bindStmt (.call (.crate FunName.i32_id) [] [] [I32T] I32T rfl rfl (.cons (.var .zero) .nil)) .var
        (.scalarBinop .add (.i .I32) (.var .zero) (.iscalarLit .I32 1 (by decide)))))

theorem i32_id.compile_eq : compile i32_id.deep = .ok i32_id.ir := rfl

theorem i32_id.std : i32_id.ir.std := by
  simp [i32_id.ir, Stmt.std, ICond.std, IExpr.std, IExprs.std, CmpTy]

/-- The instance of `i32_id`, named as its call sites name it -/
def i32_idI : Inst (F := FunName) (G := GlobalName) (WEnv.closed (N := TypeName)) :=
  ⟨instName (N := TypeName) [] [] (ctorName FunName.i32_id) [] [], [], [], [I32T], I32T, i32_id.deep⟩

/-- No parameter consumed, no result position owned -/
def summ0 : Summs := fun _ => {}

/-- The L function of `i32_id` -/
def i32_id.fd? : Option L.FunDecl :=
  (compileFn summ0 i32_idI.name (subst [] []) (substCArg []) i32_id.ir).toOption.map (·.1)

/-- The function of `i32_id` compiled to L is correct in any program holding it (with the
division routines and the allocation routine the compiler emits) -/
theorem i32_id_correct (prog : L.Prog) (hal : AllocOK prog) (hdiv : DivIn prog)
    (hplat : System.Platform.numBits = 64) (hlook : prog.lookup i32_idI.name = i32_id.fd?) :
    CalleeOKR WEnv.closed [] [] prog i32_idI.name (summ0 i32_idI.name) (Inst.model _ i32_idI) := by
  cases hfn : compileFn summ0 i32_idI.name (subst [] []) (substCArg []) i32_id.ir with
  | error e =>
    exact absurd (show i32_id.fd?.isSome = true by decide) (by simp [i32_id.fd?, hfn, Except.toOption])
  | ok r =>
  obtain ⟨fd, insts, out⟩ := r
  have hlook' : prog.lookup i32_idI.name = some fd := by rw [hlook, i32_id.fd?, hfn]; rfl
  refine rec_inst_correct WEnv.closed prog closed_mono hal hplat hdiv.divOK summ0 i32_idI
    ⟨i32_id.ir, fd, insts, out, _, i32_id.compile_eq, i32_id.std, hfn, hlook', rfl⟩
    ⟨FunName.i32_id, [], [], rfl, rfl, ?_, ?_, ?_⟩
  · -- the callees: the recursive call, read as the approximant
    intro g s hs hg
    obtain rfl : s = i32_id.ir := Except.ok.inj (hs.symm.trans i32_id.compile_eq)
    simp only [i32_id.ir, Stmt.callees, ICond.callees, IExpr.callees, IExprs.callees, and_true, true_and]
    exact hg
  · -- fixpoint induction: each step is the term read under the approximant
    intro Q hstep xs v hv
    rcases xs with _ | ⟨x, _ | _⟩
    refine i32_id.fixpoint_induct (fun f => ∀ x v, f x = .ok v → Q (x ::ₑ .nil) v) (admissible_post _)
      (fun f hf x v hv => ?_) x v ((ofResult_eq_some _ _).mp hv)
    refine hstep (fun _ => f) (fun xs v hv => ?_) (x ::ₑ .nil) v ((ofResult_eq_some _ _).mpr ?_)
    · rcases xs with _ | ⟨x, _ | _⟩
      exact hf x v ((ofResult_eq_some _ _).mp hv)
    · refine (?_ : _ = _).trans hv
      deep_rfl
  · -- the denotation theorem
    intro xs
    rcases xs with _ | ⟨x, _ | _⟩
    exact (i32_id.deep_eq x).symm

-- a call to another function reads the same under the approximant
example (g : _) (h₁ : _) (h₂ : _) :
    @callImplR TypeName FunName _ (FunNames.override inferInstance FunName.i32_id g) ⟨[], []⟩
      (.crate FunName.mul2_add1) [] [] [U32T] U32T h₁ h₂ =
    @callImplR TypeName FunName _ inferInstance ⟨[], []⟩ (.crate FunName.mul2_add1) [] [] [U32T] U32T h₁ h₂ :=
  callImplR_override_ne FunName.i32_id g (by decide) _ _ _ _ _ _

end Aeneas.Deep.Tests.LRec

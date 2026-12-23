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
restated); the model is the term by the denotation theorem `i32_id.deep_eq`. The functions of
`is_even` and `is_odd`, which call each other, are correct by `group_correct`
(`parity_correct`). -/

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
    -- (the `_` of the steps: the approximation hypotheses `rel f' f` of Lean 4.38, unused)
    refine i32_id.fixpoint_induct (fun f => ∀ x v, f x = .ok v → Q (x ::ₑ .nil) v) (admissible_post _)
      (fun f _ hf x v hv => ?_) x v ((ofResult_eq_some _ _).mp hv)
    refine hstep (fun _ => f) (fun xs v hv => ?_) (x ::ₑ .nil) v ((ofResult_eq_some _ _).mpr ?_)
    · rcases xs with _ | ⟨x, _ | _⟩
      exact hf x v ((ofResult_eq_some _ _).mp hv)
    · refine (?_ : _ = _).trans hv
      deep_rfl
  · -- the denotation theorem
    intro xs
    rcases xs with _ | ⟨x, _ | _⟩
    exact (i32_id.deep_eq x).symm

/-! ## A group of mutually recursive functions

`is_even` and `is_odd` (`Tests.lean`) call each other: `group_correct`, the approximants of
both read at once (`FunNames.overrideBy`); the fixpoint induction is that of the `mutual`
block, whose step for a function assumes only the functions it calls, the others read as an
approximant which never returns (its postcondition holds vacuously). -/

local notation "U32T" => Ty.scalar (ScalarTy.u UScalarTy.U32)

def is_even.ir : Stmt TypeName FunName GlobalName ⟨[], []⟩ [U32T] (.result .bool) :=
  .ite (.eq (.var .zero) (.uscalarLit .U32 0 (by decide)))
    (.ret (.boolLit true))
    (.bindStmt (.scalarBinop .sub (.u .U32) (.var .zero) (.uscalarLit .U32 1 (by decide))) .var
      (.call (.crate FunName.is_odd) [] [] [U32T] .bool rfl rfl (.cons (.var .zero) .nil)))

def is_odd.ir : Stmt TypeName FunName GlobalName ⟨[], []⟩ [U32T] (.result .bool) :=
  .ite (.eq (.var .zero) (.uscalarLit .U32 0 (by decide)))
    (.ret (.boolLit false))
    (.bindStmt (.scalarBinop .sub (.u .U32) (.var .zero) (.uscalarLit .U32 1 (by decide))) .var
      (.call (.crate FunName.is_even) [] [] [U32T] .bool rfl rfl (.cons (.var .zero) .nil)))

theorem is_even.compile_eq : compile is_even.deep = .ok is_even.ir := rfl
theorem is_odd.compile_eq : compile is_odd.deep = .ok is_odd.ir := rfl

theorem is_even.std : is_even.ir.std := by
  simp [is_even.ir, Stmt.std, ICond.std, IExpr.std, IExprs.std, CmpTy]
theorem is_odd.std : is_odd.ir.std := by
  simp [is_odd.ir, Stmt.std, ICond.std, IExpr.std, IExprs.std, CmpTy]

def is_evenI : Inst (F := FunName) (G := GlobalName) (WEnv.closed (N := TypeName)) :=
  ⟨instName (N := TypeName) [] [] (ctorName FunName.is_even) [] [], [], [], [U32T], .bool, is_even.deep⟩
def is_oddI : Inst (F := FunName) (G := GlobalName) (WEnv.closed (N := TypeName)) :=
  ⟨instName (N := TypeName) [] [] (ctorName FunName.is_odd) [] [], [], [], [U32T], .bool, is_odd.deep⟩

/-- The group: each function called within it at no type argument -/
def parity : List (RecMember (F := FunName) (G := GlobalName) (WEnv.closed (N := TypeName))) :=
  [⟨is_evenI, FunName.is_even, [], [], rfl, rfl⟩, ⟨is_oddI, FunName.is_odd, [], [], rfl, rfl⟩]

def is_even.fd? : Option L.FunDecl :=
  (compileFn summ0 is_evenI.name (subst [] []) (substCArg []) is_even.ir).toOption.map (·.1)
def is_odd.fd? : Option L.FunDecl :=
  (compileFn summ0 is_oddI.name (subst [] []) (substCArg []) is_odd.ir).toOption.map (·.1)

/-- An instance of a closed function, compiled -/
theorem instOK_closed (prog : L.Prog) (name : String) (Γ : List (Ty TypeName)) (τ : Ty TypeName)
    (e : Expr TypeName FunName GlobalName ⟨[], []⟩ Γ (.result τ)) (s : Stmt TypeName FunName GlobalName ⟨[], []⟩ Γ (.result τ))
    (hc : compile e = .ok s) (hstd : s.std)
    (hsome : (compileFn summ0 name (subst [] []) (substCArg []) s).toOption.isSome = true)
    (hlook : prog.lookup name = (compileFn summ0 name (subst [] []) (substCArg []) s).toOption.map (·.1))
    (hl : ∃ l, layoutAt (layoutF (maxDepth - 1)) (subst [] [] τ) = .ok l) :
    InstOK WEnv.closed prog summ0 (⟨name, [], [], Γ, τ, e⟩ : Inst (F := FunName) (G := GlobalName) WEnv.closed) := by
  cases hfn : compileFn summ0 name (subst [] []) (substCArg []) s with
  | error e => simp [hfn, Except.toOption] at hsome
  | ok r =>
    obtain ⟨fd, insts, out⟩ := r
    obtain ⟨l, hl⟩ := hl
    exact ⟨s, fd, insts, out, l, hc, hstd, hfn, by rw [hlook, hfn]; rfl, hl⟩

/-- Approximants of the group: `fe` for `is_even`, `fo` for `is_odd` -/
def parityImpl (fe fo : Std.U32 → Result Bool) : GroupImpl parity := fun f _ =>
  if h : f = .is_even then by subst h; exact fun _ => fe
  else if h' : f = .is_odd then by subst h'; exact fun _ => fo
  else (FunNames.defs f).impl

/-- The functions of `is_even` and `is_odd` compiled to L are correct in any program holding
them (with the division routines and the allocation routine the compiler emits) -/
theorem parity_correct (prog : L.Prog) (hal : AllocOK prog) (hdiv : DivIn prog)
    (hplat : System.Platform.numBits = 64) (he : prog.lookup is_evenI.name = is_even.fd?)
    (ho : prog.lookup is_oddI.name = is_odd.fd?) :
    ∀ m ∈ parity, CalleeOKR WEnv.closed m.I.R m.I.C prog m.I.name (summ0 m.I.name) (Inst.model _ m.I) := by
  have hmem : ∀ m, m ∈ parity ↔ m = parity[0] ∨ m = parity[1] := by simp [parity]
  refine group_correct WEnv.closed prog closed_mono hal hplat hdiv.divOK summ0 parity (fun m hm => ?_) ⟨?_, ?_, ?_⟩
  · rcases (hmem m).mp hm with rfl | rfl
    · exact instOK_closed prog _ _ _ _ is_even.ir is_even.compile_eq is_even.std (by decide) he ⟨_, rfl⟩
    · exact instOK_closed prog _ _ _ _ is_odd.ir is_odd.compile_eq is_odd.std (by decide) ho ⟨_, rfl⟩
  · -- the callees: the other function, read as its approximant
    intro g hg m hm s hs
    rcases (hmem m).mp hm with rfl | rfl
    · obtain rfl : s = is_even.ir := Except.ok.inj (hs.symm.trans is_even.compile_eq)
      simp only [is_even.ir, Stmt.callees, ICond.callees, IExpr.callees, IExprs.callees, and_true, true_and]
      exact hg parity[1] (by simp [parity])
    · obtain rfl : s = is_odd.ir := Except.ok.inj (hs.symm.trans is_odd.compile_eq)
      simp only [is_odd.ir, Stmt.callees, ICond.callees, IExpr.callees, IExprs.callees, and_true, true_and]
      exact hg parity[0] (by simp [parity])
  · -- fixpoint induction: the step of each function, the other read as its approximant
    intro Q hstep
    have hnone : ∀ (m : RecMember (F := FunName) (G := GlobalName) (WEnv.closed (N := TypeName))) xs v,
        Option.ofResult (Result.fail .panic : Result (m.I.τ.denote (WEnv.closed.instW m.I.R m.I.C).env)) = some v →
          Q m xs v := by
      intro m xs v hv; simp [Option.ofResult] at hv
    have stepE : ∀ fo : Std.U32 → Result Bool, (∀ x v, fo x = .ok v → Q parity[1] (x ::ₑ .nil) v) →
        ∀ x v, (if x = 0#u32 then Result.ok true else Std.bind (x - 1#u32) fun m => fo m) = .ok v →
          Q parity[0] (x ::ₑ .nil) v := by
      intro fo hfo x v hv
      refine hstep (parityImpl (fun _ => .fail .panic) fo) (fun m hm xs v hv => ?_) parity[0] (by simp [parity])
        (x ::ₑ .nil) v ((ofResult_eq_some _ _).mpr ((?_ : _ = _).trans hv))
      · rcases (hmem m).mp hm with rfl | rfl
        · rcases xs with _ | ⟨y, _ | _⟩
          exact hnone _ _ v hv
        · rcases xs with _ | ⟨y, _ | _⟩
          exact hfo y v ((ofResult_eq_some _ _).mp hv)
      · deep_rfl
    have stepO : ∀ fe : Std.U32 → Result Bool, (∀ x v, fe x = .ok v → Q parity[0] (x ::ₑ .nil) v) →
        ∀ x v, (if x = 0#u32 then Result.ok false else Std.bind (x - 1#u32) fun m => fe m) = .ok v →
          Q parity[1] (x ::ₑ .nil) v := by
      intro fe hfe x v hv
      refine hstep (parityImpl fe (fun _ => .fail .panic)) (fun m hm xs v hv => ?_) parity[1] (by simp [parity])
        (x ::ₑ .nil) v ((ofResult_eq_some _ _).mpr ((?_ : _ = _).trans hv))
      · rcases (hmem m).mp hm with rfl | rfl
        · rcases xs with _ | ⟨y, _ | _⟩
          exact hfe y v ((ofResult_eq_some _ _).mp hv)
        · rcases xs with _ | ⟨y, _ | _⟩
          exact hnone _ _ v hv
      · deep_rfl
    have hE := is_even.fixpoint_induct (fun f => ∀ x v, f x = .ok v → Q parity[0] (x ::ₑ .nil) v)
      (fun f => ∀ x v, f x = .ok v → Q parity[1] (x ::ₑ .nil) v) (admissible_post _) (admissible_post _)
      (fun fo _ => stepE fo) (fun fe _ => stepO fe)
    have hO := is_odd.fixpoint_induct (fun f => ∀ x v, f x = .ok v → Q parity[0] (x ::ₑ .nil) v)
      (fun f => ∀ x v, f x = .ok v → Q parity[1] (x ::ₑ .nil) v) (admissible_post _) (admissible_post _)
      (fun fo _ => stepE fo) (fun fe _ => stepO fe)
    intro m hm xs v hv
    rcases (hmem m).mp hm with rfl | rfl
    · rcases xs with _ | ⟨x, _ | _⟩
      exact hE x v ((ofResult_eq_some _ _).mp hv)
    · rcases xs with _ | ⟨x, _ | _⟩
      exact hO x v ((ofResult_eq_some _ _).mp hv)
  · -- the denotation theorems
    intro m hm xs
    rcases (hmem m).mp hm with rfl | rfl
    · rcases xs with _ | ⟨x, _ | _⟩
      exact (is_even.deep_eq x).symm
    · rcases xs with _ | ⟨x, _ | _⟩
      exact (is_odd.deep_eq x).symm

-- a call to another function reads the same under the approximant
example (g : _) (h₁ : _) (h₂ : _) :
    @callImplR TypeName FunName _ (FunNames.override inferInstance FunName.i32_id g) ⟨[], []⟩
      (.crate FunName.mul2_add1) [] [] [U32T] U32T h₁ h₂ =
    @callImplR TypeName FunName _ inferInstance ⟨[], []⟩ (.crate FunName.mul2_add1) [] [] [U32T] U32T h₁ h₂ :=
  callImplR_override_ne FunName.i32_id g (by decide) _ _ _ _ _ _

end Aeneas.Deep.Tests.LRec

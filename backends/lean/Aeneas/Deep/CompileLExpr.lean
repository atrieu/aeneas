module
public import Aeneas.Deep.CompileLCorrect
public import Aeneas.Deep.CompileLRun
@[expose] public section

/-! # The expression theorem with hoisted statements (phase L.3)

The compiler hoists the statements of a conditional expression, of a pure call and of a
global before the expression; this module proves the expression theorem in that
generality, which `Aeneas/Deep/CompileLStmt.lean` composes into the statement theorem.
The callees are assumed correct at every call site (`IExpr.callees`): the program's
function of the instance computes the words of the model's result. -/

namespace Aeneas.Deep.CompileLCorrect

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.CompileL
open CPrint (ctorName funName)

section
variable {N : Type}

/-! ## The state of the compiler -/

/-- The state after compiling something: more locals, the same instance -/
def StOK (st st' : St N) : Prop :=
  st.next ≤ st'.next ∧ st'.resolve = st.resolve ∧ st'.resolveC = st.resolveC

theorem StOK.refl (st : St N) : StOK st st := ⟨Nat.le_refl _, rfl, rfl⟩

theorem StOK.trans {st₁ st₂ st₃ : St N} (h₁ : StOK st₁ st₂) (h₂ : StOK st₂ st₃) : StOK st₁ st₃ :=
  ⟨Nat.le_trans h₁.1 h₂.1, h₂.2.1.trans h₁.2.1, h₂.2.2.trans h₁.2.2⟩

/-- The fresh locals: distinct, in `[st.next, st'.next)` -/
theorem fresh_spec (st : St N) (n : Nat) :
    (fresh st n).1.Nodup ∧ (fresh st n).1.length = n ∧ (∀ x ∈ (fresh st n).1, st.next ≤ x ∧ x < st.next + n) ∧
      (fresh st n).2.next = st.next + n ∧ (fresh st n).2.resolve = st.resolve ∧
      (fresh st n).2.resolveC = st.resolveC := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
  · exact List.nodup_range.map (fun a b h => by omega)
  · simp [fresh]
  · intro x hx
    simp only [fresh, List.mem_map, List.mem_range] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    omega

theorem StOK.fresh (st : St N) (n : Nat) : StOK st (fresh st n).2 := by
  obtain ⟨_, _, _, h1, h2, h3⟩ := fresh_spec st n
  exact ⟨by rw [h1]; omega, h2, h3⟩

theorem crateInst_spec [Repr N] (st : St N) (base : String) (targs : List (Ty N)) (cargs : List CArg) :
    (crateInst st base targs cargs).1 = funName base (targs.map st.resolve) (cargs.map st.resolveC) ∧
      (crateInst st base targs cargs).2.next = st.next ∧
      (crateInst st base targs cargs).2.resolve = st.resolve ∧
      (crateInst st base targs cargs).2.resolveC = st.resolveC := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> (simp only [crateInst]; split <;> rfl)

end

/-! ## The call statement -/

theorem run_get' (s : L.St) : (get : L.M L.St).run s = .ok (s, s) := rfl
theorem run_set' (s s' : L.St) : (set s' : L.M Unit).run s = .ok ((), s') := rfl
theorem run_modify' (f : L.St → L.St) (s : L.St) : (modify f : L.M Unit).run s = .ok ((), f s) := rfl
theorem run_pure' {α : Type} (a : α) (s : L.St) : (pure a : L.M α).run s = .ok (a, s) := rfl
theorem run_throw' {α : Type} (e : L.Err) (s : L.St) : (throw e : L.M α).run s = .error e := rfl

/-- The pair of a successful run, as two equations -/
theorem ok_inj {α : Type} {a b : α} {s s' : L.St} (h : (Except.ok (a, s) : Except L.Err (α × L.St)) = .ok (b, s')) :
    a = b ∧ s = s' := by
  simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact h

/-- `callFn`: the callee's body on a fresh frame, the caller's locals back -/
theorem callFn_of (k : L.Stmt → L.M L.Sig) (fd : L.FunDecl) (vs : List L.Word) (m : L.Mem) (l : L.Locals)
    (r : L.Sig) (s₂ : L.St) (h : (k fd.body).run { mem := m, loc := L.Locals.init vs } = .ok (r, s₂)) :
    (L.callFn k fd vs).run { mem := m, loc := l } = .ok (r.retVal, { mem := s₂.mem, loc := l }) := by
  unfold L.callFn
  refine L.run_bind_of (run_get' _) ?_
  refine L.run_bind_of (run_set' _ _) ?_
  refine L.run_bind_of h ?_
  refine L.run_bind_of (run_modify' _ _) ?_
  rfl

theorem callFn_ok (k : L.Stmt → L.M L.Sig) (fd : L.FunDecl) (vs : List L.Word) (m : L.Mem) (l : L.Locals)
    (rs : List L.Word) (s' : L.St) (h : (L.callFn k fd vs).run { mem := m, loc := l } = .ok (rs, s')) :
    ∃ r s₂, (k fd.body).run { mem := m, loc := L.Locals.init vs } = .ok (r, s₂) ∧
      rs = r.retVal ∧ s' = { mem := s₂.mem, loc := l } := by
  unfold L.callFn at h
  obtain ⟨s₀, s₁, h₁, h₂⟩ := L.run_bind_ok h
  rw [run_get'] at h₁
  obtain ⟨rfl, rfl⟩ := ok_inj h₁
  obtain ⟨_, s₂, h₃, h₄⟩ := L.run_bind_ok h₂
  rw [run_set'] at h₃
  obtain ⟨-, rfl⟩ := ok_inj h₃
  obtain ⟨r, s₃, h₅, h₆⟩ := L.run_bind_ok h₄
  obtain ⟨_, s₄, h₇, h₈⟩ := L.run_bind_ok h₆
  rw [run_modify'] at h₇
  obtain ⟨-, rfl⟩ := ok_inj h₇
  rw [run_pure'] at h₈
  obtain ⟨rfl, rfl⟩ := ok_inj h₈
  exact ⟨r, s₃, h₅, rfl, rfl⟩

theorem lookupFn_of (p : L.Prog) (f : L.FnName) (fd : L.FunDecl) (hl : p.lookup f = some fd) (s : L.St) :
    (L.lookupFn p f).run s = .ok (fd, s) := by
  unfold L.lookupFn; rw [hl]; rfl

theorem lookupFn_ok (p : L.Prog) (f : L.FnName) (s : L.St) (fd : L.FunDecl) (s' : L.St)
    (h : (L.lookupFn p f).run s = .ok (fd, s')) : p.lookup f = some fd ∧ s' = s := by
  unfold L.lookupFn at h
  cases hl : p.lookup f with
  | none => rw [hl, run_throw'] at h; cases h
  | some fd' =>
    rw [hl, run_pure'] at h
    obtain ⟨rfl, rfl⟩ := ok_inj h
    exact ⟨rfl, rfl⟩

theorem invoke_loc (p : L.Prog) (k : L.Stmt → L.M L.Sig) (f : L.FnName) (vs : List L.Word) (m : L.Mem)
    (l₁ l₂ : L.Locals) (rs : List L.Word) (s' : L.St)
    (h : (L.invoke p k f vs).run { mem := m, loc := l₁ } = .ok (rs, s')) :
    (L.invoke p k f vs).run { mem := m, loc := l₂ } = .ok (rs, { mem := s'.mem, loc := l₂ }) := by
  unfold L.invoke at h ⊢
  obtain ⟨fd, s₁, h₁, h₂⟩ := L.run_bind_ok h
  obtain ⟨hl, rfl⟩ := lookupFn_ok p f _ fd s₁ h₁
  obtain ⟨r, s₂, h₃, rfl, rfl⟩ := callFn_ok k fd vs m l₁ rs s' h₂
  exact L.run_bind_of (lookupFn_of p f fd hl _) (callFn_of k fd vs m l₂ r s₂ h₃)

/-- A run of a function of the program, from the caller's state: the result and the
memory of the run, the caller's locals back -/
theorem invoke_of_run (p : L.Prog) (n : Nat) (f : L.FnName) (vs : List L.Word) (s : L.St) (rs : List L.Word)
    (m' : L.Mem) (h : L.run p n f vs s.mem = .ok (rs, m')) :
    (L.invoke p (L.exec p n) f vs).run s = .ok (rs, { mem := m', loc := s.loc }) := by
  unfold L.run at h
  cases hi : (L.invoke p (L.exec p n) f vs).run { mem := s.mem, loc := L.Locals.init [] } with
  | error e => rw [hi] at h; cases h
  | ok r =>
    rw [hi] at h
    obtain ⟨rs', s'⟩ := r
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact invoke_loc p (L.exec p n) f vs s.mem (L.Locals.init []) s.loc rs' s' hi

/-- `setLocs` on distinct locals, as many values as locals -/
theorem setLocs_spec : ∀ (xs : List L.Var) (vs : List L.Word) (s : L.St), xs.Nodup → vs.length = xs.length →
    (s.setLocs xs vs).mem = s.mem ∧ (∀ y, y ∉ xs → (s.setLocs xs vs).loc y = s.loc y) ∧
      xs.map (s.setLocs xs vs).loc = vs
  | [], [], s, _, _ => ⟨rfl, fun _ _ => rfl, rfl⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, v :: vs, s, hnd, hlen => by
    simp only [List.nodup_cons] at hnd
    simp only [L.St.setLocs, List.headD_cons, List.tail_cons]
    obtain ⟨hm, hout, hmap⟩ := setLocs_spec xs vs (s.setLoc x v) hnd.2 (by simpa using hlen)
    refine ⟨hm, ?_, ?_⟩
    · intro y hy
      rw [hout y (fun h => hy (List.mem_cons_of_mem _ h)), L.St.setLoc]
      simp only; rw [ite_eq_right_iff.mpr (fun (h : y = x) => absurd (by rw [h]; exact List.mem_cons_self) hy)]
    · simp only [List.map_cons, hmap, List.cons.injEq, and_true]
      rw [hout x hnd.1]; simp [L.St.setLoc]

theorem exec_call (p : L.Prog) (n : Nat) (xs : List L.Var) (f : L.FnName) (es : List L.Expr)
    (he : es.all pureE = true) (s s' : L.St) (rs : List L.Word)
    (h : (L.invoke p (L.exec p n) f (es.map (pval s.loc))).run s = .ok (rs, s')) :
    (L.exec p (n + 1) (.call xs f es)).run s = .ok (.normal, s'.setLocs xs rs) := by
  show (L.step p (L.exec p n) (.call xs f es)).run s = _
  simp only [L.step]
  refine L.run_bind_of (evalArgs_pure es he s) ?_
  refine L.run_bind_of h ?_
  rfl

section
variable {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G]

/-! ## The callees -/

variable (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) (prog : L.Prog)

/-- The specification of a pure callee at a call site: the layouts of its inputs and
output exist (it was compiled), and the program's function computes, on the words of
any arguments, the words of the model's result, leaving the memory as it is -/
def CalleeOK {inputs : List (Ty N)} {output : Ty N} (name : String)
    (impl : Env N (W₀.instW R C).env inputs → output.denote (W₀.instW R C).env) : Prop :=
  ∃ ls l, layoutsAt (layoutF (maxDepth - 1)) (substs R C inputs) = .ok ls ∧
    layoutAt (layoutF (maxDepth - 1)) (subst R C output) = .ok l ∧
    ∀ (xs : Env N (W₀.instW R C).env inputs) (mem : L.Mem), ∃ n,
      L.run prog n name (wordsEnvL (W₀.instW R C) ls inputs xs) mem =
        .ok (words (W₀.instW R C) l output (impl xs), mem)

/-- The specification of a fallible callee: the same, on the runs of the model which return -/
def CalleeOKR {inputs : List (Ty N)} {τ : Ty N} (name : String)
    (impl : Env N (W₀.instW R C).env inputs → Result (τ.denote (W₀.instW R C).env)) : Prop :=
  ∃ ls l, layoutsAt (layoutF (maxDepth - 1)) (substs R C inputs) = .ok ls ∧
    layoutAt (layoutF (maxDepth - 1)) (subst R C τ) = .ok l ∧
    ∀ (xs : Env N (W₀.instW R C).env inputs) (mem : L.Mem) (v : τ.denote (W₀.instW R C).env),
      Option.ofResult (impl xs) = some v → ∃ n,
      L.run prog n name (wordsEnvL (W₀.instW R C) ls inputs xs) mem =
        .ok (words (W₀.instW R C) l τ v, mem)

/-- The name of the instance of a crate function (or global) at a call site -/
def instName (base : String) (targs : List (Ty N)) (cargs : List CArg) : String :=
  funName base (substs R C targs) (cargs.map (substCArg C))

/-- The model of a pure call: the implementation of the instance, on the arguments -/
def callImpl {σ : TyEnv} (f : FunRef F) (targs : List (Ty N)) (cargs : List CArg) (inputs : List (Ty N))
    (output : Ty N)
    (h₁ : Tys.denote σ inputs = Tys.denote (Ty.argEnv σ targs cargs) (FunRef.sig (N := N) f).inputs)
    (h₂ : Ty.denote (Ty.argEnv σ targs cargs) (FunRef.sig (N := N) f).output = output.denote σ)
    (xs : Env N σ inputs) : output.denote σ :=
  h₂ ▸ Fn.apply (FunRef.impl (N := N) f (Ty.argEnv σ targs cargs)) (h₁ ▸ xs.toHList)

omit [Repr N] [Repr F] [Repr G] in
theorem IExpr.denote_call {σ : TyEnv} {Γ : List (Ty N)} (f : FunRef F) (targs : List (Ty N)) (cargs : List CArg)
    (inputs : List (Ty N)) (output : Ty N) (h₁ : _) (h₂ : _) (args : IExprs N F G σ Γ inputs) (env : Env N σ Γ) :
    (IExpr.call f targs cargs inputs output h₁ h₂ args).denote env =
      callImpl f targs cargs inputs output h₁ h₂ (args.denote env) := by
  simp only [IExpr.denote, callImpl]

mutual
  /-- The callees of the pure calls and the globals of an expression are correct -/
  def _root_.Aeneas.Deep.IR.IExpr.callees {Γ : List (Ty N)} {τ : Ty N} :
      IExpr N F G (W₀.instW R C).env Γ τ → Prop
    | .var _ | .uscalarLit .. | .iscalarLit .. | .boolLit _ | .unitLit | .appVar .. | .array .. => True
    | .scalarBitop _ _ a b | .boolBinop _ a b | .bne (inst := _) a b => a.callees ∧ b.callees
    | .bitNot _ a | .cast _ _ a | .castFromBool _ a | .boolNot a => a.callees
    | .decide c => c.callees
    | .ite c t e => c.callees ∧ t.callees ∧ e.callees
    | .tuple es => es.callees
    | .ctor (elim := _) (inst := _) _ _ _ _ _ _ args => args.callees
    | .proj (elim := _) (inst := _) _ _ _ _ _ _ e => e.callees
    | .continue_ _ _ e | .break_ _ _ e => e.callees
    | .global g targs cargs τ h =>
      CalleeOK W₀ R C prog (instName R C (ctorName g) targs cargs)
        (fun (_ : Env N (W₀.instW R C).env []) =>
          (IExpr.global (N := N) (F := F) (G := G) (Γ := []) g targs cargs τ h).denote .nil)
    | .call (.crate fn) targs cargs inputs output h₁ h₂ args =>
      CalleeOK W₀ R C prog (instName R C (ctorName fn) targs cargs)
        (callImpl (.crate fn) targs cargs inputs output h₁ h₂) ∧ args.callees
    | .call (.prim _) _ _ _ _ _ _ args => args.callees
  termination_by structural e => e
  def _root_.Aeneas.Deep.IR.IExprs.callees {Γ : List (Ty N)} {tys : List (Ty N)} :
      IExprs N F G (W₀.instW R C).env Γ tys → Prop
    | .nil => True
    | .cons e es => e.callees ∧ es.callees
  termination_by structural es => es
  def _root_.Aeneas.Deep.IR.ICond.callees {Γ : List (Ty N)} : ICond N F G (W₀.instW R C).env Γ → Prop
    | .bool b => b.callees
    | .not c => c.callees
    | .eq (inst := _) a b | .lt (ord := _) (inst := _) a b | .le (ord := _) (inst := _) a b
    | .gt (ord := _) (inst := _) a b | .ge (ord := _) (inst := _) a b => a.callees ∧ b.callees
  termination_by structural c => c
end

/-! ## The result of compiling an expression -/

/-- The context relation survives a frame below the context's locals -/
theorem CtxRel_frame {ctx : Ctx} {n : Nat} (hctx : CtxBelow ctx n) {s₀ s₁ : L.St} (hfr : Frame n s₀ s₁)
    {Γ : List (Ty N)} {env : Env N (W₀.instW R C).env Γ} {resolve : Ty N → Ty N}
    (h : CtxRel (W₀.instW R C) resolve ctx env s₀.loc) : CtxRel (W₀.instW R C) resolve ctx env s₁.loc := by
  intro τ v l hl
  obtain ⟨ls, hls, hw⟩ := h τ v l hl
  refine ⟨ls, hls, ?_⟩
  rw [← hw]
  apply List.map_congr_left
  intro x hx
  exact hfr.2 x (hctx ls (List.mem_of_getElem? hls) x hx)

/-- What the compilation of an expression establishes: the state grew, the values are
pure and read the context or the fresh locals, and, from any state related to the
environment, the hoisted statements run (unchanged memory and locals below the state)
and the values evaluate to the words `ws` of the environment -/
def ExprRes {Γ : List (Ty N)} (st : St N) (ctx : Ctx) (v : Val N)
    (ws : Env N (W₀.instW R C).env Γ → List L.Word) : Prop :=
  StOK st v.st ∧ v.vals.all pureE = true ∧ (∀ e' ∈ v.vals, readsIn ctx st.next v.st.next e') ∧
    ∀ (env : Env N (W₀.instW R C).env Γ) (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx env s₀.loc →
      ∃ s₁, RunsTo prog v.stmts s₀ .normal s₁ ∧ Frame st.next s₀ s₁ ∧ v.vals.map (pval s₁.loc) = ws env

/-- The same for a condition: it evaluates to the boolean `b` of the environment -/
def CondRes {Γ : List (Ty N)} (st : St N) (ctx : Ctx) (cnd : L.Cond) (st' : St N) (ss : List L.Stmt)
    (b : Env N (W₀.instW R C).env Γ → Bool) : Prop :=
  StOK st st' ∧ pureC cnd = true ∧ readsInC ctx st.next st'.next cnd ∧
    ∀ (env : Env N (W₀.instW R C).env Γ) (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx env s₀.loc →
      ∃ s₁, RunsTo prog ss s₀ .normal s₁ ∧ Frame st.next s₀ s₁ ∧ cval s₁.loc cnd = b env

/-- A value without statements -/
theorem ExprRes.pure {Γ : List (Ty N)} (st : St N) (ctx : Ctx) (vals : List L.Expr)
    {ws : Env N (W₀.instW R C).env Γ → List L.Word}
    (hp : vals.all pureE = true) (hr : ∀ e' ∈ vals, readsIn ctx st.next st.next e')
    (hw : ∀ (env : Env N (W₀.instW R C).env Γ) (loc : L.Locals), CtxRel (W₀.instW R C) st.resolve ctx env loc →
      vals.map (pval loc) = ws env) :
    ExprRes W₀ R C prog st ctx { vals, st } ws :=
  ⟨StOK.refl st, hp, hr, fun env s₀ hctx => ⟨s₀, RunsTo.nil prog s₀, Frame.refl _ _, hw env s₀.loc hctx⟩⟩

/-- The same value, other words -/
theorem ExprRes.congr {Γ : List (Ty N)} {st : St N} {ctx : Ctx} {v : Val N}
    {ws ws' : Env N (W₀.instW R C).env Γ → List L.Word} (h : ExprRes W₀ R C prog st ctx v ws)
    (hw : ∀ env loc, v.vals.map (pval loc) = ws env → v.vals.map (pval loc) = ws' env) :
    ExprRes W₀ R C prog st ctx v ws' := by
  obtain ⟨hs, hp, hr, hrun⟩ := h
  refine ⟨hs, hp, hr, fun env s₀ hc => ?_⟩
  obtain ⟨s₁, hrun₁, hfr, hw₁⟩ := hrun env s₀ hc
  exact ⟨s₁, hrun₁, hfr, hw env s₁.loc hw₁⟩

/-- New values computed from the values of a result, the same statements -/
theorem ExprRes.map {Γ : List (Ty N)} {st : St N} {ctx : Ctx} {v : Val N}
    {ws ws' : Env N (W₀.instW R C).env Γ → List L.Word} (h : ExprRes W₀ R C prog st ctx v ws)
    (vals' : List L.Expr) (hp : v.vals.all pureE = true → vals'.all pureE = true)
    (hr : (∀ e' ∈ v.vals, readsIn ctx st.next v.st.next e') → ∀ e' ∈ vals', readsIn ctx st.next v.st.next e')
    (hw : ∀ env loc, v.vals.map (pval loc) = ws env → vals'.map (pval loc) = ws' env) :
    ExprRes W₀ R C prog st ctx ⟨v.stmts, vals', v.st⟩ ws' := by
  obtain ⟨hs, hp₀, hr₀, hrun⟩ := h
  refine ⟨hs, hp hp₀, hr hr₀, fun env s₀ hc => ?_⟩
  obtain ⟨s₁, hrun₁, hfr, hw₁⟩ := hrun env s₀ hc
  exact ⟨s₁, hrun₁, hfr, hw env s₁.loc hw₁⟩

/-- Two expressions in sequence: the statements of both, the values of the first still
valid after the statements of the second -/
theorem ExprRes.seq {Γ : List (Ty N)} {st : St N} {ctx : Ctx} (hctx : CtxBelow ctx st.next)
    {va vb : Val N} {wsa wsb : Env N (W₀.instW R C).env Γ → List L.Word}
    (ha : ExprRes W₀ R C prog st ctx va wsa) (hb : ExprRes W₀ R C prog va.st ctx vb wsb) :
    StOK st vb.st ∧ (∀ e' ∈ va.vals, readsIn ctx st.next vb.st.next e') ∧
    (∀ e' ∈ vb.vals, readsIn ctx st.next vb.st.next e') ∧
    ∀ (env : Env N (W₀.instW R C).env Γ) (s₀ : L.St), CtxRel (W₀.instW R C) st.resolve ctx env s₀.loc →
      ∃ s₂, RunsTo prog (va.stmts ++ vb.stmts) s₀ .normal s₂ ∧ Frame st.next s₀ s₂ ∧
        va.vals.map (pval s₂.loc) = wsa env ∧ vb.vals.map (pval s₂.loc) = wsb env := by
  obtain ⟨hsa, hpa, hra, hruna⟩ := ha
  obtain ⟨hsb, hpb, hrb, hrunb⟩ := hb
  have hst := StOK.trans hsa hsb
  refine ⟨hst, fun e' he' => readsIn_mono (Nat.le_refl _) hsb.1 e' (hra e' he'),
    fun e' he' => readsIn_mono hsa.1 (Nat.le_refl _) e' (hrb e' he'), ?_⟩
  intro env s₀ hc
  obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hruna env s₀ hc
  have hc₁ : CtxRel (W₀.instW R C) va.st.resolve ctx env s₁.loc := by
    rw [hsa.2.1]; exact CtxRel_frame W₀ R C hctx hfr₁ hc
  obtain ⟨s₂, hrun₂, hfr₂, hw₂⟩ := hrunb env s₁ hc₁
  refine ⟨s₂, RunsTo.append hrun₁ hrun₂, Frame.trans hfr₁ hfr₂ hsa.1, ?_, hw₂⟩
  rw [← hw₁]
  apply List.map_congr_left
  intro e' he'
  exact pval_of_frame (hctx.mono hsa.1) (Nat.le_refl _) hfr₂.2 e' (hra e' he')

/-- New values computed from the values of two results in sequence -/
theorem ExprRes.seq2 {Γ : List (Ty N)} {st : St N} {ctx : Ctx} (hctx : CtxBelow ctx st.next)
    {va vb : Val N} {wsa wsb ws' : Env N (W₀.instW R C).env Γ → List L.Word}
    (ha : ExprRes W₀ R C prog st ctx va wsa) (hb : ExprRes W₀ R C prog va.st ctx vb wsb)
    (vals' : List L.Expr) (hp : va.vals.all pureE = true → vb.vals.all pureE = true → vals'.all pureE = true)
    (hr : (∀ e' ∈ va.vals, readsIn ctx st.next vb.st.next e') → (∀ e' ∈ vb.vals, readsIn ctx st.next vb.st.next e') →
      ∀ e' ∈ vals', readsIn ctx st.next vb.st.next e')
    (hw : ∀ env loc, va.vals.map (pval loc) = wsa env → vb.vals.map (pval loc) = wsb env →
      vals'.map (pval loc) = ws' env) :
    ExprRes W₀ R C prog st ctx ⟨va.stmts ++ vb.stmts, vals', vb.st⟩ ws' := by
  obtain ⟨hst, hra, hrb, hrun⟩ := ExprRes.seq W₀ R C prog hctx ha hb
  refine ⟨hst, hp ha.2.1 hb.2.1, hr hra hrb, fun env s₀ hc => ?_⟩
  obtain ⟨s₂, hrun₂, hfr, hwa, hwb⟩ := hrun env s₀ hc
  exact ⟨s₂, hrun₂, hfr, hw env s₂.loc hwa hwb⟩

/-- A condition computed from the values of a result -/
theorem CondRes.of1 {Γ : List (Ty N)} {st : St N} {ctx : Ctx} {va : Val N}
    {ws : Env N (W₀.instW R C).env Γ → List L.Word} (h : ExprRes W₀ R C prog st ctx va ws) (cnd : L.Cond)
    {b : Env N (W₀.instW R C).env Γ → Bool} (hp : va.vals.all pureE = true → pureC cnd = true)
    (hr : (∀ e' ∈ va.vals, readsIn ctx st.next va.st.next e') → readsInC ctx st.next va.st.next cnd)
    (hw : ∀ env loc, va.vals.map (pval loc) = ws env → cval loc cnd = b env) :
    CondRes W₀ R C prog st ctx cnd va.st va.stmts b := by
  obtain ⟨hs, hp₀, hr₀, hrun⟩ := h
  refine ⟨hs, hp hp₀, hr hr₀, fun env s₀ hc => ?_⟩
  obtain ⟨s₁, hrun₁, hfr, hw₁⟩ := hrun env s₀ hc
  exact ⟨s₁, hrun₁, hfr, hw env s₁.loc hw₁⟩

/-- A condition computed from the values of two results in sequence -/
theorem CondRes.of2 {Γ : List (Ty N)} {st : St N} {ctx : Ctx} (hctx : CtxBelow ctx st.next)
    {va vb : Val N} {wsa wsb : Env N (W₀.instW R C).env Γ → List L.Word}
    (ha : ExprRes W₀ R C prog st ctx va wsa) (hb : ExprRes W₀ R C prog va.st ctx vb wsb) (cnd : L.Cond)
    {b : Env N (W₀.instW R C).env Γ → Bool}
    (hp : va.vals.all pureE = true → vb.vals.all pureE = true → pureC cnd = true)
    (hr : (∀ e' ∈ va.vals, readsIn ctx st.next vb.st.next e') → (∀ e' ∈ vb.vals, readsIn ctx st.next vb.st.next e') →
      readsInC ctx st.next vb.st.next cnd)
    (hw : ∀ env loc, va.vals.map (pval loc) = wsa env → vb.vals.map (pval loc) = wsb env → cval loc cnd = b env) :
    CondRes W₀ R C prog st ctx cnd vb.st (va.stmts ++ vb.stmts) b := by
  obtain ⟨hst, hra, hrb, hrun⟩ := ExprRes.seq W₀ R C prog hctx ha hb
  refine ⟨hst, hp ha.2.1 hb.2.1, hr hra hrb, fun env s₀ hc => ?_⟩
  obtain ⟨s₂, hrun₂, hfr, hwa, hwb⟩ := hrun env s₀ hc
  exact ⟨s₂, hrun₂, hfr, hw env s₂.loc hwa hwb⟩

/-- A condition computed from a condition -/
theorem CondRes.map {Γ : List (Ty N)} {st : St N} {ctx : Ctx} {cnd : L.Cond} {st' : St N} {ss : List L.Stmt}
    {b b' : Env N (W₀.instW R C).env Γ → Bool} (h : CondRes W₀ R C prog st ctx cnd st' ss b) (cnd' : L.Cond)
    (hp : pureC cnd = true → pureC cnd' = true)
    (hr : readsInC ctx st.next st'.next cnd → readsInC ctx st.next st'.next cnd')
    (hw : ∀ env loc, cval loc cnd = b env → cval loc cnd' = b' env) :
    CondRes W₀ R C prog st ctx cnd' st' ss b' := by
  obtain ⟨hs, hp₀, hr₀, hrun⟩ := h
  refine ⟨hs, hp hp₀, hr hr₀, fun env s₀ hc => ?_⟩
  obtain ⟨s₁, hrun₁, hfr, hw₁⟩ := hrun env s₀ hc
  exact ⟨s₁, hrun₁, hfr, hw env s₁.loc hw₁⟩

/-! ### Small facts -/

omit [TypeNames N] [Repr N] in
theorem StOK.res {st st' : St N} (h : StOK st st') {R : List (Ty N)} {C : List CArg}
    (hres : st.resolve = subst R C) : st'.resolve = subst R C :=
  h.2.1.trans hres

omit [TypeNames N] [Repr N] in
theorem StOK.resC {st st' : St N} (h : StOK st st') {C : List CArg} (hresC : st.resolveC = substCArg C) :
    st'.resolveC = substCArg C :=
  h.2.2.trans hresC

theorem mem_single {α : Type} {P : α → Prop} {x : α} (h : P x) : ∀ y ∈ [x], P y := by
  intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact h

theorem readsIn_word_mem (ctx : Ctx) (lo hi n : Nat) : ∀ e' ∈ [word n], readsIn ctx lo hi e' :=
  mem_single (readsIn_word ctx lo hi n)

theorem readsIn_bin {ctx : Ctx} {lo hi : Nat} (op : L.BinOp) (a b : L.Expr) (ha : readsIn ctx lo hi a)
    (hb : readsIn ctx lo hi b) : readsIn ctx lo hi (.bin op a b) := ⟨ha, hb⟩

theorem readsIn_cmpw {ctx : Ctx} {lo hi : Nat} (c : L.Cmp) (a b : L.Expr) (ha : readsIn ctx lo hi a)
    (hb : readsIn ctx lo hi b) : readsIn ctx lo hi (.cmpw c a b) := ⟨ha, hb⟩

theorem readsInC_cmp {ctx : Ctx} {lo hi : Nat} (c : L.Cmp) (a b : L.Expr) (ha : readsIn ctx lo hi a)
    (hb : readsIn ctx lo hi b) : readsInC ctx lo hi (.cmp c a b) := ⟨ha, hb⟩

theorem readsInC_not {ctx : Ctx} {lo hi : Nat} (c : L.Cond) (hc : readsInC ctx lo hi c) :
    readsInC ctx lo hi (.not c) := hc

theorem readsIn_ctorVals {ctx : Ctx} {lo hi : Nat} (tagged : Bool) (vs : List (List Layout)) (v : Nat)
    (fields : List L.Expr) (hr : ∀ e' ∈ fields, readsIn ctx lo hi e') :
    ∀ e' ∈ ctorVals tagged vs v fields, readsIn ctx lo hi e' := by
  intro e' he'
  simp only [ctorVals, List.mem_append, List.mem_replicate] at he'
  rcases he' with ((h | h) | h) | h
  · cases tagged with
    | true => simp only [List.mem_singleton, ↓reduceIte] at h; subst h; exact readsIn_word ..
    | false => simp at h
  · obtain ⟨_, rfl⟩ := h; exact readsIn_word ..
  · exact hr e' h
  · obtain ⟨_, rfl⟩ := h; exact readsIn_word ..

theorem readsIn_cont {ctx : Ctx} {lo hi : Nat} (n m : Nat) (vals : List L.Expr)
    (hr : ∀ e' ∈ vals, readsIn ctx lo hi e') :
    ∀ e' ∈ word n :: vals ++ List.replicate m (word 0), readsIn ctx lo hi e' := by
  intro e' he'
  simp only [List.mem_cons, List.mem_append, List.mem_replicate] at he'
  rcases he' with (rfl | h) | ⟨_, rfl⟩
  · exact readsIn_word ..
  · exact hr e' h
  · exact readsIn_word ..

theorem readsIn_brk {ctx : Ctx} {lo hi : Nat} (n m : Nat) (vals : List L.Expr)
    (hr : ∀ e' ∈ vals, readsIn ctx lo hi e') :
    ∀ e' ∈ word n :: List.replicate m (word 0) ++ vals, readsIn ctx lo hi e' := by
  intro e' he'
  simp only [List.mem_cons, List.mem_append, List.mem_replicate] at he'
  rcases he' with (rfl | ⟨_, rfl⟩) | h
  · exact readsIn_word ..
  · exact readsIn_word ..
  · exact hr e' h

theorem vars_map_pval (loc : L.Locals) (ls : List Nat) : (vars ls).map (pval loc) = ls.map loc := by
  simp only [vars, List.map_map]; rfl

theorem RunsTo.ite_true {p : L.Prog} {cnd : L.Cond} (hc : pureC cnd = true) {t e : List L.Stmt} {s₀ s₁ : L.St}
    {sig : L.Sig} (hcv : cval s₀.loc cnd = true) (h : RunsTo p t s₀ sig s₁) :
    ∃ n, (L.exec p n (.ite cnd (seqOf t) (seqOf e))).run s₀ = .ok (sig, s₁) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n + 1, ?_⟩
  rw [exec_ite p n cnd hc, hcv]; simp only [↓reduceIte]
  exact L.exec_le p (Nat.le_succ n) _ _ _ hn

theorem RunsTo.ite_false {p : L.Prog} {cnd : L.Cond} (hc : pureC cnd = true) {t e : List L.Stmt} {s₀ s₁ : L.St}
    {sig : L.Sig} (hcv : cval s₀.loc cnd = false) (h : RunsTo p e s₀ sig s₁) :
    ∃ n, (L.exec p n (.ite cnd (seqOf t) (seqOf e))).run s₀ = .ok (sig, s₁) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n + 1, ?_⟩
  rw [exec_ite p n cnd hc, hcv]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact L.exec_le p (Nat.le_succ n) _ _ _ hn

omit [TypeNames N] in
/-- The instance a call records: its name, the state -/
theorem crateInst_ok {st : St N} (hres : st.resolve = subst R C) (hresC : st.resolveC = substCArg C)
    (base : String) (targs : List (Ty N)) (cargs : List CArg) {name : String} {st₁ : St N}
    (h : crateInst st base targs cargs = (name, st₁)) :
    name = instName R C base targs cargs ∧ StOK st st₁ ∧ st₁.next = st.next := by
  have hci := crateInst_spec st base targs cargs
  rw [h] at hci
  simp only at hci
  obtain ⟨hname, hn, hr, hrC⟩ := hci
  exact ⟨by rw [hname, instName, hres, hresC, substs_eq_map], ⟨by omega, hr, hrC⟩, hn⟩

/-! ### The conditional expression and the calls -/

/-- A conditional: the condition, then the branch taken stores its value in the fresh locals -/
theorem ExprRes.ite {Γ : List (Ty N)} {st st₁ st₂ : St N} {ctx : Ctx} (hctx : CtxBelow ctx st.next)
    {cnd : L.Cond} {ss : List L.Stmt} {b : Env N (W₀.instW R C).env Γ → Bool}
    (hC : CondRes W₀ R C prog st ctx cnd st₁ ss b) {l : Layout} {ls : List Nat}
    (hf : fresh st₁ l.size = (ls, st₂)) {wt we : Env N (W₀.instW R C).env Γ → List L.Word}
    (hlen : ∀ env, (wt env).length = l.size ∧ (we env).length = l.size)
    {vt ve : Val N} (hT : ExprRes W₀ R C prog st₂ ctx vt wt) (hE : ExprRes W₀ R C prog vt.st ctx ve we) :
    ExprRes W₀ R C prog st ctx
      ⟨ss ++ [.ite cnd (seqOf (vt.stmts ++ sets ls vt.vals)) (seqOf (ve.stmts ++ sets ls ve.vals))], vars ls, ve.st⟩
      (fun env => if b env then wt env else we env) := by
  have hf' := fresh_spec st₁ l.size
  rw [hf] at hf'; simp only at hf'
  obtain ⟨hnd, hlsl, hrange, hn₂, hr₂, hrC₂⟩ := hf'
  obtain ⟨hsC, hpC, hrC, hrunC⟩ := hC
  obtain ⟨hsT, hpT, hrT, hrunT⟩ := hT
  obtain ⟨hsE, hpE, hrE, hrunE⟩ := hE
  have hst₂ : StOK st₁ st₂ := ⟨by omega, hr₂, hrC₂⟩
  have hst : StOK st ve.st := hsC.trans (hst₂.trans (hsT.trans hsE))
  have hls : ∀ x ∈ ls, st.next ≤ x ∧ x < st₂.next := fun x hx =>
    ⟨by have := (hrange x hx).1; have := hsC.1; omega, by have := (hrange x hx).2; omega⟩
  refine ⟨hst, by simp [vars, List.all_map, pureE], ?_, ?_⟩
  · intro e' he'
    simp only [vars, List.mem_map] at he'
    obtain ⟨x, hx, rfl⟩ := he'
    refine Or.inr ⟨(hls x hx).1, ?_⟩
    exact Nat.lt_of_lt_of_le (hls x hx).2 (Nat.le_trans hsT.1 hsE.1)
  · intro env s₀ hc
    obtain ⟨s₁, hrun₁, hfr₁, hcv⟩ := hrunC env s₀ hc
    have hc₁ : CtxRel (W₀.instW R C) st₂.resolve ctx env s₁.loc := by
      rw [hst₂.2.1, hsC.2.1]; exact CtxRel_frame W₀ R C hctx hfr₁ hc
    -- the branch taken: the statements of its value from `s₁`, then the stores
    have branch : ∀ (st' : St N) (v : Val N) (ws : Env N (W₀.instW R C).env Γ → List L.Word), StOK st₂ st' →
        (ws env).length = l.size → ExprRes W₀ R C prog st' ctx v ws →
        CtxRel (W₀.instW R C) st'.resolve ctx env s₁.loc →
        ∃ s₃, RunsTo prog (v.stmts ++ sets ls v.vals) s₁ .normal s₃ ∧ Frame st.next s₀ s₃ ∧
          (vars ls).map (pval s₃.loc) = ws env := by
      intro st' v ws hst' hlen' hV hc'
      obtain ⟨hsV, hpV, hrV, hrunV⟩ := hV
      obtain ⟨s₂, hrun₂, hfr₂, hw₂⟩ := hrunV env s₁ hc'
      have hlenv : ls.length = v.vals.length := by rw [hlsl, ← hlen', ← hw₂, List.length_map]
      obtain ⟨s₃, hrun₃, hm₃, hout₃, hmap₃⟩ := RunsTo.sets prog ls v.vals hlenv hnd hpV s₂
        (fun loc hloc e' he' => pval_frame ctx _ _ s₂.loc loc
          (fun ls' hls' x hx => hloc x (fun hxl => by have := hctx ls' hls' x hx; have := (hls x hxl).1; omega))
          (fun x hx1 _ => hloc x (fun hxl => by have := (hls x hxl).2; have := hst'.1; omega)) e' (hrV e' he'))
      refine ⟨s₃, RunsTo.append hrun₂ hrun₃, ⟨by rw [hm₃, hfr₂.1, hfr₁.1], fun x hx => ?_⟩, ?_⟩
      · rw [hout₃ x (fun hxl => by have := (hls x hxl).1; omega),
          hfr₂.2 x (by have := hst'.1; have := hst₂.1; have := hsC.1; omega), hfr₁.2 x hx]
      · rw [vars_map_pval, hmap₃, hw₂]
    beta_reduce
    cases hb : b env
    · obtain ⟨s₃, hrun₃, hfr₃, hw₃⟩ := branch vt.st ve we hsT (hlen env).2 ⟨hsE, hpE, hrE, hrunE⟩
        (by rw [hsT.2.1]; exact hc₁)
      refine ⟨s₃, RunsTo.append hrun₁ (RunsTo.cons (RunsTo.ite_false hpC (by rw [hcv, hb]) hrun₃)
        (RunsTo.nil _ _)), hfr₃, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]; exact hw₃
    · obtain ⟨s₃, hrun₃, hfr₃, hw₃⟩ := branch st₂ vt wt (StOK.refl _) (hlen env).1 ⟨hsT, hpT, hrT, hrunT⟩ hc₁
      refine ⟨s₃, RunsTo.append hrun₁ (RunsTo.cons (RunsTo.ite_true hpC (by rw [hcv, hb]) hrun₃)
        (RunsTo.nil _ _)), hfr₃, ?_⟩
      simp only [↓reduceIte]; exact hw₃

/-- A call: the arguments, then the callee (by its specification) stores its results in
the fresh locals -/
theorem ExprRes.call {Γ inputs : List (Ty N)} {output : Ty N} {st : St N} {ctx : Ctx}
    {as : Val N} {ls₀ : List Layout} {args : Env N (W₀.instW R C).env Γ → Env N (W₀.instW R C).env inputs}
    (hA : ExprRes W₀ R C prog st ctx as (fun env => wordsEnvL (W₀.instW R C) ls₀ inputs (args env)))
    (name : String) (impl : Env N (W₀.instW R C).env inputs → output.denote (W₀.instW R C).env) (l : Layout)
    (hrun : ∀ xs mem, ∃ n, L.run prog n name (wordsEnvL (W₀.instW R C) ls₀ inputs xs) mem =
      .ok (words (W₀.instW R C) l output (impl xs), mem))
    (hlen : ∀ x, (words (W₀.instW R C) l output x).length = l.size)
    {st₁ st₂ : St N} (hst₁ : StOK as.st st₁) (hn₁ : st₁.next = as.st.next) {ls : List Nat}
    (hf : fresh st₁ l.size = (ls, st₂)) :
    ExprRes W₀ R C prog st ctx ⟨as.stmts ++ [.call ls name as.vals], vars ls, st₂⟩
      (fun env => words (W₀.instW R C) l output (impl (args env))) := by
  have hf' := fresh_spec st₁ l.size
  rw [hf] at hf'; simp only at hf'
  obtain ⟨hnd, hlsl, hrange, hn₂, hr₂, hrC₂⟩ := hf'
  obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
  have hst₂ : StOK st₁ st₂ := ⟨by omega, hr₂, hrC₂⟩
  refine ⟨hsA.trans (hst₁.trans hst₂), by simp [vars, List.all_map, pureE], ?_, ?_⟩
  · intro e' he'
    simp only [vars, List.mem_map] at he'
    obtain ⟨x, hx, rfl⟩ := he'
    exact Or.inr ⟨Nat.le_trans hsA.1 (hn₁ ▸ (hrange x hx).1), hn₂ ▸ (hrange x hx).2⟩
  · intro env s₀ hc
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA env s₀ hc
    obtain ⟨n, hn⟩ := hrun (args env) s₁.mem
    have hinv := invoke_of_run prog n name _ s₁ _ _ hn
    beta_reduce at hw₁
    rw [← hw₁] at hinv
    have hexec := exec_call prog n ls name as.vals hpA s₁ _ _ hinv
    have hlen' : (words (W₀.instW R C) l output (impl (args env))).length = ls.length := by rw [hlen, hlsl]
    obtain ⟨hm, hout, hmap⟩ := setLocs_spec ls _ { mem := s₁.mem, loc := s₁.loc } hnd hlen'
    refine ⟨_, RunsTo.append hrun₁ (RunsTo.cons ⟨n + 1, hexec⟩ (RunsTo.nil _ _)),
      ⟨hm.trans hfr₁.1, fun x hx => ?_⟩, ?_⟩
    · exact (hout x (fun hxl => by have := (hrange x hxl).1; have := hsA.1; omega)).trans (hfr₁.2 x hx)
    · rw [vars_map_pval, hmap]

/-! ## The expression theorem

The compiled expressions of an expression of the IR hoist the statements of its
conditionals, calls and globals; from any state whose locals hold the words of the
environment, the statements run and the expressions evaluate to the words of the value of
the expression (`ExprRes`). The IR is typed at the environment of an instance
(`WEnv.instW W₀ R C`), the compiler resolving the type variables by the substitution of
the instance; the callees are assumed correct (`IExpr.callees`). -/

variable (hplat : System.Platform.numBits = 64)
variable [DecidableEq N]

/-- The length of the words at the layout of a type -/
theorem words_len {st : St N} (hres : st.resolve = subst R C) {τ : Ty N} {l : Layout}
    (hl : layout st.resolve τ = .ok l) (x : τ.denote (W₀.instW R C).env) :
    (words (W₀.instW R C) l τ x).length = l.size := by
  rw [words_instW]
  exact words_length W₀ l _ _ maxDepth (by rw [hres] at hl; exact hl)


/-- The statement of the expression theorem, for the expressions of size at most `n` -/
def ExprP (n : Nat) : Prop :=
  ∀ (st : St N), st.resolve = subst R C → st.resolveC = substCArg C → ∀ (ctx : Ctx), CtxBelow ctx st.next →
    ∀ {Γ : List (Ty N)} {τ : Ty N} (e : IExpr N F G (W₀.instW R C).env Γ τ), sizeOf e ≤ n →
    e.std → e.callees W₀ R C prog → ∀ (v : Val N), expr st ctx e = .ok v →
    ∀ (l : Layout), layout st.resolve τ = .ok l →
    ExprRes W₀ R C prog st ctx v (fun env => words (W₀.instW R C) l τ (e.denote env))

def ExprsP (n : Nat) : Prop :=
  ∀ (st : St N), st.resolve = subst R C → st.resolveC = substCArg C → ∀ (ctx : Ctx), CtxBelow ctx st.next →
    ∀ {Γ : List (Ty N)} {tys : List (Ty N)} (es : IExprs N F G (W₀.instW R C).env Γ tys), sizeOf es ≤ n →
    es.std → es.callees W₀ R C prog → ∀ (v : Val N), exprs st ctx es = .ok v →
    ∀ (ls : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls →
    ExprRes W₀ R C prog st ctx v (fun env => wordsEnvL (W₀.instW R C) ls tys (es.denote env))

def CondP (n : Nat) : Prop :=
  ∀ (st : St N), st.resolve = subst R C → st.resolveC = substCArg C → ∀ (ctx : Ctx), CtxBelow ctx st.next →
    ∀ {Γ : List (Ty N)} (c : ICond N F G (W₀.instW R C).env Γ), sizeOf c ≤ n →
    c.std → c.callees W₀ R C prog → ∀ (cnd : L.Cond) (st' : St N) (ss : List L.Stmt),
    cond st ctx c = .ok (cnd, st', ss) →
    CondRes W₀ R C prog st ctx cnd st' ss (fun env => @decide (c.denote env).prop (c.denote env).dec)

def CondWP (n : Nat) : Prop :=
  ∀ (st : St N), st.resolve = subst R C → st.resolveC = substCArg C → ∀ (ctx : Ctx), CtxBelow ctx st.next →
    ∀ {Γ : List (Ty N)} (c : ICond N F G (W₀.instW R C).env Γ), sizeOf c ≤ n →
    c.std → c.callees W₀ R C prog → ∀ (e : L.Expr) (st' : St N) (ss : List L.Stmt),
    condW st ctx c = .ok (e, st', ss) →
    ExprRes W₀ R C prog st ctx ⟨ss, [e], st'⟩ (fun env => [boolWord (@decide (c.denote env).prop (c.denote env).dec)])

include hplat in
theorem expr_correct_aux : ∀ (n : Nat),
    ExprP (F := F) (G := G) W₀ R C prog n ∧ ExprsP (F := F) (G := G) W₀ R C prog n ∧
      CondP (F := F) (G := G) W₀ R C prog n ∧ CondWP (F := F) (G := G) W₀ R C prog n
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro st _ _ ctx _ Γ τ e hn; cases e <;> simp at hn
    · intro st _ _ ctx _ Γ tys es hn; cases es <;> simp at hn
    · intro st _ _ ctx _ Γ c hn; cases c <;> simp at hn
    · intro st _ _ ctx _ Γ c hn; cases c <;> simp at hn
  | n + 1 => by
    obtain ⟨ihe, ihes, ihc, ihcw⟩ := expr_correct_aux n
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro st hres hresC ctx hctxb Γ τ e hsz hstd hcal v h l hl
      cases e with
      | var x =>
          cases hls : ctx[x.toNat]? with
          | none => simp only [expr, lookup, hls, Bind.bind, Except.bind] at h; cases h
          | some ls =>
            simp only [expr, lookup, hls, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
            cases h
            refine ExprRes.pure W₀ R C prog st ctx _ (by simp [vars, List.all_map, pureE])
              (readsIn_vars ls (List.mem_of_getElem? hls)) ?_
            intro env loc hctx
            obtain ⟨ls', hls', hw⟩ := hctx _ x l hl
            rw [hls] at hls'
            cases hls'
            rw [vars_map_pval, hw]
            simp only [IExpr.denote]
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
            refine ExprRes.pure W₀ R C prog st ctx _ rfl (readsIn_word_mem _ _ _ _) ?_
            intro env loc _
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
            refine ExprRes.pure W₀ R C prog st ctx _ rfl (readsIn_word_mem _ _ _ _) ?_
            intro env loc _
            unfold_words
            simp only [List.map, pval_word, IExpr.denote, scalarWord_iscalarLit hplat ty hb n hn]
      | boolLit b =>
          simp only [expr, Pure.pure, Except.pure] at h
          cases h
          rw [layout_eq R C st hres] at hl
          obtain rfl := layoutAt_bool _ _ hl
          refine ExprRes.pure W₀ R C prog st ctx _ rfl (readsIn_word_mem _ _ _ _) ?_
          intro env loc _
          unfold_words
          cases b <;> simp [IExpr.denote, pval, word, boolWord]
      | unitLit =>
          simp only [expr, Pure.pure, Except.pure] at h
          cases h
          rw [layout_eq R C st hres] at hl
          obtain rfl := layoutAt_unit _ _ hl
          refine ExprRes.pure W₀ R C prog st ctx _ rfl (readsIn_word_mem _ _ _ _) ?_
          intro env loc _
          unfold_words; rfl
      | scalarBitop op ty a b =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i hc
            have hb := check64_ok _ hc
            split at h
            · cases h
            · rename_i va hva
              have hA := ihe st hres hresC ctx hctxb a (by simp at hsz; omega) hstd.1 hcal.1 va hva .word
                (by rw [layout_eq R C st hres]; exact layoutAt_scalar_ok _ _ hb)
              split at h
              · cases h
              · rename_i vb hvb
                have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b
                  (by simp at hsz; omega) hstd.2 hcal.2 vb hvb .word
                  (by rw [layout_eq R C va.st (hA.1.res hres)]; exact layoutAt_scalar_ok _ _ hb)
                split at h
                · cases h
                · rename_i r hr
                  obtain ⟨a', b', st', ss⟩ := r
                  obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st' ss hr
                  simp only [Pure.pure, Except.pure] at h
                  cases h
                  rw [layout_eq R C st hres] at hl
                  obtain ⟨rfl, _⟩ := layoutAt_scalar _ _ _ hl
                  refine ExprRes.seq2 W₀ R C prog hctxb hA hB _ ?_ ?_ ?_
                  · rw [ha', hb']; intro hpa hpb
                    simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                    simp [pureE, hpa, hpb]
                  · rw [ha', hb']; intro hra hrb
                    exact mem_single (readsIn_bin _ _ _ (hra _ (List.mem_singleton_self _)) (hrb _ (List.mem_singleton_self _)))
                  · rw [ha', hb']; intro env loc hwa hwb
                    simp only [List.map, words, List.cons.injEq, and_true] at hwa hwb
                    simp only [List.map, pval, hwa, hwb, IExpr.denote, scalarWord_bitop hplat op ty hb, words]
      | bitNot ty a =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i hc
            have hb := check64_ok _ hc
            split at h
            · cases h
            · rename_i va hva
              have hA := ihe st hres hresC ctx hctxb a (by simp at hsz; omega) hstd hcal va hva .word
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
                refine ExprRes.map W₀ R C prog hA _ ?_ ?_ ?_
                · rw [ha']; intro hpa
                  simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa
                  simp [pureE, hpa, pureE_word]
                · rw [ha']; intro hra
                  exact mem_single (readsIn_bin _ _ _ (hra _ (List.mem_singleton_self _)) (readsIn_word ..))
                · rw [ha']; intro env loc hwa
                  simp only [List.map, words, List.cons.injEq, and_true] at hwa
                  simp only [List.map, pval, hwa, pval_word, IExpr.denote, scalarWord_bitNot hplat ty hb, words]
                  rfl
      | cast src tgt a =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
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
                have hA := ihe st hres hresC ctx hctxb a (by simp at hsz; omega) hstd hcal va hva .word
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
                  refine ExprRes.map W₀ R C prog hA _ ?_ ?_ ?_
                  · rw [ha']; intro hpa
                    simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa
                    simp [pureE_norm _ _ hpa]
                  · rw [ha']; intro hra
                    exact mem_single (readsIn_norm _ _ (hra _ (List.mem_singleton_self _)))
                  · rw [ha']; intro env loc hwa
                    simp only [List.map, words, List.cons.injEq, and_true] at hwa
                    simp only [List.map, pval_norm, hwa, IExpr.denote, scalarWord_cast hplat src tgt hbs hbt, words]
      | castFromBool tgt a =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i hct
            have hbt := check64_ok _ hct
            have hA := ihe st hres hresC ctx hctxb a (by simp at hsz; omega) hstd hcal v h .word
              (by rw [layout_eq R C st hres]; rfl)
            rw [layout_eq R C st hres] at hl
            obtain ⟨rfl, _⟩ := layoutAt_scalar _ _ _ hl
            refine ExprRes.congr W₀ R C prog hA ?_
            intro env loc hwa
            rw [hwa]
            unfold_words
            simp only [IExpr.denote, scalarWord_castFromBool hplat tgt hbt]
      | boolBinop op a b =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i va hva
            have hA := ihe st hres hresC ctx hctxb a (by simp at hsz; omega) hstd.1 hcal.1 va hva .word
              (by rw [layout_eq R C st hres]; rfl)
            split at h
            · cases h
            · rename_i vb hvb
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b
                (by simp at hsz; omega) hstd.2 hcal.2 vb hvb .word
                (by rw [layout_eq R C va.st (hA.1.res hres)]; rfl)
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st', ss⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st' ss hr
                simp only [Pure.pure, Except.pure] at h
                cases h
                rw [layout_eq R C st hres] at hl
                obtain rfl := layoutAt_bool _ _ hl
                refine ExprRes.seq2 W₀ R C prog hctxb hA hB _ ?_ ?_ ?_
                · rw [ha', hb']; intro hpa hpb
                  simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                  simp [pureE, hpa, hpb]
                · rw [ha', hb']; intro hra hrb
                  exact mem_single (readsIn_bin _ _ _ (hra _ (List.mem_singleton_self _)) (hrb _ (List.mem_singleton_self _)))
                · rw [ha', hb']; intro env loc hwa hwb
                  simp only [List.map, words, List.cons.injEq, and_true] at hwa hwb
                  simp only [List.map, pval, hwa, hwb, IExpr.denote, words]
                  cases op <;> simp only [BoolBinop.denote, boolop, L.BinOp.eval, boolWord_and, boolWord_or,
                    boolWord_xor]
      | boolNot a =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i va hva
            have hA := ihe st hres hresC ctx hctxb a (by simp at hsz; omega) hstd hcal va hva .word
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
              refine ExprRes.map W₀ R C prog hA _ ?_ ?_ ?_
              · rw [ha']; intro hpa
                simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa
                simp [pureE, hpa, pureE_word]
              · rw [ha']; intro hra
                exact mem_single (readsIn_bin _ _ _ (hra _ (List.mem_singleton_self _)) (readsIn_word ..))
              · rw [ha']; intro env loc hwa
                simp only [List.map, words, List.cons.injEq, and_true] at hwa
                simp only [List.map, pval, hwa, pval_word, IExpr.denote, L.BinOp.eval, decide_not, boolWord_not, words]
                rfl
      | bne a b =>
          rename_i α inst
          simp only [IExpr.callees] at hcal
          obtain ⟨hcmp, hbeq, hstda, hstdb⟩ := hstd
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i sg hsg
            have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
            split at h
            · cases h
            · rename_i va hva
              have hA := ihe st hres hresC ctx hctxb a (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
              split at h
              · cases h
              · rename_i vb hvb
                have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b
                  (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
                split at h
                · cases h
                · rename_i r hr
                  obtain ⟨a', b', st', ss⟩ := r
                  obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st' ss hr
                  simp only [Pure.pure, Except.pure] at h
                  cases h
                  rw [layout_eq R C st hres] at hl
                  obtain rfl := layoutAt_bool _ _ hl
                  refine ExprRes.seq2 W₀ R C prog hctxb hA hB _ ?_ ?_ ?_
                  · rw [ha', hb']; intro hpa hpb
                    simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                    simp [pureE, hpa, hpb]
                  · rw [ha', hb']; intro hra hrb
                    exact mem_single (readsIn_cmpw _ _ _ (hra _ (List.mem_singleton_self _)) (hrb _ (List.mem_singleton_self _)))
                  · rw [ha', hb']; intro env loc hwa hwb
                    simp only [List.map] at hwa hwb
                    simp only [List.map, pval, IExpr.denote]
                    unfold_words
                    rw [bne_words hplat W₀ R C st hres α hcmp inst hbeq sg hsg (a.denote env) (b.denote env)
                      (pval loc a') (pval loc b') hwa hwb]
      | decide c =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i r hr
            obtain ⟨e', st', ss⟩ := r
            have hC := ihcw st hres hresC ctx hctxb c (by simp at hsz; omega) hstd hcal e' st' ss hr
            simp only [Pure.pure, Except.pure] at h
            cases h
            rw [layout_eq R C st hres] at hl
            obtain rfl := layoutAt_bool _ _ hl
            refine ExprRes.congr W₀ R C prog hC ?_
            intro env loc hw
            rw [hw]
            unfold_words
            simp only [IExpr.denote]
      | ite c t e =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          obtain ⟨hstdc, hstdt, hstde⟩ := hstd
          obtain ⟨hcalc, hcalt, hcale⟩ := hcal
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i r hr
            obtain ⟨cnd, st₁, ss⟩ := r
            have hC := ihc st hres hresC ctx hctxb c (by simp at hsz; omega) hstdc hcalc cnd st₁ ss hr
            simp only [slots, hC.1.2.1, hl, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
            generalize hf : fresh st₁ l.size = q at h
            obtain ⟨ls, st₂⟩ := q
            try simp only at h
            have hf' := fresh_spec st₁ l.size
            rw [hf] at hf'; simp only at hf'
            have hst₂ : StOK st₁ st₂ := ⟨by rw [hf'.2.2.2.1]; omega, hf'.2.2.2.2.1, hf'.2.2.2.2.2⟩
            have hst₂' := hC.1.trans hst₂
            split at h
            · cases h
            · rename_i vt hvt
              have hT := ihe st₂ (hst₂'.res hres) (hst₂'.resC hresC) ctx (hctxb.mono hst₂'.1) t
                (by simp at hsz; omega) hstdt hcalt vt hvt l (by rw [hst₂'.2.1]; exact hl)
              split at h
              · cases h
              · rename_i ve hve
                have hst₃ := hst₂'.trans hT.1
                have hE := ihe vt.st (hst₃.res hres) (hst₃.resC hresC) ctx (hctxb.mono hst₃.1) e
                  (by simp at hsz; omega) hstde hcale ve hve l (by rw [hst₃.2.1]; exact hl)
                cases h
                refine ExprRes.congr W₀ R C prog (ExprRes.ite W₀ R C prog hctxb hC hf
                  (fun env => ⟨words_len W₀ R C hres hl _, words_len W₀ R C hres hl _⟩) hT hE) ?_
                intro env loc hw
                rw [hw]
                simp only [IExpr.denote]
                by_cases hp : (c.denote env).prop
                · rw [@decide_eq_true _ (c.denote env).dec hp]
                  simp only [↓reduceIte, eq_true hp]
                · rw [@decide_eq_false _ (c.denote env).dec hp]
                  simp only [Bool.false_eq_true, ↓reduceIte, eq_false hp]
      | tuple es =>
          rename_i tys
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          rw [layout_eq R C st hres] at hl
          simp only [subst] at hl
          obtain ⟨ls, rfl, hls⟩ := layoutAt_tuple _ _ _ hl
          have hA := ihes st hres hresC ctx hctxb es (by simp at hsz; omega) hstd hcal v (by simpa [expr] using h) ls hls
          refine ExprRes.congr W₀ R C prog hA ?_
          intro env loc hw
          rw [hw]
          unfold_words
          simp only [IExpr.denote]
          rw [wordsTuple_toTuple _ ls _ _ (by rw [layoutsAt_length _ _ _ hls, substs_eq_map, List.length_map])]
      | ctor T vi targs cargs fields hf args =>
          rename_i el ct
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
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
                  have hA := ihes st hres hresC ctx hctxb args (by simp at hsz; omega) hstd hcal as has vs[vi]
                    (layoutsAt_of_checked R C st hres targs cargs fields _ _ hlen hk' hvsk)
                  refine ExprRes.map W₀ R C prog hA _ (ctorVals_pure _ _ _ _) (readsIn_ctorVals _ _ _ _) ?_
                  intro env loc hwa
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
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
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
                      | builtin b => cases b <;> simp_all [TypeRef.representable]
                      | crate T => simp_all [TypeRef.representable]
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
                    have hE := ihe st hres hresC ctx hctxb e (by simp at hsz; omega) hstd hcal ve hve _ hlay
                    refine ExprRes.map W₀ R C prog hE _ ?_ ?_ ?_
                    · intro hpe
                      exact List.all_eq_true.mpr (fun e' he' => List.all_eq_true.mp hpe e'
                        (List.mem_of_mem_drop (List.mem_of_mem_take he')))
                    · intro hre e' he'
                      exact hre e' (List.mem_of_mem_drop (List.mem_of_mem_take he'))
                    intro env loc hwe
                    rw [List.map_take, List.map_drop, hwe]
                    simp only [IExpr.denote, variantOffset, List.take_zero, List.map_nil, List.sum_nil,
                      Nat.add_zero, List.getD_cons_zero]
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
      | global g targs cargs τ hg =>
          simp only [IExpr.callees] at hcal
          obtain ⟨ls₀, l₀, hls₀, hl₀, hrun⟩ := hcal
          obtain rfl := layoutsAt_nil _ _ hls₀
          have hl' := hl
          rw [layout_eq R C st hres, hl₀] at hl'
          simp only [Except.ok.injEq] at hl'
          obtain rfl : l = _ := hl'.symm
          simp only [expr, slots, hl, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
          simp only [resolveArgs_eq st R C hres hresC] at h
          split at h
          · cases h
          · rename_i u hchk
            generalize hci : crateInst st (ctorName g) targs cargs = p at h
            obtain ⟨name, st₁⟩ := p
            simp only [callTo] at h
            generalize hf : fresh st₁ l.size = q at h
            obtain ⟨ls, st₂⟩ := q
            try simp only at h
            cases h
            obtain ⟨rfl, hst₁, hn₁⟩ := crateInst_ok R C hres hresC _ _ _ hci
            refine ExprRes.congr W₀ R C prog (ExprRes.call W₀ R C prog (as := { vals := [], st := st }) (args := fun _ => Env.nil)
              (ExprRes.pure W₀ R C prog st ctx [] rfl (fun _ h => (List.not_mem_nil h).elim) (fun _ _ _ => rfl))
              (instName R C (ctorName g) targs cargs)
              (fun (_ : Env N (W₀.instW R C).env []) => (IExpr.global (N := N) (F := F) (G := G) (Γ := []) g targs cargs τ hg).denote .nil)
              l hrun (words_len W₀ R C hres hl) hst₁ hn₁ hf) ?_
            intro env loc hw
            rw [hw]
            simp only [IExpr.denote]
      | call f targs cargs inputs output h₁ h₂ args =>
          cases f with
          | prim p =>
            simp only [expr, Bind.bind, Except.bind] at h
            split at h
            · cases h
            · cases h
          | crate fn =>
            simp only [IExpr.std] at hstd
            simp only [IExpr.callees] at hcal
            obtain ⟨⟨ls₀, l₀, hls₀, hl₀, hrun⟩, hcala⟩ := hcal
            have hl' := hl
            rw [layout_eq R C st hres, hl₀] at hl'
            simp only [Except.ok.injEq] at hl'
            obtain rfl : l = _ := hl'.symm
            simp only [expr, Bind.bind, Except.bind] at h
            split at h
            · cases h
            · rename_i u hsig
              split at h
              · cases h
              · rename_i as has
                have hA := ihes st hres hresC ctx hctxb args (by simp at hsz; omega) hstd hcala as has ls₀ hls₀
                simp only [CompileL.call, slots, hA.1.2.1, hl, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
                generalize hci : crateInst as.st (ctorName fn) targs cargs = p at h
                obtain ⟨name, st₁⟩ := p
                simp only [callTo] at h
                generalize hf : fresh st₁ l.size = q at h
                obtain ⟨ls, st₂⟩ := q
                try simp only at h
                cases h
                obtain ⟨rfl, hst₁, hn₁⟩ := crateInst_ok R C (hA.1.res hres) (hA.1.resC hresC) _ _ _ hci
                refine ExprRes.congr W₀ R C prog (ExprRes.call W₀ R C prog hA
                  (instName R C (ctorName fn) targs cargs) (callImpl (.crate fn) targs cargs inputs τ h₁ h₂)
                  l hrun (words_len W₀ R C hres hl) hst₁ hn₁ hf) ?_
                intro env loc hw
                rw [hw, IExpr.denote_call]
      | continue_ α β e =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          rw [layout_eq R C st hres] at hl
          simp only [subst] at hl
          obtain ⟨la, lb, rfl, ha, hb⟩ := layoutAt_cf _ _ _ _ hl
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i ve hve
            have hE := ihe st hres hresC ctx hctxb e (by simp at hsz; omega) hstd hcal ve hve la
              (by rw [layout_eq R C st hres]; exact ha)
            simp only [slots, layout_eq R C st hres, hb, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
            cases h
            refine ExprRes.map W₀ R C prog hE _ (fun hp => by simp [hp, List.all_replicate, pureE_word])
              (readsIn_cont _ _ _) ?_
            intro env loc hw
            simp only [IExpr.denote, List.map_cons, List.map_append, List.map_replicate, hw, pval_word]
            simp only [words, zeros]
            try rfl
      | break_ α β e =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          rw [layout_eq R C st hres] at hl
          simp only [subst] at hl
          obtain ⟨la, lb, rfl, ha, hb⟩ := layoutAt_cf _ _ _ _ hl
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i ve hve
            have hE := ihe st hres hresC ctx hctxb e (by simp at hsz; omega) hstd hcal ve hve lb
              (by rw [layout_eq R C st hres]; exact hb)
            simp only [slots, layout_eq R C st hres, ha, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
            cases h
            refine ExprRes.map W₀ R C prog hE _ (fun hp => by simp [hp, List.all_replicate, pureE_word])
              (readsIn_brk _ _ _) ?_
            intro env loc hw
            simp only [IExpr.denote, List.map_cons, List.map_append, List.map_replicate, hw, pval_word]
            simp only [words, zeros]
            try rfl
      | appVar f a => simp [expr] at h
      | array τ k hk es => simp [expr] at h
    · intro st hres hresC ctx hctxb Γ tys es hsz hstd hcal v h ls hls
      cases es with
      | nil =>
        simp only [exprs, Pure.pure, Except.pure] at h
        cases h
        obtain rfl := layoutsAt_nil _ _ hls
        exact ExprRes.pure W₀ R C prog st ctx [] rfl (fun _ h => (List.not_mem_nil h).elim) (fun _ _ _ => rfl)
      | cons e es =>
        simp only [IExprs.std] at hstd
        simp only [IExprs.callees] at hcal
        simp only [substs] at hls
        obtain ⟨l, ls', rfl, hl, hls'⟩ := layoutsAt_cons _ _ _ _ hls
        simp only [exprs, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i ve hve
          have hE := ihe st hres hresC ctx hctxb e (by simp at hsz; omega) hstd.1 hcal.1 ve hve l
            (by rw [layout_eq R C st hres]; exact hl)
          split at h
          · cases h
          · rename_i ves hves
            have hES := ihes ve.st (hE.1.res hres) (hE.1.resC hresC) ctx (hctxb.mono hE.1.1) es
              (by simp at hsz; omega) hstd.2 hcal.2 ves hves ls' hls'
            simp only [Pure.pure, Except.pure] at h
            cases h
            refine ExprRes.seq2 W₀ R C prog hctxb hE hES _ ?_ ?_ ?_
            · intro hpe hpes; simp [hpe, hpes]
            · intro hre hrs e' he'
              rcases List.mem_append.mp he' with h' | h'
              · exact hre e' h'
              · exact hrs e' h'
            · intro env loc hwe hwes
              simp only [List.map_append, hwe, hwes, IExprs.denote, wordsEnvL]
    · intro st hres hresC ctx hctxb Γ c hsz hstd hcal cnd st' ss h
      cases c with
      | bool b =>
        simp only [ICond.std] at hstd
        simp only [ICond.callees] at hcal
        simp only [CompileL.cond, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i vb hvb
          have hB := ihe st hres hresC ctx hctxb b (by simp at hsz; omega) hstd hcal vb hvb .word
            (by rw [layout_eq R C st hres]; rfl)
          split at h
          · cases h
          · rename_i r hr
            obtain ⟨b', st₁, ss₁⟩ := r
            obtain ⟨hb', rfl, rfl⟩ := one_ok vb b' st₁ ss₁ hr
            simp only [Pure.pure, Except.pure] at h
            cases h
            refine CondRes.of1 W₀ R C prog hB _ ?_ ?_ ?_
            · rw [hb']; intro hpb
              simp only [List.all_cons, List.all_nil, Bool.and_true] at hpb
              simp [pureC, hpb, pureE_word]
            · rw [hb']; intro hrb
              exact readsInC_cmp _ _ _ (hrb _ (List.mem_singleton_self _)) (readsIn_word ..)
            · rw [hb']; intro env loc hwb
              simp only [List.map, words, List.cons.injEq, and_true] at hwb
              simp only [cval, L.Cmp.eval, hwb, pval_word, ICond.denote]
              cases b.denote env <;> rfl
      | not c =>
        simp only [ICond.std] at hstd
        simp only [ICond.callees] at hcal
        simp only [CompileL.cond, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i r hr
          obtain ⟨c', st₁, ss₁⟩ := r
          have hC := ihc st hres hresC ctx hctxb c (by simp at hsz; omega) hstd hcal c' st₁ ss₁ hr
          simp only [Pure.pure, Except.pure] at h
          cases h
          refine CondRes.map W₀ R C prog hC _ (fun hp => by simp [pureC, hp]) (readsInC_not _) ?_
          intro env loc hw
          simp only [cval, hw]
          rw [show (ICond.not c).denote env = ⟨¬ (c.denote env).prop, @instDecidableNot _ (c.denote env).dec⟩
            from by simp only [ICond.denote]]
          exact (@decide_not _ (c.denote env).dec (@instDecidableNot _ (c.denote env).dec)).symm
      | eq a b =>
        rename_i α inst
        simp only [ICond.callees] at hcal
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
              have hA := ihe st hres hresC ctx hctxb a (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b
                (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st₁, ss₁⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                refine CondRes.of2 W₀ R C prog hctxb hA hB _ ?_ ?_ ?_
                · rw [ha', hb']; intro hpa hpb
                  simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                  simp [pureC, hpa, hpb]
                · rw [ha', hb']; intro hra hrb
                  exact readsInC_cmp _ _ _ (hra _ (List.mem_singleton_self _)) (hrb _ (List.mem_singleton_self _))
                · rw [ha', hb']; intro env loc hwa hwb
                  simp only [List.map] at hwa hwb
                  simp only [cval, ICond.denote]
                  exact cmp_eq_words hplat W₀ R C st hres α hcmp sg hsg _ _ _ _ _ hwa hwb
      | lt a b =>
        rename_i α ord inst
        simp only [ICond.callees] at hcal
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
              have hA := ihe st hres hresC ctx hctxb a (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b
                (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st₁, ss₁⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                refine CondRes.of2 W₀ R C prog hctxb hA hB _ ?_ ?_ ?_
                · rw [ha', hb']; intro hpa hpb
                  simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                  simp [pureC, hpa, hpb]
                · rw [ha', hb']; intro hra hrb
                  exact readsInC_cmp _ _ _ (hra _ (List.mem_singleton_self _)) (hrb _ (List.mem_singleton_self _))
                · rw [ha', hb']; intro env loc hwa hwb
                  simp only [List.map] at hwa hwb
                  simp only [cval, ICond.denote]
                  exact cmp_lt_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ hwa hwb
      | le a b =>
        rename_i α ord inst
        simp only [ICond.callees] at hcal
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
              have hA := ihe st hres hresC ctx hctxb a (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b
                (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st₁, ss₁⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                refine CondRes.of2 W₀ R C prog hctxb hA hB _ ?_ ?_ ?_
                · rw [ha', hb']; intro hpa hpb
                  simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                  simp [pureC, hpa, hpb]
                · rw [ha', hb']; intro hra hrb
                  exact readsInC_cmp _ _ _ (hra _ (List.mem_singleton_self _)) (hrb _ (List.mem_singleton_self _))
                · rw [ha', hb']; intro env loc hwa hwb
                  simp only [List.map] at hwa hwb
                  simp only [cval, ICond.denote]
                  exact cmp_le_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ hwa hwb
      | gt a b =>
        rename_i α ord inst
        simp only [ICond.callees] at hcal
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
              have hA := ihe st hres hresC ctx hctxb a (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b
                (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st₁, ss₁⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                simp only [↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                refine CondRes.of2 W₀ R C prog hctxb hA hB _ ?_ ?_ ?_
                · rw [ha', hb']; intro hpa hpb
                  simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                  simp [pureC, hpa, hpb]
                · rw [ha', hb']; intro hra hrb
                  exact readsInC_cmp _ _ _ (hrb _ (List.mem_singleton_self _)) (hra _ (List.mem_singleton_self _))
                · rw [ha', hb']; intro env loc hwa hwb
                  simp only [List.map] at hwa hwb
                  simp only [cval, ICond.denote, GT.gt]
                  exact cmp_lt_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ hwb hwa
      | ge a b =>
        rename_i α ord inst
        simp only [ICond.callees] at hcal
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
              have hA := ihe st hres hresC ctx hctxb a (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b
                (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st₁, ss₁⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                simp only [↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                refine CondRes.of2 W₀ R C prog hctxb hA hB _ ?_ ?_ ?_
                · rw [ha', hb']; intro hpa hpb
                  simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                  simp [pureC, hpa, hpb]
                · rw [ha', hb']; intro hra hrb
                  exact readsInC_cmp _ _ _ (hrb _ (List.mem_singleton_self _)) (hra _ (List.mem_singleton_self _))
                · rw [ha', hb']; intro env loc hwa hwb
                  simp only [List.map] at hwa hwb
                  simp only [cval, ICond.denote, GE.ge]
                  exact cmp_le_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ hwb hwa
    · intro st hres hresC ctx hctxb Γ c hsz hstd hcal e st' ss h
      cases c with
      | bool b =>
        simp only [ICond.std] at hstd
        simp only [ICond.callees] at hcal
        simp only [condW, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i vb hvb
          have hB := ihe st hres hresC ctx hctxb b (by simp at hsz; omega) hstd hcal vb hvb .word
            (by rw [layout_eq R C st hres]; rfl)
          obtain ⟨hb', rfl, rfl⟩ := one_ok vb e st' ss h
          refine ExprRes.map W₀ R C prog hB _ ?_ ?_ ?_
          · rw [hb']; exact id
          · rw [hb']; exact id
          · rw [hb']; intro env loc hwb
            simp only [List.map, words, List.cons.injEq, and_true] at hwb
            simp only [List.map, hwb, ICond.denote]
            cases b.denote env <;> rfl
      | not c =>
        simp only [ICond.std] at hstd
        simp only [ICond.callees] at hcal
        simp only [condW, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i r hr
          obtain ⟨c', st₁, ss₁⟩ := r
          have hC := ihcw st hres hresC ctx hctxb c (by simp at hsz; omega) hstd hcal c' st₁ ss₁ hr
          simp only [Pure.pure, Except.pure] at h
          cases h
          refine ExprRes.map W₀ R C prog hC _ ?_ ?_ ?_
          · intro hp
            simp only [List.all_cons, List.all_nil, Bool.and_true] at hp
            simp [pureE, hp, pureE_word]
          · intro hr
            exact mem_single (readsIn_bin _ _ _ (hr _ (List.mem_singleton_self _)) (readsIn_word ..))
          · intro env loc hw
            simp only [List.map, List.cons.injEq, and_true] at hw
            simp only [List.map, pval, hw, pval_word, L.BinOp.eval]
            rw [show (ICond.not c).denote env = ⟨¬ (c.denote env).prop, @instDecidableNot _ (c.denote env).dec⟩
              from by simp only [ICond.denote]]
            rw [show @decide (¬ (c.denote env).prop) (@instDecidableNot _ (c.denote env).dec) =
              !@decide _ (c.denote env).dec from
                @decide_not _ (c.denote env).dec (@instDecidableNot _ (c.denote env).dec)]
            rw [boolWord_not]
            rfl
      | eq a b =>
        rename_i α inst
        simp only [ICond.callees] at hcal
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
              have hA := ihe st hres hresC ctx hctxb a (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b
                (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st₁, ss₁⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                refine ExprRes.seq2 W₀ R C prog hctxb hA hB _ ?_ ?_ ?_
                · rw [ha', hb']; intro hpa hpb
                  simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                  simp [pureE, hpa, hpb]
                · rw [ha', hb']; intro hra hrb
                  exact mem_single (readsIn_cmpw _ _ _ (hra _ (List.mem_singleton_self _)) (hrb _ (List.mem_singleton_self _)))
                · rw [ha', hb']; intro env loc hwa hwb
                  simp only [List.map] at hwa hwb
                  simp only [List.map, pval, ICond.denote, evalW_eq_boolWord]
                  rw [cmp_eq_words hplat W₀ R C st hres α hcmp sg hsg _ _ _ _ _ hwa hwb]
      | lt a b =>
        rename_i α ord inst
        simp only [ICond.callees] at hcal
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
              have hA := ihe st hres hresC ctx hctxb a (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b
                (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st₁, ss₁⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                refine ExprRes.seq2 W₀ R C prog hctxb hA hB _ ?_ ?_ ?_
                · rw [ha', hb']; intro hpa hpb
                  simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                  simp [pureE, hpa, hpb]
                · rw [ha', hb']; intro hra hrb
                  exact mem_single (readsIn_cmpw _ _ _ (hra _ (List.mem_singleton_self _)) (hrb _ (List.mem_singleton_self _)))
                · rw [ha', hb']; intro env loc hwa hwb
                  simp only [List.map] at hwa hwb
                  simp only [List.map, pval, ICond.denote, evalW_eq_boolWord]
                  rw [cmp_lt_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ hwa hwb]
      | le a b =>
        rename_i α ord inst
        simp only [ICond.callees] at hcal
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
              have hA := ihe st hres hresC ctx hctxb a (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b
                (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st₁, ss₁⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                refine ExprRes.seq2 W₀ R C prog hctxb hA hB _ ?_ ?_ ?_
                · rw [ha', hb']; intro hpa hpb
                  simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                  simp [pureE, hpa, hpb]
                · rw [ha', hb']; intro hra hrb
                  exact mem_single (readsIn_cmpw _ _ _ (hra _ (List.mem_singleton_self _)) (hrb _ (List.mem_singleton_self _)))
                · rw [ha', hb']; intro env loc hwa hwb
                  simp only [List.map] at hwa hwb
                  simp only [List.map, pval, ICond.denote, evalW_eq_boolWord]
                  rw [cmp_le_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ hwa hwb]
      | gt a b =>
        rename_i α ord inst
        simp only [ICond.callees] at hcal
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
              have hA := ihe st hres hresC ctx hctxb a (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b
                (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st₁, ss₁⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                simp only [↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                refine ExprRes.seq2 W₀ R C prog hctxb hA hB _ ?_ ?_ ?_
                · rw [ha', hb']; intro hpa hpb
                  simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                  simp [pureE, hpa, hpb]
                · rw [ha', hb']; intro hra hrb
                  exact mem_single (readsIn_cmpw _ _ _ (hrb _ (List.mem_singleton_self _)) (hra _ (List.mem_singleton_self _)))
                · rw [ha', hb']; intro env loc hwa hwb
                  simp only [List.map] at hwa hwb
                  simp only [List.map, pval, ICond.denote, GT.gt, evalW_eq_boolWord]
                  rw [cmp_lt_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ hwb hwa]
      | ge a b =>
        rename_i α ord inst
        simp only [ICond.callees] at hcal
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
              have hA := ihe st hres hresC ctx hctxb a (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) b
                (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨a', b', st₁, ss₁⟩ := r
                obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                simp only [↓reduceIte, Pure.pure, Except.pure] at h
                cases h
                refine ExprRes.seq2 W₀ R C prog hctxb hA hB _ ?_ ?_ ?_
                · rw [ha', hb']; intro hpa hpb
                  simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                  simp [pureE, hpa, hpb]
                · rw [ha', hb']; intro hra hrb
                  exact mem_single (readsIn_cmpw _ _ _ (hrb _ (List.mem_singleton_self _)) (hra _ (List.mem_singleton_self _)))
                · rw [ha', hb']; intro env loc hwa hwb
                  simp only [List.map] at hwa hwb
                  simp only [List.map, pval, ICond.denote, GE.ge, evalW_eq_boolWord]
                  rw [cmp_le_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ hwb hwa]

include hplat in
/-- The expression theorem: the statements and expressions compiled from an expression of
the IR (with its callees correct) run, from a state related to the environment, to a state
whose locals below the compiler's state are unchanged, and in which the expressions
evaluate to the words of the value of the expression -/
theorem expr_correct {Γ : List (Ty N)} {τ : Ty N} (st : St N) (hres : st.resolve = subst R C)
    (hresC : st.resolveC = substCArg C) (ctx : Ctx) (hctx : CtxBelow ctx st.next)
    (e : IExpr N F G (W₀.instW R C).env Γ τ) (hstd : e.std) (hcal : e.callees W₀ R C prog)
    (v : Val N) (h : expr st ctx e = .ok v) (l : Layout) (hl : layout st.resolve τ = .ok l) :
    ExprRes W₀ R C prog st ctx v (fun env => words (W₀.instW R C) l τ (e.denote env)) :=
  (expr_correct_aux W₀ R C prog hplat (sizeOf e)).1 st hres hresC ctx hctx e (Nat.le_refl _) hstd hcal v h l hl

end

end Aeneas.Deep.CompileLCorrect

module
public import Aeneas.Deep.CompileLCorrect
public import Aeneas.Deep.CompileLRun
public import Aeneas.Deep.CompileLPrim
public import Aeneas.Deep.CompileLFoot
public import Aeneas.Deep.CompileLOps
@[expose] public section

/-! # The expression theorem with hoisted statements (phases L.3 and L.4)

The compiler hoists the statements of a conditional expression, of a pure call, of a
global and of the container primitives (the allocations, the loads and the stores)
before the expression; this module proves the expression theorem in that generality,
which `Aeneas/Deep/CompileLStmt.lean` composes into the statement theorem. The callees are
assumed correct at every call site (`IExpr.callees`): the program's function of the
instance computes the representation of the model's result. -/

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

section
variable {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G] [DecidableEq N]

/-! ## The callees -/

variable (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) (prog : L.Prog)

/-- The specification of a pure callee at a call site: the layouts of its inputs and
output exist (it was compiled), and the program's function computes, on words
representing any arguments in any well-formed arena with enough room (`Nb` words, the
arena bound of the callee for those arguments), the representation of the model's result,
extending the memory; for any frame `fr` (words below the top of the arena which the
footprints of the arguments avoid, phase L.5d), the footprint of the result avoids it too -/
def CalleeOK {inputs : List (Ty N)} {output : Ty N} (name : String)
    (impl : Env N (W₀.instW R C).env inputs → output.denote (W₀.instW R C).env) : Prop :=
  ∃ ls l, layoutsAt (layoutF (maxDepth - 1)) (substs R C inputs) = .ok ls ∧
    layoutAt (layoutF (maxDepth - 1)) (subst R C output) = .ok l ∧
    ∀ (xs : Env N (W₀.instW R C).env inputs), ∃ Nb, ∀ (fr : Nat → Prop) (mem : L.Mem) (ws : List L.Word),
      ArenaOK mem → (∀ a, fr a → a < top mem) → RepEnvF (W₀.instW R C) fr mem ls inputs xs ws → Nb ≤ free mem →
      ∃ n mem' ws', L.run prog n name ws mem = .ok (ws', mem') ∧ MemExt mem mem' ∧ top mem' ≤ top mem + Nb ∧
        RepF (W₀.instW R C) fr mem' l output (impl xs) ws'

/-- The specification of a fallible callee with the summary `sm`: the same, on the runs of
the model which return, from arguments owning the positions of the consumed parameters
(`ArgsOwned`, phase L.5d G4): the run writes below the old top of the arena only into their
blocks, and the result owns the positions of the summary, in those blocks or fresh ones -/
def CalleeOKR {inputs : List (Ty N)} {τ : Ty N} (name : String) (sm : Summ)
    (impl : Env N (W₀.instW R C).env inputs → Result (τ.denote (W₀.instW R C).env)) : Prop :=
  ∃ ls l, layoutsAt (layoutF (maxDepth - 1)) (substs R C inputs) = .ok ls ∧
    layoutAt (layoutF (maxDepth - 1)) (subst R C τ) = .ok l ∧
    ∀ (xs : Env N (W₀.instW R C).env inputs) (v : τ.denote (W₀.instW R C).env),
      Option.ofResult (impl xs) = some v → ∃ Nb, ∀ (fr : Nat → Prop) (mem : L.Mem) (ws : List L.Word), ArenaOK mem →
      (∀ a, fr a → a < top mem) → RepEnvF (W₀.instW R C) fr mem ls inputs xs ws →
      ArgsOwned mem (.tuple ls) ws (outP (consumedPos ls sm.consumed)) → Nb ≤ free mem →
      ∃ n mem' ws', L.run prog n name ws mem = .ok (ws', mem') ∧
        MemExtW (ownW (.tuple ls) ws (outP (consumedPos ls sm.consumed))) mem mem' ∧ top mem' ≤ top mem + Nb ∧
        RepF (W₀.instW R C) fr mem' l τ v ws' ∧
        OutW (ownW (.tuple ls) ws (outP (consumedPos ls sm.consumed))) (top mem) mem' l ws' sm.owned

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
    | .var _ | .uscalarLit .. | .iscalarLit .. | .boolLit _ | .unitLit => True
    | .appVar _ a => a.callees
    | .array _ _ _ es => es.callees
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

variable (hW : W₀.mono)
variable {lv fr : Nat → Prop}

/-- A relation between a frame, the environment, a memory and words: what the values of a
compiled expression satisfy, for any frame (phase L.5d G3.0) -/
abbrev WRel (Γ : List (Ty N)) : Type :=
  (Nat → Prop) → Env N (W₀.instW R C).env Γ → L.Mem → List L.Word → Prop

/-- A relation stable under the extension of the memory -/
def WRel.Mono {Γ : List (Ty N)} (P : WRel W₀ R C Γ) : Prop :=
  ∀ fr env m m' ws, MemExt m m' → P fr env m ws → P fr env m' ws

/-- The relation of the values of an expression: its value, represented at a layout, with
its footprint avoiding the frame (phase L.5d) -/
abbrev Rel {Γ : List (Ty N)} (l : Layout) (τ : Ty N)
    (val : Env N (W₀.instW R C).env Γ → τ.denote (W₀.instW R C).env) : WRel W₀ R C Γ :=
  fun fr env m ws => RepF (W₀.instW R C) fr m l τ (val env) ws

abbrev RelEnv {Γ : List (Ty N)} (ls : List Layout) (tys : List (Ty N))
    (val : Env N (W₀.instW R C).env Γ → Env N (W₀.instW R C).env tys) : WRel W₀ R C Γ :=
  fun fr env m ws => RepEnvF (W₀.instW R C) fr m ls tys (val env) ws

include hW in
theorem Rel.mono {Γ : List (Ty N)} (l : Layout) (τ : Ty N)
    (val : Env N (W₀.instW R C).env Γ → τ.denote (W₀.instW R C).env) : (Rel W₀ R C l τ val).Mono :=
  fun _ _ _ _ _ hm h => RepF.mono (instW_mono W₀ hW R C) h hm

include hW in
theorem RelEnv.mono {Γ : List (Ty N)} (ls : List Layout) (tys : List (Ty N))
    (val : Env N (W₀.instW R C).env Γ → Env N (W₀.instW R C).env tys) : (RelEnv W₀ R C ls tys val).Mono :=
  fun _ _ _ _ _ hm h => RepEnvF.mono (instW_mono W₀ hW R C) hm h

include hW in
/-- The context relation survives a frame below the context's locals -/
theorem CtxRel_frame {ctx : Ctx} {n Nb : Nat} (hctx : CtxBelow ctx n) {s₀ s₁ : L.St} (hfr : Frame n Nb s₀ s₁)
    {Γ : List (Ty N)} {env : Env N (W₀.instW R C).env Γ} {resolve : Ty N → Ty N}
    (h : CtxRel (W₀.instW R C) resolve ctx lv fr env s₀) : CtxRel (W₀.instW R C) resolve ctx lv fr env s₁ := by
  have hmap : ∀ {τ : Ty N} (v : Var N Γ τ) (ls : List Nat), ctx[v.toNat]? = some ls → ls.map s₁.loc = ls.map s₀.loc :=
    fun v ls hls => List.map_congr_left fun x hx => hfr.2.2 x (hctx ls (List.mem_of_getElem? hls) x hx)
  refine ⟨hfr.1.ok, fun τ v l hv hl => ?_, fun a ha => Nat.lt_of_lt_of_le (h.below a ha) hfr.1.le_top,
    fun τ v l hv hl hpl ls hls => ?_⟩
  · obtain ⟨ls, hls, hw⟩ := h.2 τ v l hv hl
    exact ⟨ls, hls, by rw [hmap v ls hls]; exact Rep_mono (instW_mono W₀ hW R C) hfr.1 hw⟩
  · obtain ⟨hfp, hav⟩ := h.fp τ v l hv hl hpl ls hls
    rw [hmap v ls hls]
    have hs := (hfp.2 _ _ hfr.1 fun _ h => h.elim).2
    exact ⟨hfp.stable hfr.1 fun _ h => h.elim, fun a ha hf => hav a ha ((hs a).mp hf)⟩

/-- What the compilation of an expression establishes: the state grew, the values are
pure and read the context or the fresh locals, and, for every environment, an arena
bound `Nb` such that, for any frame (phase L.5d G3.0: chosen after the bound, so it may
depend on the state), from any state related to the environment with `Nb` free words, the
hoisted statements run (the memory extended by at most `Nb` words, the locals below the
state unchanged) to a state whose memory and the values satisfy `P` -/
def ExprRes {Γ : List (Ty N)} (st : St N) (ctx : Ctx) (lv : Nat → Prop) (v : Val N) (P : WRel W₀ R C Γ) : Prop :=
  StOK st v.st ∧ v.vals.all pureE = true ∧ (∀ e' ∈ v.vals, readsIn ctx st.next v.st.next e') ∧
    ∀ (env : Env N (W₀.instW R C).env Γ), ∃ Nb, ∀ (fr : Nat → Prop) (s₀ : L.St),
      CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ → Nb ≤ free s₀.mem →
      ∃ s₁, RunsTo prog v.stmts s₀ .normal s₁ ∧ Frame st.next Nb s₀ s₁ ∧ P fr env s₁.mem (v.vals.map (pval s₁.loc))

/-- The same for a condition: it evaluates to the boolean `b` of the environment -/
def CondRes {Γ : List (Ty N)} (st : St N) (ctx : Ctx) (lv : Nat → Prop) (cnd : L.Cond) (st' : St N) (ss : List L.Stmt)
    (b : Env N (W₀.instW R C).env Γ → Bool) : Prop :=
  StOK st st' ∧ pureC cnd = true ∧ readsInC ctx st.next st'.next cnd ∧
    ∀ (env : Env N (W₀.instW R C).env Γ), ∃ Nb, ∀ (fr : Nat → Prop) (s₀ : L.St),
      CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ → Nb ≤ free s₀.mem →
      ∃ s₁, RunsTo prog ss s₀ .normal s₁ ∧ Frame st.next Nb s₀ s₁ ∧ cval s₁.loc cnd = b env

/-- A value without statements -/
theorem ExprRes.pure {Γ : List (Ty N)} (st : St N) (ctx : Ctx) (vals : List L.Expr) {P : WRel W₀ R C Γ}
    (hp : vals.all pureE = true) (hr : ∀ e' ∈ vals, readsIn ctx st.next st.next e')
    (hw : ∀ (fr : Nat → Prop) (env : Env N (W₀.instW R C).env Γ) (s : L.St),
      CtxRel (W₀.instW R C) st.resolve ctx lv fr env s → P fr env s.mem (vals.map (pval s.loc))) :
    ExprRes W₀ R C prog st ctx lv { vals, st } P :=
  ⟨StOK.refl st, hp, hr, fun env => ⟨0, fun fr s₀ hctx _ =>
    ⟨s₀, RunsTo.nil prog s₀, Frame.refl _ _ hctx.1, hw fr env s₀ hctx⟩⟩⟩

/-- The same value, another relation -/
theorem ExprRes.congr {Γ : List (Ty N)} {st : St N} {ctx : Ctx} {v : Val N} {P P' : WRel W₀ R C Γ}
    (h : ExprRes W₀ R C prog st ctx lv v P)
    (hw : ∀ fr env m loc, P fr env m (v.vals.map (pval loc)) → P' fr env m (v.vals.map (pval loc))) :
    ExprRes W₀ R C prog st ctx lv v P' := by
  obtain ⟨hs, hp, hr, hrun⟩ := h
  refine ⟨hs, hp, hr, fun env => ?_⟩
  obtain ⟨Nb, hrun⟩ := hrun env
  refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr, hw₁⟩ := hrun fr s₀ hc hfree
  exact ⟨s₁, hrun₁, hfr, hw fr env s₁.mem s₁.loc hw₁⟩

/-- The same value, another relation, in a well-formed arena -/
theorem ExprRes.congrOK {Γ : List (Ty N)} {st : St N} {ctx : Ctx} {v : Val N} {P P' : WRel W₀ R C Γ}
    (h : ExprRes W₀ R C prog st ctx lv v P)
    (hw : ∀ fr env m loc, ArenaOK m → P fr env m (v.vals.map (pval loc)) → P' fr env m (v.vals.map (pval loc))) :
    ExprRes W₀ R C prog st ctx lv v P' := by
  obtain ⟨hs, hp, hr, hrun⟩ := h
  refine ⟨hs, hp, hr, fun env => ?_⟩
  obtain ⟨Nb, hrun⟩ := hrun env
  refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr, hw₁⟩ := hrun fr s₀ hc hfree
  exact ⟨s₁, hrun₁, hfr, hw fr env s₁.mem s₁.loc hfr.1.ok hw₁⟩

/-- New values computed from the values of a result, the same statements -/
theorem ExprRes.map {Γ : List (Ty N)} {st : St N} {ctx : Ctx} {v : Val N} {P P' : WRel W₀ R C Γ}
    (h : ExprRes W₀ R C prog st ctx lv v P)
    (vals' : List L.Expr) (hp : v.vals.all pureE = true → vals'.all pureE = true)
    (hr : (∀ e' ∈ v.vals, readsIn ctx st.next v.st.next e') → ∀ e' ∈ vals', readsIn ctx st.next v.st.next e')
    (hw : ∀ fr env m loc, P fr env m (v.vals.map (pval loc)) → P' fr env m (vals'.map (pval loc))) :
    ExprRes W₀ R C prog st ctx lv ⟨v.stmts, vals', v.st⟩ P' := by
  obtain ⟨hs, hp₀, hr₀, hrun⟩ := h
  refine ⟨hs, hp hp₀, hr hr₀, fun env => ?_⟩
  obtain ⟨Nb, hrun⟩ := hrun env
  refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr, hw₁⟩ := hrun fr s₀ hc hfree
  exact ⟨s₁, hrun₁, hfr, hw fr env s₁.mem s₁.loc hw₁⟩

/-- New values computed from the values of a result, in a well-formed arena -/
theorem ExprRes.mapOK {Γ : List (Ty N)} {st : St N} {ctx : Ctx} {v : Val N} {P P' : WRel W₀ R C Γ}
    (h : ExprRes W₀ R C prog st ctx lv v P)
    (vals' : List L.Expr) (hp : v.vals.all pureE = true → vals'.all pureE = true)
    (hr : (∀ e' ∈ v.vals, readsIn ctx st.next v.st.next e') → ∀ e' ∈ vals', readsIn ctx st.next v.st.next e')
    (hw : ∀ fr env m loc, ArenaOK m → P fr env m (v.vals.map (pval loc)) → P' fr env m (vals'.map (pval loc))) :
    ExprRes W₀ R C prog st ctx lv ⟨v.stmts, vals', v.st⟩ P' := by
  obtain ⟨hs, hp₀, hr₀, hrun⟩ := h
  refine ⟨hs, hp hp₀, hr hr₀, fun env => ?_⟩
  obtain ⟨Nb, hrun⟩ := hrun env
  refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr, hw₁⟩ := hrun fr s₀ hc hfree
  exact ⟨s₁, hrun₁, hfr, hw fr env s₁.mem s₁.loc hfr.1.ok hw₁⟩

include hW in
/-- Two expressions in sequence: the statements of both, the values of the first still
valid after the statements of the second (the first relation stable under the extension
of the memory) -/
theorem ExprRes.seq {Γ : List (Ty N)} {st : St N} {ctx : Ctx} (hctx : CtxBelow ctx st.next)
    {va vb : Val N} {P Q : WRel W₀ R C Γ} (hP : P.Mono)
    (ha : ExprRes W₀ R C prog st ctx lv va P) (hb : ExprRes W₀ R C prog va.st ctx lv vb Q) :
    StOK st vb.st ∧ (∀ e' ∈ va.vals, readsIn ctx st.next vb.st.next e') ∧
    (∀ e' ∈ vb.vals, readsIn ctx st.next vb.st.next e') ∧
    ∀ (env : Env N (W₀.instW R C).env Γ), ∃ Nb, ∀ (fr : Nat → Prop) (s₀ : L.St),
      CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₀ → Nb ≤ free s₀.mem →
      ∃ s₂, RunsTo prog (va.stmts ++ vb.stmts) s₀ .normal s₂ ∧ Frame st.next Nb s₀ s₂ ∧
        P fr env s₂.mem (va.vals.map (pval s₂.loc)) ∧ Q fr env s₂.mem (vb.vals.map (pval s₂.loc)) := by
  obtain ⟨hsa, hpa, hra, hruna⟩ := ha
  obtain ⟨hsb, hpb, hrb, hrunb⟩ := hb
  have hst := StOK.trans hsa hsb
  refine ⟨hst, fun e' he' => readsIn_mono (Nat.le_refl _) hsb.1 e' (hra e' he'),
    fun e' he' => readsIn_mono hsa.1 (Nat.le_refl _) e' (hrb e' he'), fun env => ?_⟩
  obtain ⟨Na, hruna⟩ := hruna env
  obtain ⟨Nb, hrunb⟩ := hrunb env
  refine ⟨Na + Nb, fun fr s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hruna fr s₀ hc (by omega)
  have hc₁ : CtxRel (W₀.instW R C) va.st.resolve ctx lv fr env s₁ := by
    rw [hsa.2.1]; exact CtxRel_frame W₀ R C hW hctx hfr₁ hc
  obtain ⟨s₂, hrun₂, hfr₂, hw₂⟩ := hrunb fr s₁ hc₁ (by have := hfr₁.free_le; omega)
  refine ⟨s₂, RunsTo.append hrun₁ hrun₂, Frame.trans hfr₁ hfr₂ hsa.1, ?_, hw₂⟩
  have : va.vals.map (pval s₂.loc) = va.vals.map (pval s₁.loc) := by
    apply List.map_congr_left
    intro e' he'
    exact pval_of_frame (hctx.mono hsa.1) (Nat.le_refl _) hfr₂.2.2 e' (hra e' he')
  rw [this]
  exact hP fr env _ _ _ hfr₂.1 hw₁

include hW in
/-- New values computed from the values of two results in sequence -/
theorem ExprRes.seq2 {Γ : List (Ty N)} {st : St N} {ctx : Ctx} (hctx : CtxBelow ctx st.next)
    {va vb : Val N} {P Q P' : WRel W₀ R C Γ} (hP : P.Mono)
    (ha : ExprRes W₀ R C prog st ctx lv va P) (hb : ExprRes W₀ R C prog va.st ctx lv vb Q)
    (vals' : List L.Expr) (hp : va.vals.all pureE = true → vb.vals.all pureE = true → vals'.all pureE = true)
    (hr : (∀ e' ∈ va.vals, readsIn ctx st.next vb.st.next e') → (∀ e' ∈ vb.vals, readsIn ctx st.next vb.st.next e') →
      ∀ e' ∈ vals', readsIn ctx st.next vb.st.next e')
    (hw : ∀ fr env m loc, P fr env m (va.vals.map (pval loc)) → Q fr env m (vb.vals.map (pval loc)) →
      P' fr env m (vals'.map (pval loc))) :
    ExprRes W₀ R C prog st ctx lv ⟨va.stmts ++ vb.stmts, vals', vb.st⟩ P' := by
  obtain ⟨hst, hra, hrb, hrun⟩ := ExprRes.seq W₀ R C prog hW hctx hP ha hb
  refine ⟨hst, hp ha.2.1 hb.2.1, hr hra hrb, fun env => ?_⟩
  obtain ⟨Nb, hrun⟩ := hrun env
  refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
  obtain ⟨s₂, hrun₂, hfr, hwa, hwb⟩ := hrun fr s₀ hc hfree
  exact ⟨s₂, hrun₂, hfr, hw fr env s₂.mem s₂.loc hwa hwb⟩

/-- A condition computed from the values of a result -/
theorem CondRes.of1 {Γ : List (Ty N)} {st : St N} {ctx : Ctx} {va : Val N} {P : WRel W₀ R C Γ}
    (h : ExprRes W₀ R C prog st ctx lv va P) (cnd : L.Cond)
    {b : Env N (W₀.instW R C).env Γ → Bool} (hp : va.vals.all pureE = true → pureC cnd = true)
    (hr : (∀ e' ∈ va.vals, readsIn ctx st.next va.st.next e') → readsInC ctx st.next va.st.next cnd)
    (hw : ∀ fr env m loc, P fr env m (va.vals.map (pval loc)) → cval loc cnd = b env) :
    CondRes W₀ R C prog st ctx lv cnd va.st va.stmts b := by
  obtain ⟨hs, hp₀, hr₀, hrun⟩ := h
  refine ⟨hs, hp hp₀, hr hr₀, fun env => ?_⟩
  obtain ⟨Nb, hrun⟩ := hrun env
  refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr, hw₁⟩ := hrun fr s₀ hc hfree
  exact ⟨s₁, hrun₁, hfr, hw fr env s₁.mem s₁.loc hw₁⟩

include hW in
/-- A condition computed from the values of two results in sequence -/
theorem CondRes.of2 {Γ : List (Ty N)} {st : St N} {ctx : Ctx} (hctx : CtxBelow ctx st.next)
    {va vb : Val N} {P Q : WRel W₀ R C Γ} (hP : P.Mono)
    (ha : ExprRes W₀ R C prog st ctx lv va P) (hb : ExprRes W₀ R C prog va.st ctx lv vb Q) (cnd : L.Cond)
    {b : Env N (W₀.instW R C).env Γ → Bool}
    (hp : va.vals.all pureE = true → vb.vals.all pureE = true → pureC cnd = true)
    (hr : (∀ e' ∈ va.vals, readsIn ctx st.next vb.st.next e') → (∀ e' ∈ vb.vals, readsIn ctx st.next vb.st.next e') →
      readsInC ctx st.next vb.st.next cnd)
    (hw : ∀ fr env m loc, P fr env m (va.vals.map (pval loc)) → Q fr env m (vb.vals.map (pval loc)) →
      cval loc cnd = b env) :
    CondRes W₀ R C prog st ctx lv cnd vb.st (va.stmts ++ vb.stmts) b := by
  obtain ⟨hst, hra, hrb, hrun⟩ := ExprRes.seq W₀ R C prog hW hctx hP ha hb
  refine ⟨hst, hp ha.2.1 hb.2.1, hr hra hrb, fun env => ?_⟩
  obtain ⟨Nb, hrun⟩ := hrun env
  refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
  obtain ⟨s₂, hrun₂, hfr, hwa, hwb⟩ := hrun fr s₀ hc hfree
  exact ⟨s₂, hrun₂, hfr, hw fr env s₂.mem s₂.loc hwa hwb⟩

/-- A condition computed from a condition -/
theorem CondRes.map {Γ : List (Ty N)} {st : St N} {ctx : Ctx} {cnd : L.Cond} {st' : St N} {ss : List L.Stmt}
    {b b' : Env N (W₀.instW R C).env Γ → Bool} (h : CondRes W₀ R C prog st ctx lv cnd st' ss b) (cnd' : L.Cond)
    (hp : pureC cnd = true → pureC cnd' = true)
    (hr : readsInC ctx st.next st'.next cnd → readsInC ctx st.next st'.next cnd')
    (hw : ∀ env loc, cval loc cnd = b env → cval loc cnd' = b' env) :
    CondRes W₀ R C prog st ctx lv cnd' st' ss b' := by
  obtain ⟨hs, hp₀, hr₀, hrun⟩ := h
  refine ⟨hs, hp hp₀, hr hr₀, fun env => ?_⟩
  obtain ⟨Nb, hrun⟩ := hrun env
  refine ⟨Nb, fun fr s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr, hw₁⟩ := hrun fr s₀ hc hfree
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

theorem pureE_bytesL : ∀ (es : List L.Expr), es.all pureE = true → pureE (bytesL es) = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [bytesL, pureE, h.1, pureE_bytesL es h.2, pureE_word]

theorem readsIn_bytesL {ctx : Ctx} {lo hi : Nat} :
    ∀ (es : List L.Expr), (∀ e ∈ es, readsIn ctx lo hi e) → readsIn ctx lo hi (bytesL es)
  | [], _ => trivial
  | e :: es, h => ⟨h e (by simp), readsIn_bytesL es (fun x hx => h x (by simp [hx])), trivial⟩

theorem readsInC_cmp {ctx : Ctx} {lo hi : Nat} (c : L.Cmp) (a b : L.Expr) (ha : readsIn ctx lo hi a)
    (hb : readsIn ctx lo hi b) : readsInC ctx lo hi (.cmp c a b) := ⟨ha, hb⟩

theorem readsInC_not {ctx : Ctx} {lo hi : Nat} (c : L.Cond) (hc : readsInC ctx lo hi c) :
    readsInC ctx lo hi (.not c) := hc

/-! ### The values of the wide operations

The builders of the operations on wide scalars combine their inputs with constants, `bin`
and `cmpw`: they preserve any property of expressions closed under those, in particular
being pure and reading the context (`Closed`). -/

theorem cmpWideC_eq (sg : Bool) (as bs : List L.Expr) : cmpWideC sg "eq" as bs = eqC as bs := rfl
theorem cmpWideC_lt (sg : Bool) (as bs : List L.Expr) :
    cmpWideC sg "lt" as bs = ltC (if sg then .slt else .ult) as bs := rfl
theorem cmpWideC_le (sg : Bool) (as bs : List L.Expr) :
    cmpWideC sg "le" as bs = .not (ltC (if sg then .slt else .ult) bs as) := rfl
theorem cmpWideW_eq (sg : Bool) (as bs : List L.Expr) : cmpWideW sg "eq" as bs = eqW as bs := rfl
theorem cmpWideW_lt (sg : Bool) (as bs : List L.Expr) :
    cmpWideW sg "lt" as bs = ltW (if sg then .slt else .ult) as bs := rfl
theorem cmpWideW_le (sg : Bool) (as bs : List L.Expr) :
    cmpWideW sg "le" as bs = .bin .xor (ltW (if sg then .slt else .ult) bs as) (word 1) := rfl
theorem cmpWideW_ne (sg : Bool) (as bs : List L.Expr) :
    cmpWideW sg "ne" as bs = .bin .xor (eqW as bs) (word 1) := rfl

structure Closed (P : L.Expr → Prop) : Prop where
  const : ∀ w, P (.const w)
  bin : ∀ op a b, P a → P b → P (.bin op a b)
  cmpw : ∀ c a b, P a → P b → P (.cmpw c a b)

theorem closed_pure : Closed (fun e => pureE e = true) :=
  ⟨fun _ => rfl, fun _ _ _ ha hb => by simp [pureE, ha, hb], fun _ _ _ ha hb => by simp [pureE, ha, hb]⟩

theorem closed_reads (ctx : Ctx) (lo hi : Nat) : Closed (readsIn ctx lo hi) :=
  ⟨fun _ => trivial, fun _ _ _ ha hb => ⟨ha, hb⟩, fun _ _ _ ha hb => ⟨ha, hb⟩⟩

/-- The lift of a property of expressions to the conditions -/
def condP (P : L.Expr → Prop) : L.Cond → Prop
  | .cmp _ a b => P a ∧ P b
  | .and p q | .or p q => condP P p ∧ condP P q
  | .not p => condP P p

theorem condP_pure : ∀ (c : L.Cond), condP (fun e => pureE e = true) c → pureC c = true
  | .cmp _ a b, ⟨ha, hb⟩ => by simp [pureC, ha, hb]
  | .and p q, ⟨hp, hq⟩ => by simp [pureC, condP_pure p hp, condP_pure q hq]
  | .or p q, ⟨hp, hq⟩ => by simp [pureC, condP_pure p hp, condP_pure q hq]
  | .not p, hp => by simp [pureC, condP_pure p hp]

theorem condP_reads (ctx : Ctx) (lo hi : Nat) : ∀ (c : L.Cond), condP (readsIn ctx lo hi) c → readsInC ctx lo hi c
  | .cmp _ a b, ⟨ha, hb⟩ => ⟨ha, hb⟩
  | .and p q, ⟨hp, hq⟩ => ⟨condP_reads ctx lo hi p hp, condP_reads ctx lo hi q hq⟩
  | .or p q, ⟨hp, hq⟩ => ⟨condP_reads ctx lo hi p hp, condP_reads ctx lo hi q hq⟩
  | .not p, hp => condP_reads ctx lo hi p hp

section
variable {P : L.Expr → Prop} (hP : Closed P)
include hP

theorem word_closed (n : Nat) : P (word n) := hP.const _

theorem litL_closed : ∀ (n v : Nat), ∀ e ∈ litL n v, P e
  | 0, _ => by simp [litL]
  | n + 1, v => by
    intro e he
    simp only [litL, List.mem_cons] at he
    rcases he with rfl | he
    · exact hP.const _
    · exact litL_closed n _ e he

theorem bitL_closed (op : L.BinOp) : ∀ (as bs : List L.Expr), (∀ e ∈ as, P e) → (∀ e ∈ bs, P e) →
    ∀ e ∈ bitL op as bs, P e
  | a :: as, b :: bs, ha, hb => by
    intro e he
    simp only [bitL, List.mem_cons] at he
    rcases he with rfl | he
    · exact hP.bin _ _ _ (ha a (by simp)) (hb b (by simp))
    · exact bitL_closed op as bs (fun e h => ha e (by simp [h])) (fun e h => hb e (by simp [h])) e he
  | [], _, _, _ => by simp [bitL]
  | _ :: _, [], _, _ => by simp [bitL]

theorem notL_closed (as : List L.Expr) (ha : ∀ e ∈ as, P e) : ∀ e ∈ notL as, P e := by
  intro e he
  simp only [notL, List.mem_map] at he
  obtain ⟨a, ha', rfl⟩ := he
  exact hP.bin _ _ _ (ha a ha') (hP.const _)

theorem carryE_closed (a b c : L.Expr) (ha : P a) (hb : P b) (hc : P c) : P (carryE a b c) :=
  hP.bin _ _ _ (hP.cmpw _ _ _ (hP.bin _ _ _ ha hb) ha)
    (hP.cmpw _ _ _ (hP.bin _ _ _ (hP.bin _ _ _ ha hb) hc) (hP.bin _ _ _ ha hb))

theorem addL_closed : ∀ (as bs : List L.Expr) (c : L.Expr), (∀ e ∈ as, P e) → (∀ e ∈ bs, P e) → P c →
    ∀ e ∈ addL as bs c, P e
  | a :: as, b :: bs, c, ha, hb, hc => by
    intro e he
    have ha₀ := ha a (by simp)
    have hb₀ := hb b (by simp)
    simp only [addL, List.mem_cons] at he
    rcases he with rfl | he
    · exact hP.bin _ _ _ (hP.bin _ _ _ ha₀ hb₀) hc
    · exact addL_closed as bs _ (fun e h => ha e (by simp [h])) (fun e h => hb e (by simp [h]))
        (carryE_closed hP a b c ha₀ hb₀ hc) e he
  | [], _, _, _, _, _ => by simp [addL]
  | _ :: _, [], _, _, _, _ => by simp [addL]

theorem subL_closed (as bs : List L.Expr) (ha : ∀ e ∈ as, P e) (hb : ∀ e ∈ bs, P e) : ∀ e ∈ subL as bs, P e :=
  addL_closed hP as (notL bs) (word 1) ha (notL_closed hP bs hb) (hP.const _)

theorem mulL_closed (as bs : List L.Expr) (ha : ∀ e ∈ as, P e) (hb : ∀ e ∈ bs, P e) : ∀ e ∈ mulL as bs, P e := by
  match as, bs with
  | [a₀, a₁], [b₀, b₁] =>
    have h₀ := ha a₀ (by simp); have h₁ := ha a₁ (by simp)
    have g₀ := hb b₀ (by simp); have g₁ := hb b₁ (by simp)
    intro e he
    simp only [mulL, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact hP.bin _ _ _ h₀ g₀
    · exact hP.bin _ _ _ (hP.bin _ _ _ (hP.bin _ _ _ h₀ g₀) (hP.bin _ _ _ h₀ g₁)) (hP.bin _ _ _ h₁ g₀)
  | [], _ => simp [mulL]
  | [_], _ => simp [mulL]
  | _ :: _ :: _ :: _, _ => simp [mulL]
  | [_, _], [] => simp [mulL]
  | [_, _], [_] => simp [mulL]
  | [_, _], _ :: _ :: _ :: _ => simp [mulL]

theorem bitopL_closed (op : ScalarBitop) (as bs : List L.Expr) (ha : ∀ e ∈ as, P e) (hb : ∀ e ∈ bs, P e) :
    ∀ e ∈ bitopL op as bs, P e := by
  cases op
  case wadd => exact addL_closed hP as bs _ ha hb (hP.const _)
  case wsub => exact subL_closed hP as bs ha hb
  case wmul => exact mulL_closed hP as bs ha hb
  all_goals exact bitL_closed hP _ as bs ha hb

theorem sarE_closed (a : L.Expr) (j : Nat) (ha : P a) : P (sarE a j) :=
  hP.bin _ _ _ (hP.bin _ _ _ (hP.bin _ _ _ ha (hP.const _)) (hP.const _)) (hP.const _)

theorem shiftL_closed (k : Nat) (as : List L.Expr) (ha : ∀ e ∈ as, P e) :
    (∀ e ∈ shlL k as, P e) ∧ (∀ e ∈ shrL k as, P e) ∧ (∀ e ∈ sarL k as, P e) := by
  match as with
  | [a₀, a₁] =>
    have h₀ := ha a₀ (by simp); have h₁ := ha a₁ (by simp)
    refine ⟨?_, ?_, ?_⟩ <;> intro e he <;> simp only [shlL, shrL, sarL] at he <;>
      (split at he <;> [skip; split at he]) <;>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he <;>
      rcases he with rfl | rfl <;>
      first
        | exact h₀ | exact h₁ | exact hP.const _
        | exact hP.bin _ _ _ h₀ (hP.const _) | exact hP.bin _ _ _ h₁ (hP.const _)
        | exact hP.bin _ _ _ (hP.bin _ _ _ h₁ (hP.const _)) (hP.bin _ _ _ h₀ (hP.const _))
        | exact hP.bin _ _ _ (hP.bin _ _ _ h₀ (hP.const _)) (hP.bin _ _ _ h₁ (hP.const _))
        | exact sarE_closed hP _ _ h₁
  | [] => simp [shlL, shrL, sarL]
  | [_] => simp [shlL, shrL, sarL]
  | _ :: _ :: _ :: _ => simp [shlL, shrL, sarL]

theorem extL_closed (signed : Bool) (a : L.Expr) (ha : P a) : ∀ e ∈ extL signed 2 a, P e := by
  intro e he
  cases signed <;> simp only [extL, List.mem_cons, Nat.add_one_sub_one, List.replicate, List.mem_nil_iff,
    or_false, Bool.false_eq_true, ↓reduceIte] at he <;> rcases he with rfl | rfl
  · exact ha
  · exact hP.const _
  · exact ha
  · exact hP.bin _ _ _ (hP.const _) (hP.bin _ _ _ ha (hP.const _))

theorem eqW_closed : ∀ (as bs : List L.Expr), (∀ e ∈ as, P e) → (∀ e ∈ bs, P e) → P (eqW as bs)
  | [a], [b], ha, hb => hP.cmpw _ _ _ (ha a (by simp)) (hb b (by simp))
  | a :: a' :: as, b :: b' :: bs, ha, hb => hP.bin _ _ _ (hP.cmpw _ _ _ (ha a (by simp)) (hb b (by simp)))
      (eqW_closed (a' :: as) (b' :: bs) (fun e h => ha e (List.mem_cons_of_mem _ h))
        (fun e h => hb e (List.mem_cons_of_mem _ h)))
  | [], _, _, _ => hP.const _
  | [_], [], _, _ => hP.const _
  | [a], b :: b' :: bs, ha, hb => by
    show P (.bin .and (.cmpw .eq a b) (eqW [] (b' :: bs)))
    exact hP.bin _ _ _ (hP.cmpw _ _ _ (ha a (by simp)) (hb b (by simp))) (hP.const _)
  | _ :: _ :: _, [], _, _ => hP.const _
  | a :: a' :: as, [b], ha, hb => by
    show P (.bin .and (.cmpw .eq a b) (eqW (a' :: as) []))
    exact hP.bin _ _ _ (hP.cmpw _ _ _ (ha a (by simp)) (hb b (by simp))) (by cases as <;> exact hP.const _)

theorem ltW_closed (top : L.Cmp) : ∀ (as bs : List L.Expr), (∀ e ∈ as, P e) → (∀ e ∈ bs, P e) → P (ltW top as bs)
  | [a], [b], ha, hb => hP.cmpw _ _ _ (ha a (by simp)) (hb b (by simp))
  | a :: a' :: as, b :: b' :: bs, ha, hb => hP.bin _ _ _
      (ltW_closed top (a' :: as) (b' :: bs) (fun e h => ha e (List.mem_cons_of_mem _ h))
        (fun e h => hb e (List.mem_cons_of_mem _ h)))
      (hP.bin _ _ _ (eqW_closed hP (a' :: as) (b' :: bs) (fun e h => ha e (List.mem_cons_of_mem _ h))
        (fun e h => hb e (List.mem_cons_of_mem _ h))) (hP.cmpw _ _ _ (ha a (by simp)) (hb b (by simp))))
  | [], _, _, _ => hP.const _
  | [_], [], _, _ => hP.const _
  | [a], b :: b' :: bs, ha, hb => by
    show P (.bin .or (ltW top [] (b' :: bs)) (.bin .and (eqW [] (b' :: bs)) (.cmpw .ult a b)))
    exact hP.bin _ _ _ (hP.const _) (hP.bin _ _ _ (hP.const _) (hP.cmpw _ _ _ (ha a (by simp)) (hb b (by simp))))
  | _ :: _ :: _, [], _, _ => hP.const _
  | a :: a' :: as, [b], ha, hb => by
    show P (.bin .or (ltW top (a' :: as) []) (.bin .and (eqW (a' :: as) []) (.cmpw .ult a b)))
    exact hP.bin _ _ _ (by cases as <;> exact hP.const _)
      (hP.bin _ _ _ (by cases as <;> exact hP.const _) (hP.cmpw _ _ _ (ha a (by simp)) (hb b (by simp))))

theorem cmpWideW_closed (signed : Bool) (c : String) (as bs : List L.Expr) (ha : ∀ e ∈ as, P e)
    (hb : ∀ e ∈ bs, P e) : P (cmpWideW signed c as bs) := by
  simp only [cmpWideW]
  split
  · exact ltW_closed hP _ as bs ha hb
  · exact hP.bin _ _ _ (ltW_closed hP _ bs as hb ha) (hP.const _)
  · exact hP.bin _ _ _ (eqW_closed hP as bs ha hb) (hP.const _)
  · exact eqW_closed hP as bs ha hb

theorem eqC_closed : ∀ (as bs : List L.Expr), (∀ e ∈ as, P e) → (∀ e ∈ bs, P e) → condP P (eqC as bs)
  | [a], [b], ha, hb => ⟨ha a (by simp), hb b (by simp)⟩
  | a :: a' :: as, b :: b' :: bs, ha, hb => ⟨⟨ha a (by simp), hb b (by simp)⟩,
      eqC_closed (a' :: as) (b' :: bs) (fun e h => ha e (List.mem_cons_of_mem _ h))
        (fun e h => hb e (List.mem_cons_of_mem _ h))⟩
  | [], _, _, _ => ⟨hP.const _, hP.const _⟩
  | [_], [], _, _ => ⟨hP.const _, hP.const _⟩
  | [a], _ :: _ :: _, ha, hb => ⟨⟨ha a (by simp), hb _ (by simp)⟩, ⟨hP.const _, hP.const _⟩⟩
  | _ :: _ :: _, [], _, _ => ⟨hP.const _, hP.const _⟩
  | a :: _ :: as, [b], ha, hb => ⟨⟨ha a (by simp), hb b (by simp)⟩, by cases as <;> exact ⟨hP.const _, hP.const _⟩⟩

theorem ltC_closed (top : L.Cmp) : ∀ (as bs : List L.Expr), (∀ e ∈ as, P e) → (∀ e ∈ bs, P e) →
    condP P (ltC top as bs)
  | [a], [b], ha, hb => ⟨ha a (by simp), hb b (by simp)⟩
  | a :: a' :: as, b :: b' :: bs, ha, hb =>
    ⟨ltC_closed top (a' :: as) (b' :: bs) (fun e h => ha e (List.mem_cons_of_mem _ h))
        (fun e h => hb e (List.mem_cons_of_mem _ h)),
      eqC_closed hP (a' :: as) (b' :: bs) (fun e h => ha e (List.mem_cons_of_mem _ h))
        (fun e h => hb e (List.mem_cons_of_mem _ h)), ha a (by simp), hb b (by simp)⟩
  | [], _, _, _ => ⟨hP.const _, hP.const _⟩
  | [_], [], _, _ => ⟨hP.const _, hP.const _⟩
  | [a], _ :: _ :: _, ha, hb => ⟨⟨hP.const _, hP.const _⟩, ⟨hP.const _, hP.const _⟩, ha a (by simp), hb _ (by simp)⟩
  | _ :: _ :: _, [], _, _ => ⟨hP.const _, hP.const _⟩
  | a :: _ :: as, [b], ha, hb => ⟨by cases as <;> exact ⟨hP.const _, hP.const _⟩,
      by cases as <;> exact ⟨hP.const _, hP.const _⟩, ha a (by simp), hb b (by simp)⟩

theorem cmpWideC_closed (signed : Bool) (c : String) (as bs : List L.Expr) (ha : ∀ e ∈ as, P e)
    (hb : ∀ e ∈ bs, P e) : condP P (cmpWideC signed c as bs) := by
  simp only [cmpWideC]
  split
  · exact ltC_closed hP _ as bs ha hb
  · exact ltC_closed hP _ bs as hb ha
  · exact eqC_closed hP as bs ha hb
  · exact eqC_closed hP as bs ha hb

end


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

include hW in
/-- A conditional: the condition, then the branch taken stores its value in the fresh
locals (the relations of the branches give the length of their words) -/
theorem ExprRes.ite {Γ : List (Ty N)} {st st₁ st₂ : St N} {ctx : Ctx} (hctx : CtxBelow ctx st.next)
    {cnd : L.Cond} {ss : List L.Stmt} {b : Env N (W₀.instW R C).env Γ → Bool}
    (hC : CondRes W₀ R C prog st ctx lv cnd st₁ ss b) {l : Layout} {ls : List Nat}
    (hf : fresh st₁ l.size = (ls, st₂)) {Pt Pe : WRel W₀ R C Γ}
    (hlen : ∀ fr env m ws, (Pt fr env m ws → ws.length = l.size) ∧ (Pe fr env m ws → ws.length = l.size))
    {vt ve : Val N} (hT : ExprRes W₀ R C prog st₂ ctx lv vt Pt) (hE : ExprRes W₀ R C prog vt.st ctx lv ve Pe) :
    ExprRes W₀ R C prog st ctx lv
      ⟨ss ++ [.ite cnd (seqOf (vt.stmts ++ sets ls vt.vals)) (seqOf (ve.stmts ++ sets ls ve.vals))], vars ls, ve.st⟩
      (fun fr env m ws => if b env then Pt fr env m ws else Pe fr env m ws) := by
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
  · intro env
    obtain ⟨NC, hrunC⟩ := hrunC env
    obtain ⟨NT, hrunT⟩ := hrunT env
    obtain ⟨NE, hrunE⟩ := hrunE env
    refine ⟨NC + (NT + NE), fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hcv⟩ := hrunC fr s₀ hc (by omega)
    have hc₁ : CtxRel (W₀.instW R C) st₂.resolve ctx lv fr env s₁ := by
      rw [hst₂.2.1, hsC.2.1]; exact CtxRel_frame W₀ R C hW hctx hfr₁ hc
    have hfree₁ := hfr₁.free_le
    -- the branch taken: the statements of its value from `s₁`, then the stores
    have branch : ∀ (st' : St N) (v : Val N) (P : WRel W₀ R C Γ) (Nv : Nat), StOK st₂ st' →
        (∀ m ws, P fr env m ws → ws.length = l.size) →
        (∀ (s : L.St), CtxRel (W₀.instW R C) st'.resolve ctx lv fr env s → Nv ≤ free s.mem →
          ∃ s', RunsTo prog v.stmts s .normal s' ∧ Frame st'.next Nv s s' ∧ P fr env s'.mem (v.vals.map (pval s'.loc))) →
        v.vals.all pureE = true → (∀ e' ∈ v.vals, readsIn ctx st'.next v.st.next e') → StOK st' v.st →
        Nv ≤ free s₁.mem → CtxRel (W₀.instW R C) st'.resolve ctx lv fr env s₁ →
        ∃ s₃, RunsTo prog (v.stmts ++ sets ls v.vals) s₁ .normal s₃ ∧ Frame st.next (NC + Nv) s₀ s₃ ∧
          P fr env s₃.mem ((vars ls).map (pval s₃.loc)) := by
      intro st' v P Nv hst' hlen' hrunV hpV hrV hsV hfreeV hc'
      obtain ⟨s₂, hrun₂, hfr₂, hw₂⟩ := hrunV s₁ hc' hfreeV
      have hlenv : ls.length = v.vals.length := by rw [hlsl, ← hlen' _ _ hw₂, List.length_map]
      obtain ⟨s₃, hrun₃, hm₃, hout₃, hmap₃⟩ := RunsTo.sets prog ls v.vals hlenv hnd hpV s₂
        (fun loc hloc e' he' => pval_frame ctx _ _ s₂.loc loc
          (fun ls' hls' x hx => hloc x (fun hxl => by have := hctx ls' hls' x hx; have := (hls x hxl).1; omega))
          (fun x hx1 _ => hloc x (fun hxl => by have := (hls x hxl).2; have := hst'.1; omega)) e' (hrV e' he'))
      refine ⟨s₃, RunsTo.append hrun₂ hrun₃, ?_, ?_⟩
      · refine Frame.trans hfr₁ ⟨?_, ?_, fun x hx => ?_⟩ (Nat.le_refl _)
        · rw [hm₃]; exact hfr₂.1
        · rw [hm₃]; exact hfr₂.2.1
        · rw [hout₃ x (fun hxl => by have := (hls x hxl).1; omega),
            hfr₂.2.2 x (by have := hst'.1; have := hst₂.1; have := hsC.1; omega)]
      · rw [vars_map_pval, hmap₃, hm₃]; exact hw₂
    beta_reduce
    cases hb : b env
    · obtain ⟨s₃, hrun₃, hfr₃, hw₃⟩ := branch vt.st ve Pe NE hsT (fun m ws => (hlen fr env m ws).2) (hrunE fr) hpE hrE hsE
        (by omega) (by rw [hsT.2.1]; exact hc₁)
      refine ⟨s₃, RunsTo.append hrun₁ (RunsTo.cons (RunsTo.ite_false hpC (by rw [hcv, hb]) hrun₃)
        (RunsTo.nil _ _)), hfr₃.mono_N (by omega), ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]; exact hw₃
    · obtain ⟨s₃, hrun₃, hfr₃, hw₃⟩ := branch st₂ vt Pt NT (StOK.refl _) (fun m ws => (hlen fr env m ws).1) (hrunT fr) hpT hrT hsT
        (by omega) hc₁
      refine ⟨s₃, RunsTo.append hrun₁ (RunsTo.cons (RunsTo.ite_true hpC (by rw [hcv, hb]) hrun₃)
        (RunsTo.nil _ _)), hfr₃.mono_N (by omega), ?_⟩
      simp only [↓reduceIte]; exact hw₃

include hW in
/-- A call: the arguments, then the callee (by its specification) stores its results in
the fresh locals -/
theorem ExprRes.call {Γ inputs : List (Ty N)} {output : Ty N} {st : St N} {ctx : Ctx}
    {as : Val N} {ls₀ : List Layout} {args : Env N (W₀.instW R C).env Γ → Env N (W₀.instW R C).env inputs}
    (hA : ExprRes W₀ R C prog st ctx lv as (RelEnv W₀ R C ls₀ inputs args))
    (name : String) (impl : Env N (W₀.instW R C).env inputs → output.denote (W₀.instW R C).env) (l : Layout)
    (hpl : output.plain) (hl : layoutAt (layoutF (maxDepth - 1)) (subst R C output) = .ok l)
    (hrun : ∀ xs, ∃ Nb, ∀ (fr : Nat → Prop) (mem : L.Mem) (ws : List L.Word), ArenaOK mem → (∀ a, fr a → a < top mem) →
      RepEnvF (W₀.instW R C) fr mem ls₀ inputs xs ws → Nb ≤ free mem →
      ∃ n mem' ws', L.run prog n name ws mem = .ok (ws', mem') ∧ MemExt mem mem' ∧ top mem' ≤ top mem + Nb ∧
        RepF (W₀.instW R C) fr mem' l output (impl xs) ws')
    {st₁ st₂ : St N} (hst₁ : StOK as.st st₁) (hn₁ : st₁.next = as.st.next) {ls : List Nat}
    (hf : fresh st₁ l.size = (ls, st₂)) :
    ExprRes W₀ R C prog st ctx lv ⟨as.stmts ++ [.call ls name as.vals], vars ls, st₂⟩
      (Rel W₀ R C l output (fun env => impl (args env))) := by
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
  · intro env
    obtain ⟨NA, hrunA⟩ := hrunA env
    obtain ⟨NF, hrunF⟩ := hrun (args env)
    refine ⟨NA + NF, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc (by omega)
    have hfree₁ := hfr₁.free_le
    obtain ⟨n, mem', ws', hn, hext, htop, hrep⟩ := hrunF fr s₁.mem _ hfr₁.1.ok
      (fun a ha => Nat.lt_of_lt_of_le (hc.below a ha) hfr₁.1.le_top) hw₁ (by omega)
    have hinv := invoke_of_run prog n name _ s₁ _ _ hn
    have hexec := exec_call prog n ls name as.vals hpA s₁ _ _ hinv
    have hlen' : ws'.length = ls.length := by
      rw [hlsl]
      exact Rep_length (k := maxDepth) (by rw [show maxDepth = (maxDepth - 1) + 1 from rfl, layoutF_succ]; exact hl)
        ((Rep_instW W₀ R C l output hpl _ mem' ws').mp hrep.1)
    obtain ⟨hm, hout, hmap⟩ := setLocs_spec ls _ { mem := mem', loc := s₁.loc } hnd hlen'
    refine ⟨_, RunsTo.append hrun₁ (RunsTo.cons ⟨n + 1, hexec⟩ (RunsTo.nil _ _)), ?_, ?_⟩
    · refine Frame.trans hfr₁ ⟨?_, ?_, fun x hx => ?_⟩ (Nat.le_refl _)
      · rw [hm]; exact hext
      · rw [hm]; exact htop
      · exact hout x (fun hxl => by have := (hrange x hxl).1; have := hsA.1; omega)
    · rw [vars_map_pval, hmap, hm]
      exact hrep

/-! ### Constructed values and projections -/

theorem plains_getElem [DecidableEq N] : ∀ (Δ : List (Ty N)), Tys.plainB Δ = true → ∀ (k : Nat) (hk : k < Δ.length),
    Δ[k].plain
  | [], _, _, hk => by simp at hk
  | τ :: Δ, h, 0, _ => (plains_cons τ Δ h).1
  | τ :: Δ, h, k + 1, hk => plains_getElem Δ (plains_cons τ Δ h).2 k (by simpa using hk)

theorem plains_getD [DecidableEq N] : ∀ (targs : List (Ty N)) (i : Nat), Tys.plainB targs = true →
    (targs.getD i .unit).plain
  | [], _, _ => rfl
  | t :: _, 0, h => (plains_cons t _ h).1
  | _ :: ts, i + 1, h => plains_getD ts i (plains_cons _ ts h).2

theorem plainB_of_getElem [DecidableEq N] : ∀ (Δ : List (Ty N)), (∀ (j : Nat) (hj : j < Δ.length), Δ[j].plain) →
    Tys.plainB Δ = true
  | [], _ => rfl
  | τ :: Δ, h => by
    simp only [Tys.plainB, Bool.and_eq_true]
    exact ⟨h 0 (by simp), plainB_of_getElem Δ (fun j hj => h (j + 1) (by simpa using hj))⟩

theorem adtLayout_ok (resolve : Ty N → Ty N) (T : TypeRef N) (targs : List (Ty N)) (cargs : List CArg)
    (tagged : Bool) (vs : List (List Layout)) (h : adtLayout resolve T targs cargs = .ok (tagged, vs)) :
    Tys.plainB targs = true ∧ layout resolve (.adt T targs cargs) = .ok (.adt tagged vs) := by
  simp only [adtLayout, Bind.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i hpt
    split at h
    · cases h
    · rename_i l hl
      split at h
      · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simpa using hpt, hl⟩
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

mutual
  /-- Plainness is preserved by the substitution of plain arguments -/
  theorem plain_subst (targs : List (Ty N)) (cargs : List CArg) (hpt : Tys.plainB targs = true) :
      ∀ (φ : Ty N), φ.plain → (subst targs cargs φ).plain
    | .var i, _ => plains_getD targs i hpt
    | .scalar _, _ | .bool, _ | .char, _ | .unit, _ | .str, _ => rfl
    | .tuple tys, h => by
      simp only [Ty.plain, Ty.plainB, subst] at h ⊢
      exact plains_subst targs cargs hpt tys h
    | .adt T ts cs, h => by
      simp only [Ty.plain, Ty.plainB, subst] at h ⊢
      exact plains_subst targs cargs hpt ts h
    | .array τ k, h => plain_subst targs cargs hpt τ h
    | .slice τ, h => plain_subst targs cargs hpt τ h
    | .result τ, h => plain_subst targs cargs hpt τ h
    | .controlFlow a b, h => by
      obtain ⟨ha, hb⟩ := plain_cf a b h
      simp only [Ty.plain, Ty.plainB, subst, Bool.and_eq_true]
      exact ⟨plain_subst targs cargs hpt a ha, plain_subst targs cargs hpt b hb⟩
    | .arrow α β, h => by
      obtain ⟨hα, hβ⟩ := plain_arrow α β h
      have hα' := plain_subst targs cargs hpt α hα
      rcases hβ with ⟨τ, k, rfl, hτ⟩ | ⟨τ, rfl, hτ⟩ | ⟨τ, rfl, hτ⟩
      · have := plain_subst targs cargs hpt τ hτ
        simp only [Ty.plain, Ty.plainB, subst, Bool.and_eq_true]; exact ⟨hα', this⟩
      · have := plain_subst targs cargs hpt τ hτ
        simp only [Ty.plain, Ty.plainB, subst, Bool.and_eq_true]; exact ⟨hα', this⟩
      · have := plain_subst targs cargs hpt τ hτ
        simp only [Ty.plain, Ty.plainB, subst, substs, List.map, Bool.and_eq_true]; exact ⟨hα', this⟩
  termination_by φ => sizeOf φ
  theorem plains_subst (targs : List (Ty N)) (cargs : List CArg) (hpt : Tys.plainB targs = true) :
      ∀ (tys : List (Ty N)), Tys.plainB tys = true → Tys.plainB (substs targs cargs tys) = true
    | [], _ => rfl
    | τ :: tys, h => by
      obtain ⟨hτ, htys⟩ := plains_cons τ tys h
      simp only [substs, Tys.plainB, Bool.and_eq_true]
      exact ⟨plain_subst targs cargs hpt τ hτ, plains_subst targs cargs hpt tys htys⟩
  termination_by tys => sizeOf tys
end

section
variable {st : St N} (hres : st.resolve = subst R C)

include hres in
/-- The representation of a field of an ADT: the field is at the instance of the
environment at the arguments of the ADT, its descriptor over the parameters of the type;
the compiler checked that, resolved, it is the (plain) descriptor of the value given
(`checkTy`), the arguments being plain -/
theorem Rep_field (targs : List (Ty N)) (cargs : List CArg) (hpt : Tys.plainB targs = true)
    (f : Layout → (t : Ty N) → L.Mem → t.denote (W₀.instW R C).env → List L.Word → Prop) (l : Layout)
    (hf : FBelow (W₀.instW R C) f (sizeOf l)) (δ φ : Ty N) (hδp : δ.plain) (hφp : φ.plain)
    (hδ : st.resolve φ = subst (substs R C targs) (cargs.map (substCArg C)) δ)
    (x : φ.denote (W₀.instW R C).env) (y : δ.denote ((W₀.instW R C).inst targs cargs f).env)
    (hxy : HEq x y) (m : L.Mem) (ws : List L.Word) :
    Rep ((W₀.instW R C).inst targs cargs f) m l δ y ws ↔ Rep (W₀.instW R C) m l φ x ws := by
  rw [Rep_subst (W₀.instW R C) targs cargs f l δ hδp y (cast (denote_subst _ targs cargs δ).symm y)
    (cast_heq _ _).symm hf m ws]
  rw [Rep_instW W₀ R C l _ (plain_subst targs cargs hpt δ hδp), Rep_instW W₀ R C l φ hφp x m ws]
  have he : subst R C (subst targs cargs δ) = subst R C φ := by rw [subst_subst, ← hδ, hres]
  constructor
  · intro h
    refine (Rep_agree_ty W₀ m l _ _ he _ _ ?_ ws).mp h
    exact (cast_heq _ _).trans ((cast_heq _ _).trans ((hxy.symm).trans (cast_heq _ _).symm))
  · intro h
    refine (Rep_agree_ty W₀ m l _ _ he.symm _ _ ?_ ws).mp h
    exact (cast_heq _ _).trans (hxy.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))

end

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

theorem tys_getD_eq (ρ : TyEnv) : ∀ (Δ : List (Ty N)) (f : Nat) (hf : f < Δ.length),
    (Tys.denote ρ Δ).getD f Unit = Δ[f].denote ρ
  | [], _, hf => by simp at hf
  | _ :: _, 0, _ => rfl
  | _ :: Δ, f + 1, hf => tys_getD_eq ρ Δ f (by simpa using hf)

/-- `h ▸ x` is `x` -/
theorem heq_cast_eq {A B : Type} (h : A = B) (x : A) : HEq (h ▸ x) x := by subst h; rfl

section
variable {st : St N} (hres : st.resolve = subst R C)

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
/-- The representation of the fields of a constructed value, at the environment of the
fields, is the representation of the arguments of the constructor -/
theorem RepFields_ctor (targs : List (Ty N)) (cargs : List CArg) (hpt : Tys.plainB targs = true)
    (f : Layout → (t : Ty N) → L.Mem → t.denote (W₀.instW R C).env → List L.Word → Prop) :
    ∀ (ls : List Layout) (fields Δ : List (Ty N)), fields.length = Δ.length →
      (∀ (k : Nat) (hk : k < fields.length) (hk' : k < Δ.length),
        fields[k].plain ∧ st.resolve fields[k] = subst (substs R C targs) (cargs.map (substCArg C)) Δ[k]) →
      Tys.plainB Δ = true → FBelow (W₀.instW R C) f (sizeOf ls) →
      ∀ (xs : Env N (W₀.instW R C).env fields)
        (ys : HList (Tys.denote ((W₀.instW R C).inst targs cargs f).env Δ)), HEq xs.toHList ys →
        ∀ (m : L.Mem) (ws : List L.Word),
        RepFields ((W₀.instW R C).inst targs cargs f) m ls Δ ys ws ↔ RepEnv (W₀.instW R C) m ls fields xs ws
  | [], [], [], _, _, _, _, .nil, .nil, _, m, ws => by rw [RepFields_nil]; simp [RepEnv]
  | [], [], _ :: _, h, _, _, _, _, _, _, _, _ => by simp at h
  | [], _ :: _, [], h, _, _, _, _, _, _, _, _ => by simp at h
  | [], _ :: _, _ :: _, _, _, _, _, .cons _ _, .cons _ _, _, m, ws => by
    simp only [RepEnv, iff_false]; intro h; simp only [RepFields] at h
  | _ :: _, [], [], _, _, _, _, .nil, .nil, _, m, ws => by
    simp only [RepEnv, iff_false]; intro h; simp only [RepFields] at h
  | _ :: _, [], _ :: _, h, _, _, _, _, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], h, _, _, _, _, _, _, _, _ => by simp at h
  | l :: ls, φ :: fields, δ :: Δ, hlen, hk, hpl, hf, .cons x xs, .cons y ys, hxy, m, ws => by
    simp only [Env.toHList] at hxy
    have hT := denote_fields_eq W₀ R C hres targs cargs (φ :: fields) (δ :: Δ) hlen
      (fun k hk1 hk2 => (hk k hk1 hk2).2)
    simp only [Tys.denote, Tys.denoteD, List.cons.injEq] at hT
    obtain ⟨hx, hxs⟩ := heq_hcons hT.1 hT.2 hxy
    obtain ⟨hδ, hΔ⟩ := plains_cons δ Δ hpl
    rw [RepFields_cons]
    simp only [RepEnv]
    have h0 := hk 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    refine exists_congr fun w₁ => exists_congr fun w₂ => and_congr ?_ (and_congr_left fun _ => ?_)
    · exact Rep_field W₀ R C hres targs cargs hpt f l
        (fun l' t m' y ws' h => hf l' t m' y ws' (by have := List.cons.sizeOf_spec l ls; omega)) δ φ hδ h0.1 h0.2 x y hx m w₁
    · exact RepFields_ctor targs cargs hpt f ls fields Δ (by simpa using hlen)
        (fun k hk1 hk2 => hk (k + 1) (by simpa using hk1) (by simpa using hk2)) hΔ
        (fun l' t m' y ws' h => hf l' t m' y ws' (by have := List.cons.sizeOf_spec l ls; omega)) xs ys hxs m w₂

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

/-- The length of the words of a field of an ADT (its descriptor, resolved, is closed: the
layout of the ADT gives it) -/
theorem Rep_field_length (targs : List (Ty N)) (cargs : List CArg) (hpt : Tys.plainB targs = true)
    (f : Layout → (t : Ty N) → L.Mem → t.denote (W₀.instW R C).env → List L.Word → Prop) (l : Layout)
    (hf : FBelow (W₀.instW R C) f (sizeOf l)) (δ : Ty N) (hδ : δ.plain) (k : Nat)
    (hl : layoutF k (subst (substs R C targs) (cargs.map (substCArg C)) δ) = .ok l)
    (y : δ.denote ((W₀.instW R C).inst targs cargs f).env) (m : L.Mem) (ws : List L.Word)
    (h : Rep ((W₀.instW R C).inst targs cargs f) m l δ y ws) : ws.length = l.size := by
  rw [Rep_subst (W₀.instW R C) targs cargs f l δ hδ y (cast (denote_subst _ targs cargs δ).symm y)
    (cast_heq _ _).symm hf m ws, Rep_instW W₀ R C l _ (plain_subst targs cargs hpt δ hδ)] at h
  rw [← subst_subst R C targs cargs δ] at hl
  exact Rep_length hl h

/-- The words of one field, from the words of the fields of a variant -/
theorem RepFields_drop_take (W : WEnv N) (m : L.Mem) :
    ∀ (ls : List Layout) (Δ : List (Ty N)) (fs : HList (Tys.denote W.env Δ)) (ws : List L.Word) (f : Nat)
      (hf : f < ls.length) (hΔ : f < Δ.length),
      (∀ (k : Nat) (hk : k < ls.length) (hk' : k < Δ.length) (y : Δ[k].denote W.env) (w : List L.Word),
        Rep W m ls[k] Δ[k] y w → w.length = ls[k].size) →
      RepFields W m ls Δ fs ws →
      ∀ (y : Δ[f].denote W.env), HEq (HList.getD f fs) y →
        Rep W m ls[f] Δ[f] y ((ws.drop (Layout.sizes (ls.take f))).take ls[f].size)
  | [], _, _, _, _, hf, _, _, _, _, _ => by simp at hf
  | _ :: _, [], _, _, _, _, hΔ, _, _, _, _ => by simp at hΔ
  | l :: ls, δ :: Δ, .cons x xs, ws, 0, _, _, hlen, hr, y, hy => by
    rw [RepFields_cons] at hr
    obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := hr
    simp only [List.take_zero, Layout.sizes, List.drop_zero, List.getElem_cons_zero]
    have hx : x = y := eq_of_heq hy
    subst hx
    have h0 : w₁.length = l.size := hlen 0 (by simp) (by simp) x w₁ h₁
    rw [List.take_left' h0]
    exact h₁
  | l :: ls, δ :: Δ, .cons x xs, ws, f + 1, hf, hΔ, hlen, hr, y, hy => by
    rw [RepFields_cons] at hr
    obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := hr
    simp only [List.take_succ_cons, Layout.sizes, List.getElem_cons_succ]
    have h0 : w₁.length = l.size := hlen 0 (by simp) (by simp) x w₁ h₁
    rw [← List.drop_drop, List.drop_left' h0]
    exact RepFields_drop_take W m ls Δ xs w₂ f (by simpa using hf) (by simpa using hΔ)
      (fun k hk hk' y w hw => hlen (k + 1) (by simpa using hk) (by simpa using hk') y w hw) h₂ y hy

end

/-! ### The containers

The expressions of the containers allocate a block and store chunks of their values into
it (`allocTo`, `storeWords`): an array literal, `arrayRepeat`, the application of the
backward function of a borrow. The allocation routine is in the program (`AllocOK`). -/

variable (hal : AllocOK prog)

theorem fresh1_spec (st : St N) : (fresh1 st).1 = st.next ∧ (fresh1 st).2.next = st.next + 1 ∧
    (fresh1 st).2.resolve = st.resolve ∧ (fresh1 st).2.resolveC = st.resolveC := ⟨rfl, rfl, rfl, rfl⟩

theorem allocTo_eq {st : St N} {n : L.Expr} {sa : List L.Stmt} {o : Nat} {st₂ : St N}
    (h : allocTo st n = (sa, o, st₂)) :
    sa = [.call [o] "__alloc" [n]] ∧ o = st.next ∧ st₂.next = st.next + 1 ∧ st₂.resolve = st.resolve ∧
      st₂.resolveC = st.resolveC := by
  simp only [allocTo, fresh1, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

include hW hal in
/-- A fresh block filled with chunks computed from the values of a result: the allocation
then the stores; the block holds the chunks of the words of the result (`chunkW`, which
the chunks of the expressions compute, `chunk`) -/
theorem ExprRes.allocBlock {Γ : List (Ty N)} {st : St N} {ctx : Ctx} (hctx : CtxBelow ctx st.next)
    {as : Val N} {P : WRel W₀ R C Γ} (hP : P.Mono) (hA : ExprRes W₀ R C prog st ctx lv as P)
    (cnt k : Nat) (hfit : cnt * k < 2 ^ 64) (hcnt : cnt < 2 ^ 64)
    (chunk : List L.Expr → Nat → List L.Expr) (chunkW : List L.Word → Nat → List L.Word)
    (hchunk : ∀ (vals : List L.Expr) (loc : L.Locals) (i : Nat),
      (chunk vals i).map (pval loc) = chunkW (vals.map (pval loc)) i)
    (hsub : ∀ (vals : List L.Expr) (i : Nat), ∀ e ∈ chunk vals i, e ∈ vals)
    (hlenc : ∀ fr env m ws, P fr env m ws → ∀ i, i < cnt → (chunkW ws i).length = k)
    {sa : List L.Stmt} {o : Nat} {st₂ : St N} (halloc : allocTo as.st (word (cnt * k)) = (sa, o, st₂)) :
    ExprRes W₀ R C prog st ctx lv
      ⟨as.stmts ++ sa ++ (List.range cnt).flatMap (fun i => storeWords (.var o) (word i) k (chunk as.vals i)),
        [.var o], st₂⟩
      (fun fr env m ws => ∃ off wsA, ws = [UInt64.ofNat off] ∧ off + cnt * k ≤ top m ∧ P fr env m wsA ∧
        (∀ i, i < cnt → heapWords m (off + i * k) k = chunkW wsA i) ∧ ∀ a, fr a → a < off) := by
  obtain ⟨rfl, rfl, hn₂, hr₂, hrC₂⟩ := allocTo_eq halloc
  obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
  refine ⟨⟨by rw [hn₂]; exact Nat.le_succ_of_le hsA.1, hr₂.trans hsA.2.1, hrC₂.trans hsA.2.2⟩, rfl, ?_, ?_⟩
  · intro e' he'
    simp only [List.mem_singleton] at he'
    subst he'
    exact Or.inr ⟨hsA.1, hn₂ ▸ Nat.lt_succ_self _⟩
  · intro env
    obtain ⟨NA, hrunA⟩ := hrunA env
    refine ⟨NA + cnt * k, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc (by omega)
    have hok₁ := hfr₁.1.ok
    have hfree₁ := hfr₁.free_le
    have hn : (pval s₁.loc (word (cnt * k))).toNat ≤ free s₁.mem := by
      rw [pval_word, UInt64.toNat_ofNat_of_lt' hfit]; omega
    have hex := exec_alloc prog hal 0 as.st.next (word (cnt * k)) rfl s₁ hok₁ hn
    set s₂ : L.St := { mem := s₁.mem.setG TOP (s₁.mem.glob TOP + pval s₁.loc (word (cnt * k))), loc := fun y => if y = as.st.next then s₁.mem.glob TOP else s₁.loc y } with hs₂
    have hext₂ : MemExt s₁.mem s₂.mem := MemExt.alloc s₁.mem hok₁ _ hn
    have htop₂ : top s₂.mem = top s₁.mem + cnt * k := by
      rw [top_alloc s₁.mem hok₁ _ hn, pval_word, UInt64.toNat_ofNat_of_lt' hfit]
    have hsz₂ : (heap s₂.mem).size = (heap s₁.mem).size := rfl
    -- the values of the arguments do not read the fresh local
    have hvals : ∀ e ∈ as.vals, pval s₂.loc e = pval s₁.loc e := by
      intro e he
      refine pval_frame ctx st.next as.st.next s₁.loc s₂.loc (fun ls hls x hx => ?_) (fun x hx1 hx2 => ?_) e (hrA e he)
      · have := hctx ls hls x hx
        have hne : x ≠ as.st.next := by have := hsA.1; omega
        simp only [hs₂, hne, ↓reduceIte]
      · have hne : x ≠ as.st.next := by omega
        simp only [hs₂, hne, ↓reduceIte]
    have hwA := hw₁
    obtain ⟨m₃, hrun₃, hw₃, hwords₃⟩ := exec_storeChunks prog as.st.next k (fun i => chunk as.vals i) cnt
      (fun hpos => Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left k hpos) hfit) s₂ (top s₁.mem) hcnt
      (fun i hi => ⟨List.all_eq_true.mpr fun e he => List.all_eq_true.mp hpA e (hsub _ i e he),
        by rw [← List.length_map (pval s₂.loc), List.map_congr_left (fun e he => hvals e (hsub _ i e he)), hchunk]
           exact hlenc fr env s₁.mem _ hwA i hi⟩)
      (by simp only [hs₂, ↓reduceIte]; exact (ofNat_top _).symm)
      (by rw [hsz₂]; have := hok₁.1; unfold free at hfree₁ hfree; omega) (by rw [hsz₂]; exact hok₁.2)
    refine ⟨{ mem := m₃, loc := s₂.loc }, ?_, ?_, ?_⟩
    · exact RunsTo.append (RunsTo.append hrun₁ (RunsTo.cons ⟨2, hex⟩ (RunsTo.nil _ _))) hrun₃
    · refine Frame.trans hfr₁ ⟨MemExt.of_writeAbove hext₂ hw₃, ?_, fun x hx => ?_⟩ (Nat.le_refl _)
      · show top m₃ ≤ top s₁.mem + cnt * k
        rw [hw₃.top_eq, htop₂]
      · show s₂.loc x = s₁.loc x
        have hne : x ≠ as.st.next := by have := hsA.1; omega
        simp only [hs₂, hne, ↓reduceIte]
    · refine ⟨top s₁.mem, as.vals.map (pval s₁.loc), ?_, ?_, ?_, fun i hi => ?_,
        fun a ha => Nat.lt_of_lt_of_le (hc.below a ha) hfr₁.1.le_top⟩
      · show [s₂.loc as.st.next] = _
        have e : s₂.loc as.st.next = s₁.mem.glob TOP := by
          show (if as.st.next = as.st.next then s₁.mem.glob TOP else s₁.loc as.st.next) = _
          rw [if_pos rfl]
        rw [e, ofNat_top]
      · show top s₁.mem + cnt * k ≤ top m₃
        rw [hw₃.top_eq, htop₂]
      · exact hP fr env _ _ _ (MemExt.of_writeAbove hext₂ hw₃) hwA
      · rw [hwords₃ i hi, List.map_congr_left (fun e he => hvals e (hsub _ i e he)), hchunk]

/-- The `k` words at the start of the block whose offset is the single value of a result,
loaded into fresh locals (`loadWords` at the element `0`); the value is `f` of the locals, which
reads only them -/
theorem ExprRes.loadBlock {Γ : List (Ty N)} {st : St N} {ctx : Ctx} (hctx : CtxBelow ctx st.next)
    {as : Val N} {P : WRel W₀ R C Γ} (hA : ExprRes W₀ R C prog st ctx lv as P) {a' : L.Expr}
    (hva : as.vals = [a']) (k : Nat)
    (hblock : ∀ fr env m ws, ArenaOK m → P fr env m ws → ∃ off, ws = [UInt64.ofNat off] ∧ off + k ≤ top m)
    {sl : List L.Stmt} {ls : List Nat} {st₂ : St N} (hlw : loadWords as.st a' (word 0) k = (sl, ls, st₂))
    (f : List L.Expr → L.Expr) (hfp : pureE (f (vars ls)) = true)
    (hfr : (∀ e ∈ vars ls, readsIn ctx st.next st₂.next e) → readsIn ctx st.next st₂.next (f (vars ls)))
    (Q : WRel W₀ R C Γ)
    (hQ : ∀ fr env m loc off, ArenaOK m → P fr env m [UInt64.ofNat off] → off + k ≤ top m →
       (vars ls).map (pval loc) = heapWords m off k → Q fr env m [pval loc (f (vars ls))]) :
    ExprRes W₀ R C prog st ctx lv ⟨as.stmts ++ sl, [f (vars ls)], st₂⟩ Q := by
  simp only [loadWords, Prod.mk.injEq] at hlw
  obtain ⟨rfl, rfl, rfl⟩ := hlw
  have hf' := fresh_spec as.st k
  obtain ⟨hnd, hlsl, hrange, hn₂, hr₂, hrC₂⟩ := hf'
  obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
  rw [hva] at hpA hrA
  have hpa : pureE a' = true := by simpa using hpA
  have hra : readsIn ctx st.next as.st.next a' := hrA a' (by simp)
  refine ⟨hsA.trans ⟨by dsimp only; omega, hr₂, hrC₂⟩, by simp [hfp], ?_, fun env => ?_⟩
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    refine hfr fun e he => ?_
    simp only [vars, List.mem_map] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact Or.inr ⟨Nat.le_trans hsA.1 (hrange x hx).1, by rw [hn₂]; exact (hrange x hx).2⟩
  obtain ⟨NA, hrunA⟩ := hrunA env
  refine ⟨NA, fun fr s₀ hc hfree => ?_⟩
  obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc hfree
  have hok₁ := hfr₁.1.ok
  rw [hva] at hw₁
  obtain ⟨off, hoffw, htop⟩ := hblock fr env s₁.mem _ hok₁ hw₁
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hoffw
  obtain ⟨s₂, hrun₂, hm₂, hout₂, hmap₂⟩ := exec_loadWords prog a' (word 0) hpa (by simp [pureE_word]) k
    (fresh as.st k).1 hlsl hnd s₁ off 0 hoffw (by rfl) (by decide)
    (by have := hok₁.1; omega) hok₁.2 (fun loc hloc => ⟨pval_frame ctx st.next as.st.next s₁.loc loc
      (fun ls' hls' x hx => hloc x (fun hxl => by
        have := hctx ls' hls' x hx; have := (hrange x hxl).1; have := hsA.1; omega))
      (fun x _ hx2 => hloc x (fun hxl => by have := (hrange x hxl).1; omega)) a' hra, rfl⟩)
  refine ⟨s₂, RunsTo.append hrun₁ hrun₂, ⟨hm₂ ▸ hfr₁.1, hm₂ ▸ hfr₁.2.1, fun y hy =>
    (hout₂ y (fun hyl => by have := (hrange y hyl).1; have := hsA.1; omega)).trans (hfr₁.2.2 y hy)⟩, ?_⟩
  simp only [List.map_cons, List.map_nil]
  rw [hm₂]
  refine hQ fr env s₁.mem s₂.loc off hok₁ (by rw [← hoffw]; exact hw₁) htop ?_
  rw [vars_map_pval, hmap₂, Nat.zero_mul, Nat.add_zero]

/-- The product of two words which does not overflow (a factor zero, or both words) -/
theorem toNat_mul_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : a = 0 ∨ b < 2 ^ 64) (h : a * b < 2 ^ 64) :
    (UInt64.ofNat a * UInt64.ofNat b).toNat = a * b := by
  rcases hb with rfl | hb
  · simp
  · rw [UInt64.toNat_mul, UInt64.toNat_ofNat_of_lt' ha, UInt64.toNat_ofNat_of_lt' hb, Nat.mod_eq_of_lt h]

include hal in
/-- The writing back of a sub-slice from the element `lo` (`backFn` of a sub-slice, applied): a
fresh block, a copy of the array, then the slice from `lo`, as many elements as the array holds
from there (the count in the local `c`) -/
theorem exec_backSub (c o la llo : L.Var) (hco : c ≠ o) (so slen : L.Expr) (hpso : pureE so = true)
    (hpslen : pureE slen = true) (n k : Nat) (hn64 : n < 2 ^ 64) (hfit : n * k < 2 ^ 64) (s : L.St)
    (hok : ArenaOK s.mem) (hfree : n * k ≤ free s.mem) (offA lo offS len : Nat)
    (ha : s.loc la = UInt64.ofNat offA) (hl : s.loc llo = UInt64.ofNat lo) (hlon : lo ≤ n)
    (hso : pval s.loc so = UInt64.ofNat offS) (hslen : pval s.loc slen = UInt64.ofNat len) (hlen64 : len < 2 ^ 64)
    (hA : offA + n * k ≤ top s.mem) (hS : offS + len * k ≤ top s.mem)
    (hla : la ≠ o) (hllo : llo ≠ o) (hlloc : llo ≠ c)
    (hfr : ∀ loc : L.Locals, (∀ y, y ≠ o → y ≠ c → loc y = s.loc y) →
      pval loc so = pval s.loc so ∧ pval loc slen = pval s.loc slen) :
    ∃ s', RunsTo prog [.call [o] "__alloc" [word (n * k)], copyBlock (.var o) (.var la) (word (n * k)),
        .set c (.bin .sub (word n) (.var llo)), .ite (.cmp .ult slen (.var c)) (.set c slen) .skip,
        copyBlock (.bin .add (.var o) (.bin .mul (.var llo) (word k))) so (.bin .mul (.var c) (word k))]
        s .normal s' ∧
      s'.loc o = UInt64.ofNat (top s.mem) ∧ (∀ y, y ≠ o → y ≠ c → s'.loc y = s.loc y) ∧
      MemExt s.mem s'.mem ∧ top s'.mem = top s.mem + n * k ∧
      ∀ j, j < n → heapWords s'.mem (top s.mem + j * k) k =
        if lo ≤ j ∧ j < lo + min len (n - lo) then heapWords s.mem (offS + (j - lo) * k) k
        else heapWords s.mem (offA + j * k) k := by
  have hok1 := hok.1
  have hok2 := hok.2
  have hzk : ∀ a, a ≤ n → a = 0 ∨ k < 2 ^ 64 := fun a han => by
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · left; omega
    · right; exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left k hn0) hfit
  -- the allocation
  have hn : (pval s.loc (word (n * k))).toNat ≤ free s.mem := by
    rw [pval_word, UInt64.toNat_ofNat_of_lt' hfit]; exact hfree
  have hex₁ := exec_alloc prog hal 0 o (word (n * k)) rfl s hok hn
  set s₁ : L.St := { mem := s.mem.setG TOP (s.mem.glob TOP + pval s.loc (word (n * k))), loc := fun y => if y = o then s.mem.glob TOP else s.loc y } with hs₁
  have hext₁ : MemExt s.mem s₁.mem := MemExt.alloc s.mem hok _ hn
  have htop₁ : top s₁.mem = top s.mem + n * k := by
    rw [top_alloc s.mem hok _ hn, pval_word, UInt64.toNat_ofNat_of_lt' hfit]
  have hheap₁ : heap s₁.mem = heap s.mem := rfl
  have hloc₁ : ∀ y, y ≠ o → s₁.loc y = s.loc y := fun y hy => by simp only [hs₁, hy, ↓reduceIte]
  have ho₁ : s₁.loc o = UInt64.ofNat (top s.mem) := by simp only [hs₁, ↓reduceIte]; exact (ofNat_top _).symm
  have htopS : top s.mem < 2 ^ 64 := by omega
  have hfree' : top s.mem + n * k ≤ (heap s.mem).size := by unfold free at hfree; omega
  -- the copy of the array
  have hdst₁ : (pval s₁.loc (.var o)).toNat = top s.mem := by
    simp only [pval, ho₁]; exact UInt64.toNat_ofNat_of_lt' htopS
  have hsrc₁ : (pval s₁.loc (.var la)).toNat = offA := by
    simp only [pval, hloc₁ la hla, ha]
    exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hA) htopS)
  have hcnt₁ : (pval s₁.loc (word (n * k))).toNat = n * k := by
    rw [pval_word, UInt64.toNat_ofNat_of_lt' hfit]
  have hex₂ := exec_copy64 prog 0 (.var o) (.var la) (word (n * k)) rfl rfl rfl s₁
    (by rw [hdst₁, hsrc₁, hcnt₁]; exact ⟨hfree', Nat.le_trans hA hok1⟩)
  obtain ⟨hw₂, hwords₂, -⟩ := copy64_spec (n * k) s₁.mem (pval s₁.loc (.var o)) (pval s₁.loc (.var la))
    hok2 (by rw [hdst₁]; exact hfree') (by rw [hdst₁, hsrc₁]; omega)
  rw [hdst₁] at hw₂
  rw [hdst₁, hsrc₁] at hwords₂
  rw [hcnt₁] at hex₂
  set m₂ := s₁.mem.copy64 (L.TieredArray.t0 HEAP) (pval s₁.loc (.var o)) (L.TieredArray.t0 HEAP)
    (pval s₁.loc (.var la)) (n * k) with hm₂
  set s₂ : L.St := { mem := m₂, loc := s₁.loc } with hs₂
  have hsz₂ : (heap m₂).size = (heap s.mem).size := hw₂.size
  have htop₂ : top m₂ = top s.mem + n * k := by rw [hw₂.top_eq, htop₁]
  -- the count: the elements of the slice the array holds from `lo`
  have hlo64 : lo < 2 ^ 64 := by omega
  have hlo' : (UInt64.ofNat lo).toNat = lo := UInt64.toNat_ofNat_of_lt' hlo64
  have hn' : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' hn64
  have hnl' : (UInt64.ofNat (n - lo)).toNat = n - lo :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le n lo) hn64)
  have hc₃v : UInt64.ofNat n - UInt64.ofNat lo = UInt64.ofNat (n - lo) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hlo', hn']; exact hlon), hn', hlo', hnl']
  have hex₃ : (L.exec prog (0 + 1) (.set c (.bin .sub (word n) (.var llo)))).run s₂ =
      .ok (.normal, s₂.setLoc c (UInt64.ofNat (n - lo))) := by
    rw [exec_set_of prog 0 c (.bin .sub (word n) (.var llo)) s₂ _
      (evalE_bin_of _ _ _ s₂ _ _ (evalE_const _ s₂) (evalE_var llo s₂))]
    simp only [hs₂, hloc₁ llo hllo, hl, L.BinOp.eval, hc₃v]
  set s₃ := s₂.setLoc c (UInt64.ofNat (n - lo)) with hs₃
  have hloc₃ : ∀ y, y ≠ c → s₃.loc y = s₂.loc y := fun y hy => by simp only [hs₃, L.St.setLoc, hy, ↓reduceIte]
  have hfr₂ : ∀ y, y ≠ o → y ≠ c → s₃.loc y = s.loc y := fun y hy hyc => by
    rw [hloc₃ y hyc]; exact hloc₁ y hy
  have hslen₃ : pval s₃.loc slen = UInt64.ofNat len := by rw [(hfr s₃.loc hfr₂).2]; exact hslen
  set cnt := min len (n - lo) with hcnt
  have hcntn : cnt ≤ n - lo := Nat.min_le_right _ _
  have hcntl : cnt ≤ len := Nat.min_le_left _ _
  have hc₃ : s₃.loc c = UInt64.ofNat (n - lo) := by simp only [hs₃, L.St.setLoc, ↓reduceIte]
  have hb₄ : L.Cmp.eval .ult (pval s₃.loc slen) (s₃.loc c) = decide (len < n - lo) := by
    rw [hslen₃, hc₃]
    simp only [L.Cmp.eval]
    rw [decide_eq_decide, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' hlen64, hnl']
  set s₄ : L.St := s₃.setLoc c (UInt64.ofNat cnt) with hs₄
  have hex₄ : (L.exec prog (0 + 1) (.ite (.cmp .ult slen (.var c)) (.set c slen) .skip)).run s₃ =
      .ok (.normal, s₄) := by
    rw [exec_ite_of prog 0 (.cmp .ult slen (.var c)) (.set c slen) .skip s₃ _
      (evalC_cmp_of .ult slen (.var c) s₃ _ _ (evalE_pure slen hpslen s₃) (evalE_var c s₃)), hb₄]
    by_cases hlt : len < n - lo
    · simp only [hlt, decide_true, ↓reduceIte]
      rw [exec_set_of prog 0 c slen s₃ _ (evalE_pure slen hpslen s₃), hslen₃]
      simp only [hs₄, hcnt, Nat.min_eq_left (Nat.le_of_lt hlt)]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hc : cnt = n - lo := by rw [hcnt]; omega
      have hs₄₃ : s₄ = s₃ := by
        simp only [hs₄, hs₃, hc, L.St.setLoc]; congr 1; funext y; by_cases hy : y = c <;> simp [hy]
      rw [hs₄₃]; rfl
  have hloc₄ : ∀ y, y ≠ c → s₄.loc y = s₂.loc y := fun y hy => by
    simp only [hs₄, L.St.setLoc, hy, ↓reduceIte]; exact hloc₃ y hy
  have hfr₄ : ∀ y, y ≠ o → y ≠ c → s₄.loc y = s.loc y := fun y hy hyc => by
    rw [hloc₄ y hyc]; exact hloc₁ y hy
  have hso₄ : pval s₄.loc so = UInt64.ofNat offS := by rw [(hfr s₄.loc hfr₄).1]; exact hso
  have hc₄ : s₄.loc c = UInt64.ofNat cnt := by simp only [hs₄, L.St.setLoc, ↓reduceIte]
  have ho₄ : s₄.loc o = UInt64.ofNat (top s.mem) := by rw [hloc₄ o (Ne.symm hco)]; exact ho₁
  have hlo₄ : s₄.loc llo = UInt64.ofNat lo := by rw [hfr₄ llo hllo hlloc, hl]
  have hm₄ : s₄.mem = m₂ := rfl
  -- the copy of the slice
  have hlk : lo * k ≤ n * k := Nat.mul_le_mul_right _ hlon
  have hck : cnt * k ≤ (n - lo) * k := Nat.mul_le_mul_right _ hcntn
  have hck' : cnt * k ≤ len * k := Nat.mul_le_mul_right _ hcntl
  have hnlk : (n - lo) * k + lo * k = n * k := by rw [← Nat.add_mul, Nat.sub_add_cancel hlon]
  have hdst₄ : (pval s₄.loc (.bin .add (.var o) (.bin .mul (.var llo) (word k)))).toNat = top s.mem + lo * k := by
    simp only [pval, L.BinOp.eval, ho₄, hlo₄, pval_word]
    rw [UInt64.toNat_add, toNat_mul_ofNat lo k (by omega) (hzk lo hlon) (by omega),
      UInt64.toNat_ofNat_of_lt' htopS, Nat.mod_eq_of_lt (by omega)]
  have hsrc₄ : (pval s₄.loc so).toNat = offS := by
    rw [hso₄]; exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hS) htopS)
  have hcnt₄ : (pval s₄.loc (.bin .mul (.var c) (word k))).toNat = cnt * k := by
    simp only [pval, L.BinOp.eval, hc₄, pval_word]
    exact toNat_mul_ofNat cnt k (by omega) (hzk cnt (by omega)) (by omega)
  have hex₅ := exec_copy64 prog 0 (.bin .add (.var o) (.bin .mul (.var llo) (word k))) so
    (.bin .mul (.var c) (word k)) (by simp [pureE, pureE_word]) hpso (by simp [pureE, pureE_word]) s₄
    (by rw [hdst₄, hsrc₄, hcnt₄, hm₄, hsz₂]; omega)
  obtain ⟨hw₅, hwords₅, habove₅⟩ := copy64_spec (cnt * k) s₄.mem
    (pval s₄.loc (.bin .add (.var o) (.bin .mul (.var llo) (word k)))) (pval s₄.loc so)
    (by rw [hm₄, hsz₂]; exact hok2) (by rw [hdst₄, hm₄, hsz₂]; omega) (by rw [hdst₄, hsrc₄]; omega)
  rw [hdst₄] at hw₅ habove₅
  rw [hdst₄, hsrc₄] at hwords₅
  rw [hcnt₄] at hex₅
  set m₅ := s₄.mem.copy64 (L.TieredArray.t0 HEAP) (pval s₄.loc (.bin .add (.var o) (.bin .mul (.var llo) (word k))))
    (L.TieredArray.t0 HEAP) (pval s₄.loc so) (cnt * k) with hm₅
  refine ⟨{ s₄ with mem := m₅ }, ?_, ho₄, hfr₄, ?_, ?_, fun j hj => ?_⟩
  · refine RunsTo.cons ⟨2, hex₁⟩ (RunsTo.cons ⟨1, hex₂⟩ (RunsTo.cons ⟨1, hex₃⟩
      (RunsTo.cons ⟨1, hex₄⟩ (RunsTo.cons ⟨1, hex₅⟩ (RunsTo.nil _ _)))))
  · exact MemExt.of_writeAbove (MemExt.of_writeAbove hext₁ hw₂) (hw₅.mono (by omega))
  · show top m₅ = _
    rw [hw₅.top_eq, hm₄, htop₂]
  -- the words of the element `j`
  have hA₂ : ∀ i, i < n → heapWords m₂ (top s.mem + i * k) k = heapWords s.mem (offA + i * k) k :=
    heapWords_chunks (m := m₂) (m' := s.mem) hwords₂
  show heapWords m₅ (top s.mem + j * k) k = _
  by_cases hm : lo ≤ j ∧ j < lo + cnt
  · simp only [hm, and_self, ↓reduceIte]
    have hS₅ := heapWords_chunks (m := m₅) (m' := s₄.mem) (off := top s.mem + lo * k) (off' := offS)
      (n := cnt) (k := k) hwords₅ (j - lo) (by omega)
    rw [show top s.mem + lo * k + (j - lo) * k = top s.mem + j * k by
      rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' hm.1]] at hS₅
    rw [hS₅, hm₄]
    have h1 : (j - lo + 1) * k ≤ cnt * k := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at h1
    exact heapWords_writeAbove hw₂ (by omega)
  · simp only [hm, ↓reduceIte]
    rw [← hA₂ j hj]
    by_cases hlt : j < lo
    · have h1 : (j + 1) * k ≤ lo * k := Nat.mul_le_mul_right _ hlt
      rw [Nat.succ_mul] at h1
      rw [heapWords_writeAbove hw₅ (by omega)]
      rfl
    · have h1 : (lo + cnt) * k ≤ j * k := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at h1
      rw [heapWords_eq_iff]
      intro j' hj'
      rw [habove₅ _ (by omega)]
      rfl

include hW hal in
/-- A fresh block holding a copy of a container's block (at the offset `offv` held by the
context's local `la`, `cnt` elements of `k` words) with the element `idx` (held by the
local `li`) replaced by the values of a result: the allocation, the copy, the stores
(`copyBlock`, `storeWords`). The values are the offset of the fresh block, then the
`extra` values of the context (the length of a slice). -/
theorem ExprRes.copyStore {Γ : List (Ty N)} {st : St N} {ctx : Ctx} (hctx : CtxBelow ctx st.next)
    {va : Val N} {P : WRel W₀ R C Γ} (hP : P.Mono) (hA : ExprRes W₀ R C prog st ctx lv va P)
    (k : Nat) (hlenP : ∀ fr env m ws, P fr env m ws → ws.length = k)
    (la li : Nat) (hla : readsIn ctx st.next st.next (.var la)) (hli : readsIn ctx st.next st.next (.var li))
    (ce : L.Expr) (hce : pureE ce = true) (hcer : readsIn ctx st.next st.next ce)
    (extra : List L.Expr) (hpx : extra.all pureE = true) (hrx : ∀ e ∈ extra, readsIn ctx st.next st.next e)
    (cnt : Env N (W₀.instW R C).env Γ → Nat)
    (Rc : (Nat → Prop) → Env N (W₀.instW R C).env Γ → L.Mem → Nat → Nat → List L.Word → Prop)
    (hRc : ∀ fr env m m' idx offv we, MemExt m m' → Rc fr env m idx offv we → Rc fr env m' idx offv we)
    (hcont : ∀ fr env s, CtxRel (W₀.instW R C) st.resolve ctx lv fr env s → ∃ idx offv,
      pval s.loc ce = UInt64.ofNat (cnt env * k) ∧ s.loc la = UInt64.ofNat offv ∧ s.loc li = UInt64.ofNat idx ∧
      idx < cnt env ∧ idx < 2 ^ 64 ∧ cnt env * k < 2 ^ 64 ∧ offv + cnt env * k ≤ top s.mem ∧
      Rc fr env s.mem idx offv (extra.map (pval s.loc)))
    {sa : List L.Stmt} {o : Nat} {st₂ : St N} (halloc : allocTo va.st ce = (sa, o, st₂)) :
    ExprRes W₀ R C prog st ctx lv
      ⟨va.stmts ++ sa ++ [copyBlock (.var o) (.var la) ce] ++ storeWords (.var o) (.var li) k va.vals,
        .var o :: extra, st₂⟩
      (fun fr env m ws => ∃ off idx offv wsA we, ws = UInt64.ofNat off :: we ∧ off + cnt env * k ≤ top m ∧
        Rc fr env m idx offv we ∧ idx < cnt env ∧ P fr env m wsA ∧ heapWords m (off + idx * k) k = wsA ∧
        (∀ j, j < cnt env → j ≠ idx → heapWords m (off + j * k) k = heapWords m (offv + j * k) k) ∧
        ∀ a, fr a → a < off) := by
  obtain ⟨rfl, rfl, hn₂, hr₂, hrC₂⟩ := allocTo_eq halloc
  obtain ⟨hsA, hpA, hrA, hrunA⟩ := hA
  refine ⟨⟨by rw [hn₂]; exact Nat.le_succ_of_le hsA.1, hr₂.trans hsA.2.1, hrC₂.trans hsA.2.2⟩, ?_, ?_, ?_⟩
  · simp only [List.all_cons, hpx, Bool.and_true]; rfl
  · intro e' he'
    rcases List.mem_cons.mp he' with rfl | he'
    · exact Or.inr ⟨hsA.1, hn₂ ▸ Nat.lt_succ_self _⟩
    · exact readsIn_mono (Nat.le_refl _) (by rw [hn₂]; exact Nat.le_succ_of_le hsA.1) e' (hrx e' he')
  · intro env
    obtain ⟨NA, hrunA⟩ := hrunA env
    refine ⟨NA + cnt env * k, fun fr s₀ hc hfree => ?_⟩
    obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc (by omega)
    have hok₁ := hfr₁.1.ok
    have hfree₁ := hfr₁.free_le
    have hc₁ : CtxRel (W₀.instW R C) st.resolve ctx lv fr env s₁ := CtxRel_frame W₀ R C hW hctx hfr₁ hc
    obtain ⟨idx, offv, hcev, hla₁, hli₁, hidx, hidx', hfit, hsrc, hRc₁⟩ := hcont fr env s₁ hc₁
    have hn : (pval s₁.loc ce).toNat ≤ free s₁.mem := by
      rw [hcev, UInt64.toNat_ofNat_of_lt' hfit]; omega
    have hex := exec_alloc prog hal 0 va.st.next ce hce s₁ hok₁ hn
    set s₂ : L.St := { mem := s₁.mem.setG TOP (s₁.mem.glob TOP + pval s₁.loc ce), loc := fun y => if y = va.st.next then s₁.mem.glob TOP else s₁.loc y } with hs₂
    have hext₂ : MemExt s₁.mem s₂.mem := MemExt.alloc s₁.mem hok₁ _ hn
    have htop₂ : top s₂.mem = top s₁.mem + cnt env * k := by
      rw [top_alloc s₁.mem hok₁ _ hn, hcev, UInt64.toNat_ofNat_of_lt' hfit]
    have hsz₂ : (heap s₂.mem).size = (heap s₁.mem).size := rfl
    have hloc₂ : ∀ x, x < va.st.next → s₂.loc x = s₁.loc x := by
      intro x hx
      have hne : x ≠ va.st.next := by omega
      simp only [hs₂, hne, ↓reduceIte]
    have hvals : ∀ e ∈ va.vals, pval s₂.loc e = pval s₁.loc e := fun e he =>
      pval_of_frame (hctx.mono hsA.1) (Nat.le_refl _) hloc₂ e (hrA e he)
    have hpre : ∀ e, readsIn ctx st.next st.next e → pval s₂.loc e = pval s₁.loc e := fun e he =>
      pval_of_frame (hctx.mono hsA.1) hsA.1 hloc₂ e he
    have hla₂ : s₂.loc la = UInt64.ofNat offv := by rw [← hla₁]; exact hpre (.var la) hla
    have hli₂ : s₂.loc li = UInt64.ofNat idx := by rw [← hli₁]; exact hpre (.var li) hli
    have hce₂ : pval s₂.loc ce = UInt64.ofNat (cnt env * k) := by rw [← hcev]; exact hpre ce hcer
    have hlenv : va.vals.length = k := by have := hlenP fr env s₁.mem _ hw₁; simpa using this
    have hoff₂ : s₂.loc va.st.next = UInt64.ofNat (top s₁.mem) := by
      show (if va.st.next = va.st.next then s₁.mem.glob TOP else s₁.loc va.st.next) = _
      rw [if_pos rfl]; exact (ofNat_top _).symm
    obtain ⟨m₃, hrun₃, hw₃, hwords₃, hothers₃⟩ := exec_copyStore prog va.st.next la li (cnt env) k ce hce va.vals
      hpA hlenv s₂ (top s₁.mem) offv idx hce₂ hoff₂ hla₂ hli₂ hidx hidx' hfit hsrc
      (by rw [hsz₂]; have := hok₁.1; unfold free at hfree₁ hfree; omega) (by rw [hsz₂]; exact hok₁.2)
    have hext₃ : MemExt s₁.mem m₃ := MemExt.of_writeAbove hext₂ hw₃
    refine ⟨{ mem := m₃, loc := s₂.loc }, ?_, ?_, ?_⟩
    · rw [List.append_assoc (va.stmts ++ [L.Stmt.call [va.st.next] "__alloc" [ce]])]
      exact RunsTo.append (RunsTo.append hrun₁ (RunsTo.cons ⟨2, hex⟩ (RunsTo.nil _ _))) hrun₃
    · refine Frame.trans hfr₁ ⟨hext₃, ?_, fun x hx => hloc₂ x (by have := hsA.1; omega)⟩ (Nat.le_refl _)
      show top m₃ ≤ top s₁.mem + cnt env * k
      rw [hw₃.top_eq, htop₂]
    · refine ⟨top s₁.mem, idx, offv, va.vals.map (pval s₁.loc), extra.map (pval s₁.loc), ?_, ?_, hRc _ _ _ _ _ _ _ hext₃ hRc₁,
        hidx, hP fr env _ _ _ hext₃ hw₁, ?_, fun j hj hne => ?_, fun a ha => Nat.lt_of_lt_of_le (hc.below a ha) hfr₁.1.le_top⟩
      · show s₂.loc va.st.next :: extra.map (pval s₂.loc) = _
        rw [hoff₂, List.map_congr_left (fun e he => hpre e (hrx e he))]
      · show top s₁.mem + cnt env * k ≤ top m₃
        rw [hw₃.top_eq, htop₂]
      · rw [hwords₃, List.map_congr_left hvals]
      · rw [hothers₃ j hj hne]
        have : (j + 1) * k ≤ cnt env * k := Nat.mul_le_mul_right _ hj
        rw [Nat.succ_mul] at this
        exact (heapWords_writeAbove hw₃ (by omega)).symm

/-- The elements of a replicated environment, from the representation of the environment -/
theorem RepEnv_replicate (W : WEnv N) (m : L.Mem) (l : Layout) (τ : Ty N)
    (hlen : ∀ (x : τ.denote W.env) (w : List L.Word), Rep W m l τ x w → w.length = l.size) :
    ∀ (n : Nat) (xs : Env N W.env (List.replicate n τ)) (ws : List L.Word),
      RepEnv W m (List.replicate n l) (List.replicate n τ) xs ws →
      ws.length = n * l.size ∧
      ∀ (i : Nat) (hi : i < (Env.ofReplicate xs).length),
        Rep W m l τ (Env.ofReplicate xs)[i] ((ws.drop (i * l.size)).take l.size)
  | 0, .nil, ws, h => by
    simp only [List.replicate_zero, RepEnv] at h; subst h
    exact ⟨by simp, fun i hi => by simp [Env.ofReplicate] at hi⟩
  | n + 1, .cons x xs, ws, h => by
    simp only [List.replicate_succ, RepEnv] at h
    obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := h
    have hl₁ := hlen x w₁ h₁
    obtain ⟨hlen₂, hrest⟩ := RepEnv_replicate W m l τ hlen n xs w₂ h₂
    refine ⟨by simp only [List.length_append, hl₁, hlen₂, Nat.succ_mul]; omega, fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [Env.ofReplicate, List.getElem_cons_zero, Nat.zero_mul, List.drop_zero]
      rw [List.take_left' hl₁]; exact h₁
    | succ i =>
      simp only [Env.ofReplicate, List.getElem_cons_succ, Nat.succ_mul]
      rw [Nat.add_comm (i * l.size), ← List.drop_drop, List.drop_left' hl₁]
      exact hrest i (by simpa [Env.ofReplicate] using hi)

/-- The representation of an array, from its elements (the value at the type of its
descriptor, so that the index of the type computes) -/
theorem Rep_block_intro (W : WEnv N) (m : L.Mem) (le : Layout) (n : Nat) (τ : Ty N) (k : CArg)
    (a : (Ty.array τ k).denote W.env) (ws : List L.Word) (off : Nat) (hws : ws = [UInt64.ofNat off])
    (hlen : (Std.Array.val a).length = n) (hoff : off + n * le.size ≤ top m)
    (helems : ∀ (i : Nat) (hi : i < (Std.Array.val a).length),
      Rep W m le τ (Std.Array.val a)[i] (heapWords m (off + i * le.size) le.size)) :
    Rep W m (.block le n) (.array τ k) a ws := by
  rw [Rep_block]; exact ⟨off, hws, hlen, hoff, helems⟩

theorem layoutsAt_replicate (p : Ty N → E Layout) (τ : Ty N) (l : Layout) (h : layoutAt p τ = .ok l) :
    ∀ (n : Nat), layoutsAt p (List.replicate n τ) = .ok (List.replicate n l)
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, layoutsAt, Bind.bind, Except.bind, h, layoutsAt_replicate p τ l h n]; rfl

/-! ## The expression theorem

The compiled expressions of an expression of the IR hoist the statements of its
conditionals, calls, globals and container primitives; from any state whose locals
represent the environment, with enough free words in the arena, the statements run and
the expressions evaluate to the representation of the value of the expression
(`ExprRes`). The IR is typed at the environment of an instance (`WEnv.instW W₀ R C`), the
compiler resolving the type variables by the substitution of the instance; the callees
are assumed correct (`IExpr.callees`), the allocation routine is in the program
(`AllocOK`). -/

variable (hplat : System.Platform.numBits = 64)

/-- The length of the words at the layout of a (plain) type -/
theorem rep_len {st : St N} (hres : st.resolve = subst R C) {τ : Ty N} (hpl : τ.plain) {l : Layout}
    (hl : layout st.resolve τ = .ok l) {x : τ.denote (W₀.instW R C).env} {m : L.Mem} {ws : List L.Word}
    (h : Rep (W₀.instW R C) m l τ x ws) : ws.length = l.size :=
  Rep_length (k := maxDepth) (by rw [hres] at hl; exact hl) ((Rep_instW W₀ R C l τ hpl x m ws).mp h)

/-- The statement of the expression theorem, for the expressions of size at most `n` -/
def ExprP (n : Nat) : Prop :=
  ∀ (st : St N), st.resolve = subst R C → st.resolveC = substCArg C → ∀ (ctx : Ctx), CtxBelow ctx st.next →
    ∀ (lv : Nat → Prop) {Γ : List (Ty N)} {τ : Ty N} (e : IExpr N F G (W₀.instW R C).env Γ τ), (∀ i ∈ e.fvs, lv i) → sizeOf e ≤ n →
    e.std → e.callees W₀ R C prog → ∀ (v : Val N), expr st ctx e = .ok v →
    ∀ (l : Layout), layout st.resolve τ = .ok l →
    ExprRes W₀ R C prog st ctx lv v (Rel W₀ R C l τ (fun env => e.denote env))

def ExprsP (n : Nat) : Prop :=
  ∀ (st : St N), st.resolve = subst R C → st.resolveC = substCArg C → ∀ (ctx : Ctx), CtxBelow ctx st.next →
    ∀ (lv : Nat → Prop) {Γ : List (Ty N)} {tys : List (Ty N)} (es : IExprs N F G (W₀.instW R C).env Γ tys), (∀ i ∈ es.fvs, lv i) → sizeOf es ≤ n →
    es.std → es.callees W₀ R C prog → ∀ (v : Val N), exprs st ctx es = .ok v →
    ∀ (ls : List Layout), layoutsAt (layoutF (maxDepth - 1)) (substs R C tys) = .ok ls →
    ExprRes W₀ R C prog st ctx lv v (RelEnv W₀ R C ls tys (fun env => es.denote env))

def CondP (n : Nat) : Prop :=
  ∀ (st : St N), st.resolve = subst R C → st.resolveC = substCArg C → ∀ (ctx : Ctx), CtxBelow ctx st.next →
    ∀ (lv : Nat → Prop) {Γ : List (Ty N)} (c : ICond N F G (W₀.instW R C).env Γ), (∀ i ∈ c.fvs, lv i) → sizeOf c ≤ n →
    c.std → c.callees W₀ R C prog → ∀ (cnd : L.Cond) (st' : St N) (ss : List L.Stmt),
    cond st ctx c = .ok (cnd, st', ss) →
    CondRes W₀ R C prog st ctx lv cnd st' ss (fun env => @decide (c.denote env).prop (c.denote env).dec)

def CondWP (n : Nat) : Prop :=
  ∀ (st : St N), st.resolve = subst R C → st.resolveC = substCArg C → ∀ (ctx : Ctx), CtxBelow ctx st.next →
    ∀ (lv : Nat → Prop) {Γ : List (Ty N)} (c : ICond N F G (W₀.instW R C).env Γ), (∀ i ∈ c.fvs, lv i) → sizeOf c ≤ n →
    c.std → c.callees W₀ R C prog → ∀ (e : L.Expr) (st' : St N) (ss : List L.Stmt),
    condW st ctx c = .ok (e, st', ss) →
    ExprRes W₀ R C prog st ctx lv ⟨ss, [e], st'⟩
      (fun _ env _ ws => ws = [boolWord (@decide (c.denote env).prop (c.denote env).dec)])

/-- A word relation on a scalar, from the clause of the representation -/
theorem rel_scalar {Γ : List (Ty N)} (ty : ScalarTy) (val : Env N (W₀.instW R C).env Γ → ty.denote)
    (env : Env N (W₀.instW R C).env Γ) (m : L.Mem) (w : L.Word) :
    Rel W₀ R C .word (.scalar ty) val fr env m [w] ↔ w = scalarWord ty (val env) := by
  simp only [Rel]
  rw [RepF_iff_of_noread (fun m' a => fpW_word_not m' _ a) (fun m m' h => by rw [Rep_scalar] at h ⊢; exact h)]
  simp only [Rep_scalar, List.cons.injEq, and_true]

theorem rel_limbs {Γ : List (Ty N)} (ty : ScalarTy) (val : Env N (W₀.instW R C).env Γ → ty.denote)
    (env : Env N (W₀.instW R C).env Γ) (m : L.Mem) (ws : List L.Word) :
    Rel W₀ R C (.limbs 2) (.scalar ty) val fr env m ws ↔ ws = limbsOf 2 (scalarNat ty (val env)) := by
  simp only [Rel]
  rw [RepF_iff_of_noread (fun m' a => fpW_limbs_not m' 2 _ a) (fun m m' h => by rw [Rep_limbs] at h ⊢; exact h)]
  simp only [Rep_limbs]

theorem layout_wide (st : St N) (hres : st.resolve = subst R C) (ty : ScalarTy) (hw : wide ty = true) :
    layout st.resolve (.scalar ty) = .ok (.limbs 2) := by
  rw [layout_eq R C st hres]; exact layoutAt_scalar_wide _ _ (by simpa [wide] using hw)

theorem rel_bool {Γ : List (Ty N)} (val : Env N (W₀.instW R C).env Γ → Bool)
    (env : Env N (W₀.instW R C).env Γ) (m : L.Mem) (w : L.Word) :
    Rel W₀ R C .word .bool val fr env m [w] ↔ w = boolWord (val env) := by
  simp only [Rel]
  rw [RepF_iff_of_noread (fun m' a => fpW_word_not m' _ a) (fun m m' h => by rw [Rep_bool] at h ⊢; exact h)]
  simp only [Rep_bool, List.cons.injEq, and_true]

include hW in
/-- The relations of the theorem are stable under the extension of the memory -/
theorem relMono {Γ : List (Ty N)} (l : Layout) (τ : Ty N)
    (val : Env N (W₀.instW R C).env Γ → τ.denote (W₀.instW R C).env) : (Rel W₀ R C l τ val).Mono :=
  Rel.mono W₀ R C hW l τ val

set_option maxHeartbeats 1000000 in
include hplat hW hal in
theorem expr_correct_aux : ∀ (n : Nat),
    ExprP (F := F) (G := G) W₀ R C prog n ∧ ExprsP (F := F) (G := G) W₀ R C prog n ∧
      CondP (F := F) (G := G) W₀ R C prog n ∧ CondWP (F := F) (G := G) W₀ R C prog n
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro st _ _ ctx _ lv Γ τ e _ hn; cases e <;> simp at hn
    · intro st _ _ ctx _ lv Γ tys es _ hn; cases es <;> simp at hn
    · intro st _ _ ctx _ lv Γ c _ hn; cases c <;> simp at hn
    · intro st _ _ ctx _ lv Γ c _ hn; cases c <;> simp at hn
  | n + 1 => by
    obtain ⟨ihe, ihes, ihc, ihcw⟩ := expr_correct_aux n
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro st hres hresC ctx hctxb lv Γ τ e hlv hsz hstd hcal v h l hl
      cases e with
      | var x =>
          cases hls : ctx[x.toNat]? with
          | none => simp only [expr, lookup, hls, Bind.bind, Except.bind] at h; cases h
          | some ls =>
            simp only [expr, lookup, hls, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
            cases h
            refine ExprRes.pure W₀ R C prog st ctx _ (by simp [vars, List.all_map, pureE])
              (readsIn_vars ls (List.mem_of_getElem? hls)) ?_
            intro fr env s hctx
            obtain ⟨ls', hls', hw⟩ := hctx.repF x (hlv _ (by simp [IExpr.fvs])) hl
            rw [hls] at hls'
            cases hls'
            rw [vars_map_pval]
            simp only [Rel, IExpr.denote]
            exact hw
      | uscalarLit ty n hn =>
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · rename_i hw
            simp only [Pure.pure, Except.pure] at h
            cases h
            rw [layout_wide R C st hres _ hw] at hl
            cases hl
            refine ExprRes.pure W₀ R C prog st ctx _ (List.all_eq_true.mpr (litL_closed closed_pure 2 n))
              (litL_closed (closed_reads _ _ _) 2 n) ?_
            intro fr env s _
            rw [rel_limbs, pval_litL]
            simp only [IExpr.denote]
            exact (limbs_uLit ty hw n hn).symm
          · split at h
            · cases h
            · rename_i hc
              simp only [Pure.pure, Except.pure] at h
              cases h
              have hb := check64_ok _ hc
              rw [layout_eq R C st hres] at hl
              obtain ⟨rfl, _⟩ := layoutAt_scalar _ _ _ hl hb
              refine ExprRes.pure W₀ R C prog st ctx _ rfl (readsIn_word_mem _ _ _ _) ?_
              intro fr env s _
              simp only [List.map]
              rw [rel_scalar]
              simp only [pval_word, IExpr.denote, scalarWord_uscalarLit hplat ty hb n hn]
      | iscalarLit ty n hn =>
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · rename_i hw
            simp only [Pure.pure, Except.pure] at h
            cases h
            rw [layout_wide R C st hres _ hw] at hl
            cases hl
            refine ExprRes.pure W₀ R C prog st ctx _ (List.all_eq_true.mpr (litL_closed closed_pure 2 _))
              (litL_closed (closed_reads _ _ _) 2 _) ?_
            intro fr env s _
            rw [rel_limbs, pval_litL]
            simp only [IExpr.denote]
            exact (limbs_iLit ty hw n hn).symm
          · split at h
            · cases h
            · rename_i hc
              simp only [Pure.pure, Except.pure] at h
              cases h
              have hb := check64_ok _ hc
              rw [layout_eq R C st hres] at hl
              obtain ⟨rfl, _⟩ := layoutAt_scalar _ _ _ hl hb
              refine ExprRes.pure W₀ R C prog st ctx _ rfl (readsIn_word_mem _ _ _ _) ?_
              intro fr env s _
              simp only [List.map]
              rw [rel_scalar]
              simp only [pval_word, IExpr.denote, scalarWord_iscalarLit hplat ty hb n hn]
      | boolLit b =>
          simp only [expr, Pure.pure, Except.pure] at h
          cases h
          rw [layout_eq R C st hres] at hl
          obtain rfl := layoutAt_bool _ _ hl
          refine ExprRes.pure W₀ R C prog st ctx _ rfl (readsIn_word_mem _ _ _ _) ?_
          intro fr env s _
          simp only [List.map]
          rw [rel_bool]
          cases b <;> simp [IExpr.denote, pval, word, boolWord]
      | unitLit =>
          simp only [expr, Pure.pure, Except.pure] at h
          cases h
          rw [layout_eq R C st hres] at hl
          obtain rfl := layoutAt_unit _ _ hl
          refine ExprRes.pure W₀ R C prog st ctx _ rfl (readsIn_word_mem _ _ _ _) ?_
          intro fr env s _
          refine RepF.noread (fun m' a => fpW_word_not m' _ a) (fun m' => ?_)
          simp only [List.map, Rep_unit]; rfl
      | scalarBitop op ty a b =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · rename_i hw
            split at h
            · cases h
            · rename_i va hva
              have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstd.1 hcal.1 va hva (.limbs 2)
                (layout_wide R C st hres ty hw)
              split at h
              · cases h
              · rename_i vb hvb
                have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                  (by simp at hsz; omega) hstd.2 hcal.2 vb hvb (.limbs 2) (layout_wide R C va.st (hA.1.res hres) ty hw)
                simp only [Pure.pure, Except.pure] at h
                cases h
                rw [layout_wide R C st hres ty hw] at hl
                cases hl
                refine ExprRes.seq2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
                · intro hpa hpb
                  exact List.all_eq_true.mpr (bitopL_closed closed_pure op _ _ (List.all_eq_true.mp hpa) (List.all_eq_true.mp hpb))
                · intro hra hrb
                  exact bitopL_closed (closed_reads _ _ _) op _ _ hra hrb
                · intro fr env m loc hwa hwb
                  rw [rel_limbs] at hwa hwb ⊢
                  rw [limbs_bitopL hplat op ty hw _ _ loc _ _ hwa hwb]
                  simp only [IExpr.denote]
          · split at h
            · cases h
            · rename_i hc
              have hb := check64_ok _ hc
              split at h
              · cases h
              · rename_i va hva
                have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstd.1 hcal.1 va hva .word
                  (by rw [layout_eq R C st hres]; exact layoutAt_scalar_ok _ _ hb)
                split at h
                · cases h
                · rename_i vb hvb
                  have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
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
                    obtain ⟨rfl, _⟩ := layoutAt_scalar _ _ _ hl hb
                    refine ExprRes.seq2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
                    · rw [ha', hb']; intro hpa hpb
                      simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                      have hbin : pureE (.bin (bitop op) a' b') = true := by simp [pureE, hpa, hpb]
                      unfold bitopE
                      split
                      · simp [hbin]
                      · simp [pureE_norm ty _ hbin]
                    · rw [ha', hb']; intro hra hrb
                      have hbin := readsIn_bin (bitop op) _ _ (hra _ (List.mem_singleton_self _))
                        (hrb _ (List.mem_singleton_self _))
                      unfold bitopE
                      split
                      · exact mem_single hbin
                      · exact mem_single (readsIn_norm ty _ hbin)
                    · rw [ha', hb']; intro fr env m loc hwa hwb
                      simp only [List.map] at hwa hwb ⊢
                      rw [rel_scalar] at hwa hwb; rw [rel_scalar]
                      unfold bitopE
                      split
                      · rename_i hop
                        simp only [pval, hwa, hwb, IExpr.denote, scalarWord_bitop hplat op hop ty hb]
                      · rename_i hop
                        simp only [pval_norm, pval, hwa, hwb, IExpr.denote,
                          scalarWord_wrap hplat op (by simpa using hop) ty hb]
      | bitNot ty a =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · rename_i hw
            split at h
            · cases h
            · rename_i va hva
              have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstd hcal va hva (.limbs 2)
                (layout_wide R C st hres ty hw)
              simp only [Pure.pure, Except.pure] at h
              cases h
              rw [layout_wide R C st hres ty hw] at hl
              cases hl
              refine ExprRes.map W₀ R C prog hA _ ?_ ?_ ?_
              · intro hpa; exact List.all_eq_true.mpr (notL_closed closed_pure _ (List.all_eq_true.mp hpa))
              · intro hra; exact notL_closed (closed_reads _ _ _) _ hra
              · intro fr env m loc hwa
                rw [rel_limbs] at hwa ⊢
                rw [pval_notL, hwa, limbs_bitNot ty hw]
                simp only [IExpr.denote]
          · split at h
            · cases h
            · rename_i hc
              have hb := check64_ok _ hc
              split at h
              · cases h
              · rename_i va hva
                have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstd hcal va hva .word
                  (by rw [layout_eq R C st hres]; exact layoutAt_scalar_ok _ _ hb)
                split at h
                · cases h
                · rename_i r hr
                  obtain ⟨a', st', ss⟩ := r
                  obtain ⟨ha', rfl, rfl⟩ := one_ok va a' st' ss hr
                  simp only [Pure.pure, Except.pure] at h
                  cases h
                  rw [layout_eq R C st hres] at hl
                  obtain ⟨rfl, _⟩ := layoutAt_scalar _ _ _ hl hb
                  refine ExprRes.map W₀ R C prog hA _ ?_ ?_ ?_
                  · rw [ha']; intro hpa
                    simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa
                    simp [pureE, hpa, pureE_word]
                  · rw [ha']; intro hra
                    exact mem_single (readsIn_bin _ _ _ (hra _ (List.mem_singleton_self _)) (readsIn_word ..))
                  · rw [ha']; intro fr env m loc hwa
                    simp only [List.map] at hwa ⊢
                    rw [rel_scalar] at hwa; rw [rel_scalar]
                    simp only [pval, hwa, pval_word, IExpr.denote, scalarWord_bitNot hplat ty hb]
                    rfl
      | cast src tgt a =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · rename_i hws
            split at h
            · cases h
            · rename_i va hva
              have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstd hcal va hva (.limbs 2)
                (layout_wide R C st hres src hws)
              split at h
              · rename_i hwt
                simp only [Pure.pure, Except.pure] at h
                cases h
                rw [layout_wide R C st hres tgt hwt] at hl
                cases hl
                refine ExprRes.congr W₀ R C prog hA ?_
                intro fr env m loc hwa
                rw [rel_limbs] at hwa ⊢
                simp only [IExpr.denote]
                rw [hwa, limbs_cast_ww src tgt hws hwt]
              · rename_i hwt
                split at h
                · cases h
                · rename_i hct
                  have hbt := check64_ok _ hct
                  split at h
                  · rename_i a₀ rest hvals
                    simp only [Pure.pure, Except.pure] at h
                    cases h
                    rw [layout_eq R C st hres] at hl
                    obtain ⟨rfl, _⟩ := layoutAt_scalar _ _ _ hl hbt
                    refine ExprRes.map W₀ R C prog hA _ ?_ ?_ ?_
                    · rw [hvals]; intro hpa
                      simp only [List.all_cons, Bool.and_eq_true] at hpa
                      simp [pureE_norm _ _ hpa.1]
                    · rw [hvals]; intro hra
                      exact mem_single (readsIn_norm _ _ (hra _ List.mem_cons_self))
                    · rw [hvals]; intro fr env m loc hwa
                      rw [rel_limbs] at hwa
                      simp only [List.map] at hwa ⊢
                      rw [rel_scalar, pval_norm]
                      have h0 : pval loc a₀ = UInt64.ofNat (scalarNat src (a.denote env)) := by
                        have := congrArg (fun l => l.headD 0) hwa
                        simpa [limbsOf] using this
                      rw [h0]
                      simp only [IExpr.denote]
                      exact (word_cast_wn hplat src tgt hws hbt _).symm
                  · cases h
          · split at h
            · rename_i hwt
              split at h
              · cases h
              · rename_i hcs
                have hbs := check64_ok _ hcs
                split at h
                · cases h
                · rename_i va hva
                  split at h
                  · cases h
                  · rename_i r hr
                    obtain ⟨a', st', ss⟩ := r
                    obtain ⟨ha', rfl, rfl⟩ := one_ok va a' st' ss hr
                    simp only [Pure.pure, Except.pure] at h
                    cases h
                    have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstd hcal va hva .word
                      (by rw [layout_eq R C st hres]; exact layoutAt_scalar_ok _ _ hbs)
                    rw [layout_wide R C st hres tgt hwt] at hl
                    cases hl
                    refine ExprRes.map W₀ R C prog hA _ ?_ ?_ ?_
                    · rw [ha']; intro hpa
                      simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa
                      exact List.all_eq_true.mpr (extL_closed closed_pure _ _ hpa)
                    · rw [ha']; intro hra
                      exact extL_closed (closed_reads _ _ _) _ _ (hra _ (List.mem_singleton_self _))
                    · rw [ha']; intro fr env m loc hwa
                      simp only [List.map] at hwa
                      rw [rel_scalar] at hwa
                      rw [rel_limbs, pval_extL, hwa]
                      simp only [IExpr.denote]
                      rw [limbs_cast_nw hplat src tgt hbs hwt]
            · split at h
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
                    have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstd hcal va hva .word
                      (by rw [layout_eq R C st hres]; exact layoutAt_scalar_ok _ _ hbs)
                    split at h
                    · cases h
                    · rename_i r hr
                      obtain ⟨a', st', ss⟩ := r
                      obtain ⟨ha', rfl, rfl⟩ := one_ok va a' st' ss hr
                      simp only [Pure.pure, Except.pure] at h
                      cases h
                      rw [layout_eq R C st hres] at hl
                      obtain ⟨rfl, _⟩ := layoutAt_scalar _ _ _ hl hbt
                      refine ExprRes.map W₀ R C prog hA _ ?_ ?_ ?_
                      · rw [ha']; intro hpa
                        simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa
                        simp [pureE_norm _ _ hpa]
                      · rw [ha']; intro hra
                        exact mem_single (readsIn_norm _ _ (hra _ (List.mem_singleton_self _)))
                      · rw [ha']; intro fr env m loc hwa
                        simp only [List.map] at hwa ⊢
                        rw [rel_scalar] at hwa; rw [rel_scalar]
                        simp only [pval_norm, hwa, IExpr.denote, scalarWord_cast hplat src tgt hbs hbt]
      | castFromBool tgt a =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · rename_i hwt
            split at h
            · cases h
            · rename_i va hva
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨b', st', ss⟩ := r
                obtain ⟨hb', rfl, rfl⟩ := one_ok va b' st' ss hr
                simp only [Pure.pure, Except.pure] at h
                cases h
                have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstd hcal va hva .word
                  (by rw [layout_eq R C st hres]; rfl)
                rw [layout_wide R C st hres tgt hwt] at hl
                cases hl
                refine ExprRes.map W₀ R C prog hA _ ?_ ?_ ?_
                · rw [hb']; intro hpa
                  simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa
                  exact List.all_eq_true.mpr (extL_closed closed_pure _ _ hpa)
                · rw [hb']; intro hra
                  exact extL_closed (closed_reads _ _ _) _ _ (hra _ (List.mem_singleton_self _))
                · rw [hb']; intro fr env m loc hwa
                  simp only [List.map] at hwa
                  rw [rel_bool] at hwa
                  rw [rel_limbs, pval_extL, hwa]
                  simp only [IExpr.denote]
                  rw [limbs_castFromBool tgt hwt]
                  rfl
          · split at h
            · cases h
            · rename_i hct
              have hbt := check64_ok _ hct
              have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstd hcal v h .word
                (by rw [layout_eq R C st hres]; rfl)
              rw [layout_eq R C st hres] at hl
              obtain ⟨rfl, _⟩ := layoutAt_scalar _ _ _ hl hbt
              refine ExprRes.congr W₀ R C prog hA ?_
              intro fr env m loc hwa
              have hlen := rep_len W₀ R C (hA.1.res hres) rfl (by rw [hA.1.2.1, layout_eq R C st hres]; rfl) hwa.1
              obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hlen
              rw [hw] at hwa ⊢
              rw [rel_bool] at hwa; rw [rel_scalar]
              simp only [hwa, IExpr.denote, scalarWord_castFromBool hplat tgt hbt]
      | boolBinop op a b =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i va hva
            have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstd.1 hcal.1 va hva .word
              (by rw [layout_eq R C st hres]; rfl)
            split at h
            · cases h
            · rename_i vb hvb
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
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
                refine ExprRes.seq2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
                · rw [ha', hb']; intro hpa hpb
                  simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                  simp [pureE, hpa, hpb]
                · rw [ha', hb']; intro hra hrb
                  exact mem_single (readsIn_bin _ _ _ (hra _ (List.mem_singleton_self _)) (hrb _ (List.mem_singleton_self _)))
                · rw [ha', hb']; intro fr env m loc hwa hwb
                  simp only [List.map] at hwa hwb ⊢
                  rw [rel_bool] at hwa hwb; rw [rel_bool]
                  simp only [pval, hwa, hwb, IExpr.denote]
                  cases op <;> simp only [BoolBinop.denote, boolop, L.BinOp.eval, boolWord_and, boolWord_or,
                    boolWord_xor]
      | boolNot a =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i va hva
            have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstd hcal va hva .word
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
              · rw [ha']; intro fr env m loc hwa
                simp only [List.map] at hwa ⊢
                rw [rel_bool] at hwa; rw [rel_bool]
                simp only [pval, hwa, pval_word, IExpr.denote, L.BinOp.eval, decide_not, boolWord_not]
                rfl
      | bne a b =>
          rename_i α inst
          simp only [IExpr.callees] at hcal
          obtain ⟨hcmp, hbeq, hstda, hstdb⟩ := hstd
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · rename_i hwd
            obtain ⟨ty, rfl, hw, -⟩ := cmpWide_ty R C st hres α hcmp hwd
            split at h
            · cases h
            · rename_i va hva
              have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva (.limbs 2)
                (layout_wide R C st hres ty hw)
              split at h
              · cases h
              · rename_i vb hvb
                have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                  (by simp at hsz; omega) hstdb hcal.2 vb hvb (.limbs 2) (layout_wide R C va.st (hA.1.res hres) ty hw)
                simp only [Pure.pure, Except.pure] at h
                cases h
                rw [layout_eq R C st hres] at hl
                obtain rfl := layoutAt_bool _ _ hl
                refine ExprRes.seq2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
                · intro hpa hpb
                  simp only [List.all_cons, List.all_nil, Bool.and_true]
                  exact cmpWideW_closed closed_pure _ _ _ _ (List.all_eq_true.mp hpa) (List.all_eq_true.mp hpb)
                · intro hra hrb
                  exact mem_single (cmpWideW_closed (closed_reads _ _ _) _ _ _ _ hra hrb)
                · intro fr env m loc hwa hwb
                  rw [rel_limbs] at hwa hwb
                  simp only [List.map]
                  rw [rel_bool, cmpWideW_ne]
                  have hlen : va.vals.length = vb.vals.length := by
                    have h1 := congrArg List.length hwa; have h2 := congrArg List.length hwb
                    simp only [List.length_map, limbsOf_length] at h1 h2; omega
                  have he : eqB (va.vals.map (pval loc)) (vb.vals.map (pval loc)) =
                      @BEq.beq _ inst (a.denote env) (b.denote env) := by
                    rw [hwa, hwb]; exact Bool.eq_iff_iff.mpr ((wide_eq ty hw _ _).trans (hbeq _ _).symm)
                  simp only [pval, L.BinOp.eval, pval_word]
                  rw [pval_eqW loc _ _ hlen, he]
                  simp only [IExpr.denote]
                  exact (boolWord_not _).symm
          · split at h
            · cases h
            · rename_i sg hsg
              have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
              split at h
              · cases h
              · rename_i va hva
                have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
                split at h
                · cases h
                · rename_i vb hvb
                  have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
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
                    refine ExprRes.seq2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
                    · rw [ha', hb']; intro hpa hpb
                      simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                      simp [pureE, hpa, hpb]
                    · rw [ha', hb']; intro hra hrb
                      exact mem_single (readsIn_cmpw _ _ _ (hra _ (List.mem_singleton_self _)) (hrb _ (List.mem_singleton_self _)))
                    · rw [ha', hb']; intro fr env m loc hwa hwb
                      simp only [List.map] at hwa hwb ⊢
                      rw [rel_bool]
                      simp only [pval, IExpr.denote]
                      exact bne_words hplat W₀ R C st hres α hcmp inst hbeq sg hsg (a.denote env) (b.denote env)
                        (pval loc a') (pval loc b') m hwa.1 hwb.1
      | decide c =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i r hr
            obtain ⟨e', st', ss⟩ := r
            have hC := ihcw st hres hresC ctx hctxb lv c (by fvs_sub) (by simp at hsz; omega) hstd hcal e' st' ss hr
            simp only [Pure.pure, Except.pure] at h
            cases h
            rw [layout_eq R C st hres] at hl
            obtain rfl := layoutAt_bool _ _ hl
            refine ExprRes.congr W₀ R C prog hC ?_
            intro fr env m loc hw
            simp only [List.map] at hw ⊢
            rw [hw, rel_bool]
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
            have hC := ihc st hres hresC ctx hctxb lv c (by fvs_sub) (by simp at hsz; omega) hstdc hcalc cnd st₁ ss hr
            split at h
            · cases h
            rename_i hpl'
            have hpl : τ.plain := by simpa using hpl'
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
              have hT := ihe st₂ (hst₂'.res hres) (hst₂'.resC hresC) ctx (hctxb.mono hst₂'.1) lv t (by fvs_sub)
                (by simp at hsz; omega) hstdt hcalt vt hvt l (by rw [hst₂'.2.1]; exact hl)
              split at h
              · cases h
              · rename_i ve hve
                have hst₃ := hst₂'.trans hT.1
                have hE := ihe vt.st (hst₃.res hres) (hst₃.resC hresC) ctx (hctxb.mono hst₃.1) lv e (by fvs_sub)
                  (by simp at hsz; omega) hstde hcale ve hve l (by rw [hst₃.2.1]; exact hl)
                cases h
                refine ExprRes.congr W₀ R C prog (ExprRes.ite W₀ R C prog hW hctxb hC hf
                  (fun _ env m ws => ⟨fun hw => rep_len W₀ R C hres hpl hl hw.1, fun hw => rep_len W₀ R C hres hpl hl hw.1⟩)
                  hT hE) ?_
                intro fr env m loc hw
                simp only [Rel, IExpr.denote] at hw ⊢
                by_cases hp : (c.denote env).prop
                · rw [@decide_eq_true _ (c.denote env).dec hp] at hw
                  simp only [↓reduceIte] at hw
                  rw [@if_pos _ (c.denote env).dec hp]; exact hw
                · rw [@decide_eq_false _ (c.denote env).dec hp] at hw
                  simp only [Bool.false_eq_true, ↓reduceIte] at hw
                  rw [@if_neg _ (c.denote env).dec hp]; exact hw
      | tuple es =>
          rename_i tys
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          have hl₀ := hl
          rw [layout_eq R C st hres] at hl
          simp only [subst] at hl
          obtain ⟨ls, rfl, hls⟩ := layoutAt_tuple _ _ _ hl
          have hA := ihes st hres hresC ctx hctxb lv es (by fvs_sub) (by simp at hsz; omega) hstd hcal v (by simpa [expr] using h) ls hls
          refine ExprRes.congrOK W₀ R C prog hA ?_
          intro fr env m loc hok hw
          simp only [Rel, RelEnv, IExpr.denote] at hw ⊢
          refine RepF.of_rep W₀ R C hres hl₀ hok ?_ fun hpl a ha => ?_
          · rw [Rep_tuple]
            exact (RepTuple_toTuple _ _ ls _ _ _ (by rw [layoutsAt_length _ _ _ hls, substs_eq_map, List.length_map])).mpr
              hw.toRepEnv
          · rw [fpW_tuple]
            exact RepEnvF.avoid W₀ R C hw (by simpa [Ty.plain, Ty.plainB] using hpl) hls a ha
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
              obtain ⟨hpt, hlay⟩ := adtLayout_ok _ _ _ _ _ _ hadt
              rw [hlay] at hl
              simp only [Except.ok.injEq] at hl
              subst hl
              have hl₀ := hlay
              rw [layout_eq R C st hres] at hlay
              simp only [subst] at hlay
              have hvlenT := layoutAt_adt_len _ _ _ _ _ _ hlay
              rcases layoutAt_adt _ _ _ _ _ hlay with ⟨_, _, _, _, _, _, he⟩ | ⟨_, _, _, _, _, _, he⟩ |
                ⟨hv, hrep, hpf, -, vs, he, hvs⟩
              · cases he
              · cases he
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
                      fields[k].plain ∧ st.resolve fields[k] = subst (substs R C targs) (cargs.map (substCArg C)) (T.variants.getD vi [])[k] := by
                    intro k hk1 hk2
                    have := hk k hk1 (by simp only [fieldsOf, List.length_map]; exact hk2)
                    simpa [fieldsOf] using this
                  have hvsk : mapE (fun φ => layoutF (maxDepth - 1) (subst (substs R C targs) (cargs.map (substCArg C)) φ))
                      (T.variants.getD vi []) = .ok vs[vi] := by
                    rw [List.getD_eq_getElem _ _ hvi']
                    exact mapE_ok_getElem _ _ _ hvs vi hvi' hvi''
                  have hpΔ : Tys.plainB (T.variants.getD vi []) = true :=
                    List.all_eq_true.mp hpf _ (getD_mem_of_lt _ _ vi hvi')
                  have hA := ihes st hres hresC ctx hctxb lv args (by fvs_sub) (by simp at hsz; omega) hstd hcal as has vs[vi]
                    (layoutsAt_of_checked R C hres targs cargs fields _ _ hlen (fun k h1 h2 => (hk' k h1 h2).2) hvsk)
                  have hlsk := layoutsAt_of_checked R C hres targs cargs fields _ _ hlen (fun k h1 h2 => (hk' k h1 h2).2) hvsk
                  have hplf : Tys.plainB fields = true :=
                    plainB_of_getElem _ fun j hj => (hk' j hj (by rw [← hlen]; exact hj)).1
                  refine ExprRes.mapOK W₀ R C prog hA _ (ctorVals_pure _ _ _ _) (readsIn_ctorVals _ _ _ _) ?_
                  intro fr env m loc hok hwa
                  rw [ctorVals_map]
                  simp only [Rel, RelEnv, IExpr.denote] at hwa ⊢
                  refine RepF.of_rep W₀ R C hres hl₀ hok ?_ fun hpl a ha hf => ?_
                  swap
                  · -- the fields of the variant avoid the frame
                    rw [fpW_adt_words m _ vs vi hvi'' (by omega) (fun ht => by simp at ht; omega) _
                      (by rw [List.getD_eq_getElem _ _ hvi'']; exact hwa.length W₀ R C hplf hlsk)] at hf
                    rw [List.getD_eq_getElem _ _ hvi''] at hf
                    exact hwa.avoid W₀ R C hplf hlsk a ha hf
                  have hwa := hwa.toRepEnv
                  rw [Rep_adt]
                  have hmem := List.sizeOf_lt_of_mem (List.getElem_mem hvi'')
                  refine ⟨vi, hvi', (hf ▸ (args.denote env).toHList :
                      HList (TypeNames.fieldTys T vi (Ty.argEnv (W₀.instW R C).env targs cargs))),
                    as.vals.map (pval loc), Canon_ctor T vi _ hvi' _, ?_, ?_⟩
                  · rw [List.getD_eq_getElem _ _ hvi'']
                    exact (RepFields_ctor W₀ R C hres targs cargs hpt _ vs[vi] fields _ hlen hk' hpΔ
                      (fun l' t m' y ws' hl' => by
                        have hlt : sizeOf l' < sizeOf vs := by omega
                        simp only [hlt, ↓reduceDIte]) (args.denote env) _ (eqRec_heq _ _).symm m _).mpr hwa
                  · rfl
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
              obtain ⟨hpt, hlay⟩ := adtLayout_ok _ _ _ _ _ _ hadt
              have hlay' := hlay
              rw [layout_eq R C st hres] at hlay'
              simp only [subst] at hlay'
              rcases layoutAt_adt _ _ _ _ _ hlay' with ⟨_, _, _, _, _, _, he⟩ | ⟨_, _, _, _, _, _, he⟩ |
                ⟨hv, hrep, hpf, -, vs', he, hvs⟩
              · cases he
              · cases he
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
                    obtain ⟨hτp, hchk'⟩ := checkTy_ok st _ _ hchk
                    simp only [fieldsOf, List.getD_eq_getElem _ _ (by simpa using hΔ' : f < ((T.variants.getD 0 []).map _).length),
                      List.getElem_map] at hchk'
                    have hlf : layoutF (maxDepth - 1) (subst (substs R C targs) (cargs.map (substCArg C)) (T.variants.getD 0 [])[f]) = .ok vs₀[f] :=
                      mapE_ok_getElem _ _ _ hvs₀ f hΔ' hf'
                    have hl₀ := hl
                    have hl' : l = vs₀[f] := by
                      rw [hres] at hchk'
                      rw [layout_eq R C st hres, hchk', show layoutAt (layoutF (maxDepth - 1)) _ = .ok vs₀[f] from layoutF_mono _ _ _ hlf] at hl
                      simp only [Except.ok.injEq] at hl; exact hl.symm
                    subst hl'
                    have hpΔ : Tys.plainB (T.variants.getD 0 []) = true :=
                      List.all_eq_true.mp hpf _ (getD_mem_of_lt _ _ 0 (by omega))
                    have hE := ihe st hres hresC ctx hctxb lv e (by fvs_sub) (by simp at hsz; omega) hstd hcal ve hve _ hlay
                    have htag : decide (T.variants.length > 1) = false := by simp [h1]
                    refine ExprRes.mapOK W₀ R C prog hE _ ?_ ?_ ?_
                    · intro hpe
                      exact List.all_eq_true.mpr (fun e' he' => List.all_eq_true.mp hpe e'
                        (List.mem_of_mem_drop (List.mem_of_mem_take he')))
                    · intro hre e' he'
                      exact hre e' (List.mem_of_mem_drop (List.mem_of_mem_take he'))
                    intro fr env m loc hok hwe
                    rw [List.map_take, List.map_drop]
                    simp only [Rel, IExpr.denote] at hwe ⊢
                    refine RepF.of_rep W₀ R C hres hl₀ hok ?_ fun hpl a ha hf => ?_
                    swap
                    · -- the field is within the structure
                      refine (hwe.2 (by simpa [Ty.plain, Ty.plainB] using hpt)).2 a ha ?_
                      rw [htag, fpW_struct]
                      refine fpWs_get m vs₀ _ f hf' a ?_
                      simpa [variantOffset, htag, List.getD_eq_getElem _ _ (by simpa using hf' :
                        f < (vs₀.map Layout.size).length), ← List.map_take, ← Layout.sizes_eq,
                        List.getElem?_eq_getElem hf'] using hf
                    have hwe := hwe.1
                    rw [Rep_adt] at hwe
                    obtain ⟨v, hv, fs, wf, hc, hfs, hws⟩ := hwe
                    have hv0 : v = 0 := by omega
                    subst hv0
                    simp only [List.take_zero, Layout.sizess, zeros, List.replicate_zero, List.nil_append,
                      List.drop_succ_cons, List.drop_zero, List.append_nil, htag, Bool.false_eq_true, ↓reduceIte,
                      List.getD_cons_zero] at hws
                    rw [hws]
                    simp only [variantOffset, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, Nat.zero_add,
                      List.getD_cons_zero, htag, Bool.false_eq_true, ↓reduceIte]
                    rw [List.getD_eq_getElem _ _ (by simpa using hf' : f < (vs₀.map Layout.size).length), List.getElem_map,
                      ← List.map_take, ← Layout.sizes_eq]
                    rw [Canon_proj T f _ (e.denote env) h1 hv fs hc]
                    have hlens : ∀ (k : Nat) (hk : k < vs₀.length) (hk' : k < (T.variants.getD 0 []).length)
                        (y : (T.variants.getD 0 [])[k].denote _) (w : List L.Word),
                        Rep ((W₀.instW R C).inst targs cargs (fun l' t m' y ws' =>
                          if _ : sizeOf l' < sizeOf [vs₀] then Rep (W₀.instW R C) m' l' t y ws' else False))
                          m vs₀[k] (T.variants.getD 0 [])[k] y w → w.length = vs₀[k].size := by
                      intro k hk hk' y w hw
                      exact Rep_field_length W₀ R C targs cargs hpt _ vs₀[k]
                        (fun l' t m' y' ws' hl' => by
                          have hlt : sizeOf l' < sizeOf [vs₀] := by
                            have := List.sizeOf_lt_of_mem (List.getElem_mem hk)
                            simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega
                          simp only [hlt, ↓reduceDIte]) _ (plains_getElem _ hpΔ k hk') _
                        (mapE_ok_getElem _ _ _ hvs₀ k hk' hk) y m w hw
                    simp only [List.getD_cons_zero] at hfs
                    have hfield := RepFields_drop_take _ m vs₀ _ fs _ f hf' hΔ' hlens hfs
                      (cast (tys_getD_eq _ _ f hΔ') (HList.getD f fs)) (cast_heq _ _).symm
                    exact (Rep_field W₀ R C hres targs cargs hpt _ vs₀[f]
                      (fun l' t m' y ws' hl' => by
                        have hlt : sizeOf l' < sizeOf [vs₀] := by
                          have := List.sizeOf_lt_of_mem (List.getElem_mem hf')
                          simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega
                        simp only [hlt, ↓reduceDIte]) _ τ (plains_getElem _ hpΔ f hΔ') hτp hchk' (hp ▸ HList.getD f fs) _
                      ((heq_cast_eq hp (HList.getD f fs)).trans (cast_heq _ _).symm) m _).mp hfield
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
            have hpl := (checkTy_ok st _ _ hchk).1
            generalize hci : crateInst st (ctorName g) targs cargs = p at h
            obtain ⟨name, st₁⟩ := p
            simp only [callTo] at h
            generalize hf : fresh st₁ l.size = q at h
            obtain ⟨ls, st₂⟩ := q
            try simp only at h
            cases h
            obtain ⟨rfl, hst₁, hn₁⟩ := crateInst_ok R C hres hresC _ _ _ hci
            refine ExprRes.congr W₀ R C prog (ExprRes.call W₀ R C prog hW (as := { vals := [], st := st })
              (args := fun _ => Env.nil)
              (ExprRes.pure W₀ R C prog st ctx [] rfl (fun _ h => (List.not_mem_nil h).elim)
                (fun _ _ _ _ => by simp only [RelEnv, List.map, RepEnvF]))
              (instName R C (ctorName g) targs cargs)
              (fun (_ : Env N (W₀.instW R C).env []) => (IExpr.global (N := N) (F := F) (G := G) (Γ := []) g targs cargs τ hg).denote .nil)
              l hpl hl₀ hrun hst₁ hn₁ hf) ?_
            intro fr env m loc hw
            simp only [Rel, IExpr.denote] at hw ⊢
            exact hw
      | call f targs cargs inputs output h₁ h₂ args =>
          cases f with
          | prim p =>
            simp only [IExpr.std] at hstd
            simp only [IExpr.callees] at hcal
            simp only [expr, Bind.bind, Except.bind] at h
            split at h
            · cases h
            rename_i u hsig
            obtain ⟨hpt, hins, hpins, hpo, hout⟩ := checkSig_ok st _ _ _ _ _ hsig
            split at h
            · cases h
            rename_i ls₀ hls₀
            split at h
            · cases h
            rename_i as has
            rw [resolveArgs_eq st R C hres hresC] at hins hout
            rw [hres] at hins hls₀
            have hA := ihes st hres hresC ctx hctxb lv args (by fvs_sub) (by simp at hsz; omega) hstd hcal as has ls₀
              (by rw [substs_eq_map]; exact hls₀)
            have hl' := hl
            rw [layout, hout] at hl'
            cases p
            all_goals first
              | (exfalso; revert hl'; simp only [FunRef.sig, FunRef.def, Prim.def, subst, maxDepth, layoutF, layoutAt];
                 intro hl'; cases hl'; done)
              | skip
            case toLeBytes ty =>
              cases args with
              | nil => simp at hins
              | @cons α₀ tys₀ a args =>
              cases args with
              | cons _ _ => simp at hins
              | nil =>
              simp only [FunRef.sig, FunRef.def, Prim.def, List.map_cons, List.map_nil, List.cons.injEq, and_true,
                subst] at hins
              simp only [FunRef.sig, FunRef.def, Prim.def, subst, bytesTy] at hl'
              simp only [CompileL.call, prim, Bind.bind, Except.bind] at h
              split at h
              · cases h
              rename_i kn hkn
              split at h
              all_goals first | (cases h; done) | contradiction | skip
              rename_i x' heq hva
              cases heq
              split at h
              · cases h
              rename_i hty
              have hty1 : ty ≠ .U128 := fun e => hty (Or.inl e)
              have hty2 : ty ≠ .Usize := fun e => hty (Or.inr e)
              -- the layouts: the scalar, a block of bytes
              have hw : layoutsAt (layoutF (maxDepth - 1)) [Ty.scalar (N := N) (.u ty)] = .ok [.word] := by
                cases ty <;> first | exact absurd rfl hty1 | rfl
              simp only [List.map_cons, List.map_nil] at hls₀
              rw [hins, hw] at hls₀; cases hls₀
              have hlb : layoutF maxDepth (Ty.array (N := N) (.scalar (.u .U8)) (.lit (bytesOf ty) (bytesOf_le ty))) =
                  .ok (.block .word (bytesOf ty)) := by
                cases ty <;> first | exact absurd rfl hty1 | rfl
              rw [show substCArg (List.map (substCArg C) cargs) (CArg.lit (bytesOf ty) (bytesOf_le ty)) =
                CArg.lit (bytesOf ty) (bytesOf_le ty) from rfl, hlb] at hl'
              cases hl'
              generalize halloc : allocTo as.st (word (bytesOf ty * 1)) = q at h
              obtain ⟨sa, o, st₂⟩ := q
              simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
              subst h
              have hb8 : bytesOf ty ≤ 8 := by cases ty <;> first | exact absurd rfl hty1 | decide
              have hX₀ : α₀.denote (W₀.instW R C).env = UScalar ty := (List.cons.inj h₁).1
              -- the word of the scalar
              let xw : Env N (W₀.instW R C).env Γ → L.Word :=
                fun env => scalarWord (.u ty) (cast hX₀ (a.denote env))
              let P' : WRel W₀ R C Γ := fun _ env _ ws =>
                ws = (List.range (bytesOf ty)).map (fun i => (xw env >>> UInt64.ofNat (8 * i)) &&& 255)
              have hB : ExprRes W₀ R C prog st ctx lv ⟨as.stmts, (List.range (bytesOf ty)).map (byteL x'), as.st⟩ P' := by
                refine ExprRes.mapOK W₀ R C prog hA _ (fun hp => ?_) (fun hr e he => ?_) (fun fr env m loc _ hw => ?_)
                · rw [hva] at hp
                  simp only [List.all_cons, List.all_nil, Bool.and_true] at hp
                  simp [byteL, pureE, pureE_word, hp]
                · simp only [List.mem_map, List.mem_range] at he
                  obtain ⟨i, _, rfl⟩ := he
                  have hx := hr x' (by simp [hva])
                  exact readsIn_bin _ _ _ (readsIn_bin _ _ _ hx trivial) trivial
                · rw [hva] at hw
                  simp only [IExprs.denote, RepEnvF, List.map_cons, List.map_nil] at hw
                  obtain ⟨w₁, w₂, hr₁, hr₂, hws⟩ := hw
                  subst hr₂
                  have hr₁' := (Rep_transport W₀ R C (α := α₀) (α' := Ty.scalar (.u ty)) (hpins 0 (by simp)) rfl
                    (by rw [hins]; rfl) (a.denote env) (cast hX₀ (a.denote env)) (cast_heq _ _).symm m _ w₁).mp hr₁.1
                  rw [Rep_scalar] at hr₁'
                  subst hr₁'
                  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hws
                  simp only [P', List.map_map, Function.comp_def, byteL, pval, L.BinOp.eval, pval_word, hws]
                  rfl
              have hfit : bytesOf ty * 1 < 2 ^ 64 := by omega
              refine ExprRes.congrOK W₀ R C prog (ExprRes.allocBlock W₀ R C prog hW hal hctxb
                (P := P') (fun _ _ _ _ _ _ h => h) hB (bytesOf ty) 1 hfit (by omega)
                (fun vals i => (vals.drop i).take 1) (fun ws i => (ws.drop i).take 1)
                (fun vals loc i => by simp only [List.map_take, List.map_drop])
                (fun vals i e he => List.mem_of_mem_drop (List.mem_of_mem_take he))
                (fun fr env m ws hw i hi => by
                  simp only [P'] at hw; subst hw; simp; omega) halloc) ?_
              intro fr env m loc hok hw
              obtain ⟨off, wsA, hws, hoff, hP, hchunks, hfresh⟩ := hw
              simp only [P'] at hP
              subst hP
              simp only [Rel]
              rw [hws, IExpr.denote_call]
              have hval : HEq (callImpl (FunRef.prim (Prim.toLeBytes ty)) targs cargs [α₀] τ h₁ h₂
                  ((IExprs.cons a IExprs.nil).denote env)) (toLeBytesOf ty (cast hX₀ (a.denote env))) := by
                simp only [callImpl, IExprs.denote, Env.toHList]
                exact (heq_eqRec_type h₂ _).trans (fnApply1 hX₀ _ _ (a.denote env) (heq_eqRec_list h₁ _))
              obtain ⟨hlen, hbytes⟩ := to_le_bytes_ok hplat ty hty1 hty2 (cast hX₀ (a.denote env))
              refine RepF.of_rep W₀ R C hres hl hok ?_ fun hpl a ha hf => ?_
              swap
              · -- a fresh block of bytes
                rw [fpW_block_one, toNat_ofNat_lt (by have := hok.1; have := hok.2; omega)] at hf
                refine elemsFp_fresh hfresh (fun i hi a ha hf' => ?_) a ha hf
                simp only [fpW_word] at hf'
              refine (Rep_transport W₀ R C hpo (α' := bytesTy (N := N) ty) rfl
                (by have := hout; rw [hres] at this; exact this) _ _ hval m _ _).mpr ?_
              rw [Rep_block]
              refine ⟨off, rfl, hlen, by simpa [Layout.size] using hoff, fun i hi => ?_⟩
              rw [Rep_scalar, hbytes i hi]
              have hi' : i < bytesOf ty := hlen ▸ hi
              have hc := hchunks i hi'
              simp only [Layout.size, Nat.mul_one] at hc ⊢
              rw [hc, List.drop_eq_getElem_cons (by simp; omega)]
              simp [List.getElem_map, List.getElem_range, xw, hi', scalarWord_u]
            case fromLeBytes ty =>
              cases args with
              | nil => simp at hins
              | @cons α₀ tys₀ a args =>
              cases args with
              | cons _ _ => simp at hins
              | nil =>
              simp only [FunRef.sig, FunRef.def, Prim.def, List.map_cons, List.map_nil, List.cons.injEq, and_true,
                subst, bytesTy] at hins
              simp only [FunRef.sig, FunRef.def, Prim.def, subst] at hl'
              simp only [CompileL.call, prim, Bind.bind, Except.bind] at h
              split at h
              · cases h
              rename_i kn hkn
              split at h
              all_goals first | (cases h; done) | contradiction | skip
              rename_i a' heq hva
              cases heq
              split at h
              · cases h
              rename_i hty
              have hty1 : ty ≠ .U128 := fun e => hty (Or.inl e)
              have hty2 : ty ≠ .Usize := fun e => hty (Or.inr e)
              rw [show substCArg (List.map (substCArg C) cargs) (CArg.lit (bytesOf ty) (bytesOf_le ty)) =
                CArg.lit (bytesOf ty) (bytesOf_le ty) from rfl] at hins
              -- the layouts: a block of bytes, the scalar
              have hw : layoutsAt (layoutF (maxDepth - 1))
                  [Ty.array (N := N) (.scalar (.u .U8)) (.lit (bytesOf ty) (bytesOf_le ty))] =
                  .ok [.block .word (bytesOf ty)] := by
                cases ty <;> first | exact absurd rfl hty1 | rfl
              simp only [List.map_cons, List.map_nil] at hls₀
              rw [hins, hw] at hls₀; cases hls₀
              have hlw : layoutF maxDepth (Ty.scalar (N := N) (.u ty)) = .ok .word := by
                cases ty <;> first | exact absurd rfl hty1 | rfl
              rw [hlw] at hl'; cases hl'
              generalize hlw2 : loadWords as.st a' (word 0) (bytesOf ty) = q at h
              obtain ⟨sl, ls, st₂⟩ := q
              simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
              subst h
              have hb8 : bytesOf ty ≤ 8 := by cases ty <;> first | exact absurd rfl hty1 | decide
              have hlsl : ls.length = bytesOf ty := by
                have := (fresh_spec as.st (bytesOf ty)).2.1
                simp only [loadWords, Prod.mk.injEq] at hlw2
                rw [← hlw2.2.1]; exact this
              have hX₀ : α₀.denote (W₀.instW R C).env = Std.Array U8 (Usize.ofNat (bytesOf ty) (bytesOf_le ty)) :=
                (List.cons.inj h₁).1
              -- the bytes of the argument, in the block
              have harg : ∀ fr env m ws, RelEnv W₀ R C [.block .word (bytesOf ty)] [α₀]
                  (fun env => (IExprs.cons a IExprs.nil).denote env) fr env m ws →
                  ∃ off, ws = [UInt64.ofNat off] ∧ off + bytesOf ty ≤ top m ∧
                    ∀ i (hi : i < (cast hX₀ (a.denote env)).val.length),
                      heapWords m (off + i) 1 = [scalarWord (.u .U8) ((cast hX₀ (a.denote env)).val[i])] := by
                intro fr env m ws hw
                simp only [IExprs.denote, RepEnvF] at hw
                obtain ⟨w₁, w₂, hr₁, hr₂, hws⟩ := hw
                subst hr₂
                have hr₁' := (Rep_transport W₀ R C (α := α₀)
                  (α' := Ty.array (.scalar (.u .U8)) (.lit (bytesOf ty) (bytesOf_le ty))) (hpins 0 (by simp)) rfl
                  (by rw [hins]; rfl) (a.denote env) (cast hX₀ (a.denote env)) (cast_heq _ _).symm m _ w₁).mp hr₁.1
                rw [Rep_block] at hr₁'
                obtain ⟨off, rfl, hlen, htop, hel⟩ := hr₁'
                refine ⟨off, by simpa using hws, by simpa [Layout.size] using htop, fun i hi => ?_⟩
                have := hel i hi
                rw [Rep_scalar] at this
                simpa [Layout.size] using this
              refine ExprRes.loadBlock W₀ R C prog hctxb hA hva (bytesOf ty) ?_ hlw2 bytesL
                (pureE_bytesL _ (by simp [vars, List.all_map, pureE])) (readsIn_bytesL _) _ ?_
              · intro fr env m ws _ hw
                obtain ⟨off, hws, htop, _⟩ := harg fr env m ws hw
                exact ⟨off, hws, htop⟩
              intro fr env m loc off hok hw htop hmap
              obtain ⟨off', hws, htop', hel⟩ := harg fr env m _ hw
              have hoff : off' = off := by
                have h64 : off < 2 ^ 64 := by have := hok.1; have := hok.2; omega
                have h64' : off' < 2 ^ 64 := by have := hok.1; have := hok.2; omega
                have := congrArg (fun l => (List.headD l 0).toNat) hws
                simp only [List.headD_cons, UInt64.toNat_ofNat_of_lt' h64, UInt64.toNat_ofNat_of_lt' h64'] at this
                exact this.symm
              subst hoff
              have hlenA : (cast hX₀ (a.denote env)).val.length = bytesOf ty := by
                rw [Std.Array.length_eq]; rfl
              -- the words of the locals: the bytes
              have hbytes : (vars ls).map (fun e => (pval loc e).toNat) =
                  (cast hX₀ (a.denote env)).val.map (fun b => b.val) := by
                have hmap' : (vars ls).map (fun e => (pval loc e).toNat) = (heapWords m off' (bytesOf ty)).map UInt64.toNat := by
                  rw [← hmap, List.map_map]; rfl
                rw [hmap']
                apply List.ext_getElem (by simp [hlenA])
                intro i h1 h2
                have hi : i < bytesOf ty := by simpa using h1
                have he := hel i (by simpa using h2)
                simp only [heapWords, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply]
                simp only [heapWords, List.range_one, List.map_cons, List.map_nil, Nat.add_zero, List.cons.injEq,
                  and_true] at he
                rw [he, scalarWord_u, UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le
                  ((cast hX₀ (a.denote env)).val[i]).hBounds (by simp [UScalarTy.numBits]; decide))]
              have hlt : ∀ e ∈ vars ls, (pval loc e).toNat < 256 := by
                intro e he
                have : (pval loc e).toNat ∈ (vars ls).map (fun e => (pval loc e).toNat) := List.mem_map_of_mem he
                rw [hbytes] at this
                simp only [List.mem_map] at this
                obtain ⟨b, _, hb⟩ := this
                rw [← hb]; exact b.hBounds
              rw [pval_bytesL loc (vars ls) hlt (by simp [vars, hlsl]; omega), hbytes,
                ← from_le_bytes_ok ty hty1 hty2 (cast hX₀ (a.denote env)), ← scalarWord_u]
              simp only [Rel]
              rw [IExpr.denote_call]
              have hval : HEq (callImpl (FunRef.prim (Prim.fromLeBytes ty)) targs cargs [α₀] τ h₁ h₂
                  ((IExprs.cons a IExprs.nil).denote env)) (fromLeBytesOf ty (cast hX₀ (a.denote env))) := by
                simp only [callImpl, IExprs.denote, Env.toHList]
                exact (heq_eqRec_type h₂ _).trans (fnApply1 hX₀ _ _ (a.denote env) (heq_eqRec_list h₁ _))
              refine RepF.of_rep W₀ R C hres hl hok ?_ fun hpl a ha hf => by simp only [fpW_word] at hf
              refine (Rep_transport W₀ R C hpo (α' := Ty.scalar (N := N) (.u ty)) rfl
                (by have := hout; rw [hres] at this; exact this) _ _ hval m _ _).mpr ?_
              exact (Rep_scalar (W₀.instW R C) m _ (.u ty) _).mpr rfl
            case arrayToSlice =>
              cases args with
              | nil => simp at hins
              | @cons α₀ tys₀ a args =>
              cases args with
              | cons _ _ => simp at hins
              | nil =>
              simp only [FunRef.sig, FunRef.def, Prim.def, List.map_cons, List.map_nil, List.cons.injEq, and_true,
                subst, substCArg] at hins
              simp only [FunRef.sig, FunRef.def, Prim.def, subst] at hl'
              obtain ⟨le', hle', rfl⟩ := layoutAt_slice (layoutF (maxDepth - 1)) _ _ hl'
              simp only [List.map_cons, List.map_nil] at hls₀
              rw [hins] at hls₀
              obtain ⟨l₀, ls₁, rfl, hl₀, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀
              obtain rfl := layoutsAt_nil _ _ hls₁
              obtain ⟨n₀, hn₀, le, hK, hle, hfit, rfl⟩ := layoutAt_array _ _ _ _ hl₀
              rw [hle] at hle'; cases hle'
              simp only [CompileL.call, prim, Bind.bind, Except.bind] at h
              split at h
              · cases h
              rename_i kn hkn
              obtain ⟨kk, nn⟩ := kn
              obtain ⟨-, hn', hK'⟩ := primArgs_ok as.st R C (hA.1.res hres) (hA.1.resC hresC) targs cargs kk nn hkn
              rw [hK] at hK'; cases hK'
              split at h
              all_goals first | (cases h; done) | contradiction | skip
              rename_i a' _ hva
              cases h
              refine ExprRes.mapOK W₀ R C prog hA [a', word n₀]
                (fun hp => by rw [hva] at hp; simpa [pureE_word] using hp) (fun hr e' he' => ?_) ?_
              · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he'
                rcases he' with rfl | rfl
                · exact hr _ (by simp [hva])
                · exact readsIn_word ctx _ _ n₀
              · intro fr env m loc hok hw
                rw [hva] at hw
                simp only [IExprs.denote, RepEnvF, List.map_cons, List.map_nil] at hw
                obtain ⟨w₁, w₂, hr₁, hr₂, hws⟩ := hw
                subst hr₂
                rw [List.append_nil] at hws
                have hX : α₀.denote (W₀.instW R C).env =
                    (Ty.array (.var 0) (.var 0) : Ty N).denote (Ty.argEnv (W₀.instW R C).env targs cargs) :=
                  (List.cons.inj h₁).1
                have hr₁' := (Rep_transport W₀ R C (hpins 0 (by simp))
                  (plain_subst targs cargs hpt (Ty.array (.var 0) (.var 0)) rfl) (by rw [subst_subst]; exact hins)
                  (a.denote env) (cast (denote_subst _ targs cargs (Ty.array (.var 0) (.var 0))).symm (cast hX (a.denote env)))
                  ((cast_heq _ _).symm.trans (cast_heq _ _).symm) m _ w₁).mp hr₁.1
                obtain ⟨off, hw₁, hsl⟩ := Rep_to_slice _ m le' n₀ (targs.getD 0 .unit) (substCArg cargs (.var 0)) _ w₁ hr₁'
                have hpa : pval loc a' = UInt64.ofNat off := by rw [hw₁] at hws; simpa using hws
                simp only [Rel, List.map_cons, List.map_nil, pval_word, hpa]
                rw [IExpr.denote_call]
                refine RepF.of_rep W₀ R C hres hl hok ?_ fun hpl a ha hf => ?_
                swap
                · -- the slice of the array's block
                  rw [fpW_slice_two m le' _ n₀ (by have h32 : UScalar.cMax .Usize = 4294967295 := (by decide); omega)
                    a] at hf
                  refine (hr₁.2 (hpins 0 (by simp))).2 a ha ?_
                  rw [hw₁, fpW_block_one]; exact hf
                refine (Rep_transport W₀ R C hpo (plain_subst targs cargs hpt (Ty.slice (.var 0)) rfl)
                  (by rw [subst_subst, ← hres]; exact hout) _ _ ?_ m _ _).mpr hsl
                simp only [callImpl, IExprs.denote, Env.toHList]
                exact (heq_eqRec_type h₂ _).trans ((fnApply1 hX _ _ (a.denote env) (heq_eqRec_list h₁ _)).trans
                  (heq_to_slice (tyAt_denote _ targs 0) (CArg.getD_map_denote _ cargs 0) _ _ (cast_heq _ _).symm))
            case sliceLen =>
              cases args with
              | nil => simp at hins
              | @cons α₀ tys₀ a args =>
              cases args with
              | cons _ _ => simp at hins
              | nil =>
              simp only [FunRef.sig, FunRef.def, Prim.def, List.map_cons, List.map_nil, List.cons.injEq, and_true,
                subst, substCArg] at hins
              simp only [FunRef.sig, FunRef.def, Prim.def, subst] at hl'
              cases hl'
              simp only [List.map_cons, List.map_nil] at hls₀
              rw [hins] at hls₀
              obtain ⟨l₀, ls₁, rfl, hl₀, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀
              obtain rfl := layoutsAt_nil _ _ hls₁
              obtain ⟨le, hle, rfl⟩ := layoutAt_slice _ _ _ hl₀
              simp only [CompileL.call, prim, Bind.bind, Except.bind] at h
              split at h
              · cases h
              split at h
              all_goals first | (cases h; done) | contradiction | skip
              rename_i s₀ len _ hva
              cases h
              refine ExprRes.mapOK W₀ R C prog hA [len]
                (fun hp => by
                  rw [hva] at hp
                  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hp ⊢
                  exact hp.2) (fun hr e' he' => ?_) ?_
              · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he'
                subst he'; exact hr _ (by simp [hva])
              · intro fr env m loc hok hw
                rw [hva] at hw
                simp only [IExprs.denote, RepEnvF, List.map_cons, List.map_nil] at hw
                obtain ⟨w₁, w₂, hr₁, hr₂, hws⟩ := hw
                subst hr₂
                rw [List.append_nil] at hws
                have hX : α₀.denote (W₀.instW R C).env =
                    (Ty.slice (.var 0) : Ty N).denote (Ty.argEnv (W₀.instW R C).env targs cargs) :=
                  (List.cons.inj h₁).1
                have hr₁' := (Rep_transport W₀ R C (hpins 0 (by simp))
                  (plain_subst targs cargs hpt (Ty.slice (.var 0)) rfl) (by rw [subst_subst]; exact hins)
                  (a.denote env) (cast (denote_subst _ targs cargs (Ty.slice (.var 0))).symm (cast hX (a.denote env)))
                  ((cast_heq _ _).symm.trans (cast_heq _ _).symm) m _ w₁).mp hr₁.1
                obtain ⟨off, hw₁, hlen⟩ := Rep_slice_len hplat _ m le (targs.getD 0 .unit) _ w₁ hr₁'
                rw [hw₁] at hws
                simp only [List.cons.injEq, and_true] at hws
                simp only [Rel, List.map_cons, List.map_nil, hws.2]
                rw [IExpr.denote_call]
                refine RepF.of_rep W₀ R C hres hl hok ?_ fun hpl a ha hf => (fpW_word_not _ _ _ hf).elim
                refine (Rep_transport W₀ R C hpo (plain_subst targs cargs hpt (Ty.scalar (.u .Usize)) rfl)
                  (by rw [subst_subst, ← hres]; exact hout) _ _ ?_ m _ _).mpr hlen
                simp only [callImpl, IExprs.denote, Env.toHList]
                exact (heq_eqRec_type h₂ _).trans ((fnApply1 hX _ _ (a.denote env) (heq_eqRec_list h₁ _)).trans
                  (heq_slice_len (tyAt_denote _ targs 0) _ _ (cast_heq _ _).symm))
            case vecLen =>
              cases args with
              | nil => simp at hins
              | @cons α₀ tys₀ a args =>
              cases args with
              | cons _ _ => simp at hins
              | nil =>
              simp only [FunRef.sig, FunRef.def, Prim.def, List.map_cons, List.map_nil, List.cons.injEq, and_true,
                subst, substs, substCArg] at hins
              simp only [FunRef.sig, FunRef.def, Prim.def, subst] at hl'
              cases hl'
              simp only [List.map_cons, List.map_nil] at hls₀
              rw [hins] at hls₀
              obtain ⟨l₀, ls₁, rfl, hl₀, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀
              obtain rfl := layoutsAt_nil _ _ hls₁
              rcases layoutAt_adt _ _ _ _ _ hl₀ with ⟨τ', le, -, hτ', -, hle, rfl⟩ | ⟨_, _, hTi, -⟩ |
                ⟨hne, -⟩
              rotate_left
              · cases hTi
              · exact absurd rfl hne
              simp only [CompileL.call, prim, Bind.bind, Except.bind] at h
              split at h
              · cases h
              split at h
              all_goals first | (cases h; done) | contradiction | skip
              rename_i s₀ len _ hva
              cases h
              refine ExprRes.mapOK W₀ R C prog hA [len]
                (fun hp => by
                  rw [hva] at hp
                  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hp ⊢
                  exact hp.2) (fun hr e' he' => ?_) ?_
              · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he'
                subst he'; exact hr _ (by simp [hva])
              · intro fr env m loc hok hw
                rw [hva] at hw
                simp only [IExprs.denote, RepEnvF, List.map_cons, List.map_nil] at hw
                obtain ⟨w₁, w₂, hr₁, hr₂, hws⟩ := hw
                subst hr₂
                rw [List.append_nil] at hws
                have hX : α₀.denote (W₀.instW R C).env =
                    (Ty.adt (.builtin .vec) [.var 0] [] : Ty N).denote (Ty.argEnv (W₀.instW R C).env targs cargs) :=
                  (List.cons.inj h₁).1
                have hr₁' := (Rep_transport W₀ R C (hpins 0 (by simp))
                  (plain_subst targs cargs hpt (Ty.adt (.builtin .vec) [.var 0] []) rfl) (by rw [subst_subst]; exact hins)
                  (a.denote env) (cast (denote_subst _ targs cargs (Ty.adt (.builtin .vec) [.var 0] [])).symm (cast hX (a.denote env)))
                  ((cast_heq _ _).symm.trans (cast_heq _ _).symm) m _ w₁).mp hr₁.1
                obtain ⟨off, hw₁, hlen⟩ := Rep_vec_len hplat _ m le (targs.getD 0 .unit) _ w₁ hr₁'
                rw [hw₁] at hws
                simp only [List.cons.injEq, and_true] at hws
                simp only [Rel, List.map_cons, List.map_nil, hws.2]
                rw [IExpr.denote_call]
                refine RepF.of_rep W₀ R C hres hl hok ?_ fun hpl a ha hf => (fpW_word_not _ _ _ hf).elim
                refine (Rep_transport W₀ R C hpo (plain_subst targs cargs hpt (Ty.scalar (.u .Usize)) rfl)
                  (by rw [subst_subst, ← hres]; exact hout) _ _ ?_ m _ _).mpr hlen
                simp only [callImpl, IExprs.denote, Env.toHList]
                exact (heq_eqRec_type h₂ _).trans ((fnApply1 hX _ _ (a.denote env) (heq_eqRec_list h₁ _)).trans
                  (heq_vec_len (tyAt_denote _ targs 0) _ _ (cast_heq _ _).symm))
            case vecNew =>
              cases args with
              | cons _ _ => simp at hins
              | nil =>
              simp only [FunRef.sig, FunRef.def, Prim.def, subst, substs, List.map_nil] at hl'
              rcases layoutAt_adt (layoutF (maxDepth - 1)) _ _ _ _ hl' with ⟨τ', le, -, -, -, hle, rfl⟩ | ⟨_, _, hTi, -⟩ |
                ⟨hne, -⟩
              rotate_left
              · cases hTi
              · exact absurd rfl hne
              simp only [CompileL.call, prim, Bind.bind, Except.bind] at h
              split at h
              · cases h
              split at h
              all_goals first | (cases h; done) | contradiction | skip
              cases h
              refine ExprRes.mapOK W₀ R C prog hA [word 0, word 0] (fun _ => rfl) (fun _ e' he' => ?_) ?_
              · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he'
                rcases he' with rfl | rfl <;> exact readsIn_word ctx _ _ 0
              · intro fr env m loc hok _
                simp only [Rel, List.map_cons, List.map_nil, pval_word]
                rw [IExpr.denote_call]
                refine RepF.of_rep W₀ R C hres hl hok ?_ fun hpl a ha hf => ?_
                swap
                · rw [fpW_slice_two m le _ 0 (by decide) a] at hf
                  exact elemsFp_zero m _ le a hf
                refine (Rep_transport W₀ R C hpo
                  (plain_subst targs cargs hpt (Ty.adt (.builtin .vec) [.var 0] []) rfl)
                  (by rw [subst_subst, ← hres]; exact hout) _ (alloc.vec.Vec.new _) ?_ m _ _).mpr
                  (Rep_vec_new _ m le (targs.getD 0 .unit))
                simp only [callImpl, IExprs.denote, Env.toHList]
                exact (heq_eqRec_type h₂ _).trans ((heq_of_eq (fnApply0 _ _)).trans
                  (heq_vec_new (tyAt_denote _ targs 0)))
            case arrayRepeat =>
              cases args with
              | nil => simp at hins
              | @cons α₀ tys₀ a args =>
              cases args with
              | cons _ _ => simp at hins
              | nil =>
              simp only [FunRef.sig, FunRef.def, Prim.def, List.map_cons, List.map_nil, List.cons.injEq, and_true,
                subst, substCArg] at hins
              simp only [FunRef.sig, FunRef.def, Prim.def, subst, substCArg] at hl'
              obtain ⟨n₀, hn₀, le, hK, hle, hfit, rfl⟩ := layoutAt_array (layoutF (maxDepth - 1)) _ _ _ hl'
              simp only [List.map_cons, List.map_nil] at hls₀
              rw [hins] at hls₀
              obtain ⟨l₀, ls₁, rfl, hl₀, hls₁⟩ := layoutsAt_cons _ _ _ _ hls₀
              obtain rfl := layoutsAt_nil _ _ hls₁
              rw [hle] at hl₀; cases hl₀
              simp only [CompileL.call, prim, Bind.bind, Except.bind] at h
              split at h
              · cases h
              rename_i kn hkn
              obtain ⟨kk, nn⟩ := kn
              obtain ⟨⟨le₂, hle₂, rfl⟩, hn', hK'⟩ :=
                primArgs_ok as.st R C (hA.1.res hres) (hA.1.resC hresC) targs cargs kk nn hkn
              rw [hK] at hK'; cases hK'
              have hle₂' : layoutAt (layoutF (maxDepth - 1)) ((substs R C targs).getD 0 .unit) = .ok le₂ := hle₂
              rw [hle] at hle₂'; cases hle₂'
              dsimp only at h
              generalize halloc : allocTo as.st (word (n₀ * le.size)) = q at h
              obtain ⟨sa, o, st₂⟩ := q
              cases h
              have hfit' : n₀ * le.size < 2 ^ 64 := by simpa [blockFits] using hfit
              have hlay₀ : layout st.resolve α₀ = .ok le := by rw [layout_eq R C st hres, hins]; exact hle
              refine ExprRes.congrOK W₀ R C prog (ExprRes.allocBlock W₀ R C prog hW hal hctxb
                (RelEnv.mono W₀ R C hW _ _ _) hA n₀ le.size hfit'
                (by have h32 : UScalar.cMax .Usize = 4294967295 := (by decide); omega)
                (fun vals _ => vals) (fun ws _ => ws) (fun _ _ _ => rfl) (fun _ _ _ he => he) ?_ halloc) ?_
              · intro fr env m ws hw i _
                simp only [IExprs.denote, RepEnvF] at hw
                obtain ⟨w₁, w₂, hr₁, hr₂, rfl⟩ := hw
                subst hr₂
                rw [List.append_nil]
                exact rep_len W₀ R C hres (hpins 0 (by simp)) hlay₀ hr₁.1
              · intro fr env m loc hok hw
                obtain ⟨off, wsA, hws, hoff, hP, hchunks, hfresh⟩ := hw
                simp only [IExprs.denote, RepEnvF] at hP
                obtain ⟨w₁, w₂, hr₁, hr₂, rfl⟩ := hP
                subst hr₂
                simp only [List.append_nil] at hchunks
                have hX : α₀.denote (W₀.instW R C).env =
                    (Ty.var 0 : Ty N).denote (Ty.argEnv (W₀.instW R C).env targs cargs) := (List.cons.inj h₁).1
                have hr₁' := (Rep_transport W₀ R C (hpins 0 (by simp)) (plain_subst targs cargs hpt (Ty.var 0) rfl)
                  (by rw [subst_subst]; exact hins)
                  (a.denote env) (cast (denote_subst _ targs cargs (Ty.var 0)).symm (cast hX (a.denote env)))
                  ((cast_heq _ _).symm.trans (cast_heq _ _).symm) m _ w₁).mp hr₁.1
                simp only [Rel]
                rw [hws, IExpr.denote_call]
                refine RepF.of_rep W₀ R C hres hl hok ?_ fun hpl a ha hf => ?_
                swap
                · -- a fresh block of copies of the element
                  rw [fpW_block_one, toNat_ofNat_lt (by have := hok.1; have := hok.2; omega)] at hf
                  refine elemsFp_fresh hfresh (fun i hi a ha hf' => ?_) a ha hf
                  rw [hchunks i hi] at hf'
                  exact (hr₁.2 (hpins 0 (by simp))).2 a ha hf'
                refine (Rep_transport W₀ R C hpo (plain_subst targs cargs hpt (Ty.array (.var 0) (.var 0)) rfl)
                  (by rw [subst_subst, ← hres]; exact hout) _ _ ?_ m _ _).mpr
                  (Rep_repeat _ m le n₀ (targs.getD 0 .unit) (substCArg cargs (.var 0))
                    (carg0_val W₀ R C cargs n₀ hn₀ hK) _ w₁ off hoff hr₁' hchunks)
                simp only [callImpl, IExprs.denote, Env.toHList]
                exact (heq_eqRec_type h₂ _).trans ((fnApply1 hX _ _ (a.denote env) (heq_eqRec_list h₁ _)).trans
                  (heq_repeat (tyAt_denote _ targs 0) (CArg.getD_map_denote _ cargs 0) _ _ (cast_heq _ _).symm))
            case cmp ty =>
              cases args with
              | nil => simp at hins
              | @cons α₀ tys₀ a args =>
              cases args with
              | nil => simp at hins
              | @cons α₁ tys₁ b args =>
              cases args with
              | cons _ _ => simp at hins
              | nil =>
              simp only [FunRef.sig, FunRef.def, Prim.def, List.map_cons, List.map_nil, List.cons.injEq, and_true,
                subst] at hins
              have hord : layoutF maxDepth (Ty.adt (N := N) (.builtin .ordering) [] []) =
                  .ok (.adt true [[], [], []]) := rfl
              simp only [FunRef.sig, FunRef.def, Prim.def, subst, substs, List.map_nil] at hl'
              rw [hord] at hl'; cases hl'
              simp only [List.map_cons, List.map_nil] at hls₀
              rw [hins.1, hins.2] at hls₀
              have hw : ty ≠ .I128 → layoutsAt (layoutF (maxDepth - 1)) [Ty.scalar (N := N) (.i ty), .scalar (.i ty)] =
                  .ok [.word, .word] := by
                intro hty; cases ty <;> first | exact absurd rfl hty | rfl
              simp only [CompileL.call, prim, Bind.bind, Except.bind] at h
              split at h
              · cases h
              split at h
              all_goals first | (cases h; done) | contradiction | skip
              rename_i wa wb heq hva
              cases heq
              split at h
              · cases h
              rename_i hty
              rw [hw hty] at hls₀; cases hls₀
              cases h
              refine ExprRes.mapOK W₀ R C prog hA _
                (fun hp => by
                  rw [hva] at hp
                  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hp ⊢
                  simp [pureE, hp.1, hp.2]) (fun hr e' he' => ?_) ?_
              · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he'
                subst he'
                exact readsIn_bin _ _ _ (readsIn_cmpw _ _ _ (hr _ (by simp [hva])) (hr _ (by simp [hva])))
                  (readsIn_cmpw _ _ _ (hr _ (by simp [hva])) (hr _ (by simp [hva])))
              · intro fr env m loc hok hw
                rw [hva] at hw
                simp only [IExprs.denote, RepEnvF, List.map_cons, List.map_nil] at hw
                obtain ⟨w₁, w₂, hr₁, ⟨w₃, w₄, hr₃, hr₄, rfl⟩, hws⟩ := hw
                subst hr₄
                have hX₀ : α₀.denote (W₀.instW R C).env = IScalar ty := (List.cons.inj h₁).1
                have hX₁ : α₁.denote (W₀.instW R C).env = IScalar ty := (List.cons.inj (List.cons.inj h₁).2).1
                have hr₁' := (Rep_transport W₀ R C (α := α₀) (α' := Ty.scalar (.i ty)) (hpins 0 (by simp)) rfl
                  (by rw [hins.1]; rfl) (a.denote env) (cast hX₀ (a.denote env)) (cast_heq _ _).symm m _ w₁).mp hr₁.1
                have hr₃' := (Rep_transport W₀ R C (α := α₁) (α' := Ty.scalar (.i ty)) (hpins 1 (by simp)) rfl
                  (by rw [hins.2]; rfl) (b.denote env) (cast hX₁ (b.denote env)) (cast_heq _ _).symm m _ w₃).mp hr₃.1
                rw [Rep_scalar] at hr₁' hr₃'
                subst hr₁' hr₃'
                simp only [List.cons_append, List.nil_append, List.append_nil, List.cons.injEq, and_true] at hws
                have hword : pval loc (.bin .add (.cmpw .sle wb wa) (.cmpw .slt wb wa)) =
                    UInt64.ofNat (ordTag (cmpOfI ty (cast hX₀ (a.denote env)) (cast hX₁ (b.denote env)))) := by
                  rw [← cmp_word hplat ty hty]
                  simp only [pval, hws.1, hws.2, evalW_eq_boolWord]
                  rfl
                simp only [Rel, List.map_cons, List.map_nil, hword]
                rw [IExpr.denote_call]
                refine RepF.of_rep W₀ R C hres hl hok ?_ fun hpl a ha hf =>
                  (fpW_adt_nofields m _ _ (fun v => by rcases v with _ | _ | _ | v <;> rfl) _ a hf).elim
                refine (Rep_transport W₀ R C hpo (α' := Ty.adt (.builtin .ordering) [] []) rfl
                  (by have := hout; rw [hres] at this; exact this) _
                  (cmpOfI ty (cast hX₀ (a.denote env)) (cast hX₁ (b.denote env))) ?_ m _ _).mpr
                  (Rep_ordering _ m _)
                simp only [callImpl, IExprs.denote, Env.toHList]
                exact (heq_eqRec_type h₂ _).trans (fnApply2 hX₀ hX₁ _ _ _ _ (heq_eqRec_list h₁ _))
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
              have hpl : τ.plain := (checkSig_ok st _ _ _ _ _ hsig).2.2.2.1
              split at h
              · cases h
              split at h
              · cases h
              · rename_i as has
                have hA := ihes st hres hresC ctx hctxb lv args (by fvs_sub) (by simp at hsz; omega) hstd hcala as has ls₀ hls₀
                simp only [CompileL.call, slots, hA.1.2.1, hl, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
                generalize hci : crateInst as.st (ctorName fn) targs cargs = p at h
                obtain ⟨name, st₁⟩ := p
                simp only [callTo] at h
                generalize hf : fresh st₁ l.size = q at h
                obtain ⟨ls, st₂⟩ := q
                try simp only at h
                cases h
                obtain ⟨rfl, hst₁, hn₁⟩ := crateInst_ok R C (hA.1.res hres) (hA.1.resC hresC) _ _ _ hci
                refine ExprRes.congr W₀ R C prog (ExprRes.call W₀ R C prog hW hA
                  (instName R C (ctorName fn) targs cargs) (callImpl (.crate fn) targs cargs inputs τ h₁ h₂)
                  l hpl hl₀ hrun hst₁ hn₁ hf) ?_
                intro fr env m loc hw
                simp only [Rel] at hw ⊢
                rw [IExpr.denote_call]; exact hw
      | continue_ α β e =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          have hl₀ := hl
          rw [layout_eq R C st hres] at hl
          simp only [subst] at hl
          obtain ⟨la, lb, rfl, ha, hb⟩ := layoutAt_cf _ _ _ _ hl
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i ve hve
            have hE := ihe st hres hresC ctx hctxb lv e (by fvs_sub) (by simp at hsz; omega) hstd hcal ve hve la
              (by rw [layout_eq R C st hres]; exact ha)
            simp only [slots, layout_eq R C st hres, hb, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
            cases h
            refine ExprRes.mapOK W₀ R C prog hE _ (fun hp => by simp [hp, List.all_replicate, pureE_word])
              (readsIn_cont _ _ _) ?_
            intro fr env m loc hok hw
            simp only [Rel, IExpr.denote, List.map_cons, List.map_append, List.map_replicate, pval_word] at hw ⊢
            refine RepF.of_rep W₀ R C hres hl₀ hok ?_ fun hpl a ha' hf => ?_
            swap
            · have hpα := (plain_cf _ _ hpl).1
              change fpW m (.cf la lb) (0 :: List.map (pval loc) ve.vals ++ zeros lb.size) a at hf
              rw [fpW_cont_words m la lb _ (rep_len W₀ R C hres hpα (by rw [layout_eq R C st hres]; exact ha) hw.1)] at hf
              exact (hw.2 hpα).2 a ha' hf
            rw [Rep_cont]
            exact ⟨_, hw.1, rfl⟩
      | break_ α β e =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          have hl₀ := hl
          rw [layout_eq R C st hres] at hl
          simp only [subst] at hl
          obtain ⟨la, lb, rfl, ha, hb⟩ := layoutAt_cf _ _ _ _ hl
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · rename_i ve hve
            have hE := ihe st hres hresC ctx hctxb lv e (by fvs_sub) (by simp at hsz; omega) hstd hcal ve hve lb
              (by rw [layout_eq R C st hres]; exact hb)
            simp only [slots, layout_eq R C st hres, ha, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
            cases h
            refine ExprRes.mapOK W₀ R C prog hE _ (fun hp => by simp [hp, List.all_replicate, pureE_word])
              (readsIn_brk _ _ _) ?_
            intro fr env m loc hok hw
            simp only [Rel, IExpr.denote, List.map_cons, List.map_append, List.map_replicate, pval_word] at hw ⊢
            refine RepF.of_rep W₀ R C hres hl₀ hok ?_ fun hpl a ha' hf => ?_
            swap
            · have hpβ := (plain_cf _ _ hpl).2
              change fpW m (.cf la lb) (1 :: zeros la.size ++ List.map (pval loc) ve.vals) a at hf
              rw [fpW_done_words m la lb] at hf
              exact (hw.2 hpβ).2 a ha' hf
            rw [Rep_done]
            exact ⟨_, hw.1, rfl⟩
      | @appVar α _ f a =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          rename_i hplain'
          have hplain : (Ty.arrow α τ).plain := by simpa using hplain'
          split at h
          · cases h
          rename_i lf hlf
          split at h
          · cases h
          rename_i lfun hlfun
          split at h
          · cases h
          rename_i va hva
          have hlfun' := hlfun
          rw [layout_eq R C st hres] at hlfun'
          simp only [subst] at hlfun'
          obtain ⟨hpα, hβ⟩ := plain_arrow α τ hplain
          have hls : ctx[f.toNat]? = some lf := by
            simp only [lookup] at hlf; split at hlf
            · rename_i h'; rw [h']; cases hlf; rfl
            · cases hlf
          have hlfmem : lf ∈ ctx := List.mem_of_getElem? hls
          rcases layoutAt_arrow _ _ _ _ hlfun' with
            ⟨τ', n', hn', le, hβ', hle, hfit, ⟨hbeq, rfl⟩ | ⟨hbeq, hbeq', rfl⟩⟩ |
            ⟨τ', le, hβ', hbeq, hle, rfl⟩ | ⟨τ', le, hβ', hbeq, hle, rfl⟩
          · -- the setter at an index of an array
            rcases hβ with ⟨τ₀, k₀, rfl, hpτ⟩ | ⟨τ₀, rfl, -⟩ | ⟨τ₀, rfl, -⟩
            rotate_left
            · cases hβ'
            · cases hβ'
            simp only [subst, Ty.array.injEq] at hβ'
            obtain ⟨rfl, hk₀⟩ := hβ'
            have hατ : subst R C α = subst R C τ₀ := Ty.eq_of_beq hbeq
            have hlα : layout st.resolve α = .ok le := by rw [layout_eq R C st hres, hατ]; exact hle
            have hE := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstd hcal va hva le hlα
            have hl2 := hl
            rw [layout_eq R C st hres] at hl2
            simp only [subst] at hl2
            rw [hk₀] at hl2
            obtain ⟨_, _, le₂, hlit, hle₂, _, rfl⟩ := layoutAt_array _ _ _ _ hl2
            cases hlit
            rw [hle] at hle₂; cases hle₂
            simp only at h
            split at h
            · rename_i la li
              generalize halloc : allocTo va.st (word (n' * le.size)) = q at h
              obtain ⟨sa, o, st₂⟩ := q
              cases h
              have hfit' : n' * le.size < 2 ^ 64 := by simpa [blockFits] using hfit
              have hn64 : n' < 2 ^ 64 := by
                have h32 : UScalar.cMax .Usize = 4294967295 := (by decide); omega
              have hA := denote_eq_of_subst W₀ R C hατ
              refine ExprRes.congrOK W₀ R C prog (ExprRes.copyStore W₀ R C prog hW hal hctxb (relMono W₀ R C hW _ _ _) hE
                le.size (fun _ env m ws hw => rep_len W₀ R C hres hpα hlα hw.1)
                la li (Or.inl ⟨_, hlfmem, by simp⟩) (Or.inl ⟨_, hlfmem, by simp⟩)
                (word (n' * le.size)) rfl trivial [] rfl (fun _ h => (List.not_mem_nil h).elim)
                (fun _ => n')
                (fun fr env m idx offv we => we = [] ∧
                  ∃ (vv : Std.Array (τ₀.denote (W₀.instW R C).env) (k₀.denote (W₀.instW R C).consts)) (i : Usize),
                    HEq (f.get env) (Std.Array.set vv i) ∧ i.val = idx ∧ (Std.Array.val vv).length = n' ∧
                    offv + n' * le.size ≤ top m ∧
                    ∀ (j : Nat) (hj : j < (Std.Array.val vv).length),
                      RepF (W₀.instW R C) fr m le τ₀ (Std.Array.val vv)[j] (heapWords m (offv + j * le.size) le.size))
                ?_ ?_ halloc) ?_
              · rintro fr env m m' idx offv we hm ⟨hwe, vv, i, hf, hi, hlen, htop, hel⟩
                refine ⟨hwe, vv, i, hf, hi, hlen, Nat.le_trans htop hm.le_top, fun j hj => ?_⟩
                have : (j + 1) * le.size ≤ n' * le.size := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.succ_mul] at this
                rw [heapWords_ext hm (by omega)]
                exact RepF.mono (instW_mono W₀ hW R C) (hel j hj) hm
              · intro fr env s hc
                obtain ⟨ls, hls', hrepF⟩ := hc.repF f (hlv _ (by simp [IExpr.fvs])) hlfun
                rw [hls] at hls'; cases hls'
                have hrep := hrepF.1
                rw [Rep_setter_array] at hrep
                obtain ⟨vv, i, wv, hf, hi, hrv, hws⟩ := hrep
                rw [Rep_block] at hrv
                obtain ⟨offv, rfl, hlen, htop, hel⟩ := hrv
                have hwsO := hws
                simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq,
                  and_true] at hws
                -- the elements, within the setter's footprint
                have helF : ∀ (j : Nat) (hj : j < (Std.Array.val vv).length), RepF (W₀.instW R C) fr s.mem le τ₀
                    (Std.Array.val vv)[j] (heapWords s.mem (offv + j * le.size) le.size) := fun j hj =>
                  RepF.of_rep W₀ R C hres (by rw [layout_eq R C st hres]; exact hle) hc.ok (hel j hj) fun _ a ha hf' =>
                    (hrepF.2 hplain).2 a ha (by
                      rw [hwsO, fpW_setter, List.dropLast_concat, fpW_block_one,
                        toNat_ofNat_lt (by have := hc.ok.1; have := hc.ok.2; omega)]
                      exact Or.inr ⟨j, by omega, hf'⟩)
                exact ⟨i.val, offv, rfl, hws.1, hws.2, by omega, by omega, hfit', htop, rfl, vv, i, hf, rfl, hlen,
                  htop, helF⟩
              · intro fr env m loc hok hw
                obtain ⟨off, idx, offv, wsA, we, hws, hoff, ⟨rfl, vv, i, hf, rfl, hlen, -, hel⟩, hidx, hP, hwA,
                  hothers, hfresh⟩ := hw
                simp only [Rel] at hP ⊢
                rw [hws]
                simp only [IExpr.denote]
                rw [apply_heq_fn hA (f.get env) (Std.Array.set vv i) hf (a.denote env)]
                refine RepF.of_rep W₀ R C hres hl hok ?_ fun hpl a ha hf' => ?_
                swap
                · -- a fresh block: the elements of the container, and the new one
                  rw [fpW_block_one, toNat_ofNat_lt (by have := hok.1; have := hok.2; omega)] at hf'
                  refine elemsFp_fresh hfresh (fun j hj a ha hf'' => ?_) a ha hf'
                  by_cases hji : j = i.val
                  · subst hji; rw [hwA] at hf''; exact (hP.2 hpα).2 a ha hf''
                  · rw [hothers j hj hji] at hf''; exact ((hel j (by omega)).2 hpτ).2 a ha hf''
                refine Rep_set_array _ m le n' τ₀ k₀ vv i offv hlen (fun j hj => (hel j hj).1) _ off hoff ?_ hothers
                rw [hwA]
                exact (Rep_transport W₀ R C hpα hpτ hατ _ _ (cast_heq _ _).symm m le wsA).mp hP.1
            · cases h
          · -- `Array.from_slice`
            rcases hβ with ⟨τ₀, k₀, rfl, hpτ⟩ | ⟨τ₀, rfl, -⟩ | ⟨τ₀, rfl, -⟩
            rotate_left
            · cases hβ'
            · cases hβ'
            simp only [subst, Ty.array.injEq] at hβ'
            obtain ⟨rfl, hk₀⟩ := hβ'
            have hαs : subst R C α = subst R C (.slice τ₀) := Ty.eq_of_beq hbeq'
            have hlα : layout st.resolve α = .ok (.slice le) := by
              rw [layout_eq R C st hres, hαs]; exact layoutAt_slice_ok _ _ _ hle
            have hE := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstd hcal va hva _ hlα
            have hl2 := hl
            rw [layout_eq R C st hres] at hl2
            simp only [subst] at hl2
            rw [hk₀] at hl2
            obtain ⟨_, _, le₂, hlit, hle₂, _, rfl⟩ := layoutAt_array _ _ _ _ hl2
            cases hlit
            rw [hle] at hle₂; cases hle₂
            have hK : (k₀.denote (W₀.instW R C).consts).val = n' := carg_val W₀ R C k₀ n' hn' hk₀
            have hA := denote_eq_of_subst W₀ R C hαs
            have hfit' : n' * le.size < 2 ^ 64 := by simpa [blockFits] using hfit
            have hn64 : n' < 2 ^ 64 := by
              have h32 : UScalar.cMax .Usize = 4294967295 := (by decide); omega
            simp only at h
            split at h
            · rename_i la llo lsub
              split at h
              · rename_i so slen hvals
                simp only [fresh1, allocTo, Pure.pure, Except.pure, Except.ok.injEq] at h
                subst h
                obtain ⟨hsA, hpA, hrA, hrunA⟩ := hE
                rw [hvals] at hpA hrA
                have hpso : pureE so = true ∧ pureE slen = true := by simpa using hpA
                refine ⟨StOK.trans hsA ⟨by dsimp only; omega, rfl, rfl⟩, rfl,
                  fun e' he' => by
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he'
                    subst he'
                    exact Or.inr ⟨by have := hsA.1; omega, show va.st.next + 1 < va.st.next + 1 + 1 from
                      Nat.lt_succ_self _⟩, fun env => ?_⟩
                obtain ⟨NA, hrunA⟩ := hrunA env
                refine ⟨NA + n' * le.size, fun fr s₀ hc hfree => ?_⟩
                obtain ⟨s₁, hrun₁, hfr₁, hw₁⟩ := hrunA fr s₀ hc (by omega)
                have hc₁ := CtxRel_frame W₀ R C hW hctxb hfr₁ hc
                obtain ⟨ls, hls', hrepF⟩ := hc₁.repF f (hlv _ (by simp [IExpr.fvs])) hlfun
                rw [hls] at hls'; cases hls'
                have hrep := hrepF.1
                rw [Rep_back] at hrep
                obtain ⟨arr, lo, sub, wa, hf, hlo, harr, hws⟩ := hrep
                have harr' := harr
                rw [Rep_block] at harr'
                obtain ⟨offA, rfl, hlenA, htopA, helA⟩ := harr'
                simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq,
                  and_true] at hws
                obtain ⟨hla, hllo, hlsub⟩ := hws
                set c := va.st.next with hcdef
                set o := va.st.next + 1 with hodef
                have hpre : ∀ (loc : L.Locals), (∀ y, y ≠ o → y ≠ c → loc y = s₁.loc y) →
                    ∀ e, readsIn ctx st.next va.st.next e → pval loc e = pval s₁.loc e := fun loc hloc e he =>
                  pval_of_frame (hctxb.mono hsA.1) (Nat.le_refl _) (fun x hx => hloc x (by omega) (by omega)) e he
                rw [hvals] at hw₁
                simp only [Rel, List.map_cons, List.map_nil] at hw₁
                have hs' := (Rep_transport W₀ R C hpα (α' := Ty.slice τ₀) hpτ hαs _ (cast hA (a.denote env))
                  (cast_heq _ _).symm s₁.mem _ _).mp hw₁.1
                have hval : (f.get env) (a.denote env) = backFn arr lo sub (cast hA (a.denote env)) :=
                  apply_heq_fn hA (f.get env) (backFn arr lo sub) hf (a.denote env)
                have hcl : ∀ y, y ∈ [la, llo, lsub] → y < st.next := fun y hy => hctxb _ hlfmem y hy
                have hla' : la < st.next := hcl la (by simp)
                have hllo' : llo < st.next := hcl llo (by simp)
                have hlsub' : lsub < st.next := hcl lsub (by simp)
                have hcst : st.next ≤ c := hsA.1
                cases sub with
                | false =>
                  -- the whole array: the slice when it has the length, the captured array otherwise
                  have hpc : pureC (.cmp .eq (.var lsub) (word 0)) = true := rfl
                  have hcv : cval s₁.loc (.cmp .eq (.var lsub) (word 0)) = true := by
                    show L.Cmp.eval .eq (s₁.loc lsub) (UInt64.ofNat 0) = true
                    rw [hlsub]; rfl
                  set s₂ : L.St := s₁.setLoc o (s₁.loc la) with hs₂
                  have hloc₂ : ∀ x, x ≠ o → s₂.loc x = s₁.loc x := fun x hx => by
                    simp only [hs₂, L.St.setLoc, hx, ↓reduceIte]
                  have hso₂ := hpre s₂.loc (fun y hy _ => hloc₂ y hy) so (hrA so (by simp))
                  have hslen₂ := hpre s₂.loc (fun y hy _ => hloc₂ y hy) slen (hrA slen (by simp))
                  set b := L.Cmp.eval .eq (pval s₂.loc slen) (UInt64.ofNat n') with hb
                  let s₃ : L.St := if b then s₂.setLoc o (pval s₂.loc so) else s₂
                  have hrun₂ : RunsTo prog [.set o (.var la), .ite (.cmp .eq slen (word n')) (.set o so) .skip]
                      s₁ .normal s₃ := by
                    refine RunsTo.cons ⟨1, exec_set_of prog 0 o (.var la) s₁ _ (evalE_var la s₁)⟩ ⟨1, ?_⟩
                    show (L.exec prog (0 + 1) (.ite (.cmp .eq slen (word n')) (.set o so) .skip)).run s₂ = _
                    rw [exec_ite_of prog 0 (.cmp .eq slen (word n')) (.set o so) .skip s₂ b
                      (evalC_cmp_of .eq slen (word n') s₂ _ _ (evalE_pure slen hpso.2 s₂) (evalE_const _ s₂))]
                    cases hb' : b
                    · simp only [s₃, hb', Bool.false_eq_true, ↓reduceIte]; rfl
                    · simp only [s₃, hb', ↓reduceIte]; exact exec_set_of prog 0 o so s₂ _ (evalE_pure so hpso.1 s₂)
                  have hmem₃ : s₃.mem = s₁.mem := by simp only [s₃]; split <;> rfl
                  have hloc₃ : ∀ x, x ≠ o → s₃.loc x = s₁.loc x := fun x hx => by
                    simp only [s₃]; split
                    · simp only [L.St.setLoc, hx, ↓reduceIte]; exact hloc₂ x hx
                    · exact hloc₂ x hx
                  have ho₃ : s₃.loc o = if b then pval s₁.loc so else s₁.loc la := by
                    simp only [s₃]; split
                    · simp only [L.St.setLoc, ↓reduceIte, hso₂]
                    · simp only [hs₂, L.St.setLoc, ↓reduceIte]
                  obtain ⟨n₀, hn₀⟩ := RunsTo.ite_true (e := _) hpc hcv hrun₂
                  refine ⟨s₃, RunsTo.append hrun₁ (RunsTo.cons ⟨n₀, hn₀⟩ (RunsTo.nil _ _)),
                    ⟨hmem₃ ▸ hfr₁.1, by rw [hmem₃]; have := hfr₁.2.1; omega, fun x hx => ?_⟩, ?_⟩
                  · rw [hloc₃ x (by omega)]; exact hfr₁.2.2 x hx
                  · simp only [Rel, List.map_cons, List.map_nil, pval, ho₃, hmem₃, IExpr.denote, hval]
                    rw [show backFn arr lo false (cast hA (a.denote env)) =
                      Std.Array.from_slice arr (cast hA (a.denote env)) from rfl, hla]
                    have hr := Rep_from_slice hplat _ s₁.mem le n' τ₀ k₀ hK arr _ harr _ _ _ hs'
                    have hbeq : b = decide (pval s₁.loc slen = UInt64.ofNat n') := by
                      rw [hb, hslen₂]; simp only [L.Cmp.eval]
                      by_cases hh : pval s₁.loc slen = UInt64.ofNat n' <;> simp [hh]
                    rw [hbeq]
                    by_cases hc' : pval s₁.loc slen = UInt64.ofNat n'
                    · -- the slice's block
                      simp only [hc', decide_true, ↓reduceIte] at hr ⊢
                      refine RepF.of_rep W₀ R C hres hl hfr₁.1.ok hr fun hpl a ha hf' => (hw₁.2 hpα).2 a ha ?_
                      rw [hc', fpW_slice_two _ _ _ _ (by have h32 : UScalar.cMax .Usize = 4294967295 := (by decide); omega)]
                      rwa [fpW_block_one] at hf'
                    · -- the array the borrow captured
                      simp only [hc', decide_false, Bool.false_eq_true, ↓reduceIte] at hr ⊢
                      refine RepF.of_rep W₀ R C hres hl hfr₁.1.ok hr fun hpl a ha hf' => (hrepF.2 hplain).2 a ha ?_
                      rw [fpW_back]
                      simp only [List.map_cons, List.map_nil, List.dropLast_cons₂, List.dropLast_singleton, hla]
                      exact hf'
                | true =>
                  -- a sub-slice: a fresh block, the array, the slice from `lo`
                  have hpc : pureC (.cmp .eq (.var lsub) (word 0)) = true := rfl
                  have hcv : cval s₁.loc (.cmp .eq (.var lsub) (word 0)) = false := by
                    show L.Cmp.eval .eq (s₁.loc lsub) (UInt64.ofNat 0) = false
                    rw [hlsub]; rfl
                  rw [Rep_slice] at hs'
                  obtain ⟨offS, hwsS, htopS, helS⟩ := hs'
                  simp only [List.cons.injEq, and_true] at hwsS
                  obtain ⟨hsoS, hslenS⟩ := hwsS
                  have hok₁ := hfr₁.1.ok
                  have hfree₁ := hfr₁.free_le
                  have hlenS := slice_length_lt hplat (cast hA (a.denote env))
                  have hfreeN : n' * le.size ≤ free s₁.mem := by omega
                  have hlon : lo ≤ n' := hlenA ▸ hlo
                  have hco : c ≠ o := by omega
                  have hlao : la ≠ o := by omega
                  have hlloo : llo ≠ o := by omega
                  have hlloc : llo ≠ c := by omega
                  obtain ⟨s', hrun₂, ho', hloc', hext', htop', hwords'⟩ := exec_backSub prog hal c o la llo
                    hco so slen hpso.1 hpso.2 n' le.size hn64 hfit' s₁ hok₁
                    hfreeN offA lo offS _ hla hllo hlon hsoS
                    hslenS hlenS htopA htopS hlao hlloo hlloc
                    (fun loc hloc => ⟨hpre loc hloc so (hrA so (by simp)), hpre loc hloc slen (hrA slen (by simp))⟩)
                  obtain ⟨n₀, hn₀⟩ := RunsTo.ite_false (t := _) hpc hcv hrun₂
                  refine ⟨s', RunsTo.append hrun₁ (RunsTo.cons ⟨n₀, hn₀⟩ (RunsTo.nil _ _)),
                    Frame.trans hfr₁ ⟨hext', by omega, fun x hx => hloc' x
                      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_trans hcst (Nat.le_succ _))))
                      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx hcst))⟩ (Nat.le_refl _), ?_⟩
                  simp only [Rel, List.map_cons, List.map_nil, pval, ho', IExpr.denote, hval]
                  have hlen' : (List.setSlice! (Std.Array.val arr) lo
                      (Slice.val (cast hA (a.denote env)))).length = (k₀.denote (W₀.instW R C).consts).val := by
                    rw [List.length_setSlice!, Std.Array.length_eq]
                  have hr : Rep (W₀.instW R C) s'.mem (.block le n') (.array τ₀ k₀)
                      (Std.Array.from (List.setSlice! (Std.Array.val arr) lo (Slice.val (cast hA (a.denote env)))) hlen')
                      [UInt64.ofNat (top s₁.mem)] :=
                    Rep_setSlice_array _ s'.mem le n' τ₀ k₀ arr _ lo hlenA
                      (fun j => heapWords s₁.mem (offA + j * le.size) le.size)
                      (fun j => heapWords s₁.mem (offS + j * le.size) le.size)
                      (fun j hj => Rep_mono (instW_mono W₀ hW R C) hext' (helA j hj))
                      (fun j hj => Rep_mono (instW_mono W₀ hW R C) hext' (helS j hj))
                      (top s₁.mem) (by omega) (fun j hj => by rw [hwords' j hj]) hlen'
                  have hfx : backFn arr lo true (cast hA (a.denote env)) =
                      Std.Array.from (List.setSlice! (Std.Array.val arr) lo (Slice.val (cast hA (a.denote env)))) hlen' := rfl
                  rw [hfx]
                  -- the elements of the array and of the slice avoid the frame
                  have hle' : layout st.resolve τ₀ = .ok le := by rw [layout_eq R C st hres]; exact hle
                  have helAF : ∀ (j : Nat) (hj : j < (Std.Array.val arr).length), RepF (W₀.instW R C) fr s₁.mem le τ₀
                      (Std.Array.val arr)[j] (heapWords s₁.mem (offA + j * le.size) le.size) := fun j hj =>
                    RepF.of_rep W₀ R C hres hle' hok₁ (helA j hj) fun _ a ha hf' =>
                      (hrepF.2 hplain).2 a ha (by
                        rw [fpW_back]
                        simp only [List.map_cons, List.map_nil, List.dropLast_cons₂, List.dropLast_singleton, hla]
                        rw [fpW_block_one, toNat_ofNat_lt (by have := hok₁.1; have := hok₁.2; omega)]
                        exact Or.inr ⟨j, by omega, hf'⟩)
                  have helSF : ∀ (j : Nat) (hj : j < (Slice.val (cast hA (a.denote env))).length),
                      RepF (W₀.instW R C) fr s₁.mem le τ₀ (Slice.val (cast hA (a.denote env)))[j]
                        (heapWords s₁.mem (offS + j * le.size) le.size) := fun j hj =>
                    RepF.of_rep W₀ R C hres hle' hok₁ (helS j hj) fun _ a ha hf' =>
                      (hw₁.2 hpα).2 a ha (by
                        rw [hsoS, hslenS, fpW_slice_two _ _ _ _ hlenS, toNat_ofNat_lt (by
                          have := hok₁.1; have := hok₁.2; omega)]
                        exact Or.inr ⟨j, hj, hf'⟩)
                  have hfresh : ∀ a, fr a → a < top s₁.mem := fun a ha =>
                    Nat.lt_of_lt_of_le (hc.below a ha) hfr₁.1.le_top
                  refine RepF.of_rep W₀ R C hres hl hext'.ok hr fun hpl a ha hf' => ?_
                  rw [fpW_block_one, toNat_ofNat_lt (by have := hext'.ok.1; have := hext'.ok.2; omega)] at hf'
                  refine elemsFp_fresh hfresh (fun j hj a ha hf'' => ?_) a ha hf'
                  rw [hwords' j hj] at hf''
                  split at hf''
                  · rename_i hm
                    exact ((RepF.mono (instW_mono W₀ hW R C) (helSF (j - lo) (by omega)) hext').2 hpτ).2 a ha hf''
                  · exact ((RepF.mono (instW_mono W₀ hW R C) (helAF j (by omega)) hext').2 hpτ).2 a ha hf''
              · cases h
            · cases h
          · -- the setter at an index of a slice
            rcases hβ with ⟨τ₀, k₀, rfl, -⟩ | ⟨τ₀, rfl, hpτ⟩ | ⟨τ₀, rfl, -⟩
            · cases hβ'
            rotate_left
            · cases hβ'
            simp only [subst, Ty.slice.injEq] at hβ'
            subst hβ'
            have hατ : subst R C α = subst R C τ₀ := Ty.eq_of_beq hbeq
            have hlα : layout st.resolve α = .ok le := by rw [layout_eq R C st hres, hατ]; exact hle
            have hE := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstd hcal va hva le hlα
            have hl2 := hl
            rw [layout_eq R C st hres] at hl2
            simp only [subst] at hl2
            obtain ⟨le₂, hle₂, rfl⟩ := layoutAt_slice _ _ _ hl2
            rw [hle] at hle₂; cases hle₂
            simp only at h
            split at h
            · rename_i la llen li
              generalize halloc : allocTo va.st (.bin .mul (.var llen) (word le.size)) = q at h
              obtain ⟨sa, o, st₂⟩ := q
              cases h
              have hA := denote_eq_of_subst W₀ R C hατ
              have hlen_of : ∀ env (vv : Slice (τ₀.denote (W₀.instW R C).env)) (i : Usize),
                  HEq (f.get env) (Slice.set vv i) →
                  (Slice.val ((f.get env) (a.denote env))).length = (Slice.val vv).length := by
                intro env vv i hf
                rw [apply_heq_fn hA (f.get env) (Slice.set vv i) hf (a.denote env), Slice.set_val_eq, List.length_set]
              refine ExprRes.congrOK W₀ R C prog (ExprRes.copyStore W₀ R C prog hW hal hctxb (relMono W₀ R C hW _ _ _) hE
                le.size (fun _ env m ws hw => rep_len W₀ R C hres hpα hlα hw.1)
                la li (Or.inl ⟨_, hlfmem, by simp⟩) (Or.inl ⟨_, hlfmem, by simp⟩)
                (.bin .mul (.var llen) (word le.size)) (by simp [pureE, pureE_word])
                ⟨Or.inl ⟨_, hlfmem, by simp⟩, trivial⟩
                [.var llen] rfl (fun e he => by
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                  subst he; exact Or.inl ⟨_, hlfmem, by simp⟩)
                (fun env => (Slice.val ((f.get env) (a.denote env))).length)
                (fun fr env m idx offv we =>
                  ∃ (vv : Slice (τ₀.denote (W₀.instW R C).env)) (i : Usize),
                    HEq (f.get env) (Slice.set vv i) ∧ i.val = idx ∧ we = [UInt64.ofNat (Slice.val vv).length] ∧
                    offv + (Slice.val vv).length * le.size ≤ top m ∧
                    ∀ (j : Nat) (hj : j < (Slice.val vv).length),
                      RepF (W₀.instW R C) fr m le τ₀ (Slice.val vv)[j] (heapWords m (offv + j * le.size) le.size))
                ?_ ?_ halloc) ?_
              · rintro fr env m m' idx offv we hm ⟨vv, i, hf, hi, hwe, htop, hel⟩
                refine ⟨vv, i, hf, hi, hwe, Nat.le_trans htop hm.le_top, fun j hj => ?_⟩
                have : (j + 1) * le.size ≤ (Slice.val vv).length * le.size := Nat.mul_le_mul_right _ hj
                rw [Nat.succ_mul] at this
                rw [heapWords_ext hm (by omega)]
                exact RepF.mono (instW_mono W₀ hW R C) (hel j hj) hm
              · intro fr env s hc
                obtain ⟨ls, hls', hrepF⟩ := hc.repF f (hlv _ (by simp [IExpr.fvs])) hlfun
                rw [hls] at hls'; cases hls'
                have hrep := hrepF.1
                rw [Rep_setter_slice] at hrep
                obtain ⟨vv, i, wv, hf, hi, hrv, hws⟩ := hrep
                rw [Rep_slice] at hrv
                obtain ⟨offv, rfl, htop, hel⟩ := hrv
                have hwsO := hws
                simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq,
                  and_true] at hws
                have hcnt := hlen_of env vv i hf
                have hok := hc.1
                have hfit : (Slice.val vv).length * le.size < 2 ^ 64 := by
                  have := hok.1; have := hok.2; omega
                have h64 := slice_length_lt hplat vv
                refine ⟨i.val, offv, ?_, hws.1, hws.2.2, by rw [hcnt]; exact hi, by omega, by rw [hcnt]; exact hfit,
                  by rw [hcnt]; exact htop, vv, i, hf, rfl, ?_, htop, fun j hj =>
                  RepF.of_rep W₀ R C hres (by rw [layout_eq R C st hres]; exact hle) hc.ok (hel j hj) fun _ a ha hf' =>
                    (hrepF.2 hplain).2 a ha (by
                      rw [hwsO, fpW_setter, List.dropLast_concat, fpW_slice_two _ _ _ _ h64,
                        toNat_ofNat_lt (by have := hok.1; have := hok.2; omega)]
                      exact Or.inr ⟨j, hj, hf'⟩)⟩
                · simp only [pval, hws.2.1, hcnt, L.BinOp.eval, pval_word, UInt64.ofNat_mul]
                · simp only [List.map_cons, List.map_nil, pval, hws.2.1]
              · intro fr env m loc hok hw
                obtain ⟨off, idx, offv, wsA, we, hws, hoff, ⟨vv, i, hf, rfl, rfl, -, hel⟩, hidx, hP, hwA,
                  hothers, hfresh⟩ := hw
                have hcnt := hlen_of env vv i hf
                simp only [hcnt] at hoff hothers
                simp only [Rel] at hP ⊢
                rw [hws]
                simp only [IExpr.denote]
                rw [apply_heq_fn hA (f.get env) (Slice.set vv i) hf (a.denote env)]
                refine RepF.of_rep W₀ R C hres hl hok ?_ fun hpl a ha hf' => ?_
                swap
                · -- a fresh block: the elements of the container, and the new one
                  rw [fpW_slice_two _ _ _ _ (slice_length_lt hplat vv), toNat_ofNat_lt (by have := hok.1; have := hok.2; omega)] at hf'
                  refine elemsFp_fresh hfresh (fun j hj a ha hf'' => ?_) a ha hf'
                  by_cases hji : j = i.val
                  · subst hji; rw [hwA] at hf''; exact (hP.2 hpα).2 a ha hf''
                  · rw [hothers j hj hji] at hf''; exact ((hel j hj).2 hpτ).2 a ha hf''
                refine Rep_set_slice _ m le τ₀ vv i offv (fun j hj => (hel j hj).1) _ off hoff ?_ hothers
                rw [hwA]
                exact (Rep_transport W₀ R C hpα hpτ hατ _ _ (cast_heq _ _).symm m le wsA).mp hP.1
            · cases h
          · -- the setter at an index of a vec
            rcases hβ with ⟨τ₀, k₀, rfl, -⟩ | ⟨τ₀, rfl, -⟩ | ⟨τ₀, rfl, hpτ⟩
            · cases hβ'
            · cases hβ'
            simp only [subst, substs, List.map_nil, Ty.adt.injEq, List.cons.injEq, and_true, true_and] at hβ'
            subst hβ'
            have hατ : subst R C α = subst R C τ₀ := Ty.eq_of_beq hbeq
            have hlα : layout st.resolve α = .ok le := by rw [layout_eq R C st hres, hατ]; exact hle
            have hE := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstd hcal va hva le hlα
            have hl2 := hl
            rw [layout_eq R C st hres] at hl2
            simp only [subst] at hl2
            rcases layoutAt_adt _ _ _ _ _ hl2 with ⟨τ'', le₂, -, htg, -, hle₂, rfl⟩ | ⟨_, _, hTi, -⟩ |
              ⟨hne, -⟩
            rotate_left
            · cases hTi
            · exact absurd rfl hne
            simp only [substs, List.cons.injEq, and_true] at htg
            subst htg
            rw [hle] at hle₂; cases hle₂
            simp only at h
            split at h
            · rename_i la llen li
              generalize halloc : allocTo va.st (.bin .mul (.var llen) (word le.size)) = q at h
              obtain ⟨sa, o, st₂⟩ := q
              cases h
              have hA := denote_eq_of_subst W₀ R C hατ
              have hlen_of : ∀ env (vv : alloc.vec.Vec (τ₀.denote (W₀.instW R C).env)) (i : Usize),
                  HEq (f.get env) (alloc.vec.Vec.set vv i) →
                  (alloc.vec.Vec.val ((f.get env) (a.denote env))).length = (alloc.vec.Vec.val vv).length := by
                intro env vv i hf
                rw [apply_heq_fn hA (f.get env) (alloc.vec.Vec.set vv i) hf (a.denote env), alloc.vec.Vec.set_val_eq, List.length_set]
              refine ExprRes.congrOK W₀ R C prog (ExprRes.copyStore W₀ R C prog hW hal hctxb (relMono W₀ R C hW _ _ _) hE
                le.size (fun _ env m ws hw => rep_len W₀ R C hres hpα hlα hw.1)
                la li (Or.inl ⟨_, hlfmem, by simp⟩) (Or.inl ⟨_, hlfmem, by simp⟩)
                (.bin .mul (.var llen) (word le.size)) (by simp [pureE, pureE_word])
                ⟨Or.inl ⟨_, hlfmem, by simp⟩, trivial⟩
                [.var llen] rfl (fun e he => by
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                  subst he; exact Or.inl ⟨_, hlfmem, by simp⟩)
                (fun env => (alloc.vec.Vec.val ((f.get env) (a.denote env))).length)
                (fun fr env m idx offv we =>
                  ∃ (vv : alloc.vec.Vec (τ₀.denote (W₀.instW R C).env)) (i : Usize),
                    HEq (f.get env) (alloc.vec.Vec.set vv i) ∧ i.val = idx ∧ we = [UInt64.ofNat (alloc.vec.Vec.val vv).length] ∧
                    offv + (alloc.vec.Vec.val vv).length * le.size ≤ top m ∧
                    ∀ (j : Nat) (hj : j < (alloc.vec.Vec.val vv).length),
                      RepF (W₀.instW R C) fr m le τ₀ (alloc.vec.Vec.val vv)[j] (heapWords m (offv + j * le.size) le.size))
                ?_ ?_ halloc) ?_
              · rintro fr env m m' idx offv we hm ⟨vv, i, hf, hi, hwe, htop, hel⟩
                refine ⟨vv, i, hf, hi, hwe, Nat.le_trans htop hm.le_top, fun j hj => ?_⟩
                have : (j + 1) * le.size ≤ (alloc.vec.Vec.val vv).length * le.size := Nat.mul_le_mul_right _ hj
                rw [Nat.succ_mul] at this
                rw [heapWords_ext hm (by omega)]
                exact RepF.mono (instW_mono W₀ hW R C) (hel j hj) hm
              · intro fr env s hc
                obtain ⟨ls, hls', hrepF⟩ := hc.repF f (hlv _ (by simp [IExpr.fvs])) hlfun
                rw [hls] at hls'; cases hls'
                have hrep := hrepF.1
                rw [Rep_setter_vec] at hrep
                obtain ⟨vv, i, wv, hf, hi, hrv, hws⟩ := hrep
                rw [Rep_vec] at hrv
                obtain ⟨offv, rfl, htop, hel⟩ := hrv
                have hwsO := hws
                simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq,
                  and_true] at hws
                have hcnt := hlen_of env vv i hf
                have hok := hc.1
                have hfit : (alloc.vec.Vec.val vv).length * le.size < 2 ^ 64 := by
                  have := hok.1; have := hok.2; omega
                have h64 : (alloc.vec.Vec.val vv).length < 2 ^ 64 := slice_length_lt hplat vv.slice
                refine ⟨i.val, offv, ?_, hws.1, hws.2.2, by rw [hcnt]; exact hi, by omega, by rw [hcnt]; exact hfit,
                  by rw [hcnt]; exact htop, vv, i, hf, rfl, ?_, htop, fun j hj =>
                  RepF.of_rep W₀ R C hres (by rw [layout_eq R C st hres]; exact hle) hc.ok (hel j hj) fun _ a ha hf' =>
                    (hrepF.2 hplain).2 a ha (by
                      rw [hwsO, fpW_setter, List.dropLast_concat, fpW_slice_two _ _ _ _ h64,
                        toNat_ofNat_lt (by have := hok.1; have := hok.2; omega)]
                      exact Or.inr ⟨j, hj, hf'⟩)⟩
                · simp only [pval, hws.2.1, hcnt, L.BinOp.eval, pval_word, UInt64.ofNat_mul]
                · simp only [List.map_cons, List.map_nil, pval, hws.2.1]
              · intro fr env m loc hok hw
                obtain ⟨off, idx, offv, wsA, we, hws, hoff, ⟨vv, i, hf, rfl, rfl, -, hel⟩, hidx, hP, hwA,
                  hothers, hfresh⟩ := hw
                have hcnt := hlen_of env vv i hf
                simp only [hcnt] at hoff hothers
                simp only [Rel] at hP ⊢
                rw [hws]
                simp only [IExpr.denote]
                rw [apply_heq_fn hA (f.get env) (alloc.vec.Vec.set vv i) hf (a.denote env)]
                refine RepF.of_rep W₀ R C hres hl hok ?_ fun hpl a ha hf' => ?_
                swap
                · -- a fresh block: the elements of the container, and the new one
                  rw [fpW_slice_two m le _ (alloc.vec.Vec.val vv).length (slice_length_lt hplat vv.slice), toNat_ofNat_lt (by have := hok.1; have := hok.2; omega)] at hf'
                  refine elemsFp_fresh hfresh (fun j hj a ha hf'' => ?_) a ha hf'
                  by_cases hji : j = i.val
                  · subst hji; rw [hwA] at hf''; exact (hP.2 hpα).2 a ha hf''
                  · rw [hothers j hj hji] at hf''; exact ((hel j hj).2 hpτ).2 a ha hf''
                refine Rep_set_vec _ m le τ₀ vv i offv (fun j hj => (hel j hj).1) _ off hoff ?_ hothers
                rw [hwA]
                exact (Rep_transport W₀ R C hpα hpτ hατ _ _ (cast_heq _ _).symm m le wsA).mp hP.1
            · cases h
      | array τ n hn es =>
          simp only [IExpr.std] at hstd
          simp only [IExpr.callees] at hcal
          simp only [expr, Bind.bind, Except.bind] at h
          split at h
          · cases h
          rename_i hplτ'
          have hplτ : τ.plain := by simpa using hplτ'
          split at h
          · cases h
          · rename_i kk hkk
            split at h
            · cases h
            · rename_i hfit
              split at h
              · cases h
              · rename_i as has
                generalize halloc : allocTo as.st (word (n * kk)) = q at h
                obtain ⟨sa, o, st₂⟩ := q
                simp only [Pure.pure, Except.pure] at h
                cases h
                have hl₀ := hl
                rw [layout_eq R C st hres] at hl
                simp only [subst, substCArg] at hl
                obtain ⟨n', hn', le, hlit, hle, hfit', rfl⟩ := layoutAt_array _ _ _ _ hl
                cases hlit
                have hkk' : kk = le.size := by
                  simp only [slots, Bind.bind, Except.bind, layout_eq R C st hres, hle, Pure.pure, Except.pure,
                    Except.ok.injEq] at hkk
                  exact hkk.symm
                subst hkk'
                have hlsR : layoutsAt (layoutF (maxDepth - 1)) (substs R C (List.replicate n τ)) = .ok (List.replicate n le) := by
                  rw [substs_eq_map, List.map_replicate]; exact layoutsAt_replicate _ _ _ hle n
                have hA := ihes st hres hresC ctx hctxb lv es (by fvs_sub) (by simp at hsz; omega) hstd hcal as has
                  (List.replicate n le) hlsR
                have hfit'' : n * le.size < 2 ^ 64 := by simpa [blockFits] using hfit'
                refine ExprRes.congrOK W₀ R C prog (ExprRes.allocBlock W₀ R C prog hW hal hctxb (RelEnv.mono W₀ R C hW _ _ _)
                  hA n le.size hfit'' (by have := hn; have h32 : UScalar.cMax .Usize = 4294967295 := (by decide); omega)
                  (fun vals i => (vals.drop (i * le.size)).take le.size)
                  (fun ws i => (ws.drop (i * le.size)).take le.size)
                  (fun vals loc i => by simp [List.map_take, List.map_drop])
                  (fun vals i e he => List.mem_of_mem_drop (List.mem_of_mem_take he)) ?_ halloc) ?_
                · intro fr env m ws hw i hi
                  obtain ⟨hlen, -⟩ := RepEnv_replicate (W₀.instW R C) m le τ
                    (fun x w hx => rep_len W₀ R C hres hplτ (by rw [layout_eq R C st hres]; exact hle) hx) n _ ws (RepEnvF.toRepEnv hw)
                  simp only [List.length_take, List.length_drop, hlen]
                  have : (i + 1) * le.size ≤ n * le.size := Nat.mul_le_mul_right _ hi
                  rw [Nat.succ_mul] at this
                  omega
                · intro fr env m loc hok hw
                  obtain ⟨off, wsA, hws, hoff, hP, hchunks, hfresh⟩ := hw
                  simp only [Rel, IExpr.denote]
                  refine RepF.of_rep W₀ R C hres hl₀ hok ?_ fun hpl a ha hf => ?_
                  swap
                  · -- a fresh block of the elements
                    rw [hws, fpW_block_one, toNat_ofNat_lt (by have := hok.1; have := hok.2; omega)] at hf
                    refine elemsFp_fresh hfresh (fun i hi a ha hf' => ?_) a ha hf
                    rw [hchunks i hi] at hf'
                    refine RepEnvF.avoid W₀ R C hP (plainB_of_getElem _ fun j hj => by simpa using hplτ) hlsR a ha
                      (fpWs_get m _ _ i (by simpa using hi) a ?_)
                    simpa [List.take_replicate, Nat.min_eq_left (Nat.le_of_lt hi)] using hf'
                  obtain ⟨hlen, helems⟩ := RepEnv_replicate (W₀.instW R C) m le τ
                    (fun x w hx => rep_len W₀ R C hres hplτ (by rw [layout_eq R C st hres]; exact hle) hx) n _ wsA (RepEnvF.toRepEnv hP)
                  have hval : (Std.Array.val (Env.toArray hn (es.denote env) :
                      (Ty.array τ (.lit n hn)).denote (W₀.instW R C).env)) = Env.ofReplicate (es.denote env) := by
                    simp only [Env.toArray, Array.make_val]
                  refine Rep_block_intro (W₀.instW R C) m le n τ (.lit n hn) (Env.toArray hn (es.denote env)) _ off hws
                    (by rw [hval, Env.ofReplicate_length]) hoff (fun i hi => ?_)
                  rw [hchunks i (by rw [hval, Env.ofReplicate_length] at hi; exact hi)]
                  have := helems i (by rw [hval] at hi; exact hi)
                  simp only [hval]
                  exact this
    · intro st hres hresC ctx hctxb lv Γ tys es hlv hsz hstd hcal v h ls hls
      cases es with
      | nil =>
        simp only [exprs, Pure.pure, Except.pure] at h
        cases h
        obtain rfl := layoutsAt_nil _ _ hls
        exact ExprRes.pure W₀ R C prog st ctx [] rfl (fun _ h => (List.not_mem_nil h).elim)
          (fun _ _ _ _ => by simp only [RelEnv, List.map, IExprs.denote, RepEnvF])
      | cons e es =>
        simp only [IExprs.std] at hstd
        simp only [IExprs.callees] at hcal
        simp only [substs] at hls
        obtain ⟨l, ls', rfl, hl, hls'⟩ := layoutsAt_cons _ _ _ _ hls
        simp only [exprs, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i ve hve
          have hE := ihe st hres hresC ctx hctxb lv e (by fvs_sub) (by simp at hsz; omega) hstd.1 hcal.1 ve hve l
            (by rw [layout_eq R C st hres]; exact hl)
          split at h
          · cases h
          · rename_i ves hves
            have hES := ihes ve.st (hE.1.res hres) (hE.1.resC hresC) ctx (hctxb.mono hE.1.1) lv es (by fvs_sub)
              (by simp at hsz; omega) hstd.2 hcal.2 ves hves ls' hls'
            simp only [Pure.pure, Except.pure] at h
            cases h
            refine ExprRes.seq2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hE hES _ ?_ ?_ ?_
            · intro hpe hpes; simp [hpe, hpes]
            · intro hre hrs e' he'
              rcases List.mem_append.mp he' with h' | h'
              · exact hre e' h'
              · exact hrs e' h'
            · intro fr env m loc hwe hwes
              simp only [Rel, RelEnv, List.map_append, IExprs.denote, RepEnv] at hwe hwes ⊢
              exact ⟨_, _, hwe, hwes, rfl⟩
    · intro st hres hresC ctx hctxb lv Γ c hlv hsz hstd hcal cnd st' ss h
      cases c with
      | bool b =>
        simp only [ICond.std] at hstd
        simp only [ICond.callees] at hcal
        simp only [CompileL.cond, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i vb hvb
          have hB := ihe st hres hresC ctx hctxb lv b (by fvs_sub) (by simp at hsz; omega) hstd hcal vb hvb .word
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
            · rw [hb']; intro fr env m loc hwb
              simp only [List.map] at hwb
              rw [rel_bool] at hwb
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
          have hC := ihc st hres hresC ctx hctxb lv c (by fvs_sub) (by simp at hsz; omega) hstd hcal c' st₁ ss₁ hr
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
            · rename_i hwd
              obtain ⟨ty, rfl, hw, hsgn⟩ := cmpWide_ty R C st hres α hcmp hwd
              have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva (.limbs 2)
                (layout_wide R C st hres ty hw)
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                (by simp at hsz; omega) hstdb hcal.2 vb hvb (.limbs 2) (layout_wide R C va.st (hA.1.res hres) ty hw)
              simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
              cases h
              refine CondRes.of2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
              · intro hpa hpb
                have hpa' := List.all_eq_true.mp hpa
                have hpb' := List.all_eq_true.mp hpb
                first
                  | exact condP_pure _ (cmpWideC_closed closed_pure _ _ _ _ hpa' hpb')
                  | exact condP_pure _ (cmpWideC_closed closed_pure _ _ _ _ hpb' hpa')
              · intro hra hrb
                first
                  | exact condP_reads _ _ _ _ (cmpWideC_closed (closed_reads _ _ _) _ _ _ _ hra hrb)
                  | exact condP_reads _ _ _ _ (cmpWideC_closed (closed_reads _ _ _) _ _ _ _ hrb hra)
              · intro fr env m loc hwa hwb
                rw [rel_limbs] at hwa hwb
                simp only [ICond.denote]
                rw [cmpWideC_eq, cval_eqC, hwa, hwb]
                exact wide_eq_words ty hw _ _ _ _ _ rfl rfl
            · split at h
              · cases h
              · rename_i sg hsg
                have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
                have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
                have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                  (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
                split at h
                · cases h
                · rename_i r hr
                  obtain ⟨a', b', st₁, ss₁⟩ := r
                  obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                  simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
                  cases h
                  refine CondRes.of2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
                  · rw [ha', hb']; intro hpa hpb
                    simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                    simp [pureC, hpa, hpb]
                  · rw [ha', hb']; intro hra hrb
                    exact readsInC_cmp _ _ _ (hra _ (List.mem_singleton_self _)) (hrb _ (List.mem_singleton_self _))
                  · rw [ha', hb']; intro fr env m loc hwa hwb
                    simp only [List.map] at hwa hwb
                    simp only [cval, ICond.denote]
                    exact cmp_eq_words hplat W₀ R C st hres α hcmp sg hsg _ _ _ _ _ m hwa.1 hwb.1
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
            · rename_i hwd
              obtain ⟨ty, rfl, hw, hsgn⟩ := cmpWide_ty R C st hres α hcmp hwd
              have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva (.limbs 2)
                (layout_wide R C st hres ty hw)
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                (by simp at hsz; omega) hstdb hcal.2 vb hvb (.limbs 2) (layout_wide R C va.st (hA.1.res hres) ty hw)
              simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
              cases h
              refine CondRes.of2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
              · intro hpa hpb
                have hpa' := List.all_eq_true.mp hpa
                have hpb' := List.all_eq_true.mp hpb
                first
                  | exact condP_pure _ (cmpWideC_closed closed_pure _ _ _ _ hpa' hpb')
                  | exact condP_pure _ (cmpWideC_closed closed_pure _ _ _ _ hpb' hpa')
              · intro hra hrb
                first
                  | exact condP_reads _ _ _ _ (cmpWideC_closed (closed_reads _ _ _) _ _ _ _ hra hrb)
                  | exact condP_reads _ _ _ _ (cmpWideC_closed (closed_reads _ _ _) _ _ _ _ hrb hra)
              · intro fr env m loc hwa hwb
                rw [rel_limbs] at hwa hwb
                simp only [ICond.denote]
                rw [hsgn, cmpWideC_lt, cval_ltC, hwa, hwb]
                exact wide_lt_words W₀ R C ty hw ord hord _ _ _ _ _ rfl rfl
            · split at h
              · cases h
              · rename_i sg hsg
                have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
                have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
                have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                  (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
                split at h
                · cases h
                · rename_i r hr
                  obtain ⟨a', b', st₁, ss₁⟩ := r
                  obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                  simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
                  cases h
                  refine CondRes.of2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
                  · rw [ha', hb']; intro hpa hpb
                    simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                    simp [pureC, hpa, hpb]
                  · rw [ha', hb']; intro hra hrb
                    exact readsInC_cmp _ _ _ (hra _ (List.mem_singleton_self _)) (hrb _ (List.mem_singleton_self _))
                  · rw [ha', hb']; intro fr env m loc hwa hwb
                    simp only [List.map] at hwa hwb
                    simp only [cval, ICond.denote]
                    exact cmp_lt_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ m hwa.1 hwb.1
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
            · rename_i hwd
              obtain ⟨ty, rfl, hw, hsgn⟩ := cmpWide_ty R C st hres α hcmp hwd
              have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva (.limbs 2)
                (layout_wide R C st hres ty hw)
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                (by simp at hsz; omega) hstdb hcal.2 vb hvb (.limbs 2) (layout_wide R C va.st (hA.1.res hres) ty hw)
              simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
              cases h
              refine CondRes.of2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
              · intro hpa hpb
                have hpa' := List.all_eq_true.mp hpa
                have hpb' := List.all_eq_true.mp hpb
                first
                  | exact condP_pure _ (cmpWideC_closed closed_pure _ _ _ _ hpa' hpb')
                  | exact condP_pure _ (cmpWideC_closed closed_pure _ _ _ _ hpb' hpa')
              · intro hra hrb
                first
                  | exact condP_reads _ _ _ _ (cmpWideC_closed (closed_reads _ _ _) _ _ _ _ hra hrb)
                  | exact condP_reads _ _ _ _ (cmpWideC_closed (closed_reads _ _ _) _ _ _ _ hrb hra)
              · intro fr env m loc hwa hwb
                rw [rel_limbs] at hwa hwb
                simp only [ICond.denote]
                rw [hsgn, cmpWideC_le]
                simp only [cval]
                rw [cval_ltC, hwa, hwb]
                exact wide_le_words W₀ R C ty hw ord hord _ _ _ _ _ rfl rfl
            · split at h
              · cases h
              · rename_i sg hsg
                have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
                have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
                have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                  (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
                split at h
                · cases h
                · rename_i r hr
                  obtain ⟨a', b', st₁, ss₁⟩ := r
                  obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                  simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
                  cases h
                  refine CondRes.of2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
                  · rw [ha', hb']; intro hpa hpb
                    simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                    simp [pureC, hpa, hpb]
                  · rw [ha', hb']; intro hra hrb
                    exact readsInC_cmp _ _ _ (hra _ (List.mem_singleton_self _)) (hrb _ (List.mem_singleton_self _))
                  · rw [ha', hb']; intro fr env m loc hwa hwb
                    simp only [List.map] at hwa hwb
                    simp only [cval, ICond.denote]
                    exact cmp_le_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ m hwa.1 hwb.1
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
            · rename_i hwd
              obtain ⟨ty, rfl, hw, hsgn⟩ := cmpWide_ty R C st hres α hcmp hwd
              have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva (.limbs 2)
                (layout_wide R C st hres ty hw)
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                (by simp at hsz; omega) hstdb hcal.2 vb hvb (.limbs 2) (layout_wide R C va.st (hA.1.res hres) ty hw)
              simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
              cases h
              refine CondRes.of2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
              · intro hpa hpb
                have hpa' := List.all_eq_true.mp hpa
                have hpb' := List.all_eq_true.mp hpb
                first
                  | exact condP_pure _ (cmpWideC_closed closed_pure _ _ _ _ hpa' hpb')
                  | exact condP_pure _ (cmpWideC_closed closed_pure _ _ _ _ hpb' hpa')
              · intro hra hrb
                first
                  | exact condP_reads _ _ _ _ (cmpWideC_closed (closed_reads _ _ _) _ _ _ _ hra hrb)
                  | exact condP_reads _ _ _ _ (cmpWideC_closed (closed_reads _ _ _) _ _ _ _ hrb hra)
              · intro fr env m loc hwa hwb
                rw [rel_limbs] at hwa hwb
                simp only [ICond.denote]
                rw [hsgn, cmpWideC_lt, cval_ltC, hwa, hwb]
                exact wide_lt_words W₀ R C ty hw ord hord _ _ _ _ _ rfl rfl
            · split at h
              · cases h
              · rename_i sg hsg
                have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
                have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
                have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                  (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
                split at h
                · cases h
                · rename_i r hr
                  obtain ⟨a', b', st₁, ss₁⟩ := r
                  obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                  simp only [↓reduceIte, Pure.pure, Except.pure] at h
                  cases h
                  refine CondRes.of2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
                  · rw [ha', hb']; intro hpa hpb
                    simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                    simp [pureC, hpa, hpb]
                  · rw [ha', hb']; intro hra hrb
                    exact readsInC_cmp _ _ _ (hrb _ (List.mem_singleton_self _)) (hra _ (List.mem_singleton_self _))
                  · rw [ha', hb']; intro fr env m loc hwa hwb
                    simp only [List.map] at hwa hwb
                    simp only [cval, ICond.denote, GT.gt]
                    exact cmp_lt_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ m hwb.1 hwa.1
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
            · rename_i hwd
              obtain ⟨ty, rfl, hw, hsgn⟩ := cmpWide_ty R C st hres α hcmp hwd
              have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva (.limbs 2)
                (layout_wide R C st hres ty hw)
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                (by simp at hsz; omega) hstdb hcal.2 vb hvb (.limbs 2) (layout_wide R C va.st (hA.1.res hres) ty hw)
              simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
              cases h
              refine CondRes.of2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
              · intro hpa hpb
                have hpa' := List.all_eq_true.mp hpa
                have hpb' := List.all_eq_true.mp hpb
                first
                  | exact condP_pure _ (cmpWideC_closed closed_pure _ _ _ _ hpa' hpb')
                  | exact condP_pure _ (cmpWideC_closed closed_pure _ _ _ _ hpb' hpa')
              · intro hra hrb
                first
                  | exact condP_reads _ _ _ _ (cmpWideC_closed (closed_reads _ _ _) _ _ _ _ hra hrb)
                  | exact condP_reads _ _ _ _ (cmpWideC_closed (closed_reads _ _ _) _ _ _ _ hrb hra)
              · intro fr env m loc hwa hwb
                rw [rel_limbs] at hwa hwb
                simp only [ICond.denote]
                rw [hsgn, cmpWideC_le]
                simp only [cval]
                rw [cval_ltC, hwa, hwb]
                exact wide_le_words W₀ R C ty hw ord hord _ _ _ _ _ rfl rfl
            · split at h
              · cases h
              · rename_i sg hsg
                have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
                have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
                have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                  (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
                split at h
                · cases h
                · rename_i r hr
                  obtain ⟨a', b', st₁, ss₁⟩ := r
                  obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                  simp only [↓reduceIte, Pure.pure, Except.pure] at h
                  cases h
                  refine CondRes.of2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
                  · rw [ha', hb']; intro hpa hpb
                    simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                    simp [pureC, hpa, hpb]
                  · rw [ha', hb']; intro hra hrb
                    exact readsInC_cmp _ _ _ (hrb _ (List.mem_singleton_self _)) (hra _ (List.mem_singleton_self _))
                  · rw [ha', hb']; intro fr env m loc hwa hwb
                    simp only [List.map] at hwa hwb
                    simp only [cval, ICond.denote, GE.ge]
                    exact cmp_le_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ m hwb.1 hwa.1
    · intro st hres hresC ctx hctxb lv Γ c hlv hsz hstd hcal e st' ss h
      cases c with
      | bool b =>
        simp only [ICond.std] at hstd
        simp only [ICond.callees] at hcal
        simp only [condW, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i vb hvb
          have hB := ihe st hres hresC ctx hctxb lv b (by fvs_sub) (by simp at hsz; omega) hstd hcal vb hvb .word
            (by rw [layout_eq R C st hres]; rfl)
          obtain ⟨hb', rfl, rfl⟩ := one_ok vb e st' ss h
          refine ExprRes.map W₀ R C prog hB _ ?_ ?_ ?_
          · rw [hb']; exact id
          · rw [hb']; exact id
          · rw [hb']; intro fr env m loc hwb
            simp only [List.map] at hwb ⊢
            rw [rel_bool] at hwb
            simp only [hwb, ICond.denote]
            cases b.denote env <;> rfl
      | not c =>
        simp only [ICond.std] at hstd
        simp only [ICond.callees] at hcal
        simp only [condW, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · rename_i r hr
          obtain ⟨c', st₁, ss₁⟩ := r
          have hC := ihcw st hres hresC ctx hctxb lv c (by fvs_sub) (by simp at hsz; omega) hstd hcal c' st₁ ss₁ hr
          simp only [Pure.pure, Except.pure] at h
          cases h
          refine ExprRes.map W₀ R C prog hC _ ?_ ?_ ?_
          · intro hp
            simp only [List.all_cons, List.all_nil, Bool.and_true] at hp
            simp [pureE, hp, pureE_word]
          · intro hr
            exact mem_single (readsIn_bin _ _ _ (hr _ (List.mem_singleton_self _)) (readsIn_word ..))
          · intro fr env m loc hw
            simp only [List.map, List.cons.injEq, and_true] at hw ⊢
            simp only [pval, hw, pval_word, L.BinOp.eval]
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
            · rename_i hwd
              obtain ⟨ty, rfl, hw, hsgn⟩ := cmpWide_ty R C st hres α hcmp hwd
              have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva (.limbs 2)
                (layout_wide R C st hres ty hw)
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                (by simp at hsz; omega) hstdb hcal.2 vb hvb (.limbs 2) (layout_wide R C va.st (hA.1.res hres) ty hw)
              simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
              cases h
              refine ExprRes.seq2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
              · intro hpa hpb
                have hpa' := List.all_eq_true.mp hpa
                have hpb' := List.all_eq_true.mp hpb
                simp only [List.all_cons, List.all_nil, Bool.and_true]
                first
                  | exact cmpWideW_closed closed_pure _ _ _ _ hpa' hpb'
                  | exact cmpWideW_closed closed_pure _ _ _ _ hpb' hpa'
              · intro hra hrb
                first
                  | exact mem_single (cmpWideW_closed (closed_reads _ _ _) _ _ _ _ hra hrb)
                  | exact mem_single (cmpWideW_closed (closed_reads _ _ _) _ _ _ _ hrb hra)
              · intro fr env m loc hwa hwb
                rw [rel_limbs] at hwa hwb
                have hlen : va.vals.length = vb.vals.length := by
                  have h1 := congrArg List.length hwa; have h2 := congrArg List.length hwb
                  simp only [List.length_map, limbsOf_length] at h1 h2; omega
                simp only [List.map, ICond.denote, List.cons.injEq, and_true]
                rw [cmpWideW_eq, pval_eqW loc _ _ hlen, hwa, hwb]; exact congrArg boolWord (wide_eq_words ty hw _ _ _ _ _ rfl rfl)
            · split at h
              · cases h
              · rename_i sg hsg
                have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
                have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
                have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                  (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
                split at h
                · cases h
                · rename_i r hr
                  obtain ⟨a', b', st₁, ss₁⟩ := r
                  obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                  simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
                  cases h
                  refine ExprRes.seq2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
                  · rw [ha', hb']; intro hpa hpb
                    simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                    simp [pureE, hpa, hpb]
                  · rw [ha', hb']; intro hra hrb
                    exact mem_single (readsIn_cmpw _ _ _ (hra _ (List.mem_singleton_self _)) (hrb _ (List.mem_singleton_self _)))
                  · rw [ha', hb']; intro fr env m loc hwa hwb
                    simp only [List.map] at hwa hwb ⊢
                    simp only [pval, ICond.denote, evalW_eq_boolWord]
                    rw [cmp_eq_words hplat W₀ R C st hres α hcmp sg hsg _ _ _ _ _ m hwa.1 hwb.1]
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
            · rename_i hwd
              obtain ⟨ty, rfl, hw, hsgn⟩ := cmpWide_ty R C st hres α hcmp hwd
              have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva (.limbs 2)
                (layout_wide R C st hres ty hw)
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                (by simp at hsz; omega) hstdb hcal.2 vb hvb (.limbs 2) (layout_wide R C va.st (hA.1.res hres) ty hw)
              simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
              cases h
              refine ExprRes.seq2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
              · intro hpa hpb
                have hpa' := List.all_eq_true.mp hpa
                have hpb' := List.all_eq_true.mp hpb
                simp only [List.all_cons, List.all_nil, Bool.and_true]
                first
                  | exact cmpWideW_closed closed_pure _ _ _ _ hpa' hpb'
                  | exact cmpWideW_closed closed_pure _ _ _ _ hpb' hpa'
              · intro hra hrb
                first
                  | exact mem_single (cmpWideW_closed (closed_reads _ _ _) _ _ _ _ hra hrb)
                  | exact mem_single (cmpWideW_closed (closed_reads _ _ _) _ _ _ _ hrb hra)
              · intro fr env m loc hwa hwb
                rw [rel_limbs] at hwa hwb
                have hlen : va.vals.length = vb.vals.length := by
                  have h1 := congrArg List.length hwa; have h2 := congrArg List.length hwb
                  simp only [List.length_map, limbsOf_length] at h1 h2; omega
                simp only [List.map, ICond.denote, List.cons.injEq, and_true]
                rw [hsgn, cmpWideW_lt, pval_ltW loc _ _ _ hlen, hwa, hwb]; exact congrArg boolWord (wide_lt_words W₀ R C ty hw ord hord _ _ _ _ _ rfl rfl)
            · split at h
              · cases h
              · rename_i sg hsg
                have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
                have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
                have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                  (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
                split at h
                · cases h
                · rename_i r hr
                  obtain ⟨a', b', st₁, ss₁⟩ := r
                  obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                  simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
                  cases h
                  refine ExprRes.seq2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
                  · rw [ha', hb']; intro hpa hpb
                    simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                    simp [pureE, hpa, hpb]
                  · rw [ha', hb']; intro hra hrb
                    exact mem_single (readsIn_cmpw _ _ _ (hra _ (List.mem_singleton_self _)) (hrb _ (List.mem_singleton_self _)))
                  · rw [ha', hb']; intro fr env m loc hwa hwb
                    simp only [List.map] at hwa hwb ⊢
                    simp only [pval, ICond.denote, evalW_eq_boolWord]
                    rw [cmp_lt_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ m hwa.1 hwb.1]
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
            · rename_i hwd
              obtain ⟨ty, rfl, hw, hsgn⟩ := cmpWide_ty R C st hres α hcmp hwd
              have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva (.limbs 2)
                (layout_wide R C st hres ty hw)
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                (by simp at hsz; omega) hstdb hcal.2 vb hvb (.limbs 2) (layout_wide R C va.st (hA.1.res hres) ty hw)
              simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
              cases h
              refine ExprRes.seq2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
              · intro hpa hpb
                have hpa' := List.all_eq_true.mp hpa
                have hpb' := List.all_eq_true.mp hpb
                simp only [List.all_cons, List.all_nil, Bool.and_true]
                first
                  | exact cmpWideW_closed closed_pure _ _ _ _ hpa' hpb'
                  | exact cmpWideW_closed closed_pure _ _ _ _ hpb' hpa'
              · intro hra hrb
                first
                  | exact mem_single (cmpWideW_closed (closed_reads _ _ _) _ _ _ _ hra hrb)
                  | exact mem_single (cmpWideW_closed (closed_reads _ _ _) _ _ _ _ hrb hra)
              · intro fr env m loc hwa hwb
                rw [rel_limbs] at hwa hwb
                have hlen : va.vals.length = vb.vals.length := by
                  have h1 := congrArg List.length hwa; have h2 := congrArg List.length hwb
                  simp only [List.length_map, limbsOf_length] at h1 h2; omega
                simp only [List.map, ICond.denote, List.cons.injEq, and_true]
                rw [hsgn, cmpWideW_le]
                simp only [pval, L.BinOp.eval, pval_word]
                rw [pval_ltW loc _ _ _ hlen.symm, hwa, hwb, show (UInt64.ofNat 1 : L.Word) = 1 from rfl, ← boolWord_not]
                exact congrArg boolWord (wide_le_words W₀ R C ty hw ord hord _ _ _ _ _ rfl rfl)
            · split at h
              · cases h
              · rename_i sg hsg
                have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
                have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
                have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                  (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
                split at h
                · cases h
                · rename_i r hr
                  obtain ⟨a', b', st₁, ss₁⟩ := r
                  obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                  simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
                  cases h
                  refine ExprRes.seq2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
                  · rw [ha', hb']; intro hpa hpb
                    simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                    simp [pureE, hpa, hpb]
                  · rw [ha', hb']; intro hra hrb
                    exact mem_single (readsIn_cmpw _ _ _ (hra _ (List.mem_singleton_self _)) (hrb _ (List.mem_singleton_self _)))
                  · rw [ha', hb']; intro fr env m loc hwa hwb
                    simp only [List.map] at hwa hwb ⊢
                    simp only [pval, ICond.denote, evalW_eq_boolWord]
                    rw [cmp_le_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ m hwa.1 hwb.1]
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
            · rename_i hwd
              obtain ⟨ty, rfl, hw, hsgn⟩ := cmpWide_ty R C st hres α hcmp hwd
              have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva (.limbs 2)
                (layout_wide R C st hres ty hw)
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                (by simp at hsz; omega) hstdb hcal.2 vb hvb (.limbs 2) (layout_wide R C va.st (hA.1.res hres) ty hw)
              simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
              cases h
              refine ExprRes.seq2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
              · intro hpa hpb
                have hpa' := List.all_eq_true.mp hpa
                have hpb' := List.all_eq_true.mp hpb
                simp only [List.all_cons, List.all_nil, Bool.and_true]
                first
                  | exact cmpWideW_closed closed_pure _ _ _ _ hpa' hpb'
                  | exact cmpWideW_closed closed_pure _ _ _ _ hpb' hpa'
              · intro hra hrb
                first
                  | exact mem_single (cmpWideW_closed (closed_reads _ _ _) _ _ _ _ hra hrb)
                  | exact mem_single (cmpWideW_closed (closed_reads _ _ _) _ _ _ _ hrb hra)
              · intro fr env m loc hwa hwb
                rw [rel_limbs] at hwa hwb
                have hlen : va.vals.length = vb.vals.length := by
                  have h1 := congrArg List.length hwa; have h2 := congrArg List.length hwb
                  simp only [List.length_map, limbsOf_length] at h1 h2; omega
                simp only [List.map, ICond.denote, List.cons.injEq, and_true]
                rw [hsgn, cmpWideW_lt, pval_ltW loc _ _ _ hlen.symm, hwa, hwb]; exact congrArg boolWord (wide_lt_words W₀ R C ty hw ord hord _ _ _ _ _ rfl rfl)
            · split at h
              · cases h
              · rename_i sg hsg
                have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
                have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
                have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                  (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
                split at h
                · cases h
                · rename_i r hr
                  obtain ⟨a', b', st₁, ss₁⟩ := r
                  obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                  simp only [↓reduceIte, Pure.pure, Except.pure] at h
                  cases h
                  refine ExprRes.seq2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
                  · rw [ha', hb']; intro hpa hpb
                    simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                    simp [pureE, hpa, hpb]
                  · rw [ha', hb']; intro hra hrb
                    exact mem_single (readsIn_cmpw _ _ _ (hrb _ (List.mem_singleton_self _)) (hra _ (List.mem_singleton_self _)))
                  · rw [ha', hb']; intro fr env m loc hwa hwb
                    simp only [List.map] at hwa hwb ⊢
                    simp only [pval, ICond.denote, GT.gt, evalW_eq_boolWord]
                    rw [cmp_lt_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ m hwb.1 hwa.1]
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
            · rename_i hwd
              obtain ⟨ty, rfl, hw, hsgn⟩ := cmpWide_ty R C st hres α hcmp hwd
              have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva (.limbs 2)
                (layout_wide R C st hres ty hw)
              have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                (by simp at hsz; omega) hstdb hcal.2 vb hvb (.limbs 2) (layout_wide R C va.st (hA.1.res hres) ty hw)
              simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at h
              cases h
              refine ExprRes.seq2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
              · intro hpa hpb
                have hpa' := List.all_eq_true.mp hpa
                have hpb' := List.all_eq_true.mp hpb
                simp only [List.all_cons, List.all_nil, Bool.and_true]
                first
                  | exact cmpWideW_closed closed_pure _ _ _ _ hpa' hpb'
                  | exact cmpWideW_closed closed_pure _ _ _ _ hpb' hpa'
              · intro hra hrb
                first
                  | exact mem_single (cmpWideW_closed (closed_reads _ _ _) _ _ _ _ hra hrb)
                  | exact mem_single (cmpWideW_closed (closed_reads _ _ _) _ _ _ _ hrb hra)
              · intro fr env m loc hwa hwb
                rw [rel_limbs] at hwa hwb
                have hlen : va.vals.length = vb.vals.length := by
                  have h1 := congrArg List.length hwa; have h2 := congrArg List.length hwb
                  simp only [List.length_map, limbsOf_length] at h1 h2; omega
                simp only [List.map, ICond.denote, List.cons.injEq, and_true]
                rw [hsgn, cmpWideW_le]
                simp only [pval, L.BinOp.eval, pval_word]
                rw [pval_ltW loc _ _ _ hlen, hwa, hwb, show (UInt64.ofNat 1 : L.Word) = 1 from rfl, ← boolWord_not]
                exact congrArg boolWord (wide_le_words W₀ R C ty hw ord hord _ _ _ _ _ rfl rfl)
            · split at h
              · cases h
              · rename_i sg hsg
                have hlα : layout st.resolve α = .ok .word := cmpTy_layout R C st hres α hcmp sg hsg
                have hA := ihe st hres hresC ctx hctxb lv a (by fvs_sub) (by simp at hsz; omega) hstda hcal.1 va hva .word hlα
                have hB := ihe va.st (hA.1.res hres) (hA.1.resC hresC) ctx (hctxb.mono hA.1.1) lv b (by fvs_sub)
                  (by simp at hsz; omega) hstdb hcal.2 vb hvb .word (by rw [hA.1.2.1]; exact hlα)
                split at h
                · cases h
                · rename_i r hr
                  obtain ⟨a', b', st₁, ss₁⟩ := r
                  obtain ⟨ha', hb', rfl, rfl⟩ := two_ok va vb a' b' st₁ ss₁ hr
                  simp only [↓reduceIte, Pure.pure, Except.pure] at h
                  cases h
                  refine ExprRes.seq2 W₀ R C prog hW hctxb (relMono W₀ R C hW _ _ _) hA hB _ ?_ ?_ ?_
                  · rw [ha', hb']; intro hpa hpb
                    simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa hpb
                    simp [pureE, hpa, hpb]
                  · rw [ha', hb']; intro hra hrb
                    exact mem_single (readsIn_cmpw _ _ _ (hrb _ (List.mem_singleton_self _)) (hra _ (List.mem_singleton_self _)))
                  · rw [ha', hb']; intro fr env m loc hwa hwb
                    simp only [List.map] at hwa hwb ⊢
                    simp only [pval, ICond.denote, GE.ge, evalW_eq_boolWord]
                    rw [cmp_le_words hplat W₀ R C st hres α hcmp ord hord sg hsg _ _ _ _ _ m hwb.1 hwa.1]


include hplat hW hal in
/-- The expression theorem: the statements and expressions compiled from an expression of
the IR (with its callees correct) run, from a state representing the environment with
enough free arena, to a state whose locals below the compiler's state are unchanged and
whose memory extends the initial one, and in which the expressions evaluate to the
representation of the value of the expression -/
theorem expr_correct {Γ : List (Ty N)} {τ : Ty N} (st : St N) (hres : st.resolve = subst R C)
    (hresC : st.resolveC = substCArg C) (ctx : Ctx) (hctx : CtxBelow ctx st.next)
    (e : IExpr N F G (W₀.instW R C).env Γ τ) (hlv : ∀ i ∈ e.fvs, lv i) (hstd : e.std) (hcal : e.callees W₀ R C prog)
    (v : Val N) (h : expr st ctx e = .ok v) (l : Layout) (hl : layout st.resolve τ = .ok l) :
    ExprRes W₀ R C prog st ctx lv v (Rel W₀ R C l τ (fun env => e.denote env)) :=
  (expr_correct_aux W₀ R C prog hW hal hplat (sizeOf e)).1 st hres hresC ctx hctx lv e hlv (Nat.le_refl _) hstd hcal v h l hl

end

end Aeneas.Deep.CompileLCorrect

module
public import Aeneas.Deep.CompileLInPlace
public import Aeneas.Deep.CompileCorrect
@[expose] public section

/-! # The function and crate theorems (phases L.3 and L.4)

A function of the crate compiled to L computes, on words representing its arguments in a
well-formed arena with enough free words, words representing its result whenever the
model returns (`fn_correct`), extending the memory by at most a bound fixed by the
arguments and the result: the statement theorem on its body, from the frame holding the
words of the arguments, through `L.run`. A crate whose instances are listed in an order
where the callees of an instance precede it (no recursion) is correct instance by instance
(`crate_correct`): the callees of each instance are correct by the theorems of the earlier
ones, which is the hypothesis `hcal` the user discharges with the denotation theorems of
the instances (the model of a call site, `callImplR`, is the denotation of the instance
called). The division routines are assumed (`DivOK`); the allocation routine is in the
program (`AllocOK`); the environment of the base is stable under the extension of the
memory (`WEnv.mono`, true of the closed environment `WEnv.closed`). -/

namespace Aeneas.Deep.CompileLCorrect

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.CompileL Aeneas.Deep.Compile

section
variable {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G]
  [DecidableEq N] (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) (prog : L.Prog)
  (hW : W₀.mono) (hal : AllocOK prog) (hplat : System.Platform.numBits = 64)

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The layouts of the parameters, at the instance, for plain descriptors -/
theorem mapE_param {st : St N} (hres : st.resolve = subst R C) :
    ∀ (Γ : List (Ty N)) (ls : List Layout),
      mapE (fun τ => do
        if !τ.plainB then throw s!"the parameter type {reprStr τ} is not plain"
        layout st.resolve τ) Γ = .ok ls →
      Tys.plainB Γ = true ∧ layoutsAt (layoutF (maxDepth - 1)) (substs R C Γ) = .ok ls
  | [], ls, h => by
    simp only [mapE, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨rfl, rfl⟩
  | τ :: Γ, ls, h => by
    simp only [mapE, Bind.bind, Except.bind] at h
    split at h
    · cases h
    rename_i l hl
    split at h
    · cases h
    rename_i ls' hls'
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h
    split at hl
    · cases hl
    rename_i hp
    obtain ⟨hpΓ, hlΓ⟩ := mapE_param hres Γ ls' hls'
    refine ⟨by simp only [Tys.plainB, Bool.and_eq_true]; exact ⟨by simpa using hp, hpΓ⟩, ?_⟩
    rw [layout_eq R C st hres] at hl
    simp only [substs, layoutsAt, Bind.bind, Except.bind, hl, hlΓ]; rfl

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The parameter context of a function -/
theorem paramCtx_ok (Γ : List (Ty N)) (ctx : Ctx) (np : Nat) (h : paramCtx (subst R C) Γ = .ok (ctx, np)) :
    Tys.plainB Γ = true ∧ ∃ ls, layoutsAt (layoutF (maxDepth - 1)) (substs R C Γ) = .ok ls ∧
      ctx = fieldLocals (List.range (Layout.sizes ls)) 0 (ls.map Layout.size) ∧ np = Layout.sizes ls := by
  simp only [paramCtx, Bind.bind, Except.bind] at h
  split at h
  · cases h
  rename_i ls hls
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hp, hl⟩ := mapE_param R C (st := { resolve := subst R C }) rfl Γ ls hls
  exact ⟨hp, ls, hl, rfl, rfl⟩

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The words of the arguments (of plain types), as many as the slots of their layouts -/
theorem repEnv_len {st : St N} (hres : st.resolve = subst R C) :
    ∀ (Γ : List (Ty N)) (ls : List Layout) (xs : Env N (W₀.instW R C).env Γ) (m : L.Mem) (ws : List L.Word),
      Tys.plainB Γ = true → layoutsAt (layoutF (maxDepth - 1)) (substs R C Γ) = .ok ls →
      RepEnv (W₀.instW R C) m ls Γ xs ws → ws.length = Layout.sizes ls
  | [], _, .nil, m, ws, _, h, hr => by
    obtain rfl := layoutsAt_nil _ _ h
    simp only [RepEnv] at hr; subst hr; rfl
  | τ :: Γ, ls, .cons x xs, m, ws, hpl, h, hr => by
    simp only [substs] at h
    obtain ⟨l, ls', rfl, hl, hls'⟩ := layoutsAt_cons _ _ _ _ h
    obtain ⟨hpτ, hpΓ⟩ := plains_cons τ Γ hpl
    simp only [RepEnv] at hr
    obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := hr
    simp only [List.length_append, Layout.sizes,
      rep_len W₀ R C hres hpτ (by rw [layout_eq R C st hres]; exact hl) h₁, repEnv_len hres Γ ls' xs m w₂ hpΓ hls' h₂]

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The frame of a call holds the arguments in the first locals -/
theorem range_map_init (ws : List L.Word) : (List.range ws.length).map (L.Locals.init ws) = ws := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [L.Locals.init, List.getElem?_eq_getElem h2]

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem fieldLocals_range_below (n off : Nat) (sizes : List Nat) :
    CtxBelow (fieldLocals (List.range n) off sizes) n :=
  fun ls' hls' x hx => List.mem_range.mp (fieldLocals_mem _ _ _ ls' hls' x hx)

include hplat hW hal in
/-- The function theorem: a function of the program compiled from the deep term of an
instance (its callees correct) computes, on words representing any arguments in a
well-formed arena with enough free words, words representing the result of the term
whenever it returns, extending the memory -/
theorem fn_correct (hdiv : DivOK prog) {Γ : List (Ty N)} {τ : Ty N}
    (e : Expr N F G (W₀.instW R C).env Γ (.result τ)) (s : Stmt N F G (W₀.instW R C).env Γ (.result τ))
    (hc : compile e = .ok s) (hstd : s.std) (hcal : s.callees W₀ R C prog) (fd : L.FunDecl)
    (insts : List (String × List (Ty N) × List CArg)) (hfn : compileFn (subst R C) (substCArg C) s = .ok (fd, insts))
    (name : String) (hlook : prog.lookup name = some fd) (l : Layout)
    (hl : layoutAt (layoutF (maxDepth - 1)) (subst R C τ) = .ok l) :
    CalleeOKR W₀ R C prog name (fun xs => e.denote xs) := by
  simp only [compileFn, Bind.bind, Except.bind] at hfn
  generalize hpc : paramCtx (subst R C) Γ = pc at hfn
  cases pc with
  | error e => cases hfn
  | ok p =>
    obtain ⟨ctx, np⟩ := p
    simp only at hfn
    split at hfn
    · cases hfn
    · rename_i r hb
      obtain ⟨body, st, out⟩ := r
      simp only [Pure.pure, Except.pure] at hfn
      cases hfn
      obtain ⟨hpΓ, ls, hls', rfl, rfl⟩ := paramCtx_ok R C Γ ctx np hpc
      let st₀ : St N := { next := Layout.sizes ls, resolve := subst R C, resolveC := substCArg C }
      refine ⟨ls, l, hls', hl, fun xs v hv => ?_⟩
      have hl' : layout st₀.resolve (Ty.result τ).value = .ok l := hl
      have hS := stmt_correct W₀ R C prog hW hal hplat hdiv (st := st₀) rfl rfl (fieldLocals_range_below _ _ _)
        (d := .ret) (l := l) trivial (fun _ h => by cases h) (lv := fun _ => True) s (fun _ _ => trivial)
        hstd hcal body st out
        hb hl'
      have hv' : s.execU xs = some v :=
        Stmt.execU_of_exec_ok s xs v (by rw [compile_correct e s hc xs]; exact (ofResult_eq_some _ _).mp hv)
      obtain ⟨Nb, hS'⟩ := hS.2 xs v hv'
      refine ⟨Nb, fun fr mem ws hok hfrb hrep hfree => ?_⟩
      -- the frame of the call holds the words of the arguments
      have hwl := repEnv_len W₀ R C (st := st₀) rfl Γ ls xs mem ws hpΓ hls' (RepEnvF.toRepEnv hrep)
      have hctx : CtxRel (W₀.instW R C) st₀.resolve (fieldLocals (List.range (Layout.sizes ls)) 0 (ls.map Layout.size))
          (fun _ => True) fr xs { mem := mem, loc := L.Locals.init ws } := by
        refine CtxRel_fields W₀ R C (st := st₀) rfl Γ ls xs (List.range (Layout.sizes ls)) 0 [] ws []
          { mem := mem, loc := L.Locals.init ws } hok hfrb hpΓ hls' rfl (RepEnvF.toRepEnv hrep)
          (RepEnvF.avoid W₀ R C hrep hpΓ hls') ?_
        rw [List.nil_append, List.append_nil, ← hwl]
        exact range_map_init _
      obtain ⟨s₁, ws', ⟨n, hn⟩, hm, htop, hrep'⟩ := hS' fr { mem := mem, loc := L.Locals.init ws } hctx hfree
      refine ⟨n, s₁.mem, ws', ?_, hm, htop, hrep'⟩
      have hinv : (L.invoke prog (L.exec prog n) name ws).run { mem := mem, loc := L.Locals.init [] } =
          .ok ((L.Sig.ret ws').retVal, { mem := s₁.mem, loc := L.Locals.init [] }) := by
        unfold L.invoke
        exact L.run_bind_of (lookupFn_of prog name _ hlook _) (callFn_of (L.exec prog n) _ _ mem (L.Locals.init []) _ s₁ hn)
      unfold L.run
      rw [hinv]
      simp only [Except.map, L.Sig.retVal, L.Sig.retOr]

/-! ## The crate -/

/-- An instance of a function of the crate: its name in the program, the arguments of the
instance (the environment of the instance is `W₀.instW R C`), its signature and its deep
term -/
structure Inst (W₀ : WEnv N) where
  name : String
  R : List (Ty N)
  C : List CArg
  Γ : List (Ty N)
  τ : Ty N
  e : Expr N F G (W₀.instW R C).env Γ (.result τ)

/-- The model of an instance: the denotation of its term -/
noncomputable def Inst.model (I : Inst (F := F) (G := G) W₀) :
    Env N (W₀.instW I.R I.C).env I.Γ → Result (I.τ.denote (W₀.instW I.R I.C).env) :=
  fun xs => I.e.denote xs

/-- An instance compiled into the program: its IR (with the standard comparisons), its L
function at its name, the layout of its result -/
def InstOK (I : Inst (F := F) (G := G) W₀) : Prop :=
  ∃ (s : Stmt N F G (W₀.instW I.R I.C).env I.Γ (.result I.τ)) (fd : L.FunDecl)
    (insts : List (String × List (Ty N) × List CArg)) (l : Layout),
    compile I.e = .ok s ∧ s.std ∧ compileFn (subst I.R I.C) (substCArg I.C) s = .ok (fd, insts) ∧
    prog.lookup I.name = some fd ∧ layoutAt (layoutF (maxDepth - 1)) (subst I.R I.C I.τ) = .ok l

/-- The callees of the IR of an instance are correct -/
def Inst.callees (I : Inst (F := F) (G := G) W₀) : Prop :=
  ∀ s, compile I.e = .ok s → s.callees W₀ I.R I.C prog

include hplat hW hal in
/-- The crate theorem: the instances of a program in an order where the callees of each
precede it are all correct, provided the callees of each follow from the correctness of
the earlier instances (`hcal`: the models of the call sites are the denotations of the
instances called, by the denotation theorems of the crate) -/
theorem crate_correct (hdiv : DivOK prog) (insts : List (Inst (F := F) (G := G) W₀))
    (hok : ∀ I ∈ insts, InstOK W₀ prog I)
    (hcal : ∀ (i : Nat) (hi : i < insts.length),
      (∀ (j : Nat) (hj : j < i), CalleeOKR W₀ insts[j].R insts[j].C prog insts[j].name insts[j].model) →
      insts[i].callees W₀ prog) :
    ∀ (i : Nat) (hi : i < insts.length), CalleeOKR W₀ insts[i].R insts[i].C prog insts[i].name insts[i].model := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    obtain ⟨s, fd, calls, l, hc, hstd, hfn, hlook, hl⟩ := hok insts[i] (List.getElem_mem hi)
    exact fn_correct W₀ _ _ prog hW hal hplat hdiv insts[i].e s hc hstd
      (hcal i hi (fun j hj => ih j hj (by omega)) s hc) fd calls hfn insts[i].name hlook l hl

end

end Aeneas.Deep.CompileLCorrect

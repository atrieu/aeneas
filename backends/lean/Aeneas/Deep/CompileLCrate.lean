module
public import Aeneas.Deep.CompileLStmt
public import Aeneas.Deep.CompileCorrect
@[expose] public section

/-! # The function and crate theorems (phase L.3)

A function of the crate compiled to L computes, on the words of its arguments, the words
of its result whenever the model returns (`fn_correct`): the statement theorem on its body,
from the frame holding the words of the arguments, through `L.run`. A crate whose instances
are listed in an order where the callees of an instance precede it (no recursion) is correct
instance by instance (`crate_correct`): the callees of each instance are correct by the
theorems of the earlier ones, which is the hypothesis `hcal` the user discharges with the
denotation theorems of the instances (the model of a call site, `callImplR`, is the
denotation of the instance called). The division routines are assumed (`DivOK`). -/

namespace Aeneas.Deep.CompileLCorrect

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.CompileL Aeneas.Deep.Compile

section
variable {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G]
  [DecidableEq N] (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) (prog : L.Prog)
  (hplat : System.Platform.numBits = 64)

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The layouts of the parameters, at the instance -/
theorem mapE_layout {st : St N} (hres : st.resolve = subst R C) :
    ∀ (Γ : List (Ty N)), mapE (layout st.resolve) Γ = layoutsAt (layoutF (maxDepth - 1)) (substs R C Γ)
  | [] => rfl
  | t :: Γ => by
    simp only [substs, mapE, layoutsAt, Bind.bind, Except.bind, layout_eq R C st hres, mapE_layout hres Γ]

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- The words of the arguments, as many as the slots of their layouts -/
theorem wordsEnvL_len {st : St N} (hres : st.resolve = subst R C) :
    ∀ (Γ : List (Ty N)) (ls : List Layout) (xs : Env N (W₀.instW R C).env Γ),
      layoutsAt (layoutF (maxDepth - 1)) (substs R C Γ) = .ok ls →
      (wordsEnvL (W₀.instW R C) ls Γ xs).length = Layout.sizes ls
  | [], _, .nil, h => by obtain rfl := layoutsAt_nil _ _ h; rfl
  | τ :: Γ, ls, .cons x xs, h => by
    simp only [substs] at h
    obtain ⟨l, ls', rfl, hl, hls'⟩ := layoutsAt_cons _ _ _ _ h
    simp only [wordsEnvL, List.length_append, Layout.sizes,
      words_len W₀ R C hres (by rw [layout_eq R C st hres]; exact hl) x, wordsEnvL_len hres Γ ls' xs hls']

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

include hplat in
/-- The function theorem: a function of the program compiled from the deep term of an
instance (its callees correct) computes, on the words of any arguments, the words of the
result of the term whenever it returns, leaving the memory as it is -/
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
      obtain ⟨body, st⟩ := r
      simp only [Pure.pure, Except.pure] at hfn
      cases hfn
      simp only [paramCtx, Bind.bind, Except.bind] at hpc
      split at hpc
      · cases hpc
      rename_i ls hls
      simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpc
      obtain ⟨rfl, rfl⟩ := hpc
      let st₀ : St N := { next := Layout.sizes ls, resolve := subst R C, resolveC := substCArg C }
      have hls' : layoutsAt (layoutF (maxDepth - 1)) (substs R C Γ) = .ok ls := by
        rw [← mapE_layout R C (st := st₀) rfl Γ]; exact hls
      refine ⟨ls, l, hls', hl, fun xs mem v hv => ?_⟩
      have hl' : layout st₀.resolve (Ty.result τ).value = .ok l := hl
      have hS := stmt_correct W₀ R C prog hplat hdiv (st := st₀) rfl rfl (fieldLocals_range_below _ _ _)
        (d := .ret) (l := l) trivial s hstd hcal body st hb hl'
      -- the frame of the call holds the words of the arguments
      have hwl := wordsEnvL_len W₀ R C (st := st₀) rfl Γ ls xs hls'
      have hctx : CtxRel (W₀.instW R C) st₀.resolve (fieldLocals (List.range (Layout.sizes ls)) 0 (ls.map Layout.size))
          xs (L.Locals.init (wordsEnvL (W₀.instW R C) ls Γ xs)) := by
        refine CtxRel_fields W₀ R C (st := st₀) rfl Γ ls xs (List.range (Layout.sizes ls)) 0 [] []
          (L.Locals.init (wordsEnvL (W₀.instW R C) ls Γ xs)) hls' rfl ?_
        rw [List.nil_append, List.append_nil, ← hwl]
        exact range_map_init _
      have hv' : s.execU xs = some v :=
        Stmt.execU_of_exec_ok s xs v (by rw [compile_correct e s hc xs]; exact (ofResult_eq_some _ _).mp hv)
      obtain ⟨s₁, ⟨n, hn⟩, hm⟩ := hS.2 xs { mem := mem, loc := L.Locals.init (wordsEnvL (W₀.instW R C) ls Γ xs) } hctx v hv'
      refine ⟨n, ?_⟩
      have hinv : (L.invoke prog (L.exec prog n) name (wordsEnvL (W₀.instW R C) ls Γ xs)).run
          { mem := mem, loc := L.Locals.init [] } =
          .ok ((L.Sig.ret (words (W₀.instW R C) l (Ty.result τ).value v)).retVal,
            { mem := s₁.mem, loc := L.Locals.init [] }) := by
        unfold L.invoke
        exact L.run_bind_of (lookupFn_of prog name _ hlook _) (callFn_of (L.exec prog n) _ _ mem (L.Locals.init []) _ s₁ hn)
      unfold L.run
      rw [hinv]
      simp only [Except.map, L.Sig.retVal, L.Sig.retOr, hm]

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

include hplat in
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
    exact fn_correct W₀ _ _ prog hplat hdiv insts[i].e s hc hstd (hcal i hi (fun j hj => ih j hj (by omega)) s hc)
      fd calls hfn insts[i].name hlook l hl

end

end Aeneas.Deep.CompileLCorrect

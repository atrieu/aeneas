module
public import Aeneas.Deep.CompileLInPlace
public import Aeneas.Deep.CompileLDiv
public import Aeneas.Deep.CompileCorrect
@[expose] public section

/-! # The function and crate theorems (phases L.3 and L.4)

A function of the crate compiled to L computes, on words representing its arguments in a
well-formed arena with enough free words, words representing its result whenever the
model returns (`fn_correct`), extending the memory by at most a bound fixed by the
arguments and the result: the statement theorem on its body, from the frame holding the
words of the arguments, through `L.run`. The theorem is in two steps, one for each compiler:
`fn_correctU` is about the IR alone (the function computes the value of the unchecked
semantics `Stmt.execU` of the statement it is compiled from, whenever it has one: no deep
term, no model), and `fn_correctV` composes it with the theorem of the compiler from the deep
terms to the IR (`compile_correct`, `Stmt.execU_of_exec`). A crate whose instances are listed in an order
where the callees of an instance precede it (no recursion) is correct instance by instance
(`crate_correct`): the callees of each instance are correct by the theorems of the earlier
ones, which is the hypothesis `hcal` the user discharges with the denotation theorems of
the instances (the model of a call site, `callImplR`, is the denotation of the instance
called). The division routines are correct (`DivOK`), as those the compiler emits are when they
are in the program (`DivIn.divOK`); the allocation routine is in the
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
theorem paramCtx_ok (Γ : List (Ty N)) (ctx : Ctx) (np : Nat) (ls : List Layout)
    (h : paramCtx (subst R C) Γ = .ok (ctx, np, ls)) :
    Tys.plainB Γ = true ∧ layoutsAt (layoutF (maxDepth - 1)) (substs R C Γ) = .ok ls ∧
      ctx = fieldLocals (List.range (Layout.sizes ls)) 0 (ls.map Layout.size) ∧ np = Layout.sizes ls := by
  simp only [paramCtx, Bind.bind, Except.bind] at h
  split at h
  · cases h
  rename_i ls' hls
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨hp, hl⟩ := mapE_param R C (st := { resolve := subst R C }) rfl Γ _ hls
  exact ⟨hp, hl, rfl, rfl⟩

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

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- The locals of a field, by index -/
theorem fieldLocals_get (l : List Nat) : ∀ (off : Nat) (sizes : List Nat) (k : Nat),
    (fieldLocals l off sizes)[k]? = sizes[k]?.map fun n => (l.drop (off + (sizes.take k).sum)).take n
  | _, [], _ => rfl
  | off, n :: sizes, 0 => by simp [fieldLocals]
  | off, n :: sizes, k + 1 => by
    simp only [fieldLocals, List.getElem?_cons_succ, List.take_succ_cons, List.sum_cons]
    rw [fieldLocals_get l (off + n) sizes k]
    simp [Nat.add_assoc]

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem posOf_eq (ls : List Layout) (k : Nat) : ((ls.map Layout.size).take k).sum = posOf ls k := by
  simp [posOf, List.map_take]

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
/-- An argument is at its position in the tuple of the arguments -/
theorem PosSub_at : ∀ (ls : List Layout) (i : Nat) (hi : i < ls.length), PosSub ls[i] (.tuple ls) (posOf ls i)
  | [], _, hi => by simp at hi
  | l :: ls, 0, _ => by simpa [posOf_zero] using PosSub.head l ls
  | l :: ls, i + 1, hi => by
    have := PosSub.trans (PosSub_at ls i (by simp at hi; omega)) (PosSub.tail l ls)
    simpa [posOf_succ] using this

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem range_slice_get (n o k j : Nat) (hj : j < k) (hn : o + j < n) :
    (((List.range n).drop o).take k)[j]? = some (o + j) := by
  simp [hj, List.getElem?_drop, List.getElem?_range hn]

omit [TypeNames N] [Repr N] [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] [DecidableEq N] in
theorem range_slice_map (ws : List L.Word) (o k : Nat) (h : o + k ≤ ws.length) :
    (((List.range ws.length).drop o).take k).map (L.Locals.init ws) = (ws.drop o).take k := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map, List.getElem?_take, List.getElem?_drop]
  split
  · rename_i hj
    rw [List.getElem?_range (by omega)]
    simp [L.Locals.init, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show o + j < ws.length by omega)]
  · rfl

/-- The specification of the function `name` for a partial function `run` to the values of
type `τ` (the unchecked semantics of the IR it is compiled from, `Stmt.execU`: no model): on
each value `run` returns, the run of `CalleeOKR` -/
def CalleeOKU {inputs : List (Ty N)} {τ : Ty N} (name : String) (sm : Summ)
    (run : Env N (W₀.instW R C).env inputs → Option (τ.denote (W₀.instW R C).env)) : Prop :=
  ∃ ls l, layoutsAt (layoutF (maxDepth - 1)) (substs R C inputs) = .ok ls ∧
    layoutAt (layoutF (maxDepth - 1)) (subst R C τ) = .ok l ∧
    ∀ (xs : Env N (W₀.instW R C).env inputs) (v : τ.denote (W₀.instW R C).env),
      run xs = some v → ∃ Nb, ∀ (fr : Nat → Prop) (mem : L.Mem) (ws : List L.Word), ArenaOK mem →
      (∀ a, fr a → a < top mem) → RepEnvF (W₀.instW R C) fr mem ls inputs xs ws →
      ArgsOwned mem (.tuple ls) ws (outP (consumedPos ls sm.consumed)) → Nb ≤ free mem →
      ∃ n mem' ws', L.run prog n name ws mem = .ok (ws', mem') ∧
        MemExtW (ownW (.tuple ls) ws (outP (consumedPos ls sm.consumed))) mem mem' ∧ top mem' ≤ top mem + Nb ∧
        RepF (W₀.instW R C) fr mem' l τ v ws' ∧
        OutW (ownW (.tuple ls) ws (outP (consumedPos ls sm.consumed))) (top mem) mem' l ws' sm.owned

/-- The specification of a callee whose model has any type (phase L.6): on each value of the
model (the value of a `Result` which returns, the value itself otherwise), the run of
`CalleeOKR`; it is `CalleeOKR` on a `Result` (by definition), and gives `CalleeOK` on any other
type when no parameter is consumed (`CalleeOKV.pure`). It is `CalleeOKU` on the values of the
model (`CalleeOKU.toV`). -/
def CalleeOKV {inputs : List (Ty N)} {τ : Ty N} (name : String) (sm : Summ)
    (impl : Env N (W₀.instW R C).env inputs → τ.denote (W₀.instW R C).env) : Prop :=
  ∃ ls l, layoutsAt (layoutF (maxDepth - 1)) (substs R C inputs) = .ok ls ∧
    layoutAt (layoutF (maxDepth - 1)) (subst R C τ.value) = .ok l ∧
    ∀ (xs : Env N (W₀.instW R C).env inputs) (v : τ.value.denote (W₀.instW R C).env),
      Ty.toValue (impl xs) = some v → ∃ Nb, ∀ (fr : Nat → Prop) (mem : L.Mem) (ws : List L.Word), ArenaOK mem →
      (∀ a, fr a → a < top mem) → RepEnvF (W₀.instW R C) fr mem ls inputs xs ws →
      ArgsOwned mem (.tuple ls) ws (outP (consumedPos ls sm.consumed)) → Nb ≤ free mem →
      ∃ n mem' ws', L.run prog n name ws mem = .ok (ws', mem') ∧
        MemExtW (ownW (.tuple ls) ws (outP (consumedPos ls sm.consumed))) mem mem' ∧ top mem' ≤ top mem + Nb ∧
        RepF (W₀.instW R C) fr mem' l τ.value v ws' ∧
        OutW (ownW (.tuple ls) ws (outP (consumedPos ls sm.consumed))) (top mem) mem' l ws' sm.owned

omit [Repr F] [Repr G] [FunNames F N] [GlobalNames G N] in
/-- A callee with a model of a type which is not a `Result`, consuming no parameter: the
specification of a pure callee -/
theorem CalleeOKV.pure {inputs : List (Ty N)} {τ : Ty N} (hτ : τ.isResult = false) (name : String) (sm : Summ)
    (hsm : sm.consumed = []) (impl : Env N (W₀.instW R C).env inputs → τ.denote (W₀.instW R C).env)
    (h : CalleeOKV W₀ R C prog name sm impl) : CalleeOK W₀ R C prog name impl := by
  obtain ⟨ls, l, hls, hl, hrun⟩ := h
  rw [hsm, consumedPos_nil] at hrun
  cases τ
  all_goals first | (simp [Ty.isResult] at hτ; done) | skip
  all_goals exact ⟨ls, l, hls, hl, fun xs => by
    obtain ⟨Nb, hNb⟩ := hrun xs (impl xs) rfl
    refine ⟨Nb, fun fr mem ws hok hfrb hrep hfree => ?_⟩
    obtain ⟨n, mem', ws', hrun', hext, htop, hrep', -⟩ :=
      hNb fr mem ws hok hfrb hrep (ArgsOwned_none outP_nil _ _ _) hfree
    exact ⟨n, mem', ws', hrun', hext.mono fun _ h => ownW_none outP_nil _ _ _ h, htop, hrep'⟩⟩

include hplat hW hal in
/-- The function theorem of the compiler from the IR to L, on the IR alone: a function of the
program compiled from the statement `s` at the name `name` (its callees correct at their
summaries) computes, on words representing any arguments whose consumed positions are owned,
in a well-formed arena with enough free words, words representing the value of the unchecked
semantics of `s` whenever it has one, writing below the old top only into the consumed blocks,
its result owning the positions of its summary in those or fresh blocks (phase L.5d G4). No
deep term: `fn_correctV` composes it with the compiler to the IR. -/
theorem fn_correctU (hdiv : DivOK prog) (summ : Summs) {Γ : List (Ty N)} {τ : Ty N}
    (s : Stmt N F G (W₀.instW R C).env Γ τ) (hstd : s.std) (hcal : s.callees W₀ R C prog summ)
    (fd : L.FunDecl) (insts : List (String × List (Ty N) × List CArg)) (out : Out) (name : String)
    (hfn : compileFn summ name (subst R C) (substCArg C) s = .ok (fd, insts, out))
    (hlook : prog.lookup name = some fd) (l : Layout)
    (hl : layoutAt (layoutF (maxDepth - 1)) (subst R C τ.value) = .ok l) :
    CalleeOKU W₀ R C prog (τ := τ.value) name (summ name) s.execU := by
  simp only [compileFn, Bind.bind, Except.bind] at hfn
  generalize hpc : paramCtx (subst R C) Γ = pc at hfn
  cases pc with
  | error e => cases hfn
  | ok p =>
    obtain ⟨ctx, np, ls⟩ := p
    simp only at hfn
    split at hfn
    · cases hfn
    rename_i r hb
    obtain ⟨body, st, out'⟩ := r
    split at hfn
    · cases hfn
    rename_i hcov
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfn
    obtain ⟨rfl, rfl, rfl⟩ := hfn
    have hcov' : outCovers out' (summ name).owned = true := by simpa using hcov
    obtain ⟨hpΓ, hls', rfl, rfl⟩ := paramCtx_ok R C Γ ctx np ls hpc
    let st₀ : St N := { next := Layout.sizes ls, resolve := subst R C, resolveC := substCArg C }
    set own₀ := consumedPos ls (summ name).consumed with hown₀
    refine ⟨ls, l, hls', hl, fun xs v hv' => ?_⟩
    have hl' : layout st₀.resolve τ.value = .ok l := hl
    have hS := stmt_correctO W₀ R C prog hW hal hplat hdiv (st := st₀) rfl rfl (fieldLocals_range_below _ _ _)
      own₀ (d := .ret) (l := l) trivial (fun _ h => by cases h) s hstd hcal body st out' hb hl'
    obtain ⟨Nb, hS'⟩ := hS.2 xs v hv'
    refine ⟨Nb, fun fr mem ws hok hfrb hrep hargs hfree => ?_⟩
    -- the frame of the call holds the words of the arguments
    have hwl := repEnv_len W₀ R C (st := st₀) rfl Γ ls xs mem ws hpΓ hls' (RepEnvF.toRepEnv hrep)
    have hctx : CtxRel (W₀.instW R C) st₀.resolve (fieldLocals (List.range (Layout.sizes ls)) 0 (ls.map Layout.size))
        (fun _ => True) fr xs { mem := mem, loc := L.Locals.init ws } := by
      refine CtxRel_fields W₀ R C (st := st₀) rfl Γ ls xs (List.range (Layout.sizes ls)) 0 [] ws []
        { mem := mem, loc := L.Locals.init ws } hok hfrb hpΓ hls' rfl (RepEnvF.toRepEnv hrep)
        (RepEnvF.avoid W₀ R C hrep hpΓ hls') ?_
      rw [List.nil_append, List.append_nil, ← hwl]
      exact range_map_init _
    -- the consumed parameters, owned
    set P := outP (consumedPos ls (summ name).consumed) with hP
    have hlenT : (Layout.tuple ls).size ≤ ws.length := by rw [hwl]; exact Nat.le_refl _
    have hob : ∀ a, OwnBlock own₀ { mem := mem, loc := L.Locals.init ws } a → ownW (.tuple ls) ws P a := by
      rintro a ⟨q, hq, hb⟩
      simp only [hown₀, consumedPos, List.mem_map] at hq
      obtain ⟨c, hc, rfl⟩ := hq
      obtain ⟨le, n, hlc, hpos, hext⟩ := mem_consumedArgs hc
      rw [ownW_iff _ _ _ a hlenT]
      refine ⟨c.2.1, c.2.2, ⟨c.2.2, ?_, Nat.le_refl _⟩, ?_, hb⟩
      · simp only [consumedPos, List.mem_map]; exact ⟨c, hc, rfl⟩
      · rw [hpos, hext]; exact staticBlocks_ownAt _ _ _ (staticBlocks_tuple_at ls c.1 le n hlc) ws
    have hown : OwnInv W₀ R C st₀.resolve (fieldLocals (List.range (Layout.sizes ls)) 0 (ls.map Layout.size))
        own₀ (fun _ => True) xs { mem := mem, loc := L.Locals.init ws } := by
      refine ⟨?_, fun q hq => ⟨?_, fun a ha => hargs.1 a (hob a ⟨q, hq, ha⟩)⟩, fun q hq q' hq' hne a hb hb' => ?_, ?_⟩
      · have hpw : own₀.Pairwise (fun p q => p.1 < q.1) := by
          simp only [hown₀, consumedPos, List.pairwise_map]
          exact (consumedArgs_pairwise ls _).imp fun h => h.2
        exact (List.pairwise_map.mpr hpw).imp fun h => Nat.ne_of_lt h
      · simp only [hown₀, consumedPos, List.mem_map] at hq
        obtain ⟨c, hc, rfl⟩ := hq
        obtain ⟨hcl, hcs⟩ := consumedArgs_lt hc
        obtain ⟨le, n, hlc, hpos, -⟩ := mem_consumedArgs hc
        have hsz : (ls.map Layout.size)[c.1]? = some 1 := by simp [hlc, Layout.size]
        refine ⟨_, List.mem_of_getElem? (by rw [fieldLocals_get, hsz]; rfl), ?_⟩
        rw [Nat.zero_add, posOf_eq]
        have hget := range_slice_get (Layout.sizes ls) (posOf ls c.1) 1 0 (by omega)
          (by rw [Nat.add_zero, ← hpos]; exact hcs)
        have h1 : (c.2.1, c.2.2).1 = posOf ls c.1 + 0 := by simp [hpos]
        rw [h1]
        exact List.mem_of_getElem? hget
      · have hq₁ := hq; have hq₁' := hq'
        simp only [hown₀, consumedPos, List.mem_map] at hq hq'
        obtain ⟨c, hc, rfl⟩ := hq
        obtain ⟨c', hc', rfl⟩ := hq'
        obtain ⟨le, n, hlc, hpos, hext⟩ := mem_consumedArgs hc
        obtain ⟨le', n', hlc', hpos', hext'⟩ := mem_consumedArgs hc'
        refine hargs.2.1 c.2.1 c.2.2 c'.2.1 c'.2.2 ⟨c.2.2, hq₁, Nat.le_refl _⟩ ⟨c'.2.2, hq₁', Nat.le_refl _⟩ hne
          (by rw [hpos, hext]; exact staticBlocks_ownAt _ _ _ (staticBlocks_tuple_at ls c.1 le n hlc) ws)
          (by rw [hpos', hext']; exact staticBlocks_ownAt _ _ _ (staticBlocks_tuple_at ls c'.1 le' n' hlc') ws) a hb hb'
      · intro τ' v l' _ hl₁
        have hk := Var.getElem?_toNat v
        obtain ⟨lk, hlk, hlk'⟩ := layoutsAt_get _ _ _ hls' v.toNat (subst R C τ') (by
          rw [substs_eq_map, List.getElem?_map, hk]; rfl)
        have hll : l' = lk := by
          have : layout st₀.resolve τ' = .ok lk := hlk'
          rw [hl₁] at this; cases this; rfl
        subst hll
        have hkl : v.toNat < ls.length := by rcases List.getElem?_eq_some_iff.mp hlk with ⟨h, -⟩; exact h
        have hlsk : ls[v.toNat] = l' := by rw [List.getElem?_eq_some_iff] at hlk; obtain ⟨_, h⟩ := hlk; exact h
        have hsz : (ls.map Layout.size)[v.toNat]? = some l'.size := by simp [hlk]
        refine ⟨_, by rw [fieldLocals_get, hsz]; rfl, fun hpl x hx hob' => ?_,
          fun hnp => absurd (Var.plainB hpΓ v) hnp⟩
        rw [Nat.zero_add, posOf_eq] at hx
        have hps := PosSub_at ls v.toNat hkl
        rw [hlsk] at hps
        have hsl : posOf ls v.toNat + l'.size ≤ ws.length := by rw [hwl]; exact hps.1
        rw [← hwl] at hx
        rw [range_slice_map ws _ _ hsl] at hx
        have hslen : ((ws.drop (posOf ls v.toNat)).take l'.size).length = l'.size := by
          simp only [List.length_take, List.length_drop]; omega
        rcases fpWO_mono mem l' _ x hx (P' := fun i => P (posOf ls v.toNat + i)) with hO | hW'
        · exact hargs.2.2 x ((hps.2 ws (by rw [hwl]; rfl)).1 mem P x hO) (hob x hob')
        · rw [ownW_iff l' _ _ x (by omega)] at hW'
          obtain ⟨j, e, ⟨hP', hnown⟩, hat, -⟩ := hW'
          have hj := ownAt_lt l' _ j e hat
          obtain ⟨e', he', hle⟩ := hP'
          exact hnown ⟨posOf ls v.toNat + j, e', range_slice_get _ _ _ _ hj (by omega), he', hle⟩
    obtain ⟨s₁, ws', ⟨n, hn⟩, hm, htop, hrep', hout'⟩ := hS' fr { mem := mem, loc := L.Locals.init ws }
      (hctx.mono fun _ _ => trivial) (hown.mono W₀ R C fun _ _ => trivial) hfree
    refine ⟨n, s₁.mem, ws', ?_, hm.mono hob, htop, hrep',
      OutW.weaken (OutW.sub hout' (outP_of_covers hcov')) (fun y hy => Or.inl (hob y hy)) (Nat.le_refl _)⟩
    have hinv : (L.invoke prog (L.exec prog n) name ws).run { mem := mem, loc := L.Locals.init [] } =
        .ok ((L.Sig.ret ws').retVal, { mem := s₁.mem, loc := L.Locals.init [] }) := by
      unfold L.invoke
      exact L.run_bind_of (lookupFn_of prog name _ hlook _) (callFn_of (L.exec prog n) _ _ mem (L.Locals.init []) _ s₁ hn)
    unfold L.run
    rw [hinv]
    simp only [Except.map, L.Sig.retVal, L.Sig.retOr]

omit [Repr F] [Repr G] in
/-- A function correct for the unchecked semantics of a statement is correct for a model whose
values are values of that semantics -/
theorem CalleeOKU.toV {inputs : List (Ty N)} {τ : Ty N} {name : String} {sm : Summ}
    {run : Env N (W₀.instW R C).env inputs → Option (τ.value.denote (W₀.instW R C).env)}
    {impl : Env N (W₀.instW R C).env inputs → τ.denote (W₀.instW R C).env}
    (h : CalleeOKU W₀ R C prog (τ := τ.value) name sm run)
    (himpl : ∀ xs v, Ty.toValue (impl xs) = some v → run xs = some v) :
    CalleeOKV W₀ R C prog name sm impl := by
  obtain ⟨ls, l, hls, hl, hrun⟩ := h
  exact ⟨ls, l, hls, hl, fun xs v hv => hrun xs v (himpl xs v hv)⟩

include hplat hW hal in
/-- The function theorem: a function of the program compiled from the deep term of an
instance `name` (its callees correct at their summaries) computes, on words representing any
arguments whose consumed positions are owned, in a well-formed arena with enough free words,
words representing the value of the term (the value of its result when it returns, phase
L.6), writing below the old top only into the consumed blocks, its result owning the
positions of its summary in those or fresh blocks (phase L.5d G4). The theorem of the compiler
to L on the IR of the term (`fn_correctU`), and the theorem of the compiler to the IR: a value
of the term is a value of the checked semantics of its IR (`compile_correct`), hence of the
unchecked one (`Stmt.execU_of_exec`). -/
theorem fn_correctV (hdiv : DivOK prog) (summ : Summs) {Γ : List (Ty N)} {τ : Ty N}
    (e : Expr N F G (W₀.instW R C).env Γ τ) (s : Stmt N F G (W₀.instW R C).env Γ τ)
    (hc : compile e = .ok s) (hstd : s.std) (hcal : s.callees W₀ R C prog summ) (fd : L.FunDecl)
    (insts : List (String × List (Ty N) × List CArg)) (out : Out) (name : String)
    (hfn : compileFn summ name (subst R C) (substCArg C) s = .ok (fd, insts, out))
    (hlook : prog.lookup name = some fd) (l : Layout)
    (hl : layoutAt (layoutF (maxDepth - 1)) (subst R C τ.value) = .ok l) :
    CalleeOKV W₀ R C prog name (summ name) (fun xs => e.denote xs) :=
  CalleeOKU.toV W₀ R C prog
    (fn_correctU W₀ R C prog hW hal hplat hdiv summ s hstd hcal fd insts out name hfn hlook l hl)
    fun xs v hv => Stmt.execU_of_exec s xs v (by rw [compile_correct e s hc xs]; exact hv)

include hplat hW hal in
/-- The function theorem on a term in `Result`: its callees correct at their summaries, the
function computes the words of the result of the term whenever it returns -/
theorem fn_correct (hdiv : DivOK prog) (summ : Summs) {Γ : List (Ty N)} {τ : Ty N}
    (e : Expr N F G (W₀.instW R C).env Γ (.result τ)) (s : Stmt N F G (W₀.instW R C).env Γ (.result τ))
    (hc : compile e = .ok s) (hstd : s.std) (hcal : s.callees W₀ R C prog summ) (fd : L.FunDecl)
    (insts : List (String × List (Ty N) × List CArg)) (out : Out) (name : String)
    (hfn : compileFn summ name (subst R C) (substCArg C) s = .ok (fd, insts, out))
    (hlook : prog.lookup name = some fd) (l : Layout)
    (hl : layoutAt (layoutF (maxDepth - 1)) (subst R C τ) = .ok l) :
    CalleeOKR W₀ R C prog name (summ name) (fun xs => e.denote xs) :=
  fn_correctV W₀ R C prog hW hal hplat hdiv summ e s hc hstd hcal fd insts out name hfn hlook l hl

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

/-- An instance compiled into the program with the summaries `summ`: its IR (with the
standard comparisons), its L function at its name, the layout of its result -/
def InstOK (summ : Summs) (I : Inst (F := F) (G := G) W₀) : Prop :=
  ∃ (s : Stmt N F G (W₀.instW I.R I.C).env I.Γ (.result I.τ)) (fd : L.FunDecl)
    (insts : List (String × List (Ty N) × List CArg)) (out : Out) (l : Layout),
    compile I.e = .ok s ∧ s.std ∧ compileFn summ I.name (subst I.R I.C) (substCArg I.C) s = .ok (fd, insts, out) ∧
    prog.lookup I.name = some fd ∧ layoutAt (layoutF (maxDepth - 1)) (subst I.R I.C I.τ) = .ok l

/-- The callees of the IR of an instance are correct at their summaries -/
def Inst.callees (summ : Summs) (I : Inst (F := F) (G := G) W₀) : Prop :=
  ∀ s, compile I.e = .ok s → s.callees W₀ I.R I.C prog summ

include hplat hW hal in
/-- The crate theorem: the instances of a program in an order where the callees of each
precede it are all correct, provided the callees of each follow from the correctness of
the earlier instances (`hcal`: the models of the call sites are the denotations of the
instances called, by the denotation theorems of the crate) -/
theorem crate_correct (hdiv : DivOK prog) (summ : Summs) (insts : List (Inst (F := F) (G := G) W₀))
    (hok : ∀ I ∈ insts, InstOK W₀ prog summ I)
    (hcal : ∀ (i : Nat) (hi : i < insts.length),
      (∀ (j : Nat) (hj : j < i),
        CalleeOKR W₀ insts[j].R insts[j].C prog insts[j].name (summ insts[j].name) insts[j].model) →
      insts[i].callees W₀ prog summ) :
    ∀ (i : Nat) (hi : i < insts.length),
      CalleeOKR W₀ insts[i].R insts[i].C prog insts[i].name (summ insts[i].name) insts[i].model := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    obtain ⟨s, fd, calls, out, l, hc, hstd, hfn, hlook, hl⟩ := hok insts[i] (List.getElem_mem hi)
    exact fn_correct W₀ _ _ prog hW hal hplat hdiv summ insts[i].e s hc hstd
      (hcal i hi (fun j hj => ih j hj (by omega)) s hc) fd calls out insts[i].name hfn hlook l hl

end

end Aeneas.Deep.CompileLCorrect

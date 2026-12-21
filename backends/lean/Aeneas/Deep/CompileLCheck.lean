module
public import Aeneas.Deep.CompileLAuto
@[expose] public section

/-! # The crate theorem from one check (phase L.6, at the scale of a crate)

`crate_correct_rec` holds of the definitions of a crate whose IR, compilation to L and callees
are checked one by one. On a crate of a thousand definitions, the tactics of
`CompileLAuto` (the IR computed by the elaborator, a case per definition and per call site)
do not scale, and the compilation to L must be evaluated by the compiled code. Here the
hypotheses of the crate theorem reduce to one Boolean check over all the definitions
(`checkAll`), which the driver evaluates once (`native_decide`, on computable copies of the
tables of the crate), and to one proposition per definition, proved on its own (`ModelOK`):
the model of its call sites (the implementation of its function or global in the tables) is
the denotation of its term, from its denotation theorem.

- A definition is an `SDef`: a `DefInst` (its name, its instance, its term) on the
  signatures of the crate only, with what it is (`DefKey`: a function or a global, at type and
  const arguments), so that the check can run on computable tables of signatures.
- `IExpr.sitesOK`, `Stmt.sitesOK`, …: every call and global of an IR passes a Boolean test
  (`site`: its key, its input types, its type, and whether it is a statement in `Result`).
  `Stmt.callees_of_sitesOK`: the callees of the IR are correct when every site passing the test
  has its obligation (`SiteSpec`).
- `siteOK ds i`: the test of the definition `i`, the site is an earlier definition of the same
  key, instance, input types, type and name; a pure call consumes nothing.
  `siteSpec_of_siteOK`: such a site has its obligation, from the correctness of the earlier
  definitions and the model of the callee (`ModelOK`).
- `IExpr.stdB`, `Stmt.stdB`: an IR without comparisons other than equalities on words (whose
  instances need no proof); `Stmt.std_of_stdB`. A definition with order comparisons brings its
  own proof (`SDef.ownStd`).
- `crate_correct_checked`: the definitions are correct in their program (`defsProg`) from
  `checkAll` and the propositions of each. -/

namespace Aeneas.Deep.CompileLCorrect

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.CompileL Aeneas.Deep.Compile
open CPrint (ctorName funName)

/-- `∀ x ∈ a :: l` from its parts (the driver assembles the facts of the definitions with it) -/
theorem forall_mem_cons' {α : Type u} {p : α → Prop} {a : α} {l : List α} (h : p a) (hl : ∀ x ∈ l, p x) :
    ∀ x ∈ a :: l, p x :=
  List.forall_mem_cons.mpr ⟨h, hl⟩

theorem forall_mem_nil' {α : Type u} {p : α → Prop} : ∀ x ∈ ([] : List α), p x :=
  fun _ h => absurd h List.not_mem_nil

/-- What a definition of a crate is: a function or a global, at type and const arguments -/
inductive DefKey (F G N : Type) where
  | fn (f : F) (targs : List (Ty N)) (cargs : List CArg)
  | global (g : G) (targs : List (Ty N)) (cargs : List CArg)

/-- The equality of keys (the descriptors compared by `Tys.beq`) -/
def DefKey.beq {F G N : Type} [DecidableEq F] [DecidableEq G] [DecidableEq N] :
    DefKey F G N → DefKey F G N → Bool
  | .fn f t c, .fn f' t' c' => f == f' && Tys.beq t t' && c == c'
  | .global g t c, .global g' t' c' => g == g' && Tys.beq t t' && c == c'
  | _, _ => false

theorem DefKey.eq_of_beq {F G N : Type} [DecidableEq F] [DecidableEq G] [DecidableEq N] :
    ∀ {a b : DefKey F G N}, a.beq b = true → a = b
  | .fn _ _ _, .fn _ _ _, h | .global _ _ _, .global _ _ _, h => by
    simp only [DefKey.beq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, ht⟩, rfl⟩ := h
    rw [Tys.eq_of_beq ht]
  | .fn _ _ _, .global _ _ _, h | .global _ _ _, .fn _ _ _, h => by simp [DefKey.beq] at h

/-! ## The comparisons -/

section
variable {N F G : Type} [TypeNames N] [FunSigs F N] [GlobalSigs G N]

/-- A type whose comparisons are on words (`CmpTy`) -/
def cmpTyB : Ty N → Bool
  | .scalar _ | .bool | .char => true
  | _ => false

mutual
  /-- No comparison but equalities on words: the comparisons use the standard instances with
  no proof -/
  def _root_.Aeneas.Deep.IR.IExpr.stdB {σ : TyEnv} {Γ : List (Ty N)} {τ : Ty N} :
      IExpr N F G σ Γ τ → Bool
    | .var _ | .uscalarLit .. | .iscalarLit .. | .boolLit _ | .unitLit => true
    | .scalarBitop _ _ a b | .boolBinop _ a b => a.stdB && b.stdB
    | .bne (inst := _) _ _ => false
    | .bitNot _ a | .cast _ _ a | .castFromBool _ a | .boolNot a => a.stdB
    | .decide c => c.stdB
    | .tuple es => es.stdB
    | .ctor (elim := _) (inst := _) _ _ _ _ _ _ args => args.stdB
    | .proj (elim := _) (inst := _) _ _ _ _ _ _ e => e.stdB
    | .continue_ _ _ e | .break_ _ _ e => e.stdB
    | .ite c t e => c.stdB && t.stdB && e.stdB
    | .call _ _ _ _ _ _ _ args => args.stdB
    | .appVar _ a => a.stdB
    | .array _ _ _ es => es.stdB
    | .global .. => true
  termination_by structural e => e
  def _root_.Aeneas.Deep.IR.IExprs.stdB {σ : TyEnv} {Γ : List (Ty N)} {tys : List (Ty N)} :
      IExprs N F G σ Γ tys → Bool
    | .nil => true
    | .cons e es => e.stdB && es.stdB
  termination_by structural es => es
  def _root_.Aeneas.Deep.IR.ICond.stdB {σ : TyEnv} {Γ : List (Ty N)} : ICond N F G σ Γ → Bool
    | .bool b => b.stdB
    | .not c => c.stdB
    | .eq (α := α) (inst := _) a b => cmpTyB α && a.stdB && b.stdB
    | .lt (ord := _) (inst := _) _ _ | .le (ord := _) (inst := _) _ _
    | .gt (ord := _) (inst := _) _ _ | .ge (ord := _) (inst := _) _ _ => false
  termination_by structural c => c
end

mutual
  /-- The same, of a statement -/
  def _root_.Aeneas.Deep.IR.Stmt.stdB {σ : TyEnv} {Γ : List (Ty N)} {τ : Ty N} : Stmt N F G σ Γ τ → Bool
    | .pure e | .ret e => e.stdB
    | .fail _ _ | .global .. => true
    | .borrow _ _ _ _ _ _ args _ k => args.stdB && k.stdB
    | .letVal e _ k => e.stdB && k.stdB
    | .letStmt s _ k | .bindStmt s _ k => s.stdB && k.stdB
    | .call _ _ _ _ _ _ _ args => args.stdB
    | .scalarBinop _ _ a b => a.stdB && b.stdB
    | .neg _ a => a.stdB
    | .assert c => c.stdB
    | .ite c t e => c.stdB && t.stdB && e.stdB
    | .switch _ (inst := _) _ _ _ _ scrut brs => scrut.stdB && brs.stdB
    | .loop _ init body => init.stdB && body.stdB
  termination_by structural s => s
  def _root_.Aeneas.Deep.IR.SBranches.stdB {σ : TyEnv} {Γ : List (Ty N)} {shape : List (List (Ty N))}
      {τ : Ty N} : SBranches N F G σ Γ shape τ → Bool
    | .nil => true
    | .cons b bs => b.stdB && bs.stdB
  termination_by structural brs => brs
end

omit [TypeNames N] in
theorem cmpTy_of_cmpTyB : ∀ (α : Ty N), cmpTyB α = true → CmpTy α
  | .scalar _, _ | .bool, _ | .char, _ => trivial

mutual
  theorem _root_.Aeneas.Deep.IR.IExpr.std_of_stdB {σ : TyEnv} {Γ : List (Ty N)} {τ : Ty N} :
      (e : IExpr N F G σ Γ τ) → e.stdB = true → e.std
    | .var _, _ | .uscalarLit .., _ | .iscalarLit .., _ | .boolLit _, _ | .unitLit, _ | .global .., _ => by
      simp only [IExpr.std]
    | .scalarBitop _ _ a b, h | .boolBinop _ a b, h => by
      simp only [IExpr.stdB, Bool.and_eq_true] at h
      exact ⟨a.std_of_stdB h.1, b.std_of_stdB h.2⟩
    | .bne (inst := _) _ _, h => by simp only [IExpr.stdB] at h; cases h
    | .bitNot _ a, h | .cast _ _ a, h | .castFromBool _ a, h | .boolNot a, h | .continue_ _ _ a, h
    | .break_ _ _ a, h | .appVar _ a, h | .proj (elim := _) (inst := _) _ _ _ _ _ _ a, h => by
      simp only [IExpr.stdB] at h
      exact a.std_of_stdB h
    | .decide c, h => by simp only [IExpr.stdB] at h; exact c.std_of_stdB h
    | .tuple es, h | .ctor (elim := _) (inst := _) _ _ _ _ _ _ es, h | .call _ _ _ _ _ _ _ es, h
    | .array _ _ _ es, h => by
      simp only [IExpr.stdB] at h
      exact es.std_of_stdB h
    | .ite c t e, h => by
      simp only [IExpr.stdB, Bool.and_eq_true] at h
      exact ⟨c.std_of_stdB h.1.1, t.std_of_stdB h.1.2, e.std_of_stdB h.2⟩
  theorem _root_.Aeneas.Deep.IR.IExprs.std_of_stdB {σ : TyEnv} {Γ : List (Ty N)} {tys : List (Ty N)} :
      (es : IExprs N F G σ Γ tys) → es.stdB = true → es.std
    | .nil, _ => trivial
    | .cons e es, h => by
      simp only [IExprs.stdB, Bool.and_eq_true] at h
      exact ⟨e.std_of_stdB h.1, es.std_of_stdB h.2⟩
  theorem _root_.Aeneas.Deep.IR.ICond.std_of_stdB {σ : TyEnv} {Γ : List (Ty N)} :
      (c : ICond N F G σ Γ) → c.stdB = true → c.std
    | .bool b, h => by simp only [ICond.stdB] at h; exact b.std_of_stdB h
    | .not c, h => by simp only [ICond.stdB] at h; exact c.std_of_stdB h
    | .eq (α := α) (inst := _) a b, h => by
      simp only [ICond.stdB, Bool.and_eq_true] at h
      exact ⟨cmpTy_of_cmpTyB α h.1.1, a.std_of_stdB h.1.2, b.std_of_stdB h.2⟩
    | .lt (ord := _) (inst := _) _ _, h | .le (ord := _) (inst := _) _ _, h
    | .gt (ord := _) (inst := _) _ _, h | .ge (ord := _) (inst := _) _ _, h => by
      simp only [ICond.stdB] at h; cases h
end

mutual
  theorem _root_.Aeneas.Deep.IR.Stmt.std_of_stdB {σ : TyEnv} {Γ : List (Ty N)} {τ : Ty N} :
      (s : Stmt N F G σ Γ τ) → s.stdB = true → s.std
    | .pure e, h | .ret e, h => by simp only [Stmt.stdB] at h; exact e.std_of_stdB h
    | .fail _ _, _ | .global .., _ => trivial
    | .borrow _ _ _ _ _ _ args _ k, h | .letVal args _ k, h => by
      simp only [Stmt.stdB, Bool.and_eq_true] at h
      exact ⟨args.std_of_stdB h.1, k.std_of_stdB h.2⟩
    | .letStmt s _ k, h | .bindStmt s _ k, h => by
      simp only [Stmt.stdB, Bool.and_eq_true] at h
      exact ⟨s.std_of_stdB h.1, k.std_of_stdB h.2⟩
    | .call _ _ _ _ _ _ _ args, h => by simp only [Stmt.stdB] at h; exact args.std_of_stdB h
    | .scalarBinop _ _ a b, h => by
      simp only [Stmt.stdB, Bool.and_eq_true] at h
      exact ⟨a.std_of_stdB h.1, b.std_of_stdB h.2⟩
    | .neg _ a, h => by simp only [Stmt.stdB] at h; exact a.std_of_stdB h
    | .assert c, h => by simp only [Stmt.stdB] at h; exact c.std_of_stdB h
    | .ite c t e, h => by
      simp only [Stmt.stdB, Bool.and_eq_true] at h
      exact ⟨c.std_of_stdB h.1.1, t.std_of_stdB h.1.2, e.std_of_stdB h.2⟩
    | .switch _ (inst := _) _ _ _ _ scrut brs, h => by
      simp only [Stmt.stdB, Bool.and_eq_true] at h
      exact ⟨scrut.std_of_stdB h.1, brs.std_of_stdB h.2⟩
    | .loop _ init body, h => by
      simp only [Stmt.stdB, Bool.and_eq_true] at h
      exact ⟨init.std_of_stdB h.1, body.std_of_stdB h.2⟩
  theorem _root_.Aeneas.Deep.IR.SBranches.std_of_stdB {σ : TyEnv} {Γ : List (Ty N)}
      {shape : List (List (Ty N))} {τ : Ty N} :
      (bs : SBranches N F G σ Γ shape τ) → bs.stdB = true → bs.std
    | .nil, _ => trivial
    | .cons b bs, h => by
      simp only [SBranches.stdB, Bool.and_eq_true] at h
      exact ⟨b.std_of_stdB h.1, bs.std_of_stdB h.2⟩
end

end

/-! ## The definitions, on the signatures -/

section
variable {N F G : Type} [TypeNames N] [FunSigs F N] [GlobalSigs G N] [Repr N] [Repr F] [Repr G]
  [DecidableEq N] [DecidableEq F] [DecidableEq G] (W₀ : WEnv N)

/-- A definition of a crate (as `DefInst`) on the signatures of its functions and the types of
its globals, with its key and whether it brings its own proof of the standard comparisons -/
structure SDef where
  key : DefKey F G N
  name : String
  R : List (Ty N)
  C : List CArg
  Γ : List (Ty N)
  τ : Ty N
  e : Expr N F G (W₀.instW R C).env Γ τ
  ownStd : Bool := false

/-- The name of the instance a key stands for at a call site of the instance `R`, `C` -/
def keyName (R : List (Ty N)) (C : List CArg) : DefKey F G N → String
  | .fn f targs cargs => instName R C (ctorName f) targs cargs
  | .global g targs cargs => instName R C (ctorName g) targs cargs

variable (site : DefKey F G N → List (Ty N) → Ty N → Bool → Bool)

mutual
  /-- Every call and global of an expression passes `site` (its key, its input types, its type,
  and whether it is a statement in `Result`: not here) -/
  def _root_.Aeneas.Deep.IR.IExpr.sitesOK {σ : TyEnv} {Γ : List (Ty N)} {τ : Ty N} :
      IExpr N F G σ Γ τ → Bool
    | .var _ | .uscalarLit .. | .iscalarLit .. | .boolLit _ | .unitLit => true
    | .appVar _ a => a.sitesOK
    | .array _ _ _ es => es.sitesOK
    | .scalarBitop _ _ a b | .boolBinop _ a b | .bne (inst := _) a b => a.sitesOK && b.sitesOK
    | .bitNot _ a | .cast _ _ a | .castFromBool _ a | .boolNot a => a.sitesOK
    | .decide c => c.sitesOK
    | .ite c t e => c.sitesOK && t.sitesOK && e.sitesOK
    | .tuple es => es.sitesOK
    | .ctor (elim := _) (inst := _) _ _ _ _ _ _ args => args.sitesOK
    | .proj (elim := _) (inst := _) _ _ _ _ _ _ e => e.sitesOK
    | .continue_ _ _ e | .break_ _ _ e => e.sitesOK
    | .global g targs cargs τ _ => site (.global g targs cargs) [] τ false
    | .call (.crate fn) targs cargs inputs output _ _ args =>
      site (.fn fn targs cargs) inputs output false && args.sitesOK
    | .call (.prim _) _ _ _ _ _ _ args => args.sitesOK
  termination_by structural e => e
  def _root_.Aeneas.Deep.IR.IExprs.sitesOK {σ : TyEnv} {Γ : List (Ty N)} {tys : List (Ty N)} :
      IExprs N F G σ Γ tys → Bool
    | .nil => true
    | .cons e es => e.sitesOK && es.sitesOK
  termination_by structural es => es
  def _root_.Aeneas.Deep.IR.ICond.sitesOK {σ : TyEnv} {Γ : List (Ty N)} : ICond N F G σ Γ → Bool
    | .bool b => b.sitesOK
    | .not c => c.sitesOK
    | .eq (inst := _) a b | .lt (ord := _) (inst := _) a b | .le (ord := _) (inst := _) a b
    | .gt (ord := _) (inst := _) a b | .ge (ord := _) (inst := _) a b => a.sitesOK && b.sitesOK
  termination_by structural c => c
end

mutual
  /-- Every call and global of a statement passes `site` -/
  def _root_.Aeneas.Deep.IR.Stmt.sitesOK {σ : TyEnv} {Γ : List (Ty N)} {τ : Ty N} :
      Stmt N F G σ Γ τ → Bool
    | .pure e | .ret e => e.sitesOK site
    | .fail _ _ => true
    | .borrow _ _ _ _ _ _ args _ k => args.sitesOK site && k.sitesOK
    | .letVal e _ k => e.sitesOK site && k.sitesOK
    | .letStmt s _ k | .bindStmt s _ k => s.sitesOK && k.sitesOK
    | .call (.crate fn) targs cargs inputs τ _ _ args =>
      site (.fn fn targs cargs) inputs τ true && args.sitesOK site
    | .call (.prim _) _ _ _ _ _ _ args => args.sitesOK site
    | .global g targs cargs τ _ => site (.global g targs cargs) [] τ true
    | .scalarBinop _ _ a b => a.sitesOK site && b.sitesOK site
    | .neg _ a => a.sitesOK site
    | .assert c => c.sitesOK site
    | .ite c t e => c.sitesOK site && t.sitesOK && e.sitesOK
    | .switch _ (inst := _) _ _ _ _ scrut brs => scrut.sitesOK site && brs.sitesOK
    | .loop _ init body => init.sitesOK site && body.sitesOK
  termination_by structural s => s
  def _root_.Aeneas.Deep.IR.SBranches.sitesOK {σ : TyEnv} {Γ : List (Ty N)} {shape : List (List (Ty N))}
      {τ : Ty N} : SBranches N F G σ Γ shape τ → Bool
    | .nil => true
    | .cons b bs => b.sitesOK && bs.sitesOK
  termination_by structural brs => brs
end

/-- The test of the call sites of the definition `i` (at the instance `R`, `C`): an earlier
definition of the same key, instance, input types, type and name (none for a global); a
pure call (or global) to a definition of a type which is not in `Result` consuming nothing -/
def siteOK (ds : List (SDef W₀ (F := F) (G := G))) (i : Nat) (summ : Summs) (R : List (Ty N))
    (C : List CArg) (k : DefKey F G N) (inputs : List (Ty N)) (τ : Ty N) (res : Bool) : Bool :=
  (ds.take i).any fun d =>
    d.key.beq k && Tys.beq d.R R && d.C == C && Tys.beq d.Γ inputs && d.name == keyName R C k &&
      (match k with | .global .. => inputs.isEmpty | .fn .. => true) &&
      (if res then Ty.beq d.τ (.result τ) else Ty.beq d.τ τ && !τ.isResult && (summ d.name).consumed.isEmpty)

/-- The check of the definition `i`: its IR, its call sites (`siteOK`), its compilation to L,
the layout of its value, its comparisons (unless it brings their proof) -/
def defCheck (ds : List (SDef W₀ (F := F) (G := G))) (summ : Summs) (i : Nat) : Bool :=
  match ds[i]? with
  | none => false
  | some d =>
    match compile d.e with
    | .error _ => false
    | .ok s => s.sitesOK (siteOK W₀ ds i summ d.R d.C) &&
        (compileFn summ d.name (subst d.R d.C) (substCArg d.C) s).toBool &&
        (layoutAt (layoutF (maxDepth - 1)) (subst d.R d.C d.τ.value)).toBool &&
        (d.ownStd || s.stdB)

/-- The check of the definitions of a crate: each (`defCheck`), and their names distinct, none
a routine's -/
def checkAll (ds : List (SDef W₀ (F := F) (G := G))) (summ : Summs) : Bool :=
  (List.range ds.length).all (defCheck W₀ ds summ) && decide (ds.map SDef.name).Nodup &&
    ds.all fun d => d.name != "__udiv64" && d.name != "__urem64" && d.name != "__alloc"

/-- Why the definition `i` does not pass its check (the empty string when it does), for the
driver -/
def defCheckWhy (ds : List (SDef W₀ (F := F) (G := G))) (summ : Summs) (i : Nat) : String :=
  match ds[i]? with
  | none => "no definition"
  | some d =>
    match compile d.e with
    | .error _ => "not compiled to the IR"
    | .ok s =>
      if !s.sitesOK (siteOK W₀ ds i summ d.R d.C) then "a callee is not an earlier definition"
      else match compileFn summ d.name (subst d.R d.C) (substCArg d.C) s with
        | .error m => s!"not compiled to L ({m})"
        | .ok _ =>
          if !(layoutAt (layoutF (maxDepth - 1)) (subst d.R d.C d.τ.value)).toBool then "no layout of its value"
          else if !(d.ownStd || s.stdB) then "std" else ""

/-- The same, of every definition -/
def checkWhy (ds : List (SDef W₀ (F := F) (G := G))) (summ : Summs) : List String :=
  (List.range ds.length).map (defCheckWhy W₀ ds summ)

/-- The function compiled from a definition (`DefInst.fd?`, on the signatures) -/
def SDef.fd? (summ : Summs) (d : SDef W₀ (F := F) (G := G)) : Option L.FunDecl :=
  match compile d.e with
  | .ok s => (compileFn summ d.name (subst d.R d.C) (substCArg d.C) s).toOption.map (·.1)
  | .error _ => none

/-- The program of the definitions (`defsProg`, on the signatures): their compiled functions,
then the routines. It computes on the copies of the tables of a crate whose tables do not. -/
def sdefsProg (summ : Summs) (ds : List (SDef W₀ (F := F) (G := G))) : L.Prog :=
  ds.map (fun d => (d.name, (d.fd? W₀ summ).getD default)) ++ routines

omit [FunSigs F N] [GlobalSigs G N] [DecidableEq F] [DecidableEq G] in
/-- The program reads the tables of the crate through the signatures only: equal signatures,
the same program -/
theorem sdefsProg_congr {fs fs' : FunSigs F N} {gs gs' : GlobalSigs G N} (hf : fs = fs') (hg : gs = gs')
    (ds : List (@SDef N F G _ fs gs W₀)) (summ : Summs) :
    @sdefsProg N F G _ fs gs _ _ _ _ W₀ summ ds =
      @sdefsProg N F G _ fs' gs' _ _ _ _ W₀ summ (hg ▸ hf ▸ ds) := by
  subst hf; subst hg; rfl

omit [FunSigs F N] [GlobalSigs G N] in
/-- The check reads the tables of the crate through the signatures only: equal signatures, the
same check (the definitions cast along the equalities) -/
theorem checkAll_congr {fs fs' : FunSigs F N} {gs gs' : GlobalSigs G N} (hf : fs = fs') (hg : gs = gs')
    (ds : List (@SDef N F G _ fs gs W₀)) (summ : Summs) :
    @checkAll N F G _ fs gs _ _ _ _ _ _ W₀ ds summ =
      @checkAll N F G _ fs' gs' _ _ _ _ _ _ W₀ (hg ▸ hf ▸ ds) summ := by
  subst hf; subst hg; rfl

end

/-! ## The obligations of the call sites -/

section
variable {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G]
  [DecidableEq N] (W₀ : WEnv N) (R : List (Ty N)) (C : List CArg) (prog : L.Prog) (summ : Summs)

/-- The obligation of a call site at the instance `R`, `C` (as `Stmt.callees`): a call in
`Result` (`res`), a pure call, a global in `Result`, a global which is not -/
def SiteSpec : DefKey F G N → List (Ty N) → Ty N → Bool → Prop
  | .fn f targs cargs, inputs, τ, true => ∀ h₁ h₂,
    CalleeOKR W₀ R C prog (instName R C (ctorName f) targs cargs) (summ (instName R C (ctorName f) targs cargs))
      (callImplR (.crate f) targs cargs inputs τ h₁ h₂)
  | .fn f targs cargs, inputs, τ, false => ∀ h₁ h₂,
    CalleeOK W₀ R C prog (instName R C (ctorName f) targs cargs) (callImpl (.crate f) targs cargs inputs τ h₁ h₂)
  | .global g targs cargs, _, τ, true => ∀ h,
    CalleeOKR W₀ R C prog (instName R C (ctorName g) targs cargs) (summ (instName R C (ctorName g) targs cargs))
      (fun (_ : Env N (W₀.instW R C).env []) => globalImplR g targs cargs τ h)
  | .global g targs cargs, _, τ, false => ∀ h,
    CalleeOK W₀ R C prog (instName R C (ctorName g) targs cargs)
      (fun (_ : Env N (W₀.instW R C).env []) =>
        (IExpr.global (N := N) (F := F) (G := G) (Γ := []) g targs cargs τ h).denote .nil)

variable {W₀ R C prog summ} {site : DefKey F G N → List (Ty N) → Ty N → Bool → Bool}

mutual
  theorem _root_.Aeneas.Deep.IR.IExpr.callees_of_sitesOK
      (hsite : ∀ k inputs τ res, site k inputs τ res = true → SiteSpec W₀ R C prog summ k inputs τ res)
      {Γ : List (Ty N)} {τ : Ty N} : (e : IExpr N F G (W₀.instW R C).env Γ τ) → e.sitesOK site = true →
        e.callees W₀ R C prog
    | .var _, _ | .uscalarLit .., _ | .iscalarLit .., _ | .boolLit _, _ | .unitLit, _ => by
      simp only [IExpr.callees]
    | .scalarBitop _ _ a b, h | .boolBinop _ a b, h | .bne (inst := _) a b, h => by
      simp only [IExpr.sitesOK, Bool.and_eq_true] at h
      exact ⟨a.callees_of_sitesOK hsite h.1, b.callees_of_sitesOK hsite h.2⟩
    | .bitNot _ a, h | .cast _ _ a, h | .castFromBool _ a, h | .boolNot a, h | .continue_ _ _ a, h
    | .break_ _ _ a, h | .appVar _ a, h | .proj (elim := _) (inst := _) _ _ _ _ _ _ a, h => by
      simp only [IExpr.sitesOK] at h
      exact a.callees_of_sitesOK hsite h
    | .decide c, h => by simp only [IExpr.sitesOK] at h; exact c.callees_of_sitesOK hsite h
    | .tuple es, h | .ctor (elim := _) (inst := _) _ _ _ _ _ _ es, h | .array _ _ _ es, h
    | .call (.prim _) _ _ _ _ _ _ es, h => by
      simp only [IExpr.sitesOK] at h
      exact es.callees_of_sitesOK hsite h
    | .ite c t e, h => by
      simp only [IExpr.sitesOK, Bool.and_eq_true] at h
      exact ⟨c.callees_of_sitesOK hsite h.1.1, t.callees_of_sitesOK hsite h.1.2, e.callees_of_sitesOK hsite h.2⟩
    | .global g targs cargs τ hg, h => by
      simp only [IExpr.sitesOK] at h
      exact hsite _ _ _ _ h hg
    | .call (.crate fn) targs cargs inputs output h₁ h₂ args, h => by
      simp only [IExpr.sitesOK, Bool.and_eq_true] at h
      exact ⟨hsite _ _ _ _ h.1 h₁ h₂, args.callees_of_sitesOK hsite h.2⟩
  theorem _root_.Aeneas.Deep.IR.IExprs.callees_of_sitesOK
      (hsite : ∀ k inputs τ res, site k inputs τ res = true → SiteSpec W₀ R C prog summ k inputs τ res)
      {Γ : List (Ty N)} {tys : List (Ty N)} : (es : IExprs N F G (W₀.instW R C).env Γ tys) →
        es.sitesOK site = true → es.callees W₀ R C prog
    | .nil, _ => trivial
    | .cons e es, h => by
      simp only [IExprs.sitesOK, Bool.and_eq_true] at h
      exact ⟨e.callees_of_sitesOK hsite h.1, es.callees_of_sitesOK hsite h.2⟩
  theorem _root_.Aeneas.Deep.IR.ICond.callees_of_sitesOK
      (hsite : ∀ k inputs τ res, site k inputs τ res = true → SiteSpec W₀ R C prog summ k inputs τ res)
      {Γ : List (Ty N)} : (c : ICond N F G (W₀.instW R C).env Γ) → c.sitesOK site = true →
        c.callees W₀ R C prog
    | .bool b, h => by simp only [ICond.sitesOK] at h; exact b.callees_of_sitesOK hsite h
    | .not c, h => by simp only [ICond.sitesOK] at h; exact c.callees_of_sitesOK hsite h
    | .eq (inst := _) a b, h | .lt (ord := _) (inst := _) a b, h | .le (ord := _) (inst := _) a b, h
    | .gt (ord := _) (inst := _) a b, h | .ge (ord := _) (inst := _) a b, h => by
      simp only [ICond.sitesOK, Bool.and_eq_true] at h
      exact ⟨a.callees_of_sitesOK hsite h.1, b.callees_of_sitesOK hsite h.2⟩
end

mutual
  theorem _root_.Aeneas.Deep.IR.Stmt.callees_of_sitesOK
      (hsite : ∀ k inputs τ res, site k inputs τ res = true → SiteSpec W₀ R C prog summ k inputs τ res)
      {Γ : List (Ty N)} {τ : Ty N} : (s : Stmt N F G (W₀.instW R C).env Γ τ) → s.sitesOK site = true →
        s.callees W₀ R C prog summ
    | .pure e, h | .ret e, h => by
      simp only [Stmt.sitesOK] at h
      exact e.callees_of_sitesOK hsite h
    | .fail _ _, _ => trivial
    | .borrow _ _ _ _ _ _ args _ k, h => by
      simp only [Stmt.sitesOK, Bool.and_eq_true] at h
      exact ⟨args.callees_of_sitesOK hsite h.1, k.callees_of_sitesOK hsite h.2⟩
    | .letVal e _ k, h => by
      simp only [Stmt.sitesOK, Bool.and_eq_true] at h
      exact ⟨e.callees_of_sitesOK hsite h.1, k.callees_of_sitesOK hsite h.2⟩
    | .letStmt s _ k, h | .bindStmt s _ k, h => by
      simp only [Stmt.sitesOK, Bool.and_eq_true] at h
      exact ⟨s.callees_of_sitesOK hsite h.1, k.callees_of_sitesOK hsite h.2⟩
    | .call (.crate fn) targs cargs inputs τ h₁ h₂ args, h => by
      simp only [Stmt.sitesOK, Bool.and_eq_true] at h
      exact ⟨hsite _ _ _ _ h.1 h₁ h₂, args.callees_of_sitesOK hsite h.2⟩
    | .call (.prim _) _ _ _ _ _ _ args, h => by
      simp only [Stmt.sitesOK] at h
      exact args.callees_of_sitesOK hsite h
    | .global g targs cargs τ hg, h => by
      simp only [Stmt.sitesOK] at h
      exact hsite _ _ _ _ h hg
    | .scalarBinop _ _ a b, h => by
      simp only [Stmt.sitesOK, Bool.and_eq_true] at h
      exact ⟨a.callees_of_sitesOK hsite h.1, b.callees_of_sitesOK hsite h.2⟩
    | .neg _ a, h => by
      simp only [Stmt.sitesOK] at h
      exact a.callees_of_sitesOK hsite h
    | .assert c, h => by
      simp only [Stmt.sitesOK] at h
      exact c.callees_of_sitesOK hsite h
    | .ite c t e, h => by
      simp only [Stmt.sitesOK, Bool.and_eq_true] at h
      exact ⟨c.callees_of_sitesOK hsite h.1.1, t.callees_of_sitesOK hsite h.1.2, e.callees_of_sitesOK hsite h.2⟩
    | .switch _ (inst := _) _ _ _ _ scrut brs, h => by
      simp only [Stmt.sitesOK, Bool.and_eq_true] at h
      exact ⟨scrut.callees_of_sitesOK hsite h.1, brs.callees_of_sitesOK hsite h.2⟩
    | .loop _ init body, h => by
      simp only [Stmt.sitesOK, Bool.and_eq_true] at h
      exact ⟨init.callees_of_sitesOK hsite h.1, body.callees_of_sitesOK hsite h.2⟩
  theorem _root_.Aeneas.Deep.IR.SBranches.callees_of_sitesOK
      (hsite : ∀ k inputs τ res, site k inputs τ res = true → SiteSpec W₀ R C prog summ k inputs τ res)
      {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N} :
      (bs : SBranches N F G (W₀.instW R C).env Γ shape τ) → bs.sitesOK site = true → bs.callees W₀ R C prog summ
    | .nil, _ => trivial
    | .cons b bs, h => by
      simp only [SBranches.sitesOK, Bool.and_eq_true] at h
      exact ⟨b.callees_of_sitesOK hsite h.1, bs.callees_of_sitesOK hsite h.2⟩
end

end

/-! ## The models of the definitions, and the crate theorem -/

section
variable {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G]
  [DecidableEq N] [DecidableEq F] [DecidableEq G] (W₀ : WEnv N)

/-- The model of the call sites of a definition is the denotation of its term: the
implementation of its function (in `Result` or not) or of its global, at its instance -/
def ModelOK : SDef W₀ (F := F) (G := G) → Prop
  | ⟨.fn f targs cargs, _, R, C, Γ, .result τ, e, _⟩ => ∀ h₁ h₂ xs,
    callImplR (σ := (W₀.instW R C).env) (.crate f) targs cargs Γ τ h₁ h₂ xs = e.denote xs
  | ⟨.fn f targs cargs, _, R, C, Γ, τ, e, _⟩ => ∀ h₁ h₂ xs,
    callImpl (σ := (W₀.instW R C).env) (.crate f) targs cargs Γ τ h₁ h₂ xs = e.denote xs
  | ⟨.global g targs cargs, _, R, C, [], .result τ, e, _⟩ => ∀ h,
    globalImplR (σ := (W₀.instW R C).env) g targs cargs τ h = e.denote .nil
  | ⟨.global g targs cargs, _, R, C, [], τ, e, _⟩ => ∀ h,
    (IExpr.global (N := N) (F := F) (G := G) (σ := (W₀.instW R C).env) (Γ := []) g targs cargs τ h).denote .nil =
      e.denote .nil
  | ⟨.global .., _, _, _, _ :: _, _, _, _⟩ => False

/-- What a definition brings to the crate theorem: its model, and the proof of its comparisons
when it brings it -/
def SDef.OK (d : SDef W₀ (F := F) (G := G)) : Prop :=
  ModelOK W₀ d ∧ (d.ownStd = true → ∀ s, compile d.e = .ok s → s.std)

/-- The definition of a crate on its tables -/
def SDef.toDef (d : SDef W₀ (F := F) (G := G)) : DefInst (F := F) (G := G) W₀ :=
  ⟨d.name, d.R, d.C, d.Γ, d.τ, d.e⟩

variable {W₀}

/-- A site passing the test of the definition `i` has its obligation, from the correctness of
the earlier definitions and the models of all -/
theorem siteSpec_of_siteOK (prog : L.Prog) (summ : Summs) (ds : List (SDef W₀ (F := F) (G := G))) (i : Nat)
    (R : List (Ty N)) (C : List CArg) (hm : ∀ d ∈ ds, ModelOK W₀ d)
    (ih : ∀ j (hj : j < i) (hj' : j < ds.length), CalleeOKV W₀ ds[j].R ds[j].C prog ds[j].name
      (summ ds[j].name) (fun xs => ds[j].e.denote xs)) :
    ∀ k inputs τ res, siteOK W₀ ds i summ R C k inputs τ res = true → SiteSpec W₀ R C prog summ k inputs τ res := by
  intro k inputs τ res h
  simp only [siteOK, List.any_eq_true] at h
  obtain ⟨d, hdt, hd⟩ := h
  obtain ⟨j, hjt, hdj'⟩ := List.mem_iff_getElem.mp hdt
  have hj : j < i := by simp only [List.length_take] at hjt; omega
  have hjl : j < ds.length := by simp only [List.length_take] at hjt; omega
  rw [List.getElem_take] at hdj'
  have hmem : d ∈ ds := List.mem_of_mem_take hdt
  have hmd := hm d hmem
  have ihd := ih j hj hjl
  rw [hdj'] at ihd
  simp only [Bool.and_eq_true, beq_iff_eq] at hd
  obtain ⟨⟨⟨⟨⟨⟨hk, hR⟩, hC⟩, hΓ⟩, hn⟩, hgl⟩, hτ⟩ := hd
  rcases d with ⟨key, name, R', C', Γ', τ', e, own⟩
  dsimp only at hk hR hC hΓ hn hτ ihd
  have hk := DefKey.eq_of_beq hk
  have hR := Tys.eq_of_beq hR
  have hΓ := Tys.eq_of_beq hΓ
  subst hk hR hC hΓ hn
  cases res
  · -- a pure call or global
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true, List.isEmpty_iff] at hτ
    obtain ⟨⟨hτ', hres⟩, hcons⟩ := hτ
    have hτ' := Ty.eq_of_beq hτ'
    subst hτ'
    rcases key with ⟨f, targs, cargs⟩ | ⟨g, targs, cargs⟩
    · intro h₁ h₂
      refine CalleeOK.congr W₀ _ _ prog (fun xs => ?_) (CalleeOKV.pure W₀ _ _ prog hres _ _ hcons _ ihd)
      cases τ' <;> first | (simp [Ty.isResult] at hres; done) | exact (hmd h₁ h₂ xs).symm
    · simp only [List.isEmpty_iff] at hgl
      subst hgl
      intro h
      refine CalleeOK.congr W₀ _ _ prog (fun xs => ?_) (CalleeOKV.pure W₀ _ _ prog hres _ _ hcons _ ihd)
      cases xs
      cases τ' <;> first | (simp [Ty.isResult] at hres; done) | exact (hmd h).symm
  · -- a call or global in `Result`
    simp only [↓reduceIte] at hτ
    have hτ := Ty.eq_of_beq hτ
    subst hτ
    rcases key with ⟨f, targs, cargs⟩ | ⟨g, targs, cargs⟩
    · intro h₁ h₂
      exact CalleeOKV.toR W₀ (CalleeOKV.congr W₀ _ _ prog (fun xs => (hmd h₁ h₂ xs).symm) ihd)
    · simp only [List.isEmpty_iff] at hgl
      subst hgl
      intro h
      refine CalleeOKV.toR W₀ (CalleeOKV.congr W₀ _ _ prog (fun xs => ?_) ihd)
      cases xs
      exact (hmd h).symm

variable (W₀)

omit [DecidableEq F] [DecidableEq G] in
/-- The program of the definitions is the program of their `DefInst`s -/
theorem sdefsProg_eq_defsProg (summ : Summs) (ds : List (SDef W₀ (F := F) (G := G))) :
    sdefsProg W₀ summ ds = defsProg W₀ summ (ds.map (SDef.toDef W₀)) := by
  unfold sdefsProg defsProg
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro d _
  simp only [Function.comp_apply]
  unfold SDef.fd? DefInst.fd? SDef.toDef
  cases compile d.e <;> simp only

variable (hW : W₀.mono) (hplat : System.Platform.numBits = 64)

include hW hplat in
/-- The crate theorem from the check: the definitions are correct in their program, provided the
check of all passes and each has its model (and the proof of its comparisons when it brings
it) -/
theorem crate_correct_checked (summ : Summs) (ds : List (SDef W₀ (F := F) (G := G)))
    (hchk : checkAll W₀ ds summ = true)
    (hok : ∀ d ∈ ds, SDef.OK W₀ d) :
    ∀ i (hi : i < ds.length), CalleeOKV W₀ ds[i].R ds[i].C (sdefsProg W₀ summ ds)
      ds[i].name (summ ds[i].name) (fun xs => ds[i].e.denote xs) := by
  rw [sdefsProg_eq_defsProg]
  simp only [checkAll, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at hchk
  obtain ⟨⟨hdefs, hnd⟩, hrout⟩ := hchk
  -- the definitions of the program, through their equalities with the definitions of the crate
  have hmapd : ∀ i (hi : i < (ds.map (SDef.toDef W₀)).length),
      (ds.map (SDef.toDef W₀))[i] = SDef.toDef W₀ (ds[i]'(by simpa using hi)) := by
    intro i hi; simp only [List.getElem_map]
  have hnd' : ((ds.map (SDef.toDef W₀)).map DefInst.name).Nodup := by
    rw [List.map_map]; exact hnd
  have hrout' : ∀ d ∈ ds.map (SDef.toDef W₀), d.name ≠ "__udiv64" ∧ d.name ≠ "__urem64" ∧ d.name ≠ "__alloc" := by
    intro d hd
    rw [List.mem_map] at hd
    obtain ⟨d₀, hd₀, rfl⟩ := hd
    have h := hrout d₀ hd₀
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hdiv : DivIn (defsProg W₀ summ (ds.map (SDef.toDef W₀))) :=
    defsProg_divIn W₀ summ _ fun d hd => ⟨(hrout' d hd).1, (hrout' d hd).2.1⟩
  have hal : AllocOK (defsProg W₀ summ (ds.map (SDef.toDef W₀))) :=
    defsProg_allocOK W₀ summ _ fun d hd => (hrout' d hd).2.2
  -- the check of a definition, unfolded
  have hdef : ∀ i (hi : i < ds.length), ∃ s, compile ds[i].e = .ok s ∧
      s.sitesOK (siteOK W₀ ds i summ ds[i].R ds[i].C) = true ∧
      (compileFn summ ds[i].name (subst ds[i].R ds[i].C) (substCArg ds[i].C) s).toBool = true ∧
      (layoutAt (layoutF (maxDepth - 1)) (subst ds[i].R ds[i].C ds[i].τ.value)).toBool = true ∧
      (ds[i].ownStd || s.stdB) = true := by
    intro i hi
    have h := hdefs i hi
    simp only [defCheck, List.getElem?_eq_getElem hi] at h
    split at h
    · cases h
    · rename_i s hs
      simp only [Bool.and_eq_true] at h
      exact ⟨s, hs, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hstd : ∀ i (hi : i < ds.length) (s : Stmt N F G (W₀.instW ds[i].R ds[i].C).env ds[i].Γ ds[i].τ),
      compile ds[i].e = .ok s → (ds[i].ownStd || s.stdB) = true → s.std := by
    intro i hi s hs h
    cases ho : ds[i].ownStd
    · rw [ho, Bool.false_or] at h
      exact s.std_of_stdB h
    · exact (hok ds[i] (List.getElem_mem hi)).2 ho s hs
  have hmod : ∀ d ∈ ds, ModelOK W₀ d := fun d hd => (hok d hd).1
  have hcr := crate_correct_rec W₀ (defsProg W₀ summ (ds.map (SDef.toDef W₀))) hW hal hplat hdiv.divOK summ
    (ds.map (SDef.toDef W₀)) ?_ ?_
  · intro i hi
    have hi' : i < (ds.map (SDef.toDef W₀)).length := by simpa using hi
    have key : ∀ d, d = SDef.toDef W₀ ds[i] →
        CalleeOKV W₀ d.R d.C (defsProg W₀ summ (ds.map (SDef.toDef W₀))) d.name (summ d.name) d.model →
        CalleeOKV W₀ ds[i].R ds[i].C (defsProg W₀ summ (ds.map (SDef.toDef W₀))) ds[i].name (summ ds[i].name)
          (fun xs => ds[i].e.denote xs) := by
      intro d hd h; subst hd; exact h
    exact key _ (hmapd i hi') (hcr i hi')
  · -- each definition compiled into the program
    intro d hd
    rw [List.mem_map] at hd
    obtain ⟨d₀, hd₀, rfl⟩ := hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd₀
    obtain ⟨s, hs, -, hfn, hl, hsd⟩ := hdef i hi
    have hsome : ((SDef.toDef W₀ ds[i]).fd? W₀ summ).isSome = true := by
      simp only [DefInst.fd?, SDef.toDef, hs]
      cases hc : compileFn summ ds[i].name (subst ds[i].R ds[i].C) (substCArg ds[i].C) s with
      | error _ => rw [hc] at hfn; cases hfn
      | ok r => rfl
    have hmem : SDef.toDef W₀ ds[i] ∈ ds.map (SDef.toDef W₀) := List.mem_map_of_mem (List.getElem_mem hi)
    exact DefOK.of_check W₀ _ summ _ s hs (hstd i hi s hs hsd) hsome
      (defsProg_lookup W₀ summ _ hnd' _ hmem hsome) hl
  · -- the callees of each, from the earlier ones
    intro i hi ih
    left
    have hi' : i < ds.length := by simpa using hi
    have key : ∀ d, d = SDef.toDef W₀ ds[i] → d.callees W₀ (defsProg W₀ summ (ds.map (SDef.toDef W₀))) summ := by
      intro d hd
      subst hd
      intro s hs
      obtain ⟨s', hs', hsites, -, -, -⟩ := hdef i hi'
      have hs'' : compile ds[i].e = .ok s := hs
      rw [hs'] at hs''
      cases hs''
      refine s.callees_of_sitesOK (siteSpec_of_siteOK _ summ ds i _ _ hmod ?_) hsites
      intro j hj hj'
      have hj'' : j < (ds.map (SDef.toDef W₀)).length := by simpa using hj'
      have h := ih j hj
      have key' : ∀ d, d = SDef.toDef W₀ ds[j] →
          CalleeOKV W₀ d.R d.C (defsProg W₀ summ (ds.map (SDef.toDef W₀))) d.name (summ d.name) d.model →
          CalleeOKV W₀ ds[j].R ds[j].C (defsProg W₀ summ (ds.map (SDef.toDef W₀))) ds[j].name (summ ds[j].name)
            (fun xs => ds[j].e.denote xs) := by
        intro d hd h; subst hd; exact h
      exact key' _ (hmapd j hj'') h
    exact key _ (hmapd i hi)

end

end Aeneas.Deep.CompileLCorrect

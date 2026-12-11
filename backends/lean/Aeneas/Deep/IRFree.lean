module
public import Aeneas.Deep.IR
@[expose] public section

/-! # The free variables of the IR (phases L.5c, L.5d)

The variables a term of the IR reads (`fvs`, by de Bruijn index, with their multiplicity).
The theorems of the compiler to L relate the variables a term reads only (the live ones,
`CompileLCorrect.CtxRel`): the compiler stores in place into the block of a variable which
the rest of the program does not read, whose representation is then no longer related to
its value. -/

namespace Aeneas.Deep.IR

/-- The indices of a context extended by `n` variables, as indices of the context -/
def down (n : Nat) (xs : List Nat) : List Nat := xs.filterMap fun i => if i < n then none else some (i - n)

theorem mem_down {n i : Nat} {xs : List Nat} : i ∈ down n xs ↔ i + n ∈ xs := by
  simp only [down, List.mem_filterMap]
  constructor
  · rintro ⟨j, hj, h⟩
    split at h
    · cases h
    · cases h; rwa [Nat.sub_add_cancel (by omega)]
  · intro h
    exact ⟨i + n, h, by simp⟩

/-- The live variables of a context extended by `n` variables (phase L.5d, G1): the new
ones, and the live ones of the context -/
abbrev liveExt (n : Nat) (lv : Nat → Prop) : Nat → Prop := fun i => n ≤ i → lv (i - n)

/-- The variables a continuation under `n` binders reads are live in the extended context
when those it reads of the context are -/
theorem liveExt_of_down {n : Nat} {xs : List Nat} {lv : Nat → Prop} (h : ∀ i ∈ down n xs, lv i) :
    ∀ i ∈ xs, liveExt n lv i :=
  fun i hi hle => h _ (mem_down.mpr (by rwa [Nat.sub_add_cancel hle]))

section
variable {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] {σ : TyEnv}

mutual
  /-- The variables an expression reads -/
  def IExpr.fvs {Γ : List (Ty N)} {τ : Ty N} : IExpr N F G σ Γ τ → List Nat
    | .var v => [v.toNat]
    | .appVar f a => f.toNat :: a.fvs
    | .uscalarLit .. | .iscalarLit .. | .boolLit _ | .unitLit => []
    | .scalarBitop _ _ a b => a.fvs ++ b.fvs
    | .bitNot _ a => a.fvs
    | .cast _ _ a => a.fvs
    | .castFromBool _ a => a.fvs
    | .boolBinop _ a b => a.fvs ++ b.fvs
    | .boolNot a => a.fvs
    | .bne (inst := _) a b => a.fvs ++ b.fvs
    | .decide c => c.fvs
    | .ite c t e => c.fvs ++ t.fvs ++ e.fvs
    | .tuple es => es.fvs
    | .array _ _ _ es => es.fvs
    | .ctor _ _ (elim := _) (inst := _) _ _ _ _ args => args.fvs
    | .proj _ _ (elim := _) (inst := _) _ _ _ _ e => e.fvs
    | .global .. => []
    | .call _ _ _ _ _ _ _ args => args.fvs
    | .continue_ _ _ e => e.fvs
    | .break_ _ _ e => e.fvs
  termination_by structural e => e
  def IExprs.fvs {Γ : List (Ty N)} {tys : List (Ty N)} : IExprs N F G σ Γ tys → List Nat
    | .nil => []
    | .cons e es => e.fvs ++ es.fvs
  termination_by structural es => es
  def ICond.fvs {Γ : List (Ty N)} : ICond N F G σ Γ → List Nat
    | .bool b => b.fvs
    | .not c => c.fvs
    | .eq (inst := _) a b => a.fvs ++ b.fvs
    | .lt (ord := _) (inst := _) a b => a.fvs ++ b.fvs
    | .le (ord := _) (inst := _) a b => a.fvs ++ b.fvs
    | .gt (ord := _) (inst := _) a b => a.fvs ++ b.fvs
    | .ge (ord := _) (inst := _) a b => a.fvs ++ b.fvs
  termination_by structural c => c
end

mutual
  /-- The variables a statement reads (the bound ones excluded) -/
  def Stmt.fvs {Γ : List (Ty N)} {τ : Ty N} : Stmt N F G σ Γ τ → List Nat
    | .pure e => e.fvs
    | .ret e => e.fvs
    | .fail _ _ => []
    | .letVal (Δ := Δ) e _ k => e.fvs ++ down Δ.length k.fvs
    | .letStmt (Δ := Δ) s _ k => s.fvs ++ down Δ.length k.fvs
    | .bindStmt (Δ := Δ) s _ k => s.fvs ++ down Δ.length k.fvs
    | .call _ _ _ _ _ _ _ args => args.fvs
    | .global _ _ _ _ _ => []
    | .scalarBinop _ _ a b => a.fvs ++ b.fvs
    | .neg _ a => a.fvs
    | .assert c => c.fvs
    | .ite c t e => c.fvs ++ t.fvs ++ e.fvs
    | .switch _ (inst := _) _ _ _ _ s brs => s.fvs ++ brs.fvs
    | .loop (Δ := Δ) _ init body => init.fvs ++ down Δ.length body.fvs
    | .borrow (Δ := Δ) _ _ _ _ _ _ args _ k => args.fvs ++ down Δ.length k.fvs
  termination_by structural s => s
  def SBranches.fvs {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N} :
      SBranches N F G σ Γ shape τ → List Nat
    | .nil => []
    | .cons (Δ := Δ) b bs => down Δ.length b.fvs ++ bs.fvs
  termination_by structural bs => bs
end

set_option hygiene false in
/-- The variables a part of a term reads are live when those of the term are (`hlv`) -/
macro "fvs_sub" : tactic =>
  `(tactic| (intro i hi; apply hlv; simp only [IExpr.fvs, IExprs.fvs, ICond.fvs, Stmt.fvs, SBranches.fvs,
    List.mem_append]; simp [hi]))

end

end Aeneas.Deep.IR

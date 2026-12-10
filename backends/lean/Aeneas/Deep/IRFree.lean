module
public import Aeneas.Deep.IR
public import Aeneas.Deep.Unchecked
@[expose] public section

/-! # The free variables of the IR (phase L.5c)

The variables a term of the IR reads (`fvs`, by de Bruijn index, with their multiplicity),
and the irrelevance of the others: two environments which agree on them give the same
value (`IExpr.denote_agree`, `Stmt.execU_agree`). The compiler to L stores in place into
the block of a variable which the rest of the program does not read; its proof then
changes the value of that variable, and of its dead aliases, in the environment, which the
rest of the program does not see. -/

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

/-! ## Environments agreeing on variables -/

/-- Two environments agree on the variables `S` (by index) -/
def Env.Agree {Γ : List (Ty N)} (S : Nat → Prop) (e₁ e₂ : Env N σ Γ) : Prop :=
  ∀ (τ : Ty N) (v : Var N Γ τ), S v.toNat → v.get e₁ = v.get e₂

theorem Env.Agree.mono {Γ : List (Ty N)} {S S' : Nat → Prop} {e₁ e₂ : Env N σ Γ} (h : Env.Agree S e₁ e₂)
    (hS : ∀ i, S' i → S i) : Env.Agree S' e₁ e₂ :=
  fun τ v hv => h τ v (hS _ hv)

theorem Env.Agree.refl {Γ : List (Ty N)} (S : Nat → Prop) (e : Env N σ Γ) : Env.Agree S e e :=
  fun _ _ _ => rfl

/-- The variables bound before agree; the others as the environments -/
theorem Env.Agree.append {Γ : List (Ty N)} {S : Nat → Prop} {e₁ e₂ : Env N σ Γ} (h : Env.Agree S e₁ e₂) :
    ∀ {Δ : List (Ty N)} (b : Env N σ Δ),
      Env.Agree (fun i => Δ.length ≤ i → S (i - Δ.length)) (b.append e₁) (b.append e₂)
  | [], .nil => fun τ v hv => h τ v (by simpa using hv (Nat.zero_le _))
  | _ :: Δ, .cons x xs => by
    intro τ v hv
    cases v with
    | zero => rfl
    | succ v =>
      simp only [Env.append, Var.get]
      exact Env.Agree.append h xs τ v (fun hle => by
        have := hv (by simp only [Var.toNat, List.length_cons]; omega)
        simpa [Var.toNat, Nat.add_sub_add_right] using this)

/-- The agreement on the variables of a statement under binders -/
theorem Env.Agree.bind {Γ : List (Ty N)} {xs : List Nat} {e₁ e₂ : Env N σ Γ} {Δ : List (Ty N)}
    (h : Env.Agree (· ∈ down Δ.length xs) e₁ e₂) (b : Env N σ Δ) :
    Env.Agree (· ∈ xs) (b.append e₁) (b.append e₂) :=
  (Env.Agree.append h b).mono fun i hi hle => mem_down.mpr (by rwa [Nat.sub_add_cancel hle])

theorem HList.curry_congr {A : Type} : ∀ (Δ : List Type) (f g : HList Δ → A), (∀ xs, f xs = g xs) →
    HList.curry Δ f = HList.curry Δ g
  | [], f, g, h => h .nil
  | _ :: Δ, f, g, h => by
    funext x
    exact HList.curry_congr Δ _ _ fun xs => h (.cons x xs)

/-! ## The irrelevance of the other variables -/

set_option hygiene false in
/-- Rewrite with the agreement of a subterm (`sub`, `subs`, `subc` in context) -/
macro "agree_rw" t:term : tactic =>
  `(tactic| first
    | rw [sub $t (by simp <;> omega) (fun i hi => by simp [IExpr.fvs, ICond.fvs, hi])]
    | rw [subs $t (by simp <;> omega) (fun i hi => by simp [IExpr.fvs, ICond.fvs, hi])]
    | rw [subc $t (by simp <;> omega) (fun i hi => by simp [IExpr.fvs, ICond.fvs, hi])])

theorem denote_agree_aux : ∀ n : Nat,
    (∀ {Γ : List (Ty N)} {τ : Ty N} (e : IExpr N F G σ Γ τ), sizeOf e ≤ n →
      ∀ (e₁ e₂ : Env N σ Γ), Env.Agree (· ∈ e.fvs) e₁ e₂ → e.denote e₁ = e.denote e₂) ∧
    (∀ {Γ : List (Ty N)} {tys : List (Ty N)} (es : IExprs N F G σ Γ tys), sizeOf es ≤ n →
      ∀ (e₁ e₂ : Env N σ Γ), Env.Agree (· ∈ es.fvs) e₁ e₂ → es.denote e₁ = es.denote e₂) ∧
    (∀ {Γ : List (Ty N)} (c : ICond N F G σ Γ), sizeOf c ≤ n →
      ∀ (e₁ e₂ : Env N σ Γ), Env.Agree (· ∈ c.fvs) e₁ e₂ → c.denote e₁ = c.denote e₂)
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · intro Γ τ e hn; cases e <;> simp at hn
    · intro Γ tys es hn; cases es <;> simp at hn
    · intro Γ c hn; cases c <;> simp at hn
  | n + 1 => by
    obtain ⟨ihE, ihEs, ihC⟩ := denote_agree_aux n
    refine ⟨?_, ?_, ?_⟩
    · intro Γ τ e hn e₁ e₂ h
      have sub : ∀ {τ' : Ty N} (a : IExpr N F G σ Γ τ'), sizeOf a < sizeOf e → (∀ i, i ∈ a.fvs → i ∈ e.fvs) →
          a.denote e₁ = a.denote e₂ := fun a ha hs => ihE a (by omega) e₁ e₂ (h.mono hs)
      have subs : ∀ {tys : List (Ty N)} (a : IExprs N F G σ Γ tys), sizeOf a < sizeOf e →
          (∀ i, i ∈ a.fvs → i ∈ e.fvs) → a.denote e₁ = a.denote e₂ :=
        fun a ha hs => ihEs a (by omega) e₁ e₂ (h.mono hs)
      have subc : ∀ (a : ICond N F G σ Γ), sizeOf a < sizeOf e → (∀ i, i ∈ a.fvs → i ∈ e.fvs) →
          a.denote e₁ = a.denote e₂ := fun a ha hs => ihC a (by omega) e₁ e₂ (h.mono hs)
      cases e
      case var v => simp only [IExpr.denote]; exact h _ v (by simp [IExpr.fvs])
      case appVar =>
        rename_i a f
        simp only [IExpr.denote]
        rw [h _ f (by simp [IExpr.fvs])]
        agree_rw a
      case uscalarLit => simp only [IExpr.denote]
      case iscalarLit => simp only [IExpr.denote]
      case boolLit => simp only [IExpr.denote]
      case unitLit => simp only [IExpr.denote]
      case scalarBitop => rename_i a b; simp only [IExpr.denote]; agree_rw a; agree_rw b
      case bitNot => rename_i a; simp only [IExpr.denote]; agree_rw a
      case cast => rename_i a; simp only [IExpr.denote]; agree_rw a
      case castFromBool => rename_i a; simp only [IExpr.denote]; agree_rw a
      case boolBinop => rename_i a b; simp only [IExpr.denote]; agree_rw a; agree_rw b
      case boolNot => rename_i a; simp only [IExpr.denote]; agree_rw a
      case bne => rename_i a b; simp only [IExpr.denote]; agree_rw a; agree_rw b
      case decide => rename_i c; simp only [IExpr.denote]; agree_rw c
      case ite => rename_i c t e; simp only [IExpr.denote]; agree_rw c; agree_rw t; agree_rw e
      case tuple => rename_i es; simp only [IExpr.denote]; agree_rw es
      case array => rename_i es; simp only [IExpr.denote]; agree_rw es
      case ctor => rename_i args; simp only [IExpr.denote]; agree_rw args
      case proj => rename_i e _; simp only [IExpr.denote]; agree_rw e
      case global => simp only [IExpr.denote]
      case call => rename_i args _; simp only [IExpr.denote]; agree_rw args
      case continue_ => rename_i e; simp only [IExpr.denote]; agree_rw e
      case break_ => rename_i e; simp only [IExpr.denote]; agree_rw e
    · intro Γ tys es hn e₁ e₂ h
      cases es with
      | nil => simp only [IExprs.denote]
      | cons e es =>
        simp only [IExprs.cons.sizeOf_spec] at hn
        simp only [IExprs.denote]
        rw [ihE e (by omega) e₁ e₂ (h.mono fun i hi => by simp [IExprs.fvs, hi]),
          ihEs es (by omega) e₁ e₂ (h.mono fun i hi => by simp [IExprs.fvs, hi])]
    · intro Γ c hn e₁ e₂ h
      have sub : ∀ {τ' : Ty N} (a : IExpr N F G σ Γ τ'), sizeOf a < sizeOf c → (∀ i, i ∈ a.fvs → i ∈ c.fvs) →
          a.denote e₁ = a.denote e₂ := fun a ha hs => ihE a (by omega) e₁ e₂ (h.mono hs)
      have subc : ∀ (a : ICond N F G σ Γ), sizeOf a < sizeOf c → (∀ i, i ∈ a.fvs → i ∈ c.fvs) →
          a.denote e₁ = a.denote e₂ := fun a ha hs => ihC a (by omega) e₁ e₂ (h.mono hs)
      have subs : ∀ {tys : List (Ty N)} (a : IExprs N F G σ Γ tys), False → a.denote e₁ = a.denote e₂ :=
        fun _ h => h.elim
      cases c
      case bool => rename_i b; simp only [ICond.denote]; agree_rw b
      case not => rename_i c; simp only [ICond.denote]; agree_rw c
      case eq => rename_i a b; simp only [ICond.denote]; agree_rw a; agree_rw b
      case lt => rename_i a b; simp only [ICond.denote]; agree_rw a; agree_rw b
      case le => rename_i a b; simp only [ICond.denote]; agree_rw a; agree_rw b
      case gt => rename_i a b; simp only [ICond.denote]; agree_rw a; agree_rw b
      case ge => rename_i a b; simp only [ICond.denote]; agree_rw a; agree_rw b

theorem IExpr.denote_agree {Γ : List (Ty N)} {τ : Ty N} (e : IExpr N F G σ Γ τ) {e₁ e₂ : Env N σ Γ}
    (h : Env.Agree (· ∈ e.fvs) e₁ e₂) : e.denote e₁ = e.denote e₂ :=
  (denote_agree_aux (sizeOf e)).1 e (Nat.le_refl _) e₁ e₂ h

theorem IExprs.denote_agree {Γ : List (Ty N)} {tys : List (Ty N)} (es : IExprs N F G σ Γ tys)
    {e₁ e₂ : Env N σ Γ} (h : Env.Agree (· ∈ es.fvs) e₁ e₂) : es.denote e₁ = es.denote e₂ :=
  (denote_agree_aux (sizeOf es)).2.1 es (Nat.le_refl _) e₁ e₂ h

theorem ICond.denote_agree {Γ : List (Ty N)} (c : ICond N F G σ Γ) {e₁ e₂ : Env N σ Γ}
    (h : Env.Agree (· ∈ c.fvs) e₁ e₂) : c.denote e₁ = c.denote e₂ :=
  (denote_agree_aux (sizeOf c)).2.2 c (Nat.le_refl _) e₁ e₂ h

theorem execU_agree_aux : ∀ n : Nat,
    (∀ {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G σ Γ τ), sizeOf s ≤ n →
      ∀ (e₁ e₂ : Env N σ Γ), Env.Agree (· ∈ s.fvs) e₁ e₂ → s.execU e₁ = s.execU e₂) ∧
    (∀ {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N} (brs : SBranches N F G σ Γ shape τ),
      sizeOf brs ≤ n → ∀ (e₁ e₂ : Env N σ Γ), Env.Agree (· ∈ brs.fvs) e₁ e₂ → brs.execU e₁ = brs.execU e₂)
  | 0 => by
    refine ⟨?_, ?_⟩
    · intro Γ τ s hn; cases s <;> simp at hn
    · intro Γ shape τ brs hn; cases brs <;> simp at hn
  | n + 1 => by
    obtain ⟨ihS, ihB⟩ := execU_agree_aux n
    refine ⟨?_, ?_⟩
    · intro Γ τ s hn e₁ e₂ h
      have sub : ∀ {τ' : Ty N} (a : IExpr N F G σ Γ τ'), (∀ i, i ∈ a.fvs → i ∈ s.fvs) →
          a.denote e₁ = a.denote e₂ := fun a hs => IExpr.denote_agree a (h.mono hs)
      have subs : ∀ {tys : List (Ty N)} (a : IExprs N F G σ Γ tys), (∀ i, i ∈ a.fvs → i ∈ s.fvs) →
          a.denote e₁ = a.denote e₂ := fun a hs => IExprs.denote_agree a (h.mono hs)
      have subc : ∀ (a : ICond N F G σ Γ), (∀ i, i ∈ a.fvs → i ∈ s.fvs) →
          a.denote e₁ = a.denote e₂ := fun a hs => ICond.denote_agree a (h.mono hs)
      -- a continuation under binders
      have cont : ∀ {Δ : List (Ty N)} {τ' : Ty N} (k : Stmt N F G σ (Δ ++ Γ) τ'), sizeOf k < sizeOf s →
          (∀ i, i ∈ down Δ.length k.fvs → i ∈ s.fvs) → ∀ (b : Env N σ Δ),
          k.execU (b.append e₁) = k.execU (b.append e₂) :=
        fun k hk hs b => ihS k (by omega) _ _ (Env.Agree.bind (h.mono hs) b)
      cases s
      case pure => rename_i e; simp only [Stmt.execU]; rw [sub e (fun i hi => by simp [Stmt.fvs, hi])]
      case ret => rename_i e; simp only [Stmt.execU]; rw [sub e (fun i hi => by simp [Stmt.fvs, hi])]
      case fail => simp only [Stmt.execU]
      case letVal =>
        rename_i p e k
        simp only [Stmt.execU]
        rw [sub e (fun i hi => by simp [Stmt.fvs, hi])]
        exact cont k (by simp) (fun i hi => by simp [Stmt.fvs, hi]) _
      case letStmt =>
        rename_i p s k
        simp only [Stmt.execU]
        rw [ihS s (by simp at hn ⊢; omega) e₁ e₂ (h.mono fun i hi => by simp [Stmt.fvs, hi])]
        congr 1; funext x
        exact cont k (by simp) (fun i hi => by simp [Stmt.fvs, hi]) _
      case bindStmt =>
        rename_i p s k
        simp only [Stmt.execU]
        rw [ihS s (by simp at hn ⊢; omega) e₁ e₂ (h.mono fun i hi => by simp [Stmt.fvs, hi])]
        congr 1; funext x
        exact cont k (by simp) (fun i hi => by simp [Stmt.fvs, hi]) _
      case call => rename_i args; simp only [Stmt.execU]; rw [subs args (fun i hi => by simp [Stmt.fvs, hi])]
      case global => simp only [Stmt.execU]
      case scalarBinop =>
        rename_i a b; simp only [Stmt.execU]
        rw [sub a (fun i hi => by simp [Stmt.fvs, hi]), sub b (fun i hi => by simp [Stmt.fvs, hi])]
      case neg => rename_i a; simp only [Stmt.execU]; rw [sub a (fun i hi => by simp [Stmt.fvs, hi])]
      case assert => rename_i c; simp only [Stmt.execU]; rw [subc c (fun i hi => by simp [Stmt.fvs, hi])]
      case ite =>
        rename_i c t e; simp only [Stmt.execU]
        rw [subc c (fun i hi => by simp [Stmt.fvs, hi]),
          ihS t (by simp at hn ⊢; omega) e₁ e₂ (h.mono fun i hi => by simp [Stmt.fvs, hi]),
          ihS e (by simp at hn ⊢; omega) e₁ e₂ (h.mono fun i hi => by simp [Stmt.fvs, hi])]
      case switch =>
        rename_i scrut brs; simp only [Stmt.execU]
        rw [sub scrut (fun i hi => by simp [Stmt.fvs, hi]),
          ihB brs (by simp at hn ⊢; omega) e₁ e₂ (h.mono fun i hi => by simp [Stmt.fvs, hi])]
      case loop =>
        rename_i p init body; simp only [Stmt.execU]
        rw [sub init (fun i hi => by simp [Stmt.fvs, hi])]
        congr 1; funext x
        exact cont body (by simp) (fun i hi => by simp [Stmt.fvs, hi]) _
      case borrow =>
        rename_i p args k; simp only [Stmt.execU]
        rw [subs args (fun i hi => by simp [Stmt.fvs, hi])]
        congr 1; funext x
        exact cont k (by simp) (fun i hi => by simp [Stmt.fvs, hi]) _
    · intro Γ shape τ brs hn e₁ e₂ h
      cases brs with
      | nil => simp only [SBranches.execU]
      | cons b bs =>
        rename_i Δ _
        simp only [SBranches.cons.sizeOf_spec] at hn
        simp only [SBranches.execU]
        rw [ihB bs (by omega) e₁ e₂ (h.mono fun i hi => by simp [SBranches.fvs, hi])]
        congr 1
        exact HList.curry_congr _ _ _ fun xs => ihS b (by omega) _ _
          (Env.Agree.bind (h.mono fun i hi => by simp [SBranches.fvs, hi]) _)

/-- A statement reads its free variables only -/
theorem Stmt.execU_agree {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G σ Γ τ) {e₁ e₂ : Env N σ Γ}
    (h : Env.Agree (· ∈ s.fvs) e₁ e₂) : s.execU e₁ = s.execU e₂ :=
  (execU_agree_aux (sizeOf s)).1 s (Nat.le_refl _) e₁ e₂ h

end

end Aeneas.Deep.IR

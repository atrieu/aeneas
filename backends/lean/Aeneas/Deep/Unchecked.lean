module
public import Aeneas.Deep.Basic
public import Aeneas.Deep.IR
-- `Lean.Order.admissible` is not exposed: the admissibility of the predicate of the loop
-- refinement (`loopU_of_loop`) needs its definition
import all Init.Internal.Order.Basic
@[expose] public section

/-! # The unchecked semantics of the IR

`Stmt.exec` interprets a statement in the `Result` monad of the translation: the checked
arithmetic fails on overflow, the accesses fail out of bounds, `assert` and `fail` fail. The
C printer renders none of these checks: its contract only covers the runs on which the
model does not fail (`PLAN-compiler.md`, §7). `Stmt.execU` is the semantics the printer
renders, clause for clause: the same statements with the checks removed, into `Option`,
`none` standing for an undefined result (the checked `+ - *` wrap, the other checked
operations, the accesses out of bounds, `assert` and `fail` are undefined, a divergence is
`none` as the least fixpoint).

The theorem `Stmt.execU_of_exec` is the link between the two: on a run where `exec`
returns `ok v`, `execU` returns `some v`. With the correctness of the compiler
(`Compile.compile_correct`) and the denotation theorem of the deep term, a run of the Rust
model which is `ok v` is a run of the IR whose unchecked execution is `v`
(`Compile.compile_execU`), which is what the C computes. -/

namespace Aeneas.Deep

open Aeneas.Std

/-! ## Values -/

/-- The type of the value of a statement: a `Result α` statement yields an `α` -/
@[reducible] def Ty.value {N : Type} : Ty N → Ty N
  | .result α => α
  | τ => τ

/-- The value of a `Result` (`none` for a failure or a divergence), the value itself for
the other types -/
def Ty.toValue {N : Type} [TypeNames N] {σ : TyEnv} :
    {τ : Ty N} → τ.denote σ → Option (τ.value.denote σ)
  | .result _, r => Option.ofResult r
  | .var _, v => some v
  | .scalar _, v => some v
  | .bool, v => some v
  | .char, v => some v
  | .unit, v => some v
  | .str, v => some v
  | .tuple _, v => some v
  | .adt _ _ _, v => some v
  | .array _ _, v => some v
  | .slice _, v => some v
  | .controlFlow _ _, v => some v
  | .arrow _ _, v => some v

/-- A value of a type which is not a `Result`, as a value of the type -/
def Ty.ofValue {N : Type} [TypeNames N] {σ : TyEnv} :
    {τ : Ty N} → τ.isResult = false → τ.value.denote σ → τ.denote σ
  | .result _, h, _ => nomatch h
  | .var _, _, v => v
  | .scalar _, _, v => v
  | .bool, _, v => v
  | .char, _, v => v
  | .unit, _, v => v
  | .str, _, v => v
  | .tuple _, _, v => v
  | .adt _ _ _, _, v => v
  | .array _ _, _, v => v
  | .slice _, _, v => v
  | .controlFlow _ _, _, v => v
  | .arrow _ _, _, v => v

theorem ofResult_eq_some {α : Type} (r : Result α) (v : α) :
    Option.ofResult r = some v ↔ r = .ok v := by
  constructor
  · intro h
    unfold Option.ofResult at h
    generalize hm : r.match = m at h
    cases m <;> simp at h
    subst h
    exact Result.match.isOk.mp hm
  · rintro rfl
    simp [Option.ofResult, Result.match.ok]

theorem Ty.toValue_result_iff {N : Type} [TypeNames N] {σ : TyEnv} {α : Ty N}
    (r : Result (α.denote σ)) (v : α.denote σ) :
    Ty.toValue (τ := .result α) r = some v ↔ r = .ok v :=
  ofResult_eq_some r v

/-- A value of a type which is not a `Result` is its own value -/
theorem Ty.exists_value {N : Type} [TypeNames N] {σ : TyEnv} {τ : Ty N}
    (h : τ.isResult = false) (x : τ.denote σ) :
    ∃ y : τ.value.denote σ, Ty.ofValue h y = x ∧ Ty.toValue x = some y := by
  cases τ <;> first | exact ⟨x, rfl, rfl⟩ | simp [Ty.isResult] at h

/-! ## The unchecked scalar operations -/

/-- The unchecked scalar operations: `+ - *` wrap; the division, the remainder and the
shifts are undefined where the checked ones fail (a zero divisor, `MIN / -1`, a shift by
the width or more, a negative shift), as in C -/
@[reducible] def ScalarBinop.denoteU :
    (op : ScalarBinop) → (ty : ScalarTy) → ty.denote → (op.rhsTy ty).denote → Option ty.denote
  | .add, .u _ => fun x y => some (x.wrapping_add y)
  | .add, .i _ => fun x y => some (x.wrapping_add y)
  | .sub, .u _ => fun x y => some (x.wrapping_sub y)
  | .sub, .i _ => fun x y => some (x.wrapping_sub y)
  | .mul, .u _ => fun x y => some (x.wrapping_mul y)
  | .mul, .i _ => fun x y => some (x.wrapping_mul y)
  | op, ty => fun x y => Option.ofResult (op.denote ty x y)

/-- The checked operation, where it does not fail, is the unchecked one -/
theorem ScalarBinop.denoteU_of_denote (op : ScalarBinop) (ty : ScalarTy) (x : ty.denote)
    (y : (op.rhsTy ty).denote) (v : ty.denote) (h : op.denote ty x y = .ok v) :
    op.denoteU ty x y = some v := by
  cases op <;> cases ty
  case add.u =>
    simp only [ScalarBinop.denote] at h
    have e := UScalar.add_equiv x y
    rw [h, Result.match.ok] at e
    obtain ⟨_, _, hbv⟩ := e
    cases v; simp only at hbv; subst hbv; rfl
  case add.i =>
    simp only [ScalarBinop.denote] at h
    have e := IScalar.add_equiv x y
    rw [h, Result.match.ok] at e
    obtain ⟨_, _, hbv⟩ := e
    cases v; simp only at hbv; subst hbv; rfl
  case sub.u =>
    simp only [ScalarBinop.denote] at h
    have e := UScalar.sub_equiv x y
    rw [h, Result.match.ok] at e
    obtain ⟨_, _, hbv⟩ := e
    cases v; simp only at hbv; subst hbv; rfl
  case sub.i =>
    simp only [ScalarBinop.denote] at h
    have e := IScalar.sub_equiv x y
    rw [h, Result.match.ok] at e
    obtain ⟨_, _, hbv⟩ := e
    cases v; simp only at hbv; subst hbv; rfl
  case mul.u =>
    simp only [ScalarBinop.denote] at h
    have e := UScalar.mul_equiv x y
    rw [show x.mul y = x * y from rfl, h, Result.match.ok] at e
    obtain ⟨_, _, hbv⟩ := e
    cases v; simp only at hbv; subst hbv; rfl
  case mul.i =>
    simp only [ScalarBinop.denote] at h
    have e := IScalar.mul_equiv x y
    rw [show x.mul y = x * y from rfl, h, Result.match.ok] at e
    obtain ⟨_, _, _, hbv⟩ := e
    cases v; simp only at hbv; subst hbv; rfl
  all_goals
    simp only [ScalarBinop.denoteU]
    exact (ofResult_eq_some _ _).mpr h

/-! ## The unchecked loop -/

namespace IR

/-- The unchecked loop: an undefined iteration (`none`) makes the loop undefined, and so
does a divergence (the least fixpoint) -/
def loopU {α β : Type} (body : α → Option (ControlFlow α β)) (x : α) : Option β := do
  match ← body x with
  | .cont x => loopU body x
  | .done y => pure y
partial_fixpoint

theorem bind_ok_inv {α β : Type} {t : Result α} {k : α → Result β} {v : β}
    (h : Std.bind t k = .ok v) : ∃ r, t = .ok r ∧ k r = .ok v := by
  generalize hm : t.match = m at *
  cases m with
  | ok r =>
    have := Result.match.isOk.mp hm
    subst this
    exact ⟨r, rfl, by simpa using h⟩
  | vis e k' =>
    have := Result.match.isVis.mp hm
    subst this
    simp at h
  | div =>
    have := Result.match.isDiv.mp hm
    subst this
    simp at h

open Lean.Order in
/-- A run of `Std.loop` which returns is a run of `loopU` with a body which returns the
same values on the iterations which return -/
theorem loopU_of_loop {α β : Type} (b₁ : α → Result (ControlFlow α β))
    (b₂ : α → Option (ControlFlow α β)) (h : ∀ x r, b₁ x = .ok r → b₂ x = some r) :
    ∀ x v, Std.loop b₁ x = .ok v → loopU b₂ x = some v := by
  apply Std.loop.fixpoint_induct b₁ (fun f => ∀ x v, f x = .ok v → loopU b₂ x = some v)
  · refine admissible_pi_apply (fun x r => ∀ v, r = Result.ok v → loopU b₂ x = some v)
      (fun x => ?_)
    refine admissible_pi _ (fun v => ?_)
    exact fun c hc hall hcsup => hall _ (Result.csup_ok_mem hc hcsup) rfl
  · -- the approximant is below the fixpoint (a hypothesis of `fixpoint_induct` since Lean 4.38)
    intro f _ ih x v hx
    obtain ⟨r, hr, hk⟩ := bind_ok_inv hx
    rw [loopU.eq_def, h x r hr]
    cases r with
    | cont x' => exact ih x' v hk
    | done y => simp only [Result.ok.injEq] at hk; subst hk; rfl

/-! ## The unchecked semantics -/

mutual
  def Stmt.execU {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] {σ : TyEnv} :
      {Γ : List (Ty N)} → {τ : Ty N} → Stmt N F G σ Γ τ → Env N σ Γ → Option (τ.value.denote σ)
    | _, _, .pure e, env => Ty.toValue (e.denote env)
    | _, _, .ret e, env => some (e.denote env)
    | _, _, .fail _ _, _ => none
    | _, _, .letVal e p k, env => k.execU ((p.bindEnv (e.denote env)).append env)
    | _, _, .letStmt (hα := hα) s p k, env =>
      (s.execU env).bind fun x => k.execU ((p.bindEnv (Ty.ofValue hα x)).append env)
    | _, _, .bindStmt s p k, env =>
      (s.execU env).bind fun x => k.execU ((p.bindEnv x).append env)
    | _, _, .call f targs cargs _ τ h₁ h₂ args, env =>
      Option.ofResult (h₂ ▸ Fn.apply (FunRef.impl (N := N) f (Ty.argEnv σ targs cargs))
        (h₁ ▸ (args.denote env).toHList) : Ty.denote σ (.result τ))
    | _, _, .global g targs cargs τ h, _ =>
      Option.ofResult (h ▸ GlobalNames.impl (N := N) g (Ty.argEnv σ targs cargs) :
        Ty.denote σ (.result τ))
    | _, _, .scalarBinop op ty a b, env => op.denoteU ty (a.denote env) (b.denote env)
    | _, _, .neg _ a, env => Option.ofResult (-. (a.denote env))
    | _, _, .assert c, env => @ite _ (c.denote env).prop (c.denote env).dec (some ()) none
    | _, _, .ite c t e, env =>
      @ite _ (c.denote env).prop (c.denote env).dec (t.execU env) (e.execU env)
    | _, _, .switch _ (inst := inst) targs cargs _ h s brs, env =>
      inst.elim (Ty.argEnv σ targs cargs) (s.denote env) (h ▸ brs.execU env)
    | _, _, .loop p init body, env =>
      loopU (fun x => body.execU ((p.bindEnv x).append env)) (init.denote env)
    | _, _, .borrow (α := α) m targs cargs _ h₁ h₂ args p k, env =>
      (Option.ofResult
        (h₂ ▸ m.borrow (Ty.argEnv σ targs cargs) (h₁ ▸ (args.denote env).toHList) :
          Ty.denote σ (.result α))).bind
        fun x => k.execU ((p.bindEnv x).append env)

  def SBranches.execU {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] {σ : TyEnv} :
      {Γ : List (Ty N)} → {shape : List (List (Ty N))} → {τ : Ty N} →
      SBranches N F G σ Γ shape τ → Env N σ Γ →
      Alts (shape.map (Tys.denote σ)) (Option (τ.value.denote σ))
    | _, _, _, .nil, _ => ()
    | _, _, _, .cons (Δ := Δ) b bs, env =>
      (HList.curry (Tys.denote σ Δ) (fun fields => b.execU ((Env.ofHList Δ fields).append env)),
       bs.execU env)
end

/-! ## The alternatives of a `switch` under two semantics -/

/-- The pairing of two curried functions -/
def _root_.Aeneas.Deep.Fn.zip {A B : Type} : {Δ : List Type} → Fn Δ A → Fn Δ B → Fn Δ (A × B)
  | [], a, b => (a, b)
  | _ :: _, a, b => fun x => Fn.zip (a x) (b x)

def _root_.Aeneas.Deep.Alts.zip {A B : Type} :
    {shape : List (List Type)} → Alts shape A → Alts shape B → Alts shape (A × B)
  | [], _, _ => ()
  | _ :: _, (a, as), (b, bs) => (Fn.zip a b, Alts.zip as bs)

/-- A curried predicate holds on all its arguments -/
def _root_.Aeneas.Deep.Fn.all : {Δ : List Type} → Fn Δ Prop → Prop
  | [], p => p
  | _ :: _, p => ∀ x, Fn.all (p x)

def _root_.Aeneas.Deep.Alts.all : {shape : List (List Type)} → Alts shape Prop → Prop
  | [], _ => True
  | _ :: _, (p, ps) => Fn.all p ∧ Alts.all ps

theorem Fn.map_curry {A B : Type} (f : A → B) :
    ∀ (Δ : List Type) (g : HList Δ → A),
      Fn.map f (HList.curry Δ g) = HList.curry Δ (fun xs => f (g xs))
  | [], _ => rfl
  | _ :: Δ, g => by
    simp only [Fn.map, HList.curry]
    funext a
    exact Fn.map_curry f Δ _

theorem Fn.zip_curry {A B : Type} :
    ∀ (Δ : List Type) (g : HList Δ → A) (h : HList Δ → B),
      Fn.zip (HList.curry Δ g) (HList.curry Δ h) = HList.curry Δ (fun xs => (g xs, h xs))
  | [], _, _ => rfl
  | _ :: Δ, g, h => by
    simp only [Fn.zip, HList.curry]
    funext a
    exact Fn.zip_curry Δ _ _

theorem Fn.all_curry : ∀ (Δ : List Type) (P : HList Δ → Prop),
    Fn.all (HList.curry Δ P) ↔ ∀ xs, P xs
  | [], P => ⟨fun h xs => by cases xs; exact h, fun h => h .nil⟩
  | _ :: Δ, P => by
    simp only [Fn.all, HList.curry]
    constructor
    · intro h xs
      cases xs with
      | cons a xs => exact (Fn.all_curry Δ _).mp (h a) xs
    · intro h a
      exact (Fn.all_curry Δ _).mpr (fun xs => h (a ::ₕ xs))

theorem Fn.map_fst_zip {A B : Type} :
    ∀ (Δ : List Type) (a : Fn Δ A) (b : Fn Δ B), Fn.map Prod.fst (Fn.zip a b) = a
  | [], _, _ => rfl
  | _ :: Δ, a, b => by
    simp only [Fn.map, Fn.zip]
    funext x
    exact Fn.map_fst_zip Δ (a x) (b x)

theorem Fn.map_snd_zip {A B : Type} :
    ∀ (Δ : List Type) (a : Fn Δ A) (b : Fn Δ B), Fn.map Prod.snd (Fn.zip a b) = b
  | [], _, _ => rfl
  | _ :: Δ, a, b => by
    simp only [Fn.map, Fn.zip]
    funext x
    exact Fn.map_snd_zip Δ (a x) (b x)

theorem Alts.map_fst_zip {A B : Type} :
    ∀ (shape : List (List Type)) (E : Alts shape A) (U : Alts shape B),
      Alts.map Prod.fst (Alts.zip E U) = E
  | [], _, _ => rfl
  | Δ :: shape, (a, as), (b, bs) => by
    simp only [Alts.map, Alts.zip, Fn.map_fst_zip]
    rw [Alts.map_fst_zip shape as bs]

theorem Alts.map_snd_zip {A B : Type} :
    ∀ (shape : List (List Type)) (E : Alts shape A) (U : Alts shape B),
      Alts.map Prod.snd (Alts.zip E U) = U
  | [], _, _ => rfl
  | Δ :: shape, (a, as), (b, bs) => by
    simp only [Alts.map, Alts.zip, Fn.map_snd_zip]
    rw [Alts.map_snd_zip shape as bs]

theorem Fn.map_eq_true_of_all {A : Type} (Q : A → Prop) :
    ∀ (Δ : List Type) (g : Fn Δ A), Fn.all (Fn.map Q g) → Fn.map Q g = Fn.map (fun _ => True) g
  | [], g, h => propext ⟨fun _ => trivial, fun _ => h⟩
  | _ :: Δ, g, h => by
    simp only [Fn.map, Fn.all] at h ⊢
    funext x
    exact Fn.map_eq_true_of_all Q Δ (g x) (h x)

theorem Alts.map_eq_true_of_all {A : Type} (Q : A → Prop) :
    ∀ (shape : List (List Type)) (Z : Alts shape A),
      Alts.all (Alts.map Q Z) → Alts.map Q Z = Alts.map (fun _ => True) Z
  | [], _, _ => rfl
  | Δ :: shape, (a, as), h => by
    simp only [Alts.map, Alts.all] at h ⊢
    rw [Fn.map_eq_true_of_all Q Δ a h.1, Alts.map_eq_true_of_all Q shape as h.2]

/-- An eliminator natural in its result type (`ElimFn.elim_map`) relates the values of two
families of alternatives as the alternatives are related, pointwise -/
theorem elim_rel {X : Type} {L : List (List Type)} (elim : Elim X L)
    (law : ∀ {τ τ' : Type} (f : τ → τ') (x : X) (alts : Alts L τ),
      elim x (Alts.map f alts) = f (elim x alts))
    {A B : Type} (Q : A → B → Prop) (x : X) (E : Alts L A) (U : Alts L B)
    (hall : Alts.all (Alts.map (fun p => Q p.1 p.2) (Alts.zip E U))) :
    Q (elim x E) (elim x U) := by
  have hz : elim x (Alts.zip E U) = (elim x E, elim x U) := by
    apply Prod.ext
    · rw [← law Prod.fst x (Alts.zip E U), Alts.map_fst_zip]
    · rw [← law Prod.snd x (Alts.zip E U), Alts.map_snd_zip]
  have hq := law (fun p : A × B => Q p.1 p.2) x (Alts.zip E U)
  rw [Alts.map_eq_true_of_all _ _ _ hall, law (fun _ => True), hz] at hq
  exact of_eq_true hq.symm

theorem elim_rel_cast {X : Type} {L L₀ : List (List Type)} (elim : Elim X L)
    (law : ∀ {τ τ' : Type} (f : τ → τ') (x : X) (alts : Alts L τ),
      elim x (Alts.map f alts) = f (elim x alts))
    (hL : L₀ = L) {A B : Type} (Q : A → B → Prop) (x : X) (E : Alts L₀ A) (U : Alts L₀ B)
    (hall : Alts.all (Alts.map (fun p => Q p.1 p.2) (Alts.zip E U))) :
    Q (elim x (hL ▸ E)) (elim x (hL ▸ U)) := by
  subst hL
  exact elim_rel elim law Q x E U hall

/-! ## The theorem -/

section
variable {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] {σ : TyEnv}

theorem execU_of_exec_aux : ∀ n : Nat,
    (∀ {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G σ Γ τ), sizeOf s ≤ n →
      ∀ (env : Env N σ Γ) (v : τ.value.denote σ),
        Ty.toValue (s.exec env) = some v → s.execU env = some v) ∧
    (∀ {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N}
      (brs : SBranches N F G σ Γ shape τ), sizeOf brs ≤ n →
      ∀ (env : Env N σ Γ) (v : τ.value.denote σ),
        Alts.all (Alts.map (fun p => Ty.toValue p.1 = some v → p.2 = some v)
          (Alts.zip (brs.exec env) (brs.execU env))))
  | 0 => by
    refine ⟨?_, ?_⟩
    · intro Γ τ s hn; cases s <;> simp at hn
    · intro Γ shape τ brs hn; cases brs <;> simp at hn
  | n + 1 => by
    obtain ⟨ihS, ihB⟩ := execU_of_exec_aux n
    refine ⟨?_, ?_⟩
    · intro Γ τ s hn env v h
      cases s
      case pure => simpa only [Stmt.exec, Stmt.execU] using h
      case ret =>
        simp only [Stmt.exec, Stmt.execU, Ty.toValue] at h ⊢
        rw [ofResult_eq_some, Result.ok.injEq] at h
        rw [h]
      case fail =>
        simp only [Stmt.exec, Ty.toValue] at h
        rw [ofResult_eq_some] at h
        exact absurd h fail_not_ok
      case letVal =>
        rename_i e p k; simp only [Stmt.letVal.sizeOf_spec] at hn
        simp only [Stmt.exec, Stmt.execU] at h ⊢
        exact ihS k (by omega) _ v h
      case letStmt =>
        rename_i hα p s k; simp only [Stmt.letStmt.sizeOf_spec] at hn
        simp only [Stmt.exec, Stmt.execU] at h ⊢
        obtain ⟨y, hy, hty⟩ := Ty.exists_value hα (s.exec env)
        rw [ihS s (by omega) env y hty]
        simp only [Option.bind, hy]
        exact ihS k (by omega) _ v h
      case bindStmt =>
        rename_i p s k; simp only [Stmt.bindStmt.sizeOf_spec] at hn
        simp only [Stmt.exec, Stmt.execU, Ty.toValue] at h ⊢
        rw [ofResult_eq_some] at h
        obtain ⟨r, hr, hk⟩ := bind_ok_inv h
        rw [ihS s (by omega) env r ((Ty.toValue_result_iff _ _).mpr hr)]
        simp only [Option.bind]
        exact ihS k (by omega) _ v ((Ty.toValue_result_iff _ _).mpr hk)
      case call => simpa only [Stmt.exec, Stmt.execU, Ty.toValue] using h
      case global => simpa only [Stmt.exec, Stmt.execU, Ty.toValue] using h
      case scalarBinop =>
        simp only [Stmt.exec, Stmt.execU, Ty.toValue] at h ⊢
        rw [ofResult_eq_some] at h
        exact ScalarBinop.denoteU_of_denote _ _ _ _ _ h
      case neg => simpa only [Stmt.exec, Stmt.execU, Ty.toValue] using h
      case assert =>
        simp only [Stmt.exec, Stmt.execU, Ty.toValue] at h ⊢
        rw [ofResult_eq_some] at h
        unfold massert at h
        split at h
        · split
          · rfl
          · contradiction
        · exact absurd h fail_not_ok
      case ite =>
        rename_i c t e; simp only [Stmt.ite.sizeOf_spec] at hn
        simp only [Stmt.exec, Stmt.execU] at h ⊢
        split at h
        · split
          · exact ihS t (by omega) env v h
          · contradiction
        · split
          · contradiction
          · exact ihS e (by omega) env v h
      case switch =>
        rename_i T inst targs cargs shape hs scrut brs; simp only [Stmt.switch.sizeOf_spec] at hn
        simp only [Stmt.exec, Stmt.execU] at h ⊢
        exact elim_rel_cast (inst.elim _) (inst.elim_map _) hs
          (fun a b => Ty.toValue a = some v → b = some v) (scrut.denote env) _ _
          (ihB brs (by omega) env v) h
      case loop =>
        rename_i p init body; simp only [Stmt.loop.sizeOf_spec] at hn
        simp only [Stmt.exec, Stmt.execU, Ty.toValue] at h ⊢
        rw [ofResult_eq_some] at h
        refine loopU_of_loop _ _ (fun x r hr => ?_) _ v h
        exact ihS body (by omega) _ r ((Ty.toValue_result_iff _ _).mpr hr)
      case borrow =>
        rename_i args p k; simp only [Stmt.borrow.sizeOf_spec] at hn
        simp only [Stmt.exec, Stmt.execU, Ty.toValue] at h ⊢
        rw [ofResult_eq_some] at h
        obtain ⟨r, hr, hk⟩ := bind_ok_inv h
        rw [(ofResult_eq_some _ _).mpr hr]
        simp only [Option.bind]
        exact ihS k (by omega) _ v ((Ty.toValue_result_iff _ _).mpr hk)
    · intro Γ shape τ brs hn env v
      cases brs
      case nil => trivial
      case cons =>
        rename_i Δ shape b bs; simp only [SBranches.cons.sizeOf_spec] at hn
        simp only [SBranches.exec, SBranches.execU, Alts.zip, Alts.map, Alts.all, Fn.zip_curry,
          Fn.map_curry, Fn.all_curry]
        exact ⟨fun fields => ihS b (by omega) _ v, ihB bs (by omega) env v⟩

/-- On a run where the checked semantics returns a value, the unchecked semantics returns
the same value -/
theorem Stmt.execU_of_exec {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G σ Γ τ)
    (env : Env N σ Γ) (v : τ.value.denote σ) (h : Ty.toValue (s.exec env) = some v) :
    s.execU env = some v :=
  (execU_of_exec_aux (sizeOf s)).1 s (Nat.le_refl _) env v h

/-- The same, for a statement in `Result` -/
theorem Stmt.execU_of_exec_ok {Γ : List (Ty N)} {τ : Ty N} (s : Stmt N F G σ Γ (.result τ))
    (env : Env N σ Γ) (v : τ.denote σ) (h : s.exec env = .ok v) : s.execU env = some v :=
  s.execU_of_exec env v ((Ty.toValue_result_iff _ _).mpr h)

end

end IR

end Aeneas.Deep

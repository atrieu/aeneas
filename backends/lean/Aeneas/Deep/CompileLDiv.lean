module
public import Aeneas.Deep.CompileLStmt
@[expose] public section

/-! # The division routines (phase L.5)

The routines `__udiv64` and `__urem64` emitted with every program (`udiv`, `urem`) compute
the quotient and the remainder of two words by binary long division: 64 steps, each bringing
the next bit of the dividend down into the remainder (`2r + c`), then subtracting the divisor
when it fits (the quotient gains that bit). After `64 - j` steps the remainder and the
quotient are those of the top bits of the dividend, `a / 2^j` (`rem_step`, `quot_step`, from
`divmod_step`): the remainder stays below `2^63` before each step, so doubling it does not
overflow. The loops (`udiv_loop`, `urem_loop`) and the runs (`udiv_run`, `urem_run`) give
the assumption of the statement theorem, `DivOK`, for any program holding the two routines
(`DivIn.divOK`). -/

namespace Aeneas.Deep.CompileLCorrect

open Aeneas.Deep.CompileL

/-! ## One step -/

/-- One bit `c` brought down: the quotient and the remainder of `2x + c` from those of `x` -/
theorem divmod_step (X B c : Nat) (hB : 0 < B) (hc : c ≤ 1) :
    (2 * X + c) / B = 2 * (X / B) + (if B ≤ 2 * (X % B) + c then 1 else 0) ∧
    (2 * X + c) % B = (if B ≤ 2 * (X % B) + c then 2 * (X % B) + c - B else 2 * (X % B) + c) := by
  have hdm := Nat.div_add_mod X B
  have hlt := Nat.mod_lt X hB
  split
  · refine (Nat.div_mod_unique hB).mpr ⟨?_, by omega⟩
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    omega
  · refine (Nat.div_mod_unique hB).mpr ⟨?_, by omega⟩
    rw [Nat.mul_add, Nat.mul_zero, Nat.add_zero, Nat.mul_left_comm]
    omega

/-- The remainder with the next bit of the dividend (`i` the number of bits left) -/
abbrev remBit (a i r : L.Word) : L.Word :=
  (r <<< UInt64.ofNat 1) ||| ((a >>> (i - UInt64.ofNat 1)) &&& UInt64.ofNat 1)

theorem toNat_pos (w : L.Word) (h : w ≠ 0) : 0 < w.toNat := by
  rcases Nat.eq_zero_or_pos w.toNat with h' | h'
  · exact absurd (UInt64.toNat_inj.mp (by simpa using h')) h
  · exact h'

/-- The top `j + 1` bits of a word, below `2^63` (`j < 64`), and the next bit -/
theorem top_bits (a : L.Word) (j : Nat) :
    a.toNat / 2 ^ (j + 1) < 2 ^ 63 ∧ a.toNat / 2 ^ j = 2 * (a.toNat / 2 ^ (j + 1)) + (a.toNat / 2 ^ j) % 2 := by
  have hA : a.toNat < 2 ^ 64 := a.toNat_lt
  refine ⟨?_, ?_⟩
  · calc a.toNat / 2 ^ (j + 1) ≤ a.toNat / 2 ^ 1 :=
          Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by decide)
      _ < 2 ^ 63 := by omega
  · have h := Nat.div_add_mod (a.toNat / 2 ^ j) 2
    rw [Nat.div_div_eq_div_mul, show 2 ^ j * 2 = 2 ^ (j + 1) from (Nat.pow_succ ..).symm] at h
    omega

/-- The words of a step: the counter decremented, the remainder doubled with the next bit -/
theorem remBit_toNat (a i r : L.Word) (j : Nat) (hj : j < 64) (hi : i.toNat = j + 1) (hr : r.toNat < 2 ^ 63) :
    (i - UInt64.ofNat 1).toNat = j ∧ (remBit a i r).toNat = 2 * r.toNat + (a.toNat / 2 ^ j) % 2 := by
  have h1 : (UInt64.ofNat 1).toNat = 1 := rfl
  have hi' : (i - UInt64.ofNat 1).toNat = j := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; omega), h1]; omega
  refine ⟨hi', ?_⟩
  have hc : (a.toNat / 2 ^ j) % 2 < 2 ^ 1 := Nat.mod_lt _ (by decide)
  rw [remBit, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_and, UInt64.toNat_shiftRight, hi', h1,
    Nat.mod_eq_of_lt hj, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, show (1 : Nat) % 64 = 1 from rfl,
    Nat.mod_eq_of_lt (show r.toNat <<< 1 < 2 ^ 64 by rw [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt hc, Nat.shiftLeft_eq]
  omega

/-- A step of the remainder: from the remainder of the top `j + 1` bits, that of the top `j` -/
theorem rem_step (a b i r : L.Word) (j : Nat) (hj : j < 64) (hb : b ≠ 0) (hi : i.toNat = j + 1)
    (hr : r.toNat = (a.toNat / 2 ^ (j + 1)) % b.toNat) :
    (i - UInt64.ofNat 1).toNat = j ∧
    (if L.Cmp.eval .ule b (remBit a i r) then remBit a i r - b else remBit a i r).toNat =
      (a.toNat / 2 ^ j) % b.toNat := by
  obtain ⟨hX, hsplit⟩ := top_bits a j
  have hR : r.toNat < 2 ^ 63 := by rw [hr]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hX
  obtain ⟨hi', hr₁⟩ := remBit_toNat a i r j hj hi hR
  refine ⟨hi', ?_⟩
  obtain ⟨-, hmod⟩ := divmod_step (a.toNat / 2 ^ (j + 1)) b.toNat _ (toNat_pos b hb)
    (Nat.le_of_lt_succ (Nat.mod_lt (a.toNat / 2 ^ j) (by decide)))
  rw [hsplit, hmod, ← hr, ← hr₁]
  simp only [L.Cmp.eval, decide_eq_true_eq, UInt64.le_iff_toNat_le]
  split
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  · rfl

/-- A step of the quotient -/
theorem quot_step (a b i r q : L.Word) (j : Nat) (hj : j < 64) (hb : b ≠ 0) (hi : i.toNat = j + 1)
    (hr : r.toNat = (a.toNat / 2 ^ (j + 1)) % b.toNat) (hq : q.toNat = (a.toNat / 2 ^ (j + 1)) / b.toNat) :
    ((q <<< UInt64.ofNat 1) ||| L.Cmp.evalW .ule b (remBit a i r)).toNat = (a.toNat / 2 ^ j) / b.toNat := by
  obtain ⟨hX, hsplit⟩ := top_bits a j
  have hR : r.toNat < 2 ^ 63 := by rw [hr]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hX
  have hQ : q.toNat < 2 ^ 63 := by rw [hq]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hX
  obtain ⟨-, hr₁⟩ := remBit_toNat a i r j hj hi hR
  obtain ⟨hdiv, -⟩ := divmod_step (a.toNat / 2 ^ (j + 1)) b.toNat _ (toNat_pos b hb)
    (Nat.le_of_lt_succ (Nat.mod_lt (a.toNat / 2 ^ j) (by decide)))
  rw [hsplit, hdiv, ← hr, ← hq, ← hr₁]
  simp only [L.Cmp.evalW, L.Cmp.eval, decide_eq_true_eq, UInt64.le_iff_toNat_le]
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, show (UInt64.ofNat 1).toNat = 1 from rfl,
    show (1 : Nat) % 64 = 1 from rfl, Nat.mod_eq_of_lt (show q.toNat <<< 1 < 2 ^ 64 by rw [Nat.shiftLeft_eq]; omega)]
  split
  · rw [show (1 : UInt64).toNat = 1 from rfl, ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2 ^ 1),
      Nat.shiftLeft_eq]
    omega
  · rw [show (0 : UInt64).toNat = 0 from rfl, Nat.or_zero, Nat.shiftLeft_eq]
    omega

/-! ## The loops -/

theorem exec_while_done (p : L.Prog) (n : Nat) (c : L.Cond) (hc : pureC c = true) (s : L.Stmt) (st : L.St)
    (hcv : cval st.loc c = false) : (L.exec p (n + 1) (.while c s)).run st = .ok (.normal, st) := by
  show (L.step p (L.exec p n) (.while c s)).run st = _
  simp only [L.step]
  refine L.run_bind_of (evalC_pure c hc st) ?_
  rw [hcv]
  rfl

theorem toNat_eq_zero (w : L.Word) : w.toNat = 0 ↔ w = 0 := by
  constructor
  · intro h; exact UInt64.toNat_inj.mp (by simpa using h)
  · rintro rfl; rfl

/-- The condition of the loops: bits left -/
abbrev divCond : L.Cond := .cmp .ne (.var 2) (word 0)

theorem divCond_val (loc : L.Locals) : cval loc divCond = !decide ((loc 2).toNat = 0) := by
  simp only [cval, pval, L.Cmp.eval, word, toNat_eq_zero]
  rfl

/-- The step bringing down the next bit into the remainder (local 3; the dividend is local
0, the bits left local 2) -/
abbrev remStep : L.Stmt :=
  .set 3 (.bin .or (.bin .shl (.var 3) (word 1)) (.bin .and (.bin .shr (.var 0) (.var 2)) (word 1)))

/-- The subtraction of the divisor (local 1) when it fits -/
abbrev subStep : L.Stmt := .ite (.cmp .ule (.var 1) (.var 3)) (.set 3 (.bin .sub (.var 3) (.var 1))) .skip

abbrev udivBody : List L.Stmt :=
  [.set 2 (.bin .sub (.var 2) (word 1)), remStep,
   .set 4 (.bin .or (.bin .shl (.var 4) (word 1)) (.cmpw .ule (.var 1) (.var 3))), subStep]

abbrev uremBody : List L.Stmt := [.set 2 (.bin .sub (.var 2) (word 1)), remStep, subStep]

theorem udiv_body : udiv.body = seqOf [.set 2 (word 64), .set 3 (word 0), .set 4 (word 0),
    .while divCond (seqOf udivBody), .ret [.var 4]] := rfl

theorem urem_body : urem.body = seqOf [.set 2 (word 64), .set 3 (word 0),
    .while divCond (seqOf uremBody), .ret [.var 3]] := rfl

/-- The subtraction step, run -/
theorem subStep_run (p : L.Prog) (s : L.St) :
    (L.exec p 1 subStep).run s = .ok (.normal,
      if L.Cmp.eval .ule (s.loc 1) (s.loc 3) then s.setLoc 3 (s.loc 3 - s.loc 1) else s) := by
  show (L.exec p (0 + 1) (.ite _ _ _)).run s = _
  rw [exec_ite p 0 _ rfl]
  show (if L.Cmp.eval .ule (s.loc 1) (s.loc 3) then _ else _) = _
  split
  · exact exec_set p 0 3 _ rfl s
  · rfl

/-- The loop of `__urem64`: from the remainder of the top `j` bits, the remainder -/
theorem urem_loop (p : L.Prog) (a b : L.Word) (hb : b ≠ 0) : ∀ (j : Nat), j ≤ 64 → ∀ (s : L.St),
    s.loc 0 = a → s.loc 1 = b → (s.loc 2).toNat = j → (s.loc 3).toNat = (a.toNat / 2 ^ j) % b.toNat →
    ∃ s', (∃ m, (L.exec p m (.while divCond (seqOf uremBody))).run s = .ok (.normal, s')) ∧
      s'.mem = s.mem ∧ (s'.loc 3).toNat = a.toNat % b.toNat := by
  intro j
  induction j with
  | zero =>
    intro _ s _ _ h2 h3
    refine ⟨s, ⟨1, exec_while_done p 0 _ rfl _ s ?_⟩, rfl, by simpa using h3⟩
    rw [divCond_val, h2]; rfl
  | succ j ih =>
    intro hj s h0 h1 h2 h3
    obtain ⟨hi', hr'⟩ := rem_step a b (s.loc 2) (s.loc 3) j (by omega) hb h2 h3
    let s₁ := s.setLoc 2 (s.loc 2 - UInt64.ofNat 1)
    let s₂ := s₁.setLoc 3 (remBit a (s.loc 2) (s.loc 3))
    let s₃ := if L.Cmp.eval .ule b (remBit a (s.loc 2) (s.loc 3))
      then s₂.setLoc 3 (remBit a (s.loc 2) (s.loc 3) - b) else s₂
    have hb₃ : RunsTo p uremBody s .normal s₃ := by
      refine RunsTo.cons (s₁ := s₁) ⟨1, exec_set p 0 2 _ rfl s⟩ (RunsTo.cons (s₁ := s₂) ⟨1, ?_⟩ ⟨1, ?_⟩)
      · rw [exec_set p 0 3 _ rfl s₁]
        simp [s₁, s₂, remBit, pval, L.BinOp.eval, L.St.setLoc, word, h0]
      · rw [seqOf, subStep_run]
        simp [s₃, s₂, s₁, L.St.setLoc, h1]
    obtain ⟨s', hrun, hmem, hr⟩ := ih (by omega) s₃
      (by simp only [s₃]; split <;> simp [s₂, s₁, L.St.setLoc, h0])
      (by simp only [s₃]; split <;> simp [s₂, s₁, L.St.setLoc, h1])
      (by simp only [s₃]; split <;> simpa [s₂, s₁, L.St.setLoc] using hi')
      (by simp only [s₃]; split <;> simp_all [s₂, s₁, L.St.setLoc])
    refine ⟨s', RunsTo.while_cont rfl ?_ hb₃ hrun, ?_, hr⟩
    · rw [divCond_val, h2]; rfl
    · rw [hmem]; simp only [s₃]; split <;> rfl

/-- The loop of `__udiv64`: from the remainder and the quotient of the top `j` bits, the
quotient -/
theorem udiv_loop (p : L.Prog) (a b : L.Word) (hb : b ≠ 0) : ∀ (j : Nat), j ≤ 64 → ∀ (s : L.St),
    s.loc 0 = a → s.loc 1 = b → (s.loc 2).toNat = j →
    (s.loc 3).toNat = (a.toNat / 2 ^ j) % b.toNat → (s.loc 4).toNat = (a.toNat / 2 ^ j) / b.toNat →
    ∃ s', (∃ m, (L.exec p m (.while divCond (seqOf udivBody))).run s = .ok (.normal, s')) ∧
      s'.mem = s.mem ∧ (s'.loc 4).toNat = a.toNat / b.toNat := by
  intro j
  induction j with
  | zero =>
    intro _ s _ _ h2 _ h4
    refine ⟨s, ⟨1, exec_while_done p 0 _ rfl _ s ?_⟩, rfl, by simpa using h4⟩
    rw [divCond_val, h2]; rfl
  | succ j ih =>
    intro hj s h0 h1 h2 h3 h4
    obtain ⟨hi', hr'⟩ := rem_step a b (s.loc 2) (s.loc 3) j (by omega) hb h2 h3
    have hq' := quot_step a b (s.loc 2) (s.loc 3) (s.loc 4) j (by omega) hb h2 h3 h4
    let r₁ := remBit a (s.loc 2) (s.loc 3)
    let s₁ := s.setLoc 2 (s.loc 2 - UInt64.ofNat 1)
    let s₂ := s₁.setLoc 3 r₁
    let s₃ := s₂.setLoc 4 ((s.loc 4 <<< UInt64.ofNat 1) ||| L.Cmp.evalW .ule b r₁)
    let s₄ := if L.Cmp.eval .ule b r₁ then s₃.setLoc 3 (r₁ - b) else s₃
    have hb₄ : RunsTo p udivBody s .normal s₄ := by
      refine RunsTo.cons (s₁ := s₁) ⟨1, exec_set p 0 2 _ rfl s⟩
        (RunsTo.cons (s₁ := s₂) ⟨1, ?_⟩ (RunsTo.cons (s₁ := s₃) ⟨1, ?_⟩ ⟨1, ?_⟩))
      · rw [exec_set p 0 3 _ rfl s₁]
        simp [s₁, s₂, r₁, remBit, pval, L.BinOp.eval, L.St.setLoc, word, h0]
      · rw [exec_set p 0 4 _ rfl s₂]
        simp [s₂, s₃, s₁, r₁, remBit, pval, L.BinOp.eval, L.St.setLoc, word, h1]
      · rw [seqOf, subStep_run]
        simp [s₄, s₃, s₂, s₁, L.St.setLoc, h1]
    obtain ⟨s', hrun, hmem, hq⟩ := ih (by omega) s₄
      (by simp only [s₄]; split <;> simp [s₃, s₂, s₁, L.St.setLoc, h0])
      (by simp only [s₄]; split <;> simp [s₃, s₂, s₁, L.St.setLoc, h1])
      (by simp only [s₄]; split <;> simpa [s₃, s₂, s₁, L.St.setLoc] using hi')
      (by simp only [s₄]; split <;> simp_all [s₃, s₂, s₁, L.St.setLoc, r₁])
      (by simp only [s₄]; split <;> simpa [s₃, s₂, s₁, L.St.setLoc, r₁] using hq')
    refine ⟨s', RunsTo.while_cont rfl ?_ hb₄ hrun, ?_, hq⟩
    · rw [divCond_val, h2]; rfl
    · rw [hmem]; simp only [s₄]; split <;> rfl

/-! ## The routines -/

/-- The first bits of the dividend, none: remainder and quotient zero -/
theorem top_bits_none (a b : L.Word) : (a.toNat / 2 ^ 64) % b.toNat = 0 ∧ (a.toNat / 2 ^ 64) / b.toNat = 0 := by
  rw [Nat.div_eq_of_lt a.toNat_lt]; simp

/-- `__udiv64` returns the quotient of its arguments, the memory unchanged -/
theorem udiv_run (p : L.Prog) (hp : p.lookup "__udiv64" = some udiv) (a b : L.Word) (mem : L.Mem) (hb : b ≠ 0) :
    ∃ n, L.run p n "__udiv64" [a, b] mem = .ok ([a / b], mem) := by
  let s₀ : L.St := { mem := mem, loc := L.Locals.init [a, b] }
  let s₁ := s₀.setLoc 2 (UInt64.ofNat 64)
  let s₂ := s₁.setLoc 3 (UInt64.ofNat 0)
  let s₃ := s₂.setLoc 4 (UInt64.ofNat 0)
  obtain ⟨s', hloop, hmem, hq⟩ := udiv_loop p a b hb 64 (Nat.le_refl _) s₃
    (by simp [s₃, s₂, s₁, s₀, L.St.setLoc, L.Locals.init]) (by simp [s₃, s₂, s₁, s₀, L.St.setLoc, L.Locals.init])
    (by show (UInt64.ofNat 64).toNat = 64; rfl)
    (by show (UInt64.ofNat 0).toNat = _; rw [(top_bits_none a b).1]; rfl)
    (by show (UInt64.ofNat 0).toNat = _; rw [(top_bits_none a b).2]; rfl)
  have hq' : s'.loc 4 = a / b := UInt64.toNat_inj.mp (by rw [hq, UInt64.toNat_div])
  obtain ⟨n, hn⟩ : RunsTo p [.set 2 (word 64), .set 3 (word 0), .set 4 (word 0),
      .while divCond (seqOf udivBody), .ret [.var 4]] s₀ (.ret [a / b]) s' :=
    RunsTo.cons (s₁ := s₁) ⟨1, exec_set p 0 2 _ rfl s₀⟩ (RunsTo.cons (s₁ := s₂) ⟨1, exec_set p 0 3 _ rfl s₁⟩
      (RunsTo.cons (s₁ := s₃) ⟨1, exec_set p 0 4 _ rfl s₂⟩ (RunsTo.cons hloop
        ⟨1, by rw [seqOf, exec_ret p 0 _ rfl s']; simp [pval, hq']⟩)))
  refine ⟨n, ?_⟩
  unfold L.run L.invoke
  rw [L.run_bind_of (lookupFn_of p "__udiv64" udiv hp _)
    (callFn_of (L.exec p n) udiv [a, b] mem _ _ _ (by rw [udiv_body]; exact hn))]
  rw [hmem]; rfl

/-- `__urem64` returns the remainder of its arguments, the memory unchanged -/
theorem urem_run (p : L.Prog) (hp : p.lookup "__urem64" = some urem) (a b : L.Word) (mem : L.Mem) (hb : b ≠ 0) :
    ∃ n, L.run p n "__urem64" [a, b] mem = .ok ([a % b], mem) := by
  let s₀ : L.St := { mem := mem, loc := L.Locals.init [a, b] }
  let s₁ := s₀.setLoc 2 (UInt64.ofNat 64)
  let s₂ := s₁.setLoc 3 (UInt64.ofNat 0)
  obtain ⟨s', hloop, hmem, hr⟩ := urem_loop p a b hb 64 (Nat.le_refl _) s₂
    (by simp [s₂, s₁, s₀, L.St.setLoc, L.Locals.init]) (by simp [s₂, s₁, s₀, L.St.setLoc, L.Locals.init])
    (by show (UInt64.ofNat 64).toNat = 64; rfl)
    (by show (UInt64.ofNat 0).toNat = _; rw [(top_bits_none a b).1]; rfl)
  have hr' : s'.loc 3 = a % b := UInt64.toNat_inj.mp (by rw [hr, UInt64.toNat_mod])
  obtain ⟨n, hn⟩ : RunsTo p [.set 2 (word 64), .set 3 (word 0), .while divCond (seqOf uremBody), .ret [.var 3]]
      s₀ (.ret [a % b]) s' :=
    RunsTo.cons (s₁ := s₁) ⟨1, exec_set p 0 2 _ rfl s₀⟩ (RunsTo.cons (s₁ := s₂) ⟨1, exec_set p 0 3 _ rfl s₁⟩
      (RunsTo.cons hloop ⟨1, by rw [seqOf, exec_ret p 0 _ rfl s']; simp [pval, hr']⟩))
  refine ⟨n, ?_⟩
  unfold L.run L.invoke
  rw [L.run_bind_of (lookupFn_of p "__urem64" urem hp _)
    (callFn_of (L.exec p n) urem [a, b] mem _ _ _ (by rw [urem_body]; exact hn))]
  rw [hmem]; rfl

/-- The division routines are in the program -/
def DivIn (prog : L.Prog) : Prop := prog.lookup "__udiv64" = some udiv ∧ prog.lookup "__urem64" = some urem

/-- A program ending with the routines `compileCrate` emits holds them, when no function before
them has their names -/
theorem DivIn.append (prog : L.Prog) (h₁ : prog.lookup "__udiv64" = none) (h₂ : prog.lookup "__urem64" = none) :
    DivIn (prog ++ [("__udiv64", udiv), ("__urem64", urem), ("__alloc", allocFn)]) := by
  constructor <;> simp only [List.lookup_append, h₁, h₂, Option.none_or] <;> rfl

/-- The division routines of a program holding them are correct: the assumption of the
statement theorem -/
theorem DivIn.divOK {prog : L.Prog} (h : DivIn prog) : DivOK prog :=
  ⟨fun a b mem hb => udiv_run prog h.1 a b mem hb, fun a b mem hb => urem_run prog h.2 a b mem hb⟩

end Aeneas.Deep.CompileLCorrect

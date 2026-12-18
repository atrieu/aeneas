module
public import Aeneas.Deep.Basic
public import Aeneas.Deep.Tactic
public import Aeneas.Deep.Compile
public import Aeneas.Deep.Inline
public import Aeneas.Deep.CDriver
public meta import Aeneas.Deep.CDriver
import Aeneas.Tactic.Misc.FCongr.FCongr
@[expose] public section

/-! # Replacement terms

A crate in the shape of the translation of `for x in &mut a { *x *= 2 }` on an array of four
elements (`double4`: an `IterMut`, whose loop state holds the composition of the backward
functions). Its generated term does not compile (here, the escape hatch); a replacement, the
doubling of the four elements written out with the primitives of arrays, is proved to denote
the function from the unrolling of the loop (`IterMut.loop_updateBody_eq`), and recorded by
`#deep_replace`: the drivers take it. -/

open Aeneas Aeneas.Std Result

namespace Aeneas.Deep.Tests.Replace

/-- The loop body, as the translation writes it -/
def double4_loop.body (iter : core.slice.iter.IterMut U64)
    (back : core.slice.iter.IterMut U64 → core.slice.iter.IterMut U64) :
    Result (ControlFlow ((core.slice.iter.IterMut U64) ×
      (core.slice.iter.IterMut U64 → core.slice.iter.IterMut U64)) (core.slice.iter.IterMut U64)) := do
  let (o, iter1, next_back) ← core.slice.iter.IteratorIterMut.next iter
  match o with
  | none => ok (ControlFlow.done (let im := next_back iter1 none
                                  back im))
  | some x =>
    let x1 ← x * 2#u64
    ok (ControlFlow.cont (iter1, fun im => let im1 := next_back im (some x1)
                                           back im1))

def double4_loop (iter : core.slice.iter.IterMut U64)
    (back : core.slice.iter.IterMut U64 → core.slice.iter.IterMut U64) :
    Result (core.slice.iter.IterMut U64) :=
  loop (fun (iter1, back1) => double4_loop.body iter1 back1) (iter, back)

def double4 (a : Std.Array U64 4#usize) : Result (Std.Array U64 4#usize) := do
  let (iter, into_iter_back) ←
    MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter a
  let back ← double4_loop iter (fun im => im)
  ok (into_iter_back back)

/-! ## The closed world -/

inductive TypeName where
  deriving Repr, DecidableEq

instance : TypeNames TypeName where
  denote t _ := nomatch t
  variants t := nomatch t
  elim? t _ := nomatch t

local notation "U64T" => Ty.scalar (ScalarTy.u UScalarTy.U64)
local notation "UsizeT" => Ty.scalar (ScalarTy.u UScalarTy.Usize)
local notation "A4" => Ty.array (Ty.scalar (ScalarTy.u UScalarTy.U64)) (CArg.lit 4 (by decide))

inductive FunName where
  | double4
  deriving DecidableEq, Repr

instance : FunNames FunName TypeName where
  defs
    | .double4 => ⟨⟨[A4], .result A4⟩, fun _ => double4⟩

inductive GlobalName where
  deriving Repr

instance : GlobalNames GlobalName TypeName where
  defs g := nomatch g

local notation "DeepExpr" => Expr TypeName FunName GlobalName

/-! ## The generated term (here, the escape hatch) -/

def double4.deep : DeepExpr ⟨[], []⟩ [A4] (.result A4) :=
  .shallow (.result A4) fun env => match env with | .cons a .nil => double4 a

theorem double4.deep_eq (a : Std.Array U64 4#usize) :
    double4 a = double4.deep.denote (a ::ₑ .nil) := by deep_rfl

example : (Compile.compile double4.deep).toBool = false := by decide

/-! ## The replacement -/

/-- The doubling of the elements written out: the elements doubled in order, then written -/
def double4_alt (a : Std.Array U64 4#usize) : Result (Std.Array U64 4#usize) := do
  let x0 ← Array.index_usize a 0#usize
  let d0 ← x0 * 2#u64
  let x1 ← Array.index_usize a 1#usize
  let d1 ← x1 * 2#u64
  let x2 ← Array.index_usize a 2#usize
  let d2 ← x2 * 2#u64
  let x3 ← Array.index_usize a 3#usize
  let d3 ← x3 * 2#u64
  let a3 ← Array.update a 3#usize d3
  let a2 ← Array.update a3 2#usize d2
  let a1 ← Array.update a2 1#usize d1
  Array.update a1 0#usize d0

theorem double4_loop_eq (it back) : double4_loop it back =
    loop (fun (p : core.slice.iter.IterMut U64 × (core.slice.iter.IterMut U64 → core.slice.iter.IterMut U64)) =>
      core.slice.iter.IterMut.updateBody (fun x => x * 2#u64) p.1 p.2) (it, back) := by
  unfold double4_loop
  have hbody : ∀ it back, double4_loop.body it back =
      core.slice.iter.IterMut.updateBody (fun x => x * 2#u64) it back := by iter_mut_update_body
  simp only [hbody]

/-- The function is its doubling written out: the loop unrolled -/
theorem double4_eq_alt (a : Std.Array U64 4#usize) : double4 a = double4_alt a := by
  unfold double4 double4_alt
  simp only [double4_loop_eq]
  generalize (2#u64 : U64) = two
  simp only [MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter, bind_ok, uncurry]
  rw [IterMut.loop_updateBody_eq _ _ 4 0 _ (by simp)]
  simp only [IterMut.updFrom]
  simp [Array.index_usize, Array.update, Array.to_slice, Slice.setAtNat, Array.from_slice]

local notation "x0" => Expr.var Var.zero
/-- The variable of index `i` -/
def v {Γ : List (Ty TypeName)} {τ : Ty TypeName} : (i : Nat) → Γ[i]? = some τ → Var TypeName Γ τ :=
  fun i h => match Γ, i, h with
    | _ :: _, 0, h => by cases h; exact .zero
    | _ :: _, i + 1, h => .succ (v i h)

/-- The read of the element `i` of the array at the variable `a`, doubled -/
def dbl {Γ : List (Ty TypeName)} {β : Ty TypeName} (a : Var TypeName Γ A4) (i : Nat) (hi : i ≤ UScalar.cMax .Usize)
    (k : DeepExpr ⟨[], []⟩ (U64T :: U64T :: Γ) (.result β)) : DeepExpr ⟨[], []⟩ Γ (.result β) :=
  .bind (.call (.prim .arrayIndex) [U64T] [.lit 4 (by decide)] [A4, UsizeT] (.result U64T) rfl rfl
      (.cons (.var a) (.cons (.uscalarLit .Usize i hi) .nil))) .var
    (.bind (.scalarBinop .mul (.u .U64) x0 (.uscalarLit .U64 2 (by decide))) .var k)

/-- The write of the element `i` of the array at the variable `a`, the value at `d` -/
def upd {Γ : List (Ty TypeName)} (a : Var TypeName Γ A4) (d : Var TypeName Γ U64T) (i : Nat)
    (hi : i ≤ UScalar.cMax .Usize) : DeepExpr ⟨[], []⟩ Γ (.result A4) :=
  .call (.prim .arrayUpdate) [U64T] [.lit 4 (by decide)] [A4, UsizeT, U64T] (.result A4) rfl rfl
    (.cons (.var a) (.cons (.uscalarLit .Usize i hi) (.cons (.var d) .nil)))

def double4.deep_replace : DeepExpr ⟨[], []⟩ [A4] (.result A4) :=
  -- a = 0
  dbl (v 0 rfl) 0 (by decide) <|
  -- d0 = 0, x0 = 1, a = 2
  dbl (v 2 rfl) 1 (by decide) <|
  dbl (v 4 rfl) 2 (by decide) <|
  dbl (v 6 rfl) 3 (by decide) <|
  -- d3 = 0, x3 = 1, d2 = 2, x2 = 3, d1 = 4, x1 = 5, d0 = 6, x0 = 7, a = 8
  .bind (upd (v 8 rfl) (v 0 rfl) 3 (by decide)) .var <|
  .bind (upd (v 0 rfl) (v 3 rfl) 2 (by decide)) .var <|
  .bind (upd (v 0 rfl) (v 6 rfl) 1 (by decide)) .var <|
  upd (v 0 rfl) (v 9 rfl) 0 (by decide)

theorem double4.deep_replace_eq (a : Std.Array U64 4#usize) :
    double4 a = double4.deep_replace.denote (a ::ₑ .nil) := by
  rw [double4_eq_alt]
  deep_rfl

/-! A replacement whose theorem is not about the function is refused -/

def double4_twice (a : Std.Array U64 4#usize) : Result (Std.Array U64 4#usize) := do
  let b ← double4 a
  double4 b

def double4_twice.deep : DeepExpr ⟨[], []⟩ [A4] (.result A4) :=
  .shallow (.result A4) fun env => match env with | .cons a .nil => double4_twice a

theorem double4_twice.deep_eq (a : Std.Array U64 4#usize) :
    double4_twice a = double4_twice.deep.denote (a ::ₑ .nil) := by deep_rfl

def double4_twice.deep_replace : DeepExpr ⟨[], []⟩ [A4] (.result A4) := double4.deep_replace

theorem double4_twice.deep_replace_eq (a : Std.Array U64 4#usize) :
    double4 a = double4_twice.deep_replace.denote (a ::ₑ .nil) := double4.deep_replace_eq a

end Aeneas.Deep.Tests.Replace

#deep_replace Aeneas.Deep.Tests.Replace.double4

/--
error: #deep_replace: Aeneas.Deep.Tests.Replace.double4_twice.deep_replace_eq states
  ∀ (a : Std.Array U64 4#usize),
    Deep.Tests.Replace.double4 a = Deep.Tests.Replace.double4_twice.deep_replace.denote (a ::ₑ Deep.Env.nil)
not
  ∀ (a : Std.Array U64 4#usize),
    Deep.Tests.Replace.double4_twice a = Deep.Tests.Replace.double4_twice.deep_replace.denote (a ::ₑ Deep.Env.nil)
-/
#guard_msgs in
#deep_replace Aeneas.Deep.Tests.Replace.double4_twice

namespace Aeneas.Deep.Tests.Replace

-- the replacement compiles
example : (Compile.compile double4.deep_replace).toBool = true := by decide

end Aeneas.Deep.Tests.Replace

-- the drivers take the replacement, under the name of the function
open Lean Elab Command Aeneas.Deep in
run_cmd do
  let terms ← liftTermElabM (crateDeepTerms (some `Aeneas.Deep.Tests.Replace))
  unless terms.contains (`Aeneas.Deep.Tests.Replace.double4.deep_replace, "double4") do
    throwError "the replacement: {terms}"
  -- the refused replacement is not taken
  unless terms.contains (`Aeneas.Deep.Tests.Replace.double4_twice.deep, "double4_twice") do
    throwError "the refused replacement: {terms}"

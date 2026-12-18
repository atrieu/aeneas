module
public import Lean
public import Aeneas.Std
public import Aeneas.Deep.Basic
@[expose] public section

/-! # Replacement terms

A function whose generated deep term uses what the IR does not have can be given a
*replacement*: a deep term written by hand, `f.deep_replace`, with the theorem that it denotes
the function, `f.deep_replace_eq`, stated as the generated theorem `f.deep_eq` with
`f.deep_replace` in place of `f.deep`. The command `#deep_replace f` checks the type of the term
against the type of `f.deep`, and the statement of the theorem against `f.deep_eq`; it then
records the replacement, `f.deep_replace_ok` (the theorem, restated from `f.deep_eq`). The
drivers take `f.deep_replace` for `f` when it is recorded (`variantOf`, `Inline.lean`). Nothing
is trusted: the replacement is checked by its theorem, as the generated terms are.

The idiom the IR does not have here is the update of the elements of an array through an
`IterMut` (`for x in &mut a { *x = g(*x) }`): the state of the loop holds the composition of the
backward functions of the elements. `IterMut.loop_updateBody_eq` unrolls the loop: it is
`IterMut.updFrom`, which applies `g` to the elements in order and composes the writes. At a
length known in advance, `updFrom` unfolds to the calls of `g` and the writes, the code a
replacement can be written with (the primitives of arrays). -/

namespace Aeneas.Deep

open Lean Meta Elab Command Term

/-! ## The update loop of an `IterMut`, unrolled -/

namespace IterMut

open Aeneas.Std Result

variable {T : Type}

/-- The update loop over an `IterMut` of the slice `s` from the index `i`, with `n` steps at
most: the image under `g` of each element from `i`, in order, then the backward function `back`
applied to the iterator with these elements written -/
def updFrom (g : T → Result T) (s : Slice T) :
    Nat → Nat → (core.slice.iter.IterMut T → core.slice.iter.IterMut T) →
      Result (core.slice.iter.IterMut T)
  | 0, i, back => ok (back ⟨s, i⟩)
  | n + 1, i, back =>
    if h : i < s.val.length then do
      let d ← g s[i]
      updFrom g s n (i + 1) (fun im => back { im with slice := im.slice.setAtNat i d })
    else ok (back ⟨s, i⟩)

/-- A step of the loop on an element -/
theorem updateBody_lt (g : T → Result T) (s : Slice T) (i : Nat)
    (back : core.slice.iter.IterMut T → core.slice.iter.IterMut T) (h : i < s.val.length) :
    core.slice.iter.IterMut.updateBody g ⟨s, i⟩ back =
      (do
        let x1 ← g s[i]
        ok (ControlFlow.cont ((⟨s, i + 1⟩ : core.slice.iter.IterMut T),
          fun (im : core.slice.iter.IterMut T) => back { im with slice := im.slice.setAtNat i x1 }))) := by
  unfold core.slice.iter.IterMut.updateBody core.slice.iter.IteratorIterMut.next
  rw [dite_eq_left_of_eq_true (eq_true (by simpa using h))]
  simp only [bind_ok]
  rfl

/-- The last step of the loop, past the elements -/
theorem updateBody_ge (g : T → Result T) (s : Slice T) (i : Nat)
    (back : core.slice.iter.IterMut T → core.slice.iter.IterMut T) (h : ¬ i < s.val.length) :
    core.slice.iter.IterMut.updateBody g ⟨s, i⟩ back = ok (ControlFlow.done (back ⟨s, i⟩)) := by
  unfold core.slice.iter.IterMut.updateBody core.slice.iter.IteratorIterMut.next
  rw [dite_eq_right_of_eq_false (eq_false (by simpa using h))]
  simp only [bind_ok]
  rfl

/-- The update loop of an `IterMut` is `updFrom`, given enough steps -/
theorem loop_updateBody_eq (g : T → Result T) (s : Slice T) :
    ∀ (n i : Nat) (back : core.slice.iter.IterMut T → core.slice.iter.IterMut T),
    s.val.length - i ≤ n →
    loop (fun (p : core.slice.iter.IterMut T × (core.slice.iter.IterMut T → core.slice.iter.IterMut T)) =>
      core.slice.iter.IterMut.updateBody g p.1 p.2) (⟨s, i⟩, back) = updFrom g s n i back := by
  intro n
  induction n with
  | zero =>
    intro i back hn
    rw [loop]
    have hi : ¬ i < s.val.length := by omega
    simp only [updateBody_ge g s i back hi, bind_ok, updFrom]
  | succ n ih =>
    intro i back hn
    rw [loop]
    by_cases hi : i < s.val.length
    · simp only [updateBody_lt g s i back hi, Std.bind_assoc, bind_ok, updFrom, hi, _root_.dite_true]
      congr 1
      funext x1
      exact ih (i + 1) _ (by omega)
    · simp only [updateBody_ge g s i back hi, bind_ok, updFrom, hi, _root_.dite_false]

end IterMut

/-! ## The replacements -/

/-- The replacement of the deep term `f.deep`: `f.deep_replace` -/
meta def replaceTerm (deep : Name) : Name := deep.getPrefix ++ `deep_replace

/-- Its theorem, as written with it -/
meta def replaceThm (deep : Name) : Name := deep.getPrefix ++ `deep_replace_eq

/-- Its theorem, restated by `#deep_replace` from `f.deep_eq`: the replacement is recorded -/
meta def replaceOk (deep : Name) : Name := deep.getPrefix ++ `deep_replace_ok

syntax (name := deepReplace) "#deep_replace " ident : command

/-- Check and record the replacement of the deep term of the function `f` (above) -/
elab_rules : command
  | `(#deep_replace $f:ident) => do
    let fn ← liftCoreM <| realizeGlobalConstNoOverload f
    let deep := fn ++ `deep
    let env ← getEnv
    for n in [deep, fn ++ `deep_eq, replaceTerm deep, replaceThm deep] do
      unless env.contains n do throwError "#deep_replace: {n} is not defined"
    liftTermElabM do
      let ciD ← getConstInfo deep
      let ciR ← getConstInfo (replaceTerm deep)
      unless ciD.levelParams == ciR.levelParams do
        throwError "#deep_replace: {replaceTerm deep} and {deep} have different universe parameters"
      unless ← isDefEq ciD.type ciR.type do
        throwError "#deep_replace: {replaceTerm deep} has the type{indentExpr ciR.type}\nnot the type of {deep}{indentExpr ciD.type}"
      -- the statement of `f.deep_eq`, the replacement in place of the generated term
      let ciE ← getConstInfo (fn ++ `deep_eq)
      let stmt := ciE.type.replace fun e =>
        if e.isConstOf deep then some (mkConst (replaceTerm deep) e.constLevels!) else none
      let ciT ← getConstInfo (replaceThm deep)
      unless ciT.levelParams == ciE.levelParams do
        throwError "#deep_replace: {replaceThm deep} and {fn ++ `deep_eq} have different universe parameters"
      unless ← isDefEq stmt ciT.type do
        throwError "#deep_replace: {replaceThm deep} states{indentExpr ciT.type}\nnot{indentExpr stmt}"
      addDecl <| .thmDecl {
        name := replaceOk deep
        levelParams := ciE.levelParams
        type := stmt
        value := mkConst (replaceThm deep) (ciE.levelParams.map mkLevelParam) }

end Aeneas.Deep

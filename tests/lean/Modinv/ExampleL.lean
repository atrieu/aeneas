import Aeneas.Deep.LDriver
import Modinv.Example

/-! # The modular inversion example compiled to L, correct (phase L.6)

`#deep_l_theorem modinv` states and proves the crate theorem of the six definitions of the
crate (`P`, `mul_mod`, the loop body and the loop of `pow_mod`, `pow_mod`, `inv_mod`), callees
first: they are correct in their program `lProg` (the program `#deep_l` prints, `GenL.lean`)
with no hypothesis but the platform (`l_correct`). `l_correct_of` is the crate theorem
`crate_correct_rec` for any program holding the compiled functions, every hypothesis discharged
by the tactics `l_defs_ok` (the IR of each definition, its comparisons, its layout) and
`l_crate_callees` (its callees are the earlier definitions, whose models are the call sites' by
the denotation theorems `f.deep_eq`); that each definition compiles to L and that the names of
the program are distinct are evaluated by the compiled code (`native_decide`, `l_compiled`,
`l_names`: the kernel runs out of memory evaluating the compilation of the loop body, and the
names, through `reprStr`, do not reduce). For instance the L function `inv_mod` returns the
word of the result whenever the model returns (`inv_mod_l`). -/

open Aeneas Aeneas.Std Aeneas.Deep Aeneas.Deep.IR Aeneas.Deep.Compile Aeneas.Deep.CompileL
open Aeneas.Deep.CompileLCorrect
open CPrint (ctorName AnyDeep)

#deep_l_theorem modinv

namespace modinv

local notation "U64T" => Ty.scalar (ScalarTy.u UScalarTy.U64)

/-- The L function `inv_mod` of the program returns the word of the result whenever the model
returns, in any arena with enough free words, the memory only extended -/
theorem inv_mod_l (hplat : System.Platform.numBits = 64) (a v : U64) (hv : inv_mod a = .ok v) :
    ∃ Nb, ∀ mem : L.Mem, ArenaOK mem → Nb ≤ free mem → ∃ n mem',
      L.run lProg n lDefs[5].name [UInt64.ofBitVec a.bv] mem = .ok ([UInt64.ofBitVec v.bv], mem') ∧
        MemExt mem mem' := by
  have h5 : CalleeOKR (inputs := [U64T]) (τ := U64T) WEnv.closed [] [] lProg lDefs[5].name (lSumm lDefs[5].name)
      (fun xs => inv_mod.deep.denote xs) := l_correct hplat 5 (by show 5 < 6; decide)
  obtain ⟨ls, l, hls, hl, hrun⟩ := h5
  -- the layouts: one word each
  have hl' : l = .word := by
    have : layoutAt (layoutF (maxDepth - 1)) (subst [] [] (Ty.scalar (N := TypeName) (.u .U64))) = .ok .word := rfl
    rw [this] at hl; cases hl; rfl
  have hls' : ls = [.word] := by
    have : layoutsAt (layoutF (maxDepth - 1)) (substs [] [] [Ty.scalar (N := TypeName) (.u .U64)]) = .ok [.word] :=
      rfl
    rw [this] at hls; cases hls; rfl
  subst hl' hls'
  obtain ⟨Nb, hNb⟩ := hrun (a ::ₑ .nil) v (by
    show Option.ofResult (inv_mod.deep.denote (a ::ₑ .nil)) = some v
    rw [ofResult_eq_some, ← inv_mod.deep_eq]; exact hv)
  refine ⟨Nb, fun mem hok hfree => ?_⟩
  obtain ⟨n, mem', ws', hrun', hext, -, hrep, -⟩ := hNb (fun _ => False) mem [UInt64.ofBitVec a.bv] hok
    (fun _ h => h.elim)
    ⟨[UInt64.ofBitVec a.bv], [], (RepF_scalar _ _ _ _ _ _).mpr (by rw [Rep_scalar, word_u64]), rfl, rfl⟩
    (ArgsOwned_none outP_nil _ _ _) hfree
  rw [RepF_scalar, Rep_scalar, word_u64] at hrep
  subst hrep
  exact ⟨n, mem', hrun', hext.mono fun _ h => ownW_none outP_nil _ _ _ h⟩

-- the program of the theorem is the program `#deep_l` prints (`GenL.lean`): the same function
-- at each name
def fns : List (AnyDeep TypeName FunName GlobalName) := [
  ⟨ctorName GlobalName.P, 0, 0, _, _, _, P.deep⟩, ⟨ctorName FunName.mul_mod, 0, 0, _, _, _, mul_mod.deep⟩,
  ⟨ctorName FunName.pow_mod_loop_body, 0, 0, _, _, _, pow_mod_loop.body.deep⟩,
  ⟨ctorName FunName.pow_mod_loop, 0, 0, _, _, _, pow_mod_loop.deep⟩,
  ⟨ctorName FunName.pow_mod, 0, 0, _, _, _, pow_mod.deep⟩, ⟨ctorName FunName.inv_mod, 0, 0, _, _, _, inv_mod.deep⟩]

#guard (compileCrate fns).failures.isEmpty
#guard lDefs.all fun d => ((compileCrate fns).prog.lookup d.name).map reprStr == (lProg.lookup d.name).map reprStr
-- `inv_mod` is the last definition
#guard (lDefs.map DefInst.name).getLast? == some "inv_mod"

end modinv

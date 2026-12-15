import Aeneas.Deep.LDriver
import Modinv.Example

/-! # The modular inversion example compiled to L, correct (phase L.6)

`#deep_l_theorem modinv` states and proves the crate theorem of the 24 definitions of the
crate (the constant `P`, the functions on limbs with their loops and loop bodies, `mul_mod`,
`pow_mod`, `inv_mod`), callees first: they are correct in their program `lProg` (the program
`#deep_l` prints, `GenL.lean`) with no hypothesis but the platform (`l_correct`). `l_correct_of`
is the crate theorem `crate_correct_rec` for any program holding the compiled functions, every
hypothesis discharged by the tactics `l_defs_ok` (the IR of each definition, its comparisons,
its layout) and `l_crate_callees` (its callees are the earlier definitions, whose models are
the call sites' by the denotation theorems `f.deep_eq`); that each definition compiles to L,
that the names of the program are distinct and that the constant consumes no parameter are
evaluated by the compiled code (`native_decide`: `l_compiled`, `l_names`, `l_pure`).

Then, on this program:

1. the L function `inv_mod` returns the word of the result whenever the model returns
   (`inv_mod_l`): a statement on words, the arrays inside;
2. **the arrays in the theorem**: the L function `mul_limbs` takes the offsets of two blocks of
   the arena holding the limbs of its arguments, and returns the offset of a block holding the
   limbs of the product (`mul_limbs_l`);
3. **the arrays at run time**, by the vendored interpreter of L: an array is the offset of a
   block of the arena; a function which owns an array stores into it in place, any other one
   writes a new block; nothing is freed, and `inv_mod` needs 256 words;
4. the program of the theorem is the program `#deep_l` prints. -/

open Aeneas Aeneas.Std Aeneas.Deep Aeneas.Deep.IR Aeneas.Deep.Compile Aeneas.Deep.CompileL
open Aeneas.Deep.CompileLCorrect
open CPrint (ctorName AnyDeep)

#deep_l_theorem modinv

namespace modinv

local notation "U64T" => Ty.scalar (ScalarTy.u UScalarTy.U64)
/-- `[u64; 4]` -/
local notation "LimbsT" => Ty.array (Ty.scalar (ScalarTy.u UScalarTy.U64)) (CArg.lit 4 (by decide))

/-! ## 1. A function on words

The contract of a function carries three conditions on its *summary* (phase L.5: the array
parameters it stores into in place, the positions of its result which own their block). A
function which consumes no parameter writes nothing below the old top of the arena, and its
contract has a plain form. -/

/-- The contract of a function which consumes no parameter, without the conditions on its
summary and without frame: the memory is only extended -/
theorem calleeOKR_plain {inputs : List (Ty TypeName)} {τ : Ty TypeName} {prog : L.Prog} {f : String}
    {sm : Summ} {impl : Env TypeName (WEnv.closed.instW [] []).env inputs →
      Result (τ.denote (WEnv.closed.instW [] []).env)}
    (h : CalleeOKR (N := TypeName) WEnv.closed [] [] prog f sm impl) (hsm : sm.consumed = []) :
    ∃ ls l, layoutsAt (layoutF (maxDepth - 1)) (substs [] [] inputs) = .ok ls ∧
      layoutAt (layoutF (maxDepth - 1)) (subst [] [] τ) = .ok l ∧
      ∀ xs v, Option.ofResult (impl xs) = some v → ∃ Nb, ∀ (mem : L.Mem) (ws : List L.Word), ArenaOK mem →
        RepEnvF (WEnv.closed.instW [] []) (fun _ => False) mem ls inputs xs ws → Nb ≤ free mem →
        ∃ n mem' ws', L.run prog n f ws mem = .ok (ws', mem') ∧ MemExt mem mem' ∧
          Rep (WEnv.closed.instW [] []) mem' l τ v ws' := by
  obtain ⟨ls, l, hls, hl, hrun⟩ := h
  rw [hsm, consumedPos_nil] at hrun
  refine ⟨ls, l, hls, hl, fun xs v hv => ?_⟩
  obtain ⟨Nb, hNb⟩ := hrun xs v hv
  refine ⟨Nb, fun mem ws hok hrep hfree => ?_⟩
  obtain ⟨n, mem', ws', hrun', hext, -, hrep', -⟩ :=
    hNb (fun _ => False) mem ws hok (fun _ h => h.elim) hrep (ArgsOwned_none outP_nil _ _ _) hfree
  exact ⟨n, mem', ws', hrun', hext.mono fun _ h => ownW_none outP_nil _ _ _ h, hrep'.1⟩

-- the definitions, callees first: `inv_mod` is the 23rd, `mul_limbs` the 15th
#guard (lDefs.map DefInst.name)[22]? == some "inv_mod"
#guard (lDefs.map DefInst.name)[14]? == some "mul_limbs"

/-- The L function `inv_mod` of the program returns the word of the result whenever the model
returns, in any arena with enough free words, the memory only extended. The arrays of limbs
are inside: they are what the `Nb` free words are for. -/
theorem inv_mod_l (hplat : System.Platform.numBits = 64) (a v : U64) (hv : inv_mod a = .ok v) :
    ∃ Nb, ∀ mem : L.Mem, ArenaOK mem → Nb ≤ free mem → ∃ n mem',
      L.run lProg n lDefs[22].name [UInt64.ofBitVec a.bv] mem = .ok ([UInt64.ofBitVec v.bv], mem') ∧
        MemExt mem mem' := by
  have h : CalleeOKR (inputs := [U64T]) (τ := U64T) WEnv.closed [] [] lProg lDefs[22].name
      (lSumm lDefs[22].name) (fun xs => inv_mod.deep.denote xs) := l_correct hplat 22 (by decide)
  -- `inv_mod` consumes no parameter (its summary, evaluated)
  obtain ⟨ls, l, hls, hl, hrun⟩ := calleeOKR_plain h (by native_decide)
  -- the layouts the compiler found: one word each
  cases hl
  cases hls
  obtain ⟨Nb, hNb⟩ := hrun (a ::ₑ .nil) v (by
    show Option.ofResult (inv_mod.deep.denote (a ::ₑ .nil)) = some v
    rw [ofResult_eq_some, ← inv_mod.deep_eq]; exact hv)
  refine ⟨Nb, fun mem hok hfree => ?_⟩
  obtain ⟨n, mem', ws', hrun', hext, hrep⟩ := hNb mem [UInt64.ofBitVec a.bv] hok
    ⟨[UInt64.ofBitVec a.bv], [], (RepF_scalar _ _ _ _ _ _).mpr (by rw [Rep_scalar, word_u64]), rfl, rfl⟩ hfree
  rw [Rep_scalar, word_u64] at hrep
  subst hrep
  exact ⟨n, mem', hrun', hext⟩

/-! ## 2. A function on arrays

An array is represented by one word, the offset of a block of the arena (the word array
`HEAP` of the memory, below the global `TOP`) which holds its elements: here four words, the
limbs. `Limbs mem off a` says so, and it is what the representation of the compiler (`Rep`, at
the layout `block word 4` of `[u64; 4]`) unfolds to (`rep_limbs`). -/

/-- The limbs of `a` are the four words of the arena at the offset `off`, below `TOP` -/
def Limbs (mem : L.Mem) (off : Nat) (a : Array U64 4#usize) : Prop :=
  off + 4 ≤ top mem ∧
    ∀ (i : Nat) (hi : i < a.val.length), (heap mem)[off + i]?.getD 0 = UInt64.ofBitVec (a.val[i]).bv

theorem rep_limbs (mem : L.Mem) (a : Array U64 4#usize) (ws : List L.Word) :
    Rep ((WEnv.closed (N := TypeName)).instW [] []) mem (.block .word 4) LimbsT a ws ↔
      ∃ off, ws = [UInt64.ofNat off] ∧ Limbs mem off a := by
  rw [Rep_block]
  constructor
  · rintro ⟨off, rfl, hlen, htop, hel⟩
    refine ⟨off, rfl, by simpa [Layout.size] using htop, fun i hi => ?_⟩
    have := hel i hi
    rw [Rep_scalar, word_u64] at this
    simpa [heapWords, Layout.size] using this
  · rintro ⟨off, rfl, htop, hel⟩
    refine ⟨off, rfl, by have := a.property; simp, by simpa [Layout.size] using htop, fun i hi => ?_⟩
    rw [Rep_scalar, word_u64]
    simpa [heapWords, Layout.size] using hel i hi

/-- The L function `mul_limbs` of the program: on the offsets `pa` and `pb` of two blocks of
the arena holding the limbs of `a` and `b`, whenever the model returns `r`, in an arena with
enough free words, it returns the offset `pr` of a block holding the limbs of `r`, the memory
only extended: the blocks of `a` and `b`, and everything else below the old top, are as they
were (`MemExt`), so `pr` is a new block. -/
theorem mul_limbs_l (hplat : System.Platform.numBits = 64) (a b r : Array U64 4#usize)
    (hv : mul_limbs a b = .ok r) :
    ∃ Nb, ∀ (mem : L.Mem) (pa pb : Nat), ArenaOK mem → Limbs mem pa a → Limbs mem pb b → Nb ≤ free mem →
      ∃ n mem' pr, L.run lProg n lDefs[14].name [UInt64.ofNat pa, UInt64.ofNat pb] mem =
          .ok ([UInt64.ofNat pr], mem') ∧ MemExt mem mem' ∧ Limbs mem' pr r := by
  have h : CalleeOKR (inputs := [LimbsT, LimbsT]) (τ := LimbsT) WEnv.closed [] [] lProg lDefs[14].name
      (lSumm lDefs[14].name) (fun xs => mul_limbs.deep.denote xs) := l_correct hplat 14 (by decide)
  -- `mul_limbs` reads its arguments: it consumes none
  obtain ⟨ls, l, hls, hl, hrun⟩ := calleeOKR_plain h (by native_decide)
  -- the layouts: a block of four words each
  cases hl
  cases hls
  obtain ⟨Nb, hNb⟩ := hrun (a ::ₑ b ::ₑ .nil) r (by
    show Option.ofResult (mul_limbs.deep.denote (a ::ₑ b ::ₑ .nil)) = some r
    rw [ofResult_eq_some, ← mul_limbs.deep_eq]; exact hv)
  refine ⟨Nb, fun mem pa pb hok ha hb hfree => ?_⟩
  -- the arguments, represented by their offsets
  have repF : ∀ (x : Array U64 4#usize) (p : Nat), Limbs mem p x →
      RepF ((WEnv.closed (N := TypeName)).instW [] []) (fun _ => False) mem (.block .word 4) LimbsT x
        [UInt64.ofNat p] := fun x p hx =>
    RepF.of_rep WEnv.closed [] [] rfl (l := .block .word 4) rfl hok ((rep_limbs mem x _).mpr ⟨p, rfl, hx⟩)
      (fun _ _ h => h.elim)
  obtain ⟨n, mem', ws', hrun', hext, hrep⟩ := hNb mem [UInt64.ofNat pa, UInt64.ofNat pb] hok
    ⟨[UInt64.ofNat pa], [UInt64.ofNat pb], repF a pa ha, ⟨[UInt64.ofNat pb], [], repF b pb hb, rfl, rfl⟩, rfl⟩ hfree
  -- the result, an offset
  obtain ⟨pr, rfl, hr⟩ := (rep_limbs mem' r ws').mp hrep
  exact ⟨n, mem', pr, hrun', hext, hr⟩

/-! ## 3. The arrays at run time

The vendored interpreter of L (`L.run`, the semantics the theorem is about) on the program,
from a memory whose arena holds some words. -/

/-- A memory whose arena holds the words `init` (`TOP` past them), with `room` free words -/
def arena (init : List L.Word) (room : Nat) : L.Mem :=
  (L.Mem.ofWords [(L.TieredArray.t0 HEAP, (init ++ List.replicate room 0).toArray)]).setG TOP
    (UInt64.ofNat init.length)

/-- Run a function of the program on an arena holding `init`: its results, and the arena up to
`TOP` -/
def runL (f : String) (args : List L.Word) (init : List L.Word) (room : Nat := 16) :
    Option (List L.Word × List L.Word) :=
  match L.run lProg 10000000 f args (arena init room) with
  | .ok (r, m) => some (r, (m.words (L.TieredArray.t0 HEAP)).toList.take (m.glob TOP).toNat)
  | .error _ => none

-- an array literal (`[0; 4]`, then the loop over the limbs) is a new block: `to_limbs` returns
-- its offset, `0` in an empty arena
#guard runL "to_limbs" [0x01020304] [] == some ([0], [4, 3, 2, 1])
-- a read leaves the arena as it is: the argument is the offset of the block
#guard runL "of_limbs" [0] [4, 3, 2, 1] == some ([0x01020304], [4, 3, 2, 1])
-- `carry_pass` owns its argument (`mut t: [u64; 4]`): it stores into the block in place and
-- returns its offset (with the carry out of the last limb)
#guard runL "carry_pass" [0] [300, 255, 2, 3] == some ([0, 0], [44, 0, 3, 3])
-- `mul_limbs` borrows its arguments (the blocks at `0` and `4`): the product is a new block,
-- at `8`. (`[252, 255, 255, 255]` is `P + 1`: the limbs of `3 · 3⁻¹`, not below `P`.)
#guard runL "mul_limbs" [0, 4] [3, 0, 0, 0, 0x54, 0x55, 0x55, 0x55] ==
  some ([8], [3, 0, 0, 0, 0x54, 0x55, 0x55, 0x55, 252, 255, 255, 255])
-- on words: three blocks for a product (the limbs of the operands, the product)
#guard (runL "mul_mod" [3, 1431655764] []).map (fun r => (r.1, r.2.length)) == some ([1], 12)
-- nothing is freed: the 64 blocks of an inversion are 256 words, the `Nb` of `inv_mod_l`
#guard (runL "inv_mod" [3] [] 256).map (fun r => (r.1, r.2.length)) == some ([1431655764], 256)
-- and with a word less the allocation aborts
#guard (runL "inv_mod" [3] [] 255).isNone

/-! The summaries the compiler inferred (`lSumm`, which the theorem is stated with): the
parameters a function consumes, by position, and the positions of its result which own their
block (the position of the word, the size of the block). The loops own the array they update;
`mul_limbs`, `pow_limbs` and the functions on words consume nothing. -/

#guard (lSumm "carry_pass").consumed == [0] && (lSumm "carry_pass").owned == [(0, 4)]
#guard (lSumm "carry").consumed == [0] && (lSumm "carry").owned == [(0, 4)]
#guard (lSumm "to_limbs").consumed == [] && (lSumm "to_limbs").owned == [(0, 4)]
#guard (lSumm "mul_limbs_loop0_loop0_body").consumed == [4]
#guard (lSumm "mul_limbs").consumed == [] && (lSumm "mul_limbs").owned == [(0, 4)]
#guard (lSumm "inv_mod").consumed == [] && (lSumm "inv_mod").owned == []

/-! ## 4. The program of the theorem is the program `#deep_l` prints (`GenL.lean`)

The same function at each name. -/

def fns : List (AnyDeep TypeName FunName GlobalName) := [
  ⟨ctorName GlobalName.P, 0, 0, _, _, _, P.deep⟩,
  ⟨ctorName FunName.to_limbs_loop_body, 0, 0, _, _, _, to_limbs_loop.body.deep⟩,
  ⟨ctorName FunName.to_limbs_loop, 0, 0, _, _, _, to_limbs_loop.deep⟩,
  ⟨ctorName FunName.to_limbs, 0, 0, _, _, _, to_limbs.deep⟩,
  ⟨ctorName FunName.of_limbs_loop_body, 0, 0, _, _, _, of_limbs_loop.body.deep⟩,
  ⟨ctorName FunName.of_limbs_loop, 0, 0, _, _, _, of_limbs_loop.deep⟩,
  ⟨ctorName FunName.of_limbs, 0, 0, _, _, _, of_limbs.deep⟩,
  ⟨ctorName FunName.carry_pass_loop_body, 0, 0, _, _, _, carry_pass_loop.body.deep⟩,
  ⟨ctorName FunName.carry_pass_loop, 0, 0, _, _, _, carry_pass_loop.deep⟩,
  ⟨ctorName FunName.carry_pass, 0, 0, _, _, _, carry_pass.deep⟩,
  ⟨ctorName FunName.carry_loop_body, 0, 0, _, _, _, carry_loop.body.deep⟩,
  ⟨ctorName FunName.carry_loop, 0, 0, _, _, _, carry_loop.deep⟩,
  ⟨ctorName FunName.carry, 0, 0, _, _, _, carry.deep⟩,
  ⟨ctorName FunName.mul_limbs_loop0_loop0_body, 0, 0, _, _, _, mul_limbs_loop0_loop0.body.deep⟩,
  ⟨ctorName FunName.mul_limbs_loop0_loop0, 0, 0, _, _, _, mul_limbs_loop0_loop0.deep⟩,
  ⟨ctorName FunName.mul_limbs_loop0_body, 0, 0, _, _, _, mul_limbs_loop0.body.deep⟩,
  ⟨ctorName FunName.mul_limbs_loop0, 0, 0, _, _, _, mul_limbs_loop0.deep⟩,
  ⟨ctorName FunName.mul_limbs, 0, 0, _, _, _, mul_limbs.deep⟩,
  ⟨ctorName FunName.pow_limbs_loop_body, 0, 0, _, _, _, pow_limbs_loop.body.deep⟩,
  ⟨ctorName FunName.pow_limbs_loop, 0, 0, _, _, _, pow_limbs_loop.deep⟩,
  ⟨ctorName FunName.pow_limbs, 0, 0, _, _, _, pow_limbs.deep⟩,
  ⟨ctorName FunName.mul_mod, 0, 0, _, _, _, mul_mod.deep⟩,
  ⟨ctorName FunName.pow_mod, 0, 0, _, _, _, pow_mod.deep⟩,
  ⟨ctorName FunName.inv_mod, 0, 0, _, _, _, inv_mod.deep⟩]

#guard (compileCrate fns).failures.isEmpty
#guard lDefs.length == fns.length
#guard lDefs.all fun d => ((compileCrate fns).prog.lookup d.name).map reprStr == (lProg.lookup d.name).map reprStr

end modinv

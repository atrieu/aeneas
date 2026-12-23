import Aeneas.Deep.LDriver
import Curve25519Dalek.Variants

/-! # The crate theorem of curve25519-dalek in L

`#deep_l_theorem` at the configuration `64bit-tables`: the closed definitions of the crate
compiled to L (with the models of `subtle`, the replacements and the variants of
`Curve25519Dalek.Variants`), callees first, are correct in their program (`l_correct`), under
the hypotheses of their denotation theorems: the configuration (`target = "64bit-tables"`, for
the dispatchers) and `subtle.Models` (the operations of `subtle` are their models). The one
instance of a generic function the closed definitions call, `CtOption::new` at `Scalar`, is given
as a closed term (`SubtleModels.lean`). The program of the theorem (`lProg`) is written to
`l/dalek-lprog.l` in con-agua's text, and compared with the program `#deep_l` prints
(`l/dalek.l`): the same functions at the names of the theorem. Run from the Lean project of the
clone: `lake env lean ../../../TheoremDalek.lean` (`pipeline.sh` runs it, `theorem-TAG.log`). -/

open Aeneas.Deep Curve25519Dalek

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- `#deep_l_theorem` checks the program by evaluation (`native_decide`): Lean 4.38 requires opting in
set_option trustEvalAsAxioms true

#deep_l_theorem Curve25519Dalek target := "64bit-tables"
  instances := [(FunName.subtle_CtOption_new, [.adt (.crate TypeName.scalar_Scalar) [] []], [],
    subtle.CtOption.new.deep_scalar)]
  output := "/Users/alix/Documents/work/synthesis/aeneas/build/dalek-trial/l/dalek-lprog.l"

namespace Curve25519Dalek

-- the hypotheses: the models of `subtle`, the configuration
example : lHyps = (subtle.Models ∧ Aeneas.Std.target = "64bit-tables") := rfl

-- the 19 entry points of `64bit-tables` (`ClosureDalek.lean`) are definitions of the theorem
#guard [
  "montgomery_MontgomeryPoint_mul_clamped",
  "montgomery_MontgomeryPoint_mul_base_clamped",
  "scalar_Scalar_from_bytes_mod_order",
  "scalar_Scalar_from_bytes_mod_order_wide",
  "scalar_Scalar_from_canonical_bytes",
  "Shared0Scalar_Insts_CoreOpsArithAddSharedAScalarScalar_add",
  "Shared0Scalar_Insts_CoreOpsArithSubSharedAScalarScalar_sub",
  "Shared0Scalar_Insts_CoreOpsArithMulSharedAScalarScalar_mul",
  "scalar_Scalar_invert",
  "edwards_CompressedEdwardsY_decompress___64bit_tables__",
  "edwards___EdwardsPoint64bit_tables___compress",
  "__Shared0EdwardsPoint64bit_tables___Insts___CoreOpsArithAddSharedAEdwardsPoint64bit_tablesEdwardsPoint64bit_tables___add",
  "__Shared0EdwardsPoint64bit_tables___Insts___CoreOpsArithMulSharedAScalarEdwardsPoint64bit_tables___mul",
  "edwards___EdwardsPoint64bit_tables___mul_base",
  "edwards___EdwardsPoint64bit_tables___vartime_double_scalar_mul_basepoint",
  "ristretto_CompressedRistretto_decompress___64bit_tables__",
  "ristretto___RistrettoPoint64bit_tables___compress",
  "ristretto___RistrettoPoint64bit_tables___from_uniform_bytes",
  "__Shared0RistrettoPoint64bit_tables___Insts___CoreOpsArithMulSharedAScalarRistrettoPoint64bit_tables___mul"].all fun n => lDefs.any (·.name == n)

#guard lDefs.length == 1551

-- X25519 (`MontgomeryPoint::mul_clamped`) is the definition 1116
#guard lDefs[1116]?.map (·.name) == some "montgomery_MontgomeryPoint_mul_clamped"

/-- X25519: the L function `montgomery_MontgomeryPoint_mul_clamped` of the program meets its
contract (`CalleeOKV`) for the denotation of the deep term of `MontgomeryPoint::mul_clamped`,
which is the Lean function (`montgomery.MontgomeryPoint.mul_clamped.deep_eq`) -/
theorem mul_clamped_l (hplat : System.Platform.numBits = 64) (h : lHyps) :
    Aeneas.Deep.CompileLCorrect.CalleeOKV Aeneas.Deep.CompileLCorrect.WEnv.closed [] [] lProg
      lDefs[1116].name (lSumm lDefs[1116].name)
      (fun xs => montgomery.MontgomeryPoint.mul_clamped.deep.denote xs) :=
  l_correct hplat h 1116 (by decide)

end Curve25519Dalek

#print axioms Curve25519Dalek.l_correct

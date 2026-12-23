import ClightPilot.Driver
import Curve25519Dalek.Variants

/-! # Dalek at the 32-bit configuration

The deep terms of curve25519-dalek (the dalek trial, `build/dalek-trial`: its models, replacements
and variants) generated to Clight at the configuration `32bit-tables` (`FieldElement2625`,
`Scalar29`: no 128-bit scalar), with the checks of X25519 on the vectors of RFC 7748 §6.1 and of a
compress/decompress round trip on the Ed25519 base point in its `main`. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open ClightPilot.Gen (TVal Check)

namespace ClightPilot.Dalek

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

/-- The bytes of a hex string, as an array value -/
def bytes (s : String) : TVal :=
  let cs := s.toList
  let rec go : List Char → List TVal
    | a :: b :: rest => .nat (16 * hexDigit a + hexDigit b) :: go rest
    | _ => []
  .arr (go cs)

/-- `MontgomeryPoint(bytes)`, `CompressedEdwardsY(bytes)`: the translation unwraps these
structures of one array to the array -/
def point (s : String) : TVal := bytes s

-- RFC 7748, section 6.1
def alicePriv := "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a"
def alicePub := "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a"
def bobPriv := "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb"
def bobPub := "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f"
def shared := "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742"
def nine := "0900000000000000000000000000000000000000000000000000000000000000"
-- the Ed25519 base point, compressed
def basepoint := "5866666666666666666666666666666666666666666666666666666666666666"

def checks : List Check := [
  -- X25519: `mul_clamped(MontgomeryPoint(u), scalar)`
  ⟨"montgomery_MontgomeryPoint_mul_clamped", [point nine, bytes alicePriv], point alicePub⟩,
  ⟨"montgomery_MontgomeryPoint_mul_clamped", [point nine, bytes bobPriv], point bobPub⟩,
  ⟨"montgomery_MontgomeryPoint_mul_clamped", [point bobPub, bytes alicePriv], point shared⟩,
  ⟨"montgomery_MontgomeryPoint_mul_clamped", [point alicePub, bytes bobPriv], point shared⟩,
  ⟨"montgomery_MontgomeryPoint_mul_base_clamped", [bytes alicePriv], point alicePub⟩,
  -- the round trip: `decompress` gives `Some` (the tag `1`), whose point `compress`es back
  ⟨"edwards_CompressedEdwardsY_decompress___32bit_tables__", [point basepoint], .tup [.nat 1]⟩,
  ⟨"edwards___EdwardsPoint32bit_tables___compress", [.ref 5 [2, 0]], point basepoint⟩]

end ClightPilot.Dalek

#deep_clight "/Users/alix/Documents/work/synthesis/aeneas/build/clight-pilot/out/dalek32" Curve25519Dalek
  target := "32bit-tables" checks := ClightPilot.Dalek.checks
  closure := "/Users/alix/Documents/work/synthesis/aeneas/build/clight-pilot/out/dalek32.closure"

/-- The entry points of the configuration `32bit-tables` (those of `build/dalek-trial/ClosureDalek.lean`
at 32 bits) -/
def ClightPilot.Dalek.roots : List String := [
  "montgomery_MontgomeryPoint_mul_clamped",
  "montgomery_MontgomeryPoint_mul_base_clamped",
  "scalar_Scalar_from_bytes_mod_order",
  "scalar_Scalar_from_bytes_mod_order_wide",
  "scalar_Scalar_from_canonical_bytes",
  "Shared0Scalar_Insts_CoreOpsArithAddSharedAScalarScalar_add",
  "Shared0Scalar_Insts_CoreOpsArithSubSharedAScalarScalar_sub",
  "Shared0Scalar_Insts_CoreOpsArithMulSharedAScalarScalar_mul",
  "scalar_Scalar_invert",
  "edwards_CompressedEdwardsY_decompress___32bit_tables__",
  "edwards___EdwardsPoint32bit_tables___compress",
  "__Shared0EdwardsPoint32bit_tables___Insts___CoreOpsArithAddSharedAEdwardsPoint32bit_tablesEdwardsPoint32bit_tables___add",
  "__Shared0EdwardsPoint32bit_tables___Insts___CoreOpsArithMulSharedAScalarEdwardsPoint32bit_tables___mul",
  "edwards___EdwardsPoint32bit_tables___mul_base",
  "edwards___EdwardsPoint32bit_tables___vartime_double_scalar_mul_basepoint",
  "ristretto_CompressedRistretto_decompress___32bit_tables__",
  "ristretto___RistrettoPoint32bit_tables___compress",
  "ristretto___RistrettoPoint32bit_tables___from_uniform_bytes",
  "__Shared0RistrettoPoint32bit_tables___Insts___CoreOpsArithMulSharedAScalarRistrettoPoint32bit_tables___mul"]

#deep_closure "/Users/alix/Documents/work/synthesis/aeneas/build/clight-pilot/out/dalek32.closure"
  roots := ClightPilot.Dalek.roots top := 12

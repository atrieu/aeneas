import Aeneas.Deep.CDriver

/-! The closure of the outputs of the trial (`PLAN-compiler.md`, "Dalek coverage: the plan"):
the graphs are written by `GenDalek.lean` (`c/dalek.c.closure`), `GenDalekL.lean`
(`l/dalek.l.closure`) and, for the deep terms, `DeepReportDalek.lean` (`terms.closure`); the
causes are gathered by the stages of the plan. Run from the Lean project of the clone:
`lake env lean ../../../ClosureDalek.lean` (it reads the three files and compiles nothing). -/

/-- The stages of the plan: the texts which a cause of the stage contains. A cause is of the
first stage which has it; the residue takes the others. -/
def stages : List (String × List String) := [
  -- the dispatchers on `get_target` (the literals they compare it with go with them; the one
  -- literal left at a configuration, the message of an assertion, is in the residue)
  ("1 the target", ["@getTarget"]),
  ("2 from_fn", ["core::array::from_fn"]),
  ("3 scalars, ranges", ["core::num::", "core::cmp::", "core::iter::range::",
    "core::iter::adapters::rev", "Iterator::rev", "RangeInclusive"]),
  -- the functions of the crate with trait clauses, at instances
  ("4 instances", ["curve25519_dalek::"]),
  -- the generic functions of the standard library at an instance (a closure, an array)
  ("5 schemas", ["zeroize", "core::clone::Clone for [T; N]", "core::default::Default for [T; N]",
    "Option_filter", "a closure as a value", "Option<T>}::map", "Result<T, E>}::map"]),
  ("6 back functions", ["closureVar", "lambda"]),
  -- with the ranges which index an array or a slice
  ("7 arrays, vectors", ["core::ops::index::Index", "alloc::vec::", "TryFrom", "copy_from_slice",
    "core::ops::range::Range"]),
  ("8 residue", []),
  -- with the effect in an expression of the bodies of its loops (the composition of the back
  -- functions)
  ("9 IterMut", ["IterMut", "iter_mut", "effectInExpr"]),
  -- the methods of the trait clauses of the functions which nothing instantiates (they have
  -- deep terms, and no instance)
  ("10 the generic API", ["TraitClause"])]

/-- The other configurations, and the 32-bit backend -/
def others : List String :=
  ["32bit_tables", "32bit_notables", "64bit_notables", "serial_u32", "Scalar29", "FieldElement2625"]

/-- The entry points of the configuration `64bit-tables` -/
def roots : List String := [
  -- X25519
  "montgomery_MontgomeryPoint_mul_clamped",
  "montgomery_MontgomeryPoint_mul_base_clamped",
  -- the scalars
  "scalar_Scalar_from_bytes_mod_order",
  "scalar_Scalar_from_bytes_mod_order_wide",
  "scalar_Scalar_from_canonical_bytes",
  "Shared0Scalar_Insts_CoreOpsArithAddSharedAScalarScalar_add",
  "Shared0Scalar_Insts_CoreOpsArithSubSharedAScalarScalar_sub",
  "Shared0Scalar_Insts_CoreOpsArithMulSharedAScalarScalar_mul",
  "scalar_Scalar_invert",
  -- the points of the Edwards curve
  "edwards_CompressedEdwardsY_decompress___64bit_tables__",
  "edwards___EdwardsPoint64bit_tables___compress",
  "__Shared0EdwardsPoint64bit_tables___Insts___CoreOpsArithAddSharedAEdwardsPoint64bit_tablesEdwardsPoint64bit_tables___add",
  "__Shared0EdwardsPoint64bit_tables___Insts___CoreOpsArithMulSharedAScalarEdwardsPoint64bit_tables___mul",
  "edwards___EdwardsPoint64bit_tables___mul_base",
  -- the verification of Ed25519
  "edwards___EdwardsPoint64bit_tables___vartime_double_scalar_mul_basepoint",
  -- Ristretto
  "ristretto_CompressedRistretto_decompress___64bit_tables__",
  "ristretto___RistrettoPoint64bit_tables___compress",
  "ristretto___RistrettoPoint64bit_tables___from_uniform_bytes",
  "__Shared0RistrettoPoint64bit_tables___Insts___CoreOpsArithMulSharedAScalarRistrettoPoint64bit_tables___mul"]

-- C: the four configurations, every instance
#deep_closure "/Users/alix/Documents/work/synthesis/aeneas/build/dalek-trial/c/dalek.c.closure"
  groups := stages
-- C: `64bit-tables`, every instance
#deep_closure "/Users/alix/Documents/work/synthesis/aeneas/build/dalek-trial/c/dalek.c.closure"
  skip := others groups := stages
-- C: `64bit-tables`, from the entry points
#deep_closure "/Users/alix/Documents/work/synthesis/aeneas/build/dalek-trial/c/dalek.c.closure"
  roots := roots skip := others groups := stages
-- L: the same three
#deep_closure "/Users/alix/Documents/work/synthesis/aeneas/build/dalek-trial/l/dalek.l.closure"
  groups := stages
#deep_closure "/Users/alix/Documents/work/synthesis/aeneas/build/dalek-trial/l/dalek.l.closure"
  skip := others groups := stages
#deep_closure "/Users/alix/Documents/work/synthesis/aeneas/build/dalek-trial/l/dalek.l.closure"
  roots := roots skip := others groups := stages
-- the deep terms of the crate which compile to the IR (no edges: a term, not what it calls)
#deep_closure "/Users/alix/Documents/work/synthesis/aeneas/build/dalek-trial/terms.closure"
  skip := ["Aeneas.Deep.Tests"] groups := stages

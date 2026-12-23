import Lake
open Lake DSL

/-! The pilot of phase K (`PLAN-compiler.md`, "Phase K: a verified Clight backend on
compcert4lean"): a workspace depending on the development Aeneas (`backends/lean`, by path: the
deep IR and its memory semantics, the source of the generator) and on compcert4lean, pinned at
`main` of 2026-12-22 (Lean v4.38.0-rc2, the toolchain of both since 2026-12-23). Stage 0: the spike
(hand-written Clight through `transf_clight2_program`, the checks, the Clight-to-C printer, the
bridge in `bridge/`). Stage 1: the generator `compileClight` (IR to `Clight.program`). -/

-- first: its Mathlib (and the rest) are the ones of the workspace; compcert4lean brings only
-- lean-hardware-float
require aeneas from "../../backends/lean"

-- the dalek trial (`build/dalek-trial`): the deep terms of curve25519-dalek, for the generator
-- at the 32-bit configuration
require «curve25519-dalek» from "../dalek-trial/curve25519-dalek/curve25519-dalek/lean"

require compcert4lean from git "https://github.com/fanlong/compcert4lean"
  @ "0dff26a436fd09fb6a4d3c448785bb47061c5bbd"

package «clight-pilot» where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib ClightPilot where
  globs := #[.andSubmodules `ClightPilot]

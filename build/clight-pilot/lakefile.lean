import Lake
open Lake DSL

/-! The pilot of phase K (`PLAN-compiler.md`, "Phase K: a verified Clight backend on
compcert4lean"): a workspace depending on compcert4lean, pinned at `main` of 2026-12-22 (Lean v4.38.0-rc2: the Clight-level theorem and checks date from 2026-12-14/15)
(the toolchain of `backends/lean` is v4.36.0-rc2, to be aligned at stage 1), where the spike of stage 0 runs
(hand-written Clight through `transf_clight2_program`, the checks, the Clight-to-C printer). The
development Aeneas (`backends/lean`) joins as a dependency with stage 1. -/

require compcert4lean from git "https://github.com/fanlong/compcert4lean"
  @ "0dff26a436fd09fb6a4d3c448785bb47061c5bbd"

package «clight-pilot» where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib ClightPilot where
  globs := #[.andSubmodules `ClightPilot]

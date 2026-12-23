# The Clight pilot (phase K)

A Lake workspace for the verified Clight backend of the deep IR (`PLAN-compiler.md`, "Phase K"),
depending on [compcert4lean](https://github.com/fanlong/compcert4lean) at the commit pinned in
`lakefile.lean` (Lean `v4.38.0-rc2`, `lean-toolchain`). No Aeneas dependency yet (stage 1).

- `ClightPilot/Spike.lean`: stage 0, a hand-written Clight program (semantics2 form) through
  `transf_clight2_program` to x86-64 Asm, the checks `programOk`/`programTy`, the Asm as the
  JSON of the OCaml bridge, the C text, `#print axioms` of the driver theorem.
- `ClightPilot/PrintC.lean`: a trusted printer of Clight as C text (for `clang` and reading).
- `out/`: `spike.c` and `spike.asm.json`, written by the spike.

Build: `lake build` (the dependency takes about five minutes the first time). Run the C:
`cc -o out/spike out/spike.c && ./out/spike; echo $?` (0 when the samples hold).

## The bridge (Linux x86-64 in Docker)

`bridge/Dockerfile` builds the image `clight-bridge`: CompCert 3.17 at compcert4lean's pinned
revision and compcert4lean's OCaml bridge. `bridge/run.sh` prints `out/spike.asm.json` as assembly
through it (`print_named`, with the names of `out/spike.names.json`), links the result with
CompCert's runtime and runs it in the container (`spike-x86`, exit 0).

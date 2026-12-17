# The curve25519-dalek trial

The deep printing mode (`aeneas -deep`) and the compilers of `Aeneas/Deep` run on
curve25519-dalek (`PLAN-compiler.md`, `README.DEEP.md`).

- `curve25519-dalek/`: a clone of the main repository,
  https://github.com/dalek-cryptography/curve25519-dalek, whose Lean project is
  `curve25519-dalek/lean` (since 2026-12-14; commit `0040d7b0`). Two local changes: its
  `lakefile.lean` and `lake-manifest.json` require the development Aeneas of this repository
  (`backends/lean`) instead of the pinned release. `Curve25519Dalek/Deep.lean` (the deep terms,
  untracked there) is generated.
- `translate.sh`: the repository's `lean/scripts/aeneas-translate.sh` with the local charon
  and aeneas, adding `-deep`. The regenerated `Types.lean` and `Funs.lean` are the committed
  ones, byte for byte.
- `SubtleModels.lean`: Lean models of the 20 operations of `subtle` the crate calls (opaque
  constants with contracts in the repository): the 17 scalar operations, `ct_eq` on `[u8]` and
  `conditional_select` on `[u8; 32]` (the instances of the two generic functions the crate
  calls, functions `f__types__instances` of the closed world) and `CtOption::new`. Each with
  its deep term, which the drivers take as the body of the function, and the proof that it
  meets the repository's contract. `pipeline.sh` copies it to `Curve25519Dalek/SubtleModels.lean` in the clone; the
  generator files import it.
- `pipeline.sh TAG [--translate]`: build the deep terms and the models, `#deep_report`,
  `#deep_c` (compiled by `cc`), `#deep_l`; logs in `*-TAG.log`, the outputs in `c/dalek.c` and
  `l/dalek.l`. `l/dalek-U1.l` and `c/dalek-U1.c` are the outputs of the first run on the main
  repository, `l/dalek-S3.l` and `c/dalek-S3.c` those with the Lean models of the scalar
  operations of `subtle`, `l/dalek-S6.l` and `c/dalek-S6.c` those with all its models,
  `c/dalek-M4.c` the C of the printer on the memory semantics (phase M.4: the proved
  ownership discipline, the calls of an expression as statements), `c/dalek-M5.c` the one
  with the structures which hold a view (phase M.5: the 28 instances of
  `VartimePrecomputedStraus`), kept to compare later runs with.
- `closure.py [c/dalek.c] [--top N]`: the link closure of the printed C, read off the file
  (the definitions, the refusal comments, the calls by name): the instances whose whole call
  tree is printed, and per cause of refusal (grouped by the stages of "Dalek coverage: the
  plan" in `PLAN-compiler.md`) the printed functions it keeps open; for the four
  configurations and for `64bit-tables` alone (selected by name). On run M5e: 617 closed of
  1,633, and 227 of 643. A stand-in for a count by the drivers.
- `MemOwnDalek.lean` (`#mem_own`): the proved ownership discipline of the memory semantics
  (`Mem.ownFn`, which the C printer runs since phase M.4) against the former one of the
  printer (`Own.check`, phase M.0) on the generic bodies, with the summaries of the functions
  the printer computes (`CPrint.memOracle`); output `memown.txt` (the counts, the bodies only
  the former check accepts with the violation, those the check of the lifetimes refuses, the
  callees which are not accepted). Run from the Lean project of the clone, after the build:
  `lake env lean ../../../MemOwnDalek.lean`.
- `translate-fork.sh`, the other `pipeline-*.sh`: the scripts of the earlier phases, which ran
  on the former fork (https://github.com/Beneficial-AI-Foundation/curve25519-dalek-fork, in
  `curve25519-dalek-fork/`, deleted on 2026-12-14); kept as a record, they no longer run. Its configurations were named `x86_64-tables`,
  `x86_64-no-tables`, `i686-tables`, `i686-no-tables`; the main repository names them
  `64bit-tables`, `64bit-notables`, `32bit-tables`, `32bit-notables`, which changes the names
  of the items.

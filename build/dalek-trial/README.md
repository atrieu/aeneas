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
  meets the repository's contract; the denotation theorems of the deep terms under
  `subtle.Models` (the crate theorem's), and `CtOption::new` at `Scalar` as a closed term
  (`deep_scalar`). `pipeline.sh` copies it to `Curve25519Dalek/SubtleModels.lean` in the clone; the
  generator files import it.
- `Models.lean`: the models of the other external functions the crate calls at closed
  instances, `core::array::from_fn` at the two closures of the field arithmetic
  (`FieldElement51::sub`, `negate`: the five calls of the closure, then the array; `deep_eq`
  proved from the definition of Aeneas, `from_fn_five`, no assumption) and `zeroize` on `bool`
  (`false`, from the contract of the repository, `RustAx.zeroize`). `pipeline.sh` copies it to
  `Curve25519Dalek/Models.lean` in the clone; `VariantsDalek.lean` imports it.
- `ReplacementsDalek.lean`: the replacements of `square2` of the two backends, whose generated
  terms double the limbs through an `IterMut`: the doubling written out with the primitives of
  arrays, proved equal to the function (the loop unrolled, `Aeneas/Deep/Replace.lean`), recorded
  by `#deep_replace`; and those of `read_le_u64_into` and of its loop: the conversion of each
  chunk of eight bytes (`TryFrom<&[u8]> for [u8; 8]`, `Result::expect`) as the array of its
  bytes read one by one, the panic without the formatting of its message.
  `pipeline.sh` copies it to `Curve25519Dalek/Replacements.lean` in the clone;
  `VariantsDalek.lean` imports it.
- `GenTables.py`, `TablesDalek.lean`: the replacements of the six precomputed tables of the
  base point (the tables of the two backends), whose generated terms are a leaf or the escape
  hatch: the value of each table as data (arrays, points, literals), with its theorem (the
  calls of `from_limbs` on the list of the limbs, `fromLimbsSeq`, then the kernel). The script
  writes the file from the translation (`Funs.lean`, `Deep.lean`) at each run of
  `pipeline.sh`, which copies it to `Curve25519Dalek/Tables.lean`; `VariantsDalek.lean`
  imports it. The module takes 87 s and 11 GB.
- `VariantsDalek.lean`: the variants of the deep terms which do not compile as they are, with
  their denotation theorems; the generators take them in place of the terms. The dispatchers on
  the target (the 15 functions of the public API whose body differs between the four
  configurations, `Scalar::add`, `Scalar::invert`, `MontgomeryPoint::mul_base`, …) at each
  configuration (`#deep_targets`: the call of the branch, with its denotation theorem under
  `target = t`; 14 of them, `mul_bits_be` being generic over an iterator), and the callers of
  the borrow functions (`#deep_inline`: the `IndexMut` of `Scalar52` and `Scalar29`, the
  borrow primitive wrapped, whose callers get the primitive). `pipeline.sh` copies it to
  `Curve25519Dalek/Variants.lean` in the clone (it imports the models); the generators import
  it and run at the configuration `64bit-tables` (`target := "64bit-tables"`): the output holds
  the code of every configuration, the dispatchers resolved at `64bit-tables`.
- `pipeline.sh TAG [--translate]`: build the deep terms and the models, `#deep_report`,
  `#deep_c` (compiled by `cc`), `#deep_l`, the closure, the crate theorem; logs in `*-TAG.log`, the outputs in `c/dalek.c` and
  `l/dalek.l`. `l/dalek-U1.l` and `c/dalek-U1.c` are the outputs of the first run on the main
  repository, `l/dalek-S3.l` and `c/dalek-S3.c` those with the Lean models of the scalar
  operations of `subtle`, `l/dalek-S6.l` and `c/dalek-S6.c` those with all its models,
  `c/dalek-M4.c` the C of the printer on the memory semantics (phase M.4: the proved
  ownership discipline, the calls of an expression as statements), `c/dalek-M5.c` the one
  with the structures which hold a view (phase M.5: the 28 instances of
  `VartimePrecomputedStraus`), `c/dalek-S7.c` and `l/dalek-S7.l` those of run S7 (the dalek
  coverage plan, stage 7), `c/dalek-S4i.c` and `l/dalek-S4i.l` those of run S4i (stage 4),
  `c/dalek-S9.c` and `l/dalek-S9.l` those of run S9 (stage 9), `c/dalek-S3b.c` and
  `l/dalek-S3b.l` those of run S3b (the rest of stage 3), `c/dalek-S67.c` and `l/dalek-S67.l`
  those of run S67 (the mutable sub-slices), `c/dalek-S3c.c` and `l/dalek-S3c.l` those of run
  S3c (`div_ceil`, the bytes), `c/dalek-S8L.c` and `l/dalek-S8L.l` those of run S8L (the 19
  entry points closed in both), kept to compare later runs with.
- `ClosureDalek.lean` (`#deep_closure`): the closure of the two outputs, from the graphs the
  generators write next to them (`c/dalek.c.closure`, `l/dalek.l.closure`): the instances
  whose whole call tree is in the output, the entry points which are closed and what keeps
  the others open, the causes gathered by the stages of "Dalek coverage: the plan"
  (`PLAN-compiler.md`). Three measures for each output: the four configurations, the
  configuration `64bit-tables`, and `64bit-tables` from its entry points (the roots, in the
  file). A seventh for the deep terms which compile to the IR, by the same stages, from the
  graph of the report (`terms.closure`, written by `DeepReportDalek.lean`, which also
  compares the compiler with the list of the blockers on every term: `#deep_report check`).
  It reads the graphs and compiles nothing: `lake env lean ../../../ClosureDalek.lean` from
  the Lean project of the clone; `pipeline.sh` runs it last (`closure-TAG.log`).
- `TheoremDalek.lean` (`#deep_l_theorem`): the crate theorem in L at `64bit-tables`, the
  closed definitions compiled to L (1,551: those the measure finds closed, the 19 entry points
  among them) correct in their program (`Curve25519Dalek.l_correct`), under `subtle.Models` and
  `target = "64bit-tables"`; `CtOption::new` at `Scalar`, the one instance of a generic
  function, as a closed term (`SubtleModels.lean`, with the denotation theorems of the models of
  `subtle` under `subtle.Models`); `mul_clamped_l`, X25519 from it. The program of the theorem
  is written to `l/dalek-lprog.l` (con-agua's text, the format of `l/dalek.l`): the driver checks
  that its functions are those of the printed program at their names (the 64 others of
  `l/dalek.l` are the definitions left out), and `pipeline.sh` that every `fn` line of
  `l/dalek-lprog.l` is a line of `l/dalek.l`. About 5 minutes; `pipeline.sh` runs it last
  (`theorem-TAG.log`).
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

## The closure, run by run

The instances which are closed (their whole call tree is in the output) of those reachable,
and the deep terms which compile to the IR (`closure-TAG.log`, by `ClosureDalek.lean`; the
tables by stage and by entry point are in the log, and in `PLAN-compiler.md` for the runs
which end a stage).

| run | C: all | C: `64bit-tables` | C: entry points | L: all | L: `64bit-tables` | L: entry points | terms |
|---|---|---|---|---|---|---|---|
| S0 (2026-12-17, the measure) | 617 / 1,640 | 227 / 649 | 102 / 222 | 630 / 1,640 | 231 / 649 | 102 / 222 | 1,451 / 1,946 |
| S1 (2026-12-18, the target; the outputs at `64bit-tables`) | 619 / 1,640 | 229 / 649 | 102 / 222 | 632 / 1,640 | 233 / 649 | 102 / 222 | 1,465 / 1,946 |
| S2 (2026-12-18, `from_fn`, `zeroize` on `bool`: X25519 closed) | 805 / 1,642 | 344 / 651 | 144 / 229 | 820 / 1,642 | 349 / 651 | 144 / 229 | 1,470 / 1,949 |
| S3 (2026-12-18, the wrapping arithmetic, the borrow functions inlined: the scalars closed) | 941 / 1,642 | 413 / 651 | 185 / 228 | 960 / 1,642 | 419 / 651 | 185 / 228 | 1,486 / 1,949 |
| S7 (2026-12-18, the sub-slices, `copy_from_slice`: Ristretto's `decompress` and `from_uniform_bytes` closed) | 949 / 1,642 | 416 / 651 | 188 / 228 | 968 / 1,642 | 422 / 651 | 188 / 228 | 1,494 / 1,949 |
| S4i (2026-12-18, the instances of the functions with trait clauses: the lookup tables) | 1,097 / 1,710 | 476 / 679 | 207 / 243 | 1,116 / 1,710 | 482 / 679 | 207 / 243 | 1,638 / 2,013 |
| S9 (2026-12-18, `square2` replaced: the multiplications by a scalar closed) | 1,266 / 1,710 | 518 / 679 | 220 / 241 | 1,285 / 1,710 | 524 / 679 | 220 / 241 | 1,640 / 2,013 |
| S3b (2026-12-18, `Range<u32>::next`, `i16::cmp`, `usize::min`) | 1,447 / 1,710 | 564 / 679 | 223 / 241 | 1,471 / 1,710 | 571 / 679 | 223 / 241 | 1,657 / 2,013 |
| S67 (2026-12-18, the mutable sub-slices: `non_adjacent_form` in C) | 1,447 / 1,710 | 564 / 679 | 223 / 241 | 1,471 / 1,710 | 571 / 679 | 223 / 241 | 1,658 / 2,013 |
| S3c (2026-12-18, `div_ceil`, `to_le_bytes`/`from_le_bytes`, the match on a `usize`) | 1,452 / 1,710 | 569 / 679 | 223 / 241 | 1,471 / 1,710 | 571 / 679 | 223 / 241 | 1,664 / 2,013 |
| S8 (2026-12-18, `read_le_u64_into` replaced, the tables as data: the 19 entry points closed in C) | 1,528 / 1,710 | 607 / 679 | 241 / 241 | 1,481 / 1,710 | 576 / 679 | 226 / 241 | 1,672 / 2,013 |
| S8L (2026-12-21, the mutable sub-slices, `div_ceil` and the bytes in L: the 19 entry points closed in L) | 1,528 / 1,710 | 607 / 679 | 241 / 241 | 1,551 / 1,710 | 613 / 679 | 241 / 241 | 1,672 / 2,013 |
| L6D (2026-12-21, the crate theorem in L: `l_correct` on the 1,551 closed definitions) | 1,528 / 1,710 | 607 / 679 | 241 / 241 | 1,551 / 1,710 | 613 / 679 | 241 / 241 | 1,672 / 2,013 |

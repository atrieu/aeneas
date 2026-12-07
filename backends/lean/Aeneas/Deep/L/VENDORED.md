# L, vendored from con-agua

`Syntax.lean`, `Semantics.lean` and `Ser.lean` are copies of `ConAgua/L/Syntax.lean`,
`ConAgua/L/Semantics.lean` and `ConAgua/E2E/Ser.lean` (the text form of programs, which
`#deep_l` prints and con-agua's `e2e-l` reads) of https://github.com/leanprover/con-agua at
the commit

    3ae9fec6724116a4518288cd1a721d4455cf34eb  (2026-12-04, "Merge branch 'ronsync14'")

with their module paths rewritten (`ConAgua.L.` to `Aeneas.Deep.L.`) and nothing else.
They define the language L (the syntax, and the semantics `L.run`) the pilot printer
`Aeneas/Deep/LPrint.lean` targets (`PLAN-compiler.md`, §7c). con-agua's verified
compiler to x86-64 (`compile_correct`) is a theorem about *its* `L.run`; a theorem of ours
about this copy composes with it only while the copies are identical, which
`scripts/check-vendored-l.sh` verifies against the pinned commit. To move the pin: update
the commit here and in the script, copy the files again, rebuild.

`FuelMono.lean` (more fuel, the same successful run: `L.exec_le`) is *adapted* from
`ConAgua/L/FuelMono.lean` at the same commit (its import of con-agua's program logic
replaced by the vendored semantics); it is a proof of ours about the vendored `L.run`, not
part of what is trusted, and the check script does not cover it.

The copies keep con-agua's license (Apache-2.0, `build/con-agua-pilot/LICENSE` in a clone,
or the repository's `LICENSE`).

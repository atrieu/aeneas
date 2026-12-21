#!/bin/bash
# The dalek pipeline on the main repository (./curve25519-dalek): build its deep terms (with the
# models of `subtle`, SubtleModels.lean, the other models, Models.lean, the replacements,
# ReplacementsDalek.lean, the tables as data, TablesDalek.lean by GenTables.py, and the variants
# of the deep terms, VariantsDalek.lean), the coverage report, the C (compiled by cc) and the L
# program at the configuration 64bit-tables, the closure of the two outputs, the crate theorem in L
# (TheoremDalek.lean).
# Usage: pipeline.sh TAG [--translate]
# (logs in *-TAG.log; --translate regenerates the Lean first with translate.sh).
tag=${1:?usage: pipeline.sh TAG [--translate]}
trial=/Users/alix/Documents/work/synthesis/aeneas/build/dalek-trial
cd "$trial"
if [ "${2:-}" = --translate ]; then
  bash translate.sh > "translate-$tag.log" 2>&1; echo "TRANSLATE EXIT: $?"
fi
cd curve25519-dalek/curve25519-dalek/lean
# the Lean models of the scalar operations of `subtle` (their deep terms are the bodies of these
# functions in the programs)
cp "$trial/SubtleModels.lean" Curve25519Dalek/SubtleModels.lean
# the models of the other external functions (`core::array::from_fn` at the closures of the
# field arithmetic, `zeroize` on `bool`)
cp "$trial/Models.lean" Curve25519Dalek/Models.lean
# the variants of the deep terms (the dispatchers at each configuration, `#deep_targets`; the
# borrow functions inlined in their callers, `#deep_inline`); the generators import this
# module, which imports the models
# the replacements of the terms which use what the IR does not have (`square2`: an `IterMut`;
# `read_le_u64_into`: `TryFrom` of a slice, `expect`, the message of a panic), proved equal; the
# variants import them
cp "$trial/ReplacementsDalek.lean" Curve25519Dalek/Replacements.lean
# the precomputed tables of the base point as data (generated from the translation by
# GenTables.py, their theorems checked by the kernel); the variants import them
python3 "$trial/GenTables.py" Curve25519Dalek/Funs.lean Curve25519Dalek/Deep.lean "$trial/TablesDalek.lean"
cp "$trial/TablesDalek.lean" Curve25519Dalek/Tables.lean
cp "$trial/VariantsDalek.lean" Curve25519Dalek/Variants.lean
lake build Curve25519Dalek.Variants > "$trial/build-$tag.log" 2>&1; echo "BUILD EXIT: $?"
tail -2 "$trial/build-$tag.log"
lake env lean "$trial/DeepReportDalek.lean" > "$trial/report-$tag.log" 2>&1; echo "REPORT EXIT: $?"
head -12 "$trial/report-$tag.log"
lake env lean "$trial/GenDalek.lean" > "$trial/deepc-$tag.log" 2>&1; echo "DEEPC EXIT: $?"
head -3 "$trial/deepc-$tag.log"
cc -std=c11 -Wall -Wno-parentheses-equality -Wno-unused-but-set-variable -Wno-unused-variable \
  -c "$trial/c/dalek.c" -o "$trial/c/dalek.o" > "$trial/cc-$tag.log" 2>&1; echo "CC EXIT: $?"
wc -l "$trial/cc-$tag.log" "$trial/c/dalek.c"
lake env lean "$trial/GenDalekL.lean" > "$trial/deepl-$tag.log" 2>&1; echo "DEEPL EXIT: $?"
head -1 "$trial/deepl-$tag.log"; grep -c "^fn " "$trial/l/dalek.l"
# the closure of the two outputs (from the graphs the generators wrote), by the stages of the plan
lake env lean "$trial/ClosureDalek.lean" > "$trial/closure-$tag.log" 2>&1; echo "CLOSURE EXIT: $?"
grep "closure:" "$trial/closure-$tag.log"
# the crate theorem in L at 64bit-tables (#deep_l_theorem: the definitions, their check, l_correct)
lake env lean "$trial/TheoremDalek.lean" > "$trial/theorem-$tag.log" 2>&1; echo "THEOREM EXIT: $?"
grep -o "#deep_l_theorem: [0-9]* definitions" "$trial/theorem-$tag.log"
grep -o "the program: [^,]*, [^(]*([^)]*)" "$trial/theorem-$tag.log"
# the program of the theorem (l/dalek-lprog.l): every function is, as text, one of the printed program
echo "functions of the theorem's program not in l/dalek.l: $(comm -23 <(grep '^fn ' "$trial/l/dalek-lprog.l" | sort) <(grep '^fn ' "$trial/l/dalek.l" | sort) | wc -l | tr -d ' ')"
echo "ALL DONE"

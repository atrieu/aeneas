#!/usr/bin/env bash
# Replicates curve25519-dalek/lean/scripts/aeneas-translate.sh of the main repository
# (https://github.com/dalek-cryptography/curve25519-dalek, cloned in ./curve25519-dalek) with the
# local charon/aeneas builds, adding -deep. (The script for the former fork: translate-fork.sh.)
set -euo pipefail
repo=/Users/alix/Documents/work/synthesis/aeneas/build/dalek-trial/curve25519-dalek
root=$repo/curve25519-dalek/lean
AENEAS_ROOT=/Users/alix/Documents/work/synthesis/aeneas
CHARON=$AENEAS_ROOT/charon/bin/charon
AENEAS=$AENEAS_ROOT/bin/aeneas
cd "$root"

# The workspace
work=.llbc/work
mkdir -p "$work"
(cd "$repo" && rsync -a --delete --exclude=target/ --exclude=/curve25519-dalek/lean/ \
    Cargo.toml Cargo.lock curve25519-dalek curve25519-dalek-derive ed25519-dalek x25519-dalek \
    "$root/$work/")

shopt -s nullglob
for patch in "$root"/translation-patches/*.patch; do
    (cd "$work" && GIT_CEILING_DIRECTORIES="$root/.llbc" git apply "$patch")
done

mkdir -p .llbc
# Four configurations, merged by charon's multi-target translation:
# {64-bit, 32-bit} x {with precomputed-tables, without precomputed-tables}
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
rustc="$("$CHARON" toolchain-path)/bin/rustc"
serial='--cfg curve25519_dalek_backend="serial"'
targets=()
for bits_triple in 64:x86_64-unknown-linux-gnu 32:i686-unknown-linux-gnu; do
    bits=${bits_triple%%:*} triple=${bits_triple#*:}
    for spec in "${bits}bit-tables" "${bits}bit-notables"; do
        "$rustc" -Z unstable-options --print target-spec-json --target "$triple" > ".llbc/$spec.json"
        targets+=(--targets "$PWD/.llbc/$spec.json")
    done
    export "CARGO_TARGET_${bits}BIT_TABLES_RUSTFLAGS=$serial --cfg feature=\"precomputed-tables\""
    export "CARGO_TARGET_${bits}BIT_NOTABLES_RUSTFLAGS=$serial"
done
# Items we will never verify: not translated at all.
charon_opts=(
    --start-from curve25519_dalek
    # Debug impls (use core::fmt::Formatter)
    --exclude 'curve25519_dalek::backend::serial::curve_models::{impl core::fmt::Debug for _}'
    --exclude 'curve25519_dalek::backend::serial::u64::field::{impl core::fmt::Debug for _}'
    --exclude 'curve25519_dalek::backend::serial::u64::scalar::{impl core::fmt::Debug for _}'
    --exclude 'curve25519_dalek::backend::serial::u32::field::{impl core::fmt::Debug for _}'
    --exclude 'curve25519_dalek::backend::serial::u32::scalar::{impl core::fmt::Debug for _}'
    --exclude 'curve25519_dalek::montgomery::{impl core::fmt::Debug for _}'
    --exclude 'curve25519_dalek::scalar::{impl core::fmt::Debug for _}'
    --exclude 'curve25519_dalek::ristretto::{impl core::fmt::Debug for _}'
    --exclude 'curve25519_dalek::edwards::{impl core::fmt::Debug for _}'
    --exclude 'curve25519_dalek::edwards::affine::{impl core::fmt::Debug for _}'
    --exclude 'curve25519_dalek::window::{impl core::fmt::Debug for _}'
    --exclude 'curve25519_dalek::ristretto::_::double_and_compress_batch::{impl core::fmt::Debug for _}'
    # Hash impls (use core::hash::Hasher)
    --exclude 'curve25519_dalek::montgomery::{impl core::hash::Hash for _}'
    --exclude 'curve25519_dalek::scalar::{impl core::hash::Hash for _}'
    --exclude 'curve25519_dalek::ristretto::{impl core::hash::Hash for _}'
    --exclude 'curve25519_dalek::edwards::{impl core::hash::Hash for _}'
    # Derived `Eq` impls (marker trait, no behaviour)
    --exclude 'curve25519_dalek::edwards::{impl core::cmp::Eq for _}'
    --exclude 'curve25519_dalek::edwards::affine::{impl core::cmp::Eq for _}'
    --exclude 'curve25519_dalek::field::{impl core::cmp::Eq for _}'
    --exclude 'curve25519_dalek::montgomery::{impl core::cmp::Eq for _}'
    --exclude 'curve25519_dalek::ristretto::{impl core::cmp::Eq for _}'
    --exclude 'curve25519_dalek::scalar::{impl core::cmp::Eq for _}'
)
echo "=== charon ==="
(cd "$work/curve25519-dalek" && "$CHARON" cargo --preset=aeneas "${targets[@]}" "${charon_opts[@]}" \
    --dest-file "$root/.llbc/curve25519_dalek.llbc" \
    -- --locked --no-default-features --features alloc,zeroize \
    -Zjson-target-spec -Zbuild-std=core,alloc)
echo "=== aeneas ==="
# -max-recdepth: under Lean 4.38 the basepoint tables (`Array.make`, `by simp` over the huge terms)
# exceed the default 2048 of the generated `set_option maxRecDepth`
time "$AENEAS" -backend lean -split-files -emit-json -deep -namespace Curve25519Dalek -max-recdepth 1000000 \
    -dest . -subdir Curve25519Dalek .llbc/curve25519_dalek.llbc
# The external declarations are in ForHumans/Specs/External/ (their specs in Proofs/External/),
# not in the {Types,Funs}External modules Aeneas imports.
sed -i '' 's/^public import Curve25519Dalek\.TypesExternal$/public import ForHumans.Specs.External.Subtle.Types/' \
    Curve25519Dalek/Types.lean
sed -i '' 's/^public import Curve25519Dalek\.FunsExternal$/public import Proofs.External.Alloc/' \
    Curve25519Dalek/Funs.lean
rm -f Curve25519Dalek/TypesExternal_Template.lean Curve25519Dalek/FunsExternal_Template.lean
echo "=== done ==="

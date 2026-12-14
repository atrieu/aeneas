#!/usr/bin/env bash
# Replicates curve25519-dalek/lean/scripts/aeneas-translate.sh of the fork with the local
# charon/aeneas builds, adding -deep.
set -euo pipefail
root=/Users/alix/Documents/work/synthesis/aeneas/build/dalek-trial/curve25519-dalek-fork
AENEAS_ROOT=/Users/alix/Documents/work/synthesis/aeneas
CHARON=$AENEAS_ROOT/charon/bin/charon
AENEAS=$AENEAS_ROOT/bin/aeneas
cd "$root"
work=.llbc/work
mkdir -p "$work"
rsync -a --delete --exclude=target/ --exclude=/curve25519-dalek/lean/ \
    Cargo.toml Cargo.lock curve25519-dalek curve25519-dalek-derive ed25519-dalek x25519-dalek "$work/"
shopt -s nullglob
for patch in curve25519-dalek/translation-patches/*.patch; do
    (cd "$work" && GIT_CEILING_DIRECTORIES="$root/.llbc" git apply "$root/$patch")
done
mkdir -p .llbc
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
rustc="$("$CHARON" toolchain-path)/bin/rustc"
serial='--cfg curve25519_dalek_backend="serial"'
targets=()
for arch in x86_64 i686; do
    triple=$arch-unknown-linux-gnu
    for spec in "$arch-tables" "$arch-no-tables"; do
        "$rustc" -Z unstable-options --print target-spec-json --target "$triple" > ".llbc/$spec.json"
        targets+=(--targets "$PWD/.llbc/$spec.json")
    done
    export "CARGO_TARGET_$(tr 'a-z-' 'A-Z_' <<< "$arch-tables")_RUSTFLAGS=$serial --cfg feature=\"precomputed-tables\""
    export "CARGO_TARGET_$(tr 'a-z-' 'A-Z_' <<< "$arch-no-tables")_RUSTFLAGS=$serial"
done
echo "=== charon ==="
(cd "$work/curve25519-dalek" && "$CHARON" cargo --preset=aeneas "${targets[@]}" \
    --dest-file "$root/.llbc/curve25519_dalek.llbc" \
    -- --locked --no-default-features --features alloc,zeroize \
    -Zjson-target-spec -Zbuild-std=core,alloc)
echo "=== aeneas ==="
time "$AENEAS" -backend lean -split-files -emit-json -deep -namespace Curve25519Dalek \
    -dest curve25519-dalek/lean -subdir Curve25519Dalek .llbc/curve25519_dalek.llbc
echo "=== done ==="

#!/bin/sh
# The modular inversion example compiled to L (phase L.6): print the L program of its deep terms
# with `#deep_l` (the program `l_correct` in Modinv/EndToEnd.lean is about), and check each
# sample against the values Lean computes (Modinv/Example.lean, as C/harness.c does):
#   1. con-agua's vendored interpreter (`e2e-l run`) on the program with a `main` calling the
#      function on constants, in an arena of 4096 words (the arrays of limbs live there and
#      nothing is freed: an inversion takes 256 words, see Modinv/EndToEnd.lean);
#   2. con-agua's verified compiler to x86-64 (`e2e-l asm`), the assembly checked by clang;
#   3. the executable (harness.c), built and run on x86-64 Linux: natively, or in a linux/amd64
#      container when docker is available (RUNNER=docker), otherwise skipped.
# Usage (from tests/lean, after `lake build Modinv`):
#   E2E_L=/path/to/con-agua/.lake/build/bin/e2e-l sh Modinv/L/run.sh [output directory]
set -e
here=$(cd "$(dirname "$0")" && pwd)
out=${1:-$(mktemp -d)}
mkdir -p "$out"
e2el=${E2E_L:-e2e-l}
printf 'import Aeneas.Deep.CDriver\nimport Modinv.Modinv\n#deep_l "%s/modinv.l" modinv\n' "$out" > "$out/GenModinvL.lean"
lake env lean "$out/GenModinvL.lean" > /dev/null
# name | the call of `main` | the expected word
cases='P|(call (0) P ())|4294967291
inv_mod_3|(call (0) inv_mod ((c 3)))|1431655764
mul_mod_3|(call (0) mul_mod ((c 3) (c 1431655764)))|1
inv_mod_2|(call (0) inv_mod ((c 2)))|2147483646
inv_mod_123456789|(call (0) inv_mod ((c 123456789)))|2196879611
mul_mod_123456789|(call (0) mul_mod ((c 123456789) (c 2196879611)))|1
pow_mod_2_10|(call (0) pow_mod ((c 2) (c 10)))|1024
inv_mod_0|(call (0) inv_mod ((c 0)))|0'
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64) runner=native ;;
  *) if [ "${RUNNER:-}" = docker ] && docker info > /dev/null 2>&1; then runner=docker; else runner=none; fi ;;
esac
failures=0
while IFS='|' read -r name call expected; do
  prog="$out/$name.l"
  { cat "$out/modinv.l"; echo "fn main 0 1 (seq $call (ret (v 0)))"; } > "$prog"
  # 1. the interpreter
  got=$("$e2el" run "$prog" main /dev/null 4096 100000000)
  if [ "$got" = "ok $expected" ]; then echo "ok   interpreter $name = $expected"
  else echo "FAIL interpreter $name: $got, expected $expected"; failures=$((failures + 1)); fi
  # 2. the assembly
  "$e2el" asm "$prog" main "$out/$name.s" > /dev/null
  clang --target=x86_64-unknown-linux-gnu -c "$out/$name.s" -o "$out/$name.o"
  # 3. the executable
  case $runner in
    native)
      cc -O2 -o "$out/$name" "$here/harness.c" "$out/$name.s"
      got=$("$out/$name" || true) ;;
    docker)
      got=$(docker run --rm --platform linux/amd64 -v "$out:/w" -v "$here:/h:ro" gcc:14 \
        sh -c "cc -O2 -o /w/$name /h/harness.c /w/$name.s && /w/$name" || true) ;;
    none) got=skipped ;;
  esac
  if [ "$got" = "ok $expected" ]; then echo "ok   x86-64 $name = $expected"
  elif [ "$got" = skipped ]; then echo "skip x86-64 $name (no x86-64 Linux runner: RUNNER=docker)"
  else echo "FAIL x86-64 $name: $got, expected $expected"; failures=$((failures + 1)); fi
done <<CASES
$cases
CASES
echo "$failures failure(s)"
exit "$failures"

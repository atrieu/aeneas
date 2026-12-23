import ClightPilot.Driver
import ClightPilot.Fixtures.Modinv

/-! # The first test: the modular inversion example

The crate of `tests/src/modinv.rs` (`Fixtures/Modinv.lean`, its translation with `-deep`),
generated to Clight with the checks of `tests/lean/Modinv/C/harness.c` in its `main`. The C text
runs here with `clang` (`run-c.sh modinv`), the Asm in the container (`bridge/run.sh modinv`):
both exit with `0`. -/

open ClightPilot.Gen (TVal Check)

#deep_clight "/Users/alix/Documents/work/synthesis/aeneas/build/clight-pilot/out/modinv" modinv
  checks := [
    ⟨"P", [], .nat 4294967291⟩,
    ⟨"inv_mod", [.nat 3], .nat 1431655764⟩,
    ⟨"mul_mod", [.nat 3, .nat 1431655764], .nat 1⟩,
    ⟨"inv_mod", [.nat 2], .nat 2147483646⟩,
    ⟨"inv_mod", [.nat 123456789], .nat 2196879611⟩,
    ⟨"mul_mod", [.nat 123456789, .nat 2196879611], .nat 1⟩,
    ⟨"pow_mod", [.nat 2, .nat 10], .nat 1024⟩,
    ⟨"inv_mod", [.nat 0], .nat 0⟩,
    -- the limbs
    ⟨"to_limbs", [.nat 0x01020304], .arr [.nat 4, .nat 3, .nat 2, .nat 1]⟩,
    ⟨"of_limbs", [.arr [.nat 4, .nat 3, .nat 2, .nat 1]], .nat 0x01020304⟩,
    -- `mul_limbs (limbs of 3) (limbs of inv_mod 3)`: the limbs of `P + 1`
    ⟨"mul_limbs", [.arr [.nat 3, .nat 0, .nat 0, .nat 0], .arr [.nat 84, .nat 85, .nat 85, .nat 85]],
      .arr [.nat 252, .nat 255, .nat 255, .nat 255]⟩,
    ⟨"carry_pass", [.arr [.nat 300, .nat 255, .nat 2, .nat 3]],
      .tup [.arr [.nat 44, .nat 0, .nat 3, .nat 3], .nat 0]⟩]

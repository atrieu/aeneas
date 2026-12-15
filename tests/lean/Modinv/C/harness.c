/* The modular inversion example, in C: `modinv.c` is printed by `#deep_c` from the deep
   terms of `tests/src/modinv.rs` (see Modinv/GenC.lean and run.sh). The expected values
   are the ones Lean computes in Modinv/Example.lean. Only the runs on which the model
   returns a value are checked: the printer renders the unchecked semantics of the IR.
   The residues are arrays of four limbs: in the C an array is a struct holding a C array
   (`arr_u64_4`), passed, returned and assigned by value. */
#include <stdio.h>
#include "modinv.c"

static int failures = 0;
#define CHECK(cond, name) \
  do { if (cond) printf("ok   %s\n", name); else { printf("FAIL %s\n", name); failures++; } } while (0)

int main(void) {
  CHECK(P() == UINT64_C(4294967291), "P = 4294967291");
  CHECK(inv_mod(3) == UINT64_C(1431655764), "inv_mod 3 = 1431655764");
  CHECK(mul_mod(3, UINT64_C(1431655764)) == 1, "3 * inv_mod 3 = 1 (mod P)");
  CHECK(inv_mod(2) == UINT64_C(2147483646), "inv_mod 2 = 2147483646");
  CHECK(inv_mod(UINT64_C(123456789)) == UINT64_C(2196879611), "inv_mod 123456789 = 2196879611");
  CHECK(mul_mod(UINT64_C(123456789), UINT64_C(2196879611)) == 1, "123456789 * its inverse = 1 (mod P)");
  CHECK(pow_mod(2, 10) == 1024, "pow_mod 2 10 = 1024");
  CHECK(inv_mod(0) == 0, "inv_mod 0 = 0 (no inverse: 0^(P-2))");
  /* the limbs */
  arr_u64_4 l = to_limbs(UINT64_C(0x01020304));
  CHECK(l.data[0] == 4 && l.data[1] == 3 && l.data[2] == 2 && l.data[3] == 1,
        "to_limbs 0x01020304 = [4, 3, 2, 1]");
  CHECK(of_limbs(l) == UINT64_C(0x01020304), "of_limbs [4, 3, 2, 1] = 0x01020304");
  arr_u64_4 x = to_limbs(3), y = to_limbs(UINT64_C(1431655764));
  arr_u64_4 z = mul_limbs(x, y);
  CHECK(z.data[0] == 252 && z.data[1] == 255 && z.data[2] == 255 && z.data[3] == 255,
        "mul_limbs (limbs of 3) (limbs of inv_mod 3) = [252, 255, 255, 255], the limbs of P + 1");
  CHECK(x.data[0] == 3 && y.data[0] == 0x54, "mul_limbs leaves its arguments");
  /* `carry_pass` updates its argument, which is its own copy of the caller's array */
  arr_u64_4 t = { { 300, 255, 2, 3 } };
  tup2_arr_u64_4_u64 cp = carry_pass(t);
  CHECK(cp.f0.data[0] == 44 && cp.f0.data[1] == 0 && cp.f0.data[2] == 3 && cp.f0.data[3] == 3 && cp.f1 == 0,
        "carry_pass [300, 255, 2, 3] = ([44, 0, 3, 3], 0)");
  CHECK(t.data[0] == 300, "carry_pass leaves the array of its caller");
  printf("%d failure(s)\n", failures);
  return failures;
}

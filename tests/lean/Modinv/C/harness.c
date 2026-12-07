/* The modular inversion example, in C: `modinv.c` is printed by `#deep_c` from the deep
   terms of `tests/src/modinv.rs` (see Modinv/GenC.lean and run.sh). The expected values
   are the ones Lean computes in Modinv/Example.lean. Only the runs on which the model
   returns a value are checked: the printer renders the unchecked semantics of the IR, and
   `mul_mod` on operands above `P` overflows in the model, which is outside its contract. */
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
  printf("%d failure(s)\n", failures);
  return failures;
}

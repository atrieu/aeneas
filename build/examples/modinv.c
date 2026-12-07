#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

typedef uint8_t unit_t;
typedef unsigned __int128 u128_t;
typedef __int128 i128_t;
#define AENEAS_I128_MIN (-(i128_t)(((u128_t)1 << 127) - 1) - 1)

/* Types */
typedef struct tup3_u64_u64_u64 tup3_u64_u64_u64;
struct tup3_u64_u64_u64 { uint64_t f0; uint64_t f1; uint64_t f2; };
typedef struct cf_tup3_u64_u64_u64_u64 cf_tup3_u64_u64_u64_u64;
struct cf_tup3_u64_u64_u64_u64 { uint32_t tag; union { tup3_u64_u64_u64 cont; uint64_t done; } u; };

/* Prototypes */
uint64_t P(void);
uint64_t pow_mod(uint64_t p0, uint64_t p1);
uint64_t pow_mod_loop(uint64_t p0, uint64_t p1, uint64_t p2);
uint64_t mul_mod(uint64_t p0, uint64_t p1);
cf_tup3_u64_u64_u64_u64 pow_mod_loop_body(uint64_t p0, uint64_t p1, uint64_t p2);
uint64_t inv_mod(uint64_t p0);

/* Functions */
uint64_t P(void) {
  return UINT64_C(4294967291);
}

uint64_t inv_mod(uint64_t p0) {
  uint64_t t0 = ((uint64_t)((uint64_t)P() - (uint64_t)UINT64_C(2)));
  uint64_t x1 = t0;
  return pow_mod(p0, x1);
}

uint64_t mul_mod(uint64_t p0, uint64_t p1) {
  uint64_t t0 = ((uint64_t)((uint64_t)p0 * (uint64_t)p1));
  uint64_t x1 = t0;
  return (x1 % P());
}

uint64_t pow_mod(uint64_t p0, uint64_t p1) {
  uint64_t t0 = (p0 % P());
  uint64_t x1 = t0;
  return pow_mod_loop(p1, UINT64_C(1), x1);
}

cf_tup3_u64_u64_u64_u64 pow_mod_loop_body(uint64_t p0, uint64_t p1, uint64_t p2) {
  if ((p0 > UINT64_C(0))) {
    uint64_t t0 = ((uint64_t)(p0 & UINT64_C(1)));
    uint64_t x1 = t0;
    uint64_t t2;
    if ((x1 == UINT64_C(1))) {
      t2 = mul_mod(p1, p2);
    } else {
      t2 = p1;
    }
    uint64_t x3 = t2;
    uint64_t t4 = mul_mod(p2, p2);
    uint64_t x5 = t4;
    uint64_t t6 = (p0 >> ((int32_t)1));
    uint64_t x7 = t6;
    return ((cf_tup3_u64_u64_u64_u64){ .tag = 0, .u.cont = ((tup3_u64_u64_u64){ x7, x3, x5 }) });
  } else {
    return ((cf_tup3_u64_u64_u64_u64){ .tag = 1, .u.done = p1 });
  }
}

uint64_t pow_mod_loop(uint64_t p0, uint64_t p1, uint64_t p2) {
  tup3_u64_u64_u64 st0 = ((tup3_u64_u64_u64){ p0, p1, p2 });
  for (;;) {
    uint64_t x1 = st0.f0;
    uint64_t x2 = st0.f1;
    uint64_t x3 = st0.f2;
    cf_tup3_u64_u64_u64_u64 cf4;
    cf4 = pow_mod_loop_body(x1, x2, x3);
    if (cf4.tag == 0) { st0 = cf4.u.cont; } else {
      return cf4.u.done;
      break;
    }
  }
}

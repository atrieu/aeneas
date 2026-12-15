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
typedef struct arr_u64_4 arr_u64_4;
struct arr_u64_4 { uint64_t data[4]; };
typedef struct tup2_arr_u64_4_u64 tup2_arr_u64_4_u64;
struct tup2_arr_u64_4_u64 { arr_u64_4 f0; uint64_t f1; };
typedef struct cf_tup2_arr_u64_4_u64_arr_u64_4 cf_tup2_arr_u64_4_u64_arr_u64_4;
struct cf_tup2_arr_u64_4_u64_arr_u64_4 { uint32_t tag; union { tup2_arr_u64_4_u64 cont; arr_u64_4 done; } u; };
typedef struct range__usize range__usize;
struct range__usize { size_t f0; size_t f1; };
typedef struct tup3_range__usize_arr_u64_4_u64 tup3_range__usize_arr_u64_4_u64;
struct tup3_range__usize_arr_u64_4_u64 { range__usize f0; arr_u64_4 f1; uint64_t f2; };
typedef struct cf_tup3_range__usize_arr_u64_4_u64_tup2_arr_u64_4_u64 cf_tup3_range__usize_arr_u64_4_u64_tup2_arr_u64_4_u64;
struct cf_tup3_range__usize_arr_u64_4_u64_tup2_arr_u64_4_u64 { uint32_t tag; union { tup3_range__usize_arr_u64_4_u64 cont; tup2_arr_u64_4_u64 done; } u; };
typedef struct option__usize option__usize;
struct option__usize { uint32_t tag; union { struct { unit_t _dummy; } v0; struct { size_t f0; } v1; } u; };
typedef struct tup2_option__usize_range__usize tup2_option__usize_range__usize;
struct tup2_option__usize_range__usize { option__usize f0; range__usize f1; };
typedef struct tup2_range__usize_arr_u64_4 tup2_range__usize_arr_u64_4;
struct tup2_range__usize_arr_u64_4 { range__usize f0; arr_u64_4 f1; };
typedef struct cf_tup2_range__usize_arr_u64_4_arr_u64_4 cf_tup2_range__usize_arr_u64_4_arr_u64_4;
struct cf_tup2_range__usize_arr_u64_4_arr_u64_4 { uint32_t tag; union { tup2_range__usize_arr_u64_4 cont; arr_u64_4 done; } u; };
typedef struct tup2_range__usize_u64 tup2_range__usize_u64;
struct tup2_range__usize_u64 { range__usize f0; uint64_t f1; };
typedef struct cf_tup2_range__usize_u64_u64 cf_tup2_range__usize_u64_u64;
struct cf_tup2_range__usize_u64_u64 { uint32_t tag; union { tup2_range__usize_u64 cont; uint64_t done; } u; };
typedef struct tup3_u64_arr_u64_4_arr_u64_4 tup3_u64_arr_u64_4_arr_u64_4;
struct tup3_u64_arr_u64_4_arr_u64_4 { uint64_t f0; arr_u64_4 f1; arr_u64_4 f2; };
typedef struct cf_tup3_u64_arr_u64_4_arr_u64_4_arr_u64_4 cf_tup3_u64_arr_u64_4_arr_u64_4_arr_u64_4;
struct cf_tup3_u64_arr_u64_4_arr_u64_4_arr_u64_4 { uint32_t tag; union { tup3_u64_arr_u64_4_arr_u64_4 cont; arr_u64_4 done; } u; };
typedef struct cf_tup3_range__usize_arr_u64_4_u64_arr_u64_4 cf_tup3_range__usize_arr_u64_4_u64_arr_u64_4;
struct cf_tup3_range__usize_arr_u64_4_u64_arr_u64_4 { uint32_t tag; union { tup3_range__usize_arr_u64_4_u64 cont; arr_u64_4 done; } u; };

/* Prototypes */
tup2_arr_u64_4_u64 carry_pass(arr_u64_4 p0);
arr_u64_4 carry_loop(arr_u64_4 p0, uint64_t p1);
cf_tup2_arr_u64_4_u64_arr_u64_4 carry_loop_body(arr_u64_4 p0, uint64_t p1);
tup2_arr_u64_4_u64 carry_pass_loop(range__usize p0, arr_u64_4 p1, uint64_t p2);
cf_tup3_range__usize_arr_u64_4_u64_tup2_arr_u64_4_u64 carry_pass_loop_body(range__usize p0, arr_u64_4 p1, uint64_t p2);
uint64_t P(void);
uint64_t pow_mod(uint64_t p0, uint64_t p1);
arr_u64_4 mul_limbs_loop0(range__usize p0, arr_u64_4 p1, arr_u64_4 p2, arr_u64_4 p3);
arr_u64_4 carry(arr_u64_4 p0);
arr_u64_4 mul_limbs_loop0_loop0(range__usize p0, arr_u64_4 p1, arr_u64_4 p2, arr_u64_4 p3, size_t p4);
cf_tup2_range__usize_arr_u64_4_arr_u64_4 mul_limbs_loop0_body(arr_u64_4 p0, arr_u64_4 p1, range__usize p2, arr_u64_4 p3);
cf_tup2_range__usize_arr_u64_4_arr_u64_4 mul_limbs_loop0_loop0_body(arr_u64_4 p0, arr_u64_4 p1, size_t p2, range__usize p3, arr_u64_4 p4);
arr_u64_4 to_limbs(uint64_t p0);
arr_u64_4 mul_limbs(arr_u64_4 p0, arr_u64_4 p1);
uint64_t of_limbs(arr_u64_4 p0);
uint64_t of_limbs_loop(range__usize p0, arr_u64_4 p1, uint64_t p2);
cf_tup2_range__usize_u64_u64 of_limbs_loop_body(arr_u64_4 p0, range__usize p1, uint64_t p2);
arr_u64_4 pow_limbs_loop(uint64_t p0, arr_u64_4 p1, arr_u64_4 p2);
cf_tup3_u64_arr_u64_4_arr_u64_4_arr_u64_4 pow_limbs_loop_body(uint64_t p0, arr_u64_4 p1, arr_u64_4 p2);
arr_u64_4 pow_limbs(arr_u64_4 p0, uint64_t p1);
arr_u64_4 to_limbs_loop(range__usize p0, arr_u64_4 p1, uint64_t p2);
cf_tup3_range__usize_arr_u64_4_u64_arr_u64_4 to_limbs_loop_body(range__usize p0, arr_u64_4 p1, uint64_t p2);
uint64_t inv_mod(uint64_t p0);
uint64_t mul_mod(uint64_t p0, uint64_t p1);

/* Functions */
uint64_t P(void) {
  return UINT64_C(4294967291);
}

arr_u64_4 carry(arr_u64_4 p0) {
  tup2_arr_u64_4_u64 t0 = carry_pass(p0);
  arr_u64_4 x1 = t0.f0;
  uint64_t x2 = t0.f1;
  return carry_loop(x1, x2);
}

cf_tup2_arr_u64_4_u64_arr_u64_4 carry_loop_body(arr_u64_4 p0, uint64_t p1) {
  if ((p1 > UINT64_C(0))) {
    uint64_t t0 = ((uint64_t)((uint64_t)UINT64_C(5) * (uint64_t)p1));
    uint64_t x1 = t0;
    uint64_t t2 = p0.data[((size_t)UINT64_C(0))];
    uint64_t x3 = t2;
    uint64_t t4 = ((uint64_t)((uint64_t)x3 + (uint64_t)x1));
    uint64_t x5 = t4;
    arr_u64_4 r7 = p0;
    r7.data[((size_t)UINT64_C(0))] = x5;
    arr_u64_4 t6 = r7;
    arr_u64_4 x8 = t6;
    tup2_arr_u64_4_u64 t9 = carry_pass(x8);
    arr_u64_4 x10 = t9.f0;
    uint64_t x11 = t9.f1;
    return ((cf_tup2_arr_u64_4_u64_arr_u64_4){ .tag = 0, .u.cont = ((tup2_arr_u64_4_u64){ x10, x11 }) });
  } else {
    return ((cf_tup2_arr_u64_4_u64_arr_u64_4){ .tag = 1, .u.done = p0 });
  }
}

arr_u64_4 carry_loop(arr_u64_4 p0, uint64_t p1) {
  tup2_arr_u64_4_u64 st0 = ((tup2_arr_u64_4_u64){ p0, p1 });
  for (;;) {
    arr_u64_4 x1 = st0.f0;
    uint64_t x2 = st0.f1;
    cf_tup2_arr_u64_4_u64_arr_u64_4 cf3;
    cf3 = carry_loop_body(x1, x2);
    if (cf3.tag == 0) { st0 = cf3.u.cont; } else {
      return cf3.u.done;
      break;
    }
  }
}

tup2_arr_u64_4_u64 carry_pass(arr_u64_4 p0) {
  return carry_pass_loop(((range__usize){ ((size_t)UINT64_C(0)), ((size_t)UINT64_C(4)) }), p0, UINT64_C(0));
}

cf_tup3_range__usize_arr_u64_4_u64_tup2_arr_u64_4_u64 carry_pass_loop_body(range__usize p0, arr_u64_4 p1, uint64_t p2) {
  tup2_option__usize_range__usize r1;
  if (p0.f0 < p0.f1) { r1 = ((tup2_option__usize_range__usize){ ((option__usize){ .tag = 1, .u.v1 = { p0.f0 } }), ((range__usize){ p0.f0 + 1, p0.f1 }) }); }
  else { r1 = ((tup2_option__usize_range__usize){ ((option__usize){ .tag = 0 }), p0 }); }
  tup2_option__usize_range__usize t0 = r1;
  option__usize x2 = t0.f0;
  range__usize x3 = t0.f1;
  option__usize s4 = x2;
  switch (s4.tag) {
  case 0: {
    return ((cf_tup3_range__usize_arr_u64_4_u64_tup2_arr_u64_4_u64){ .tag = 1, .u.done = ((tup2_arr_u64_4_u64){ p1, p2 }) });
    break;
  }
  case 1: {
    size_t x5 = s4.u.v1.f0;
    uint64_t t6 = p1.data[x5];
    uint64_t x7 = t6;
    uint64_t t8 = ((uint64_t)((uint64_t)x7 + (uint64_t)p2));
    uint64_t x9 = t8;
    uint64_t t10 = ((uint64_t)(x9 & UINT64_C(255)));
    uint64_t x11 = t10;
    arr_u64_4 r13 = p1;
    r13.data[x5] = x11;
    arr_u64_4 t12 = r13;
    arr_u64_4 x14 = t12;
    uint64_t t15 = (x9 >> ((int32_t)8));
    uint64_t x16 = t15;
    return ((cf_tup3_range__usize_arr_u64_4_u64_tup2_arr_u64_4_u64){ .tag = 0, .u.cont = ((tup3_range__usize_arr_u64_4_u64){ x3, x14, x16 }) });
    break;
  }
  default: abort();
  }
}

tup2_arr_u64_4_u64 carry_pass_loop(range__usize p0, arr_u64_4 p1, uint64_t p2) {
  tup3_range__usize_arr_u64_4_u64 st0 = ((tup3_range__usize_arr_u64_4_u64){ p0, p1, p2 });
  for (;;) {
    range__usize x1 = st0.f0;
    arr_u64_4 x2 = st0.f1;
    uint64_t x3 = st0.f2;
    cf_tup3_range__usize_arr_u64_4_u64_tup2_arr_u64_4_u64 cf4;
    cf4 = carry_pass_loop_body(x1, x2, x3);
    if (cf4.tag == 0) { st0 = cf4.u.cont; } else {
      return cf4.u.done;
      break;
    }
  }
}

uint64_t inv_mod(uint64_t p0) {
  uint64_t t0 = ((uint64_t)((uint64_t)P() - (uint64_t)UINT64_C(2)));
  uint64_t x1 = t0;
  return pow_mod(p0, x1);
}

arr_u64_4 mul_limbs(arr_u64_4 p0, arr_u64_4 p1) {
  arr_u64_4 r0;
  for (size_t k = 0; k < 4; k++) r0.data[k] = UINT64_C(0);
  arr_u64_4 x1 = r0;
  arr_u64_4 t2 = mul_limbs_loop0(((range__usize){ ((size_t)UINT64_C(0)), ((size_t)UINT64_C(4)) }), p0, p1, x1);
  arr_u64_4 x3 = t2;
  return carry(x3);
}

cf_tup2_range__usize_arr_u64_4_arr_u64_4 mul_limbs_loop0_body(arr_u64_4 p0, arr_u64_4 p1, range__usize p2, arr_u64_4 p3) {
  tup2_option__usize_range__usize r1;
  if (p2.f0 < p2.f1) { r1 = ((tup2_option__usize_range__usize){ ((option__usize){ .tag = 1, .u.v1 = { p2.f0 } }), ((range__usize){ p2.f0 + 1, p2.f1 }) }); }
  else { r1 = ((tup2_option__usize_range__usize){ ((option__usize){ .tag = 0 }), p2 }); }
  tup2_option__usize_range__usize t0 = r1;
  option__usize x2 = t0.f0;
  range__usize x3 = t0.f1;
  option__usize s4 = x2;
  switch (s4.tag) {
  case 0: {
    return ((cf_tup2_range__usize_arr_u64_4_arr_u64_4){ .tag = 1, .u.done = p3 });
    break;
  }
  case 1: {
    size_t x5 = s4.u.v1.f0;
    arr_u64_4 t6 = mul_limbs_loop0_loop0(((range__usize){ ((size_t)UINT64_C(0)), ((size_t)UINT64_C(4)) }), p0, p1, p3, x5);
    arr_u64_4 x7 = t6;
    return ((cf_tup2_range__usize_arr_u64_4_arr_u64_4){ .tag = 0, .u.cont = ((tup2_range__usize_arr_u64_4){ x3, x7 }) });
    break;
  }
  default: abort();
  }
}

arr_u64_4 mul_limbs_loop0(range__usize p0, arr_u64_4 p1, arr_u64_4 p2, arr_u64_4 p3) {
  tup2_range__usize_arr_u64_4 st0 = ((tup2_range__usize_arr_u64_4){ p0, p3 });
  for (;;) {
    range__usize x1 = st0.f0;
    arr_u64_4 x2 = st0.f1;
    cf_tup2_range__usize_arr_u64_4_arr_u64_4 cf3;
    cf3 = mul_limbs_loop0_body(p1, p2, x1, x2);
    if (cf3.tag == 0) { st0 = cf3.u.cont; } else {
      return cf3.u.done;
      break;
    }
  }
}

cf_tup2_range__usize_arr_u64_4_arr_u64_4 mul_limbs_loop0_loop0_body(arr_u64_4 p0, arr_u64_4 p1, size_t p2, range__usize p3, arr_u64_4 p4) {
  tup2_option__usize_range__usize r1;
  if (p3.f0 < p3.f1) { r1 = ((tup2_option__usize_range__usize){ ((option__usize){ .tag = 1, .u.v1 = { p3.f0 } }), ((range__usize){ p3.f0 + 1, p3.f1 }) }); }
  else { r1 = ((tup2_option__usize_range__usize){ ((option__usize){ .tag = 0 }), p3 }); }
  tup2_option__usize_range__usize t0 = r1;
  option__usize x2 = t0.f0;
  range__usize x3 = t0.f1;
  option__usize s4 = x2;
  switch (s4.tag) {
  case 0: {
    return ((cf_tup2_range__usize_arr_u64_4_arr_u64_4){ .tag = 1, .u.done = p4 });
    break;
  }
  case 1: {
    size_t x5 = s4.u.v1.f0;
    uint64_t t6 = p0.data[p2];
    uint64_t x7 = t6;
    uint64_t t8 = p1.data[x5];
    uint64_t x9 = t8;
    uint64_t t10 = ((uint64_t)((uint64_t)x7 * (uint64_t)x9));
    uint64_t x11 = t10;
    size_t t12 = ((size_t)((size_t)p2 + (size_t)x5));
    size_t x13 = t12;
    if ((x13 < ((size_t)UINT64_C(4)))) {
      uint64_t t14 = p4.data[x13];
      uint64_t x15 = t14;
      uint64_t t16 = ((uint64_t)((uint64_t)x15 + (uint64_t)x11));
      uint64_t x17 = t16;
      arr_u64_4 r19 = p4;
      r19.data[x13] = x17;
      arr_u64_4 t18 = r19;
      arr_u64_4 x20 = t18;
      return ((cf_tup2_range__usize_arr_u64_4_arr_u64_4){ .tag = 0, .u.cont = ((tup2_range__usize_arr_u64_4){ x3, x20 }) });
    } else {
      uint64_t t21 = ((uint64_t)((uint64_t)UINT64_C(5) * (uint64_t)x11));
      uint64_t x22 = t21;
      size_t t23 = ((size_t)((size_t)x13 - (size_t)((size_t)UINT64_C(4))));
      size_t x24 = t23;
      uint64_t t25 = p4.data[x24];
      uint64_t x26 = t25;
      uint64_t t27 = ((uint64_t)((uint64_t)x26 + (uint64_t)x22));
      uint64_t x28 = t27;
      arr_u64_4 r30 = p4;
      r30.data[x24] = x28;
      arr_u64_4 t29 = r30;
      arr_u64_4 x31 = t29;
      return ((cf_tup2_range__usize_arr_u64_4_arr_u64_4){ .tag = 0, .u.cont = ((tup2_range__usize_arr_u64_4){ x3, x31 }) });
    }
    break;
  }
  default: abort();
  }
}

arr_u64_4 mul_limbs_loop0_loop0(range__usize p0, arr_u64_4 p1, arr_u64_4 p2, arr_u64_4 p3, size_t p4) {
  tup2_range__usize_arr_u64_4 st0 = ((tup2_range__usize_arr_u64_4){ p0, p3 });
  for (;;) {
    range__usize x1 = st0.f0;
    arr_u64_4 x2 = st0.f1;
    cf_tup2_range__usize_arr_u64_4_arr_u64_4 cf3;
    cf3 = mul_limbs_loop0_loop0_body(p1, p2, p4, x1, x2);
    if (cf3.tag == 0) { st0 = cf3.u.cont; } else {
      return cf3.u.done;
      break;
    }
  }
}

uint64_t mul_mod(uint64_t p0, uint64_t p1) {
  uint64_t t0 = (p0 % P());
  uint64_t x1 = t0;
  arr_u64_4 t2 = to_limbs(x1);
  arr_u64_4 x3 = t2;
  uint64_t t4 = (p1 % P());
  uint64_t x5 = t4;
  arr_u64_4 t6 = to_limbs(x5);
  arr_u64_4 x7 = t6;
  arr_u64_4 t8 = mul_limbs(x3, x7);
  arr_u64_4 x9 = t8;
  uint64_t t10 = of_limbs(x9);
  uint64_t x11 = t10;
  return (x11 % P());
}

uint64_t of_limbs(arr_u64_4 p0) {
  return of_limbs_loop(((range__usize){ ((size_t)UINT64_C(0)), ((size_t)UINT64_C(4)) }), p0, UINT64_C(0));
}

cf_tup2_range__usize_u64_u64 of_limbs_loop_body(arr_u64_4 p0, range__usize p1, uint64_t p2) {
  tup2_option__usize_range__usize r1;
  if (p1.f0 < p1.f1) { r1 = ((tup2_option__usize_range__usize){ ((option__usize){ .tag = 1, .u.v1 = { p1.f0 } }), ((range__usize){ p1.f0 + 1, p1.f1 }) }); }
  else { r1 = ((tup2_option__usize_range__usize){ ((option__usize){ .tag = 0 }), p1 }); }
  tup2_option__usize_range__usize t0 = r1;
  option__usize x2 = t0.f0;
  range__usize x3 = t0.f1;
  option__usize s4 = x2;
  switch (s4.tag) {
  case 0: {
    return ((cf_tup2_range__usize_u64_u64){ .tag = 1, .u.done = p2 });
    break;
  }
  case 1: {
    size_t x5 = s4.u.v1.f0;
    uint64_t t6 = ((uint64_t)((uint64_t)p2 << ((int32_t)8)));
    uint64_t x7 = t6;
    size_t t8 = ((size_t)((size_t)((size_t)UINT64_C(3)) - (size_t)x5));
    size_t x9 = t8;
    uint64_t t10 = p0.data[x9];
    uint64_t x11 = t10;
    uint64_t t12 = ((uint64_t)((uint64_t)x7 + (uint64_t)x11));
    uint64_t x13 = t12;
    return ((cf_tup2_range__usize_u64_u64){ .tag = 0, .u.cont = ((tup2_range__usize_u64){ x3, x13 }) });
    break;
  }
  default: abort();
  }
}

uint64_t of_limbs_loop(range__usize p0, arr_u64_4 p1, uint64_t p2) {
  tup2_range__usize_u64 st0 = ((tup2_range__usize_u64){ p0, p2 });
  for (;;) {
    range__usize x1 = st0.f0;
    uint64_t x2 = st0.f1;
    cf_tup2_range__usize_u64_u64 cf3;
    cf3 = of_limbs_loop_body(p1, x1, x2);
    if (cf3.tag == 0) { st0 = cf3.u.cont; } else {
      return cf3.u.done;
      break;
    }
  }
}

arr_u64_4 pow_limbs(arr_u64_4 p0, uint64_t p1) {
  return pow_limbs_loop(p1, ((arr_u64_4){ { UINT64_C(1), UINT64_C(0), UINT64_C(0), UINT64_C(0) } }), p0);
}

cf_tup3_u64_arr_u64_4_arr_u64_4_arr_u64_4 pow_limbs_loop_body(uint64_t p0, arr_u64_4 p1, arr_u64_4 p2) {
  if ((p0 > UINT64_C(0))) {
    uint64_t t0 = ((uint64_t)(p0 & UINT64_C(1)));
    uint64_t x1 = t0;
    arr_u64_4 t2;
    if ((x1 == UINT64_C(1))) {
      t2 = mul_limbs(p1, p2);
    } else {
      t2 = p1;
    }
    arr_u64_4 x3 = t2;
    arr_u64_4 t4 = mul_limbs(p2, p2);
    arr_u64_4 x5 = t4;
    uint64_t t6 = (p0 >> ((int32_t)1));
    uint64_t x7 = t6;
    return ((cf_tup3_u64_arr_u64_4_arr_u64_4_arr_u64_4){ .tag = 0, .u.cont = ((tup3_u64_arr_u64_4_arr_u64_4){ x7, x3, x5 }) });
  } else {
    return ((cf_tup3_u64_arr_u64_4_arr_u64_4_arr_u64_4){ .tag = 1, .u.done = p1 });
  }
}

arr_u64_4 pow_limbs_loop(uint64_t p0, arr_u64_4 p1, arr_u64_4 p2) {
  tup3_u64_arr_u64_4_arr_u64_4 st0 = ((tup3_u64_arr_u64_4_arr_u64_4){ p0, p1, p2 });
  for (;;) {
    uint64_t x1 = st0.f0;
    arr_u64_4 x2 = st0.f1;
    arr_u64_4 x3 = st0.f2;
    cf_tup3_u64_arr_u64_4_arr_u64_4_arr_u64_4 cf4;
    cf4 = pow_limbs_loop_body(x1, x2, x3);
    if (cf4.tag == 0) { st0 = cf4.u.cont; } else {
      return cf4.u.done;
      break;
    }
  }
}

uint64_t pow_mod(uint64_t p0, uint64_t p1) {
  uint64_t t0 = (p0 % P());
  uint64_t x1 = t0;
  arr_u64_4 t2 = to_limbs(x1);
  arr_u64_4 x3 = t2;
  arr_u64_4 t4 = pow_limbs(x3, p1);
  arr_u64_4 x5 = t4;
  uint64_t t6 = of_limbs(x5);
  uint64_t x7 = t6;
  return (x7 % P());
}

arr_u64_4 to_limbs(uint64_t p0) {
  arr_u64_4 r0;
  for (size_t k = 0; k < 4; k++) r0.data[k] = UINT64_C(0);
  arr_u64_4 x1 = r0;
  return to_limbs_loop(((range__usize){ ((size_t)UINT64_C(0)), ((size_t)UINT64_C(4)) }), x1, p0);
}

cf_tup3_range__usize_arr_u64_4_u64_arr_u64_4 to_limbs_loop_body(range__usize p0, arr_u64_4 p1, uint64_t p2) {
  tup2_option__usize_range__usize r1;
  if (p0.f0 < p0.f1) { r1 = ((tup2_option__usize_range__usize){ ((option__usize){ .tag = 1, .u.v1 = { p0.f0 } }), ((range__usize){ p0.f0 + 1, p0.f1 }) }); }
  else { r1 = ((tup2_option__usize_range__usize){ ((option__usize){ .tag = 0 }), p0 }); }
  tup2_option__usize_range__usize t0 = r1;
  option__usize x2 = t0.f0;
  range__usize x3 = t0.f1;
  option__usize s4 = x2;
  switch (s4.tag) {
  case 0: {
    return ((cf_tup3_range__usize_arr_u64_4_u64_arr_u64_4){ .tag = 1, .u.done = p1 });
    break;
  }
  case 1: {
    size_t x5 = s4.u.v1.f0;
    uint64_t t6 = ((uint64_t)(p2 & UINT64_C(255)));
    uint64_t x7 = t6;
    arr_u64_4 r9 = p1;
    r9.data[x5] = x7;
    arr_u64_4 t8 = r9;
    arr_u64_4 x10 = t8;
    uint64_t t11 = (p2 >> ((int32_t)8));
    uint64_t x12 = t11;
    return ((cf_tup3_range__usize_arr_u64_4_u64_arr_u64_4){ .tag = 0, .u.cont = ((tup3_range__usize_arr_u64_4_u64){ x3, x10, x12 }) });
    break;
  }
  default: abort();
  }
}

arr_u64_4 to_limbs_loop(range__usize p0, arr_u64_4 p1, uint64_t p2) {
  tup3_range__usize_arr_u64_4_u64 st0 = ((tup3_range__usize_arr_u64_4_u64){ p0, p1, p2 });
  for (;;) {
    range__usize x1 = st0.f0;
    arr_u64_4 x2 = st0.f1;
    uint64_t x3 = st0.f2;
    cf_tup3_range__usize_arr_u64_4_u64_arr_u64_4 cf4;
    cf4 = to_limbs_loop_body(x1, x2, x3);
    if (cf4.tag == 0) { st0 = cf4.u.cont; } else {
      return cf4.u.done;
      break;
    }
  }
}

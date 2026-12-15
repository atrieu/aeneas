//@ [!lean] skip
//@ [lean] subdir=Modinv
//@ [lean] aeneas-args=-deep
//! A small cryptographic example for the verified compilers: modular inversion in the prime
//! field `GF(P)` by Fermat's little theorem, `a⁻¹ = a^(P-2) mod P`, with a square-and-multiply
//! exponentiation on residues held as arrays of limbs. `P = 2^32 - 5` is the largest prime
//! below 2^32, and a residue is four limbs in radix 2^8, least significant first, each in a
//! `u64`. This is the layout of the 26-bit limbs of Poly1305 (`2^130 - 5`) and of the 51-bit
//! limbs of Curve25519 (`2^255 - 19`), at a size where every intermediate value fits in a
//! word: the columns of a product are folded with `2^32 = 5 (mod P)`, then carried.

/// The largest prime below 2^32: `2^32 - 5`
pub const P: u64 = 4294967291;

/// The limbs of a word below 2^32: `a = r[0] + 2^8 r[1] + 2^16 r[2] + 2^24 r[3]`
pub fn to_limbs(a: u64) -> [u64; 4] {
    let mut r = [0u64; 4];
    let mut x = a;
    for i in 0..4 {
        r[i] = x & 0xff;
        x >>= 8;
    }
    r
}

/// The value of four limbs: `a[0] + 2^8 a[1] + 2^16 a[2] + 2^24 a[3]`
pub fn of_limbs(a: &[u64; 4]) -> u64 {
    let mut r = 0u64;
    for i in 0..4 {
        r = (r << 8) + a[3 - i];
    }
    r
}

/// One pass of carries: the limbs below 2^8, and the carry out of the last one
pub fn carry_pass(mut t: [u64; 4]) -> ([u64; 4], u64) {
    let mut c = 0u64;
    for i in 0..4 {
        let x = t[i] + c;
        t[i] = x & 0xff;
        c = x >> 8;
    }
    (t, c)
}

/// The limbs back below 2^8. The carry out of the last limb counts multiples of `2^32`,
/// which is `5` modulo `P`: it is folded into the first limb, until there is none.
pub fn carry(t: [u64; 4]) -> [u64; 4] {
    let (mut t, mut c) = carry_pass(t);
    while c > 0 {
        t[0] += 5 * c;
        let (t1, c1) = carry_pass(t);
        t = t1;
        c = c1;
    }
    t
}

/// The product of two residues: the columns of the schoolbook product of the limbs, those
/// of weight `2^32` and above folded down (`2^32 = 5 (mod P)`), then the carries
pub fn mul_limbs(a: &[u64; 4], b: &[u64; 4]) -> [u64; 4] {
    let mut t = [0u64; 4];
    for i in 0..4 {
        for j in 0..4 {
            let p = a[i] * b[j];
            if i + j < 4 {
                t[i + j] += p;
            } else {
                t[i + j - 4] += 5 * p;
            }
        }
    }
    carry(t)
}

/// `base^exp mod P` by square-and-multiply
pub fn pow_limbs(base: &[u64; 4], mut exp: u64) -> [u64; 4] {
    let mut result = [1, 0, 0, 0];
    let mut b = *base;
    while exp > 0 {
        if exp & 1 == 1 {
            result = mul_limbs(&result, &b);
        }
        b = mul_limbs(&b, &b);
        exp >>= 1;
    }
    result
}

/// The product of two residues modulo `P`
pub fn mul_mod(a: u64, b: u64) -> u64 {
    of_limbs(&mul_limbs(&to_limbs(a % P), &to_limbs(b % P))) % P
}

/// `base^exp mod P`
pub fn pow_mod(base: u64, exp: u64) -> u64 {
    of_limbs(&pow_limbs(&to_limbs(base % P), exp)) % P
}

/// The inverse of a non-zero residue: `a^(P-2) mod P`
pub fn inv_mod(a: u64) -> u64 {
    pow_mod(a, P - 2)
}

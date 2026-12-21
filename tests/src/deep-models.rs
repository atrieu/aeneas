//@ [!lean] skip
//@ [lean] aeneas-args=-deep
//! The deep terms of calls to functions with trait clauses at trait instances: the printer
//! emits them through `deep_unfold%` (`Aeneas/Deep/Model.lean`), which unfolds the Lean
//! definition of the function at the instances to calls of the closed world (a default
//! method, a generic function calling the methods of its clause), and falls back to a
//! shallow leaf otherwise.
//!
//! A function without a body and with trait clauses is not a function of the closed world
//! (its clauses are not described); its calls at closed trait instances are: there is one
//! function of the closed world per instance, called there.
#![feature(register_tool)]
#![register_tool(verify)]

pub trait Bump: Sized {
    // Required method
    fn bump(self) -> Self;

    // Provided method: unfolded at an instance to two calls of `bump`
    fn twice(self) -> Self {
        self.bump().bump()
    }
}

impl Bump for u32 {
    fn bump(self) -> u32 {
        self + 1
    }
}

/// A generic function: unfolded at an instance to calls of the methods of the instance
pub fn both<T: Bump + Copy>(x: T) -> (T, T) {
    (x.twice(), x.bump())
}

/// `both` at `u32`: three calls of `bump` at `u32`
pub fn use_both(x: u32) -> (u32, u32) {
    both(x)
}

/// The provided method at `u32`
pub fn use_twice(x: u32) -> u32 {
    x.twice()
}

/// A generic function whose body is not made of calls only: its call is the call of its
/// instance at `u32`, a function of the closed world whose body is the body of `bump_if` at
/// `u32`
pub fn bump_if<T: Bump>(b: bool, x: T) -> T {
    if b {
        x.bump()
    } else {
        x
    }
}

pub fn use_bump_if(x: u32) -> u32 {
    bump_if(true, x)
}

/// A function without a body, with a trait clause
#[verify::opaque]
pub fn mystery<T: Bump>(x: T, n: u8) -> T {
    if n == 0 {
        x
    } else {
        x.bump()
    }
}

/// `mystery` at `u32`: a call of the function of the closed world for this instance
pub fn use_mystery(x: u32) -> u32 {
    mystery(x, 3)
}

/// The same instance, called a second time: the same function
pub fn use_mystery_twice(x: u32) -> u32 {
    mystery(mystery(x, 1), 2)
}

/// `core::array::from_fn` at a closure: a builtin which takes a closure, whose Lean model fills
/// the array in a state monad (it does not unfold to calls); its call is the function of the
/// closed world for this instance, which a model can define
pub fn fill(a: [u32; 4]) -> [u32; 4] {
    core::array::from_fn(|i| a[i] + 1)
}

/// A type without a definition (as the type of another crate): its variants, its eliminator
/// and its instances are read from its Lean model when the generated file is elaborated.
/// Here the model is an axiom, and the type is opaque.
#[verify::opaque]
pub struct Sealed<T> {
    value: T,
    flag: u8,
}

pub fn pass_sealed<T>(s: Sealed<T>) -> Sealed<T> {
    s
}

/// `&s[i..j]` on a slice: the primitive `sliceIndexRange`, a view of the slice's elements
pub fn sub_first(s: &[u32], i: usize, j: usize) -> u32 {
    let t = &s[i..j];
    t[0]
}

/// `&b[2..6]` on an array (the primitive on the array viewed as a slice), copied into an
/// array by `copy_from_slice`: the model, the source when the lengths are equal
pub fn middle_bytes(b: &[u8; 8]) -> [u8; 4] {
    let mut r = [0u8; 4];
    r.copy_from_slice(&b[2..6]);
    r
}

/// `&b[..]` on an array: the array viewed as a slice
pub fn first_byte(b: &[u8; 4]) -> u8 {
    let s = &b[..];
    s[0]
}

/// A trait with a method which takes the receiver by reference
pub trait Pick: Sized {
    fn zero() -> Self;
    fn pick(&self, other: &Self, c: bool) -> Self;
}

impl Pick for u32 {
    fn zero() -> u32 {
        0
    }
    fn pick(&self, other: &u32, c: bool) -> u32 {
        if c {
            *other
        } else {
            *self
        }
    }
}

/// A blanket implementation: `Twice` for every `Pick`
pub trait Twice: Sized {
    fn pick_twice(&self, other: &Self, c: bool) -> Self;
}

impl<T: Pick> Twice for T {
    fn pick_twice(&self, other: &T, c: bool) -> T {
        self.pick(other, c).pick(other, c)
    }
}

/// A generic function with a loop (the `select` of the lookup tables of dalek): its instance
/// at `u32`, with the instances of its loop and of the body of its loop
pub fn select_at<T: Pick>(table: &[T; 4], i: usize) -> T {
    let mut t = T::zero();
    for j in 0..4 {
        t = t.pick_twice(&table[j], j == i);
    }
    t
}

pub fn use_select_at(table: &[u32; 4], i: usize) -> u32 {
    select_at(table, i)
}

/// `Range<u32>::next`: the primitive at `u32`
pub fn count_u32(n: u32) -> u32 {
    let mut c = 0;
    for _ in 0..n {
        c += 1;
    }
    c
}

/// `Ord::cmp` on `i16`: the primitive at `i16`
pub fn cmp_i16(a: i16, b: i16) -> core::cmp::Ordering {
    a.cmp(&b)
}

/// `Ord::min` on `usize`: its Lean model, `if b < a then b else a`
pub fn min_usize(a: usize, b: usize) -> usize {
    a.min(b)
}

/// `&mut a[i..j]` on an array: the mutable sub-slice, a borrow whose backward function writes
/// the slice back at the start of the range
pub fn set_middle(a: &mut [u32; 4], x: u32) {
    let s = &mut a[1..3];
    s[0] = x;
}

/// `div_ceil` on `usize`, and a match on the value of a scalar: the primitive `divCeil`, the
/// node `matchVal`
pub fn digits_count(w: usize) -> usize {
    match w {
        8 => 256usize.div_ceil(w) + 1,
        _ => 256usize.div_ceil(w),
    }
}

/// `to_le_bytes` and `from_le_bytes` on `u32`
pub fn le_roundtrip(x: u32) -> u32 {
    u32::from_le_bytes(x.to_le_bytes())
}

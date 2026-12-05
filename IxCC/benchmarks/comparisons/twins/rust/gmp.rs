//! Minimal zero-dependency GMP `mpz_t` FFI bindings for the K5 Rust twins.
//!
//! Links against system/Nix `libgmp` (`#[link(name = "gmp")]`), matching the
//! exact `mpz_*` operations used by the C + GMP twins.

#![allow(dead_code)]

use std::ffi::{c_int, c_ulong};
use std::ptr;

#[repr(C)]
pub struct Mpz {
    mp_alloc: c_int,
    mp_size: c_int,
    mp_d: *mut c_ulong,
}

#[link(name = "gmp")]
unsafe extern "C" {
    pub fn __gmpz_init(x: *mut Mpz);
    pub fn __gmpz_clear(x: *mut Mpz);
    pub fn __gmpz_set(rop: *mut Mpz, op: *const Mpz);
    pub fn __gmpz_set_ui(rop: *mut Mpz, op: c_ulong);
    pub fn __gmpz_add(rop: *mut Mpz, op1: *const Mpz, op2: *const Mpz);
    pub fn __gmpz_add_ui(rop: *mut Mpz, op1: *const Mpz, op2: c_ulong);
    pub fn __gmpz_sub(rop: *mut Mpz, op1: *const Mpz, op2: *const Mpz);
    pub fn __gmpz_mul(rop: *mut Mpz, op1: *const Mpz, op2: *const Mpz);
    pub fn __gmpz_mul_ui(rop: *mut Mpz, op1: *const Mpz, op2: c_ulong);
    pub fn __gmpz_mul_2exp(rop: *mut Mpz, op1: *const Mpz, op2: c_ulong);
    pub fn __gmpz_addmul_ui(rop: *mut Mpz, op1: *const Mpz, op2: c_ulong);
    pub fn __gmpz_submul_ui(rop: *mut Mpz, op1: *const Mpz, op2: c_ulong);
    pub fn __gmpz_tdiv_q(q: *mut Mpz, n: *const Mpz, d: *const Mpz);
    pub fn __gmpz_tdiv_r(r: *mut Mpz, n: *const Mpz, d: *const Mpz);
    pub fn __gmpz_tdiv_q_2exp(q: *mut Mpz, n: *const Mpz, b: c_ulong);
    pub fn __gmpz_tdiv_r_2exp(r: *mut Mpz, n: *const Mpz, b: c_ulong);
    pub fn __gmpz_fdiv_q_2exp(q: *mut Mpz, n: *const Mpz, b: c_ulong);
    pub fn __gmpz_fdiv_ui(n: *const Mpz, d: c_ulong) -> c_ulong;
    pub fn __gmpz_xor(rop: *mut Mpz, op1: *const Mpz, op2: *const Mpz);
    pub fn __gmpz_setbit(rop: *mut Mpz, bit_index: c_ulong);
    pub fn __gmpz_gcd(rop: *mut Mpz, op1: *const Mpz, op2: *const Mpz);
    pub fn __gmpz_cmp(op1: *const Mpz, op2: *const Mpz) -> c_int;
    pub fn __gmpz_sizeinbase(op: *const Mpz, base: c_int) -> usize;
    pub fn __gmpz_get_ui(op: *const Mpz) -> c_ulong;
}

impl Mpz {
    #[inline]
    pub fn new() -> Self {
        let mut z = Mpz {
            mp_alloc: 0,
            mp_size: 0,
            mp_d: ptr::null_mut(),
        };
        unsafe { __gmpz_init(&mut z) };
        z
    }

    #[inline]
    pub fn from_ui(v: u64) -> Self {
        let mut z = Self::new();
        z.set_ui(v);
        z
    }

    #[inline]
    pub fn sgn(&self) -> i32 {
        self.mp_size.signum()
    }

    #[inline]
    pub fn set(&mut self, op: &Mpz) {
        unsafe { __gmpz_set(self, op) };
    }

    #[inline]
    pub fn set_ui(&mut self, op: u64) {
        unsafe { __gmpz_set_ui(self, op as c_ulong) };
    }

    #[inline]
    pub fn get_ui(&self) -> u64 {
        unsafe { __gmpz_get_ui(self) as u64 }
    }

    #[inline]
    pub fn sizeinbase(&self, base: i32) -> usize {
        unsafe { __gmpz_sizeinbase(self, base as c_int) }
    }

    #[inline]
    pub fn fdiv_ui(&self, d: u64) -> u64 {
        unsafe { __gmpz_fdiv_ui(self, d as c_ulong) as u64 }
    }

    #[inline]
    pub fn cmp(&self, other: &Mpz) -> i32 {
        unsafe { __gmpz_cmp(self, other) }
    }

    #[inline]
    pub fn add(&mut self, a: &Mpz, b: &Mpz) {
        unsafe { __gmpz_add(self, a, b) };
    }

    #[inline]
    pub fn add_assign(&mut self, other: &Mpz) {
        let p: *mut Mpz = self;
        unsafe { __gmpz_add(p, p, other) };
    }

    #[inline]
    pub fn add_ui_assign(&mut self, op: u64) {
        let p: *mut Mpz = self;
        unsafe { __gmpz_add_ui(p, p, op as c_ulong) };
    }

    #[inline]
    pub fn sub_assign(&mut self, other: &Mpz) {
        let p: *mut Mpz = self;
        unsafe { __gmpz_sub(p, p, other) };
    }

    #[inline]
    pub fn mul(&mut self, a: &Mpz, b: &Mpz) {
        unsafe { __gmpz_mul(self, a, b) };
    }

    #[inline]
    pub fn mul_assign(&mut self, other: &Mpz) {
        let p: *mut Mpz = self;
        unsafe { __gmpz_mul(p, p, other) };
    }

    #[inline]
    pub fn mul_ui(&mut self, a: &Mpz, op: u64) {
        unsafe { __gmpz_mul_ui(self, a, op as c_ulong) };
    }

    #[inline]
    pub fn mul_ui_assign(&mut self, op: u64) {
        let p: *mut Mpz = self;
        unsafe { __gmpz_mul_ui(p, p, op as c_ulong) };
    }

    #[inline]
    pub fn mul_2exp(&mut self, a: &Mpz, bits: u64) {
        unsafe { __gmpz_mul_2exp(self, a, bits as c_ulong) };
    }

    #[inline]
    pub fn mul_2exp_assign(&mut self, bits: u64) {
        let p: *mut Mpz = self;
        unsafe { __gmpz_mul_2exp(p, p, bits as c_ulong) };
    }

    #[inline]
    pub fn addmul_ui(&mut self, a: &Mpz, op: u64) {
        unsafe { __gmpz_addmul_ui(self, a, op as c_ulong) };
    }

    #[inline]
    pub fn submul_ui(&mut self, a: &Mpz, op: u64) {
        unsafe { __gmpz_submul_ui(self, a, op as c_ulong) };
    }

    #[inline]
    pub fn tdiv_q(&mut self, n: &Mpz, d: &Mpz) {
        unsafe { __gmpz_tdiv_q(self, n, d) };
    }

    #[inline]
    pub fn tdiv_r(&mut self, n: &Mpz, d: &Mpz) {
        unsafe { __gmpz_tdiv_r(self, n, d) };
    }

    #[inline]
    pub fn tdiv_q_2exp(&mut self, n: &Mpz, bits: u64) {
        unsafe { __gmpz_tdiv_q_2exp(self, n, bits as c_ulong) };
    }

    #[inline]
    pub fn tdiv_r_2exp(&mut self, n: &Mpz, bits: u64) {
        unsafe { __gmpz_tdiv_r_2exp(self, n, bits as c_ulong) };
    }

    #[inline]
    pub fn tdiv_r_2exp_assign(&mut self, bits: u64) {
        let p: *mut Mpz = self;
        unsafe { __gmpz_tdiv_r_2exp(p, p, bits as c_ulong) };
    }

    #[inline]
    pub fn fdiv_q_2exp(&mut self, n: &Mpz, bits: u64) {
        unsafe { __gmpz_fdiv_q_2exp(self, n, bits as c_ulong) };
    }

    #[inline]
    pub fn xor(&mut self, a: &Mpz, b: &Mpz) {
        unsafe { __gmpz_xor(self, a, b) };
    }

    #[inline]
    pub fn setbit(&mut self, bit: u64) {
        unsafe { __gmpz_setbit(self, bit as c_ulong) };
    }

    #[inline]
    pub fn gcd(&mut self, a: &Mpz, b: &Mpz) {
        unsafe { __gmpz_gcd(self, a, b) };
    }
}

impl Drop for Mpz {
    #[inline]
    fn drop(&mut self) {
        unsafe { __gmpz_clear(self) };
    }
}

pub fn bignum_digest(v: &Mpz) -> u64 {
    if v.sgn() == 0 {
        return 0;
    }
    let bl = v.sizeinbase(2) as u64;
    let top = if bl > 32 {
        let mut tmp = Mpz::new();
        tmp.fdiv_q_2exp(v, bl - 32);
        tmp.get_ui()
    } else {
        v.get_ui()
    };
    let rem = v.fdiv_ui(1_000_000_007);
    bl * 1_000_000_007 + ((rem * 31 + top) % 1_000_000_007)
}

#[inline]
fn lcg(s: u64) -> u64 {
    (s.wrapping_mul(1_103_515_245).wrapping_add(12_345)) & 0x7fff_ffff
}

#[inline]
fn mk_limb(seed: u64) -> u64 {
    let s1 = lcg(seed & 0x7fff_ffff);
    let s2 = lcg(s1);
    let hi31 = (s1 & 0x3fff_ffff) + 0x4000_0000;
    let lo31 = s2 | 1;
    (hi31 << 31) + lo31
}

pub fn mk_big(seed: u64, limbs: u64, out: &mut Mpz) {
    if limbs <= 1 {
        out.set_ui(mk_limb(seed));
        return;
    }
    let half = limbs / 2;
    let mut lo = Mpz::new();
    let mut hi = Mpz::new();
    mk_big(seed, half, &mut lo);
    mk_big(
        seed.wrapping_add(half.wrapping_mul(2_654_435_761)) & 0x7fff_ffff,
        limbs - half,
        &mut hi,
    );
    hi.mul_2exp_assign(half * 64);
    out.add(&hi, &lo);
}

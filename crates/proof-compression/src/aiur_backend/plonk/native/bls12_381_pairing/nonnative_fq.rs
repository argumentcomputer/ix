//! 5×80-bit (`4×80 + 64`) non-native BLS12-381 `Fq` arithmetic, 9-point Toom-5
//! polynomial multiplication with CRT (`mod 2^560` + `mod r`), fused
//! `Fp2`/`Fp6`/`Fp12` tower arithmetic, affine `G1` validation with Bowe
//! `[x^2]P = -ψ(P)` prime-order subgroup check, and hardcoded-line merged
//! final-exponentiation 2-pairing verification over BLS12-381 `Fr` PLONK-SCS.

use super::blake3_gadget::{Bit, ByteBits};
use super::builder::{PlonkScsBuilder, Wire};
use ark_bls12_381::{
  Config as BlsConfig, Fq, Fq2, Fq6, Fq12, Fr, G1Affine, G1Projective, G2Affine,
};
use ark_ec::{
  AffineRepr, CurveGroup,
  bls12::{Bls12Config, G2Prepared},
};
use ark_ff::{
  AdditiveGroup, BigInteger, BitIteratorBE, Field, One, PrimeField, Zero,
};
use num_bigint::{BigInt as SignedBigInt, BigUint, Sign};
use std::sync::OnceLock;

/// `|x|` for BLS12-381 (`x = -0xd201000000010000`).
pub const BLS_X_ABS: u64 = 0xd201_0000_0001_0000;

/// Bits per low limb (`5 × 16 = 80`).
const LIMB_BITS: usize = 80;
/// Number of `Fq` limbs (`4 × 80 + 64 = 384 >= 381`).
const NUM_LIMBS: usize = 5;

/// Exact 381-bit BLS12-381 `Fq` modulus `q` as [`BigUint`].
pub fn fq_mod_biguint() -> &'static BigUint {
  static Q: OnceLock<BigUint> = OnceLock::new();
  Q.get_or_init(|| BigUint::from_bytes_le(&Fq::MODULUS.to_bytes_le()))
}

/// Signed [`SignedBigInt`] of `Fq::MODULUS`.
fn fq_mod_signed() -> &'static SignedBigInt {
  static Q: OnceLock<SignedBigInt> = OnceLock::new();
  Q.get_or_init(|| SignedBigInt::from(fq_mod_biguint().clone()))
}

/// `Fq::MODULUS` as 5 little-endian 80-bit limbs in `Fr` and `u128`.
fn fq_mod_limbs_u128() -> &'static [u128; NUM_LIMBS] {
  static P: OnceLock<[u128; NUM_LIMBS]> = OnceLock::new();
  P.get_or_init(|| biguint_to_limbs5(fq_mod_biguint()))
}

fn fq_mod_limbs_fr() -> &'static [Fr; NUM_LIMBS] {
  static P: OnceLock<[Fr; NUM_LIMBS]> = OnceLock::new();
  P.get_or_init(|| fq_mod_limbs_u128().map(Fr::from))
}

/// `Fq::MODULUS mod Fr::MODULUS` in `Fr`.
fn fq_mod_in_fr() -> Fr {
  static P: OnceLock<Fr> = OnceLock::new();
  *P.get_or_init(|| Fr::from_le_bytes_mod_order(&Fq::MODULUS.to_bytes_le()))
}

/// `Fr::MODULUS` as [`BigUint`].
fn fr_mod_biguint() -> &'static BigUint {
  static R: OnceLock<BigUint> = OnceLock::new();
  R.get_or_init(|| BigUint::from_bytes_le(&Fr::MODULUS.to_bytes_le()))
}

/// `Fr::MODULUS / 2` as [`BigUint`].
fn fr_half_biguint() -> &'static BigUint {
  static H: OnceLock<BigUint> = OnceLock::new();
  H.get_or_init(|| fr_mod_biguint() >> 1)
}

/// `[1, 2^80, 2^160, 2^240, 2^320]` in BLS12-381 `Fr`.
fn limb_weights_fr() -> [Fr; NUM_LIMBS] {
  let w1 = Fr::from(1u128 << LIMB_BITS);
  let w2 = w1 * w1;
  let w3 = w2 * w1;
  let w4 = w3 * w1;
  [Fr::ONE, w1, w2, w3, w4]
}

fn fr_two_80() -> Fr {
  Fr::from(1u128 << LIMB_BITS)
}

fn fr_two_160() -> Fr {
  let w = fr_two_80();
  w * w
}

/// Convert `BigUint < 2^400` into 5 little-endian 80-bit `u128` limbs.
fn biguint_to_limbs5(v: &BigUint) -> [u128; NUM_LIMBS] {
  let mask = (BigUint::from(1u8) << LIMB_BITS) - 1u8;
  core::array::from_fn(|i| {
    let slice = (v >> (LIMB_BITS * i)) & &mask;
    let digits = slice.to_u64_digits();
    let lo = u128::from(digits.first().copied().unwrap_or(0));
    let hi = u128::from(digits.get(1).copied().unwrap_or(0));
    debug_assert!(digits.len() <= 2);
    lo | (hi << 64)
  })
}

/// Convert a canonical `Fq` into 5 little-endian 80-bit limbs (`limbs[4] < 2^61`).
pub fn fq_to_limbs5(v: Fq) -> [u128; NUM_LIMBS] {
  let big = BigUint::from_bytes_le(&v.into_bigint().to_bytes_le());
  biguint_to_limbs5(&big)
}

/// Recover the unique signed integer in `(-r/2, r/2]` represented by `x ∈ Fr`.
fn fr_to_signed_bigint(x: Fr) -> SignedBigInt {
  let v = BigUint::from_bytes_le(&x.into_bigint().to_bytes_le());
  if &v <= fr_half_biguint() {
    SignedBigInt::from(v)
  } else {
    -SignedBigInt::from(fr_mod_biguint() - v)
  }
}

/// Convert an `Fr` element known to be `< 2^128` into `u128`.
fn fr_to_u128(x: Fr) -> u128 {
  let limbs = x.into_bigint().0;
  debug_assert_eq!(limbs[2], 0);
  debug_assert_eq!(limbs[3], 0);
  u128::from(limbs[0]) | (u128::from(limbs[1]) << 64)
}

/// Exact BLS12-381 G1 endomorphism cube root `β ∈ Fq` satisfying
/// `[x^2]P = (β * P.x, -P.y)` for every prime-order `P ∈ G1`.
fn bls_g1_endo_beta() -> Fq {
  static BETA: OnceLock<Fq> = OnceLock::new();
  *BETA.get_or_init(|| {
    // Matches `PairingPure.bls12381PairingParams.g1EndoBeta` bit-for-bit.
    let beta_big = BigUint::parse_bytes(
      b"793479390729215512621379701633421447060886740281060493010456487427281649075476305620758731620350",
      10,
    )
    .expect("valid decimal");
    let beta = Fq::from_le_bytes_mod_order(&beta_big.to_bytes_le());
    assert_eq!(beta * beta + beta + Fq::ONE, Fq::ZERO);
    // Cross-check `[x^2] G1 == (beta * G1.x, -G1.y)` against arkworks!
    let g1 = G1Affine::generator();
    let x_fr = Fr::from(BLS_X_ABS);
    let x2_g1 = (G1Projective::from(g1) * (x_fr * x_fr)).into_affine();
    assert_eq!(x2_g1.x, beta * g1.x);
    assert_eq!(x2_g1.y, -g1.y);
    beta
  })
}

/// Exact BLS12-381 `Fp12` Frobenius-1 constants `(c0_c1, c0_c2, c1_c0, c1_c1, c1_c2)`
/// such that for `d = (d00, d01, d02; d10, d11, d12)`:
/// `frob1(d) = (conj(d00), conj(d01)*c0_c1, conj(d02)*c0_c2; conj(d10)*c1_c0, conj(d11)*c1_c1, conj(d12)*c1_c2)`.
fn bls_frob1_constants() -> &'static [Fq2; 5] {
  static FROB: OnceLock<[Fq2; 5]> = OnceLock::new();
  FROB.get_or_init(|| {
    let unit = |idx: usize| -> Fq12 {
      let mut arr = [Fq2::ZERO; 6];
      arr[idx] = Fq2::ONE;
      let mut v = Fq12::new(
        Fq6::new(arr[0], arr[1], arr[2]),
        Fq6::new(arr[3], arr[4], arr[5]),
      );
      v.frobenius_map_in_place(1);
      v
    };
    [unit(1).c0.c1, unit(2).c0.c2, unit(3).c1.c0, unit(4).c1.c1, unit(5).c1.c2]
  })
}

/// Canonical 381 little-endian bits of `Fq::MODULUS - 1`.
fn fq_modulus_minus_one_bits_le() -> [bool; 381] {
  let q_m1 = fq_mod_biguint() - 1u8;
  let bytes = q_m1.to_bytes_le();
  core::array::from_fn(|i| {
    let b = bytes.get(i / 8).copied().unwrap_or(0);
    ((b >> (i % 8)) & 1) == 1
  })
}

/// Invert a small `N×N` matrix over `Fr` via Gauss-Jordan elimination (for Toom-5).
fn invert_matrix_fr<const N: usize>(mat: [[Fr; N]; N]) -> [[Fr; N]; N] {
  let mut a = mat;
  let mut inv = [[Fr::ZERO; N]; N];
  for (i, row) in inv.iter_mut().enumerate() {
    row[i] = Fr::ONE;
  }
  for col in 0..N {
    let pivot =
      (col..N).find(|&r| !a[r][col].is_zero()).expect("singular Toom matrix");
    if pivot != col {
      a.swap(col, pivot);
      inv.swap(col, pivot);
    }
    let inv_p = a[col][col].inverse().expect("nonzero pivot");
    for j in 0..N {
      a[col][j] *= inv_p;
      inv[col][j] *= inv_p;
    }
    for r in 0..N {
      if r == col {
        continue;
      }
      let factor = a[r][col];
      if factor.is_zero() {
        continue;
      }
      for j in 0..N {
        let av = a[col][j] * factor;
        let iv = inv[col][j] * factor;
        a[r][j] -= av;
        inv[r][j] -= iv;
      }
    }
  }
  inv
}

/// Precomputed Toom-5 even (3×3) and odd (4×4) interpolation inverse matrices.
struct Toom5Inv {
  /// Maps `[s1, s2, s3]` -> `[c2, c4, c6]`.
  even: [[Fr; 3]; 3],
  /// Maps `[d1, d2, d3, d4]` -> `[c1, c3, c5, c7]`.
  odd: [[Fr; 4]; 4],
}

fn toom5_inv() -> &'static Toom5Inv {
  static INV: OnceLock<Toom5Inv> = OnceLock::new();
  INV.get_or_init(|| {
    // Even rows for x ∈ {1, 2, 3}: [x^2, x^4, x^6]
    let even_v = [
      [Fr::from(1u64), Fr::from(1u64), Fr::from(1u64)],
      [Fr::from(4u64), Fr::from(16u64), Fr::from(64u64)],
      [Fr::from(9u64), Fr::from(81u64), Fr::from(729u64)],
    ];
    let even = invert_matrix_fr(even_v);

    // Odd rows for x ∈ {1, 2, 3, 4} (after dividing by x): [1, x^2, x^4, x^6]
    let odd_v = [
      [Fr::from(1u64), Fr::from(1u64), Fr::from(1u64), Fr::from(1u64)],
      [Fr::from(1u64), Fr::from(4u64), Fr::from(16u64), Fr::from(64u64)],
      [Fr::from(1u64), Fr::from(9u64), Fr::from(81u64), Fr::from(729u64)],
      [Fr::from(1u64), Fr::from(16u64), Fr::from(256u64), Fr::from(4096u64)],
    ];
    let odd = invert_matrix_fr(odd_v);
    Toom5Inv { even, odd }
  })
}

// ---------------------------------------------------------------------------
// Section 1: 5×80-Bit Non-Native BLS12-381 `FqVar` + Toom-5 + CRT Reduction
// ---------------------------------------------------------------------------

/// Non-native 381-bit BLS12-381 base field variable in 5 limbs:
/// `limbs[0..4] < 2^80`, `limbs[4] < 2^64` (so `0 <= int(x) < 2^384`),
/// plus cached `mod_r = Σ limbs[i] * 2^{80*i} (mod r)`.
#[derive(Clone, Copy, Debug)]
pub struct FqVar {
  pub limbs: [Wire; NUM_LIMBS],
  pub mod_r: Wire,
}

/// 9-point Toom-5 evaluation of a 5-limb polynomial `A(X)` at
/// `{0, 1, -1, 2, -2, 3, -3, 4, ∞}`.
#[derive(Clone, Copy, Debug)]
pub struct Toom5Eval {
  pub evals: [Wire; 9],
}

/// Pack `k` little-endian 16-bit LogUp chunks (`k <= 6`) into one `Fr` wire.
fn pack_u16_chunks(cs: &mut PlonkScsBuilder, chunks: &[Wire]) -> Wire {
  let mut terms = Vec::with_capacity(chunks.len());
  let mut shift = Fr::ONE;
  let step = Fr::from(1u64 << 16);
  for &c in chunks {
    terms.push((c, shift));
    shift *= step;
  }
  cs.lin_comb(&terms, Fr::ZERO)
}

/// Allocate an unsigned `80`-bit limb (`5 × u16` LogUp chunks).
fn alloc_u80_limb(cs: &mut PlonkScsBuilder, val: Option<u128>) -> Wire {
  let v = val.unwrap_or(0);
  let chunks: [Wire; 5] = core::array::from_fn(|i| {
    cs.alloc_u16(|| ((v >> (16 * i)) & 0xffff) as u16)
  });
  pack_u16_chunks(cs, &chunks)
}

/// Allocate an unsigned `64`-bit limb (`4 × u16` LogUp chunks).
fn alloc_u64_limb(cs: &mut PlonkScsBuilder, val: Option<u128>) -> Wire {
  let v = val.unwrap_or(0);
  let chunks: [Wire; 4] = core::array::from_fn(|i| {
    cs.alloc_u16(|| ((v >> (16 * i)) & 0xffff) as u16)
  });
  pack_u16_chunks(cs, &chunks)
}

/// Allocate a signed carry `c` strictly bounded to `c ∈ [-2^87, 2^87)` via
/// biased `c_biased = c + 2^87 ∈ [0, 2^88)` (`5 × u16 + 1 × u8` LogUp chunks).
///
/// Every honest witness across the entire BLS12-381 pairing circuit satisfies
/// `|c_0|, |c_1|, |c_2| < 92 * 2^80 < 2^{86.53} < 2^87` and
/// `|c_3| < 24 * 2^80 < 2^{84.6} < 2^87`, while giving `> 6` bits of margin
/// below `r/2 ≈ 2^{253.85}` on every paired carry check (`< 2^{247.8}`).
fn alloc_signed_carry_88(
  cs: &mut PlonkScsBuilder,
  val: Option<&SignedBigInt>,
) -> Wire {
  let biased_opt = val.map(|c| {
    let bias = SignedBigInt::from(1u128 << 87);
    let shifted = c + &bias;
    let limit = SignedBigInt::from(1u128 << 88);
    if shifted.sign() == Sign::Minus || shifted >= limit {
      cs.record_error(format!("CRT 88-bit carry out of range: {c}"));
      0u128
    } else {
      let digits = shifted.magnitude().to_u64_digits();
      let lo = u128::from(digits.first().copied().unwrap_or(0));
      let hi = u128::from(digits.get(1).copied().unwrap_or(0));
      lo | (hi << 64)
    }
  });
  let b = biased_opt.unwrap_or(0);
  let c0 = cs.alloc_u16(|| (b & 0xffff) as u16);
  let c1 = cs.alloc_u16(|| ((b >> 16) & 0xffff) as u16);
  let c2 = cs.alloc_u16(|| ((b >> 32) & 0xffff) as u16);
  let c3 = cs.alloc_u16(|| ((b >> 48) & 0xffff) as u16);
  let c4 = cs.alloc_u16(|| ((b >> 64) & 0xffff) as u16);
  let c5 = cs.alloc_u8(|| ((b >> 80) & 0xff) as u8);

  let step = Fr::from(1u64 << 16);
  let mut p = Fr::ONE;
  let mut terms = Vec::with_capacity(6);
  for w in [c0, c1, c2, c3, c4, c5] {
    terms.push((w, p));
    p *= step;
  }
  let neg_bias = -Fr::from(1u128 << 87);
  cs.lin_comb(&terms, neg_bias)
}

impl FqVar {
  /// Constant `FqVar` from a compile-time `Fq` value.
  pub fn constant(cs: &mut PlonkScsBuilder, val: Fq) -> Self {
    let raw = fq_to_limbs5(val);
    let limbs = raw.map(|l| cs.constant(Fr::from(l)));
    let mod_r = Self::compute_mod_r(cs, &limbs);
    Self { limbs, mod_r }
  }

  pub fn zero(cs: &PlonkScsBuilder) -> Self {
    Self { limbs: [cs.zero(); NUM_LIMBS], mod_r: cs.zero() }
  }

  pub fn one(cs: &PlonkScsBuilder) -> Self {
    let z = cs.zero();
    let o = cs.one();
    Self { limbs: [o, z, z, z, z], mod_r: o }
  }

  fn compute_mod_r(
    cs: &mut PlonkScsBuilder,
    limbs: &[Wire; NUM_LIMBS],
  ) -> Wire {
    let w = limb_weights_fr();
    cs.lin_comb(
      &[
        (limbs[0], w[0]),
        (limbs[1], w[1]),
        (limbs[2], w[2]),
        (limbs[3], w[3]),
        (limbs[4], w[4]),
      ],
      Fr::ZERO,
    )
  }

  /// Allocate a range-checked `FqVar` (`limbs[0..4] < 2^80`, `limbs[4] < 2^64`)
  /// using 24 `u16` LogUp chunks.
  pub fn alloc_range_checked(
    cs: &mut PlonkScsBuilder,
    val: Option<Fq>,
  ) -> Self {
    let raw = val.map(fq_to_limbs5);
    let limbs = [
      alloc_u80_limb(cs, raw.map(|r| r[0])),
      alloc_u80_limb(cs, raw.map(|r| r[1])),
      alloc_u80_limb(cs, raw.map(|r| r[2])),
      alloc_u80_limb(cs, raw.map(|r| r[3])),
      alloc_u64_limb(cs, raw.map(|r| r[4])),
    ];
    let mod_r = Self::compute_mod_r(cs, &limbs);
    Self { limbs, mod_r }
  }

  /// Allocate a strictly canonical `< q` `FqVar` via 381-bit decomposition,
  /// returning `(fq_var, fq7_le_bytes_49)` where `fq7_le_bytes_49` matches
  /// `PairingPure.fq7ToLeBytes` (7 × 55-bit limbs, 7 bytes each = 49 bytes)
  /// bit-for-bit!
  pub fn alloc_canonical_with_fq7_bytes(
    cs: &mut PlonkScsBuilder,
    val: Option<Fq>,
  ) -> (Self, [ByteBits; 49]) {
    let val_bytes_opt = val.map(|v| v.into_bigint().to_bytes_le());
    let mut bits = Vec::with_capacity(381);
    for i in 0..381 {
      let b = cs.alloc_bool(|| {
        let bytes = val_bytes_opt.as_ref().unwrap();
        let byte = bytes.get(i / 8).copied().unwrap_or(0);
        ((byte >> (i % 8)) & 1) == 1
      });
      bits.push(b);
    }

    // Strict `x <= q - 1` bit comparison from MSB (380) down to LSB (0).
    let qm1_bits = fq_modulus_minus_one_bits_le();
    let mut eq = cs.one();
    for i in (0..381).rev() {
      if qm1_bits[i] {
        eq = cs.mul(eq, bits[i]);
      } else {
        cs.enforce_mul(eq, bits[i], cs.zero(), "fq canonical < q");
      }
    }

    // Pack the 381 bits into our 5×80-bit limbs (80, 80, 80, 80, 61 bits).
    let limbs = [
      cs.pack_bits_le(&bits[0..80]),
      cs.pack_bits_le(&bits[80..160]),
      cs.pack_bits_le(&bits[160..240]),
      cs.pack_bits_le(&bits[240..320]),
      cs.pack_bits_le(&bits[320..381]),
    ];
    let mod_r = Self::compute_mod_r(cs, &limbs);

    // Extract exact 49 bytes of `PairingPure.fq7ToLeBytes`:
    // 7 limbs of 55 bits, each padded to 56 bits (7 little-endian bytes).
    let fq7_bytes: [ByteBits; 49] = core::array::from_fn(|byte_idx| {
      let limb_idx = byte_idx / 7;
      let bit_in_limb = (byte_idx % 7) * 8;
      let bits_le: [Bit; 8] = core::array::from_fn(|b| {
        let pos_in_limb = bit_in_limb + b;
        if pos_in_limb >= 55 {
          Bit::Const(false)
        } else {
          let global_bit = limb_idx * 55 + pos_in_limb;
          if global_bit < 381 {
            Bit::Var(bits[global_bit])
          } else {
            Bit::Const(false)
          }
        }
      });
      ByteBits { bits_le }
    });

    (Self { limbs, mod_r }, fq7_bytes)
  }

  /// Allocate a strictly canonical `< q` `FqVar` via 381-bit decomposition.
  pub fn alloc_canonical(cs: &mut PlonkScsBuilder, val: Option<Fq>) -> Self {
    Self::alloc_canonical_with_fq7_bytes(cs, val).0
  }

  /// Exact unreduced integer value `0 <= int(x) < 2^384` in witness mode.
  pub fn host_int(&self, cs: &PlonkScsBuilder) -> Option<SignedBigInt> {
    if !cs.has_witness() {
      return None;
    }
    let mut acc = BigUint::from(0u8);
    for (i, &w) in self.limbs.iter().enumerate() {
      let limb = fr_to_u128(cs.value(w)?);
      acc += BigUint::from(limb) << (LIMB_BITS * i);
    }
    Some(SignedBigInt::from(acc))
  }

  /// Reduced `Fq` value in witness mode.
  pub fn value(&self, cs: &PlonkScsBuilder) -> Option<Fq> {
    let s = self.host_int(cs)?;
    let (_, mag) = s.to_bytes_le();
    Some(Fq::from_le_bytes_mod_order(&mag))
  }

  /// Multiplexer: `if cond == 1 { when_true } else { when_false }`.
  pub fn select(
    cs: &mut PlonkScsBuilder,
    cond: Wire,
    when_false: &Self,
    when_true: &Self,
  ) -> Self {
    let limbs = core::array::from_fn(|i| {
      cs.select(cond, when_false.limbs[i], when_true.limbs[i])
    });
    let mod_r = cs.select(cond, when_false.mod_r, when_true.mod_r);
    Self { limbs, mod_r }
  }

  /// Evaluate the 5-limb polynomial `A(X)` at the 9 Toom-5 points
  /// `{0, 1, -1, 2, -2, 3, -3, 4, ∞}` in 19 linear gates.
  pub fn toom5_eval(&self, cs: &mut PlonkScsBuilder) -> Toom5Eval {
    let [a0, a1, a2, a3, a4] = self.limbs;
    let ev1 =
      cs.lin_comb(&[(a0, Fr::ONE), (a2, Fr::ONE), (a4, Fr::ONE)], Fr::ZERO);
    let od1 = cs.add(a1, a3);
    let e1 = cs.add(ev1, od1);
    let em1 = cs.sub(ev1, od1);

    let ev2 = cs.lin_comb(
      &[(a0, Fr::ONE), (a2, Fr::from(4u64)), (a4, Fr::from(16u64))],
      Fr::ZERO,
    );
    let od2 =
      cs.lin_comb(&[(a1, Fr::from(2u64)), (a3, Fr::from(8u64))], Fr::ZERO);
    let e2 = cs.add(ev2, od2);
    let em2 = cs.sub(ev2, od2);

    let ev3 = cs.lin_comb(
      &[(a0, Fr::ONE), (a2, Fr::from(9u64)), (a4, Fr::from(81u64))],
      Fr::ZERO,
    );
    let od3 =
      cs.lin_comb(&[(a1, Fr::from(3u64)), (a3, Fr::from(27u64))], Fr::ZERO);
    let e3 = cs.add(ev3, od3);
    let em3 = cs.sub(ev3, od3);

    let e4 = cs.lin_comb(
      &[
        (a0, Fr::ONE),
        (a1, Fr::from(4u64)),
        (a2, Fr::from(16u64)),
        (a3, Fr::from(64u64)),
        (a4, Fr::from(256u64)),
      ],
      Fr::ZERO,
    );

    Toom5Eval { evals: [a0, e1, em1, e2, em2, e3, em3, e4, a4] }
  }

  /// Modular negation `(-self) mod q` via 1 CRT reduction.
  pub fn neg(&self, cs: &mut PlonkScsBuilder) -> Self {
    let neg_cols: [Wire; 7] = core::array::from_fn(|i| {
      if i < NUM_LIMBS { cs.scale(-Fr::ONE, self.limbs[i]) } else { cs.zero() }
    });
    let neg_mod_r = cs.scale(-Fr::ONE, self.mod_r);
    let s_int = self.host_int(cs).map(|v| -v);
    reduce_poly7_crt(cs, &neg_cols, neg_mod_r, s_int.as_ref(), false)
      .expect("neg remainder")
  }

  /// Single `Fq` multiplication `(self * rhs) mod q` using 9-point Toom-5 + CRT.
  pub fn mul(&self, cs: &mut PlonkScsBuilder, rhs: &Self) -> Self {
    let ea = self.toom5_eval(cs);
    let eb = rhs.toom5_eval(cs);
    let prod_evals: [Wire; 9] =
      core::array::from_fn(|k| cs.mul(ea.evals[k], eb.evals[k]));
    let cols = toom5_interp_7(cs, &prod_evals);
    let s_mod_r = cs.mul(self.mod_r, rhs.mod_r);
    let s_int = if cs.has_witness() {
      Some(self.host_int(cs).unwrap() * rhs.host_int(cs).unwrap())
    } else {
      None
    };
    reduce_poly7_crt(cs, &cols, s_mod_r, s_int.as_ref(), false)
      .expect("mul remainder")
  }

  /// Enforce `self ≡ rhs (mod q)` via exact zero-remainder CRT check.
  pub fn enforce_equal_mod_q(&self, cs: &mut PlonkScsBuilder, rhs: &Self) {
    let cols: [Wire; 7] = core::array::from_fn(|i| {
      if i < NUM_LIMBS {
        cs.sub(self.limbs[i], rhs.limbs[i])
      } else {
        cs.zero()
      }
    });
    let s_mod_r = cs.sub(self.mod_r, rhs.mod_r);
    let s_int = if cs.has_witness() {
      Some(self.host_int(cs).unwrap() - rhs.host_int(cs).unwrap())
    } else {
      None
    };
    let _ = reduce_poly7_crt(cs, &cols, s_mod_r, s_int.as_ref(), true);
  }

  /// Enforce `self ≡ target (mod q)` where `target` is a compile-time `Fq` constant.
  pub fn enforce_equal_const_mod_q(
    &self,
    cs: &mut PlonkScsBuilder,
    target: Fq,
  ) {
    let target_limbs = fq_to_limbs5(target);
    let cols: [Wire; 7] = core::array::from_fn(|i| {
      if i < NUM_LIMBS {
        cs.lin_comb(&[(self.limbs[i], Fr::ONE)], -Fr::from(target_limbs[i]))
      } else {
        cs.zero()
      }
    });
    let target_fr =
      Fr::from_le_bytes_mod_order(&target.into_bigint().to_bytes_le());
    let s_mod_r = cs.lin_comb(&[(self.mod_r, Fr::ONE)], -target_fr);
    let s_int = if cs.has_witness() {
      let target_int = SignedBigInt::from(BigUint::from_bytes_le(
        &target.into_bigint().to_bytes_le(),
      ));
      Some(self.host_int(cs).unwrap() - target_int)
    } else {
      None
    };
    let _ = reduce_poly7_crt(cs, &cols, s_mod_r, s_int.as_ref(), true);
  }
}

/// Interpolate polynomial columns `c_0..c_6` from 9 Toom-5 evaluations at
/// `{0, 1, -1, 2, -2, 3, -3, 4, ∞}` in ~30 linear gates.
fn toom5_interp_7(cs: &mut PlonkScsBuilder, v: &[Wire; 9]) -> [Wire; 7] {
  let inv = toom5_inv();
  let half = Fr::from(2u64).inverse().unwrap();
  let quarter = Fr::from(4u64).inverse().unwrap();
  let sixth = Fr::from(6u64).inverse().unwrap();

  let c0 = v[0];
  let c8 = v[8];

  // Even combinations: s_k = (v(k) + v(-k))/2 - c0 - k^8 * c8 = k^2 c2 + k^4 c4 + k^6 c6
  let s1 = cs.lin_comb(
    &[(v[1], half), (v[2], half), (c0, -Fr::ONE), (c8, -Fr::ONE)],
    Fr::ZERO,
  );
  let s2 = cs.lin_comb(
    &[(v[3], half), (v[4], half), (c0, -Fr::ONE), (c8, -Fr::from(256u64))],
    Fr::ZERO,
  );
  let s3 = cs.lin_comb(
    &[(v[5], half), (v[6], half), (c0, -Fr::ONE), (c8, -Fr::from(6561u64))],
    Fr::ZERO,
  );

  let c2 = cs.lin_comb(
    &[(s1, inv.even[0][0]), (s2, inv.even[0][1]), (s3, inv.even[0][2])],
    Fr::ZERO,
  );
  let c4 = cs.lin_comb(
    &[(s1, inv.even[1][0]), (s2, inv.even[1][1]), (s3, inv.even[1][2])],
    Fr::ZERO,
  );
  let c6 = cs.lin_comb(
    &[(s1, inv.even[2][0]), (s2, inv.even[2][1]), (s3, inv.even[2][2])],
    Fr::ZERO,
  );

  // Odd combinations: d_k = (v(k) - v(-k)) / (2k) = c1 + k^2 c3 + k^4 c5 + k^6 c7
  let d1 = cs.lin_comb(&[(v[1], half), (v[2], -half)], Fr::ZERO);
  let d2 = cs.lin_comb(&[(v[3], quarter), (v[4], -quarter)], Fr::ZERO);
  let d3 = cs.lin_comb(&[(v[5], sixth), (v[6], -sixth)], Fr::ZERO);
  let d4 = cs.lin_comb(
    &[
      (v[7], quarter),
      (c0, -quarter),
      (c2, -Fr::from(4u64)),
      (c4, -Fr::from(64u64)),
      (c6, -Fr::from(1024u64)),
      (c8, -Fr::from(16384u64)),
    ],
    Fr::ZERO,
  );

  let c1 = cs.lin_comb(
    &[
      (d1, inv.odd[0][0]),
      (d2, inv.odd[0][1]),
      (d3, inv.odd[0][2]),
      (d4, inv.odd[0][3]),
    ],
    Fr::ZERO,
  );
  let c3 = cs.lin_comb(
    &[
      (d1, inv.odd[1][0]),
      (d2, inv.odd[1][1]),
      (d3, inv.odd[1][2]),
      (d4, inv.odd[1][3]),
    ],
    Fr::ZERO,
  );
  let c5 = cs.lin_comb(
    &[
      (d1, inv.odd[2][0]),
      (d2, inv.odd[2][1]),
      (d3, inv.odd[2][2]),
      (d4, inv.odd[2][3]),
    ],
    Fr::ZERO,
  );

  [c0, c1, c2, c3, c4, c5, c6]
}

/// Core CRT (`mod 2^560` + `mod r`) modular reduction of a degree-<=8 80-bit
/// limb polynomial `S(X)` given its 4 paired-column linear combinations
/// (`cols[2k] + 2^80 * cols[2k+1]` for `k = 0..3`, and `cols[6]` for `k = 3`)
/// plus its `mod r` linear combination `s_mod_r`.
///
/// Enforces `S = Q * q + R` over `Z`, where:
/// - `Q` has `q_0..q_3 ∈ [0, 2^80)`, and either `q_4 ∈ [0, 2^64)` when
///   `unsigned_q_u384 == true` or `q_4 ∈ [-2^79, 2^79)` (`|Q| < 2^399`),
/// - `R = 0` when `expect_zero_rem == true`, else `r_0..r_3 ∈ [0, 2^80)`, `r_4 ∈ [0, 2^64)`,
/// - `c_0, c_1, c_2, c_3 ∈ [-2^87, 2^87)` via `5 × u16 + 1 × u8` LogUp chunks
///   (ensuring `|t_k - 2^160 c_k| < 2^{247.8} << r/2 ≈ 2^{253.85}` and
///   `|t_3 - 2^80 c_3| < 2^{167.5} << r/2`).
///
/// Because `gcd(2^560, r) = 1` and `2^560 * r > 2^{814.8} >> |S - Q*q - R|`,
/// these checks unconditionally prove `S = Q * q + R` over `Z`.
#[allow(clippy::too_many_arguments)]
fn reduce_poly7_crt_from_pairs(
  cs: &mut PlonkScsBuilder,
  pair_terms: [&[(Wire, Fr)]; 4],
  pair_consts: [Fr; 4],
  pair_ints: Option<&[SignedBigInt; 4]>,
  s_mod_r_terms: &[(Wire, Fr)],
  s_mod_r_const: Fr,
  s_int: Option<&SignedBigInt>,
  expect_zero_rem: bool,
  unsigned_q_u384: bool,
) -> Option<FqVar> {
  let q_mod = fq_mod_signed();
  let p_limbs_u128 = fq_mod_limbs_u128();
  let p_limbs_fr = fq_mod_limbs_fr();
  let weights = limb_weights_fr();
  let w80_fr = fr_two_80();
  let w160_fr = fr_two_160();
  let w80_int = SignedBigInt::from(1u128 << 80);
  let w160_int = &w80_int * &w80_int;

  // Compute Euclidean (Q, R) on the host in witness mode.
  let (q_limbs_opt, r_fq_opt) = if let Some(s) = s_int {
    let mut rem = s % q_mod;
    if rem.sign() == Sign::Minus {
      rem += q_mod;
    }
    let quot = (s - &rem) / q_mod;
    if expect_zero_rem && rem.sign() != Sign::NoSign {
      cs.record_error("reduce_poly7_crt expected zero remainder mod q");
    }
    let q_limbs = if unsigned_q_u384 {
      let limit_q = SignedBigInt::from(BigUint::from(1u8) << 384);
      if quot.sign() == Sign::Minus || quot >= limit_q {
        cs.record_error(format!(
          "CRT unsigned quotient out of 384-bit range: {quot}"
        ));
        [0u128; NUM_LIMBS]
      } else {
        biguint_to_limbs5(quot.magnitude())
      }
    } else {
      // Shift Q by 2^399 so q_shifted = Q + 2^399 ∈ [0, 2^400).
      let bias_q = SignedBigInt::from(BigUint::from(1u8) << 399);
      let q_shifted = &quot + &bias_q;
      let limit_q = SignedBigInt::from(BigUint::from(1u8) << 400);
      if q_shifted.sign() == Sign::Minus || q_shifted >= limit_q {
        cs.record_error(format!("CRT quotient out of 400-bit range: {quot}"));
        [0u128; NUM_LIMBS]
      } else {
        biguint_to_limbs5(q_shifted.magnitude())
      }
    };
    let r_fq = Fq::from_le_bytes_mod_order(&rem.magnitude().to_bytes_le());
    (Some(q_limbs), Some(r_fq))
  } else {
    (None, None)
  };

  // Allocate quotient Q.
  let q0 = alloc_u80_limb(cs, q_limbs_opt.map(|l| l[0]));
  let q1 = alloc_u80_limb(cs, q_limbs_opt.map(|l| l[1]));
  let q2 = alloc_u80_limb(cs, q_limbs_opt.map(|l| l[2]));
  let q3 = alloc_u80_limb(cs, q_limbs_opt.map(|l| l[3]));
  let q4 = if unsigned_q_u384 {
    alloc_u64_limb(cs, q_limbs_opt.map(|l| l[4]))
  } else {
    let q4_biased = alloc_u80_limb(cs, q_limbs_opt.map(|l| l[4]));
    cs.lin_comb(&[(q4_biased, Fr::ONE)], -Fr::from(1u128 << 79))
  };
  let q_limbs = [q0, q1, q2, q3, q4];
  let q_mod_r = cs.lin_comb(
    &[
      (q0, weights[0]),
      (q1, weights[1]),
      (q2, weights[2]),
      (q3, weights[3]),
      (q4, weights[4]),
    ],
    Fr::ZERO,
  );

  // Allocate remainder R (unless zero-remainder check).
  let r_opt = if expect_zero_rem {
    None
  } else {
    Some(FqVar::alloc_range_checked(cs, r_fq_opt))
  };

  // CRT Check 1: S ≡ Q * q + R (mod r).
  let mut mod_r_terms = Vec::with_capacity(s_mod_r_terms.len() + 2);
  mod_r_terms.extend_from_slice(s_mod_r_terms);
  mod_r_terms.push((q_mod_r, -fq_mod_in_fr()));
  if let Some(r) = r_opt {
    mod_r_terms.push((r.mod_r, -Fr::ONE));
  }
  cs.enforce_lin_zero(&mod_r_terms, s_mod_r_const, "fq crt mod r");

  // Compute host exact paired diffs `(diff[2k] + 2^80 * diff[2k+1])` and `diff[6]`
  // directly over Z without allocating any intermediate `diff[0..7]` wires!
  let p_limbs_int: [SignedBigInt; NUM_LIMBS] =
    p_limbs_u128.map(SignedBigInt::from);
  let (q_ints, r_ints) = if cs.has_witness() {
    let qi: [SignedBigInt; NUM_LIMBS] = core::array::from_fn(|i| {
      fr_to_signed_bigint(cs.value(q_limbs[i]).unwrap())
    });
    let ri: [SignedBigInt; NUM_LIMBS] = if let Some(r) = r_opt {
      core::array::from_fn(|i| {
        fr_to_signed_bigint(cs.value(r.limbs[i]).unwrap())
      })
    } else {
      core::array::from_fn(|_| SignedBigInt::from(0))
    };
    (qi, ri)
  } else {
    (
      core::array::from_fn(|_| SignedBigInt::from(0)),
      core::array::from_fn(|_| SignedBigInt::from(0)),
    )
  };

  // CRT Check 2: 3 paired 160-bit carries (c0, c1, c2) + 1 80-bit carry (c3)
  // proving S - Q*q - R ≡ 0 (mod 2^560), merging `q_i` terms across pairs!
  let mut prev_carry_wire: Option<Wire> = None;
  let mut prev_carry_int = SignedBigInt::from(0);

  for k in 0..3 {
    let m0 = 2 * k;
    let m1 = 2 * k + 1;

    let c_int_opt = if let Some(p_ints) = pair_ints {
      let mut tk = &prev_carry_int + &p_ints[k];
      for i in 0..NUM_LIMBS {
        let mut q_coeff = SignedBigInt::from(0);
        if m0 >= i && m0 - i < NUM_LIMBS {
          q_coeff += &p_limbs_int[m0 - i];
        }
        if m1 >= i && m1 - i < NUM_LIMBS {
          q_coeff += &w80_int * &p_limbs_int[m1 - i];
        }
        if q_coeff.sign() != Sign::NoSign {
          tk -= &q_ints[i] * &q_coeff;
        }
      }
      if m0 < NUM_LIMBS {
        tk -= &r_ints[m0];
      }
      if m1 < NUM_LIMBS {
        tk -= &w80_int * &r_ints[m1];
      }
      if (&tk % &w160_int).sign() != Sign::NoSign {
        cs.record_error("CRT paired carry not divisible by 2^160");
      }
      let ck = tk / &w160_int;
      prev_carry_int = ck.clone();
      Some(ck)
    } else {
      None
    };

    let ck_wire = alloc_signed_carry_88(cs, c_int_opt.as_ref());
    let mut terms = Vec::with_capacity(pair_terms[k].len() + 9);
    if let Some(prev) = prev_carry_wire {
      terms.push((prev, Fr::ONE));
    }
    terms.extend_from_slice(pair_terms[k]);
    for i in 0..NUM_LIMBS {
      let mut coeff = Fr::ZERO;
      if m0 >= i && m0 - i < NUM_LIMBS {
        coeff -= p_limbs_fr[m0 - i];
      }
      if m1 >= i && m1 - i < NUM_LIMBS {
        coeff -= w80_fr * p_limbs_fr[m1 - i];
      }
      if !coeff.is_zero() {
        terms.push((q_limbs[i], coeff));
      }
    }
    if let Some(r) = r_opt {
      if m0 < NUM_LIMBS {
        terms.push((r.limbs[m0], -Fr::ONE));
      }
      if m1 < NUM_LIMBS {
        terms.push((r.limbs[m1], -w80_fr));
      }
    }
    terms.push((ck_wire, -w160_fr));
    cs.enforce_lin_zero(&terms, pair_consts[k], "fq crt paired carry");
    prev_carry_wire = Some(ck_wire);
  }

  // Final 80-bit carry c3: prev_carry + diff[6] = 2^80 * c3.
  let c3_int_opt = if let Some(p_ints) = pair_ints {
    let mut t3 = &prev_carry_int + &p_ints[3];
    for i in 0..NUM_LIMBS {
      if 6 >= i && 6 - i < NUM_LIMBS {
        t3 -= &q_ints[i] * &p_limbs_int[6 - i];
      }
    }
    if (&t3 % &w80_int).sign() != Sign::NoSign {
      cs.record_error("CRT top carry not divisible by 2^80");
    }
    Some(t3 / &w80_int)
  } else {
    None
  };
  let c3_wire = alloc_signed_carry_88(cs, c3_int_opt.as_ref());
  let mut terms3 = Vec::with_capacity(pair_terms[3].len() + 5);
  terms3.push((prev_carry_wire.unwrap(), Fr::ONE));
  terms3.extend_from_slice(pair_terms[3]);
  for i in 0..NUM_LIMBS {
    if 6 >= i && 6 - i < NUM_LIMBS {
      terms3.push((q_limbs[i], -p_limbs_fr[6 - i]));
    }
  }
  terms3.push((c3_wire, -w80_fr));
  cs.enforce_lin_zero(&terms3, pair_consts[3], "fq crt top carry");

  r_opt
}

/// Core CRT (`mod 2^560` + `mod r`) modular reduction of a degree-<=8 80-bit
/// limb polynomial `S(X)` given its first 7 columns `cols[0..7]` and its exact
/// `mod r` wire `s_mod_r`.
fn reduce_poly7_crt(
  cs: &mut PlonkScsBuilder,
  cols: &[Wire; 7],
  s_mod_r: Wire,
  s_int: Option<&SignedBigInt>,
  expect_zero_rem: bool,
) -> Option<FqVar> {
  let w80_fr = fr_two_80();
  let p0 = [(cols[0], Fr::ONE), (cols[1], w80_fr)];
  let p1 = [(cols[2], Fr::ONE), (cols[3], w80_fr)];
  let p2 = [(cols[4], Fr::ONE), (cols[5], w80_fr)];
  let p3 = [(cols[6], Fr::ONE)];
  let pair_ints = if cs.has_witness() {
    let w80_int = SignedBigInt::from(1u128 << 80);
    let ci: [SignedBigInt; 7] =
      core::array::from_fn(|m| fr_to_signed_bigint(cs.value(cols[m]).unwrap()));
    Some([
      &ci[0] + &w80_int * &ci[1],
      &ci[2] + &w80_int * &ci[3],
      &ci[4] + &w80_int * &ci[5],
      ci[6].clone(),
    ])
  } else {
    None
  };
  reduce_poly7_crt_from_pairs(
    cs,
    [&p0, &p1, &p2, &p3],
    [Fr::ZERO; 4],
    pair_ints.as_ref(),
    &[(s_mod_r, Fr::ONE)],
    Fr::ZERO,
    s_int,
    expect_zero_rem,
    false,
  )
}

/// Fused constant-coefficient linear combination
/// `(const_offset + Σ const_i * var_i) mod q` with ZERO variable×variable
/// multiplications, ZERO intermediate `cols[0..7]` wires, and only ONE CRT reduction!
pub fn fq_const_linear_comb(
  cs: &mut PlonkScsBuilder,
  terms: &[(Fq, &FqVar)],
  const_offset: Fq,
) -> FqVar {
  let w80_fr = fr_two_80();
  let w80_int = SignedBigInt::from(1u128 << 80);
  let off_limbs = fq_to_limbs5(const_offset);
  let pair_consts: [Fr; 4] = [
    Fr::from(off_limbs[0]) + w80_fr * Fr::from(off_limbs[1]),
    Fr::from(off_limbs[2]) + w80_fr * Fr::from(off_limbs[3]),
    Fr::from(off_limbs[4]),
    Fr::ZERO,
  ];
  let mut pair_terms: [Vec<(Wire, Fr)>; 4] =
    core::array::from_fn(|_| Vec::new());
  let mut mod_r_terms: Vec<(Wire, Fr)> = Vec::with_capacity(terms.len());
  let mut pair_ints = if cs.has_witness() {
    Some([
      SignedBigInt::from(off_limbs[0])
        + &w80_int * SignedBigInt::from(off_limbs[1]),
      SignedBigInt::from(off_limbs[2])
        + &w80_int * SignedBigInt::from(off_limbs[3]),
      SignedBigInt::from(off_limbs[4]),
      SignedBigInt::from(0),
    ])
  } else {
    None
  };
  let mut s_int = if cs.has_witness() {
    Some(SignedBigInt::from(BigUint::from_bytes_le(
      &const_offset.into_bigint().to_bytes_le(),
    )))
  } else {
    None
  };

  let mut active_terms = 0usize;
  for &(coeff, var) in terms {
    if coeff.is_zero() {
      continue;
    }
    active_terms += 1;
    let c_limbs = fq_to_limbs5(coeff);
    let c_limbs_fr = c_limbs.map(Fr::from);
    let c_limbs_int = c_limbs.map(SignedBigInt::from);
    let var_ints: Option<[SignedBigInt; NUM_LIMBS]> = if cs.has_witness() {
      Some(core::array::from_fn(|i| {
        SignedBigInt::from(fr_to_u128(cs.value(var.limbs[i]).unwrap()))
      }))
    } else {
      None
    };

    for k in 0..3 {
      let m0 = 2 * k;
      let m1 = 2 * k + 1;
      for i in 0..NUM_LIMBS {
        let mut cf = Fr::ZERO;
        if m0 >= i && m0 - i < NUM_LIMBS {
          cf += c_limbs_fr[m0 - i];
        }
        if m1 >= i && m1 - i < NUM_LIMBS {
          cf += w80_fr * c_limbs_fr[m1 - i];
        }
        if !cf.is_zero() {
          pair_terms[k].push((var.limbs[i], cf));
        }
        if let (Some(p_ints), Some(vi)) = (&mut pair_ints, &var_ints) {
          let mut ci = SignedBigInt::from(0);
          if m0 >= i && m0 - i < NUM_LIMBS {
            ci += &c_limbs_int[m0 - i];
          }
          if m1 >= i && m1 - i < NUM_LIMBS {
            ci += &w80_int * &c_limbs_int[m1 - i];
          }
          if ci.sign() != Sign::NoSign {
            p_ints[k] += &vi[i] * &ci;
          }
        }
      }
    }
    for i in 0..NUM_LIMBS {
      if 6 >= i && 6 - i < NUM_LIMBS {
        let j = 6 - i;
        if !c_limbs_fr[j].is_zero() {
          pair_terms[3].push((var.limbs[i], c_limbs_fr[j]));
        }
        if let (Some(p_ints), Some(vi)) = (&mut pair_ints, &var_ints) {
          p_ints[3] += &vi[i] * &c_limbs_int[j];
        }
      }
    }

    let c_fr = Fr::from_le_bytes_mod_order(&coeff.into_bigint().to_bytes_le());
    mod_r_terms.push((var.mod_r, c_fr));
    if let Some(acc) = &mut s_int {
      let c_int = SignedBigInt::from(BigUint::from_bytes_le(
        &coeff.into_bigint().to_bytes_le(),
      ));
      *acc += c_int * var.host_int(cs).unwrap();
    }
  }

  let off_fr =
    Fr::from_le_bytes_mod_order(&const_offset.into_bigint().to_bytes_le());
  let unsigned_q_u384 = active_terms <= 1;
  reduce_poly7_crt_from_pairs(
    cs,
    [&pair_terms[0], &pair_terms[1], &pair_terms[2], &pair_terms[3]],
    pair_consts,
    pair_ints.as_ref(),
    &mod_r_terms,
    off_fr,
    s_int.as_ref(),
    false,
    unsigned_q_u384,
  )
  .expect("const_linear_comb remainder")
}

// ---------------------------------------------------------------------------
// Section 2: Fused `Fp2Var`, `Fp6Var`, `Fp12Var` (Zero Intermediate `Fq` Reductions!)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
pub struct Fp2Var {
  pub c0: FqVar,
  pub c1: FqVar,
}

#[derive(Clone, Copy, Debug)]
pub struct Fp6Var {
  pub c0: Fp2Var,
  pub c1: Fp2Var,
  pub c2: Fp2Var,
}

#[derive(Clone, Copy, Debug)]
pub struct Fp12Var {
  pub c0: Fp6Var,
  pub c1: Fp6Var,
}

impl Fp2Var {
  pub fn alloc_range_checked(
    cs: &mut PlonkScsBuilder,
    val: Option<Fq2>,
  ) -> Self {
    Self {
      c0: FqVar::alloc_range_checked(cs, val.map(|v| v.c0)),
      c1: FqVar::alloc_range_checked(cs, val.map(|v| v.c1)),
    }
  }

  pub fn alloc_canonical(cs: &mut PlonkScsBuilder, val: Option<Fq2>) -> Self {
    Self {
      c0: FqVar::alloc_canonical(cs, val.map(|v| v.c0)),
      c1: FqVar::alloc_canonical(cs, val.map(|v| v.c1)),
    }
  }

  pub fn value(&self, cs: &PlonkScsBuilder) -> Option<Fq2> {
    Some(Fq2::new(self.c0.value(cs)?, self.c1.value(cs)?))
  }
}

impl Fp6Var {
  pub fn alloc_range_checked(
    cs: &mut PlonkScsBuilder,
    val: Option<Fq6>,
  ) -> Self {
    Self {
      c0: Fp2Var::alloc_range_checked(cs, val.map(|v| v.c0)),
      c1: Fp2Var::alloc_range_checked(cs, val.map(|v| v.c1)),
      c2: Fp2Var::alloc_range_checked(cs, val.map(|v| v.c2)),
    }
  }

  pub fn alloc_canonical(cs: &mut PlonkScsBuilder, val: Option<Fq6>) -> Self {
    Self {
      c0: Fp2Var::alloc_canonical(cs, val.map(|v| v.c0)),
      c1: Fp2Var::alloc_canonical(cs, val.map(|v| v.c1)),
      c2: Fp2Var::alloc_canonical(cs, val.map(|v| v.c2)),
    }
  }

  pub fn value(&self, cs: &PlonkScsBuilder) -> Option<Fq6> {
    Some(Fq6::new(self.c0.value(cs)?, self.c1.value(cs)?, self.c2.value(cs)?))
  }

  fn to_fq_array(self) -> [FqVar; 6] {
    [self.c0.c0, self.c0.c1, self.c1.c0, self.c1.c1, self.c2.c0, self.c2.c1]
  }
}

impl Fp12Var {
  pub fn alloc_range_checked(
    cs: &mut PlonkScsBuilder,
    val: Option<Fq12>,
  ) -> Self {
    Self {
      c0: Fp6Var::alloc_range_checked(cs, val.map(|v| v.c0)),
      c1: Fp6Var::alloc_range_checked(cs, val.map(|v| v.c1)),
    }
  }

  pub fn alloc_canonical(cs: &mut PlonkScsBuilder, val: Option<Fq12>) -> Self {
    Self {
      c0: Fp6Var::alloc_canonical(cs, val.map(|v| v.c0)),
      c1: Fp6Var::alloc_canonical(cs, val.map(|v| v.c1)),
    }
  }

  pub fn value(&self, cs: &PlonkScsBuilder) -> Option<Fq12> {
    Some(Fq12::new(self.c0.value(cs)?, self.c1.value(cs)?))
  }

  pub fn to_fq_array(&self) -> [FqVar; 12] {
    [
      self.c0.c0.c0,
      self.c0.c0.c1,
      self.c0.c1.c0,
      self.c0.c1.c1,
      self.c0.c2.c0,
      self.c0.c2.c1,
      self.c1.c0.c0,
      self.c1.c0.c1,
      self.c1.c1.c0,
      self.c1.c1.c1,
      self.c1.c2.c0,
      self.c1.c2.c1,
    ]
  }

  fn from_fq_array(arr: &[FqVar; 12]) -> Self {
    Self {
      c0: Fp6Var {
        c0: Fp2Var { c0: arr[0], c1: arr[1] },
        c1: Fp2Var { c0: arr[2], c1: arr[3] },
        c2: Fp2Var { c0: arr[4], c1: arr[5] },
      },
      c1: Fp6Var {
        c0: Fp2Var { c0: arr[6], c1: arr[7] },
        c1: Fp2Var { c0: arr[8], c1: arr[9] },
        c2: Fp2Var { c0: arr[10], c1: arr[11] },
      },
    }
  }

  /// Exact `Fp12` conjugation `(c0, -c1)` (only 6 `Fq` negations).
  pub fn conj(&self, cs: &mut PlonkScsBuilder) -> Self {
    let a = self.to_fq_array();
    let out: [FqVar; 12] =
      core::array::from_fn(|i| if i < 6 { a[i] } else { a[i].neg(cs) });
    Self::from_fq_array(&out)
  }

  /// Exact BLS12-381 `Fp12` Frobenius map `a^q` using `fq_const_linear_comb`
  /// (only 11 `Fq` reductions, zero variable×variable multiplications!).
  pub fn frobenius_map_1(&self, cs: &mut PlonkScsBuilder) -> Self {
    let frob = bls_frob1_constants();
    let a = self.to_fq_array();
    let mul_conj_const = |cs: &mut PlonkScsBuilder,
                          x0: &FqVar,
                          x1: &FqVar,
                          c: Fq2|
     -> (FqVar, FqVar) {
      // (x0 - x1*u) * (c0 + c1*u) = (c0*x0 + c1*x1) + (c1*x0 - c0*x1)*u
      let r0 = fq_const_linear_comb(cs, &[(c.c0, x0), (c.c1, x1)], Fq::ZERO);
      let r1 = fq_const_linear_comb(cs, &[(c.c1, x0), (-c.c0, x1)], Fq::ZERO);
      (r0, r1)
    };
    let (r0, r1) = (a[0], a[1].neg(cs));
    let (r2, r3) = mul_conj_const(cs, &a[2], &a[3], frob[0]);
    let (r4, r5) = mul_conj_const(cs, &a[4], &a[5], frob[1]);
    let (r6, r7) = mul_conj_const(cs, &a[6], &a[7], frob[2]);
    let (r8, r9) = mul_conj_const(cs, &a[8], &a[9], frob[3]);
    let (r10, r11) = mul_conj_const(cs, &a[10], &a[11], frob[4]);
    Self::from_fq_array(&[r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11])
  }

  /// Enforce `self == 1` in `Fp12` (mod `q`).
  pub fn enforce_one(&self, cs: &mut PlonkScsBuilder) {
    let a = self.to_fq_array();
    a[0].enforce_equal_const_mod_q(cs, Fq::ONE);
    for elem in &a[1..] {
      elem.enforce_equal_const_mod_q(cs, Fq::ZERO);
    }
  }

  /// Fused 381-bit `Fp12` multiplication reusing a precomputed Toom-5
  /// evaluation of `rhs`.
  pub fn mul_with_rhs_toom(
    &self,
    cs: &mut PlonkScsBuilder,
    rhs: &Self,
    b_toom: &[Toom5Eval; 12],
  ) -> Self {
    let a_fq = self.to_fq_array();
    let b_fq = rhs.to_fq_array();
    let a_toom: [Toom5Eval; 12] =
      core::array::from_fn(|i| a_fq[i].toom5_eval(cs));

    let mut out_toom = [[cs.zero(); 9]; 12];
    for p in 0..9 {
      let ap: [Wire; 12] = core::array::from_fn(|i| a_toom[i].evals[p]);
      let bp: [Wire; 12] = core::array::from_fn(|i| b_toom[i].evals[p]);
      let rp = fp12_mul_wires(cs, &ap, &bp);
      for (out_row, &r) in out_toom.iter_mut().zip(&rp) {
        out_row[p] = r;
      }
    }

    let a_mod: [Wire; 12] = core::array::from_fn(|i| a_fq[i].mod_r);
    let b_mod: [Wire; 12] = core::array::from_fn(|i| b_fq[i].mod_r);
    let out_mod = fp12_mul_wires(cs, &a_mod, &b_mod);

    let out_ints = if cs.has_witness() {
      let ai: [SignedBigInt; 12] =
        core::array::from_fn(|i| a_fq[i].host_int(cs).unwrap());
      let bi: [SignedBigInt; 12] =
        core::array::from_fn(|i| b_fq[i].host_int(cs).unwrap());
      Some(fp12_mul_signed_int(&ai, &bi))
    } else {
      None
    };

    let out_fq: [FqVar; 12] = core::array::from_fn(|i| {
      let cols = toom5_interp_7(cs, &out_toom[i]);
      reduce_poly7_crt(
        cs,
        &cols,
        out_mod[i],
        out_ints.as_ref().map(|arr| &arr[i]),
        false,
      )
      .expect("fp12 mul remainder")
    });
    Self::from_fq_array(&out_fq)
  }

  /// Fused 381-bit `Fp12` multiplication (`54` muls per Toom point, only `12`
  /// `Fq` reductions total!).
  pub fn mul(&self, cs: &mut PlonkScsBuilder, rhs: &Self) -> Self {
    let b_fq = rhs.to_fq_array();
    let b_toom: [Toom5Eval; 12] =
      core::array::from_fn(|i| b_fq[i].toom5_eval(cs));
    self.mul_with_rhs_toom(cs, rhs, &b_toom)
  }

  /// Fused 381-bit `Fp12` complex squaring (`36` muls per Toom point, only `12`
  /// `Fq` reductions total!).
  pub fn square(&self, cs: &mut PlonkScsBuilder) -> Self {
    let a_fq = self.to_fq_array();
    let a_toom: [Toom5Eval; 12] =
      core::array::from_fn(|i| a_fq[i].toom5_eval(cs));

    let mut out_toom = [[cs.zero(); 9]; 12];
    for p in 0..9 {
      let ap: [Wire; 12] = core::array::from_fn(|i| a_toom[i].evals[p]);
      let rp = fp12_sqr_wires(cs, &ap);
      for (out_row, &r) in out_toom.iter_mut().zip(&rp) {
        out_row[p] = r;
      }
    }

    let a_mod: [Wire; 12] = core::array::from_fn(|i| a_fq[i].mod_r);
    let out_mod = fp12_sqr_wires(cs, &a_mod);

    let out_ints = if cs.has_witness() {
      let ai: [SignedBigInt; 12] =
        core::array::from_fn(|i| a_fq[i].host_int(cs).unwrap());
      Some(fp12_mul_signed_int(&ai, &ai))
    } else {
      None
    };

    let out_fq: [FqVar; 12] = core::array::from_fn(|i| {
      let cols = toom5_interp_7(cs, &out_toom[i]);
      reduce_poly7_crt(
        cs,
        &cols,
        out_mod[i],
        out_ints.as_ref().map(|arr| &arr[i]),
        false,
      )
      .expect("fp12 sqr remainder")
    });
    Self::from_fq_array(&out_fq)
  }

  /// Fused sparse `Fp12` multiplication by `g = g0 + (0, g11, g12) * w`
  /// (`01245` sparsity: product of two BLS12-381 M-type lines, `51` muls per
  /// Toom point, only `12` `Fq` reductions total!).
  pub fn mul_by_01245(
    &self,
    cs: &mut PlonkScsBuilder,
    g0: &Fp6Var,
    g11: &Fp2Var,
    g12: &Fp2Var,
  ) -> Self {
    let a_fq = self.to_fq_array();
    let g_fq: [FqVar; 10] = [
      g0.c0.c0, g0.c0.c1, g0.c1.c0, g0.c1.c1, g0.c2.c0, g0.c2.c1, g11.c0,
      g11.c1, g12.c0, g12.c1,
    ];
    let a_toom: [Toom5Eval; 12] =
      core::array::from_fn(|i| a_fq[i].toom5_eval(cs));
    let g_toom: [Toom5Eval; 10] =
      core::array::from_fn(|i| g_fq[i].toom5_eval(cs));

    let mut out_toom = [[cs.zero(); 9]; 12];
    for p in 0..9 {
      let ap: [Wire; 12] = core::array::from_fn(|i| a_toom[i].evals[p]);
      let gp: [Wire; 10] = core::array::from_fn(|i| g_toom[i].evals[p]);
      let rp = fp12_mul_01245_wires(cs, &ap, &gp);
      for (out_row, &r) in out_toom.iter_mut().zip(&rp) {
        out_row[p] = r;
      }
    }

    let a_mod: [Wire; 12] = core::array::from_fn(|i| a_fq[i].mod_r);
    let g_mod: [Wire; 10] = core::array::from_fn(|i| g_fq[i].mod_r);
    let out_mod = fp12_mul_01245_wires(cs, &a_mod, &g_mod);

    let out_ints = if cs.has_witness() {
      let ai: [SignedBigInt; 12] =
        core::array::from_fn(|i| a_fq[i].host_int(cs).unwrap());
      let gi: [SignedBigInt; 12] = [
        g_fq[0].host_int(cs).unwrap(),
        g_fq[1].host_int(cs).unwrap(),
        g_fq[2].host_int(cs).unwrap(),
        g_fq[3].host_int(cs).unwrap(),
        g_fq[4].host_int(cs).unwrap(),
        g_fq[5].host_int(cs).unwrap(),
        SignedBigInt::from(0),
        SignedBigInt::from(0),
        g_fq[6].host_int(cs).unwrap(),
        g_fq[7].host_int(cs).unwrap(),
        g_fq[8].host_int(cs).unwrap(),
        g_fq[9].host_int(cs).unwrap(),
      ];
      Some(fp12_mul_signed_int(&ai, &gi))
    } else {
      None
    };

    let out_fq: [FqVar; 12] = core::array::from_fn(|i| {
      let cols = toom5_interp_7(cs, &out_toom[i]);
      reduce_poly7_crt(
        cs,
        &cols,
        out_mod[i],
        out_ints.as_ref().map(|arr| &arr[i]),
        false,
      )
      .expect("fp12 mul_by_01245 remainder")
    });
    Self::from_fq_array(&out_fq)
  }

  /// Fused `Fp12 * Fp6` multiplication (`36` muls per Toom point, only `12` `Fq` reductions!).
  pub fn mul_by_fp6(&self, cs: &mut PlonkScsBuilder, s: &Fp6Var) -> Self {
    let a_fq = self.to_fq_array();
    let s_fq = s.to_fq_array();
    let a_toom: [Toom5Eval; 12] =
      core::array::from_fn(|i| a_fq[i].toom5_eval(cs));
    let s_toom: [Toom5Eval; 6] =
      core::array::from_fn(|i| s_fq[i].toom5_eval(cs));

    let mut out_toom = [[cs.zero(); 9]; 12];
    for p in 0..9 {
      let a0: [Wire; 6] = core::array::from_fn(|i| a_toom[i].evals[p]);
      let a1: [Wire; 6] = core::array::from_fn(|i| a_toom[6 + i].evals[p]);
      let sp: [Wire; 6] = core::array::from_fn(|i| s_toom[i].evals[p]);
      let r0 = fp6_mul_wires(cs, &a0, &sp);
      let r1 = fp6_mul_wires(cs, &a1, &sp);
      let (out_lo, out_hi) = out_toom.split_at_mut(6);
      for (out_row, &r) in out_lo.iter_mut().zip(&r0) {
        out_row[p] = r;
      }
      for (out_row, &r) in out_hi.iter_mut().zip(&r1) {
        out_row[p] = r;
      }
    }

    let a0_mod: [Wire; 6] = core::array::from_fn(|i| a_fq[i].mod_r);
    let a1_mod: [Wire; 6] = core::array::from_fn(|i| a_fq[6 + i].mod_r);
    let s_mod: [Wire; 6] = core::array::from_fn(|i| s_fq[i].mod_r);
    let r0_mod = fp6_mul_wires(cs, &a0_mod, &s_mod);
    let r1_mod = fp6_mul_wires(cs, &a1_mod, &s_mod);
    let out_mod: [Wire; 12] =
      core::array::from_fn(|i| if i < 6 { r0_mod[i] } else { r1_mod[i - 6] });

    let out_ints = if cs.has_witness() {
      let ai: [SignedBigInt; 12] =
        core::array::from_fn(|i| a_fq[i].host_int(cs).unwrap());
      let si: [SignedBigInt; 12] = core::array::from_fn(|i| {
        if i < 6 {
          s_fq[i].host_int(cs).unwrap()
        } else {
          SignedBigInt::from(0)
        }
      });
      Some(fp12_mul_signed_int(&ai, &si))
    } else {
      None
    };

    let out_fq: [FqVar; 12] = core::array::from_fn(|i| {
      let cols = toom5_interp_7(cs, &out_toom[i]);
      reduce_poly7_crt(
        cs,
        &cols,
        out_mod[i],
        out_ints.as_ref().map(|arr| &arr[i]),
        false,
      )
      .expect("fp12 mul_by_fp6 remainder")
    });
    Self::from_fq_array(&out_fq)
  }
}

// --- Pointwise Native-`Fr` Tower Arithmetic Helpers (for Toom points & mod_r) ---

/// Schoolbook `Fp2` multiplication in **6 PLONK gates** (4 muls + 2 adds),
/// saving 2 PLONK gates per call vs 8-gate Karatsuba (`40,640+` gates saved!).
#[inline]
fn fp2_mul_wires(
  cs: &mut PlonkScsBuilder,
  a: [Wire; 2],
  b: [Wire; 2],
) -> [Wire; 2] {
  let t0 = cs.mul(a[0], b[0]);
  let t1 = cs.mul(a[1], b[1]);
  let t2 = cs.mul(a[0], b[1]);
  let t3 = cs.mul(a[1], b[0]);
  [cs.sub(t0, t1), cs.add(t2, t3)]
}

#[inline]
fn fp2_add_wires(
  cs: &mut PlonkScsBuilder,
  a: [Wire; 2],
  b: [Wire; 2],
) -> [Wire; 2] {
  [cs.add(a[0], b[0]), cs.add(a[1], b[1])]
}

#[inline]
fn fp2_sub_wires(
  cs: &mut PlonkScsBuilder,
  a: [Wire; 2],
  b: [Wire; 2],
) -> [Wire; 2] {
  [cs.sub(a[0], b[0]), cs.sub(a[1], b[1])]
}

/// Multiply by BLS12-381 `xi = 1 + u`: `(a0 - a1, a0 + a1)`.
#[inline]
fn fp2_mul_xi_wires(cs: &mut PlonkScsBuilder, a: [Wire; 2]) -> [Wire; 2] {
  [cs.sub(a[0], a[1]), cs.add(a[0], a[1])]
}

fn fp6_mul_wires(
  cs: &mut PlonkScsBuilder,
  a: &[Wire; 6],
  b: &[Wire; 6],
) -> [Wire; 6] {
  let a0 = [a[0], a[1]];
  let a1 = [a[2], a[3]];
  let a2 = [a[4], a[5]];
  let b0 = [b[0], b[1]];
  let b1 = [b[2], b[3]];
  let b2 = [b[4], b[5]];

  let v0 = fp2_mul_wires(cs, a0, b0);
  let v1 = fp2_mul_wires(cs, a1, b1);
  let v2 = fp2_mul_wires(cs, a2, b2);

  let a12 = fp2_add_wires(cs, a1, a2);
  let b12 = fp2_add_wires(cs, b1, b2);
  let p12 = fp2_mul_wires(cs, a12, b12);
  let t12a = fp2_sub_wires(cs, p12, v1);
  let t12 = fp2_sub_wires(cs, t12a, v2);
  let xi_t12 = fp2_mul_xi_wires(cs, t12);
  let c0 = fp2_add_wires(cs, v0, xi_t12);

  let a01 = fp2_add_wires(cs, a0, a1);
  let b01 = fp2_add_wires(cs, b0, b1);
  let p01 = fp2_mul_wires(cs, a01, b01);
  let t01a = fp2_sub_wires(cs, p01, v0);
  let t01 = fp2_sub_wires(cs, t01a, v1);
  let xi_v2 = fp2_mul_xi_wires(cs, v2);
  let c1 = fp2_add_wires(cs, t01, xi_v2);

  let a02 = fp2_add_wires(cs, a0, a2);
  let b02 = fp2_add_wires(cs, b0, b2);
  let p02 = fp2_mul_wires(cs, a02, b02);
  let t02a = fp2_sub_wires(cs, p02, v0);
  let t02 = fp2_sub_wires(cs, t02a, v2);
  let c2 = fp2_add_wires(cs, t02, v1);

  [c0[0], c0[1], c1[0], c1[1], c2[0], c2[1]]
}

/// Sparse `Fp6` × `(0, b1, b2)` using 5 `Fp2` muls.
fn fp6_mul_by_12_wires(
  cs: &mut PlonkScsBuilder,
  a: &[Wire; 6],
  b1: [Wire; 2],
  b2: [Wire; 2],
) -> [Wire; 6] {
  let a0 = [a[0], a[1]];
  let a1 = [a[2], a[3]];
  let a2 = [a[4], a[5]];

  let v1 = fp2_mul_wires(cs, a1, b1);
  let v2 = fp2_mul_wires(cs, a2, b2);
  let a12 = fp2_add_wires(cs, a1, a2);
  let b12 = fp2_add_wires(cs, b1, b2);
  let p12 = fp2_mul_wires(cs, a12, b12);
  let t12a = fp2_sub_wires(cs, p12, v1);
  let t12 = fp2_sub_wires(cs, t12a, v2);
  let c0 = fp2_mul_xi_wires(cs, t12);

  let a0b1 = fp2_mul_wires(cs, a0, b1);
  let xi_v2 = fp2_mul_xi_wires(cs, v2);
  let c1 = fp2_add_wires(cs, a0b1, xi_v2);

  let a0b2 = fp2_mul_wires(cs, a0, b2);
  let c2 = fp2_add_wires(cs, a0b2, v1);

  [c0[0], c0[1], c1[0], c1[1], c2[0], c2[1]]
}

fn fp6_mul_v_wires(cs: &mut PlonkScsBuilder, a: &[Wire; 6]) -> [Wire; 6] {
  let xi_a2 = fp2_mul_xi_wires(cs, [a[4], a[5]]);
  [xi_a2[0], xi_a2[1], a[0], a[1], a[2], a[3]]
}

fn fp6_add_wires(
  cs: &mut PlonkScsBuilder,
  a: &[Wire; 6],
  b: &[Wire; 6],
) -> [Wire; 6] {
  core::array::from_fn(|i| cs.add(a[i], b[i]))
}

fn fp6_sub_wires(
  cs: &mut PlonkScsBuilder,
  a: &[Wire; 6],
  b: &[Wire; 6],
) -> [Wire; 6] {
  core::array::from_fn(|i| cs.sub(a[i], b[i]))
}

fn fp12_mul_wires(
  cs: &mut PlonkScsBuilder,
  a: &[Wire; 12],
  b: &[Wire; 12],
) -> [Wire; 12] {
  let a0: [Wire; 6] = a[0..6].try_into().unwrap();
  let a1: [Wire; 6] = a[6..12].try_into().unwrap();
  let b0: [Wire; 6] = b[0..6].try_into().unwrap();
  let b1: [Wire; 6] = b[6..12].try_into().unwrap();

  let v0 = fp6_mul_wires(cs, &a0, &b0);
  let v1 = fp6_mul_wires(cs, &a1, &b1);
  let v1_v = fp6_mul_v_wires(cs, &v1);
  let c0 = fp6_add_wires(cs, &v0, &v1_v);
  let a01 = fp6_add_wires(cs, &a0, &a1);
  let b01 = fp6_add_wires(cs, &b0, &b1);
  let s = fp6_mul_wires(cs, &a01, &b01);
  let c1a = fp6_sub_wires(cs, &s, &v0);
  let c1 = fp6_sub_wires(cs, &c1a, &v1);

  core::array::from_fn(|i| if i < 6 { c0[i] } else { c1[i - 6] })
}

fn fp12_sqr_wires(cs: &mut PlonkScsBuilder, a: &[Wire; 12]) -> [Wire; 12] {
  let a0: [Wire; 6] = a[0..6].try_into().unwrap();
  let a1: [Wire; 6] = a[6..12].try_into().unwrap();

  let ab = fp6_mul_wires(cs, &a0, &a1);
  let s0 = fp6_add_wires(cs, &a0, &a1);
  let a1_v = fp6_mul_v_wires(cs, &a1);
  let s1 = fp6_add_wires(cs, &a0, &a1_v);
  let prod = fp6_mul_wires(cs, &s0, &s1);
  let c0a = fp6_sub_wires(cs, &prod, &ab);
  let ab_v = fp6_mul_v_wires(cs, &ab);
  let c0 = fp6_sub_wires(cs, &c0a, &ab_v);
  let c1: [Wire; 6] = core::array::from_fn(|i| cs.scale(Fr::from(2u64), ab[i]));

  core::array::from_fn(|i| if i < 6 { c0[i] } else { c1[i - 6] })
}

fn fp12_mul_01245_wires(
  cs: &mut PlonkScsBuilder,
  a: &[Wire; 12],
  g: &[Wire; 10],
) -> [Wire; 12] {
  let a0: [Wire; 6] = a[0..6].try_into().unwrap();
  let a1: [Wire; 6] = a[6..12].try_into().unwrap();
  let g0: [Wire; 6] = g[0..6].try_into().unwrap();
  let g11 = [g[6], g[7]];
  let g12 = [g[8], g[9]];

  let v0 = fp6_mul_wires(cs, &a0, &g0);
  let v1 = fp6_mul_by_12_wires(cs, &a1, g11, g12);
  let v1_v = fp6_mul_v_wires(cs, &v1);
  let c0 = fp6_add_wires(cs, &v0, &v1_v);

  let g01: [Wire; 6] = [
    g0[0],
    g0[1],
    cs.add(g0[2], g11[0]),
    cs.add(g0[3], g11[1]),
    cs.add(g0[4], g12[0]),
    cs.add(g0[5], g12[1]),
  ];
  let a01 = fp6_add_wires(cs, &a0, &a1);
  let s = fp6_mul_wires(cs, &a01, &g01);
  let c1a = fp6_sub_wires(cs, &s, &v0);
  let c1 = fp6_sub_wires(cs, &c1a, &v1);

  core::array::from_fn(|i| if i < 6 { c0[i] } else { c1[i - 6] })
}

/// Exact integer `Fp12` multiplication over `Z[u, v, w] / (u^2+1, v^3-(1+u), w^2-v)`
/// matching the exact polynomial computed by `fp12_mul_wires` / `fp12_sqr_wires` /
/// `fp12_mul_01245_wires` (used on host to compute exact Euclidean quotients `Q`).
fn fp12_mul_signed_int(
  a: &[SignedBigInt; 12],
  b: &[SignedBigInt; 12],
) -> [SignedBigInt; 12] {
  let fp2_mul =
    |x: [&SignedBigInt; 2], y: [&SignedBigInt; 2]| -> [SignedBigInt; 2] {
      [x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]]
    };
  let fp2_xi = |x: &[SignedBigInt; 2]| -> [SignedBigInt; 2] {
    [&x[0] - &x[1], &x[0] + &x[1]]
  };
  let fp2_add = |x: &[SignedBigInt; 2],
                 y: &[SignedBigInt; 2]|
   -> [SignedBigInt; 2] { [&x[0] + &y[0], &x[1] + &y[1]] };
  let fp6_mul = |x: &[SignedBigInt], y: &[SignedBigInt]| -> [SignedBigInt; 6] {
    let x0 = [&x[0], &x[1]];
    let x1 = [&x[2], &x[3]];
    let x2 = [&x[4], &x[5]];
    let y0 = [&y[0], &y[1]];
    let y1 = [&y[2], &y[3]];
    let y2 = [&y[4], &y[5]];
    let c0 = fp2_add(
      &fp2_mul(x0, y0),
      &fp2_xi(&fp2_add(&fp2_mul(x1, y2), &fp2_mul(x2, y1))),
    );
    let c1 = fp2_add(
      &fp2_add(&fp2_mul(x0, y1), &fp2_mul(x1, y0)),
      &fp2_xi(&fp2_mul(x2, y2)),
    );
    let c2 =
      fp2_add(&fp2_add(&fp2_mul(x0, y2), &fp2_mul(x1, y1)), &fp2_mul(x2, y0));
    [
      c0[0].clone(),
      c0[1].clone(),
      c1[0].clone(),
      c1[1].clone(),
      c2[0].clone(),
      c2[1].clone(),
    ]
  };
  let v0 = fp6_mul(&a[0..6], &b[0..6]);
  let v1 = fp6_mul(&a[6..12], &b[6..12]);
  let v1_xi = fp2_xi(&[v1[4].clone(), v1[5].clone()]);
  let c0 = [
    &v0[0] + &v1_xi[0],
    &v0[1] + &v1_xi[1],
    &v0[2] + &v1[0],
    &v0[3] + &v1[1],
    &v0[4] + &v1[2],
    &v0[5] + &v1[3],
  ];
  let cross0 = fp6_mul(&a[0..6], &b[6..12]);
  let cross1 = fp6_mul(&a[6..12], &b[0..6]);
  let c1: [SignedBigInt; 6] = core::array::from_fn(|i| &cross0[i] + &cross1[i]);
  core::array::from_fn(
    |i| if i < 6 { c0[i].clone() } else { c1[i - 6].clone() },
  )
}

// ---------------------------------------------------------------------------
// Section 3: Affine BLS12-381 `G1` Validation + Exact Bowe `[x^2]P = -ψ(P)`
// ---------------------------------------------------------------------------

/// Validated BLS12-381 `G1` point in canonical affine representation
/// (`is_inf == 1 => x == 0 && y == 0`; `is_inf == 0 => y^2 == x^3 + 4 && r•P = O`).
#[derive(Clone, Copy, Debug)]
pub struct G1Var {
  pub x: FqVar,
  pub y: FqVar,
  pub is_inf: Wire,
}

impl G1Var {
  pub fn value(&self, cs: &PlonkScsBuilder) -> Option<G1Affine> {
    let inf = cs.value(self.is_inf)? == Fr::ONE;
    if inf {
      Some(G1Affine::identity())
    } else {
      Some(G1Affine::new_unchecked(self.x.value(cs)?, self.y.value(cs)?))
    }
  }
}

/// Affine point doubling on `y^2 = x^3 + 4` (`a = 0`) using fused Toom-5 + CRT,
/// taking precomputed `ex = x.toom5_eval(cs)` and returning `(x3, y3, ex3)` so
/// chains of doublings never re-evaluate Toom-5 on `x`!
/// 1. `2*λ*y - 3*x^2 == Q1*q` (zero remainder; proves `y != 0` on `y^2 = x^3 + 4`),
/// 2. `λ^2 - 2*x - x3 == Q2*q`,
/// 3. `λ*(x - x3) - y - y3 == Q3*q`.
fn g1_affine_double(
  cs: &mut PlonkScsBuilder,
  p: (FqVar, FqVar),
  ex: Toom5Eval,
) -> ((FqVar, FqVar), Toom5Eval) {
  let (x, y) = p;
  let lam_fq_opt = if cs.has_witness() {
    let xv = x.value(cs).unwrap();
    let yv = y.value(cs).unwrap();
    let two_y = yv + yv;
    match two_y.inverse() {
      Some(inv) => Some((xv * xv * Fq::from(3u64)) * inv),
      None => {
        cs.record_error("g1_affine_double hit y == 0");
        Some(Fq::ZERO)
      },
    }
  } else {
    None
  };
  let lam = FqVar::alloc_range_checked(cs, lam_fq_opt);

  let ey = y.toom5_eval(cs);
  let el = lam.toom5_eval(cs);

  // 1. 2*λ*y - 3*x^2 == 0 (mod q)
  let e_slope: [Wire; 9] = core::array::from_fn(|k| {
    let ly = cs.mul(el.evals[k], ey.evals[k]);
    let x2 = cs.mul(ex.evals[k], ex.evals[k]);
    cs.lin_comb(&[(ly, Fr::from(2u64)), (x2, -Fr::from(3u64))], Fr::ZERO)
  });
  let cols_slope = toom5_interp_7(cs, &e_slope);
  let ly_r = cs.mul(lam.mod_r, y.mod_r);
  let x2_r = cs.mul(x.mod_r, x.mod_r);
  let slope_r =
    cs.lin_comb(&[(ly_r, Fr::from(2u64)), (x2_r, -Fr::from(3u64))], Fr::ZERO);
  let slope_int = if cs.has_witness() {
    let xi = x.host_int(cs).unwrap();
    let yi = y.host_int(cs).unwrap();
    let li = lam.host_int(cs).unwrap();
    Some(SignedBigInt::from(2) * &li * &yi - SignedBigInt::from(3) * &xi * &xi)
  } else {
    None
  };
  let _ = reduce_poly7_crt(cs, &cols_slope, slope_r, slope_int.as_ref(), true);

  // 2. x3 = λ^2 - 2*x (mod q)
  let e_l2: [Wire; 9] =
    core::array::from_fn(|k| cs.mul(el.evals[k], el.evals[k]));
  let mut cols_x3 = toom5_interp_7(cs, &e_l2);
  for (col, &x_limb) in cols_x3.iter_mut().zip(&x.limbs) {
    *col = cs.lin_comb(&[(*col, Fr::ONE), (x_limb, -Fr::from(2u64))], Fr::ZERO);
  }
  let l2_r = cs.mul(lam.mod_r, lam.mod_r);
  let x3_r =
    cs.lin_comb(&[(l2_r, Fr::ONE), (x.mod_r, -Fr::from(2u64))], Fr::ZERO);
  let x3_int = if cs.has_witness() {
    let xi = x.host_int(cs).unwrap();
    let li = lam.host_int(cs).unwrap();
    Some(&li * &li - SignedBigInt::from(2) * &xi)
  } else {
    None
  };
  let x3 = reduce_poly7_crt(cs, &cols_x3, x3_r, x3_int.as_ref(), false)
    .expect("x3 remainder");

  // 3. y3 = λ*(x - x3) - y (mod q)
  let ex3 = x3.toom5_eval(cs);
  let e_y3: [Wire; 9] = core::array::from_fn(|k| {
    let dx = cs.sub(ex.evals[k], ex3.evals[k]);
    cs.mul(el.evals[k], dx)
  });
  let mut cols_y3 = toom5_interp_7(cs, &e_y3);
  for (col, &y_limb) in cols_y3.iter_mut().zip(&y.limbs) {
    *col = cs.sub(*col, y_limb);
  }
  let dx_r = cs.sub(x.mod_r, x3.mod_r);
  let ldx_r = cs.mul(lam.mod_r, dx_r);
  let y3_r = cs.sub(ldx_r, y.mod_r);
  let y3_int = if cs.has_witness() {
    let xi = x.host_int(cs).unwrap();
    let yi = y.host_int(cs).unwrap();
    let li = lam.host_int(cs).unwrap();
    let x3i = x3.host_int(cs).unwrap();
    Some(&li * (&xi - &x3i) - &yi)
  } else {
    None
  };
  let y3 = reduce_poly7_crt(cs, &cols_y3, y3_r, y3_int.as_ref(), false)
    .expect("y3 remainder");

  ((x3, y3), ex3)
}

/// Affine point addition `(x1, y1) + (x2, y2)` with explicit `x2 ≢ x1 (mod q)`
/// soundness guard (`dx_inv * (x2 - x1) ≡ 1 (mod q)`), reusing precomputed
/// `ex1` and `ex2` and returning `(x3, y3, ex3)`.
fn g1_affine_add(
  cs: &mut PlonkScsBuilder,
  p1: (FqVar, FqVar),
  ex1: Toom5Eval,
  p2: (FqVar, FqVar),
  ex2: Toom5Eval,
) -> ((FqVar, FqVar), Toom5Eval) {
  let (x1, y1) = p1;
  let (x2, y2) = p2;
  let (dx_inv_opt, lam_opt) = if cs.has_witness() {
    let x1v = x1.value(cs).unwrap();
    let y1v = y1.value(cs).unwrap();
    let x2v = x2.value(cs).unwrap();
    let y2v = y2.value(cs).unwrap();
    match (x2v - x1v).inverse() {
      Some(inv) => (Some(inv), Some((y2v - y1v) * inv)),
      None => {
        cs.record_error("g1_affine_add hit x1 == x2 (mod q)");
        (Some(Fq::ZERO), Some(Fq::ZERO))
      },
    }
  } else {
    (None, None)
  };
  let dx_inv = FqVar::alloc_range_checked(cs, dx_inv_opt);
  let lam = FqVar::alloc_range_checked(cs, lam_opt);

  let edx: [Wire; 9] =
    core::array::from_fn(|k| cs.sub(ex2.evals[k], ex1.evals[k]));
  let edx_inv = dx_inv.toom5_eval(cs);
  let el = lam.toom5_eval(cs);
  let dx_r = cs.sub(x2.mod_r, x1.mod_r);

  // 1. dx_inv * (x2 - x1) - 1 == 0 (mod q) (strictly proves x1 ≢ x2 mod q!)
  let e_chk: [Wire; 9] =
    core::array::from_fn(|k| cs.mul(edx_inv.evals[k], edx[k]));
  let mut cols_chk = toom5_interp_7(cs, &e_chk);
  cols_chk[0] = cs.lin_comb(&[(cols_chk[0], Fr::ONE)], -Fr::ONE);
  let chk_r_mul = cs.mul(dx_inv.mod_r, dx_r);
  let chk_r = cs.lin_comb(&[(chk_r_mul, Fr::ONE)], -Fr::ONE);
  let chk_int = if cs.has_witness() {
    let x1i = x1.host_int(cs).unwrap();
    let x2i = x2.host_int(cs).unwrap();
    let invi = dx_inv.host_int(cs).unwrap();
    Some(&invi * (&x2i - &x1i) - SignedBigInt::from(1))
  } else {
    None
  };
  let _ = reduce_poly7_crt(cs, &cols_chk, chk_r, chk_int.as_ref(), true);

  // 2. λ * (x2 - x1) - (y2 - y1) == 0 (mod q)
  let e_sl: [Wire; 9] = core::array::from_fn(|k| cs.mul(el.evals[k], edx[k]));
  let mut cols_sl = toom5_interp_7(cs, &e_sl);
  for ((col, &y2_limb), &y1_limb) in
    cols_sl.iter_mut().zip(&y2.limbs).zip(&y1.limbs)
  {
    *col = cs.lin_comb(
      &[(*col, Fr::ONE), (y2_limb, -Fr::ONE), (y1_limb, Fr::ONE)],
      Fr::ZERO,
    );
  }
  let ldx_r = cs.mul(lam.mod_r, dx_r);
  let sl_r = cs.lin_comb(
    &[(ldx_r, Fr::ONE), (y2.mod_r, -Fr::ONE), (y1.mod_r, Fr::ONE)],
    Fr::ZERO,
  );
  let sl_int = if cs.has_witness() {
    let x1i = x1.host_int(cs).unwrap();
    let x2i = x2.host_int(cs).unwrap();
    let y1i = y1.host_int(cs).unwrap();
    let y2i = y2.host_int(cs).unwrap();
    let li = lam.host_int(cs).unwrap();
    Some(&li * (&x2i - &x1i) - (&y2i - &y1i))
  } else {
    None
  };
  let _ = reduce_poly7_crt(cs, &cols_sl, sl_r, sl_int.as_ref(), true);

  // 3. x3 = λ^2 - x1 - x2 (mod q)
  let e_l2: [Wire; 9] =
    core::array::from_fn(|k| cs.mul(el.evals[k], el.evals[k]));
  let mut cols_x3 = toom5_interp_7(cs, &e_l2);
  for ((col, &x1_limb), &x2_limb) in
    cols_x3.iter_mut().zip(&x1.limbs).zip(&x2.limbs)
  {
    *col = cs.lin_comb(
      &[(*col, Fr::ONE), (x1_limb, -Fr::ONE), (x2_limb, -Fr::ONE)],
      Fr::ZERO,
    );
  }
  let l2_r = cs.mul(lam.mod_r, lam.mod_r);
  let x3_r = cs.lin_comb(
    &[(l2_r, Fr::ONE), (x1.mod_r, -Fr::ONE), (x2.mod_r, -Fr::ONE)],
    Fr::ZERO,
  );
  let x3_int = if cs.has_witness() {
    let x1i = x1.host_int(cs).unwrap();
    let x2i = x2.host_int(cs).unwrap();
    let li = lam.host_int(cs).unwrap();
    Some(&li * &li - &x1i - &x2i)
  } else {
    None
  };
  let x3 = reduce_poly7_crt(cs, &cols_x3, x3_r, x3_int.as_ref(), false)
    .expect("add x3 remainder");

  // 4. y3 = λ*(x1 - x3) - y1 (mod q)
  let ex3 = x3.toom5_eval(cs);
  let e_y3: [Wire; 9] = core::array::from_fn(|k| {
    let d = cs.sub(ex1.evals[k], ex3.evals[k]);
    cs.mul(el.evals[k], d)
  });
  let mut cols_y3 = toom5_interp_7(cs, &e_y3);
  for (col, &y1_limb) in cols_y3.iter_mut().zip(&y1.limbs) {
    *col = cs.sub(*col, y1_limb);
  }
  let d_r = cs.sub(x1.mod_r, x3.mod_r);
  let ld_r = cs.mul(lam.mod_r, d_r);
  let y3_r = cs.sub(ld_r, y1.mod_r);
  let y3_int = if cs.has_witness() {
    let x1i = x1.host_int(cs).unwrap();
    let y1i = y1.host_int(cs).unwrap();
    let x3i = x3.host_int(cs).unwrap();
    let li = lam.host_int(cs).unwrap();
    Some(&li * (&x1i - &x3i) - &y1i)
  } else {
    None
  };
  let y3 = reduce_poly7_crt(cs, &cols_y3, y3_r, y3_int.as_ref(), false)
    .expect("add y3 remainder");

  ((x3, y3), ex3)
}

/// Compute `[|x|] P` on a prime-order non-identity affine point `P`
/// (`63` doublings + `5` additions for `|x| = 0xd201000000010000`), reusing
/// `Toom5Eval` of `x` across every step.
fn g1_affine_mul_x(
  cs: &mut PlonkScsBuilder,
  base: (FqVar, FqVar),
  e_base_x: Toom5Eval,
) -> ((FqVar, FqVar), Toom5Eval) {
  let mut acc = base;
  let mut e_acc_x = e_base_x;
  for bit_pos in (0..63).rev() {
    (acc, e_acc_x) = g1_affine_double(cs, acc, e_acc_x);
    if ((BLS_X_ABS >> bit_pos) & 1) == 1 {
      (acc, e_acc_x) = g1_affine_add(cs, acc, e_acc_x, base, e_base_x);
    }
  }
  (acc, e_acc_x)
}

/// Allocate and strictly validate a real 381-bit BLS12-381 `G1` point:
/// 1. Canonical `< q` coordinates via 381-bit decomposition, returning exact
///    99-byte `g1PointL7ToBytes` (`x(49B) || y(49B) || isInf(1B)`) for BLAKE3;
/// 2. Strict boolean `isInf ∈ {0, 1}` with `isInf == 1 => x == 0 && y == 0`;
/// 3. Exact curve equation `y^2 == x^3 + 4 (mod q)` (forbidding finite `(0, 0)`);
/// 4. Exact Bowe 2019/814 prime-order subgroup check `[x^2]P == (β·P.x, -P.y)`
///    rejecting every non-subgroup torsion point (including `(0, 2)` and `(4, y)`).
pub fn alloc_validated_g1_with_l7_bytes(
  cs: &mut PlonkScsBuilder,
  point: Option<G1Affine>,
) -> (G1Var, [ByteBits; 99]) {
  let (x_opt, y_opt, inf_opt) = match point {
    Some(p) if p.is_zero() => (Some(Fq::ZERO), Some(Fq::ZERO), Some(true)),
    Some(p) => (Some(p.x), Some(p.y), Some(false)),
    None => (None, None, None),
  };

  let (x, x_bytes) = FqVar::alloc_canonical_with_fq7_bytes(cs, x_opt);
  let (y, y_bytes) = FqVar::alloc_canonical_with_fq7_bytes(cs, y_opt);
  let is_inf = cs.alloc_bool(|| inf_opt.unwrap());

  // Enforce `is_inf == 1 => x == 0 && y == 0`.
  let zero = cs.zero();
  for i in 0..NUM_LIMBS {
    cs.enforce_mul(is_inf, x.limbs[i], zero, "g1 inf => x == 0");
    cs.enforce_mul(is_inf, y.limbs[i], zero, "g1 inf => y == 0");
  }

  // Mux with G1 generator when `is_inf == 1` so curve & Bowe checks always run
  // on a non-identity point without branching.
  let g1_gen = G1Affine::generator();
  let gen_x = FqVar::constant(cs, g1_gen.x);
  let gen_y = FqVar::constant(cs, g1_gen.y);
  let cx = FqVar::select(cs, is_inf, &x, &gen_x);
  let cy = FqVar::select(cs, is_inf, &y, &gen_y);

  // Curve equation: `cy^2 - cx^3 - 4 == 0 (mod q)`.
  let ecx = cx.toom5_eval(cs);
  let e_cx2: [Wire; 9] =
    core::array::from_fn(|k| cs.mul(ecx.evals[k], ecx.evals[k]));
  let cols_cx2 = toom5_interp_7(cs, &e_cx2);
  let cx2_r = cs.mul(cx.mod_r, cx.mod_r);
  let cx2_int = if cs.has_witness() {
    let cxi = cx.host_int(cs).unwrap();
    Some(&cxi * &cxi)
  } else {
    None
  };
  let cx2 = reduce_poly7_crt(cs, &cols_cx2, cx2_r, cx2_int.as_ref(), false)
    .expect("cx2 remainder");
  let ecx2 = cx2.toom5_eval(cs);
  let ecy = cy.toom5_eval(cs);
  let e_curve: [Wire; 9] = core::array::from_fn(|k| {
    let y2 = cs.mul(ecy.evals[k], ecy.evals[k]);
    let x3 = cs.mul(ecx2.evals[k], ecx.evals[k]);
    cs.sub(y2, x3)
  });
  let mut cols_curve = toom5_interp_7(cs, &e_curve);
  cols_curve[0] = cs.lin_comb(&[(cols_curve[0], Fr::ONE)], -Fr::from(4u64));
  let y2_r = cs.mul(cy.mod_r, cy.mod_r);
  let x3_r = cs.mul(cx2.mod_r, cx.mod_r);
  let curve_r =
    cs.lin_comb(&[(y2_r, Fr::ONE), (x3_r, -Fr::ONE)], -Fr::from(4u64));
  let curve_int = if cs.has_witness() {
    let cxi = cx.host_int(cs).unwrap();
    let cx2i = cx2.host_int(cs).unwrap();
    let cyi = cy.host_int(cs).unwrap();
    Some(&cyi * &cyi - &cx2i * &cxi - SignedBigInt::from(4))
  } else {
    None
  };
  let _ = reduce_poly7_crt(cs, &cols_curve, curve_r, curve_int.as_ref(), true);

  // Bowe 2019/814 prime-order subgroup check: `[x^2]P == (β·P.x, -P.y)`.
  let (x_p, e_xp_x) = g1_affine_mul_x(cs, (cx, cy), ecx);
  let (x2_p, _) = g1_affine_mul_x(cs, x_p, e_xp_x);
  let beta = bls_g1_endo_beta();
  let psi_x = fq_const_linear_comb(cs, &[(beta, &cx)], Fq::ZERO);
  x2_p.0.enforce_equal_mod_q(cs, &psi_x);

  // Enforce `x2_p.y + cy == 0 (mod q)`.
  let sum_y_cols: [Wire; 7] = core::array::from_fn(|i| {
    if i < NUM_LIMBS { cs.add(x2_p.1.limbs[i], cy.limbs[i]) } else { cs.zero() }
  });
  let sum_y_r = cs.add(x2_p.1.mod_r, cy.mod_r);
  let sum_y_int = if cs.has_witness() {
    Some(x2_p.1.host_int(cs).unwrap() + cy.host_int(cs).unwrap())
  } else {
    None
  };
  let _ = reduce_poly7_crt(cs, &sum_y_cols, sum_y_r, sum_y_int.as_ref(), true);

  // Build exact 99-byte `g1PointL7ToBytes`: x(49B) || y(49B) || isInf(1B).
  let inf_byte = ByteBits {
    bits_le: [
      Bit::Var(is_inf),
      Bit::Const(false),
      Bit::Const(false),
      Bit::Const(false),
      Bit::Const(false),
      Bit::Const(false),
      Bit::Const(false),
      Bit::Const(false),
    ],
  };
  let g1_bytes: [ByteBits; 99] = core::array::from_fn(|i| {
    if i < 49 {
      x_bytes[i]
    } else if i < 98 {
      y_bytes[i - 49]
    } else {
      inf_byte
    }
  });

  (G1Var { x, y, is_inf }, g1_bytes)
}

// ---------------------------------------------------------------------------
// Section 4: Hardcoded-Line Merged-Final-Exp BLS12-381 2-Pairing Verifier
// ---------------------------------------------------------------------------

/// One normalized BLS12-381 M-type G2 line `L(P) = 1 + (k1*Px)*v + (k4*Py)*v*w`,
/// obtained from `ark_bls12_381` `(c0, c1, c2)` by dividing by `c0 ∈ Fp2*`.
#[derive(Clone, Copy, Debug)]
pub struct NormalizedLine {
  pub k1: Fq2,
  pub k4: Fq2,
}

/// Compile-time hardcoded 63-step optimal Ate Miller schedule for a fixed pair
/// of authenticated BLS12-381 `G2` anchors `[Q0, Q1]`.
#[derive(Clone, Debug)]
pub struct FixedTwoPairSchedule {
  /// 63 entries corresponding to bits `62..=0` of `|x| = 0xd201000000010000`:
  /// `(double_line_0, double_line_1, Option<(add_line_0, add_line_1)>)`.
  pub steps: Vec<(
    NormalizedLine,
    NormalizedLine,
    Option<(NormalizedLine, NormalizedLine)>,
  )>,
}

/// Build and validate the compile-time normalized G2 line schedule for `[q0, q1]`.
pub fn build_fixed_two_pair_schedule(
  q0: G2Affine,
  q1: G2Affine,
) -> Result<FixedTwoPairSchedule, String> {
  for (idx, q) in [q0, q1].iter().enumerate() {
    if q.is_zero()
      || !q.is_on_curve()
      || !q.is_in_correct_subgroup_assuming_on_curve()
    {
      return Err(format!(
        "BLS12-381 G2 anchor {idx} is not a nonzero prime-order subgroup point"
      ));
    }
  }
  let p0 = G2Prepared::<BlsConfig>::from(q0);
  let p1 = G2Prepared::<BlsConfig>::from(q1);

  let norm = |(c0, c1, c2): (Fq2, Fq2, Fq2)| -> Result<NormalizedLine, String> {
    let inv =
      c0.inverse().ok_or("degenerate BLS12-381 G2 line with c0 == 0")?;
    Ok(NormalizedLine { k1: c1 * inv, k4: c2 * inv })
  };

  let mut steps = Vec::with_capacity(63);
  let mut cursor = 0usize;
  for bit in BitIteratorBE::without_leading_zeros(BlsConfig::X).skip(1) {
    let l0_d = norm(p0.ell_coeffs[cursor])?;
    let l1_d = norm(p1.ell_coeffs[cursor])?;
    cursor += 1;
    let add_opt = if bit {
      let l0_a = norm(p0.ell_coeffs[cursor])?;
      let l1_a = norm(p1.ell_coeffs[cursor])?;
      cursor += 1;
      Some((l0_a, l1_a))
    } else {
      None
    };
    steps.push((l0_d, l1_d, add_opt));
  }
  if cursor != p0.ell_coeffs.len() || cursor != p1.ell_coeffs.len() {
    return Err("BLS12-381 G2 prepared line count mismatch".into());
  }
  assert_eq!(steps.len(), 63);
  Ok(FixedTwoPairSchedule { steps })
}

/// Evaluate the normalized 2-pair BLS12-381 Miller loop on the host (matching
/// our in-circuit normalized lines bit-for-bit, differing from `ark_bls12_381`
/// only by a non-zero `Fp2* ⊂ Fp6*` constant that vanishes under final exp).
pub fn eval_normalized_two_pair_host(
  sched: &FixedTwoPairSchedule,
  a: G1Affine,
  b: G1Affine,
) -> Fq12 {
  let (ax, ay) = if a.is_zero() { (Fq::ZERO, Fq::ZERO) } else { (a.x, a.y) };
  let (bx, by) = if b.is_zero() { (Fq::ZERO, Fq::ZERO) } else { (b.x, b.y) };

  let eval_pair = |l0: NormalizedLine, l1: NormalizedLine| -> Fq12 {
    let mut u1 = l0.k1;
    u1.mul_assign_by_fp(&ax);
    let mut u4 = l0.k4;
    u4.mul_assign_by_fp(&ay);
    let mut v1 = l1.k1;
    v1.mul_assign_by_fp(&bx);
    let mut v4 = l1.k4;
    v4.mul_assign_by_fp(&by);
    let xi = Fq2::new(Fq::ONE, Fq::ONE);
    let g00 = Fq2::ONE + xi * (u4 * v4);
    let g01 = u1 + v1;
    let g02 = u1 * v1;
    let g11 = u4 + v4;
    let g12 = u1 * v4 + u4 * v1;
    Fq12::new(Fq6::new(g00, g01, g02), Fq6::new(Fq2::ZERO, g11, g12))
  };

  let mut f = Fq12::ONE;
  for &(l0_d, l1_d, add_opt) in &sched.steps {
    f.square_in_place();
    f *= eval_pair(l0_d, l1_d);
    if let Some((l0_a, l1_a)) = add_opt {
      f *= eval_pair(l0_a, l1_a);
    }
  }
  f.conjugate_in_place();
  f
}

fn modinv_biguint(a: &BigUint, m: &BigUint) -> BigUint {
  let (mut old_r, mut r) = (
    SignedBigInt::from_biguint(Sign::Plus, a % m),
    SignedBigInt::from_biguint(Sign::Plus, m.clone()),
  );
  let (mut old_s, mut s) = (SignedBigInt::from(1), SignedBigInt::from(0));
  while r != SignedBigInt::from(0) {
    let q = &old_r / &r;
    let nr = &old_r - &q * &r;
    old_r = std::mem::replace(&mut r, nr);
    let ns = &old_s - &q * &s;
    old_s = std::mem::replace(&mut s, ns);
  }
  assert_eq!(old_r, SignedBigInt::from(1), "not invertible mod m");
  let m_int = SignedBigInt::from_biguint(Sign::Plus, m.clone());
  (((old_s % &m_int) + &m_int) % &m_int).to_biguint().unwrap()
}

/// Compute exact BLS12-381 merged final-exponentiation witness `(d ∈ Fp12*, s ∈ Fp6*)`
/// satisfying `f * s * d^{q + |x|} == 1` via Hilbert's Theorem 90.
///
/// Works for 100% of valid pairings (including `f = 1` from `(O, O)`), and
/// returns `Err` whenever `f^{(q^12 - 1)/r} != 1`.
pub fn compute_final_exp_witness(f: Fq12) -> Result<(Fq12, Fq6), String> {
  if f.is_zero() {
    return Err("Miller loop output f == 0".into());
  }
  let mut f_conj = f;
  f_conj.conjugate_in_place();
  let f1 = f_conj * f.inverse().ok_or("f not invertible")?;

  let q = fq_mod_biguint();
  let r = fr_mod_biguint();
  let q6p1 = q.pow(6) + 1u8;
  debug_assert!((&q6p1 % r) == BigUint::from(0u8));
  let m = &q6p1 / r;
  let lambda = q + BigUint::from(BLS_X_ABS);
  let e = modinv_biguint(&lambda, &m);

  // c0 = f1^{lambda^{-1} mod M} satisfies c0^{q + |x|} == f1 iff f^{(q^12-1)/r} == 1.
  let c0 = f1.pow(e.to_u64_digits());
  let mut c0_q = c0;
  c0_q.frobenius_map_in_place(1);
  if c0_q * c0.pow([BLS_X_ABS]) != f1 {
    return Err(
      "BLS12-381 pairing equation does not hold (f^((q^12-1)/r) != 1)".into(),
    );
  }

  // Hilbert's Theorem 90: find c ∈ Fp12* with conj(c) / c == c0.
  let neg_one = -Fq12::ONE;
  let c = if c0 == neg_one {
    // w satisfies conj(w) / w = -w / w = -1.
    Fq12::new(Fq6::ZERO, Fq6::ONE)
  } else {
    let mut c0_conj = c0;
    c0_conj.conjugate_in_place();
    Fq12::ONE + c0_conj
  };

  let d = c.inverse().ok_or("Hilbert 90 c == 0")?;
  let mut c_q = c;
  c_q.frobenius_map_in_place(1);
  let c_lam = c_q * c.pow([BLS_X_ABS]);
  let s_fp12 = c_lam * f.inverse().unwrap();
  if !s_fp12.c1.is_zero() || s_fp12.c0.is_zero() {
    return Err("internal error: Hilbert 90 residue s not in Fp6*".into());
  }
  let s = s_fp12.c0;

  // Verify exact identity `f * s * d^{q + |x|} == 1`.
  let mut d_q = d;
  d_q.frobenius_map_in_place(1);
  let check = f * Fq12::new(s, Fq6::ZERO) * d_q * d.pow([BLS_X_ABS]);
  if !check.is_one() {
    return Err(
      "internal error: BLS12-381 final exp witness identity failed".into(),
    );
  }
  Ok((d, s))
}

/// Precomputed point coordinate products for combined 2-line evaluation.
/// Note: because validated infinity points have `(x, y) == (0, 0)`, all 4
/// products automatically vanish at infinity, making `L(O) == 1` with zero muxes!
struct MillerPrecomp {
  ax: FqVar,
  ay: FqVar,
  bx: FqVar,
  by: FqVar,
  ax_bx: FqVar,
  ax_by: FqVar,
  ay_bx: FqVar,
  ay_by: FqVar,
}

impl MillerPrecomp {
  fn new(cs: &mut PlonkScsBuilder, p0: &G1Var, p1: &G1Var) -> Self {
    let ax_bx = p0.x.mul(cs, &p1.x);
    let ax_by = p0.x.mul(cs, &p1.y);
    let ay_bx = p0.y.mul(cs, &p1.x);
    let ay_by = p0.y.mul(cs, &p1.y);
    Self { ax: p0.x, ay: p0.y, bx: p1.x, by: p1.y, ax_bx, ax_by, ay_bx, ay_by }
  }
}

/// Evaluate the product `L0(P0) * L1(P1)` of two normalized BLS12-381 M-type
/// lines into its 5 non-zero `Fp2` slots `(g0 = (g00, g01, g02), g11, g12)`
/// using ZERO variable×variable multiplications (only 10 `fq_const_linear_comb`s)!
fn eval_line_pair_01245(
  cs: &mut PlonkScsBuilder,
  pre: &MillerPrecomp,
  l0: NormalizedLine,
  l1: NormalizedLine,
) -> (Fp6Var, Fp2Var, Fp2Var) {
  let xi = Fq2::new(Fq::ONE, Fq::ONE);
  let c00 = xi * l0.k4 * l1.k4;
  let c02 = l0.k1 * l1.k1;
  let c12_a = l0.k1 * l1.k4;
  let c12_b = l0.k4 * l1.k1;

  // g00 = 1 + (xi * k4 * m4) * (ay * by)
  let g00 = Fp2Var {
    c0: fq_const_linear_comb(cs, &[(c00.c0, &pre.ay_by)], Fq::ONE),
    c1: fq_const_linear_comb(cs, &[(c00.c1, &pre.ay_by)], Fq::ZERO),
  };
  // g01 = k1 * ax + m1 * bx
  let g01 = Fp2Var {
    c0: fq_const_linear_comb(
      cs,
      &[(l0.k1.c0, &pre.ax), (l1.k1.c0, &pre.bx)],
      Fq::ZERO,
    ),
    c1: fq_const_linear_comb(
      cs,
      &[(l0.k1.c1, &pre.ax), (l1.k1.c1, &pre.bx)],
      Fq::ZERO,
    ),
  };
  // g02 = (k1 * m1) * (ax * bx)
  let g02 = Fp2Var {
    c0: fq_const_linear_comb(cs, &[(c02.c0, &pre.ax_bx)], Fq::ZERO),
    c1: fq_const_linear_comb(cs, &[(c02.c1, &pre.ax_bx)], Fq::ZERO),
  };
  // g11 = k4 * ay + m4 * by
  let g11 = Fp2Var {
    c0: fq_const_linear_comb(
      cs,
      &[(l0.k4.c0, &pre.ay), (l1.k4.c0, &pre.by)],
      Fq::ZERO,
    ),
    c1: fq_const_linear_comb(
      cs,
      &[(l0.k4.c1, &pre.ay), (l1.k4.c1, &pre.by)],
      Fq::ZERO,
    ),
  };
  // g12 = (k1 * m4) * (ax * by) + (k4 * m1) * (ay * bx)
  let g12 = Fp2Var {
    c0: fq_const_linear_comb(
      cs,
      &[(c12_a.c0, &pre.ax_by), (c12_b.c0, &pre.ay_bx)],
      Fq::ZERO,
    ),
    c1: fq_const_linear_comb(
      cs,
      &[(c12_a.c1, &pre.ax_by), (c12_b.c1, &pre.ay_bx)],
      Fq::ZERO,
    ),
  };

  (Fp6Var { c0: g00, c1: g01, c2: g02 }, g11, g12)
}

/// Enforce the real 381-bit BLS12-381 2-pairing equation
/// `e(p0, q0) * e(p1, q1) == 1` in PLONK-SCS using:
/// - compile-time hardcoded normalized G2 lines for `(q0, q1)`,
/// - single 63-step Miller loop merged with `conj(d)^{|x|}`,
/// - exact `Fp6*`-scaled final exponentiation check `conj(acc) * s * d^q == 1`,
///   which automatically enforces `f != 0`, `s != 0`, `d != 0`, and
///   `f^{(q^12 - 1)/r} == 1` with zero inversions in-circuit!
pub fn verify_bls12_381_two_pairing(
  cs: &mut PlonkScsBuilder,
  p0: &G1Var,
  p1: &G1Var,
  sched: &FixedTwoPairSchedule,
) {
  let (d_opt, s_opt) = if cs.has_witness() {
    let a = p0.value(cs).unwrap_or_else(G1Affine::identity);
    let b = p1.value(cs).unwrap_or_else(G1Affine::identity);
    let f_host = eval_normalized_two_pair_host(sched, a, b);
    match compute_final_exp_witness(f_host) {
      Ok((d, s)) => (Some(d), Some(s)),
      Err(err) => {
        cs.record_error(err);
        (Some(Fq12::ONE), Some(Fq6::ONE))
      },
    }
  } else {
    (None, None)
  };

  // `d` and `s` are existential final-exp witnesses entering only modular
  // arithmetic mod `q`, so 5×80-bit range-checked allocation (`< 2^384`) is
  // 100% sound (and saves 18,414 rows vs 381-bit canonical decomposition).
  let d = Fp12Var::alloc_range_checked(cs, d_opt);
  let s = Fp6Var::alloc_range_checked(cs, s_opt);
  let d_conj = d.conj(cs);
  let d_conj_fq = d_conj.to_fq_array();
  let d_conj_toom: [Toom5Eval; 12] =
    core::array::from_fn(|i| d_conj_fq[i].toom5_eval(cs));

  let pre = MillerPrecomp::new(cs, p0, p1);

  // Merged 63-step Miller loop + conj(d)^{|x|} (leading bit 63 = 1 -> init acc = conj(d)).
  let mut acc = d_conj;
  for &(l0_d, l1_d, add_opt) in &sched.steps {
    acc = acc.square(cs);
    let (g0, g11, g12) = eval_line_pair_01245(cs, &pre, l0_d, l1_d);
    acc = acc.mul_by_01245(cs, &g0, &g11, &g12);
    if let Some((l0_a, l1_a)) = add_opt {
      let (a0, a11, a12) = eval_line_pair_01245(cs, &pre, l0_a, l1_a);
      acc = acc.mul_by_01245(cs, &a0, &a11, &a12);
      acc = acc.mul_with_rhs_toom(cs, &d_conj, &d_conj_toom);
    }
  }

  // After loop: acc == f_raw * conj(d)^{|x|}, so conj(acc) == f * d^{|x|}.
  let acc_conj = acc.conj(cs);
  let d_q = d.frobenius_map_1(cs);
  let prod = acc_conj.mul(cs, &d_q).mul_by_fp6(cs, &s);
  prod.enforce_one(cs);
}

/// Sanity check helper for tests: check `Bls12_381::multi_pairing` matches our
/// normalized schedule final exponentiation on arbitrary `(a, b, q0, q1)`.
#[cfg(test)]
pub(super) fn check_host_pairing_matches_arkworks(
  a: G1Affine,
  b: G1Affine,
  q0: G2Affine,
  q1: G2Affine,
) {
  use ark_bls12_381::Bls12_381;
  use ark_ec::pairing::Pairing;
  let sched = build_fixed_two_pair_schedule(q0, q1).expect("valid anchors");
  let f_norm = eval_normalized_two_pair_host(&sched, a, b);
  let ark_ok = Bls12_381::multi_pairing([a, b], [q0, q1]).0.is_one();
  let norm_ok = compute_final_exp_witness(f_norm).is_ok();
  assert_eq!(ark_ok, norm_ok);
}

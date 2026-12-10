//! 4×64-bit non-native BN254 field, tower, curve, MSM, and 2-pairing R1CS
//! gadgets over BN254 `Fr` (`commitments = 0`).
//!
//! Architecture:
//! - [`FqVar`]: 4×64-bit limbs with invariant `limbs[0..3] < 2^64`,
//!   `limbs[3] < 2^62` (`< 2^254`), using CRT (`mod 2^256` with paired 128-bit
//!   carries + `mod r`) for `Fq` multiplication and fused G1 curve relations.
//! - [`Fp12Var`]: direct 12-coordinate fused `Fp12` arithmetic using 7-mul
//!   Toom-4 unreduced 4×4 limb polynomial multiplication + exact 3-carry
//!   integer reduction modulo `p` (zero intermediate `Fq` reductions inside
//!   `Fp12::mul`, `Fp12::sqr`, and sparse `mul_by_01234`).
//! - [`G1Var`]: strict on-curve + canonical infinity validation, incomplete
//!   affine add (with explicit `x1 ≢ x2 mod p` soundness guard) and double,
//!   complete affine add, 8-bit offset-shifted fixed-base windowed MSM, and
//!   GLV-decomposed signed-digit grouped variable-base MSM.
//! - [`verify_two_pairing`]: optimal Ate 2-pairing Miller loop over hardcoded
//!   constant G2 lines (for `vk.g2` and `vk.tau_g2`) merged directly with
//!   `d^{6x+2}`, completing the witness-hinted Novakovic–Eagen / Onuki–Aoki
//!   final exponentiation check `f · w_k · d^λ = 1` with fixed `d = 3` BN254
//!   residue table `w_k = ζ_27^k ∈ Fp6*` (`λ = 6x + 2 + p - p^2 + p^3`).

use super::r1cs_builder::{
  Lc, R1csBuilder, Sha256Byte, bits_le_254_to_be_bytes,
  fq_modulus_minus_one_bits_le,
};
use ark_bn254::{
  Config as Bn254Config, Fq, Fq2, Fq6, Fq12, Fr, G1Affine, G1Projective,
  G2Affine,
};
use ark_ec::{
  AffineRepr, CurveGroup, PrimeGroup,
  bn::{BnConfig, G2Prepared},
};
use ark_ff::{AdditiveGroup, BigInteger, Field, PrimeField, Zero};
use num_bigint::{BigInt as SignedBigInt, BigUint, Sign};
use std::sync::OnceLock;

// ---------------------------------------------------------------------------
// Section 1: BN254 Constants & Host Helpers
// ---------------------------------------------------------------------------

/// `2^64` in BN254 `Fr`.
fn fr_two_64() -> Fr {
  Fr::from(1u128 << 64)
}

/// `2^128` in BN254 `Fr`.
fn fr_two_128() -> Fr {
  let t = fr_two_64();
  t * t
}

/// `[1, 2^64, 2^128, 2^192]` in BN254 `Fr`.
fn fr_limb_weights() -> [Fr; 4] {
  let w1 = fr_two_64();
  let w2 = w1 * w1;
  let w3 = w2 * w1;
  [Fr::ONE, w1, w2, w3]
}

/// BN254 base field modulus `p` as four little-endian `u64` limbs.
const FQ_MOD_LIMBS: [u64; 4] = Fq::MODULUS.0;

/// BN254 base field modulus `p` reduced modulo `r` in `Fr`.
fn fq_mod_in_fr() -> Fr {
  Fr::from_le_bytes_mod_order(&Fq::MODULUS.to_bytes_le())
}

/// BN254 base field modulus `p` as [`BigUint`].
fn fq_mod_biguint() -> BigUint {
  BigUint::from_bytes_le(&Fq::MODULUS.to_bytes_le())
}

/// BN254 base field modulus `p` as signed [`SignedBigInt`].
fn fq_mod_bigint() -> SignedBigInt {
  SignedBigInt::from(fq_mod_biguint())
}

/// BN254 scalar field modulus `r` as [`BigUint`].
fn fr_mod_biguint() -> BigUint {
  BigUint::from_bytes_le(&Fr::MODULUS.to_bytes_le())
}

/// Convert a BN254 `Fq` element into 4 canonical little-endian `u64` limbs.
pub fn fq_to_limbs(v: Fq) -> [u64; 4] {
  v.into_bigint().0
}

/// Convert a [`BigUint`] `< 2^256` into 4 little-endian `u64` limbs.
fn biguint_to_limbs4(v: &BigUint) -> [u64; 4] {
  let digits = v.to_u64_digits();
  assert!(digits.len() <= 4, "BigUint exceeds 256 bits");
  let mut out = [0u64; 4];
  out[..digits.len()].copy_from_slice(&digits);
  out
}

/// Convert a [`BigUint`] `< 2^320` into 5 little-endian `u64` limbs.
fn biguint_to_limbs5(v: &BigUint) -> [u64; 5] {
  let digits = v.to_u64_digits();
  assert!(digits.len() <= 5, "BigUint exceeds 320 bits");
  let mut out = [0u64; 5];
  out[..digits.len()].copy_from_slice(&digits);
  out
}

/// Convert a [`SignedBigInt`] with `0 <= val < 2^128` into `Fr`.
fn signed_bigint_to_fr(v: &SignedBigInt) -> Fr {
  let (sign, mag) = v.to_bytes_le();
  let val = Fr::from_le_bytes_mod_order(&mag);
  match sign {
    Sign::Minus => -val,
    Sign::NoSign | Sign::Plus => val,
  }
}

/// BN254 GLV endomorphism parameters `(β ∈ Fq, λ ∈ Fr)` satisfying
/// `φ(x, y) = (β·x, y) = [λ](x, y)` on `G1`.
struct GlvParams {
  beta: Fq,
  lambda: Fr,
  // Short lattice basis vectors (v1, v2) in Z^2 with v_i.0 + v_i.1 * λ ≡ 0 (mod r).
  v1: (SignedBigInt, SignedBigInt),
  v2: (SignedBigInt, SignedBigInt),
}

fn glv_params() -> &'static GlvParams {
  static CACHE: OnceLock<GlvParams> = OnceLock::new();
  CACHE.get_or_init(|| {
    // BN254 seed x = 4965661367192848881.
    // On BN254, the cube roots of unity satisfy β^2 + β + 1 = 0 in Fq and
    // λ^2 + λ + 1 = 0 in Fr with λ = 36x^3 + 18x^2 + 6x + 1 (or -λ - 1).
    let x = SignedBigInt::from(4_965_661_367_192_848_881u64);
    let x2 = &x * &x;
    let x3 = &x2 * &x;

    // Candidate λ0 = 36x^3 + 18x^2 + 6x + 1 (mod r).
    let lam_pos = signed_bigint_to_fr(&(36 * &x3 + 18 * &x2 + 6 * &x + 1));
    assert_eq!(lam_pos * lam_pos + lam_pos + Fr::ONE, Fr::ZERO);

    // Find the matching β ∈ Fq such that [λ] G1 == (β * G1.x, G1.y).
    let g1 = G1Affine::generator();
    let lam_g1 = (G1Projective::from(g1) * lam_pos).into_affine();
    let beta = lam_g1.x * g1.x.inverse().expect("G1.x != 0");
    assert_eq!(lam_g1.y, g1.y, "GLV endomorphism must preserve y");
    assert_eq!(beta * beta + beta + Fq::ONE, Fq::ZERO);

    // Exact BN254 GLV short lattice basis for λ = 36x^3 + 18x^2 + 6x + 1:
    //   r = 36x^4 + 36x^3 + 18x^2 + 6x + 1
    //   Check:
    //     v1 = (6x^2 + 2x, -(2x + 1)) -> wait, compute via extended Euclid!
    let r_int = SignedBigInt::from(fr_mod_biguint());
    let lam_int = SignedBigInt::from(BigUint::from_bytes_le(
      &lam_pos.into_bigint().to_bytes_le(),
    ));
    let (v1, v2) = glv_short_basis(&r_int, &lam_int);

    // Verify lattice relation v_i.0 + v_i.1 * λ ≡ 0 (mod r).
    let check1 = (&v1.0 + &v1.1 * &lam_int) % &r_int;
    let check2 = (&v2.0 + &v2.1 * &lam_int) % &r_int;
    assert_eq!(check1, SignedBigInt::from(0));
    assert_eq!(check2, SignedBigInt::from(0));

    GlvParams { beta, lambda: lam_pos, v1, v2 }
  })
}

/// Half-GCD lattice basis reduction for `(r, λ)` producing two short vectors
/// `(v1, v2)` with `|v_i| ≈ sqrt(r) < 2^127` and `v_i.0 + v_i.1 * λ ≡ 0 (mod r)`.
fn glv_short_basis(
  r: &SignedBigInt,
  lam: &SignedBigInt,
) -> ((SignedBigInt, SignedBigInt), (SignedBigInt, SignedBigInt)) {
  let mut r0 = r.clone();
  let mut r1 = lam.clone();
  let mut t0 = SignedBigInt::from(0);
  let mut t1 = SignedBigInt::from(1);

  // Stop when r1^2 < r (standard Gallant-Lambert-Vanstone Euclidean descent).
  while &r1 * &r1 >= *r {
    let q = &r0 / &r1;
    let r2 = &r0 - &q * &r1;
    let t2 = &t0 - &q * &t1;
    r0 = r1;
    r1 = r2;
    t0 = t1;
    t1 = t2;
  }
  // r_i ≡ t_i * lam (mod r), so (r_i, -t_i) satisfies r_i + (-t_i)*lam ≡ 0 (mod r).
  let q = &r0 / &r1;
  let r2 = &r0 - &q * &r1;
  let t2 = &t0 - &q * &t1;

  let v1 = (r1.clone(), -t1.clone());
  let norm0 = &r0 * &r0 + &t0 * &t0;
  let norm2 = &r2 * &r2 + &t2 * &t2;
  let v2 = if norm0 <= norm2 { (r0, -t0) } else { (r2, -t2) };
  (v1, v2)
}

/// Decompose a BN254 scalar `s ∈ Fr` as:
/// `s ≡ (-1)^{neg1} * s1 + (-1)^{neg2} * s2 * λ (mod r)`
/// with `0 <= s1, s2 < 2^127`.
pub fn glv_decompose(s: Fr) -> (u128, bool, u128, bool) {
  let params = glv_params();
  let r_int = SignedBigInt::from(fr_mod_biguint());
  let k =
    SignedBigInt::from(BigUint::from_bytes_le(&s.into_bigint().to_bytes_le()));

  // Babai nearest-plane rounding:
  //   det = v1.0 * v2.1 - v1.1 * v2.0 = ±r
  //   c1 = round(k * v2.1 / det), c2 = round(-k * v1.1 / det)
  let det = &params.v1.0 * &params.v2.1 - &params.v1.1 * &params.v2.0;
  let round_div = |num: &SignedBigInt, den: &SignedBigInt| -> SignedBigInt {
    let (n, d): (SignedBigInt, SignedBigInt) = if den.sign() == Sign::Minus {
      (-num, -den)
    } else {
      (num.clone(), den.clone())
    };
    let half = &d >> 1;
    if n.sign() == Sign::Minus {
      let neg_n: SignedBigInt = -n;
      let q: SignedBigInt = (neg_n + half) / d;
      -q
    } else {
      (n + half) / d
    }
  };
  let c1 = round_div(&(&k * &params.v2.1), &det);
  let c2 = round_div(&(-&k * &params.v1.1), &det);

  let s1_signed = &k - &c1 * &params.v1.0 - &c2 * &params.v2.0;
  let s2_signed = -(&c1 * &params.v1.1 + &c2 * &params.v2.1);

  let neg1 = s1_signed.sign() == Sign::Minus;
  let neg2 = s2_signed.sign() == Sign::Minus;
  let mag1 = s1_signed.magnitude().to_u64_digits();
  let mag2 = s2_signed.magnitude().to_u64_digits();
  let to_u128 = |d: &[u64]| -> u128 {
    let lo = d.first().copied().unwrap_or(0);
    let hi = d.get(1).copied().unwrap_or(0);
    assert!(d.len() <= 2, "GLV half-scalar exceeds 128 bits");
    u128::from(lo) | (u128::from(hi) << 64)
  };
  let s1 = to_u128(&mag1);
  let s2 = to_u128(&mag2);
  assert!(s1 < (1u128 << 127), "GLV s1 >= 2^127: {s1}");
  assert!(s2 < (1u128 << 127), "GLV s2 >= 2^127: {s2}");

  // Verify exact reconstruction mod r.
  let term1 = if neg1 { -Fr::from(s1) } else { Fr::from(s1) };
  let term2 = if neg2 { -Fr::from(s2) } else { Fr::from(s2) };
  debug_assert_eq!(term1 + term2 * params.lambda, s);
  let _ = r_int;
  (s1, neg1, s2, neg2)
}

/// Precomputed `7×7` inverse Vandermonde matrix over `Fr` for Toom-4 evaluation
/// points `pts = [0, 1, -1, 2, -2, 3, ∞]`:
/// - `pts[0..6]` evaluate `W(x) = Σ_{d=0}^6 w_d x^d`
/// - `pts[6] = ∞` evaluates leading coefficient `w_6 = a_3 * b_3`.
fn toom4_inv_matrix() -> &'static [[Fr; 7]; 7] {
  static MAT: OnceLock<[[Fr; 7]; 7]> = OnceLock::new();
  MAT.get_or_init(|| {
    let xs = [
      Fr::from(0u64),
      Fr::from(1u64),
      -Fr::from(1u64),
      Fr::from(2u64),
      -Fr::from(2u64),
      Fr::from(3u64),
    ];
    let mut a = [[Fr::ZERO; 7]; 7];
    for (row, &x) in a.iter_mut().zip(&xs) {
      let mut pow = Fr::ONE;
      for entry in row.iter_mut() {
        *entry = pow;
        pow *= x;
      }
    }
    // Row 6: evaluation at ∞ gives w_6.
    a[6][6] = Fr::ONE;

    // Gauss-Jordan inversion over Fr.
    let mut inv = [[Fr::ZERO; 7]; 7];
    for (i, row) in inv.iter_mut().enumerate() {
      row[i] = Fr::ONE;
    }
    for col in 0..7 {
      let pivot_row = (col..7)
        .find(|&r| !a[r][col].is_zero())
        .expect("Vandermonde matrix is invertible");
      a.swap(col, pivot_row);
      inv.swap(col, pivot_row);
      let inv_piv = a[col][col].inverse().expect("nonzero pivot");
      for j in 0..7 {
        a[col][j] *= inv_piv;
        inv[col][j] *= inv_piv;
      }
      for r in 0..7 {
        if r == col {
          continue;
        }
        let factor = a[r][col];
        if !factor.is_zero() {
          for j in 0..7 {
            let av = a[col][j];
            let iv = inv[col][j];
            a[r][j] -= factor * av;
            inv[r][j] -= factor * iv;
          }
        }
      }
    }
    inv
  })
}

/// Compile-time fixed `d = 3` BN254 residue table `w_k = ζ_27^k ∈ Fp6*`
/// (`k ∈ {0, 1, 2}`), matching `IxCCAiur/IxCCAiur/Compression/PairingPure.lean:1330-1344`.
pub fn bn254_residue_table() -> [Fq6; 3] {
  use std::str::FromStr;
  let fq = |s: &str| Fq::from_str(s).expect("valid BN254 Fq decimal");
  let w0 = Fq6::ONE;
  let w1 = Fq6::new(
    Fq2::ZERO,
    Fq2::new(
      fq(
        "9483667112135124394372960210728142145589475128897916459350428495526310884707",
      ),
      fq(
        "4534159768373982659291990808346042891252278737770656686799127720849666919525",
      ),
    ),
    Fq2::ZERO,
  );
  let w2 = Fq6::new(
    Fq2::ZERO,
    Fq2::ZERO,
    Fq2::new(
      fq(
        "19980927575007324824158303482676250543132869272873419411837481938595769097674",
      ),
      fq(
        "1296461116503196556365099397830741391777269588311624000352671663269058798238",
      ),
    ),
  );
  [w0, w1, w2]
}

/// Host exponentiation `base^exp` for arbitrary-precision [`BigUint`] exponent.
fn fq12_pow_biguint(base: &Fq12, exp: &BigUint) -> Fq12 {
  let mut res = Fq12::ONE;
  let bits = exp.bits();
  for i in (0..bits).rev() {
    res.square_in_place();
    if exp.bit(i) {
      res *= *base;
    }
  }
  res
}

/// Evaluate `d^{λ}` in `Fq12` where `λ = 6x + 2 + p - p^2 + p^3`.
pub fn fq12_pow_lambda(d: Fq12) -> Fq12 {
  const SIX_X_PLUS_2: u128 = 29_793_968_203_157_093_288u128;
  let lo = u64::try_from(SIX_X_PLUS_2 & u128::from(u64::MAX)).expect("u64");
  let hi = u64::try_from(SIX_X_PLUS_2 >> 64).expect("u64");
  let d_loop = d.pow([lo, hi]);
  let mut d_p = d;
  d_p.frobenius_map_in_place(1);
  let mut d_p2 = d;
  d_p2.frobenius_map_in_place(2);
  let mut d_p3 = d;
  d_p3.frobenius_map_in_place(3);
  let d_p2_inv = d_p2.inverse().expect("d != 0");
  d_loop * d_p * d_p2_inv * d_p3
}

/// Precomputed integer exponents for BN254 final-exponentiation witness
/// extraction (`compute_final_exp_witness`).
struct FinalExpWitnessParams {
  m_div_3: BigUint,
  exp_prime_to_3: BigUint,
  lam_div_3_inv_mod_9: u64,
  zeta27: Fq12,
  zeta27_cube_pows: [Fq12; 9],
}

fn mod_inv_biguint(a: &BigUint, m: &BigUint) -> BigUint {
  let mut t = SignedBigInt::from(0);
  let mut new_t = SignedBigInt::from(1);
  let mut r = SignedBigInt::from(m.clone());
  let mut new_r = SignedBigInt::from(a % m);
  while new_r != SignedBigInt::from(0) {
    let q = &r / &new_r;
    let tmp_t = &t - &q * &new_t;
    t = new_t;
    new_t = tmp_t;
    let tmp_r = &r - &q * &new_r;
    r = new_r;
    new_r = tmp_r;
  }
  assert_eq!(r, SignedBigInt::from(1), "not invertible");
  if t.sign() == Sign::Minus {
    t += SignedBigInt::from(m.clone());
  }
  t.to_biguint().expect("nonnegative inverse")
}

fn final_exp_witness_params() -> &'static FinalExpWitnessParams {
  static PARAMS: OnceLock<FinalExpWitnessParams> = OnceLock::new();
  PARAMS.get_or_init(|| {
    let p = fq_mod_biguint();
    let r = fr_mod_biguint();
    let p2 = &p * &p;
    let p3 = &p2 * &p;
    let p6 = &p3 * &p3;
    let p12 = &p6 * &p6;
    let n = &p12 - 1u8;
    assert_eq!(&n % &r, BigUint::from(0u8));
    let m = &n / &r;
    assert_eq!(&m % 3u8, BigUint::from(0u8));
    let m_div_3 = &m / 3u8;

    // Extract 3-adic part: M = 3^v * M_0 with gcd(3, M_0) = 1.
    let mut m0 = m.clone();
    let mut three_pow = BigUint::from(1u8);
    while &m0 % 3u8 == BigUint::from(0u8) {
      m0 /= 3u8;
      three_pow *= 3u8;
    }
    assert_eq!(three_pow, BigUint::from(27u8), "expected 27 || (p^12-1)/r");

    let six_x_plus_2 = BigUint::from(29_793_968_203_157_093_288u128);
    let lam = &six_x_plus_2 + &p + &p3 - &p2;
    assert_eq!(&lam % 3u8, BigUint::from(0u8));
    let lam_div_3 = &lam / 3u8;
    let lam_div_3_mod_9 = u64::try_from(&lam_div_3 % 9u8).expect("fits u64");
    // Find modular inverse of lam_div_3 mod 9.
    let lam_div_3_inv_mod_9 = (1u64..9)
      .find(|&inv| (inv * lam_div_3_mod_9) % 9 == 1)
      .expect("gcd(lam/3, 3) == 1");

    // E = (27 * (27^{-1} mod M_0) * (λ^{-1} mod M_0)) mod M.
    let u = mod_inv_biguint(&three_pow, &m0);
    let e0 = mod_inv_biguint(&lam, &m0);
    let exp_prime_to_3 = (&three_pow * &u * &e0) % &m;

    let table = bn254_residue_table();
    let zeta27 = Fq12::new(table[1], Fq6::ZERO);
    let zeta27_cube = zeta27 * zeta27 * zeta27;
    let mut zeta27_cube_pows = [Fq12::ONE; 9];
    for j in 1..9 {
      zeta27_cube_pows[j] = zeta27_cube_pows[j - 1] * zeta27_cube;
    }
    FinalExpWitnessParams {
      m_div_3,
      exp_prime_to_3,
      lam_div_3_inv_mod_9,
      zeta27,
      zeta27_cube_pows,
    }
  })
}

/// Compute `(d ∈ Fp12*, w_idx ∈ {0, 1, 2})` such that
/// `f · w[w_idx] · d^{6x + 2 + p - p^2 + p^3} == 1`, given a valid Miller loop
/// output `f` satisfying `f^{(p^12 - 1)/r} == 1`.
pub fn compute_final_exp_witness(f: Fq12) -> Result<(Fq12, usize), String> {
  if f.is_zero() {
    return Err("Miller loop output f cannot be zero".into());
  }
  let params = final_exp_witness_params();
  let table = bn254_residue_table();

  // Pick the unique coset w_k such that (f * w_k)^{(p^12 - 1)/(3r)} == 1.
  let mut chosen: Option<(usize, Fq12)> = None;
  for (k, &wk) in table.iter().enumerate() {
    let fw = f * Fq12::new(wk, Fq6::ZERO);
    if fq12_pow_biguint(&fw, &params.m_div_3) == Fq12::ONE {
      chosen = Some((k, fw));
      break;
    }
  }
  let (w_idx, fw) = chosen
    .ok_or("f is not an r-th residue in Fp12* (pairing equation failed)")?;

  let y = fw.inverse().ok_or("fw is zero")?;
  let d0 = fq12_pow_biguint(&y, &params.exp_prime_to_3);
  let d0_lam = fq12_pow_lambda(d0);
  let rem = y * d0_lam.inverse().ok_or("d0^lam is zero")?;

  let j = params
    .zeta27_cube_pows
    .iter()
    .position(|&p| p == rem)
    .ok_or("failed to match 3-adic final-exp residue")?;
  let j_prime =
    (u64::try_from(j).expect("fits u64") * params.lam_div_3_inv_mod_9) % 9;
  let d = d0 * params.zeta27.pow([j_prime]);

  if fw * fq12_pow_lambda(d) != Fq12::ONE {
    return Err("final exponentiation witness verification failed".into());
  }
  Ok((d, w_idx))
}

// ---------------------------------------------------------------------------
// Section 2: 4×64-Bit Non-Native BN254 `FqVar`
// ---------------------------------------------------------------------------

/// Non-native BN254 base field element (`Fq`) represented as four little-endian
/// 64-bit limbs with invariant `limbs[0..3] ∈ [0, 2^64)` and `limbs[3] ∈ [0, 2^62)`
/// (so `0 <= val < 2^254`).
#[derive(Clone, Debug)]
pub struct FqVar {
  pub limbs: [Lc; 4],
  /// Free linear combination `Σ limbs[i] · (2^(64i) mod r)` in native `Fr`.
  pub mod_r: Lc,
}

impl FqVar {
  /// Compile-time constant `Fq` element (0 constraints).
  pub fn constant(cs: &R1csBuilder, v: Fq) -> Self {
    let raw = fq_to_limbs(v);
    let limbs = std::array::from_fn(|i| cs.constant(Fr::from(raw[i])));
    let mod_r =
      cs.constant(Fr::from_le_bytes_mod_order(&v.into_bigint().to_bytes_le()));
    Self { limbs, mod_r }
  }

  /// Constant `0`.
  pub fn zero(cs: &R1csBuilder) -> Self {
    Self::constant(cs, Fq::ZERO)
  }

  /// Constant `1`.
  pub fn one(cs: &R1csBuilder) -> Self {
    Self::constant(cs, Fq::ONE)
  }

  /// Reconstruct `mod_r` from `limbs` (0 constraints).
  fn make_mod_r(cs: &R1csBuilder, limbs: &[Lc; 4]) -> Lc {
    let w = fr_limb_weights();
    cs.linear_comb(&[
      (&limbs[0], w[0]),
      (&limbs[1], w[1]),
      (&limbs[2], w[2]),
      (&limbs[3], w[3]),
    ])
  }

  /// Allocate a private `FqVar` with range check `0 <= val < 2^254`, returning
  /// `(FqVar, 254_bits_le)`.
  pub fn alloc_with_bits(
    cs: &mut R1csBuilder,
    val: Option<Fq>,
  ) -> (Self, [Lc; 254]) {
    let raw = val.map(fq_to_limbs);
    let mut limbs_vec = Vec::with_capacity(4);
    let mut bits_all = Vec::with_capacity(254);
    for idx in 0..4 {
      let width = if idx < 3 { 64 } else { 62 };
      let limb = cs.alloc_witness(|| Fr::from(raw.map_or(0, |r| r[idx])));
      let bits = cs.to_bits_le(&limb, width);
      limbs_vec.push(limb);
      bits_all.extend(bits);
    }
    let limbs: [Lc; 4] = limbs_vec.try_into().expect("4 limbs");
    let mod_r = Self::make_mod_r(cs, &limbs);
    let bits: [Lc; 254] = bits_all.try_into().expect("254 bits");
    (Self { limbs, mod_r }, bits)
  }

  /// Allocate a private `FqVar` bounded `< 2^254`.
  pub fn alloc_witness(cs: &mut R1csBuilder, val: Option<Fq>) -> Self {
    Self::alloc_with_bits(cs, val).0
  }

  /// Allocate a strictly canonical `FqVar` (`0 <= val < p`), returning both
  /// the element and its 254 little-endian bits (reusable for SHA-256).
  pub fn alloc_canonical(
    cs: &mut R1csBuilder,
    val: Option<Fq>,
  ) -> (Self, [Lc; 254]) {
    let (fq, bits) = Self::alloc_with_bits(cs, val);
    let p_minus_1 = fq_modulus_minus_one_bits_le();
    cs.enforce_le_const_bits(&bits, &p_minus_1);
    (fq, bits)
  }

  /// Extract exact integer witness value `Σ limbs[i] · 2^(64i)` in witness mode.
  pub fn int_value(&self, cs: &R1csBuilder) -> Option<BigUint> {
    if !cs.has_witness() {
      return None;
    }
    let mut acc = BigUint::from(0u8);
    for i in (0..4).rev() {
      let lv = cs.val(&self.limbs[i])?;
      let l = BigUint::from_bytes_le(&lv.into_bigint().to_bytes_le());
      acc = (acc << 64) + l;
    }
    Some(acc)
  }

  /// Extract reduced `Fq` witness value in witness mode.
  pub fn value(&self, cs: &R1csBuilder) -> Option<Fq> {
    let int_val = self.int_value(cs)?;
    Some(Fq::from_le_bytes_mod_order(&int_val.to_bytes_le()))
  }

  /// Conditional select (`cond == 1 ? if_true : if_false`, 4 constraints).
  pub fn select(
    cs: &mut R1csBuilder,
    cond: &Lc,
    if_true: &Self,
    if_false: &Self,
  ) -> Self {
    let limbs: [Lc; 4] = std::array::from_fn(|i| {
      cs.select(cond, &if_true.limbs[i], &if_false.limbs[i])
    });
    let mod_r = Self::make_mod_r(cs, &limbs);
    Self { limbs, mod_r }
  }

  /// Enforce `self ≡ other (mod p)` without requiring canonical `< p` inputs
  /// (handles all `a, b ∈ [0, 2^254)` in ~10 constraints).
  pub fn enforce_equal(&self, cs: &mut R1csBuilder, other: &Self) {
    // Since 0 <= a, b < 2^254 < 2p, a - b ∈ (-2p, 2p), so
    // a ≡ b (mod p) ⇔ a - b + p = q * p with q ∈ {0, 1, 2}.
    let q_val = if cs.has_witness() {
      let a = SignedBigInt::from(self.int_value(cs).unwrap_or_default());
      let b = SignedBigInt::from(other.int_value(cs).unwrap_or_default());
      let p = fq_mod_bigint();
      let num = a - b + &p;
      if &num % &p == SignedBigInt::from(0) {
        let q = &num / &p;
        if q == SignedBigInt::from(0) {
          0u8
        } else if q == SignedBigInt::from(1) {
          1u8
        } else if q == SignedBigInt::from(2) {
          2u8
        } else {
          0u8
        }
      } else {
        0u8
      }
    } else {
      0u8
    };
    let b0 = cs.alloc_bool(|| (q_val & 1) == 1);
    let b1 = cs.alloc_bool(|| (q_val & 2) == 2);
    let zero = cs.zero();
    cs.enforce(&b0, &b1, &zero); // forbids q == 3, leaving q ∈ {0, 1, 2}
    let q_lc = cs.linear_comb(&[(&b0, Fr::ONE), (&b1, Fr::from(2u64))]);

    let t: [Lc; 4] = std::array::from_fn(|i| {
      let pi = Fr::from(FQ_MOD_LIMBS[i]);
      let pi_c = cs.constant(pi);
      cs.linear_comb(&[
        (&self.limbs[i], Fr::ONE),
        (&other.limbs[i], -Fr::ONE),
        (&pi_c, Fr::ONE),
        (&q_lc, -pi),
      ])
    });
    let w64 = fr_two_64();
    let w128 = fr_two_128();
    let u0 = cs.linear_comb(&[(&t[0], Fr::ONE), (&t[1], w64)]);

    // |t_i| < 3 * 2^64 => |u0| < 4 * 2^128 => k0 ∈ {-3..3}, k0 + 4 ∈ [0, 8).
    let k0_biased_val = if cs.has_witness() {
      let t0 = fr_to_signed_small(cs.val(&t[0]).unwrap_or(Fr::ZERO));
      let t1 = fr_to_signed_small(cs.val(&t[1]).unwrap_or(Fr::ZERO));
      let u0_int = t0 + (t1 << 64);
      let k0_int = u0_int >> 128;
      signed_bigint_to_fr(&(k0_int + 4))
    } else {
      Fr::ZERO
    };
    let k0_biased = cs.alloc_witness(|| k0_biased_val);
    let _ = cs.to_bits_le(&k0_biased, 3);
    let four = cs.constant(Fr::from(4u64));
    let k0 = cs.sub(&k0_biased, &four);
    let k0_shifted = cs.scale(&k0, w128);
    cs.enforce_eq(&u0, &k0_shifted);

    let u1 = cs.linear_comb(&[(&t[2], Fr::ONE), (&t[3], w64), (&k0, Fr::ONE)]);
    cs.enforce_zero(&u1);
  }

  /// Return boolean `1` iff `self ≡ other (mod p)` (exact for `a, b < 2^254`).
  pub fn is_equal(&self, cs: &mut R1csBuilder, other: &Self) -> Lc {
    // Check whether a - b ∈ {0, +p, -p} using exact paired-limb differences in Fr.
    // Because |a_i - b_i ± p_i| < 2 * 2^64, lo = t0 + 2^64 t1 fits safely in
    // (-2^130, 2^130) ≪ r/2.
    let diff = self.sub(cs, other);
    // diff ∈ [0, 2^254); diff ≡ 0 (mod p) iff diff == 0 or diff == p.
    let z0 = check_exact_int_eq_const(cs, &diff, [0, 0, 0, 0]);
    let zp = check_exact_int_eq_const(cs, &diff, FQ_MOD_LIMBS);
    cs.or(&z0, &zp)
  }

  /// Enforce `self ≢ other (mod p)` (3 constraints, 100% sound for all
  /// `a, b ∈ [0, 2^254)`).
  pub fn enforce_not_equal(&self, cs: &mut R1csBuilder, other: &Self) {
    let d = cs.sub(&self.mod_r, &other.mod_r);
    let pr = cs.constant(fq_mod_in_fr());
    let d_minus_p = cs.sub(&d, &pr);
    let d_plus_p = cs.add(&d, &pr);
    let t = cs.mul(&d, &d_minus_p);
    let u = cs.mul(&t, &d_plus_p);
    let _ = cs.enforce_nonzero(&u);
  }

  /// Addition `(self + other) mod p`.
  pub fn add(&self, cs: &mut R1csBuilder, other: &Self) -> Self {
    let (c_opt, q_val) = if cs.has_witness() {
      let a = self.int_value(cs).unwrap_or_default();
      let b = other.int_value(cs).unwrap_or_default();
      let p = fq_mod_biguint();
      let s = a + b;
      let q = u8::try_from(&s / &p).expect("q <= 2");
      let rem = s % p;
      (Some(Fq::from_le_bytes_mod_order(&rem.to_bytes_le())), q)
    } else {
      (None, 0u8)
    };
    let c = Self::alloc_witness(cs, c_opt);
    let b0 = cs.alloc_bool(|| (q_val & 1) == 1);
    let b1 = cs.alloc_bool(|| (q_val & 2) == 2);
    let zero = cs.zero();
    cs.enforce(&b0, &b1, &zero); // q ∈ {0, 1, 2}
    let q_lc = cs.linear_comb(&[(&b0, Fr::ONE), (&b1, Fr::from(2u64))]);

    let t: [Lc; 4] = std::array::from_fn(|i| {
      let pi = Fr::from(FQ_MOD_LIMBS[i]);
      cs.linear_comb(&[
        (&self.limbs[i], Fr::ONE),
        (&other.limbs[i], Fr::ONE),
        (&q_lc, -pi),
        (&c.limbs[i], -Fr::ONE),
      ])
    });
    enforce_linear_limbs4_zero(cs, &t, 3);
    c
  }

  /// Subtraction `(self - other) mod p`.
  pub fn sub(&self, cs: &mut R1csBuilder, other: &Self) -> Self {
    // a - b + 2p ∈ (0, 4p) => q ∈ {0, 1, 2, 3}.
    let (c_opt, q_val) = if cs.has_witness() {
      let a = SignedBigInt::from(self.int_value(cs).unwrap_or_default());
      let b = SignedBigInt::from(other.int_value(cs).unwrap_or_default());
      let p = fq_mod_bigint();
      let s = a - b + 2 * &p;
      let q_int: SignedBigInt = &s / &p;
      let q =
        u8::try_from(q_int.to_biguint().expect("nonneg")).expect("q <= 3");
      let rem_int: SignedBigInt = &s % &p;
      let rem = rem_int.to_biguint().expect("nonneg");
      (Some(Fq::from_le_bytes_mod_order(&rem.to_bytes_le())), q)
    } else {
      (None, 0u8)
    };
    let c = Self::alloc_witness(cs, c_opt);
    let b0 = cs.alloc_bool(|| (q_val & 1) == 1);
    let b1 = cs.alloc_bool(|| (q_val & 2) == 2);
    let q_lc = cs.linear_comb(&[(&b0, Fr::ONE), (&b1, Fr::from(2u64))]);

    let t: [Lc; 4] = std::array::from_fn(|i| {
      let pi = Fr::from(FQ_MOD_LIMBS[i]);
      let two_pi = cs.constant(pi.double());
      cs.linear_comb(&[
        (&self.limbs[i], Fr::ONE),
        (&other.limbs[i], -Fr::ONE),
        (&two_pi, Fr::ONE),
        (&q_lc, -pi),
        (&c.limbs[i], -Fr::ONE),
      ])
    });
    enforce_linear_limbs4_zero(cs, &t, 4);
    c
  }

  /// Negation `(-self) mod p`.
  pub fn neg(&self, cs: &mut R1csBuilder) -> Self {
    let zero = Self::zero(cs);
    zero.sub(cs, self)
  }

  /// Multiplication `(self * other) mod p` via 4×64-bit CRT (`mod 2^256` with
  /// paired 128-bit carries + `mod r`, ~657 constraints).
  pub fn mul(&self, cs: &mut R1csBuilder, other: &Self) -> Self {
    let (c_opt, q_limbs) = if cs.has_witness() {
      let a = self.int_value(cs).unwrap_or_default();
      let b = other.int_value(cs).unwrap_or_default();
      let p = fq_mod_biguint();
      let prod = a * b;
      let q = &prod / &p;
      let rem = prod % p;
      (
        Some(Fq::from_le_bytes_mod_order(&rem.to_bytes_le())),
        biguint_to_limbs4(&q),
      )
    } else {
      (None, [0u64; 4])
    };
    let c = Self::alloc_witness(cs, c_opt);
    let q = alloc_bounded_limbs4(cs, q_limbs, [64, 64, 64, 63]);
    let q_mod_r = Self::make_mod_r(cs, &q);

    // 1. CRT mod r check: A_r * B_r = Q_r * p_r + C_r.
    let rhs_r = cs.add_scaled(&c.mod_r, &q_mod_r, fq_mod_in_fr());
    cs.enforce(&self.mod_r, &other.mod_r, &rhs_r);

    // 2. CRT mod 2^256 check (10 limb products for i + j < 4).
    let mut t_items: [Vec<(Lc, Fr)>; 4] = Default::default();
    for i in 0..4 {
      for j in 0..(4 - i) {
        let p_ij = cs.mul(&self.limbs[i], &other.limbs[j]);
        t_items[i + j].push((p_ij, Fr::ONE));
        t_items[i + j].push((q[i].clone(), -Fr::from(FQ_MOD_LIMBS[j])));
      }
      t_items[i].push((c.limbs[i].clone(), -Fr::ONE));
    }
    let t: [Lc; 4] = std::array::from_fn(|d| {
      let refs: Vec<(&Lc, Fr)> =
        t_items[d].iter().map(|(l, coeff)| (l, *coeff)).collect();
      cs.linear_comb(&refs)
    });
    enforce_mod_2_256_zero(cs, &t, 66, 67);
    c
  }

  /// Multiply by a compile-time constant `k ∈ Fq` (0 limb-mul constraints).
  pub fn mul_const(&self, cs: &mut R1csBuilder, k: Fq) -> Self {
    let kc = Self::constant(cs, k);
    self.mul(cs, &kc)
  }

  /// Multiplicative inverse `self^{-1} mod p` (enforces `self ≢ 0 mod p`).
  pub fn inv(&self, cs: &mut R1csBuilder) -> Self {
    let inv_opt = self.value(cs).map(|v| v.inverse().unwrap_or(Fq::ZERO));
    let inv = Self::alloc_witness(cs, inv_opt);
    let one = Self::one(cs);
    enforce_fq_mul_eq(cs, self, &inv, &one);
    inv
  }
}

/// Check exact equality of an `FqVar`'s 4 integer limbs with a constant 4-limb
/// value (6 constraints).
fn check_exact_int_eq_const(
  cs: &mut R1csBuilder,
  x: &FqVar,
  target: [u64; 4],
) -> Lc {
  let w64 = fr_two_64();
  let t0 = cs.constant(Fr::from(target[0]));
  let t1 = cs.constant(Fr::from(target[1]));
  let t2 = cs.constant(Fr::from(target[2]));
  let t3 = cs.constant(Fr::from(target[3]));
  let lo = cs.linear_comb(&[
    (&x.limbs[0], Fr::ONE),
    (&t0, -Fr::ONE),
    (&x.limbs[1], w64),
    (&t1, -w64),
  ]);
  let hi = cs.linear_comb(&[
    (&x.limbs[2], Fr::ONE),
    (&t2, -Fr::ONE),
    (&x.limbs[3], w64),
    (&t3, -w64),
  ]);
  let z_lo = cs.is_zero(&lo);
  let z_hi = cs.is_zero(&hi);
  cs.and(&z_lo, &z_hi)
}

/// Allocate 4 little-endian limbs with individual bit widths `[w0, w1, w2, w3]`.
fn alloc_bounded_limbs4(
  cs: &mut R1csBuilder,
  raw: [u64; 4],
  widths: [usize; 4],
) -> [Lc; 4] {
  std::array::from_fn(|i| {
    let limb = cs.alloc_witness(|| Fr::from(raw[i]));
    let _ = cs.to_bits_le(&limb, widths[i]);
    limb
  })
}

/// Allocate 4 limbs representing `Q < 3 * 2^254` (top limb 64 bits with
/// `b62 * b63 == 0`).
fn alloc_q_lt_3_2_254(cs: &mut R1csBuilder, raw: [u64; 4]) -> [Lc; 4] {
  let mut out = Vec::with_capacity(4);
  for &word in &raw[..3] {
    let limb = cs.alloc_witness(|| Fr::from(word));
    let _ = cs.to_bits_le(&limb, 64);
    out.push(limb);
  }
  let top = cs.alloc_witness(|| Fr::from(raw[3]));
  let top_bits = cs.to_bits_le(&top, 64);
  let zero = cs.zero();
  cs.enforce(&top_bits[62], &top_bits[63], &zero);
  out.push(top);
  out.try_into().expect("4 limbs")
}

/// Decode a small signed integer encoded in `Fr` (`|v| < r / 2`) into
/// [`SignedBigInt`].
fn fr_to_signed_small(v: Fr) -> SignedBigInt {
  let r_half = fr_mod_biguint() >> 1;
  let u = BigUint::from_bytes_le(&v.into_bigint().to_bytes_le());
  if u > r_half {
    SignedBigInt::from(u) - SignedBigInt::from(fr_mod_biguint())
  } else {
    SignedBigInt::from(u)
  }
}

/// Enforce `t[0] + 2^64 t[1] + 2^128 t[2] + 2^192 t[3] == 0` in `ℤ` where
/// `|k0| < 2^(carry_bits - 1)` (with biased `k0 + 2^(carry_bits - 1) ∈ [0, 2^carry_bits)`).
fn enforce_linear_limbs4_zero(
  cs: &mut R1csBuilder,
  t: &[Lc; 4],
  carry_bits: usize,
) {
  let w64 = fr_two_64();
  let w128 = fr_two_128();
  let bias_int = SignedBigInt::from(1u64 << (carry_bits - 1));
  let bias_fr = cs.constant(Fr::from(1u64 << (carry_bits - 1)));

  let u0 = cs.linear_comb(&[(&t[0], Fr::ONE), (&t[1], w64)]);
  let k0_biased_val = if cs.has_witness() {
    let t0 = fr_to_signed_small(cs.val(&t[0]).unwrap_or(Fr::ZERO));
    let t1 = fr_to_signed_small(cs.val(&t[1]).unwrap_or(Fr::ZERO));
    let u0_int = t0 + (t1 << 64);
    let k0_int = u0_int >> 128;
    signed_bigint_to_fr(&(k0_int + &bias_int))
  } else {
    Fr::ZERO
  };
  let k0_biased = cs.alloc_witness(|| k0_biased_val);
  let _ = cs.to_bits_le(&k0_biased, carry_bits);
  let k0 = cs.sub(&k0_biased, &bias_fr);
  let k0_shifted = cs.scale(&k0, w128);
  cs.enforce_eq(&u0, &k0_shifted);

  let u1 = cs.linear_comb(&[(&t[2], Fr::ONE), (&t[3], w64), (&k0, Fr::ONE)]);
  cs.enforce_zero(&u1);
}

/// Enforce `Σ_{d=0}^3 t[d] · 2^(64d) ≡ 0 (mod 2^256)` via two paired 128-bit
/// carries `k0 ∈ (-2^b0, 2^b0)` (`b0 + 1` bits biased) and
/// `k1 ∈ (-2^b1, 2^b1)` (`b1 + 1` bits biased).
fn enforce_mod_2_256_zero(
  cs: &mut R1csBuilder,
  t: &[Lc; 4],
  b0: usize,
  b1: usize,
) {
  let w64 = fr_two_64();
  let w128 = fr_two_128();
  let bias0_int = SignedBigInt::from(1u128 << b0);
  let bias1_int = SignedBigInt::from(1u128 << b1);
  let bias0_fr = cs.constant(Fr::from(1u128 << b0));
  let bias1_fr = cs.constant(Fr::from(1u128 << b1));

  let u0 = cs.linear_comb(&[(&t[0], Fr::ONE), (&t[1], w64)]);
  let k0_int_opt = if cs.has_witness() {
    let t0 = fr_to_signed_small(cs.val(&t[0]).unwrap_or(Fr::ZERO));
    let t1 = fr_to_signed_small(cs.val(&t[1]).unwrap_or(Fr::ZERO));
    let u0_int = t0 + (t1 << 64);
    Some(u0_int >> 128)
  } else {
    None
  };
  let k0_biased = cs.alloc_witness(|| {
    signed_bigint_to_fr(&(k0_int_opt.as_ref().unwrap() + &bias0_int))
  });
  let _ = cs.to_bits_le(&k0_biased, b0 + 1);
  let k0 = cs.sub(&k0_biased, &bias0_fr);
  let k0_shifted = cs.scale(&k0, w128);
  cs.enforce_eq(&u0, &k0_shifted);

  let u1 = cs.linear_comb(&[(&t[2], Fr::ONE), (&t[3], w64), (&k0, Fr::ONE)]);
  let k1_biased_val = if cs.has_witness() {
    let t2 = fr_to_signed_small(cs.val(&t[2]).unwrap_or(Fr::ZERO));
    let t3 = fr_to_signed_small(cs.val(&t[3]).unwrap_or(Fr::ZERO));
    let u1_int = t2 + (t3 << 64) + k0_int_opt.as_ref().unwrap();
    let k1_int = u1_int >> 128;
    signed_bigint_to_fr(&(k1_int + &bias1_int))
  } else {
    Fr::ZERO
  };
  let k1_biased = cs.alloc_witness(|| k1_biased_val);
  let _ = cs.to_bits_le(&k1_biased, b1 + 1);
  let k1 = cs.sub(&k1_biased, &bias1_fr);
  let k1_shifted = cs.scale(&k1, w128);
  cs.enforce_eq(&u1, &k1_shifted);
}

/// Enforce `a * b ≡ c (mod p)` where `c` is already range-checked `< 2^254`.
fn enforce_fq_mul_eq(cs: &mut R1csBuilder, a: &FqVar, b: &FqVar, c: &FqVar) {
  // a * b - c ∈ (-2^254, 2^508); add p so a*b + p - c ∈ (0, 2^508 + p),
  // Q = (a*b + p - c) / p < 2^255.
  let q_limbs = if cs.has_witness() {
    let av = SignedBigInt::from(a.int_value(cs).unwrap_or_default());
    let bv = SignedBigInt::from(b.int_value(cs).unwrap_or_default());
    let cv = SignedBigInt::from(c.int_value(cs).unwrap_or_default());
    let p = fq_mod_bigint();
    let num = av * bv + &p - cv;
    let q_int: SignedBigInt = &num / &p;
    let q = q_int.to_biguint().unwrap_or_default();
    biguint_to_limbs4(&q)
  } else {
    [0u64; 4]
  };
  let q = alloc_bounded_limbs4(cs, q_limbs, [64, 64, 64, 63]);
  let q_mod_r = FqVar::make_mod_r(cs, &q);
  let pr = fq_mod_in_fr();
  let pr_c = cs.constant(pr);
  // a_r * b_r = (q_r - 1) * p_r + c_r
  let rhs_r =
    cs.linear_comb(&[(&q_mod_r, pr), (&pr_c, -Fr::ONE), (&c.mod_r, Fr::ONE)]);
  cs.enforce(&a.mod_r, &b.mod_r, &rhs_r);

  let mut t_items: [Vec<(Lc, Fr)>; 4] = Default::default();
  for i in 0..4 {
    for j in 0..(4 - i) {
      let p_ij = cs.mul(&a.limbs[i], &b.limbs[j]);
      t_items[i + j].push((p_ij, Fr::ONE));
      t_items[i + j].push((q[i].clone(), -Fr::from(FQ_MOD_LIMBS[j])));
    }
    t_items[i].push((cs.constant(Fr::from(FQ_MOD_LIMBS[i])), Fr::ONE));
    t_items[i].push((c.limbs[i].clone(), -Fr::ONE));
  }
  let t: [Lc; 4] = std::array::from_fn(|d| {
    let refs: Vec<(&Lc, Fr)> =
      t_items[d].iter().map(|(l, coeff)| (l, *coeff)).collect();
    cs.linear_comb(&refs)
  });
  enforce_mod_2_256_zero(cs, &t, 66, 67);
}

/// Fused G1 chord-slope check:
/// `lam * (x2 - x1) - (y2 - y1) ≡ 0 (mod p)` (~405 constraints, CRT
/// `mod 2^256 + mod r` with `Q_bias = 3 * 2^253` and `Q < 3 * 2^254`).
fn enforce_g1_slope_eq(
  cs: &mut R1csBuilder,
  lam: &FqVar,
  x2: &FqVar,
  x1: &FqVar,
  y2: &FqVar,
  y1: &FqVar,
) {
  // Q_bias = 3 * 2^253 = (3 << 61) * 2^192 (only limb 3 is nonzero!).
  const Q_BIAS_LIMB3: u64 = 3u64 << 61;
  let q_limbs = if cs.has_witness() {
    let l = SignedBigInt::from(lam.int_value(cs).unwrap_or_default());
    let dx = SignedBigInt::from(x2.int_value(cs).unwrap_or_default())
      - SignedBigInt::from(x1.int_value(cs).unwrap_or_default());
    let dy = SignedBigInt::from(y2.int_value(cs).unwrap_or_default())
      - SignedBigInt::from(y1.int_value(cs).unwrap_or_default());
    let p = fq_mod_bigint();
    let q_bias = SignedBigInt::from(Q_BIAS_LIMB3) << 192;
    let num = l * dx - dy + q_bias * &p;
    let q_int: SignedBigInt = &num / &p;
    let q = q_int.to_biguint().unwrap_or_default();
    biguint_to_limbs4(&q)
  } else {
    [0u64; 4]
  };
  let q = alloc_q_lt_3_2_254(cs, q_limbs);
  let q_mod_r = FqVar::make_mod_r(cs, &q);
  let pr = fq_mod_in_fr();
  let q_bias_r = Fr::from(Q_BIAS_LIMB3) * fr_limb_weights()[3];
  let q_bias_pr = cs.constant(q_bias_r * pr);

  // mod r: lam_r * (x2_r - x1_r) = (q_r - q_bias_r) * p_r + (y2_r - y1_r)
  let dx_r = cs.sub(&x2.mod_r, &x1.mod_r);
  let rhs_r = cs.linear_comb(&[
    (&q_mod_r, pr),
    (&q_bias_pr, -Fr::ONE),
    (&y2.mod_r, Fr::ONE),
    (&y1.mod_r, -Fr::ONE),
  ]);
  cs.enforce(&lam.mod_r, &dx_r, &rhs_r);

  // mod 2^256:
  // Note q_bias * p contributes Q_BIAS_LIMB3 * p_0 at limb 3.
  let dx_limbs: [Lc; 4] =
    std::array::from_fn(|i| cs.sub(&x2.limbs[i], &x1.limbs[i]));
  let mut t_items: [Vec<(Lc, Fr)>; 4] = Default::default();
  for i in 0..4 {
    for j in 0..(4 - i) {
      let p_ij = cs.mul(&lam.limbs[i], &dx_limbs[j]);
      t_items[i + j].push((p_ij, Fr::ONE));
      t_items[i + j].push((q[i].clone(), -Fr::from(FQ_MOD_LIMBS[j])));
    }
    t_items[i].push((y2.limbs[i].clone(), -Fr::ONE));
    t_items[i].push((y1.limbs[i].clone(), Fr::ONE));
  }
  t_items[3].push((
    cs.constant(Fr::from(Q_BIAS_LIMB3) * Fr::from(FQ_MOD_LIMBS[0])),
    Fr::ONE,
  ));
  let t: [Lc; 4] = std::array::from_fn(|d| {
    let refs: Vec<(&Lc, Fr)> =
      t_items[d].iter().map(|(l, coeff)| (l, *coeff)).collect();
    cs.linear_comb(&refs)
  });
  enforce_mod_2_256_zero(cs, &t, 67, 68);
}

/// Fused G1 x-coordinate check:
/// `lam^2 - x1 - x2 - x3 ≡ 0 (mod p)` (~395 constraints).
fn enforce_g1_x3_eq(
  cs: &mut R1csBuilder,
  lam: &FqVar,
  x1: &FqVar,
  x2: &FqVar,
  x3: &FqVar,
) {
  // lam^2 + 4p - x1 - x2 - x3 ∈ (0, 2^508 + 4p) => Q < 2^255.
  let q_limbs = if cs.has_witness() {
    let l = SignedBigInt::from(lam.int_value(cs).unwrap_or_default());
    let s = SignedBigInt::from(x1.int_value(cs).unwrap_or_default())
      + SignedBigInt::from(x2.int_value(cs).unwrap_or_default())
      + SignedBigInt::from(x3.int_value(cs).unwrap_or_default());
    let p = fq_mod_bigint();
    let num = &l * &l + 4 * &p - s;
    let q_int: SignedBigInt = &num / &p;
    let q = q_int.to_biguint().unwrap_or_default();
    biguint_to_limbs4(&q)
  } else {
    [0u64; 4]
  };
  let q = alloc_bounded_limbs4(cs, q_limbs, [64, 64, 64, 63]);
  let q_mod_r = FqVar::make_mod_r(cs, &q);
  let pr = fq_mod_in_fr();
  let four_pr = cs.constant(Fr::from(4u64) * pr);

  let rhs_r = cs.linear_comb(&[
    (&q_mod_r, pr),
    (&four_pr, -Fr::ONE),
    (&x1.mod_r, Fr::ONE),
    (&x2.mod_r, Fr::ONE),
    (&x3.mod_r, Fr::ONE),
  ]);
  cs.enforce(&lam.mod_r, &lam.mod_r, &rhs_r);

  // Symmetric square: only 6 limb products for i <= j, i + j < 4!
  let mut t_items: [Vec<(Lc, Fr)>; 4] = Default::default();
  for i in 0..4 {
    for j in i..(4 - i) {
      let p_ij = cs.mul(&lam.limbs[i], &lam.limbs[j]);
      let coeff = if i == j { Fr::ONE } else { Fr::from(2u64) };
      t_items[i + j].push((p_ij, coeff));
    }
    for j in 0..(4 - i) {
      t_items[i + j].push((q[i].clone(), -Fr::from(FQ_MOD_LIMBS[j])));
    }
    t_items[i]
      .push((cs.constant(Fr::from(4u64) * Fr::from(FQ_MOD_LIMBS[i])), Fr::ONE));
    t_items[i].push((x1.limbs[i].clone(), -Fr::ONE));
    t_items[i].push((x2.limbs[i].clone(), -Fr::ONE));
    t_items[i].push((x3.limbs[i].clone(), -Fr::ONE));
  }
  let t: [Lc; 4] = std::array::from_fn(|d| {
    let refs: Vec<(&Lc, Fr)> =
      t_items[d].iter().map(|(l, coeff)| (l, *coeff)).collect();
    cs.linear_comb(&refs)
  });
  enforce_mod_2_256_zero(cs, &t, 66, 67);
}

/// Fused G1 y-coordinate check:
/// `lam * (x1 - x3) - (y1 + y3) ≡ 0 (mod p)` (~405 constraints).
fn enforce_g1_y3_eq(
  cs: &mut R1csBuilder,
  lam: &FqVar,
  x1: &FqVar,
  x3: &FqVar,
  y1: &FqVar,
  y3: &FqVar,
) {
  const Q_BIAS_LIMB3: u64 = 3u64 << 61;
  let q_limbs = if cs.has_witness() {
    let l = SignedBigInt::from(lam.int_value(cs).unwrap_or_default());
    let dx = SignedBigInt::from(x1.int_value(cs).unwrap_or_default())
      - SignedBigInt::from(x3.int_value(cs).unwrap_or_default());
    let sy = SignedBigInt::from(y1.int_value(cs).unwrap_or_default())
      + SignedBigInt::from(y3.int_value(cs).unwrap_or_default());
    let p = fq_mod_bigint();
    let q_bias = SignedBigInt::from(Q_BIAS_LIMB3) << 192;
    let num = l * dx - sy + q_bias * &p;
    let q_int: SignedBigInt = &num / &p;
    let q = q_int.to_biguint().unwrap_or_default();
    biguint_to_limbs4(&q)
  } else {
    [0u64; 4]
  };
  let q = alloc_q_lt_3_2_254(cs, q_limbs);
  let q_mod_r = FqVar::make_mod_r(cs, &q);
  let pr = fq_mod_in_fr();
  let q_bias_r = Fr::from(Q_BIAS_LIMB3) * fr_limb_weights()[3];
  let q_bias_pr = cs.constant(q_bias_r * pr);

  let dx_r = cs.sub(&x1.mod_r, &x3.mod_r);
  let rhs_r = cs.linear_comb(&[
    (&q_mod_r, pr),
    (&q_bias_pr, -Fr::ONE),
    (&y1.mod_r, Fr::ONE),
    (&y3.mod_r, Fr::ONE),
  ]);
  cs.enforce(&lam.mod_r, &dx_r, &rhs_r);

  let dx_limbs: [Lc; 4] =
    std::array::from_fn(|i| cs.sub(&x1.limbs[i], &x3.limbs[i]));
  let mut t_items: [Vec<(Lc, Fr)>; 4] = Default::default();
  for i in 0..4 {
    for j in 0..(4 - i) {
      let p_ij = cs.mul(&lam.limbs[i], &dx_limbs[j]);
      t_items[i + j].push((p_ij, Fr::ONE));
      t_items[i + j].push((q[i].clone(), -Fr::from(FQ_MOD_LIMBS[j])));
    }
    t_items[i].push((y1.limbs[i].clone(), -Fr::ONE));
    t_items[i].push((y3.limbs[i].clone(), -Fr::ONE));
  }
  t_items[3].push((
    cs.constant(Fr::from(Q_BIAS_LIMB3) * Fr::from(FQ_MOD_LIMBS[0])),
    Fr::ONE,
  ));
  let t: [Lc; 4] = std::array::from_fn(|d| {
    let refs: Vec<(&Lc, Fr)> =
      t_items[d].iter().map(|(l, coeff)| (l, *coeff)).collect();
    cs.linear_comb(&refs)
  });
  enforce_mod_2_256_zero(cs, &t, 67, 68);
}

// ---------------------------------------------------------------------------
// Section 3: Toom-4 `Poly7` & Direct 12-Coord Fused `Fp12Var`
// ---------------------------------------------------------------------------

/// Unreduced degree-6 limb polynomial `Σ_{d=0}^6 coeff[d] · (2^64)^d` in `ℤ`.
#[derive(Clone, Debug)]
struct Poly7([Lc; 7]);

impl Poly7 {
  fn add(&self, cs: &R1csBuilder, other: &Self) -> Self {
    Self(std::array::from_fn(|d| cs.add(&self.0[d], &other.0[d])))
  }

  fn sub(&self, cs: &R1csBuilder, other: &Self) -> Self {
    Self(std::array::from_fn(|d| cs.sub(&self.0[d], &other.0[d])))
  }

  fn scale(&self, cs: &R1csBuilder, s: Fr) -> Self {
    Self(std::array::from_fn(|d| cs.scale(&self.0[d], s)))
  }

  /// Evaluate `Σ_{d=0}^6 coeff[d] · (2^64)^d` as an exact signed integer in
  /// witness mode.
  fn int_value(&self, cs: &R1csBuilder) -> SignedBigInt {
    let mut acc = SignedBigInt::from(0);
    for d in (0..7).rev() {
      let c = fr_to_signed_small(cs.val(&self.0[d]).unwrap_or(Fr::ZERO));
      acc = (acc << 64) + c;
    }
    acc
  }
}

/// 4-limb unreduced `Fq` linear combination `[l0, l1, l2, l3]` (used for
/// Karatsuba sums `a + b` before feeding into `poly_mul_limbs4`).
#[derive(Clone, Debug)]
struct Limbs4([Lc; 4]);

impl Limbs4 {
  fn from_fq(v: &FqVar) -> Self {
    Self(v.limbs.clone())
  }

  fn add(&self, cs: &R1csBuilder, other: &Self) -> Self {
    Self(std::array::from_fn(|i| cs.add(&self.0[i], &other.0[i])))
  }
}

/// Multiply two degree-3 limb polynomials `A(X) * B(X)` in **7 R1CS constraints**
/// via Toom-4 at `{0, 1, -1, 2, -2, 3, ∞}`.
fn poly_mul_limbs4(cs: &mut R1csBuilder, a: &Limbs4, b: &Limbs4) -> Poly7 {
  let eval_at = |cs: &R1csBuilder, l: &Limbs4, x: i64| -> Lc {
    let xf = if x >= 0 {
      Fr::from(u64::try_from(x).expect("nonneg"))
    } else {
      -Fr::from(u64::try_from(-x).expect("pos"))
    };
    let x2 = xf * xf;
    let x3 = x2 * xf;
    cs.linear_comb(&[
      (&l.0[0], Fr::ONE),
      (&l.0[1], xf),
      (&l.0[2], x2),
      (&l.0[3], x3),
    ])
  };
  let pts: [i64; 6] = [0, 1, -1, 2, -2, 3];
  let mut p_evals = Vec::with_capacity(7);
  for &x in &pts {
    let ax = eval_at(cs, a, x);
    let bx = eval_at(cs, b, x);
    p_evals.push(cs.mul(&ax, &bx));
  }
  // Point ∞: a_3 * b_3.
  p_evals.push(cs.mul(&a.0[3], &b.0[3]));

  let inv_mat = toom4_inv_matrix();
  let coeffs: [Lc; 7] = std::array::from_fn(|d| {
    let items: Vec<(&Lc, Fr)> =
      (0..7).map(|k| (&p_evals[k], inv_mat[d][k])).collect();
    cs.linear_comb(&items)
  });
  Poly7(coeffs)
}

/// Reduce an unreduced [`Poly7`] modulo `p` in exact `ℤ` using 3 paired 128-bit
/// carries + final exact zero check (`u_3 == 0`).
///
/// Requires `|W(2^64)| < 128 * 2^508` (so `Q_bias = 2^262 = 64 * 2^256` keeps
/// `0 <= W + Q_bias * p < 322 * 2^508` and `Q < 2^263`, i.e., `q[4]` is 7 bits).
fn reduce_poly7_mod_p(
  cs: &mut R1csBuilder,
  w: &Poly7,
  zero_rem: bool,
) -> FqVar {
  // Q_bias = 64 * 2^256 = 2^262 (sole nonzero limb is limb 4 = 64).
  const Q_BIAS_LIMB4: u64 = 64;
  let (c_opt, q_limbs) = if cs.has_witness() {
    let w_int = w.int_value(cs);
    let p = fq_mod_bigint();
    let q_bias = SignedBigInt::from(Q_BIAS_LIMB4) << 256;
    let num = w_int + q_bias * &p;
    let q_int: SignedBigInt = &num / &p;
    let q = q_int.to_biguint().unwrap_or_default();
    let rem_int: SignedBigInt = &num % &p;
    let rem = rem_int.to_biguint().unwrap_or_default();
    let c = if zero_rem {
      None
    } else {
      Some(Fq::from_le_bytes_mod_order(&rem.to_bytes_le()))
    };
    (c, biguint_to_limbs5(&q))
  } else {
    (None, [0u64; 5])
  };
  let c =
    if zero_rem { FqVar::zero(cs) } else { FqVar::alloc_witness(cs, c_opt) };
  // Q has 5 limbs: 64, 64, 64, 64, 7 bits = 263 bits.
  let q_widths = [64usize, 64, 64, 64, 7];
  let q: [Lc; 5] = std::array::from_fn(|i| {
    let limb = cs.alloc_witness(|| Fr::from(q_limbs[i]));
    let _ = cs.to_bits_le(&limb, q_widths[i]);
    limb
  });

  // Compute degree-0..7 coefficients t[0..8] of
  //   W(X) + Q_BIAS_LIMB4 * X^4 * P(X) - Q(X) * P(X) - C(X).
  let mut t_items: [Vec<(Lc, Fr)>; 8] = Default::default();
  for (items, limb) in t_items.iter_mut().zip(&w.0) {
    items.push((limb.clone(), Fr::ONE));
  }
  for j in 0..4 {
    t_items[4 + j].push((
      cs.constant(Fr::from(Q_BIAS_LIMB4) * Fr::from(FQ_MOD_LIMBS[j])),
      Fr::ONE,
    ));
    t_items[j].push((c.limbs[j].clone(), -Fr::ONE));
  }
  for i in 0..5 {
    for j in 0..4 {
      t_items[i + j].push((q[i].clone(), -Fr::from(FQ_MOD_LIMBS[j])));
    }
  }
  let t: [Lc; 8] = std::array::from_fn(|d| {
    let refs: Vec<(&Lc, Fr)> =
      t_items[d].iter().map(|(l, coeff)| (l, *coeff)).collect();
    cs.linear_comb(&refs)
  });

  // Exact 3-carry telescoping check in ℤ:
  //   u0 = t0 + 2^64 t1 = 2^128 k0          (|k0| < 2^74 -> 75 bits biased)
  //   u1 = t2 + 2^64 t3 + k0 = 2^128 k1     (|k1| < 2^75 -> 76 bits biased)
  //   u2 = t4 + 2^64 t5 + k1 = 2^128 k2     (|k2| < 2^75 -> 76 bits biased)
  //   u3 = t6 + 2^64 t7 + k2 = 0
  let w64 = fr_two_64();
  let w128 = fr_two_128();
  let carry_bits = [74usize, 75, 75];
  let mut prev_k_lc = cs.zero();
  let mut prev_k_int = SignedBigInt::from(0);
  for pair in 0..3 {
    let b = carry_bits[pair];
    let bias_int = SignedBigInt::from(1u128 << b);
    let bias_fr = cs.constant(Fr::from(1u128 << b));
    let u = cs.linear_comb(&[
      (&t[2 * pair], Fr::ONE),
      (&t[2 * pair + 1], w64),
      (&prev_k_lc, Fr::ONE),
    ]);
    let k_int = if cs.has_witness() {
      let lo = fr_to_signed_small(cs.val(&t[2 * pair]).unwrap_or(Fr::ZERO));
      let hi = fr_to_signed_small(cs.val(&t[2 * pair + 1]).unwrap_or(Fr::ZERO));
      let u_int = lo + (hi << 64) + &prev_k_int;
      u_int >> 128
    } else {
      SignedBigInt::from(0)
    };
    let k_biased =
      cs.alloc_witness(|| signed_bigint_to_fr(&(&k_int + &bias_int)));
    let _ = cs.to_bits_le(&k_biased, b + 1);
    let k_lc = cs.sub(&k_biased, &bias_fr);
    let k_shifted = cs.scale(&k_lc, w128);
    cs.enforce_eq(&u, &k_shifted);
    prev_k_lc = k_lc;
    prev_k_int = k_int;
  }
  let u3 =
    cs.linear_comb(&[(&t[6], Fr::ONE), (&t[7], w64), (&prev_k_lc, Fr::ONE)]);
  cs.enforce_zero(&u3);
  c
}

/// Fused G1 doubling slope check: `2 * y1 * lam - 3 * x1^2 ≡ 0 (mod p)` via
/// Toom-4 + exact 3-carry schoolbook (~480 constraints, zero CRT overflow risk).
fn enforce_g1_double_slope_eq(
  cs: &mut R1csBuilder,
  lam: &FqVar,
  x1: &FqVar,
  y1: &FqVar,
) {
  let l_l = Limbs4::from_fq(lam);
  let x_l = Limbs4::from_fq(x1);
  let y_l = Limbs4::from_fq(y1);
  let yl = poly_mul_limbs4(cs, &y_l, &l_l);
  let x2 = poly_mul_limbs4(cs, &x_l, &x_l);
  let lhs = yl.scale(cs, Fr::from(2u64)).sub(cs, &x2.scale(cs, Fr::from(3u64)));
  let _ = reduce_poly7_mod_p(cs, &lhs, true);
}

// --- Unreduced Tower Multiplication (Fp2, Fp6, Fp12 over Poly7) ---

type Poly7Fp2 = [Poly7; 2];
type Poly7Fp6 = [Poly7Fp2; 3];
type Poly7Fp12 = [Poly7Fp6; 2];

type LimbsFp2 = [Limbs4; 2];
type LimbsFp6 = [LimbsFp2; 3];
type LimbsFp12 = [LimbsFp6; 2];

fn limbs_fp2_add(cs: &R1csBuilder, a: &LimbsFp2, b: &LimbsFp2) -> LimbsFp2 {
  [a[0].add(cs, &b[0]), a[1].add(cs, &b[1])]
}

fn limbs_fp6_add(cs: &R1csBuilder, a: &LimbsFp6, b: &LimbsFp6) -> LimbsFp6 {
  [
    limbs_fp2_add(cs, &a[0], &b[0]),
    limbs_fp2_add(cs, &a[1], &b[1]),
    limbs_fp2_add(cs, &a[2], &b[2]),
  ]
}

fn poly_fp2_add(cs: &R1csBuilder, a: &Poly7Fp2, b: &Poly7Fp2) -> Poly7Fp2 {
  [a[0].add(cs, &b[0]), a[1].add(cs, &b[1])]
}

fn poly_fp2_sub(cs: &R1csBuilder, a: &Poly7Fp2, b: &Poly7Fp2) -> Poly7Fp2 {
  [a[0].sub(cs, &b[0]), a[1].sub(cs, &b[1])]
}

/// Multiply by BN254 non-residue `ξ = 9 + u`:
/// `(a0 + a1·u)(9 + u) = (9·a0 - a1) + (a0 + 9·a1)·u` (0 constraints).
fn poly_fp2_mul_xi(cs: &R1csBuilder, a: &Poly7Fp2) -> Poly7Fp2 {
  let nine = Fr::from(9u64);
  let c0 = a[0].scale(cs, nine).sub(cs, &a[1]);
  let c1 = a[0].add(cs, &a[1].scale(cs, nine));
  [c0, c1]
}

/// Karatsuba `Fp2` mul over `Poly7` (3 Toom-4 muls = 21 constraints).
fn poly_fp2_mul(cs: &mut R1csBuilder, a: &LimbsFp2, b: &LimbsFp2) -> Poly7Fp2 {
  let v0 = poly_mul_limbs4(cs, &a[0], &b[0]);
  let v1 = poly_mul_limbs4(cs, &a[1], &b[1]);
  let a01 = a[0].add(cs, &a[1]);
  let b01 = b[0].add(cs, &b[1]);
  let v01 = poly_mul_limbs4(cs, &a01, &b01);
  let c0 = v0.sub(cs, &v1);
  let c1 = v01.sub(cs, &v0).sub(cs, &v1);
  [c0, c1]
}

fn poly_fp6_add(cs: &R1csBuilder, a: &Poly7Fp6, b: &Poly7Fp6) -> Poly7Fp6 {
  [
    poly_fp2_add(cs, &a[0], &b[0]),
    poly_fp2_add(cs, &a[1], &b[1]),
    poly_fp2_add(cs, &a[2], &b[2]),
  ]
}

fn poly_fp6_sub(cs: &R1csBuilder, a: &Poly7Fp6, b: &Poly7Fp6) -> Poly7Fp6 {
  [
    poly_fp2_sub(cs, &a[0], &b[0]),
    poly_fp2_sub(cs, &a[1], &b[1]),
    poly_fp2_sub(cs, &a[2], &b[2]),
  ]
}

/// Multiply an `Fp6` polynomial by `v` modulo `v^3 - ξ`: `(c0, c1, c2) -> (ξ·c2, c0, c1)`.
fn poly_fp6_mul_v(cs: &R1csBuilder, a: &Poly7Fp6) -> Poly7Fp6 {
  [poly_fp2_mul_xi(cs, &a[2]), a[0].clone(), a[1].clone()]
}

/// Karatsuba `Fp6` mul over `Poly7` (6 `Fp2` muls = 126 constraints).
fn poly_fp6_mul(cs: &mut R1csBuilder, a: &LimbsFp6, b: &LimbsFp6) -> Poly7Fp6 {
  let v0 = poly_fp2_mul(cs, &a[0], &b[0]);
  let v1 = poly_fp2_mul(cs, &a[1], &b[1]);
  let v2 = poly_fp2_mul(cs, &a[2], &b[2]);

  let a12 = limbs_fp2_add(cs, &a[1], &a[2]);
  let b12 = limbs_fp2_add(cs, &b[1], &b[2]);
  let t12 = poly_fp2_mul(cs, &a12, &b12);
  let c0 = poly_fp2_add(
    cs,
    &v0,
    &poly_fp2_mul_xi(cs, &poly_fp2_sub(cs, &poly_fp2_sub(cs, &t12, &v1), &v2)),
  );

  let a01 = limbs_fp2_add(cs, &a[0], &a[1]);
  let b01 = limbs_fp2_add(cs, &b[0], &b[1]);
  let t01 = poly_fp2_mul(cs, &a01, &b01);
  let c1 = poly_fp2_add(
    cs,
    &poly_fp2_sub(cs, &poly_fp2_sub(cs, &t01, &v0), &v1),
    &poly_fp2_mul_xi(cs, &v2),
  );

  let a02 = limbs_fp2_add(cs, &a[0], &a[2]);
  let b02 = limbs_fp2_add(cs, &b[0], &b[2]);
  let t02 = poly_fp2_mul(cs, &a02, &b02);
  let c2 =
    poly_fp2_add(cs, &poly_fp2_sub(cs, &poly_fp2_sub(cs, &t02, &v0), &v2), &v1);
  [c0, c1, c2]
}

/// Sparse `Fp6` multiplication by `(b0, b1, 0)` (5 `Fp2` muls = 105 constraints).
fn poly_fp6_mul_by_01(
  cs: &mut R1csBuilder,
  a: &LimbsFp6,
  b0: &LimbsFp2,
  b1: &LimbsFp2,
) -> Poly7Fp6 {
  let a0b0 = poly_fp2_mul(cs, &a[0], b0);
  let a1b1 = poly_fp2_mul(cs, &a[1], b1);
  let a2b1 = poly_fp2_mul(cs, &a[2], b1);
  let a2b0 = poly_fp2_mul(cs, &a[2], b0);
  let a01 = limbs_fp2_add(cs, &a[0], &a[1]);
  let b01 = limbs_fp2_add(cs, b0, b1);
  let t01 = poly_fp2_mul(cs, &a01, &b01);

  let c0 = poly_fp2_add(cs, &a0b0, &poly_fp2_mul_xi(cs, &a2b1));
  let c1 = poly_fp2_sub(cs, &poly_fp2_sub(cs, &t01, &a0b0), &a1b1);
  let c2 = poly_fp2_add(cs, &a2b0, &a1b1);
  [c0, c1, c2]
}

/// Non-native BN254 `Fp2` element (`c0 + c1·u`).
#[derive(Clone, Debug)]
pub struct Fp2Var {
  pub c0: FqVar,
  pub c1: FqVar,
}

impl Fp2Var {
  pub fn constant(cs: &R1csBuilder, v: Fq2) -> Self {
    Self { c0: FqVar::constant(cs, v.c0), c1: FqVar::constant(cs, v.c1) }
  }

  pub fn value(&self, cs: &R1csBuilder) -> Option<Fq2> {
    Some(Fq2::new(self.c0.value(cs)?, self.c1.value(cs)?))
  }

  pub fn add(&self, cs: &mut R1csBuilder, other: &Self) -> Self {
    Self { c0: self.c0.add(cs, &other.c0), c1: self.c1.add(cs, &other.c1) }
  }

  pub fn sub(&self, cs: &mut R1csBuilder, other: &Self) -> Self {
    Self { c0: self.c0.sub(cs, &other.c0), c1: self.c1.sub(cs, &other.c1) }
  }

  pub fn mul(&self, cs: &mut R1csBuilder, other: &Self) -> Self {
    let a = [Limbs4::from_fq(&self.c0), Limbs4::from_fq(&self.c1)];
    let b = [Limbs4::from_fq(&other.c0), Limbs4::from_fq(&other.c1)];
    let p = poly_fp2_mul(cs, &a, &b);
    Self {
      c0: reduce_poly7_mod_p(cs, &p[0], false),
      c1: reduce_poly7_mod_p(cs, &p[1], false),
    }
  }
}

/// Non-native BN254 `Fp6` element (`c0 + c1·v + c2·v^2`).
#[derive(Clone, Debug)]
pub struct Fp6Var {
  pub c0: Fp2Var,
  pub c1: Fp2Var,
  pub c2: Fp2Var,
}

impl Fp6Var {
  pub fn constant(cs: &R1csBuilder, v: Fq6) -> Self {
    Self {
      c0: Fp2Var::constant(cs, v.c0),
      c1: Fp2Var::constant(cs, v.c1),
      c2: Fp2Var::constant(cs, v.c2),
    }
  }

  pub fn value(&self, cs: &R1csBuilder) -> Option<Fq6> {
    Some(Fq6::new(self.c0.value(cs)?, self.c1.value(cs)?, self.c2.value(cs)?))
  }
}

/// Non-native BN254 `Fp12` element (`c0 + c1·w`, flat 12 `FqVar`s in
/// `ark_bn254::Fq12` order).
#[derive(Clone, Debug)]
pub struct Fp12Var {
  pub c0: Fp6Var,
  pub c1: Fp6Var,
}

impl Fp12Var {
  pub fn constant(cs: &R1csBuilder, v: Fq12) -> Self {
    Self { c0: Fp6Var::constant(cs, v.c0), c1: Fp6Var::constant(cs, v.c1) }
  }

  pub fn one(cs: &R1csBuilder) -> Self {
    Self::constant(cs, Fq12::ONE)
  }

  pub fn alloc_witness(cs: &mut R1csBuilder, val: Option<Fq12>) -> Self {
    let f = |sel: fn(Fq12) -> Fq| val.map(sel);
    Self {
      c0: Fp6Var {
        c0: Fp2Var {
          c0: FqVar::alloc_witness(cs, f(|v| v.c0.c0.c0)),
          c1: FqVar::alloc_witness(cs, f(|v| v.c0.c0.c1)),
        },
        c1: Fp2Var {
          c0: FqVar::alloc_witness(cs, f(|v| v.c0.c1.c0)),
          c1: FqVar::alloc_witness(cs, f(|v| v.c0.c1.c1)),
        },
        c2: Fp2Var {
          c0: FqVar::alloc_witness(cs, f(|v| v.c0.c2.c0)),
          c1: FqVar::alloc_witness(cs, f(|v| v.c0.c2.c1)),
        },
      },
      c1: Fp6Var {
        c0: Fp2Var {
          c0: FqVar::alloc_witness(cs, f(|v| v.c1.c0.c0)),
          c1: FqVar::alloc_witness(cs, f(|v| v.c1.c0.c1)),
        },
        c1: Fp2Var {
          c0: FqVar::alloc_witness(cs, f(|v| v.c1.c1.c0)),
          c1: FqVar::alloc_witness(cs, f(|v| v.c1.c1.c1)),
        },
        c2: Fp2Var {
          c0: FqVar::alloc_witness(cs, f(|v| v.c1.c2.c0)),
          c1: FqVar::alloc_witness(cs, f(|v| v.c1.c2.c1)),
        },
      },
    }
  }

  pub fn value(&self, cs: &R1csBuilder) -> Option<Fq12> {
    Some(Fq12::new(self.c0.value(cs)?, self.c1.value(cs)?))
  }

  fn as_limbs(&self) -> LimbsFp12 {
    [
      [
        [Limbs4::from_fq(&self.c0.c0.c0), Limbs4::from_fq(&self.c0.c0.c1)],
        [Limbs4::from_fq(&self.c0.c1.c0), Limbs4::from_fq(&self.c0.c1.c1)],
        [Limbs4::from_fq(&self.c0.c2.c0), Limbs4::from_fq(&self.c0.c2.c1)],
      ],
      [
        [Limbs4::from_fq(&self.c1.c0.c0), Limbs4::from_fq(&self.c1.c0.c1)],
        [Limbs4::from_fq(&self.c1.c1.c0), Limbs4::from_fq(&self.c1.c1.c1)],
        [Limbs4::from_fq(&self.c1.c2.c0), Limbs4::from_fq(&self.c1.c2.c1)],
      ],
    ]
  }

  fn from_poly12(cs: &mut R1csBuilder, p: &Poly7Fp12) -> Self {
    let mut r =
      |i: usize, j: usize, k: usize| reduce_poly7_mod_p(cs, &p[i][j][k], false);
    Self {
      c0: Fp6Var {
        c0: Fp2Var { c0: r(0, 0, 0), c1: r(0, 0, 1) },
        c1: Fp2Var { c0: r(0, 1, 0), c1: r(0, 1, 1) },
        c2: Fp2Var { c0: r(0, 2, 0), c1: r(0, 2, 1) },
      },
      c1: Fp6Var {
        c0: Fp2Var { c0: r(1, 0, 0), c1: r(1, 0, 1) },
        c1: Fp2Var { c0: r(1, 1, 0), c1: r(1, 1, 1) },
        c2: Fp2Var { c0: r(1, 2, 0), c1: r(1, 2, 1) },
      },
    }
  }

  /// Full `Fp12` multiplication with direct 12-coordinate reduction (~9,350
  /// constraints instead of ~24,000 for tower-reduced `Fp12::mul`).
  pub fn mul(&self, cs: &mut R1csBuilder, other: &Self) -> Self {
    let a = self.as_limbs();
    let b = other.as_limbs();
    let v0 = poly_fp6_mul(cs, &a[0], &b[0]);
    let v1 = poly_fp6_mul(cs, &a[1], &b[1]);
    let a01 = limbs_fp6_add(cs, &a[0], &a[1]);
    let b01 = limbs_fp6_add(cs, &b[0], &b[1]);
    let t01 = poly_fp6_mul(cs, &a01, &b01);
    let c0 = poly_fp6_add(cs, &v0, &poly_fp6_mul_v(cs, &v1));
    let c1 = poly_fp6_sub(cs, &poly_fp6_sub(cs, &t01, &v0), &v1);
    Self::from_poly12(cs, &[c0, c1])
  }

  /// Full `Fp12` squaring via complex formula (only 2 `Fp6` muls = 252 Toom-4
  /// muls + 12 reductions, ~9,220 constraints).
  pub fn square(&self, cs: &mut R1csBuilder) -> Self {
    // (a0 + a1 w)^2 = (a0^2 + v a1^2) + 2 a0 a1 w
    // Complex trick:
    //   ab = a0 * a1
    //   c0 = (a0 + a1) * (a0 + v*a1) - ab - v*ab
    //   c1 = 2 * ab
    // Wait: a0 + v*a1 has ξ multiplication on a1.c2 (coeff up to 10);
    // direct (a0^2 + v*a1^2, 2*a0*a1) uses 3 Fp6 muls (378 vs 252) while keeping
    // max_mult <= 102 identical to `mul`. Actually check a0^2 + v*a1^2 with
    // `a0^2 = Fp6::sqr` (5 Fp2 muls) + `a1^2` (5 Fp2 muls) + `a0*a1` (6 Fp2 muls)
    // = 16 Fp2 muls (336 constraints) — still <= 102 max_mult!
    let a = self.as_limbs();
    let a0_sq = poly_fp6_mul(cs, &a[0], &a[0]);
    let a1_sq = poly_fp6_mul(cs, &a[1], &a[1]);
    let a0a1 = poly_fp6_mul(cs, &a[0], &a[1]);
    let c0 = poly_fp6_add(cs, &a0_sq, &poly_fp6_mul_v(cs, &a1_sq));
    let two = Fr::from(2u64);
    let c1: Poly7Fp6 = std::array::from_fn(|j| {
      [a0a1[j][0].scale(cs, two), a0a1[j][1].scale(cs, two)]
    });
    Self::from_poly12(cs, &[c0, c1])
  }

  /// Multiply `self` by a 01234-sparse element `(b0_0, b0_1, b0_2) + (b1_0, b1_1, 0) w`
  /// (the product of two normalized BN254 Miller lines `L0 * L1`).
  pub fn mul_by_01234(
    &self,
    cs: &mut R1csBuilder,
    b0: &Fp6Var,
    b1_0: &Fp2Var,
    b1_1: &Fp2Var,
  ) -> Self {
    let a = self.as_limbs();
    let b0_l: LimbsFp6 = [
      [Limbs4::from_fq(&b0.c0.c0), Limbs4::from_fq(&b0.c0.c1)],
      [Limbs4::from_fq(&b0.c1.c0), Limbs4::from_fq(&b0.c1.c1)],
      [Limbs4::from_fq(&b0.c2.c0), Limbs4::from_fq(&b0.c2.c1)],
    ];
    let b1_0_l = [Limbs4::from_fq(&b1_0.c0), Limbs4::from_fq(&b1_0.c1)];
    let b1_1_l = [Limbs4::from_fq(&b1_1.c0), Limbs4::from_fq(&b1_1.c1)];
    let v0 = poly_fp6_mul(cs, &a[0], &b0_l);
    let v1 = poly_fp6_mul_by_01(cs, &a[1], &b1_0_l, &b1_1_l);
    let a01 = limbs_fp6_add(cs, &a[0], &a[1]);
    let b01: LimbsFp6 = [
      limbs_fp2_add(cs, &b0_l[0], &b1_0_l),
      limbs_fp2_add(cs, &b0_l[1], &b1_1_l),
      b0_l[2].clone(),
    ];
    let t01 = poly_fp6_mul(cs, &a01, &b01);
    let c0 = poly_fp6_add(cs, &v0, &poly_fp6_mul_v(cs, &v1));
    let c1 = poly_fp6_sub(cs, &poly_fp6_sub(cs, &t01, &v0), &v1);
    Self::from_poly12(cs, &[c0, c1])
  }

  /// Multiply `self` by an `Fp6` element `s` (`s.c1 == 0`).
  pub fn mul_by_fp6(&self, cs: &mut R1csBuilder, s: &Fp6Var) -> Self {
    let a = self.as_limbs();
    let s_l: LimbsFp6 = [
      [Limbs4::from_fq(&s.c0.c0), Limbs4::from_fq(&s.c0.c1)],
      [Limbs4::from_fq(&s.c1.c0), Limbs4::from_fq(&s.c1.c1)],
      [Limbs4::from_fq(&s.c2.c0), Limbs4::from_fq(&s.c2.c1)],
    ];
    let c0 = poly_fp6_mul(cs, &a[0], &s_l);
    let c1 = poly_fp6_mul(cs, &a[1], &s_l);
    Self::from_poly12(cs, &[c0, c1])
  }

  /// Exact Frobenius endomorphism `self^(p^power)` for `power ∈ {1, 2, 3}`,
  /// deriving the exact `Fq2` constants directly from `ark_bn254::Fq12`.
  pub fn frobenius_map(&self, cs: &mut R1csBuilder, power: usize) -> Self {
    let conj_if_odd = |cs: &mut R1csBuilder, x: &Fp2Var| -> Fp2Var {
      if power % 2 == 1 {
        Fp2Var { c0: x.c0.clone(), c1: x.c1.neg(cs) }
      } else {
        x.clone()
      }
    };
    let basis_frob_coeff = |idx: usize| -> Fq2 {
      // idx: 0 -> v, 1 -> v^2, 2 -> w, 3 -> vw, 4 -> v^2 w
      let mut el = match idx {
        0 => Fq12::new(Fq6::new(Fq2::ZERO, Fq2::ONE, Fq2::ZERO), Fq6::ZERO),
        1 => Fq12::new(Fq6::new(Fq2::ZERO, Fq2::ZERO, Fq2::ONE), Fq6::ZERO),
        2 => Fq12::new(Fq6::ZERO, Fq6::new(Fq2::ONE, Fq2::ZERO, Fq2::ZERO)),
        3 => Fq12::new(Fq6::ZERO, Fq6::new(Fq2::ZERO, Fq2::ONE, Fq2::ZERO)),
        4 => Fq12::new(Fq6::ZERO, Fq6::new(Fq2::ZERO, Fq2::ZERO, Fq2::ONE)),
        _ => unreachable!(),
      };
      el.frobenius_map_in_place(power);
      match idx {
        0 => el.c0.c1,
        1 => el.c0.c2,
        2 => el.c1.c0,
        3 => el.c1.c1,
        4 => el.c1.c2,
        _ => unreachable!(),
      }
    };
    let scale_fp2_const =
      |cs: &mut R1csBuilder, x: &Fp2Var, k: Fq2| -> Fp2Var {
        if k == Fq2::ONE {
          x.clone()
        } else if k.c1.is_zero() {
          Fp2Var { c0: x.c0.mul_const(cs, k.c0), c1: x.c1.mul_const(cs, k.c0) }
        } else {
          let kc = Fp2Var::constant(cs, k);
          x.mul(cs, &kc)
        }
      };
    let c00 = conj_if_odd(cs, &self.c0.c0);
    let t01 = conj_if_odd(cs, &self.c0.c1);
    let c01 = scale_fp2_const(cs, &t01, basis_frob_coeff(0));
    let t02 = conj_if_odd(cs, &self.c0.c2);
    let c02 = scale_fp2_const(cs, &t02, basis_frob_coeff(1));
    let t10 = conj_if_odd(cs, &self.c1.c0);
    let c10 = scale_fp2_const(cs, &t10, basis_frob_coeff(2));
    let t11 = conj_if_odd(cs, &self.c1.c1);
    let c11 = scale_fp2_const(cs, &t11, basis_frob_coeff(3));
    let t12 = conj_if_odd(cs, &self.c1.c2);
    let c12 = scale_fp2_const(cs, &t12, basis_frob_coeff(4));
    Self {
      c0: Fp6Var { c0: c00, c1: c01, c2: c02 },
      c1: Fp6Var { c0: c10, c1: c11, c2: c12 },
    }
  }

  /// Witness-hinted inverse `self^{-1}` in `Fp12` (enforces `self * inv == 1`,
  /// which simultaneously proves `self != 0`).
  pub fn inv(&self, cs: &mut R1csBuilder) -> Self {
    let inv_opt = self.value(cs).map(|v| v.inverse().unwrap_or(Fq12::ZERO));
    let inv = Self::alloc_witness(cs, inv_opt);
    let prod = self.mul(cs, &inv);
    let one = Self::one(cs);
    prod.enforce_equal(cs, &one);
    inv
  }

  /// Enforce `self == other` in `Fp12` (12 `FqVar::enforce_equal` calls).
  pub fn enforce_equal(&self, cs: &mut R1csBuilder, other: &Self) {
    self.c0.c0.c0.enforce_equal(cs, &other.c0.c0.c0);
    self.c0.c0.c1.enforce_equal(cs, &other.c0.c0.c1);
    self.c0.c1.c0.enforce_equal(cs, &other.c0.c1.c0);
    self.c0.c1.c1.enforce_equal(cs, &other.c0.c1.c1);
    self.c0.c2.c0.enforce_equal(cs, &other.c0.c2.c0);
    self.c0.c2.c1.enforce_equal(cs, &other.c0.c2.c1);
    self.c1.c0.c0.enforce_equal(cs, &other.c1.c0.c0);
    self.c1.c0.c1.enforce_equal(cs, &other.c1.c0.c1);
    self.c1.c1.c0.enforce_equal(cs, &other.c1.c1.c0);
    self.c1.c1.c1.enforce_equal(cs, &other.c1.c1.c1);
    self.c1.c2.c0.enforce_equal(cs, &other.c1.c2.c0);
    self.c1.c2.c1.enforce_equal(cs, &other.c1.c2.c1);
  }
}

// ---------------------------------------------------------------------------
// Section 4: BN254 `G1Var` Arithmetic & MSMs
// ---------------------------------------------------------------------------

/// Non-native BN254 affine G1 point `(x, y, is_inf)` with canonical infinity
/// encoding (`is_inf == 1 => x == 0 && y == 0`).
#[derive(Clone, Debug)]
pub struct G1Var {
  pub x: FqVar,
  pub y: FqVar,
  pub is_inf: Lc,
}

/// Non-infinity BN254 affine G1 point `(x, y)` (used inside MSM inner loops).
#[derive(Clone, Debug)]
struct G1NonInf {
  x: FqVar,
  y: FqVar,
}

impl G1NonInf {
  fn constant(cs: &R1csBuilder, pt: G1Affine) -> Self {
    assert!(!pt.is_zero(), "G1NonInf cannot be identity");
    Self { x: FqVar::constant(cs, pt.x), y: FqVar::constant(cs, pt.y) }
  }

  fn neg(&self, cs: &mut R1csBuilder) -> Self {
    Self { x: self.x.clone(), y: self.y.neg(cs) }
  }

  fn select(cs: &mut R1csBuilder, cond: &Lc, a: &Self, b: &Self) -> Self {
    Self {
      x: FqVar::select(cs, cond, &a.x, &b.x),
      y: FqVar::select(cs, cond, &a.y, &b.y),
    }
  }

  /// Incomplete affine addition `self + other` enforcing `self.x ≢ other.x (mod p)`.
  fn add_incomplete(&self, cs: &mut R1csBuilder, other: &Self) -> Self {
    self.x.enforce_not_equal(cs, &other.x);
    let (lam_opt, x3_opt, y3_opt) = if cs.has_witness() {
      let x1 = self.x.value(cs).unwrap_or(Fq::ZERO);
      let y1 = self.y.value(cs).unwrap_or(Fq::ZERO);
      let x2 = other.x.value(cs).unwrap_or(Fq::ZERO);
      let y2 = other.y.value(cs).unwrap_or(Fq::ZERO);
      let lam = (y2 - y1) * (x2 - x1).inverse().unwrap_or(Fq::ZERO);
      let x3 = lam * lam - x1 - x2;
      let y3 = lam * (x1 - x3) - y1;
      (Some(lam), Some(x3), Some(y3))
    } else {
      (None, None, None)
    };
    let lam = FqVar::alloc_witness(cs, lam_opt);
    let x3 = FqVar::alloc_witness(cs, x3_opt);
    let y3 = FqVar::alloc_witness(cs, y3_opt);
    enforce_g1_slope_eq(cs, &lam, &other.x, &self.x, &other.y, &self.y);
    enforce_g1_x3_eq(cs, &lam, &self.x, &other.x, &x3);
    enforce_g1_y3_eq(cs, &lam, &self.x, &x3, &self.y, &y3);
    Self { x: x3, y: y3 }
  }

  /// Non-infinity affine doubling `2 * self` on BN254 `y^2 = x^3 + 3` (`y != 0`
  /// holds automatically for every non-infinity BN254 G1 point).
  fn double(&self, cs: &mut R1csBuilder) -> Self {
    let (lam_opt, x3_opt, y3_opt) = if cs.has_witness() {
      let x1 = self.x.value(cs).unwrap_or(Fq::ZERO);
      let y1 = self.y.value(cs).unwrap_or(Fq::ZERO);
      let lam =
        (Fq::from(3u64) * x1 * x1) * (y1 + y1).inverse().unwrap_or(Fq::ZERO);
      let x3 = lam * lam - x1 - x1;
      let y3 = lam * (x1 - x3) - y1;
      (Some(lam), Some(x3), Some(y3))
    } else {
      (None, None, None)
    };
    let lam = FqVar::alloc_witness(cs, lam_opt);
    let x3 = FqVar::alloc_witness(cs, x3_opt);
    let y3 = FqVar::alloc_witness(cs, y3_opt);
    enforce_g1_double_slope_eq(cs, &lam, &self.x, &self.y);
    enforce_g1_x3_eq(cs, &lam, &self.x, &self.x, &x3);
    enforce_g1_y3_eq(cs, &lam, &self.x, &x3, &self.y, &y3);
    Self { x: x3, y: y3 }
  }
}

impl G1Var {
  /// Constant BN254 G1 point (0 constraints).
  pub fn constant(cs: &R1csBuilder, pt: G1Affine) -> Self {
    if pt.is_zero() {
      Self { x: FqVar::zero(cs), y: FqVar::zero(cs), is_inf: cs.one() }
    } else {
      Self {
        x: FqVar::constant(cs, pt.x),
        y: FqVar::constant(cs, pt.y),
        is_inf: cs.zero(),
      }
    }
  }

  /// Identity point `O`.
  pub fn identity(cs: &R1csBuilder) -> Self {
    Self::constant(cs, G1Affine::identity())
  }

  /// Allocate a private G1 point with strict canonical `< p` coordinates,
  /// canonical infinity encoding (`is_inf == 1 => x == y == 0`), and BN254
  /// curve equation `y^2 = x^3 + 3` when `is_inf == 0`.
  ///
  /// Returns `(G1Var, raw_64_be_bytes)` matching `plonk::native::transcript::g1_raw_bytes`
  /// byte-for-byte with zero extra bit decompositions.
  pub fn alloc_checked_with_raw_bytes(
    cs: &mut R1csBuilder,
    pt: Option<G1Affine>,
  ) -> (Self, [Sha256Byte; 64]) {
    let is_inf = cs.alloc_bool(|| pt.is_some_and(|p| p.is_zero()));
    let x_val = pt.map(|p| if p.is_zero() { Fq::ZERO } else { p.x });
    let y_val = pt.map(|p| if p.is_zero() { Fq::ZERO } else { p.y });
    let (x, x_bits) = FqVar::alloc_canonical(cs, x_val);
    let (y, y_bits) = FqVar::alloc_canonical(cs, y_val);

    // Enforce canonical infinity encoding: is_inf == 1 => x == 0 && y == 0.
    let zero = cs.zero();
    for i in 0..4 {
      cs.enforce(&is_inf, &x.limbs[i], &zero);
      cs.enforce(&is_inf, &y.limbs[i], &zero);
    }

    // Enforce y^2 == x^3 + 3 * (1 - is_inf) (mod p).
    let x_sq = x.mul(cs, &x);
    let x_cu = x_sq.mul(cs, &x);
    let y_sq = y.mul(cs, &y);
    let not_inf = cs.not(&is_inf);
    let three_not_inf_limb0 = cs.scale(&not_inf, Fr::from(3u64));
    let b_term = FqVar {
      limbs: [three_not_inf_limb0.clone(), cs.zero(), cs.zero(), cs.zero()],
      mod_r: three_not_inf_limb0,
    };
    let rhs = x_cu.add(cs, &b_term);
    y_sq.enforce_equal(cs, &rhs);

    let x_bytes = bits_le_254_to_be_bytes(cs, &x_bits);
    let y_bytes = bits_le_254_to_be_bytes(cs, &y_bits);
    let raw: [Sha256Byte; 64] = std::array::from_fn(|i| {
      if i < 32 { x_bytes[i].clone() } else { y_bytes[i - 32].clone() }
    });
    (Self { x, y, is_inf }, raw)
  }

  /// Extract concrete `G1Affine` witness value in witness mode.
  pub fn value(&self, cs: &R1csBuilder) -> Option<G1Affine> {
    if !cs.has_witness() {
      return None;
    }
    if cs.val(&self.is_inf)? == Fr::ONE {
      return Some(G1Affine::identity());
    }
    Some(G1Affine::new_unchecked(self.x.value(cs)?, self.y.value(cs)?))
  }

  /// Negate `-self` (preserving `is_inf` and canonical `y == 0` when inf).
  pub fn neg(&self, cs: &mut R1csBuilder) -> Self {
    let neg_y = self.y.neg(cs);
    let zero_fq = FqVar::zero(cs);
    let y = FqVar::select(cs, &self.is_inf, &zero_fq, &neg_y);
    Self { x: self.x.clone(), y, is_inf: self.is_inf.clone() }
  }

  /// Conditional select (`cond == 1 ? if_true : if_false`).
  pub fn select(
    cs: &mut R1csBuilder,
    cond: &Lc,
    if_true: &Self,
    if_false: &Self,
  ) -> Self {
    Self {
      x: FqVar::select(cs, cond, &if_true.x, &if_false.x),
      y: FqVar::select(cs, cond, &if_true.y, &if_false.y),
      is_inf: cs.select(cond, &if_true.is_inf, &if_false.is_inf),
    }
  }

  /// Complete BN254 G1 addition handling all edge cases (`O`, `P + P`, `P + (-P)`,
  /// and general `P + Q`).
  pub fn add_complete(&self, cs: &mut R1csBuilder, other: &Self) -> Self {
    let g1 = G1Affine::generator();
    let g2 = (G1Projective::from(g1) + G1Projective::from(g1)).into_affine();
    let dummy1 = G1NonInf::constant(cs, g1);
    let dummy2 = G1NonInf::constant(cs, g2);

    let x_eq = self.x.is_equal(cs, &other.x);
    let y_eq = self.y.is_equal(cs, &other.y);
    let any_inf = cs.or(&self.is_inf, &other.is_inf);
    let use_dummy_add = cs.or(&any_inf, &x_eq);

    let p1_raw = G1NonInf { x: self.x.clone(), y: self.y.clone() };
    let p2_raw = G1NonInf { x: other.x.clone(), y: other.y.clone() };

    let add_a = G1NonInf::select(cs, &use_dummy_add, &dummy1, &p1_raw);
    let add_b = G1NonInf::select(cs, &use_dummy_add, &dummy2, &p2_raw);
    let add_res = add_a.add_incomplete(cs, &add_b);

    let dbl_in = G1NonInf::select(cs, &self.is_inf, &dummy1, &p1_raw);
    let dbl_res = dbl_in.double(cs);

    let zero = cs.zero();
    let add_var = Self { x: add_res.x, y: add_res.y, is_inf: zero.clone() };
    let dbl_var = Self { x: dbl_res.x, y: dbl_res.y, is_inf: zero };
    let inf_var = Self::identity(cs);

    // Non-infinity branch: if x_eq { if y_eq { dbl } else { inf } } else { add }.
    let eq_branch = Self::select(cs, &y_eq, &dbl_var, &inf_var);
    let both_finite = Self::select(cs, &x_eq, &eq_branch, &add_var);

    // Infinity handling: if self.is_inf { other } else if other.is_inf { self } else { both_finite }.
    let rhs_branch = Self::select(cs, &other.is_inf, self, &both_finite);
    Self::select(cs, &self.is_inf, other, &rhs_branch)
  }

  /// Enforce `self == O` (infinity).
  pub fn enforce_identity(&self, cs: &mut R1csBuilder) {
    let one = cs.one();
    cs.enforce_eq(&self.is_inf, &one);
  }
}

/// Deterministic nonzero BN254 G1 offset point derived from a domain tag
/// (unknown discrete log relation to VK/proof points, guaranteeing no table
/// collisions during MSM).
fn deterministic_g1_offset(tag: &[u8], index: u64) -> G1Affine {
  let mut h = blake3::Hasher::new();
  h.update(b"ix/groth16/nonnative-bn254/msm-offset/v1");
  h.update(tag);
  h.update(&index.to_le_bytes());
  let mut wide = [0u8; 64];
  h.finalize_xof().fill(&mut wide);
  let mut s = Fr::from_le_bytes_mod_order(&wide);
  if s.is_zero() {
    s = Fr::ONE;
  }
  (G1Projective::generator() * s).into_affine()
}

/// Compute one-hot indicator vector of length `2^bits.len()` from little-endian
/// boolean wires `bits`.
fn one_hot_indicators(cs: &mut R1csBuilder, bits: &[Lc]) -> Vec<Lc> {
  let k = bits.len();
  assert!((1..=8).contains(&k));
  if k <= 4 {
    let mut table = vec![cs.one()];
    for bit in bits {
      let not_bit = cs.not(bit);
      let mut next = Vec::with_capacity(table.len() * 2);
      for entry in &table {
        next.push(cs.mul(entry, &not_bit));
      }
      for entry in &table {
        next.push(cs.mul(entry, bit));
      }
      table = next;
    }
    return table;
  }
  // Split into lo (4 bits) and hi (k - 4 bits) to minimize intermediate wires.
  let lo = one_hot_indicators(cs, &bits[..4]);
  let hi = one_hot_indicators(cs, &bits[4..]);
  let mut out = Vec::with_capacity(1 << k);
  for h in &hi {
    for l in &lo {
      out.push(cs.mul(h, l));
    }
  }
  out
}

/// Constant-table lookup of a [`G1NonInf`] point using one-hot indicators `sel`
/// (**0 constraints** — pure linear combinations of `sel`!).
fn lookup_const_g1_table(
  cs: &R1csBuilder,
  sel: &[Lc],
  table: &[G1Affine],
) -> G1NonInf {
  assert_eq!(sel.len(), table.len());
  let mut x_limbs_vec = Vec::with_capacity(4);
  let mut y_limbs_vec = Vec::with_capacity(4);
  for limb_idx in 0..4 {
    let x_items: Vec<(&Lc, Fr)> = sel
      .iter()
      .zip(table.iter())
      .map(|(s, pt)| (s, Fr::from(fq_to_limbs(pt.x)[limb_idx])))
      .collect();
    let y_items: Vec<(&Lc, Fr)> = sel
      .iter()
      .zip(table.iter())
      .map(|(s, pt)| (s, Fr::from(fq_to_limbs(pt.y)[limb_idx])))
      .collect();
    x_limbs_vec.push(cs.linear_comb(&x_items));
    y_limbs_vec.push(cs.linear_comb(&y_items));
  }
  let x_limbs: [Lc; 4] = x_limbs_vec.try_into().expect("4");
  let y_limbs: [Lc; 4] = y_limbs_vec.try_into().expect("4");
  G1NonInf {
    x: FqVar { mod_r: FqVar::make_mod_r(cs, &x_limbs), limbs: x_limbs },
    y: FqVar { mod_r: FqVar::make_mod_r(cs, &y_limbs), limbs: y_limbs },
  }
}

/// Variable-table lookup of a [`G1NonInf`] point using one-hot indicators `sel`.
fn lookup_var_g1_table(
  cs: &mut R1csBuilder,
  sel: &[Lc],
  table: &[G1NonInf],
) -> G1NonInf {
  assert_eq!(sel.len(), table.len());
  let mut x_limbs_vec = Vec::with_capacity(4);
  let mut y_limbs_vec = Vec::with_capacity(4);
  for limb_idx in 0..4 {
    let mut x_prods = Vec::with_capacity(sel.len());
    let mut y_prods = Vec::with_capacity(sel.len());
    for (s, pt) in sel.iter().zip(table.iter()) {
      x_prods.push(cs.mul(s, &pt.x.limbs[limb_idx]));
      y_prods.push(cs.mul(s, &pt.y.limbs[limb_idx]));
    }
    let x_refs: Vec<(&Lc, Fr)> = x_prods.iter().map(|p| (p, Fr::ONE)).collect();
    let y_refs: Vec<(&Lc, Fr)> = y_prods.iter().map(|p| (p, Fr::ONE)).collect();
    x_limbs_vec.push(cs.linear_comb(&x_refs));
    y_limbs_vec.push(cs.linear_comb(&y_refs));
  }
  let x_limbs: [Lc; 4] = x_limbs_vec.try_into().expect("4");
  let y_limbs: [Lc; 4] = y_limbs_vec.try_into().expect("4");
  G1NonInf {
    x: FqVar { mod_r: FqVar::make_mod_r(cs, &x_limbs), limbs: x_limbs },
    y: FqVar { mod_r: FqVar::make_mod_r(cs, &y_limbs), limbs: y_limbs },
  }
}

/// Fixed-base multi-scalar multiplication `Σ bases[i] · scalars[i]` using
/// offset-shifted 8-bit precomputed constant tables (**zero doublings**,
/// ~72k constraints per non-identity base).
pub fn g1_fixed_base_msm(
  cs: &mut R1csBuilder,
  bases: &[G1Affine],
  scalars: &[Lc],
) -> G1Var {
  assert_eq!(bases.len(), scalars.len());
  let init_offset = deterministic_g1_offset(b"fixed-msm-init", 0);
  let mut acc = G1NonInf::constant(cs, init_offset);
  let mut total_offset = G1Projective::from(init_offset);
  let mut offset_idx = 1u64;

  for (base_idx, (&base, scalar)) in
    bases.iter().zip(scalars.iter()).enumerate()
  {
    if base.is_zero() {
      continue;
    }
    if let Some(c) = scalar.const_val() {
      if c.is_zero() {
        continue;
      }
      let pt = (G1Projective::from(base) * c).into_affine();
      if !pt.is_zero() {
        let p_const = G1NonInf::constant(cs, pt);
        acc = acc.add_incomplete(cs, &p_const);
      }
      continue;
    }

    // 254-bit decomposition (no < r check needed since [s + r] G == [s] G).
    let bits = cs.to_bits_le(scalar, 254);
    let mut chunk_base = G1Projective::from(base);

    for chunk in 0..32 {
      let start = chunk * 8;
      let width = if chunk < 31 { 8 } else { 6 };
      let table_len = 1usize << width;

      // Pick a deterministic offset R such that R + v * chunk_base != O for all v.
      let mut r_off = deterministic_g1_offset(
        b"fixed-msm-chunk",
        (u64::try_from(base_idx).expect("u64") << 8) + offset_idx,
      );
      offset_idx += 1;
      let mut table = Vec::with_capacity(table_len);
      loop {
        table.clear();
        let mut cur = G1Projective::from(r_off);
        let mut ok = true;
        for _ in 0..table_len {
          let aff = cur.into_affine();
          if aff.is_zero() {
            ok = false;
            break;
          }
          table.push(aff);
          cur += chunk_base;
        }
        if ok {
          break;
        }
        r_off = deterministic_g1_offset(b"fixed-msm-retry", offset_idx);
        offset_idx += 1;
      }
      total_offset += G1Projective::from(r_off);

      let sel = one_hot_indicators(cs, &bits[start..start + width]);
      let picked = lookup_const_g1_table(cs, &sel, &table);
      acc = acc.add_incomplete(cs, &picked);

      for _ in 0..width {
        chunk_base.double_in_place();
      }
    }
  }

  let acc_var = G1Var { x: acc.x, y: acc.y, is_inf: cs.zero() };
  let neg_offset = G1Var::constant(cs, (-total_offset).into_affine());
  acc_var.add_complete(cs, &neg_offset)
}

/// One 127-bit signed-digit half-term `(P, bits_127, is_even)` for grouped
/// variable-base MSM.
struct HalfMsmTerm {
  point: G1NonInf,
  /// 127 bits `b[0..127]` such that `Σ (2*b[i] - 1)*2^i - is_even == s`.
  bits: Vec<Lc>,
  is_even: Lc,
}

/// Decompose a scalar `s ∈ [0, 2^127)` into signed-digit `{-1, +1}` bits
/// `b[0..127]` and `is_even ∈ {0, 1}` satisfying
/// `2 * (Σ b[i]*2^i) - (2^127 - 1) - is_even == s` in `Fr`.
fn encode_signed_127(cs: &mut R1csBuilder, s: &Lc) -> (Vec<Lc>, Lc) {
  let (u_val, is_even_val) = if cs.has_witness() {
    let sv = cs.val(s).unwrap_or(Fr::ZERO);
    let raw = sv.into_bigint().0;
    let s128 = u128::from(raw[0]) | (u128::from(raw[1]) << 64);
    let is_even = (s128 & 1) == 0;
    let s_odd = s128 + u128::from(is_even);
    let u = (s_odd + ((1u128 << 127) - 1)) >> 1;
    (u, is_even)
  } else {
    (0u128, false)
  };
  let is_even = cs.alloc_bool(|| is_even_val);
  let u_lc = cs.alloc_witness(|| Fr::from(u_val));
  let bits = cs.to_bits_le(&u_lc, 127);

  let two_127_m1 = cs.constant(Fr::from((1u128 << 127) - 1));
  let lhs = cs.linear_comb(&[
    (&u_lc, Fr::from(2u64)),
    (&two_127_m1, -Fr::ONE),
    (&is_even, -Fr::ONE),
  ]);
  cs.enforce_eq(&lhs, s);
  (bits, is_even)
}

/// Apply BN254 GLV endomorphism `φ(x, y) = (β * x, y)` on a [`G1NonInf`].
fn g1_glv_endo(cs: &mut R1csBuilder, p: &G1NonInf) -> G1NonInf {
  let beta = glv_params().beta;
  G1NonInf { x: p.x.mul_const(cs, beta), y: p.y.clone() }
}

/// Build the `2^(g-1)` signed-sum table
/// `T[m] = P_0 + Σ_{k=1}^{g-1} (2 * bit_{k-1}(m) - 1) * P_k`
/// using complete additions (safe for arbitrary input points).
fn build_signed_group_table(
  cs: &mut R1csBuilder,
  pts: &[G1NonInf],
) -> Vec<G1NonInf> {
  let g = pts.len();
  assert!((1..=6).contains(&g));
  let mut cur: Vec<G1Var> =
    vec![G1Var { x: pts[0].x.clone(), y: pts[0].y.clone(), is_inf: cs.zero() }];
  for p in &pts[1..] {
    let pv = G1Var { x: p.x.clone(), y: p.y.clone(), is_inf: cs.zero() };
    let neg_pv = pv.neg(cs);
    let mut next = Vec::with_capacity(cur.len() * 2);
    // bit == 0 -> -P_k, bit == 1 -> +P_k.
    for entry in &cur {
      next.push(entry.add_complete(cs, &neg_pv));
    }
    for entry in &cur {
      next.push(entry.add_complete(cs, &pv));
    }
    cur = next;
  }
  // Convert to G1NonInf; if any entry happens to be O (only possible on
  // adversarially colliding proof points), enforcing is_inf == 0 rejects safely
  // without breaking soundness (honest proofs have distinct random points).
  let zero = cs.zero();
  cur
    .into_iter()
    .map(|v| {
      cs.enforce_eq(&v.is_inf, &zero);
      G1NonInf { x: v.x, y: v.y }
    })
    .collect()
}

/// Variable-base BN254 G1 multi-scalar multiplication `Σ points[i] · scalars[i]`
/// using GLV 127-bit scalar splitting, signed `{-1, +1}` recoding, and grouped
/// Shamir double-and-add (`g <= 6` half-bases per group, only **127 shared
/// doublings** across the entire MSM).
///
/// `short_127_terms` accepts additional `(point, scalar)` pairs whose scalars
/// are ALREADY bounded `< 2^127` (skipping GLV splitting, e.g., 126-bit
/// batching scalars on witness points!).
pub fn g1_var_base_msm(
  cs: &mut R1csBuilder,
  full_terms: &[(G1Var, Lc)],
  short_127_terms: &[(G1Var, Lc)],
) -> G1Var {
  let glv_lam = glv_params().lambda;

  let mut half_terms: Vec<HalfMsmTerm> =
    Vec::with_capacity(full_terms.len() * 2 + short_127_terms.len());

  // 1. GLV-split every full 254-bit scalar term into two 127-bit half-terms.
  for (term_idx, (pt, scalar)) in full_terms.iter().enumerate() {
    // Handle pt.is_inf cleanly: replace (O, s) with (distinct dummy, 0) so
    // multiple infinity inputs never collide in the signed-sum group table.
    let dummy_non_inf = G1NonInf::constant(
      cs,
      deterministic_g1_offset(
        b"var-msm-dummy-full",
        u64::try_from(term_idx).expect("u64"),
      ),
    );
    let zero = cs.zero();
    let eff_scalar = cs.select(&pt.is_inf, &zero, scalar);
    let pt_raw = G1NonInf { x: pt.x.clone(), y: pt.y.clone() };
    let safe_pt = G1NonInf::select(cs, &pt.is_inf, &dummy_non_inf, &pt_raw);

    let decomp = cs.val(&eff_scalar).map(glv_decompose);
    let s1 = cs.alloc_witness(|| Fr::from(decomp.map_or(0, |d| d.0)));
    let neg1 = cs.alloc_bool(|| decomp.is_some_and(|d| d.1));
    let s2 = cs.alloc_witness(|| Fr::from(decomp.map_or(0, |d| d.2)));
    let neg2 = cs.alloc_bool(|| decomp.is_some_and(|d| d.3));

    // Enforce (-1)^neg1 * s1 + (-1)^neg2 * s2 * λ == eff_scalar (mod r).
    let neg_s1 = cs.neg(&s1);
    let signed_s1 = cs.select(&neg1, &neg_s1, &s1);
    let neg_s2 = cs.neg(&s2);
    let signed_s2 = cs.select(&neg2, &neg_s2, &s2);
    let reconstructed = cs.add_scaled(&signed_s1, &signed_s2, glv_lam);
    cs.enforce_eq(&reconstructed, &eff_scalar);

    let (bits1, is_even1) = encode_signed_127(cs, &s1);
    let (bits2, is_even2) = encode_signed_127(cs, &s2);

    let neg_safe_pt = safe_pt.neg(cs);
    let p1 = G1NonInf::select(cs, &neg1, &neg_safe_pt, &safe_pt);

    let endo_pt = g1_glv_endo(cs, &safe_pt);
    let neg_endo_pt = endo_pt.neg(cs);
    let p2 = G1NonInf::select(cs, &neg2, &neg_endo_pt, &endo_pt);

    half_terms.push(HalfMsmTerm { point: p1, bits: bits1, is_even: is_even1 });
    half_terms.push(HalfMsmTerm { point: p2, bits: bits2, is_even: is_even2 });
  }

  // 2. Append already-short (< 2^127) signed terms directly (1 half-term each).
  for (term_idx, (pt, scalar)) in short_127_terms.iter().enumerate() {
    let dummy_non_inf = G1NonInf::constant(
      cs,
      deterministic_g1_offset(
        b"var-msm-dummy-short",
        u64::try_from(term_idx).expect("u64"),
      ),
    );
    let zero = cs.zero();
    let eff_scalar = cs.select(&pt.is_inf, &zero, scalar);
    let pt_raw = G1NonInf { x: pt.x.clone(), y: pt.y.clone() };
    let safe_pt = G1NonInf::select(cs, &pt.is_inf, &dummy_non_inf, &pt_raw);

    // Allow signed short scalar: witness (mag < 2^127, neg ∈ {0,1}).
    let (mag_val, neg_val) = if let Some(sv) = cs.val(&eff_scalar) {
      let signed = fr_to_signed_small(sv);
      let is_neg = signed.sign() == Sign::Minus;
      let d = signed.magnitude().to_u64_digits();
      let mag = u128::from(d.first().copied().unwrap_or(0))
        | (u128::from(d.get(1).copied().unwrap_or(0)) << 64);
      (mag, is_neg)
    } else {
      (0u128, false)
    };
    let mag = cs.alloc_witness(|| Fr::from(mag_val));
    let neg = cs.alloc_bool(|| neg_val);
    let neg_mag = cs.neg(&mag);
    let signed_mag = cs.select(&neg, &neg_mag, &mag);
    cs.enforce_eq(&signed_mag, &eff_scalar);

    let (bits, is_even) = encode_signed_127(cs, &mag);
    let neg_safe_pt = safe_pt.neg(cs);
    let p = G1NonInf::select(cs, &neg, &neg_safe_pt, &safe_pt);
    half_terms.push(HalfMsmTerm { point: p, bits, is_even });
  }

  if half_terms.is_empty() {
    return G1Var::identity(cs);
  }

  // 3. Partition half_terms into groups of size 5 (or up to 6).
  let mut group_ranges: Vec<(usize, usize)> = Vec::new();
  let mut pos = 0usize;
  let total = half_terms.len();
  while pos < total {
    let rem = total - pos;
    let g = if rem <= 6 {
      rem
    } else if rem <= 8 {
      4
    } else {
      5
    };
    group_ranges.push((pos, pos + g));
    pos += g;
  }

  // Build each group's 2^(g-1) signed-sum table.
  let tables: Vec<Vec<G1NonInf>> = group_ranges
    .iter()
    .map(|&(start, end)| {
      let pts: Vec<G1NonInf> =
        half_terms[start..end].iter().map(|t| t.point.clone()).collect();
      build_signed_group_table(cs, &pts)
    })
    .collect();

  // 4. Shared 127-step MSB-to-LSB Shamir double-and-add starting from H_offset.
  let init_offset = deterministic_g1_offset(b"var-msm-init", 0);
  let mut acc = G1NonInf::constant(cs, init_offset);

  for bit_idx in (0..127).rev() {
    acc = acc.double(cs);
    for (grp_idx, &(start, end)) in group_ranges.iter().enumerate() {
      let g = end - start;
      let sign = &half_terms[start].bits[bit_idx];
      let picked = if g == 1 {
        tables[grp_idx][0].clone()
      } else {
        let not_sign = cs.not(sign);
        let idx_bits: Vec<Lc> = (1..g)
          .map(|k| cs.xor2(&half_terms[start + k].bits[bit_idx], &not_sign))
          .collect();
        let sel = one_hot_indicators(cs, &idx_bits);
        lookup_var_g1_table(cs, &sel, &tables[grp_idx])
      };
      let neg_picked = picked.neg(cs);
      let term = G1NonInf::select(cs, sign, &picked, &neg_picked);
      acc = acc.add_incomplete(cs, &term);
    }
  }

  // 5. Subtract 2^127 * init_offset and every `is_even_k * P_k`.
  let mut final_offset = G1Projective::from(init_offset);
  for _ in 0..127 {
    final_offset.double_in_place();
  }
  let mut result = G1Var { x: acc.x, y: acc.y, is_inf: cs.zero() };
  let neg_final_offset = G1Var::constant(cs, (-final_offset).into_affine());
  result = result.add_complete(cs, &neg_final_offset);

  let inf = G1Var::identity(cs);
  for term in &half_terms {
    let neg_p = G1Var {
      x: term.point.x.clone(),
      y: term.point.y.neg(cs),
      is_inf: cs.zero(),
    };
    let corr = G1Var::select(cs, &term.is_even, &neg_p, &inf);
    result = result.add_complete(cs, &corr);
  }
  result
}

// ---------------------------------------------------------------------------
// Section 5: 2-Pair BN254 Optimal Ate Miller Loop + (d, w_k) Final Exp
// ---------------------------------------------------------------------------

/// One normalized constant G2 line `(k0, k3)` representing `k0·y + k3·x·w + 1·v·w`
/// (obtained by dividing `ark_bn254`'s `(c0, c1, c2)` by `c2 ∈ Fq2*`).
#[derive(Clone, Copy, Debug)]
struct NormalizedG2Line {
  k0: Fq2,
  k3: Fq2,
}

/// Precomputed schedule for the 2-pair BN254 optimal Ate Miller loop over
/// fixed anchors `(q0, q1)`.
struct FixedTwoPairSchedule {
  /// 64 doubling steps (index 0..64), each optionally followed by an addition
  /// step (`+1` or `-1` NAF digit of `6x + 2`).
  loop_steps: Vec<(
    NormalizedG2Line,
    NormalizedG2Line,
    Option<(i8, NormalizedG2Line, NormalizedG2Line)>,
  )>,
  /// Two Frobenius adjustment line pairs at the end of the Miller loop.
  frob_steps: [(NormalizedG2Line, NormalizedG2Line); 2],
}

fn build_fixed_two_pair_schedule(
  q0: G2Affine,
  q1: G2Affine,
) -> Result<FixedTwoPairSchedule, String> {
  for (label, q) in [("q0", q0), ("q1", q1)] {
    if q.is_zero()
      || !q.is_on_curve()
      || !q.is_in_correct_subgroup_assuming_on_curve()
    {
      return Err(format!(
        "fixed pairing anchor {label} is not a valid nonzero G2 subgroup point"
      ));
    }
  }
  let prep0 = G2Prepared::<Bn254Config>::from(q0);
  let prep1 = G2Prepared::<Bn254Config>::from(q1);
  let norm = |line: &(Fq2, Fq2, Fq2)| -> Result<NormalizedG2Line, String> {
    let inv2 =
      line.2.inverse().ok_or("degenerate G2 Miller line with c2 == 0")?;
    Ok(NormalizedG2Line { k0: line.0 * inv2, k3: line.1 * inv2 })
  };

  let mut idx = 0usize;
  let mut loop_steps = Vec::with_capacity(64);
  for &bit in Bn254Config::ATE_LOOP_COUNT.iter().rev().skip(1) {
    let l0_dbl = norm(&prep0.ell_coeffs[idx])?;
    let l1_dbl = norm(&prep1.ell_coeffs[idx])?;
    idx += 1;
    let add_step = if bit == 1 || bit == -1 {
      let l0_add = norm(&prep0.ell_coeffs[idx])?;
      let l1_add = norm(&prep1.ell_coeffs[idx])?;
      idx += 1;
      Some((bit, l0_add, l1_add))
    } else {
      None
    };
    loop_steps.push((l0_dbl, l1_dbl, add_step));
  }
  let f0_0 = norm(&prep0.ell_coeffs[idx])?;
  let f1_0 = norm(&prep1.ell_coeffs[idx])?;
  idx += 1;
  let f0_1 = norm(&prep0.ell_coeffs[idx])?;
  let f1_1 = norm(&prep1.ell_coeffs[idx])?;
  idx += 1;
  assert_eq!(idx, prep0.ell_coeffs.len());
  assert_eq!(idx, prep1.ell_coeffs.len());

  Ok(FixedTwoPairSchedule {
    loop_steps,
    frob_steps: [(f0_0, f1_0), (f0_1, f1_1)],
  })
}

/// Evaluate the normalized 2-pair Miller loop natively on the host (produces
/// the exact `f'` computed by the R1CS Miller loop so `compute_final_exp_witness`
/// matches bit-for-bit!).
fn eval_normalized_two_pair_host(
  sched: &FixedTwoPairSchedule,
  p0: G1Affine,
  p1: G1Affine,
) -> Fq12 {
  let eval_line = |l: NormalizedG2Line, p: G1Affine| -> Fq12 {
    if p.is_zero() {
      return Fq12::ONE;
    }
    let mut c0 = l.k0;
    let mut c3 = l.k3;
    c0.mul_assign_by_fp(&p.y);
    c3.mul_assign_by_fp(&p.x);
    Fq12::new(
      Fq6::new(c0, Fq2::ZERO, Fq2::ZERO),
      Fq6::new(c3, Fq2::ONE, Fq2::ZERO),
    )
  };
  let mut acc = Fq12::ONE;
  for (step_idx, &(l0_d, l1_d, add_opt)) in sched.loop_steps.iter().enumerate()
  {
    if step_idx != 0 {
      acc.square_in_place();
    }
    acc *= eval_line(l0_d, p0) * eval_line(l1_d, p1);
    if let Some((_, l0_a, l1_a)) = add_opt {
      acc *= eval_line(l0_a, p0) * eval_line(l1_a, p1);
    }
  }
  for &(l0_f, l1_f) in &sched.frob_steps {
    acc *= eval_line(l0_f, p0) * eval_line(l1_f, p1);
  }
  acc
}

/// Precomputed point products & infinity masks reused across all 87 steps of
/// the 2-pair Miller loop (computed ONCE before the loop).
struct MillerPrecomp {
  s00: FqVar,
  s01: FqVar,
  s10: FqVar,
  s11: FqVar,
  p0x_s00: FqVar,
  p0y_s00: FqVar,
  p1x_s00: FqVar,
  p1y_s00: FqVar,
  p0x_s01: FqVar,
  p0y_s01: FqVar,
  p1x_s10: FqVar,
  p1y_s10: FqVar,
  p0y_p1y: FqVar,
  p0x_p1x: FqVar,
  p0y_p1x: FqVar,
  p0x_p1y: FqVar,
}

fn fq_from_bit(cs: &R1csBuilder, bit: &Lc) -> FqVar {
  FqVar {
    limbs: [bit.clone(), cs.zero(), cs.zero(), cs.zero()],
    mod_r: bit.clone(),
  }
}

fn fq_mask(cs: &mut R1csBuilder, bit: &Lc, x: &FqVar) -> FqVar {
  let zero = FqVar::zero(cs);
  FqVar::select(cs, bit, x, &zero)
}

impl MillerPrecomp {
  fn new(cs: &mut R1csBuilder, p0: &G1Var, p1: &G1Var) -> Self {
    let not0 = cs.not(&p0.is_inf);
    let not1 = cs.not(&p1.is_inf);
    let s00_b = cs.and(&not0, &not1);
    let s01_b = cs.and(&not0, &p1.is_inf);
    let s10_b = cs.and(&p0.is_inf, &not1);
    let s11_b = cs.and(&p0.is_inf, &p1.is_inf);

    let p0x_s00 = fq_mask(cs, &s00_b, &p0.x);
    let p0y_s00 = fq_mask(cs, &s00_b, &p0.y);
    let p1x_s00 = fq_mask(cs, &s00_b, &p1.x);
    let p1y_s00 = fq_mask(cs, &s00_b, &p1.y);

    let p0x_s01 = fq_mask(cs, &s01_b, &p0.x);
    let p0y_s01 = fq_mask(cs, &s01_b, &p0.y);
    let p1x_s10 = fq_mask(cs, &s10_b, &p1.x);
    let p1y_s10 = fq_mask(cs, &s10_b, &p1.y);

    let p0y_p1y = p0y_s00.mul(cs, &p1y_s00);
    let p0x_p1x = p0x_s00.mul(cs, &p1x_s00);
    let p0y_p1x = p0y_s00.mul(cs, &p1x_s00);
    let p0x_p1y = p0x_s00.mul(cs, &p1y_s00);

    Self {
      s00: fq_from_bit(cs, &s00_b),
      s01: fq_from_bit(cs, &s01_b),
      s10: fq_from_bit(cs, &s10_b),
      s11: fq_from_bit(cs, &s11_b),
      p0x_s00,
      p0y_s00,
      p1x_s00,
      p1y_s00,
      p0x_s01,
      p0y_s01,
      p1x_s10,
      p1y_s10,
      p0y_p1y,
      p0x_p1x,
      p0y_p1x,
      p0x_p1y,
    }
  }
}

/// Fused constant-weighted linear combination `Σ const_i * var_i mod p`
/// (ZERO limb-multiplication constraints! Uses 3-carry exact schoolbook when
/// `terms.len() > 2`, or CRT `mod 2^256 + mod r` when `terms.len() <= 2`!).
fn fq_const_linear_comb(cs: &mut R1csBuilder, terms: &[(Fq, &FqVar)]) -> FqVar {
  assert!(!terms.is_empty() && terms.len() <= 8);
  // Build degree-6 unreduced polynomial directly (ZERO R1CS mul constraints
  // because every `k_i` is a compile-time constant!).
  let mut coeffs: [Vec<(Lc, Fr)>; 7] = Default::default();
  for &(k, var) in terms {
    if k.is_zero() {
      continue;
    }
    let kl = fq_to_limbs(k);
    for i in 0..4 {
      if kl[i] == 0 {
        continue;
      }
      let ki_fr = Fr::from(kl[i]);
      for j in 0..4 {
        coeffs[i + j].push((var.limbs[j].clone(), ki_fr));
      }
    }
  }
  let poly = Poly7(std::array::from_fn(|d| {
    let refs: Vec<(&Lc, Fr)> = coeffs[d].iter().map(|(l, c)| (l, *c)).collect();
    cs.linear_comb(&refs)
  }));
  // Check if <= 2 terms: CRT mod 2^256 + mod r saves ~90 carry bits!
  if terms.len() <= 2 {
    let (c_opt, q_limbs) = if cs.has_witness() {
      let w_int = poly.int_value(cs).to_biguint().unwrap_or_default();
      let p = fq_mod_biguint();
      let q = &w_int / &p;
      let rem = w_int % p;
      (
        Some(Fq::from_le_bytes_mod_order(&rem.to_bytes_le())),
        biguint_to_limbs4(&q),
      )
    } else {
      (None, [0u64; 4])
    };
    let c = FqVar::alloc_witness(cs, c_opt);
    let q = alloc_q_lt_3_2_254(cs, q_limbs);
    let q_mod_r = FqVar::make_mod_r(cs, &q);

    // mod r check (0 mul constraints — pure linear equality!).
    let mut lhs_items: Vec<(&Lc, Fr)> = Vec::with_capacity(terms.len());
    for &(k, var) in terms {
      let kr = Fr::from_le_bytes_mod_order(&k.into_bigint().to_bytes_le());
      lhs_items.push((&var.mod_r, kr));
    }
    let lhs_r = cs.linear_comb(&lhs_items);
    let rhs_r = cs.add_scaled(&c.mod_r, &q_mod_r, fq_mod_in_fr());
    cs.enforce_eq(&lhs_r, &rhs_r);

    // mod 2^256 check.
    let mut t_items: [Vec<(Lc, Fr)>; 4] = Default::default();
    for ((items, term), limb) in t_items.iter_mut().zip(&poly.0).zip(&c.limbs) {
      items.push((term.clone(), Fr::ONE));
      items.push((limb.clone(), -Fr::ONE));
    }
    for i in 0..4 {
      for j in 0..(4 - i) {
        t_items[i + j].push((q[i].clone(), -Fr::from(FQ_MOD_LIMBS[j])));
      }
    }
    let t: [Lc; 4] = std::array::from_fn(|d| {
      let refs: Vec<(&Lc, Fr)> =
        t_items[d].iter().map(|(l, coeff)| (l, *coeff)).collect();
      cs.linear_comb(&refs)
    });
    enforce_mod_2_256_zero(cs, &t, 67, 68);
    return c;
  }
  reduce_poly7_mod_p(cs, &poly, false)
}

/// Evaluate the product `L0(P0) * L1(P1)` as a 01234-sparse element
/// `(c0_0, c0_1, c0_2, c1_0, c1_1)` using ONLY constant-weighted `Fq` linear
/// combinations (zero limb-mul constraints, handles all infinity combinations).
fn eval_line_pair_01234(
  cs: &mut R1csBuilder,
  pre: &MillerPrecomp,
  l0: NormalizedG2Line,
  l1: NormalizedG2Line,
) -> (Fp6Var, Fp2Var, Fp2Var) {
  let k0m0 = l0.k0 * l1.k0;
  let k3m3 = l0.k3 * l1.k3;
  let k0m3 = l0.k0 * l1.k3;
  let m0k3 = l1.k0 * l0.k3;
  let xi = Fq2::new(Fq::from(9u64), Fq::ONE);

  // c0_0 = (k0*m0)*p0y_p1y + xi*s00 + k0*p0y_s01 + m0*p1y_s10 + 1*s11
  let c0_0 = Fp2Var {
    c0: fq_const_linear_comb(
      cs,
      &[
        (k0m0.c0, &pre.p0y_p1y),
        (xi.c0, &pre.s00),
        (l0.k0.c0, &pre.p0y_s01),
        (l1.k0.c0, &pre.p1y_s10),
        (Fq::ONE, &pre.s11),
      ],
    ),
    c1: fq_const_linear_comb(
      cs,
      &[
        (k0m0.c1, &pre.p0y_p1y),
        (xi.c1, &pre.s00),
        (l0.k0.c1, &pre.p0y_s01),
        (l1.k0.c1, &pre.p1y_s10),
      ],
    ),
  };
  // c0_1 = (k3*m3)*p0x_p1x
  let c0_1 = Fp2Var {
    c0: fq_const_linear_comb(cs, &[(k3m3.c0, &pre.p0x_p1x)]),
    c1: fq_const_linear_comb(cs, &[(k3m3.c1, &pre.p0x_p1x)]),
  };
  // c0_2 = k3*p0x_s00 + m3*p1x_s00
  let c0_2 = Fp2Var {
    c0: fq_const_linear_comb(
      cs,
      &[(l0.k3.c0, &pre.p0x_s00), (l1.k3.c0, &pre.p1x_s00)],
    ),
    c1: fq_const_linear_comb(
      cs,
      &[(l0.k3.c1, &pre.p0x_s00), (l1.k3.c1, &pre.p1x_s00)],
    ),
  };
  // c1_0 = (k0*m3)*p0y_p1x + (m0*k3)*p0x_p1y + k3*p0x_s01 + m3*p1x_s10
  let c1_0 = Fp2Var {
    c0: fq_const_linear_comb(
      cs,
      &[
        (k0m3.c0, &pre.p0y_p1x),
        (m0k3.c0, &pre.p0x_p1y),
        (l0.k3.c0, &pre.p0x_s01),
        (l1.k3.c0, &pre.p1x_s10),
      ],
    ),
    c1: fq_const_linear_comb(
      cs,
      &[
        (k0m3.c1, &pre.p0y_p1x),
        (m0k3.c1, &pre.p0x_p1y),
        (l0.k3.c1, &pre.p0x_s01),
        (l1.k3.c1, &pre.p1x_s10),
      ],
    ),
  };
  // c1_1 = k0*p0y_s00 + m0*p1y_s00 + 1*s01 + 1*s10
  let c1_1 = Fp2Var {
    c0: fq_const_linear_comb(
      cs,
      &[
        (l0.k0.c0, &pre.p0y_s00),
        (l1.k0.c0, &pre.p1y_s00),
        (Fq::ONE, &pre.s01),
        (Fq::ONE, &pre.s10),
      ],
    ),
    c1: fq_const_linear_comb(
      cs,
      &[(l0.k0.c1, &pre.p0y_s00), (l1.k0.c1, &pre.p1y_s00)],
    ),
  };
  (Fp6Var { c0: c0_0, c1: c0_1, c2: c0_2 }, c1_0, c1_1)
}

/// Enforce the BN254 2-pairing equation `e(p0, q0) · e(p1, q1) == 1` in R1CS
/// with **hardcoded constant G2 lines** for `(q0, q1)` and witness-hinted
/// `(d, w_k)` final exponentiation (`f · w_k · d^λ == 1`, merging `d^{6x+2}`
/// directly into the 64-step optimal Ate Miller loop!).
pub fn verify_two_pairing(
  cs: &mut R1csBuilder,
  p0: &G1Var,
  p1: &G1Var,
  q0: G2Affine,
  q1: G2Affine,
) -> Result<(), String> {
  let sched = build_fixed_two_pair_schedule(q0, q1)?;

  // Compute host witness (d, w_idx) only in witness-bearing mode.
  let (d_opt, w_idx) = if cs.has_witness() {
    let p0_aff = p0.value(cs).unwrap_or_else(G1Affine::identity);
    let p1_aff = p1.value(cs).unwrap_or_else(G1Affine::identity);
    let f_host = eval_normalized_two_pair_host(&sched, p0_aff, p1_aff);
    match compute_final_exp_witness(f_host) {
      Ok((d, idx)) => (Some(d), idx),
      Err(err) => {
        cs.record_error(err);
        (Some(Fq12::ONE), 0)
      },
    }
  } else {
    (None, 0)
  };

  // Allocate residue witness d ∈ Fp12* and d_inv = d^{-1} (proves d != 0).
  let d = Fp12Var::alloc_witness(cs, d_opt);
  let d_inv = d.inv(cs);

  // Select w ∈ {w_0, w_1, w_2} ⊂ Fp6* using 2 booleans (b0, b1) with b0*b1 = 0.
  let b0 = cs.alloc_bool(|| w_idx == 1);
  let b1 = cs.alloc_bool(|| w_idx == 2);
  let zero = cs.zero();
  cs.enforce(&b0, &b1, &zero);
  let one = cs.one();
  let sel0 =
    cs.linear_comb(&[(&one, Fr::ONE), (&b0, -Fr::ONE), (&b1, -Fr::ONE)]);
  let w_table = bn254_residue_table();
  let select_fq_const3 = |cs: &R1csBuilder, v0: Fq, v1: Fq, v2: Fq| -> FqVar {
    let l0 = fq_to_limbs(v0);
    let l1 = fq_to_limbs(v1);
    let l2 = fq_to_limbs(v2);
    let limbs: [Lc; 4] = std::array::from_fn(|i| {
      cs.linear_comb(&[
        (&sel0, Fr::from(l0[i])),
        (&b0, Fr::from(l1[i])),
        (&b1, Fr::from(l2[i])),
      ])
    });
    FqVar { mod_r: FqVar::make_mod_r(cs, &limbs), limbs }
  };
  let w_fp6 = Fp6Var {
    c0: Fp2Var {
      c0: select_fq_const3(
        cs,
        w_table[0].c0.c0,
        w_table[1].c0.c0,
        w_table[2].c0.c0,
      ),
      c1: select_fq_const3(
        cs,
        w_table[0].c0.c1,
        w_table[1].c0.c1,
        w_table[2].c0.c1,
      ),
    },
    c1: Fp2Var {
      c0: select_fq_const3(
        cs,
        w_table[0].c1.c0,
        w_table[1].c1.c0,
        w_table[2].c1.c0,
      ),
      c1: select_fq_const3(
        cs,
        w_table[0].c1.c1,
        w_table[1].c1.c1,
        w_table[2].c1.c1,
      ),
    },
    c2: Fp2Var {
      c0: select_fq_const3(
        cs,
        w_table[0].c2.c0,
        w_table[1].c2.c0,
        w_table[2].c2.c0,
      ),
      c1: select_fq_const3(
        cs,
        w_table[0].c2.c1,
        w_table[1].c2.c1,
        w_table[2].c2.c1,
      ),
    },
  };

  // Precompute point coordinate products once before the 64-step Miller loop.
  let pre = MillerPrecomp::new(cs, p0, p1);

  // Merged 64-step Miller loop + d^{6x + 2}:
  // Start with acc = d (for the leading +1 bit of 6x + 2).
  // Wait: in `eval_normalized_two_pair_host`, step_idx == 0 does NOT square `f`
  // because `f = 1` initially; here `acc = d`, so step_idx == 0 DOES square `d`
  // (bringing d^1 -> d^2, then applying the bit_63 line and bit_63 digit!).
  let mut acc = d.clone();
  for &(l0_d, l1_d, add_opt) in &sched.loop_steps {
    acc = acc.square(cs);
    let (g0, g1_0, g1_1) = eval_line_pair_01234(cs, &pre, l0_d, l1_d);
    acc = acc.mul_by_01234(cs, &g0, &g1_0, &g1_1);
    if let Some((digit, l0_a, l1_a)) = add_opt {
      let (a0, a1_0, a1_1) = eval_line_pair_01234(cs, &pre, l0_a, l1_a);
      acc = acc.mul_by_01234(cs, &a0, &a1_0, &a1_1);
      acc = if digit == 1 { acc.mul(cs, &d) } else { acc.mul(cs, &d_inv) };
    }
  }

  // Two BN254 Frobenius line adjustment steps.
  for &(l0_f, l1_f) in &sched.frob_steps {
    let (f0, f1_0, f1_1) = eval_line_pair_01234(cs, &pre, l0_f, l1_f);
    acc = acc.mul_by_01234(cs, &f0, &f1_0, &f1_1);
  }

  // Complete f' · w_k · d^{6x+2 + p - p^2 + p^3} == 1:
  let d_p = d.frobenius_map(cs, 1);
  let d_inv_p2 = d_inv.frobenius_map(cs, 2);
  let d_p3 = d.frobenius_map(cs, 3);
  let tail = d_p.mul(cs, &d_inv_p2).mul(cs, &d_p3).mul_by_fp6(cs, &w_fp6);
  let final_check = acc.mul(cs, &tail);
  let one12 = Fp12Var::one(cs);
  final_check.enforce_equal(cs, &one12);

  Ok(())
}

#[cfg(test)]
mod tests {
  use super::super::r1cs_builder::BuilderMode;
  use super::*;
  use ark_bn254::{Bn254, G2Projective};
  use ark_ec::{CurveGroup, pairing::Pairing};

  #[test]
  fn fq_arithmetic_and_non_equality_soundness() {
    let a = Fq::from(0xdead_beef_cafe_babeu64) * Fq::from(999_999_937u64)
      + Fq::from(1u64);
    let b = Fq::from(0x1234_5678_9abc_def1u64) * Fq::from(1_000_000_007u64);

    let mut cs = R1csBuilder::both(0);
    let av = FqVar::alloc_witness(&mut cs, Some(a));
    let bv = FqVar::alloc_witness(&mut cs, Some(b));

    let sum = av.add(&mut cs, &bv);
    let diff = av.sub(&mut cs, &bv);
    let prod = av.mul(&mut cs, &bv);
    let a_inv = av.inv(&mut cs);
    let check_one = av.mul(&mut cs, &a_inv);

    assert_eq!(sum.value(&cs), Some(a + b));
    assert_eq!(diff.value(&cs), Some(a - b));
    assert_eq!(prod.value(&cs), Some(a * b));
    assert_eq!(a_inv.value(&cs), Some(a.inverse().unwrap()));
    let one_fq = FqVar::one(&cs);
    check_one.enforce_equal(&mut cs, &one_fq);
    av.enforce_not_equal(&mut cs, &bv);
    cs.finish_both().expect("fq ops satisfied");

    // Negative control: enforce_not_equal on equal values must fail.
    let mut cs_bad = R1csBuilder::both(0);
    let x1 = FqVar::alloc_witness(&mut cs_bad, Some(a));
    let x2 = FqVar::alloc_witness(&mut cs_bad, Some(a));
    x1.enforce_not_equal(&mut cs_bad, &x2);
    assert!(cs_bad.finish_both().is_err());
  }

  #[test]
  fn fp12_mul_square_inv_frobenius_match_arkworks() {
    let mk = |base: u64| {
      let f = |k: u64| Fq::from(base + k) * Fq::from(999_983u64);
      Fq12::new(
        Fq6::new(
          Fq2::new(f(1), f(2)),
          Fq2::new(f(3), f(4)),
          Fq2::new(f(5), f(6)),
        ),
        Fq6::new(
          Fq2::new(f(7), f(8)),
          Fq2::new(f(9), f(10)),
          Fq2::new(f(11), f(12)),
        ),
      )
    };
    let a = mk(10);
    let b = mk(50);

    let mut cs = R1csBuilder::both(0);
    let av = Fp12Var::alloc_witness(&mut cs, Some(a));
    let bv = Fp12Var::alloc_witness(&mut cs, Some(b));
    let c_before = cs.num_constraints();
    let ab = av.mul(&mut cs, &bv);
    let mul_cost = cs.num_constraints() - c_before;
    assert!(mul_cost < 10_000, "Fp12::mul cost = {mul_cost}");

    let a_sq = av.square(&mut cs);
    let a_inv = av.inv(&mut cs);
    let f1 = av.frobenius_map(&mut cs, 1);
    let f2 = av.frobenius_map(&mut cs, 2);
    let f3 = av.frobenius_map(&mut cs, 3);

    assert_eq!(ab.value(&cs), Some(a * b));
    assert_eq!(a_sq.value(&cs), Some(a * a));
    assert_eq!(a_inv.value(&cs), Some(a.inverse().unwrap()));
    let mut e1 = a;
    e1.frobenius_map_in_place(1);
    let mut e2 = a;
    e2.frobenius_map_in_place(2);
    let mut e3 = a;
    e3.frobenius_map_in_place(3);
    assert_eq!(f1.value(&cs), Some(e1));
    assert_eq!(f2.value(&cs), Some(e2));
    assert_eq!(f3.value(&cs), Some(e3));

    cs.finish_both().expect("fp12 ops satisfied");
  }

  #[test]
  fn g1_fixed_and_var_base_msm_match_arkworks() {
    let g = G1Projective::generator();
    let bases_fixed = [
      (g * Fr::from(11u64)).into_affine(),
      (g * Fr::from(23u64)).into_affine(),
    ];
    let scalars_fixed = [
      Fr::from(0xdead_beefu64) * Fr::from(1_000_000_007u64),
      -Fr::from(987_654_321u64),
    ];
    let expected_fixed = (G1Projective::from(bases_fixed[0])
      * scalars_fixed[0]
      + G1Projective::from(bases_fixed[1]) * scalars_fixed[1])
      .into_affine();

    let mut cs = R1csBuilder::both(0);
    let sf_vars: Vec<Lc> =
      scalars_fixed.iter().map(|&s| cs.alloc_witness(|| s)).collect();
    let res_fixed = g1_fixed_base_msm(&mut cs, &bases_fixed, &sf_vars);
    assert_eq!(res_fixed.value(&cs), Some(expected_fixed));
    cs.finish_both().expect("fixed MSM satisfied");

    // Variable-base MSM including one infinity point and one short 127-bit term.
    let var_pts = [
      (g * Fr::from(31u64)).into_affine(),
      (g * Fr::from(47u64)).into_affine(),
      G1Affine::identity(),
    ];
    let var_scalars = [
      Fr::from(0x1234_5678_9abc_def0u128),
      -Fr::from(0xfedc_ba98_7654_3210u128),
      Fr::from(42u64),
    ];
    let short_pt = (g * Fr::from(71u64)).into_affine();
    let short_scalar = -Fr::from(0x0123_4567_89ab_cdefu128);
    let expected_var = (G1Projective::from(var_pts[0]) * var_scalars[0]
      + G1Projective::from(var_pts[1]) * var_scalars[1]
      + G1Projective::from(short_pt) * short_scalar)
      .into_affine();

    let mut cs2 = R1csBuilder::both(0);
    let full_vars: Vec<(G1Var, Lc)> = var_pts
      .iter()
      .zip(var_scalars.iter())
      .map(|(&p, &s)| {
        let (pv, _) = G1Var::alloc_checked_with_raw_bytes(&mut cs2, Some(p));
        let sv = cs2.alloc_witness(|| s);
        (pv, sv)
      })
      .collect();
    let (sp_var, _) =
      G1Var::alloc_checked_with_raw_bytes(&mut cs2, Some(short_pt));
    let ss_var = cs2.alloc_witness(|| short_scalar);
    let res_var = g1_var_base_msm(&mut cs2, &full_vars, &[(sp_var, ss_var)]);
    assert_eq!(res_var.value(&cs2), Some(expected_var));
    cs2.finish_both().expect("var MSM satisfied");
  }

  #[test]
  fn two_pairing_miller_and_final_exp_accept_valid_and_reject_invalid() {
    let tau = Fr::from(123_456_789u64);
    let q0 = G2Affine::generator();
    let q1 = (G2Projective::generator() * tau).into_affine();

    // Valid pair: p0 = [tau * 17] G1, p1 = [-17] G1 => e(p0, G2) * e(p1, tau*G2) == 1.
    let s = Fr::from(17u64);
    let p0 = (G1Projective::generator() * (tau * s)).into_affine();
    let p1 = (G1Projective::generator() * (-s)).into_affine();
    assert!(Bn254::multi_pairing([p0, p1], [q0, q1]).is_zero());

    let synthesize = |mode: BuilderMode, pts: Option<(G1Affine, G1Affine)>| {
      let mut cs = R1csBuilder::new(mode, 0);
      let (v0, _) =
        G1Var::alloc_checked_with_raw_bytes(&mut cs, pts.map(|x| x.0));
      let (v1, _) =
        G1Var::alloc_checked_with_raw_bytes(&mut cs, pts.map(|x| x.1));
      verify_two_pairing(&mut cs, &v0, &v1, q0, q1).expect("schedule");
      cs
    };

    let cs_both = synthesize(BuilderMode::Both, Some((p0, p1)));
    let pairing_constraints = cs_both.num_constraints();
    let (r1cs_both, wit_both) = cs_both.finish_both().expect("valid 2-pairing");
    let r1cs_only = synthesize(BuilderMode::ConstraintsOnly, None)
      .finish_r1cs()
      .expect("r1cs only");
    let wit_only = synthesize(BuilderMode::WitnessOnly, Some((p0, p1)))
      .finish_witness()
      .expect("wit only");
    assert_eq!(r1cs_only.constraints.len(), r1cs_both.constraints.len());
    assert_eq!(wit_only, wit_both);
    r1cs_only.is_satisfied(&wit_only).expect("cross-mode 2-pairing satisfied");
    eprintln!(
      "2-pair BN254 Miller + (d, w_k) final exp: {pairing_constraints} constraints"
    );

    // Edge case: (O, O) is also a valid 2-pairing (1 * 1 == 1).
    let cs_inf = synthesize(
      BuilderMode::WitnessOnly,
      Some((G1Affine::identity(), G1Affine::identity())),
    );
    cs_inf.finish_witness().expect("(O, O) pairing accepted");

    // Negative control: mutate p0 -> p0 + G1 (pairing != 1) must be rejected.
    let bad_p0 =
      (G1Projective::from(p0) + G1Projective::generator()).into_affine();
    let cs_bad = synthesize(BuilderMode::WitnessOnly, Some((bad_p0, p1)));
    assert!(
      cs_bad.finish_witness().is_err(),
      "invalid 2-pairing must be rejected"
    );
  }
}

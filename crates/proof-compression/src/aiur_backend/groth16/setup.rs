//! BN254 Groth16 setup: Phase-1/Phase-2 ceremony provenance & deterministic
//! **DEV / UNSAFE** setup.
//!
//! # Setup Provenance
//! - [`setup_from_phase1_phase2`] specializes an [`R1cs`] directly from
//!   validated Phase-1 Powers-of-Tau ([`Phase1Powers`], supporting Aztec
//!   Ignition Phase-1 G1 prefix loading via `crate::kzg::srs::gnark`) using
//!   trapdoor-free curve-point Lagrange IFFT, followed by verifiable Bowe–
//!   Gabizon–Miers Phase-2 contributions ([`Phase2Transcript`]).
//! - [`setup_dev`] derives all trapdoor scalars `(τ, α, β, γ, δ)`
//!   deterministically from a public seed via BLAKE3 XOF and is tagged as
//!   [`SetupProvenance::DevTrapdoor`] — **DEV / UNSAFE ONLY**, NEVER for
//!   production security.

use super::r1cs::R1cs;
use super::verifier::{decode_g1_evm, decode_g2_evm};
use crate::kzg::curve::{Bn254 as KzgBn254, KzgCurve};
use crate::kzg::srs::{PublicSetup, gnark};
use ark_bn254::{
  Bn254, Fq, Fr, G1Affine, G1Projective, G2Affine, G2Projective,
};
use ark_ec::{
  AffineRepr, CurveGroup, PrimeGroup, VariableBaseMSM, pairing::Pairing,
  scalar_mul::BatchMulPreprocessing,
};
use ark_ff::{AdditiveGroup, BigInteger, Field, PrimeField, Zero};
use ark_poly::{EvaluationDomain, Radix2EvaluationDomain};
use ark_serialize::CanonicalSerialize;
use p3_maybe_rayon::prelude::*;
use std::path::Path;

const DEV_SETUP_DOMAIN: &[u8] = b"ix/groth16/bn254/dev-unsafe-setup/v1";
const PHASE1_DEV_DOMAIN: &[u8] = b"ix/groth16/bn254/phase1-dev-unsafe/v1";
const PHASE1_VALIDATE_DOMAIN: &[u8] = b"ix/groth16/bn254/phase1-validate/v1";
const PHASE2_INIT_DOMAIN: &[u8] = b"ix/groth16/bn254/phase2-init/v1";
const PHASE2_POK_DOMAIN: &[u8] = b"ix/groth16/bn254/phase2-pok/v1";
const PHASE2_CHAIN_DOMAIN: &[u8] = b"ix/groth16/bn254/phase2-chain/v1";
const PHASE2_BIND_DOMAIN: &[u8] = b"ix/groth16/bn254/phase2-bind/v1";

/// Explicit provenance tag distinguishing dev-trapdoor setups from audited
/// multi-party Phase-1 + Phase-2 ceremonies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SetupProvenance {
  /// Deterministic trapdoor derived from a public seed (**DEV / UNSAFE**).
  DevTrapdoor { seed_digest: [u8; 32] },
  /// Phase-1 Powers-of-Tau specialized via trapdoor-free Lagrange IFFT plus a
  /// cryptographically verified Phase-2 contribution transcript.
  Phase1Phase2 {
    phase1_label: String,
    phase1_digest: [u8; 32],
    phase2_contributions: usize,
    phase2_transcript_digest: [u8; 32],
    /// `true` ONLY when Phase-1 came from an external ceremony (e.g., Aztec
    /// Ignition / Perpetual Powers of Tau) AND Phase-2 consists of external
    /// multi-party ceremony contributions (`false` for local/dev Phase-2 tests).
    is_production_ceremony: bool,
  },
}

impl SetupProvenance {
  /// Returns `true` whenever the setup is NOT a production multi-party ceremony
  /// (so Solidity exports must emit the marked `DEV_INSECURE` contract).
  pub const fn is_development(&self) -> bool {
    match self {
      Self::DevTrapdoor { .. } => true,
      Self::Phase1Phase2 { is_production_ceremony, .. } => {
        !*is_production_ceremony
      },
    }
  }
}

/// BN254 Groth16 verifying key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyingKey {
  /// `[α]_1`
  pub alpha_g1: G1Affine,
  /// `[β]_2`
  pub beta_g2: G2Affine,
  /// `[γ]_2`
  pub gamma_g2: G2Affine,
  /// `[δ]_2`
  pub delta_g2: G2Affine,
  /// Public input query points `IC[0..=num_public]`, where
  /// `IC[i] = [(β·u_i(τ) + α·v_i(τ) + w_i(τ)) / γ]_1`.
  pub ic: Vec<G1Affine>,
}

fn write_fq_be(val: Fq, dst: &mut [u8]) {
  let bytes = val.into_bigint().to_bytes_be();
  dst.fill(0);
  let start = 32 - bytes.len();
  dst[start..32].copy_from_slice(&bytes);
}

fn write_g1_evm(pt: &G1Affine, dst: &mut [u8]) {
  if pt.is_zero() {
    dst.fill(0);
  } else {
    write_fq_be(pt.x, &mut dst[0..32]);
    write_fq_be(pt.y, &mut dst[32..64]);
  }
}

fn write_g2_evm(pt: &G2Affine, dst: &mut [u8]) {
  if pt.is_zero() {
    dst.fill(0);
  } else {
    // EIP-197 Fp2 order: (imaginary c1, real c0).
    write_fq_be(pt.x.c1, &mut dst[0..32]);
    write_fq_be(pt.x.c0, &mut dst[32..64]);
    write_fq_be(pt.y.c1, &mut dst[64..96]);
    write_fq_be(pt.y.c0, &mut dst[96..128]);
  }
}

impl VerifyingKey {
  /// Exact canonical EVM binary length for a 2-public-input verifying key
  /// (`64 + 3 * 128 + 3 * 64 = 640` bytes), matching `Groth16X86.decodeVk2Evm`.
  pub const EVM_BYTES_2_PUBLICS: usize = 64 + 3 * 128 + 3 * 64;

  /// Number of public inputs accepted by this verifying key (`ic.len() - 1`).
  pub const fn num_public_inputs(&self) -> usize {
    self.ic.len().saturating_sub(1)
  }

  /// Validate curve membership, prime-order subgroup membership, and structure.
  pub fn validate(&self) -> Result<(), String> {
    if self.ic.is_empty() {
      return Err("verifying key IC vector cannot be empty".into());
    }
    check_g1_valid(&self.alpha_g1, "vk.alpha_g1")?;
    check_g2_valid(&self.beta_g2, "vk.beta_g2")?;
    check_g2_valid(&self.gamma_g2, "vk.gamma_g2")?;
    check_g2_valid(&self.delta_g2, "vk.delta_g2")?;
    if self.alpha_g1.is_zero() {
      return Err("vk.alpha_g1 cannot be the point at infinity".into());
    }
    if self.beta_g2.is_zero() {
      return Err("vk.beta_g2 cannot be the point at infinity".into());
    }
    if self.gamma_g2.is_zero() {
      return Err("vk.gamma_g2 cannot be the point at infinity".into());
    }
    if self.delta_g2.is_zero() {
      return Err("vk.delta_g2 cannot be the point at infinity".into());
    }
    for (idx, pt) in self.ic.iter().enumerate() {
      check_g1_valid(pt, &format!("vk.ic[{idx}]"))?;
    }
    Ok(())
  }

  /// Encode `vk` in canonical uncompressed EIP-196/197 big-endian layout:
  /// `alpha_g1(64) || beta_g2(128) || gamma_g2(128) || delta_g2(128) || ic[0..=L](64*(L+1))`.
  ///
  /// For `L = 2` public inputs this is exact `640` bytes, decoded byte-for-byte
  /// by `IxCCAiur/Compression/Groth16X86.lean`.
  pub fn to_evm_bytes(&self) -> Result<Vec<u8>, String> {
    self.validate()?;
    let total = 64 + 3 * 128 + self.ic.len() * 64;
    let mut out = vec![0u8; total];
    write_g1_evm(&self.alpha_g1, &mut out[0..64]);
    write_g2_evm(&self.beta_g2, &mut out[64..192]);
    write_g2_evm(&self.gamma_g2, &mut out[192..320]);
    write_g2_evm(&self.delta_g2, &mut out[320..448]);
    for (idx, pt) in self.ic.iter().enumerate() {
      let off = 448 + idx * 64;
      write_g1_evm(pt, &mut out[off..off + 64]);
    }
    Ok(out)
  }

  /// Strictly decode a canonical uncompressed EIP-196/197 verifying key,
  /// validating every coordinate `< p`, curve equation, prime-order subgroup,
  /// and non-infinity anchor invariants.
  pub fn from_evm_bytes(bytes: &[u8]) -> Result<Self, String> {
    if bytes.len() < 448 + 64 || !(bytes.len() - 448).is_multiple_of(64) {
      return Err(format!(
        "invalid Groth16 EVM verifying key byte length: {}",
        bytes.len()
      ));
    }
    let alpha_g1 = decode_g1_evm(&bytes[0..64])
      .map_err(|e| format!("vk.alpha_g1 invalid: {e}"))?;
    let beta_g2 = decode_g2_evm(&bytes[64..192])
      .map_err(|e| format!("vk.beta_g2 invalid: {e}"))?;
    let gamma_g2 = decode_g2_evm(&bytes[192..320])
      .map_err(|e| format!("vk.gamma_g2 invalid: {e}"))?;
    let delta_g2 = decode_g2_evm(&bytes[320..448])
      .map_err(|e| format!("vk.delta_g2 invalid: {e}"))?;
    let ic_count = (bytes.len() - 448) / 64;
    let mut ic = Vec::with_capacity(ic_count);
    for idx in 0..ic_count {
      let off = 448 + idx * 64;
      let pt = decode_g1_evm(&bytes[off..off + 64])
        .map_err(|e| format!("vk.ic[{idx}] invalid: {e}"))?;
      ic.push(pt);
    }
    let vk = Self { alpha_g1, beta_g2, gamma_g2, delta_g2, ic };
    vk.validate()?;
    Ok(vk)
  }
}

/// BN254 Groth16 proving key containing QAP query tables and R1CS structure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvingKey {
  pub vk: VerifyingKey,
  /// `[β]_1`
  pub beta_g1: G1Affine,
  /// `[δ]_1`
  pub delta_g1: G1Affine,
  /// `[u_j(τ)]_1` for every wire `j ∈ 0..num_wires`.
  pub a_query: Vec<G1Affine>,
  /// `[v_j(τ)]_1` for every wire `j ∈ 0..num_wires`.
  pub b_g1_query: Vec<G1Affine>,
  /// `[v_j(τ)]_2` for every wire `j ∈ 0..num_wires`.
  pub b_g2_query: Vec<G2Affine>,
  /// `[(β·u_j(τ) + α·v_j(τ) + w_j(τ)) / δ]_1` for private wires
  /// `j ∈ (1 + num_public)..num_wires`.
  pub l_query: Vec<G1Affine>,
  /// `[τ^k · Z_H(τ) / δ]_1` for `k ∈ 0..(domain_size - 1)`.
  pub h_query: Vec<G1Affine>,
  /// Power-of-two QAP domain size `N`.
  pub domain_size: usize,
  /// Underlying R1CS constraint system.
  pub r1cs: R1cs,
}

fn check_g1_valid(p: &G1Affine, label: &str) -> Result<(), String> {
  if !p.is_on_curve() {
    return Err(format!("{label} is not on the BN254 G1 curve"));
  }
  if !p.is_in_correct_subgroup_assuming_on_curve() {
    return Err(format!("{label} is not in the BN254 G1 prime-order subgroup"));
  }
  Ok(())
}

fn check_g2_valid(p: &G2Affine, label: &str) -> Result<(), String> {
  if !p.is_on_curve() {
    return Err(format!("{label} is not on the BN254 G2 twist curve"));
  }
  if !p.is_in_correct_subgroup_assuming_on_curve() {
    return Err(format!("{label} is not in the BN254 G2 prime-order subgroup"));
  }
  Ok(())
}

fn sample_nonzero_fr(xof: &mut blake3::OutputReader) -> Fr {
  let mut buf = [0u8; 64];
  loop {
    xof.fill(&mut buf);
    let val = Fr::from_le_bytes_mod_order(&buf);
    if !val.is_zero() {
      return val;
    }
  }
}

fn sample_tau_outside_domain(
  xof: &mut blake3::OutputReader,
  domain_size: usize,
) -> Fr {
  let n_u64 = u64::try_from(domain_size).expect("domain_size fits u64");
  loop {
    let tau = sample_nonzero_fr(xof);
    if tau.pow([n_u64]) != Fr::ONE {
      return tau;
    }
  }
}

fn scale_g1_batch(scalars: &[Fr]) -> Vec<G1Affine> {
  if scalars.is_empty() {
    return Vec::new();
  }
  let g1 = G1Projective::generator();
  let nz_indices: Vec<usize> = scalars
    .iter()
    .enumerate()
    .filter_map(|(i, s)| (!s.is_zero()).then_some(i))
    .collect();
  if nz_indices.is_empty() {
    return vec![G1Affine::identity(); scalars.len()];
  }
  let table = BatchMulPreprocessing::new(g1, nz_indices.len().min(1 << 14));
  let mut out = vec![G1Affine::identity(); scalars.len()];
  const CHUNK: usize = 1 << 14;
  let results: Vec<Vec<G1Affine>> = nz_indices
    .par_chunks(CHUNK)
    .map(|chunk| {
      let s: Vec<Fr> = chunk.iter().map(|&idx| scalars[idx]).collect();
      table.batch_mul(&s)
    })
    .collect();
  for (chunk, pts) in nz_indices.chunks(CHUNK).zip(results) {
    for (&idx, pt) in chunk.iter().zip(pts) {
      out[idx] = pt;
    }
  }
  out
}

fn scale_g2_batch(scalars: &[Fr]) -> Vec<G2Affine> {
  if scalars.is_empty() {
    return Vec::new();
  }
  let g2 = G2Projective::generator();
  let nz_indices: Vec<usize> = scalars
    .iter()
    .enumerate()
    .filter_map(|(i, s)| (!s.is_zero()).then_some(i))
    .collect();
  if nz_indices.is_empty() {
    return vec![G2Affine::identity(); scalars.len()];
  }
  let table = BatchMulPreprocessing::new(g2, nz_indices.len().min(1 << 12));
  let mut out = vec![G2Affine::identity(); scalars.len()];
  const CHUNK: usize = 1 << 12;
  let results: Vec<Vec<G2Affine>> = nz_indices
    .par_chunks(CHUNK)
    .map(|chunk| {
      let s: Vec<Fr> = chunk.iter().map(|&idx| scalars[idx]).collect();
      table.batch_mul(&s)
    })
    .collect();
  for (chunk, pts) in nz_indices.chunks(CHUNK).zip(results) {
    for (&idx, pt) in chunk.iter().zip(pts) {
      out[idx] = pt;
    }
  }
  out
}

/// Deterministic **DEV / UNSAFE** BN254 Groth16 setup from an arbitrary seed.
///
/// **WARNING (NO TRUSTED SETUP CEREMONY):** Derives toxic-waste trapdoors
/// `(τ, α, β, γ, δ)` deterministically from `seed` via BLAKE3 XOF. Suitable
/// only for development, testing, and demonstration circuits.
pub fn setup_dev(
  r1cs: &R1cs,
  seed: &[u8],
) -> Result<(ProvingKey, VerifyingKey), String> {
  r1cs.validate()?;
  let domain_size = r1cs.domain_size();
  let domain =
    Radix2EvaluationDomain::<Fr>::new(domain_size).ok_or_else(|| {
      format!("domain size {domain_size} exceeds BN254 2-adicity")
    })?;

  let mut hasher = blake3::Hasher::new();
  hasher.update(DEV_SETUP_DOMAIN);
  hasher.update(&(u64::try_from(domain_size).expect("u64")).to_le_bytes());
  hasher.update(&(u64::try_from(r1cs.num_wires).expect("u64")).to_le_bytes());
  hasher.update(&(u64::try_from(r1cs.num_public).expect("u64")).to_le_bytes());
  hasher.update(
    &(u64::try_from(r1cs.constraints.len()).expect("u64")).to_le_bytes(),
  );
  hasher.update(&(u64::try_from(seed.len()).expect("u64")).to_le_bytes());
  hasher.update(seed);
  let mut xof = hasher.finalize_xof();

  let tau = sample_tau_outside_domain(&mut xof, domain_size);
  let alpha = sample_nonzero_fr(&mut xof);
  let beta = sample_nonzero_fr(&mut xof);
  let gamma = sample_nonzero_fr(&mut xof);
  let delta = sample_nonzero_fr(&mut xof);

  let lagrange = domain.evaluate_all_lagrange_coefficients(tau);

  let mut u_eval = vec![Fr::ZERO; r1cs.num_wires];
  let mut v_eval = vec![Fr::ZERO; r1cs.num_wires];
  let mut w_eval = vec![Fr::ZERO; r1cs.num_wires];

  for (k, con) in r1cs.constraints.iter().enumerate() {
    let lk = lagrange[k];
    for &(wire, coeff) in con.a.terms() {
      u_eval[wire] += coeff * lk;
    }
    for &(wire, coeff) in con.b.terms() {
      v_eval[wire] += coeff * lk;
    }
    for &(wire, coeff) in con.c.terms() {
      w_eval[wire] += coeff * lk;
    }
  }

  // Public-input anchoring rows: z_i · 0 = 0 at k = num_constraints + i.
  let num_instance = r1cs.num_instance_wires();
  let anchor_base = r1cs.constraints.len();
  for i in 0..num_instance {
    u_eval[i] += lagrange[anchor_base + i];
  }

  let gamma_inv = gamma.inverse().expect("gamma is nonzero");
  let delta_inv = delta.inverse().expect("delta is nonzero");

  let ic_scalars: Vec<Fr> = (0..num_instance)
    .map(|i| (beta * u_eval[i] + alpha * v_eval[i] + w_eval[i]) * gamma_inv)
    .collect();

  let l_scalars: Vec<Fr> = (num_instance..r1cs.num_wires)
    .map(|j| (beta * u_eval[j] + alpha * v_eval[j] + w_eval[j]) * delta_inv)
    .collect();

  let z_h_tau = tau
    .pow([u64::try_from(domain_size).expect("domain_size fits u64")])
    - Fr::ONE;
  let mut h_scalars = Vec::with_capacity(domain_size - 1);
  let mut term = z_h_tau * delta_inv;
  for _ in 0..(domain_size - 1) {
    h_scalars.push(term);
    term *= tau;
  }

  let g1 = G1Projective::generator();
  let g2 = G2Projective::generator();
  let alpha_g1 = (g1 * alpha).into_affine();
  let beta_g1 = (g1 * beta).into_affine();
  let delta_g1 = (g1 * delta).into_affine();
  let beta_g2 = (g2 * beta).into_affine();
  let gamma_g2 = (g2 * gamma).into_affine();
  let delta_g2 = (g2 * delta).into_affine();

  let ic = scale_g1_batch(&ic_scalars);
  let a_query = scale_g1_batch(&u_eval);
  let b_g1_query = scale_g1_batch(&v_eval);
  let b_g2_query = scale_g2_batch(&v_eval);
  let l_query = scale_g1_batch(&l_scalars);
  let h_query = scale_g1_batch(&h_scalars);

  let vk = VerifyingKey { alpha_g1, beta_g2, gamma_g2, delta_g2, ic };
  vk.validate()?;

  let pk = ProvingKey {
    vk: vk.clone(),
    beta_g1,
    delta_g1,
    a_query,
    b_g1_query,
    b_g2_query,
    l_query,
    h_query,
    domain_size,
    r1cs: r1cs.clone(),
  };

  Ok((pk, vk))
}

/// Convenience counterpart of [`setup_dev`] also returning its explicit
/// [`SetupProvenance::DevTrapdoor`] tag.
pub fn setup_dev_with_provenance(
  r1cs: &R1cs,
  seed: &[u8],
) -> Result<(ProvingKey, VerifyingKey, SetupProvenance), String> {
  let (pk, vk) = setup_dev(r1cs, seed)?;
  let provenance = SetupProvenance::DevTrapdoor {
    seed_digest: *blake3::hash(seed).as_bytes(),
  };
  Ok((pk, vk, provenance))
}

/// Deterministic **DEV / UNSAFE** Phase-1 specialization (`γ = 1, δ = 1`),
/// matching [`specialize_phase1_to_initial_pk`] so a verifiable Bowe–Gabizon–
/// Miers [`Phase2Transcript`] can be applied and pairing-verified directly on
/// large (`N = 2^23`) R1CS circuits without knowing `δ`.
///
/// **WARNING (NO TRUSTED PHASE-1 CEREMONY):** Derives `(τ, α, β)`
/// deterministically from `seed`. Callers MUST tag the resulting provenance as
/// non-production (`is_production_ceremony = false`).
pub fn setup_dev_phase1_initial_pk(
  r1cs: &R1cs,
  seed: &[u8],
) -> Result<(ProvingKey, [u8; 32]), String> {
  r1cs.validate()?;
  let domain_size = r1cs.domain_size();
  let domain =
    Radix2EvaluationDomain::<Fr>::new(domain_size).ok_or_else(|| {
      format!("domain size {domain_size} exceeds BN254 2-adicity")
    })?;

  let mut hasher = blake3::Hasher::new();
  hasher.update(PHASE1_DEV_DOMAIN);
  hasher.update(&(u64::try_from(domain_size).expect("u64")).to_le_bytes());
  hasher.update(&(u64::try_from(r1cs.num_wires).expect("u64")).to_le_bytes());
  hasher.update(&(u64::try_from(r1cs.num_public).expect("u64")).to_le_bytes());
  hasher.update(
    &(u64::try_from(r1cs.constraints.len()).expect("u64")).to_le_bytes(),
  );
  hasher.update(&(u64::try_from(seed.len()).expect("u64")).to_le_bytes());
  hasher.update(seed);
  let mut xof = hasher.finalize_xof();

  let tau = sample_tau_outside_domain(&mut xof, domain_size);
  let alpha = sample_nonzero_fr(&mut xof);
  let beta = sample_nonzero_fr(&mut xof);

  let lagrange = domain.evaluate_all_lagrange_coefficients(tau);

  let mut u_eval = vec![Fr::ZERO; r1cs.num_wires];
  let mut v_eval = vec![Fr::ZERO; r1cs.num_wires];
  let mut w_eval = vec![Fr::ZERO; r1cs.num_wires];

  for (k, con) in r1cs.constraints.iter().enumerate() {
    let lk = lagrange[k];
    for &(wire, coeff) in con.a.terms() {
      u_eval[wire] += coeff * lk;
    }
    for &(wire, coeff) in con.b.terms() {
      v_eval[wire] += coeff * lk;
    }
    for &(wire, coeff) in con.c.terms() {
      w_eval[wire] += coeff * lk;
    }
  }

  let num_instance = r1cs.num_instance_wires();
  let anchor_base = r1cs.constraints.len();
  for i in 0..num_instance {
    u_eval[i] += lagrange[anchor_base + i];
  }

  // γ = 1, δ = 1 (initial Phase-1 specialization before Phase-2 contributions).
  let ic_scalars: Vec<Fr> = (0..num_instance)
    .map(|i| beta * u_eval[i] + alpha * v_eval[i] + w_eval[i])
    .collect();
  let l_scalars: Vec<Fr> = (num_instance..r1cs.num_wires)
    .map(|j| beta * u_eval[j] + alpha * v_eval[j] + w_eval[j])
    .collect();

  let z_h_tau = tau
    .pow([u64::try_from(domain_size).expect("domain_size fits u64")])
    - Fr::ONE;
  let mut h_scalars = Vec::with_capacity(domain_size - 1);
  let mut term = z_h_tau;
  for _ in 0..(domain_size - 1) {
    h_scalars.push(term);
    term *= tau;
  }

  let g1 = G1Projective::generator();
  let g2 = G2Projective::generator();
  let g1_aff = g1.into_affine();
  let g2_aff = g2.into_affine();
  let alpha_g1 = (g1 * alpha).into_affine();
  let beta_g1 = (g1 * beta).into_affine();
  let beta_g2 = (g2 * beta).into_affine();

  let ic = scale_g1_batch(&ic_scalars);
  let a_query = scale_g1_batch(&u_eval);
  let b_g1_query = scale_g1_batch(&v_eval);
  let b_g2_query = scale_g2_batch(&v_eval);
  let l_query = scale_g1_batch(&l_scalars);
  let h_query = scale_g1_batch(&h_scalars);

  let vk =
    VerifyingKey { alpha_g1, beta_g2, gamma_g2: g2_aff, delta_g2: g2_aff, ic };
  vk.validate()?;

  let pk = ProvingKey {
    vk,
    beta_g1,
    delta_g1: g1_aff,
    a_query,
    b_g1_query,
    b_g2_query,
    l_query,
    h_query,
    domain_size,
    r1cs: r1cs.clone(),
  };
  let seed_digest = *blake3::hash(seed).as_bytes();
  Ok((pk, seed_digest))
}

// ---------------------------------------------------------------------------
// Phase-1 / Phase-2 Ceremony Provenance & Trapdoor-Free Specialization
// ---------------------------------------------------------------------------

/// Authenticated BN254 Phase-1 G1 prefix `[G1, τG1, ..., τ^{2N-2}G1]` and G2
/// anchors `(G2, τG2)` loaded from an Aztec Ignition gnark `WriteRawTo` file.
#[derive(Clone, Debug)]
pub struct IgnitionPhase1Prefix {
  pub tau_g1: Vec<G1Affine>,
  pub g2: G2Affine,
  pub tau_g2: G2Affine,
  pub public_setup: PublicSetup,
  pub digest: [u8; 32],
}

/// Load and validate a `2 * domain_size - 1` G1 prefix from an Aztec Ignition
/// gnark `WriteRawTo` SRS file (`crate::kzg::srs::gnark::load_exact`), verifying
/// its exact `τ`-progression `e(τ^{k+1}G1, G2) == e(τ^k G1, τG2)` by batched
/// multi-pairing.
pub fn load_aztec_ignition_phase1_prefix(
  path: &Path,
  domain_size: usize,
  public_setup: PublicSetup,
) -> Result<IgnitionPhase1Prefix, String> {
  if domain_size < 2 || !domain_size.is_power_of_two() {
    return Err("Phase-1 domain_size must be a power of two >= 2".into());
  }
  let prefix_len = 2 * domain_size - 1;
  let powers = gnark::load_exact(path, prefix_len, public_setup)
    .map_err(|e| format!("failed to load Aztec Ignition Phase-1 SRS: {e}"))?;
  validate_g1_tau_progression(&powers.g1, powers.g2, powers.tau_g2)?;
  let digest = hash_g1_g2_anchors(&powers.g1, powers.g2, powers.tau_g2);
  Ok(IgnitionPhase1Prefix {
    tau_g1: powers.g1,
    g2: powers.g2,
    tau_g2: powers.tau_g2,
    public_setup,
    digest,
  })
}

/// Load an Aztec Ignition Phase-1 prefix and additionally pin its `(G1, τG1, G2,
/// τG2)` anchors against the release's bundled Aztec Ignition parameters.
pub fn load_release_aztec_ignition_phase1_prefix(
  path: &Path,
  domain_size: usize,
) -> Result<IgnitionPhase1Prefix, String> {
  let release = crate::pipeline::groth16::release_ignition_parameters()
    .map_err(|e| format!("failed to load release Ignition parameters: {e}"))?;
  let prefix =
    load_aztec_ignition_phase1_prefix(path, domain_size, release.public_setup)?;
  if prefix.tau_g1[0] != release.g1[0]
    || prefix.tau_g1[1] != release.g1[1]
    || prefix.g2 != release.g2
    || prefix.tau_g2 != release.tau_g2
  {
    return Err(
      "Phase-1 SRS anchors do not match the bundled Aztec Ignition release ceremony"
        .into(),
    );
  }
  Ok(prefix)
}

/// Complete Groth16 Phase-1 Powers-of-Tau over BN254 for QAP domain size `N`:
/// - `tau_g1`: `[1, τ, ..., τ^{2N-2}]_1` (len `>= 2*N - 1`)
/// - `tau_g2`: `[1, τ, ..., τ^{N-1}]_2` (len `>= N`)
/// - `alpha_tau_g1`: `[α, α·τ, ..., α·τ^{N-1}]_1` (len `>= N`)
/// - `beta_tau_g1`: `[β, β·τ, ..., β·τ^{N-1}]_1` (len `>= N`)
/// - `beta_g2`: `[β]_2`
#[derive(Clone, Debug)]
pub struct Phase1Powers {
  pub tau_g1: Vec<G1Affine>,
  pub tau_g2: Vec<G2Affine>,
  pub alpha_tau_g1: Vec<G1Affine>,
  pub beta_tau_g1: Vec<G1Affine>,
  pub beta_g2: G2Affine,
  pub label: String,
  pub is_ceremony: bool,
}

impl Phase1Powers {
  /// Generate deterministic **DEV / UNSAFE** Phase-1 powers from `seed` for
  /// tests (`is_ceremony = false`).
  pub fn from_dev_seed(domain_size: usize, seed: &[u8]) -> Self {
    assert!(domain_size >= 2 && domain_size.is_power_of_two());
    let mut h = blake3::Hasher::new();
    h.update(PHASE1_DEV_DOMAIN);
    h.update(&(u64::try_from(domain_size).expect("u64")).to_le_bytes());
    h.update(seed);
    let mut xof = h.finalize_xof();
    let tau = sample_tau_outside_domain(&mut xof, domain_size);
    let alpha = sample_nonzero_fr(&mut xof);
    let beta = sample_nonzero_fr(&mut xof);

    let mut tau_pows = Vec::with_capacity(2 * domain_size - 1);
    let mut cur = Fr::ONE;
    for _ in 0..(2 * domain_size - 1) {
      tau_pows.push(cur);
      cur *= tau;
    }
    let alpha_pows: Vec<Fr> =
      tau_pows[..domain_size].iter().map(|&t| alpha * t).collect();
    let beta_pows: Vec<Fr> =
      tau_pows[..domain_size].iter().map(|&t| beta * t).collect();

    Self {
      tau_g1: scale_g1_batch(&tau_pows),
      tau_g2: scale_g2_batch(&tau_pows[..domain_size]),
      alpha_tau_g1: scale_g1_batch(&alpha_pows),
      beta_tau_g1: scale_g1_batch(&beta_pows),
      beta_g2: (G2Projective::generator() * beta).into_affine(),
      label: format!("dev-phase1({})", blake3::hash(seed).to_hex()),
      is_ceremony: false,
    }
  }

  /// Bind an Aztec Ignition [`IgnitionPhase1Prefix`] (`[τ^k]_1`, `G2`, `τG2`)
  /// with matching Groth16 Phase-1 `[τ^k]_2`, `[α τ^k]_1`, `[β τ^k]_1`, `[β]_2`
  /// powers, validating via pairings that every extension element shares the
  /// exact Ignition `τ`.
  pub fn from_ignition_prefix_and_extension(
    prefix: IgnitionPhase1Prefix,
    tau_g2: Vec<G2Affine>,
    alpha_tau_g1: Vec<G1Affine>,
    beta_tau_g1: Vec<G1Affine>,
    beta_g2: G2Affine,
    label: impl Into<String>,
    is_ceremony: bool,
  ) -> Result<Self, String> {
    if tau_g2.len() < 2 || tau_g2[0] != prefix.g2 || tau_g2[1] != prefix.tau_g2
    {
      return Err(
        "Phase-1 G2 extension anchors differ from Aztec Ignition G2/tau_g2"
          .into(),
      );
    }
    let powers = Self {
      tau_g1: prefix.tau_g1,
      tau_g2,
      alpha_tau_g1,
      beta_tau_g1,
      beta_g2,
      label: label.into(),
      is_ceremony,
    };
    powers.validate()?;
    Ok(powers)
  }

  /// Canonical BLAKE3 digest of all Phase-1 powers.
  pub fn digest(&self) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(PHASE1_VALIDATE_DOMAIN);
    h.update(self.label.as_bytes());
    h.update(&[u8::from(self.is_ceremony)]);
    let mut buf = Vec::new();
    for p in &self.tau_g1 {
      buf.clear();
      p.serialize_compressed(&mut buf).expect("g1 serialize");
      h.update(&buf);
    }
    for p in &self.tau_g2 {
      buf.clear();
      p.serialize_compressed(&mut buf).expect("g2 serialize");
      h.update(&buf);
    }
    for p in &self.alpha_tau_g1 {
      buf.clear();
      p.serialize_compressed(&mut buf).expect("g1 serialize");
      h.update(&buf);
    }
    for p in &self.beta_tau_g1 {
      buf.clear();
      p.serialize_compressed(&mut buf).expect("g1 serialize");
      h.update(&buf);
    }
    buf.clear();
    self.beta_g2.serialize_compressed(&mut buf).expect("g2 serialize");
    h.update(&buf);
    *h.finalize().as_bytes()
  }

  /// Cryptographically verify curve/subgroup membership and all four Phase-1
  /// pairing progressions (`tau_g1`, `tau_g2`, `alpha_tau_g1`, `beta_tau_g1`).
  pub fn validate(&self) -> Result<(), String> {
    let n = self.tau_g2.len();
    if n < 2 || !n.is_power_of_two() {
      return Err("Phase-1 tau_g2 length must be a power of two >= 2".into());
    }
    if self.tau_g1.len() < 2 * n - 1 {
      return Err(format!(
        "Phase-1 tau_g1 length {} < required {}",
        self.tau_g1.len(),
        2 * n - 1
      ));
    }
    if self.alpha_tau_g1.len() < n || self.beta_tau_g1.len() < n {
      return Err("Phase-1 alpha/beta G1 tables shorter than domain N".into());
    }
    if self.tau_g1[0] != G1Affine::generator()
      || self.tau_g2[0] != G2Affine::generator()
    {
      return Err(
        "Phase-1 tau_g1[0] and tau_g2[0] must be the canonical BN254 generators"
          .into(),
      );
    }
    if self.tau_g1[n] == self.tau_g1[0] {
      return Err(
        "Phase-1 tau^N equals 1 (degenerate vanishing polynomial on domain N)"
          .into(),
      );
    }
    if self.tau_g1[0].is_zero()
      || self.tau_g1[1].is_zero()
      || self.tau_g2[0].is_zero()
      || self.tau_g2[1].is_zero()
      || self.alpha_tau_g1[0].is_zero()
      || self.beta_tau_g1[0].is_zero()
      || self.beta_g2.is_zero()
    {
      return Err("Phase-1 anchor cannot be the identity".into());
    }
    for (i, p) in self.tau_g1.iter().enumerate() {
      check_g1_valid(p, &format!("phase1.tau_g1[{i}]"))?;
    }
    for (i, p) in self.tau_g2.iter().enumerate() {
      check_g2_valid(p, &format!("phase1.tau_g2[{i}]"))?;
    }
    for (i, p) in self.alpha_tau_g1.iter().enumerate() {
      check_g1_valid(p, &format!("phase1.alpha_tau_g1[{i}]"))?;
    }
    for (i, p) in self.beta_tau_g1.iter().enumerate() {
      check_g1_valid(p, &format!("phase1.beta_tau_g1[{i}]"))?;
    }
    check_g2_valid(&self.beta_g2, "phase1.beta_g2")?;

    let g1 = self.tau_g1[0];
    let g2 = self.tau_g2[0];
    let tau_g2 = self.tau_g2[1];

    // 1. tau_g1 progression.
    validate_g1_tau_progression(&self.tau_g1, g2, tau_g2)?;
    // 2. alpha_tau_g1 progression: e(alpha_tau_g1[k+1], g2) == e(alpha_tau_g1[k], tau_g2).
    validate_g1_tau_progression(&self.alpha_tau_g1[..n], g2, tau_g2)?;
    // 3. beta_tau_g1 progression & beta_g2 consistency:
    //    e(Σ r^k beta_tau_g1[k], g2) == e(Σ r^k tau_g1[k], beta_g2).
    let r = derive_challenge(PHASE1_VALIDATE_DOMAIN, &self.digest(), 1);
    let pows = powers_of(r, n);
    let beta_lhs = KzgBn254::cpu_msm(&self.beta_tau_g1[..n], &pows);
    let beta_rhs = KzgBn254::cpu_msm(&self.tau_g1[..n], &pows);
    if !Bn254::multi_pairing(
      [beta_lhs.into_affine(), (-beta_rhs).into_affine()],
      [g2, self.beta_g2],
    )
    .is_zero()
    {
      return Err("Phase-1 beta_tau_g1 / beta_g2 pairing check failed".into());
    }
    // 4. tau_g2 consistency with tau_g1:
    //    e(g1, Σ r^k tau_g2[k]) == e(Σ r^k tau_g1[k], g2).
    let r2 = derive_challenge(PHASE1_VALIDATE_DOMAIN, &self.digest(), 2);
    let pows2 = powers_of(r2, n);
    let g1_comb = KzgBn254::cpu_msm(&self.tau_g1[..n], &pows2);
    let g2_comb = G2Projective::msm(&self.tau_g2[..n], &pows2)
      .map_err(|e| format!("G2 MSM error in Phase-1 validation: {e}"))?;
    if !Bn254::multi_pairing(
      [g1, (-g1_comb).into_affine()],
      [g2_comb.into_affine(), g2],
    )
    .is_zero()
    {
      return Err("Phase-1 tau_g2 / tau_g1 pairing check failed".into());
    }
    Ok(())
  }
}

fn hash_g1_g2_anchors(
  g1_pts: &[G1Affine],
  g2: G2Affine,
  tau_g2: G2Affine,
) -> [u8; 32] {
  let mut h = blake3::Hasher::new();
  h.update(PHASE1_VALIDATE_DOMAIN);
  let mut buf = Vec::new();
  for p in g1_pts {
    buf.clear();
    p.serialize_compressed(&mut buf).expect("g1 serialize");
    h.update(&buf);
  }
  for p in [g2, tau_g2] {
    buf.clear();
    p.serialize_compressed(&mut buf).expect("g2 serialize");
    h.update(&buf);
  }
  *h.finalize().as_bytes()
}

fn derive_challenge(domain: &[u8], digest: &[u8; 32], idx: u64) -> Fr {
  let mut h = blake3::Hasher::new();
  h.update(domain);
  h.update(digest);
  h.update(&idx.to_le_bytes());
  let mut wide = [0u8; 64];
  h.finalize_xof().fill(&mut wide);
  let mut r = Fr::from_le_bytes_mod_order(&wide);
  if r.is_zero() {
    r = Fr::ONE;
  }
  r
}

fn powers_of(r: Fr, len: usize) -> Vec<Fr> {
  let mut out = Vec::with_capacity(len);
  let mut cur = Fr::ONE;
  for _ in 0..len {
    out.push(cur);
    cur *= r;
  }
  out
}

fn validate_g1_tau_progression(
  pts: &[G1Affine],
  g2: G2Affine,
  tau_g2: G2Affine,
) -> Result<(), String> {
  if pts.len() < 2 {
    return Err("G1 tau progression needs >= 2 points".into());
  }
  let digest = hash_g1_g2_anchors(pts, g2, tau_g2);
  let r = derive_challenge(PHASE1_VALIDATE_DOMAIN, &digest, 0);
  let pows = powers_of(r, pts.len() - 1);
  let low = KzgBn254::cpu_msm(&pts[..pts.len() - 1], &pows);
  let high = KzgBn254::cpu_msm(&pts[1..], &pows);
  if !Bn254::multi_pairing(
    [high.into_affine(), (-low).into_affine()],
    [g2, tau_g2],
  )
  .is_zero()
  {
    return Err("G1 powers failed τ-progression pairing check".into());
  }
  Ok(())
}

/// Radix-2 inverse FFT directly on BN254 `G1Projective` points, converting
/// `[1, τ, ..., τ^{N-1}]_1` into `[L_0(τ), ..., L_{N-1}(τ)]_1` WITHOUT
/// knowing `τ`.
fn ifft_g1(
  monomial: &[G1Affine],
  domain: Radix2EvaluationDomain<Fr>,
) -> Vec<G1Affine> {
  let n = domain.size();
  assert_eq!(monomial.len(), n);
  let log_n = n.ilog2();
  let mut a: Vec<G1Projective> = (0..n)
    .map(|i| {
      let rev = u32::try_from(i).expect("domain size fits u32").reverse_bits()
        >> (32 - log_n);
      G1Projective::from(monomial[rev as usize])
    })
    .collect();

  let mut m = 1usize;
  while m < n {
    let step = 2 * m;
    let wm = domain.group_gen_inv.pow([(n / step) as u64]);
    let mut twiddles = Vec::with_capacity(m);
    let mut w = Fr::ONE;
    for _ in 0..m {
      twiddles.push(w);
      w *= wm;
    }
    a.par_chunks_mut(step).for_each(|chunk| {
      for j in 0..m {
        let u = chunk[j];
        let v = chunk[j + m] * twiddles[j];
        chunk[j] = u + v;
        chunk[j + m] = u - v;
      }
    });
    m = step;
  }
  let n_inv = domain.size_inv;
  a.par_iter_mut().for_each(|p| *p *= n_inv);
  G1Projective::normalize_batch(&a)
}

/// Radix-2 inverse FFT directly on BN254 `G2Projective` points, converting
/// `[1, τ, ..., τ^{N-1}]_2` into `[L_0(τ), ..., L_{N-1}(τ)]_2` WITHOUT
/// knowing `τ`.
fn ifft_g2(
  monomial: &[G2Affine],
  domain: Radix2EvaluationDomain<Fr>,
) -> Vec<G2Affine> {
  let n = domain.size();
  assert_eq!(monomial.len(), n);
  let log_n = n.ilog2();
  let mut a: Vec<G2Projective> = (0..n)
    .map(|i| {
      let rev = u32::try_from(i).expect("domain size fits u32").reverse_bits()
        >> (32 - log_n);
      G2Projective::from(monomial[rev as usize])
    })
    .collect();

  let mut m = 1usize;
  while m < n {
    let step = 2 * m;
    let wm = domain.group_gen_inv.pow([(n / step) as u64]);
    let mut twiddles = Vec::with_capacity(m);
    let mut w = Fr::ONE;
    for _ in 0..m {
      twiddles.push(w);
      w *= wm;
    }
    a.par_chunks_mut(step).for_each(|chunk| {
      for j in 0..m {
        let u = chunk[j];
        let v = chunk[j + m] * twiddles[j];
        chunk[j] = u + v;
        chunk[j + m] = u - v;
      }
    });
    m = step;
  }
  let n_inv = domain.size_inv;
  a.par_iter_mut().for_each(|p| *p *= n_inv);
  G2Projective::normalize_batch(&a)
}

/// Specialize a validated [`Phase1Powers`] to an initial circuit-specific
/// [`ProvingKey`] (`γ = 1, δ = 1`) WITHOUT any knowledge of `τ, α, β`.
pub fn specialize_phase1_to_initial_pk(
  r1cs: &R1cs,
  phase1: &Phase1Powers,
) -> Result<ProvingKey, String> {
  r1cs.validate()?;
  phase1.validate()?;
  let n = r1cs.domain_size();
  if phase1.tau_g2.len() < n || phase1.tau_g1.len() < 2 * n - 1 {
    return Err(format!(
      "Phase-1 powers too small for R1CS domain size N = {n}"
    ));
  }
  let domain = Radix2EvaluationDomain::<Fr>::new(n)
    .ok_or_else(|| format!("domain size {n} exceeds BN254 2-adicity"))?;

  // 1. Convert monomial Phase-1 powers to Lagrange basis via curve-point IFFT.
  let lag_g1 = ifft_g1(&phase1.tau_g1[..n], domain);
  let lag_g2 = ifft_g2(&phase1.tau_g2[..n], domain);
  let lag_alpha_g1 = ifft_g1(&phase1.alpha_tau_g1[..n], domain);
  let lag_beta_g1 = ifft_g1(&phase1.beta_tau_g1[..n], domain);

  // 2. Accumulate sparse R1CS wire evaluations in G1/G2.
  let num_wires = r1cs.num_wires;
  let mut a_proj = vec![G1Projective::zero(); num_wires];
  let mut b1_proj = vec![G1Projective::zero(); num_wires];
  let mut b2_proj = vec![G2Projective::zero(); num_wires];
  let mut comb_proj = vec![G1Projective::zero(); num_wires];

  for (k, con) in r1cs.constraints.iter().enumerate() {
    let lg1 = G1Projective::from(lag_g1[k]);
    let lg2 = G2Projective::from(lag_g2[k]);
    let lag_a = G1Projective::from(lag_alpha_g1[k]);
    let lag_b = G1Projective::from(lag_beta_g1[k]);
    for &(wire, coeff) in con.a.terms() {
      a_proj[wire] += lg1 * coeff;
      comb_proj[wire] += lag_b * coeff;
    }
    for &(wire, coeff) in con.b.terms() {
      b1_proj[wire] += lg1 * coeff;
      b2_proj[wire] += lg2 * coeff;
      comb_proj[wire] += lag_a * coeff;
    }
    for &(wire, coeff) in con.c.terms() {
      comb_proj[wire] += lg1 * coeff;
    }
  }
  // Public-input anchoring rows: z_i · 0 = 0 at k = num_constraints + i.
  let num_instance = r1cs.num_instance_wires();
  let anchor_base = r1cs.constraints.len();
  for i in 0..num_instance {
    let k = anchor_base + i;
    a_proj[i] += G1Projective::from(lag_g1[k]);
    comb_proj[i] += G1Projective::from(lag_beta_g1[k]);
  }

  let a_query = G1Projective::normalize_batch(&a_proj);
  let b_g1_query = G1Projective::normalize_batch(&b1_proj);
  let b_g2_query = G2Projective::normalize_batch(&b2_proj);
  let comb_all = G1Projective::normalize_batch(&comb_proj);
  let ic = comb_all[..num_instance].to_vec();
  let l_query = comb_all[num_instance..].to_vec();

  // 3. Quotient query [τ^k · (τ^N - 1)]_1 = [τ^{k+N}]_1 - [τ^k]_1 for k = 0..N-1.
  let h_proj: Vec<G1Projective> = (0..(n - 1))
    .into_par_iter()
    .map(|k| {
      G1Projective::from(phase1.tau_g1[k + n])
        - G1Projective::from(phase1.tau_g1[k])
    })
    .collect();
  let h_query = G1Projective::normalize_batch(&h_proj);

  let g1 = phase1.tau_g1[0];
  let g2 = phase1.tau_g2[0];
  let vk = VerifyingKey {
    alpha_g1: phase1.alpha_tau_g1[0],
    beta_g2: phase1.beta_g2,
    gamma_g2: g2,
    delta_g2: g2,
    ic,
  };
  vk.validate()?;

  Ok(ProvingKey {
    vk,
    beta_g1: phase1.beta_tau_g1[0],
    delta_g1: g1,
    a_query,
    b_g1_query,
    b_g2_query,
    l_query,
    h_query,
    domain_size: n,
    r1cs: r1cs.clone(),
  })
}

/// One verifiable Bowe–Gabizon–Miers Phase-2 contribution record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Phase2Contribution {
  pub contributor_label: String,
  pub prev_digest: [u8; 32],
  pub delta_g1_after: G1Affine,
  pub delta_g2_after: G2Affine,
  /// `[δ_m]_2` published by the contributor for pairing-verified chaining.
  pub delta_m_g2: G2Affine,
  /// Proof-of-knowledge `[δ_m] · H_pok(prev_digest || delta_g1_after || delta_g2_after)`.
  pub pok_g1: G1Affine,
  pub next_digest: [u8; 32],
}

/// Complete verifiable Phase-2 contribution transcript for a specific R1CS.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Phase2Transcript {
  pub initial_digest: [u8; 32],
  pub contributions: Vec<Phase2Contribution>,
}

fn hash_pk_initial(pk: &ProvingKey) -> [u8; 32] {
  let mut h = blake3::Hasher::new();
  h.update(PHASE2_INIT_DOMAIN);
  h.update(&(u64::try_from(pk.domain_size).expect("u64")).to_le_bytes());
  h.update(&(u64::try_from(pk.r1cs.num_wires).expect("u64")).to_le_bytes());
  h.update(&(u64::try_from(pk.r1cs.num_public).expect("u64")).to_le_bytes());
  let mut buf = Vec::new();
  for p in [pk.vk.alpha_g1, pk.beta_g1, pk.delta_g1] {
    buf.clear();
    p.serialize_compressed(&mut buf).expect("g1");
    h.update(&buf);
  }
  for p in [pk.vk.beta_g2, pk.vk.gamma_g2, pk.vk.delta_g2] {
    buf.clear();
    p.serialize_compressed(&mut buf).expect("g2");
    h.update(&buf);
  }
  for p in pk.vk.ic.iter().chain(&pk.l_query).chain(&pk.h_query) {
    buf.clear();
    p.serialize_compressed(&mut buf).expect("g1");
    h.update(&buf);
  }
  *h.finalize().as_bytes()
}

/// Oblivious hash-to-curve onto BN254 `G1` (`y^2 = x^3 + 3` over `Fq`) via
/// domain-separated try-and-increment, producing a PoK base point `H_pok` with
/// unknown discrete logarithm relative to `G1Affine::generator()`.
fn hash_to_pok_base(
  prev_digest: &[u8; 32],
  label: &str,
  prev_delta_g1: G1Affine,
  delta_g1_after: G1Affine,
  delta_g2_after: G2Affine,
  delta_m_g2: G2Affine,
) -> G1Affine {
  let mut base = blake3::Hasher::new();
  base.update(PHASE2_POK_DOMAIN);
  base.update(prev_digest);
  base.update(&(label.len() as u64).to_le_bytes());
  base.update(label.as_bytes());
  let mut buf = Vec::new();
  for p in [prev_delta_g1, delta_g1_after] {
    buf.clear();
    p.serialize_compressed(&mut buf).expect("g1");
    base.update(&buf);
  }
  for p in [delta_g2_after, delta_m_g2] {
    buf.clear();
    p.serialize_compressed(&mut buf).expect("g2");
    base.update(&buf);
  }
  let three = Fq::from(3u64);
  for ctr in 0u64.. {
    let mut h = base.clone();
    h.update(&ctr.to_le_bytes());
    let mut wide = [0u8; 65];
    h.finalize_xof().fill(&mut wide);
    let x = Fq::from_le_bytes_mod_order(&wide[..64]);
    let rhs = x * x * x + three;
    if let Some(mut y) = rhs.sqrt() {
      let y_parity = (y.into_bigint().as_ref()[0] & 1) as u8;
      if y_parity != (wide[64] & 1) {
        y = -y;
      }
      let p = G1Affine::new_unchecked(x, y);
      if !p.is_zero()
        && p.is_on_curve()
        && p.is_in_correct_subgroup_assuming_on_curve()
      {
        return p;
      }
    }
  }
  unreachable!(
    "try-and-increment on BN254 G1 terminates with overwhelming probability"
  )
}

fn hash_contribution_next(
  prev_digest: &[u8; 32],
  label: &str,
  delta_g1_after: G1Affine,
  delta_g2_after: G2Affine,
  delta_m_g2: G2Affine,
  pok_g1: G1Affine,
) -> [u8; 32] {
  let mut h = blake3::Hasher::new();
  h.update(PHASE2_CHAIN_DOMAIN);
  h.update(prev_digest);
  h.update(label.as_bytes());
  let mut buf = Vec::new();
  for p in [delta_g1_after, pok_g1] {
    buf.clear();
    p.serialize_compressed(&mut buf).expect("g1");
    h.update(&buf);
  }
  for p in [delta_g2_after, delta_m_g2] {
    buf.clear();
    p.serialize_compressed(&mut buf).expect("g2");
    h.update(&buf);
  }
  *h.finalize().as_bytes()
}

impl Phase2Transcript {
  /// Initialize an empty Phase-2 transcript anchored to `pk_initial`.
  pub fn new(pk_initial: &ProvingKey) -> Self {
    Self {
      initial_digest: hash_pk_initial(pk_initial),
      contributions: Vec::new(),
    }
  }

  /// Apply one contributor's nonzero secret `delta_m` to `pk` in place and
  /// append its verifiable receipt to the transcript.
  pub fn contribute(
    &mut self,
    pk: &mut ProvingKey,
    delta_m: Fr,
    contributor_label: impl Into<String>,
  ) -> Result<(), String> {
    if delta_m.is_zero() {
      return Err("Phase-2 contribution scalar delta_m cannot be zero".into());
    }
    let delta_inv = delta_m.inverse().expect("nonzero");
    let prev_digest =
      self.contributions.last().map_or(self.initial_digest, |c| c.next_digest);

    let prev_delta_g1 = pk.delta_g1;
    pk.delta_g1 = (G1Projective::from(pk.delta_g1) * delta_m).into_affine();
    pk.vk.delta_g2 =
      (G2Projective::from(pk.vk.delta_g2) * delta_m).into_affine();

    let l_proj: Vec<G1Projective> = pk
      .l_query
      .par_iter()
      .map(|&p| G1Projective::from(p) * delta_inv)
      .collect();
    pk.l_query = G1Projective::normalize_batch(&l_proj);

    let h_proj: Vec<G1Projective> = pk
      .h_query
      .par_iter()
      .map(|&p| G1Projective::from(p) * delta_inv)
      .collect();
    pk.h_query = G1Projective::normalize_batch(&h_proj);

    let g2 = pk.vk.gamma_g2; // == Phase-1 G2 generator
    let delta_m_g2 = (G2Projective::from(g2) * delta_m).into_affine();
    let label = contributor_label.into();
    let h_pok = hash_to_pok_base(
      &prev_digest,
      &label,
      prev_delta_g1,
      pk.delta_g1,
      pk.vk.delta_g2,
      delta_m_g2,
    );
    let pok_g1 = (G1Projective::from(h_pok) * delta_m).into_affine();
    let next_digest = hash_contribution_next(
      &prev_digest,
      &label,
      pk.delta_g1,
      pk.vk.delta_g2,
      delta_m_g2,
      pok_g1,
    );

    self.contributions.push(Phase2Contribution {
      contributor_label: label,
      prev_digest,
      delta_g1_after: pk.delta_g1,
      delta_g2_after: pk.vk.delta_g2,
      delta_m_g2,
      pok_g1,
      next_digest,
    });
    Ok(())
  }

  /// Final transcript digest (chaining every contribution).
  pub fn final_digest(&self) -> [u8; 32] {
    self.contributions.last().map_or(self.initial_digest, |c| c.next_digest)
  }

  /// Cryptographically verify the entire Phase-2 transcript against
  /// `(pk_initial, pk_final)`:
  /// 1. `initial_digest` matches `pk_initial`, and at least 1 contribution exists.
  /// 2. Every contribution's PoK pairing `e(pok_g1, G2) == e(H_pok, delta_m_g2)`.
  /// 3. Accumulator chaining `e(delta_g1_after, G2) == e(delta_g1_prev, delta_m_g2)`
  ///    and `e(G1, delta_g2_after) == e(delta_g1_after, G2)`.
  /// 4. Batched pairing binding `pk_final.l_query` and `pk_final.h_query` to
  ///    `pk_initial` under `pk_final.vk.delta_g2`.
  pub fn verify(
    &self,
    pk_initial: &ProvingKey,
    pk_final: &ProvingKey,
  ) -> Result<(), String> {
    if self.contributions.is_empty() {
      return Err(
        "Phase-2 transcript must contain at least 1 contribution".into(),
      );
    }
    let expected_init = hash_pk_initial(pk_initial);
    if self.initial_digest != expected_init {
      return Err(
        "Phase-2 transcript initial_digest differs from Phase-1 specialization"
          .into(),
      );
    }
    if pk_final.a_query != pk_initial.a_query
      || pk_final.b_g1_query != pk_initial.b_g1_query
      || pk_final.b_g2_query != pk_initial.b_g2_query
      || pk_final.vk.ic != pk_initial.vk.ic
      || pk_final.vk.alpha_g1 != pk_initial.vk.alpha_g1
      || pk_final.vk.beta_g2 != pk_initial.vk.beta_g2
      || pk_final.vk.gamma_g2 != pk_initial.vk.gamma_g2
      || pk_final.beta_g1 != pk_initial.beta_g1
    {
      return Err(
        "Phase-2 modified immutable Phase-1 proving key elements".into(),
      );
    }
    if pk_final.domain_size != pk_initial.domain_size {
      return Err("Phase-2 modified proving key domain_size".into());
    }
    if pk_final.l_query.len() != pk_initial.l_query.len()
      || pk_final.h_query.len() != pk_initial.h_query.len()
    {
      return Err("Phase-2 query table length mismatch".into());
    }

    let g1 = pk_initial.delta_g1;
    let g2 = pk_initial.vk.delta_g2;
    let mut prev_digest = self.initial_digest;
    let mut prev_delta_g1 = g1;

    for (idx, c) in self.contributions.iter().enumerate() {
      if c.prev_digest != prev_digest {
        return Err(format!("Phase-2 contribution {idx} prev_digest mismatch"));
      }
      check_g1_valid(&c.delta_g1_after, "phase2.delta_g1_after")?;
      check_g2_valid(&c.delta_g2_after, "phase2.delta_g2_after")?;
      check_g2_valid(&c.delta_m_g2, "phase2.delta_m_g2")?;
      check_g1_valid(&c.pok_g1, "phase2.pok_g1")?;
      if c.delta_g1_after.is_zero()
        || c.delta_g2_after.is_zero()
        || c.delta_m_g2.is_zero()
        || c.pok_g1.is_zero()
      {
        return Err(format!(
          "Phase-2 contribution {idx} contains identity element"
        ));
      }

      // PoK pairing: e(pok_g1, g2) == e(H_pok, delta_m_g2).
      let h_pok = hash_to_pok_base(
        &prev_digest,
        &c.contributor_label,
        prev_delta_g1,
        c.delta_g1_after,
        c.delta_g2_after,
        c.delta_m_g2,
      );
      if !Bn254::multi_pairing([c.pok_g1, -h_pok], [g2, c.delta_m_g2]).is_zero()
      {
        return Err(format!("Phase-2 contribution {idx} PoK pairing failed"));
      }
      // Chaining: e(delta_g1_after, g2) == e(prev_delta_g1, delta_m_g2).
      if !Bn254::multi_pairing(
        [c.delta_g1_after, -prev_delta_g1],
        [g2, c.delta_m_g2],
      )
      .is_zero()
      {
        return Err(format!(
          "Phase-2 contribution {idx} delta chaining failed"
        ));
      }
      // G1/G2 consistency: e(g1, delta_g2_after) == e(delta_g1_after, g2).
      if !Bn254::multi_pairing([g1, -c.delta_g1_after], [c.delta_g2_after, g2])
        .is_zero()
      {
        return Err(format!("Phase-2 contribution {idx} G1/G2 delta mismatch"));
      }
      let expected_next = hash_contribution_next(
        &prev_digest,
        &c.contributor_label,
        c.delta_g1_after,
        c.delta_g2_after,
        c.delta_m_g2,
        c.pok_g1,
      );
      if c.next_digest != expected_next {
        return Err(format!("Phase-2 contribution {idx} next_digest mismatch"));
      }
      prev_digest = c.next_digest;
      prev_delta_g1 = c.delta_g1_after;
    }

    let last = self.contributions.last().expect("nonempty");
    if pk_final.delta_g1 != last.delta_g1_after
      || pk_final.vk.delta_g2 != last.delta_g2_after
    {
      return Err(
        "pk_final delta does not match end of Phase-2 transcript".into(),
      );
    }

    // Validate all final query points and bind `pk_final.{l_query, h_query}`
    // into the Fiat-Shamir challenge `r` BEFORE deriving powers of `r`:
    //   e(Σ r^k l_final[k] + Σ r'^{j} h_final[j], delta_g2)
    //     == e(Σ r^k l_init[k] + Σ r'^{j} h_init[j], g2).
    let mut bind_hasher = blake3::Hasher::new();
    bind_hasher.update(PHASE2_BIND_DOMAIN);
    bind_hasher.update(&self.final_digest());
    bind_hasher.update(&(pk_final.l_query.len() as u64).to_le_bytes());
    bind_hasher.update(&(pk_final.h_query.len() as u64).to_le_bytes());
    let mut pt_buf = Vec::new();
    for (i, p) in pk_final.l_query.iter().enumerate() {
      check_g1_valid(p, &format!("pk_final.l_query[{i}]"))?;
      pt_buf.clear();
      p.serialize_compressed(&mut pt_buf).expect("g1 serialize");
      bind_hasher.update(&pt_buf);
    }
    for (i, p) in pk_final.h_query.iter().enumerate() {
      check_g1_valid(p, &format!("pk_final.h_query[{i}]"))?;
      pt_buf.clear();
      p.serialize_compressed(&mut pt_buf).expect("g1 serialize");
      bind_hasher.update(&pt_buf);
    }
    let bind_digest = *bind_hasher.finalize().as_bytes();
    let r = derive_challenge(PHASE2_BIND_DOMAIN, &bind_digest, 0);
    let total_len = pk_initial.l_query.len() + pk_initial.h_query.len();
    let pows = powers_of(r, total_len);
    let (l_pows, h_pows) = pows.split_at(pk_initial.l_query.len());

    let final_acc = KzgBn254::cpu_msm(&pk_final.l_query, l_pows)
      + KzgBn254::cpu_msm(&pk_final.h_query, h_pows);
    let init_acc = KzgBn254::cpu_msm(&pk_initial.l_query, l_pows)
      + KzgBn254::cpu_msm(&pk_initial.h_query, h_pows);
    if !Bn254::multi_pairing(
      [final_acc.into_affine(), (-init_acc).into_affine()],
      [pk_final.vk.delta_g2, g2],
    )
    .is_zero()
    {
      return Err("Phase-2 l_query/h_query delta scaling check failed".into());
    }
    Ok(())
  }
}

/// Build and verify a BN254 Groth16 `(ProvingKey, VerifyingKey, Phase2Transcript,
/// SetupProvenance)` from validated Phase-1 Powers-of-Tau and one or more
/// in-process Phase-2 contribution scalars `(contributor_label, delta_m)`.
///
/// Because all Phase-2 secret scalars `delta_m` are present in this process's
/// memory, this entrypoint **never** allows `ceremony_phase2 = true` and always
/// tags `is_production_ceremony = false`. Use [`verify_external_phase2_ceremony`]
/// to verify externally contributed Phase-2 checkpoints where no secret scalars
/// enter the verifier.
pub fn setup_from_phase1_phase2(
  r1cs: &R1cs,
  phase1: &Phase1Powers,
  phase2_contributions: &[(&str, Fr)],
  ceremony_phase2: bool,
) -> Result<(ProvingKey, VerifyingKey, Phase2Transcript, SetupProvenance), String>
{
  if ceremony_phase2 {
    return Err(
      "in-process setup_from_phase1_phase2 receives raw secret scalars and cannot be tagged as a production Phase-2 ceremony; use verify_external_phase2_ceremony on external checkpoints"
        .into(),
    );
  }
  if phase2_contributions.is_empty() {
    return Err("Phase-2 setup requires at least one contribution".into());
  }
  let pk_initial = specialize_phase1_to_initial_pk(r1cs, phase1)?;
  let mut pk = pk_initial.clone();
  let mut transcript = Phase2Transcript::new(&pk_initial);
  for &(label, delta_m) in phase2_contributions {
    transcript.contribute(&mut pk, delta_m, label)?;
  }
  transcript.verify(&pk_initial, &pk)?;
  pk.vk.validate()?;

  let provenance = SetupProvenance::Phase1Phase2 {
    phase1_label: phase1.label.clone(),
    phase1_digest: phase1.digest(),
    phase2_contributions: transcript.contributions.len(),
    phase2_transcript_digest: transcript.final_digest(),
    is_production_ceremony: false,
  };
  let vk = pk.vk.clone();
  Ok((pk, vk, transcript, provenance))
}

/// Cryptographically verify externally contributed Phase-1 + Phase-2 artifacts
/// (taking **zero** secret scalars) and construct [`SetupProvenance`].
///
/// Marks `is_production_ceremony = true` ONLY when `phase1.is_ceremony` AND
/// `external_ceremony_attested` are both `true` AND all Phase-1/Phase-2
/// pairings pass.
pub fn verify_external_phase2_ceremony(
  r1cs: &R1cs,
  phase1: &Phase1Powers,
  pk_final: &ProvingKey,
  transcript: &Phase2Transcript,
  external_ceremony_attested: bool,
) -> Result<SetupProvenance, String> {
  let pk_initial = specialize_phase1_to_initial_pk(r1cs, phase1)?;
  transcript.verify(&pk_initial, pk_final)?;
  pk_final.vk.validate()?;
  Ok(SetupProvenance::Phase1Phase2 {
    phase1_label: phase1.label.clone(),
    phase1_digest: phase1.digest(),
    phase2_contributions: transcript.contributions.len(),
    phase2_transcript_digest: transcript.final_digest(),
    is_production_ceremony: phase1.is_ceremony && external_ceremony_attested,
  })
}

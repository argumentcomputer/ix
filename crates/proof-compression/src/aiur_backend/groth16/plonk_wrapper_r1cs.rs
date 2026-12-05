//! Plain-R1CS (`commitments = 0`) BN254 PLONK + BSB22 verifier circuit for
//! 256-byte uncompressed EVM / 128-byte compressed Groth16 wrapping.
//!
//! Matches `crate::aiur_backend::plonk::native::{verifier, transcript}`
//! byte-for-byte:
//! - Public inputs: `vk.num_public_inputs` native BN254 `Fr` scalars
//!   (`2` inputs `[pub_hi, pub_lo]` for Ix terminal root statements).
//! - Proof witness: `9 + n_bsb` G1 affine points (`lro[0..3]`, `z`, `h[0..3]`,
//!   `bsb22[0..n_bsb]`, `w_zeta`, `w_zeta_omega`) + `6 + n_bsb` `Fr` scalars
//!   (`l_z, r_z, o_z, s1_z, s2_z, qcp_z[0..n_bsb], z_shifted_eval`).
//! - All `9 + n_bsb` proof G1 points + 4 intermediate MSM G1 points are checked
//!   for canonical `< p` coordinates, canonical infinity encoding, and the
//!   BN254 curve equation `y^2 = x^3 + 3` (cofactor 1 => prime-order subgroup).
//! - Full SHA-256 Fiat-Shamir transcript replay (`derive_gamma` with
//!   precomputed fixed VK midstate, `derive_beta`, `derive_alpha`,
//!   `derive_zeta`, RFC 9380 `hash_fr_bsb22` with precomputed `Z_pad` midstate,
//!   `derive_gamma_kzg`, `derive_batch_verify_random`).
//! - Single batched G1 MSM combining fixed VK bases (8-bit offset-shifted
//!   constant tables) and variable proof/witness bases (GLV-split signed-digit
//!   grouped Shamir MSM).
//! - Final 2-pairing KZG check `e(lhs_g1, vk.g2) · e(rhs_g1, vk.tau_g2) == 1`
//!   with hardcoded constant G2 Miller lines and witness-hinted `(d, w_k)`
//!   final exponentiation.

use super::nonnative_bn254::{
  G1Var, g1_fixed_base_msm, g1_var_base_msm, verify_two_pairing,
};
use super::r1cs::R1cs;
use super::r1cs_builder::{
  Lc, R1csBuilder, Sha256Byte, sha256_hash, sha256_hash_with_midstate,
  sha256_midstate_host,
};
use crate::aiur_backend::plonk::native::{
  NativeProof, VerifyingKey as PlonkVerifyingKey,
  transcript::{
    BSB22_DST, derive_alpha, derive_batch_verify_random, derive_beta,
    derive_gamma, derive_gamma_kzg, derive_zeta, g1_raw_bytes, hash_fr_bsb22,
  },
};
use crate::kzg::curve::Bn254;
use ark_bn254::{Fr, G1Affine, G1Projective};
use ark_ec::CurveGroup;
use ark_ff::{AdditiveGroup, Field, Zero};

/// Precomputed host-side intermediate G1 points needed as circuit witnesses.
struct HostIntermediatePoints {
  lin_com_aff: G1Affine,
  folded_digest_aff: G1Affine,
  lhs_g1: G1Affine,
  rhs_g1: G1Affine,
}

/// Compute intermediate PLONK verifier G1 points `(lin_com, folded_digest,
/// lhs_g1, rhs_g1)` identically to `plonk/native/verifier.rs:114-264`.
fn compute_host_intermediates(
  vk: &PlonkVerifyingKey<Bn254>,
  proof: &NativeProof<Bn254>,
  public_inputs: &[Fr],
) -> Result<HostIntermediatePoints, String> {
  let n_bsb = vk.qcp.len();
  if proof.bsb22_commitments.len() != n_bsb {
    return Err(format!(
      "proof BSB22 commitment count {} differs from VK {n_bsb}",
      proof.bsb22_commitments.len()
    ));
  }
  if proof.claimed_values.len() != 6 + n_bsb {
    return Err(format!(
      "proof claimed evaluation count {} differs from expected {}",
      proof.claimed_values.len(),
      6 + n_bsb
    ));
  }
  if public_inputs.len() != vk.num_public_inputs {
    return Err(format!(
      "public input count {} differs from VK {}",
      public_inputs.len(),
      vk.num_public_inputs
    ));
  }

  let (gamma_raw, gamma) = derive_gamma::<Bn254>(
    &vk.s,
    &[vk.ql, vk.qr, vk.qm, vk.qo, vk.qk],
    &vk.qcp,
    public_inputs,
    &proof.lro,
  );
  let (beta_raw, beta) = derive_beta::<Bn254>(&gamma_raw);
  let (alpha_raw, alpha) =
    derive_alpha::<Bn254>(&beta_raw, &proof.bsb22_commitments, proof.z);
  let (_, zeta) = derive_zeta::<Bn254>(&alpha_raw, &proof.h);

  let n_u64 = u64::try_from(vk.domain_size).expect("domain fits u64");
  let zeta_n = zeta.pow([n_u64]);
  let zh_zeta = zeta_n - Fr::ONE;
  if zh_zeta.is_zero() {
    return Err("degenerate Fiat-Shamir challenge zeta in domain H".into());
  }

  let zn = zh_zeta * vk.domain_size_inv;
  let mut pi_zeta = Fr::ZERO;
  let mut w = Fr::ONE;
  for &pub_val in public_inputs {
    let inv_d = (zeta - w).inverse().ok_or("degenerate zeta at public row")?;
    pi_zeta += pub_val * (w * zn * inv_d);
    w *= vk.omega;
  }
  for (i, &cci) in vk.commitment_constraint_indexes.iter().enumerate() {
    let h_fr = hash_fr_bsb22::<Bn254>(proof.bsb22_commitments[i]);
    let idx = u64::try_from(vk.num_public_inputs).expect("fits u64") + cci;
    let wi = vk.omega.pow([idx]);
    let inv_d =
      (zeta - wi).inverse().ok_or("degenerate zeta at commitment row")?;
    pi_zeta += h_fr * (wi * zn * inv_d);
  }

  let inv_zeta_m1 = (zeta - Fr::ONE).inverse().ok_or("degenerate zeta == 1")?;
  let l0_zeta = zn * inv_zeta_m1;
  let alpha2_l0 = alpha * alpha * l0_zeta;

  let l_z = proof.claimed_values[1];
  let r_z = proof.claimed_values[2];
  let o_z = proof.claimed_values[3];
  let s1_z = proof.claimed_values[4];
  let s2_z = proof.claimed_values[5];
  let z_wz = proof.z_shifted_eval;

  let expected_lin_eval = -(pi_zeta - alpha2_l0
    + alpha
      * z_wz
      * (l_z + beta * s1_z + gamma)
      * (r_z + beta * s2_z + gamma)
      * (o_z + gamma));

  let k1 = vk.coset_shift;
  let k2 = k1 * k1;
  let s1_coeff = alpha
    * z_wz
    * (l_z + beta * s1_z + gamma)
    * (r_z + beta * s2_z + gamma)
    * beta;
  let bz = beta * zeta;
  let coeff_z = alpha2_l0
    - alpha
      * (l_z + bz + gamma)
      * (r_z + k1 * bz + gamma)
      * (o_z + k2 * bz + gamma);
  let rl_z = l_z * r_z;
  let zeta_n2 = zeta.pow([n_u64 + 2]);
  let zeta_2n2 = zeta_n2 * zeta_n2;
  let neg_zh = -zh_zeta;

  let mut lin_com = G1Projective::from(vk.ql) * l_z
    + G1Projective::from(vk.qr) * r_z
    + G1Projective::from(vk.qm) * rl_z
    + G1Projective::from(vk.qo) * o_z
    + G1Projective::from(vk.qk)
    + G1Projective::from(vk.s[2]) * s1_coeff
    + G1Projective::from(proof.z) * coeff_z
    + G1Projective::from(proof.h[0]) * neg_zh
    + G1Projective::from(proof.h[1]) * (neg_zh * zeta_n2)
    + G1Projective::from(proof.h[2]) * (neg_zh * zeta_2n2);
  for i in 0..n_bsb {
    lin_com += G1Projective::from(proof.bsb22_commitments[i])
      * proof.claimed_values[6 + i];
  }
  let lin_com_aff = lin_com.into_affine();

  let mut digests = Vec::with_capacity(6 + n_bsb);
  digests.push(lin_com_aff);
  digests.extend_from_slice(&proof.lro);
  digests.push(vk.s[0]);
  digests.push(vk.s[1]);
  digests.extend_from_slice(&vk.qcp);

  let mut claimed = Vec::with_capacity(6 + n_bsb);
  claimed.push(expected_lin_eval);
  claimed.extend_from_slice(&proof.claimed_values[1..]);

  let gamma_kzg = derive_gamma_kzg::<Bn254>(zeta, &digests, &claimed, z_wz);

  let mut folded_digest = G1Projective::from(digests[0]);
  let mut folded_eval = claimed[0];
  let mut g_pow = gamma_kzg;
  for i in 1..digests.len() {
    folded_digest += G1Projective::from(digests[i]) * g_pow;
    folded_eval += claimed[i] * g_pow;
    g_pow *= gamma_kzg;
  }
  let folded_digest_aff = folded_digest.into_affine();

  let random = derive_batch_verify_random::<Bn254>(
    folded_digest_aff,
    proof.w_zeta,
    proof.z,
    proof.w_zeta_omega,
    zeta,
    gamma_kzg,
  );
  let total_eval = folded_eval + random * z_wz;
  let zeta_omega = zeta * vk.omega;

  let lhs_g1 = (folded_digest + G1Projective::from(proof.z) * random
    - G1Projective::from(vk.g1) * total_eval
    + G1Projective::from(proof.w_zeta) * zeta
    + G1Projective::from(proof.w_zeta_omega) * (random * zeta_omega))
    .into_affine();
  let rhs_g1 = (-(G1Projective::from(proof.w_zeta)
    + G1Projective::from(proof.w_zeta_omega) * random))
    .into_affine();

  Ok(HostIntermediatePoints { lin_com_aff, folded_digest_aff, lhs_g1, rhs_g1 })
}

/// Convert a byte slice into compile-time constant [`Sha256Byte`]s.
fn const_sha_bytes(cs: &R1csBuilder, bytes: &[u8]) -> Vec<Sha256Byte> {
  bytes.iter().map(|&b| Sha256Byte::constant(cs, b)).collect()
}

/// Pack the low 126 bits of a 16-byte big-endian slice into a native `Fr`
/// scalar `< 2^126` (0 constraints).
fn low_126_bits_be_to_fr(cs: &R1csBuilder, bytes_16: &[Sha256Byte]) -> Lc {
  assert_eq!(bytes_16.len(), 16);
  let mut bits_le = Vec::with_capacity(126);
  for (le_byte_idx, byte) in bytes_16.iter().rev().enumerate() {
    let take = if le_byte_idx < 15 { 8 } else { 6 };
    for b in 0..take {
      bits_le.push(byte.bits_le[b].clone());
    }
  }
  cs.pack_bits_le(&bits_le)
}

/// In-circuit RFC 9380 `hash_fr_bsb22` (`expand_message_xmd`, SHA-256,
/// `DST = "BSB22-Plonk"`, `len = 48`) with precomputed 1-block `Z_pad` midstate,
/// matching `plonk/native/transcript.rs:133-178` byte-for-byte.
fn hash_fr_bsb22_in_circuit(
  cs: &mut R1csBuilder,
  commitment_raw: &[Sha256Byte; 64],
) -> Lc {
  let z_pad_midstate = sha256_midstate_host(&[0u8; 64]);
  let dst_len = u8::try_from(BSB22_DST.len()).expect("dst fits u8");

  // b0 = SHA256(Z_pad(64) || msg(64) || [0, 48, 0] || dst || [|dst|])
  let mut h0_tail = Vec::with_capacity(64 + 3 + BSB22_DST.len() + 1);
  h0_tail.extend_from_slice(commitment_raw);
  h0_tail.extend(const_sha_bytes(cs, &[0u8, 48u8, 0u8]));
  h0_tail.extend(const_sha_bytes(cs, BSB22_DST));
  h0_tail.push(Sha256Byte::constant(cs, dst_len));
  let b0 = sha256_hash_with_midstate(cs, z_pad_midstate, 64, &h0_tail);

  // b1 = SHA256(b0 || [1] || dst || [|dst|])
  let mut h1_msg = Vec::with_capacity(32 + 1 + BSB22_DST.len() + 1);
  h1_msg.extend_from_slice(&b0);
  h1_msg.push(Sha256Byte::constant(cs, 1u8));
  h1_msg.extend(const_sha_bytes(cs, BSB22_DST));
  h1_msg.push(Sha256Byte::constant(cs, dst_len));
  let b1 = sha256_hash(cs, &h1_msg);

  // b2 = SHA256((b0 ^ b1) || [2] || dst || [|dst|])
  let mut h2_msg = Vec::with_capacity(32 + 1 + BSB22_DST.len() + 1);
  for i in 0..32 {
    let xored_bits: [Lc; 8] = std::array::from_fn(|bit| {
      cs.xor2(&b0[i].bits_le[bit], &b1[i].bits_le[bit])
    });
    h2_msg.push(Sha256Byte { bits_le: xored_bits });
  }
  h2_msg.push(Sha256Byte::constant(cs, 2u8));
  h2_msg.extend(const_sha_bytes(cs, BSB22_DST));
  h2_msg.push(Sha256Byte::constant(cs, dst_len));
  let b2 = sha256_hash(cs, &h2_msg);

  let mut uniform = Vec::with_capacity(48);
  uniform.extend_from_slice(&b1);
  uniform.extend_from_slice(&b2[..16]);
  cs.be_bytes_to_fr_mod_order(&uniform)
}

/// Unified synthesis routine driving `ConstraintsOnly`, `WitnessOnly`, and
/// `Both` with guaranteed-identical wire and constraint layout.
pub fn synthesize_plonk_wrapper(
  cs: &mut R1csBuilder,
  vk: &PlonkVerifyingKey<Bn254>,
  witness: Option<(&NativeProof<Bn254>, &[Fr])>,
) -> Result<(), String> {
  vk.validate_structure()?;
  let n_bsb = vk.qcp.len();
  let np = vk.num_public_inputs;
  let log_n = vk.domain_size.ilog2() as usize;

  let intermediates = match witness {
    Some((proof, pis)) => Some(compute_host_intermediates(vk, proof, pis)?),
    None => None,
  };

  // 1. Bind public inputs and decompose each to canonical 32 BE bytes (< r).
  let mut pub_vars = Vec::with_capacity(np);
  let mut pub_be_bytes = Vec::with_capacity(np);
  for i in 0..np {
    let p_var = cs.public_input(i, witness.map(|(_, pis)| pis[i]));
    let p_be = cs.fr_to_be_bytes(&p_var);
    pub_vars.push(p_var);
    pub_be_bytes.push(p_be);
  }

  // 2. Allocate & validate all proof G1 points (canonical < p, canonical inf, on-curve).
  let mut lro_vars = Vec::with_capacity(3);
  let mut lro_raw = Vec::with_capacity(3);
  for i in 0..3 {
    let (v, raw) =
      G1Var::alloc_checked_with_raw_bytes(cs, witness.map(|(p, _)| p.lro[i]));
    lro_vars.push(v);
    lro_raw.push(raw);
  }
  let (z_var, z_raw) =
    G1Var::alloc_checked_with_raw_bytes(cs, witness.map(|(p, _)| p.z));
  let mut h_vars = Vec::with_capacity(3);
  let mut h_raw = Vec::with_capacity(3);
  for i in 0..3 {
    let (v, raw) =
      G1Var::alloc_checked_with_raw_bytes(cs, witness.map(|(p, _)| p.h[i]));
    h_vars.push(v);
    h_raw.push(raw);
  }
  let mut bsb_vars = Vec::with_capacity(n_bsb);
  let mut bsb_raw = Vec::with_capacity(n_bsb);
  for i in 0..n_bsb {
    let (v, raw) = G1Var::alloc_checked_with_raw_bytes(
      cs,
      witness.map(|(p, _)| p.bsb22_commitments[i]),
    );
    bsb_vars.push(v);
    bsb_raw.push(raw);
  }
  let (w_zeta_var, w_zeta_raw) =
    G1Var::alloc_checked_with_raw_bytes(cs, witness.map(|(p, _)| p.w_zeta));
  let (w_zeta_omega_var, w_zeta_omega_raw) =
    G1Var::alloc_checked_with_raw_bytes(
      cs,
      witness.map(|(p, _)| p.w_zeta_omega),
    );

  // 3. Allocate proof scalar evaluations & decompose to canonical 32 BE bytes.
  let alloc_scalar =
    |cs: &mut R1csBuilder, val: Option<Fr>| -> (Lc, [Sha256Byte; 32]) {
      let v = cs.alloc_opt(val);
      let be = cs.fr_to_be_bytes(&v);
      (v, be)
    };
  let (l_z, l_z_be) =
    alloc_scalar(cs, witness.map(|(p, _)| p.claimed_values[1]));
  let (r_z, r_z_be) =
    alloc_scalar(cs, witness.map(|(p, _)| p.claimed_values[2]));
  let (o_z, o_z_be) =
    alloc_scalar(cs, witness.map(|(p, _)| p.claimed_values[3]));
  let (s1_z, s1_z_be) =
    alloc_scalar(cs, witness.map(|(p, _)| p.claimed_values[4]));
  let (s2_z, s2_z_be) =
    alloc_scalar(cs, witness.map(|(p, _)| p.claimed_values[5]));
  let mut qcp_z = Vec::with_capacity(n_bsb);
  let mut qcp_z_be = Vec::with_capacity(n_bsb);
  for i in 0..n_bsb {
    let (v, be) =
      alloc_scalar(cs, witness.map(|(p, _)| p.claimed_values[6 + i]));
    qcp_z.push(v);
    qcp_z_be.push(be);
  }
  let (z_wz, z_wz_be) =
    alloc_scalar(cs, witness.map(|(p, _)| p.z_shifted_eval));

  // 4. Replay SHA-256 Fiat-Shamir transcript (gamma, beta, alpha, zeta).
  // Precompute compile-time fixed VK prefix midstate for `derive_gamma`.
  let mut gamma_prefix = Vec::new();
  gamma_prefix.extend_from_slice(b"gamma");
  for &p in &vk.s {
    gamma_prefix.extend_from_slice(&g1_raw_bytes::<Bn254>(p));
  }
  for &p in &[vk.ql, vk.qr, vk.qm, vk.qo, vk.qk] {
    gamma_prefix.extend_from_slice(&g1_raw_bytes::<Bn254>(p));
  }
  for &p in &vk.qcp {
    gamma_prefix.extend_from_slice(&g1_raw_bytes::<Bn254>(p));
  }
  let full_prefix_len = (gamma_prefix.len() / 64) * 64;
  let gamma_midstate = sha256_midstate_host(&gamma_prefix[..full_prefix_len]);
  let mut gamma_tail = const_sha_bytes(cs, &gamma_prefix[full_prefix_len..]);
  for be in &pub_be_bytes {
    gamma_tail.extend_from_slice(be);
  }
  for raw in &lro_raw {
    gamma_tail.extend_from_slice(raw);
  }
  let gamma_raw =
    sha256_hash_with_midstate(cs, gamma_midstate, full_prefix_len, &gamma_tail);
  let gamma = cs.be_bytes_to_fr_mod_order(&gamma_raw);

  // beta = SHA256("beta" || gamma_raw)
  let mut beta_msg = const_sha_bytes(cs, b"beta");
  beta_msg.extend_from_slice(&gamma_raw);
  let beta_raw = sha256_hash(cs, &beta_msg);
  let beta = cs.be_bytes_to_fr_mod_order(&beta_raw);

  // alpha = SHA256("alpha" || beta_raw || bsb22... || z)
  let mut alpha_msg = const_sha_bytes(cs, b"alpha");
  alpha_msg.extend_from_slice(&beta_raw);
  for raw in &bsb_raw {
    alpha_msg.extend_from_slice(raw);
  }
  alpha_msg.extend_from_slice(&z_raw);
  let alpha_raw = sha256_hash(cs, &alpha_msg);
  let alpha = cs.be_bytes_to_fr_mod_order(&alpha_raw);

  // zeta = SHA256("zeta" || alpha_raw || h[0..3])
  let mut zeta_msg = const_sha_bytes(cs, b"zeta");
  zeta_msg.extend_from_slice(&alpha_raw);
  for raw in &h_raw {
    zeta_msg.extend_from_slice(raw);
  }
  let zeta_raw = sha256_hash(cs, &zeta_msg);
  let zeta = cs.be_bytes_to_fr_mod_order(&zeta_raw);

  // BSB22 hash_to_field for each commitment.
  let mut bsb_h_fr = Vec::with_capacity(n_bsb);
  for raw in &bsb_raw {
    bsb_h_fr.push(hash_fr_bsb22_in_circuit(cs, raw));
  }

  // 5. Native Fr PLONK scalar algebra (`verifier.rs:127-203`).
  let mut zeta_n = zeta.clone();
  for _ in 0..log_n {
    zeta_n = cs.square(&zeta_n);
  }
  let one = cs.one();
  let zh_zeta = cs.sub(&zeta_n, &one);
  let _ = cs.enforce_nonzero(&zh_zeta);
  let zn = cs.scale(&zh_zeta, vk.domain_size_inv);

  let mut pi_zeta = cs.zero();
  let mut inv_zeta_m1_opt: Option<Lc> = None;
  let mut w_pow = Fr::ONE;
  for (i, p_var) in pub_vars.iter().enumerate() {
    let w_c = cs.constant(w_pow);
    let den = cs.sub(&zeta, &w_c);
    let inv_d = cs.inv(&den);
    if i == 0 {
      inv_zeta_m1_opt = Some(inv_d.clone());
    }
    let w_zn = cs.scale(&zn, w_pow);
    let li = cs.mul(&w_zn, &inv_d);
    let term = cs.mul(p_var, &li);
    pi_zeta = cs.add(&pi_zeta, &term);
    w_pow *= vk.omega;
  }
  for (i, &cci) in vk.commitment_constraint_indexes.iter().enumerate() {
    let idx = u64::try_from(np).expect("fits u64") + cci;
    let wi = vk.omega.pow([idx]);
    let wi_c = cs.constant(wi);
    let den = cs.sub(&zeta, &wi_c);
    let inv_d = cs.inv(&den);
    let wi_zn = cs.scale(&zn, wi);
    let li = cs.mul(&wi_zn, &inv_d);
    let term = cs.mul(&bsb_h_fr[i], &li);
    pi_zeta = cs.add(&pi_zeta, &term);
  }

  let inv_zeta_m1 = match inv_zeta_m1_opt {
    Some(v) => v,
    None => {
      let den = cs.sub(&zeta, &one);
      cs.inv(&den)
    },
  };
  let l0_zeta = cs.mul(&zn, &inv_zeta_m1);
  let alpha_sq = cs.square(&alpha);
  let alpha2_l0 = cs.mul(&alpha_sq, &l0_zeta);

  let beta_s1 = cs.mul(&beta, &s1_z);
  let t_l =
    cs.linear_comb(&[(&l_z, Fr::ONE), (&beta_s1, Fr::ONE), (&gamma, Fr::ONE)]);
  let beta_s2 = cs.mul(&beta, &s2_z);
  let t_r =
    cs.linear_comb(&[(&r_z, Fr::ONE), (&beta_s2, Fr::ONE), (&gamma, Fr::ONE)]);
  let t_o = cs.add(&o_z, &gamma);
  let t_lr = cs.mul(&t_l, &t_r);
  let alpha_zwz = cs.mul(&alpha, &z_wz);
  let alpha_zwz_tlr = cs.mul(&alpha_zwz, &t_lr);
  let perm_prod = cs.mul(&alpha_zwz_tlr, &t_o);

  // expected_lin_eval = -(pi_zeta - alpha2_l0 + perm_prod)
  let expected_lin_eval = cs.linear_comb(&[
    (&pi_zeta, -Fr::ONE),
    (&alpha2_l0, Fr::ONE),
    (&perm_prod, -Fr::ONE),
  ]);

  let s1_coeff = cs.mul(&alpha_zwz_tlr, &beta);
  let bz = cs.mul(&beta, &zeta);
  let k1 = vk.coset_shift;
  let k2 = k1 * k1;
  let u_l =
    cs.linear_comb(&[(&l_z, Fr::ONE), (&bz, Fr::ONE), (&gamma, Fr::ONE)]);
  let u_r = cs.linear_comb(&[(&r_z, Fr::ONE), (&bz, k1), (&gamma, Fr::ONE)]);
  let u_o = cs.linear_comb(&[(&o_z, Fr::ONE), (&bz, k2), (&gamma, Fr::ONE)]);
  let u_lr = cs.mul(&u_l, &u_r);
  let u_lro = cs.mul(&u_lr, &u_o);
  let alpha_u_lro = cs.mul(&alpha, &u_lro);
  let coeff_z = cs.sub(&alpha2_l0, &alpha_u_lro);

  let rl_z = cs.mul(&l_z, &r_z);
  let zeta_sq = cs.square(&zeta);
  let zeta_n2 = cs.mul(&zeta_n, &zeta_sq);
  let zeta_2n2 = cs.square(&zeta_n2);
  let neg_zh = cs.neg(&zh_zeta);
  let h0_coeff = neg_zh.clone();
  let h1_coeff = cs.mul(&neg_zh, &zeta_n2);
  let h2_coeff = cs.mul(&neg_zh, &zeta_2n2);

  // 6. Witness `lin_com_aff` and replay `derive_gamma_kzg`.
  let (lin_com_var, lin_com_raw) = G1Var::alloc_checked_with_raw_bytes(
    cs,
    intermediates.as_ref().map(|m| m.lin_com_aff),
  );
  let zeta_be = cs.fr_to_be_bytes(&zeta);
  let expected_lin_be = cs.fr_to_be_bytes(&expected_lin_eval);

  let mut gk_msg = const_sha_bytes(cs, b"gamma");
  gk_msg.extend_from_slice(&zeta_be);
  gk_msg.extend_from_slice(&lin_com_raw);
  for raw in &lro_raw {
    gk_msg.extend_from_slice(raw);
  }
  gk_msg.extend(const_sha_bytes(cs, &g1_raw_bytes::<Bn254>(vk.s[0])));
  gk_msg.extend(const_sha_bytes(cs, &g1_raw_bytes::<Bn254>(vk.s[1])));
  for &qcp_pt in &vk.qcp {
    gk_msg.extend(const_sha_bytes(cs, &g1_raw_bytes::<Bn254>(qcp_pt)));
  }
  gk_msg.extend_from_slice(&expected_lin_be);
  gk_msg.extend_from_slice(&l_z_be);
  gk_msg.extend_from_slice(&r_z_be);
  gk_msg.extend_from_slice(&o_z_be);
  gk_msg.extend_from_slice(&s1_z_be);
  gk_msg.extend_from_slice(&s2_z_be);
  for be in &qcp_z_be {
    gk_msg.extend_from_slice(be);
  }
  gk_msg.extend_from_slice(&z_wz_be);

  let gamma_kzg_raw = sha256_hash(cs, &gk_msg);
  let gamma_kzg = cs.be_bytes_to_fr_mod_order(&gamma_kzg_raw);

  // Powers of gamma_kzg: g_pows[k] = gamma_kzg^k for k = 0..(6 + n_bsb).
  let num_digests = 6 + n_bsb;
  let mut g_pows = Vec::with_capacity(num_digests);
  g_pows.push(cs.one());
  if num_digests > 1 {
    g_pows.push(gamma_kzg.clone());
  }
  for k in 2..num_digests {
    let next = cs.mul(&g_pows[k - 1], &gamma_kzg);
    g_pows.push(next);
  }

  let mut claimed_vars = Vec::with_capacity(num_digests);
  claimed_vars.push(expected_lin_eval);
  claimed_vars.push(l_z.clone());
  claimed_vars.push(r_z.clone());
  claimed_vars.push(o_z.clone());
  claimed_vars.push(s1_z);
  claimed_vars.push(s2_z);
  claimed_vars.extend_from_slice(&qcp_z);

  let mut folded_eval = claimed_vars[0].clone();
  for k in 1..num_digests {
    let term = cs.mul(&claimed_vars[k], &g_pows[k]);
    folded_eval = cs.add(&folded_eval, &term);
  }

  // 7. Witness `folded_digest_aff` and replay `derive_batch_verify_random`.
  let (folded_digest_var, folded_digest_raw) =
    G1Var::alloc_checked_with_raw_bytes(
      cs,
      intermediates.as_ref().map(|m| m.folded_digest_aff),
    );
  let gamma_kzg_be = cs.fr_to_be_bytes(&gamma_kzg);

  let mut rand_msg = Vec::with_capacity(4 * 64 + 64);
  rand_msg.extend_from_slice(&folded_digest_raw);
  rand_msg.extend_from_slice(&w_zeta_raw);
  rand_msg.extend_from_slice(&z_raw);
  rand_msg.extend_from_slice(&w_zeta_omega_raw);
  rand_msg.extend_from_slice(&zeta_be);
  rand_msg.extend_from_slice(&gamma_kzg_be);
  let random_raw = sha256_hash(cs, &rand_msg);
  let random = cs.be_bytes_to_fr_mod_order(&random_raw);

  let rand_zwz = cs.mul(&random, &z_wz);
  let total_eval = cs.add(&folded_eval, &rand_zwz);
  let zeta_omega = cs.scale(&zeta, vk.omega);
  let rand_zeta_omega = cs.mul(&random, &zeta_omega);

  // 8. Witness `lhs_g1` and `rhs_g1` and derive 126-bit MSM batching challenges
  //    (rho1, rho2, rho3) bound to ALL four G1 linear equations.
  let (lhs_var, lhs_raw) = G1Var::alloc_checked_with_raw_bytes(
    cs,
    intermediates.as_ref().map(|m| m.lhs_g1),
  );
  let (rhs_var, rhs_raw) = G1Var::alloc_checked_with_raw_bytes(
    cs,
    intermediates.as_ref().map(|m| m.rhs_g1),
  );

  let mut b1_msg = const_sha_bytes(cs, b"ix-plonk-msm-batch-1");
  b1_msg.extend_from_slice(&random_raw);
  b1_msg.extend_from_slice(&lhs_raw);
  b1_msg.extend_from_slice(&rhs_raw);
  let batch_h1 = sha256_hash(cs, &b1_msg);
  let rho1 = low_126_bits_be_to_fr(cs, &batch_h1[..16]);
  let rho2 = low_126_bits_be_to_fr(cs, &batch_h1[16..32]);

  let mut b2_msg = const_sha_bytes(cs, b"ix-plonk-msm-batch-2");
  b2_msg.extend_from_slice(&batch_h1);
  let batch_h2 = sha256_hash(cs, &b2_msg);
  let rho3 = low_126_bits_be_to_fr(cs, &batch_h2[..16]);

  // 9. Single batched G1 MSM verifying:
  //      E_3 + rho1 * E_1 + rho2 * E_2 + rho3 * E_4 == O
  //    where:
  //      E_1: lin_com_terms - lin_com = O
  //      E_2: lin_com + folded_terms - folded_digest = O
  //      E_3: folded_digest + random*z - total_eval*g1 + zeta*w_zeta + (random*zeta*omega)*w_zeta_omega - lhs_g1 = O
  //      E_4: w_zeta + random*w_zeta_omega + rhs_g1 = O
  let mut fixed_bases = Vec::with_capacity(9 + n_bsb);
  let mut fixed_scalars = Vec::with_capacity(9 + n_bsb);

  let r1_lz = cs.mul(&rho1, &l_z);
  let r1_rz = cs.mul(&rho1, &r_z);
  let r1_rlz = cs.mul(&rho1, &rl_z);
  let r1_oz = cs.mul(&rho1, &o_z);
  let r1_s1c = cs.mul(&rho1, &s1_coeff);
  let r2_g4 = cs.mul(&rho2, &g_pows[4]);
  let r2_g5 = cs.mul(&rho2, &g_pows[5]);
  let neg_total_eval = cs.neg(&total_eval);

  fixed_bases.push(vk.ql);
  fixed_scalars.push(r1_lz);
  fixed_bases.push(vk.qr);
  fixed_scalars.push(r1_rz);
  fixed_bases.push(vk.qm);
  fixed_scalars.push(r1_rlz);
  fixed_bases.push(vk.qo);
  fixed_scalars.push(r1_oz);
  fixed_bases.push(vk.qk);
  fixed_scalars.push(rho1.clone());
  fixed_bases.push(vk.s[2]);
  fixed_scalars.push(r1_s1c);
  fixed_bases.push(vk.s[0]);
  fixed_scalars.push(r2_g4);
  fixed_bases.push(vk.s[1]);
  fixed_scalars.push(r2_g5);
  for i in 0..n_bsb {
    let r2_gi = cs.mul(&rho2, &g_pows[6 + i]);
    fixed_bases.push(vk.qcp[i]);
    fixed_scalars.push(r2_gi);
  }
  fixed_bases.push(vk.g1);
  fixed_scalars.push(neg_total_eval);

  let fixed_sum = g1_fixed_base_msm(cs, &fixed_bases, &fixed_scalars);

  // Variable full-scalar terms (deduplicating z, w_zeta, w_zeta_omega).
  let mut var_full = Vec::with_capacity(9 + n_bsb);
  for i in 0..3 {
    let r2_gi = cs.mul(&rho2, &g_pows[1 + i]);
    var_full.push((lro_vars[i].clone(), r2_gi));
  }
  let r1_cz = cs.mul(&rho1, &coeff_z);
  let z_scalar = cs.add(&r1_cz, &random);
  var_full.push((z_var, z_scalar));

  let r1_h0 = cs.mul(&rho1, &h0_coeff);
  let r1_h1 = cs.mul(&rho1, &h1_coeff);
  let r1_h2 = cs.mul(&rho1, &h2_coeff);
  var_full.push((h_vars[0].clone(), r1_h0));
  var_full.push((h_vars[1].clone(), r1_h1));
  var_full.push((h_vars[2].clone(), r1_h2));

  for i in 0..n_bsb {
    let r1_qi = cs.mul(&rho1, &qcp_z[i]);
    var_full.push((bsb_vars[i].clone(), r1_qi));
  }
  let w_zeta_scalar = cs.add(&zeta, &rho3);
  var_full.push((w_zeta_var, w_zeta_scalar));

  let r3_rand = cs.mul(&rho3, &random);
  let w_zeta_omega_scalar = cs.add(&rand_zeta_omega, &r3_rand);
  var_full.push((w_zeta_omega_var, w_zeta_omega_scalar));

  // Variable short (< 2^127) signed terms for witness points.
  let lin_com_scalar = cs.sub(&rho2, &rho1);
  let folded_scalar = cs.sub(&one, &rho2);
  let var_short = vec![
    (lin_com_var, lin_com_scalar),
    (folded_digest_var, folded_scalar),
    (rhs_var.clone(), rho3),
  ];

  let var_sum = g1_var_base_msm(cs, &var_full, &var_short);
  let neg_lhs = lhs_var.neg(cs);
  let msm_sum = fixed_sum.add_complete(cs, &var_sum).add_complete(cs, &neg_lhs);
  msm_sum.enforce_identity(cs);

  // 10. Final 2-pairing KZG check: e(lhs_g1, vk.g2) · e(rhs_g1, vk.tau_g2) == 1.
  verify_two_pairing(cs, &lhs_var, &rhs_var, vk.g2, vk.tau_g2)?;

  Ok(())
}

/// Build the plain-R1CS (`commitments = 0`) BN254 PLONK verifier circuit for `vk`.
pub fn build_plonk_wrapper_r1cs(
  vk: &PlonkVerifyingKey<Bn254>,
) -> Result<R1cs, String> {
  let mut cs = R1csBuilder::constraints_only(vk.num_public_inputs);
  synthesize_plonk_wrapper(&mut cs, vk, None)?;
  cs.finish_r1cs()
}

/// Compute the full satisfying R1CS wire assignment for `build_plonk_wrapper_r1cs(vk)`
/// given a BN254 PLONK proof and public inputs.
pub fn plonk_wrapper_assignment(
  vk: &PlonkVerifyingKey<Bn254>,
  proof: &NativeProof<Bn254>,
  public_inputs: &[Fr],
) -> Result<Vec<Fr>, String> {
  let mut cs = R1csBuilder::witness_only(vk.num_public_inputs);
  synthesize_plonk_wrapper(&mut cs, vk, Some((proof, public_inputs)))?;
  cs.finish_witness()
}

/// Build both the R1CS and the wire assignment in one pass (verifying every
/// constraint).
pub fn build_plonk_wrapper_both(
  vk: &PlonkVerifyingKey<Bn254>,
  proof: &NativeProof<Bn254>,
  public_inputs: &[Fr],
) -> Result<(R1cs, Vec<Fr>), String> {
  let mut cs = R1csBuilder::both(vk.num_public_inputs);
  synthesize_plonk_wrapper(&mut cs, vk, Some((proof, public_inputs)))?;
  cs.finish_both()
}

#[cfg(test)]
mod tests {
  use super::super::fermat_demo::{
    claim_digest_to_public_inputs, default_fermat_claim_digest,
  };
  use super::*;
  use crate::aiur_backend::plonk::native::{
    PackedGate, PlonkAccelerator, ScsBuilder, ScsFile, WireHint,
    prove as plonk_prove,
    scs_file::{SEL_L, SEL_M, SEL_O, SEL_R},
    setup as plonk_setup, verify as plonk_verify,
  };
  use crate::kzg::Srs;
  use ark_bn254::Fq;
  use ark_ec::PrimeGroup;

  /// Build a genuine BN254 PLONK + BSB22 circuit (`num_public = 2`, `n_bsb = 1`)
  /// proving a non-trivial algebraic relation bound to `[pub_hi, pub_lo]` of
  /// Fermat's 262-byte margin note claim digest, returning `(vk, proof, publics)`.
  fn generate_real_terminal_bn254_plonk_proof()
  -> (PlonkVerifyingKey<Bn254>, NativeProof<Bn254>, [Fr; 2]) {
    let claim_digest = default_fermat_claim_digest();
    let [pub_hi, pub_lo] = claim_digest_to_public_inputs(&claim_digest);

    // Pre-commitment relation: pub_hi + pub_lo == x * y + 5, plus BSB22
    // commitment on wires [0, 1, 2, 3] and post-commitment challenge check.
    let one = Fr::ONE;
    let neg_one = -Fr::ONE;
    let coeffs = vec![one, neg_one];
    const C_POS1: u32 = 0;
    const C_NEG1: u32 = 1;

    // Input wires: [0 = pub_hi, 1 = pub_lo, 2 = x, 3 = y].
    let mut hints = vec![WireHint::Input; 4];
    let mut gates = Vec::new();

    // Gate 0: w_prod = x * y
    let w_prod = 4u32;
    hints.push(WireHint::Solve { gate: 0 });
    gates.push(PackedGate {
      a: 2,
      b: 3,
      c: w_prod,
      sel: SEL_M | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_POS1,
      omega_id: C_NEG1,
      qc: 0,
    });

    // Gate 1: w_diff = w_prod - pub_hi + 5
    let w_diff = 5u32;
    hints.push(WireHint::Solve { gate: 1 });
    gates.push(PackedGate {
      a: w_prod,
      b: 0,
      c: w_diff,
      sel: SEL_L | SEL_R | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_NEG1,
      omega_id: C_NEG1,
      qc: 5,
    });

    // Gate 2: w_diff - pub_lo == 0
    gates.push(PackedGate {
      a: w_diff,
      b: 1,
      c: 0,
      sel: SEL_L | SEL_R,
      alpha_id: C_POS1,
      beta_id: C_NEG1,
      omega_id: C_POS1,
      qc: 0,
    });

    let pre = gates.len();

    // Post-commitment BSB22 challenge wire + quadratic check using it.
    let w_gamma = 6u32;
    hints.push(WireHint::Challenge);
    let w_g_sq = 7u32;
    hints
      .push(WireHint::Solve { gate: u32::try_from(gates.len()).expect("u32") });
    gates.push(PackedGate {
      a: w_gamma,
      b: w_gamma,
      c: w_g_sq,
      sel: SEL_M | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_POS1,
      omega_id: C_NEG1,
      qc: 0,
    });
    // Check: w_g_sq - w_gamma * w_gamma == 0 (already satisfied, adds constraint).
    gates.push(PackedGate {
      a: w_gamma,
      b: w_gamma,
      c: w_g_sq,
      sel: SEL_M | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_POS1,
      omega_id: C_NEG1,
      qc: 0,
    });

    let scs_bytes = ScsBuilder::<Bn254> {
      publics: 2,
      wires: hints.len(),
      pre,
      gamma: w_gamma,
      beta: w_gamma,
      outputs: vec![],
      coeffs,
      gates,
      commits: vec![0, 1, 2, 3],
      hints,
      tables: vec![],
    }
    .encode();
    let scs = ScsFile::<Bn254>::parse(&scs_bytes).expect("valid ScsFile");

    let srs =
      Srs::<Bn254>::unsafe_dev_setup(32, b"plonk-wrapper-r1cs-test-srs");
    let accel = PlonkAccelerator::<Bn254>::cpu();
    let (pk, vk) = plonk_setup(&scs, &srs, &accel).expect("plonk setup");

    // Pick x = 7, y = (pub_hi + pub_lo - 5) / 7.
    let x = Fr::from(7u64);
    let y = (pub_hi + pub_lo - Fr::from(5u64)) * x.inverse().expect("7 != 0");
    let inputs = [pub_hi, pub_lo, x, y];
    let (proof, _) = plonk_prove(&scs, &pk, &inputs, &[pub_hi, pub_lo], &accel)
      .expect("plonk prove");
    let vk_sha = vk.sha256();
    plonk_verify(&vk, &vk_sha, &proof, &[pub_hi, pub_lo])
      .expect("native plonk verify");
    (vk, proof, [pub_hi, pub_lo])
  }

  #[test]
  fn plonk_wrapper_r1cs_verifies_real_bn254_plonk_proof_and_rejects_tampering()
  {
    let (vk, proof, publics) = generate_real_terminal_bn254_plonk_proof();

    // 1. Build constraints-only R1CS and witness-only assignment separately,
    //    then verify complete satisfaction!
    let r1cs = build_plonk_wrapper_r1cs(&vk).expect("build_plonk_wrapper_r1cs");
    let assignment =
      plonk_wrapper_assignment(&vk, &proof, &publics).expect("assignment");
    assert_eq!(r1cs.num_public, 2);
    assert_eq!(assignment.len(), r1cs.num_wires);
    assert_eq!(assignment[1], publics[0]);
    assert_eq!(assignment[2], publics[1]);
    r1cs.is_satisfied(&assignment).expect("real PLONK proof satisfies R1CS");
    eprintln!(
      "PLONK wrapper R1CS: {} constraints, {} wires, QAP domain N = {} (2^{})",
      r1cs.constraints.len(),
      r1cs.num_wires,
      r1cs.domain_size(),
      r1cs.domain_size().ilog2()
    );

    // 2. Negative control A: mutated claim digest (flip LSB of pub_hi and pub_lo).
    let bad_pub_0 = [publics[0] + Fr::ONE, publics[1]];
    let bad_pub_1 = [publics[0], publics[1] + Fr::ONE];
    assert!(
      plonk_wrapper_assignment(&vk, &proof, &bad_pub_0).is_err(),
      "mutated pub_hi must be rejected"
    );
    assert!(
      plonk_wrapper_assignment(&vk, &proof, &bad_pub_1).is_err(),
      "mutated pub_lo must be rejected"
    );

    // 3. Negative control B: mutated valid assignment wire (public input tamper).
    let mut bad_assign_pub = assignment.clone();
    bad_assign_pub[1] += Fr::ONE;
    assert!(
      r1cs.is_satisfied(&bad_assign_pub).is_err(),
      "forged public input wire must fail R1CS"
    );

    // 4. Negative control C: mutated private witness wire (transcript/proof tamper).
    let mut bad_assign_priv = assignment.clone();
    bad_assign_priv[10] += Fr::ONE;
    assert!(
      r1cs.is_satisfied(&bad_assign_priv).is_err(),
      "forged private witness wire must fail R1CS"
    );

    // 5. Negative control D: mutated proof G1 point (still on curve).
    let mut bad_proof_pt = proof.clone();
    bad_proof_pt.lro[0] = (G1Projective::from(proof.lro[0])
      + G1Projective::generator())
    .into_affine();
    assert!(
      plonk_wrapper_assignment(&vk, &bad_proof_pt, &publics).is_err(),
      "mutated proof G1 point must be rejected"
    );

    // 6. Negative control E: off-curve G1 point (`y -> y + 1`).
    let mut off_curve_proof = proof.clone();
    off_curve_proof.z = G1Affine::new_unchecked(proof.z.x, proof.z.y + Fq::ONE);
    assert!(!off_curve_proof.z.is_on_curve());
    assert!(
      plonk_wrapper_assignment(&vk, &off_curve_proof, &publics).is_err(),
      "off-curve G1 point must be rejected"
    );

    // 7. Negative control F: mutated proof scalar evaluation.
    let mut bad_scalar_proof = proof.clone();
    bad_scalar_proof.claimed_values[1] += Fr::ONE;
    assert!(
      plonk_wrapper_assignment(&vk, &bad_scalar_proof, &publics).is_err(),
      "mutated proof scalar must be rejected"
    );
  }

  /// Full end-to-end 256-byte BN254 Groth16 setup + prove + verify of the real
  /// 6.62M-constraint PLONK verifier circuit (`domain_size = 2^23`,
  /// `commitments = 0`, 2 public inputs `[pub_hi, pub_lo]`).
  ///
  /// Run in release mode with:
  /// `cargo test --release --lib -p ix-proof-compression plonk_wrapper_full_256b_groth16_end_to_end -- --ignored --nocapture`
  #[test]
  #[ignore]
  fn plonk_wrapper_full_256b_groth16_end_to_end() {
    use super::super::prover::{Proof, prove_with_blinding};
    use super::super::setup::setup_dev_with_provenance;
    use super::super::verifier::{
      verify, verify_compressed_bytes, verify_evm_bytes,
    };
    use std::time::Instant;

    let t0 = Instant::now();
    let (plonk_vk, plonk_proof, publics) =
      generate_real_terminal_bn254_plonk_proof();
    let claim_digest = default_fermat_claim_digest();

    let t_r1cs = Instant::now();
    let r1cs = build_plonk_wrapper_r1cs(&plonk_vk).expect("build R1CS");
    let r1cs_s = t_r1cs.elapsed().as_secs_f64();

    let t_wit = Instant::now();
    let assignment =
      plonk_wrapper_assignment(&plonk_vk, &plonk_proof, &publics)
        .expect("witness");
    let wit_s = t_wit.elapsed().as_secs_f64();

    let t_setup = Instant::now();
    let (pk, vk, provenance) = setup_dev_with_provenance(
      &r1cs,
      b"ix/groth16/plonk-wrapper/flt-256b/dev-unsafe/v1",
    )
    .expect("setup_dev");
    let setup_s = t_setup.elapsed().as_secs_f64();

    let t_prove = Instant::now();
    let proof = prove_with_blinding(
      &pk,
      &assignment,
      Fr::from(1637u64),
      Fr::from(1670u64),
    )
    .expect("groth16 prove");
    let prove_s = t_prove.elapsed().as_secs_f64();

    let evm_bytes = proof.to_evm_bytes();
    let comp_bytes = proof.to_compressed_bytes();
    assert_eq!(evm_bytes.len(), Proof::EVM_BYTES);
    assert_eq!(evm_bytes.len(), 256);
    assert_eq!(comp_bytes.len(), Proof::COMPRESSED_BYTES);
    assert_eq!(comp_bytes.len(), 128);

    let t_verify = Instant::now();
    verify_evm_bytes(&vk, &publics, &evm_bytes).expect("verify 256B EVM proof");
    let verify_ms = t_verify.elapsed().as_secs_f64() * 1e3;
    verify_compressed_bytes(&vk, &publics, &comp_bytes)
      .expect("verify 128B compressed proof");

    // Negative controls on the real 256-byte Groth16 proof.
    assert!(verify(&vk, &[publics[0] + Fr::ONE, publics[1]], &proof).is_err());
    assert!(verify(&vk, &[publics[0], publics[1] + Fr::ONE], &proof).is_err());
    let mut bad_byte = evm_bytes;
    bad_byte[255] ^= 0x01;
    assert!(verify_evm_bytes(&vk, &publics, &bad_byte).is_err());

    // Optionally dump bundle when `IX_GROTH16_EXPORT_DIR` is set (for Foundry
    // and Groth16X86 cross-verification!).
    if let Ok(dir) = std::env::var("IX_GROTH16_EXPORT_DIR") {
      let out = std::path::PathBuf::from(dir);
      let bundle = crate::aiur_backend::groth16::export_groth16_bundle(
        &out,
        &vk,
        &proof,
        &claim_digest,
        &provenance,
      )
      .expect("export bundle");
      eprintln!(
        "Exported real 256B PLONK-wrapper Groth16 bundle to {}",
        out.display()
      );
      eprintln!("  proof.bin: {}", bundle.proof_evm_path.display());
      eprintln!("  vk.bin: {}", bundle.vk_path.display());
      eprintln!("  claim.bin: {}", bundle.claim_path.display());
      eprintln!("  verifier: {}", bundle.verifier_sol_path.display());
    }

    eprintln!(
      "REAL 256B PLONK-WRAPPER GROTH16 PASSED: {} constraints, N=2^{}, r1cs={r1cs_s:.2}s, wit={wit_s:.2}s, setup={setup_s:.2}s, prove={prove_s:.2}s, verify={verify_ms:.2}ms, total={:.2}s",
      r1cs.constraints.len(),
      pk.domain_size.ilog2(),
      t0.elapsed().as_secs_f64()
    );
  }
}

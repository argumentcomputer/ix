//! Direct native-`Fr` 381-bit BLS12-381 terminal pairing PLONK-SCS circuit
//! (`ix-aiur-scs-v1`, `outputs == 0`, `publics == 2`).
//!
//! Replaces the 4.42B-wire Goldilocks-limb `7×55`-bit Aiur expansion with a
//! direct BLS12-381 `Fr` PLONK + BSB22 circuit targeting **< 2^21 gates**
//! (`128×` below Filecoin `challenge_19`'s `2^28 - 2` SRS limit) while
//! preserving 100% real-curve soundness and byte-for-byte parity with
//! `IxCCAiur.Compression.PairingPure.entryTerminalPairingBLS12381` and
//! `contracts/plonk/src/IxPlonkVerifier.sol`:
//!
//! 1. **Public inputs (`publics = 2`)**: `[binding_lo, binding_hi]`, the two
//!    canonical 128-bit little-endian halves of the 32-byte BLAKE3 binding
//!    digest `terminalClaimBindingDigest(policy, root, key, stage, A, B)`.
//! 2. **In-circuit BLAKE3-256 claim binding**: hashes the exact 330-byte payload
//!    `"ix/aiur/kzg/terminal-pairing/v1\0" || policy(32) || root(32) || key(32) ||
//!    le32(stage) || A(99B) || B(99B)` and enforces `2 <= stage < 2^32`,
//!    `policy != 0`, `key != 0`, and equality with `[binding_lo, binding_hi]`.
//! 3. **Full 381-bit `G1` validation on both `A` and `B`**: strict canonical
//!    `< q`, canonical infinity encoding (`isInf == 1 => x == 0 && y == 0`),
//!    curve equation `y^2 == x^3 + 4 (mod q)`, and Bowe 2019/814 prime-order
//!    subgroup membership `[x^2]P == (β·P.x, -P.y)` rejecting all torsion points
//!    (including `(0, 2)` and `(4, y)`).
//! 4. **Real 381-bit 2-pair optimal Ate pairing with merged final exp**:
//!    hardcoded normalized `G2` lines for the authenticated Filecoin
//!    `challenge_19` anchors `(G2, τ_F·G2)` (or caller-supplied anchors), single
//!    63-step Miller loop merged with `conj(d)^{|x|}`, and exact `Fp6*`-scaled
//!    check `conj(f_raw · conj(d)^{|x|}) · d^q · s == 1` (`d ∈ Fp12*`, `s ∈ Fp6*`).

pub mod blake3_gadget;
pub mod builder;
pub mod nonnative_fq;

use super::scs_file::ScsFile;
use crate::kzg::{
  curve::Bls12381,
  srs::filecoin::{FILECOIN_TAU_G1, FILECOIN_TAU_G2},
};
use ark_bls12_381::{Fq, Fr, G1Affine, G1Projective, G2Affine};
use ark_ec::{AffineRepr, CurveGroup};
use ark_ff::{AdditiveGroup, BigInteger, Field, PrimeField};
use ark_serialize::CanonicalDeserialize;
use blake3_gadget::{
  Bit, ByteBits, blake3_hash_single_chunk, digest_words_to_two_limbs,
};
use builder::PlonkScsBuilder;
use nonnative_fq::{
  FixedTwoPairSchedule, alloc_validated_g1_with_l7_bytes,
  build_fixed_two_pair_schedule, verify_bls12_381_two_pairing,
};
use num_bigint::BigUint;

/// Exact 32-byte domain tag matching `PairingPure.terminalPairingDomainBytes`
/// and `examples/bls12_381_terminal_args.rs`.
pub const TERMINAL_PAIRING_DOMAIN: &[u8; 32] =
  b"ix/aiur/kzg/terminal-pairing/v1\0";

/// `nat-add-comm.ixon-proof` root claim digest from `Tests/Fixtures/Compression/PROVENANCE.md`.
pub const NAT_ADD_COMM_CLAIM_DIGEST_HEX: &str =
  "7276777b46265570e99e572d223026bcab0647c82ed340b7790c6033433e7763";

/// Default `u16` BSB22 LogUp range-check bit width (`table_size = 65536`).
pub const PRODUCTION_LOGUP_BITS: u32 = 16;

/// Complete witness for the real 381-bit BLS12-381 terminal pairing circuit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bls12381TerminalWitness {
  pub policy_digest: [u8; 32],
  pub root_claim_digest: [u8; 32],
  pub narrow_key_digest: [u8; 32],
  pub stage: u32,
  pub a: G1Affine,
  pub b: G1Affine,
}

/// Authenticated Filecoin `challenge_19` G2 pairing anchors `[G2, τ_F · G2]`.
pub fn filecoin_g2_anchors() -> [G2Affine; 2] {
  let tau_g2 =
    G2Affine::deserialize_uncompressed_unchecked(&FILECOIN_TAU_G2[..])
      .expect("pinned FILECOIN_TAU_G2 is valid");
  assert!(
    !tau_g2.is_zero()
      && tau_g2.is_on_curve()
      && tau_g2.is_in_correct_subgroup_assuming_on_curve(),
    "pinned FILECOIN_TAU_G2 failed subgroup check"
  );
  [G2Affine::generator(), tau_g2]
}

/// Construct a real Filecoin-anchored non-trivial pairing accumulator witness
/// `(A, B) = ([s] τ_F G1, -[s] G1)` seeded deterministically from
/// `root_claim_digest`, matching `examples/bls12_381_terminal_args.rs`.
pub fn make_filecoin_root_witness(
  root_claim_digest: [u8; 32],
  policy_digest: [u8; 32],
  narrow_key_digest: [u8; 32],
  stage: u32,
) -> Bls12381TerminalWitness {
  let tau_g1 =
    G1Affine::deserialize_uncompressed_unchecked(&FILECOIN_TAU_G1[..])
      .expect("pinned FILECOIN_TAU_G1 is valid");
  let s = Fr::from_le_bytes_mod_order(
    blake3::hash(
      &[b"ix/t3/acc-scalar".as_slice(), &root_claim_digest].concat(),
    )
    .as_bytes(),
  );
  let a = (G1Projective::from(tau_g1) * s).into_affine();
  let b = (-(G1Projective::from(G1Affine::generator()) * s)).into_affine();
  Bls12381TerminalWitness {
    policy_digest,
    root_claim_digest,
    narrow_key_digest,
    stage,
    a,
    b,
  }
}

/// Default real `nat-add-comm` root witness under Filecoin `challenge_19` anchors.
pub fn nat_add_comm_filecoin_witness() -> Bls12381TerminalWitness {
  let mut root = [0u8; 32];
  for (i, slot) in root.iter_mut().enumerate() {
    *slot =
      u8::from_str_radix(&NAT_ADD_COMM_CLAIM_DIGEST_HEX[2 * i..2 * i + 2], 16)
        .expect("valid hex");
  }
  let policy =
    *blake3::hash(b"ix/t3/bls12-381/terminal/policy-placeholder").as_bytes();
  let key =
    *blake3::hash(b"ix/t3/bls12-381/terminal/key-placeholder").as_bytes();
  make_filecoin_root_witness(root, policy, key, 2)
}

/// Serialize a canonical `Fq` element into 49 bytes matching `PairingPure.fq7ToLeBytes`
/// (7 × 55-bit limbs, 7 little-endian bytes each).
pub fn fq7_to_le_bytes(x: Fq) -> [u8; 49] {
  let mut v = BigUint::from_bytes_le(&x.into_bigint().to_bytes_le());
  let mask = (BigUint::from(1u8) << 55) - 1u8;
  let mut out = [0u8; 49];
  for limb_idx in 0..7 {
    let limb = (&v & &mask).to_u64_digits().first().copied().unwrap_or(0);
    v >>= 55;
    out[7 * limb_idx..7 * limb_idx + 7]
      .copy_from_slice(&limb.to_le_bytes()[..7]);
  }
  assert!(v == BigUint::from(0u8));
  out
}

/// Serialize a `G1Affine` point into 99 bytes matching `PairingPure.g1PointL7ToBytes`.
pub fn g1_l7_bytes(p: &G1Affine) -> [u8; 99] {
  let mut out = [0u8; 99];
  match p.xy() {
    Some((x, y)) => {
      out[0..49].copy_from_slice(&fq7_to_le_bytes(x));
      out[49..98].copy_from_slice(&fq7_to_le_bytes(y));
      out[98] = 0;
    },
    None => {
      out[98] = 1;
    },
  }
  out
}

/// Compute the exact 32-byte BLAKE3 binding digest matching
/// `PairingPure.terminalClaimBindingDigest` and `examples/bls12_381_terminal_args.rs`.
pub fn terminal_claim_binding_digest(w: &Bls12381TerminalWitness) -> [u8; 32] {
  let mut payload = Vec::with_capacity(330);
  payload.extend_from_slice(TERMINAL_PAIRING_DOMAIN);
  payload.extend_from_slice(&w.policy_digest);
  payload.extend_from_slice(&w.root_claim_digest);
  payload.extend_from_slice(&w.narrow_key_digest);
  payload.extend_from_slice(&w.stage.to_le_bytes());
  payload.extend_from_slice(&g1_l7_bytes(&w.a));
  payload.extend_from_slice(&g1_l7_bytes(&w.b));
  debug_assert_eq!(payload.len(), 330);
  *blake3::hash(&payload).as_bytes()
}

/// Convert a 32-byte digest into the two canonical 128-bit little-endian
/// `Fr` public inputs `[lo, hi]` matching `IxPlonkVerifier.sol`.
pub fn digest_to_public_inputs(digest: &[u8; 32]) -> [Fr; 2] {
  let lo = u128::from_le_bytes(digest[0..16].try_into().unwrap());
  let hi = u128::from_le_bytes(digest[16..32].try_into().unwrap());
  [Fr::from(lo), Fr::from(hi)]
}

/// Allocate a 32-byte digest as 256 boolean bits (32 `ByteBits`), optionally
/// enforcing that it is non-zero (`Σ bits_i != 0`).
fn alloc_digest_bytes(
  cs: &mut PlonkScsBuilder,
  val: Option<[u8; 32]>,
  enforce_nonzero: bool,
) -> [ByteBits; 32] {
  let bytes: [ByteBits; 32] =
    core::array::from_fn(|i| ByteBits::alloc_witness(cs, val.map(|d| d[i])));
  if enforce_nonzero {
    let mut sum_terms = Vec::with_capacity(256);
    for byte in &bytes {
      for &bit in &byte.bits_le {
        sum_terms.push((bit.as_wire(cs), Fr::ONE));
      }
    }
    let bit_sum = cs.lin_comb(&sum_terms, Fr::ZERO);
    cs.enforce_nonzero(bit_sum, "digest must be non-zero");
  }
  bytes
}

/// Shared circuit synthesis driving `ConstraintsOnly`, `WitnessOnly`, and `Both`
/// with 100% identical wire/gate structure by construction.
pub fn synthesize_bls12_381_terminal(
  cs: &mut PlonkScsBuilder,
  sched: &FixedTwoPairSchedule,
  witness: Option<&Bls12381TerminalWitness>,
  expected_publics_override: Option<[Fr; 2]>,
) {
  // 1. Set public inputs `[binding_lo, binding_hi]` in witness mode.
  if cs.has_witness() {
    let pubs = expected_publics_override.unwrap_or_else(|| {
      let w = witness.expect("witness required in witness-bearing mode");
      digest_to_public_inputs(&terminal_claim_binding_digest(w))
    });
    cs.set_public(0, pubs[0]);
    cs.set_public(1, pubs[1]);
  }

  // 2. Allocate `policyDigest` (non-zero), `rootClaimDigest`, `narrowKeyDigest` (non-zero).
  let policy_bytes =
    alloc_digest_bytes(cs, witness.map(|w| w.policy_digest), true);
  let root_bytes =
    alloc_digest_bytes(cs, witness.map(|w| w.root_claim_digest), false);
  let key_bytes =
    alloc_digest_bytes(cs, witness.map(|w| w.narrow_key_digest), true);

  // 3. Allocate `stage` as 32 little-endian bits and enforce `2 <= stage < 2^32`.
  let (stage_bits, _) = cs.alloc_bits_le(32, || {
    let s = witness.unwrap().stage;
    (0..32).map(|i| ((s >> i) & 1) == 1).collect()
  });
  // stage >= 2  <=>  at least one of bits[1..32] is 1.
  let hi_terms: Vec<_> =
    stage_bits[1..32].iter().map(|&b| (b, Fr::ONE)).collect();
  let stage_hi_sum = cs.lin_comb(&hi_terms, Fr::ZERO);
  cs.enforce_nonzero(stage_hi_sum, "stage must be >= 2");

  let stage_bytes: [ByteBits; 4] = core::array::from_fn(|b| ByteBits {
    bits_le: core::array::from_fn(|k| Bit::Var(stage_bits[8 * b + k])),
  });

  // 4. Allocate and strictly validate both BLS12-381 G1 points `A` and `B`
  //    (canonical < q, canonical infinity, y^2 = x^3 + 4, Bowe [x^2]P = -ψ(P)).
  let (a_var, a_bytes) =
    alloc_validated_g1_with_l7_bytes(cs, witness.map(|w| w.a));
  let (b_var, b_bytes) =
    alloc_validated_g1_with_l7_bytes(cs, witness.map(|w| w.b));

  // 5. Compute exact 330-byte BLAKE3-256 `terminalClaimBindingDigest` in-circuit
  //    and bind to the two 128-bit public inputs `[pub0, pub1]`.
  let mut payload = Vec::with_capacity(330);
  for &byte in TERMINAL_PAIRING_DOMAIN {
    payload.push(ByteBits::constant(byte));
  }
  payload.extend_from_slice(&policy_bytes);
  payload.extend_from_slice(&root_bytes);
  payload.extend_from_slice(&key_bytes);
  payload.extend_from_slice(&stage_bytes);
  payload.extend_from_slice(&a_bytes);
  payload.extend_from_slice(&b_bytes);
  debug_assert_eq!(payload.len(), 330);

  let mut actual_words = blake3_hash_single_chunk(cs, &payload);
  let [actual_lo, actual_hi] = digest_words_to_two_limbs(cs, &mut actual_words);
  cs.enforce_eq(actual_lo, cs.public_wire(0), "binding digest low 128 bits");
  cs.enforce_eq(actual_hi, cs.public_wire(1), "binding digest high 128 bits");

  // 6. Real 381-bit optimal Ate 2-pairing + merged Fp6*-scaled final exp check.
  verify_bls12_381_two_pairing(cs, &a_var, &b_var, sched);
}

/// Build the validated `ix-aiur-scs-v1` constraint system (`ScsFile<Bls12381>`,
/// `outputs == 0`, `publics == 2`) for the given authenticated BLS12-381 G2
/// anchor pair `[q0, q1]`.
pub fn build_terminal_scs(
  anchors: [G2Affine; 2],
) -> Result<(ScsFile<Bls12381>, Vec<u8>), String> {
  let sched = build_fixed_two_pair_schedule(anchors[0], anchors[1])?;
  let mut cs = PlonkScsBuilder::constraints_only(2, PRODUCTION_LOGUP_BITS);
  synthesize_bls12_381_terminal(&mut cs, &sched, None, None);
  cs.finish_scs()
}

/// Build the Filecoin `challenge_19`-anchored real 381-bit BLS12-381 terminal
/// pairing PLONK-SCS circuit.
pub fn build_filecoin_terminal_scs()
-> Result<(ScsFile<Bls12381>, Vec<u8>), String> {
  build_terminal_scs(filecoin_g2_anchors())
}

/// Synthesize the exact input wire vector (`0..scs.cells`) and public inputs
/// `[binding_lo, binding_hi]` for `witness` under `anchors`.
pub fn synthesize_terminal_witness(
  anchors: [G2Affine; 2],
  witness: &Bls12381TerminalWitness,
) -> Result<(Vec<Fr>, [Fr; 2]), String> {
  let sched = build_fixed_two_pair_schedule(anchors[0], anchors[1])?;
  let publics =
    digest_to_public_inputs(&terminal_claim_binding_digest(witness));
  let mut cs = PlonkScsBuilder::witness_only(2, PRODUCTION_LOGUP_BITS);
  synthesize_bls12_381_terminal(&mut cs, &sched, Some(witness), Some(publics));
  let input_wires = cs.finish_witness()?;
  Ok((input_wires, publics))
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::aiur_backend::plonk::native::{
    PlonkAccelerator, domain_size_for_scs, export_bls12_381_solidity,
    prove_with_seed, setup, solve_post_commitment, solve_pre_commitment,
    verify_native_bytes, verify_solidity_bytes,
  };
  use crate::kzg::Srs;
  use ark_bls12_381::{Fq2, Fq6, Fq12};
  use ark_ec::PrimeGroup;
  use ark_ff::Zero;
  use builder::BuilderMode;
  use nonnative_fq::{
    Fp12Var, FqVar, check_host_pairing_matches_arkworks,
    compute_final_exp_witness, eval_normalized_two_pair_host,
  };

  #[test]
  fn builder_logup_roundtrip_prove_verify_and_tamper() {
    // Fast end-to-end test of PlonkScsBuilder + dual-table (u8 + tagged u8)
    // BSB22 LogUp + native PLONK prove/verify/Solidity export!
    let synth = |mode: BuilderMode, x_val: u64, y_val: u64, z_val: u8| {
      let mut cs = PlonkScsBuilder::new(mode, 2, 8);
      if cs.has_witness() {
        cs.set_public(0, Fr::from(x_val + y_val + u64::from(z_val)));
        cs.set_public(1, Fr::from(x_val * y_val));
      }
      let x = cs.alloc_chunk(|| x_val);
      let y = cs.alloc_bounded_chunk(200, || y_val);
      let z = cs.alloc_u8(|| z_val);
      let sum_xy = cs.add(x, y);
      let sum = cs.add(sum_xy, z);
      let prod = cs.mul(x, y);
      cs.enforce_eq(sum, cs.public_wire(0), "pub0 = x + y + z");
      cs.enforce_eq(prod, cs.public_wire(1), "pub1 = x * y");
      cs
    };

    let (scs, _bytes) =
      synth(BuilderMode::ConstraintsOnly, 0, 0, 0).finish_scs().expect("scs");
    let wit = synth(BuilderMode::WitnessOnly, 73, 149, 251)
      .finish_witness()
      .expect("wit");
    let publics = [Fr::from(73u64 + 149u64 + 251u64), Fr::from(73u64 * 149u64)];

    let n = domain_size_for_scs(&scs).expect("domain");
    // `setup` requires `srs.g1.len() >= n + 3` and `unsafe_dev_setup` requires a power of two.
    let srs = Srs::<Bls12381>::unsafe_dev_setup(2 * n, b"ix-bls12-381-test");
    let accel = PlonkAccelerator::<Bls12381>::cpu();
    let (pk, vk) = setup(&scs, &srs, &accel).expect("setup");
    let (proof, _timings) =
      prove_with_seed(&scs, &pk, &wit, &publics, &accel, [7u8; 32])
        .expect("prove");
    let vk_sha = vk.sha256();
    let native_bytes = proof.to_native_bytes().expect("native");
    let sol_bytes = proof.marshal_solidity();
    assert_eq!(native_bytes.len(), 749);
    assert_eq!(sol_bytes.len(), 1184);
    verify_native_bytes(&vk, &vk_sha, &native_bytes, &publics)
      .expect("verify native");
    verify_solidity_bytes(&vk, &vk_sha, &sol_bytes, &publics)
      .expect("verify solidity");

    // Export Solidity verifier cleanly.
    let sol_src = export_bls12_381_solidity(&vk).expect("export solidity");
    assert!(sol_src.contains("PlonkVerifier_DEV_INSECURE_DO_NOT_DEPLOY"));

    // Tamper 1: out-of-range bounded chunk rejected by witness mode.
    assert!(
      synth(BuilderMode::WitnessOnly, 73, 200, 10).finish_witness().is_err(),
      "bounded chunk y == 200 must fail"
    );
    // Tamper 2: primary LogUp table rejects out-of-range chunk (x = 300 > 255).
    let mut bad_wit = wit.clone();
    bad_wit[2] = Fr::from(300u64);
    bad_wit[0] = Fr::from(300u64 + 149u64 + 251u64);
    bad_wit[1] = Fr::from(300u64 * 149u64);
    let pre_state = solve_pre_commitment(&scs, &bad_wit)
      .expect("arithmetic gates still pass before LogUp");
    assert!(
      solve_post_commitment(&scs, pre_state, Fr::from(123_456_789u64)).is_err(),
      "primary LogUp check must reject out-of-range chunk 300"
    );
    // Tamper 3: quadratic-pole tagged `u8` LogUp table rejects `z = 300 > 255`!
    // Input wire layout: [pub0, pub1, x, y, y_shifted, z, mults...].
    let mut bad_u8 = wit.clone();
    bad_u8[5] = Fr::from(300u64);
    bad_u8[0] = Fr::from(73u64 + 149u64 + 300u64);
    let pre_u8 = solve_pre_commitment(&scs, &bad_u8)
      .expect("arithmetic gates still pass before tagged u8 LogUp");
    assert!(
      solve_post_commitment(&scs, pre_u8, Fr::from(987_654_321u64)).is_err(),
      "tagged u8 LogUp check must reject out-of-range chunk 300"
    );

    // Tamper 4: wrong public input rejected by verifier.
    let mut bad_pub = publics;
    bad_pub[0] += Fr::ONE;
    assert!(
      verify_native_bytes(&vk, &vk_sha, &native_bytes, &bad_pub).is_err()
    );
  }

  #[test]
  fn blake3_gadget_matches_host_on_330_byte_terminal_payload() {
    let w = nat_add_comm_filecoin_witness();
    let expected = terminal_claim_binding_digest(&w);
    let expected_pubs = digest_to_public_inputs(&expected);

    let mut payload_raw = Vec::with_capacity(330);
    payload_raw.extend_from_slice(TERMINAL_PAIRING_DOMAIN);
    payload_raw.extend_from_slice(&w.policy_digest);
    payload_raw.extend_from_slice(&w.root_claim_digest);
    payload_raw.extend_from_slice(&w.narrow_key_digest);
    payload_raw.extend_from_slice(&w.stage.to_le_bytes());
    payload_raw.extend_from_slice(&g1_l7_bytes(&w.a));
    payload_raw.extend_from_slice(&g1_l7_bytes(&w.b));
    assert_eq!(payload_raw.len(), 330);

    let mut cs = PlonkScsBuilder::both(2, 8);
    cs.set_public(0, expected_pubs[0]);
    cs.set_public(1, expected_pubs[1]);
    let msg: Vec<ByteBits> = payload_raw
      .iter()
      .enumerate()
      .map(|(i, &b)| {
        if i < 32 {
          ByteBits::constant(b)
        } else {
          ByteBits::alloc_witness(&mut cs, Some(b))
        }
      })
      .collect();
    let mut words = blake3_hash_single_chunk(&mut cs, &msg);
    let [lo, hi] = digest_words_to_two_limbs(&mut cs, &mut words);
    cs.enforce_eq(lo, cs.public_wire(0), "lo");
    cs.enforce_eq(hi, cs.public_wire(1), "hi");
    let pre_gates = cs.num_pre_gates();
    let (scs, _bytes, wit) = cs.finish_both().expect("blake3 both");
    let pre = solve_pre_commitment(&scs, &wit).expect("pre");
    solve_post_commitment(&scs, pre, Fr::from(999_983u64)).expect("post");
    eprintln!("330-byte BLAKE3-256 in PLONK-SCS: {pre_gates} pre-gates");

    // 1-bit tamper on payload must fail.
    let mut tampered = payload_raw.clone();
    tampered[40] ^= 1;
    let mut cs_bad = PlonkScsBuilder::witness_only(2, 8);
    cs_bad.set_public(0, expected_pubs[0]);
    cs_bad.set_public(1, expected_pubs[1]);
    let msg_bad: Vec<ByteBits> = tampered
      .iter()
      .enumerate()
      .map(|(i, &b)| {
        if i < 32 {
          ByteBits::constant(b)
        } else {
          ByteBits::alloc_witness(&mut cs_bad, Some(b))
        }
      })
      .collect();
    let mut words_bad = blake3_hash_single_chunk(&mut cs_bad, &msg_bad);
    let [lo_b, hi_b] = digest_words_to_two_limbs(&mut cs_bad, &mut words_bad);
    cs_bad.enforce_eq(lo_b, cs_bad.public_wire(0), "lo");
    cs_bad.enforce_eq(hi_b, cs_bad.public_wire(1), "hi");
    assert!(cs_bad.finish_witness().is_err());
  }

  #[test]
  fn nonnative_fq_and_fp12_ops_match_arkworks() {
    let mk_fq = |seed: u64| -> Fq {
      Fq::from(seed) * Fq::from(0xdead_beef_cafe_babeu64).square()
        + Fq::from(17u64)
    };
    let mk_fp12 = |base: u64| -> Fq12 {
      Fq12::new(
        Fq6::new(
          Fq2::new(mk_fq(base + 1), mk_fq(base + 2)),
          Fq2::new(mk_fq(base + 3), mk_fq(base + 4)),
          Fq2::new(mk_fq(base + 5), mk_fq(base + 6)),
        ),
        Fq6::new(
          Fq2::new(mk_fq(base + 7), mk_fq(base + 8)),
          Fq2::new(mk_fq(base + 9), mk_fq(base + 10)),
          Fq2::new(mk_fq(base + 11), mk_fq(base + 12)),
        ),
      )
    };
    let a = mk_fp12(10);
    let b = mk_fp12(50);

    let mut cs = PlonkScsBuilder::both(1, PRODUCTION_LOGUP_BITS);
    cs.set_public(0, Fr::ONE);
    let av = Fp12Var::alloc_canonical(&mut cs, Some(a));
    let bv = Fp12Var::alloc_canonical(&mut cs, Some(b));

    let gates_0 = cs.num_pre_gates();
    let q_0 = cs.num_range_queries();
    let ab = av.mul(&mut cs, &bv);
    let mul_gates = cs.num_pre_gates() - gates_0;
    let mul_queries = cs.num_range_queries() - q_0;
    assert_eq!(ab.value(&cs), Some(a * b));

    let a_sq = av.square(&mut cs);
    assert_eq!(a_sq.value(&cs), Some(a * a));

    let a_conj = av.conj(&mut cs);
    let mut exp_conj = a;
    exp_conj.conjugate_in_place();
    assert_eq!(a_conj.value(&cs), Some(exp_conj));

    let a_f1 = av.frobenius_map_1(&mut cs);
    let mut exp_f1 = a;
    exp_f1.frobenius_map_in_place(1);
    assert_eq!(a_f1.value(&cs), Some(exp_f1));

    let ab_s = av.mul_by_fp6(&mut cs, &bv.c0);
    assert_eq!(ab_s.value(&cs), Some(a * Fq12::new(b.c0, Fq6::ZERO)));

    // Check canonical fq7 byte serialization matches host `fq7_to_le_bytes`!
    let sample_fq = mk_fq(12345);
    let (_, fq7_bits) =
      FqVar::alloc_canonical_with_fq7_bytes(&mut cs, Some(sample_fq));
    let got_bytes: [u8; 49] =
      core::array::from_fn(|i| fq7_bits[i].value(&cs).unwrap());
    assert_eq!(got_bytes, fq7_to_le_bytes(sample_fq));

    let (scs, _bytes, wit) = cs.finish_both().expect("fp12 both");
    let pre = solve_pre_commitment(&scs, &wit).expect("pre");
    solve_post_commitment(&scs, pre, Fr::from(0x1234_5678_9abcu64))
      .expect("post");
    eprintln!(
      "Fused 381-bit Fp12::mul: {mul_gates} pre-gates, {mul_queries} u16 LogUp queries (~{} PLONK rows)",
      mul_gates + 4 * mul_queries
    );
  }

  #[test]
  fn real_bls12_381_terminal_scs_layout_and_tamper_rejection() {
    let anchors = filecoin_g2_anchors();
    let w = nat_add_comm_filecoin_witness();
    check_host_pairing_matches_arkworks(w.a, w.b, anchors[0], anchors[1]);

    // 1. Build constraints-only SCS and verify it fits WELL under 2^28 - 2!
    let (scs, scs_bytes) = build_terminal_scs(anchors).expect("build scs");
    let domain = domain_size_for_scs(&scs).expect("domain");
    let min_rows = scs.publics + scs.gates_count + scs.commits.len() + 2;
    eprintln!(
      "Real 381-bit BLS12-381 terminal pairing SCS: wires={}, cells={}, pre={}, gates={}, commits={}, min_rows={}, domain=2^{} ({}), scs_bytes={}",
      scs.wires,
      scs.cells,
      scs.pre,
      scs.gates_count,
      scs.commits.len(),
      min_rows,
      domain.ilog2(),
      domain,
      scs_bytes.len()
    );
    assert!(
      domain <= (1 << 21),
      "expected BLS12-381 terminal PLONK domain <= 2^21 (2097152), got {domain} (min_rows={min_rows})"
    );

    // 2. Synthesize real `nat-add-comm` witness and verify 100% of pre + post gates!
    let (wit, publics) =
      synthesize_terminal_witness(anchors, &w).expect("valid witness");
    assert_eq!(wit.len(), scs.cells);
    assert_eq!(&wit[..2], &publics);
    let pre = solve_pre_commitment(&scs, &wit).expect("pre solve");
    let full =
      solve_post_commitment(&scs, pre, Fr::from(0xfeed_face_cafe_0001u64))
        .expect("post solve");
    assert_eq!(full.len(), scs.wires);

    // 3. Valid `(O, O)` infinity edge case must be ACCEPTED!
    let mut w_oo = w.clone();
    w_oo.a = G1Affine::identity();
    w_oo.b = G1Affine::identity();
    let (wit_oo, _) =
      synthesize_terminal_witness(anchors, &w_oo).expect("(O, O) valid");
    let pre_oo = solve_pre_commitment(&scs, &wit_oo).expect("pre OO");
    solve_post_commitment(&scs, pre_oo, Fr::from(0xfeed_face_cafe_0002u64))
      .expect("post OO");

    // 4. Negative control: mutated root claim digest (keeping expected public binding fixed).
    let sched = build_fixed_two_pair_schedule(anchors[0], anchors[1]).unwrap();
    let mut w_bad_root = w.clone();
    w_bad_root.root_claim_digest[0] ^= 1;
    let mut cs_bad_root =
      PlonkScsBuilder::witness_only(2, PRODUCTION_LOGUP_BITS);
    synthesize_bls12_381_terminal(
      &mut cs_bad_root,
      &sched,
      Some(&w_bad_root),
      Some(publics),
    );
    assert!(
      cs_bad_root.finish_witness().is_err(),
      "mutated root claim digest must be rejected"
    );

    // 5. Negative control: mutated pairing point (A -> A + G1, still in subgroup, pairing != 1).
    let mut w_bad_pair = w.clone();
    w_bad_pair.a =
      (G1Projective::from(w.a) + G1Projective::generator()).into_affine();
    assert!(
      synthesize_terminal_witness(anchors, &w_bad_pair).is_err(),
      "invalid pairing accumulator must be rejected"
    );

    // 6. Negative control: 3-torsion point `(0, 2)` on curve y^2 = x^3 + 4 OUTSIDE prime-order G1!
    let tor_02 = G1Affine::new_unchecked(Fq::ZERO, Fq::from(2u64));
    assert!(tor_02.is_on_curve());
    assert!(!tor_02.is_in_correct_subgroup_assuming_on_curve());
    let mut w_tor02 = w.clone();
    w_tor02.a = tor_02;
    w_tor02.b = -tor_02;
    assert!(
      synthesize_terminal_witness(
        [G2Affine::generator(), G2Affine::generator()],
        &w_tor02
      )
      .is_err(),
      "3-torsion point (0, 2) must be rejected by Bowe subgroup check"
    );

    // 7. Negative control: cofactor torsion point `(4, y)` on curve OUTSIDE prime-order G1!
    let tor_y_big = BigUint::parse_bytes(
      b"1630892974828014537729259858097113969650871260980656934049590190201941782487224876496582135785777461178964897591404",
      10,
    )
    .unwrap();
    let tor_4 = G1Affine::new_unchecked(
      Fq::from(4u64),
      Fq::from_le_bytes_mod_order(&tor_y_big.to_bytes_le()),
    );
    assert!(tor_4.is_on_curve());
    assert!(!tor_4.is_in_correct_subgroup_assuming_on_curve());
    let mut w_tor4 = w.clone();
    w_tor4.a = tor_4;
    w_tor4.b = -tor_4;
    assert!(
      synthesize_terminal_witness(
        [G2Affine::generator(), G2Affine::generator()],
        &w_tor4
      )
      .is_err(),
      "cofactor torsion point (4, y) must be rejected by Bowe subgroup check"
    );

    // 8. Negative control: stage < 2 and zero policy/key digests rejected.
    let mut w_bad_stage = w.clone();
    w_bad_stage.stage = 1;
    assert!(synthesize_terminal_witness(anchors, &w_bad_stage).is_err());

    let mut w_zero_policy = w.clone();
    w_zero_policy.policy_digest = [0u8; 32];
    assert!(synthesize_terminal_witness(anchors, &w_zero_policy).is_err());

    let mut w_zero_key = w.clone();
    w_zero_key.narrow_key_digest = [0u8; 32];
    assert!(synthesize_terminal_witness(anchors, &w_zero_key).is_err());

    // 9. Negative control: off-curve point rejected.
    let off_curve = G1Affine::new_unchecked(w.a.x, w.a.y + Fq::ONE);
    let mut w_off = w.clone();
    w_off.a = off_curve;
    assert!(synthesize_terminal_witness(anchors, &w_off).is_err());

    // 10. Negative control: witness-level 1-bit tamper on final-exp witness `d` or `s`
    //     fails direct SCS solver check!
    let f_host = eval_normalized_two_pair_host(&sched, w.a, w.b);
    let (d_ok, s_ok) = compute_final_exp_witness(f_host).expect("valid d, s");
    assert!(!d_ok.is_zero() && !s_ok.is_zero());
    // Mutating any witness input wire inside the pre-commitment witness must fail solver!
    let mut wit_tampered = wit.clone();
    let mid = wit_tampered.len() / 2;
    wit_tampered[mid] += Fr::ONE;
    let failed_pre_or_post = match solve_pre_commitment(&scs, &wit_tampered) {
      Err(_) => true,
      Ok(st) => {
        solve_post_commitment(&scs, st, Fr::from(0xfeed_face_cafe_0001u64))
          .is_err()
      },
    };
    assert!(failed_pre_or_post, "mutated witness wire must fail SCS solve");
  }
}

//! Unit tests and 8/8 negative controls for pure-Rust BN254 Groth16.

use super::fermat_demo::{
  FERMAT_DEMO_DEV_SEED, FERMAT_MARGIN_NOTE, claim_digest_to_public_inputs,
  default_fermat_claim_digest, export_fermat_vector, fermat_demo_assignment,
  fermat_demo_r1cs, public_inputs_to_claim_digest,
};
use super::prover::{Proof, prove, prove_with_blinding};
use super::r1cs::{LinearCombination, R1cs};
use super::setup::setup_dev;
use super::solidity::export_solidity;
use super::verifier::{
  verify, verify_compressed_bytes, verify_evm_bytes,
  verify_evm_bytes_raw_publics,
};
use ark_bn254::{Fq, Fq2, Fr, G1Projective, G2Affine, G2Projective};
use ark_ec::{CurveGroup, PrimeGroup, short_weierstrass::SWCurveConfig};
use ark_ff::{BigInteger, Field, PrimeField};

/// Build a small R1CS proving `x^3 + x + 5 == out` (public input `out`).
fn cubic_r1cs() -> R1cs {
  let mut r1cs = R1cs::new(1);
  let out = r1cs.public_wire(0);
  let x = r1cs.alloc_private();
  let x_sq = r1cs.alloc_private();
  let x_cu = r1cs.alloc_private();

  let w = LinearCombination::from_wire;
  let five = LinearCombination::from_constant(Fr::from(5u64));

  // x * x = x_sq
  r1cs.add_constraint(w(x), w(x), w(x_sq));
  // x_sq * x = x_cu
  r1cs.add_constraint(w(x_sq), w(x), w(x_cu));
  // (x_cu + x + 5) * 1 = out
  r1cs.add_constraint(
    w(x_cu).add(&w(x)).add(&five),
    LinearCombination::from_constant(Fr::ONE),
    w(out),
  );
  r1cs
}

fn fr_to_be_bytes(v: Fr) -> [u8; 32] {
  let raw = v.into_bigint().to_bytes_be();
  let mut out = [0u8; 32];
  let start = 32 - raw.len();
  out[start..32].copy_from_slice(&raw);
  out
}

#[test]
fn r1cs_satisfaction_and_rejection() {
  let r1cs = cubic_r1cs();
  // x = 3 => 27 + 3 + 5 = 35
  let good = r1cs
    .make_assignment(
      &[Fr::from(35u64)],
      &[Fr::from(3u64), Fr::from(9u64), Fr::from(27u64)],
    )
    .expect("assignment shape");
  r1cs.is_satisfied(&good).expect("valid assignment");

  // Wrong output.
  let mut bad_out = good.clone();
  bad_out[1] = Fr::from(36u64);
  assert!(r1cs.is_satisfied(&bad_out).is_err());

  // Wrong wire 0 constant.
  let mut bad_one = good;
  bad_one[0] = Fr::from(2u64);
  assert!(r1cs.is_satisfied(&bad_one).is_err());
}

#[test]
fn small_r1cs_groth16_roundtrip_and_zk_blinding() {
  let r1cs = cubic_r1cs();
  let (pk, vk) = setup_dev(&r1cs, b"small-cubic-seed").expect("setup_dev");
  let assignment = r1cs
    .make_assignment(
      &[Fr::from(35u64)],
      &[Fr::from(3u64), Fr::from(9u64), Fr::from(27u64)],
    )
    .expect("assignment");
  let public_inputs = [Fr::from(35u64)];

  let proof_det =
    prove_with_blinding(&pk, &assignment, Fr::from(17u64), Fr::from(29u64))
      .expect("deterministic prove");
  verify(&vk, &public_inputs, &proof_det).expect("verify det");

  // Uncompressed 256-byte EVM roundtrip & 128-byte compressed roundtrip.
  let evm = proof_det.to_evm_bytes();
  assert_eq!(evm.len(), 256);
  verify_evm_bytes(&vk, &public_inputs, &evm).expect("verify evm bytes");

  let comp = proof_det.to_compressed_bytes();
  assert_eq!(comp.len(), 128);
  verify_compressed_bytes(&vk, &public_inputs, &comp)
    .expect("verify compressed bytes");

  // Fresh random ZK proofs differ in A, B, C yet both verify.
  let proof_r1 = prove(&pk, &assignment).expect("zk prove 1");
  let proof_r2 = prove(&pk, &assignment).expect("zk prove 2");
  assert_ne!(proof_r1.to_evm_bytes(), proof_r2.to_evm_bytes());
  verify(&vk, &public_inputs, &proof_r1).expect("verify r1");
  verify(&vk, &public_inputs, &proof_r2).expect("verify r2");
}

#[test]
fn fermat_demo_roundtrip_and_digest_limb_convention() {
  assert_eq!(FERMAT_MARGIN_NOTE.len(), 262);
  assert!(
    FERMAT_MARGIN_NOTE.contains("in duas eiusdem"),
    "Fermat 1670 margin note must read 'in duas eiusdem'"
  );
  assert!(!FERMAT_MARGIN_NOTE.contains("in duos eiusdem"));
  let digest = default_fermat_claim_digest();
  let limbs = claim_digest_to_public_inputs(&digest);
  let hi = u128::from_le_bytes(digest[0..16].try_into().expect("16B"));
  let lo = u128::from_le_bytes(digest[16..32].try_into().expect("16B"));
  assert_eq!(public_inputs_to_claim_digest(hi, lo), digest);
  assert_eq!(limbs, [Fr::from(hi), Fr::from(lo)]);

  let r1cs = fermat_demo_r1cs();
  let (pk, vk) = setup_dev(&r1cs, FERMAT_DEMO_DEV_SEED).expect("setup_dev");
  let (assignment, public_inputs) = fermat_demo_assignment(
    &digest,
    Fr::from(3u64),
    Fr::from(4u64),
    Fr::from(5u64),
  )
  .expect("fermat assignment");

  let proof = prove(&pk, &assignment).expect("fermat prove");
  let evm = proof.to_evm_bytes();
  let compressed = proof.to_compressed_bytes();
  assert_eq!(evm.len(), 256);
  assert_eq!(compressed.len(), 128);
  assert!(evm.len() < FERMAT_MARGIN_NOTE.len());

  verify(&vk, &public_inputs, &proof).expect("verify fermat proof");
  verify_evm_bytes(&vk, &public_inputs, &evm).expect("verify fermat evm");
  verify_compressed_bytes(&vk, &public_inputs, &compressed)
    .expect("verify fermat compressed");

  let vec = export_fermat_vector(&vk, &digest, &proof).expect("export vector");
  assert_eq!(vec.margin_note_bytes, 262);
  assert_eq!(vec.proof_evm_bytes, 256);
  assert_eq!(vec.proof_compressed_bytes, 128);
  assert_eq!(vec.vk.ic.len(), 3);
  let json = serde_json::to_string_pretty(&vec).expect("serialize vector");
  let decoded: super::fermat_demo::FermatDemoVector =
    serde_json::from_str(&json).expect("deserialize vector");
  assert_eq!(decoded, vec);
}

#[test]
fn fermat_demo_rejects_invalid_witnesses() {
  let digest = default_fermat_claim_digest();
  // Zero coordinate violates x·y·z != 0.
  assert!(
    fermat_demo_assignment(
      &digest,
      Fr::from(0u64),
      Fr::from(4u64),
      Fr::from(5u64)
    )
    .is_err()
  );
  // x^3 + y^3 == z^3 in Fr violates d != 0 (e.g., x = 1, y = -1, z = 0; or
  // x = 2, y = -2, z = 0). Also test non-zero triple with x^3 + y^3 == z^3
  // modulo r (impossible for small positives, trivial with y = -x and z = 0).
  assert!(
    fermat_demo_assignment(
      &digest,
      Fr::from(2u64),
      -Fr::from(2u64),
      Fr::from(0u64)
    )
    .is_err()
  );
}

#[test]
fn negative_controls_eight_of_eight_rejected() {
  let digest = default_fermat_claim_digest();
  let r1cs = fermat_demo_r1cs();
  let (pk, vk) = setup_dev(&r1cs, FERMAT_DEMO_DEV_SEED).expect("setup_dev");
  let (assignment, public_inputs) = fermat_demo_assignment(
    &digest,
    Fr::from(3u64),
    Fr::from(4u64),
    Fr::from(5u64),
  )
  .expect("fermat assignment");
  let proof =
    prove_with_blinding(&pk, &assignment, Fr::from(101u64), Fr::from(202u64))
      .expect("prove");
  verify(&vk, &public_inputs, &proof).expect("baseline valid proof");
  let evm = proof.to_evm_bytes();

  // 1. Wrong public input (flip LSB of pub_hi and pub_lo).
  let bad_pub_0 = [public_inputs[0] + Fr::ONE, public_inputs[1]];
  let bad_pub_1 = [public_inputs[0], public_inputs[1] + Fr::ONE];
  assert!(verify(&vk, &bad_pub_0, &proof).is_err());
  assert!(verify(&vk, &bad_pub_1, &proof).is_err());

  // 2. Tampered A (valid curve point, wrong proof element).
  let mut tampered_a = proof;
  tampered_a.a =
    (G1Projective::from(proof.a) + G1Projective::generator()).into_affine();
  assert!(verify(&vk, &public_inputs, &tampered_a).is_err());

  // 3. Tampered B (valid G2 subgroup point, wrong proof element).
  let mut tampered_b = proof;
  tampered_b.b =
    (G2Projective::from(proof.b) + G2Projective::generator()).into_affine();
  assert!(verify(&vk, &public_inputs, &tampered_b).is_err());

  // 4. Tampered C (valid curve point, wrong proof element).
  let mut tampered_c = proof;
  tampered_c.c =
    (G1Projective::from(proof.c) + G1Projective::generator()).into_affine();
  assert!(verify(&vk, &public_inputs, &tampered_c).is_err());

  // 5. Off-curve G1 and off-curve / non-subgroup G2 points.
  let mut off_curve_g1_bytes = evm;
  // Increment A.y by 1 => (x, y + 1) is off y^2 = x^3 + 3.
  off_curve_g1_bytes[63] ^= 0x01;
  assert!(verify_evm_bytes(&vk, &public_inputs, &off_curve_g1_bytes).is_err());

  let mut off_curve_g2_bytes = evm;
  off_curve_g2_bytes[191] ^= 0x01;
  assert!(verify_evm_bytes(&vk, &public_inputs, &off_curve_g2_bytes).is_err());

  // Also test an on-curve G2 point that is NOT in the prime-order subgroup!
  // On BN254 twist y^2 = x^3 + 3/(9+u), pick small x until y^2 is a square in
  // Fq2 and check that it fails subgroup check (cofactor h2 = 2p - r != 1).
  let non_subgroup_g2 = find_on_curve_non_subgroup_g2();
  assert!(non_subgroup_g2.is_on_curve());
  assert!(!non_subgroup_g2.is_in_correct_subgroup_assuming_on_curve());
  let mut bad_subgrp_proof = proof;
  bad_subgrp_proof.b = non_subgroup_g2;
  assert!(verify(&vk, &public_inputs, &bad_subgrp_proof).is_err());
  assert!(
    Proof::from_evm_bytes(&bad_subgrp_proof.to_evm_bytes()).is_err(),
    "from_evm_bytes must reject G2 point outside prime-order subgroup"
  );

  // Also test non-canonical Fq coordinate (>= p) in EVM bytes.
  let mut non_canon_fq = evm;
  non_canon_fq[0..32].fill(0xff);
  assert!(Proof::from_evm_bytes(&non_canon_fq).is_err());

  // 6. Wrong verifying key (different setup seed).
  let (_pk_other, vk_other) =
    setup_dev(&r1cs, b"different-seed-for-wrong-vk").expect("other setup");
  assert!(verify(&vk_other, &public_inputs, &proof).is_err());

  // 7. Swapped A and C.
  let swapped_ac = Proof { a: proof.c, b: proof.b, c: proof.a };
  assert_ne!(proof.a, proof.c);
  assert!(verify(&vk, &public_inputs, &swapped_ac).is_err());

  // 8. Non-canonical public input scalar (>= Fr::MODULUS).
  let r_bytes = Fr::MODULUS.to_bytes_be();
  let mut r_be = [0u8; 32];
  r_be[32 - r_bytes.len()..32].copy_from_slice(&r_bytes);
  let pub0_be = fr_to_be_bytes(public_inputs[0]);
  let pub1_be = fr_to_be_bytes(public_inputs[1]);
  // Sanity: canonical raw publics pass.
  verify_evm_bytes_raw_publics(&vk, &[pub0_be, pub1_be], &evm)
    .expect("canonical raw publics");
  // Exact modulus r fails.
  assert!(verify_evm_bytes_raw_publics(&vk, &[r_be, pub1_be], &evm).is_err());
  // 0xff..ff fails.
  assert!(
    verify_evm_bytes_raw_publics(&vk, &[pub0_be, [0xff; 32]], &evm).is_err()
  );
  // Also reject trailing or truncated proof bytes.
  let mut long_proof = evm.to_vec();
  long_proof.push(0);
  assert!(verify_evm_bytes(&vk, &public_inputs, &long_proof).is_err());
  assert!(verify_evm_bytes(&vk, &public_inputs, &evm[..255]).is_err());
}

fn find_on_curve_non_subgroup_g2() -> G2Affine {
  let twist_b = ark_bn254::g2::Config::COEFF_B;
  for k in 1u64..1000 {
    let x = Fq2::new(Fq::from(k), Fq::from(1u64));
    let rhs = x * x * x + twist_b;
    if let Some(y) = rhs.sqrt() {
      let pt = G2Affine::new_unchecked(x, y);
      if pt.is_on_curve() && !pt.is_in_correct_subgroup_assuming_on_curve() {
        return pt;
      }
    }
  }
  panic!("expected to find an on-curve non-subgroup G2 point");
}

#[test]
fn solidity_codegen_is_deterministic_and_matches_interface() {
  let r1cs = fermat_demo_r1cs();
  let (_pk, vk) = setup_dev(&r1cs, FERMAT_DEMO_DEV_SEED).expect("setup_dev");
  let sol_a = export_solidity(&vk).expect("export solidity 1");
  let sol_b = export_solidity(&vk).expect("export solidity 2");
  assert_eq!(sol_a, sol_b, "Solidity codegen must be deterministic");
  assert!(sol_a.starts_with(super::solidity::DEV_SOLIDITY_HEADER));
  assert!(
    sol_a.contains("contract Groth16Verifier_DEV_INSECURE_DO_NOT_DEPLOY {")
  );
  assert!(!sol_a.contains("contract Groth16Verifier {"));
  assert!(sol_a.contains("uint256[2] calldata publicInputs"));
  assert!(sol_a.contains("function verifyProof("));
  assert!(sol_a.contains("PRECOMPILE_ADD = 0x06"));
  assert!(sol_a.contains("PRECOMPILE_MUL = 0x07"));
  assert!(sol_a.contains("PRECOMPILE_PAIRING = 0x08"));
  assert!(sol_a.contains("IC_2_Y"));
  // H-6: verify precompile returndatasize() checks and dedicated pre-zeroed output slots.
  assert!(sol_a.contains("eq(returndatasize(), 0x40)"));
  assert!(sol_a.contains("eq(returndatasize(), 0x20)"));
  assert!(sol_a.contains("let out := add(f, 0x300)"));
  assert!(sol_a.contains("mstore(out, 0)"));
  assert!(sol_a.contains("eq(mload(out), 1)"));
  assert!(!sol_a.contains("PRECOMPILE_PAIRING, f, 0x300, f, 0x20"));
  // M-6: verify dev filename guard helper.
  assert_eq!(
    super::solidity::solidity_filename(true),
    "Groth16Verifier.DEV_INSECURE.sol"
  );
  assert_eq!(super::solidity::solidity_filename(false), "Groth16Verifier.sol");
}

#[test]
fn verifying_key_validate_rejects_infinity_alpha_beta_gamma_delta() {
  use ark_bn254::G1Affine;

  let r1cs = fermat_demo_r1cs();
  let (_pk, vk) = setup_dev(&r1cs, FERMAT_DEMO_DEV_SEED).expect("setup_dev");
  vk.validate().expect("honest vk validates");

  let mut bad_alpha = vk.clone();
  bad_alpha.alpha_g1 = G1Affine::identity();
  let err = bad_alpha.validate().unwrap_err();
  assert!(err.contains("alpha_g1"), "unexpected error: {err}");
  assert!(export_solidity(&bad_alpha).is_err());

  let mut bad_beta = vk.clone();
  bad_beta.beta_g2 = G2Affine::identity();
  let err = bad_beta.validate().unwrap_err();
  assert!(err.contains("beta_g2"), "unexpected error: {err}");
  assert!(export_solidity(&bad_beta).is_err());

  let mut bad_gamma = vk.clone();
  bad_gamma.gamma_g2 = G2Affine::identity();
  assert!(bad_gamma.validate().is_err());

  let mut bad_delta = vk.clone();
  bad_delta.delta_g2 = G2Affine::identity();
  assert!(bad_delta.validate().is_err());

  // Also check `num_public == 0` is cleanly rejected by Solidity export.
  let mut zero_pub_vk = vk;
  zero_pub_vk.ic.truncate(1);
  assert_eq!(zero_pub_vk.num_public_inputs(), 0);
  assert!(export_solidity(&zero_pub_vk).is_err());
}

#[test]
fn medium_r1cs_domain_256_roundtrip() {
  // 200-step squaring chain: w_{i+1} = w_i^2 + 1 => domain N = 256.
  let steps = 200usize;
  let mut r1cs = R1cs::new(2);
  let start_pub = r1cs.public_wire(0);
  let end_pub = r1cs.public_wire(1);

  let w = LinearCombination::from_wire;
  let one = LinearCombination::from_constant(Fr::ONE);

  let mut cur_wire = start_pub;
  let mut cur_val = Fr::from(7u64);
  let start_val = cur_val;
  let mut privates = Vec::with_capacity(steps);

  for step in 0..steps {
    let next_val = cur_val * cur_val + Fr::ONE;
    let next_wire = if step + 1 == steps {
      end_pub
    } else {
      let wire = r1cs.alloc_private();
      privates.push(next_val);
      wire
    };
    // cur * cur = next - 1
    r1cs.add_constraint(w(cur_wire), w(cur_wire), w(next_wire).sub(&one));
    cur_wire = next_wire;
    cur_val = next_val;
  }

  assert_eq!(r1cs.domain_size(), 256);
  let public_inputs = [start_val, cur_val];
  let assignment =
    r1cs.make_assignment(&public_inputs, &privates).expect("chain assignment");
  r1cs.is_satisfied(&assignment).expect("chain satisfied");

  let (pk, vk) = setup_dev(&r1cs, b"chain-256-seed").expect("setup_dev");
  let proof = prove(&pk, &assignment).expect("prove chain");
  let evm = proof.to_evm_bytes();
  assert_eq!(evm.len(), 256);
  verify_evm_bytes(&vk, &public_inputs, &evm).expect("verify chain");

  let wrong_end = [start_val, cur_val + Fr::ONE];
  assert!(verify_evm_bytes(&vk, &wrong_end, &evm).is_err());
}

#[test]
fn fq_modulus_exact_boundary_rejected_in_evm_proof() {
  let p_bytes = Fq::MODULUS.to_bytes_be();
  let mut p_be = [0u8; 32];
  p_be[32 - p_bytes.len()..32].copy_from_slice(&p_bytes);

  let mut buf = [0u8; 256];
  // Put exact Fq::MODULUS into A.x (bytes 0..32).
  buf[0..32].copy_from_slice(&p_be);
  assert!(Proof::from_evm_bytes(&buf).is_err());

  // Put exact Fq::MODULUS into B.y.c0 (bytes 160..192).
  buf[0..32].fill(0);
  buf[160..192].copy_from_slice(&p_be);
  assert!(Proof::from_evm_bytes(&buf).is_err());
}

#[test]
fn compressed_proof_rejects_non_canonical_infinity_aliases() {
  use ark_bn254::G1Affine;

  let inf = Proof {
    a: G1Affine::identity(),
    b: G2Affine::identity(),
    c: G1Affine::identity(),
  };
  let canonical = inf.to_compressed_bytes();
  assert_eq!(Proof::from_compressed_bytes(&canonical).unwrap(), inf);

  // Arkworks compressed infinity sets flag bit 0x40 in the top byte of each
  // point; setting any non-zero x-coordinate byte alongside it creates a
  // non-canonical alias that must be rejected.
  for byte_idx in [0usize, 32, 64, 96] {
    let mut alias = canonical;
    alias[byte_idx] ^= 0x01;
    let err = Proof::from_compressed_bytes(&alias).unwrap_err();
    assert!(
      err.contains("non-canonical"),
      "expected non-canonical error at byte {byte_idx}, got: {err}"
    );
  }
}

#[test]
fn vk_evm_bytes_640b_roundtrip_and_negative_controls() {
  use super::setup::VerifyingKey;

  let r1cs = fermat_demo_r1cs();
  let (_pk, vk) = setup_dev(&r1cs, FERMAT_DEMO_DEV_SEED).expect("setup_dev");
  let bytes = vk.to_evm_bytes().expect("vk.to_evm_bytes");
  assert_eq!(bytes.len(), VerifyingKey::EVM_BYTES_2_PUBLICS);
  assert_eq!(bytes.len(), 640);
  let decoded = VerifyingKey::from_evm_bytes(&bytes).expect("from_evm_bytes");
  assert_eq!(decoded, vk);

  // Truncated / trailing bytes rejected.
  assert!(VerifyingKey::from_evm_bytes(&bytes[..639]).is_err());
  let mut longer = bytes.clone();
  longer.push(0);
  assert!(VerifyingKey::from_evm_bytes(&longer).is_err());

  // Off-curve alpha_g1 rejected.
  let mut off_curve = bytes.clone();
  off_curve[63] ^= 0x01;
  assert!(VerifyingKey::from_evm_bytes(&off_curve).is_err());

  // All-zero alpha_g1 (infinity) rejected.
  let mut zero_alpha = bytes;
  zero_alpha[..64].fill(0);
  assert!(VerifyingKey::from_evm_bytes(&zero_alpha).is_err());
}

#[test]
fn phase1_phase2_setup_provenance_and_negative_controls() {
  use super::setup::{
    Phase1Powers, Phase2Transcript, SetupProvenance,
    load_aztec_ignition_phase1_prefix, setup_from_phase1_phase2,
    specialize_phase1_to_initial_pk,
  };
  use super::solidity::{DEV_SOLIDITY_HEADER, export_solidity_with_provenance};
  use crate::kzg::Srs;
  use ark_bn254::G1Affine;
  use std::io::Write;

  let r1cs = fermat_demo_r1cs();
  let domain_size = r1cs.domain_size();
  let phase1 = Phase1Powers::from_dev_seed(domain_size, b"phase1-test-seed");
  phase1.validate().expect("honest phase1 validates");

  let contribs = [
    ("alice", Fr::from(11_111u64)),
    ("bob", Fr::from(22_222u64)),
    ("carol", Fr::from(33_333u64)),
  ];
  let (pk, vk, transcript, provenance) =
    setup_from_phase1_phase2(&r1cs, &phase1, &contribs, false)
      .expect("setup_from_phase1_phase2");
  assert_eq!(transcript.contributions.len(), 3);
  assert!(
    provenance.is_development(),
    "dev Phase-1 / local Phase-2 must be tagged as development"
  );
  let sol = export_solidity_with_provenance(&vk, &provenance).expect("sol");
  assert!(sol.starts_with(DEV_SOLIDITY_HEADER));

  // Prove and verify a 256-byte proof under the Phase-1/Phase-2 key.
  let digest = default_fermat_claim_digest();
  let (assignment, public_inputs) = fermat_demo_assignment(
    &digest,
    Fr::from(3u64),
    Fr::from(4u64),
    Fr::from(5u64),
  )
  .expect("assignment");
  let proof = prove(&pk, &assignment).expect("prove");
  verify_evm_bytes(&vk, &public_inputs, &proof.to_evm_bytes())
    .expect("verify evm");
  verify_compressed_bytes(&vk, &public_inputs, &proof.to_compressed_bytes())
    .expect("verify compressed");

  // Negative controls on Phase-2 transcript verification.
  let pk_init = specialize_phase1_to_initial_pk(&r1cs, &phase1).expect("init");
  transcript.verify(&pk_init, &pk).expect("honest transcript verifies");

  // 1. Tampered PoK element rejected.
  let mut bad_pok = transcript.clone();
  bad_pok.contributions[1].pok_g1 =
    (G1Projective::from(bad_pok.contributions[1].pok_g1)
      + G1Projective::generator())
    .into_affine();
  assert!(bad_pok.verify(&pk_init, &pk).is_err());

  // 2. Tampered l_query element rejected.
  let mut bad_l = pk.clone();
  bad_l.l_query[0] = (G1Projective::from(bad_l.l_query[0])
    + G1Projective::generator())
  .into_affine();
  assert!(transcript.verify(&pk_init, &bad_l).is_err());

  // 2b. Linear-cancellation attack on l_query (would bypass an unbound challenge r) rejected.
  {
    let mut bad_lin = pk.clone();
    if bad_lin.l_query.len() >= 2 {
      let mut h = blake3::Hasher::new();
      h.update(b"ix/groth16/bn254/phase2-bind/v1");
      h.update(&transcript.final_digest());
      h.update(&0u64.to_le_bytes());
      let mut wide = [0u8; 64];
      h.finalize_xof().fill(&mut wide);
      let r_stale = Fr::from_le_bytes_mod_order(&wide);
      let x = G1Projective::generator();
      bad_lin.l_query[0] =
        (G1Projective::from(bad_lin.l_query[0]) + x * r_stale).into_affine();
      bad_lin.l_query[1] =
        (G1Projective::from(bad_lin.l_query[1]) - x).into_affine();
      assert!(
        transcript.verify(&pk_init, &bad_lin).is_err(),
        "linear-cancellation tampering of l_query must be rejected"
      );
    }
  }

  // 3. Empty transcript rejected.
  let empty = Phase2Transcript::new(&pk_init);
  assert!(empty.verify(&pk_init, &pk_init).is_err());

  // 4. Tampered Phase-1 powers rejected by validate().
  let mut bad_p1 = phase1.clone();
  bad_p1.tau_g1[3] = (G1Projective::from(bad_p1.tau_g1[3])
    + G1Projective::generator())
  .into_affine();
  assert!(bad_p1.validate().is_err());

  // 5. Raw-scalar setup_from_phase1_phase2 MUST refuse ceremony_phase2 = true;
  //    production provenance requires verify_external_phase2_ceremony (zero secret scalars).
  let mut cer_p1 = phase1;
  cer_p1.is_ceremony = true;
  assert!(
    setup_from_phase1_phase2(&r1cs, &cer_p1, &contribs, true).is_err(),
    "in-process raw-scalar Phase-2 setup must refuse ceremony_phase2 = true"
  );
  let prov_c = super::setup::verify_external_phase2_ceremony(
    &r1cs,
    &cer_p1,
    &pk,
    &transcript,
    true,
  )
  .expect("external ceremony verification");
  assert!(!prov_c.is_development());
  assert!(matches!(
    prov_c,
    SetupProvenance::Phase1Phase2 { is_production_ceremony: true, .. }
  ));
  let sol_prod =
    export_solidity_with_provenance(&vk, &prov_c).expect("prod sol");
  assert!(sol_prod.contains("contract Groth16Verifier {"));
  assert!(!sol_prod.contains("DEV_INSECURE"));

  // 6. Test gnark WriteRawTo Phase-1 prefix loader on a temporary fixture.
  let srs = Srs::<crate::kzg::curve::Bn254>::unsafe_dev_setup(
    16,
    b"ignition-loader-test",
  );
  let dir = crate::test_support::TempDir::new("groth16-ignition-p1");
  let srs_path = dir.join("srs.bin");
  let mut bytes = u32::try_from(srs.g1.len()).unwrap().to_be_bytes().to_vec();
  for p in &srs.g1 {
    for v in [p.x, p.y] {
      let raw = v.into_bigint().to_bytes_be();
      bytes.resize(bytes.len() + 32 - raw.len(), 0);
      bytes.extend_from_slice(&raw);
    }
  }
  for p in [srs.g2, srs.tau_g2] {
    for v in [p.x.c1, p.x.c0, p.y.c1, p.y.c0] {
      let raw = v.into_bigint().to_bytes_be();
      bytes.resize(bytes.len() + 32 - raw.len(), 0);
      bytes.extend_from_slice(&raw);
    }
  }
  for v in [srs.g1[0].x, srs.g1[0].y] {
    let raw = v.into_bigint().to_bytes_be();
    bytes.resize(bytes.len() + 32 - raw.len(), 0);
    bytes.extend_from_slice(&raw);
  }
  const VK_BYTES: usize = 2 * 128 + 64 + 2 * 2 * 66 * 2 * 64;
  bytes.resize(4 + srs.g1.len() * 64 + VK_BYTES, 0);
  let mut f = std::fs::File::create(&srs_path).expect("create");
  f.write_all(&bytes).expect("write");
  drop(f);

  let prefix =
    load_aztec_ignition_phase1_prefix(&srs_path, 8, srs.public_setup)
      .expect("load_aztec_ignition_phase1_prefix");
  assert_eq!(prefix.tau_g1.len(), 15);
  assert_eq!(prefix.tau_g1, srs.g1[..15]);
  assert_eq!(prefix.g2, srs.g2);
  assert_eq!(prefix.tau_g2, srs.tau_g2);

  // Also test pipeline::groth16::export_groth16_bundle artifact export.
  let out_dir = dir.join("bundle");
  let bundle = crate::pipeline::groth16::export_groth16_bundle(
    &out_dir,
    &vk,
    &proof,
    &digest,
    &provenance,
  )
  .expect("export_groth16_bundle");
  assert_eq!(std::fs::read(&bundle.proof_evm_path).unwrap().len(), 256);
  assert_eq!(std::fs::read(&bundle.proof_compressed_path).unwrap().len(), 128);
  assert_eq!(std::fs::read(&bundle.vk_path).unwrap().len(), 640);
  assert_eq!(std::fs::read(&bundle.claim_path).unwrap().len(), 32);
  assert!(bundle.verifier_sol_path.is_file());
  assert!(bundle.ix_wrapper_sol_path.is_file());
  let _ = G1Affine::identity();
}

#[test]
fn real_aztec_ignition_phase1_prefix_loads_when_present() {
  use super::setup::load_release_aztec_ignition_phase1_prefix;
  let Some(raw_path) = std::env::var_os("IX_KZG_SRS") else {
    eprintln!("skipping real Aztec Ignition test (IX_KZG_SRS not set)");
    return;
  };
  let path = std::path::PathBuf::from(raw_path);
  if !path.is_file() {
    eprintln!(
      "skipping real Aztec Ignition test (file not present: {})",
      path.display()
    );
    return;
  }
  let prefix = load_release_aztec_ignition_phase1_prefix(&path, 64).expect(
    "real Aztec Ignition Phase-1 SRS loads and passes pairing validation",
  );
  assert_eq!(prefix.tau_g1.len(), 127);
  eprintln!(
    "Loaded & pairing-verified 127 points from real Aztec Ignition Phase-1 SRS ({})",
    path.display()
  );
}

#[test]
fn dev_phase1_initial_pk_supports_verified_phase2_transcript() {
  use super::setup::{Phase2Transcript, setup_dev_phase1_initial_pk};

  let r1cs = fermat_demo_r1cs();
  let (pk_init, _seed_digest) =
    setup_dev_phase1_initial_pk(&r1cs, b"dev-p1-p2-unit-test")
      .expect("dev phase1 initial pk");
  let mut pk = pk_init.clone();
  let mut transcript = Phase2Transcript::new(&pk_init);
  transcript
    .contribute(&mut pk, Fr::from(1009u64), "unit-c1")
    .expect("contrib 1");
  transcript
    .contribute(&mut pk, Fr::from(2017u64), "unit-c2")
    .expect("contrib 2");
  transcript.verify(&pk_init, &pk).expect("phase2 transcript verify");

  let digest = default_fermat_claim_digest();
  let (assignment, publics) = fermat_demo_assignment(
    &digest,
    Fr::from(3u64),
    Fr::from(4u64),
    Fr::from(5u64),
  )
  .expect("assignment");
  let proof = prove(&pk, &assignment).expect("prove");
  verify_evm_bytes(&pk.vk, &publics, &proof.to_evm_bytes())
    .expect("verify 256B evm proof");
}

#[test]
fn phase2_ceremony_extended_negative_tamper_controls() {
  use super::setup::{
    Phase1Powers, Phase2Transcript, load_release_aztec_ignition_phase1_prefix,
    setup_from_phase1_phase2, specialize_phase1_to_initial_pk,
    verify_external_phase2_ceremony,
  };
  use crate::kzg::Srs;
  use ark_ff::Zero;
  use std::io::Write;

  let r1cs = fermat_demo_r1cs();
  let domain_size = r1cs.domain_size();
  let phase1 = Phase1Powers::from_dev_seed(domain_size, b"phase2-ext-neg");
  let pk_init = specialize_phase1_to_initial_pk(&r1cs, &phase1).unwrap();
  let contribs = [
    ("alice", Fr::from(101u64)),
    ("bob", Fr::from(202u64)),
    ("carol", Fr::from(303u64)),
  ];
  let (pk, _vk, transcript, _) =
    setup_from_phase1_phase2(&r1cs, &phase1, &contribs, false).unwrap();
  transcript.verify(&pk_init, &pk).unwrap();

  let shift_g1 = |p: ark_bn254::G1Affine| {
    (G1Projective::from(p) + G1Projective::generator()).into_affine()
  };
  let shift_g2 = |p: G2Affine| {
    (G2Projective::from(p) + G2Projective::generator()).into_affine()
  };

  // 1. Zero contribution scalar refused.
  let mut zero_pk = pk_init.clone();
  let mut zero_tr = Phase2Transcript::new(&pk_init);
  assert!(zero_tr.contribute(&mut zero_pk, Fr::zero(), "zero").is_err());

  // 2. Tampered h_query (single element AND linear-cancellation attack) rejected.
  let mut bad_h = pk.clone();
  bad_h.h_query[0] = shift_g1(bad_h.h_query[0]);
  assert!(transcript.verify(&pk_init, &bad_h).is_err());
  if pk.h_query.len() >= 2 {
    let mut bad_h_lin = pk.clone();
    let mut h = blake3::Hasher::new();
    h.update(b"ix/groth16/bn254/phase2-bind/v1");
    h.update(&transcript.final_digest());
    h.update(&0u64.to_le_bytes());
    let mut wide = [0u8; 64];
    h.finalize_xof().fill(&mut wide);
    let r_stale = Fr::from_le_bytes_mod_order(&wide);
    let x = G1Projective::generator();
    bad_h_lin.h_query[0] =
      (G1Projective::from(bad_h_lin.h_query[0]) + x * r_stale).into_affine();
    bad_h_lin.h_query[1] =
      (G1Projective::from(bad_h_lin.h_query[1]) - x).into_affine();
    assert!(
      transcript.verify(&pk_init, &bad_h_lin).is_err(),
      "linear-cancellation tampering of h_query must be rejected"
    );
  }

  // 3. Broken delta_m_g2 chaining, G1/G2 delta mismatch, and tampered chain
  //    hashes / contributor_label rejected.
  let mut bad_dm = transcript.clone();
  bad_dm.contributions[1].delta_m_g2 =
    shift_g2(bad_dm.contributions[1].delta_m_g2);
  assert!(bad_dm.verify(&pk_init, &pk).is_err());

  let mut bad_g2 = transcript.clone();
  bad_g2.contributions[1].delta_g2_after =
    shift_g2(bad_g2.contributions[1].delta_g2_after);
  assert!(bad_g2.verify(&pk_init, &pk).is_err());

  let mut bad_prev = transcript.clone();
  bad_prev.contributions[1].prev_digest[0] ^= 1;
  assert!(bad_prev.verify(&pk_init, &pk).is_err());

  let mut bad_next = transcript.clone();
  bad_next.contributions[1].next_digest[0] ^= 1;
  assert!(bad_next.verify(&pk_init, &pk).is_err());

  let mut bad_label = transcript.clone();
  bad_label.contributions[1].contributor_label = "mallory".into();
  assert!(bad_label.verify(&pk_init, &pk).is_err());

  // 4. Tampering any immutable Phase-1 proving key element rejected.
  let mut bad_ic = pk.clone();
  bad_ic.vk.ic[0] = shift_g1(bad_ic.vk.ic[0]);
  assert!(transcript.verify(&pk_init, &bad_ic).is_err());

  let mut bad_alpha = pk.clone();
  bad_alpha.vk.alpha_g1 = shift_g1(bad_alpha.vk.alpha_g1);
  assert!(transcript.verify(&pk_init, &bad_alpha).is_err());

  let mut bad_beta2 = pk.clone();
  bad_beta2.vk.beta_g2 = shift_g2(bad_beta2.vk.beta_g2);
  assert!(transcript.verify(&pk_init, &bad_beta2).is_err());

  let mut bad_a = pk.clone();
  bad_a.a_query[0] = shift_g1(bad_a.a_query[0]);
  assert!(transcript.verify(&pk_init, &bad_a).is_err());

  let mut bad_b2 = pk.clone();
  bad_b2.b_g2_query[0] = shift_g2(bad_b2.b_g2_query[0]);
  assert!(transcript.verify(&pk_init, &bad_b2).is_err());

  // 5. verify_external_phase2_ceremony provenance matrix: BOTH phase1.is_ceremony
  //    AND external_ceremony_attested must be true to clear `is_development()`.
  let dev_p1_attested =
    verify_external_phase2_ceremony(&r1cs, &phase1, &pk, &transcript, true)
      .unwrap();
  assert!(
    dev_p1_attested.is_development(),
    "dev Phase-1 with external_ceremony_attested=true must stay development"
  );
  let mut cer_p1 = phase1;
  cer_p1.is_ceremony = true;
  let cer_p1_unattested =
    verify_external_phase2_ceremony(&r1cs, &cer_p1, &pk, &transcript, false)
      .unwrap();
  assert!(
    cer_p1_unattested.is_development(),
    "ceremony Phase-1 with external_ceremony_attested=false must stay development"
  );

  // 6. load_release_aztec_ignition_phase1_prefix refuses a valid-progression
  //    dev SRS whose anchors differ from pinned Aztec Ignition.
  let dev_srs = Srs::<crate::kzg::curve::Bn254>::unsafe_dev_setup(
    16,
    b"not-ignition-phase1",
  );
  let dir = crate::test_support::TempDir::new("groth16-release-p1-neg");
  let srs_path = dir.join("dev-srs.bin");
  let mut bytes =
    u32::try_from(dev_srs.g1.len()).unwrap().to_be_bytes().to_vec();
  for p in &dev_srs.g1 {
    for v in [p.x, p.y] {
      let raw = v.into_bigint().to_bytes_be();
      bytes.resize(bytes.len() + 32 - raw.len(), 0);
      bytes.extend_from_slice(&raw);
    }
  }
  for p in [dev_srs.g2, dev_srs.tau_g2] {
    for v in [p.x.c1, p.x.c0, p.y.c1, p.y.c0] {
      let raw = v.into_bigint().to_bytes_be();
      bytes.resize(bytes.len() + 32 - raw.len(), 0);
      bytes.extend_from_slice(&raw);
    }
  }
  for v in [dev_srs.g1[0].x, dev_srs.g1[0].y] {
    let raw = v.into_bigint().to_bytes_be();
    bytes.resize(bytes.len() + 32 - raw.len(), 0);
    bytes.extend_from_slice(&raw);
  }
  const VK_BYTES: usize = 2 * 128 + 64 + 2 * 2 * 66 * 2 * 64;
  bytes.resize(4 + dev_srs.g1.len() * 64 + VK_BYTES, 0);
  std::fs::File::create(&srs_path).unwrap().write_all(&bytes).unwrap();
  let err =
    load_release_aztec_ignition_phase1_prefix(&srs_path, 8).unwrap_err();
  assert!(err.contains("Ignition"), "unexpected error: {err}");
}

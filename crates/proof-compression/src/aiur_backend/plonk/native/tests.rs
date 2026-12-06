use super::*;
use crate::aiur_backend::plonk::scs::{Table, serialize_binary_witness};
use crate::kzg::{
  Srs, VerifierParams,
  curve::{Bls12381, Bn254, G1AffineOf, G1ProjectiveOf, KzgCurve},
  field::CurveScalar,
};
use ark_ec::{AffineRepr, CurveGroup, PrimeGroup};
use ark_ff::{BigInteger, PrimeField};
use num_bigint::BigUint;
use sha2::{Digest, Sha256};

use super::scs_file::{SEL_L, SEL_M, SEL_O, SEL_R};
use super::transcript::{
  BSB22_DST, decode_fr_be_canonical, decode_g1_raw, fr_be_bytes, g1_raw_bytes,
  g1_raw_len, hash_fr_bsb22,
};

/// Build a synthetic `ix-aiur-scs-v1` circuit that exercises every feature of
/// Lean's format and the two-phase solver:
/// - 2 public inputs (`w0`, `w1`),
/// - `num_outputs` private output wires (`0` for self-contained in-circuit
///   pairing or `18`/`22` for deferred pairing),
/// - private witness wires (`x`, `y`, `m`),
/// - pre-commitment quadratic + linear gates tying `(x, y)` to `(pub0, pub1)`,
/// - BSB22 commitment on input wires,
/// - post-commitment `gamma` challenge (`WireHint::Challenge`),
/// - `beta` 4-bit decomposition gadget (`WireHint::Bit` + boolean + linear
///   reconstruction gates),
/// - 4 post-commitment LogUp quotient gates (`q * d = num`, Montgomery batch
///   inversion path),
/// - 5-link running-sum chain (`u_k = u_{k-1} + c * t_k`, segmented chain
///   path) summing to `0` identically for any `gamma`,
/// - `WireHint::Free` wire in the final check gate.
fn build_rich_scs<C: KzgCurve>(
  num_outputs: usize,
) -> (Vec<u8>, Vec<C::Fr>, Vec<C::Fr>) {
  let one = C::FR_ONE;
  let neg_one = C::FR_NEG_ONE;
  let two = C::Fr::from(2u64);
  let four = C::Fr::from(4u64);
  let eight = C::Fr::from(8u64);
  let coeffs = vec![one, neg_one, two, four, eight];
  const C_POS1: u32 = 0;
  const C_NEG1: u32 = 1;
  const C_POS2: u32 = 2;
  const C_POS4: u32 = 3;
  const C_POS8: u32 = 4;

  // Input wires: [pub0, pub1, out_0..out_{num_outputs-1}, x, y, m].
  let publics = 2usize;
  let outputs: Vec<u32> = (0..num_outputs)
    .map(|k| u32::try_from(publics + k).expect("fits u32"))
    .collect();
  let w_x = u32::try_from(publics + num_outputs).expect("fits u32");
  let w_y = w_x + 1;
  let w_m = w_x + 2;
  let cells = (w_m as usize) + 1;

  let mut hints = vec![WireHint::Input; cells];
  let mut add_wire = |hint: WireHint| -> u32 {
    let id = u32::try_from(hints.len()).expect("wire fits u32");
    hints.push(hint);
    id
  };

  let mut gates: Vec<PackedGate> = Vec::new();
  let push_gate = |gates: &mut Vec<PackedGate>, gate: PackedGate| -> u32 {
    let idx = u32::try_from(gates.len()).expect("gate fits u32");
    gates.push(gate);
    idx
  };

  // Pre-commitment gate 0: w_prod = x * y  =>  1*x*y + (-1)*w_prod = 0.
  let g_prod = u32::try_from(gates.len()).expect("gate fits u32");
  let w_prod = add_wire(WireHint::Solve { gate: g_prod });
  push_gate(
    &mut gates,
    PackedGate {
      a: w_x,
      b: w_y,
      c: w_prod,
      sel: SEL_M | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_POS1,
      omega_id: C_NEG1,
      qc: 0,
    },
  );

  // Pre-commitment gate 1: w_p_plus_5 = w_prod + 5 - pub0  =>  w_prod - pub0 - w_diff + 5 = 0.
  let g_diff = u32::try_from(gates.len()).expect("gate fits u32");
  let w_diff = add_wire(WireHint::Solve { gate: g_diff });
  push_gate(
    &mut gates,
    PackedGate {
      a: w_prod,
      b: 0,
      c: w_diff,
      sel: SEL_L | SEL_R | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_NEG1,
      omega_id: C_NEG1,
      qc: 5,
    },
  );

  // Pre-commitment gate 2 (check gate): w_diff - pub1 = 0
  // (enforces pub0 + pub1 = x * y + 5).
  push_gate(
    &mut gates,
    PackedGate {
      a: w_diff,
      b: 1,
      c: 0,
      sel: SEL_L | SEL_R,
      alpha_id: C_POS1,
      beta_id: C_NEG1,
      omega_id: C_POS1,
      qc: 0,
    },
  );

  let pre = gates.len();

  // Post-commitment challenge gamma.
  let w_gamma = add_wire(WireHint::Challenge);

  // 4-bit decomposition of gamma -> beta = b0 + 2*b1 + 4*b2 + 8*b3.
  let mut bits = [0u32; 4];
  for (bit, slot) in bits.iter_mut().enumerate() {
    let wb = add_wire(WireHint::Bit {
      wire: w_gamma,
      bit: u32::try_from(bit).expect("fits u32"),
    });
    *slot = wb;
    // Booleanity check: wb * wb - wb = 0.
    push_gate(
      &mut gates,
      PackedGate {
        a: wb,
        b: wb,
        c: wb,
        sel: SEL_M | SEL_O,
        alpha_id: C_POS1,
        beta_id: C_POS1,
        omega_id: C_NEG1,
        qc: 0,
      },
    );
  }
  let g_b01 = u32::try_from(gates.len()).expect("gate fits u32");
  let w_b01 = add_wire(WireHint::Solve { gate: g_b01 });
  push_gate(
    &mut gates,
    PackedGate {
      a: bits[0],
      b: bits[1],
      c: w_b01,
      sel: SEL_L | SEL_R | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_POS2,
      omega_id: C_NEG1,
      qc: 0,
    },
  );
  let g_b012 = u32::try_from(gates.len()).expect("gate fits u32");
  let w_b012 = add_wire(WireHint::Solve { gate: g_b012 });
  push_gate(
    &mut gates,
    PackedGate {
      a: w_b01,
      b: bits[2],
      c: w_b012,
      sel: SEL_L | SEL_R | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_POS4,
      omega_id: C_NEG1,
      qc: 0,
    },
  );
  let g_beta = u32::try_from(gates.len()).expect("gate fits u32");
  let w_beta = add_wire(WireHint::Solve { gate: g_beta });
  push_gate(
    &mut gates,
    PackedGate {
      a: w_b012,
      b: bits[3],
      c: w_beta,
      sel: SEL_L | SEL_R | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_POS8,
      omega_id: C_NEG1,
      qc: 0,
    },
  );

  // Denominators: d0 = gamma + x + 1, d1 = gamma + y + 1.
  let g_d0 = u32::try_from(gates.len()).expect("gate fits u32");
  let w_d0 = add_wire(WireHint::Solve { gate: g_d0 });
  push_gate(
    &mut gates,
    PackedGate {
      a: w_gamma,
      b: w_x,
      c: w_d0,
      sel: SEL_L | SEL_R | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_POS1,
      omega_id: C_NEG1,
      qc: 1,
    },
  );
  let g_d1 = u32::try_from(gates.len()).expect("gate fits u32");
  let w_d1 = add_wire(WireHint::Solve { gate: g_d1 });
  push_gate(
    &mut gates,
    PackedGate {
      a: w_gamma,
      b: w_y,
      c: w_d1,
      sel: SEL_L | SEL_R | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_POS1,
      omega_id: C_NEG1,
      qc: 1,
    },
  );

  // 4 consecutive quotient gates: q0*d0 = m, q1*d0 = m, q2*d1 = x, q3*d1 = x.
  let mut qs = [0u32; 4];
  for (slot, (den, num)) in
    qs.iter_mut().zip([(w_d0, w_m), (w_d0, w_m), (w_d1, w_x), (w_d1, w_x)])
  {
    let g_idx = u32::try_from(gates.len()).expect("gate fits u32");
    let w_q = add_wire(WireHint::Solve { gate: g_idx });
    *slot = w_q;
    push_gate(
      &mut gates,
      PackedGate {
        a: w_q,
        b: den,
        c: num,
        sel: SEL_M | SEL_O,
        alpha_id: C_POS1,
        beta_id: C_POS1,
        omega_id: C_NEG1,
        qc: 0,
      },
    );
  }

  // 5-step running sum chain:
  // s1 = q0 - q1 (= 0), s2 = s1 + q2, s3 = s2 - q3 (= 0),
  // s4 = s3 + beta, s5 = s4 - beta (= 0).
  let mut prev = qs[0];
  for (other, coeff) in [
    (qs[1], C_NEG1),
    (qs[2], C_POS1),
    (qs[3], C_NEG1),
    (w_beta, C_POS1),
    (w_beta, C_NEG1),
  ] {
    let g_idx = u32::try_from(gates.len()).expect("gate fits u32");
    let next = add_wire(WireHint::Solve { gate: g_idx });
    push_gate(
      &mut gates,
      PackedGate {
        a: prev,
        b: other,
        c: next,
        sel: SEL_L | SEL_R | SEL_O,
        alpha_id: C_POS1,
        beta_id: coeff,
        omega_id: C_NEG1,
        qc: 0,
      },
    );
    prev = next;
  }
  let w_final_sum = prev;

  // Free wire (0) in final check gate: w_free * gamma + w_final_sum = 0.
  let w_free = add_wire(WireHint::Free);
  push_gate(
    &mut gates,
    PackedGate {
      a: w_free,
      b: w_gamma,
      c: w_final_sum,
      sel: SEL_M | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_POS1,
      omega_id: C_POS1,
      qc: 0,
    },
  );

  let commits = vec![0, 1, w_x, w_y, w_m];
  let tables = vec![
    Table {
      name: "root".into(),
      cell_base: 0,
      rows: 1,
      width: u32::try_from(publics + num_outputs).expect("fits u32"),
    },
    Table {
      name: "witness".into(),
      cell_base: u64::try_from(publics + num_outputs).expect("fits u64"),
      rows: 1,
      width: 3,
    },
  ];

  let builder = ScsBuilder::<C> {
    publics,
    wires: hints.len(),
    pre,
    gamma: w_gamma,
    beta: w_beta,
    outputs,
    coeffs,
    gates,
    commits,
    hints,
    tables,
  };
  let scs_bytes = builder.encode();

  // Valid witness: x = 17, y = 23 => x * y + 5 = 396 = 100 + 296.
  let x = C::Fr::from(17u64);
  let y = C::Fr::from(23u64);
  let m = C::Fr::from(9u64);
  let pub0 = C::Fr::from(100u64);
  let pub1 = C::Fr::from(296u64);
  let mut input_wires = Vec::with_capacity(cells);
  input_wires.push(pub0);
  input_wires.push(pub1);
  for k in 0..num_outputs {
    input_wires.push(C::Fr::from(u64::try_from(1000 + k).expect("fits u64")));
  }
  input_wires.push(x);
  input_wires.push(y);
  input_wires.push(m);
  let public_inputs = vec![pub0, pub1];

  (scs_bytes, input_wires, public_inputs)
}

fn check_scs_parser_validation<C: KzgCurve>(num_outputs: usize) {
  let (bytes, _, _) = build_rich_scs::<C>(num_outputs);
  let scs = ScsFile::<C>::parse(&bytes).expect("valid SCS parses");
  assert_eq!(scs.publics, 2);
  assert_eq!(scs.outputs.len(), num_outputs);
  assert_eq!(scs.commits.len(), 5);
  assert_eq!(scs.to_inputs().cells, scs.cells);

  // Bad magic.
  let mut bad = bytes.clone();
  bad[0] ^= 0xff;
  assert!(ScsFile::<C>::parse(&bad).is_err());

  // Truncated.
  assert!(ScsFile::<C>::parse(&bytes[..bytes.len() - 1]).is_err());
  assert!(ScsFile::<C>::parse(&bytes[..40]).is_err());

  // Trailing byte.
  let mut extra = bytes.clone();
  extra.push(0);
  assert!(ScsFile::<C>::parse(&extra).is_err());

  // Zero coefficient rejected (first coeff sits at offset 88 + 4*outputs).
  let coeff_off = 88 + 4 * num_outputs;
  let mut zero_coeff = bytes.clone();
  zero_coeff[coeff_off..coeff_off + 32].fill(0);
  assert!(ScsFile::<C>::parse(&zero_coeff).is_err());

  // Non-canonical coefficient (>= r) rejected.
  let mut big_coeff = bytes.clone();
  big_coeff[coeff_off..coeff_off + 32].fill(0xff);
  assert!(ScsFile::<C>::parse(&big_coeff).is_err());

  // Invalid gate selector (> 15) rejected.
  let gate_off = coeff_off + scs.coeffs.len() * 32;
  let mut bad_sel = bytes.clone();
  bad_sel[gate_off + 12] = 16;
  assert!(ScsFile::<C>::parse(&bad_sel).is_err());

  // SHA-256 pinning test.
  let tmp = std::env::temp_dir()
    .join(format!("ix-native-scs-pin-{}-{num_outputs}.ixscs", C::NAME));
  fs::write(&tmp, &bytes).unwrap();
  let pinned = ScsFile::<C>::read_pinned(&tmp, &scs.sha256_hex()).unwrap();
  assert_eq!(pinned.sha256, scs.sha256);
  let wrong_hex = "0".repeat(64);
  assert!(ScsFile::<C>::read_pinned(&tmp, &wrong_hex).is_err());
  let _ = fs::remove_file(&tmp);
}

#[test]
fn scs_parser_validates_bn254_and_bls12_381() {
  check_scs_parser_validation::<Bn254>(0);
  check_scs_parser_validation::<Bn254>(18);
  check_scs_parser_validation::<Bls12381>(0);
  check_scs_parser_validation::<Bls12381>(22);
}

fn check_hash_fr_matches_solidity_formula<C: KzgCurve>(point: G1AffineOf<C>) {
  let msg = g1_raw_bytes::<C>(point);
  // Independent re-implementation of `hash_fr` in PlonkVerifier.sol /
  // Bls12381PlonkVerifier.sol:
  //   b0 = sha256(0^64 || msg || 0x00 || 48 || 0x00 || "BSB22-Plonk" || 11)
  //   b1 = sha256(b0 || 1 || "BSB22-Plonk" || 11)
  //   b2 = sha256((b0 ^ b1) || 2 || "BSB22-Plonk" || 11)
  //   res = (2^128 * uint256(b1) + uint128(b2[..16])) mod r
  let mut h0 = Sha256::new();
  h0.update([0u8; 64]);
  h0.update(&msg);
  h0.update([0u8, 48u8, 0u8]);
  h0.update(BSB22_DST);
  h0.update([11u8]);
  let b0: [u8; 32] = h0.finalize().into();

  let mut h1 = Sha256::new();
  h1.update(b0);
  h1.update([1u8]);
  h1.update(BSB22_DST);
  h1.update([11u8]);
  let b1: [u8; 32] = h1.finalize().into();

  let mut xored = [0u8; 32];
  for i in 0..32 {
    xored[i] = b0[i] ^ b1[i];
  }
  let mut h2 = Sha256::new();
  h2.update(xored);
  h2.update([2u8]);
  h2.update(BSB22_DST);
  h2.update([11u8]);
  let b2: [u8; 32] = h2.finalize().into();

  let r_mod = BigUint::from_bytes_le(&C::Fr::MODULUS.to_bytes_le());
  let b1_int = BigUint::from_bytes_be(&b1);
  let b2_hi = BigUint::from_bytes_be(&b2[..16]);
  let expected_int = ((b1_int << 128) + b2_hi) % r_mod;
  let actual = hash_fr_bsb22::<C>(point);
  let actual_int = BigUint::from_bytes_be(&fr_be_bytes::<C>(actual));
  assert_eq!(actual_int, expected_int);
}

#[test]
fn transcript_hash_fr_and_raw_codecs_match_solidity() {
  // BN254 generator, scaled point, and infinity.
  let bn_gen = ark_bn254::G1Affine::generator();
  let bn_pt = (ark_bn254::G1Projective::from(bn_gen)
    * ark_bn254::Fr::from(42u64))
  .into_affine();
  for pt in [bn_gen, bn_pt, ark_bn254::G1Affine::identity()] {
    check_hash_fr_matches_solidity_formula::<Bn254>(pt);
    let raw = g1_raw_bytes::<Bn254>(pt);
    assert_eq!(raw.len(), 64);
    assert_eq!(decode_g1_raw::<Bn254>(&raw).unwrap(), pt);
  }
  assert!(
    g1_raw_bytes::<Bn254>(ark_bn254::G1Affine::identity())
      .iter()
      .all(|&b| b == 0)
  );

  // BLS12-381 generator, scaled point, and infinity (0x40 MSB flag!).
  let bls_gen = ark_bls12_381::G1Affine::generator();
  let bls_pt = (ark_bls12_381::G1Projective::from(bls_gen)
    * ark_bls12_381::Fr::from(42u64))
  .into_affine();
  for pt in [bls_gen, bls_pt, ark_bls12_381::G1Affine::identity()] {
    check_hash_fr_matches_solidity_formula::<Bls12381>(pt);
    let raw = g1_raw_bytes::<Bls12381>(pt);
    assert_eq!(raw.len(), 96);
    assert_eq!(decode_g1_raw::<Bls12381>(&raw).unwrap(), pt);
  }
  let bls_inf = g1_raw_bytes::<Bls12381>(ark_bls12_381::G1Affine::identity());
  assert_eq!(bls_inf[0], 0x40);
  assert!(bls_inf[1..].iter().all(|&b| b == 0));

  // BLS12-381 non-subgroup torsion point (0, 2) lies on y^2 = x^3 + 4 but NOT
  // in the prime-order subgroup r — decode_g1_raw MUST reject it!
  let mut torsion_raw = vec![0u8; 96];
  torsion_raw[95] = 2;
  assert!(
    decode_g1_raw::<Bls12381>(&torsion_raw).is_err(),
    "BLS12-381 torsion point (0, 2) must be rejected"
  );

  // Canonical scalar rejection at r and r + 1.
  let bn_r = ark_bn254::Fr::MODULUS.to_bytes_be();
  assert!(
    decode_fr_be_canonical::<Bn254>(bn_r.as_slice().try_into().unwrap())
      .is_err()
  );
  let bls_r = ark_bls12_381::Fr::MODULUS.to_bytes_be();
  assert!(
    decode_fr_be_canonical::<Bls12381>(bls_r.as_slice().try_into().unwrap())
      .is_err()
  );
}

fn check_full_prove_verify_and_controls<C: KzgCurve>(num_outputs: usize) {
  let (scs_bytes, input_wires, public_inputs) =
    build_rich_scs::<C>(num_outputs);
  let scs = ScsFile::<C>::parse(&scs_bytes).unwrap();
  let domain = domain_size_for_scs(&scs).unwrap();
  let srs_len = (domain + 3).next_power_of_two();
  let srs = Srs::<C>::unsafe_dev_setup(srs_len, b"ix-native-plonk-unit-test");
  let accel = PlonkAccelerator::<C>::cpu();

  let (pk, vk) = setup(&scs, &srs, &accel).unwrap();
  let vk_sha = vk.sha256();
  let params = VerifierParams::<C>::from_srs(&srs);
  vk.check_anchors(&params).unwrap();

  // Round-trip VK & PK serialization.
  let vk_bytes = vk.to_bytes().unwrap();
  assert_eq!(VerifyingKey::<C>::from_bytes(&vk_bytes).unwrap(), vk);
  let pk_bytes = pk.to_bytes().unwrap();
  let pk_round = ProvingKey::<C>::from_bytes(&pk_bytes).unwrap();
  assert_eq!(pk_round.vk, vk);

  // Prove with two different seeds (verifies randomized ZK blinding).
  let (proof_a, timings_a) = prove_with_seed(
    &scs,
    &pk,
    &input_wires,
    &public_inputs,
    &accel,
    [0x11u8; 32],
  )
  .unwrap();
  let (proof_b, _) = prove_with_seed(
    &scs,
    &pk,
    &input_wires,
    &public_inputs,
    &accel,
    [0x22u8; 32],
  )
  .unwrap();
  assert_ne!(proof_a.lro, proof_b.lro, "blinding should randomize commitments");
  assert_ne!(proof_a.bsb22_commitments, proof_b.bsb22_commitments);
  assert!(timings_a.total_ms >= 0.0);

  // Also test binary witness path + OS RNG path.
  let wrapped_inputs: Vec<CurveScalar<C>> =
    input_wires.iter().copied().map(CurveScalar::new).collect();
  let bin_witness =
    serialize_binary_witness::<C>(scs.publics, &wrapped_inputs).unwrap();
  let (proof_os, _) =
    prove_binary_witness(&scs, &pk, &bin_witness, &public_inputs, &accel)
      .unwrap();

  // Verify native proof, serialized native bytes, and MarshalSolidity bytes.
  verify(&vk, &vk_sha, &proof_a, &public_inputs).unwrap();
  verify(&vk, &vk_sha, &proof_b, &public_inputs).unwrap();
  verify(&vk, &vk_sha, &proof_os, &public_inputs).unwrap();

  let native_bytes = proof_a.to_native_bytes().unwrap();
  verify_native_bytes(&vk, &vk_sha, &native_bytes, &public_inputs).unwrap();

  let sol_bytes = proof_a.marshal_solidity();
  let expected_sol_len =
    9 * g1_raw_len::<C>() + 6 * 32 + (g1_raw_len::<C>() + 32);
  assert_eq!(sol_bytes.len(), expected_sol_len);
  verify_solidity_bytes(&vk, &vk_sha, &sol_bytes, &public_inputs).unwrap();

  // Pure-Rust Solidity verifier export checks.
  let sol_contract = export_solidity(&vk).unwrap();
  assert_eq!(sol_contract, export_solidity(&vk).unwrap());
  assert!(sol_contract.contains("contract PlonkVerifier"));
  assert!(
    sol_contract.contains(&format!("VK_DOMAIN_SIZE = {};", vk.domain_size))
  );
  assert!(sol_contract.contains(&format!(
    "VK_INDEX_COMMIT_API_0 = {};",
    vk.commitment_constraint_indexes[0]
  )));
  assert!(sol_contract.contains("VK_NB_CUSTOM_GATES = 1;"));
  let expected_shift = match C::CURVE {
    crate::kzg::curve::Curve::Bn254 => "VK_COSET_SHIFT = 5;",
    crate::kzg::curve::Curve::Bls12381 => "VK_COSET_SHIFT = 7;",
  };
  assert!(sol_contract.contains(expected_shift));
  // H-6 & M-4: verify exported Solidity checks returndatasize(), avoids
  // aliasing pairing output over input, and (for BLS12-381) copies unpadded
  // 48B X/Y of STATE_FOLDED_DIGESTS into batch_verify_multi_points transcript.
  assert!(sol_contract.contains("eq(returndatasize(), 0x20)"));
  match C::CURVE {
    crate::kzg::curve::Curve::Bn254 => {
      assert!(sol_contract.contains("eq(returndatasize(), 0x40)"));
      assert!(sol_contract.contains("eq(mload(out), 1)"));
    },
    crate::kzg::curve::Curve::Bls12381 => {
      assert!(sol_contract.contains("eq(returndatasize(), 0x80)"));
      assert!(sol_contract.contains(
        "mcopy(mPtr, add(state, add(STATE_FOLDED_DIGESTS, 0x10)), 0x30)"
      ));
      assert!(sol_contract.contains(
        "mcopy(add(mPtr, 0x30), add(state, add(STATE_FOLDED_DIGESTS, 0x50)), 0x30)"
      ));
      assert!(sol_contract.contains(
        "mstore(add(state, STATE_SUCCESS), eq(mload(add(mPtr, 0x300)), 1))"
      ));
      assert!(
        !sol_contract
          .contains("staticcall(gas(), BLS12_PAIR, mPtr, 0x300, mPtr, 0x20)")
      );
    },
  }

  // Disk persistence round-trip (`prepare_to_dir` + `NativeProver::open`).
  let dir = std::env::temp_dir()
    .join(format!("ix-native-plonk-prep-{}-{num_outputs}", C::NAME));
  let _ = fs::remove_dir_all(&dir);
  fs::create_dir_all(&dir).unwrap();
  let scs_path = dir.join("circuit.ixscs");
  fs::write(&scs_path, &scs_bytes).unwrap();
  let prep_dir = dir.join("prepared");
  let manifest =
    prepare_to_dir(&scs_path, &srs, "dev-srs-blake3", &prep_dir, &accel)
      .unwrap();
  assert_eq!(manifest.format, NATIVE_MANIFEST_FORMAT);
  assert_eq!(manifest.outputs, num_outputs);
  let prover =
    NativeProver::<C>::open(&prep_dir, &scs_path, &manifest, accel).unwrap();
  let bundle = prover.prove(&input_wires, &public_inputs).unwrap();
  verify_native_bytes(&vk, &vk_sha, &bundle.native, &public_inputs).unwrap();
  verify_solidity_bytes(&vk, &vk_sha, &bundle.solidity, &public_inputs)
    .unwrap();
  // Tampered prepared VK fails SHA-256 pin in `NativeProver::open`.
  let mut tampered_manifest = manifest.clone();
  tampered_manifest.vk_sha256 = "f".repeat(64);
  assert!(
    NativeProver::<C>::open(&prep_dir, &scs_path, &tampered_manifest, accel)
      .is_err()
  );
  let _ = fs::remove_dir_all(&dir);

  // =========================================================================
  // 8/8+ NEGATIVE CONTROLS (all MUST be strictly rejected!)
  // =========================================================================
  let shift_g1 = |p: G1AffineOf<C>| -> G1AffineOf<C> {
    (G1ProjectiveOf::<C>::from(p) + G1ProjectiveOf::<C>::generator())
      .into_affine()
  };

  // Control 1: Wrong public input (both verifier AND prover reject).
  let mut bad_pub = public_inputs.clone();
  bad_pub[0] += C::FR_ONE;
  assert!(verify(&vk, &vk_sha, &proof_a, &bad_pub).is_err());
  assert!(verify_solidity_bytes(&vk, &vk_sha, &sol_bytes, &bad_pub).is_err());
  assert!(prove(&scs, &pk, &input_wires, &bad_pub, &accel).is_err());
  let mut bad_witness_pub = input_wires.clone();
  bad_witness_pub[0] += C::FR_ONE;
  assert!(prove(&scs, &pk, &bad_witness_pub, &bad_pub, &accel).is_err());

  // Control 2: Tampered wire commitment (L / R / O).
  for idx in 0..3 {
    let mut bad = proof_a.clone();
    bad.lro[idx] = shift_g1(bad.lro[idx]);
    assert!(verify(&vk, &vk_sha, &bad, &public_inputs).is_err());
    assert!(
      verify_solidity_bytes(
        &vk,
        &vk_sha,
        &bad.marshal_solidity(),
        &public_inputs
      )
      .is_err()
    );
  }

  // Control 3: Tampered grand-product commitment Z.
  let mut bad_z = proof_a.clone();
  bad_z.z = shift_g1(bad_z.z);
  assert!(verify(&vk, &vk_sha, &bad_z, &public_inputs).is_err());
  assert!(
    verify_solidity_bytes(
      &vk,
      &vk_sha,
      &bad_z.marshal_solidity(),
      &public_inputs
    )
    .is_err()
  );

  // Control 4: Tampered quotient commitment H0 / H1 / H2.
  for idx in 0..3 {
    let mut bad_h = proof_a.clone();
    bad_h.h[idx] = shift_g1(bad_h.h[idx]);
    assert!(verify(&vk, &vk_sha, &bad_h, &public_inputs).is_err());
    assert!(
      verify_solidity_bytes(
        &vk,
        &vk_sha,
        &bad_h.marshal_solidity(),
        &public_inputs
      )
      .is_err()
    );
  }

  // Control 5: Tampered BSB22 commitment (also invalidates gamma = hash_fr(C_bsb22)!).
  let mut bad_bsb = proof_a.clone();
  bad_bsb.bsb22_commitments[0] = shift_g1(bad_bsb.bsb22_commitments[0]);
  assert!(verify(&vk, &vk_sha, &bad_bsb, &public_inputs).is_err());
  assert!(
    verify_solidity_bytes(
      &vk,
      &vk_sha,
      &bad_bsb.marshal_solidity(),
      &public_inputs
    )
    .is_err()
  );

  // Control 6: Tampered claimed opening (r(ζ), L(ζ), S1(ζ), Qcp(ζ), Z(ωζ)).
  for idx in [0usize, 1, 4, 6] {
    let mut bad_eval = proof_a.clone();
    bad_eval.claimed_values[idx] += C::FR_ONE;
    assert!(verify(&vk, &vk_sha, &bad_eval, &public_inputs).is_err());
    if idx > 0 {
      assert!(
        verify_solidity_bytes(
          &vk,
          &vk_sha,
          &bad_eval.marshal_solidity(),
          &public_inputs
        )
        .is_err()
      );
    }
  }
  let mut bad_zwz = proof_a.clone();
  bad_zwz.z_shifted_eval += C::FR_ONE;
  assert!(verify(&vk, &vk_sha, &bad_zwz, &public_inputs).is_err());
  assert!(
    verify_solidity_bytes(
      &vk,
      &vk_sha,
      &bad_zwz.marshal_solidity(),
      &public_inputs
    )
    .is_err()
  );

  // Control 7: Wrong gamma challenge / tampered KZG opening witness.
  let mut bad_w = proof_a.clone();
  bad_w.w_zeta = shift_g1(bad_w.w_zeta);
  assert!(verify(&vk, &vk_sha, &bad_w, &public_inputs).is_err());
  let mut bad_wo = proof_a.clone();
  bad_wo.w_zeta_omega = shift_g1(bad_wo.w_zeta_omega);
  assert!(verify(&vk, &vk_sha, &bad_wo, &public_inputs).is_err());
  // Also directly test that forging a wrong gamma into the post-commitment
  // wire while keeping C_bsb22 fixed breaks the commitment-injection constraint.
  let pre_state = solve_pre_commitment(&scs, &input_wires).unwrap();
  let wrong_gamma =
    hash_fr_bsb22::<C>(proof_a.bsb22_commitments[0]) + C::FR_ONE;
  let solved_wrong_gamma =
    solve_post_commitment(&scs, pre_state, wrong_gamma).unwrap();
  assert_ne!(
    solved_wrong_gamma[scs.gamma as usize],
    hash_fr_bsb22::<C>(proof_a.bsb22_commitments[0])
  );
  // Replacing C_bsb22 with a different commitment changes hash_fr(C_bsb22),
  // which fails the PI_commit algebraic identity in verification.
  let mut wrong_gamma_proof = proof_a.clone();
  wrong_gamma_proof.bsb22_commitments[0] = proof_b.bsb22_commitments[0];
  assert!(verify(&vk, &vk_sha, &wrong_gamma_proof, &public_inputs).is_err());

  // Control 8: Wrong trusted VK SHA-256 digest.
  let mut bad_vk_sha = vk_sha;
  bad_vk_sha[0] ^= 0x01;
  assert!(verify(&vk, &bad_vk_sha, &proof_a, &public_inputs).is_err());
  assert!(
    verify_native_bytes(&vk, &bad_vk_sha, &native_bytes, &public_inputs)
      .is_err()
  );
  assert!(
    verify_solidity_bytes(&vk, &bad_vk_sha, &sol_bytes, &public_inputs)
      .is_err()
  );

  // Control 9: Bad proof length (truncated & extended, native & Solidity).
  assert!(
    verify_native_bytes(
      &vk,
      &vk_sha,
      &native_bytes[..native_bytes.len() - 1],
      &public_inputs
    )
    .is_err()
  );
  let mut ext_native = native_bytes.clone();
  ext_native.push(0);
  assert!(
    verify_native_bytes(&vk, &vk_sha, &ext_native, &public_inputs).is_err()
  );
  assert!(
    verify_solidity_bytes(
      &vk,
      &vk_sha,
      &sol_bytes[..sol_bytes.len() - 1],
      &public_inputs
    )
    .is_err()
  );
  let mut ext_sol = sol_bytes.clone();
  ext_sol.push(0);
  assert!(
    verify_solidity_bytes(&vk, &vk_sha, &ext_sol, &public_inputs).is_err()
  );
}

#[test]
fn bn254_full_prove_verify_solidity_and_negative_controls_outputs_0() {
  check_full_prove_verify_and_controls::<Bn254>(0);
}

#[test]
fn bn254_setup_and_prepare_reject_deferred_outputs_18() {
  let (scs_bytes, input_wires, public_inputs) = build_rich_scs::<Bn254>(18);
  let scs = ScsFile::<Bn254>::parse(&scs_bytes).unwrap();
  assert_eq!(scs.outputs.len(), 18);
  let domain = domain_size_for_scs(&scs).unwrap();
  let srs_len = (domain + 3).next_power_of_two();
  let srs = Srs::<Bn254>::unsafe_dev_setup(srs_len, b"ix-native-plonk-out18");
  let accel = PlonkAccelerator::<Bn254>::cpu();

  // `setup` MUST reject deferred `scs.outputs` fail-closed.
  let err_setup = setup(&scs, &srs, &accel).unwrap_err();
  assert!(
    err_setup.contains("scs.outputs") && err_setup.contains("outputs == 0"),
    "unexpected setup error for BN254 outputs == 18: {err_setup}"
  );

  // `prepare_to_dir` MUST also reject deferred `scs.outputs` fail-closed.
  let dir = std::env::temp_dir().join("ix-native-plonk-reject-bn254-out18");
  let _ = fs::remove_dir_all(&dir);
  fs::create_dir_all(&dir).unwrap();
  let scs_path = dir.join("circuit.ixscs");
  fs::write(&scs_path, &scs_bytes).unwrap();
  let prep_dir = dir.join("prepared");
  let err_prep =
    prepare_to_dir(&scs_path, &srs, "dev-srs-blake3", &prep_dir, &accel)
      .unwrap_err();
  assert!(
    err_prep.contains("scs.outputs") && err_prep.contains("outputs == 0"),
    "unexpected prepare_to_dir error for BN254 outputs == 18: {err_prep}"
  );
  assert!(!prep_dir.exists(), "failed prepare_to_dir must not write artifacts");
  let _ = fs::remove_dir_all(&dir);

  // Defense-in-depth: `prove` also refuses an SCS with deferred outputs even
  // if paired with a valid PK of matching shape.
  let (scs0_bytes, _, _) = build_rich_scs::<Bn254>(0);
  let scs0 = ScsFile::<Bn254>::parse(&scs0_bytes).unwrap();
  let (pk0, _) = setup(&scs0, &srs, &accel).unwrap();
  assert!(prove(&scs, &pk0, &input_wires, &public_inputs, &accel).is_err());
}

#[test]
fn bls12_381_full_prove_verify_solidity_and_negative_controls_outputs_0() {
  check_full_prove_verify_and_controls::<Bls12381>(0);
}

#[test]
fn bls12_381_setup_and_prepare_reject_deferred_outputs_22() {
  let (scs_bytes, input_wires, public_inputs) = build_rich_scs::<Bls12381>(22);
  let scs = ScsFile::<Bls12381>::parse(&scs_bytes).unwrap();
  assert_eq!(scs.outputs.len(), 22);
  let domain = domain_size_for_scs(&scs).unwrap();
  let srs_len = (domain + 3).next_power_of_two();
  let srs =
    Srs::<Bls12381>::unsafe_dev_setup(srs_len, b"ix-native-plonk-out22");
  let accel = PlonkAccelerator::<Bls12381>::cpu();

  // `setup` MUST reject deferred `scs.outputs` fail-closed.
  let err_setup = setup(&scs, &srs, &accel).unwrap_err();
  assert!(
    err_setup.contains("scs.outputs") && err_setup.contains("outputs == 0"),
    "unexpected setup error for BLS12-381 outputs == 22: {err_setup}"
  );

  // `prepare_to_dir` MUST also reject deferred `scs.outputs` fail-closed.
  let dir = std::env::temp_dir().join("ix-native-plonk-reject-bls12-381-out22");
  let _ = fs::remove_dir_all(&dir);
  fs::create_dir_all(&dir).unwrap();
  let scs_path = dir.join("circuit.ixscs");
  fs::write(&scs_path, &scs_bytes).unwrap();
  let prep_dir = dir.join("prepared");
  let err_prep =
    prepare_to_dir(&scs_path, &srs, "dev-srs-blake3", &prep_dir, &accel)
      .unwrap_err();
  assert!(
    err_prep.contains("scs.outputs") && err_prep.contains("outputs == 0"),
    "unexpected prepare_to_dir error for BLS12-381 outputs == 22: {err_prep}"
  );
  assert!(!prep_dir.exists(), "failed prepare_to_dir must not write artifacts");
  let _ = fs::remove_dir_all(&dir);

  // Defense-in-depth: `prove` also refuses an SCS with deferred outputs.
  let (scs0_bytes, _, _) = build_rich_scs::<Bls12381>(0);
  let scs0 = ScsFile::<Bls12381>::parse(&scs0_bytes).unwrap();
  let (pk0, _) = setup(&scs0, &srs, &accel).unwrap();
  assert!(prove(&scs, &pk0, &input_wires, &public_inputs, &accel).is_err());
}

#[test]
fn prover_rejects_malformed_pk_commitment_row_at_runtime() {
  let (scs_bytes, input_wires, public_inputs) = build_rich_scs::<Bn254>(0);
  let scs = ScsFile::<Bn254>::parse(&scs_bytes).unwrap();
  let domain = domain_size_for_scs(&scs).unwrap();
  let srs = Srs::<Bn254>::unsafe_dev_setup(
    (domain + 3).next_power_of_two(),
    b"ix-native-plonk-m8-test",
  );
  let accel = PlonkAccelerator::<Bn254>::cpu();
  let (pk, _) = setup(&scs, &srs, &accel).unwrap();

  // Mismatched commitment_constraint_index must return Err (never rely on debug_assert!).
  let mut bad_idx_pk = pk.clone();
  bad_idx_pk.vk.commitment_constraint_indexes[0] += 1;
  let err =
    prove(&scs, &bad_idx_pk, &input_wires, &public_inputs, &accel).unwrap_err();
  assert!(
    err.contains("commitment_constraint_index"),
    "unexpected error: {err}"
  );

  // Colliding commit_row >= domain_size - 1 must return Err cleanly.
  let mut bad_dom_pk = pk;
  bad_dom_pk.vk.domain_size = scs.publics + scs.pre + scs.commits.len() + 1;
  let err_dom =
    prove(&scs, &bad_dom_pk, &input_wires, &public_inputs, &accel).unwrap_err();
  assert!(err_dom.contains("blinding row"), "unexpected error: {err_dom}");
}

#[test]
fn bls12_381_verifier_rejects_non_subgroup_torsion_point_in_proof() {
  let (scs_bytes, input_wires, public_inputs) = build_rich_scs::<Bls12381>(0);
  let scs = ScsFile::<Bls12381>::parse(&scs_bytes).unwrap();
  let domain = domain_size_for_scs(&scs).unwrap();
  let srs = Srs::<Bls12381>::unsafe_dev_setup(
    (domain + 3).next_power_of_two(),
    b"ix-native-plonk-torsion-test",
  );
  let accel = PlonkAccelerator::<Bls12381>::cpu();
  let (pk, vk) = setup(&scs, &srs, &accel).unwrap();
  let vk_sha = vk.sha256();
  let (mut proof, _) = prove_with_seed(
    &scs,
    &pk,
    &input_wires,
    &public_inputs,
    &accel,
    [0x33u8; 32],
  )
  .unwrap();

  // Point (0, 2) on BLS12-381 E(Fq): y^2 = 4 = x^3 + 4, NOT in prime-order G1!
  let torsion = ark_bls12_381::G1Affine::new_unchecked(
    ark_bls12_381::Fq::from(0u64),
    ark_bls12_381::Fq::from(2u64),
  );
  assert!(torsion.is_on_curve());
  assert!(!torsion.is_in_correct_subgroup_assuming_on_curve());

  // Direct API rejects torsion point.
  proof.lro[0] = torsion;
  assert!(verify(&vk, &vk_sha, &proof, &public_inputs).is_err());

  // Solidity wire format rejects torsion point.
  let bad_sol = proof.marshal_solidity();
  assert!(
    verify_solidity_bytes(&vk, &vk_sha, &bad_sol, &public_inputs).is_err()
  );
}

#[test]
fn solver_detects_unsatisfied_pre_and_post_gates() {
  let (scs_bytes, mut bad_inputs, _) = build_rich_scs::<Bn254>(0);
  let scs = ScsFile::<Bn254>::parse(&scs_bytes).unwrap();
  // Break pub0 + pub1 == x * y + 5.
  bad_inputs[0] += ark_bn254::Fr::from(1u64);
  assert!(solve_pre_commitment(&scs, &bad_inputs).is_err());

  // Verify `batch_invert_in_place` rejects a zero denominator cleanly.
  let mut vals = vec![
    ark_bn254::Fr::from(3u64),
    ark_bn254::Fr::from(0u64),
    ark_bn254::Fr::from(5u64),
  ];
  assert!(solver::batch_invert_in_place::<Bn254>(&mut vals).is_err());
}

#[test]
fn dev_srs_never_emits_unmarked_plonk_solidity_and_ceremony_emits_clean() {
  use crate::kzg::setup::SetupClass;
  use crate::kzg::srs::filecoin::{
    FILECOIN_PREFIX_2P8_FIXTURE, FILECOIN_PREFIX_2P8_MANIFEST_BLAKE3,
    load_filecoin_cache,
  };

  // Development BN254 SRS: marked header, renamed contract, `.DEV_INSECURE.sol`.
  let (bn_scs_bytes, _, _) = build_rich_scs::<Bn254>(0);
  let bn_scs = ScsFile::<Bn254>::parse(&bn_scs_bytes).unwrap();
  let bn_domain = domain_size_for_scs(&bn_scs).unwrap();
  let dev_srs = Srs::<Bn254>::unsafe_dev_setup(
    (bn_domain + 3).next_power_of_two(),
    b"dev-sol-guard-bn254",
  );
  let (_, dev_vk) =
    setup(&bn_scs, &dev_srs, &PlonkAccelerator::<Bn254>::cpu()).unwrap();
  assert_eq!(dev_vk.setup_class(), SetupClass::Development);
  let dev_sol = export_solidity(&dev_vk).unwrap();
  assert!(dev_sol.starts_with(solidity::DEV_SOLIDITY_HEADER));
  assert!(
    dev_sol.contains("contract PlonkVerifier_DEV_INSECURE_DO_NOT_DEPLOY {")
  );
  assert!(!dev_sol.contains("contract PlonkVerifier {"));
  assert_eq!(
    solidity_filename_for_vk(&dev_vk),
    "PlonkVerifier.DEV_INSECURE.sol"
  );

  // Ceremony BLS12-381 SRS (Filecoin): unmarked `PlonkVerifier` & filename.
  let (bls_scs_bytes, _, _) = build_rich_scs::<Bls12381>(0);
  let bls_scs = ScsFile::<Bls12381>::parse(&bls_scs_bytes).unwrap();
  let bls_domain = domain_size_for_scs(&bls_scs).unwrap();
  let fixture_dir =
    Path::new(env!("CARGO_MANIFEST_DIR")).join(FILECOIN_PREFIX_2P8_FIXTURE);
  let fc_srs = load_filecoin_cache(
    &fixture_dir,
    FILECOIN_PREFIX_2P8_MANIFEST_BLAKE3,
    (bls_domain + 3).next_power_of_two(),
  )
  .unwrap();
  let (_, fc_vk) =
    setup(&bls_scs, &fc_srs, &PlonkAccelerator::<Bls12381>::cpu()).unwrap();
  assert_eq!(fc_vk.setup_class(), SetupClass::Filecoin);
  let fc_sol = export_solidity(&fc_vk).unwrap();
  assert!(!fc_sol.contains("DEV_INSECURE"));
  assert!(fc_sol.contains("contract PlonkVerifier {"));
  assert_eq!(solidity_filename_for_vk(&fc_vk), "Bls12381PlonkVerifier.sol");
}

#[test]
fn curve_specific_solidity_exporters_and_vk_validate_structure_enforce_bounds()
{
  // BN254 VK
  let (bn_scs_bytes, _, _) = build_rich_scs::<Bn254>(0);
  let bn_scs = ScsFile::<Bn254>::parse(&bn_scs_bytes).unwrap();
  let bn_domain = domain_size_for_scs(&bn_scs).unwrap();
  let bn_srs = Srs::<Bn254>::unsafe_dev_setup(
    (bn_domain + 3).next_power_of_two(),
    b"n2-n8-bn254",
  );
  let (_, bn_vk) =
    setup(&bn_scs, &bn_srs, &PlonkAccelerator::<Bn254>::cpu()).unwrap();

  // BLS12-381 VK
  let (bls_scs_bytes, _, _) = build_rich_scs::<Bls12381>(0);
  let bls_scs = ScsFile::<Bls12381>::parse(&bls_scs_bytes).unwrap();
  let bls_domain = domain_size_for_scs(&bls_scs).unwrap();
  let bls_srs = Srs::<Bls12381>::unsafe_dev_setup(
    (bls_domain + 3).next_power_of_two(),
    b"n2-n8-bls12-381",
  );
  let (_, bls_vk) =
    setup(&bls_scs, &bls_srs, &PlonkAccelerator::<Bls12381>::cpu()).unwrap();

  // N-2: Direct curve-specific exporters must enforce VK structure and nc == 1.
  {
    let mut zero_qcp = bn_vk.clone();
    zero_qcp.qcp.clear();
    zero_qcp.commitment_constraint_indexes.clear();
    assert!(export_bn254_solidity(&zero_qcp).is_err());

    let mut two_qcp = bn_vk.clone();
    two_qcp.qcp.push(bn_vk.qcp[0]);
    two_qcp
      .commitment_constraint_indexes
      .push(bn_vk.commitment_constraint_indexes[0]);
    assert!(export_bn254_solidity(&two_qcp).is_err());

    let mut inf_g2 = bn_vk.clone();
    inf_g2.g2 = ark_bn254::G2Affine::identity();
    inf_g2.tau_g2 = ark_bn254::G2Affine::identity();
    assert!(export_bn254_solidity(&inf_g2).is_err());

    let mut inf_g1 = bn_vk.clone();
    inf_g1.g1 = ark_bn254::G1Affine::identity();
    assert!(export_bn254_solidity(&inf_g1).is_err());
  }
  {
    let mut zero_qcp = bls_vk.clone();
    zero_qcp.qcp.clear();
    zero_qcp.commitment_constraint_indexes.clear();
    assert!(export_bls12_381_solidity(&zero_qcp).is_err());

    let mut two_qcp = bls_vk.clone();
    two_qcp.qcp.push(bls_vk.qcp[0]);
    two_qcp
      .commitment_constraint_indexes
      .push(bls_vk.commitment_constraint_indexes[0]);
    assert!(export_bls12_381_solidity(&two_qcp).is_err());

    let mut inf_g2 = bls_vk.clone();
    inf_g2.g2 = ark_bls12_381::G2Affine::identity();
    inf_g2.tau_g2 = ark_bls12_381::G2Affine::identity();
    assert!(export_bls12_381_solidity(&inf_g2).is_err());
  }

  // N-8: num_public_inputs >= domain_size must be rejected even when
  // commitment_constraint_indexes is empty.
  let mut bad_pub_vk = bn_vk.clone();
  bad_pub_vk.qcp.clear();
  bad_pub_vk.commitment_constraint_indexes.clear();
  bad_pub_vk.num_public_inputs = bad_pub_vk.domain_size;
  assert!(bad_pub_vk.validate_structure().is_err());
  bad_pub_vk.num_public_inputs = bad_pub_vk.domain_size - 1;
  assert!(bad_pub_vk.validate_structure().is_ok());
}

#[test]
fn solver_handles_post_commitment_intra_unit_deps_and_false_singleton_cycles() {
  use ark_bn254::Fr;
  use ark_ff::Field;

  const C_POS1: u32 = 0;
  const C_NEG1: u32 = 1;
  const C_POS2: u32 = 2;
  let coeffs = vec![Fr::from(1u64), -Fr::from(1u64), Fr::from(2u64)];

  // Case 1: Quotient intra-unit dependency (`q1 = x / gamma`, `q2 = x / q1`)
  // AND acyclic singleton-unit-singleton (`q1 -> a -> q3`, where `q1, q2, q3`
  // start in the same Quotients unit).
  // Wires:
  //   0: pub0 = 6 (input)
  //   1: x = 12 (input, committed)
  //   2: gamma (challenge)
  //   3: q1 = x / gamma          (gate 1: q1 * gamma - x = 0)
  //   4: q2 = x / q1             (gate 2: q2 * q1 - x = 0)  [intra-unit dep on q1]
  //   5: a  = q1 + 2*pub0        (gate 3: q1 + 2*pub0 - a = 0) [singleton]
  //   6: q3 = a / gamma          (gate 4: q3 * gamma - a = 0)  [unit dep on a]
  //   7: c1 = pub0 + q2          (gate 5: pub0 + q2 - c1 = 0)  [chain wire 0]
  //   8: c2 = c1 + 2*c3          (gate 6: c1 + 2*c3 - c2 = 0)  [forward intra-chain dep!]
  //   9: c3 = a + 2*pub0         (gate 7: a + 2*pub0 - c3 = 0) [chain wire 2, but base=a!]
  // Notice gate order puts `a` (wire 5) FIRST in post-commit gates so DFS
  // starts at singleton `a` -> enters Quotients unit `{q1, q2, q3}` -> sees
  // `q3` depends on `a` (false singleton-unit cycle!) AND `q2` depends on `q1`!
  let gates = vec![
    // Gate 0 (pre): 2*pub0 - x = 0
    PackedGate {
      a: 0,
      b: 0,
      c: 1,
      sel: SEL_L | SEL_O,
      alpha_id: C_POS2,
      beta_id: C_POS1,
      omega_id: C_NEG1,
      qc: 0,
    },
    // Gate 1 (post): singleton `a = q1 + 2*pub0` (placed first so root = a)
    PackedGate {
      a: 3,
      b: 0,
      c: 5,
      sel: SEL_L | SEL_R | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_POS2,
      omega_id: C_NEG1,
      qc: 0,
    },
    // Gate 2 (post): quotient `q1 * gamma - x = 0`
    PackedGate {
      a: 3,
      b: 2,
      c: 1,
      sel: SEL_M | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_POS1,
      omega_id: C_NEG1,
      qc: 0,
    },
    // Gate 3 (post): quotient `q2 * q1 - x = 0` (depends on q1 in same batch!)
    PackedGate {
      a: 4,
      b: 3,
      c: 1,
      sel: SEL_M | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_POS1,
      omega_id: C_NEG1,
      qc: 0,
    },
    // Gate 4 (post): quotient `q3 * gamma - a = 0` (depends on singleton `a`!)
    PackedGate {
      a: 6,
      b: 2,
      c: 5,
      sel: SEL_M | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_POS1,
      omega_id: C_NEG1,
      qc: 0,
    },
    // Gate 5 (post): chain `c1 = pub0 + 1*q2` (link pred = pub0, other = q2)
    PackedGate {
      a: 0,
      b: 4,
      c: 7,
      sel: SEL_L | SEL_R | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_POS1,
      omega_id: C_NEG1,
      qc: 0,
    },
    // Gate 6 (post): chain `c2 = c1 + 2*c3` (link pred = c1, forward other = c3!)
    PackedGate {
      a: 7,
      b: 9,
      c: 8,
      sel: SEL_L | SEL_R | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_POS2,
      omega_id: C_NEG1,
      qc: 0,
    },
    // Gate 7 (post): chain `c3 = c2?` No, make `c3` part of same chain? Wait:
    // if `c3 = c1 + 2*a` -> `c2 = c1 + 2*c3` is already acyclic; to put `c3` in
    // the SAME chain segment AFTER `c2`, `c3` would depend on `c2` (which IS a
    // real cycle with `c2` depending on `c3`!). Instead, test an acyclic
    // `singleton -> chain -> singleton` false cycle:
    //   c1 = pub0 + 2*q1   (chain wire 0, base = pub0)
    //   s_mid = c1 + 2*pub0 (singleton depending on c1)
    //   c2 = c1 + 2*s_mid  (chain wire 1, depending on s_mid -> false cycle!)
    PackedGate {
      a: 7,
      b: 0,
      c: 9,
      sel: SEL_L | SEL_R | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_POS2,
      omega_id: C_NEG1,
      qc: 0,
    },
  ];
  let hints = vec![
    WireHint::Input,             // 0: pub0
    WireHint::Input,             // 1: x
    WireHint::Challenge,         // 2: gamma
    WireHint::Solve { gate: 2 }, // 3: q1
    WireHint::Solve { gate: 3 }, // 4: q2
    WireHint::Solve { gate: 1 }, // 5: a
    WireHint::Solve { gate: 4 }, // 6: q3
    WireHint::Solve { gate: 5 }, // 7: c1
    WireHint::Solve { gate: 6 }, // 8: c2
    WireHint::Solve { gate: 7 }, // 9: s_mid = c1 + 2*pub0
  ];
  let builder = ScsBuilder::<Bn254> {
    publics: 1,
    wires: hints.len(),
    pre: 1,
    gamma: 2,
    beta: 5,
    outputs: vec![],
    coeffs: coeffs.clone(),
    gates,
    commits: vec![1],
    hints,
    tables: vec![
      Table { name: "root".into(), cell_base: 0, rows: 1, width: 1 },
      Table { name: "witness".into(), cell_base: 1, rows: 1, width: 1 },
    ],
  };
  let scs = ScsFile::<Bn254>::parse(&builder.encode()).unwrap();
  let pub0 = Fr::from(6u64);
  let x = Fr::from(12u64);
  let gamma = Fr::from(3u64);
  let pre = solve_pre_commitment(&scs, &[pub0, x]).unwrap();
  let wires = solve_post_commitment(&scs, pre, gamma).unwrap();

  let q1 = x * gamma.inverse().unwrap();
  let q2 = x * q1.inverse().unwrap();
  let a = q1 + Fr::from(2u64) * pub0;
  let q3 = a * gamma.inverse().unwrap();
  let c1 = pub0 + q2;
  let s_mid = c1 + Fr::from(2u64) * pub0;
  let c2 = c1 + Fr::from(2u64) * s_mid;
  assert_eq!(wires[3], q1);
  assert_eq!(wires[4], q2);
  assert_eq!(wires[5], a);
  assert_eq!(wires[6], q3);
  assert_eq!(wires[7], c1);
  assert_eq!(wires[8], c2);
  assert_eq!(wires[9], s_mid);

  // Case 2: Genuine cycle (`w3 = w4 + 1`, `w4 = w3 + 1`) must still error cleanly.
  let cyc_gates = vec![
    PackedGate {
      a: 0,
      b: 0,
      c: 1,
      sel: SEL_L | SEL_O,
      alpha_id: C_POS2,
      beta_id: C_POS1,
      omega_id: C_NEG1,
      qc: 0,
    },
    PackedGate {
      a: 4,
      b: 0,
      c: 3,
      sel: SEL_L | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_POS1,
      omega_id: C_NEG1,
      qc: 1,
    },
    PackedGate {
      a: 3,
      b: 0,
      c: 4,
      sel: SEL_L | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_POS1,
      omega_id: C_NEG1,
      qc: 1,
    },
  ];
  let cyc_hints = vec![
    WireHint::Input,
    WireHint::Input,
    WireHint::Challenge,
    WireHint::Solve { gate: 1 },
    WireHint::Solve { gate: 2 },
  ];
  let cyc_scs = ScsFile::<Bn254>::parse(
    &ScsBuilder::<Bn254> {
      publics: 1,
      wires: cyc_hints.len(),
      pre: 1,
      gamma: 2,
      beta: 3,
      outputs: vec![],
      coeffs,
      gates: cyc_gates,
      commits: vec![1],
      hints: cyc_hints,
      tables: vec![
        Table { name: "root".into(), cell_base: 0, rows: 1, width: 1 },
        Table { name: "witness".into(), cell_base: 1, rows: 1, width: 1 },
      ],
    }
    .encode(),
  )
  .unwrap();
  let pre_cyc = solve_pre_commitment(&cyc_scs, &[pub0, x]).unwrap();
  let err = solve_post_commitment(&cyc_scs, pre_cyc, gamma).unwrap_err();
  assert!(err.contains("cyclic"), "unexpected cycle error: {err}");
}

#[test]
fn parse_hex_digest_rejects_utf8_non_ascii_and_plus_sign() {
  // 32 × 2-byte UTF-8 character 'é' = 64 bytes; must return Err, never panic!
  let non_ascii_64 = "é".repeat(32);
  assert_eq!(non_ascii_64.len(), 64);
  assert!(parse_hex_digest(&non_ascii_64).is_err());

  // Leading '+' accepted by raw u8::from_str_radix("+f", 16) must be rejected!
  let mut plus_hex = "00".repeat(32);
  plus_hex.replace_range(0..2, "+f");
  assert!(parse_hex_digest(&plus_hex).is_err());

  // Valid lowercase/uppercase hex still parses cleanly.
  let valid = format!("{}{}", "ab".repeat(16), "CD".repeat(16));
  let parsed = parse_hex_digest(&valid).unwrap();
  assert_eq!(parsed[0], 0xab);
  assert_eq!(parsed[31], 0xcd);
}

fn check_binary_witness_and_disk_artifact_tampering<C: KzgCurve>() {
  use super::solver::parse_binary_witness;

  let (scs_bytes, input_wires, public_inputs) = build_rich_scs::<C>(0);
  let scs = ScsFile::<C>::parse(&scs_bytes).unwrap();
  let domain = domain_size_for_scs(&scs).unwrap();
  let srs_len = (domain + 3).next_power_of_two();
  let srs = Srs::<C>::unsafe_dev_setup(srs_len, b"ix-native-witness-tamper");
  let accel = PlonkAccelerator::<C>::cpu();
  let (pk, vk) = setup(&scs, &srs, &accel).unwrap();
  let vk_sha = vk.sha256();

  let wrapped: Vec<CurveScalar<C>> =
    input_wires.iter().copied().map(CurveScalar::new).collect();
  let good_witness =
    serialize_binary_witness::<C>(scs.publics, &wrapped).unwrap();

  // Baseline valid binary witness parses and proves cleanly.
  let parsed =
    parse_binary_witness::<C>(&good_witness, scs.publics, scs.cells).unwrap();
  assert_eq!(parsed, input_wires);
  let (proof, _) =
    prove_binary_witness(&scs, &pk, &good_witness, &public_inputs, &accel)
      .unwrap();
  let native_bytes = proof.to_native_bytes().unwrap();
  let sol_bytes = proof.marshal_solidity();
  verify_native_bytes(&vk, &vk_sha, &native_bytes, &public_inputs).unwrap();

  // 1. Truncated header (< 12 bytes) and empty witness rejected.
  for cut in [0usize, 4, 11] {
    assert!(
      parse_binary_witness::<C>(&good_witness[..cut], scs.publics, scs.cells)
        .is_err()
    );
    assert!(
      prove_binary_witness(
        &scs,
        &pk,
        &good_witness[..cut],
        &public_inputs,
        &accel
      )
      .is_err()
    );
  }

  // 2. Truncated wire payload and trailing byte rejected.
  for cut in [12usize, good_witness.len() - 32, good_witness.len() - 1] {
    assert!(
      prove_binary_witness(
        &scs,
        &pk,
        &good_witness[..cut],
        &public_inputs,
        &accel
      )
      .is_err(),
      "{}: accepted truncated witness ({cut})",
      C::NAME
    );
  }
  let mut trailing = good_witness.clone();
  trailing.push(0);
  assert!(
    prove_binary_witness(&scs, &pk, &trailing, &public_inputs, &accel).is_err()
  );

  // 3. Header count mismatches (`pub + sec != total`, wrong `publics`, wrong `total`).
  let mut bad_sum = good_witness.clone();
  bad_sum[4..8].copy_from_slice(&99u32.to_be_bytes());
  assert!(
    prove_binary_witness(&scs, &pk, &bad_sum, &public_inputs, &accel).is_err()
  );
  let mut bad_pub_hdr = good_witness.clone();
  bad_pub_hdr[0..4].copy_from_slice(&1u32.to_be_bytes());
  assert!(
    prove_binary_witness(&scs, &pk, &bad_pub_hdr, &public_inputs, &accel)
      .is_err()
  );

  // 4. Non-canonical field scalar (`Fr::MODULUS` and `0xff..ff`) in witness wire rejected.
  let r_be = C::Fr::MODULUS.to_bytes_be();
  let mut mod_word = [0u8; 32];
  mod_word[32 - r_be.len()..].copy_from_slice(&r_be);
  for bad_word in [mod_word, [0xffu8; 32]] {
    let mut non_canon = good_witness.clone();
    // Wire 2 is first private witness wire `x`.
    let off = 12 + 2 * 32;
    non_canon[off..off + 32].copy_from_slice(&bad_word);
    assert!(
      prove_binary_witness(&scs, &pk, &non_canon, &public_inputs, &accel)
        .is_err(),
      "{}: accepted non-canonical witness wire",
      C::NAME
    );
  }

  // 5. Corrupted private witness wire (`x -> x + 1`) fails pre-commitment gate solve.
  let mut bad_priv = wrapped;
  bad_priv[2] = CurveScalar::new(bad_priv[2].0 + C::FR_ONE);
  let bad_priv_bytes =
    serialize_binary_witness::<C>(scs.publics, &bad_priv).unwrap();
  assert!(
    prove_binary_witness(&scs, &pk, &bad_priv_bytes, &public_inputs, &accel)
      .is_err(),
    "{}: proved corrupted private witness",
    C::NAME
  );

  // 6. Wrong public input arity (1 or 3 instead of 2) rejected by native & Solidity verifiers.
  for bad_pubs in [
    vec![public_inputs[0]],
    vec![public_inputs[0], public_inputs[1], C::FR_ZERO],
  ] {
    assert!(verify(&vk, &vk_sha, &proof, &bad_pubs).is_err());
    assert!(
      verify_native_bytes(&vk, &vk_sha, &native_bytes, &bad_pubs).is_err()
    );
    assert!(
      verify_solidity_bytes(&vk, &vk_sha, &sol_bytes, &bad_pubs).is_err()
    );
  }

  // 7. Tampered prepared disk artifacts (`verifying-key.bin`, `proving-key.bin`,
  //    and `circuit.ixscs`) rejected fail-closed by `NativeProver::open`.
  let dir = std::env::temp_dir().join(format!(
    "ix-native-disk-tamper-{}-{}",
    C::NAME,
    std::process::id()
  ));
  let _ = fs::remove_dir_all(&dir);
  fs::create_dir_all(&dir).unwrap();
  let scs_path = dir.join("circuit.ixscs");
  fs::write(&scs_path, &scs_bytes).unwrap();
  let prep_dir = dir.join("prepared");
  let manifest =
    prepare_to_dir(&scs_path, &srs, "dev-srs-blake3", &prep_dir, &accel)
      .unwrap();

  // Tamper verifying-key.bin
  let vk_path = prep_dir.join("verifying-key.bin");
  let orig_vk = fs::read(&vk_path).unwrap();
  let mut bad_vk = orig_vk.clone();
  bad_vk[0] ^= 1;
  fs::write(&vk_path, &bad_vk).unwrap();
  assert!(
    NativeProver::<C>::open(&prep_dir, &scs_path, &manifest, accel).is_err()
  );
  fs::write(&vk_path, &orig_vk).unwrap();

  // Tamper proving-key.bin
  let pk_path = prep_dir.join("proving-key.bin");
  let orig_pk = fs::read(&pk_path).unwrap();
  let mut bad_pk = orig_pk.clone();
  bad_pk[0] ^= 1;
  fs::write(&pk_path, &bad_pk).unwrap();
  assert!(
    NativeProver::<C>::open(&prep_dir, &scs_path, &manifest, accel).is_err()
  );
  fs::write(&pk_path, &orig_pk).unwrap();

  // Tamper SCS file on disk (fails pinned scs_sha256 check)
  let mut bad_scs = scs_bytes;
  *bad_scs.last_mut().unwrap() ^= 1;
  fs::write(&scs_path, &bad_scs).unwrap();
  assert!(
    NativeProver::<C>::open(&prep_dir, &scs_path, &manifest, accel).is_err()
  );

  let _ = fs::remove_dir_all(&dir);
}

#[test]
fn narrow_terminal_binary_witness_disk_artifacts_and_cross_curve_tamper() {
  check_binary_witness_and_disk_artifact_tampering::<Bn254>();
  check_binary_witness_and_disk_artifact_tampering::<Bls12381>();

  // Cross-curve `IXNPPR01` proof rejection (BN254 proof passed to BLS12-381
  // verifier and vice versa).
  let (bn_scs_bytes, bn_wires, bn_pubs) = build_rich_scs::<Bn254>(0);
  let bn_scs = ScsFile::<Bn254>::parse(&bn_scs_bytes).unwrap();
  let bn_dom = domain_size_for_scs(&bn_scs).unwrap();
  let bn_srs = Srs::<Bn254>::unsafe_dev_setup(
    (bn_dom + 3).next_power_of_two(),
    b"xcurve-bn",
  );
  let bn_accel = PlonkAccelerator::<Bn254>::cpu();
  let (bn_pk, bn_vk) = setup(&bn_scs, &bn_srs, &bn_accel).unwrap();
  let (bn_proof, _) =
    prove_with_seed(&bn_scs, &bn_pk, &bn_wires, &bn_pubs, &bn_accel, [1; 32])
      .unwrap();
  let bn_bytes = bn_proof.to_native_bytes().unwrap();

  let (bls_scs_bytes, bls_wires, bls_pubs) = build_rich_scs::<Bls12381>(0);
  let bls_scs = ScsFile::<Bls12381>::parse(&bls_scs_bytes).unwrap();
  let bls_dom = domain_size_for_scs(&bls_scs).unwrap();
  let bls_srs = Srs::<Bls12381>::unsafe_dev_setup(
    (bls_dom + 3).next_power_of_two(),
    b"xcurve-bls",
  );
  let bls_accel = PlonkAccelerator::<Bls12381>::cpu();
  let (bls_pk, bls_vk) = setup(&bls_scs, &bls_srs, &bls_accel).unwrap();
  let (bls_proof, _) = prove_with_seed(
    &bls_scs, &bls_pk, &bls_wires, &bls_pubs, &bls_accel, [2; 32],
  )
  .unwrap();
  let bls_bytes = bls_proof.to_native_bytes().unwrap();

  assert!(
    verify_native_bytes(&bls_vk, &bls_vk.sha256(), &bn_bytes, &bls_pubs)
      .is_err()
  );
  assert!(
    verify_native_bytes(&bn_vk, &bn_vk.sha256(), &bls_bytes, &bn_pubs).is_err()
  );
}

use multi_stark::batch::ShardInput;
use multi_stark::expr::Expr;
use multi_stark::lookup::Lookup;
use multi_stark::p3_field::{PrimeCharacteristicRing, PrimeField64};
use multi_stark::p3_matrix::dense::RowMajorMatrix;
use multi_stark::plonkish::{Circuit, CircuitBuilder};
use multi_stark::system::{CircuitInputs, ProverKey, System, SystemWitness};
use multi_stark::types::{
  CommitmentParameters, ExtVal3, FriParameters, GoldilocksBlake3V6Config as Config,
  Val,
};
use p3_symmetric::MerkleCap;

use super::super::{
  ByteGadgets, ExpandedPcsWitness, constrain_single_batch_verifier,
  expand_pcs_witness, expand_single_batch_witness,
};
use super::{
  FixedPcsShape, FixedVerifierInputs, compute_fri_log_arities,
  constrain_fixed_verifier,
};

fn uniform_system(
  log_height: u8,
  log_blowup: usize,
  fri: FriParameters,
) -> (System<Config>, ProverKey<Config>, Vec<Val>, SystemWitness<Val>) {
  let height = 1usize << log_height;
  let mut is_first = vec![Val::ZERO; height];
  is_first[0] = Val::ONE;
  let x = Expr::main(0);
  let y = Expr::main(1);
  let five = Expr::constant(Val::from_u8(5));
  let one = Expr::constant(Val::ONE);
  let (system, pk) = System::new(
    Config::new(CommitmentParameters { log_blowup, cap_height: 0 }, fri),
    [CircuitInputs {
      main_width: 2,
      preprocessed: Some(RowMajorMatrix::new_col(is_first)),
      constraints: vec![
        Expr::IsFirstRow * (x.clone() - five),
        Expr::IsTransition * (Expr::main_next(0) - x.clone() - one),
        x.clone() * x.clone() * x.clone() - y.clone(),
      ],
      lookups: vec![
        Lookup::pull(
          Expr::preprocessed(0),
          vec![Expr::constant(Val::from_u8(19)), y.clone()],
        ),
        Lookup::push(x.clone(), vec![x.clone(), y.clone()]),
        Lookup::pull(x.clone(), vec![x, y]),
      ],
      lookup_group_size: 2,
      ..Default::default()
    }],
  );
  let claim = vec![Val::from_u8(19), Val::from_u8(125)];
  let trace = RowMajorMatrix::new(
    (0..height)
      .flat_map(|i| {
        let v = Val::from_u64(5 + u64::try_from(i).unwrap());
        [v, v * v * v]
      })
      .collect(),
    2,
  );
  let witness = SystemWitness::from_stage_1(vec![trace], &system);
  (system, pk, claim, witness)
}

fn heterogeneous_system(
  logs: [u8; 3],
  log_blowup: usize,
  fri: FriParameters,
) -> (
  System<Config>,
  ProverKey<Config>,
  [bool; 4],
  Vec<Vec<Val>>,
  SystemWitness<Val>,
) {
  let active = [false, true, true, true];
  let h1 = 1usize << logs[0];
  let h2 = 1usize << logs[1];
  let h3 = 1usize << logs[2];
  let mut prep1 = vec![Val::ZERO; h1];
  prep1[0] = Val::ONE;
  let x = Expr::main(0);
  let last_x = Val::from_u64(u64::try_from(h2 - 1).unwrap());
  let (system, pk) = System::new(
    Config::new(CommitmentParameters { log_blowup, cap_height: 0 }, fri),
    [
      CircuitInputs { main_width: 1, ..Default::default() },
      CircuitInputs {
        main_width: 1,
        preprocessed: Some(RowMajorMatrix::new_col(prep1)),
        lookups: vec![
          Lookup::pull(
            Expr::preprocessed(0),
            vec![Expr::constant(Val::from_u8(13)), x.clone()],
          ),
          Lookup::push(x.clone(), vec![x.clone()]),
          Lookup::pull(x.clone(), vec![x.clone()]),
        ],
        lookup_group_size: 2,
        ..Default::default()
      },
      CircuitInputs {
        main_width: 2,
        constraints: vec![
          Expr::IsFirstRow * x.clone(),
          Expr::IsLastRow * (x.clone() - Expr::constant(last_x)),
          Expr::IsTransition
            * (Expr::main_next(0) - x.clone() - Expr::constant(Val::ONE)),
          x.clone() * x.clone() * x - Expr::main(1),
        ],
        ..Default::default()
      },
      CircuitInputs {
        main_width: 1,
        preprocessed: Some(RowMajorMatrix::new_col(vec![Val::from_u8(9); h3])),
        constraints: vec![Expr::main(0) - Expr::preprocessed(0)],
        ..Default::default()
      },
    ],
  );
  let claims = vec![vec![Val::from_u8(13), Val::from_u8(42)]];
  let witness = SystemWitness::from_stage_1(
    vec![
      RowMajorMatrix::new_col(vec![]),
      RowMajorMatrix::new_col(vec![Val::from_u8(42); h1]),
      RowMajorMatrix::new(
        (0..h2)
          .flat_map(|i| {
            let v = Val::from_u64(u64::try_from(i).unwrap());
            [v, v * v * v]
          })
          .collect(),
        2,
      ),
      RowMajorMatrix::new_col(vec![Val::from_u8(9); h3]),
    ],
    &system,
  );
  (system, pk, active, claims, witness)
}

fn check_good_and_tampered(
  system: &System<Config>,
  circuit: &Circuit<Val>,
  inputs: &FixedVerifierInputs,
  good: &ExpandedPcsWitness,
  expected_public: &[Val],
) {
  let mut w = circuit.witness();
  good.assign(&mut w, inputs).unwrap();
  let assignment = w.generate().unwrap();
  assert_eq!(assignment.public_values(), expected_public);
  for (bits, &native) in inputs.query_bits.iter().zip(&good.query_indices) {
    let derived: u64 = bits
      .iter()
      .enumerate()
      .map(|(i, bit)| {
        assignment.value(bit.value()).unwrap().as_canonical_u64() << i
      })
      .sum();
    assert_eq!(derived, u64::try_from(native).unwrap());
  }

  let assert_rejected = |label: &str, bad: ExpandedPcsWitness| {
    let mut w = circuit.witness();
    bad.assign(&mut w, inputs).unwrap();
    assert!(w.generate().is_err(), "circuit accepted tampered {label}");
  };

  // Tamper first and last FRI siblings of round 0 (and last round).
  let rounds = inputs.shape.fri_rounds();
  assert!(rounds > 0);
  {
    let mut bad = good.clone();
    bad.proof.opening_proof.commit_phase_openings[0].sibling_values[0][0] +=
      ExtVal3::ONE;
    assert_rejected("round-0 first FRI sibling", bad);

    let last_sib = bad_sibling_count(&inputs.shape, 0) - 1;
    if last_sib > 0 {
      let mut bad = good.clone();
      bad.proof.opening_proof.commit_phase_openings[0].sibling_values[0]
        [last_sib] += ExtVal3::ONE;
      assert_rejected("round-0 last FRI sibling", bad);
    }

    let last_round = rounds - 1;
    let last_r_sib = bad_sibling_count(&inputs.shape, last_round) - 1;
    let mut bad = good.clone();
    bad.proof.opening_proof.commit_phase_openings[last_round].sibling_values[0]
      [last_r_sib] += ExtVal3::ONE;
    assert_rejected("final-round FRI sibling", bad);
  }

  // Tamper FRI Merkle path and FRI commitment root.
  {
    let mut bad = good.clone();
    bad.fri_paths[0][0][0][0] ^= 1;
    assert_rejected("round-0 FRI Merkle path", bad);

    let mut bad = good.clone();
    let mut root = bad.proof.opening_proof.commit_phase_commits[0].roots()[0];
    root[0] ^= 1;
    bad.proof.opening_proof.commit_phase_commits[0] =
      MerkleCap::new(vec![root]);
    assert_rejected("round-0 FRI commitment", bad);
  }

  // Tamper final polynomial: constant term, middle term, and highest-degree term.
  let fp_len = inputs.shape.final_poly_len();
  {
    let mut bad = good.clone();
    bad.proof.opening_proof.final_poly[0] += ExtVal3::ONE;
    assert_rejected("final_poly[0]", bad);
  }
  if fp_len > 1 {
    let mut bad = good.clone();
    bad.proof.opening_proof.final_poly[fp_len / 2] += ExtVal3::ONE;
    assert_rejected("final_poly[mid]", bad);

    let mut bad = good.clone();
    bad.proof.opening_proof.final_poly[fp_len - 1] += ExtVal3::ONE;
    assert_rejected("final_poly[last]", bad);
  }

  // Malformed witness shape checks (log_arity mismatch, final_poly len mismatch).
  let claim_refs: Vec<&[Val]> = good.claims.iter().map(Vec::as_slice).collect();
  {
    let mut bad_proof = good.proof.clone();
    bad_proof.opening_proof.commit_phase_openings[0].log_arity += 1;
    assert!(
      expand_pcs_witness(system, &inputs.shape, &bad_proof, &claim_refs)
        .is_err(),
      "adapter accepted mismatched log_arity"
    );
  }
  {
    let mut bad_proof = good.proof.clone();
    bad_proof.opening_proof.final_poly.push(ExtVal3::ZERO);
    assert!(
      expand_pcs_witness(system, &inputs.shape, &bad_proof, &claim_refs)
        .is_err(),
      "adapter accepted wrong final_poly length"
    );
  }
}

fn bad_sibling_count(shape: &FixedPcsShape, round: usize) -> usize {
  (1usize << shape.fri_log_arities[round]) - 1
}

#[test]
fn fri_log_arity_schedule_matches_p3_fri_across_profiles() {
  assert_eq!(compute_fri_log_arities(&[12], 2, 1), vec![1; 10]);
  assert_eq!(compute_fri_log_arities(&[12], 2, 2), vec![2, 2, 2, 2, 2]);
  assert_eq!(compute_fri_log_arities(&[12], 2, 3), vec![3, 3, 3, 1]);
  assert_eq!(compute_fri_log_arities(&[12], 8, 2), vec![2, 2]);
  assert_eq!(compute_fri_log_arities(&[12], 10, 3), vec![2]);
  assert_eq!(compute_fri_log_arities(&[16], 10, 3), vec![3, 3]);
  assert_eq!(
    compute_fri_log_arities(&[12, 10, 9], 2, 3),
    vec![2, 1, 3, 3, 1]
  );
  assert_eq!(compute_fri_log_arities(&[12, 10, 9], 8, 3), vec![2, 1, 1]);
  assert_eq!(compute_fri_log_arities(&[13, 10, 9], 8, 3), vec![3, 1, 1]);
  assert_eq!(compute_fri_log_arities(&[5, 4, 2], 2, 3), vec![1, 2]);
  assert_eq!(compute_fri_log_arities(&[2], 2, 1), Vec::<usize>::new());
}

#[test]
fn multi_arity_and_final_poly_roundtrips_accept_and_reject_tampering() {
  let cases: &[(u8, usize, usize, &[usize])] = &[
    (9, 1, 0, &[1, 1, 1, 1, 1, 1, 1, 1, 1]),
    (9, 2, 0, &[2, 2, 2, 2, 1]),
    (9, 3, 0, &[3, 3, 3]),
    (10, 2, 6, &[2, 2]),
    (10, 3, 6, &[3, 1]),
    (12, 3, 8, &[3, 1]),
  ];
  for &(log_height, max_log_arity, log_final_poly_len, expected_arities) in
    cases
  {
    let fri = FriParameters {
      log_final_poly_len,
      max_log_arity,
      num_queries: 4,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
    };
    let (system, pk, claim, witness) = uniform_system(log_height, 2, fri);
    let shape = FixedPcsShape::new(&system, log_height);
    assert_eq!(shape.fri_log_arities, expected_arities);
    assert_eq!(shape.final_poly_len(), 1usize << log_final_poly_len);

    let proof = system.prove_multiple_claims(&pk, &[&claim], witness);
    system.verify_multiple_claims(&[&claim], &proof).unwrap();

    let mut b = CircuitBuilder::new();
    b.enable_compact_blake3();
    let claim_wires = vec![vec![
      b.public_input("claim[0][0]"),
      b.public_input("claim[0][1]"),
    ]];
    let bytes = ByteGadgets::new(&mut b);
    let inputs =
      constrain_fixed_verifier(&mut b, &bytes, &system, &shape, claim_wires);
    let circuit = b.finish();
    let expanded =
      expand_pcs_witness(&system, &inputs.shape, &proof, &[&claim]).unwrap();
    check_good_and_tampered(&system, &circuit, &inputs, &expanded, &claim);
  }
}

#[test]
fn heterogeneous_heights_multi_arity_roundtrip_and_batch() {
  let cases: &[([u8; 3], usize, usize, &[usize])] = &[
    // Zero-degree circuit + dynamic arity drop (5 -> 4 -> 2).
    ([2, 3, 0], 3, 0, &[1, 2]),
    // Arity-4 fold landing directly on injection height 10 (`beta^4 * ro`),
    // then arity-4 fold to 64-coeff final polynomial (`lfp = 6`).
    ([8, 10, 8], 2, 6, &[2, 2]),
    // Arity-8 fold landing directly on injection height 10 (`beta^8 * ro`),
    // followed by dynamic arity-2 drops to injection height 9 and `lfp = 6`.
    ([8, 11, 7], 3, 6, &[3, 1, 1]),
  ];
  for &(logs, max_log_arity, log_final_poly_len, expected_arities) in cases {
    let fri = FriParameters {
      log_final_poly_len,
      max_log_arity,
      num_queries: 3,
      commit_proof_of_work_bits: 2,
      query_proof_of_work_bits: 3,
    };
    let (system, pk, active, claims, witness) =
      heterogeneous_system(logs, 2, fri);
    let shape = FixedPcsShape::from_profile(&system, &active, &logs);
    assert_eq!(shape.fri_log_arities, expected_arities);

    // Ordinary envelope.
    let ordinary =
      system.prove_multiple_claims(&pk, &[&claims[0]], witness.clone());
    system.verify_multiple_claims(&[&claims[0]], &ordinary).unwrap();
    let mut b = CircuitBuilder::new();
    b.enable_compact_blake3();
    let claim_wires = vec![vec![b.public_input("tag"), b.public_input("val")]];
    let bytes = ByteGadgets::new(&mut b);
    let inputs =
      constrain_fixed_verifier(&mut b, &bytes, &system, &shape, claim_wires);
    let circuit = b.finish();
    let expanded =
      expand_pcs_witness(&system, &inputs.shape, &ordinary, &[&claims[0]])
        .unwrap();
    check_good_and_tampered(&system, &circuit, &inputs, &expanded, &claims[0]);

    // SingleBatch envelope.
    let batch = system.prove_batch(
      &pk,
      vec![ShardInput { claims: claims.clone(), witness }],
      vec![],
    );
    system.verify_batch(&batch).unwrap();
    let mut b = CircuitBuilder::new();
    b.enable_compact_blake3();
    let claim_wires = vec![vec![b.public_input("tag"), b.public_input("val")]];
    let bytes = ByteGadgets::new(&mut b);
    let inputs = constrain_single_batch_verifier(
      &mut b,
      &bytes,
      &system,
      &shape,
      claim_wires,
      &[],
    );
    let circuit = b.finish();
    let expanded =
      expand_single_batch_witness(&system, &inputs.shape, &batch, &[]).unwrap();
    let mut w = circuit.witness();
    expanded.assign(&mut w, &inputs).unwrap();
    let assignment = w.generate().unwrap();
    assert_eq!(assignment.public_values(), claims[0]);
  }
}

#[test]
#[should_panic]
fn shape_rejects_zero_max_log_arity() {
  let fri = FriParameters {
    log_final_poly_len: 0,
    max_log_arity: 0,
    num_queries: 2,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 0,
  };
  let (system, _, _, _) = uniform_system(4, 2, fri);
  let _ = FixedPcsShape::new(&system, 4);
}

#[test]
#[should_panic(expected = "supported max_log_arity is 1..=3")]
fn shape_rejects_max_log_arity_above_three() {
  let fri = FriParameters {
    log_final_poly_len: 0,
    max_log_arity: 4,
    num_queries: 2,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 0,
  };
  let (system, _, _, _) = uniform_system(4, 2, fri);
  let _ = FixedPcsShape::new(&system, 4);
}

#[test]
#[should_panic(expected = "must exceed log_blowup + log_final_poly_len")]
fn shape_rejects_min_height_not_above_final_poly_height() {
  let fri = FriParameters {
    log_final_poly_len: 6,
    max_log_arity: 2,
    num_queries: 2,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 0,
  };
  let (system, _, _, _) = uniform_system(6, 2, fri);
  let _ = FixedPcsShape::new(&system, 6);
}

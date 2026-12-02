use super::*;
use crate::kzg::{Scalar, curve::G1Affine};
use multi_stark::config::ProofConfig;
use multi_stark::expr::Expr;
use multi_stark::lookup::Lookup;
use multi_stark::system::{CircuitInputs, System, SystemWitness};
use multi_stark::traits::{Algebra, Field};
use p3_matrix::Matrix;

fn circuits() -> Vec<CircuitInputs<Scalar>> {
  let m = Expr::main;
  let f = Scalar::from_u8;
  vec![
    CircuitInputs {
      main_width: 3,
      constraints: vec![m(0) * m(1) - m(2)],
      lookups: vec![
        Lookup::push(Expr::constant(Scalar::ONE), vec![m(0), m(2)]),
        Lookup::pull(Expr::constant(Scalar::ONE), vec![m(0), m(2)]),
      ],
      ..Default::default()
    },
    // Reads next rows of both main and fixed columns.
    CircuitInputs {
      main_width: 2,
      preprocessed: Some(RowMajorMatrix::new_col(vec![f(7); 8])),
      constraints: vec![
        Expr::main_next(0) - Expr::preprocessed_next(0),
        m(1) - m(0) - Expr::constant(f(1)),
      ],
      ..Default::default()
    },
  ]
}

fn witness(system: &System<PackedShplonkConfig>) -> SystemWitness<Scalar> {
  let f = Scalar::from_u32;
  SystemWitness::from_stage_1(
    vec![
      RowMajorMatrix::new(
        [
          2, 3, 6, 4, 5, 20, 7, 8, 56, 1, 1, 1, 2, 3, 6, 4, 5, 20, 7, 8, 56, 1,
          1, 1,
        ]
        .map(f)
        .to_vec(),
        3,
      ),
      RowMajorMatrix::new((0..8).flat_map(|_| [f(7), f(8)]).collect(), 2),
    ],
    system,
  )
}

#[test]
fn multi_stark_proofs_verify_with_packed_shplonk_openings() {
  // Cap 16 packs height-8 columns in pairs: the second stage-1 pack mixes a
  // current-row-only column with a next-row reader.
  let srs = Arc::new(Srs::unsafe_dev_setup(16, b"packed-shplonk-system"));
  let (system, key) =
    System::new(PackedShplonkConfig::new(srs.clone(), 4), circuits());
  let proof = system.prove_multiple_claims(&key, &[], witness(&system));
  system.verify_multiple_claims(&[], &proof).unwrap();
  assert_eq!(proof.commitments.stage_1_trace.packs.len(), 3);
  assert_eq!(
    proof.stage_1_opened_values.iter().map(Vec::len).collect::<Vec<_>>(),
    [1, 2]
  );
  // Column 2 of the first circuit shares a pack with a next-row reader.
  assert!(!proof.opening_proof.extra_values.is_empty());

  let config = bincode::config::standard();
  let bytes = bincode::serde::encode_to_vec(&proof, config).unwrap();
  let (decoded, _): (multi_stark::prover::Proof<PackedShplonkConfig>, _) =
    bincode::serde::decode_from_slice(&bytes, config).unwrap();
  let prover_config = system.config.clone();
  let mut system = system;
  system.config =
    PackedShplonkConfig::verifier_only(VerifierParams::from_srs(&srs), 4);
  system.verify_multiple_claims(&[], &decoded).unwrap();
  system.config = prover_config;

  let mut bad = proof.clone();
  bad.stage_1_opened_values[1][1][0] += Scalar::ONE;
  assert!(system.verify_multiple_claims(&[], &bad).is_err());
  let mut bad = proof.clone();
  bad.opening_proof.extra_values[0] += Scalar::ONE;
  assert!(system.verify_multiple_claims(&[], &bad).is_err());
  let mut bad = proof.clone();
  bad.opening_proof.extra_values.push(Scalar::ZERO);
  assert!(system.verify_multiple_claims(&[], &bad).is_err());
  let mut bad = proof.clone();
  bad.quotient_opened_values[0][0][0] += Scalar::ONE;
  assert!(system.verify_multiple_claims(&[], &bad).is_err());
  let mut bad = proof.clone();
  bad.commitments.stage_2_trace.packs.swap(0, 1);
  assert!(system.verify_multiple_claims(&[], &bad).is_err());
  let mut bad = proof;
  bad.commitments.stage_1_trace.packs.pop();
  assert!(system.verify_multiple_claims(&[], &bad).is_err());
}

#[test]
fn next_row_classes_separate_packs_and_remove_extra_values() {
  let srs = Arc::new(Srs::unsafe_dev_setup(16, b"packed-shplonk-system"));
  let (system, key) = System::new(PackedShplonkConfig::new(srs, 4), circuits());
  // The first circuit reads only current rows, the second next rows.
  system.config.set_main_next_rows(vec![false, true]);
  let proof = system.prove_multiple_claims(&key, &[], witness(&system));
  system.verify_multiple_claims(&[], &proof).unwrap();
  let classes: Vec<_> = proof
    .commitments
    .stage_1_trace
    .matrices
    .iter()
    .map(|m| m.next_row)
    .collect();
  assert_eq!(classes, [false, true]);
  assert_eq!(proof.commitments.stage_1_trace.packs.len(), 3);
  assert!(proof.opening_proof.extra_values.is_empty());

  // A flipped class changes the transcript and the planned packs.
  let mut bad = proof.clone();
  bad.commitments.stage_1_trace.matrices[0].next_row = true;
  assert!(system.verify_multiple_claims(&[], &bad).is_err());
  // Classes steer planning only: any declaration yields a valid proof.
  system.config.set_main_next_rows(vec![true, false]);
  let proof = system.prove_multiple_claims(&key, &[], witness(&system));
  system.verify_multiple_claims(&[], &proof).unwrap();
}

#[test]
fn encodings_reject_trailing_and_truncated_bytes() {
  let commitment = Commitment::<Bn254> {
    matrices: vec![MatrixShape { log_size: 2, width: 3, next_row: true }],
    packs: vec![G1Affine::default()],
  };
  let bytes = commitment.to_bytes().unwrap();
  assert_eq!(Commitment::from_bytes(&bytes).unwrap(), commitment);
  assert!(Commitment::<Bn254>::from_bytes(&bytes[..bytes.len() - 1]).is_err());
  let mut long = bytes;
  long.push(0);
  assert!(Commitment::<Bn254>::from_bytes(&long).is_err());
  let proof = Proof::<Bn254> {
    extra_values: vec![Scalar::ONE],
    opening: shplonk::Proof {
      w1: G1Affine::default(),
      w2: G1Affine::default(),
    },
  };
  let bytes = proof.to_bytes().unwrap();
  assert_eq!(Proof::from_bytes(&bytes).unwrap(), proof);
  assert!(Proof::<Bn254>::from_bytes(&bytes[..bytes.len() - 1]).is_err());
}

/// Heights and widths large enough that CUDA builds take the device
/// interpolation, MSM, lookup, quotient and opening-division paths.
fn wide_circuits(height: usize) -> Vec<CircuitInputs<Scalar>> {
  let m = Expr::main;
  let f = Scalar::from_u8;
  vec![
    CircuitInputs {
      main_width: 4,
      constraints: vec![m(0) * m(1) - m(2), m(3) - m(0) - m(1)],
      lookups: vec![
        Lookup::push(Expr::constant(Scalar::ONE), vec![m(0), m(2)]),
        Lookup::pull(Expr::constant(Scalar::ONE), vec![m(0), m(2)]),
      ],
      ..Default::default()
    },
    CircuitInputs {
      main_width: 2,
      preprocessed: Some(RowMajorMatrix::new_col(vec![f(7); height / 2])),
      constraints: vec![
        Expr::main_next(0) - Expr::preprocessed_next(0),
        m(1) - m(0) - Expr::constant(f(1)),
      ],
      lookups: vec![
        Lookup::push(Expr::constant(Scalar::ONE), vec![m(1)]),
        Lookup::pull(Expr::constant(Scalar::ONE), vec![m(1)]),
      ],
      ..Default::default()
    },
  ]
}

fn wide_traces(height: usize) -> Vec<RowMajorMatrix<Scalar>> {
  let f = Scalar::from_usize;
  vec![
    RowMajorMatrix::new(
      (0..height)
        .flat_map(|i| [f(i), f(i + 1), f(i) * f(i + 1), f(2 * i + 1)])
        .collect(),
      4,
    ),
    RowMajorMatrix::new(
      (0..height / 2).flat_map(|_| [f(7), f(8)]).collect(),
      2,
    ),
  ]
}

fn wide_proof(streaming: bool) -> Vec<u8> {
  const HEIGHT: usize = 1 << 14;
  let srs =
    Arc::new(Srs::unsafe_dev_setup(1 << 16, b"packed-shplonk-backends"));
  let mut config = PackedShplonkConfig::new(srs, 4);
  if streaming {
    config = config.with_streaming_lookups().with_streaming_quotient();
  }
  let (system, key) = System::new(config, wide_circuits(HEIGHT));
  let traces = wide_traces(HEIGHT);
  let witness = if streaming {
    let lookups = traces
      .iter()
      .zip(&system.circuits)
      .map(|(trace, circuit)| {
        let widths: Vec<_> =
          circuit.graph.lookups.iter().map(|l| l.args.len()).collect();
        multi_stark::lookup::LookupValues::shape_only(trace.height(), &widths)
      })
      .collect();
    SystemWitness { traces, lookups }
  } else {
    SystemWitness::from_stage_1(traces, &system)
  };
  let proof = system.prove_multiple_claims(&key, &[], witness);
  system.verify_multiple_claims(&[], &proof).unwrap();
  assert_eq!(proof.commitments.stage_1_trace.packs.len(), 2);
  bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap()
}

#[test]
fn streaming_proofs_match_portable_proofs() {
  assert_eq!(wide_proof(true), wide_proof(false));
}

/// The CPU and CUDA builds must produce this proof byte for byte.
#[test]
fn proofs_are_backend_independent() {
  assert_eq!(
    blake3::hash(&wide_proof(true)).to_hex().as_str(),
    "68ee5c03588dca49bf206e6319f2025dbbfeb4f7028f7d42046dd6f4767fb1ca"
  );
}

#[test]
fn bls12_381_packed_shplonk_streaming_matches_portable_and_captures_pair() {
  use crate::kzg::{Bls12381, CurveScalar};
  type BlsScalar = CurveScalar<Bls12381>;

  const HEIGHT: usize = 1 << 10;
  let srs = Arc::new(Srs::<Bls12381>::unsafe_dev_setup(
    1 << 12,
    b"packed-shplonk-bls12-381",
  ));
  let m = Expr::main;
  let f = BlsScalar::from_u8;
  let circuits = vec![
    CircuitInputs {
      main_width: 4,
      constraints: vec![m(0) * m(1) - m(2), m(3) - m(0) - m(1)],
      lookups: vec![
        Lookup::push(Expr::constant(BlsScalar::ONE), vec![m(0), m(2)]),
        Lookup::pull(Expr::constant(BlsScalar::ONE), vec![m(0), m(2)]),
      ],
      ..Default::default()
    },
    CircuitInputs {
      main_width: 2,
      preprocessed: Some(RowMajorMatrix::new_col(vec![f(7); HEIGHT / 2])),
      constraints: vec![
        Expr::main_next(0) - Expr::preprocessed_next(0),
        m(1) - m(0) - Expr::constant(f(1)),
      ],
      lookups: vec![
        Lookup::push(Expr::constant(BlsScalar::ONE), vec![m(1)]),
        Lookup::pull(Expr::constant(BlsScalar::ONE), vec![m(1)]),
      ],
      ..Default::default()
    },
  ];
  let g = BlsScalar::from_usize;
  let make_traces = || {
    vec![
      RowMajorMatrix::new(
        (0..HEIGHT)
          .flat_map(|i| [g(i), g(i + 1), g(i) * g(i + 1), g(2 * i + 1)])
          .collect(),
        4,
      ),
      RowMajorMatrix::new(
        (0..HEIGHT / 2).flat_map(|_| [f(7), f(8)]).collect(),
        2,
      ),
    ]
  };
  let prove = |streaming: bool| {
    let mut config = PackedShplonkConfig::<Bls12381>::new(srs.clone(), 4);
    if streaming {
      config = config.with_streaming_lookups().with_streaming_quotient();
    }
    let (system, key) = System::new(config, circuits.clone());
    let traces = make_traces();
    let witness = if streaming {
      let lookups = traces
        .iter()
        .zip(&system.circuits)
        .map(|(trace, circuit)| {
          let widths: Vec<_> =
            circuit.graph.lookups.iter().map(|l| l.args.len()).collect();
          multi_stark::lookup::LookupValues::shape_only(trace.height(), &widths)
        })
        .collect();
      SystemWitness { traces, lookups }
    } else {
      SystemWitness::from_stage_1(traces, &system)
    };
    let proof = system.prove_multiple_claims(&key, &[], witness);
    let verified = capture_verification_for::<Bls12381, _>(|| {
      system.verify_multiple_claims(&[], &proof)
    })
    .unwrap();
    assert!(shplonk::pairing_holds(
      system.config.pcs().parameters(),
      verified.pair
    ));
    let mut bad = proof.clone();
    bad.commitments.stage_1_trace.matrices[0].next_row ^= true;
    assert!(system.verify_multiple_claims(&[], &bad).is_err());
    bincode::serde::encode_to_vec(&proof, bincode::config::standard()).unwrap()
  };
  assert_eq!(prove(true), prove(false));
}

fn check_packed_shplonk_negative_tamper<C: KzgCurve>() {
  use multi_stark::traits::Pcs;
  type F<C> = CurveScalar<C>;

  let srs = Arc::new(Srs::<C>::unsafe_dev_setup(16, b"packed-shplonk-tamper"));
  let pcs = PackedShplonkPcs::<C>::new(srs.clone(), 16, 2);
  let domain = pcs.natural_domain_for_degree(8);
  let (commitment, data) = pcs.commit(vec![(
    domain,
    RowMajorMatrix::new(
      (0..8)
        .flat_map(|i| [F::<C>::from_u8(i + 1), F::<C>::from_u8(2 * i + 3)])
        .collect(),
      2,
    ),
  )]);
  let z = F::<C>::from_u8(19);
  let (opened, proof) = pcs.open(
    vec![(&data, vec![vec![z]])],
    &mut PackedTranscript(KzgTranscript::<C>::default()),
  );
  let verifier =
    PackedShplonkPcs::<C>::verifier_only(VerifierParams::<C>::from_srs(&srs), 2);
  let honest_rounds =
    vec![(commitment.clone(), vec![(domain, vec![(z, opened[0][0][0].clone())])])];
  verifier
    .verify(
      honest_rounds.clone(),
      &proof,
      &mut PackedTranscript(KzgTranscript::<C>::default()),
    )
    .expect("honest packed SHPLONK opening verifies");

  // 1. Non-unit coset shift (both non-zero != 1 and zero) rejected fail-closed.
  for bad_shift in [F::<C>::from_u8(7), F::<C>::ZERO] {
    let shifted = Radix2Coset { shift: bad_shift, ..domain };
    assert!(
      verifier
        .verify(
          vec![(
            commitment.clone(),
            vec![(shifted, vec![(z, opened[0][0][0].clone())])],
          )],
          &proof,
          &mut PackedTranscript(KzgTranscript::<C>::default()),
        )
        .is_err(),
      "non-unit domain.shift must be rejected"
    );
  }

  // 2. Tampered SHPLONK opening witnesses w1 and w2 fail pairing verification.
  let shift_g1 = |p: G1AffineOf<C>| {
    use ark_ec::{CurveGroup, PrimeGroup};
    (G1ProjectiveOf::<C>::from(p) + G1ProjectiveOf::<C>::generator())
      .into_affine()
  };
  let mut bad_w1 = proof.clone();
  bad_w1.opening.w1 = shift_g1(bad_w1.opening.w1);
  assert!(
    verifier
      .verify(
        honest_rounds.clone(),
        &bad_w1,
        &mut PackedTranscript(KzgTranscript::<C>::default()),
      )
      .is_err()
  );
  let mut bad_w2 = proof.clone();
  bad_w2.opening.w2 = shift_g1(bad_w2.opening.w2);
  assert!(
    verifier
      .verify(
        honest_rounds.clone(),
        &bad_w2,
        &mut PackedTranscript(KzgTranscript::<C>::default()),
      )
      .is_err()
  );

  // 3. Conflicting repeated packed evaluation at the same point rejected.
  let mut alt_vals = opened[0][0][0].clone();
  alt_vals[0] += F::<C>::ONE;
  assert!(
    verifier
      .verify(
        vec![(
          commitment,
          vec![(
            domain,
            vec![(z, opened[0][0][0].clone()), (z, alt_vals)],
          )],
        )],
        &proof,
        &mut PackedTranscript(KzgTranscript::<C>::default()),
      )
      .is_err()
  );
}

#[test]
fn packed_shplonk_verify_negative_tamper_both_curves_and_bls_torsion() {
  use crate::kzg::Bls12381;
  use multi_stark::traits::Pcs;

  check_packed_shplonk_negative_tamper::<Bn254>();
  check_packed_shplonk_negative_tamper::<Bls12381>();

  // BLS12-381 torsion point (0, 2) on y^2 = x^3 + 4 outside prime-order G1
  // must be rejected in packs, w1, and w2.
  let torsion = ark_bls12_381::G1Affine::new_unchecked(
    ark_bls12_381::Fq::from(0u64),
    ark_bls12_381::Fq::from(2u64),
  );
  assert!(torsion.is_on_curve());
  assert!(!torsion.is_in_correct_subgroup_assuming_on_curve());

  let srs = Arc::new(Srs::<Bls12381>::unsafe_dev_setup(
    16,
    b"packed-shplonk-bls-torsion",
  ));
  let pcs = PackedShplonkPcs::<Bls12381>::new(srs.clone(), 16, 2);
  let domain = pcs.natural_domain_for_degree(8);
  let (commitment, data) = pcs.commit(vec![(
    domain,
    RowMajorMatrix::new_col(
      (0..8).map(|i| CurveScalar::<Bls12381>::from_u8(i + 1)).collect(),
    ),
  )]);
  let z = CurveScalar::<Bls12381>::from_u8(13);
  let (opened, proof) = pcs.open(
    vec![(&data, vec![vec![z]])],
    &mut PackedTranscript(KzgTranscript::<Bls12381>::default()),
  );
  let verifier = PackedShplonkPcs::<Bls12381>::verifier_only(
    VerifierParams::<Bls12381>::from_srs(&srs),
    2,
  );
  let honest = vec![(
    commitment.clone(),
    vec![(domain, vec![(z, opened[0][0][0].clone())])],
  )];

  let mut bad_comm = commitment;
  bad_comm.packs[0] = torsion;
  assert!(
    verifier
      .verify(
        vec![(bad_comm, vec![(domain, vec![(z, opened[0][0][0].clone())])])],
        &proof,
        &mut PackedTranscript(KzgTranscript::<Bls12381>::default()),
      )
      .is_err()
  );

  let mut bad_w1 = proof.clone();
  bad_w1.opening.w1 = torsion;
  assert!(
    verifier
      .verify(
        honest.clone(),
        &bad_w1,
        &mut PackedTranscript(KzgTranscript::<Bls12381>::default()),
      )
      .is_err()
  );

  let mut bad_w2 = proof;
  bad_w2.opening.w2 = torsion;
  assert!(
    verifier
      .verify(
        honest,
        &bad_w2,
        &mut PackedTranscript(KzgTranscript::<Bls12381>::default()),
      )
      .is_err()
  );
}

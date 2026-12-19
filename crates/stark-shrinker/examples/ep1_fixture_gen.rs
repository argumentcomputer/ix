//! Generate a real Rust-proved Stage-1 pinned transparent `--stark-128`
//! Endpoint 1 (`IXSTARK6\0` v3) fixture in the pinned outer-proof form
//! (`compact_codec::encode_v6_pinned`) for the pure-Lean
//! `CertiFri.Stark.Profile.verifyBytesPinned` path
//! (`Ix.Cert.MultiStark.Ep1PureVerifier.verifyAiurV3Envelope`).
//!
//! The shipped Aiur v3 shrinker writes its outer proof as one unpinned shard
//! (`compact_codec::encode_v6`, verified by CertiFRI's compact verifiers), so
//! this fixture is synthetic: a three-circuit system proved directly by
//! multi-stark in the pinned form. The Plonkish and v1 fixtures this example
//! wrote went with those shrinkers.
//!
//! Run:
//!   cargo run --release --locked -p stark-shrinker --features parallel --example ep1_fixture_gen

use multi_stark::{
  batch::ShardInput,
  expr::Expr,
  lookup::Lookup,
  p3_adapter::fri_batching::FriBatching,
  p3_field::PrimeCharacteristicRing,
  p3_matrix::dense::RowMajorMatrix,
  system::{CircuitInputs, System, SystemWitness},
  types::{GoldilocksBlake3V6Config, Val},
};
use stark_shrinker::{
  AiurKeyPolicy, AiurLowering, AiurShrinkEnvelope, AiurShrinkHeader,
  AiurVkPreimage, OuterFriParams, PINNED_HOPS, PINNED_LOWERING, compact_codec,
  compute_aiur_shrinker_vk_digest, envelope::ShrinkMode,
};
use std::{fs, path::Path};

/// Rewrite the 8th u16 parameter (`stage_1_pinning`) of a canonical `stark-key`
/// blob from `1` to `0` while keeping all circuits, `vk_digest`, and trailer
/// intact, for negative testing that pure-Lean rejects `stage_1_pinning = 0`.
fn make_unpinned_vk(vk_bytes: &[u8]) -> Vec<u8> {
  // Header layout: version(2) + ext(2) + batching(2) + vk_digest(32) + 7*u16(14) = offset 52
  assert!(vk_bytes.len() > 54, "stark-key too short");
  assert_eq!(
    &vk_bytes[52..54],
    &1u16.to_le_bytes(),
    "expected stage_1_pinning=1"
  );
  let mut unpinned = vk_bytes.to_vec();
  unpinned[52..54].copy_from_slice(&0u16.to_le_bytes());
  unpinned
}

fn write_fixture_dir(
  dir: &Path,
  outer_vk: &[u8],
  claims: &[u8],
  envelope: &[u8],
  shrinker_vk_digest: &[u8; 32],
  inner_vk_digest: &[u8; 32],
  claim_digest: &[u8; 32],
) {
  fs::create_dir_all(dir).expect("create fixture dir");
  fs::write(dir.join("outer_vk.bin"), outer_vk).expect("write outer_vk.bin");
  fs::write(dir.join("outer_vk_unpinned.bin"), make_unpinned_vk(outer_vk))
    .expect("write outer_vk_unpinned.bin");
  fs::write(dir.join("claims.bin"), claims).expect("write claims.bin");
  fs::write(dir.join("envelope.bin"), envelope).expect("write envelope.bin");
  fs::write(dir.join("shrinker_vk_digest.bin"), shrinker_vk_digest)
    .expect("write shrinker_vk_digest.bin");
  fs::write(dir.join("inner_vk_digest.bin"), inner_vk_digest)
    .expect("write inner_vk_digest.bin");
  fs::write(dir.join("claim_digest.bin"), claim_digest)
    .expect("write claim_digest.bin");
}

fn generate_aiur_v3_fast_fixture(base_dir: &Path) {
  let params = OuterFriParams::COMPACT_400KB_FAST;
  let one = Expr::constant(Val::ONE);
  // 3 circuits (3 % 8 = 3 -> 5 unused active bitmap padding bits, plus a preprocessed table!)
  let prep_rows = 1usize << 11;
  let prep_vals: Vec<Val> =
    (0..prep_rows).map(|i| Val::from_u64(i as u64)).collect();
  let c0 = CircuitInputs {
    main_width: 3,
    constraints: vec![Expr::main(0) * Expr::main(0) - Expr::main(1)],
    lookups: vec![
      Lookup::pull(
        Expr::main(2),
        vec![
          one.clone(),
          Expr::constant(Val::ZERO),
          Expr::main(0),
          Expr::main(1),
        ],
      ),
      Lookup::push(
        Expr::main(2),
        vec![Expr::constant(Val::from_u64(99)), Expr::main(0)],
      ),
    ],
    ..Default::default()
  };
  let c1 = CircuitInputs {
    main_width: 2,
    constraints: vec![Expr::main(0) - Expr::main(1)],
    lookups: vec![Lookup::push(
      Expr::constant(Val::ZERO),
      vec![one, Expr::constant(Val::ZERO), Expr::main(0), Expr::main(1)],
    )],
    ..Default::default()
  };
  let c2 = CircuitInputs {
    main_width: 1,
    preprocessed: Some(RowMajorMatrix::new_col(prep_vals)),
    constraints: vec![],
    lookups: vec![Lookup::pull(
      Expr::main(0),
      vec![Expr::constant(Val::from_u64(99)), Expr::preprocessed(0)],
    )],
    ..Default::default()
  };

  let (sys, pk) = System::new(
    GoldilocksBlake3V6Config::with_device(
      params.commitment(),
      params.fri(),
      FriBatching::Tensor,
      None,
    )
    .with_stage_1_pinning(true),
    vec![c0, c1, c2],
  );

  let mut t0 = Val::zero_vec(prep_rows * 3);
  t0[0] = Val::from_u64(5);
  t0[1] = Val::from_u64(25);
  t0[2] = Val::ONE;
  let mut t1 = Val::zero_vec(prep_rows * 2);
  t1[0] = Val::from_u64(7);
  t1[1] = Val::from_u64(7);
  let mut t2 = Val::zero_vec(prep_rows);
  t2[5] = Val::ONE;
  let traces = vec![
    RowMajorMatrix::new(t0, 3),
    RowMajorMatrix::new(t1, 2),
    RowMajorMatrix::new(t2, 1),
  ];
  let claim = vec![Val::ONE, Val::ZERO, Val::from_u64(5), Val::from_u64(25)];
  let claims = vec![claim.clone()];
  let witness = SystemWitness::from_stage_1(traces, &sys);
  let batch = sys.prove_batch(
    &pk,
    vec![ShardInput { claims: claims.clone(), witness }],
    vec![],
  );
  sys
    .verify_one_shard(&[claim.as_slice()], &batch)
    .expect("Aiur v3 fast pinned native verify");

  let proof_bytes = compact_codec::encode_v6_pinned(&sys, &batch).unwrap();
  let unpinned_compact =
    compact_codec::encode_v6(&sys, &batch.proofs[0]).unwrap();
  let prep_roots = sys.preprocessed_commit.as_ref().map(|c| c.roots().to_vec());
  let shrinker_vk_digest = compute_aiur_shrinker_vk_digest(&AiurVkPreimage {
    mode: ShrinkMode::Stark128,
    params,
    hops: PINNED_HOPS,
    lowering: PINNED_LOWERING,
    key_policy: AiurKeyPolicy::Pinned,
    zk_randomizer_width: 0,
    min_log_degree: 0,
    entry_call_channel: 1,
    entry_function_index: 0,
    hop1_pin: None,
    system_vk_digest: &sys.vk_digest,
    preprocessed_roots: prep_roots.as_deref(),
  })
  .unwrap();
  let inner_vk_digest = *blake3::hash(b"ep1-fixture-inner-vk-fast").as_bytes();
  let claim_digest = *blake3::hash(b"ep1-fixture-claim-fast").as_bytes();
  let envelope = AiurShrinkEnvelope {
    header: AiurShrinkHeader {
      mode: ShrinkMode::Stark128,
      params,
      hops: PINNED_HOPS,
      lowering: AiurLowering::CompiledTraceV1,
      zk_randomizer_width: 0,
      min_log_degree: 0,
      shrinker_vk_digest,
      inner_vk_digest,
      claim_digest,
      key_policy: AiurKeyPolicy::Pinned,
      proof_len: proof_bytes.len() as u64,
    },
    proof_bytes,
  }
  .to_bytes()
  .unwrap();

  let outer_vk = stark_key::to_bytes(&sys, params.commitment(), params.fri());
  let claims_bytes = stark_verifier::claims_bytes(&claims);
  let dir = base_dir.join("fast_aiur_v3");
  write_fixture_dir(
    &dir,
    &outer_vk,
    &claims_bytes,
    &envelope,
    &shrinker_vk_digest,
    &inner_vk_digest,
    &claim_digest,
  );
  fs::write(dir.join("unpinned_compact.bin"), &unpinned_compact)
    .expect("write unpinned_compact.bin");
  eprintln!(
    "[ep1_fixture_gen] fast_aiur_v3: Aiur v3 3-circuit (lb={}, q={}, qpow={}, mla={}, lfp={}) -> envelope={}B, vk={}B, claims={}B",
    params.log_blowup,
    params.num_queries,
    params.query_proof_of_work_bits,
    params.max_log_arity,
    params.log_final_poly_len,
    envelope.len(),
    outer_vk.len(),
    claims_bytes.len(),
  );
}

fn main() {
  let repo_root =
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap();
  let base_dir = repo_root.join("Tests/Fixtures/Ep1");
  generate_aiur_v3_fast_fixture(&base_dir);
  eprintln!(
    "[ep1_fixture_gen] pinned Aiur v3 EP1 fixture written to {}",
    base_dir.join("fast_aiur_v3").display()
  );
}

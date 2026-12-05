//! Generate real Rust-proved Stage-1 pinned transparent `--stark-128` Endpoint 1
//! (`IXSTARK6\0`) fixtures across all three shipped 8-ary EP1 profiles (`balanced`,
//! `fast`, `compact`) plus v1 (`DEFAULT_PARAMS`) for cross-language pure-Lean
//! `CertiFri.Stark.Profile.verifyBytesPinned` verification tests.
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
  plonkish::CircuitBuilder,
  system::{CircuitInputs, System, SystemWitness},
  types::{GoldilocksBlake3V6Config, Val},
};
use stark_shrinker::{
  AiurKeyPolicy, AiurLowering, AiurShrinkEnvelope, AiurShrinkHeader,
  AiurVkPreimage, DEFAULT_PARAMS, OuterFriParams, PINNED_HOPS, PINNED_LOWERING,
  PlonkishOptions, compact_codec, compute_aiur_shrinker_vk_digest,
  envelope::{
    EnvelopeHeader, ShrinkEnvelope, ShrinkMode, compute_shrinker_vk_digest,
  },
  hash_publics, prove_plonkish_circuit,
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

/// Build a tiny Plonkish circuit (`x * x == y` with a 512-entry fixed lookup
/// table and a chain of 1030 multiplication gates) whose lowered outer trace
/// has effective log height `11` (`> log_final_poly_len = 8`), compact and fast
/// to prove under `qpow = 24..30` while exercising full 8-ary folding and
/// preprocessed fixed-table commitments.
fn build_tiny_plonkish_circuit(
  x_val: u64,
) -> (
  multi_stark::plonkish::Circuit<Val>,
  multi_stark::plonkish::Assignment<Val>,
  Vec<Val>,
) {
  let mut b = CircuitBuilder::<Val>::new();
  let table_rows: Vec<Vec<Val>> =
    (0u64..512).map(|i| vec![Val::from_u64(i), Val::from_u64(i * i)]).collect();
  let sq_table = b.fixed_table("sq512", table_rows);
  let x = b.public_input("x");
  let y = b.public_input("y");
  let prod = b.mul(x, x);
  b.assert_equal(prod, y);
  b.lookup(sq_table, &[x, y]);
  let mut cur = prod;
  for _ in 0..1030 {
    cur = b.mul(cur, x);
  }
  let _ = cur;
  let circuit = b.finish();
  let publics = vec![Val::from_u64(x_val), Val::from_u64(x_val * x_val)];
  let mut w = circuit.witness();
  w.set(x, publics[0]).unwrap();
  w.set(y, publics[1]).unwrap();
  let assignment = w.generate().unwrap();
  (circuit, assignment, publics)
}

fn generate_plonkish_fixture(
  base_dir: &Path,
  name: &str,
  params: OuterFriParams,
  blake3_air: bool,
  x_val: u64,
) {
  let opts = if blake3_air {
    PlonkishOptions::blake3_air()
  } else {
    PlonkishOptions::default()
  };
  let (circuit, assignment, publics) = build_tiny_plonkish_circuit(x_val);
  let inner_vk_digest =
    *blake3::hash(format!("ep1-fixture-inner-vk-{name}").as_bytes()).as_bytes();
  let claim_digest = hash_publics(&publics);
  let (out, verifier) = prove_plonkish_circuit(
    circuit,
    assignment,
    inner_vk_digest,
    claim_digest,
    ShrinkMode::Stark128,
    params,
    opts,
    1,
    None,
  )
  .unwrap_or_else(|e| panic!("prove_plonkish_circuit({name}) failed: {e}"));
  assert!(verifier.num_outer_circuits() >= 1);
  verifier
    .verify(&out.envelope_bytes, &publics, &inner_vk_digest, &claim_digest)
    .unwrap_or_else(|e| {
      panic!("Rust Plonkish self-verify({name}) failed: {e}")
    });
  let outer_vk = verifier.outer_vk_bytes().expect("outer_vk_bytes");
  let claims = verifier.claims_bytes(&publics).expect("claims_bytes");
  let dir = base_dir.join(name);
  write_fixture_dir(
    &dir,
    &outer_vk,
    &claims,
    &out.envelope_bytes,
    verifier.vk_digest(),
    &inner_vk_digest,
    &claim_digest,
  );
  eprintln!(
    "[ep1_fixture_gen] {name}: Plonkish v{} (circuits={}, lb={}, q={}, qpow={}, mla={}, lfp={}) -> envelope={}B, vk={}B, claims={}B (prove={:.1}ms)",
    if blake3_air { 3 } else { 2 },
    verifier.num_outer_circuits(),
    params.log_blowup,
    params.num_queries,
    params.query_proof_of_work_bits,
    params.max_log_arity,
    params.log_final_poly_len,
    out.envelope_bytes.len(),
    outer_vk.len(),
    claims.len(),
    out.prove_ms,
  );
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

fn generate_v1_default_fixture(base_dir: &Path) {
  let params = DEFAULT_PARAMS;
  let (cp, fp) = (params.commitment(), params.fri());
  let one = Expr::constant(Val::ONE);
  let c0 = CircuitInputs {
    main_width: 2,
    constraints: vec![Expr::main(0) * Expr::main(0) - Expr::main(1)],
    lookups: vec![Lookup::pull(
      one.clone(),
      vec![one, Expr::constant(Val::ZERO), Expr::main(0), Expr::main(1)],
    )],
    ..Default::default()
  };
  let (sys, pk) = System::new(
    GoldilocksBlake3V6Config::new(cp, fp).with_stage_1_pinning(true),
    vec![c0],
  );
  let claim = vec![Val::ONE, Val::ZERO, Val::from_u64(3), Val::from_u64(9)];
  let claims = vec![claim.clone()];
  let witness = SystemWitness::from_stage_1(
    vec![RowMajorMatrix::new(vec![Val::from_u64(3), Val::from_u64(9)], 2)],
    &sys,
  );
  let batch = sys.prove_batch(
    &pk,
    vec![ShardInput { claims: claims.clone(), witness }],
    vec![],
  );
  sys
    .verify_one_shard(&[claim.as_slice()], &batch)
    .expect("v1 pinned native verify");
  let proof_bytes = batch.to_bytes().unwrap();
  let shrinker_vk_digest = compute_shrinker_vk_digest(
    ShrinkMode::Stark128,
    params,
    0,
    0,
    1,
    0,
    &sys.vk_digest,
    None,
  )
  .unwrap();
  let inner_vk_digest = *blake3::hash(b"ep1-fixture-inner-vk-v1").as_bytes();
  let claim_digest = *blake3::hash(b"ep1-fixture-claim-v1").as_bytes();
  let envelope = ShrinkEnvelope {
    header: EnvelopeHeader {
      mode: ShrinkMode::Stark128,
      params,
      zk_randomizer_width: 0,
      min_log_degree: 0,
      shrinker_vk_digest,
      inner_vk_digest,
      claim_digest,
      proof_len: proof_bytes.len() as u64,
    },
    proof_bytes,
  }
  .to_bytes()
  .unwrap();
  let outer_vk = stark_key::to_bytes(&sys, cp, fp);
  let claims_bytes = stark_verifier::claims_bytes(&claims);
  let dir = base_dir.join("v1_default");
  write_fixture_dir(
    &dir,
    &outer_vk,
    &claims_bytes,
    &envelope,
    &shrinker_vk_digest,
    &inner_vk_digest,
    &claim_digest,
  );
  eprintln!(
    "[ep1_fixture_gen] v1_default: Aiur v1 (lb={}, q={}, qpow={}) -> envelope={}B, vk={}B, claims={}B",
    params.log_blowup,
    params.num_queries,
    params.query_proof_of_work_bits,
    envelope.len(),
    outer_vk.len(),
    claims_bytes.len(),
  );
}

fn main() {
  let repo_root =
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap();
  let base_dir = repo_root.join("Tests/Fixtures/Ep1");
  generate_plonkish_fixture(
    &base_dir,
    "balanced",
    OuterFriParams::COMPACT_400KB_BALANCED,
    false,
    7,
  );
  generate_plonkish_fixture(
    &base_dir,
    "fast",
    OuterFriParams::COMPACT_400KB_FAST,
    false,
    9,
  );
  generate_plonkish_fixture(
    &base_dir,
    "compact",
    OuterFriParams::ULTRA_COMPACT_400KB_ZK,
    true,
    11,
  );
  generate_aiur_v3_fast_fixture(&base_dir);
  generate_v1_default_fixture(&base_dir);
  eprintln!(
    "[ep1_fixture_gen] all 5 real pinned EP1 fixtures written to {}",
    base_dir.display()
  );
}

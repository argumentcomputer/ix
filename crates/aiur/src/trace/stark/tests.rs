use super::*;
use crate::trace::tests::{activate, raw_artifact};
use crate::{
  Program,
  bytecode::{CheckedProgram, Type},
  trace::TraceArtifact,
};
use serde_json::{Value as Json, json};
mod depth;
mod describe;
mod fixed_tables;
#[cfg(feature = "cuda")]
mod gpu;
mod memo_cycle;
mod parameters;
mod spec_parity;
mod streaming;
mod vectorize;

fn f() -> Json {
  json!({"kind":"field"})
}
fn v(i: usize) -> Json {
  json!({"var":i})
}
fn k(x: u64) -> Json {
  json!({"const":x})
}
fn step(action: Json) -> Json {
  let mut step = json!({"guard":k(1)});
  step["action"] = action;
  step
}
fn writes(n: usize) -> Vec<Json> {
  (0..n).map(|i| json!({"column":i,"source":i,"guard":k(1)})).collect()
}
fn parameters() -> Parameters {
  // The proved inner preset `(2, 128, 0, 20)`: the key floor admits only the
  // parameter sets a pinned soundness theorem covers. (These tests used
  // `(1, 282, 0, 0)`, which passes the heuristic floor but no theorem's preset.)
  Parameters::DEFAULT
}

fn toy_parameters() -> Parameters {
  // Fast toy parameters for non-security-floor unit tests.
  Parameters {
    log_blowup: 1,
    num_queries: 2,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 0,
  }
}

#[cfg(not(feature = "cuda"))]
#[test]
fn cpu_verification_ignores_gpu_prover_environment() {
  // Exercise the real environment path in an isolated process. Mutating the
  // parent environment would race the other tests and is unsafe in Rust 2024.
  if std::env::var("AIUR_TEST_GPU_ENV_CHILD").as_deref() != Ok("1") {
    let child = std::process::Command::new(std::env::current_exe().unwrap())
      .args([
        "--exact",
        "trace::stark::tests::cpu_verification_ignores_gpu_prover_environment",
        "--nocapture",
      ])
      .env("AIUR_TEST_GPU_ENV_CHILD", "1")
      .env("AIUR_TRACE_ONLY_LOOKUPS", "1")
      .output()
      .unwrap();
    assert!(
      child.status.success(),
      "{}",
      String::from_utf8_lossy(&child.stderr)
    );
    return;
  }
  let (program, artifact) = fixture();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  // CPU proving supports shape-only lookup witnesses when requested, and must
  // produce byte-identical proofs to materialized host lookup buffers.
  let shape_only = Backend::for_batch(&plan, parameters()).unwrap();
  assert!(shape_only.gpu_lookup_only);
  let backend = Backend::for_batch_verification(&plan, parameters()).unwrap();
  assert!(!backend.gpu_lookup_only);
  let record = program.execute("root", vec![3]).unwrap();
  let witness = backend.generate(&record, "root", &[3]).unwrap();
  let proof = backend
    .prove_batch(
      "root",
      &[3],
      &[9],
      witness,
      1,
      multi_stark::batch::Retention::Regenerate,
    )
    .unwrap();
  let shape_only_witness = shape_only.generate(&record, "root", &[3]).unwrap();
  let shape_only_proof = shape_only
    .prove_batch(
      "root",
      &[3],
      &[9],
      shape_only_witness,
      1,
      multi_stark::batch::Retention::Regenerate,
    )
    .unwrap();
  assert_eq!(shape_only_proof.to_bytes().unwrap(), proof.to_bytes().unwrap());
  let key =
    VerifyingKey::from_bytes(&backend.verifying_key_bytes().unwrap()).unwrap();
  key.verify(&[backend.claim("root", &[3], &[9]).unwrap()], &proof).unwrap();
  assert!(
    key.verify(&[backend.claim("root", &[3], &[8]).unwrap()], &proof).is_err()
  );
}

#[test]
fn zk_backend_roundtrip_enforces_min_log_degree_and_rejects_tamper() {
  let (program, artifact) = fixture();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let params = Parameters {
    log_blowup: 3,
    num_queries: 78,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 20,
  };
  // `(3, 78, 0, 20)` is off the proved preset, so the floor-checked constructor
  // refuses it; this test is about the hiding degree bounds at `log_blowup = 3`.
  assert!(ZkBackend::new(&plan, params).is_err());
  let backend = ZkBackend::new_below_floor(&plan, params).unwrap();
  assert_eq!(backend.min_log_degree(), 8);
  assert_eq!(backend.zk_randomizer_width(), 4);

  let record = program.execute("root", vec![3]).unwrap();
  let witness = backend.generate(&record, "root", &[3]).unwrap();
  for trace in &witness.traces {
    if trace.height() > 0 {
      assert!(
        trace.height() >= 256,
        "active trace height {} is below v6-zk min height 256",
        trace.height()
      );
    }
  }
  let proof = backend.prove("root", &[3], &[9], witness).unwrap();
  backend.verify("root", &[3], &[9], &proof).unwrap();

  // Wrong output rejected
  assert!(backend.verify("root", &[3], &[8], &proof).is_err());

  // Tampered log_degree below min_log_degree rejected fail-closed
  let mut low_deg = proof.clone();
  low_deg.log_degrees[0] = 7;
  assert!(
    backend
      .verify("root", &[3], &[9], &low_deg)
      .unwrap_err()
      .contains("below minimum 8")
  );

  // Sub-128-bit floor rejected by ZkBackend::new
  let weak = Parameters {
    log_blowup: 3,
    num_queries: 40,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 0,
  };
  assert!(ZkBackend::new(&plan, weak).is_err());

  // Oversized proof exceeding configured htensor cap rejected fail-closed
  let err =
    backend.verify_with_htensor_cap("root", &[3], &[9], &proof, 1).unwrap_err();
  assert!(err.contains("htensor cap"), "{err}");
}

#[test]
fn batch_memory_partition_and_persisted_key() {
  use multi_stark::batch::Retention;
  let (program, artifact) = fixture();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend =
    Backend::for_batch_below_floor(&plan, toy_parameters()).unwrap();
  let record = program.execute("root", vec![3]).unwrap();
  let mut witness = backend.generate(&record, "root", &[3]).unwrap();
  let memory = witness.traces.last_mut().unwrap();
  let lanes = rom_lanes(1);
  assert_eq!(memory.width, 1 + lanes * 3);
  // Fill row 0's remaining lanes and add an active row 1 + two padding rows so
  // the contiguous ROM run spans two shards of height 2 (MEMSEG end = 10).
  for lane in 1..lanes {
    let base = 1 + lane * 3;
    memory.values[base] = Val::ZERO;
    memory.values[base + 1] = Val::ONE;
    memory.values[base + 2] = Val::from_u64(40 + lane as u64);
  }
  let mut row1 = vec![Val::ZERO; memory.width];
  row1[0] = Val::from_usize(lanes);
  for lane in 0..2 {
    let base = 1 + lane * 3;
    row1[base] = Val::ZERO;
    row1[base + 1] = Val::ONE;
    row1[base + 2] = Val::from_u64(50 + lane as u64);
  }
  memory.values.extend(row1);
  memory.values.extend(vec![Val::ZERO; memory.width * 2]);
  let retained = backend
    .prove_batch_stage_1(
      "root",
      &[3],
      &[9],
      witness.traces.clone(),
      2,
      Retention::Retain,
    )
    .unwrap();
  let proof = backend
    .prove_batch("root", &[3], &[9], witness, 2, Retention::Regenerate)
    .unwrap();
  assert_eq!(proof.proofs.len(), 2);
  assert_eq!(proof.to_bytes().unwrap(), retained.to_bytes().unwrap());
  let bytes = backend.verifying_key_bytes().unwrap();
  let key = VerifyingKey::from_bytes_below_floor(&bytes).unwrap();
  assert_eq!(key.to_bytes(), bytes);
  let claim = backend.claim("root", &[3], &[9]).unwrap();
  key.verify(&[claim], &proof).unwrap();
  assert!(backend.verify_batch("root", &[3], &[8], &proof).is_err());
  let mut bad = proof.clone();
  bad.preamble.messages[1].args[2] += Val::ONE;
  assert!(backend.verify_batch("root", &[3], &[9], &bad).is_err());
  let mut bad = proof.clone();
  bad.preamble.messages.extend(proof.preamble.messages.clone());
  assert!(backend.verify_batch("root", &[3], &[9], &bad).is_err());
  let mut bad = proof.clone();
  bad.preamble.headers[1].claims = bad.preamble.headers[0].claims.clone();
  assert!(backend.verify_batch("root", &[3], &[9], &bad).is_err());
}

#[test]
fn sliced_lookup_writer_matches_graph_and_retained_proof() {
  use multi_stark::{batch::Retention, lookup::LookupValues, types::ExtVal3};
  let (program, artifact) = fixture();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend = host_lookups(&plan);
  let record = program.execute("root", vec![3]).unwrap();
  let mut traces = backend.generate_stage_1(&record, "root", &[3]).unwrap();
  // Exercise a ROM run spanning two shards, fixed-table padding, zero
  // multiplicities and circuits inactive in the second shard.
  {
    let memory = traces.last_mut().unwrap();
    let lanes = rom_lanes(1);
    for lane in 1..lanes {
      let base = 1 + lane * 3;
      memory.values[base] = Val::ZERO;
      memory.values[base + 1] = Val::ONE;
      memory.values[base + 2] = Val::from_u64(40 + lane as u64);
    }
    let mut row1 = vec![Val::ZERO; memory.width];
    row1[0] = Val::from_usize(lanes);
    for lane in 0..2 {
      let base = 1 + lane * 3;
      row1[base] = Val::ZERO;
      row1[base + 1] = Val::ONE;
      row1[base + 2] = Val::from_u64(50 + lane as u64);
    }
    memory.values.extend(row1);
    memory.values.extend(vec![Val::ZERO; memory.width * 2]);
  }
  for shard in 0..2 {
    let sliced = backend.slice_stage_1(&traces, shard, 2).unwrap();
    let reference =
      SystemWitness::from_stage_1(sliced.clone(), &backend.system);
    let generated = backend.witness_from_main(sliced);
    let stage2 = |witness: SystemWitness<Val>| {
      let (lookups, groups): (Vec<_>, Vec<_>) = witness
        .traces
        .into_iter()
        .zip(witness.lookups)
        .zip(&backend.system.circuits)
        .filter(|((trace, _), _)| trace.height() != 0)
        .map(|((_, lookups), circuit)| (lookups, circuit.lookup_group_size))
        .unzip();
      LookupValues::stage_2_traces(
        &lookups,
        &groups,
        ExtVal3::from_u64(1000000007),
        &ExtVal3::from_u64(1000000009),
        ExtVal3::ZERO,
      )
    };
    let (expected, expected_acc) = stage2(reference);
    let (actual, actual_acc) = stage2(generated);
    assert_eq!(actual_acc, expected_acc);
    for (a, b) in actual.iter().zip(expected) {
      assert_eq!(a.width, b.width);
      assert_eq!(a.values, b.values);
    }
  }
  // The move-only supplier for a single retained shard must produce exactly
  // the same proof as the independent graph evaluator and a replayed shard.
  let claim = backend.claim("root", &[3], &[9]).unwrap();
  let messages = vec![
    multi_stark::batch::BatchMessage::pull(
      [MEMSEG, 1, 0].map(Val::from_u64).to_vec(),
    ),
    multi_stark::batch::BatchMessage::push(
      [MEMSEG, 1, (rom_lanes(1) + 2) as u64].map(Val::from_u64).to_vec(),
    ),
  ];
  let reference = backend
    .system
    .prove_batch_with(
      &backend.key,
      &[vec![claim]],
      messages,
      Retention::Retain,
      |_| SystemWitness::from_stage_1(traces.clone(), &backend.system),
    )
    .unwrap();
  for retention in [Retention::Retain, Retention::Regenerate] {
    let proof = backend
      .prove_batch_stage_1("root", &[3], &[9], traces.clone(), 4, retention)
      .unwrap();
    assert_eq!(proof.to_bytes().unwrap(), reference.to_bytes().unwrap());
  }
  // Multi-shard regenerated proving skips round-one lookup materialization and
  // drains completed source traces progressively; it must still be bit-identical
  // to retained multi-shard proving.
  let retained_multi = backend
    .prove_batch_stage_1(
      "root",
      &[3],
      &[9],
      traces.clone(),
      2,
      Retention::Retain,
    )
    .unwrap();
  let regenerated_multi = backend
    .prove_batch_stage_1(
      "root",
      &[3],
      &[9],
      traces.clone(),
      2,
      Retention::Regenerate,
    )
    .unwrap();
  assert_eq!(
    regenerated_multi.to_bytes().unwrap(),
    retained_multi.to_bytes().unwrap()
  );
  // Pre-sized normalized trace generation must produce the exact same proof as
  // generating at natural heights and resizing afterward.
  let rows = backend.execution_rows(&record);
  let log_heights = backend.normalized_log_heights(&rows, 2).unwrap();
  let (norm_claim, norm_proof) = backend
    .prove_normalized("root", &[3], &[9], record.clone(), &log_heights)
    .unwrap();
  let mut resized = backend.generate_stage_1(&record, "root", &[3]).unwrap();
  for (trace, &log) in resized.iter_mut().zip(&log_heights) {
    trace.values.resize(trace.width * (1usize << log), Val::ZERO);
  }
  let rom_base = backend.members.len() + backend.tables.len();
  let mut norm_messages = Vec::new();
  for (i, &width) in backend.rom.widths.iter().enumerate() {
    norm_messages.push(multi_stark::batch::BatchMessage::pull(
      [MEMSEG, width as u64, 0].map(Val::from_u64).to_vec(),
    ));
    norm_messages.push(multi_stark::batch::BatchMessage::push(
      [
        MEMSEG,
        width as u64,
        backend.rom.active_entries(i, &resized[rom_base + i]) as u64,
      ]
      .map(Val::from_u64)
      .to_vec(),
    ));
  }
  let ref_norm = backend.system.prove_batch(
    &backend.key,
    vec![multi_stark::batch::ShardInput {
      claims: vec![norm_claim],
      witness: SystemWitness::from_stage_1(resized, &backend.system),
    }],
    norm_messages,
  );
  assert_eq!(norm_proof.to_bytes().unwrap(), ref_norm.to_bytes().unwrap());
}

#[test]
fn gpu_lookup_policy_retains_single_shards_without_growing_multi_shard_residency()
 {
  use super::planning::{Options, RetentionPolicy};
  let (program, artifact) = fixture();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let mut backend =
    Backend::for_batch_below_floor(&plan, toy_parameters()).unwrap();
  // Planning is host-only: exercise the GPU policy without needing a device
  // or asking the CPU prover to consume shape-only lookup buffers.
  backend.gpu_lookup_only = true;
  let record = program.execute("root", vec![3]).unwrap();
  let heights = backend.record_shape(&record).unwrap().heights;
  let options = Options { max_ram_bytes: Some(u64::MAX), ..Default::default() };
  let single = backend.plan_heights(&heights, &options, 0).unwrap();
  assert_eq!(single.shards, 1);
  assert_eq!(single.retention, RetentionPolicy::Retain);
  let mut many = heights;
  many[0] = 8;
  let options = Options { max_rows: Some(2), ..options };
  let batch = backend.plan_heights(&many, &options, 0).unwrap();
  assert_eq!(batch.shards, 4);
  assert_eq!(batch.retention, RetentionPolicy::Regenerate);
  assert!(!backend.requires_regeneration(1));
  assert!(backend.requires_regeneration(2));
}

fn compare_generated<B: WitnessField>(
  backend: &Backend<'_, '_, B>,
  record: &Execution<B>,
  entry: &str,
  args: &[B::Element],
) {
  let trace =
    backend.plan.generate_reference(record, entry, args, true).unwrap();
  let expected = backend.witness(record, &trace).unwrap();
  let got = backend.generate(record, entry, args).unwrap();
  let stage_1 = backend.generate_stage_1(record, entry, args).unwrap();
  for (full, main) in got.traces.iter().zip(&stage_1) {
    assert_eq!(full.width, main.width);
    assert_eq!(full.values, main.values);
  }
  assert_eq!(expected.traces.len(), got.traces.len());
  for (a, b) in expected.traces.iter().zip(&got.traces) {
    assert_eq!(a.width, b.width);
    assert_eq!(a.values, b.values);
  }
  // Reconstruct ROM rows by independently filtering the flat record. This
  // checks the borrowed width buckets, including counts, empty widths and
  // padding, without sharing the production bucket/index access path.
  let rom_start = backend.members.len() + backend.tables.len();
  for (idx, matrix) in got.traces[rom_start..].iter().enumerate() {
    let width = backend.rom.widths[idx];
    let lanes = backend.rom.layout.lanes(width);
    let entries: Vec<_> =
      record.memory.iter().filter(|m| m.cell.value.len() == width).collect();
    let rows = entries.len().div_ceil(lanes);
    assert_eq!(
      matrix.height(),
      if rows == 0 { 0 } else { rows.next_power_of_two() }
    );
    let mut expected = vec![Val::ZERO; matrix.values.len()];
    if lanes == 1 {
      for (r, entry) in entries.iter().enumerate() {
        let base = r * matrix.width;
        expected[base] = Val::from_u64(entry.multiplicity);
        expected[base + 1] = Val::ONE;
        expected[base + 2] = Val::from_usize(entry.address);
        for (k, &v) in entry.cell.value.iter().enumerate() {
          expected[base + 3 + k] = B::into_stark(v);
        }
      }
    } else {
      let stride = width + 2;
      for (r, chunk) in entries.chunks(lanes).enumerate() {
        let row_base = r * matrix.width;
        expected[row_base] = Val::from_usize(r * lanes);
        for (lane, entry) in chunk.iter().enumerate() {
          let base = row_base + 1 + lane * stride;
          expected[base] = Val::from_u64(entry.multiplicity);
          expected[base + 1] = Val::ONE;
          for (k, &v) in entry.cell.value.iter().enumerate() {
            expected[base + 2 + k] = B::into_stark(v);
          }
        }
      }
    }
    assert_eq!(matrix.values, expected);
  }
  // Compare every nonzero message directly to the independent dense graph
  // evaluator, including constants, shared expressions and fixed columns.
  use multi_stark::eval::VarValues;
  for (ci, (circuit, matrix)) in
    backend.system.circuits.iter().zip(&got.traces).enumerate()
  {
    for r in 0..matrix.height() {
      let row = &matrix.values[r * matrix.width..(r + 1) * matrix.width];
      let fixed = circuit
        .preprocessed
        .as_ref()
        .map_or(&[][..], |f| &f.values[r * f.width..(r + 1) * f.width]);
      let view = VarValues {
        main: [row, row],
        preprocessed: [fixed, fixed],
        stage2: [&[], &[]],
        publics: &[],
        is_first_row: Val::ZERO,
        is_last_row: Val::ZERO,
        is_transition: Val::ONE,
      };
      let mut buf = vec![];
      circuit.graph.sweep_lookup_prefix(&view, &mut buf);
      let expected = circuit.graph.lookup_values(&buf);
      let mut emitted = vec![false; expected.len()];
      backend.lookup_plans[ci].evaluate(row, fixed, |slot, count, args| {
        assert_eq!(count, expected[slot].multiplicity);
        assert_eq!(args, &expected[slot].args[..args.len()]);
        assert!(
          expected[slot].args[args.len()..].iter().all(|v| *v == Val::ZERO)
        );
        emitted[slot] = true;
      });
      for (emitted, expected) in emitted.into_iter().zip(expected) {
        assert_eq!(emitted, expected.multiplicity != Val::ZERO);
      }
    }
  }
  let proof = backend.prove(entry, args, &record.output, got).unwrap();
  backend.verify(entry, args, &record.output, &proof).unwrap();
}

#[test]
fn fused_rows_and_lookups_match_reference_and_verify() {
  let (mut program, artifact) = fixture();
  // An unused wide type gets an empty bucket and never widens scalar rows.
  let wide: Type =
    serde_json::from_value(json!({"kind":"tuple","items":[f(),f(),f(),f()]}))
      .unwrap();
  let layout = wide.layout(&program.program.enums, &mut vec![]).unwrap();
  program.memory_layouts.insert(wide, layout);
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend = Backend::new_below_floor(&plan, toy_parameters()).unwrap();
  let shapes = backend.statistics();
  assert_eq!(
    shapes.iter().find(|s| s.name == "<ROM:1>").unwrap().stage1_width,
    1 + rom_lanes(1) * 3
  );
  assert_eq!(
    shapes.iter().find(|s| s.name == "<ROM:4>").unwrap().stage1_width,
    1 + rom_lanes(4) * 6
  );
  for arg in [2, 3, 4] {
    let record = program.execute("root", vec![arg]).unwrap();
    compare_generated(&backend, &record, "root", &[arg]);
  }
  for unit in [false, true] {
    let (program, artifact) = identity(unit);
    let plan = TracePlan::new(&program, activate(artifact)).unwrap();
    let backend = Backend::new_below_floor(&plan, toy_parameters()).unwrap();
    let args = if unit { vec![] } else { vec![7] };
    let record = program.execute("id", args.clone()).unwrap();
    compare_generated(&backend, &record, "id", &args);
  }
}

#[test]
fn erased_rom_views_use_existing_width_buckets() {
  let (program, mut artifact) = fixture();
  for chip in &mut artifact.chips {
    for cell in &mut chip.memory {
      cell.r#type = Type::Tuple { items: vec![Type::Field; cell.values.len()] };
      assert!(!program.memory_layouts.contains_key(&cell.r#type));
    }
  }
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend = Backend::new_below_floor(&plan, toy_parameters()).unwrap();
  let record = program.execute("root", vec![3]).unwrap();
  compare_generated(&backend, &record, "root", &[3]);
}

/// root(x) = load(store(leaf(x))); leaf(x) = fixed_square_table[x].
/// The table has three rows, so its preprocessed domain also tests padding.
/// A batch backend with host lookup buffers, whatever the build's default
/// (CUDA builds derive lookups on the device unless told otherwise). Tests of
/// host lookup values and of retention choices use it.
pub(super) fn host_lookups<'p, 'a>(
  plan: &'p TracePlan<'a, PrimeField>,
) -> Backend<'p, 'a, PrimeField> {
  Backend::assemble(
    plan,
    toy_parameters(),
    true,
    RomLayout::Vectorized,
    None,
    false,
    false,
    true,
  )
  .unwrap()
}

pub(super) fn fixture() -> (CheckedProgram, TraceArtifact) {
  let program: Program = serde_json::from_value(json!({
        "version":1,"modulus":Val::ORDER_U64,"enums":[],
        "functions":[
            {"name":"root","params":[f()],"result":f(),"registers":4,"code":[
                {"op":"call","function":1,"args":[0],"dest":[1]},
                {"op":"store","type":f(),"value":[1],"dest":2},
                {"op":"load","type":f(),"pointer":2,"dest":[3]},
                {"op":"ret","value":[3]}]},
            {"name":"leaf","params":[f()],"result":f(),"registers":2,"code":[
                {"op":"call","function":2,"args":[0],"dest":[1]},
                {"op":"ret","value":[1]}]}
        ],
        "maps":[{"name":"square","params":[f()],"result":f(),"input":0,"output":1}],
        "tables":[
            {"name":"xs","type":{"kind":"tuple","items":[f()]},"rows":[[2],[3],[4]]},
            {"name":"ys","type":f(),"rows":[[4],[9],[16]]}
        ],
        "entries":[{"name":"root","function":0,"inputs":[f()],"output":f()}]
    }))
    .unwrap();
  let artifact = raw_artifact(json!({
      "version":1,"modulus":Val::ORDER_U64,
      "functions":[
          {"name":"root","chip":"root","witnesses":4,"inputs":[0],"output":[3],
              "steps":[
                  step(json!({"op":"call","name":"leaf","args":[v(0)],"dest":[1]})),
                  step(json!({"op":"store","type":f(),"values":[v(1)],"dest":2})),
                  step(json!({"op":"load","type":f(),"address":v(2),"dest":[3]}))],
              "writes":writes(4)},
          {"name":"leaf","chip":"leaf","witnesses":2,"inputs":[0],"output":[1],
              "steps":[step(json!({"op":"call","name":"square","args":[v(0)],"dest":[1]}))],"writes":writes(2)}
      ],
      "chips":[
          {"name":"root","width":4,"inputs":[0],"output":[v(3)],"constraints":[],
              "sends":[{"channel":"leaf","args":[v(0)],"result":[1],"enable":k(1)}],
              "memory":[
                  {"type":f(),"address":v(2),"values":[v(1)],"enable":k(1)},
                  {"type":f(),"address":v(2),"values":[v(3)],"enable":k(1)}]},
          {"name":"leaf","width":2,"inputs":[0],"output":[v(1)],"constraints":[],"memory":[],
              "sends":[{"channel":"square","args":[v(0)],"result":[1],"enable":k(1)}]}
      ]
  }));
  (program.check().unwrap(), artifact)
}

#[test]
fn execution_statistics_report_raw_rows_fixed_heights_and_cache_hits() {
  let (program, artifact) = fixture();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let committed = Backend::for_batch_verification(&plan, parameters()).unwrap();
  let stats_only = Backend::for_statistics(&plan, parameters()).unwrap();
  let planning = Backend::for_planning(&plan, parameters(), None).unwrap();
  let record = program.execute("root", vec![3]).unwrap();
  let stats = stats_only.execution_statistics(&record);
  assert_eq!(stats.log_blowup, parameters().log_blowup);
  assert_eq!(stats.extension_degree, 3);
  let rows: Vec<_> =
    stats.circuits.iter().map(|c| (c.rows, c.cache_hits)).collect();
  // root and leaf each run once; the fixed table has 4 rows (3 used in
  // its definition); store+load share one ROM row with multiplicity 2.
  assert_eq!(rows, vec![(1, 0), (1, 0), (4, 0), (1, 1)]);
  assert_eq!(stats.circuits[3].shape.name, "<ROM:1>");
  let serialized = serde_json::to_value(stats).unwrap();
  assert_eq!(
    serialized,
    serde_json::to_value(committed.execution_statistics(&record)).unwrap()
  );
  assert_eq!(
    serialized,
    serde_json::to_value(planning.execution_statistics(&record)).unwrap()
  );
  assert_eq!(serialized["circuits"][2]["preprocessed_height"], 4);
  assert!(serialized["circuits"][0]["stage1_width"].is_number());
  assert!(serialized["circuits"][0].get("fft_cost").is_none());
  // Commitment-free planning matches committed planning on the same options.
  let options =
    planning::Options { max_ram_bytes: Some(1 << 30), ..Default::default() };
  assert_eq!(
    serde_json::to_value(stats_only.plan_fixed(&options, 0).unwrap()).unwrap(),
    serde_json::to_value(committed.plan_fixed(&options, 0).unwrap()).unwrap()
  );
  assert_eq!(
    serde_json::to_value(stats_only.plan_record(&record, &options, 0).unwrap())
      .unwrap(),
    serde_json::to_value(committed.plan_record(&record, &options, 0).unwrap())
      .unwrap()
  );
  // Commitment-free backends fail closed on key export, witness generation,
  // proving and verification.
  assert!(stats_only.verifying_key_bytes().is_err());
  assert!(stats_only.generate(&record, "root", &[3]).is_err());
  assert!(stats_only.generate_stage_1(&record, "root", &[3]).is_err());
  assert!(stats_only.prepare_stage_1(&record, "root", &[3]).is_err());
  let trace = plan.generate(&record, "root", &[3], true).unwrap();
  assert!(stats_only.witness(&record, &trace).is_err());
  let witness = committed.generate(&record, "root", &[3]).unwrap();
  assert!(
    stats_only
      .prove_batch(
        "root",
        &[3],
        &[9],
        witness,
        1,
        multi_stark::batch::Retention::Retain
      )
      .is_err()
  );
}

#[test]
fn proves_calls_fixed_maps_and_rom_and_verifies_without_record() {
  let (program, artifact) = fixture();
  let plan = TracePlan::new(&program, activate(artifact.clone())).unwrap();
  let backend = Backend::new_below_floor(&plan, toy_parameters()).unwrap();
  let record = program.execute("root", vec![3]).unwrap();
  let trace = plan.generate(&record, "root", &[3], true).unwrap();
  let witness = backend.witness(&record, &trace).unwrap();
  assert_eq!(witness.traces[2].height(), 4);
  let mut expected_rom = vec![Val::ZERO; 1 + rom_lanes(1) * 3];
  expected_rom[0] = Val::ZERO;
  expected_rom[1] = Val::from_u64(2);
  expected_rom[2] = Val::ONE;
  expected_rom[3] = Val::from_u64(9);
  assert_eq!(witness.traces[3].values, expected_rom);
  let proof = backend.prove("root", &[3], &[9], witness).unwrap();
  drop(trace);
  drop(record);
  drop(backend);
  let bytes = proof.to_bytes().unwrap();
  let proof = Proof::from_bytes(&bytes).unwrap();
  // Independent verifier setup reads only the trusted program/circuits/tables.
  let backend = Backend::new_below_floor(&plan, toy_parameters()).unwrap();
  backend.verify("root", &[3], &[9], &proof).unwrap();
  for (entry, args, output) in [
    ("root", vec![4], vec![9]),
    ("root", vec![3], vec![8]),
    ("missing", vec![3], vec![9]),
    ("root", vec![], vec![9]),
    ("root", vec![Val::ORDER_U64], vec![9]),
  ] {
    assert!(backend.verify(entry, &args, &output, &proof).is_err());
  }
  // A fixed-table commitment belongs to verification, not to the witness.
  let mut different = program.program().clone();
  different.tables[1].rows[1][0] = 10;
  let different = different.check().unwrap();
  let different_plan = TracePlan::new(&different, activate(artifact)).unwrap();
  let different_backend =
    Backend::new_below_floor(&different_plan, toy_parameters()).unwrap();
  assert!(different_backend.verify("root", &[3], &[9], &proof).is_err());
  let mut wrong_height = proof.clone();
  wrong_height.log_degrees[2] = 1;
  assert!(
    backend
      .verify("root", &[3], &[9], &wrong_height)
      .unwrap_err()
      .contains("fixed table height")
  );
  let mut inactive = proof;
  inactive.active[2] = false;
  inactive.log_degrees.remove(2);
  assert!(
    backend
      .verify("root", &[3], &[9], &inactive)
      .unwrap_err()
      .contains("inactive fixed table")
  );
}

#[test]
fn map_overrides_populate_witnesses_but_cannot_replace_certifying_tables() {
  use crate::maps::MapOverrides;
  use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
  };

  let (program, mut artifact) = fixture();
  // Retain the square result as an intermediate: population must call the
  // binding rather than simply copying the recorded function return value.
  artifact.functions[1].witnesses = 3;
  artifact.functions[1].output = vec![2];
  artifact.functions[1].steps.push(
    serde_json::from_value(step(json!({
        "op":"assign","dest":[2],"values":[v(1)]
    })))
    .unwrap(),
  );
  artifact.functions[1].writes =
    serde_json::from_value(json!(writes(3))).unwrap();
  artifact.chips[1].width = 3;
  artifact.chips[1].output = vec![Polynomial::Var(2)];
  artifact.chips[1]
    .constraints
    .push(Polynomial::Sub(Box::new([Polynomial::Var(1), Polynomial::Var(2)])));
  let plan = TracePlan::new(&program, activate(artifact.clone())).unwrap();
  let backend = Backend::new_below_floor(&plan, toy_parameters()).unwrap();
  let original = program.execute("root", vec![3]).unwrap();
  let reference =
    plan.generate_reference(&original, "root", &[3], true).unwrap();
  for (correct, fixed) in
    [(true, false), (false, false), (true, true), (false, true)]
  {
    let calls = Arc::new(AtomicUsize::new(0));
    let captured = calls.clone();
    let mut maps = MapOverrides::new();
    let provider = move |x: u64| {
      captured.fetch_add(1, Ordering::Relaxed);
      let row = x
        .checked_sub(2)
        .filter(|&row| row < 3)
        .map(|row| usize::try_from(row).unwrap())
        .ok_or_else(|| "no table entry for map input".to_owned())?;
      Ok((row, [x * x + u64::from(!correct)]))
    };
    if fixed {
      maps.insert_fixed::<1, 1>("square", move |[x]| provider(x)).unwrap();
    } else {
      maps
        .insert("square", 1, 1, move |args, out| {
          let (row, output) = provider(args[0])?;
          out.copy_from_slice(&output);
          Ok(row)
        })
        .unwrap();
    }
    let prepared =
      program.prepare_hints(&[]).unwrap().with_map_overrides(&maps).unwrap();
    // Binding checks row numbers for every immutable table input once.
    calls.store(0, Ordering::Relaxed);
    let record = prepared.execute("root", vec![3]).unwrap();
    assert_eq!(record.output, [if correct { 9 } else { 10 }]);
    assert_eq!(calls.load(Ordering::Relaxed), 1);
    drop(prepared);
    drop(maps);
    let trace = plan.generate(&record, "root", &[3], true).unwrap();
    assert_eq!(calls.load(Ordering::Relaxed), 2);
    assert_eq!(plan.check(&record, &trace, "root", &[3]).is_ok(), correct);
    if correct {
      assert_eq!(record.queries, original.queries);
      assert_eq!(trace, reference);
    }
    let witness = backend.generate(&record, "root", &[3]).unwrap();
    assert_eq!(calls.load(Ordering::Relaxed), 3);
    let proof = backend.prove("root", &[3], &record.output, witness).unwrap();
    // Construct a verifier from the program/artifact alone, with no overrides.
    let verifier_program = program.program().clone().check().unwrap();
    let verifier_plan =
      TracePlan::new(&verifier_program, activate(artifact.clone())).unwrap();
    let verifier =
      Backend::new_below_floor(&verifier_plan, toy_parameters()).unwrap();
    assert_eq!(
      verifier.verify("root", &[3], &record.output, &proof).is_ok(),
      correct
    );
    // A different prepared program must not donate its static map bindings.
    assert!(verifier_plan.generate(&record, "root", &[3], true).is_err());
  }
}

#[test]
fn an_accelerator_cannot_certify_a_missing_input_by_returning_a_valid_row() {
  let (program, artifact) = fixture();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend = Backend::new_below_floor(&plan, toy_parameters()).unwrap();
  let mut maps = crate::maps::MapOverrides::<u64>::new();
  maps
    .insert_fixed::<1, 1>("square", |[x]| {
      // Correct numbering on all three table rows (2, 3, 4), so binding
      // succeeds. Deliberately aliases the missing input 5 to the row for 2.
      let row = if x == 5 { 0 } else { usize::try_from(x).unwrap() - 2 };
      Ok((row, [x * x]))
    })
    .unwrap();
  let record = program
    .prepare_hints(&[])
    .unwrap()
    .with_map_overrides(&maps)
    .unwrap()
    .execute("root", vec![5])
    .unwrap();
  assert_eq!(record.output, [25]);
  let trace = plan.generate(&record, "root", &[5], true).unwrap();
  assert!(plan.check(&record, &trace, "root", &[5]).is_err());
  let witness = backend.generate(&record, "root", &[5]).unwrap();
  let proof = backend.prove("root", &[5], &[25], witness).unwrap();
  assert!(backend.verify("root", &[5], &[25], &proof).is_err());
}

#[test]
fn proof_rejects_corrupt_counts_memory_and_fixed_lookup() {
  let (program, artifact) = fixture();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend = Backend::new_below_floor(&plan, toy_parameters()).unwrap();
  let record = program.execute("root", vec![3]).unwrap();
  let trace = plan.generate(&record, "root", &[3], true).unwrap();
  let witness = backend.witness(&record, &trace).unwrap();
  let reject = |traces: Vec<RowMajorMatrix<Val>>| {
    // Recompute every lookup from the malicious main trace and actually
    // run the STARK, without relying on witness-construction diagnostics.
    let witness = SystemWitness::from_stage_1(traces, &backend.system);
    let proof = backend.prove("root", &[3], &[9], witness).unwrap();
    assert!(backend.verify("root", &[3], &[9], &proof).is_err());
  };
  let mut bad = witness.traces.clone();
  bad[0].values[5] += Val::ONE; // excess root provide count
  reject(bad);
  let mut bad = witness.traces.clone();
  bad[2].values[1] = Val::ZERO; // missing fixed square(3) provider
  reject(bad);
  let mut bad = witness.traces.clone();
  bad[3].values[3] += Val::ONE; // wrong ROM payload
  reject(bad);
  let mut bad = witness.traces.clone();
  let mut rom_row = bad[3].values.clone();
  rom_row[0] = Val::ONE;
  bad[3].values = [rom_row.clone(), rom_row.clone()].concat();
  reject(bad); // balanced value lookups, but duplicate local addresses
  let mut bad = witness.traces.clone();
  let mut padding = rom_row.clone();
  padding[1] = Val::ZERO;
  bad[3].values = [rom_row, padding].concat();
  reject(bad); // balanced lookups, but padding illegally supplies a cell
}

#[test]
fn recorded_lookup_counts_are_checked_by_the_proof() {
  let (program, artifact) = fixture();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend = Backend::new_below_floor(&plan, toy_parameters()).unwrap();
  let record = program.execute("root", vec![3]).unwrap();
  let trace = plan.generate(&record, "root", &[3], true).unwrap();
  for corrupt_memory in [false, true] {
    let mut bad = record.clone();
    if corrupt_memory {
      *bad.memory.multiplicity_mut(0) += 1;
    } else {
      bad.queries.tables[2].bump(0).unwrap();
    }
    let witness = backend.witness(&bad, &trace).unwrap();
    let proof = backend.prove("root", &[3], &[9], witness).unwrap();
    assert!(backend.verify("root", &[3], &[9], &proof).is_err());
  }
  let mut bad = record.clone();
  // A fixed row that was never queried must still be checked before its
  // integer multiplicity is converted to a field element.
  bad.queries.tables[2].static_map.as_mut().unwrap().counts[0] = Val::ORDER_U64;
  assert!(backend.witness(&bad, &trace).is_err());
}

/// Interleave widths 0, 1 and 2, including different types of width 1.
/// The final scalar may share an interned cell with an earlier store.
fn mixed_memory() -> (CheckedProgram, TraceArtifact) {
  let unit = json!({"kind":"tuple","items":[]});
  let pair = json!({"kind":"tuple","items":[f(),f()]});
  let singleton = json!({"kind":"tuple","items":[f()]});
  let mut code = vec![];
  let mut steps = vec![];
  let mut memory = vec![];
  for (ty, values, pointer, dest) in [
    (f(), vec![0], 3, vec![9]),
    (pair, vec![0, 1], 4, vec![10, 11]),
    (unit, vec![], 5, vec![]),
    (singleton, vec![1], 6, vec![12]),
    (f(), vec![1], 7, vec![13]),
    (f(), vec![2], 8, vec![14]),
  ] {
    code.push(json!({"op":"store","type":ty,"value":values,"dest":pointer}));
    code.push(json!({"op":"load","type":ty,"pointer":pointer,"dest":dest}));
    let values: Vec<_> = values.into_iter().map(v).collect();
    steps.push(step(
      json!({"op":"store","type":ty,"values":values,"dest":pointer}),
    ));
    steps.push(step(
      json!({"op":"load","type":ty,"address":v(pointer),"dest":dest}),
    ));
    memory.push(
      json!({"type":ty,"address":v(pointer),"values":values,"enable":k(1)}),
    );
    let loaded: Vec<_> = dest.into_iter().map(v).collect();
    memory.push(
      json!({"type":ty,"address":v(pointer),"values":loaded,"enable":k(1)}),
    );
  }
  code.push(json!({"op":"ret","value":[14]}));
  let program: Program = serde_json::from_value(json!({
        "version":1,"modulus":Val::ORDER_U64,"enums":[],"maps":[],"tables":[],
        "functions":[{"name":"root","params":[f(),f(),f()],"result":f(),"registers":15,"code":code}],
        "entries":[{"name":"root","function":0,"inputs":[f(),f(),f()],"output":f()}]
    })).unwrap();
  let artifact = raw_artifact(json!({
      "version":1,"modulus":Val::ORDER_U64,
      "functions":[{"name":"root","chip":"root","witnesses":15,"inputs":[0,1,2],
          "output":[14],"steps":steps,"writes":writes(15)}],
      "chips":[{"name":"root","width":15,"inputs":[0,1,2],"output":[v(14)],
          "constraints":[],"sends":[],"memory":memory}]
  }));
  let mut program = program.check().unwrap();
  let unused: Type =
    serde_json::from_value(json!({"kind":"tuple","items":[f(),f(),f(),f()]}))
      .unwrap();
  program.memory_layouts.insert(
    unused.clone(),
    unused.layout(&program.program.enums, &mut vec![]).unwrap(),
  );
  (program, artifact)
}

/// `tests/fixtures/memory.ixa` is [`mixed_memory`]'s program and activated
/// trace, for crates that read fixtures from packages. Set
/// `AIUR_WRITE_FIXTURES=1` to rewrite it.
#[test]
fn memory_fixture_is_current() {
  let (program, artifact) = mixed_memory();
  let package = crate::artifact::Package {
    program: program.program().clone(),
    trace: Some(activate(artifact)),
  };
  let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/memory.ixa");
  if std::env::var_os("AIUR_WRITE_FIXTURES").is_some() {
    std::fs::write(path, package.encode()).unwrap();
  }
  let stored = crate::artifact::Package::decode(&std::fs::read(path).unwrap());
  assert_eq!(stored.unwrap(), package, "rewrite with AIUR_WRITE_FIXTURES=1");
}

#[test]
fn width_local_rom_shares_types_and_preserves_functionality() {
  let (program, artifact) = mixed_memory();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend = Backend::new_below_floor_with_rom_layout(
    &plan,
    toy_parameters(),
    RomLayout::Scalar,
  )
  .unwrap();
  let index =
    |name: &str| backend.names.iter().position(|n| n == name).unwrap();
  assert!(!backend.names.iter().any(|n| n == "<ROM:addresses>"));
  for args in [[3, 0, 7], [3, 0, 3], [3, 3, 3]] {
    let record = program.execute("root", args.to_vec()).unwrap();
    compare_generated(&backend, &record, "root", &args);
    let witness = backend.generate(&record, "root", &args).unwrap();
    let scalar = &witness.traces[index("<ROM:1>")];
    assert_eq!(witness.traces[index("<ROM:0>")].values[2], Val::ZERO);
    assert_eq!(scalar.width, 4);
    assert_eq!(witness.traces[index("<ROM:2>")].width, 5);
    assert_eq!(witness.traces[index("<ROM:2>")].values[2], Val::ZERO);
    assert_eq!(witness.traces[index("<ROM:4>")].height(), 0);
    // Field and singleton tuple stores of the same words share a row.
    let distinct = args.iter().collect::<std::collections::BTreeSet<_>>().len();
    assert_eq!(record.memory.len(), distinct + 2);
    assert_eq!(scalar.height(), distinct.next_power_of_two());
    if args == [3, 3, 3] {
      assert_eq!(scalar.values[0], Val::from_u64(8));
    }
  }

  let args = [3, 0, 7];
  let record = program.execute("root", args.to_vec()).unwrap();
  let witness = backend.generate(&record, "root", &args).unwrap();
  let reject = |traces: Vec<RowMajorMatrix<Val>>| {
    let forged = SystemWitness::from_stage_1(traces, &backend.system);
    let proof = backend.prove("root", &args, &[7], forged).unwrap();
    assert!(backend.verify("root", &args, &[7], &proof).is_err());
  };
  let scalar = index("<ROM:1>");
  let pair = index("<ROM:2>");

  // The two widths already reuse address zero. Neither can supply the
  // other's message, even when the longer payload only adds a zero suffix.
  let mut bad = witness.traces.clone();
  bad[pair].values[0] = Val::ZERO;
  bad[scalar].values[0] += Val::from_u64(2);
  reject(bad);

  // Conflicting payloads at one width-local address are forbidden even
  // when every lookup balances: redirect both the store and load together.
  let mut bad = witness.traces.clone();
  bad[0].values[6] = Val::ZERO;
  bad[0].values[7] = Val::ZERO;
  bad[scalar].values[6] = Val::ZERO;
  reject(bad);

  let mut bad = witness.traces.clone();
  bad[pair].values.clear();
  reject(bad);
  // Zero-use rows still cannot duplicate an existing local address.
  let mut bad = witness.traces.clone();
  let mut duplicate = bad[scalar].values[..4].to_vec();
  duplicate[0] = Val::ZERO;
  bad[scalar].values[12..16].copy_from_slice(&duplicate);
  reject(bad);

  // An unreachable cell in an otherwise unused width is harmless. Its
  // nominal interpretations need not be canonical until a stored pointer
  // with the appropriate type reaches it.
  let mut extra = witness.traces.clone();
  let unused = index("<ROM:4>");
  extra[unused].values = vec![Val::ZERO; 7];
  extra[unused].values[1] = Val::ONE;
  let extra = SystemWitness::from_stage_1(extra, &backend.system);
  let proof = backend.prove("root", &args, &[7], extra).unwrap();
  backend.verify("root", &args, &[7], &proof).unwrap();
}

fn identity(unit: bool) -> (CheckedProgram, TraceArtifact) {
  let ty = if unit { json!({"kind":"tuple","items":[]}) } else { f() };
  let n = usize::from(!unit);
  let program: Program = serde_json::from_value(json!({
      "version":1,"modulus":Val::ORDER_U64,"enums":[],"maps":[],"tables":[],
      "functions":[{"name":"id","params":[ty],"result":ty,"registers":n,
          "code":[{"op":"ret","value":(0..n).collect::<Vec<_>>()}]}],
      "entries":[{"name":"id","function":0,"inputs":[ty],"output":ty}]
  }))
  .unwrap();
  let artifact = raw_artifact(json!({
      "version":1,"modulus":Val::ORDER_U64,
      "functions":[{"name":"id","chip":"id","witnesses":n,"inputs":(0..n).collect::<Vec<_>>(),
          "output":(0..n).collect::<Vec<_>>(),"steps":[],"writes":writes(n)}],
      "chips":[{"name":"id","width":n,"inputs":(0..n).collect::<Vec<_>>(),
          "output":(0..n).map(v).collect::<Vec<_>>(),"constraints":[],"sends":[],"memory":[]}]
  }));
  (program.check().unwrap(), artifact)
}

#[test]
fn proves_zero_width_and_height_one_without_auxiliary_tables() {
  for unit in [true, false] {
    let (program, artifact) = identity(unit);
    let plan = TracePlan::new(&program, activate(artifact)).unwrap();
    let backend = Backend::new_below_floor(&plan, toy_parameters()).unwrap();
    let args: Vec<_> = if unit { vec![] } else { vec![7] };
    let record = program.execute("id", args.clone()).unwrap();
    let trace = plan.generate(&record, "id", &args, true).unwrap();
    let witness = backend.witness(&record, &trace).unwrap();
    assert_eq!(witness.traces[0].height(), 1);
    assert_eq!(witness.traces[0].width, if unit { 2 } else { 3 });
    let proof = backend.prove("id", &args, &args, witness).unwrap();
    backend.verify("id", &args, &args, &proof).unwrap();
  }
}

#[test]
fn zero_padding_verifies_but_inactive_providers_and_nonboolean_rows_do_not() {
  let (program, artifact) = identity(false);
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend = Backend::new_below_floor(&plan, toy_parameters()).unwrap();
  let record = program.execute("id", vec![7]).unwrap();
  let mut trace = plan.generate(&record, "id", &[7], true).unwrap();
  let matrix = &mut trace.matrices[0];
  matrix.height = 2;
  matrix.values.extend([0, 0]);
  matrix.multiplicities.push(0);
  plan.check(&record, &trace, "id", &[7]).unwrap();
  let witness = backend.witness(&record, &trace).unwrap();
  assert_eq!(
    witness.traces[0].values,
    [Val::from_u64(7), Val::ONE, Val::ONE, Val::ZERO, Val::ZERO, Val::ZERO]
  );
  let proof = backend.prove("id", &[7], &[7], witness.clone()).unwrap();
  backend.verify("id", &[7], &[7], &proof).unwrap();

  // These forgeries keep the public lookup balance exactly correct. Only
  // the selector/count constraints prevent the inactive row from proving it.
  for rows in [[7, 1, 0, 7, 0, 1], [7, 2, 1, 0, 0, 0]] {
    let mut bad = witness.traces.clone();
    bad[0].values = rows.into_iter().map(Val::from_u64).collect();
    let forged = SystemWitness::from_stage_1(bad, &backend.system);
    let proof = backend.prove("id", &[7], &[7], forged).unwrap();
    assert!(backend.verify("id", &[7], &[7], &proof).is_err());
  }

  trace.matrices[0].multiplicities = vec![0, 1];
  trace.matrices[0].values[2] = 7;
  assert!(plan.check(&record, &trace, "id", &[7]).is_err());
  assert!(backend.witness(&record, &trace).is_err());
}

#[test]
fn checks_field_parameters_domains_and_shapes_before_proving() {
  let (program, artifact) = identity(false);
  let plan = TracePlan::new(&program, activate(artifact.clone())).unwrap();
  assert!(
    Backend::new(&plan, Parameters { log_blowup: 0, ..parameters() }).is_err()
  );
  assert!(
    Backend::new(&plan, Parameters { num_queries: 0, ..parameters() }).is_err()
  );
  let backend = Backend::new(&plan, parameters()).unwrap();
  assert!(backend.check_shape(&[true], &[32]).is_err());
  assert!(backend.check_shape(&[true], &[]).is_err());
  assert!(backend.check_shape(&[true], &[0, 0]).is_err());
  assert!(backend.check_shape(&[false], &[]).is_err());
  let record = program.execute("id", vec![7]).unwrap();
  let mut trace = plan.generate(&record, "id", &[7], true).unwrap();
  trace.matrices[0].multiplicities[0] = Val::ORDER_U64;
  assert!(backend.witness(&record, &trace).is_err());
  let mut small = program.program().clone();
  small.modulus = 97;
  let small = small.check().unwrap();
  let mut artifact = artifact;
  artifact.modulus = 97;
  let plan = TracePlan::new(&small, activate(artifact)).unwrap();
  assert!(Backend::new(&plan, parameters()).is_err());
}

#[test]
fn arithmetic_constraints_are_enforced_even_when_lookups_balance() {
  let (program, mut artifact) = identity(false);
  let mut program = program.program().clone();
  program.functions[0].registers = 2;
  program.functions[0].code = serde_json::from_value(json!([
      {"op":"binary","operator":"mul","left":0,"right":0,"dest":1},
      {"op":"ret","value":[1]}
  ]))
  .unwrap();
  let program = program.check().unwrap();
  artifact.functions[0].witnesses = 2;
  artifact.functions[0].output = vec![1];
  artifact.functions[0].writes =
    serde_json::from_value(json!(writes(2))).unwrap();
  artifact.chips[0].width = 2;
  artifact.chips[0].output = vec![Polynomial::Var(1)];
  artifact.chips[0].constraints = serde_json::from_value(json!([
      {"sub":[v(1),{"mul":[v(0),v(0)]}]}
  ]))
  .unwrap();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend = Backend::new_below_floor(&plan, toy_parameters()).unwrap();
  let record = program.execute("id", vec![7]).unwrap();
  let trace = plan.generate(&record, "id", &[7], true).unwrap();
  let witness = backend.witness(&record, &trace).unwrap();
  let proof = backend.prove("id", &[7], &[49], witness.clone()).unwrap();
  backend.verify("id", &[7], &[49], &proof).unwrap();
  let mut bad = witness.traces;
  bad[0].values[1] = Val::from_u64(48);
  let witness = SystemWitness::from_stage_1(bad, &backend.system);
  let proof = backend.prove("id", &[7], &[48], witness).unwrap();
  assert!(backend.verify("id", &[7], &[48], &proof).is_err());
}

#[test]
fn shares_fixed_columns_and_handles_empty_maps_and_inactive_chips() {
  let (program, mut artifact) = identity(true);
  let mut program = program.program().clone();
  let mut unused = program.functions[0].clone();
  unused.name = "unused".into();
  program.functions.push(unused);
  let mut unused = artifact.functions[0].clone();
  unused.name = "unused".into();
  unused.chip = "unused".into();
  artifact.functions.push(unused);
  let mut unused = artifact.chips[0].clone();
  unused.name = "unused".into();
  artifact.chips.push(unused);
  let unit = json!({"kind":"tuple","items":[]});
  let input = json!({"kind":"tuple","items":[unit]});
  program.tables = serde_json::from_value(json!([
      {"name":"unit_input","type":input,"rows":[[]]},
      {"name":"unit_output","type":unit,"rows":[[]]},
      {"name":"empty_input","type":input,"rows":[]},
      {"name":"empty_output","type":unit,"rows":[]}
  ]))
  .unwrap();
  program.maps = serde_json::from_value(json!([
      {"name":"a","params":[unit],"result":unit,"input":0,"output":1},
      {"name":"b","params":[unit],"result":unit,"input":0,"output":1},
      {"name":"empty","params":[unit],"result":unit,"input":2,"output":3}
  ]))
  .unwrap();
  let program = program.check().unwrap();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend = Backend::new_below_floor(&plan, toy_parameters()).unwrap();
  assert_eq!(backend.statistics()[2].stage1_width, 2);
  assert_eq!(backend.statistics()[2].preprocessed_width, 1);
  let record = program.execute("id", vec![]).unwrap();
  compare_generated(&backend, &record, "id", &[]);
  let trace = plan.generate(&record, "id", &[], true).unwrap();
  let witness = backend.witness(&record, &trace).unwrap();
  let proof = backend.prove("id", &[], &[], witness).unwrap();
  assert_eq!(proof.active, [true, false, true, false]);
  backend.verify("id", &[], &[], &proof).unwrap();
}

#[test]
fn fixed_tables_share_height_without_sharing_domains_or_row_order() {
  let (program, mut artifact) = fixture();
  let mut program = program.program().clone();
  program.tables.extend(
        serde_json::from_value::<Vec<crate::bytecode::Table>>(json!([
            {"name":"pairs","type":{"kind":"tuple","items":[f(),f()]},"rows":[[4,4],[2,2],[3,3]]},
            {"name":"sums","type":f(),"rows":[[8],[4],[6]]}
        ]))
        .unwrap(),
    );
  program.maps.push(
    serde_json::from_value(json!({
        "name":"sum","params":[f(),f()],"result":f(),"input":2,"output":3
    }))
    .unwrap(),
  );
  program.functions[1].registers = 4;
  program.functions[1].code = serde_json::from_value(json!([
      {"op":"call","function":2,"args":[0],"dest":[1]},
      {"op":"call","function":3,"args":[0,0],"dest":[2]},
      {"op":"binary","operator":"add","left":1,"right":2,"dest":3},
      {"op":"ret","value":[3]}
  ]))
  .unwrap();
  artifact.functions[1].witnesses = 4;
  artifact.functions[1].output = vec![3];
  artifact.functions[1].writes =
    serde_json::from_value(json!(writes(4))).unwrap();
  artifact.functions[1].steps.extend(
    serde_json::from_value::<Vec<crate::trace::PopulationStep>>(json!([
      step(json!({"op":"call","name":"sum","args":[v(0),v(0)],"dest":[2]})),
      step(json!({"op":"assign","dest":[3],"values":[{"add":[v(1),v(2)]}]}))
    ]))
    .unwrap(),
  );
  artifact.chips[1].width = 4;
  artifact.chips[1].output = vec![Polynomial::Var(3)];
  artifact.chips[1].constraints = serde_json::from_value(json!([
      {"sub":[v(3),{"add":[v(1),v(2)]}]}
  ]))
  .unwrap();
  artifact.chips[1].sends.push(
    serde_json::from_value(json!({
        "channel":"sum","args":[v(0),v(0)],"result":[2],"enable":k(1)
    }))
    .unwrap(),
  );
  let program = program.check().unwrap();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend = Backend::new_below_floor(&plan, toy_parameters()).unwrap();
  assert_eq!(backend.tables.len(), 1);
  assert_eq!(backend.statistics()[2].stage1_width, 2);
  assert_eq!(backend.statistics()[2].preprocessed_width, 6);
  let record = program.execute("root", vec![3]).unwrap();
  assert_eq!(record.output, [15]);
  compare_generated(&backend, &record, "root", &[3]);
  let witness = backend.generate(&record, "root", &[3]).unwrap();
  // square(3) is row 1; sum(3,3) is row 2, in the same physical chip.
  assert_eq!(
    witness.traces[2].values,
    [
      Val::ZERO,
      Val::ZERO,
      Val::ONE,
      Val::ZERO,
      Val::ZERO,
      Val::ONE,
      Val::ZERO,
      Val::ZERO
    ]
  );
  let proof = backend.prove("root", &[3], &[15], witness.clone()).unwrap();
  backend.verify("root", &[3], &[15], &proof).unwrap();
  let mut bad = witness.traces;
  bad[2].values[3] = Val::ONE;
  bad[2].values[5] = Val::ZERO;
  let proof = backend
    .prove(
      "root",
      &[3],
      &[15],
      SystemWitness::from_stage_1(bad, &backend.system),
    )
    .unwrap();
  assert!(backend.verify("root", &[3], &[15], &proof).is_err());
}

#[test]
fn native_field_witnesses_and_proofs_match_the_integer_backend() {
  let (raw, artifact) = fixture();
  let native = raw.program().clone().check_field::<Val>().unwrap();
  let raw_plan = TracePlan::new(&raw, activate(artifact.clone())).unwrap();
  let plan = TracePlan::new(&native, activate(artifact)).unwrap();
  let raw_record = raw.execute("root", vec![3]).unwrap();
  let args = [Val::from_u64(3)];
  let mut overrides = crate::maps::MapOverrides::<Val>::new();
  overrides
    .insert("square", 1, 1, |input, output| {
      // Only the row index needs an integer; the answer uses field arithmetic.
      output[0] = input[0] * input[0];
      input[0]
        .as_canonical_u64()
        .checked_sub(2)
        .filter(|&row| row < 3)
        .map(|row| usize::try_from(row).unwrap())
        .ok_or_else(|| "no table entry for map input".into())
    })
    .unwrap();
  let record = native
    .prepare_hints(&[])
    .unwrap()
    .with_map_overrides(&overrides)
    .unwrap()
    .execute("root", args.to_vec())
    .unwrap();
  let trace = plan.generate(&record, "root", &args, true).unwrap();
  assert_eq!(
    trace,
    plan.generate_reference(&record, "root", &args, true).unwrap()
  );
  plan.check(&record, &trace, "root", &args).unwrap();
  assert_eq!(
    serde_json::to_value(&trace).unwrap(),
    serde_json::to_value(
      raw_plan.generate(&raw_record, "root", &[3], true).unwrap()
    )
    .unwrap()
  );
  let raw_backend =
    Backend::new_below_floor(&raw_plan, toy_parameters()).unwrap();
  let backend = Backend::new_below_floor(&plan, toy_parameters()).unwrap();
  let expected = raw_backend.generate(&raw_record, "root", &[3]).unwrap();
  let witness = backend.generate(&record, "root", &args).unwrap();
  for (a, b) in expected.traces.iter().zip(&witness.traces) {
    assert_eq!(a.width, b.width);
    assert_eq!(a.values, b.values);
  }
  let proof = backend.prove("root", &args, &record.output, witness).unwrap();
  backend.verify("root", &args, &record.output, &proof).unwrap();
  raw_backend.verify("root", &[3], &[9], &proof).unwrap();
  assert!(backend.verify("root", &args, &[Val::from_u64(10)], &proof).is_err());
  compare_generated(&backend, &record, "root", &args);
}

#[test]
fn resource_plan_matches_generated_trace_and_selects_retention() {
  use super::planning::{Options, RetentionPolicy};
  let (program, artifact) = fixture();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend = host_lookups(&plan);
  let record = program.execute("root", vec![3]).unwrap();
  let actual = backend.generate_stage_1(&record, "root", &[3]).unwrap();
  let generous =
    Options { max_ram_bytes: Some(u64::MAX), ..Default::default() };
  let measured = backend.plan_batch(&record, &generous).unwrap();
  assert_eq!(
    measured.stage1_cells,
    actual.iter().map(|m| m.values.len() as u64).sum::<u64>()
  );
  assert!(measured.fits);
  let heights: Vec<_> =
    backend
      .system
      .circuits
      .iter()
      .map(|c| {
        if c.preprocessed_height == 0 { 32768 } else { c.preprocessed_height }
      })
      .collect();
  let retained = backend
    .plan_heights(
      &heights,
      &Options { max_rows: Some(256), ..generous.clone() },
      0,
    )
    .unwrap();
  let regenerated = backend
    .plan_heights(
      &heights,
      &Options {
        max_rows: Some(256),
        retention: RetentionPolicy::Regenerate,
        ..generous.clone()
      },
      0,
    )
    .unwrap();
  assert_eq!(retained.shards, 128);
  assert_eq!(retained.retention, RetentionPolicy::Retain);
  assert!(retained.proving_peak_bytes > regenerated.proving_peak_bytes);
  let automatic = backend
    .plan_heights(
      &heights,
      &Options {
        max_rows: Some(256),
        max_ram_bytes: Some(
          regenerated.proving_peak_bytes.max(regenerated.generation_peak_bytes),
        ),
        ..Default::default()
      },
      0,
    )
    .unwrap();
  assert!(automatic.fits);
  assert_eq!(automatic.retention, RetentionPolicy::Regenerate);
  let impossible = backend
    .plan_heights(
      &heights,
      &Options { max_ram_bytes: Some(1), ..Default::default() },
      0,
    )
    .unwrap();
  assert!(!impossible.fits);
  assert!(impossible.suggested_parts > 1);
  let floor = backend.plan_fixed(&generous, 0).unwrap();
  assert_eq!(floor.shards, 1);
  assert!(floor.stage1_cells < regenerated.stage1_cells);
  assert!(
    !backend
      .plan_fixed(
        &Options {
          max_ram_bytes: Some(floor.proving_peak_bytes - 1),
          ..Default::default()
        },
        0
      )
      .unwrap()
      .fits
  );
  let mut wrong = heights;
  let table = backend
    .system
    .circuits
    .iter()
    .position(|c| c.preprocessed_height > 0)
    .unwrap();
  wrong[table] *= 2;
  assert!(backend.plan_heights(&wrong, &generous, 0).is_err());
  #[cfg(not(feature = "cuda"))]
  assert!(
    Options { device: Some(0), ..Default::default() }.validate().is_err()
  );
}

#[test]
fn device_cell_budget_bounds_every_shard() {
  use super::planning::Options;
  let (program, artifact) = fixture();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend =
    Backend::for_batch_below_floor(&plan, toy_parameters()).unwrap();
  let heights: Vec<_> =
    backend
      .system
      .circuits
      .iter()
      .map(|c| {
        if c.preprocessed_height == 0 { 32768 } else { c.preprocessed_height }
      })
      .collect();
  let generous =
    Options { max_ram_bytes: Some(u64::MAX), ..Default::default() };
  let with = |cells, rows| Options {
    max_cells: Some(cells),
    max_rows: rows,
    ..generous.clone()
  };
  let whole = backend.plan_heights(&heights, &with(u64::MAX, None), 0).unwrap();
  assert_eq!((whole.shards, whole.max_rows), (1, 32768));
  assert_eq!(whole.device_cells, Some(u64::MAX));
  // One row per circuit plus the full fixed tables cannot be split further.
  let floor =
    backend.plan_heights(&heights, &with(u64::MAX, Some(1)), 0).unwrap();
  assert!(floor.shard_cells < whole.shard_cells);
  let limit = (whole.shard_cells + floor.shard_cells) / 2;
  let bounded = backend.plan_heights(&heights, &with(limit, None), 0).unwrap();
  assert!(bounded.fits);
  assert!(bounded.shards > 1 && bounded.shard_cells <= limit);
  assert_eq!(bounded.shards, 32768 / bounded.max_rows);
  // The bound only lowers an explicit row cap; it never raises it.
  let capped =
    backend.plan_heights(&heights, &with(u64::MAX, Some(1024)), 0).unwrap();
  assert_eq!(capped.max_rows, 1024);
  let impossible = backend
    .plan_heights(&heights, &with(floor.shard_cells - 1, None), 0)
    .unwrap();
  assert!(!impossible.fits);
  assert!(
    Options { max_cells: Some(0), ..Default::default() }.validate().is_err()
  );
}
#[cfg(feature = "cuda")]
#[test]
fn cuda_host_plan_omits_device_phases() {
  use super::planning::{Options, RetentionPolicy};
  let (program, artifact) = fixture();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend =
    Backend::for_batch_below_floor(&plan, toy_parameters()).unwrap();
  let rows = 32768;
  let heights: Vec<_> = backend
    .system
    .circuits
    .iter()
    .map(
      |c| if c.preprocessed_height == 0 { rows } else { c.preprocessed_height },
    )
    .collect();
  let (cpu, _, prep) = backend.prove_allocation(&heights, rows);
  let retained = backend.device_host_allocation(&heights, rows, 1, false);
  let regenerated = backend.device_host_allocation(&heights, rows, 1, true);
  // Without the constant upload staging, a copied witness is still below the
  // CPU commitment phases.
  assert!(retained < regenerated && regenerated - (256 << 20) < cpu);
  // Several shards keep a second witness prepared ahead of the prover.
  let half = rows / 2;
  assert!(
    backend.device_host_allocation(&heights, half, 2, true)
      > backend.device_host_allocation(&heights, half, 1, true)
  );
  // A single retained shard is charged its lookups and staging beside the
  // source matrices, not the CPU commitment phases.
  let options = Options {
    max_ram_bytes: Some(u64::MAX),
    max_cells: Some(u64::MAX),
    ..Default::default()
  };
  let whole = backend.plan_heights(&heights, &options, 0).unwrap();
  assert_eq!((whole.shards, whole.retention), (1, RetentionPolicy::Retain));
  let cells: u128 = heights
    .iter()
    .zip(&backend.system.circuits)
    .map(|(&h, c)| h as u128 * c.main_width as u128)
    .sum();
  assert_eq!(u128::from(whole.proving_peak_bytes), cells * 8 + prep + retained);
}
/// The Lean grouping example's package (`Aiur/Examples/Grouping.lean`).
struct Traced {
  program: Program,
  trace: TraceArtifact,
}
fn grouping_fixture() -> Traced {
  let (program, trace) = crate::artifact::Package::decode(include_bytes!(
    concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/grouping.ixa")
  ))
  .and_then(crate::artifact::Package::traced)
  .unwrap();
  Traced { program, trace }
}
#[test]
fn lean_grouped_layout_shares_rows_and_preserves_proofs() {
  let package = grouping_fixture();
  assert_eq!(package.trace.groups.len(), 1);
  let group = &package.trace.groups[0];
  assert_eq!(group.members.len(), 3);
  let selectors: Vec<_> = group.members.iter().map(|m| m.selector).collect();
  let program = package.program.check().unwrap();
  let mut plain = package.trace.clone();
  plain.groups.clear();
  let ungrouped = TracePlan::new(&program, plain).unwrap();
  let plan = TracePlan::new(&program, package.trace).unwrap();
  let backend =
    Backend::for_batch_below_floor(&plan, toy_parameters()).unwrap();
  let plain_backend =
    Backend::for_batch_below_floor(&ungrouped, toy_parameters()).unwrap();
  assert_eq!(plain_backend.statistics().len(), backend.statistics().len() + 2);
  assert!(backend.statistics().iter().all(|c| c.quotient_degree <= 2));
  let entry = "Grouped::run";
  let record = program.execute(entry, vec![3]).unwrap();
  assert_eq!(record.output, vec![140]);
  let reference = ungrouped.generate(&record, entry, &[3], true).unwrap();
  ungrouped.check(&record, &reference, entry, &[3]).unwrap();
  let converted = backend.witness(&record, &reference).unwrap();
  let direct = backend.generate(&record, entry, &[3]).unwrap();
  for (a, b) in converted.traces.iter().zip(&direct.traces) {
    assert_eq!(a.width, b.width);
    assert_eq!(a.values, b.values);
  }
  let ci =
    backend.names.iter().position(|n| n == "arithmetic_and_memory").unwrap();
  assert_eq!(direct.traces[ci].height(), 8);
  assert!(
    direct.traces[ci].values[5 * direct.traces[ci].width..]
      .iter()
      .all(|&v| v == Val::ZERO)
  );
  let expected_cells: u64 =
    direct.traces.iter().map(|t| t.values.len() as u64).sum();
  let budget =
    backend.plan_batch(&record, &planning::Options::default()).unwrap();
  assert_eq!(budget.stage1_cells, expected_cells);
  let proof = backend
    .prove_batch(
      entry,
      &[3],
      &record.output,
      direct.clone(),
      2,
      multi_stark::batch::Retention::Retain,
    )
    .unwrap();
  backend.verify_batch(entry, &[3], &record.output, &proof).unwrap();
  for attack in 0..3 {
    let mut forged = direct.traces.clone();
    let width = forged[ci].width;
    let row = &mut forged[ci].values[..width];
    let active = selectors.iter().position(|&s| row[s] == Val::ONE).unwrap();
    match attack {
      0 => row[selectors[active]] = Val::TWO,
      1 => row[selectors[(active + 1) % selectors.len()]] = Val::ONE,
      _ => {
        // An inactive padding row cannot impersonate a provider.
        forged[ci].values[5 * width + width - 1] = Val::ONE;
      },
    }
    assert!(
      backend
        .prove_batch_stage_1(
          entry,
          &[3],
          &record.output,
          forged,
          8,
          multi_stark::batch::Retention::Retain
        )
        .is_err()
    );
  }
}

/// GPU population (`AIUR_GPU_TRACE=generated`) proves the same bytes as host
/// population, for whole and sharded batches under both retention policies,
/// including a grouped circuit's placement on the device.
#[cfg(feature = "cuda")]
#[test]
fn gpu_population_proves_identically() {
  use multi_stark::batch::Retention;
  let package = grouping_fixture();
  let program = package.program.check().unwrap();
  let plan = TracePlan::new(&program, package.trace).unwrap();
  let mut backend =
    Backend::build_with_lookup_policy(&plan, parameters(), true, None, true)
      .unwrap();
  let plans = super::gpu::DevicePlans::new(&backend);
  let device_circuits: Vec<_> = plans
    .circuits
    .iter()
    .enumerate()
    .filter(|(_, on)| **on)
    .map(|(ci, _)| backend.names[ci].clone())
    .collect();
  assert!(!device_circuits.is_empty(), "fixture has no device circuit");
  let entry = "Grouped::run";
  let record = program.execute(entry, vec![3]).unwrap();
  for rows in [2, 8] {
    for retention in [Retention::Retain, Retention::Regenerate] {
      backend.device_plans = None;
      let host = backend
        .prove_batch_stage_1(
          entry,
          &[3],
          &record.output,
          backend.generate_stage_1(&record, entry, &[3]).unwrap(),
          rows,
          retention,
        )
        .unwrap();
      backend.device_plans = Some(super::gpu::DevicePlans::new(&backend));
      let stage = backend.prepare_stage_1(&record, entry, &[3]).unwrap();
      assert_eq!(
        stage.cells(),
        backend
          .generate_stage_1(&record, entry, &[3])
          .unwrap()
          .iter()
          .map(|t| t.values.len() as u64)
          .sum::<u64>()
      );
      let device = backend
        .prove_stage_one(entry, &[3], &record.output, stage, rows, retention)
        .unwrap();
      assert_eq!(
        device.to_bytes().unwrap(),
        host.to_bytes().unwrap(),
        "{device_circuits:?} with {rows} rows, {retention:?}"
      );
    }
  }
}

/// GPU population of depth circuits (Track A, H1): exact, gap and external
/// slots and the range tables' counting pass prove the same bytes as host
/// population (follow-up G4).
#[cfg(feature = "cuda")]
#[test]
fn gpu_depth_population_proves_identically() {
  use multi_stark::batch::Retention;
  let (program, trace) = depth::depth_fixture();
  let plan = TracePlan::new(&program, trace).unwrap();
  let mut backend =
    Backend::build_with_lookup_policy(&plan, parameters(), true, None, true)
      .unwrap();
  let plans = super::gpu::DevicePlans::new(&backend);
  let fib = backend.names.iter().position(|n| n == "Depth::fib").unwrap();
  assert!(plans.circuits[fib], "fib's gap slots run on the device");
  let entry = "Depth::run";
  let x = depth::at(12);
  let record = program.execute(entry, vec![x]).unwrap();
  let output = record.output.clone();
  for rows in [4, 64] {
    backend.device_plans = None;
    let host = backend
      .prove_batch_stage_1(
        entry,
        &[x],
        &output,
        backend.generate_stage_1(&record, entry, &[x]).unwrap(),
        rows,
        Retention::Retain,
      )
      .unwrap();
    backend.device_plans = Some(super::gpu::DevicePlans::new(&backend));
    let stage = backend.prepare_stage_1(&record, entry, &[x]).unwrap();
    let device = backend
      .prove_stage_one(entry, &[x], &output, stage, rows, Retention::Retain)
      .unwrap();
    assert_eq!(device.to_bytes().unwrap(), host.to_bytes().unwrap());
  }
}

#[test]
fn member_lookup_plans_match_generic_and_prune_grouped_work() {
  let package = grouping_fixture();
  let program = package.program.check().unwrap();
  let plan = TracePlan::new(&program, package.trace).unwrap();
  let backend = Backend::assemble(
    &plan,
    parameters(),
    true,
    RomLayout::Vectorized,
    None,
    false,
    true,
    true,
  )
  .unwrap();
  let record = program.execute("Grouped::run", vec![3]).unwrap();
  let witness = backend.generate(&record, "Grouped::run", &[3]).unwrap();

  let normalize = |mut entries: Vec<(usize, Val, Vec<Val>)>| {
    for (_, _, args) in &mut entries {
      while args.last() == Some(&Val::ZERO) {
        args.pop();
      }
    }
    entries.sort_by_key(|(slot, _, _)| *slot);
    entries
  };

  let mut saw_pruned = false;
  for (ci, trace) in
    witness.traces.iter().enumerate().take(backend.members.len())
  {
    let generic = &backend.lookup_plans[ci];
    let (gen_arith, gen_slots) = generic.stats();
    for &chip in &backend.circuit_chips[ci] {
      let mlp = &backend.member_lookup_plans[chip];
      let (spec_arith, spec_slots) = mlp.plan.stats();
      if backend.placements[chip].grouped
        && (spec_arith < gen_arith || spec_slots < gen_slots)
      {
        saw_pruned = true;
      }
    }
    for r in 0..trace.height() {
      let row = &trace.values[r * trace.width..(r + 1) * trace.width];
      let mut expected = Vec::new();
      generic.evaluate(row, &[], |slot, mult, args| {
        expected.push((slot, mult, args.to_vec()));
      });
      if let Some(&chip) = backend.circuit_chips[ci].iter().find(|&&chip| {
        let mlp = &backend.member_lookup_plans[chip];
        row[mlp.selector] == Val::ONE
      }) {
        let mlp = &backend.member_lookup_plans[chip];
        assert!(mlp.zero_cols.iter().all(|&col| row[col] == Val::ZERO));
        let mut actual = Vec::new();
        mlp.plan.evaluate(row, &[], |slot, mult, args| {
          actual.push((slot, mult, args.to_vec()));
        });
        assert_eq!(normalize(actual), normalize(expected));
      } else {
        assert!(expected.is_empty(), "padding row emitted lookups");
      }
    }
  }
  assert!(
    saw_pruned,
    "expected member specialization to prune slots or arithmetic on grouped circuits"
  );

  // Verify auxiliary_lookups falls back soundly on a tampered row where an
  // inactive member's private column is nonzero.
  let grouped_ci =
    backend.placements.iter().find(|p| p.grouped).unwrap().circuit;
  let mut tampered = witness.traces[grouped_ci].clone();
  let active_chip = backend.circuit_chips[grouped_ci]
    .iter()
    .copied()
    .find(|&chip| {
      let sel = backend.member_lookup_plans[chip].selector;
      tampered.values[sel] == Val::ONE
    })
    .unwrap();
  if let Some(&zero_col) =
    backend.member_lookup_plans[active_chip].zero_cols.first()
  {
    tampered.values[zero_col] = Val::from_u64(7);
  }
  let mut traces = witness.traces.clone();
  traces[grouped_ci] = tampered;
  let via_aux = backend.witness_from_main(traces.clone());
  let via_graph = SystemWitness::from_stage_1(traces, &backend.system);
  let stage2 = |w: SystemWitness<Val>| {
    let (lookups, groups): (Vec<_>, Vec<_>) = w
      .traces
      .into_iter()
      .zip(w.lookups)
      .zip(&backend.system.circuits)
      .filter(|((trace, _), _)| trace.height() != 0)
      .map(|((_, lookups), circuit)| (lookups, circuit.lookup_group_size))
      .unzip();
    multi_stark::lookup::LookupValues::stage_2_traces(
      &lookups,
      &groups,
      ExtVal3::from_u64(1000000007),
      &ExtVal3::from_u64(1000000009),
      ExtVal3::ZERO,
    )
  };
  let (actual, actual_acc) = stage2(via_aux);
  let (expected, expected_acc) = stage2(via_graph);
  assert_eq!(actual_acc, expected_acc);
  for (a, b) in actual.iter().zip(expected) {
    assert_eq!(a.width, b.width);
    assert_eq!(a.values, b.values);
  }
}

#[test]
fn parallel_rom_witness_and_prefix_lookups_match_reference() {
  // Store 300 distinct ROM cells (>= 256 threshold) to exercise parallel
  // Rom::witness population and active-prefix lookup writing.
  let p = Val::ORDER_U64;
  let raw_program: Program = serde_json::from_value(json!({
    "version": 2,
    "modulus": p,
    "enums": [],
    "tables": [],
    "maps": [],
    "functions": [{
      "name": "store_loop",
      "params": [f()],
      "result": f(),
      "registers": 5,
      "code": [
        {"op": "store", "type": f(), "value": [0], "dest": 1},
        {"op": "branch", "tests": [[0, 0]], "otherwise": 3},
        {"op": "ret", "value": [1]},
        {"op": "literal", "dest": 2, "value": 1},
        {"op": "binary", "operator": "sub", "dest": 3, "left": 0, "right": 2},
        {"op": "call", "function": 0, "args": [3], "dest": [4]},
        {"op": "ret", "value": [1]}
      ]
    }],
    "entries": [{
      "name": "store_loop",
      "function": 0,
      "inputs": [f()],
      "output": f()
    }]
  }))
  .unwrap();
  let sub = |a: Json, b: Json| json!({"sub": [a, b]});
  let mul = |a: Json, b: Json| json!({"mul": [a, b]});
  let add = |a: Json, b: Json| json!({"add": [a, b]});
  // Witnesses: 0=x, 1=out(ptr), 2=s0(x==0), 3=s1(x!=0), 4=inv(x^-1), 5=rec_res.
  let trace = activate(raw_artifact(json!({
    "version": 1,
    "modulus": p,
    "functions": [{
      "name": "store_loop",
      "chip": "store_loop",
      "witnesses": 6,
      "inputs": [0],
      "output": [1],
      "steps": [
        step(json!({"op": "store", "type": f(), "values": [v(0)], "dest": 1})),
        step(json!({"op": "choose", "dest": [2, 3], "tests": [[v(0)], []]})),
        {"guard": v(3), "action": {"op": "failure", "dest": [4], "differences": [v(0)]}},
        {"guard": v(3), "action": {"op": "call", "name": "store_loop", "args": [sub(v(0), k(1))], "dest": [5]}}
      ],
      "writes": writes(6)
    }],
    "chips": [{
      "name": "store_loop",
      "width": 6,
      "inputs": [0],
      "output": [v(1)],
      "constraints": [
        mul(v(2), sub(v(2), k(1))),
        mul(v(3), sub(v(3), k(1))),
        mul(v(2), v(3)),
        sub(add(v(2), v(3)), k(1)),
        mul(v(2), v(0)),
        mul(v(3), sub(mul(v(0), v(4)), k(1)))
      ],
      "sends": [{
        "channel": "store_loop",
        "args": [sub(v(0), k(1))],
        "result": [5],
        "enable": v(3)
      }],
      "memory": [{
        "type": f(),
        "address": v(1),
        "values": [v(0)],
        "enable": k(1)
      }]
    }]
  })));
  let checked = raw_program.check_field::<Val>().unwrap();
  let plan = TracePlan::new(&checked, trace).unwrap();
  let backend = Backend::assemble(
    &plan,
    parameters(),
    true,
    RomLayout::Vectorized,
    None,
    false,
    true,
    true,
  )
  .unwrap();
  let n = Val::from_u64(299);
  let record = checked.execute("store_loop", vec![n]).unwrap();
  assert_eq!(record.memory.len(), 300);
  let witness = backend.generate(&record, "store_loop", &[n]).unwrap();
  let reference =
    SystemWitness::from_stage_1(witness.traces.clone(), &backend.system);
  let stage2 = |w: &SystemWitness<Val>| {
    let groups: Vec<_> =
      backend.system.circuits.iter().map(|c| c.lookup_group_size).collect();
    multi_stark::lookup::LookupValues::stage_2_traces(
      &w.lookups,
      &groups,
      ExtVal3::from_u64(1000000007),
      &ExtVal3::from_u64(1000000009),
      ExtVal3::ZERO,
    )
  };
  let (actual, actual_acc) = stage2(&witness);
  let (expected, expected_acc) = stage2(&reference);
  assert_eq!(actual_acc, expected_acc);
  for (a, b) in actual.iter().zip(expected) {
    assert_eq!(a.width, b.width);
    assert_eq!(a.values, b.values);
  }
  let rom_ci = backend.names.iter().position(|name| name == "<ROM:1>").unwrap();
  assert_eq!(witness.traces[rom_ci].height(), 512 / rom_lanes(1));
  let proof = backend
    .prove_batch(
      "store_loop",
      &[n],
      &record.output,
      witness,
      512,
      multi_stark::batch::Retention::Retain,
    )
    .unwrap();
  backend.verify_batch("store_loop", &[n], &record.output, &proof).unwrap();
}

#[test]
fn validated_record_binds_to_backend_survives_moves_and_rejects_bad_depths() {
  let (program, trace) = depth::depth_fixture();
  let plan = TracePlan::new(&program, trace).unwrap();
  let backend_a = Backend::for_batch(&plan, parameters()).unwrap();
  let backend_b = Backend::for_batch(&plan, parameters()).unwrap();
  let x = depth::at(8);
  let record = program.execute("Depth::run", vec![x]).unwrap();

  let validated = backend_a.validate_record(&record).unwrap();
  // Rejected by a different backend instance, even for the exact same plan.
  assert!(
    backend_b
      .generate_stage_1_validated(&validated, "Depth::run", &[x])
      .unwrap_err()
      .contains("different backend")
  );
  assert!(
    backend_b
      .generate_validated(&validated, "Depth::run", &[x])
      .err()
      .unwrap()
      .contains("different backend")
  );

  // Moving the backend keeps its identity valid and matches unvalidated output.
  let expected =
    backend_a.generate_stage_1(&record, "Depth::run", &[x]).unwrap();
  let moved_a = Box::new(backend_a);
  let actual =
    moved_a.generate_stage_1_validated(&validated, "Depth::run", &[x]).unwrap();
  assert_eq!(actual.len(), expected.len());
  for (a, b) in actual.iter().zip(&expected) {
    assert_eq!(a.width, b.width);
    assert_eq!(a.values, b.values);
  }

  // Overflowed depths are still rejected at validate_record.
  let mut bad = record.clone();
  let fib = program
    .program()
    .functions
    .iter()
    .position(|f| f.name == "Depth::fib")
    .unwrap();
  bad.queries.tables[fib].set_depth(0, u64::from(u32::MAX));
  assert!(
    moved_a.validate_record(&bad).err().unwrap().contains("depth overflows")
  );
}

#[test]
fn single_member_group_proves_and_empty_group_rejected() {
  use crate::trace::{FunctionGroup, GroupLookup, GroupMember, Polynomial};

  let package = grouping_fixture();
  let program = package.program.check().unwrap();

  // An empty 0-member group must still be rejected.
  let mut empty_trace = package.trace.clone();
  empty_trace.groups = vec![FunctionGroup {
    name: "empty".into(),
    width: 1,
    activation: Polynomial::Const(0),
    constraints: vec![],
    receive: vec![],
    sends: vec![],
    members: vec![],
  }];
  let empty_plan = TracePlan::new(&program, empty_trace).unwrap();
  assert!(Backend::for_batch(&empty_plan, parameters()).is_err());

  // Wrap a single chip (`Grouped::memory`) in a 1-member group (`C2`).
  let chip = package
    .trace
    .chips
    .iter()
    .find(|c| c.name == "Grouped::memory")
    .unwrap()
    .clone();
  let call_id = program
    .program()
    .functions
    .iter()
    .position(|f| f.name == chip.name)
    .unwrap() as u64;
  let mut receive = vec![Polynomial::Const(CALL), Polynomial::Const(call_id)];
  receive.extend(chip.inputs.iter().map(|&c| Polynomial::Var(c)));
  receive.extend(chip.output.iter().cloned());
  let sends: Vec<GroupLookup> = chip
    .memory
    .iter()
    .map(|cell| {
      let mut args = vec![
        Polynomial::Const(ROM),
        Polynomial::Const(cell.values.len() as u64),
        cell.address.clone(),
      ];
      args.extend(cell.values.iter().cloned());
      GroupLookup { enable: cell.enable.clone(), args }
    })
    .collect();
  let single_group = FunctionGroup {
    name: "memory_single_group".into(),
    width: chip.width,
    activation: Polynomial::Var(chip.activation),
    constraints: chip.constraints.clone(),
    receive,
    sends,
    members: vec![GroupMember {
      name: chip.name.clone(),
      columns: (0..chip.width).collect(),
      selector: chip.activation,
      writes: vec![],
    }],
  };

  let mut single_trace = package.trace.clone();
  single_trace.groups = vec![single_group];
  let plan = TracePlan::new(&program, single_trace).unwrap();
  let backend = Backend::for_batch(&plan, parameters()).unwrap();
  assert!(backend.names.iter().any(|n| n == "memory_single_group"));

  let entry = "Grouped::run";
  let record = program.execute(entry, vec![3]).unwrap();
  assert_eq!(record.output, vec![140]);
  let witness = backend.generate(&record, entry, &[3]).unwrap();
  let proof = backend
    .prove_batch(
      entry,
      &[3],
      &record.output,
      witness,
      2,
      multi_stark::batch::Retention::Retain,
    )
    .unwrap();
  backend.verify_batch(entry, &[3], &record.output, &proof).unwrap();
}

/// A backend that shares its plan and program through `Arc`s proves the grouped
/// fixture to the same key and bytes as one that borrows them, and keeps
/// proving after every other handle to them is released.
#[test]
fn shared_handles_prove_like_borrowed_ones() {
  use multi_stark::batch::Retention;
  use std::sync::Arc;
  let entry = "Grouped::run";
  let borrowed = {
    let package = grouping_fixture();
    let program = package.program.check().unwrap();
    let plan = TracePlan::new(&program, package.trace).unwrap();
    let backend = Backend::for_batch(&plan, parameters()).unwrap();
    let record = program.execute(entry, vec![3]).unwrap();
    let traces = backend.generate(&record, entry, &[3]).unwrap();
    let proof = backend
      .prove_batch(entry, &[3], &record.output, traces, 2, Retention::Retain)
      .unwrap();
    (backend.verifying_key_bytes().unwrap(), proof.to_bytes().unwrap())
  };
  let package = grouping_fixture();
  let checked = Arc::new(package.program.check().unwrap());
  let plan =
    Arc::new(TracePlan::new(Arc::clone(&checked), package.trace).unwrap());
  let backend = Backend::for_batch(Arc::clone(&plan), parameters()).unwrap();
  let record = checked.execute(entry, vec![3]).unwrap();
  drop((checked, plan));
  let traces = backend.generate(&record, entry, &[3]).unwrap();
  let proof = backend
    .prove_batch(entry, &[3], &record.output, traces, 2, Retention::Retain)
    .unwrap();
  backend.verify_batch(entry, &[3], &record.output, &proof).unwrap();
  assert_eq!(backend.verifying_key_bytes().unwrap(), borrowed.0);
  assert_eq!(proof.to_bytes().unwrap(), borrowed.1);
}

#[test]
fn visible_devices_follow_the_cuda_runtime() {
  use super::planning::visible_devices;
  assert_eq!(visible_devices("0,1", 4), 2);
  assert_eq!(visible_devices("", 4), 0);
  assert_eq!(visible_devices("-1", 4), 0);
  assert_eq!(visible_devices("1,7,2", 4), 1);
  assert_eq!(visible_devices("GPU-8f2a,1", 2), 2);
  assert_eq!(visible_devices("0,1,2", 1), 1);
}

fn eleven_lookup_fixture() -> (CheckedProgram, TraceArtifact) {
  let mut code: Vec<Json> = (1..=10)
    .map(|i| json!({"op":"call","function":1,"args":[0],"dest":[i]}))
    .collect();
  code.push(json!({"op":"ret","value":[10]}));
  let program: Program = serde_json::from_value(json!({
    "version": 1,
    "modulus": Val::ORDER_U64,
    "enums": [],
    "functions": [
      {
        "name": "root",
        "params": [f()],
        "result": f(),
        "registers": 11,
        "code": code
      },
      {
        "name": "leaf",
        "params": [f()],
        "result": f(),
        "registers": 2,
        "code": [
          {"op": "call", "function": 2, "args": [0], "dest": [1]},
          {"op": "ret", "value": [1]}
        ]
      }
    ],
    "maps": [
      {"name": "square", "params": [f()], "result": f(), "input": 0, "output": 1}
    ],
    "tables": [
      {"name": "xs", "type": {"kind": "tuple", "items": [f()]}, "rows": [[2], [3], [4]]},
      {"name": "ys", "type": f(), "rows": [[4], [9], [16]]}
    ],
    "entries": [
      {"name": "root", "function": 0, "inputs": [f()], "output": f()}
    ]
  }))
  .unwrap();
  let steps: Vec<Json> = (1..=10)
    .map(|i| step(json!({"op":"call","name":"leaf","args":[v(0)],"dest":[i]})))
    .collect();
  let sends: Vec<Json> = (1..=10)
    .map(|i| json!({"channel":"leaf","args":[v(0)],"result":[i],"enable":k(1)}))
    .collect();
  let artifact = raw_artifact(json!({
    "version": 1,
    "modulus": Val::ORDER_U64,
    "functions": [
      {
        "name": "root",
        "chip": "root",
        "witnesses": 11,
        "inputs": [0],
        "output": [10],
        "steps": steps,
        "writes": writes(11)
      },
      {
        "name": "leaf",
        "chip": "leaf",
        "witnesses": 2,
        "inputs": [0],
        "output": [1],
        "steps": [
          step(json!({"op":"call","name":"square","args":[v(0)],"dest":[1]}))
        ],
        "writes": writes(2)
      }
    ],
    "chips": [
      {
        "name": "root",
        "width": 11,
        "inputs": [0],
        "output": [v(10)],
        "constraints": [],
        "sends": sends,
        "memory": []
      },
      {
        "name": "leaf",
        "width": 2,
        "inputs": [0],
        "output": [v(1)],
        "constraints": [],
        "memory": [],
        "sends": [
          {"channel": "square", "args": [v(0)], "result": [1], "enable": k(1)}
        ]
      }
    ]
  }));
  (program.check().unwrap(), artifact)
}

#[test]
fn fri_aware_policy_roundtrips_through_verification_planning_and_compact_fri_backends()
 {
  use multi_stark::batch::Retention;
  let (program, artifact) = eleven_lookup_fixture();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let params = Parameters {
    log_blowup: 2,
    num_queries: 135,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 20,
  };
  let fft_verifier = Backend::for_batch_verification(&plan, params).unwrap();
  assert_eq!(
    fft_verifier.lookup_group_policy(),
    LookupGroupPolicy::FftDominance
  );
  let fri_verifier = Backend::for_batch_verification_with_lookup_group_policy(
    &plan,
    params,
    LookupGroupPolicy::FriAware,
  )
  .unwrap();
  assert_eq!(fri_verifier.lookup_group_policy(), LookupGroupPolicy::FriAware);

  // Circuit 0 ("root") has 11 linear lookups: FftDominance keeps (g=2, q=2, s2=18)
  // while FriAware packs to (g=4, q=4, s2=9).
  let root_shape = |b: &Backend<'_, '_>| {
    let c = &b.system().circuits[0];
    (c.lookup_group_size, c.quotient_degree(), c.stage_2_width)
  };
  assert_eq!(root_shape(&fft_verifier), (2, 2, 18));
  assert_eq!(root_shape(&fri_verifier), (4, 4, 9));

  // Planning and statistics backends match FriAware retuning exactly.
  let fri_stats = Backend::for_statistics_with_lookup_group_policy(
    &plan,
    params,
    LookupGroupPolicy::FriAware,
  )
  .unwrap();
  let fri_plan = Backend::for_planning_with_lookup_group_policy(
    &plan,
    params,
    None,
    LookupGroupPolicy::FriAware,
  )
  .unwrap();
  assert_eq!(fri_stats.lookup_group_policy(), LookupGroupPolicy::FriAware);
  assert_eq!(fri_plan.lookup_group_policy(), LookupGroupPolicy::FriAware);
  assert_eq!(root_shape(&fri_stats), (4, 4, 9));
  assert_eq!(root_shape(&fri_plan), (4, 4, 9));

  // Direct batch, on-device, and derived prover backends produce bit-exact VKs.
  let fri_batch = Backend::for_batch_with_lookup_group_policy(
    &plan,
    params,
    LookupGroupPolicy::FriAware,
  )
  .unwrap();
  let fri_device = Backend::for_batch_on_device_with_lookup_group_policy(
    &plan,
    params,
    None,
    LookupGroupPolicy::FriAware,
  )
  .unwrap();
  let fri_derived = fri_verifier.to_prover_on_device(None).unwrap();
  assert_eq!(fri_derived.lookup_group_policy(), LookupGroupPolicy::FriAware);
  let fri_vk_bytes = fri_verifier.verifying_key_bytes().unwrap();
  assert_eq!(fri_batch.verifying_key_bytes().unwrap(), fri_vk_bytes);
  assert_eq!(fri_device.verifying_key_bytes().unwrap(), fri_vk_bytes);
  assert_eq!(fri_derived.verifying_key_bytes().unwrap(), fri_vk_bytes);
  assert_ne!(fft_verifier.verifying_key_bytes().unwrap(), fri_vk_bytes);

  // Full FriAware prove + verify roundtrip, and cross-policy rejection.
  let record = program.execute("root", vec![3]).unwrap();
  assert_eq!(record.output, vec![9]);
  let witness = fri_derived.generate(&record, "root", &[3]).unwrap();
  let proof = fri_derived
    .prove_batch("root", &[3], &[9], witness, 4, Retention::Retain)
    .unwrap();
  fri_verifier.verify_batch("root", &[3], &[9], &proof).unwrap();
  let fri_vk = VerifyingKey::from_bytes(&fri_vk_bytes).unwrap();
  let claim = fri_verifier.claim("root", &[3], &[9]).unwrap();
  fri_vk.verify(&[claim], &proof).unwrap();
  assert!(fft_verifier.verify_batch("root", &[3], &[9], &proof).is_err());

  // Compact 8-ary FRI shape parity under FriAware.
  let wide = stark_key::security::ShapeLimits {
    max_log_arity: 3,
    max_log_final_poly_len: 8,
  };
  let compact_fri = FriParameters { max_log_arity: 3, ..params.fri() };
  // No proved preset combines this blowup and folding arity. The public
  // constructors and exporters must refuse it even when no shape is supplied.
  let commitment = params.commitment();
  let policy = LookupGroupPolicy::FriAware;
  assert!(
    Backend::for_batch_verification_with_fri_and_policy(
      &plan,
      commitment,
      compact_fri,
      wide,
      policy,
    )
    .is_err()
  );
  assert!(
    Backend::for_batch_on_device_with_fri_and_policy(
      &plan,
      commitment,
      compact_fri,
      wide,
      None,
      policy,
    )
    .is_err()
  );
  for shape in [Some(wide), None] {
    assert!(
      fri_verifier
        .to_prover_on_device_with_fri(compact_fri, shape, None)
        .is_err()
    );
  }
  assert!(
    fri_verifier.verifying_key_bytes_with_fri(compact_fri, wide).is_err()
  );

  // Use the underlying constructors here to keep comparing the circuits,
  // the encoded key, and the proof at the original 8-ary test parameters.
  let compact_verifier = Backend::assemble_with_fri(
    &plan,
    commitment,
    compact_fri,
    true,
    RomLayout::Vectorized,
    None,
    false,
    None,
    true,
    policy,
  )
  .unwrap();
  let compact_device = Backend::build_with_fri(
    &plan,
    commitment,
    compact_fri,
    true,
    RomLayout::Vectorized,
    None,
    None,
    policy,
  )
  .unwrap();
  let compact_derived =
    fri_verifier.derive_prover_on_device(compact_fri, None).unwrap();
  let compact_vk_bytes = compact_verifier.verifying_key_bytes().unwrap();
  assert_eq!(
    stark_key::try_to_bytes_named(
      fri_verifier.system(),
      commitment,
      compact_fri,
      Some(&fri_verifier.names),
    )
    .unwrap(),
    compact_vk_bytes
  );
  assert_eq!(compact_device.verifying_key_bytes().unwrap(), compact_vk_bytes);
  assert_eq!(compact_derived.verifying_key_bytes().unwrap(), compact_vk_bytes);
  let compact_witness =
    compact_derived.generate(&record, "root", &[3]).unwrap();
  let compact_proof = compact_derived
    .prove_batch("root", &[3], &[9], compact_witness, 4, Retention::Retain)
    .unwrap();
  compact_verifier.verify_batch("root", &[3], &[9], &compact_proof).unwrap();
  assert!(
    VerifyingKey::from_bytes_with_shape(&compact_vk_bytes, wide).is_err()
  );
  let compact_vk =
    VerifyingKey::from_bytes_below_floor_with_shape(&compact_vk_bytes, wide)
      .unwrap();
  let compact_claim = compact_verifier.claim("root", &[3], &[9]).unwrap();
  compact_vk.verify(&[compact_claim], &compact_proof).unwrap();
}

/// Finding 18A regression: Aiur pinned batch builders (`stage_1_pinning = true`)
/// MUST reject `COMPACT_400KB_FAST` `(4, 8, 3, 62, 0, 24)` and accept
/// `COMPACT_400KB_BALANCED` `(4, 8, 3, 58, 0, 28)` (`L = 8`, `C(8,2) = 28`) and
/// `ULTRA_COMPACT_400KB_ZK` `(4, 8, 3, 55, 0, 30)` (`L = 10`, `C(10,2) = 45`),
/// while unpinned (`stage_1_pinning = false`) accepts `COMPACT_400KB_FAST`.
#[test]
fn ep1_pinned_builders_reject_fast_and_accept_balanced_ultra() {
  let (program, artifact) = eleven_lookup_fixture();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let wide = stark_key::security::ShapeLimits {
    max_log_arity: 3,
    max_log_final_poly_len: 8,
  };
  let mk = |(lb, lfp, mla, q, cpow, qpow)| {
    (
      CommitmentParameters { log_blowup: lb, cap_height: 0 },
      FriParameters {
        log_final_poly_len: lfp,
        max_log_arity: mla,
        num_queries: q,
        commit_proof_of_work_bits: cpow,
        query_proof_of_work_bits: qpow,
      },
    )
  };
  let (fast_cp, fast_fp) = mk(stark_key::security::EP1_FAST_PRESET);
  let (bal_cp, bal_fp) = mk(stark_key::security::EP1_BALANCED_PRESET);
  let (ult_cp, ult_fp) = mk(stark_key::security::EP1_ULTRA_ZK_PRESET);

  // Pinned batch constructors MUST reject COMPACT_400KB_FAST.
  for err in [
    Backend::for_batch_verification_with_fri(&plan, fast_cp, fast_fp, wide)
      .err()
      .expect("for_batch_verification_with_fri accepted pinned fast"),
    Backend::for_batch_on_device_with_fri(&plan, fast_cp, fast_fp, wide, None)
      .err()
      .expect("for_batch_on_device_with_fri accepted pinned fast"),
  ] {
    assert!(err.contains("compact400KBFast"), "{err}");
  }

  // Unpinned assembly MUST accept COMPACT_400KB_FAST.
  let unpinned_fast = Backend::assemble_with_fri_and_pinning(
    &plan,
    fast_cp,
    fast_fp,
    false,
    false,
    RomLayout::Vectorized,
    None,
    false,
    Some(wide),
    false,
    LookupGroupPolicy::FriAware,
  )
  .expect("unpinned assembly must accept COMPACT_400KB_FAST");
  assert!(!unpinned_fast.system().config.stage_1_pinning());

  // Pinned balanced (L=8) and ultraZk (L=10) MUST be accepted with exact preset budgets.
  let bal = Backend::for_batch_verification_with_fri_and_policy(
    &plan,
    bal_cp,
    bal_fp,
    wide,
    LookupGroupPolicy::FriAware,
  )
  .expect("pinned balanced must succeed");
  assert!(bal.system().config.stage_1_pinning());
  assert_eq!(
    bal.row_budget().expect("balanced row budget").rows,
    stark_key::admission::ROUND_BUDGET / 28
  );

  // Re-deriving or re-encoding a pinned lb=4 backend with fast MUST fail;
  // switching to ultraZk MUST succeed and recompute the L=10 (C(10,2)=45) budget.
  let err_prover = bal
    .to_prover_on_device_with_fri(fast_fp, Some(wide), None)
    .err()
    .expect("to_prover_on_device_with_fri accepted pinned fast");
  assert!(err_prover.contains("compact400KBFast"), "{err_prover}");
  let err_vk = bal
    .verifying_key_bytes_with_fri(fast_fp, wide)
    .expect_err("verifying_key_bytes_with_fri accepted pinned fast");
  assert!(err_vk.contains("compact400KBFast"), "{err_vk}");

  let ult_derived = bal
    .to_prover_on_device_with_fri(ult_fp, Some(wide), None)
    .expect("pinned ultraZk derive must succeed");
  assert_eq!(
    ult_derived.row_budget().expect("ultraZk row budget").rows,
    stark_key::admission::ROUND_BUDGET / 45
  );
  let ult_vk_bytes = bal
    .verifying_key_bytes_with_fri(ult_fp, wide)
    .expect("pinned ultraZk vk export must succeed");
  let ult_vk = VerifyingKey::from_bytes_with_shape(&ult_vk_bytes, wide)
    .expect("decode pinned ultraZk vk");
  assert_eq!(
    ult_vk.system().config.batch_row_budget().unwrap().rows,
    stark_key::admission::ROUND_BUDGET / 45
  );
  let _ = ult_cp;
}

#[test]
fn admission_spec_zero_false_positives_on_honest_programs() {
  let mut fixtures: Vec<std::path::PathBuf> = vec![
    concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/grouping.ixa").into(),
    concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/memory.ixa").into(),
    concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/depth.ixa").into(),
    concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/fixed-tables.ixa")
      .into(),
  ];
  for optional in [
    concat!(
      env!("CARGO_MANIFEST_DIR"),
      "/../../.lake/aiur/ixvm-d3e932a73b0f3d1cabdba511bd5e313bbfcaa2f502dd4a17856bf70c1de18790.ixa"
    ),
    concat!(env!("CARGO_MANIFEST_DIR"), "/../../.lake/aiur/ixvm-c.ixa"),
    concat!(
      env!("CARGO_MANIFEST_DIR"),
      "/../../.lake/aiur/stark-export-3d4e35421223ed3d5d2148af69b86265a1c41d5936b785ca160a8e82dd932462.ixa"
    ),
  ] {
    let path = std::path::PathBuf::from(optional);
    if path.exists() {
      fixtures.push(path);
    }
  }

  let mut total_circuits = 0usize;
  let mut rom_circuits = 0usize;
  let mut bad: Vec<String> = Vec::new();
  for path in &fixtures {
    let bytes = std::fs::read(path).expect("read fixture .ixa");
    let (program, trace) = crate::artifact::Package::decode(&bytes)
      .and_then(crate::artifact::Package::traced)
      .expect("decode fixture .ixa");
    let mut program = program.check().expect("check fixture");
    let _ = program.track_depth(&trace);
    let plan = TracePlan::new(&program, trace).expect("trace plan");
    let layouts = if path.ends_with("memory.ixa") {
      vec![RomLayout::Scalar, RomLayout::Vectorized]
    } else {
      vec![RomLayout::Vectorized]
    };
    for layout in layouts {
      let backend = if path.ends_with("memory.ixa") {
        Backend::for_batch_with_rom_layout(&plan, parameters(), layout)
      } else {
        Backend::for_statistics(&plan, parameters())
      }
      .expect("build backend");
      for (ci, c) in backend.system.circuits.iter().enumerate() {
        total_circuits += 1;
        let name = &backend.names[ci];
        let is_rom = name.starts_with("<ROM:");
        if is_rom {
          rom_circuits += 1;
          let memseg_w = batch::circuit_memseg_width(c);
          let rom_w = batch::circuit_rom_width(c);
          assert!(
            memseg_w.is_some() && memseg_w == rom_w,
            "{} ({layout:?}): canonical segmented ROM {name} rejected: memseg={memseg_w:?} rom={rom_w:?}",
            path.display()
          );
          let expected_weight = match layout {
            RomLayout::Scalar => 1,
            RomLayout::Vectorized => {
              rom_lanes(usize::try_from(memseg_w.unwrap()).unwrap()) as u64
            },
          };
          let actual_weight = batch::circuit_row_weight(c);
          assert_eq!(
            actual_weight,
            expected_weight,
            "{} ({layout:?}): ROM {name} row weight mismatch",
            path.display()
          );
        }
        if batch::circuit_has_unsegmented_rom_pull(c) {
          bad.push(format!(
            "{} ({layout:?}) [{ci}] {name}: flagged unsegmented ROM",
            path.display()
          ));
        }
        if batch::circuit_has_dynamic_vk_unsafe_weight(c) {
          bad.push(format!(
            "{} ({layout:?}) [{ci}] {name}: flagged dynamic_vk_unsafe_weight (Finding 62)",
            path.display()
          ));
        }
        if !is_rom {
          let w = batch::circuit_row_weight(c);
          let lanes = backend.circuit_lanes.get(ci).copied().unwrap_or(1).max(1) as u64;
          let expected_max = if c.preprocessed_height > 0 {
            (c.graph.lookups.len() as u64).max(lanes)
          } else {
            lanes
          };
          if w == 0 || w > expected_max {
            bad.push(format!(
              "{} ({layout:?}) [{ci}] {name}: unexpected row_weight={w} (expected 1..={expected_max})",
              path.display()
            ));
          }
        }
      }
    }
  }
  assert!(
    bad.is_empty(),
    "honest circuits false-positived ({}/{total_circuits}):\n{}",
    bad.len(),
    bad.iter().take(20).cloned().collect::<Vec<_>>().join("\n")
  );
  assert!(total_circuits > 0 && rom_circuits > 0);
}

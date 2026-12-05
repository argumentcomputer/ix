//! Horizontal chip vectorization (`lanes > 1`) end-to-end tests:
//! wire-format overlay / v4 plans, Lean `lowerVectorizedChip` layout,
//! `MAX_BATCH_ROWS` `circuit_row_weight`, CPU standalone/batch/v6-zk/sharded
//! proving with tail padding & depth slots, ROM access shifting, and
//! fail-closed validation.
use super::*;
use crate::trace::{MAX_VECTORIZED_LANES, VectorizedChip};
use multi_stark::batch::Retention;

#[test]
fn vectorized_depth_k2_and_k4_prove_verify_and_shard() {
  let (program, scalar_trace) = depth::depth_fixture();
  let scalar_plan = TracePlan::new(&program, scalar_trace.clone()).unwrap();
  let scalar_fp = crate::trace::describe::compiled_fingerprint(
    &scalar_plan.describe().unwrap(),
  );

  let mut vec_trace = scalar_trace;
  vec_trace.version = 4;
  vec_trace.vectorized = vec![
    VectorizedChip { chip: "Depth::fib".into(), lanes: 4 },
    VectorizedChip { chip: "Depth::even".into(), lanes: 2 },
    VectorizedChip { chip: "Depth::odd".into(), lanes: 2 },
  ];
  let plan = TracePlan::new(&program, vec_trace).unwrap();
  let vec_fp =
    crate::trace::describe::compiled_fingerprint(&plan.describe().unwrap());
  assert_ne!(
    scalar_fp, vec_fp,
    "compiled_fingerprint must distinguish vectorized from scalar plans"
  );

  let backend = Backend::new_below_floor(&plan, toy_parameters()).unwrap();
  let fib_ci = backend.names.iter().position(|n| n == "Depth::fib").unwrap();
  let even_ci = backend.names.iter().position(|n| n == "Depth::even").unwrap();
  let odd_ci = backend.names.iter().position(|n| n == "Depth::odd").unwrap();
  let run_ci = backend.names.iter().position(|n| n == "Depth::run").unwrap();

  assert_eq!(backend.circuit_lanes(fib_ci), 4);
  assert_eq!(backend.circuit_lanes(even_ci), 2);
  assert_eq!(backend.circuit_lanes(odd_ci), 2);
  assert_eq!(backend.circuit_lanes(run_ci), 1);

  let chip_width = |name: &str| {
    plan.artifact.chips.iter().find(|c| c.name == name).unwrap().width
  };
  assert_eq!(
    backend.system.circuits[fib_ci].main_width,
    4 * (chip_width("Depth::fib") + 1)
  );
  assert_eq!(
    backend.system.circuits[even_ci].main_width,
    2 * (chip_width("Depth::even") + 1)
  );
  assert_eq!(batch::circuit_row_weight(&backend.system.circuits[fib_ci]), 4);
  assert_eq!(batch::circuit_row_weight(&backend.system.circuits[even_ci]), 2);
  assert_eq!(batch::circuit_row_weight(&backend.system.circuits[odd_ci]), 2);
  assert_eq!(batch::circuit_row_weight(&backend.system.circuits[run_ci]), 1);

  // `Depth::run(at(12))` calls `fib` 13 times (odd, tail-padded for K=4),
  // `even` 7 times (odd, tail-padded for K=2), and `odd` 6 times (exact for K=2).
  let entry = "Depth::run";
  let x = depth::at(12);
  let record = program.execute(entry, vec![x]).unwrap();
  let fib_fn = program.callable_id("Depth::fib").unwrap();
  let even_fn = program.callable_id("Depth::even").unwrap();
  let odd_fn = program.callable_id("Depth::odd").unwrap();
  let fib_logical = record.queries.tables[fib_fn].len();
  let even_logical = record.queries.tables[even_fn].len();
  let odd_logical = record.queries.tables[odd_fn].len();
  assert_eq!(fib_logical, 13);
  assert_eq!(even_logical, 7);
  assert_eq!(odd_logical, 6);

  let exec_rows = backend.execution_rows(&record);
  assert_eq!(exec_rows[fib_ci], fib_logical.div_ceil(4));
  assert_eq!(exec_rows[even_ci], even_logical.div_ceil(2));
  assert_eq!(exec_rows[odd_ci], odd_logical.div_ceil(2));

  let shape = backend.record_shape(&record).unwrap();
  assert_eq!(shape.heights[fib_ci], 4);
  assert_eq!(shape.heights[even_ci], 4);
  assert_eq!(shape.heights[odd_ci], 4);
  assert_eq!(backend.record_rows(&record).unwrap()[fib_ci], 4);

  // `convert_traces` (`witness`) must match `generate` bit-for-bit on traces and lookups.
  let fast = plan.generate(&record, entry, &[x], true).unwrap();
  let converted = backend.witness(&record, &fast).unwrap();
  let direct = backend.generate(&record, entry, &[x]).unwrap();
  for (ci, (a, b)) in converted.traces.iter().zip(&direct.traces).enumerate() {
    assert_eq!(a.width, b.width, "circuit {ci} width");
    assert_eq!(a.values, b.values, "circuit {ci} values");
  }
  // Confirm tail lanes in the last active physical row of `Depth::fib` (row 3:
  // lane 0 active, lanes 1..4 zeroed) and `Depth::even` (row 3: lane 0 active,
  // lane 1 zeroed).
  let fib_w = chip_width("Depth::fib");
  let fib_last =
    &direct.traces[fib_ci].values[3 * (4 * (fib_w + 1))..4 * (4 * (fib_w + 1))];
  assert_eq!(fib_last[fib_w - 1], Val::ONE);
  assert!(fib_last[fib_w..4 * fib_w].iter().all(|&v| v == Val::ZERO));
  assert_ne!(fib_last[4 * fib_w], Val::ZERO);
  assert!(fib_last[4 * fib_w + 1..].iter().all(|&v| v == Val::ZERO));

  // Standalone prove + verify under both materialized lookups (`LOOKUPS = true`)
  // and trace-only lookups (`LOOKUPS = false`), verifying byte-exact parity.
  let mut standalone_mat =
    Backend::new_below_floor(&plan, toy_parameters()).unwrap();
  standalone_mat.gpu_lookup_only = false;
  let mat_witness = standalone_mat.generate(&record, entry, &[x]).unwrap();
  let mat_proof =
    standalone_mat.prove(entry, &[x], &record.output, mat_witness).unwrap();
  standalone_mat.verify(entry, &[x], &record.output, &mat_proof).unwrap();
  let mut standalone_trace_only =
    Backend::new_below_floor(&plan, toy_parameters()).unwrap();
  standalone_trace_only.gpu_lookup_only = true;
  let trace_only_witness =
    standalone_trace_only.generate(&record, entry, &[x]).unwrap();
  let proof = standalone_trace_only
    .prove(entry, &[x], &record.output, trace_only_witness)
    .unwrap();
  standalone_trace_only.verify(entry, &[x], &record.output, &proof).unwrap();
  assert_eq!(mat_proof.to_bytes().unwrap(), proof.to_bytes().unwrap());
  assert!(
    backend.verify(entry, &[x], &[record.output[0] + 1], &proof).is_err()
  );

  // Batch proving: materialized lookups (`gpu_lookup_only = false`) vs
  // trace-only lookups (`gpu_lookup_only = true`) must produce identical proof
  // bytes, and `prove_incremental` across multiple shards must verify.
  let mut batch_mat =
    Backend::for_batch_below_floor(&plan, toy_parameters()).unwrap();
  batch_mat.gpu_lookup_only = false;
  let mut batch =
    Backend::for_batch_below_floor(&plan, toy_parameters()).unwrap();
  batch.gpu_lookup_only = true;
  let full_witness = batch_mat.generate(&record, entry, &[x]).unwrap();
  let stage1 = batch.generate_stage_1(&record, entry, &[x]).unwrap();
  let batch_proof = batch_mat
    .prove_batch(
      entry,
      &[x],
      &record.output,
      full_witness,
      2,
      Retention::Retain,
    )
    .unwrap();
  let stage1_proof = batch
    .prove_batch_stage_1(
      entry,
      &[x],
      &record.output,
      stage1,
      2,
      Retention::Retain,
    )
    .unwrap();
  assert_eq!(batch_proof.to_bytes().unwrap(), stage1_proof.to_bytes().unwrap());
  batch.verify_batch(entry, &[x], &record.output, &batch_proof).unwrap();

  let layout = batch.uniform_layout(&record, 2).unwrap();
  assert!(layout.shards.len() >= 2, "expected multi-shard layout");
  let streamed = batch
    .prove_incremental(
      &record,
      entry,
      &[x],
      &record.output,
      &layout,
      Retention::Regenerate,
    )
    .unwrap();
  batch.verify_batch(entry, &[x], &record.output, &streamed).unwrap();
  let vk =
    VerifyingKey::from_bytes_below_floor(&batch.verifying_key_bytes().unwrap())
      .unwrap();
  let claim = batch.claim(entry, &[x], &record.output).unwrap();
  vk.verify(&[claim], &streamed).unwrap();

  // `wide_input` fails closed on vectorized chips.
  let wide_err = batch
    .wide_input(std::path::Path::new("dummy.ixa"), "0", entry, &[])
    .unwrap_err();
  assert!(wide_err.contains("vectorized"), "{wide_err}");

  // `v6-zk` backend (both materialized and streaming) proves + verifies cleanly.
  let zk_params = Parameters {
    log_blowup: 2,
    num_queries: 2,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 0,
  };
  let zk = ZkBackend::new_below_floor(&plan, zk_params).unwrap();
  let zk_witness = zk.generate(&record, entry, &[x]).unwrap();
  let zk_proof = zk.prove(entry, &[x], &record.output, zk_witness).unwrap();
  zk.verify(entry, &[x], &record.output, &zk_proof).unwrap();
  let zk_stage1 = zk.generate_stage_1(&record, entry, &[x]).unwrap();
  let zk_streamed =
    zk.prove_streaming(entry, &[x], &record.output, zk_stage1).unwrap();
  zk.verify(entry, &[x], &record.output, &zk_streamed).unwrap();
}

#[test]
fn vectorized_rom_access_chip_proves_and_verifies() {
  let (program, raw) = fixture();
  let mut artifact = activate(raw);
  artifact.vectorized = vec![
    VectorizedChip { chip: "root".into(), lanes: 2 },
    VectorizedChip { chip: "leaf".into(), lanes: 4 },
  ];
  let plan = TracePlan::new(&program, artifact).unwrap();
  let backend =
    Backend::for_batch_below_floor(&plan, toy_parameters()).unwrap();
  assert_eq!(backend.circuit_lanes(0), 2);
  assert_eq!(backend.circuit_lanes(1), 4);
  assert_eq!(batch::circuit_row_weight(&backend.system.circuits[0]), 2);
  assert_eq!(batch::circuit_row_weight(&backend.system.circuits[1]), 4);

  let record = program.execute("root", vec![3]).unwrap();
  let witness = backend.generate(&record, "root", &[3]).unwrap();
  let proof = backend
    .prove_batch("root", &[3], &[9], witness, 4, Retention::Retain)
    .unwrap();
  backend.verify_batch("root", &[3], &[9], &proof).unwrap();
}

#[test]
fn vectorized_layout_validation_fails_closed() {
  let (program, raw) = fixture();
  let base = activate(raw);

  // Invalid lane counts (< 2).
  for lanes in [0, 1] {
    let mut bad = base.clone();
    bad.vectorized = vec![VectorizedChip { chip: "root".into(), lanes }];
    let plan = TracePlan::new(&program, bad).unwrap();
    let err = plan.layout().unwrap_err();
    assert!(err.contains("invalid lane count"), "{err}");
  }

  // Duplicate chip name.
  let mut dup = base.clone();
  dup.vectorized = vec![
    VectorizedChip { chip: "root".into(), lanes: 2 },
    VectorizedChip { chip: "root".into(), lanes: 4 },
  ];
  let err = TracePlan::new(&program, dup).unwrap().layout().unwrap_err();
  assert!(err.contains("duplicate vectorized chip"), "{err}");

  // Unknown chip name.
  let mut unknown = base.clone();
  unknown.vectorized = vec![VectorizedChip { chip: "nope".into(), lanes: 2 }];
  let err = TracePlan::new(&program, unknown).unwrap().layout().unwrap_err();
  assert!(err.contains("unknown vectorized chip"), "{err}");

  // Protocol v6 u16 main_width overflow (`lanes * (chip.width + 1) >= 65536`).
  let mut wide = base.clone();
  wide.vectorized = vec![VectorizedChip { chip: "root".into(), lanes: 20_000 }];
  let err = TracePlan::new(&program, wide).unwrap().layout().unwrap_err();
  assert!(err.contains("u16 main_width"), "{err}");

  // Version check: v3 and v4 accepted, v2 and v5 rejected.
  let mut v4 = base.clone();
  v4.version = 4;
  assert!(TracePlan::new(&program, v4).is_ok());
  for bad_ver in [2, 5] {
    let mut bad = base.clone();
    bad.version = bad_ver;
    assert!(TracePlan::new(&program, bad).is_err());
  }

  // Grouped chip cannot also be vectorized.
  let Traced { program: g_prog, trace: mut g_trace } = grouping_fixture();
  let g_prog = g_prog.check().unwrap();
  let grouped_chip = g_trace.groups[0].members[0].name.clone();
  g_trace.vectorized = vec![VectorizedChip { chip: grouped_chip, lanes: 2 }];
  let err = TracePlan::new(&g_prog, g_trace).unwrap().layout().unwrap_err();
  assert!(err.contains("function group"), "{err}");

  // Lane upper cap (`MAX_VECTORIZED_LANES`): lanes == MAX is accepted; > MAX is rejected.
  let mut at_max = base.clone();
  at_max.vectorized =
    vec![VectorizedChip { chip: "root".into(), lanes: MAX_VECTORIZED_LANES }];
  assert!(TracePlan::new(&program, at_max).unwrap().layout().is_ok());
  for over in [MAX_VECTORIZED_LANES + 1, MAX_VECTORIZED_LANES * 2] {
    let mut bad = base.clone();
    bad.vectorized = vec![VectorizedChip { chip: "root".into(), lanes: over }];
    let err = TracePlan::new(&program, bad).unwrap().layout().unwrap_err();
    assert!(err.contains("MAX_VECTORIZED_LANES"), "{err}");
  }
}

/// Negative control for S7-02: `WideOuterBackend::check_outer_shape` must weight
/// horizontally vectorized function chips by `K` lanes (combining `circuit_lanes`
/// with `circuit_row_weight`), rejecting proofs whose physical row sum is `<= 2^39`
/// yet `sum(K_i * height_i) > 2^39`.
#[test]
fn wide_outer_shape_enforces_klane_weighted_row_bound() {
  let n_funcs = 17usize;
  let k_lanes = MAX_VECTORIZED_LANES; // 16: 16 * 16 * 2^31 == 2^39, 17 * 16 * 2^31 > 2^39
  let functions_prog: Vec<Json> = (0..n_funcs)
    .map(|i| {
      json!({
        "name": format!("f{i}"),
        "params": [f()],
        "result": f(),
        "registers": 1,
        "code": [{"op": "ret", "value": [0]}]
      })
    })
    .collect();
  let program: Program = serde_json::from_value(json!({
    "version": 1,
    "modulus": Val::ORDER_U64,
    "enums": [],
    "functions": functions_prog,
    "maps": [],
    "tables": [],
    "entries": [{"name": "f0", "function": 0, "inputs": [f()], "output": f()}]
  }))
  .unwrap();
  let program = program.check().unwrap();

  let functions_art: Vec<Json> = (0..n_funcs)
    .map(|i| {
      let name = format!("f{i}");
      json!({
        "name": name,
        "chip": name,
        "witnesses": 1,
        "inputs": [0],
        "output": [0],
        "steps": [],
        "writes": writes(1)
      })
    })
    .collect();
  let chips_art: Vec<Json> = (0..n_funcs)
    .map(|i| {
      json!({
        "name": format!("f{i}"),
        "width": 1,
        "inputs": [0],
        "output": [v(0)],
        "constraints": [],
        "memory": [],
        "sends": []
      })
    })
    .collect();
  let mut artifact = activate(raw_artifact(json!({
    "version": 1,
    "modulus": Val::ORDER_U64,
    "functions": functions_art,
    "chips": chips_art
  })));
  artifact.version = 4;
  artifact.vectorized = (0..n_funcs)
    .map(|i| VectorizedChip { chip: format!("f{i}"), lanes: k_lanes })
    .collect();

  let plan = TracePlan::new(&program, artifact).unwrap();
  let config = wide::WideOuterConfig {
    commitment: CommitmentParameters {
      log_blowup: 1,
      cap_height: 0,
    },
    fri: FriParameters {
      log_final_poly_len: 0,
      max_log_arity: 1,
      num_queries: 2,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
    },
    is_zk: false,
    align_heights_to_fri_arity: false,
    align_max_log: None,
    max_align_cells: None,
    fixed_outer_shape: false,
    device: None,
    keep_prover_key: false,
    enforce_security_floor: false,
  };
  let outer = wide::WideOuterBackend::from_plan_standalone(&plan, config)
    .expect("build standalone WideOuterBackend");
  let sys = outer.system_v6().expect("transparent v6 outer system");
  assert_eq!(sys.circuits.len(), n_funcs);
  for (ci, circ) in sys.circuits.iter().enumerate() {
    assert_eq!(
      batch::circuit_row_weight(circ),
      k_lanes as u64,
      "circuit {ci} inferred row weight must equal K={k_lanes}"
    );
  }

  let log_h = 31u8; // height = 2^31 (max for log_blowup = 1)
  let phys_over: u128 = (n_funcs as u128) * (1u128 << log_h);
  let weighted_at: u128 =
    ((n_funcs - 1) as u128) * (k_lanes as u128) * (1u128 << log_h);
  let weighted_over: u128 =
    (n_funcs as u128) * (k_lanes as u128) * (1u128 << log_h);
  assert!(phys_over <= u128::from(MAX_BATCH_ROWS));
  assert_eq!(weighted_at, u128::from(MAX_BATCH_ROWS));
  assert!(weighted_over > u128::from(MAX_BATCH_ROWS));

  // Exactly 16 active circuits hit `16 * 16 * 2^31 = 2^39` -> accepted.
  let mut active_at = vec![true; n_funcs];
  active_at[n_funcs - 1] = false;
  outer
    .check_outer_shape(&active_at, &vec![log_h; n_funcs - 1])
    .expect("weighted rows == 2^39 must be accepted");

  // All 17 active circuits: physical sum `17 * 2^31 << 2^39`, yet weighted sum
  // `17 * 16 * 2^31 > 2^39` -> MUST be rejected!
  let active_over = vec![true; n_funcs];
  let err = outer
    .check_outer_shape(&active_over, &vec![log_h; n_funcs])
    .unwrap_err();
  assert!(err.contains("2^39"), "expected 2^39 row bound rejection, got: {err}");
}

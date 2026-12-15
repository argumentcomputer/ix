use super::*;
use crate::trace::stark::streaming::{BatchLayout, CircuitSlice, ShardLayout};
use multi_stark::batch::Retention;

fn grouped() -> (CheckedProgram, TraceArtifact) {
  let Traced { program, trace } = grouping_fixture();
  (program.check().unwrap(), trace)
}

#[test]
fn prepared_records_reject_other_backends_and_survive_owner_moves() {
  let (program, artifact) = grouped();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let backend = host_lookups(&plan);
  let other = host_lookups(&plan);
  assert_eq!(
    backend.verifying_key_bytes().unwrap(),
    other.verifying_key_bytes().unwrap()
  );
  let record = program.execute("Grouped::run", vec![3]).unwrap();
  let layout = backend.uniform_layout(&record, 2).unwrap();
  let prepared =
    backend.prepare_incremental(&record, Some(("Grouped::run", &[3]))).unwrap();
  let error =
    other.incremental_witness(&prepared, &layout.shards[0]).err().unwrap();
  assert!(error.contains("another prover backend"), "{error}");
  let backend = Box::new(backend);
  for shard in &layout.shards {
    let witness = backend.incremental_witness(&prepared, shard).unwrap();
    assert_eq!(witness.traces.len(), backend.system.circuits.len());
  }
}

#[test]
fn prepared_records_reject_overflowing_depths() {
  let (program, artifact) = depth::depth_fixture();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let backend = host_lookups(&plan);
  let x = depth::at(12);
  let mut record = program.execute("Depth::run", vec![x]).unwrap();
  let function = program.callable_id("Depth::fib").unwrap();
  let row = record.queries.tables[function].lookup(&[x]).1.unwrap();
  record.queries.tables[function].set_depth(row, u64::from(u32::MAX));
  let error = backend.prepare_incremental(&record, None).err().unwrap();
  assert!(error.contains("depth overflows"), "{error}");
}

#[test]
fn depth_preparation_matches_reference_across_row_batches() {
  let (program, artifact) = depth::depth_fixture();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let backend = host_lookups(&plan);
  let entry = "Depth::fib";
  let x = depth::at_distance(4096, 128);
  let record = program.execute(entry, vec![x]).unwrap();
  let args = plan.public_args(&record, entry, &[x]).unwrap();
  let reference = plan.generate_reference(&record, entry, &args, true).unwrap();
  assert_eq!(reference.ranges.table(0).iter().sum::<u64>(), 2 * 127);
  assert_eq!(reference.ranges.table(1).iter().sum::<u64>(), 2 * 127);
  let expected = backend.witness(&record, &reference).unwrap();
  let layout = backend.uniform_layout(&record, 256).unwrap();
  assert_eq!(layout.shards.len(), 1);
  let prepared =
    backend.prepare_incremental(&record, Some((entry, &args))).unwrap();
  let actual =
    backend.incremental_witness(&prepared, &layout.shards[0]).unwrap();
  for (expected, actual) in expected.traces.iter().zip(actual.traces) {
    let actual = actual.materialize();
    assert_eq!(expected.width, actual.width);
    assert_eq!(expected.values, actual.values);
  }
}

#[test]
fn incremental_ranges_match_full_grouped_rows_and_proofs() {
  let (program, artifact) = grouped();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let backend = host_lookups(&plan);
  let entry = "Grouped::run";
  let record = program.execute(entry, vec![3]).unwrap();
  let full = backend.generate_stage_1(&record, entry, &[3]).unwrap();
  let prepared =
    backend.prepare_incremental(&record, Some((entry, &[3]))).unwrap();
  for rows in [1, 2, 4, 8] {
    let layout = backend.uniform_layout(&record, rows).unwrap();
    for (i, shard) in layout.shards.iter().enumerate() {
      let expected = backend.slice_stage_1(&full, i, rows).unwrap();
      let actual = backend.incremental_witness(&prepared, shard).unwrap();
      for (expected, actual) in expected.iter().zip(actual.traces) {
        let actual = actual.materialize();
        assert_eq!(actual.width, expected.width);
        assert_eq!(actual.values, expected.values, "shard {i}, cap {rows}");
      }
    }
    let control = backend
      .prove_batch_stage_1(
        entry,
        &[3],
        &record.output,
        full.clone(),
        rows,
        Retention::Regenerate,
      )
      .unwrap()
      .to_bytes()
      .unwrap();
    for retention in [Retention::Retain, Retention::Regenerate] {
      let proof = backend
        .prove_incremental(
          &record,
          entry,
          &[3],
          &record.output,
          &layout,
          retention,
        )
        .unwrap();
      assert_eq!(
        proof.to_bytes().unwrap(),
        control,
        "cap {rows}, {retention:?}"
      );
    }
  }
}

#[test]
fn fixed_log_heights_prove_one_all_active_shard() {
  let (program, artifact) = grouped();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let backend = host_lookups(&plan);
  let entry = "Grouped::run";
  let record = program.execute(entry, vec![3]).unwrap();
  let rows = backend.record_rows(&record).unwrap();
  let logs: Vec<u8> = rows
    .iter()
    .map(|&n| u8::try_from(n.max(1).next_power_of_two().ilog2()).unwrap() + 1)
    .collect();
  let options = planning::Options {
    fixed_log_heights: Some(logs.clone()),
    max_ram_bytes: Some(1 << 30),
    ..Default::default()
  };
  let planned = backend.plan_record(&record, &options, 0).unwrap();
  assert!(planned.forced_layout);
  let proof = backend
    .prove_incremental(
      &record,
      entry,
      &[3],
      &record.output,
      planned.layout.as_ref().unwrap(),
      planned.retention(),
    )
    .unwrap();
  backend.verify_batch(entry, &[3], &record.output, &proof).unwrap();
  let [header] = proof.preamble.headers.as_slice() else {
    panic!("expected one shard")
  };
  assert!(header.active.iter().all(|&a| a));
  assert_eq!(header.log_degrees, logs);
  let key = VerifyingKey::from_bytes_below_floor(
    &backend.verifying_key_bytes().unwrap(),
  )
  .unwrap();
  let claims = [backend.claim(entry, &[3], &record.output).unwrap()];
  key.validate_preamble(&claims[0], &proof.preamble).unwrap();
  key.verify(&claims, &proof).unwrap();
  let ci = rows.iter().position(|&n| n > 2).unwrap();
  let mut small = logs.clone();
  small[ci] = 1;
  assert!(backend.fixed_layout(&record, &small).is_err());
  assert!(backend.fixed_layout(&record, &logs[1..]).is_err());
  let both = planning::Options { layout: planned.layout.clone(), ..options };
  assert!(both.validate().is_err());
}

#[test]
fn packed_layout_proves_and_rejects_missing_or_duplicate_ranges() {
  let (program, artifact) = grouped();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let backend = host_lookups(&plan);
  let record = program.execute("Grouped::run", vec![3]).unwrap();
  let options = planning::Options {
    max_rows: Some(2),
    max_ram_bytes: Some(1 << 30),
    ..Default::default()
  };
  let planned = backend.plan_record(&record, &options, 0).unwrap();
  assert!(planned.fits);
  let layout = planned.layout.as_ref().unwrap();
  let rows = backend.record_rows(&record).unwrap();
  let proof = backend
    .prove_incremental(
      &record,
      "Grouped::run",
      &[3],
      &record.output,
      layout,
      planned.retention(),
    )
    .unwrap();
  backend.verify_batch("Grouped::run", &[3], &record.output, &proof).unwrap();
  assert!(
    backend.verify_batch("Grouped::run", &[4], &record.output, &proof).is_err()
  );
  let mut bad = layout.clone();
  let ci = bad.shards[0].circuits.iter().position(|s| s.rows > 0).unwrap();
  bad.shards[0].circuits[ci].rows -= 1;
  assert!(backend.validate_layout(&rows, &bad).is_err());
  let mut bad = layout.clone();
  bad.shards.push(bad.shards[0].clone());
  bad.shards.last_mut().unwrap().fixed_counts = false;
  assert!(backend.validate_layout(&rows, &bad).is_err());
  let mut bad = layout.clone();
  bad.memory_intervals.clear();
  assert!(
    backend
      .prove_incremental(
        &record,
        "Grouped::run",
        &[3],
        &record.output,
        &bad,
        Retention::Regenerate
      )
      .is_err()
  );
}

#[test]
fn incremental_fixed_tables_match_both_rounds() {
  let (program, artifact) = fixture();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend = host_lookups(&plan);
  let record = program.execute("root", vec![3]).unwrap();
  let fixed_cells: u64 = backend
    .system
    .circuits
    .iter()
    .filter(|c| c.preprocessed_height != 0)
    .map(|c| {
      (c.preprocessed_height
        * (c.main_width + c.stage_2_width + 3 * c.quotient_degree()))
        as u64
    })
    .sum();
  let largest_row = backend
    .system
    .circuits
    .iter()
    .filter(|c| c.preprocessed_height == 0)
    .map(|c| c.main_width + c.stage_2_width + 3 * c.quotient_degree())
    .max()
    .unwrap() as u64;
  let options = planning::Options {
    max_cells: Some(fixed_cells + largest_row),
    max_ram_bytes: Some(1 << 30),
    ..Default::default()
  };
  let batch = backend.plan_record(&record, &options, 0).unwrap();
  let layout = batch.layout.unwrap();
  assert!(layout.shards.len() > 1);
  let prepared =
    backend.prepare_incremental(&record, Some(("root", &[3]))).unwrap();
  for (i, shard) in layout.shards.iter().enumerate() {
    let witness = backend.incremental_witness(&prepared, shard).unwrap();
    for (circuit, trace) in backend.system.circuits.iter().zip(witness.traces) {
      if circuit.preprocessed_height == 0 {
        continue;
      }
      let trace = trace.materialize();
      assert_eq!(trace.height(), circuit.preprocessed_height);
      assert_eq!(trace.values.iter().any(|&x| x != Val::ZERO), i == 0);
    }
  }
  let a = backend
    .prove_incremental(
      &record,
      "root",
      &[3],
      &record.output,
      &layout,
      Retention::Retain,
    )
    .unwrap();
  let b = backend
    .prove_incremental(
      &record,
      "root",
      &[3],
      &record.output,
      &layout,
      Retention::Regenerate,
    )
    .unwrap();
  assert_eq!(a.to_bytes().unwrap(), b.to_bytes().unwrap());
}

#[test]
fn streamed_supplier_rejects_a_changed_second_round() {
  let (program, artifact) = fixture();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend = host_lookups(&plan);
  let record = program.execute("root", vec![3]).unwrap();
  // Round one supplies shards one and zero; shard one is supplied again to
  // evaluate it at `z₀` (call 3) and to prove it (call 4).
  for (changed, error) in [(3, "z0"), (4, "changed between rounds")] {
    let mut calls = 0;
    let result = backend.prove_streamed_stage_1(
      "root",
      &[3],
      &record.output,
      StreamPlan {
        shards: 2,
        memory_intervals: backend
          .record_shape(&record)
          .unwrap()
          .memory_intervals,
        retention: Retention::Regenerate,
      },
      |_| {
        calls += 1;
        let mut traces = backend.generate_stage_1(&record, "root", &[3])?;
        if calls == changed {
          traces[0].values[0] += Val::ONE;
        }
        Ok(traces)
      },
    );
    let message = result.err().unwrap();
    assert!(message.contains(error), "call {changed}: {message}");
  }
}

#[test]
fn packing_reduces_sparse_shards_and_checks_protocol_bounds() {
  let (program, artifact) = fixture();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let mut backend = host_lookups(&plan);
  let mut rows: Vec<_> = backend
    .system
    .circuits
    .iter()
    .map(
      |c| {
        if c.preprocessed_height != 0 { c.preprocessed_height } else { 64 }
      },
    )
    .collect();
  let cost = |ci: usize, height: usize| {
    let c = &backend.system.circuits[ci];
    height as u128
      * (c.main_width + c.stage_2_width + 3 * c.quotient_degree()) as u128
  };
  let tall = (0..rows.len())
    .filter(|&ci| backend.system.circuits[ci].preprocessed_height == 0)
    .min_by_key(|&ci| cost(ci, 1))
    .unwrap();
  rows[tall] = 4096;
  let limit = rows.iter().enumerate().map(|(ci, &n)| cost(ci, n.min(64))).sum();
  let packed = backend.packed_layout(&rows, &[], limit, None).unwrap();
  assert!(packed.shards.len() < 4096 / 64);
  for shard in &packed.shards {
    assert!(
      shard
        .circuits
        .iter()
        .enumerate()
        .map(|(ci, s)| cost(ci, s.height))
        .sum::<u128>()
        <= limit
    );
  }
  assert_eq!(packed, backend.packed_layout(&rows, &[], limit, None).unwrap());
  assert!(backend.packed_layout(&rows, &[], 1, None).is_err());
  backend.system.circuits[tall].num_lookups = (Val::ORDER_U64 / 1024) as usize;
  assert!(backend.packed_layout(&rows, &[], limit, Some(64)).is_err());
}

#[test]
fn malformed_records_are_rejected_before_planning_or_population() {
  let (program, artifact) = fixture();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend = host_lookups(&plan);
  let mut record = program.execute("root", vec![3]).unwrap();
  let layout = backend.uniform_layout(&record, 1).unwrap();
  record.queries.tables.clear();
  assert!(
    backend
      .plan_record(&record, &planning::Options::default(), 0)
      .unwrap_err()
      .contains("callable count mismatch")
  );
  assert!(backend.uniform_layout(&record, 1).is_err());
  assert!(
    backend
      .prove_incremental(
        &record,
        "root",
        &[3],
        &[9],
        &layout,
        Retention::Regenerate
      )
      .err()
      .unwrap()
      .contains("callable count mismatch")
  );
}

#[test]
fn fixed_table_floor_returns_a_non_fitting_plan() {
  let (program, artifact) = fixture();
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend = host_lookups(&plan);
  let record = program.execute("root", vec![3]).unwrap();
  for packing in [false, true] {
    let rejected = backend
      .plan_record(
        &record,
        &planning::Options {
          packing: Some(packing),
          max_cells: Some(1),
          max_ram_bytes: Some(u64::MAX),
          ..Default::default()
        },
        0,
      )
      .unwrap();
    assert!(!rejected.fits);
    assert!(rejected.shard_cells > 1);
    assert_eq!(rejected.candidates.len(), 1);
  }
}

#[test]
fn option_reading_sets_a_default_budget() {
  let path = std::env::temp_dir()
    .join(format!("aiur-review-options-{}.json", std::process::id()));
  std::fs::write(&path, "{}").unwrap();
  let options = planning::Options::read(
    Some(&path.to_string_lossy().into_owned()),
    None,
    None,
  )
  .unwrap();
  assert!(options.max_ram_bytes.is_some());
  // The option selecting full-trace population no longer exists.
  std::fs::write(&path, "{\"streaming\":true}").unwrap();
  assert!(
    planning::Options::read(
      Some(&path.to_string_lossy().into_owned()),
      None,
      None,
    )
    .is_err()
  );
  std::fs::remove_file(path).unwrap();
}

#[test]
fn incremental_population_errors_keep_function_and_query_context() {
  let (program, mut artifact) = fixture();
  let crate::trace::Action::Call { args, .. } =
    &mut artifact.functions[0].steps[0].action
  else {
    panic!("fixture root must call leaf");
  };
  args[0] = Polynomial::Const(4);
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend = host_lookups(&plan);
  let record = program.execute("root", vec![3]).unwrap();
  let layout = backend.uniform_layout(&record, 1).unwrap();
  let prepared =
    backend.prepare_incremental(&record, Some(("root", &[3]))).unwrap();
  let error =
    backend.incremental_witness(&prepared, &layout.shards[0]).err().unwrap();
  assert!(error.contains("root query 0:"), "{error}");
}

#[cfg(feature = "cuda")]
#[test]
fn gpu_packed_padding_stops_before_the_next_piece() {
  use multi_stark::witness::TraceSource;
  let (program, mut artifact) = grouped();
  artifact.groups.clear();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let mut backend =
    Backend::build_with_lookup_policy(&plan, parameters(), true, None, true)
      .unwrap();
  let record = program.execute("Grouped::run", vec![3]).unwrap();
  let planned = backend
    .plan_record(
      &record,
      &planning::Options {
        max_rows: Some(1),
        max_ram_bytes: Some(1 << 30),
        ..Default::default()
      },
      0,
    )
    .unwrap();
  let mut layout = planned.layout.unwrap();
  let device = super::super::gpu::DevicePlans::new(&backend);
  let counts = backend.record_rows(&record).unwrap();
  let ci = device
    .circuits
    .iter()
    .enumerate()
    .find(|(ci, on)| **on && counts[*ci] > 1)
    .unwrap()
    .0;
  let si = layout
    .shards
    .iter()
    .position(|s| {
      s.circuits[ci].rows == 1 && s.circuits[ci].first + 1 < counts[ci]
    })
    .unwrap();
  layout.shards[si].circuits[ci].height = 2;
  backend.validate_layout(&counts, &layout).unwrap();
  let prepared =
    backend.prepare_incremental(&record, Some(("Grouped::run", &[3]))).unwrap();
  let expected = backend
    .incremental_witness(&prepared, &layout.shards[si])
    .unwrap()
    .traces
    .into_iter()
    .nth(ci)
    .unwrap()
    .materialize();
  assert!(expected.values[expected.width..].iter().all(|&x| x == Val::ZERO));
  drop(prepared);
  let control = backend
    .prove_incremental(
      &record,
      "Grouped::run",
      &[3],
      &record.output,
      &layout,
      Retention::Regenerate,
    )
    .unwrap()
    .to_bytes()
    .unwrap();
  backend.device_plans = Some(device);
  let prepared =
    backend.prepare_incremental(&record, Some(("Grouped::run", &[3]))).unwrap();
  let actual = backend
    .incremental_witness(&prepared, &layout.shards[si])
    .unwrap()
    .traces
    .into_iter()
    .nth(ci)
    .unwrap();
  assert!(matches!(actual, TraceSource::Generated(_)));
  assert_eq!(actual.materialize().values, expected.values);
  for retention in [Retention::Retain, Retention::Regenerate] {
    let proof = backend
      .prove_incremental(
        &record,
        "Grouped::run",
        &[3],
        &record.output,
        &layout,
        retention,
      )
      .unwrap();
    assert_eq!(proof.to_bytes().unwrap(), control);
  }
}

#[cfg(feature = "cuda")]
#[test]
fn incremental_gpu_population_preserves_proofs_and_reports_placement() {
  let (program, artifact) = grouped();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let mut backend =
    Backend::build_with_lookup_policy(&plan, parameters(), true, None, true)
      .unwrap();
  let record = program.execute("Grouped::run", vec![3]).unwrap();
  let options =
    planning::Options { max_ram_bytes: Some(1 << 30), ..Default::default() };
  let host_plan = backend.plan_record(&record, &options, 0).unwrap();
  for rows in [1, 2, 8] {
    let layout = backend.uniform_layout(&record, rows).unwrap();
    backend.device_plans = None;
    let expected = backend
      .prove_incremental(
        &record,
        "Grouped::run",
        &[3],
        &record.output,
        &layout,
        Retention::Regenerate,
      )
      .unwrap()
      .to_bytes()
      .unwrap();
    backend.device_plans = Some(super::super::gpu::DevicePlans::new(&backend));
    for retention in [Retention::Retain, Retention::Regenerate] {
      let actual = backend
        .prove_incremental(
          &record,
          "Grouped::run",
          &[3],
          &record.output,
          &layout,
          retention,
        )
        .unwrap()
        .to_bytes()
        .unwrap();
      assert_eq!(actual, expected);
    }
  }
  let generated = backend.plan_record(&record, &options, 0).unwrap();
  assert_eq!(generated.stage1_cells, host_plan.stage1_cells);
  assert!(generated.host_stage1_cells < host_plan.host_stage1_cells);
  assert!(generated.device_record_bytes > 0);
  assert!(generated.device_peak_bytes > 0);
  let impossible = backend
    .plan_record(
      &record,
      &planning::Options { max_device_bytes: Some(1), ..options },
      0,
    )
    .unwrap();
  assert!(!impossible.fits);
}

fn prove_scheduled(
  backend: &Backend<'_, '_, PrimeField>,
  record: &Execution<PrimeField>,
  layout: &BatchLayout,
  retention: Retention,
  pipeline: bool,
) -> (Vec<u8>, super::super::streaming::PopulationReport) {
  let run = backend
    .prove_incremental_timed(
      record,
      "Grouped::run",
      &[3],
      &record.output,
      layout,
      retention,
      pipeline,
    )
    .unwrap();
  (run.proof.to_bytes().unwrap(), run.population)
}

#[test]
fn pipelined_population_matches_serial_proofs() {
  let (program, artifact) = grouped();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let backend = host_lookups(&plan);
  let record = program.execute("Grouped::run", vec![3]).unwrap();
  for rows in [1, 2, 8] {
    let layout = backend.uniform_layout(&record, rows).unwrap();
    for retention in [Retention::Retain, Retention::Regenerate] {
      let (serial, report) =
        prove_scheduled(&backend, &record, &layout, retention, false);
      assert!(!report.pipelined);
      let (pipelined, report) =
        prove_scheduled(&backend, &record, &layout, retention, true);
      let shards = layout.shards.len();
      // Shard zero's commitment carries over the barrier; the others are
      // supplied again when regenerated (twice under stage-1 pinning: once
      // for pinning evaluation and once to prove).
      let pinned = backend.system.config.stage_1_pinning();
      let unretained =
        if matches!(retention, Retention::Retain) { 0 } else { shards - 1 };
      let supplies = shards + unretained * if pinned { 2 } else { 1 };
      assert_eq!(backend.supply_order(shards, retention).len(), supplies);
      assert_eq!(report.pipelined, supplies > 1);
      assert_eq!(pipelined, serial, "cap {rows}, {retention:?}");
      assert_eq!(report.shards.len(), supplies);
      let expected_rounds = if unretained == 0 {
        1
      } else if pinned {
        3
      } else {
        2
      };
      assert_eq!(report.rounds.len(), expected_rounds);
      assert!(!report.top_circuits.is_empty());
    }
  }
}

#[test]
fn pipelined_population_stops_on_a_worker_error() {
  let (program, artifact) = grouped();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let backend = host_lookups(&plan);
  let record = program.execute("Grouped::run", vec![3]).unwrap();
  let layout = backend.uniform_layout(&record, 1).unwrap();
  assert!(layout.shards.len() > 2);
  let prepared =
    backend.prepare_incremental(&record, Some(("Grouped::run", &[3]))).unwrap();
  let error = backend
    .prove_streamed_scheduled(
      "Grouped::run",
      &[3],
      &record.output,
      StreamPlan {
        shards: layout.shards.len(),
        memory_intervals: layout.memory_intervals.clone(),
        retention: Retention::Regenerate,
      },
      Some(&ShardFeed::new(2).unwrap()),
      |round, shard| {
        if round == 1 && shard == 1 {
          return Err("injected".into());
        }
        backend.incremental_witness(&prepared, &layout.shards[shard])
      },
    )
    .err()
    .unwrap();
  assert_eq!(error, "injected");
}

#[test]
fn planner_charges_the_lookahead_and_accepts_a_fixed_layout() {
  let (program, artifact) = grouped();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let backend = host_lookups(&plan);
  let record = program.execute("Grouped::run", vec![3]).unwrap();
  let options = planning::Options {
    max_rows: Some(2),
    max_ram_bytes: Some(1 << 30),
    retention: planning::RetentionPolicy::Regenerate,
    ..Default::default()
  };
  let pipelined = backend.plan_record(&record, &options, 0).unwrap();
  assert!(pipelined.pipelined && pipelined.lookahead_bytes > 0);
  let serial = backend
    .plan_record(
      &record,
      &planning::Options { pipeline: Some(false), ..options.clone() },
      0,
    )
    .unwrap();
  assert!(!serial.pipelined);
  assert_eq!(serial.layout, pipelined.layout);
  assert!(serial.proving_peak_bytes < pipelined.proving_peak_bytes);
  // A budget with room for the serial peak only falls back to serial.
  let tight = backend
    .plan_record(
      &record,
      &planning::Options {
        max_ram_bytes: Some(serial.proving_peak_bytes),
        ..options.clone()
      },
      0,
    )
    .unwrap();
  assert!(tight.fits && !tight.pipelined);

  let layout = backend.uniform_layout(&record, 1).unwrap();
  let path = std::env::temp_dir()
    .join(format!("aiur-forced-layout-{}.json", std::process::id()));
  let report = serde_json::json!({"plan": {"layout": layout}});
  std::fs::write(&path, serde_json::to_vec(&report).unwrap()).unwrap();
  std::fs::write(
    path.with_extension("options.json"),
    serde_json::to_vec(
      &serde_json::json!({"layout_file": path, "max_ram_bytes": 1u64 << 30}),
    )
    .unwrap(),
  )
  .unwrap();
  let read = planning::Options::read(
    Some(&path.with_extension("options.json").to_string_lossy().into_owned()),
    None,
    None,
  )
  .unwrap();
  std::fs::remove_file(&path).unwrap();
  std::fs::remove_file(path.with_extension("options.json")).unwrap();
  assert_eq!(read.layout.as_ref(), Some(&layout));
  let forced = backend.plan_record(&record, &read, 0).unwrap();
  assert!(forced.forced_layout && forced.fits);
  assert_eq!(forced.layout.as_ref(), Some(&layout));
  let mut bad = layout.clone();
  bad.memory_intervals.clear();
  assert!(
    backend
      .plan_record(
        &record,
        &planning::Options { layout: Some(bad), ..options },
        0
      )
      .is_err()
  );
}

#[cfg(feature = "cuda")]
#[test]
fn pipelined_gpu_population_matches_serial_proofs() {
  let (program, artifact) = grouped();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let mut backend =
    Backend::build_with_lookup_policy(&plan, parameters(), true, None, true)
      .unwrap();
  backend.device_plans = Some(super::super::gpu::DevicePlans::new(&backend));
  let record = program.execute("Grouped::run", vec![3]).unwrap();
  for rows in [1, 2] {
    let layout = backend.uniform_layout(&record, rows).unwrap();
    for retention in [Retention::Retain, Retention::Regenerate] {
      let (serial, _) =
        prove_scheduled(&backend, &record, &layout, retention, false);
      let (pipelined, report) =
        prove_scheduled(&backend, &record, &layout, retention, true);
      assert!(report.pipelined || layout.shards.len() == 1);
      assert_eq!(pipelined, serial, "cap {rows}, {retention:?}");
    }
  }
}

#[test]
fn host_prepared_records_prove_the_same_bytes_on_their_plan_only() {
  let (program, artifact) = grouped();
  let plan = TracePlan::new(&program, artifact.clone()).unwrap();
  let backend = host_lookups(&plan);
  let record = program.execute("Grouped::run", vec![3]).unwrap();
  let layout = backend.uniform_layout(&record, 2).unwrap();
  let expected = backend
    .prove_incremental(
      &record,
      "Grouped::run",
      &[3],
      &record.output,
      &layout,
      Retention::Regenerate,
    )
    .unwrap()
    .to_bytes()
    .unwrap();
  let output = record.output.clone();
  let prepared = backend.prepare_host(record, "Grouped::run", &[3]).unwrap();
  let actual = backend
    .prove_prepared(&prepared, &output, &layout, Retention::Regenerate, None)
    .unwrap();
  assert_eq!(actual.proof.to_bytes().unwrap(), expected);
  let other_plan = TracePlan::new(&program, artifact).unwrap();
  let other = host_lookups(&other_plan);
  let error = other
    .prove_prepared(&prepared, &output, &layout, Retention::Regenerate, None)
    .err()
    .unwrap();
  assert!(error.contains("another trace plan"), "{error}");
  let record = prepared.into_record();
  assert!(backend.prepare_host(record, "Grouped::run", &[4]).is_err());
}

#[cfg(feature = "cuda")]
#[test]
fn host_prepared_records_recount_when_the_device_populates_otherwise() {
  let (program, artifact) = grouped();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let mut backend =
    Backend::build_with_lookup_policy(&plan, parameters(), true, None, true)
      .unwrap();
  backend.device_plans = Some(super::super::gpu::DevicePlans::new(&backend));
  let record = program.execute("Grouped::run", vec![3]).unwrap();
  let layout = backend.uniform_layout(&record, 2).unwrap();
  let expected = backend
    .prove_incremental(
      &record,
      "Grouped::run",
      &[3],
      &record.output,
      &layout,
      Retention::Regenerate,
    )
    .unwrap()
    .to_bytes()
    .unwrap();
  let output = record.output.clone();
  for host_population in [false, true] {
    let record = program.execute("Grouped::run", vec![3]).unwrap();
    let prepared = backend.prepare_host(record, "Grouped::run", &[3]).unwrap();
    prepared.record().host_population.set(host_population);
    let actual = backend
      .prove_prepared(&prepared, &output, &layout, Retention::Regenerate, None)
      .unwrap();
    assert_eq!(
      actual.proof.to_bytes().unwrap(),
      expected,
      "host population {host_population}"
    );
  }
}

#[test]
fn dyadic_split_eliminates_padding_waste_without_splitting_small_circuits() {
  use super::super::streaming::{dyadic_split, dyadic_split_with_min_cells};
  // Exact power of two stays whole.
  assert_eq!(dyadic_split(1 << 20, 500, 3).unwrap(), vec![1 << 20]);
  // Tiny circuit (saved cells <= 2_000_000) is never split.
  assert_eq!(dyadic_split(550, 100, 3).unwrap(), vec![550]);
  // Wide but short circuits (`saved_rows < 16_384`) never fragment into tiny
  // trailing openings even when `saved_rows * width > 2_000_000`.
  assert_eq!(dyadic_split(513, 4_000, 3).unwrap(), vec![513]);
  assert_eq!(dyadic_split(8_193, 4_000, 3).unwrap(), vec![8_193]);
  // Budget-scaled cell threshold prevents splitting when savings are below
  // the per-shard floor.
  assert_eq!(
    dyadic_split_with_min_cells((1 << 16) + 1_000, 500, 3, 50_000_000).unwrap(),
    vec![(1 << 16) + 1_000]
  );
  // Large 2-way split: 2^20 + 51_424 (~52.5% of 2^21) -> [2^20, 51_424].
  let two_way = dyadic_split((1 << 20) + 51_424, 500, 3).unwrap();
  assert_eq!(two_way, vec![1 << 20, 51_424]);
  // Large 3-way split: 2^20 + 2^18 + 10_000 (~63% of 2^21) -> [2^20, 2^18, 10_000].
  let three_way = dyadic_split((1 << 20) + (1 << 18) + 10_000, 500, 3).unwrap();
  assert_eq!(three_way, vec![1 << 20, 1 << 18, 10_000]);
  // Lookahead 3-way split: 2^20 + 2^19 + 10_000 (~75.5% of 2^21) -> [2^20, 2^19, 10_000].
  let lookahead = dyadic_split((1 << 20) + (1 << 19) + 10_000, 500, 3).unwrap();
  assert_eq!(lookahead, vec![1 << 20, 1 << 19, 10_000]);
  // High fill (87.5% of 2^21) stays a single slice.
  let high_fill = (1 << 20) + (1 << 19) + (1 << 18);
  assert_eq!(dyadic_split(high_fill, 500, 3).unwrap(), vec![high_fill]);
  // `max_parts` caps slice count cleanly.
  assert_eq!(
    dyadic_split((1 << 20) + (1 << 18) + 10_000, 500, 2).unwrap(),
    vec![1 << 20, (1 << 18) + 10_000]
  );
  assert_eq!(
    dyadic_split((1 << 20) + 51_424, 500, 1).unwrap(),
    vec![(1 << 20) + 51_424]
  );
}

#[test]
fn wide_same_height_circuits_stay_grouped_within_one_mib_leaf_cap() {
  let (program, artifact) = grouped();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let mut backend = host_lookups(&plan);
  let dynamic: Vec<usize> = (0..backend.system.circuits.len())
    .filter(|&ci| backend.system.circuits[ci].preprocessed_height == 0)
    .collect();
  assert!(dynamic.len() >= 3);
  let a = dynamic[0];
  let b = dynamic[1];
  let c = dynamic[2];
  // Give `a` and `b` 3,000 main columns each (sum 6,000 > legacy 4,096 cap,
  // well within the 1 MiB / 131,072-col cap) at height 2^12, and `c` at 2^16.
  backend.system.circuits[a].main_width = 3_000;
  backend.system.circuits[b].main_width = 3_000;
  let cost = |ci: usize, height: usize| -> u128 {
    let circ = &backend.system.circuits[ci];
    height as u128
      * (circ.main_width + circ.stage_2_width + 3 * circ.quotient_degree())
        as u128
  };
  let mut rows: Vec<usize> = backend
    .system
    .circuits
    .iter()
    .map(|circ| circ.preprocessed_height)
    .collect();
  rows[a] = 1 << 12;
  rows[b] = 1 << 12;
  rows[c] = 1 << 16;
  let fixed_cost: u128 = rows
    .iter()
    .enumerate()
    .filter(|&(ci, _)| backend.system.circuits[ci].preprocessed_height != 0)
    .map(|(ci, &n)| cost(ci, n))
    .sum();
  let ab_cost = cost(a, rows[a]) + cost(b, rows[b]);
  let c_cost = cost(c, rows[c]);
  let limit = fixed_cost + ab_cost.max(c_cost);
  let packed = backend.packed_layout(&rows, &[], limit, None).unwrap();
  assert_eq!(packed.shards.len(), 2);
  let paired = packed.shards.iter().any(|s| {
    s.circuits[a].height == (1 << 12) && s.circuits[b].height == (1 << 12)
  });
  assert!(
    paired,
    "wide same-height circuits summing 6,000 cols should stay in one shard under the 1 MiB cap"
  );
}

#[test]
fn dyadic_packed_layout_reduces_padded_cells_and_preserves_single_shard() {
  let (program, artifact) = grouped();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let backend = host_lookups(&plan);
  let cost = |ci: usize, height: usize| -> u128 {
    let c = &backend.system.circuits[ci];
    height as u128
      * (c.main_width + c.stage_2_width + 3 * c.quotient_degree()) as u128
  };
  let dynamic: Vec<usize> = (0..backend.system.circuits.len())
    .filter(|&ci| backend.system.circuits[ci].preprocessed_height == 0)
    .collect();
  assert!(dynamic.len() >= 2);

  // Give every dynamic circuit a large non-power-of-two row count right above
  // 2^18 (`2^18 + 4_096`, which naively rounds up to `2^19`, wasting ~49%).
  let mut rows: Vec<usize> = backend
    .system
    .circuits
    .iter()
    .map(|c| {
      if c.preprocessed_height != 0 {
        c.preprocessed_height
      } else {
        (1 << 18) + 4_096
      }
    })
    .collect();
  let fixed_cost: u128 = rows
    .iter()
    .enumerate()
    .filter(|&(ci, _)| backend.system.circuits[ci].preprocessed_height != 0)
    .map(|(ci, &n)| cost(ci, n))
    .sum();
  let unsplit_dynamic: u128 =
    dynamic.iter().map(|&ci| cost(ci, rows[ci].next_power_of_two())).sum();
  // Limit forces multiple shards (half of the unsplit dynamic cost + fixed).
  let max_single_unsplit: u128 = dynamic
    .iter()
    .map(|&ci| cost(ci, rows[ci].next_power_of_two()))
    .max()
    .unwrap();
  let multi_limit = fixed_cost + (unsplit_dynamic / 2).max(max_single_unsplit);
  let packed = backend.packed_layout(&rows, &[], multi_limit, None).unwrap();
  backend.validate_layout(&rows, &packed).unwrap();
  assert_eq!(
    packed,
    backend.packed_layout(&rows, &[], multi_limit, None).unwrap()
  );
  let dyadic_dynamic: u128 = packed
    .shards
    .iter()
    .flat_map(|s| dynamic.iter().map(|&ci| cost(ci, s.circuits[ci].height)))
    .sum();
  // Dyadic slicing must eliminate >35% of the unsplit padded committed cells.
  assert!(
    dyadic_dynamic * 100 < unsplit_dynamic * 65,
    "expected >35% padded cell reduction: dyadic={dyadic_dynamic}, unsplit={unsplit_dynamic}"
  );

  // When a single shard can hold all unsplit circuits, stay on 1 shard.
  let single_limit = fixed_cost + unsplit_dynamic;
  let single = backend.packed_layout(&rows, &[], single_limit, None).unwrap();
  assert_eq!(single.shards.len(), 1);

  // Tiny non-power-of-two circuits stay unsplit even in multi-shard layouts.
  rows[dynamic[0]] = 5;
  let mixed = backend.packed_layout(&rows, &[], multi_limit, None).unwrap();
  let tiny_slices =
    mixed.shards.iter().filter(|s| s.circuits[dynamic[0]].rows > 0).count();
  assert_eq!(tiny_slices, 1, "tiny circuit should not be dyadically split");
}

#[test]
fn height_grouped_packing_keeps_short_shards_from_inheriting_tall_heights() {
  let (program, artifact) = grouped();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let backend = host_lookups(&plan);
  let mut dynamic: Vec<usize> = (0..backend.system.circuits.len())
    .filter(|&ci| backend.system.circuits[ci].preprocessed_height == 0)
    .collect();
  assert!(dynamic.len() >= 3);
  let cost = |ci: usize, height: usize| -> u128 {
    let c = &backend.system.circuits[ci];
    height as u128
      * (c.main_width + c.stage_2_width + 3 * c.quotient_degree()) as u128
  };
  dynamic.sort_by_key(|&ci| cost(ci, 1));
  let narrow = dynamic[0];
  let mid = dynamic[1];
  let wide = *dynamic.last().unwrap();
  let tall_h = 1usize << 18;
  let short_h = 1usize << 12;
  let mut rows: Vec<usize> =
    backend.system.circuits.iter().map(|c| c.preprocessed_height).collect();
  rows[narrow] = tall_h;
  rows[mid] = tall_h;
  rows[wide] = short_h;
  let fixed_cost: u128 = rows
    .iter()
    .enumerate()
    .filter(|&(ci, _)| backend.system.circuits[ci].preprocessed_height != 0)
    .map(|(ci, &n)| cost(ci, n))
    .sum();
  // Budget fits `narrow + mid` (both `tall_h`) in one shard and leaves `wide`
  // (`short_h`) on its own shard; height grouping keeps the short shard at
  // `short_h` rather than inheriting `tall_h`.
  let limit = fixed_cost + cost(narrow, tall_h) + cost(mid, tall_h);
  let packed = backend.packed_layout(&rows, &[], limit, None).unwrap();
  assert_eq!(packed.shards.len(), 2);
  let shard_max_dyn = |shard: &ShardLayout| -> usize {
    dynamic.iter().map(|&ci| shard.circuits[ci].height).max().unwrap_or(0)
  };
  let mut max_heights: Vec<usize> =
    packed.shards.iter().map(shard_max_dyn).collect();
  max_heights.sort_unstable();
  assert_eq!(
    max_heights,
    vec![short_h, tall_h],
    "tall circuits should group together so the short shard stays at {short_h}"
  );
}

#[test]
fn non_uniform_dyadic_slices_prove_and_verify_including_rom_memseg() {
  let (program, artifact) = grouped();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let backend = host_lookups(&plan);
  let record = program.execute("Grouped::run", vec![3]).unwrap();
  let rows = backend.record_rows(&record).unwrap();
  let intervals = backend.record_shape(&record).unwrap().memory_intervals;
  let mut shard0 = vec![CircuitSlice::default(); rows.len()];
  let mut shard1 = vec![CircuitSlice::default(); rows.len()];
  let mut split_any = false;
  for (ci, &n) in rows.iter().enumerate() {
    if backend.system.circuits[ci].preprocessed_height != 0 {
      shard0[ci] = CircuitSlice { first: 0, rows: n, height: n };
      shard1[ci] = CircuitSlice { first: 0, rows: n, height: n };
    } else if n >= 3 {
      // Split into two unequal dyadic heights (e.g. `4 + 1` or `2 + 1` or
      // `n/2 + (n - n/2)` with a strict power-of-two height asymmetry).
      let first_len =
        if n.is_power_of_two() { (n / 2).max(2) } else { 1usize << n.ilog2() };
      let first_len = if first_len == n { n - 1 } else { first_len };
      let second_len = n - first_len;
      shard0[ci] = CircuitSlice {
        first: 0,
        rows: first_len,
        height: first_len.next_power_of_two(),
      };
      shard1[ci] = CircuitSlice {
        first: first_len,
        rows: second_len,
        height: second_len.next_power_of_two(),
      };
      split_any = true;
    } else if n > 0 {
      shard0[ci] =
        CircuitSlice { first: 0, rows: n, height: n.next_power_of_two() };
    }
  }
  assert!(split_any, "fixture had no multi-row dynamic circuit to split");
  let layout = BatchLayout {
    version: 1,
    shards: vec![
      ShardLayout { circuits: shard0, fixed_counts: true },
      ShardLayout { circuits: shard1, fixed_counts: false },
    ],
    memory_intervals: intervals,
  };
  backend.validate_layout(&rows, &layout).unwrap();
  let proof = backend
    .prove_incremental(
      &record,
      "Grouped::run",
      &[3],
      &record.output,
      &layout,
      Retention::Regenerate,
    )
    .unwrap();
  backend.verify_batch("Grouped::run", &[3], &record.output, &proof).unwrap();
}

#[test]
fn dyadic_threshold_sweep_saves_shards_without_opening_bloat() {
  let (program, artifact) = grouped();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let backend = host_lookups(&plan);
  let width_of = |ci: usize| -> u128 {
    let c = &backend.system.circuits[ci];
    (c.main_width + c.stage_2_width + 3 * c.quotient_degree()) as u128
  };
  let mut dynamic: Vec<usize> = (0..backend.system.circuits.len())
    .filter(|&ci| backend.system.circuits[ci].preprocessed_height == 0)
    .collect();
  assert!(dynamic.len() >= 2);
  dynamic.sort_by_key(|&ci| width_of(ci));
  let (c0, c1) = (dynamic[0], *dynamic.last().unwrap());
  let (w0, w1) = (width_of(c0), width_of(c1));

  // Build `c0` with `2^19 + 4_096` rows and `c1` with two full power-of-two
  // chunks `2 * h1`, sizing `h1` so `cost_h1 in [5, 10) * cost0_unsplit`.
  // Then for both `room_tight` and `room_slack`, `saved0 / room` is guaranteed
  // in `(4.47%, 8.95%)`, strictly inside `(room / 25 = 4%, room / 10 = 10%)`.
  let p0 = 1usize << 19;
  let tail0 = 4_096usize;
  let rows0 = p0 + tail0;
  let cost0_unsplit = (p0 * 2) as u128 * w0;
  let cost0_part0 = p0 as u128 * w0;
  let saved0 = (p0 - tail0) as u128 * w0;
  let mut h1 = 1usize;
  while (h1 as u128) * w1 < 5 * cost0_unsplit {
    h1 <<= 1;
  }
  let cost_h1 = h1 as u128 * w1;
  let room_tight = cost_h1 + cost0_part0;
  let room_slack = cost_h1 + cost0_unsplit;
  assert!(saved0 > 2_000_000);
  assert!(saved0 > room_tight / 25 && saved0 < room_tight / 10);
  assert!(saved0 > room_slack / 25 && saved0 < room_slack / 10);
  assert!(room_slack < 2 * cost_h1);

  let mut rows: Vec<usize> =
    backend.system.circuits.iter().map(|c| c.preprocessed_height).collect();
  rows[c0] = rows0;
  rows[c1] = 2 * h1;
  let fixed_cost: u128 = rows
    .iter()
    .enumerate()
    .filter(|&(ci, _)| backend.system.circuits[ci].preprocessed_height != 0)
    .map(|(ci, &n)| n as u128 * width_of(ci))
    .sum();

  // Case 1 (shard-saving): unsplit `c0` cannot fit beside `h1` in either shard
  // (needs 3 shards), whereas splitting `c0` at `room / 25` packs `c0`'s two
  // pieces into the 2 shards holding `c1` (2 shards total).
  let tight =
    backend.packed_layout(&rows, &[], fixed_cost + room_tight, None).unwrap();
  backend.validate_layout(&rows, &tight).unwrap();
  assert_eq!(
    tight.shards.len(),
    2,
    "finer threshold should save a full shard (3 -> 2)"
  );
  let c0_tight_slices =
    tight.shards.iter().filter(|s| s.circuits[c0].rows > 0).count();
  assert_eq!(c0_tight_slices, 2);

  // Case 2 (zero-bloat rejection): widen `room` just enough for unsplit `c0`
  // to fit beside `h1` in shard 0 (`2` shards either way, while `saved0` is
  // still strictly in `(room / 25, room / 10)`). Splitting `c0` saves 0 shards
  // and adds 1 opening, so `layout_score` must keep `c0` unsplit (1 slice).
  let slack =
    backend.packed_layout(&rows, &[], fixed_cost + room_slack, None).unwrap();
  backend.validate_layout(&rows, &slack).unwrap();
  assert_eq!(slack.shards.len(), 2);
  let c0_slack_slices =
    slack.shards.iter().filter(|s| s.circuits[c0].rows > 0).count();
  assert_eq!(
    c0_slack_slices, 1,
    "threshold sweep must reject splits that save zero shards"
  );
}

#[test]
fn width_priced_packer_avoids_splitting_wide_circuit_tail_when_shards_tie() {
  let (program, artifact) = grouped();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let mut backend = host_lookups(&plan);
  let dynamic: Vec<usize> = (0..backend.system.circuits.len())
    .filter(|&ci| backend.system.circuits[ci].preprocessed_height == 0)
    .collect();
  assert!(dynamic.len() >= 2);
  let wide_ci = dynamic[0];
  let narrow_ci = dynamic[1];
  // Model a Blake3::compress-like wide circuit (~3,000 committed columns),
  // and give `narrow_ci` enough cells so `shard_floor >= 5` and
  // `max_parts >= 2` for `wide_ci`, ensuring Standard actually produces a
  // 5-piece candidate that width-priced scoring rejects in favor of the
  // 4-piece unsplit tail.
  backend.system.circuits[wide_ci].main_width = 2_400;
  backend.system.circuits[wide_ci].stage_2_width = 681;
  backend.system.circuits[narrow_ci].main_width = 400;
  let width_of = |ci: usize| -> u128 {
    let c = &backend.system.circuits[ci];
    (c.main_width + c.stage_2_width + 3 * c.quotient_degree()) as u128
  };
  let wide_w = width_of(wide_ci);
  assert!(wide_w >= 3_000);
  // 3 full 2^18 chunks + 80,568-row trailing piece (whose naive dyadic split
  // `[65_536, 15_032]` saves 49,152 rows = ~152M cells > room/10 = 150M,
  // yet adds a ~3,093-column re-opening without reducing shard count).
  let mut rows: Vec<usize> =
    backend.system.circuits.iter().map(|c| c.preprocessed_height).collect();
  rows[wide_ci] = 3 * (1 << 18) + 80_568;
  rows[narrow_ci] = 1 << 23;
  let fixed_cost: u128 = rows
    .iter()
    .enumerate()
    .filter(|&(ci, _)| backend.system.circuits[ci].preprocessed_height != 0)
    .map(|(ci, &n)| n as u128 * width_of(ci))
    .sum();
  let room = 1_500_000_000u128;
  let packed =
    backend.packed_layout(&rows, &[], fixed_cost + room, None).unwrap();
  backend.validate_layout(&rows, &packed).unwrap();
  let wide_pieces =
    packed.shards.iter().filter(|s| s.circuits[wide_ci].rows > 0).count();
  assert_eq!(
    wide_pieces, 4,
    "wide circuit tail must stay unsplit (4 pieces, not 5) when splitting saves zero shards"
  );
}

#[test]
fn select_retained_shards_picks_peak_optimal_round2_order() {
  use super::super::streaming::select_retained_shards;
  // Shard 0: full shard (s1=38, extra=30, peak=68).
  // Shard 1: small tail shard (s1=8, extra=14, peak=22).
  // Shard 2: full shard (s1=38, extra=30, peak=68).
  // Under a 70-unit VRAM limit: retaining [0, 1] fits with peak 68 when
  // proving shard 1 first (held=46+14=60, then held=38+30=68), whereas
  // proving shard 0 first would peak at 76 and adding shard 2 exceeds 70.
  let s1 = [38u128, 8, 38];
  let extra = [30u128, 14, 30];
  let (mask, order) = select_retained_shards(&s1, &extra, 70);
  assert_eq!(mask, vec![true, true, false]);
  assert_eq!(order, vec![1, 0]);

  // Under a generous limit, all shards are retained in ascending extra_peak.
  let (all_mask, all_order) = select_retained_shards(&s1, &extra, 200);
  assert_eq!(all_mask, vec![true, true, true]);
  assert_eq!(all_order, vec![1, 0, 2]);
}

#[test]
fn partial_and_full_stage1_retention_and_unverified_produce_bit_exact_proofs() {
  use super::super::batch::StreamSchedule;
  let (program, artifact) = grouped();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let backend = host_lookups(&plan);
  let record = program.execute("Grouped::run", vec![3]).unwrap();
  let layout = backend.uniform_layout(&record, 1).unwrap();
  let shards = layout.shards.len();
  assert!(shards >= 3, "fixture needs >= 3 shards for partial retention test");
  let prepared =
    backend.prepare_incremental(&record, Some(("Grouped::run", &[3]))).unwrap();

  let run_with = |mask: Vec<bool>, order: Vec<usize>, pipelined: bool| {
    let feed = pipelined.then(|| ShardFeed::new(2).unwrap());
    let schedule = StreamSchedule {
      retained: Some(&mask),
      round2_order: Some(&order),
      verify: true,
      ..Default::default()
    };
    backend
      .prove_streamed_scheduled_with(
        "Grouped::run",
        &[3],
        &record.output,
        StreamPlan {
          shards,
          memory_intervals: layout.memory_intervals.clone(),
          retention: Retention::Regenerate,
        },
        schedule,
        feed.as_ref(),
        |_round, shard| {
          backend.incremental_witness(&prepared, &layout.shards[shard])
        },
      )
      .unwrap()
  };

  let mut only_zero = vec![false; shards];
  only_zero[0] = true;
  let baseline = run_with(only_zero, vec![0], false);
  assert_eq!(baseline.phases.shards_total, shards);
  assert_eq!(baseline.phases.shards_retained, 1);
  assert_eq!(baseline.phases.shards_regenerated, shards - 1);
  let expected_bytes = baseline.proof.to_bytes().unwrap();

  for pipelined in [false, true] {
    let none = run_with(vec![false; shards], vec![], pipelined);
    assert_eq!(none.phases.shards_total, shards);
    assert_eq!(none.phases.shards_retained, 0);
    assert_eq!(none.phases.shards_regenerated, shards);
    assert_eq!(none.proof.to_bytes().unwrap(), expected_bytes);
  }

  let mut partial = vec![false; shards];
  partial[0] = true;
  partial[shards - 1] = true;
  for pipelined in [false, true] {
    let partial_run = run_with(partial.clone(), vec![shards - 1, 0], pipelined);
    assert_eq!(partial_run.phases.shards_retained, 2);
    assert_eq!(partial_run.phases.shards_regenerated, shards - 2);
    assert_eq!(partial_run.proof.to_bytes().unwrap(), expected_bytes);
  }

  let all = vec![true; shards];
  let rev_order: Vec<usize> = (0..shards).rev().collect();
  let full_run = run_with(all, rev_order, true);
  assert_eq!(full_run.phases.shards_retained, shards);
  assert_eq!(full_run.phases.shards_regenerated, 0);
  assert_eq!(full_run.proof.to_bytes().unwrap(), expected_bytes);

  // `prove_prepared_unverified` must skip inline verify (`verify_seconds == 0`)
  // and emit a bit-identical proof that passes `verify_batch`.
  let output = record.output.clone();
  let host_prepared =
    backend.prepare_host(record, "Grouped::run", &[3]).unwrap();
  let unverified = backend
    .prove_prepared_unverified(
      &host_prepared,
      &output,
      &layout,
      Retention::Regenerate,
      None,
    )
    .unwrap();
  assert_eq!(unverified.verify_seconds, 0.0);
  assert_eq!(unverified.phases.verify_seconds, 0.0);
  assert_eq!(unverified.proof.to_bytes().unwrap(), expected_bytes);
  backend
    .verify_batch("Grouped::run", &[3], &output, &unverified.proof)
    .unwrap();
}

#[test]
fn select_retained_shards_with_r1_admits_tail_and_blocks_r1_overflow() {
  use super::super::streaming::select_retained_shards_with_r1;
  // Shard 0: full 2.0B shard (s1=44, s1_commit=52, extra=38 -> solo peak 82 > limit 80).
  // Shard 1: full 2.0B shard (s1=44, s1_commit=52, extra=38).
  // Shard 2: small 0.25x tail shard (s1=10, s1_commit=14, extra=12 -> peak 22).
  // Under vram_limit=80:
  // - Retaining [0, 2] fits R1 (10 + 52 = 62 <= 80) and R2 while both coexist
  //   (shard 2 proved first: 44 + 10 + 12 = 66 <= 80; then shard 0 runs solo).
  // - Retaining shard 1 would overflow R1 (44 + 52 = 96 > 80) and is rejected.
  let s1 = [44u128, 44, 10];
  let s1_commit = [52u128, 52, 14];
  let extra = [38u128, 38, 12];
  let (mask, order) =
    select_retained_shards_with_r1(&s1, &s1_commit, &extra, 80);
  assert_eq!(mask, vec![true, false, true]);
  assert_eq!(order, vec![2, 0]);
}

#[test]
fn plan_1x_retention_targets_prioritizes_host_then_earliest_full() {
  use super::super::batch::{
    Retain1xMode, ShardVramProfile, plan_1x_retention_targets,
  };
  let full_shard = ShardVramProfile {
    s1_resident_bytes: 40,
    s1_commit_bytes: 50,
    prove_extra_bytes: 28,
    host_1x_bytes: 3,
    full_1x_bytes: 10,
    pin_record_bytes: 0,
  };
  // Shard 3 has a tighter proving peak (s1=40, extra=36 -> total 76), so only
  // shard 1 (consumed before shard 3 runs) can upgrade to full-1x, while
  // shards 2..=4 keep host-1x.
  let mut vram = vec![full_shard; 5];
  vram[3].prove_extra_bytes = 36;
  let retained = [true, false, false, false, false];
  let r2_retained = [0];
  let r2_unretained = [1, 2, 3, 4];
  // idle_free=100, reserve=10 -> avail at r2_ret[0]=22, at r2_unret[1..2]=22,
  // at r2_unret[3]=14, at r1[0..4]=40.
  let targets = plan_1x_retention_targets(
    5,
    &retained,
    &r2_retained,
    &r2_unretained,
    Some(&vram),
    Retain1xMode::Auto,
    100,
    10,
  );
  assert_eq!(targets[0], (false, false));
  // Pass 1 reserves host (3 each) for shards 1..=4 (total 12 <= 14).
  // Pass 2 upgrades shard 1 (+7, total at shard 0/r1 = 19 <= 22; shard 1 is
  // freed before shard 3 runs, so shard 3's budget of 14 is untouched!).
  // Shard 2 (+7 -> 26 > 22) does not upgrade.
  assert_eq!(targets[1], (true, true));
  assert_eq!(targets[2], (false, true));
  assert_eq!(targets[3], (false, true));
  assert_eq!(targets[4], (false, true));

  let off = plan_1x_retention_targets(
    5,
    &retained,
    &r2_retained,
    &r2_unretained,
    Some(&vram),
    Retain1xMode::Off,
    100,
    10,
  );
  assert!(off.iter().all(|&t| t == (false, false)));
}

#[test]
fn host_trace_cache_enforces_budget_and_roundtrips() {
  use super::super::batch::HostTraceCache;

  let m1 = RowMajorMatrix::new(vec![Val::from_u64(7); 16], 4); // 128 bytes
  let m2 = RowMajorMatrix::new(vec![Val::from_u64(9); 16], 4); // 128 bytes
  let cache = HostTraceCache::new(3, 200);
  assert!(cache.insert(1, vec![Some(m1.clone()), None]));
  // Second 128-byte shard exceeds 200-byte budget and is rejected cleanly.
  assert!(!cache.insert(2, vec![Some(m2.clone()), None]));
  let recovered = cache.take(1).expect("cached shard 1");
  assert_eq!(recovered[0].as_ref().unwrap(), &m1);
  assert!(recovered[1].is_none());
  // Taking shard 1 frees its budget so shard 2 now fits.
  assert!(cache.insert(2, vec![Some(m2.clone()), None]));
  assert_eq!(cache.take(2).unwrap()[0].as_ref().unwrap(), &m2);
  assert!(cache.take(2).is_none());

  let disabled = HostTraceCache::new(2, 0);
  assert!(!disabled.insert(0, vec![Some(m1)]));
  assert!(disabled.take(0).is_none());
}

/// `backend`'s system and key without stage-1 pinning: the same circuits and
/// fixed tables under the unpinned configuration of its parameters.
fn unpinned<'p, 'a>(
  backend: &Backend<'p, 'a, PrimeField>,
) -> Backend<'p, 'a, PrimeField> {
  let mut prover = backend.to_prover_on_device(None).unwrap();
  let System {
    circuits,
    preprocessed_commit,
    preprocessed_indices,
    vk_digest,
    vk_digest_64,
    ..
  } = prover.system;
  prover.system = System {
    config: prover.parameters.config(None, false),
    circuits,
    preprocessed_commit,
    preprocessed_indices,
    vk_digest,
    vk_digest_64,
  };
  prover
}

#[test]
fn pinned_batches_bind_their_values_at_z0() {
  use multi_stark::p3_field::PrimeCharacteristicRing as _;
  let (program, artifact) = grouped();
  let plan = TracePlan::new(&program, artifact).unwrap();
  let backend = host_lookups(&plan);
  assert!(backend.system.config.stage_1_pinning());
  assert!(backend.row_budget().is_some());
  let record = program.execute("Grouped::run", vec![3]).unwrap();
  let output = record.output.clone();
  let layout = backend.uniform_layout(&record, 1).unwrap();
  assert!(layout.shards.len() > 1);
  let prove = |backend: &Backend<'_, '_, PrimeField>, layout: &BatchLayout| {
    backend.prove_incremental(
      &record,
      "Grouped::run",
      &[3],
      &output,
      layout,
      Retention::Retain,
    )
  };
  let proof = prove(&backend, &layout).unwrap();
  assert_eq!(proof.pinned.len(), proof.proofs.len());
  let bytes = proof.to_bytes().unwrap();
  let proof = BatchProof::from_bytes(&bytes).unwrap();
  assert_eq!(proof.to_bytes().unwrap(), bytes);
  backend.verify_batch("Grouped::run", &[3], &output, &proof).unwrap();

  let key_bytes = backend.verifying_key_bytes().unwrap();
  let key = VerifyingKey::from_bytes_below_floor(&key_bytes).unwrap();
  assert!(key.system().config.stage_1_pinning());
  assert_eq!(key.system().config.batch_row_budget(), backend.row_budget());
  let claims = [backend.claim("Grouped::run", &[3], &output).unwrap()];
  key.verify(&claims, &proof).unwrap();

  let wrap =
    Backend::for_one_shard_batch_on_device(&plan, Parameters::DEFAULT, None)
      .unwrap();
  let wrap_key =
    VerifyingKey::from_bytes(&wrap.verifying_key_bytes().unwrap()).unwrap();
  assert!(wrap_key.system().config.stage_1_pinning());
  assert!(wrap.row_budget().is_some());
  assert_eq!(wrap_key.system().config.batch_row_budget(), wrap.row_budget());

  let mut changed = proof.clone();
  changed.pinned[1][0][0] += ExtVal3::ONE;
  assert!(
    backend.verify_batch("Grouped::run", &[3], &output, &changed).is_err()
  );
  assert!(key.verify(&claims, &changed).is_err());

  let mut stripped = proof.clone();
  stripped.pinned.clear();
  assert!(
    backend.verify_batch("Grouped::run", &[3], &output, &stripped).is_err()
  );
  assert!(key.verify(&claims, &stripped).is_err());

  // The flag follows the seven parameters after the version header and the
  // key digest; a key with it cleared seeds another transcript and expects
  // no values at `z₀`.
  let mut cleared = key_bytes.clone();
  let flag = 38 + 2 * 7;
  assert_eq!(cleared[flag..flag + 2], [1, 0]);
  cleared[flag] = 0;
  let error = VerifyingKey::from_bytes_below_floor(&cleared).unwrap_err();
  assert!(error.contains("stage-1 pinning flag"), "{error}");

  // Compare the underlying unpinned protocol with the pinned verifier.
  let plain = unpinned(&backend);
  assert_eq!(plain.verifying_key_bytes().unwrap(), cleared);
  let verify_plain =
    |proof| plain.verify_batch("Grouped::run", &[3], &output, proof);
  assert!(verify_plain(&proof).is_err());
  assert!(verify_plain(&stripped).is_err());
  let one = backend.uniform_layout(&record, 1 << 20).unwrap();
  assert_eq!(one.shards.len(), 1);
  let single = prove(&plain, &one).unwrap();
  assert!(single.pinned.is_empty());
  verify_plain(&single).unwrap();
  assert!(key.verify(&claims, &single).is_err());
  let error = prove(&plain, &layout).err().unwrap();
  assert!(error.contains("without stage-1 pinning"), "{error}");
}

#[test]
fn stage1_retention_subtracts_pinned_non_sharded_device_record_vram() {
  use super::super::streaming::{
    select_retained_shards_with_r1, stage1_retention_vram_limit,
  };
  let gib = 1u128 << 30;
  // 96 GiB device with 8 GiB reserve -> 88 GiB budget; 74% is ~65.12 GiB.
  let budget = (88u64) << 30;
  let fixed_vram = gib;
  let pinned_record = 28 * gib;

  // Without subtracting the pinned non-sharded DeviceRecord, ~64 GiB of
  // retention budget would appear available and retain multiple shards on top
  // of the 28 GiB pinned record, overflowing 96 GiB in Round 1.
  let unadjusted = stage1_retention_vram_limit(budget, fixed_vram, 0);
  let adjusted = stage1_retention_vram_limit(budget, fixed_vram, pinned_record);
  assert_eq!(unadjusted - adjusted, pinned_record);
  assert!(adjusted < 37 * gib);

  // Shards with s1=20 GiB, s1_commit=24 GiB, extra=18 GiB:
  // Unadjusted (~64 GiB) retains shards 1 and 2 on top of shard 0 -> R1 peak
  // 28 (pinned) + 40 (retained) + 24 (commit) = 92 GiB!
  // Adjusted (~36 GiB) rejects retaining extra shards so only shard 0 stays.
  let s1 = [20 * gib, 20 * gib, 20 * gib];
  let s1_commit = [24 * gib, 24 * gib, 24 * gib];
  let extra = [18 * gib, 18 * gib, 18 * gib];
  let (unadj_mask, _) =
    select_retained_shards_with_r1(&s1, &s1_commit, &extra, unadjusted);
  assert!(
    unadj_mask.iter().filter(|&&r| r).count() > 1,
    "sanity check: unadjusted budget retains multiple shards"
  );
  let (adj_mask, adj_order) =
    select_retained_shards_with_r1(&s1, &s1_commit, &extra, adjusted);
  assert_eq!(adj_mask, vec![true, false, false]);
  assert_eq!(adj_order, vec![0]);

  // Saturates cleanly to 0 if pinned record + fixed exceeds 74% of budget.
  assert_eq!(stage1_retention_vram_limit(budget, fixed_vram, 80 * gib), 0);
}

#[test]
fn stage1_retention_drops_shard_zero_when_batch_pins_record_overflows() {
  use super::super::streaming::{
    select_retained_shards_with_pinning, stage1_pinning_vram_limits,
    stage1_retention_vram_limit,
  };
  let gib = 1u128 << 30;
  // 96 GiB GPU with 8 GiB reserve -> 88 GiB budget; fixed = 1 GiB.
  let budget = (88u64) << 30;
  let fixed_vram = gib;
  let vram_limit = stage1_retention_vram_limit(budget, fixed_vram, 0);
  let pin_limits = stage1_pinning_vram_limits(budget, fixed_vram);

  // Large sharded claim: shard 0 Stage-1 LDEs ~44 GiB, tail shard record
  // ~36 GiB. Co-residency during `batch_pins` is 44 + 36 + 2 = 82 GiB, above
  // solo_pin_limit (~67.6 GiB), so shard 0 is dropped before `batch_pins`.
  let s1 = [44 * gib, 44 * gib, 44 * gib];
  let s1_commit = [52 * gib, 52 * gib, 52 * gib];
  let extra = [36 * gib, 36 * gib, 36 * gib];
  let big_pin_rec = [18 * gib, 22 * gib, 36 * gib];
  let (mask, order) = select_retained_shards_with_pinning(
    &s1,
    &s1_commit,
    &extra,
    &big_pin_rec,
    vram_limit,
    Some(pin_limits),
  );
  assert_eq!(mask, vec![false, false, false]);
  assert!(order.is_empty());

  // Medium claim / aggregation join: shard 0 ~40 GiB + max unretained record
  // 20 GiB + 2 GiB overhead = 62 GiB <= solo_pin_limit (~67.6 GiB), so shard 0
  // remains retained.
  let small_pin_rec = [18 * gib, 20 * gib, 20 * gib];
  let (mask_keep, order_keep) = select_retained_shards_with_pinning(
    &[40 * gib, 40 * gib, 40 * gib],
    &s1_commit,
    &extra,
    &small_pin_rec,
    vram_limit,
    Some(pin_limits),
  );
  assert_eq!(mask_keep, vec![true, false, false]);
  assert_eq!(order_keep, vec![0]);

  // Tiny multi-shard proof where every shard fits in VRAM: retaining all shards
  // eliminates unretained `witness_pins`, so all shards stay retained even if
  // `pin_record_bytes` is large.
  let tiny_s1 = [8 * gib, 8 * gib];
  let tiny_commit = [12 * gib, 12 * gib];
  let tiny_extra = [10 * gib, 10 * gib];
  let (all_mask, all_order) = select_retained_shards_with_pinning(
    &tiny_s1,
    &tiny_commit,
    &tiny_extra,
    &[64 * gib, 64 * gib],
    vram_limit,
    Some(pin_limits),
  );
  assert_eq!(all_mask, vec![true, true]);
  assert_eq!(all_order, vec![0, 1]);
}

#[test]
fn plan_1x_retention_targets_respects_batch_pins_record_budget() {
  use super::super::batch::{
    Retain1xMode, ShardVramProfile, plan_1x_retention_targets,
  };
  let gib = 1u128 << 30;
  let shard = ShardVramProfile {
    s1_resident_bytes: 36 * gib,
    s1_commit_bytes: 44 * gib,
    prove_extra_bytes: 24 * gib,
    host_1x_bytes: 4 * gib,
    full_1x_bytes: 12 * gib,
    pin_record_bytes: 34 * gib,
  };
  let vram = vec![shard; 3];
  // idle_free = 90 GiB, reserve = 10 GiB:
  // Without batch_pins accounting, r1/r2 avail would be >= 20 GiB and retain
  // host-1x for shards 1 and 2. With batch_pins accounting:
  // held_ret (36) + max_unret_pin_rec (34) + 2 + reserve (10) = 82 GiB -> only
  // 8 GiB pin_avail, admitting host-1x (4 GiB each) for both but blocking
  // full-1x upgrade (+8 GiB -> 16 GiB > 8 GiB).
  let targets = plan_1x_retention_targets(
    3,
    &[true, false, false],
    &[0],
    &[1, 2],
    Some(&vram),
    Retain1xMode::Auto,
    90 * gib,
    10 * gib,
  );
  assert_eq!(targets[0], (false, false));
  assert_eq!(targets[1], (false, true));
  assert_eq!(targets[2], (false, true));
}

#[test]
fn cuda_memory_budget_deducts_default_reserve_and_honors_override() {
  use super::super::planning::{
    DEFAULT_CUDA_MEMORY_RESERVE_BYTES, cuda_memory_budget_from_total,
  };
  let gib = 1u64 << 30;
  // 96 GiB GPU deducts the full 8 GiB default reserve.
  assert_eq!(
    cuda_memory_budget_from_total(96 * gib, None),
    96 * gib - DEFAULT_CUDA_MEMORY_RESERVE_BYTES
  );
  // Smaller 24 GiB GPU caps default reserve at total / 8 (3 GiB).
  assert_eq!(cuda_memory_budget_from_total(24 * gib, None), 21 * gib);
  // Explicit overrides (including 0) take precedence cleanly.
  assert_eq!(cuda_memory_budget_from_total(96 * gib, Some(0)), 96 * gib);
  assert_eq!(cuda_memory_budget_from_total(96 * gib, Some(10 * gib)), 86 * gib);
  assert_eq!(cuda_memory_budget_from_total(16 * gib, Some(32 * gib)), 0);
}

#[test]
fn host_trace_cache_default_respects_workspace_budget() {
  use super::super::batch::default_host_trace_cache_bytes;
  let gib = 1u64 << 30;
  // 24 GiB lane workspace caps HostTraceCache to 25% = 6 GiB (not 24 GiB).
  assert_eq!(
    default_host_trace_cache_bytes(Some(24 * gib)),
    usize::try_from(6 * gib).unwrap()
  );
  // Tight 8 GiB workspace scales down further to 2 GiB.
  assert_eq!(
    default_host_trace_cache_bytes(Some(8 * gib)),
    usize::try_from(2 * gib).unwrap()
  );
  // Very large workspace still respects the 24 GiB global ceiling.
  assert_eq!(
    default_host_trace_cache_bytes(Some(200 * gib)),
    usize::try_from(24 * gib).unwrap()
  );
}

#[test]
fn stage1_tree_budget_enforces_total_batch_cap_across_many_shards() {
  use super::super::batch::{Stage1TreeBudget, estimated_stage1_tree_bytes};
  let mib = 1usize << 20;
  let gib = 1usize << 30;
  let per_shard_cap = 512 * mib;
  // A 2^21-row shard with log_blowup=2 has 2^23 LDE leaves -> ~512 MiB tree.
  let shard_bytes = estimated_stage1_tree_bytes(1 << 21, 2, 0, per_shard_cap);
  assert_eq!(shard_bytes, (2 * (1 << 23) - 1) * 32);
  assert!(shard_bytes <= per_shard_cap);

  // Explicit fixed cap (4 GiB) admits at most 8 shards across 121 shards.
  let total_cap = 4 * gib;
  let mut budget = Stage1TreeBudget::fixed(total_cap, per_shard_cap, 2, 0);
  let mut admitted = 0usize;
  let mut total_reserved = 0usize;
  for _ in 0..121 {
    if let Some(bytes) = budget.try_reserve(1 << 21, Some(50 * gib)) {
      admitted += 1;
      total_reserved += bytes;
    }
  }
  assert_eq!(admitted, 8);
  assert_eq!(budget.reserved_bytes(), total_reserved);
  assert!(total_reserved <= total_cap);
  assert!(total_cap - budget.reserved_bytes() < shard_bytes);

  // Refunding a declined extraction restores capacity for a subsequent shard.
  let used_before = budget.reserved_bytes();
  budget.refund(shard_bytes);
  assert_eq!(budget.reserved_bytes(), used_before - shard_bytes);
  assert_eq!(budget.try_reserve(1 << 21, Some(50 * gib)), Some(shard_bytes));
}

#[test]
fn stage1_tree_budget_adapts_to_live_rss_headroom_and_throttles_under_pressure()
{
  use super::super::batch::{
    Stage1TreeBudget, default_stage1_tree_floor_cap_bytes,
    default_stage1_tree_max_cap_bytes,
  };
  let mib = 1usize << 20;
  let gib = 1usize << 30;
  let per_shard_cap = 512 * mib;

  // 180 GiB host limit + 24 GiB workspace -> 4 GiB floor, 24 GiB adaptive cap.
  let floor_180 =
    default_stage1_tree_floor_cap_bytes(Some(24u64 << 30), Some(180u64 << 30));
  let max_180 =
    default_stage1_tree_max_cap_bytes(Some(24u64 << 30), Some(180u64 << 30));
  assert_eq!(floor_180, 4 * gib);
  assert_eq!(max_180, 24 * gib);

  // Smaller 32 GiB host limit + 8 GiB workspace -> 2 GiB floor, 8 GiB cap.
  assert_eq!(
    default_stage1_tree_floor_cap_bytes(Some(8u64 << 30), Some(32u64 << 30)),
    2 * gib
  );
  assert_eq!(
    default_stage1_tree_max_cap_bytes(Some(8u64 << 30), Some(32u64 << 30)),
    8 * gib
  );

  // Roomy headroom (claim-5 shape: 33 unretained shards starting at 65 GiB RSS
  // under --max-ram 180): retains all 33/33 trees (~16.5 GiB, > 4 GiB floor).
  let mut roomy = Stage1TreeBudget::adaptive(
    floor_180,
    max_180,
    Some(180 * gib),
    per_shard_cap,
    2,
    0,
  );
  let mut rss = 65 * gib;
  let mut roomy_admitted = 0usize;
  for _ in 0..33 {
    if let Some(bytes) = roomy.try_reserve(1 << 21, Some(rss)) {
      roomy_admitted += 1;
      rss += bytes;
    }
  }
  assert_eq!(roomy_admitted, 33);
  assert!(roomy.reserved_bytes() > floor_180);
  assert!(roomy.reserved_bytes() <= max_180);

  // 121-shard claim-8 shape under low RSS still stops at the 24 GiB adaptive
  // ceiling (48 shards) rather than ballooning to 60.5 GiB.
  let mut many = Stage1TreeBudget::adaptive(
    floor_180,
    max_180,
    Some(180 * gib),
    per_shard_cap,
    2,
    0,
  );
  let mut many_rss = 85 * gib;
  let mut many_admitted = 0usize;
  for _ in 0..121 {
    if let Some(bytes) = many.try_reserve(1 << 21, Some(many_rss)) {
      many_admitted += 1;
      many_rss += bytes;
    }
  }
  assert_eq!(many_admitted, 48);
  assert!(many.reserved_bytes() <= max_180);

  // Rising live RSS (concurrent CPU execution pushing RSS from 115 GiB past
  // the 135 GiB soft ceiling) stops admitting beyond the 4 GiB floor.
  let mut concurrent = Stage1TreeBudget::adaptive(
    floor_180,
    max_180,
    Some(180 * gib),
    per_shard_cap,
    2,
    0,
  );
  let mut conc_rss = 115 * gib;
  let mut conc_admitted = 0usize;
  for _ in 0..40 {
    // Simulate +1 GiB/shard concurrent execution growth on top of each tree.
    conc_rss += gib;
    if let Some(bytes) = concurrent.try_reserve(1 << 21, Some(conc_rss)) {
      conc_admitted += 1;
      conc_rss += bytes;
    }
  }
  assert!(conc_admitted > 8 && conc_admitted < 20, "got {conc_admitted}");

  // Moderate pressure (starting at 140 GiB, between 135 GiB soft ceiling and
  // 164 GiB hard ceiling): throttles to the 4 GiB floor (8 shards).
  let mut pressured = Stage1TreeBudget::adaptive(
    floor_180,
    max_180,
    Some(180 * gib),
    per_shard_cap,
    2,
    0,
  );
  let mut press_rss = 140 * gib;
  let mut press_admitted = 0usize;
  for _ in 0..33 {
    if let Some(bytes) = pressured.try_reserve(1 << 21, Some(press_rss)) {
      press_admitted += 1;
      press_rss += bytes;
    }
  }
  assert_eq!(press_admitted, 8);
  assert!(pressured.reserved_bytes() <= floor_180);

  // Critical pressure (above 164 GiB hard ceiling): retains zero trees.
  let mut critical = Stage1TreeBudget::adaptive(
    floor_180,
    max_180,
    Some(180 * gib),
    per_shard_cap,
    2,
    0,
  );
  assert_eq!(critical.try_reserve(1 << 21, Some(165 * gib)), None);

  // Without OS RSS data (`None`), falls back conservatively to the 4 GiB floor.
  let mut no_rss = Stage1TreeBudget::adaptive(
    floor_180,
    max_180,
    Some(180 * gib),
    per_shard_cap,
    2,
    0,
  );
  let mut no_rss_admitted = 0usize;
  for _ in 0..33 {
    if no_rss.try_reserve(1 << 21, None).is_some() {
      no_rss_admitted += 1;
    }
  }
  assert_eq!(no_rss_admitted, 8);
}

#[test]
fn compiled_write_rows_permits_scales_with_free_vram() {
  use super::super::planning::{
    COMPILED_WRITE_ROWS_MAX_CONCURRENCY, compiled_write_rows_permits,
  };
  let mib = 1u64 << 20;
  let gib = 1u64 << 30;
  let tile = 64usize << 20;

  assert_eq!(
    compiled_write_rows_permits(Some(8 * gib), tile),
    COMPILED_WRITE_ROWS_MAX_CONCURRENCY
  );
  assert_eq!(compiled_write_rows_permits(Some(gib), tile), 4);
  assert_eq!(compiled_write_rows_permits(Some(768 * mib), tile), 3);
  assert_eq!(compiled_write_rows_permits(Some(512 * mib), tile), 2);
  assert_eq!(compiled_write_rows_permits(Some(256 * mib), tile), 1);
  assert_eq!(compiled_write_rows_permits(Some(0), tile), 1);
  assert_eq!(
    compiled_write_rows_permits(None, tile),
    COMPILED_WRITE_ROWS_MAX_CONCURRENCY
  );
}

#[test]
fn write_rows_gate_bounds_concurrency_and_serializes_interpreter_path() {
  use super::super::planning::WriteRowsGate;
  use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
  };
  use std::time::Duration;

  let gate = Arc::new(WriteRowsGate::new());
  let in_flight = Arc::new(AtomicUsize::new(0));
  let peak_compiled = Arc::new(AtomicUsize::new(0));
  let exclusive_overlap = Arc::new(AtomicUsize::new(0));

  // Spawn 6 compiled-path workers (limit = 4) + 2 interpreter-path workers
  // (limit = 1). Compiled workers must overlap up to 4 without exceeding 4,
  // and interpreter workers must observe zero overlap while holding the gate.
  std::thread::scope(|s| {
    for i in 0..8 {
      let gate = Arc::clone(&gate);
      let in_flight = Arc::clone(&in_flight);
      let peak_compiled = Arc::clone(&peak_compiled);
      let exclusive_overlap = Arc::clone(&exclusive_overlap);
      s.spawn(move || {
        let is_interpreter = i >= 6;
        let limit = if is_interpreter { 1 } else { 4 };
        for _ in 0..4 {
          let _permit = gate.acquire(limit);
          let cur = in_flight.fetch_add(1, Ordering::SeqCst) + 1;
          if is_interpreter {
            if cur != 1 {
              exclusive_overlap.fetch_add(1, Ordering::SeqCst);
            }
          } else {
            peak_compiled.fetch_max(cur, Ordering::SeqCst);
            assert!(cur <= 4, "compiled concurrency exceeded 4: {cur}");
          }
          std::thread::sleep(Duration::from_millis(5));
          in_flight.fetch_sub(1, Ordering::SeqCst);
        }
      });
    }
  });

  assert_eq!(in_flight.load(Ordering::SeqCst), 0);
  assert_eq!(exclusive_overlap.load(Ordering::SeqCst), 0);
  assert!(
    (2..=4).contains(&peak_compiled.load(Ordering::SeqCst)),
    "expected compiled concurrency in 2..=4, got {}",
    peak_compiled.load(Ordering::SeqCst)
  );
}

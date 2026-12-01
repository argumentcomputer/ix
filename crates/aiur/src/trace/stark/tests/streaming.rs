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
      // supplied again when regenerated, once to evaluate them at `z₀` and
      // once to prove them.
      let supplies = if matches!(retention, Retention::Retain) {
        shards
      } else {
        3 * shards - 2
      };
      assert_eq!(backend.supply_order(shards, retention).len(), supplies);
      assert_eq!(report.pipelined, supplies > 1);
      assert_eq!(pipelined, serial, "cap {rows}, {retention:?}");
      assert_eq!(report.shards.len(), supplies);
      assert_eq!(report.rounds.len(), if supplies > shards { 3 } else { 1 });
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
  let three_way =
    dyadic_split((1 << 20) + (1 << 18) + 10_000, 500, 3).unwrap();
  assert_eq!(three_way, vec![1 << 20, 1 << 18, 10_000]);
  // Lookahead 3-way split: 2^20 + 2^19 + 10_000 (~75.5% of 2^21) -> [2^20, 2^19, 10_000].
  let lookahead =
    dyadic_split((1 << 20) + (1 << 19) + 10_000, 500, 3).unwrap();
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
  let paired = packed
    .shards
    .iter()
    .any(|s| s.circuits[a].height == (1 << 12) && s.circuits[b].height == (1 << 12));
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
  let multi_limit =
    fixed_cost + (unsplit_dynamic / 2).max(max_single_unsplit);
  let packed = backend.packed_layout(&rows, &[], multi_limit, None).unwrap();
  backend.validate_layout(&rows, &packed).unwrap();
  assert_eq!(packed, backend.packed_layout(&rows, &[], multi_limit, None).unwrap());
  let dyadic_dynamic: u128 = packed
    .shards
    .iter()
    .flat_map(|s| {
      dynamic.iter().map(|&ci| cost(ci, s.circuits[ci].height))
    })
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
  let tiny_slices = mixed
    .shards
    .iter()
    .filter(|s| s.circuits[dynamic[0]].rows > 0)
    .count();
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
  let mut rows: Vec<usize> = backend
    .system
    .circuits
    .iter()
    .map(|c| c.preprocessed_height)
    .collect();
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
    dynamic
      .iter()
      .map(|&ci| shard.circuits[ci].height)
      .max()
      .unwrap_or(0)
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
      let first_len = if n.is_power_of_two() {
        (n / 2).max(2)
      } else {
        1usize << n.ilog2()
      };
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
  backend
    .verify_batch("Grouped::run", &[3], &record.output, &proof)
    .unwrap();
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
    ..
  } = prover.system;
  prover.system = System {
    config: prover.parameters.config(None, false),
    circuits,
    preprocessed_commit,
    preprocessed_indices,
    vk_digest,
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

  let mut changed = proof.clone();
  changed.pinned[1][0][0] += ExtVal3::ONE;
  assert!(backend.verify_batch("Grouped::run", &[3], &output, &changed).is_err());
  assert!(key.verify(&claims, &changed).is_err());

  let mut stripped = proof.clone();
  stripped.pinned.clear();
  assert!(backend.verify_batch("Grouped::run", &[3], &output, &stripped).is_err());
  assert!(key.verify(&claims, &stripped).is_err());

  // The flag follows the seven parameters after the version header and the
  // key digest; a key with it cleared seeds another transcript and expects
  // no values at `z₀`.
  let mut cleared = key_bytes.clone();
  let flag = 38 + 2 * 7;
  assert_eq!(cleared[flag..flag + 2], [1, 0]);
  cleared[flag] = 0;
  let unpinned_key = VerifyingKey::from_bytes_below_floor(&cleared).unwrap();
  assert!(unpinned_key.verify(&claims, &proof).is_err());
  assert!(unpinned_key.verify(&claims, &stripped).is_err());

  // Under the unpinned key of the same circuits a batch of one shard is
  // accepted, one of several shards is not.
  let plain = unpinned(&backend);
  assert_eq!(plain.verifying_key_bytes().unwrap(), cleared);
  let one = backend.uniform_layout(&record, 1 << 20).unwrap();
  assert_eq!(one.shards.len(), 1);
  let single = prove(&plain, &one).unwrap();
  assert!(single.pinned.is_empty());
  unpinned_key.verify(&claims, &single).unwrap();
  let error = prove(&plain, &layout).err().unwrap();
  assert!(error.contains("without stage-1 pinning"), "{error}");
}

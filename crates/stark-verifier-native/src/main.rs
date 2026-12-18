//! `stark-verifier-native compare PACKAGE INPUT [RUNS]`: execute one
//! recursive invocation with the interpreter and with the generated kernel,
//! require identical records, and report the median time of each.
//!
//! `stark-verifier-native prove PACKAGE INPUT`, with a package exported with
//! its circuits (`stark-export export-trace`), also proves both records under
//! one plan and requires identical proof bytes.
//! `prove-native PACKAGE INPUT ROOT_DIR [OPTIONS_JSON]` executes the generated
//! kernel and exports its verified proof, key, and claims for the next hop.
//! `plan-native PACKAGE INPUT PLAN_JSON [OPTIONS_JSON]` executes and sizes the
//! same trace before committing prover memory.
//!
//! `stark-verifier-native advice PACKAGE INPUT` binds the invocation through
//! the reference field-element arenas and through compact advice, requires
//! identical records from the interpreter and the generated kernel, and
//! reports preparation times and retained bytes.
//!
//! `stark-verifier-native fixture DIR LOG_ROWS WIDTH QUERIES` writes a
//! natively verified proof of a synthetic one-circuit system of the given
//! size, and its recursive invocation, as workloads for `compare`.
use aiur::field::FieldBackend;
use aiur::native::Kernel;
use aiur::native::record_diff;
#[cfg(feature = "generated")]
use formal_generated::{Aggregation, Verifier};
use multi_stark::types::Val;
use std::{error::Error, time::Instant};

type Field = aiur::field::NativeField<Val>;

fn load(path: &str) -> Result<aiur::artifact::Package, String> {
  Ok(aiur::artifact::Package::load(std::path::Path::new(path))?.0)
}

fn checked_for_execution(
  path: &str,
) -> Result<aiur::bytecode::CheckedProgram<Field>, String> {
  let package = load(path)?;
  let mut program = package.program.check_field::<Val>()?;
  if let Some(trace) = &package.trace {
    program.track_depth(trace)?;
  }
  Ok(program)
}

fn median(mut samples: Vec<f64>) -> f64 {
  samples.sort_by(f64::total_cmp);
  samples[samples.len() / 2]
}

fn main() -> Result<(), Box<dyn Error>> {
  let cli: Vec<String> = std::env::args().collect();
  if cli.get(1).map(String::as_str) == Some("fixture") && cli.len() == 6 {
    return fixture(
      std::path::Path::new(&cli[2]),
      cli[3].parse()?,
      cli[4].parse()?,
      cli[5].parse()?,
    );
  }
  if cli.get(1).map(String::as_str) == Some("prove") && cli.len() == 4 {
    return prove(&cli[2], &cli[3], ProofCommand::Compare, None);
  }
  if (5..=6).contains(&cli.len()) {
    match cli[1].as_str() {
      "prove-native" => {
        return prove(
          &cli[2],
          &cli[3],
          ProofCommand::Prove(&cli[4]),
          cli.get(5),
        );
      },
      "plan-native" => {
        return prove(
          &cli[2],
          &cli[3],
          ProofCommand::Plan(&cli[4]),
          cli.get(5),
        );
      },
      _ => (),
    }
  }
  if cli.get(1).map(String::as_str) == Some("advice") && cli.len() == 4 {
    return advice(&cli[2], &cli[3]);
  }
  if cli.get(1).map(String::as_str) != Some("compare")
    || !(4..=5).contains(&cli.len())
  {
    return Err(
      "usage: stark-verifier-native compare PACKAGE INPUT [RUNS] | \
       prove PACKAGE INPUT | prove-native PACKAGE INPUT ROOT_DIR [OPTIONS_JSON] | \
       plan-native PACKAGE INPUT PLAN_JSON [OPTIONS_JSON] | \
       advice PACKAGE INPUT | fixture DIR LOG_ROWS WIDTH QUERIES"
        .into(),
    );
  }
  let runs: usize = cli.get(4).map_or(Ok(3), |s| s.parse())?;
  if runs == 0 {
    return Err("compare needs at least one run".into());
  }
  let program = checked_for_execution(&cli[2])?;
  let invocation =
    stark_verifier::Invocation::load(std::path::Path::new(&cli[3]))?;
  let args = program.field().decode(&invocation.args)?;
  let hints = stark_verifier::prepare(&program, &invocation.streams)?;
  let (reference, interpreted, generated) =
    compare(&hints, &invocation.entry, &args, runs)?;
  let (queries, cells, instructions, table_calls, function_calls) = reference;
  let (i, n) = (median(interpreted), median(generated));
  println!(
    "records identical over {runs} runs: {queries} queries, {cells} ROM cells, \
     {instructions} instructions, {function_calls} function calls, {table_calls} table calls"
  );
  println!("interpreter {i:.4}s, native {n:.4}s, speedup {:.2}x", i / n);
  Ok(())
}

type Hints<'a> = aiur::hints::PreparedHints<'a, aiur::field::NativeField<Val>>;
type Timings = ((usize, usize, u64, u64, u64), Vec<f64>, Vec<f64>);

type NativeRun<'a> = Box<
  dyn Fn(&str, Vec<Val>) -> Result<aiur::Execution<Field>, aiur::ExecutionError>
    + 'a,
>;

/// Bind once so the measured execution time excludes hint setup and map validation.
fn native_executor<'a>(hints: &'a Hints<'_>) -> Result<NativeRun<'a>, String> {
  fn bind<'a, K: Kernel + 'static>(
    hints: &'a Hints<'_>,
  ) -> Result<NativeRun<'a>, String> {
    let native = hints.bind_native::<K>()?;
    Ok(Box::new(move |entry, args| native.execute(entry, args)))
  }
  let fingerprint = hints.program().native_fingerprint();
  match fingerprint {
    #[cfg(feature = "hop1")]
    formal_generated_hops::Hop1::FINGERPRINT => {
      bind::<formal_generated_hops::Hop1>(hints)
    },
    #[cfg(feature = "fixed-hop2")]
    formal_generated_hops::FixedHop2::FINGERPRINT => {
      bind::<formal_generated_hops::FixedHop2>(hints)
    },
    #[cfg(feature = "fixed-hop-final")]
    formal_generated_hops::FixedHopFinal::FINGERPRINT => {
      bind::<formal_generated_hops::FixedHopFinal>(hints)
    },
    #[cfg(feature = "aggregation-compiled")]
    formal_generated_aggregation::AggregationCompiled::FINGERPRINT => {
      bind::<formal_generated_aggregation::AggregationCompiled>(hints)
    },
    #[cfg(feature = "generated")]
    Aggregation::FINGERPRINT => bind::<Aggregation>(hints),
    #[cfg(feature = "generated")]
    Verifier::FINGERPRINT => bind::<Verifier>(hints),
    _ => Err(format!("no linked native kernel for {fingerprint}")),
  }
}

fn compare(
  hints: &Hints<'_>,
  entry: &str,
  args: &[Val],
  runs: usize,
) -> Result<Timings, Box<dyn Error>> {
  let native = native_executor(hints)?;
  let mut interpreted = vec![];
  let mut generated = vec![];
  let mut reference = None;
  for _ in 0..runs {
    let start = Instant::now();
    let a = hints.execute(entry, args.to_vec())?;
    interpreted.push(start.elapsed().as_secs_f64());
    let start = Instant::now();
    let b = native(entry, args.to_vec())?;
    generated.push(start.elapsed().as_secs_f64());
    record_diff(&a, &b)?;
    let functions = hints.program().program().functions.len();
    let (mut table_calls, mut function_calls) = (0u64, 0u64);
    for (key, value) in a.queries.iter() {
      if key.function >= functions {
        table_calls += value.multiplicity;
      } else {
        function_calls += value.multiplicity;
      }
    }
    reference.get_or_insert((
      a.queries.len(),
      a.memory.len(),
      a.instructions,
      table_calls,
      function_calls,
    ));
  }
  Ok((reference.ok_or("no runs")?, interpreted, generated))
}

/// Columns are `WIDTH` pairs (x, x²) and a selector; the first row's first
/// pair is pulled as the single claim.
fn fixture(
  dir: &std::path::Path,
  log_rows: usize,
  width: usize,
  queries: usize,
) -> Result<(), Box<dyn Error>> {
  use multi_stark::{
    batch::ShardInput,
    expr::Expr,
    lookup::Lookup,
    p3_field::PrimeCharacteristicRing,
    p3_matrix::dense::RowMajorMatrix,
    system::{CircuitInputs, System, SystemWitness},
    types::{CommitmentParameters, FriParameters, GoldilocksBlake3V6Config},
  };
  std::fs::create_dir_all(dir)?;
  let cp = CommitmentParameters { log_blowup: 1, cap_height: 0 };
  let fp = FriParameters {
    log_final_poly_len: 0,
    max_log_arity: 1,
    num_queries: queries,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 0,
  };
  let columns = 2 * width + 1;
  let col = |i: usize| Expr::main(u32::try_from(i).expect("column index"));
  let selector = col(2 * width);
  let one = Expr::constant(Val::ONE);
  let constraints =
    (0..width).map(|i| col(2 * i) * col(2 * i) - col(2 * i + 1)).collect();
  let inputs = vec![CircuitInputs {
    main_width: columns,
    constraints,
    lookups: vec![Lookup::pull(
      selector,
      vec![one, Expr::constant(Val::ZERO), col(0), col(1)],
    )],
    ..Default::default()
  }];
  let (system, pk) = System::new(
    GoldilocksBlake3V6Config::new(cp, fp).with_stage_1_pinning(true),
    inputs,
  );
  let rows = 1usize << log_rows;
  let mut values = Vec::with_capacity(rows * columns);
  for row in 0..rows {
    for i in 0..width {
      let x = Val::from_u64((row * width + i + 3) as u64);
      values.extend([x, x * x]);
    }
    values.push(if row == 0 { Val::ONE } else { Val::ZERO });
  }
  let claims = vec![vec![Val::ONE, Val::ZERO, values[0], values[1]]];
  let witness = SystemWitness::from_stage_1(
    vec![RowMajorMatrix::new(values, columns)],
    &system,
  );
  let proof = system.prove_batch(
    &pk,
    vec![ShardInput { claims: claims.clone(), witness }],
    vec![],
  );
  system
    .verify_batch(&proof)
    .map_err(|e| format!("fixture failed native verification: {e:?}"))?;
  let key = stark_key::to_bytes(&system, cp, fp);
  let claims = stark_verifier::claims_bytes(&claims);
  let proof = proof.to_bytes()?;
  stark_verifier::invocation(&key, &claims, &proof)
    .store(&dir.join("input.ixi"))?;
  println!("wrote a {}-byte proof to {}", proof.len(), dir.display());
  Ok(())
}

enum ProofCommand<'a> {
  Compare,
  Plan(&'a str),
  Prove(&'a str),
}

fn prove(
  package: &str,
  input: &str,
  command: ProofCommand<'_>,
  options_file: Option<&String>,
) -> Result<(), Box<dyn Error>> {
  use aiur::trace::{
    TracePlan,
    stark::{Backend, Parameters, planning::Options},
  };
  if let ProofCommand::Prove(root) = command
    && std::path::Path::new(root).try_exists()?
  {
    return Err(format!("native proof output already exists: {root}").into());
  }
  let (package, artifact_digest) =
    aiur::artifact::Package::load(std::path::Path::new(package))?;
  let (program, trace) = package.traced()?;
  let mut program = program.check_field::<Val>()?;
  program.track_depth(&trace)?;
  let plan = TracePlan::new(&program, trace)?;
  let options = Options::read(options_file, None, None)?;
  let mut backend = if matches!(command, ProofCommand::Plan(_)) {
    Backend::for_planning(&plan, Parameters::default(), options.device)?
  } else {
    Backend::for_batch_on_device(&plan, Parameters::default(), options.device)?
  };
  backend.set_host_ram_limit_bytes(options.max_ram_bytes);
  let mut invocation =
    stark_verifier::Invocation::load(std::path::Path::new(input))?;
  let is_split = program.program().functions.iter().any(|f| {
    f.name.ends_with("_aggregation_envelope_split_input")
      || f.name.ends_with("_aggregation_envelope_split_fixed_input")
      || f.name.ends_with("_aggregation_envelope_split_fixed8_input")
  });
  let is_env = program
    .program()
    .functions
    .iter()
    .any(|f| f.name.ends_with("_aggregation_envelope_input"));
  let has_ordinary = invocation.streams.0.iter().any(|s| s.channel == 6);
  if (is_split || is_env) && has_ordinary {
    let raw: Vec<(u64, Vec<u64>, Vec<u8>)> = invocation
      .streams
      .0
      .iter()
      .map(|s| {
        (
          s.channel,
          s.key.clone(),
          s.values.iter().map(|&v| v as u8).collect(),
        )
      })
      .collect();
    let entries = raw
      .iter()
      .map(|(ch, k, b)| (*ch, k.as_slice(), b.as_slice()));
    if is_split {
      let is_fixed_ixvm = program
        .program()
        .maps
        .iter()
        .any(|m| m.name.starts_with("FixedIxvmKey::"));
      let slots =
        stark_verifier::aggregation::envelope::project_split_bytes_with_mode(
          &invocation.args,
          entries,
          is_fixed_ixvm,
        )?;
      invocation.streams = aiur::library::io::Streams(
        slots
          .into_iter()
          .enumerate()
          .map(|(k, b)| aiur::library::io::Stream {
            channel: 0,
            key: vec![k as u64],
            values: b.into_iter().map(u64::from).collect(),
          })
          .collect(),
      );
    } else {
      let env_bytes = stark_verifier::aggregation::envelope::project_bytes(
        &invocation.args,
        entries,
      )?;
      invocation.streams = aiur::library::io::Streams(vec![
        aiur::library::io::Stream {
          channel: 0,
          key: vec![0],
          values: env_bytes.into_iter().map(u64::from).collect(),
        },
      ]);
    }
  }
  let entry = invocation.entry.as_str();
  let args = program.field().decode(&invocation.args)?;
  let hints = stark_verifier::prepare(&program, &invocation.streams)?;
  drop(invocation.streams);
  let native = native_executor(&hints)?;
  let start = Instant::now();
  let generated = native(entry, args.clone())?;
  drop(native);
  eprintln!(
    "native execution {entry} package={artifact_digest} fp={} in {:.3}s ({} queries, {} ROM cells)",
    program.native_fingerprint(),
    start.elapsed().as_secs_f64(),
    generated.queries.len(),
    generated.memory.len(),
  );
  let interpreted = if matches!(command, ProofCommand::Compare) {
    let interpreted = hints.execute(entry, args.clone())?;
    record_diff(&interpreted, &generated)?;
    Some(interpreted)
  } else {
    None
  };
  drop(hints);
  // One plan for both: it depends on resident memory as well as the record.
  let batch = backend.plan_batch(&generated, &options)?;
  eprintln!(
    "plan: {} shards, {} stage-one cells, estimated generation/proving peaks {}/{} bytes, host budget {} bytes, fits={}",
    batch.shards,
    batch.stage1_cells,
    batch.generation_peak_bytes,
    batch.proving_peak_bytes,
    batch.budget_bytes,
    batch.fits
  );
  if let ProofCommand::Plan(file) = command {
    if let Some(out) = std::env::var_os("STARK_VERIFIER_PROFILE") {
      let mut function_rows = std::collections::BTreeMap::<usize, usize>::new();
      for key in generated.queries.keys() {
        *function_rows.entry(key.function).or_default() += 1;
      }
      let functions: Vec<_> = function_rows
        .iter()
        .map(|(&id, &rows)| {
          serde_json::json!({"name": program.callable_name(id), "rows": rows})
        })
        .collect();
      std::fs::write(
        &out,
        serde_json::to_vec_pretty(&serde_json::json!({"functions": functions}))?,
      )?;
    }
    std::fs::write(file, serde_json::to_vec_pretty(&batch)?)?;
    println!(
      "native execution planned: {} shards, fits={}, plan={file}",
      batch.shards, batch.fits
    );
    return Ok(());
  }
  if !batch.fits {
    return Err("the proving plan does not fit the selected budget".into());
  }
  let mut proofs = vec![];
  for record in interpreted.iter().chain([&generated]) {
    let start = Instant::now();
    let layout = batch
      .layout
      .as_ref()
      .ok_or("the proving plan has no incremental layout")?;
    let proof = backend.prove_incremental(
      record,
      entry,
      &args,
      &[],
      layout,
      batch.retention(),
    )?;
    backend.verify_batch(entry, &args, &[], &proof)?;
    proofs.push((proof.to_bytes()?, start.elapsed().as_secs_f64()));
  }
  if let ProofCommand::Prove(output) = command {
    let (proof, seconds) = &proofs[0];
    let root = std::path::Path::new(output);
    std::fs::create_dir(root)?;
    let claim = backend.claim(entry, &args, &[])?;
    let key = backend.verifying_key_bytes()?;
    let vk_digest = aiur::artifact::Digest::of(&key);
    std::fs::write(root.join("root-vk.bin"), key)?;
    std::fs::write(
      root.join("root-claims.bin"),
      stark_verifier::claims_bytes(&[claim]),
    )?;
    std::fs::write(root.join("root-proof.bin"), proof)?;
    std::fs::write(root.join("plan.json"), serde_json::to_vec_pretty(&batch)?)?;
    println!(
      "verified native proof ({} protocol bytes, {} trace shards, vk={vk_digest}) in {seconds:.2}s",
      proof.len(),
      batch.shards
    );
    return Ok(());
  }
  if proofs[0].0 != proofs[1].0 {
    return Err("proofs from the two records differ".into());
  }
  println!(
    "identical verified proofs ({} bytes, {} trace shards): {:.2}s and {:.2}s",
    proofs[0].0.len(),
    batch.shards,
    proofs[0].1,
    proofs[1].1
  );
  Ok(())
}

fn advice(package: &str, input: &str) -> Result<(), Box<dyn Error>> {
  use aiur::{library::advice::Advice, native::outcome_diff};
  let program = checked_for_execution(package)?;
  let start = Instant::now();
  let invocation =
    stark_verifier::Invocation::load(std::path::Path::new(input))?;
  let parse = start.elapsed().as_secs_f64();
  let (entry, streams) = (&invocation.entry, &invocation.streams);
  let field = program.field();
  let args = field.decode(&invocation.args)?;
  let values: usize = streams.0.iter().map(|s| s.values.len()).sum();

  let start = Instant::now();
  let arenas = streams.prepare(field)?;
  let arena_time = start.elapsed().as_secs_f64();
  let arena_bytes = arenas.retained_bytes();
  drop(arenas);
  let start = Instant::now();
  let reference = stark_verifier::prepare_reference(&program, streams)?;
  let reference_time = start.elapsed().as_secs_f64();

  let start = Instant::now();
  let advice = Advice::from_streams(field, streams)?;
  let advice_time = start.elapsed().as_secs_f64();
  let compact = stark_verifier::prepare_advice(&program, &advice)?;
  let compact_time = start.elapsed().as_secs_f64();
  let bytes = advice.retained_bytes();
  drop(advice);
  println!(
    "{} streams, {values} values; parsing took {parse:.3}s",
    streams.0.len()
  );
  println!(
    "reference: arenas {arena_time:.3}s, full preparation \
     {reference_time:.3}s, {arena_bytes} payload bytes"
  );
  println!(
    "compact: advice {advice_time:.3}s, full preparation {compact_time:.3}s, \
     {} payload bytes, {} metadata bytes",
    bytes.payload, bytes.metadata
  );

  let expected = reference.execute(entry, args.clone());
  drop(reference);
  outcome_diff(&expected, &compact.execute(entry, args.clone()))
    .map_err(|e| format!("compact interpreter: {e}"))?;
  let native = native_executor(&compact)?(entry, args);
  outcome_diff(&expected, &native)
    .map_err(|e| format!("compact native: {e}"))?;
  match &expected {
    Ok(record) => println!(
      "identical records: {} queries, {} ROM cells, {} instructions",
      record.queries.len(),
      record.memory.len(),
      record.instructions
    ),
    Err(e) => println!("identical failures: {e}"),
  }
  Ok(())
}

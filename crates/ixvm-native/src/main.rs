//! `ixvm-native bind PACKAGE`: check that the generated kernel was emitted
//! from exactly this package's program and runtime ABI.
//!
//! `ixvm-native compare PACKAGE INPUT [RUNS]`: execute one IxVM invocation
//! (an Ixon `.ixi` invocation, as the prover host receives it) with the interpreter and with
//! the generated kernel, require identical records, and report both times.
//!
//! `ixvm-native bench PACKAGE (--ixe ENV.ixe (--addr HEX64 | --check-env) [--models MODELS.ixm] | --ixi INPUT.ixi) [OPTS]`:
//! execution-only benchmark of the generated native IxVM kernel (no trace
//! generation, no proving), with `track_depth`, optional `--record-refs`
//! (matching GPU proving), optional `--verify` parity check against the
//! interpreter, warmups, and repeated timed samples.
//!
//! `ixvm-native prove PACKAGE INPUT`: also prove both records under one plan
//! and require identical, verified proofs.
//!
//! `ixvm-native advice PACKAGE INPUT`: bind the invocation through the
//! reference field-element arenas and through compact advice, require
//! identical records (or identical failures) from the interpreter and the
//! generated kernel, and report preparation times and retained bytes.
use aiur::field::FieldBackend;
use aiur::native::record_diff;
use multi_stark::types::Val;
use std::{error::Error, path::Path, time::Instant};

fn median(mut samples: Vec<f64>) -> f64 {
  samples.sort_by(f64::total_cmp);
  samples[samples.len() / 2]
}

fn main() -> Result<(), Box<dyn Error>> {
  let cli: Vec<String> = std::env::args().collect();
  let usage = "usage: ixvm-native bind PACKAGE | compare|prove|advice PACKAGE INPUT [RUNS] | \
     bench PACKAGE (--ixe ENV.ixe (--addr HEX64 | --check-env) [--models MODELS.ixm] | --ixi INPUT.ixi) \
     [--assume-binding] [--record-refs] [--warmups W] [--runs N] [--verify] [--no-digest] [--top K]";
  let mode = cli.get(1).ok_or(usage)?.as_str();
  let (package, _) =
    aiur::artifact::Package::load(Path::new(cli.get(2).ok_or(usage)?))?;
  if mode == "bench" {
    return bench(package, &cli[3..]);
  }
  let program = package.program.check_field::<Val>()?;
  if mode == "bind" {
    program.prepare_hints(&[])?.bind_native::<formal_generated::Ixvm>()?;
    let plan = program.native_plan();
    println!(
      "bound: {} functions, {} dispatch entries, fingerprint {}",
      plan.functions.len(),
      plan.functions.iter().map(|f| f.entries.len()).sum::<usize>(),
      program.native_fingerprint()
    );
    return Ok(());
  }
  if mode == "prove" {
    let trace = package.trace.ok_or("package has no circuits")?;
    let mut program = program;
    program.track_depth(&trace)?;
    return prove(&program, trace, cli.get(3).ok_or(usage)?);
  }
  if mode == "advice" {
    return advice(&program, cli.get(3).ok_or(usage)?);
  }
  if mode != "compare" {
    return Err(usage.into());
  }
  let runs: usize = cli.get(4).map_or(Ok(3), |s| s.parse())?;
  let invocation: aiur::library::io::Invocation =
    aiur::library::io::Invocation::load(Path::new(cli.get(3).ok_or(usage)?))?;
  let args = program.field().decode(&invocation.args)?;
  let hints = ixvm::prepare_streams(&program, &invocation.streams)?;
  let start = Instant::now();
  hints.bind_native::<formal_generated::Ixvm>()?;
  let first_bind = start.elapsed().as_secs_f64();
  let start = Instant::now();
  let native = hints.bind_native::<formal_generated::Ixvm>()?;
  let bind = start.elapsed().as_secs_f64();
  let (mut interpreted, mut generated) = (vec![], vec![]);
  let mut summary = None;
  for _ in 0..runs {
    let start = Instant::now();
    let a = hints.execute(&invocation.entry, args.clone());
    interpreted.push(start.elapsed().as_secs_f64());
    let start = Instant::now();
    let b = native.execute(&invocation.entry, args.clone());
    generated.push(start.elapsed().as_secs_f64());
    summary = Some(match (a, b) {
      (Ok(a), Ok(b)) => {
        record_diff(&a, &b)?;
        let functions = program.program().functions.len();
        let (mut calls, mut words) = (0u64, 0u64);
        for (key, value) in a.queries.iter() {
          if key.function < functions {
            calls += value.multiplicity;
            words += value.multiplicity * key.args.len() as u64;
          }
        }
        let tenths = words * 10 / calls.max(1);
        format!(
          "records identical over {runs} runs: {} queries, {} ROM cells, \
           {} instructions, {calls} function calls of {}.{} argument words \
           on average, {} native stack bytes",
          a.queries.len(),
          a.memory.len(),
          a.instructions,
          tenths / 10,
          tenths % 10,
          b.native_stack_bytes
        )
      },
      (Err(a), Err(b)) => {
        if (&a.function, a.instruction, &a.message)
          != (&b.function, b.instruction, &b.message)
        {
          return Err(format!("different failures: {a} and {b}").into());
        }
        format!("both executors rejected the claim over {runs} runs: {a}")
      },
      (Ok(_), Err(e)) => return Err(format!("only native failed: {e}").into()),
      (Err(e), Ok(_)) => {
        return Err(format!("only the interpreter failed: {e}").into());
      },
    });
  }
  let (i, n) = (median(interpreted), median(generated));
  println!("{}", summary.ok_or("no runs")?);
  println!(
    "interpreter {i:.4}s, native {n:.4}s, speedup {:.2}x; binding took \
     {first_bind:.4}s, then {bind:.4}s once the fingerprint is known",
    i / n
  );
  Ok(())
}

fn prove(
  program: &aiur::bytecode::CheckedProgram<aiur::field::NativeField<Val>>,
  trace: aiur::trace::TraceArtifact,
  input: &str,
) -> Result<(), Box<dyn Error>> {
  use aiur::trace::{
    TracePlan,
    stark::{Backend, Parameters, planning::Options},
  };
  let plan = TracePlan::new(program, trace)?;
  let backend =
    Backend::for_batch_on_device(&plan, Parameters::default(), None)?;
  let invocation: aiur::library::io::Invocation =
    aiur::library::io::Invocation::load(Path::new(input))?;
  let entry = invocation.entry.as_str();
  let args = program.field().decode(&invocation.args)?;
  let hints = ixvm::prepare_streams(program, &invocation.streams)?;
  let interpreted = hints.execute(entry, args.clone())?;
  let generated = hints
    .bind_native::<formal_generated::Ixvm>()?
    .execute(entry, args.clone())?;
  record_diff(&interpreted, &generated)?;
  // One plan for both: it depends on resident memory as well as the record.
  let batch = backend.plan_batch(&interpreted, &Options::default())?;
  if !batch.fits {
    return Err("the proving plan does not fit the default budget".into());
  }
  let mut proofs = vec![];
  for record in [&interpreted, &generated] {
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
    proofs.push(proof.to_bytes()?);
  }
  if proofs[0] != proofs[1] {
    return Err("proofs from the two records differ".into());
  }
  println!(
    "identical verified proofs ({} bytes, {} trace shards)",
    proofs[0].len(),
    batch.shards
  );
  Ok(())
}

type Program = aiur::bytecode::CheckedProgram<aiur::field::NativeField<Val>>;

fn advice(program: &Program, input: &str) -> Result<(), Box<dyn Error>> {
  use aiur::{library::advice::Advice, native::outcome_diff};
  let start = Instant::now();
  let invocation: aiur::library::io::Invocation =
    aiur::library::io::Invocation::load(Path::new(input))?;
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
  let reference = ixvm::prepare_streams_reference(program, streams)?;
  let reference_time = start.elapsed().as_secs_f64();

  let start = Instant::now();
  let advice = Advice::from_streams(field, streams)?;
  let advice_time = start.elapsed().as_secs_f64();
  let compact = ixvm::prepare_advice(program, &advice)?;
  let compact_time = start.elapsed().as_secs_f64();
  let bytes = advice.retained_bytes();
  let byte_channels = (0..256).filter(|&c| advice.is_byte_channel(c)).count();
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
     {} payload bytes ({byte_channels} byte channels incl. unused), {} \
     metadata bytes",
    bytes.payload, bytes.metadata
  );

  let start = Instant::now();
  let expected = reference.execute(entry, args.clone());
  let interpreted = start.elapsed().as_secs_f64();
  drop(reference);
  let outcome = match &expected {
    Ok(record) => format!(
      "identical records: {} queries, {} ROM cells, {} instructions",
      record.queries.len(),
      record.memory.len(),
      record.instructions
    ),
    Err(e) => format!("identical failures: {e}"),
  };
  let start = Instant::now();
  outcome_diff(&expected, &compact.execute(entry, args.clone()))
    .map_err(|e| format!("compact interpreter: {e}"))?;
  let compact_interpreted = start.elapsed().as_secs_f64();
  let native = compact.bind_native::<formal_generated::Ixvm>()?;
  let start = Instant::now();
  outcome_diff(&expected, &native.execute(entry, args))
    .map_err(|e| format!("compact native: {e}"))?;
  let compact_native = start.elapsed().as_secs_f64();
  println!("{outcome}");
  println!(
    "reference interpreter {interpreted:.3}s; compact interpreter \
     {compact_interpreted:.3}s, native {compact_native:.3}s (each including \
     its comparison)"
  );
  Ok(())
}

fn bench(
  package: aiur::artifact::Package,
  args: &[String],
) -> Result<(), Box<dyn Error>> {
  use aiur::library::advice::{Advice, AdviceBuilder};
  use ix_common::address::Address;
  use ixon::witness::{Payload, WitnessRequest};
  use serde_json::json;

  let mut ixe: Option<String> = None;
  let mut models_path: Option<String> = None;
  let mut addr_hex: Option<String> = None;
  let mut check_env = false;
  let mut ixi: Option<String> = None;
  let mut assume_binding = false;
  let mut record_refs = false;
  let mut warmups: usize = 1;
  let mut runs: usize = 5;
  let mut verify = false;
  let mut no_digest = false;
  let mut top: usize = 0;

  let mut i = 0;
  while i < args.len() {
    match args[i].as_str() {
      "--ixe" => {
        i += 1;
        ixe = Some(args.get(i).ok_or("--ixe requires PATH")?.clone());
      },
      "--models" => {
        i += 1;
        models_path =
          Some(args.get(i).ok_or("--models requires PATH")?.clone());
      },
      "--addr" => {
        i += 1;
        addr_hex = Some(args.get(i).ok_or("--addr requires HEX64")?.clone());
      },
      "--check-env" => check_env = true,
      "--ixi" => {
        i += 1;
        ixi = Some(args.get(i).ok_or("--ixi requires PATH")?.clone());
      },
      "--assume-binding" => assume_binding = true,
      "--record-refs" => record_refs = true,
      "--warmups" => {
        i += 1;
        warmups = args.get(i).ok_or("--warmups requires N")?.parse()?;
      },
      "--runs" => {
        i += 1;
        runs = args.get(i).ok_or("--runs requires N")?.parse()?;
        if runs == 0 {
          return Err("--runs must be >= 1".into());
        }
      },
      "--verify" => verify = true,
      "--no-digest" => no_digest = true,
      "--top" => {
        i += 1;
        top = args.get(i).ok_or("--top requires K")?.parse()?;
      },
      other => return Err(format!("unknown bench option: {other}").into()),
    }
    i += 1;
  }

  let trace = package.trace;
  let mut program = package.program.check_field::<Val>()?;
  let mut depth_tracked = false;
  let mut refs_recorded = false;
  if let Some(t) = &trace {
    program.track_depth(t)?;
    depth_tracked = program.records_depth();
    if record_refs {
      program.record_refs(|_| true, &aiur::trace::lookup_aliases(t));
      refs_recorded = program.records_refs();
    }
  } else if record_refs {
    return Err("--record-refs requires a traced .ixa package".into());
  }

  let field = program.field();
  let t_prep = Instant::now();
  let expect_empty_output = ixi.is_none();
  let (entry, input_args, hints, scope_constants) = if let Some(ixi_path) = ixi
  {
    let invocation = aiur::library::io::Invocation::load(Path::new(&ixi_path))?;
    let entry =
      ixvm::resolve_invocation_entry(&program, &invocation.entry)?.to_owned();
    let input_args = field.decode(&invocation.args)?;
    let advice = Advice::from_streams(field, &invocation.streams)?;
    let hints = ixvm::prepare_advice(&program, &advice)?;
    (entry, input_args, hints, 0usize)
  } else {
    let ixe_path = ixe.ok_or(
      "bench requires --ixe PATH (--addr HEX64 | --check-env) or --ixi PATH",
    )?;
    let mut env = ixon::Env::get_anon_mmap(Path::new(&ixe_path))?;
    if let Some(mpath) = models_path {
      let bytes = std::fs::read(&mpath)?;
      let models = ixon::model_advice::ModelAdvice::decode(&bytes)?;
      env.models = std::sync::Arc::new(models);
    }
    let witness = if check_env {
      if addr_hex.is_some() {
        return Err("--check-env and --addr are mutually exclusive".into());
      }
      let mut all: Vec<Address> =
        env.consts.iter().map(|e| e.key().clone()).collect();
      all.sort_unstable();
      all.dedup();
      let inert = ixon::shard_claim::inert_users(&env);
      ixon::witness::witness(
        &env,
        WitnessRequest::ShardCheckEnv {
          owned: &all,
          inert: &inert,
          assume_binding,
        },
      )?
    } else {
      let hex = addr_hex
        .ok_or("bench with --ixe requires --addr HEX64 or --check-env")?;
      let target = Address::from_hex(&hex)
        .ok_or_else(|| format!("invalid 64-hex address: {hex}"))?;
      ixon::witness::witness(
        &env,
        WitnessRequest::Check { target: &target, assume_binding },
      )?
    };
    let scope_constants = witness
      .streams
      .iter()
      .filter(|s| s.channel == ixon::witness::CONSTANT_CHANNEL)
      .count();
    let mut builder = AdviceBuilder::new(field)?;
    for stream in &witness.streams {
      let key = stream.key.words();
      let channel = u64::from(stream.channel);
      match &stream.payload {
        Payload::Bytes(bytes) => {
          builder.push_bytes(channel, &key, bytes.as_slice())?;
        },
        Payload::Tag(tag) => {
          builder.push_words(channel, &key, &[*tag])?;
        },
      }
    }
    let advice = builder.finish();
    let input_args = field.decode(&witness.digest_words())?;
    let entry = ixvm::resolve_entry(&program)?.to_owned();
    let hints = ixvm::prepare_advice(&program, &advice)?;
    (entry, input_args, hints, scope_constants)
  };
  let native = hints.bind_native::<formal_generated::Ixvm>()?;
  let prep_ms = t_prep.elapsed().as_secs_f64() * 1_000.0;

  // Untimed warmups
  for _ in 0..warmups {
    let rec = native.execute(&entry, input_args.clone())?;
    if expect_empty_output && !rec.output.is_empty() {
      return Err("claim verifier returned a non-empty output".into());
    }
    drop(rec);
  }

  // Timed execution-only runs (record drop timed separately outside exec_ms)
  let mut exec_ms = Vec::with_capacity(runs);
  let mut drop_ms = Vec::with_capacity(runs);
  let mut last_record = None;
  for r in 0..runs {
    let t0 = Instant::now();
    let rec = native.execute(&entry, input_args.clone())?;
    let elapsed = t0.elapsed().as_secs_f64() * 1_000.0;
    if expect_empty_output && !rec.output.is_empty() {
      return Err("claim verifier returned a non-empty output".into());
    }
    exec_ms.push(elapsed);
    if r + 1 == runs {
      last_record = Some(rec);
    } else {
      let td = Instant::now();
      drop(rec);
      drop_ms.push(td.elapsed().as_secs_f64() * 1_000.0);
    }
  }
  let rec = last_record.expect("runs >= 1");

  let functions = program.program().functions.len();
  let mut fn_queries = 0usize;
  let mut fn_calls = 0u64;
  let mut map_calls = 0u64;
  let mut per_fn =
    vec![(0usize, 0u64); functions + program.program().maps.len()];
  for (key, value) in rec.queries.iter() {
    per_fn[key.function].0 += 1;
    per_fn[key.function].1 += value.multiplicity;
    if key.function < functions {
      fn_queries += 1;
      fn_calls += value.multiplicity;
    } else {
      map_calls += value.multiplicity;
    }
  }
  let active_fns = per_fn[..functions].iter().filter(|(q, _)| *q > 0).count();
  let instructions = rec.instructions;
  let queries = rec.queries.len();
  let rom_cells = rec.memory.len();
  let native_stack_bytes = rec.native_stack_bytes;
  let record_digest = if no_digest {
    None
  } else {
    Some(aiur::native::record_digest(&rec).to_hex().to_string())
  };

  let mut verified = false;
  let mut interp_ms: Option<f64> = None;
  if verify {
    let ti = Instant::now();
    let expected = hints.execute(&entry, input_args.clone())?;
    interp_ms = Some(ti.elapsed().as_secs_f64() * 1_000.0);
    record_diff(&expected, &rec)?;
    verified = true;
    drop(expected);
  }
  let td = Instant::now();
  drop(rec);
  drop_ms.push(td.elapsed().as_secs_f64() * 1_000.0);

  if top > 0 {
    let mut ranked: Vec<(usize, usize, u64)> = per_fn
      .iter()
      .enumerate()
      .filter(|(_, (q, _))| *q > 0)
      .map(|(id, &(q, u))| (id, q, u))
      .collect();
    ranked.sort_by_key(|&(_, _, u)| std::cmp::Reverse(u));
    eprintln!("=== Top {top} callables by total uses ===");
    for &(id, q, u) in ranked.iter().take(top) {
      let name = program.callable_name(id).unwrap_or("?");
      let kind = if id < functions { "fn " } else { "map" };
      eprintln!("  [{kind} {id:>4}] uses={u:>10} unique={q:>8} {name}");
    }
  }

  let med_exec = median(exec_ms.clone());
  let min_exec = exec_ms.iter().copied().fold(f64::INFINITY, f64::min);
  let max_exec = exec_ms.iter().copied().fold(0.0f64, f64::max);
  let med_drop = median(drop_ms.clone());
  #[allow(clippy::cast_precision_loss)]
  let mins_per_sec = (instructions as f64) / (med_exec * 1_000.0);

  let report = json!({
    "mode": "native-execute-only",
    "fingerprint": program.native_fingerprint(),
    "entry": entry,
    "scope_constants": scope_constants,
    "depth_tracked": depth_tracked,
    "refs_recorded": refs_recorded,
    "warmups": warmups,
    "runs": runs,
    "prep_ms": prep_ms,
    "exec_ms_samples": exec_ms,
    "exec_ms_median": med_exec,
    "exec_ms_min": min_exec,
    "exec_ms_max": max_exec,
    "drop_ms_median": med_drop,
    "instructions": instructions,
    "m_insns_per_sec": mins_per_sec,
    "queries": queries,
    "fn_queries": fn_queries,
    "fn_calls": fn_calls,
    "map_calls": map_calls,
    "active_fns": active_fns,
    "total_fns": functions,
    "rom_cells": rom_cells,
    "native_stack_bytes": native_stack_bytes,
    "record_digest": record_digest,
    "verified_against_interpreter": verified,
    "interpreter_ms": interp_ms,
  });
  println!("{}", serde_json::to_string_pretty(&report)?);
  Ok(())
}

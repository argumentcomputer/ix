//! Standalone CPU-only CLI for the Aiur recursive STARK verifier test harness
//! (`Scripts/CheckFormal.lean` / `IX_STARK_HOST`; zero CUDA or `ix-prover`
//! linkage under default features).
//!
//! Note: Legacy Protocol `v6` (`GoldilocksBlake3V6Config`, `Fp^3` + BLAKE3) was
//! retired for production Ix 0.6.0 proofs (use Pure Protocol `v7` `F9 00`/`F9 02`
//! + Option D2 `CertiWHIR` `F9 04`/`F9 05` via `ix` / `ix-prover`). This binary
//! retains legacy `v6` `fixture`/`prove`/`verify`/`wrap-*` modes solely for
//! standalone recursive-verifier regression suites and statistics tooling.

use aiur::{
  artifact::Package,
  field::FieldBackend,
  trace::{
    TracePlan,
    stark::{
      Backend, Parameters, V7Backend, V7Parameters, V7Retention,
      decode_v7_batch_proof, planning::Options,
    },
  },
};
use multi_stark::{
  batch::ShardInput,
  expr::Expr,
  lookup::Lookup,
  p3_field::PrimeCharacteristicRing,
  p3_matrix::dense::RowMajorMatrix,
  system::{CircuitInputs, System, SystemWitness},
  types::{GoldilocksBlake3V6Config, Val},
};
use std::{
  error::Error,
  io::{BufWriter, Write},
  path::Path,
  time::Instant,
};

use stark_verifier::v7::{V7_AGGR_ENTRY, v7_vk_to_bytes};

const V7_AGGR_WORDS: usize = 32;

mod compress_wrap_cli;

/// Serialize through a buffer. Recursive invocations encode every proof byte
/// as a JSON number; unbuffered, each token was a separate write syscall.
fn write_json(
  path: &Path,
  value: &impl serde::Serialize,
) -> Result<(), Box<dyn Error>> {
  let mut file = BufWriter::new(std::fs::File::create(path)?);
  serde_json::to_writer(&mut file, value)?;
  file.flush()?;
  Ok(())
}

/// A small proof under the production parameters, so the recursive verifier
/// is tested on the query proof of work and the full query count.
/// Extended claims use a fixed multiplier in `x² = y·m`, allowing distinct
/// verifying keys with the same matrix dimensions.
fn fixture(
  dir: &Path,
  claim_words: usize,
  fixed_multiplier: u64,
) -> Result<(), Box<dyn Error>> {
  use multi_stark::p3_field::PrimeField64;
  if !(4..=1024).contains(&claim_words) {
    return Err("fixture claim length must be between 4 and 1024 words".into());
  }
  if fixed_multiplier == 0
    || fixed_multiplier >= Val::ORDER_U64
    || (claim_words == 4 && fixed_multiplier != 1)
  {
    return Err("a custom fixed multiplier needs an extended claim and must be a nonzero canonical field word".into());
  }
  let multiplier = Val::from_u64(fixed_multiplier);
  std::fs::create_dir_all(dir)?;
  let (cp, fp) = (Parameters::DEFAULT.commitment(), Parameters::DEFAULT.fri());
  let x = Expr::main(0);
  let y = Expr::main(1);
  let one = Expr::constant(Val::ONE);
  let mut message =
    vec![one.clone(), Expr::constant(Val::ZERO), x.clone(), y.clone()];
  message.resize(claim_words, Expr::constant(Val::ZERO));
  let preprocessed =
    (claim_words > 4).then(|| RowMajorMatrix::new(vec![multiplier], 1));
  let square = if preprocessed.is_some() {
    x.clone() * x.clone() - y.clone() * Expr::preprocessed(0)
  } else {
    x.clone() * x.clone() - y.clone()
  };
  let inputs = vec![CircuitInputs {
    main_width: 2,
    preprocessed,
    constraints: vec![square],
    lookups: vec![Lookup::pull(one, message)],
    ..Default::default()
  }];
  eprintln!(
    "note: generating legacy Protocol v6 test fixture for standalone recursive-verifier checks (not a production Pure Protocol v7 proof)"
  );
  let (system, pk) = System::new(
    GoldilocksBlake3V6Config::new(cp, fp).with_stage_1_pinning(true),
    inputs,
  );
  let x = Val::from_u64(3) * multiplier;
  let y = Val::from_u64(9) * multiplier;
  let mut claim = vec![Val::ONE, Val::ZERO, x, y];
  claim.resize(claim_words, Val::ZERO);
  let claims = vec![claim];
  let witness = SystemWitness::from_stage_1(
    vec![RowMajorMatrix::new(vec![x, y], 2)],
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
  std::fs::write(dir.join("key.bin"), &key)?;
  std::fs::write(dir.join("claims.bin"), &claims)?;
  std::fs::write(dir.join("proof.bin"), &proof)?;
  write_json(
    &dir.join("identity.json"),
    &serde_json::json!({
      "key_blake3": blake3::hash(&key).to_hex().to_string(),
      "claims_blake3": blake3::hash(&claims).to_hex().to_string(),
      "proof_blake3": blake3::hash(&proof).to_hex().to_string(),
      "claim_words": claim_words,
      "fixed_multiplier": fixed_multiplier,
    }),
  )?;
  stark_verifier::invocation(&key, &claims, &proof)
    .store(&dir.join("input.ixi"))?;
  println!("created natively verified recursion fixture in {}", dir.display());
  Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
  let cli: Vec<_> = std::env::args().collect();
  let mode = cli.get(1).ok_or("usage: stark-verifier invocation KEY CLAIMS PROOF OUTPUT.ixi | fixture DIR [CLAIM_WORDS [FIXED_MULTIPLIER]] | key PACKAGE DIR | statistics KEY PROOF | execute|test|prove|verify PACKAGE INPUT [OUTPUT] [SHARD_ROWS] [RETENTION] | wrap-input|wrap-plan|wrap-prove|wrap-verify ...")?;
  if mode == "invocation" {
    let [key, claims, proof, output] = &cli[2..] else {
      return Err(
        "usage: stark-verifier invocation KEY CLAIMS PROOF OUTPUT.ixi".into(),
      );
    };
    let destination = Path::new(output);
    if destination.exists() {
      let destination = destination.canonicalize()?;
      for input in [key, claims, proof] {
        if Path::new(input).canonicalize()? == destination {
          return Err(
            "invocation output must be separate from the source bytes".into(),
          );
        }
      }
    }
    stark_verifier::invocation(
      &std::fs::read(key)?,
      &std::fs::read(claims)?,
      &std::fs::read(proof)?,
    )
    .store(destination)?;
    return Ok(());
  }
  if mode == "fixture" {
    let claim_words = cli.get(3).map(|s| s.parse()).transpose()?.unwrap_or(4);
    let multiplier = cli.get(4).map(|s| s.parse()).transpose()?.unwrap_or(1);
    return fixture(
      Path::new(cli.get(2).ok_or("missing directory")?),
      claim_words,
      multiplier,
    );
  }
  if mode.starts_with("wrap-") {
    return compress_wrap_cli::run(&cli);
  }
  if mode == "aggr-envelope" {
    let [_, _, input, output] = cli.as_slice() else {
      return Err(
        "usage: stark-verifier aggr-envelope ORDINARY.ixi ENVELOPE.ixi".into(),
      );
    };
    let source = Path::new(input);
    let destination = Path::new(output);
    if destination.exists()
      && source.canonicalize()? == destination.canonicalize()?
    {
      return Err(
        "ordinary invocation and envelope output must be separate files".into(),
      );
    }
    let ordinary = stark_verifier::Invocation::load(source)?;
    stark_verifier::aggregation::envelope::project(&ordinary)?
      .store(destination)?;
    return Ok(());
  }
  if mode == "aggr-wrap-invocation" {
    let [_, _, kind, allowed, key, output, claims, proof, destination] =
      cli.as_slice()
    else {
      return Err("usage: stark-verifier aggr-wrap-invocation ixvm|aggregate ALLOWED KEY OUTPUT_PREIMAGE CLAIMS CHILD_PROOF OUT.ixi".into());
    };
    let kind = stark_verifier::aggregation::WrappedChild::parse(kind)
      .ok_or("expected wrapped child kind ixvm or aggregate")?;
    stark_verifier::aggregation::child_wrap_invocation(
      kind,
      &std::fs::read(allowed)?,
      &std::fs::read(key)?,
      &std::fs::read(output)?,
      &std::fs::read(claims)?,
      &std::fs::read(proof)?,
    )
    .store(Path::new(destination))?;
    return Ok(());
  }
  if mode == "range-invocation" {
    let [_, _, allowed, key, output, preamble, proofs, destination] =
      cli.as_slice()
    else {
      return Err("usage: stark-verifier range-invocation ALLOWED KEY OUTPUT PREAMBLE SHARD_PROOFS OUT.ixi".into());
    };
    stark_verifier::aggregation::range_leaf_invocation(
      &std::fs::read(allowed)?,
      &std::fs::read(key)?,
      &std::fs::read(output)?,
      &std::fs::read(preamble)?,
      &std::fs::read(proofs)?,
    )
    .store(Path::new(destination))?;
    return Ok(());
  }
  if mode == "ranges" || mode == "inspect" {
    return ranges(&cli);
  }
  if mode == "statistics" {
    return statistics(&cli);
  }
  if !["execute", "plan", "test", "prove", "verify", "key", "cases"]
    .contains(&mode.as_str())
  {
    return Err("unknown mode".into());
  }
  let path = cli.get(2).ok_or("missing package")?;
  let (package, artifact) = Package::load(path.as_ref())?;
  eprintln!("artifact {path}: blake3 {artifact}");
  let (program, trace) = package.traced()?;
  let mut program = program.check_field::<Val>()?;
  program.track_depth(&trace)?;
  let artifact_resident = aiur::trace::stark::planning::resident_memory();
  if mode == "cases" {
    let cases =
      aiur::artifact::load_cases(cli.get(3).ok_or("missing cases")?.as_ref())?;
    // Every case runs, so that one report names every unexpected verdict.
    let mut failed = Vec::new();
    for case in cases {
      let args = program.field().decode(&case.invocation.args)?;
      let result = stark_verifier::prepare(&program, &case.invocation.streams)?
        .execute(&case.invocation.entry, args);
      // An acceptance that names a function must have called it.
      let reached = match (&result, &case.exercises) {
        (Ok(record), Some(name)) => record.queries.keys().any(|query| {
          program.callable_name(query.function) == Some(name.as_str())
        }),
        _ => true,
      };
      let error = result.err().map(|e| e.to_string());
      let expected = match (&error, &case.rejects_with) {
        (None, _) => case.accept && reached,
        (Some(e), Some(reason)) => !case.accept && e.contains(reason.as_str()),
        (Some(_), None) => !case.accept,
      };
      let verdict =
        error.map_or("accepted".to_owned(), |e| format!("rejected: {e}"));
      if expected {
        println!("{}: {verdict}", case.label);
      } else {
        println!("FAILED {}: {verdict}", case.label);
        failed.push(case.label);
      }
    }
    if !failed.is_empty() {
      return Err(
        format!("{} unexpected verdicts: {}", failed.len(), failed.join("; "))
          .into(),
      );
    }
    return Ok(());
  }
  if mode == "key" {
    let out = Path::new(cli.get(3).ok_or("missing output directory")?);
    std::fs::create_dir_all(out)?;
    let plan = TracePlan::new(&program, trace)?;
    use multi_stark::p3_field::PrimeField64;
    let (claim, key) = if program.entry(V7_AGGR_ENTRY).is_ok() {
      let params = V7Parameters::INNER_ARITY16_DEFAULT;
      let backend = V7Backend::for_batch_verification(&plan, params)?;
      (
        backend.claim(V7_AGGR_ENTRY, &[Val::ZERO; V7_AGGR_WORDS], &[])?,
        v7_vk_to_bytes(backend.system(), params)?,
      )
    } else {
      let backend =
        Backend::for_batch_verification(&plan, Parameters::default())?;
      let entry = &program.program().entries[0].name;
      (
        backend.claim(entry, &[Val::ZERO; 16], &[])?,
        backend.verifying_key_bytes()?,
      )
    };
    std::fs::write(out.join("key.bin"), &key)?;
    write_json(
      &out.join("identity.json"),
      &serde_json::json!({
      "function_index":claim[1].as_canonical_u64(), "call_channel":claim[0].as_canonical_u64(),
      "key_digest":blake3::hash(&key).to_hex().to_string(),
      "artifact_digest":artifact.to_string()}),
    )?;
    return Ok(());
  }
  let invocation = stark_verifier::Invocation::load(
    cli.get(3).ok_or("missing invocation")?.as_ref(),
  )?;
  // The release aggregation package uses segmented v7, including for
  // a one-shard fixture. Only explicitly legacy packages take the v6 path.
  if program.entry(V7_AGGR_ENTRY).is_ok() {
    if invocation.entry != V7_AGGR_ENTRY
      || invocation.args.len() != V7_AGGR_WORDS
      || invocation.args.iter().any(|&word| word > u64::from(u32::MAX))
    {
      return Err("expected ix_aggr_v7 and 32 u32 digest words".into());
    }
    let args = program.field().decode(&invocation.args)?;
    let params = V7Parameters::INNER_ARITY16_DEFAULT;
    let plan = TracePlan::new(&program, trace)?;
    if mode == "verify" {
      let backend = V7Backend::for_batch_verification(&plan, params)?;
      let claim = backend.claim(V7_AGGR_ENTRY, &args, &[])?;
      let bytes = std::fs::read(cli.get(4).ok_or("missing v7 proof")?)?;
      let proof = decode_v7_batch_proof(&bytes)?;
      if proof.to_bytes()? != bytes {
        return Err("noncanonical v7 proof".into());
      }
      backend.verify_batch(&[claim], &proof)?;
      println!("verified v7 aggregation proof (artifact {artifact})");
      return Ok(());
    }
    if mode != "execute" && mode != "prove" {
      return Err("use cases, execute, prove or verify for ix_aggr_v7".into());
    }
    let hints = stark_verifier::prepare(&program, &invocation.streams)?;
    let record = hints.execute(V7_AGGR_ENTRY, args.clone())?;
    if !record.output.is_empty() {
      return Err("aggregation must return unit".into());
    }
    if mode == "execute" {
      println!("accepted v7 aggregation invocation");
      return Ok(());
    }
    let out = Path::new(cli.get(4).ok_or("missing output directory")?);
    if cli.len() != 5 {
      return Err("v7 fixture proving takes PACKAGE INPUT OUTPUT".into());
    }
    let backend = V7Backend::for_batch(&plan, params)?;
    let claim = backend.claim(V7_AGGR_ENTRY, &args, &[])?;
    let layout = backend.cell_budget_layout(&record, 350_000_000, 1 << 21)?;
    let run = backend.prove_incremental(
      &record,
      V7_AGGR_ENTRY,
      &args,
      &[],
      &layout,
      V7Retention::DropAll,
      false,
    )?;
    let claims = [claim];
    backend.verify_batch(&claims, &run.proof)?;
    std::fs::create_dir_all(out)?;
    std::fs::write(out.join("proof.bin"), run.proof.to_bytes()?)?;
    std::fs::write(
      out.join("key.bin"),
      v7_vk_to_bytes(backend.system(), params)?,
    )?;
    std::fs::write(
      out.join("claims.bin"),
      stark_verifier::claims_bytes(&claims),
    )?;
    stark_verifier::Invocation {
      entry: invocation.entry,
      args: invocation.args,
      streams: Default::default(),
    }
    .store(&out.join("public.ixi"))?;
    println!("proved and self-verified v7 aggregation fixture");
    return Ok(());
  }
  if ![
    "MultiStark::verify_multi_stark_proof",
    "MultiStark::ix_aggr",
    stark_verifier::aggregation::RANGE_LEAF_ENTRY,
    stark_verifier::aggregation::WRAP_IXVM_ENTRY,
    stark_verifier::aggregation::WRAP_AGGREGATE_ENTRY,
    stark_verifier::compress_wrap::ENTRY,
  ]
  .contains(&invocation.entry.as_str())
    || invocation.args.len() != 16
  {
    return Err(
      "expected a recursive entrypoint with sixteen public digest words".into(),
    );
  }
  let args = program.field().decode(&invocation.args)?;
  if mode == "verify" {
    let plan = TracePlan::new(&program, trace)?;
    let backend =
      Backend::for_batch_verification(&plan, Parameters::default())?;
    let bytes = std::fs::read(cli.get(4).ok_or("missing proof")?)?;
    let proof = aiur::trace::stark::decode_batch_proof(&bytes)?;
    if proof.to_bytes()? != bytes {
      return Err("noncanonical or trailing proof bytes".into());
    }
    backend.verify_batch(&invocation.entry, &args, &[], &proof)?;
    println!("verified recursive proof (artifact {artifact})");
    return Ok(());
  }
  let options = Options::read(cli.get(7), cli.get(5), cli.get(6))?;
  let before_setup = aiur::trace::stark::planning::resident_memory();
  let trace_plan = if mode == "execute" || mode == "test" {
    None
  } else {
    Some(TracePlan::new(&program, trace)?)
  };
  let backend = trace_plan
    .as_ref()
    .map(|plan| {
      if mode == "plan" {
        Backend::for_planning(plan, Parameters::default(), options.device)
      } else {
        Backend::for_batch_on_device(
          plan,
          Parameters::default(),
          options.device,
        )
      }
    })
    .transpose()?;
  if let Some(backend) = &backend {
    let static_resident = artifact_resident.saturating_add(
      aiur::trace::stark::planning::resident_memory()
        .saturating_sub(before_setup),
    );
    let fixed = backend.plan_fixed(&options, static_resident)?;
    if !fixed.fits {
      let out = Path::new(cli.get(4).ok_or("missing output directory")?);
      std::fs::create_dir_all(out)?;
      let report = serde_json::json!({"plan":fixed, "can_split":false, "verified":false,
        "error":"budget is below the estimated artifact and fixed-table floor"});
      std::fs::write(
        out.join("report.json"),
        serde_json::to_vec_pretty(&report)?,
      )?;
      println!("{report}");
      if mode == "plan" {
        return Ok(());
      }
      std::process::exit(75);
    }
  }
  let hints = stark_verifier::prepare(&program, &invocation.streams)?;
  let start = Instant::now();
  let record = hints.execute(&invocation.entry, args.clone())?;
  let execute = start.elapsed().as_secs_f64();
  if !record.output.is_empty() {
    return Err("verifier returned a non-unit value".into());
  }
  eprintln!(
    "recursive bytecode verified in {:.3}s ({} queries, {} instructions)",
    start.elapsed().as_secs_f64(),
    record.queries.len(),
    record.instructions
  );
  if mode == "execute" {
    return Ok(());
  }
  if mode == "test" {
    for i in [0, 8] {
      let mut wrong = args.clone();
      wrong[i] += Val::ONE;
      if hints.execute(&invocation.entry, wrong).is_ok() {
        return Err("accepted wrong public digest".into());
      }
    }
    for channel in [0, 1, 2] {
      let mut wrong = invocation.streams.clone();
      let stream = wrong.0.iter_mut().find(|s| s.channel == channel).unwrap();
      // Truncation tests full consumption / bounds without inducing giant
      // adversarial count allocations in the honest interpreter.
      stream.values.pop();
      if stark_verifier::prepare(&program, &wrong)?
        .execute(&invocation.entry, args.clone())
        .is_ok()
      {
        return Err(format!("accepted truncated stream {channel}").into());
      }
    }
    if invocation.entry == stark_verifier::compress_wrap::ENTRY {
      for channel in [1, 2] {
        let mut wrong = invocation.streams.clone();
        let stream = wrong.0.iter_mut().find(|s| s.channel == channel).unwrap();
        let byte =
          stream.values.last_mut().ok_or("empty wrapper input stream")?;
        *byte ^= 1;
        if stark_verifier::prepare(&program, &wrong)?
          .execute(&invocation.entry, args.clone())
          .is_ok()
        {
          return Err(
            format!("accepted altered wrapper input stream {channel}").into(),
          );
        }
      }
    }
    let proof_bytes: Vec<_> = invocation
      .streams
      .0
      .iter()
      .find(|s| s.channel == 0)
      .unwrap()
      .values
      .iter()
      .map(|&v| u8::try_from(v).unwrap())
      .collect();
    let base_proof = aiur::trace::stark::decode_batch_proof(&proof_bytes)?;
    let mut corrupted_opening = base_proof.clone();
    corrupted_opening.proofs[0].stage_1_opened_values[0][0][0] +=
      multi_stark::types::ExtVal3::ONE;
    let mut widened_row = base_proof.clone();
    widened_row.proofs[0].stage_1_opened_values[0][0]
      .push(multi_stark::types::ExtVal3::ZERO);
    let mut tampered_claim = base_proof.clone();
    tampered_claim.preamble.headers[0].claims[0][0] += Val::ONE;
    let mut over_row_bound = base_proof.clone();
    over_row_bound.preamble.headers[0].log_degrees[0] = 40;
    for (label, bad_proof) in [
      ("corrupted opening", corrupted_opening),
      ("widened opening row", widened_row),
      ("tampered shard claim", tampered_claim),
      ("log_degree above 2^39 row bound", over_row_bound),
    ] {
      let mut wrong = invocation.streams.clone();
      let stream = wrong.0.iter_mut().find(|s| s.channel == 0).unwrap();
      stream.values =
        bad_proof.to_bytes()?.into_iter().map(u64::from).collect();
      if stark_verifier::prepare(&program, &wrong)?
        .execute(&invocation.entry, args.clone())
        .is_ok()
      {
        return Err(format!("accepted {label}").into());
      }
    }
    let key_bytes: Vec<_> = invocation
      .streams
      .0
      .iter()
      .find(|s| s.channel == 1)
      .unwrap()
      .values
      .iter()
      .map(|&v| u8::try_from(v).unwrap())
      .collect();
    let (mut bad_system, cp, fp) = stark_key::from_bytes(&key_bytes)?;
    bad_system.circuits[0].preprocessed_height = 2;
    let bad_key = stark_key::to_bytes(&bad_system, cp, fp);
    let mut wrong_streams = invocation.streams.clone();
    wrong_streams.0.iter_mut().find(|s| s.channel == 1).unwrap().values =
      bad_key.iter().map(|&b| u64::from(b)).collect();
    let wrong_args = if invocation.entry == stark_verifier::compress_wrap::ENTRY
    {
      let claim_bytes = invocation
        .streams
        .0
        .iter()
        .find(|s| s.channel == 2)
        .ok_or("missing root claims stream")?
        .values
        .iter()
        .map(|&word| u8::try_from(word))
        .collect::<Result<Vec<_>, _>>()?;
      let claims = stark_verifier::compress_wrap::decode_claims(&claim_bytes)?;
      let statement = stark_verifier::compress_wrap::Statement::new(
        *blake3::hash(&bad_key).as_bytes(),
        &claims,
      );
      program.field().decode(&statement.arguments())?
    } else {
      let mut wrong_args =
        program.field().decode(&stark_verifier::digest_words(&bad_key))?;
      wrong_args.extend_from_slice(&args[8..]);
      wrong_args
    };
    if stark_verifier::prepare(&program, &wrong_streams)?
      .execute(&invocation.entry, wrong_args)
      .is_ok()
    {
      return Err("accepted mismatched fixed-table height".into());
    }
    println!(
      "honest proof accepted; wrong public digests, truncated streams, corrupted/widened openings, tampered claims, row-bound overflow and fixed-height mismatch rejected"
    );
    if invocation.entry == stark_verifier::compress_wrap::ENTRY {
      println!(
        "nonzero reserved prefix, changed statement digest and altered root key/claims streams rejected by Aiur execution"
      );
    }
    return Ok(());
  }
  drop(invocation.streams);
  let backend = backend.ok_or("missing proving backend")?;
  let out = Path::new(cli.get(4).ok_or("missing output directory")?);
  std::fs::create_dir_all(out)?;
  let batch = backend.plan_batch(&record, &options)?;
  let mut report = serde_json::json!({"plan":batch, "artifact_digest":artifact.to_string(), "execution_seconds":execute,
    "storage":record.storage_usage(),
    "queries":record.queries.len(), "instructions":record.instructions, "verified":false});
  std::fs::write(out.join("report.json"), serde_json::to_vec_pretty(&report)?)?;
  if mode == "plan" {
    println!("{}", report);
    return Ok(());
  }
  if !batch.fits {
    eprintln!(
      "recursive proving estimate exceeds budget; see {}",
      out.join("report.json").display()
    );
    std::process::exit(75);
  }
  let layout = batch
    .layout
    .as_ref()
    .ok_or("the proving plan has no incremental layout")?;
  write_json(&out.join("layout.json"), layout)?;
  let result = backend.prove_incremental_timed(
    &record,
    &invocation.entry,
    &args,
    &[],
    layout,
    batch.retention(),
    batch.pipelined,
  );
  drop(record);
  drop(hints);
  let run = result?;
  let proof = run.proof;
  let key = backend.verifying_key_bytes()?;
  let claims = stark_verifier::claims_bytes(&[backend.claim(
    &invocation.entry,
    &args,
    &[],
  )?]);
  let bytes = proof.to_bytes()?;
  std::fs::write(out.join("proof.bin"), &bytes)?;
  std::fs::write(out.join("key.bin"), &key)?;
  std::fs::write(out.join("claims.bin"), &claims)?;
  aiur::library::io::Invocation {
    entry: invocation.entry,
    args: invocation.args,
    streams: Default::default(),
  }
  .store(&out.join("public.ixi"))?;
  report["verified"] = true.into();
  report["trace_seconds"] = run.trace_seconds.into();
  report["proving_seconds"] = run.proving_seconds.into();
  report["population"] = serde_json::to_value(&run.population)?;
  report["peak_rss_bytes"] =
    aiur::trace::stark::planning::peak_resident_memory().into();
  report["proof_bytes"] = bytes.len().into();
  report["shards"] = proof.proofs.len().into();
  std::fs::write(out.join("report.json"), serde_json::to_vec_pretty(&report)?)?;
  stark_verifier::invocation(&key, &claims, &bytes)
    .store(&out.join("input.ixi"))?;
  println!(
    "outer proof verified: {} bytes, {} shards",
    bytes.len(),
    proof.proofs.len()
  );
  Ok(())
}

/// Produce range advice, never a verification result. The controller verifies
/// the source proof before calling this; the Aiur range circuit checks it again.
fn ranges(cli: &[String]) -> Result<(), Box<dyn Error>> {
  use stark_key::range::{
    preamble_bytes, proofs_slice_bytes, range_residual, range_statement,
  };
  let bytes = std::fs::read(cli.get(2).ok_or("missing proof")?)?;
  let proof = aiur::trace::stark::decode_batch_proof(&bytes)?;
  if proof.to_bytes()? != bytes || proof.proofs.is_empty() {
    return Err("noncanonical, empty or trailing proof bytes".into());
  }
  if cli[1] == "inspect" {
    println!("{}", serde_json::json!({"shards":proof.proofs.len()}));
    return Ok(());
  }
  let out = Path::new(cli.get(3).ok_or("missing output directory")?);
  let size: usize = cli.get(4).ok_or("missing range size")?.parse()?;
  if size == 0 {
    return Err("range size must be positive".into());
  }
  std::fs::create_dir_all(out)?;
  let preamble = preamble_bytes(&proof)?;
  let digest = ix_common::address::Address::hash(&preamble);
  std::fs::write(out.join("preamble.bin"), preamble)?;
  let mut specs = Vec::new();
  let mut layer = Vec::new();
  for lo in (0..proof.proofs.len()).step_by(size) {
    let hi = lo.saturating_add(size).min(proof.proofs.len());
    let id = specs.len();
    std::fs::write(
      out.join(format!("{id}.proofs")),
      proofs_slice_bytes(&proof, lo, hi)?,
    )?;
    layer.push((id, lo, hi));
    specs.push(serde_json::json!({"lo":lo, "hi":hi, "children":[]}));
  }
  while layer.len() > 1 {
    let mut next = Vec::new();
    for pair in layer.chunks(2) {
      let [(left, lo, _), (right, _, hi)] = pair else {
        next.push(pair[0]);
        continue;
      };
      let id = specs.len();
      next.push((id, *lo, *hi));
      specs
        .push(serde_json::json!({"lo":lo, "hi":hi, "children":[left,right]}));
    }
    layer = next;
  }
  for (id, spec) in specs.iter().enumerate() {
    let lo = usize::try_from(spec["lo"].as_u64().unwrap())?;
    let hi = usize::try_from(spec["hi"].as_u64().unwrap())?;
    if proof.proofs[lo..hi]
      .iter()
      .any(|p| p.intermediate_accumulators.is_empty())
    {
      return Err("range contains a shard without accumulators".into());
    }
    std::fs::write(
      out.join(format!("{id}.statement")),
      range_statement(
        digest.as_bytes(),
        lo,
        hi,
        range_residual(&proof, lo, hi),
      ),
    )?;
  }
  std::fs::write(out.join("ranges.json"), serde_json::to_vec_pretty(&specs)?)?;
  Ok(())
}

/// Instance statistics of a proof under its key, as JSON for
/// `lake exe fri-security`: the key's parameters and, for every active circuit
/// of every shard, its trace height and the widths, constraints and lookups
/// the soundness bounds need. Shards are separate FRI instances, so listing
/// each one's circuits also charges the union bound over shards.
fn statistics(cli: &[String]) -> Result<(), Box<dyn Error>> {
  use aiur::trace::stark::VerifyingKey;
  // Reports on any key, including weak ones, and trusts none.
  let key = VerifyingKey::from_bytes_below_floor(&std::fs::read(
    cli.get(2).ok_or("usage: stark-verifier statistics KEY PROOF")?,
  )?)?;
  let bytes = std::fs::read(cli.get(3).ok_or("missing proof")?)?;
  let proof = aiur::trace::stark::decode_batch_proof(&bytes)?;
  if proof.to_bytes()? != bytes {
    return Err("noncanonical or trailing proof bytes".into());
  }
  let (cp, fp) = (key.commitment_parameters(), key.fri_parameters());
  let mut circuits = vec![];
  for header in &proof.preamble.headers {
    let mut heights = header.log_degrees.iter();
    for (circuit, &active) in key.system().circuits.iter().zip(&header.active) {
      if !active {
        continue;
      }
      let log = heights.next().ok_or("missing trace height")?;
      circuits.push(serde_json::json!({
        "main": circuit.main_width, "pre": circuit.preprocessed_width,
        "height": 1u64 << log, "lookups": circuit.num_lookups,
        "stage2": circuit.stage_2_width, "group": circuit.lookup_group_size,
        "max_degree": circuit.max_constraint_degree,
        "zeros": circuit.graph.zeros.len(),
        "max_lookup_width": circuit.graph.lookups.iter()
          .map(|l| l.args.len()).max().unwrap_or(0),
      }));
    }
  }
  println!(
    "{}",
    serde_json::json!({
      "log_blowup": cp.log_blowup, "cap": cp.cap_height,
      "num_queries": fp.num_queries, "commit_pow": fp.commit_proof_of_work_bits,
      "query_pow": fp.query_proof_of_work_bits, "max_log_arity": fp.max_log_arity,
      "shards": proof.proofs.len(), "proof_bytes": bytes.len(),
      "circuits": circuits,
    })
  );
  Ok(())
}

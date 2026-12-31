//! Prove and verify one invocation of a program lowered from IxCC's first-order
//! IR (the execution package `ixcc-aiur -o PACKAGE.ixa` writes), on the CPU
//! prover with the default parameters, and check that the verifier refuses
//! the same proof under a changed claim, and a proof made for a changed output.
//!
//! This is `prove.rs` with the host advice a lowered program reads: the
//! `UInt32` and `UInt64` libraries' byte decompositions, `ixcc.divmod`,
//! `ixcc.divmod64`, and universal Tier-2 `ixcc.guess.<fn>` advice. The package
//! carries no hint data. Nothing here is on the verifier's side: the verifier
//! reads the compiled circuits and the public call alone.
//!
//! By default, proofs are generated in standalone mode (`Backend::new`).
//! Pass `--batch` to prove in batch mode (`Backend::for_batch`, Protocol v6
//! `Fp^3`, `FriBatching::Tensor`, `MEMSEG = 16`), matching `ix_aggr`'s batch
//! proof verification envelope, and optionally `--vk VK.bin` to write the
//! canonical verifying key bytes.
//!
//! When the run asked for `ixcc.divmod64`, the controls also re-execute the
//! invocation under three wrong answers on that channel (a quotient one too
//! large with the true remainder; one too small with the remainder plus the
//! divisor; one too large with the remainder minus the divisor, wrapping),
//! and require each execution to fail.
//!
//! `--args N,N,...` replaces the package's arguments (one compiled program,
//! several invocations). `--advice ADVICE.ixa` loads the unmodified pre-guess
//! bytecode package (`ixcc-aiur --advice-out ADVICE.ixa`) to automatically
//! answer every `"ixcc.guess.<fn>"` channel with zero per-function hardcoding.
//! `--tamper-hint CHANNEL` intentionally corrupts the advice for `CHANNEL` to
//! verify wrong-hint rejection directly. `--no-controls` skips the reference
//! trace check and the negative controls, for measurements: the report's times,
//! rows and peak memory are then of executing, proving and verifying alone.
//! `--pin PIN.json` checks the pin `ixcc-aiur` wrote beside the package (the
//! BLAKE3 of the file, and of the compiled program alone) before anything else,
//! and refuses the package on a mismatch.
use aiur::field::FieldBackend;
use aiur::{
  artifact::{
    self, Digest, EXECUTION_MAGIC, ExecutionPackage, PACKAGE_MAGIC, Package,
  },
  bytecode::{Program, Type},
  hints::{HintChannels, HintEntry},
  library::{
    advice::{Advice, ReadChannelObserver},
    io::{Invocation, StreamAdvice, Streams},
    ixcc::{DIVMOD64, divmod_u64},
  },
  maps::MapOverrides,
  trace::{
    TracePlan,
    stark::{Backend, BatchProof, Parameters, Proof, VerifyingKey, planning},
  },
};
use multi_stark::{p3_field::PrimeField64, p3_matrix::Matrix};
use serde_json::json;
use std::{
  error::Error,
  sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
  },
  time::Instant,
};

/// Wrong `ixcc.divmod64` answers, each from the true quotient and remainder.
type Lie = fn(u64, u64) -> (u64, u64);
const LIES: [(&str, Lie); 3] = [
  ("q+1, r", |x, y| {
    let (q, r) = divmod_u64(x, y);
    (q.wrapping_add(1), r)
  }),
  ("q-1, r+y", |x, y| {
    let (q, r) = divmod_u64(x, y);
    (q.wrapping_sub(1), r.wrapping_add(y))
  }),
  ("q+1, r-y", |x, y| {
    let (q, r) = divmod_u64(x, y);
    (q.wrapping_add(1), r.wrapping_sub(y))
  }),
];

const USAGE: &str = "usage: ixcc_prove PACKAGE.ixa [PROOF.bin] [REPORT.json] \
                     [--batch] [--vk VK.bin] [--args N,N,...] \
                     [--ixvm-io INPUT.ixi] [--advice ADVICE.ixa] \
                     [--tamper-hint CHANNEL] [--no-controls] [--exec-only] [--pin PIN.json]";

#[derive(Clone, Debug, PartialEq, Eq)]
struct Config {
  package_path: String,
  proof_path: Option<String>,
  report_path: Option<String>,
  vk_path: Option<String>,
  override_args: Option<Vec<u64>>,
  ixvm_io_path: Option<String>,
  advice_path: Option<String>,
  tamper_hint: Option<String>,
  controls: bool,
  exec_only: bool,
  pin_path: Option<String>,
  batch: bool,
}

fn parse_args<I>(raw: I) -> Result<Config, Box<dyn Error>>
where
  I: IntoIterator<Item = String>,
{
  let mut positional = Vec::new();
  let mut override_args: Option<Vec<u64>> = None;
  let mut ixvm_io_path: Option<String> = None;
  let mut advice_path: Option<String> = None;
  let mut tamper_hint: Option<String> = None;
  let mut controls = true;
  let mut exec_only = false;
  let mut pin_path: Option<String> = None;
  let mut vk_path: Option<String> = None;
  let mut batch = false;
  let mut raw = raw.into_iter();
  while let Some(arg) = raw.next() {
    match arg.as_str() {
      "--args" => {
        let list = raw.next().ok_or("--args needs a comma-separated list")?;
        override_args = Some(
          list
            .split(',')
            .filter(|word| !word.is_empty())
            .map(str::parse)
            .collect::<Result<_, _>>()?,
        );
      },
      "--ixvm-io" => {
        ixvm_io_path = Some(raw.next().ok_or("--ixvm-io needs an INPUT.ixi")?);
      },
      "--advice" => {
        advice_path = Some(raw.next().ok_or("--advice needs a path")?);
      },
      "--tamper-hint" => {
        tamper_hint =
          Some(raw.next().ok_or("--tamper-hint needs a channel name")?);
      },
      "--no-controls" => controls = false,
      "--exec-only" => {
        exec_only = true;
        controls = false;
      },
      "--pin" => pin_path = Some(raw.next().ok_or("--pin needs a file")?),
      "--batch" => batch = true,
      "--vk" => vk_path = Some(raw.next().ok_or("--vk needs a path")?),
      _ => positional.push(arg),
    }
  }
  if vk_path.is_some() && !batch {
    return Err("--vk requires --batch".into());
  }
  let package_path = positional.get(1).ok_or(USAGE)?.clone();
  Ok(Config {
    package_path,
    proof_path: positional.get(2).cloned(),
    report_path: positional.get(3).cloned(),
    vk_path,
    override_args,
    ixvm_io_path,
    advice_path,
    tamper_hint,
    controls,
    exec_only,
    pin_path,
    batch,
  })
}

fn register_ixvm_streams(
  field: aiur::field::NativeField<multi_stark::types::Val>,
  streams: &Streams,
  observer: Option<Arc<ReadChannelObserver>>,
  channels: &mut HintChannels<multi_stark::types::Val>,
) -> Result<Vec<HintEntry>, String> {
  let advice = Advice::from_streams(field, streams)?;
  if let Some(observer) = observer {
    advice.register_read_observed::<1>(
      "ixvm.io.read",
      true,
      observer,
      channels,
    )?;
  } else {
    advice.register_read::<1>("ixvm.io.read", true, channels)?;
  }
  let address = Type::Tuple { items: vec![Type::Field; 32] };
  let address_key = Type::Tuple { items: vec![Type::Field, address] };
  let mut data = advice.metadata(
    "ixvm.io.info",
    &address_key,
    None,
    |channel, _| [1, 2, 4, 5, 6, 7].contains(&channel),
    false,
  )?;
  data.extend(advice.metadata(
    "ixvm.io.claim",
    &Type::Tuple { items: vec![Type::Field; 16] },
    Some(0),
    |channel, _| channel == 0,
    false,
  )?);
  data.extend(advice.metadata(
    "ixvm.io.tag",
    &address_key,
    None,
    |channel, _| channel == 3,
    true,
  )?);
  Ok(data)
}

fn load_advice_program(
  path: &str,
) -> Result<(Program, Digest), Box<dyn Error>> {
  let (raw_bytes, digest) = artifact::read(path.as_ref())?;
  let package = if raw_bytes.starts_with(PACKAGE_MAGIC) {
    Package::decode(&raw_bytes)
      .map_err(|e| format!("invalid advice package {path}: {e}"))?
  } else if raw_bytes.starts_with(EXECUTION_MAGIC) {
    ExecutionPackage::decode(&raw_bytes)
      .map_err(|e| format!("invalid advice execution package {path}: {e}"))?
      .package
  } else {
    return Err(format!(
      "unrecognized advice artifact magic in {path} (expected IXAIURP\\0 or IXAIURX\\0)"
    )
    .into());
  };
  Ok((package.program, digest))
}

/// Peak resident set size of this process in kilobytes, where the platform
/// reports it.
fn peak_rss_kb() -> Option<u64> {
  let status = std::fs::read_to_string("/proc/self/status").ok()?;
  let line = status.lines().find(|line| line.starts_with("VmHWM:"))?;
  line.split_whitespace().nth(1)?.parse().ok()
}

/// The compiled program alone, as `ixcc-aiur` hashes it for the pin: a
/// package with the file's program and no trace section.
fn program_only(program: &Program) -> Vec<u8> {
  Package { program: program.clone(), trace: None }.encode()
}

/// Whether `program` (a package without a trace section) is, up to its last
/// byte (the trace option's tag), the embedded package's prefix in `file`.
fn embedded(file: &[u8], program: &[u8]) -> bool {
  let Some((_, prefix)) = program.split_last() else { return false };
  let Some(start) =
    file.windows(PACKAGE_MAGIC.len()).take(32).position(|w| w == PACKAGE_MAGIC)
  else {
    return false;
  };
  file.get(start..start + prefix.len()) == Some(prefix)
}

/// Goldilocks depth-acyclicity ceiling at `cfg.bits = 24`: `2^39` logical rows.
const GOLDILOCKS_MAX_ROW_CAP: u64 = 1u64 << 39;

/// Validate `S8-04` parametric `row_cap` metadata inside a `.ixa.pin.json` object.
/// When `certified_build == true`, requires `certified_artifact == true`,
/// `static_hfuel_ok == true`, and `1 <= row_cap <= 2^39`.
fn check_pin_row_cap_metadata(
  pin_path: &str,
  pin: &serde_json::Value,
) -> Result<Option<u64>, String> {
  let certified_build = pin["certified_build"].as_bool().unwrap_or(false);
  let row_cap = match pin.get("row_cap") {
    None | Some(serde_json::Value::Null) => {
      if certified_build {
        return Err(format!(
          "pin {pin_path}: certified_build=true requires pinned row_cap (1..={GOLDILOCKS_MAX_ROW_CAP})"
        ));
      }
      None
    },
    Some(v) => {
      let rc = v.as_u64().ok_or_else(|| {
        format!("pin {pin_path}: row_cap must be a non-negative integer")
      })?;
      if rc == 0 || rc > GOLDILOCKS_MAX_ROW_CAP {
        return Err(format!(
          "pin {pin_path}: row_cap {rc} out of certified Goldilocks range 1..={GOLDILOCKS_MAX_ROW_CAP}"
        ));
      }
      Some(rc)
    },
  };
  if certified_build {
    if pin["certified_artifact"].as_bool() != Some(true) {
      return Err(format!(
        "pin {pin_path}: certified_build=true requires certified_artifact=true"
      ));
    }
    if pin["static_hfuel_ok"].as_bool() != Some(true) {
      return Err(format!(
        "pin {pin_path}: certified_build=true requires static_hfuel_ok=true"
      ));
    }
  }
  Ok(row_cap)
}

/// Enforce the pinned `S8-04` `row_cap` against both executed logical queries and
/// total padded STARK rows.
fn check_row_cap(
  pinned_row_cap: Option<u64>,
  logical_rows: usize,
  padded_rows: usize,
) -> Result<(), String> {
  if let Some(cap) = pinned_row_cap {
    let logical = u64::try_from(logical_rows).unwrap_or(u64::MAX);
    if logical > cap {
      return Err(format!(
        "S8-04 row_cap refused: logical rows {logical} exceed pinned row_cap {cap}"
      ));
    }
    let padded = u64::try_from(padded_rows).unwrap_or(u64::MAX);
    if padded > cap {
      return Err(format!(
        "S8-04 row_cap refused: padded trace rows {padded} exceed pinned row_cap {cap}"
      ));
    }
  }
  Ok(())
}

/// Check the pin `ixcc-aiur` wrote beside a package (`PACKAGE.ixa.pin.json`)
/// against the file's bytes, before anything is decoded for proving: the
/// BLAKE3 of the whole file (`package_blake3`), the BLAKE3 of the compiled
/// program alone (`program_blake3`), recomputed from the decoded program whose
/// bytes must also be the file's own, and (for `S8-04`) the pinned `row_cap` /
/// `static_hfuel_ok` provenance. Any mismatch refuses.
fn check_pin(
  pin_path: &str,
  file: &[u8],
  digest: Digest,
) -> Result<serde_json::Value, Box<dyn Error>> {
  let pin: serde_json::Value =
    serde_json::from_slice(&std::fs::read(pin_path)?)?;
  let pinned = |key: &str| -> Result<Digest, String> {
    let hex =
      pin[key].as_str().ok_or_else(|| format!("pin {pin_path}: no {key}"))?;
    Digest::from_hex(hex)
  };
  let package_pin = pinned("package_blake3")?;
  let program_pin = pinned("program_blake3")?;
  let mut mismatches = Vec::new();
  if digest != package_pin {
    mismatches
      .push(format!("package_blake3: file {digest}, pin {package_pin}"));
  }
  // The program check also runs when the file's digest already differs, so
  // that the refusal says which parts differ.
  let decoded_program = if file.starts_with(PACKAGE_MAGIC) {
    Package::decode(file).map(|pkg| pkg.program)
  } else if file.starts_with(EXECUTION_MAGIC) {
    ExecutionPackage::decode(file).map(|exec| exec.package.program)
  } else {
    Err(
      "unrecognized artifact magic (expected IXAIURP\\0 or IXAIURX\\0)".into(),
    )
  };
  match decoded_program {
    Ok(prog) => {
      let program = program_only(&prog);
      let program_digest = Digest::of(&program);
      if program_digest != program_pin {
        mismatches.push(format!(
          "program_blake3: file {program_digest}, pin {program_pin}"
        ));
      }
      if !embedded(file, &program) {
        mismatches.push(
          "program_blake3: the re-encoded program is not the file's bytes"
            .into(),
        );
      }
    },
    Err(error) => mismatches
      .push(format!("program_blake3: the file does not decode ({error})")),
  }
  let row_cap = match check_pin_row_cap_metadata(pin_path, &pin) {
    Ok(rc) => rc,
    Err(err) => {
      mismatches.push(err);
      None
    },
  };
  if !mismatches.is_empty() {
    return Err(
      format!("pin {pin_path} refused: {}", mismatches.join("; ")).into(),
    );
  }
  Ok(json!({
    "pin": pin_path,
    "package_blake3": package_pin.to_string(),
    "program_blake3": program_pin.to_string(),
    "row_cap": row_cap,
    "checked": true,
  }))
}

enum ProvedEnvelope {
  ExecOnly,
  Standalone {
    proof: Box<Proof>,
  },
  Batch {
    proof: Box<BatchProof>,
    vk: Box<VerifyingKey>,
    vk_bytes: Vec<u8>,
    vk_digest: Digest,
    claim: Vec<u64>,
    shards: usize,
    memseg_messages: usize,
  },
}

fn run(config: &Config) -> Result<serde_json::Value, Box<dyn Error>> {
  let path = &config.package_path;
  let controls = config.controls;
  let total = Instant::now();
  let start = Instant::now();
  let (raw_bytes, digest) = artifact::read(path.as_ref())?;
  let pin = match &config.pin_path {
    Some(pin_path) => check_pin(pin_path, &raw_bytes, digest)?,
    None => serde_json::Value::Null,
  };
  let pinned_row_cap = pin["row_cap"].as_u64();
  let (package, embedded_args, embedded_hints, kind) = if raw_bytes
    .starts_with(PACKAGE_MAGIC)
  {
    let pkg = Package::decode(&raw_bytes)
      .map_err(|e| format!("invalid program package {path}: {e}"))?;
    (pkg, Vec::new(), Vec::new(), "program")
  } else if raw_bytes.starts_with(EXECUTION_MAGIC) {
    let exec = ExecutionPackage::decode(&raw_bytes)
      .map_err(|e| format!("invalid execution package {path}: {e}"))?;
    (exec.package, exec.args, exec.hints, "execution")
  } else {
    return Err(format!(
      "unrecognized artifact magic in {path} (expected IXAIURP\\0 or IXAIURX\\0)"
    )
    .into());
  };
  drop(raw_bytes);
  eprintln!("artifact {path} ({kind}): blake3 {digest}");
  let (program, trace) = package.traced()?;
  let fn_meta: Vec<(String, String)> = program
    .functions
    .iter()
    .map(|f| {
      let chip = trace
        .functions
        .iter()
        .find(|p| p.name == f.name)
        .map_or_else(|| f.name.clone(), |p| p.chip.clone());
      (f.name.clone(), chip)
    })
    .collect();
  let mut program = program.check_field::<multi_stark::types::Val>()?;
  program.track_depth(&trace)?;
  let field = program.field();
  let ixvm_io = match &config.ixvm_io_path {
    Some(p) => Some(Invocation::load(p.as_ref())?),
    None => None,
  };
  let resolved_args = if let Some(over) = &config.override_args {
    over.as_slice()
  } else if !embedded_args.is_empty() {
    embedded_args.as_slice()
  } else if let Some(io) = &ixvm_io {
    io.args.as_slice()
  } else {
    &[]
  };
  let address = field.decode(resolved_args)?;
  let divmod64_counter = Arc::new(AtomicUsize::new(0));
  let counter = divmod64_counter.clone();
  let mut channels = HintChannels::new();
  aiur::library::u32::register(&mut channels, field)?;
  aiur::library::u64::register(&mut channels, field)?;
  aiur::library::ixcc::register_divmod(&mut channels, field)?;
  aiur::library::ixcc::register_divmod64_with(
    &mut channels,
    field,
    move |x, y| {
      counter.fetch_add(1, Ordering::Relaxed);
      divmod_u64(x, y)
    },
  )?;
  let read_observer = Arc::new(ReadChannelObserver::new());
  let mut hint_data = embedded_hints.clone();
  if let Some(io) = &ixvm_io {
    hint_data.extend(register_ixvm_streams(
      field,
      &io.streams,
      Some(Arc::clone(&read_observer)),
      &mut channels,
    )?);
  }
  let mut advice_digest: Option<Digest> = None;
  let mut advice_raw_program: Option<Program> = None;
  let mut guess_channels: Vec<String> = Vec::new();
  if let Some(adv_path) = &config.advice_path {
    let (adv_prog, adv_dig) = load_advice_program(adv_path)?;
    eprintln!("advice {adv_path}: blake3 {adv_dig}");
    advice_digest = Some(adv_dig);
    advice_raw_program = Some(adv_prog.clone());
    let checked_adv = adv_prog.check_field::<multi_stark::types::Val>()?;
    guess_channels = if let Some(ch) = &config.tamper_hint {
      let (regs, _) = aiur::library::ixcc::register_tampered_advice_program(
        &mut channels,
        &program,
        checked_adv,
        ch,
      )?;
      regs
    } else {
      aiur::library::ixcc::register_advice_program(
        &mut channels,
        &program,
        checked_adv,
      )?
    };
    if !guess_channels.is_empty() {
      eprintln!("registered guess channels: {guess_channels:?}");
    }
  } else if config.tamper_hint.is_some() {
    return Err("--tamper-hint requires --advice ADVICE.ixa".into());
  }
  let prepared = program.prepare_hint_channels(&hint_data, &channels)?;
  let mut maps = MapOverrides::new();
  aiur::library::u8::register_maps(&program, &mut maps)?;
  let hints = prepared.with_map_overrides(&maps)?;
  let plan = TracePlan::new(&program, trace)?;
  let entry =
    &program.program().entries.first().ok_or("no selected entrypoint")?.name;
  let prepare_seconds = start.elapsed().as_secs_f64();

  let parameters = Parameters::default();
  eprintln!(
    "Setting up {} circuits and committing fixed tables...",
    if config.batch {
      "batch (Protocol v6 Fp^3, MEMSEG=16)"
    } else {
      "standalone"
    }
  );
  let start = Instant::now();
  let backend = if config.batch {
    Backend::for_batch(&plan, parameters)?
  } else {
    Backend::new(&plan, parameters)?
  };
  let setup_seconds = start.elapsed().as_secs_f64();

  let start = Instant::now();
  let record = hints.execute(entry, address.clone())?;
  let execution_seconds = start.elapsed().as_secs_f64();
  let logical_rows = record.queries.len();
  check_row_cap(pinned_row_cap, logical_rows, 0)?;
  let divmod64_calls = divmod64_counter.load(Ordering::Relaxed);
  let mut fn_counts = vec![0_usize; fn_meta.len()];
  for key in record.queries.keys() {
    if let Some(count) = fn_counts.get_mut(key.function) {
      *count += 1;
    }
  }
  let function_rows: Vec<serde_json::Value> = fn_meta
    .iter()
    .enumerate()
    .filter_map(|(i, (name, chip))| {
      let rows = fn_counts[i];
      (rows > 0).then(|| json!({ "name": name, "chip": chip, "rows": rows }))
    })
    .collect();
  let public_args = plan.public_args(&record, entry, &address)?;

  let start = Instant::now();
  if controls {
    let reference =
      plan.generate_reference(&record, entry, &public_args, true)?;
    plan.check(&record, &reference, entry, &public_args)?;
  }
  let check_seconds = start.elapsed().as_secs_f64();

  let statistics = backend.statistics();
  let output = record.output.clone();

  let (
    circuits,
    rows,
    table_rows,
    rom_rows,
    program_rows,
    active,
    stage1_words,
    witness_seconds,
    prove_seconds,
    verify_seconds,
    bytes,
    envelope,
  ) = if config.batch {
    let vk_bytes = backend.verifying_key_bytes()?;
    let vk_digest = Digest::of(&vk_bytes);
    let vk = VerifyingKey::from_bytes(&vk_bytes)?;
    let batch_opts = planning::Options::default();
    let batch_plan = backend.plan_batch(&record, &batch_opts)?;
    if !batch_plan.fits {
      return Err(
        format!(
          "batch trace-shard plan does not fit host RAM budget \
         (generation peak {}, proving peak {})",
          batch_plan.generation_peak_bytes, batch_plan.proving_peak_bytes
        )
        .into(),
      );
    }
    let layout = batch_plan
      .layout
      .as_ref()
      .ok_or("batch plan has no incremental layout")?;
    let circuits: Vec<_> = statistics
      .iter()
      .zip(&batch_plan.population)
      .map(|(s, p)| {
        let mut value = serde_json::to_value(s).unwrap();
        value["height"] = json!(p.padded_rows);
        value
      })
      .collect();
    let rows: usize = batch_plan.population.iter().map(|p| p.padded_rows).sum();
    check_row_cap(pinned_row_cap, logical_rows, rows)?;
    let rows_named = |prefix: &str| -> usize {
      statistics
        .iter()
        .zip(&batch_plan.population)
        .filter(|(s, _)| s.name.starts_with(prefix))
        .map(|(_, p)| p.padded_rows)
        .sum()
    };
    let table_rows = rows_named("<table:");
    let rom_rows = rows_named("<ROM:");
    let program_rows = rows - table_rows - rom_rows;
    let active =
      batch_plan.population.iter().filter(|p| p.padded_rows > 0).count();
    let stage1_words: usize = statistics
      .iter()
      .zip(&batch_plan.population)
      .map(|(s, p)| p.padded_rows * s.stage1_width)
      .sum();
    eprintln!(
      "Proving batch ({} shard(s), {active} active circuits, {rows} rows, \
       {stage1_words} stage-1 words)...",
      layout.shards.len()
    );
    let proved = backend.prove_incremental_timed(
      &record,
      entry,
      &public_args,
      &output,
      layout,
      batch_plan.retention(),
      batch_plan.pipelined,
    )?;
    drop(record);
    let witness_seconds = proved.trace_seconds;
    let prove_seconds = proved.proving_seconds;
    let bytes = proved.proof.to_bytes()?;
    let proof = BatchProof::from_bytes(&bytes)?;
    let claim_vals = backend.claim(entry, &public_args, &output)?;
    let claim: Vec<u64> =
      claim_vals.iter().map(PrimeField64::as_canonical_u64).collect();
    let shards = proof.proofs.len();
    let memseg_messages = proof.preamble.messages.len();
    eprintln!(
      "Verifying serialized batch proof ({} bytes, {shards} shard(s), \
       {memseg_messages} MEMSEG boundary msg(s))...",
      bytes.len()
    );
    let start = Instant::now();
    backend.verify_batch(entry, &public_args, &output, &proof)?;
    vk.verify(&[claim_vals], &proof)?;
    let verify_seconds = start.elapsed().as_secs_f64();
    (
      circuits,
      rows,
      table_rows,
      rom_rows,
      program_rows,
      active,
      stage1_words,
      witness_seconds,
      prove_seconds,
      verify_seconds,
      bytes,
      ProvedEnvelope::Batch {
        proof: Box::new(proof),
        vk: Box::new(vk),
        vk_bytes,
        vk_digest,
        claim,
        shards,
        memseg_messages,
      },
    )
  } else {
    let start = Instant::now();
    let witness = backend.generate(&record, entry, &public_args)?;
    let witness_seconds = start.elapsed().as_secs_f64();
    let circuits: Vec<_> = statistics
      .iter()
      .zip(&witness.traces)
      .map(|(s, t)| {
        let mut value = serde_json::to_value(s).unwrap();
        value["height"] = json!(t.height());
        value
      })
      .collect();
    let rows: usize = witness.traces.iter().map(|t| t.height()).sum();
    check_row_cap(pinned_row_cap, logical_rows, rows)?;
    // Rows of the fixed tables and of the memory argument, apart from the
    // program's own circuits.
    let rows_named = |prefix: &str| -> usize {
      statistics
        .iter()
        .zip(&witness.traces)
        .filter(|(s, _)| s.name.starts_with(prefix))
        .map(|(_, t)| t.height())
        .sum()
    };
    let table_rows = rows_named("<table:");
    let rom_rows = rows_named("<ROM:");
    let program_rows = rows - table_rows - rom_rows;
    let active = witness.traces.iter().filter(|t| t.height() > 0).count();
    let stage1_words: usize =
      witness.traces.iter().map(|t| t.values.len()).sum();
    drop(record);
    if config.exec_only {
      eprintln!(
        "Exec-only profile: {active} active circuits ({rows} rows, {program_rows} prog, {rom_rows} rom, {stage1_words} stage-1 words)"
      );
      (
        circuits,
        rows,
        table_rows,
        rom_rows,
        program_rows,
        active,
        stage1_words,
        witness_seconds,
        0.0,
        0.0,
        Vec::new(),
        ProvedEnvelope::ExecOnly,
      )
    } else {
      eprintln!(
        "Proving {active} active circuits ({rows} rows, {stage1_words} stage-1 words)..."
      );
      let start = Instant::now();
      let proof = backend.prove(entry, &public_args, &output, witness)?;
      let prove_seconds = start.elapsed().as_secs_f64();
      let bytes = proof.to_bytes()?;
      let proof = Proof::from_bytes(&bytes)?;
      eprintln!("Verifying serialized proof ({} bytes)...", bytes.len());
      let start = Instant::now();
      backend.verify(entry, &public_args, &output, &proof)?;
      let verify_seconds = start.elapsed().as_secs_f64();
      (
        circuits,
        rows,
        table_rows,
        rom_rows,
        program_rows,
        active,
        stage1_words,
        witness_seconds,
        prove_seconds,
        verify_seconds,
        bytes,
        ProvedEnvelope::Standalone { proof: Box::new(proof) },
      )
    }
  };
  // What the run has cost up to here; the controls below are not part of it.
  let total_seconds = total.elapsed().as_secs_f64();
  let peak_rss_kb = peak_rss_kb();

  // Negative controls. For every claim that differs from the proved one in a
  // single output word or a single argument word, the verifier must refuse
  // the proof. For a changed output it must also refuse a proof that the
  // prover makes for that output from the honest execution (`forged`),
  // unless the changed output is not a value of the result type at all.
  let flip = |words: &[_], index: usize| -> Result<Vec<_>, String> {
    let mut changed = words.to_vec();
    changed[index] = field.from_u64(field.try_to_u64(changed[index])? ^ 1);
    Ok(changed)
  };
  let mut rejections = Vec::new();
  let checked_outputs = if controls { output.len() } else { 0 };
  let checked_arguments = if controls { public_args.len() } else { 0 };
  for index in 0..checked_outputs {
    let wrong = flip(&output, index)?;
    match &envelope {
      ProvedEnvelope::ExecOnly => {},
      ProvedEnvelope::Standalone { proof } => {
        match backend.verify(entry, &public_args, &wrong, proof) {
          Ok(()) => {
            return Err(
              format!("verifier accepted a wrong output (word {index})").into(),
            );
          },
          Err(error) => {
            let record = hints.execute(entry, address.clone())?;
            let witness = backend.generate(&record, entry, &public_args)?;
            let forged =
              match backend.prove(entry, &public_args, &wrong, witness) {
                Err(refused) => format!("no proof: {refused}"),
                Ok(forged) => {
                  match backend.verify(entry, &public_args, &wrong, &forged) {
                    Ok(()) => {
                      return Err(
                        format!(
                          "verifier accepted a forged output (word {index})"
                        )
                        .into(),
                      );
                    },
                    Err(rejected) => format!("rejected: {rejected}"),
                  }
                },
              };
            rejections.push(json!({
              "changed": "output", "word": index, "claimed": wrong,
              "error": error, "forged": forged,
            }));
          },
        }
      },
      ProvedEnvelope::Batch { proof, vk, .. } => {
        match backend.verify_batch(entry, &public_args, &wrong, proof) {
          Ok(()) => {
            return Err(
              format!("batch verifier accepted a wrong output (word {index})")
                .into(),
            );
          },
          Err(error) => {
            if let Ok(wrong_claim) = backend.claim(entry, &public_args, &wrong)
              && vk.verify(&[wrong_claim], proof).is_ok()
            {
              return Err(
                format!(
                  "standalone verifying key accepted a wrong output (word {index})"
                )
                .into(),
              );
            }
            let record = hints.execute(entry, address.clone())?;
            let forged_plan =
              backend.plan_batch(&record, &planning::Options::default())?;
            let layout = forged_plan
              .layout
              .as_ref()
              .ok_or("forged batch plan has no layout")?;
            let forged = match backend.prove_incremental(
              &record,
              entry,
              &public_args,
              &wrong,
              layout,
              forged_plan.retention(),
            ) {
              Err(refused) => format!("no proof: {refused}"),
              Ok(forged) => {
                match backend.verify_batch(entry, &public_args, &wrong, &forged)
                {
                  Ok(()) => {
                    return Err(
                      format!(
                        "batch verifier accepted a forged output (word {index})"
                      )
                      .into(),
                    );
                  },
                  Err(rejected) => format!("rejected: {rejected}"),
                }
              },
            };
            rejections.push(json!({
              "changed": "output", "word": index, "claimed": wrong,
              "error": error, "forged": forged,
            }));
          },
        }
      },
    }
  }
  for index in 0..checked_arguments {
    let wrong = flip(&public_args, index)?;
    match &envelope {
      ProvedEnvelope::ExecOnly => {},
      ProvedEnvelope::Standalone { proof } => {
        match backend.verify(entry, &wrong, &output, proof) {
          Ok(()) => {
            return Err(
              format!("verifier accepted a wrong argument (word {index})")
                .into(),
            );
          },
          Err(error) => rejections.push(json!({
            "changed": "argument", "word": index, "claimed": wrong, "error": error,
          })),
        }
      },
      ProvedEnvelope::Batch { proof, vk, .. } => {
        match backend.verify_batch(entry, &wrong, &output, proof) {
          Ok(()) => {
            return Err(
              format!(
                "batch verifier accepted a wrong argument (word {index})"
              )
              .into(),
            );
          },
          Err(error) => {
            if let Ok(wrong_claim) = backend.claim(entry, &wrong, &output)
              && vk.verify(&[wrong_claim], proof).is_ok()
            {
              return Err(
                format!(
                  "standalone verifying key accepted a wrong argument (word {index})"
                )
                .into(),
              );
            }
            rejections.push(json!({
              "changed": "argument", "word": index, "claimed": wrong, "error": error,
            }));
          },
        }
      },
    }
  }

  // Wrong `ixcc.divmod64` advice: the lowered program checks `q * y + r = x`
  // without overflow and `r < y` on the words, so each wrong answer must lose
  // the execution. Only when the honest run asked the channel at all.
  let mut advice_rejections = Vec::new();
  if controls && divmod64_calls > 0 {
    for (name, lie) in LIES {
      let mut bad_channels = HintChannels::new();
      aiur::library::u32::register(&mut bad_channels, field)?;
      aiur::library::u64::register(&mut bad_channels, field)?;
      aiur::library::ixcc::register_divmod(&mut bad_channels, field)?;
      aiur::library::ixcc::register_divmod64_with(
        &mut bad_channels,
        field,
        lie,
      )?;
      let mut bad_data = embedded_hints.clone();
      if let Some(io) = &ixvm_io {
        bad_data.extend(register_ixvm_streams(
          field,
          &io.streams,
          None,
          &mut bad_channels,
        )?);
      }
      if let Some(adv_raw) = &advice_raw_program {
        let checked_adv =
          adv_raw.clone().check_field::<multi_stark::types::Val>()?;
        aiur::library::ixcc::register_advice_program(
          &mut bad_channels,
          &program,
          checked_adv,
        )?;
      }
      let lying = program
        .prepare_hint_channels(&bad_data, &bad_channels)?
        .with_map_overrides(&maps)?;
      match lying.execute(entry, address.clone()) {
        Ok(_) => {
          return Err(
            format!("execution accepted a wrong {DIVMOD64} answer ({name})")
              .into(),
          );
        },
        Err(error) => advice_rejections
          .push(json!({ "advice": name, "error": error.to_string() })),
      }
    }
  }

  // Wrong-hint negative controls: for every registered `"ixcc.guess.*"`
  // channel, perturb its host advice (+1 mod p on the last word) and verify
  // that every invoked channel is rejected by the circuit's verified checker
  // (or constraint / STARK verifier if assertions are deferred).
  let mut wrong_hint_controls = Vec::new();
  if controls
    && config.tamper_hint.is_none()
    && let Some(adv_raw) = &advice_raw_program
  {
    for ch in &guess_channels {
      let mut bad_channels = HintChannels::new();
      aiur::library::u32::register(&mut bad_channels, field)?;
      aiur::library::u64::register(&mut bad_channels, field)?;
      aiur::library::ixcc::register(&mut bad_channels, field)?;
      let mut bad_data = embedded_hints.clone();
      if let Some(io) = &ixvm_io {
        bad_data.extend(register_ixvm_streams(
          field,
          &io.streams,
          None,
          &mut bad_channels,
        )?);
      }
      let checked_adv =
        adv_raw.clone().check_field::<multi_stark::types::Val>()?;
      let (_, hits) = aiur::library::ixcc::register_tampered_advice_program(
        &mut bad_channels,
        &program,
        checked_adv,
        ch,
      )?;
      let bad_hints = program
        .prepare_hint_channels(&bad_data, &bad_channels)?
        .with_map_overrides(&maps)?;
      match bad_hints.execute(entry, address.clone()) {
        Err(error) => {
          wrong_hint_controls.push(json!({
            "tampered_channel": ch,
            "invocations": hits.load(Ordering::Relaxed),
            "rejected": true,
            "stage": "execute",
            "error": error.to_string(),
          }));
        },
        Ok(bad_record) => {
          let invoked = hits.load(Ordering::Relaxed);
          if invoked == 0 {
            wrong_hint_controls.push(json!({
              "tampered_channel": ch,
              "invocations": 0,
              "rejected": false,
              "stage": "not_invoked",
            }));
          } else {
            let bad_out = bad_record.output.clone();
            let bad_public_args =
              plan.public_args(&bad_record, entry, &address)?;
            let check_err = plan
              .generate_reference(&bad_record, entry, &bad_public_args, true)
              .and_then(|reference| {
                plan.check(&bad_record, &reference, entry, &bad_public_args)
              });
            match check_err {
              Err(error) => {
                wrong_hint_controls.push(json!({
                  "tampered_channel": ch,
                  "invocations": invoked,
                  "rejected": true,
                  "stage": "trace_check",
                  "error": error,
                }));
              },
              Ok(()) => {
                let verify_result = if config.batch {
                  let bad_plan = backend
                    .plan_batch(&bad_record, &planning::Options::default())?;
                  let layout = bad_plan
                    .layout
                    .as_ref()
                    .ok_or("tampered batch plan has no layout")?;
                  backend
                    .prove_incremental(
                      &bad_record,
                      entry,
                      &bad_public_args,
                      &bad_out,
                      layout,
                      bad_plan.retention(),
                    )
                    .and_then(|p| {
                      backend.verify_batch(
                        entry,
                        &bad_public_args,
                        &bad_out,
                        &p,
                      )
                    })
                } else {
                  let bad_witness =
                    backend.generate(&bad_record, entry, &bad_public_args)?;
                  backend
                    .prove(entry, &bad_public_args, &bad_out, bad_witness)
                    .and_then(|p| {
                      backend.verify(entry, &bad_public_args, &bad_out, &p)
                    })
                };
                match verify_result {
                  Err(error) => {
                    wrong_hint_controls.push(json!({
                      "tampered_channel": ch,
                      "invocations": invoked,
                      "rejected": true,
                      "stage": "stark_verify",
                      "error": error,
                    }));
                  },
                  Ok(()) => {
                    return Err(
                      format!(
                        "circuit accepted a tampered hint on channel {ch:?} \
                       ({invoked} invocations)!"
                      )
                      .into(),
                    );
                  },
                }
              },
            }
          }
        },
      }
    }
  }
  let rejected_wrong_hints = wrong_hint_controls
    .iter()
    .filter(|entry| entry["rejected"].as_bool() == Some(true))
    .count();

  // Tampered witness-stream negative controls (for `--ixvm-io INPUT.ixi`).
  let mut stream_rejections = Vec::new();
  if controls && let Some(io) = &ixvm_io {
    for (channel, label) in [
      (0u64, "claim_stream"),
      (1u64, "tree_stream"),
      (2u64, "constant_stream"),
      (4u64, "blob_stream"),
      (5u64, "syntax_stream"),
      (6u64, "role_stream"),
      (7u64, "model_stream"),
    ] {
      let Some(first_nonempty) = io
        .streams
        .0
        .iter()
        .position(|s| s.channel == channel && !s.values.is_empty())
      else {
        continue;
      };
      let (arena_offset, stream_idx, byte_idx) =
        match read_observer.locate_stream_byte(&io.streams, channel) {
          Some(hit) => hit,
          None if channel == 0 => (0, first_nonempty, 0),
          None => {
            stream_rejections.push(json!({
              "channel": channel,
              "label": label,
              "rejected": false,
              "stage": "skipped_unqueried",
            }));
            continue;
          },
        };
      let mut bad_streams = io.streams.clone();
      bad_streams.0[stream_idx].values[byte_idx] ^= 1;
      let mut bad_channels = HintChannels::new();
      aiur::library::u32::register(&mut bad_channels, field)?;
      aiur::library::u64::register(&mut bad_channels, field)?;
      aiur::library::ixcc::register(&mut bad_channels, field)?;
      let mut bad_data = embedded_hints.clone();
      bad_data.extend(register_ixvm_streams(
        field,
        &bad_streams,
        None,
        &mut bad_channels,
      )?);
      if let Some(adv_raw) = &advice_raw_program {
        let checked_adv =
          adv_raw.clone().check_field::<multi_stark::types::Val>()?;
        aiur::library::ixcc::register_advice_program(
          &mut bad_channels,
          &program,
          checked_adv,
        )?;
      }
      let bad_hints = program
        .prepare_hint_channels(&bad_data, &bad_channels)?
        .with_map_overrides(&maps)?;
      match bad_hints.execute(entry, address.clone()) {
        Err(error) => {
          stream_rejections.push(json!({
            "channel": channel,
            "label": label,
            "offset": arena_offset,
            "rejected": true,
            "stage": "execute",
            "error": error.to_string(),
          }));
        },
        Ok(bad_record) => {
          let bad_out = bad_record.output.clone();
          let bad_public_args =
            plan.public_args(&bad_record, entry, &address)?;
          let check_err = plan
            .generate_reference(&bad_record, entry, &bad_public_args, true)
            .and_then(|reference| {
              plan.check(&bad_record, &reference, entry, &bad_public_args)
            });
          match check_err {
            Err(error) => {
              stream_rejections.push(json!({
                "channel": channel,
                "label": label,
                "offset": arena_offset,
                "rejected": true,
                "stage": "trace_check",
                "error": error,
              }));
            },
            Ok(()) => {
              let verify_result = if config.batch {
                let bad_plan = backend
                  .plan_batch(&bad_record, &planning::Options::default())?;
                let layout = bad_plan
                  .layout
                  .as_ref()
                  .ok_or("tampered batch plan has no layout")?;
                backend
                  .prove_incremental(
                    &bad_record,
                    entry,
                    &bad_public_args,
                    &bad_out,
                    layout,
                    bad_plan.retention(),
                  )
                  .and_then(|p| {
                    backend.verify_batch(entry, &bad_public_args, &bad_out, &p)
                  })
              } else {
                let bad_witness =
                  backend.generate(&bad_record, entry, &bad_public_args)?;
                backend
                  .prove(entry, &bad_public_args, &bad_out, bad_witness)
                  .and_then(|p| {
                    backend.verify(entry, &bad_public_args, &bad_out, &p)
                  })
              };
              match verify_result {
                Err(error) => {
                  stream_rejections.push(json!({
                    "channel": channel,
                    "label": label,
                    "offset": arena_offset,
                    "rejected": true,
                    "stage": "stark_verify",
                    "error": error,
                  }));
                },
                Ok(()) => {
                  return Err(format!(
                    "circuit accepted tampered {label} (channel {channel}, offset {arena_offset})!"
                  )
                  .into());
                },
              }
            },
          }
        },
      }
    }
  }

  if !config.exec_only
    && let Some(path) = &config.proof_path
    && path != "-"
  {
    std::fs::write(path, &bytes)?;
  }
  if let (Some(path), ProvedEnvelope::Batch { vk_bytes, .. }) =
    (&config.vk_path, &envelope)
  {
    std::fs::write(path, vk_bytes)?;
  }
  let mut report = json!({
      "mode": if config.exec_only { "exec_only" } else if config.batch { "batch" } else { "standalone" },
      "artifact_blake3": digest.to_string(),
      "pin": pin,
      "advice_blake3": advice_digest.map(|d| d.to_string()),
      "guess_channels": guess_channels,
      "entry": entry, "args": address, "output": output, "parameters": parameters,
      "prepare_seconds": prepare_seconds, "setup_seconds": setup_seconds,
      "execution_seconds": execution_seconds, "witness_seconds": witness_seconds,
      "check_seconds": check_seconds,
      "prove_seconds": prove_seconds, "verify_seconds": verify_seconds,
      "total_seconds": total_seconds,
      "peak_rss_kb": peak_rss_kb,
      "proof_bytes": bytes.len(), "rows": rows, "active_circuits": active,
      "program_rows": program_rows, "table_rows": table_rows,
      "rom_rows": rom_rows, "controls": controls,
      "stage1_words": stage1_words,
      "verified": !config.exec_only, "rejected_wrong_claims": rejections.len(),
      "rejections": rejections,
      "divmod64_calls": divmod64_calls,
      "rejected_wrong_advice": advice_rejections.len(),
      "advice_rejections": advice_rejections,
      "rejected_wrong_hints": rejected_wrong_hints,
      "wrong_hint_controls": wrong_hint_controls,
      "rejected_tampered_streams": stream_rejections
        .iter()
        .filter(|e| e["rejected"].as_bool() == Some(true))
        .count(),
      "stream_rejections": stream_rejections,
      "circuits": circuits,
      "function_rows": function_rows,
  });
  if let ProvedEnvelope::Batch {
    vk_bytes,
    vk_digest,
    claim,
    shards,
    memseg_messages,
    ..
  } = envelope
  {
    report["vk_blake3"] = json!(vk_digest.to_string());
    report["vk_bytes"] = json!(vk_bytes.len());
    report["claim"] = json!(claim);
    report["shards"] = json!(shards);
    report["memseg_messages"] = json!(memseg_messages);
  }
  if let Some(path) = &config.report_path {
    serde_json::to_writer_pretty(
      std::io::BufWriter::new(std::fs::File::create(path)?),
      &report,
    )?;
  }
  Ok(report)
}

fn main() -> Result<(), Box<dyn Error>> {
  let config = parse_args(std::env::args())?;
  let mut summary = run(&config)?;
  // Circuit details go in the report; stdout is a short summary.
  summary.as_object_mut().unwrap().remove("circuits");
  summary.as_object_mut().unwrap().remove("function_rows");
  println!("{}", serde_json::to_string_pretty(&summary)?);
  Ok(())
}

#[cfg(test)]
mod tests {
  use super::*;
  use aiur::trace::stark::MEMSEG;
  use multi_stark::{p3_field::PrimeCharacteristicRing, types::Val};

  const MEMORY_FIXTURE: &str =
    concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/memory.ixa");
  const GROUPING_FIXTURE: &str =
    concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/grouping.ixa");

  #[test]
  fn parse_args_supports_batch_and_existing_flags() {
    let parsed = parse_args([
      "ixcc_prove".into(),
      "pkg.ixa".into(),
      "proof.bin".into(),
      "report.json".into(),
      "--batch".into(),
      "--vk".into(),
      "vk.bin".into(),
      "--args".into(),
      "1,2,3".into(),
      "--advice".into(),
      "adv.ixa".into(),
      "--pin".into(),
      "pkg.ixa.pin.json".into(),
      "--no-controls".into(),
    ])
    .unwrap();
    assert_eq!(parsed.package_path, "pkg.ixa");
    assert_eq!(parsed.proof_path.as_deref(), Some("proof.bin"));
    assert_eq!(parsed.report_path.as_deref(), Some("report.json"));
    assert_eq!(parsed.vk_path.as_deref(), Some("vk.bin"));
    assert_eq!(parsed.override_args.as_deref(), Some(&[1, 2, 3][..]));
    assert_eq!(parsed.advice_path.as_deref(), Some("adv.ixa"));
    assert_eq!(parsed.pin_path.as_deref(), Some("pkg.ixa.pin.json"));
    assert!(!parsed.controls);
    assert!(parsed.batch);

    // `--vk` without `--batch` must fail cleanly.
    assert!(
      parse_args([
        "ixcc_prove".into(),
        "pkg.ixa".into(),
        "--vk".into(),
        "vk.bin".into(),
      ])
      .is_err()
    );
  }

  #[test]
  fn batch_mode_round_trip_with_memseg_and_verifying_key() {
    let dir = std::env::temp_dir()
      .join(format!("ixcc_prove_batch_test_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let proof_path = dir.join("proof.bin");
    let vk_path = dir.join("vk.bin");

    let config = Config {
      package_path: MEMORY_FIXTURE.into(),
      proof_path: Some(proof_path.to_string_lossy().into_owned()),
      report_path: None,
      vk_path: Some(vk_path.to_string_lossy().into_owned()),
      override_args: Some(vec![3, 0, 7]),
      ixvm_io_path: None,
      advice_path: None,
      tamper_hint: None,
      controls: true,
      exec_only: false,
      pin_path: None,
      batch: true,
    };

    let report = run(&config).unwrap();
    assert_eq!(report["mode"], "batch");
    assert_eq!(report["verified"], true);
    assert_eq!(report["output"], json!([7]));
    assert_eq!(report["shards"], 1);
    assert_eq!(report["rejected_wrong_claims"], 4);
    assert!(
      report["memseg_messages"].as_u64().unwrap() >= 2,
      "memory fixture must emit MEMSEG=16 closure boundary messages"
    );

    // Verify serialized proof and verifying key independently (matching `ix_aggr` envelope).
    let proof_bytes = std::fs::read(&proof_path).unwrap();
    let vk_bytes = std::fs::read(&vk_path).unwrap();
    let proof = BatchProof::from_bytes(&proof_bytes).unwrap();
    let vk = VerifyingKey::from_bytes(&vk_bytes).unwrap();
    assert!(proof.preamble.messages.iter().all(|m| {
      m.args.first().map(PrimeField64::as_canonical_u64) == Some(MEMSEG)
    }));
    let claim: Vec<Val> = report["claim"]
      .as_array()
      .unwrap()
      .iter()
      .map(|w| Val::from_u64(w.as_u64().unwrap()))
      .collect();
    assert_eq!(claim[0].as_canonical_u64(), 1);
    vk.verify(&[claim.clone()], &proof).unwrap();
    let mut bad_claim = claim;
    *bad_claim.last_mut().unwrap() = Val::from_u64(8);
    assert!(vk.verify(&[bad_claim], &proof).is_err());

    let _ = std::fs::remove_dir_all(&dir);
  }

  #[test]
  fn standalone_mode_preserves_default_behavior() {
    let config = Config {
      package_path: GROUPING_FIXTURE.into(),
      proof_path: None,
      report_path: None,
      vk_path: None,
      override_args: Some(vec![3]),
      ixvm_io_path: None,
      advice_path: None,
      tamper_hint: None,
      controls: true,
      exec_only: false,
      pin_path: None,
      batch: false,
    };
    let report = run(&config).unwrap();
    assert_eq!(report["mode"], "standalone");
    assert_eq!(report["verified"], true);
    assert_eq!(report["output"], json!([140]));
    assert_eq!(report["rejected_wrong_claims"], 2);
    assert!(report.get("shards").is_none());
  }

  #[test]
  fn s8_04_pin_row_cap_metadata_and_enforcement() {
    let valid_cert = json!({
      "certified_build": true,
      "certified_artifact": true,
      "static_hfuel_ok": true,
      "row_cap": 1u64 << 30,
    });
    assert_eq!(
      check_pin_row_cap_metadata("test.pin.json", &valid_cert).unwrap(),
      Some(1u64 << 30)
    );

    // Missing row_cap on certified_build=true fails closed.
    let missing_cap = json!({
      "certified_build": true,
      "certified_artifact": true,
      "static_hfuel_ok": true,
    });
    assert!(check_pin_row_cap_metadata("test.pin.json", &missing_cap).is_err());

    // static_hfuel_ok=false on certified_build=true fails closed.
    let bad_hfuel = json!({
      "certified_build": true,
      "certified_artifact": true,
      "static_hfuel_ok": false,
      "row_cap": 1u64 << 30,
    });
    assert!(check_pin_row_cap_metadata("test.pin.json", &bad_hfuel).is_err());

    // row_cap > 2^39 fails closed.
    let over_cap = json!({
      "certified_build": true,
      "certified_artifact": true,
      "static_hfuel_ok": true,
      "row_cap": (1u64 << 39) + 1,
    });
    assert!(check_pin_row_cap_metadata("test.pin.json", &over_cap).is_err());

    // row_cap == 0 fails closed.
    let zero_cap = json!({
      "certified_build": true,
      "certified_artifact": true,
      "static_hfuel_ok": true,
      "row_cap": 0,
    });
    assert!(check_pin_row_cap_metadata("test.pin.json", &zero_cap).is_err());

    // Uncertified legacy pin without row_cap stays backwards-compatible.
    let uncert = json!({
      "certified_build": false,
    });
    assert_eq!(
      check_pin_row_cap_metadata("test.pin.json", &uncert).unwrap(),
      None
    );

    // Runtime row_cap enforcement.
    assert!(check_row_cap(Some(1024), 512, 1024).is_ok());
    assert!(check_row_cap(Some(1024), 1025, 1024).is_err());
    assert!(check_row_cap(Some(1024), 512, 1025).is_err());
    assert!(check_row_cap(None, 2048, 4096).is_ok());
  }
}

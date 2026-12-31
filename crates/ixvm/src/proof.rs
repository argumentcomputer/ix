//! Production claim driver. The trusted artifact is separate from witness and
//! proof inputs. No legacy executor or generated kernels are linked here.
use aiur::{
  artifact::{Package, load_cases},
  bytecode::Program,
  field::FieldBackend,
  library::{
    advice::ReadChannelObserver,
    io::{Invocation, Streams},
  },
  trace::{
    TracePlan,
    stark::{
      Backend, BatchProof, LookupGroupPolicy, Parameters, VerifyingKey,
      planning::Options,
    },
  },
};
use multi_stark::{p3_field::PrimeField64, types::Val};
use serde_json::{Value, json};
use std::{
  error::Error,
  sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
  },
  time::Instant,
};

mod bench_compare;

pub(crate) const MAGIC: &[u8] = b"IXAIUR2\0";
/// Set to `1` to execute with every assertion checked (circuit-verdict mode).
const CIRCUIT_VERDICT: &str = "IX_AIUR_CIRCUIT_VERDICT";

#[derive(Default)]
struct Flags {
  advice: Option<String>,
  pin: Option<String>,
  pin_digest: Option<String>,
  allow_uncertified_pin: bool,
  tamper_hint: Option<String>,
  args: Option<Vec<u64>>,
  controls: bool,
}

fn parse_args_from<I>(
  raw_iter: I,
) -> Result<(Vec<String>, Flags), Box<dyn Error>>
where
  I: IntoIterator<Item = String>,
{
  let mut pos = Vec::new();
  let mut flags = Flags::default();
  let mut raw = raw_iter.into_iter();
  if let Some(exe) = raw.next() {
    pos.push(exe);
  }
  while let Some(arg) = raw.next() {
    match arg.as_str() {
      "--advice" => {
        flags.advice = Some(raw.next().ok_or("--advice requires a path")?);
      },
      "--pin" => {
        flags.pin = Some(raw.next().ok_or("--pin requires a path")?);
      },
      "--pin-digest" => {
        let digest = raw
          .next()
          .ok_or("--pin-digest requires a 64-hex BLAKE3 digest")?
          .to_ascii_lowercase();
        if !is_hex_digest(&digest) {
          return Err(
            format!(
              "invalid --pin-digest {digest:?}: expected 64 hex characters"
            )
            .into(),
          );
        }
        flags.pin_digest = Some(digest);
      },
      "--allow-uncertified-pin" | "--allow-uncertified-ixvm" => {
        flags.allow_uncertified_pin = true;
      },
      "--tamper-hint" => {
        flags.tamper_hint =
          Some(raw.next().ok_or("--tamper-hint requires a channel name")?);
      },
      "--args" => {
        let list =
          raw.next().ok_or("--args requires a comma-separated u64 list")?;
        let parsed = list
          .split(',')
          .filter(|w| !w.is_empty())
          .map(str::parse::<u64>)
          .collect::<Result<Vec<_>, _>>()?;
        flags.args = Some(parsed);
      },
      "--controls" => flags.controls = true,
      _ => pos.push(arg),
    }
  }
  if flags.tamper_hint.is_some() && flags.advice.is_none() {
    return Err("--tamper-hint requires --advice ADVICE.ixa".into());
  }
  if flags.pin_digest.is_some() && flags.pin.is_none() {
    return Err("--pin-digest requires --pin PIN.json".into());
  }
  Ok((pos, flags))
}

fn parse_args() -> Result<(Vec<String>, Flags), Box<dyn Error>> {
  parse_args_from(std::env::args())
}

pub(crate) fn summarize_statistics(
  stats: &aiur::trace::stark::ExecutionStatistics,
) -> Value {
  let total_circuits = stats.circuits.len();
  let mut active_circuits = 0usize;
  let mut raw_rows = 0usize;
  let mut padded_rows = 0usize;
  let mut total_stage1_cols = 0usize;
  let mut active_stage1_cols = 0usize;
  let mut stage1_words = 0usize;
  for c in &stats.circuits {
    total_stage1_cols += c.shape.stage1_width;
    if c.rows > 0 {
      active_circuits += 1;
      active_stage1_cols += c.shape.stage1_width;
      raw_rows += c.rows;
      let padded = if c.shape.preprocessed_height > 0 {
        c.shape.preprocessed_height
      } else {
        c.rows.max(2).next_power_of_two()
      };
      padded_rows += padded;
      stage1_words += padded.saturating_mul(c.shape.stage1_width);
    }
  }
  json!({
    "total_circuits": total_circuits,
    "active_circuits": active_circuits,
    "raw_rows": raw_rows,
    "padded_rows": padded_rows,
    "total_stage1_cols": total_stage1_cols,
    "active_stage1_cols": active_stage1_cols,
    "stage1_words": stage1_words,
  })
}

fn check_rejected_run(
  program: &aiur::bytecode::CheckedProgram<aiur::field::NativeField<Val>>,
  plan: &TracePlan<'_, aiur::field::NativeField<Val>>,
  backend: &Backend<'_, '_, aiur::field::NativeField<Val>>,
  options: &Options,
  entry: &str,
  args: &[Val],
  streams: &Streams,
  config: &ixvm::AdviceConfig<'_>,
  label: &str,
) -> Result<(String, String, Option<usize>), Box<dyn Error>> {
  let prepared = ixvm::prepare_streams_with(program, streams, config)?;
  let hits = prepared.tamper_hits.clone();
  match prepared.hints.execute(entry, args.to_vec()) {
    Err(err) => Ok((
      "execute".to_owned(),
      err.to_string(),
      hits.map(|c| c.load(Ordering::Relaxed)),
    )),
    Ok(bad_record) => {
      let invoked = hits.as_ref().map(|c| c.load(Ordering::Relaxed));
      if invoked == Some(0) {
        return Ok(("not_invoked".to_owned(), String::new(), invoked));
      }
      let check_err = plan
        .generate_reference(&bad_record, entry, args, true)
        .and_then(|reference| plan.check(&bad_record, &reference, entry, args));
      match check_err {
        Err(err) => Ok(("trace_check".to_owned(), err, invoked)),
        Ok(()) => {
          let batch = backend.plan_batch(&bad_record, options)?;
          let layout = batch
            .layout
            .as_ref()
            .ok_or("negative-control proving plan has no layout")?;
          let res = backend
            .prove_incremental_timed(
              &bad_record,
              entry,
              args,
              &[],
              layout,
              batch.retention(),
              batch.pipelined,
            )
            .and_then(|run| backend.verify_batch(entry, args, &[], &run.proof));
          match res {
            Err(err) => Ok(("stark_verify".to_owned(), err, invoked)),
            Ok(()) => Err(format!("CONTROL FAILED: accepted {label}").into()),
          }
        },
      }
    },
  }
}

pub(crate) fn run_prove_controls(
  program: &aiur::bytecode::CheckedProgram<aiur::field::NativeField<Val>>,
  plan: &TracePlan<'_, aiur::field::NativeField<Val>>,
  backend: &Backend<'_, '_, aiur::field::NativeField<Val>>,
  vk: &VerifyingKey,
  proof: &BatchProof,
  options: &Options,
  entry: &str,
  args: &[Val],
  streams: &Streams,
  advice_program: Option<&Program>,
  tamper_hint: Option<&str>,
  guess_channels: &[String],
  divmod64_calls: usize,
  read_observer: &ReadChannelObserver,
) -> Result<Value, Box<dyn Error>> {
  // Control 1: Wrong public claim digest (perturb each of the 16 words).
  let field = program.field();
  let mut wrong_claims = Vec::with_capacity(args.len());
  for (idx, &word) in args.iter().enumerate() {
    let mut wrong_args = args.to_vec();
    wrong_args[idx] = field.add(word, field.one());
    let wrong_claim = backend.claim(entry, &wrong_args, &[])?;
    if vk.verify(std::slice::from_ref(&wrong_claim), proof).is_ok() {
      return Err(
        format!(
          "CONTROL FAILED: VerifyingKey accepted wrong claim digest word {idx}"
        )
        .into(),
      );
    }
    match backend.verify_batch(entry, &wrong_args, &[], proof) {
      Ok(()) => {
        return Err(
          format!(
            "CONTROL FAILED: backend accepted wrong claim digest word {idx}"
          )
          .into(),
        );
      },
      Err(error) => {
        wrong_claims.push(json!({ "word": idx, "error": error }));
      },
    }
  }

  // Control 2: Tampered witness stream bytes across IxVM channels queried by
  // the honest run (tampering the exact first queried arena offset so
  // multi-entry channels like shared-env ch2 always mutate a read entry;
  // channel 0 is always mandatory when supplied).
  let mut tampered_streams = Vec::new();
  let honest_cfg = ixvm::AdviceConfig {
    program: advice_program,
    ..ixvm::AdviceConfig::default()
  };
  for (channel, label) in [
    (0u64, "claim_stream"),
    (1u64, "tree_stream"),
    (2u64, "constant_stream"),
    (4u64, "blob_stream"),
    (6u64, "role_stream"),
    (7u64, "model_stream"),
  ] {
    let Some(first_nonempty) = streams
      .0
      .iter()
      .position(|s| s.channel == channel && !s.values.is_empty())
    else {
      continue;
    };
    let (arena_offset, stream_idx, byte_idx) =
      match read_observer.locate_stream_byte(streams, channel) {
        Some(hit) => hit,
        None if channel == 0 => (0, first_nonempty, 0),
        None => {
          tampered_streams.push(json!({
            "channel": channel,
            "label": label,
            "rejected": false,
            "stage": "skipped_unqueried",
          }));
          continue;
        },
      };
    let mut bad = streams.clone();
    bad.0[stream_idx].values[byte_idx] ^= 1;
    let (stage, error, _) = check_rejected_run(
      program,
      plan,
      backend,
      options,
      entry,
      args,
      &bad,
      &honest_cfg,
      &format!("tampered {label} (channel {channel}, offset {arena_offset})"),
    )?;
    tampered_streams.push(json!({
      "channel": channel,
      "label": label,
      "offset": arena_offset,
      "rejected": true,
      "stage": stage,
      "error": error,
    }));
  }

  // Control 3: Wrong `ixcc.divmod64` advice (when invoked by the honest run).
  let mut divmod64_rejections = Vec::new();
  if divmod64_calls > 0 {
    for (name, lie) in ixvm::DIVMOD64_LIES {
      let lie_cfg = ixvm::AdviceConfig {
        program: advice_program,
        divmod64_override: Some(lie),
        ..ixvm::AdviceConfig::default()
      };
      let (stage, error, _) = check_rejected_run(
        program,
        plan,
        backend,
        options,
        entry,
        args,
        streams,
        &lie_cfg,
        &format!("lying ixcc.divmod64 ({name})"),
      )?;
      divmod64_rejections.push(json!({
        "advice": name,
        "rejected": true,
        "stage": stage,
        "error": error,
      }));
    }
  }

  // Control 4: Tampered `"ixcc.guess.*"` host advice for every registered channel.
  let mut wrong_hint_controls = Vec::new();
  if tamper_hint.is_none()
    && let Some(adv_raw) = advice_program
  {
    for ch in guess_channels {
      let bad_cfg = ixvm::AdviceConfig {
        program: Some(adv_raw),
        tamper_channel: Some(ch.as_str()),
        ..ixvm::AdviceConfig::default()
      };
      let (stage, error, invoked) = check_rejected_run(
        program,
        plan,
        backend,
        options,
        entry,
        args,
        streams,
        &bad_cfg,
        &format!("tampered hint on channel {ch:?}"),
      )?;
      let rejected = stage != "not_invoked";
      wrong_hint_controls.push(json!({
        "tampered_channel": ch,
        "invocations": invoked.unwrap_or(0),
        "rejected": rejected,
        "stage": stage,
        "error": error,
      }));
    }
  }

  let rejected_tampered_streams = tampered_streams
    .iter()
    .filter(|e| e["rejected"].as_bool() == Some(true))
    .count();
  let rejected_wrong_hints = wrong_hint_controls
    .iter()
    .filter(|e| e["rejected"].as_bool() == Some(true))
    .count();
  Ok(json!({
    "enabled": true,
    "all_passed": true,
    "rejected_wrong_claims": wrong_claims.len(),
    "wrong_claims": wrong_claims,
    "queried_channels_mask": read_observer.channel_mask(),
    "rejected_tampered_streams": rejected_tampered_streams,
    "tampered_streams": tampered_streams,
    "divmod64_calls": divmod64_calls,
    "rejected_wrong_divmod64": divmod64_rejections.len(),
    "divmod64_rejections": divmod64_rejections,
    "rejected_wrong_hints": rejected_wrong_hints,
    "wrong_hint_controls": wrong_hint_controls,
  }))
}

fn run_fft_compare(
  mut args: impl Iterator<Item = String>,
) -> Result<(), Box<dyn Error>> {
  let mut ix_prover_bin = None;
  let mut forwarded = Vec::new();
  while let Some(arg) = args.next() {
    if arg == "--ix-prover-bin" {
      let path = args.next().ok_or("--ix-prover-bin requires PATH")?;
      ix_prover_bin = Some(path);
    } else {
      forwarded.push(arg);
    }
  }
  let bin = bench_compare::resolve_sibling_bin(
    ix_prover_bin.as_deref(),
    &["ix-prover"],
    "ix-prover",
  )?;
  let status = std::process::Command::new(&bin)
    .arg("fft-compare")
    .args(forwarded)
    .status()?;
  if !status.success() {
    return Err(
      format!("{} fft-compare exited with {status}", bin.display()).into(),
    );
  }
  Ok(())
}

fn vk_wire_stat_json(s: &aiur::trace::stark::CircuitWireStats) -> Value {
  let violations = s.violations();
  json!({
    "index": s.index,
    "name": s.name,
    "main_width": s.main_width,
    "preprocessed_width": s.preprocessed_width,
    "preprocessed_height": s.preprocessed_height,
    "max_constraint_degree": s.max_constraint_degree,
    "lookup_group_size": s.lookup_group_size,
    "nodes": s.nodes,
    "lookup_prefix_len": s.lookup_prefix_len,
    "zeros": s.zeros,
    "lookups": s.lookups,
    "max_lookup_args": s.max_lookup_args,
    "max_col_index": s.max_col_index,
    "max_public_index": s.max_public_index,
    "max_node_id": s.max_node_id,
    "max_u16_field": s.max_u16_field(),
    "violations": violations,
  })
}

fn run_vk_audit(
  mut args: impl Iterator<Item = String>,
) -> Result<(), Box<dyn Error>> {
  let usage = "usage: ixvm-proof vk-audit ARTIFACT.ixa [--top N] [--json]";
  let mut artifact_path = None;
  let mut top = 25usize;
  let mut as_json = false;
  while let Some(arg) = args.next() {
    match arg.as_str() {
      "--top" => {
        let s = args.next().ok_or("--top requires a positive integer")?;
        top = s
          .parse::<usize>()
          .map_err(|e| format!("invalid --top {s:?}: {e}"))?;
        if top == 0 {
          return Err("--top must be at least 1".into());
        }
      },
      "--json" => as_json = true,
      "-h" | "--help" => return Err(usage.into()),
      other if other.starts_with("--") => {
        return Err(format!("unknown vk-audit option {other}\n{usage}").into());
      },
      other => {
        if artifact_path.is_some() {
          return Err(usage.into());
        }
        artifact_path = Some(other.to_owned());
      },
    }
  }
  let path = artifact_path.ok_or(usage)?;
  let (raw, digest) = aiur::artifact::read(path.as_ref())?;
  let package = Package::decode(&raw)?;
  drop(raw);
  let (program_raw, trace) = package.traced()?;
  let mut program = program_raw.check_field::<Val>()?;
  program.track_depth(&trace)?;
  let plan = TracePlan::new(&program, trace)?;
  let backend = Backend::for_statistics(&plan, Parameters::default())?;
  let mut stats = backend.vk_wire_stats();
  stats.sort_by(|a, b| {
    b.max_u16_field()
      .cmp(&a.max_u16_field())
      .then_with(|| b.nodes.cmp(&a.nodes))
      .then_with(|| a.index.cmp(&b.index))
  });
  let overflowing: Vec<_> =
    stats.iter().filter(|s| !s.violations().is_empty()).collect();
  let u16_max = usize::from(u16::MAX);
  let total_circuits = stats.len();
  let circuit_count_overflow = total_circuits > u16_max;

  if as_json {
    let report = json!({
      "artifact": path,
      "blake3": digest.to_string(),
      "u16_max": u16_max,
      "total_circuits": total_circuits,
      "circuit_count_overflow": circuit_count_overflow,
      "overflowing_count": overflowing.len(),
      "overflowing": overflowing.iter().map(|s| vk_wire_stat_json(s)).collect::<Vec<_>>(),
      "top_circuits": stats.iter().take(top).map(vk_wire_stat_json).collect::<Vec<_>>(),
    });
    println!("{}", serde_json::to_string_pretty(&report)?);
  } else {
    println!("## Protocol v6 Verifying-Key Wire-Format Audit (`{path}`)");
    println!(
      "- **Artifact blake3:** `{}` | **Total circuits:** `{total_circuits}` (limit `{u16_max}`)",
      digest
    );
    println!(
      "- **Overflowing circuits (`> {u16_max}` or `> 255`):** **{}**",
      overflowing.len()
    );
    if !overflowing.is_empty() {
      println!("\n### Overflowing Circuits ({})\n", overflowing.len());
      println!(
        "| Index | Circuit | Main W | Nodes | Zeros | Lookup Prefix | Lookups | Max Deg | Violations |"
      );
      println!(
        "| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |"
      );
      for s in &overflowing {
        println!(
          "| {} | `{}` | {} | {} | {} | {} | {} | {} | {} |",
          s.index,
          s.name.as_deref().unwrap_or("-"),
          s.main_width,
          s.nodes,
          s.zeros,
          s.lookup_prefix_len,
          s.lookups,
          s.max_constraint_degree,
          s.violations().join("; "),
        );
      }
    }
    let show = stats.len().min(top);
    println!("\n### Top {show} Circuits by Largest `u16` Wire Field\n");
    println!(
      "| # | Index | Circuit | Main W | Nodes | Zeros | Lookup Prefix | Lookups | Max Deg | Status |"
    );
    println!(
      "| ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |"
    );
    for (rank, s) in stats.iter().take(show).enumerate() {
      let status = if s.violations().is_empty() { "OK" } else { "OVERFLOW" };
      println!(
        "| {} | {} | `{}` | {} | {} | {} | {} | {} | {} | {} |",
        rank + 1,
        s.index,
        s.name.as_deref().unwrap_or("-"),
        s.main_width,
        s.nodes,
        s.zeros,
        s.lookup_prefix_len,
        s.lookups,
        s.max_constraint_degree,
        status,
      );
    }
  }

  if circuit_count_overflow || !overflowing.is_empty() {
    return Err(
      format!(
        "vk-audit failed: {} circuit(s) exceed stark-key v6 u16/u8 wire limits",
        overflowing.len()
      )
      .into(),
    );
  }
  Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
  if std::env::args().nth(1).is_some_and(|s| s == "bench-compare") {
    return bench_compare::run(std::env::args().skip(2));
  }
  if std::env::args().nth(1).is_some_and(|s| s == "fft-compare") {
    return run_fft_compare(std::env::args().skip(2));
  }
  if std::env::args().nth(1).is_some_and(|s| s == "vk-audit") {
    return run_vk_audit(std::env::args().skip(2));
  }
  let (cli, flags) = parse_args()?;
  if cli.get(1).is_some_and(|s| s == "resources") {
    println!(
      "{}",
      json!({"budget_bytes":aiur::trace::stark::planning::default_budget(),
      "cores":std::thread::available_parallelism().map_or(1, usize::from)})
    );
    return Ok(());
  }
  if cli.get(1).is_some_and(|s| s == "extract-case") {
    let cases_path = cli
      .get(2)
      .ok_or("usage: ixvm-proof extract-case CASES.ixt [LABEL OUT.ixi]")?;
    let cases = load_cases(cases_path.as_ref())?;
    if cli.len() == 3 {
      for c in &cases {
        println!("{}\taccept={}", c.label, c.accept);
      }
      return Ok(());
    }
    let label = cli
      .get(3)
      .ok_or("usage: ixvm-proof extract-case CASES.ixt LABEL OUT.ixi")?;
    let out = cli
      .get(4)
      .ok_or("usage: ixvm-proof extract-case CASES.ixt LABEL OUT.ixi")?;
    let found = cases
      .iter()
      .find(|c| c.label == *label)
      .ok_or_else(|| format!("case {label:?} not found in {cases_path}"))?;
    found.invocation.store(out.as_ref())?;
    println!("extracted {label:?} (accept={}) -> {out}", found.accept);
    return Ok(());
  }
  let (cli, verify_pin_mode, compiled_pin_target) = parse_verify_cli(&cli)?;
  if cli.len() < 4 {
    return Err("usage: ixvm-proof execute|plan|prove|verify ARTIFACT INPUT.ixi|- [PROOF] [SHARD_ROWS] [RETENTION] [OPTIONS.json] [--args w0,...,w15] [--advice ADVICE.ixa] [--pin PIN.json [--pin-digest HEX]] [--allow-uncertified-pin|--allow-uncertified-ixvm] [--tamper-hint CHANNEL] [--controls] [--ixvm-compiled] [--keys PATH | --artifact-digest HEX | --allow-unpinned]".into());
  }
  let mode = cli[1].as_str();
  if !["execute", "plan", "prove", "verify", "test", "key", "tiles"]
    .contains(&mode)
  {
    return Err("unknown mode".into());
  }
  if flags.allow_uncertified_pin
    && flags.pin.is_none()
    && !(mode == "verify" && compiled_pin_target)
  {
    return Err("--allow-uncertified-pin requires --pin PIN.json".into());
  }
  check_compiled_verify_pin_policy(
    mode,
    compiled_pin_target,
    flags.pin.as_deref(),
    flags.pin_digest.as_deref(),
    flags.allow_uncertified_pin,
  )?;
  ixvm::register_compiled_trace();
  let (raw_artifact, artifact) = aiur::artifact::read(cli[2].as_ref())?;
  let pin_policy = if flags.allow_uncertified_pin {
    ixvm::pin::PinPolicy::AllowUncertified
  } else {
    ixvm::pin::PinPolicy::CertifiedIxvm
  };
  let pin_report = match &flags.pin {
    Some(pin_path) => {
      let pin_bytes = std::fs::read(pin_path)
        .map_err(|e| format!("cannot read pin {pin_path}: {e}"))?;
      let report = check_authenticated_pin_bytes(
        pin_path,
        &pin_bytes,
        flags.pin_digest.as_deref(),
        &raw_artifact,
        artifact,
        None,
        pin_policy,
      )?;
      if flags.allow_uncertified_pin {
        eprintln!(
          "warning: allowing uncertified pin {pin_path} (--allow-uncertified-pin)"
        );
      }
      if mode != "test"
        && let Some(got) = report.entry.as_deref()
        && !ixvm::is_ixvm_entry(got)
      {
        return Err(
          format!(
            "pin {pin_path} refused: entry: expected {:?} or {:?}, pin {got:?}",
            ixvm::IXVM_ENTRY,
            ixvm::PARAMS_ENTRY,
          )
          .into(),
        );
      }
      Some(report)
    },
    None => None,
  };
  let mut package = Package::decode(&raw_artifact)?;
  drop(raw_artifact);
  eprintln!("artifact {}: blake3 {artifact}", cli[2]);
  let (advice_program, advice_digest) = match &flags.advice {
    Some(path) => {
      let (prog, dig) = ixvm::load_advice_program(path.as_ref())?;
      eprintln!("advice {path}: blake3 {dig}");
      (Some(prog), Some(dig))
    },
    None => (None, None),
  };
  let pin_program = if compiled_pin_target { "ixvm-c" } else { "ixvm-a" };
  let verify_pin = if mode == "verify" {
    let pin = resolve_verify_pin(&verify_pin_mode, pin_program)?;
    check_artifact_digest(&artifact.to_string(), pin.as_ref(), pin_program)?;
    if pin.is_none() {
      eprintln!(
        "warning: verifying proof against unpinned artifact {artifact} (--allow-unpinned)"
      );
    }
    pin
  } else {
    None
  };
  // Circuit-verdict mode: execution also checks the assertions only the
  // circuit enforces (`runtime_check: false`), so that a run fails exactly
  // where the circuit has no trace for the same witness. The artifact, its
  // digest and its circuits are unchanged; only the execution copy differs.
  if std::env::var_os(CIRCUIT_VERDICT).is_some_and(|v| v == "1") {
    let enabled = package.program.enforce_deferred_assertions();
    let line = format!(
      "circuit verdict: {enabled} deferred assertions enforced in execution"
    );
    if mode == "test" {
      println!("{line}");
    } else {
      eprintln!("{line}");
    }
  }
  let mut program = package.program.check_field::<Val>()?;
  if let Some(trace) = &package.trace {
    program.track_depth(trace)?;
  }
  // Keep default production/pinned IxVM-C on `FftDominance` so derived VKs
  // match `Aiur.MultiStarkSpec.retune` and `tools/formal-aiur.keys`.
  let _ = (compiled_pin_target, &pin_report);
  let lookup_group_policy = LookupGroupPolicy::FftDominance;
  let artifact_resident = aiur::trace::stark::planning::resident_memory();
  if mode == "key" {
    let entry = ixvm::resolve_entry(&program)?;
    if let Some(got) = pin_report.as_ref().and_then(|pin| pin.entry.as_deref())
      && got != entry
    {
      return Err(
        format!("pin entry {got:?} does not match artifact entry {entry:?}")
          .into(),
      );
    }
    let plan = TracePlan::new(
      &program,
      package.trace.ok_or("artifact has no circuits")?,
    )?;
    let backend = Backend::for_batch_verification_with_lookup_group_policy(
      &plan,
      Parameters::default(),
      lookup_group_policy,
    )?;
    let key = backend.verifying_key_bytes()?;
    let claim = backend.claim(
      entry,
      &program.field().decode(&[0; ixvm::CLAIM_WORDS])?,
      &[],
    )?;
    let dir = std::path::Path::new(&cli[3]);
    std::fs::create_dir_all(dir)?;
    std::fs::write(dir.join("key.bin"), &key)?;
    serde_json::to_writer(
      std::fs::File::create(dir.join("identity.json"))?,
      &json!({"function_index":claim[1].as_canonical_u64(),
        "call_channel":claim[0].as_canonical_u64(), "key_digest":blake3::hash(&key).to_hex().to_string(),
        "artifact_digest":artifact.to_string(), "pin":pin_report}),
    )?;
    return Ok(());
  }
  if mode == "test" {
    // Every case runs, so that one report names every unexpected verdict.
    let cases = load_cases(cli[3].as_ref())?;
    let stats_path =
      match &cli[4..] {
        [] => None,
        [flag, path] if flag == "--stats-out" => Some(path),
        _ => return Err(
          "usage: ixvm-proof test ARTIFACT CASES.ixt [--stats-out STATS.json]"
            .into(),
        ),
      };
    let plan = if stats_path.is_some() {
      Some(TracePlan::new(
        &program,
        package.trace.ok_or("statistics require an artifact with circuits")?,
      )?)
    } else {
      None
    };
    let backend = plan
      .as_ref()
      .map(|plan| Backend::for_statistics(plan, Parameters::default()))
      .transpose()?;
    let mut statistics = serde_json::Map::new();
    // Measurement aid (not a gate): with IXVM_FUNCTION_STATS set,
    // `--stats-out S` also writes `S.functions.json`, the memo rows and cache
    // hits of every function an accepted case called. A circuit's rows are the
    // sum of its member functions' rows. Circuit statistics are unchanged.
    let function_stats = std::env::var_os("IXVM_FUNCTION_STATS").is_some();
    let collect_function_stats = function_stats && stats_path.is_some();
    let mut functions = serde_json::Map::new();
    let mut failed = Vec::new();
    struct CaseOutcome {
      label: String,
      stats: Option<Value>,
      functions: Option<Value>,
      expected: bool,
      line: String,
    }
    let test_advice_cfg = ixvm::AdviceConfig {
      program: advice_program.as_ref(),
      tamper_channel: flags.tamper_hint.as_deref(),
      ..ixvm::AdviceConfig::default()
    };
    let run_case =
      |case: &aiur::artifact::Case| -> Result<CaseOutcome, String> {
        let entry =
          ixvm::resolve_invocation_entry(&program, &case.invocation.entry)?;
        let args = program.field().decode(&case.invocation.args)?;
        let start = Instant::now();
        let result = ixvm::prepare_streams_with(
          &program,
          &case.invocation.streams,
          &test_advice_cfg,
        )?
        .hints
        .execute(entry, args);
        let seconds = start.elapsed().as_secs_f64();
        let stats = match (&backend, &result) {
          (Some(backend), Ok(record)) => Some(
            serde_json::to_value(backend.execution_statistics(record))
              .map_err(|e| e.to_string())?,
          ),
          _ => None,
        };
        let functions = if collect_function_stats {
          result.as_ref().ok().map(|record| {
            let mut rows: std::collections::BTreeMap<usize, (u64, u64)> =
              std::collections::BTreeMap::new();
            for (key, output) in record.queries.iter() {
              let entry = rows.entry(key.function).or_default();
              entry.0 += 1;
              entry.1 += output.multiplicity.saturating_sub(1);
            }
            let list: Vec<_> = rows
              .into_iter()
              .map(|(f, (r, h))| {
                json!({"name": program.callable_name(f).unwrap_or("?"),
                "rows": r, "cache_hits": h})
              })
              .collect();
            Value::Array(list)
          })
        } else {
          None
        };
        let reached = match (&result, &case.exercises) {
          (Ok(record), Some(name)) => record.queries.keys().any(|query| {
            program.callable_name(query.function) == Some(name.as_str())
          }),
          _ => true,
        };
        let error = result.as_ref().err().map(ToString::to_string);
        drop(result);
        // A witness that lacks data the program asks for stops execution before
        // the logic under test: that is not a verdict unless the case names it.
        let expected = match (&error, case.accept, &case.rejects_with) {
          (None, accept, _) => accept && reached,
          (Some(_), true, _) => false,
          (Some(e), false, Some(reason)) => e.contains(reason.as_str()),
          (Some(e), false, None) => !e.contains("missing hint"),
        };
        let verdict = match &error {
          None => "accepted".to_owned(),
          Some(e) => format!("rejected: {e}"),
        };
        let line = if expected {
          format!("{}: {verdict} ({seconds:.3}s)", case.label)
        } else {
          let wanted = match (case.accept, &case.rejects_with) {
            (true, _) if !reached => format!(
              "an acceptance calling {}",
              case.exercises.as_deref().unwrap_or_default()
            ),
            (true, _) => "acceptance".to_owned(),
            (false, Some(reason)) => {
              format!("a rejection containing {reason:?}")
            },
            (false, None) => "a rejection by the program".to_owned(),
          };
          format!("FAILED {}: {verdict}; expected {wanted}", case.label)
        };
        Ok(CaseOutcome {
          label: case.label.clone(),
          stats,
          functions,
          expected,
          line,
        })
      };
    #[cfg(feature = "parallel")]
    let outcomes: Vec<Result<CaseOutcome, String>> = {
      use rayon::prelude::*;
      cases.par_iter().map(run_case).collect()
    };
    #[cfg(not(feature = "parallel"))]
    let outcomes: Vec<Result<CaseOutcome, String>> =
      cases.iter().map(run_case).collect();
    for outcome in outcomes {
      let outcome = outcome?;
      if let Some(stats) = outcome.stats
        && statistics.insert(outcome.label.clone(), stats).is_some()
      {
        return Err(format!("duplicate case label: {}", outcome.label).into());
      }
      if let Some(list) = outcome.functions {
        functions.insert(outcome.label.clone(), list);
      }
      println!("{}", outcome.line);
      if !outcome.expected {
        failed.push(outcome.label);
      }
    }
    if let Some(path) = stats_path {
      serde_json::to_writer(std::fs::File::create(path)?, &statistics)?;
      if function_stats {
        serde_json::to_writer(
          std::fs::File::create(format!("{path}.functions.json"))?,
          &functions,
        )?;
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
  let input = if cli[3] == "-" {
    let args = flags.args.ok_or("INPUT.ixi '-' requires --args w0,...,w15")?;
    Invocation {
      entry: ixvm::resolve_entry(&program)?.to_owned(),
      args,
      streams: Streams::default(),
    }
  } else {
    let mut inv = Invocation::load(cli[3].as_ref())?;
    if let Some(override_args) = flags.args {
      inv.args = override_args;
    }
    inv
  };
  let args = program.field().decode(&input.args)?;
  // A production claim has precisely sixteen public digest words and no result.
  if !ixvm::is_ixvm_entry(&input.entry)
    || args.len() != ixvm::CLAIM_WORDS
    || input.args.iter().any(|&word| word > u64::from(u32::MAX))
  {
    return Err(
      format!(
        "expected {} (or {}) and sixteen digest words",
        ixvm::IXVM_ENTRY,
        ixvm::PARAMS_ENTRY,
      )
      .into(),
    );
  }
  let entry =
    ixvm::resolve_invocation_entry(&program, &input.entry)?.to_owned();
  if let Some(got) = pin_report.as_ref().and_then(|pin| pin.entry.as_deref())
    && got != entry
  {
    return Err(
      format!("pin entry {got:?} does not match artifact entry {entry:?}")
        .into(),
    );
  }
  if mode == "execute" {
    let advice_cfg = ixvm::AdviceConfig {
      program: advice_program.as_ref(),
      tamper_channel: flags.tamper_hint.as_deref(),
      ..ixvm::AdviceConfig::default()
    };
    let start = Instant::now();
    let prepared =
      ixvm::prepare_streams_with(&program, &input.streams, &advice_cfg)?;
    let guess_channels = prepared.guess_channels;
    let result = prepared.hints.execute(&entry, args)?;
    if !result.output.is_empty() {
      return Err("claim verifier returned a value".into());
    }
    let seconds = start.elapsed().as_secs_f64();
    if let Some(path) = cli.get(4) {
      let plan = TracePlan::new(
        &program,
        package.trace.ok_or("statistics require an artifact with circuits")?,
      )?;
      let backend = Backend::for_statistics(&plan, Parameters::default())?;
      let exec_stats = backend.execution_statistics(&result);
      let circuit_summary = summarize_statistics(&exec_stats);
      let report = json!({
        "circuit_summary": circuit_summary,
        "execution_statistics": exec_stats,
        "execution_seconds": seconds,
        "pin": pin_report,
        "advice_blake3": advice_digest.map(|d| d.to_string()),
        "guess_channels": guess_channels,
      });
      serde_json::to_writer(
        std::fs::File::create(format!("{path}.report.json"))?,
        &report,
      )?;
    }
    println!(
      "executed claim in {:.3}s ({} queries, {} instructions; runtime_check: false assertions skipped)",
      seconds,
      result.queries.len(),
      result.instructions
    );
    return Ok(());
  }
  let path = cli.get(4).ok_or("missing proof path")?;
  let options = Options::read(cli.get(7), cli.get(5), cli.get(6))?;
  let before_setup = aiur::trace::stark::planning::resident_memory();
  let plan =
    TracePlan::new(&program, package.trace.ok_or("artifact has no circuits")?)?;
  let backend = match mode {
    "verify" => Backend::for_batch_verification_with_lookup_group_policy(
      &plan,
      Parameters::default(),
      lookup_group_policy,
    )?,
    "plan" => Backend::for_planning_with_lookup_group_policy(
      &plan,
      Parameters::default(),
      options.device,
      lookup_group_policy,
    )?,
    _ => Backend::for_batch_on_device_with_lookup_group_policy(
      &plan,
      Parameters::default(),
      options.device,
      lookup_group_policy,
    )?,
  };
  if mode == "verify" {
    let vk = VerifyingKey::from_bytes(&backend.verifying_key_bytes()?)?;
    let vk_digest_hex = blake3::hash(&vk.to_bytes()).to_hex().to_string();
    if let Some(expected_key) =
      verify_pin.as_ref().and_then(|pin| pin.key_digest.as_deref())
    {
      check_key_digest(&vk_digest_hex, expected_key)?;
    }
    if let Some(expected_key) =
      pin_report.as_ref().and_then(|pin| pin.vk_blake3.as_deref())
    {
      check_key_digest(&vk_digest_hex, expected_key)?;
    }
    if let Some(expected_entry) =
      verify_pin.as_ref().and_then(|pin| pin.entry_index)
    {
      let claim = backend.claim(&entry, &args, &[])?;
      let actual_entry = claim[1].as_canonical_u64();
      if actual_entry != expected_entry {
        return Err(
          format!(
            "derived entry index {actual_entry} does not match pinned {pin_program} entry_index {expected_entry}"
          )
          .into(),
        );
      }
    }
    if let Some(expected_entry) =
      pin_report.as_ref().and_then(|pin| pin.entry_index)
    {
      let claim = backend.claim(&entry, &args, &[])?;
      let actual_entry = claim[1].as_canonical_u64();
      if actual_entry != expected_entry {
        return Err(
          format!(
            "derived entry index {actual_entry} does not match pinned entry_index {expected_entry}"
          )
          .into(),
        );
      }
    }
    let bytes = std::fs::read(path)?;
    let bytes = bytes.strip_prefix(MAGIC).ok_or("not a formal Aiur proof")?;
    let proof = aiur::trace::stark::decode_batch_proof(bytes)?;
    if proof.to_bytes()? != bytes {
      return Err("noncanonical or trailing proof bytes".into());
    }
    let trace_rows = check_proof_row_cap(
      &vk,
      &proof,
      pin_report.as_ref().and_then(|pin| pin.row_cap),
    )?;
    backend.verify_batch(&entry, &args, &[], &proof)?;
    println!(
      "verified formal Aiur proof ({} trace shards, {trace_rows} trace rows, artifact {artifact})",
      proof.proofs.len()
    );
    return Ok(());
  }
  let static_resident = artifact_resident.saturating_add(
    aiur::trace::stark::planning::resident_memory()
      .saturating_sub(before_setup),
  );
  let fixed = backend.plan_fixed(&options, static_resident)?;
  if !fixed.fits {
    let report = json!({"plan":fixed, "can_split":false, "verified":false,
      "error":"budget is below the estimated artifact and fixed-table floor"});
    std::fs::write(
      format!("{path}.report.json"),
      serde_json::to_vec_pretty(&report)?,
    )?;
    println!("{report}");
    if mode == "plan" {
      return Ok(());
    }
    std::process::exit(75);
  }
  let divmod64_counter = if mode == "prove" && flags.controls {
    Some(Arc::new(AtomicUsize::new(0)))
  } else {
    None
  };
  let read_observer = if mode == "prove" && flags.controls {
    Some(Arc::new(ReadChannelObserver::new()))
  } else {
    None
  };
  let advice_cfg = ixvm::AdviceConfig {
    program: advice_program.as_ref(),
    tamper_channel: flags.tamper_hint.as_deref(),
    divmod64_override: None,
    divmod64_calls: divmod64_counter.clone(),
    read_observer: read_observer.clone(),
    ..ixvm::AdviceConfig::default()
  };
  let prepared =
    ixvm::prepare_streams_with(&program, &input.streams, &advice_cfg)?;
  let guess_channels = prepared.guess_channels;
  let hints = prepared.hints;
  let retained_streams = if mode == "prove" && flags.controls {
    Some(input.streams)
  } else {
    drop(input.streams);
    None
  };
  let start = Instant::now();
  let record = hints.execute(&entry, args.clone())?;
  let execute = start.elapsed().as_secs_f64();
  if !record.output.is_empty() {
    return Err("claim verifier returned a value".into());
  }
  let divmod64_calls =
    divmod64_counter.as_ref().map_or(0, |c| c.load(Ordering::Relaxed));
  if mode == "tiles" {
    #[cfg(feature = "compiled-trace")]
    {
      let (hosts, tiles, timings) = backend.check_device_tiles(&record)?;
      let report = json!({"host":hosts, "tiles":tiles, "device":timings});
      std::fs::write(path, serde_json::to_vec_pretty(&report)?)?;
      println!("{report}");
      if tiles.iter().any(|t| t.mismatches != 0 || t.noncanonical != 0) {
        return Err("device tiles differ from host population".into());
      }
      return Ok(());
    }
    #[cfg(not(feature = "compiled-trace"))]
    return Err("tiles requires the compiled-trace feature".into());
  }
  let batch = backend.plan_batch(&record, &options)?;
  let exec_stats = backend.execution_statistics(&record);
  let circuit_summary = summarize_statistics(&exec_stats);
  let mut report = json!({
    "plan": batch,
    "artifact_digest": artifact.to_string(),
    "pin": pin_report,
    "advice_blake3": advice_digest.map(|d| d.to_string()),
    "guess_channels": guess_channels,
    "execution_seconds": execute,
    "storage": record.storage_usage(),
    "queries": record.queries.len(),
    "instructions": record.instructions,
    "circuit_summary": circuit_summary,
    "execution_statistics": exec_stats,
    "parameters": backend.parameters(),
    "conjectured_security_bits": backend.parameters().conjectured_bits(),
    "verified": false,
  });
  let report_path = format!("{path}.report.json");
  std::fs::write(&report_path, serde_json::to_vec_pretty(&report)?)?;
  if mode == "plan" {
    report.as_object_mut().unwrap().remove("execution_statistics");
    println!("{report}");
    return Ok(());
  }
  if !batch.fits {
    eprintln!("proving estimate exceeds budget; see {report_path}");
    std::process::exit(75);
  }
  let layout = batch
    .layout
    .as_ref()
    .ok_or("the proving plan has no incremental layout")?;
  std::fs::write(format!("{path}.layout.json"), serde_json::to_vec(layout)?)?;
  let result = backend.prove_incremental_timed(
    &record,
    &entry,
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
  let raw = proof.to_bytes()?;
  let mut bytes = MAGIC.to_vec();
  bytes.extend(&raw);
  let key = backend.verifying_key_bytes()?;
  let claim = backend.claim(&entry, &args, &[])?;
  let vk = VerifyingKey::from_bytes(&key)?;
  let verify_start = Instant::now();
  check_proof_row_cap(
    &vk,
    &proof,
    pin_report.as_ref().and_then(|pin| pin.row_cap),
  )?;
  vk.verify(std::slice::from_ref(&claim), &proof)?;
  let verify_seconds = verify_start.elapsed().as_secs_f64();
  std::fs::write(path, bytes)?;
  // Sidecars make the proof immediately consumable by the recursive verifier.
  std::fs::write(format!("{path}.vk"), &key)?;
  let mut claims = 1u64.to_le_bytes().to_vec();
  claims.extend_from_slice(&(claim.len() as u64).to_le_bytes());
  for v in claim {
    claims.extend_from_slice(&v.as_canonical_u64().to_le_bytes());
  }
  std::fs::write(format!("{path}.claims"), claims)?;
  report["verified"] = true.into();
  report["trace_seconds"] = run.trace_seconds.into();
  report["proving_seconds"] = run.proving_seconds.into();
  report["verify_seconds"] = verify_seconds.into();
  report["population"] = serde_json::to_value(&run.population)?;
  report["peak_rss_bytes"] =
    aiur::trace::stark::planning::peak_resident_memory().into();
  report["shards"] = proof.proofs.len().into();
  report["proof_bytes"] = raw.len().into();
  report["key_digest"] = blake3::hash(&key).to_hex().to_string().into();
  if let (Some(streams), Some(observer)) = (retained_streams, read_observer) {
    let controls = run_prove_controls(
      &program,
      &plan,
      &backend,
      &vk,
      &proof,
      &options,
      &entry,
      &args,
      &streams,
      advice_program.as_ref(),
      flags.tamper_hint.as_deref(),
      &guess_channels,
      divmod64_calls,
      &observer,
    )?;
    report["controls"] = controls;
  }
  std::fs::write(report_path, serde_json::to_vec_pretty(&report)?)?;
  report.as_object_mut().unwrap().remove("execution_statistics");
  println!("{report}");
  Ok(())
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum VerifyPinMode {
  DefaultKeys,
  KeysFile(std::path::PathBuf),
  ArtifactDigest(String),
  AllowUnpinned,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct IxvmPin {
  artifact_digest: String,
  key_digest: Option<String>,
  entry_index: Option<u64>,
  source: String,
}

#[allow(dead_code)]
fn batch_proof_trace_rows(
  vk: &VerifyingKey,
  proof: &BatchProof,
) -> Result<u128, String> {
  ixvm::pin::batch_proof_trace_rows(vk, proof)
}

fn check_proof_row_cap(
  vk: &VerifyingKey,
  proof: &BatchProof,
  row_cap: Option<u64>,
) -> Result<u128, String> {
  ixvm::pin::check_proof_row_cap(vk, proof, row_cap)
}

fn is_hex_digest(s: &str) -> bool {
  s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn authenticate_pin_bytes(
  pin_label: &str,
  pin_bytes: &[u8],
  expected_digest: Option<&str>,
) -> Result<bool, String> {
  if let Some(want) = expected_digest {
    let actual = blake3::hash(pin_bytes).to_hex().to_string();
    if actual != want {
      return Err(format!(
        "pin {pin_label} hashes to {actual}, does not match --pin-digest {want}"
      ));
    }
    return Ok(true);
  }
  Ok(false)
}

fn check_compiled_verify_pin_policy(
  mode: &str,
  compiled_pin_target: bool,
  pin_path: Option<&str>,
  pin_digest: Option<&str>,
  allow_uncertified: bool,
) -> Result<(), String> {
  if mode != "verify" || !compiled_pin_target {
    return Ok(());
  }
  match (pin_path, pin_digest) {
    (Some(_), Some(_)) => Ok(()),
    (None, _) => {
      if allow_uncertified {
        eprintln!(
          "warning: verifying --ixvm-compiled without --pin / --pin-digest \
           (--allow-uncertified-ixvm / --allow-uncertified-pin); S8-04 \
           provenance and row_cap are NOT checked"
        );
        Ok(())
      } else {
        Err(
          "ixvm-proof verify --ixvm-compiled refused (S8-04): requires \
           --pin <FILE.pin.json> AND --pin-digest <64-hex> to enforce \
           authenticated S8-04 provenance and row_cap (pass \
           --allow-uncertified-ixvm or --allow-uncertified-pin to \
           explicitly opt in as uncertified)"
            .to_owned(),
        )
      }
    },
    (Some(path), None) => {
      if allow_uncertified {
        eprintln!(
          "warning: verifying --ixvm-compiled with unauthenticated pin {path} \
           (missing --pin-digest; --allow-uncertified-ixvm / \
           --allow-uncertified-pin); S8-04 metadata is NOT authenticated"
        );
        Ok(())
      } else {
        Err(format!(
          "ixvm-proof verify --ixvm-compiled refused (S8-04): pin file {path} \
           is unauthenticated (unsigned .pin.json metadata is not a trust \
           anchor; pass --pin-digest <64-hex> to authenticate its BLAKE3 \
           digest, or --allow-uncertified-ixvm / --allow-uncertified-pin to \
           explicitly opt in as uncertified)"
        ))
      }
    },
  }
}

fn check_authenticated_pin_bytes(
  pin_label: &str,
  pin_bytes: &[u8],
  expected_digest: Option<&str>,
  raw_artifact: &[u8],
  artifact: aiur::artifact::Digest,
  expected_entry: Option<&str>,
  policy: ixvm::pin::PinPolicy,
) -> Result<ixvm::pin::PinReport, String> {
  authenticate_pin_bytes(pin_label, pin_bytes, expected_digest)?;
  ixvm::pin::check_pin_bytes_with_policy(
    pin_label,
    pin_bytes,
    raw_artifact,
    artifact,
    expected_entry,
    policy,
  )
}

fn parse_verify_cli(
  raw: &[String],
) -> Result<(Vec<String>, VerifyPinMode, bool), String> {
  if raw.get(1).map(String::as_str) != Some("verify") {
    return Ok((raw.to_vec(), VerifyPinMode::DefaultKeys, false));
  }
  let mut positional = Vec::with_capacity(raw.len());
  let mut pin: Option<VerifyPinMode> = None;
  let mut compiled_pin = false;
  let mut set_pin = |next: VerifyPinMode| -> Result<(), String> {
    if pin.is_some() {
      return Err(
        "conflicting verify pin flags: choose at most one of --keys, --artifact-digest, or --allow-unpinned"
          .into(),
      );
    }
    pin = Some(next);
    Ok(())
  };
  let mut i = 0;
  while i < raw.len() {
    match raw[i].as_str() {
      "--ixvm-compiled" => {
        compiled_pin = true;
        i += 1;
      },
      "--allow-unpinned" => {
        set_pin(VerifyPinMode::AllowUnpinned)?;
        i += 1;
      },
      "--keys" => {
        let path = raw.get(i + 1).ok_or("missing path argument for --keys")?;
        set_pin(VerifyPinMode::KeysFile(std::path::PathBuf::from(path)))?;
        i += 2;
      },
      "--artifact-digest" => {
        let digest = raw
          .get(i + 1)
          .ok_or("missing hex digest argument for --artifact-digest")?
          .to_ascii_lowercase();
        if !is_hex_digest(&digest) {
          return Err(format!(
            "invalid --artifact-digest {digest:?}: expected 64 hex characters"
          ));
        }
        set_pin(VerifyPinMode::ArtifactDigest(digest))?;
        i += 2;
      },
      arg if i >= 2 && arg.starts_with("--") => {
        return Err(format!("unknown verify flag {arg:?}"));
      },
      _ => {
        positional.push(raw[i].clone());
        i += 1;
      },
    }
  }
  Ok((positional, pin.unwrap_or(VerifyPinMode::DefaultKeys), compiled_pin))
}

const V7_PARAMETERS_FIELDS: &[&str] = &[
  "parameters",
  "protocol",
  "v7",
  "log_blowup",
  "3",
  "max_log_arity",
  "4",
  "log_final_poly_len",
  "8",
  "num_queries",
  "187",
  "query_pow_bits",
  "28",
];
const V7_PARAMETERS_LINE: &str =
  "parameters protocol v7 log_blowup 3 max_log_arity 4 log_final_poly_len 8 num_queries 187 query_pow_bits 28";

fn parse_program_pin(
  contents: &str,
  source: &str,
  program: &str,
) -> Result<IxvmPin, String> {
  let mut found: Option<IxvmPin> = None;
  let mut seen_parameters = false;
  for (lineno, raw_line) in contents.lines().enumerate() {
    let line = raw_line.split('#').next().unwrap_or("").trim();
    if line.is_empty() {
      continue;
    }
    let fields: Vec<_> = line.split_whitespace().collect();
    if fields.first().copied() == Some("parameters") {
      if fields == ["parameters", "log_blowup", "2", "num_queries", "128"] {
        return Err(format!(
          "{source}:{}: Protocol v6 parameters line (`{line}`) was retired in Ix 0.6.0; expected `{V7_PARAMETERS_LINE}`",
          lineno + 1
        ));
      }
      if fields != V7_PARAMETERS_FIELDS {
        return Err(format!(
          "{source}:{}: unsupported parameters line `{line}` (expected `{V7_PARAMETERS_LINE}`)",
          lineno + 1
        ));
      }
      seen_parameters = true;
      continue;
    }
    if fields.first().copied() != Some(program) {
      continue;
    }
    if fields.len() < 3 || fields.len() > 4 {
      return Err(format!(
        "{source}:{}: malformed {program} pin line (expected 3 or 4 fields, got {})",
        lineno + 1,
        fields.len()
      ));
    }
    if program == "ixvm-c" && fields.len() != 4 {
      return Err(format!(
        "{source}:{}: malformed {program} pin line: missing required entry index",
        lineno + 1
      ));
    }
    let artifact_digest = fields[1].to_ascii_lowercase();
    let key_digest = fields[2].to_ascii_lowercase();
    if !is_hex_digest(&artifact_digest) || !is_hex_digest(&key_digest) {
      return Err(format!(
        "{source}:{}: malformed {program} hex digest",
        lineno + 1
      ));
    }
    let entry_index = match fields.get(3) {
      None => None,
      Some(raw_idx) => Some(raw_idx.parse::<u64>().map_err(|err| {
        format!(
          "{source}:{}: malformed {program} entry index: {err}",
          lineno + 1
        )
      })?),
    };
    if found.is_some() {
      return Err(format!(
        "{source}:{}: duplicate {program} pin line",
        lineno + 1
      ));
    }
    found = Some(IxvmPin {
      artifact_digest,
      key_digest: Some(key_digest),
      entry_index,
      source: source.to_owned(),
    });
  }
  if !seen_parameters {
    return Err(format!(
      "{source}: missing required `{V7_PARAMETERS_LINE}` line"
    ));
  }
  found.ok_or_else(|| format!("{source}: missing {program} pin entry"))
}

#[cfg(test)]
fn parse_ixvm_pin(contents: &str, source: &str) -> Result<IxvmPin, String> {
  parse_program_pin(contents, source, "ixvm-a")
}

fn locate_default_keys_file() -> Option<std::path::PathBuf> {
  let rel = std::path::Path::new("tools/formal-aiur.keys");
  if rel.is_file() {
    return Some(rel.to_path_buf());
  }
  if let Ok(exe) = std::env::current_exe() {
    for ancestor in exe.ancestors() {
      let candidate = ancestor.join(rel);
      if candidate.is_file() {
        return Some(candidate);
      }
    }
  }
  let manifest_fallback = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
    .join("../../tools/formal-aiur.keys");
  if manifest_fallback.is_file() {
    return Some(manifest_fallback);
  }
  None
}

fn resolve_verify_pin(
  mode: &VerifyPinMode,
  program: &str,
) -> Result<Option<IxvmPin>, String> {
  match mode {
    VerifyPinMode::AllowUnpinned => Ok(None),
    VerifyPinMode::ArtifactDigest(digest) => Ok(Some(IxvmPin {
      artifact_digest: digest.clone(),
      key_digest: None,
      entry_index: None,
      source: "--artifact-digest".to_owned(),
    })),
    VerifyPinMode::KeysFile(path) => {
      let text = std::fs::read_to_string(path)
        .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
      Ok(Some(parse_program_pin(&text, &path.display().to_string(), program)?))
    },
    VerifyPinMode::DefaultKeys => {
      let path = locate_default_keys_file().ok_or_else(|| {
        "cannot locate tools/formal-aiur.keys to verify artifact digest pin \
         (pass --keys PATH, --artifact-digest HEX, or --allow-unpinned)"
          .to_owned()
      })?;
      let text = std::fs::read_to_string(&path)
        .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
      Ok(Some(parse_program_pin(&text, &path.display().to_string(), program)?))
    },
  }
}

fn check_artifact_digest(
  actual: &str,
  pin: Option<&IxvmPin>,
  program: &str,
) -> Result<(), String> {
  let Some(pin) = pin else {
    return Ok(());
  };
  if actual != pin.artifact_digest {
    return Err(format!(
      "artifact digest {actual} does not match pinned {program} digest {} from {} \
       (pass --allow-unpinned to verify against an unpinned artifact)",
      pin.artifact_digest, pin.source
    ));
  }
  Ok(())
}

fn check_key_digest(actual: &str, expected: &str) -> Result<(), String> {
  if actual != expected {
    return Err(format!(
      "derived verifying key digest {actual} does not match pinned ixvm key digest {expected}"
    ));
  }
  Ok(())
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn parse_default_formal_aiur_keys_and_validate_digest() {
    let pin = resolve_verify_pin(&VerifyPinMode::DefaultKeys, "ixvm-a")
      .unwrap()
      .expect("default keys file yields an ixvm-a pin");
    assert!(is_hex_digest(&pin.artifact_digest));
    let key =
      pin.key_digest.as_deref().expect("ixvm-a pin includes key digest");
    assert!(is_hex_digest(key));
    check_artifact_digest(&pin.artifact_digest, Some(&pin), "ixvm-a").unwrap();
    check_key_digest(key, key).unwrap();

    let wrong = "0".repeat(64);
    let err = check_artifact_digest(&wrong, Some(&pin), "ixvm-a").unwrap_err();
    assert!(err.contains("does not match pinned ixvm-a digest"), "{err}");
    let err = check_key_digest(&wrong, key).unwrap_err();
    assert!(err.contains("does not match pinned ixvm key digest"), "{err}");
  }

  #[test]
  fn parse_verify_cli_supports_pin_flags_and_rejects_conflicts() {
    let args =
      |xs: &[&str]| xs.iter().map(|s| (*s).to_owned()).collect::<Vec<_>>();
    let (pos, mode, compiled) = parse_verify_cli(&args(&[
      "ixvm-proof",
      "verify",
      "a.ixa",
      "in.ixi",
      "p.bin",
    ]))
    .unwrap();
    assert_eq!(pos.len(), 5);
    assert_eq!(mode, VerifyPinMode::DefaultKeys);
    assert!(!compiled);

    let (pos, mode, compiled) = parse_verify_cli(&args(&[
      "ixvm-proof",
      "verify",
      "a.ixa",
      "in.ixi",
      "p.bin",
      "--ixvm-compiled",
      "--allow-unpinned",
    ]))
    .unwrap();
    assert_eq!(pos.len(), 5);
    assert_eq!(mode, VerifyPinMode::AllowUnpinned);
    assert!(compiled);

    let hex = "a".repeat(64);
    let (pos, mode, compiled) = parse_verify_cli(&args(&[
      "ixvm-proof",
      "verify",
      "a.ixa",
      "in.ixi",
      "p.bin",
      "--artifact-digest",
      &hex,
    ]))
    .unwrap();
    assert_eq!(pos.len(), 5);
    assert_eq!(mode, VerifyPinMode::ArtifactDigest(hex.clone()));
    assert!(!compiled);

    assert!(
      parse_verify_cli(&args(&[
        "ixvm-proof",
        "verify",
        "a.ixa",
        "in.ixi",
        "p.bin",
        "--allow-unpinned",
        "--artifact-digest",
        &hex,
      ]))
      .is_err()
    );
    assert!(
      parse_verify_cli(&args(&[
        "ixvm-proof",
        "verify",
        "a.ixa",
        "in.ixi",
        "p.bin",
        "--artifact-digest",
        "not-a-digest",
      ]))
      .is_err()
    );
  }

  #[test]
  fn parse_ixvm_pin_rejects_missing_or_malformed_entries_and_supports_ixvm_c() {
    assert!(
      parse_ixvm_pin("# comment only\nparameters log_blowup 2\n", "test")
        .is_err()
    );
    assert!(parse_ixvm_pin("ixvm-a short digest\n", "test").is_err());
    let dup = format!(
      "{V7_PARAMETERS_LINE}\nixvm-a {} {} 0\nixvm-a {} {} 0\n",
      "1".repeat(64),
      "2".repeat(64),
      "3".repeat(64),
      "4".repeat(64)
    );
    assert!(parse_ixvm_pin(&dup, "test").is_err());

    // Missing `parameters` line fails closed (parity with FormalKeys.lean).
    let no_params = format!("ixvm-a {} {} 0\n", "1".repeat(64), "2".repeat(64));
    let err = parse_ixvm_pin(&no_params, "no-params").unwrap_err();
    assert!(err.contains("missing required `parameters"), "{err}");

    // Legacy Protocol v6 `parameters log_blowup 2 num_queries 128` line fails closed.
    let v6_params = format!(
      "parameters log_blowup 2 num_queries 128\nixvm-a {} {} 0\n",
      "1".repeat(64),
      "2".repeat(64)
    );
    let err = parse_ixvm_pin(&v6_params, "v6-params").unwrap_err();
    assert!(err.contains("Protocol v6") && err.contains("retired"), "{err}");

    // Wrong `parameters` line fails closed.
    let bad_params = format!(
      "parameters log_blowup 3 num_queries 128\nixvm-a {} {} 0\n",
      "1".repeat(64),
      "2".repeat(64)
    );
    let err = parse_ixvm_pin(&bad_params, "bad-params").unwrap_err();
    assert!(err.contains("unsupported parameters line"), "{err}");

    // A 3-field `ixvm-c` line (missing entry_index) MUST be rejected.
    let ixvm_c_3field = format!(
      "{V7_PARAMETERS_LINE}\nixvm-c {} {}\n",
      "a".repeat(64),
      "b".repeat(64)
    );
    let err =
      parse_program_pin(&ixvm_c_3field, "3field", "ixvm-c").unwrap_err();
    assert!(err.contains("missing required entry index"), "{err}");

    // Extra trailing fields on `ixvm-a` or `ixvm-c` line MUST be rejected.
    let extra_fields = format!(
      "{V7_PARAMETERS_LINE}\nixvm-c {} {} 0 trailing\n",
      "a".repeat(64),
      "b".repeat(64)
    );
    let err = parse_program_pin(&extra_fields, "extra", "ixvm-c").unwrap_err();
    assert!(err.contains("expected 3 or 4 fields"), "{err}");

    let combined = format!(
      "{V7_PARAMETERS_LINE}\nixvm-a {} {} 0\nixvm-c {} {} 7\n",
      "1".repeat(64),
      "2".repeat(64),
      "a".repeat(64),
      "b".repeat(64),
    );
    let hand = parse_ixvm_pin(&combined, "combined").unwrap();
    assert_eq!(hand.artifact_digest, "1".repeat(64));
    assert_eq!(hand.key_digest.as_deref(), Some("2".repeat(64).as_str()));
    assert_eq!(hand.entry_index, Some(0));

    let comp = parse_program_pin(&combined, "combined", "ixvm-c").unwrap();
    assert_eq!(comp.artifact_digest, "a".repeat(64));
    assert_eq!(comp.key_digest.as_deref(), Some("b".repeat(64).as_str()));
    assert_eq!(comp.entry_index, Some(7));
  }

  #[test]
  fn compiled_verify_requires_authenticated_pin_and_rejects_tampered_pin_digest()
   {
    let args =
      |xs: &[&str]| xs.iter().map(|s| (*s).to_owned()).collect::<Vec<_>>();
    let hex_pin = "c".repeat(64);

    // CLI flag parsing for `--pin-digest` and `--allow-uncertified-ixvm`.
    let (_, flags) = parse_args_from(args(&[
      "ixvm-proof",
      "verify",
      "a.ixa",
      "in.ixi",
      "p.bin",
      "--ixvm-compiled",
      "--pin",
      "a.pin.json",
      "--pin-digest",
      &hex_pin,
    ]))
    .unwrap();
    assert_eq!(flags.pin.as_deref(), Some("a.pin.json"));
    assert_eq!(flags.pin_digest.as_deref(), Some(hex_pin.as_str()));
    assert!(!flags.allow_uncertified_pin);

    // `--pin-digest` without `--pin` rejected.
    assert!(
      parse_args_from(args(&[
        "ixvm-proof",
        "verify",
        "a.ixa",
        "in.ixi",
        "p.bin",
        "--pin-digest",
        &hex_pin,
      ]))
      .is_err()
    );
    // Malformed `--pin-digest` rejected.
    assert!(
      parse_args_from(args(&[
        "ixvm-proof",
        "verify",
        "a.ixa",
        "in.ixi",
        "p.bin",
        "--pin",
        "a.pin.json",
        "--pin-digest",
        "not-64-hex",
      ]))
      .is_err()
    );
    // `--allow-uncertified-ixvm` alias accepted.
    let (_, optin_flags) = parse_args_from(args(&[
      "ixvm-proof",
      "verify",
      "a.ixa",
      "in.ixi",
      "p.bin",
      "--ixvm-compiled",
      "--allow-uncertified-ixvm",
    ]))
    .unwrap();
    assert!(optin_flags.allow_uncertified_pin);

    // Wave 16 Finding 8A: omitting `--pin` under `verify --ixvm-compiled` fails closed.
    let err_no_pin =
      check_compiled_verify_pin_policy("verify", true, None, None, false)
        .unwrap_err();
    assert!(
      err_no_pin.contains("requires --pin")
        && err_no_pin.contains("--pin-digest"),
      "{err_no_pin}"
    );
    // Wave 16 Finding 8B: supplying `--pin` WITHOUT `--pin-digest` fails closed.
    let err_no_digest = check_compiled_verify_pin_policy(
      "verify",
      true,
      Some("a.pin.json"),
      None,
      false,
    )
    .unwrap_err();
    assert!(
      err_no_digest.contains("unauthenticated")
        && err_no_digest.contains("--pin-digest"),
      "{err_no_digest}"
    );
    // Explicit `--allow-uncertified-ixvm` / `--allow-uncertified-pin` opts in.
    check_compiled_verify_pin_policy("verify", true, None, None, true).unwrap();
    check_compiled_verify_pin_policy(
      "verify",
      true,
      Some("a.pin.json"),
      None,
      true,
    )
    .unwrap();
    // Positive: BOTH `--pin` AND `--pin-digest` passes policy gate.
    check_compiled_verify_pin_policy(
      "verify",
      true,
      Some("a.pin.json"),
      Some(&hex_pin),
      false,
    )
    .unwrap();
    // Non-compiled `verify` (handwritten `ixvm`) does not require `--pin`.
    check_compiled_verify_pin_policy("verify", false, None, None, false)
      .unwrap();

    // Wave 16 Finding 8B: forged/tampered `.pin.json` with mismatched `--pin-digest`
    // fails closed even when internal JSON digests match the artifact and even under
    // `AllowUncertified`.
    let honest_pin_bytes = br#"{"row_cap":1073741824}"#;
    let honest_digest = blake3::hash(honest_pin_bytes).to_hex().to_string();
    let forged_pin_bytes = br#"{"row_cap":549755813888}"#;
    assert!(
      authenticate_pin_bytes(
        "honest.pin.json",
        honest_pin_bytes,
        Some(&honest_digest)
      )
      .unwrap()
    );
    let err_tamper = authenticate_pin_bytes(
      "forged.pin.json",
      forged_pin_bytes,
      Some(&honest_digest),
    )
    .unwrap_err();
    assert!(err_tamper.contains("does not match --pin-digest"), "{err_tamper}");
    let err_checked = check_authenticated_pin_bytes(
      "forged.pin.json",
      forged_pin_bytes,
      Some(&honest_digest),
      b"dummy",
      aiur::artifact::Digest::of(b"dummy"),
      None,
      ixvm::pin::PinPolicy::AllowUncertified,
    )
    .unwrap_err();
    assert!(
      err_checked.contains("does not match --pin-digest"),
      "{err_checked}"
    );
  }

  #[test]
  fn check_proof_row_cap_weights_vectorized_circuits_against_vk() {
    use aiur::{
      bytecode::{Entry, Function, Instruction, Type, VERSION},
      trace::{
        Action, Chip, ChipDepth, ColumnWrite, FunctionPlan, Polynomial,
        PopulationStep, Send, TraceArtifact, VectorizedChip,
      },
      value::IoType,
    };
    use multi_stark::p3_field::PrimeCharacteristicRing;

    let mut code = Vec::new();
    let mut reg = 1usize;
    for _ in 0..4 {
      code.push(Instruction::Call {
        function: 1,
        args: vec![0],
        dest: vec![reg],
      });
      reg += 1;
    }
    code.push(Instruction::Ret { value: vec![0] });
    let program = Program {
      version: VERSION,
      modulus: 0xffff_ffff_0000_0001,
      functions: vec![
        Function {
          name: "main".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: reg,
          code,
        },
        Function {
          name: "worker".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 1,
          code: vec![Instruction::Ret { value: vec![0] }],
        },
      ],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "main".into(),
        function: 0,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    };
    let steps = (0..4)
      .map(|i| PopulationStep {
        guard: Polynomial::Const(1),
        action: Action::Call {
          name: "worker".into(),
          args: vec![Polynomial::Var(0)],
          dest: vec![1 + i],
        },
      })
      .collect();
    let trace = TraceArtifact {
      version: 4,
      modulus: 0xffff_ffff_0000_0001,
      limbs: vec![],
      chips: vec![
        Chip {
          name: "main".into(),
          width: 6,
          activation: 5,
          inputs: vec![0],
          output: vec![Polynomial::Var(0)],
          constraints: vec![Polynomial::Mul(Box::new([
            Polynomial::Var(5),
            Polynomial::Sub(Box::new([
              Polynomial::Var(5),
              Polynomial::Const(1),
            ])),
          ]))],
          sends: (0..4)
            .map(|i| Send {
              channel: "worker".into(),
              args: vec![Polynomial::Var(0)],
              result: vec![1 + i],
              enable: Polynomial::Var(5),
            })
            .collect(),
          memory: vec![],
          depth: ChipDepth::default(),
        },
        Chip {
          name: "worker".into(),
          width: 3,
          activation: 2,
          inputs: vec![0],
          output: vec![Polynomial::Var(1)],
          constraints: vec![],
          sends: vec![],
          memory: vec![],
          depth: ChipDepth::default(),
        },
      ],
      functions: vec![
        FunctionPlan {
          name: "main".into(),
          chip: "main".into(),
          witnesses: 5,
          inputs: vec![0],
          output: vec![0],
          steps,
          writes: (0..5)
            .map(|col| ColumnWrite {
              column: col,
              source: col,
              guard: Polynomial::Const(1),
            })
            .collect(),
        },
        FunctionPlan {
          name: "worker".into(),
          chip: "worker".into(),
          witnesses: 1,
          inputs: vec![0],
          output: vec![0],
          steps: vec![],
          writes: vec![
            ColumnWrite { column: 0, source: 0, guard: Polynomial::Const(1) },
            ColumnWrite { column: 1, source: 0, guard: Polynomial::Const(1) },
          ],
        },
      ],
      groups: vec![],
      vectorized: vec![VectorizedChip { chip: "worker".into(), lanes: 4 }],
    };

    let checked = program.check_field::<Val>().unwrap();
    let plan = TracePlan::new(&checked, trace).unwrap();
    let params = Parameters::default();
    let backend = Backend::for_batch_on_device(&plan, params, None).unwrap();
    let vk = VerifyingKey::from_bytes(&backend.verifying_key_bytes().unwrap())
      .unwrap();

    // Expect weight 1 for `main` and weight 4 for vectorized `worker`.
    assert_eq!(vk.admission().row_weights, vec![1, 4]);

    let record = checked.execute("main", vec![Val::ONE]).unwrap();
    let plan_summary =
      backend.plan_batch(&record, &Options::default()).unwrap();
    let layout = plan_summary.layout.as_ref().unwrap();
    let batch = backend
      .prove_incremental(
        &record,
        "main",
        &[Val::ONE],
        &record.output,
        layout,
        plan_summary.retention(),
      )
      .unwrap();

    // Unweighted rows = 2^0 (`main`) + 2^0 (`worker`) = 2, while C6-weighted rows
    // = 1*1 + 1*4 = 5. A cap of 4 exceeds unweighted rows (2 <= 4) yet MUST fail
    // closed under C6 weighting (5 > 4)!
    let weighted = batch_proof_trace_rows(&vk, &batch).unwrap();
    assert_eq!(weighted, 5);
    assert_eq!(check_proof_row_cap(&vk, &batch, Some(5)).unwrap(), 5);
    assert_eq!(check_proof_row_cap(&vk, &batch, None).unwrap(), 5);
    let err = check_proof_row_cap(&vk, &batch, Some(4)).unwrap_err();
    assert!(err.contains("S8-04 row_cap refused"), "{err}");

    // Even with `row_cap = None`, Goldilocks max 2^39 weighted ceiling is enforced.
    let mut forged = batch;
    // Set `worker` log_degree = 38 => unweighted 2^1 + 2^38 < 2^39, weighted 2 + 4*2^38 > 2^39!
    forged.preamble.headers[0].log_degrees[1] = 38;
    let err_default = check_proof_row_cap(&vk, &forged, None).unwrap_err();
    assert!(err_default.contains("S8-04 row_cap refused"), "{err_default}");
  }
}

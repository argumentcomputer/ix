//! Automated side-by-side parity and STARK benchmark harness comparing an
//! `IxCCAiur`-compiled IxVM `.ixa` artifact against hand-written `IxVM` across
//! `claims.ixt` suites and `.ixf` fixtures (`nat-add-comm.ixf`), including
//! `--pin` + wrong-pin controls, `--controls`, `ix-prover wrap-check`
//! (`CompressWrap`), and optional Endpoint 1 `single_circuit_prove`.
use aiur::{
  artifact::{Case, Digest, Package, load_cases},
  bytecode::{CheckedProgram, Program},
  field::{FieldBackend, NativeField},
  library::{advice::ReadChannelObserver, io::Invocation},
  trace::{
    TracePlan,
    stark::{
      Backend, LookupGroupPolicy, Parameters, VerifyingKey, planning::Options,
    },
  },
};
use ixvm::fft::{FftSummary, mega, ms_per_gbfly, pct, ratio_u128};
use multi_stark::{p3_field::PrimeField64, types::Val};
use serde_json::{Value, json};
use std::{
  collections::HashSet,
  error::Error,
  fmt::Write as _,
  path::{Path, PathBuf},
  process::Command,
  sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
  },
  time::Instant,
};

const USAGE: &str = "usage: ixvm-proof bench-compare COMPILED.ixa HANDWRITTEN.ixa \
  [--cases CASES.ixt] [--fixture FIXTURE.ixf] [--filter SUBSTR]... \
  [--prove SUBSTR]... [--prove-all] [--pin PIN.json] [--allow-uncertified-pin] [--advice ADVICE.ixa] \
  [--lazy-assumed] [--controls] [--wrap-check] [--ix-prover-bin PATH] \
  [--single-circuit LAYOUT.json FIXED.bin] [--single-circuit-bin PATH] \
  [--exec-samples N] [--out-dir DIR] [--markdown-out PATH] [--report-out PATH]";

struct BenchConfig {
  compiled: String,
  handwritten: String,
  cases: Option<String>,
  fixture: Option<String>,
  filters: Vec<String>,
  prove_filters: Vec<String>,
  prove_all: bool,
  pin: Option<String>,
  allow_uncertified_pin: bool,
  advice: Option<String>,
  lazy_assumed: bool,
  controls: bool,
  wrap_check: bool,
  ix_prover_bin: Option<String>,
  single_circuit: Option<(String, String)>,
  single_circuit_bin: Option<String>,
  exec_samples: usize,
  out_dir: Option<String>,
  markdown_out: Option<String>,
  report_out: Option<String>,
}

fn parse_config(
  mut raw: impl Iterator<Item = String>,
) -> Result<BenchConfig, String> {
  let mut pos = Vec::new();
  let mut cases = None;
  let mut fixture = None;
  let mut filters = Vec::new();
  let mut prove_filters = Vec::new();
  let mut prove_all = false;
  let mut pin = None;
  let mut allow_uncertified_pin = false;
  let mut advice = None;
  let mut lazy_assumed = false;
  let mut controls = false;
  let mut wrap_check = false;
  let mut ix_prover_bin = None;
  let mut single_circuit = None;
  let mut single_circuit_bin = None;
  let mut exec_samples = 1usize;
  let mut out_dir = None;
  let mut markdown_out = None;
  let mut report_out = None;

  while let Some(arg) = raw.next() {
    match arg.as_str() {
      "--cases" => {
        cases = Some(raw.next().ok_or("--cases requires CASES.ixt")?);
      },
      "--fixture" => {
        fixture = Some(raw.next().ok_or("--fixture requires FIXTURE.ixf")?);
      },
      "--filter" => {
        filters.push(raw.next().ok_or("--filter requires a substring")?);
      },
      "--prove" => {
        prove_filters.push(raw.next().ok_or("--prove requires a substring")?);
      },
      "--prove-all" => prove_all = true,
      "--pin" => {
        pin = Some(raw.next().ok_or("--pin requires PIN.json")?);
      },
      "--allow-uncertified-pin" => allow_uncertified_pin = true,
      "--advice" => {
        advice = Some(raw.next().ok_or("--advice requires ADVICE.ixa")?);
      },
      "--lazy-assumed" => lazy_assumed = true,
      "--controls" => controls = true,
      "--wrap-check" => wrap_check = true,
      "--ix-prover-bin" => {
        ix_prover_bin =
          Some(raw.next().ok_or("--ix-prover-bin requires PATH")?);
      },
      "--single-circuit" => {
        let layout = raw
          .next()
          .ok_or("--single-circuit requires LAYOUT.json FIXED.bin")?;
        let fixed = raw
          .next()
          .ok_or("--single-circuit requires LAYOUT.json FIXED.bin")?;
        single_circuit = Some((layout, fixed));
      },
      "--single-circuit-bin" => {
        single_circuit_bin =
          Some(raw.next().ok_or("--single-circuit-bin requires PATH")?);
      },
      "--exec-samples" => {
        let s =
          raw.next().ok_or("--exec-samples requires a positive integer")?;
        exec_samples = s
          .parse::<usize>()
          .map_err(|e| format!("invalid --exec-samples {s:?}: {e}"))?;
        if exec_samples == 0 {
          return Err("--exec-samples must be at least 1".into());
        }
      },
      "--out-dir" => {
        out_dir = Some(raw.next().ok_or("--out-dir requires DIR")?);
      },
      "--markdown-out" => {
        markdown_out = Some(raw.next().ok_or("--markdown-out requires PATH")?);
      },
      "--report-out" => {
        report_out = Some(raw.next().ok_or("--report-out requires PATH")?);
      },
      "-h" | "--help" => return Err(USAGE.into()),
      other if other.starts_with("--") => {
        return Err(format!("unknown bench-compare option {other}\n{USAGE}"));
      },
      other => pos.push(other.to_owned()),
    }
  }
  if pos.len() != 2 {
    return Err(USAGE.into());
  }
  if cases.is_none() && fixture.is_none() {
    return Err(
      "bench-compare requires at least one of --cases CASES.ixt or --fixture FIXTURE.ixf"
        .into(),
    );
  }
  let mut iter = pos.into_iter();
  Ok(BenchConfig {
    compiled: iter.next().unwrap(),
    handwritten: iter.next().unwrap(),
    cases,
    fixture,
    filters,
    prove_filters,
    prove_all,
    pin,
    allow_uncertified_pin,
    advice,
    lazy_assumed,
    controls,
    wrap_check,
    ix_prover_bin,
    single_circuit,
    single_circuit_bin,
    exec_samples,
    out_dir,
    markdown_out,
    report_out,
  })
}

fn matches_any(label: &str, patterns: &[String]) -> bool {
  let lower = label.to_ascii_lowercase();
  patterns.iter().any(|p| lower.contains(&p.to_ascii_lowercase()))
}

fn slugify(label: &str, idx: usize) -> String {
  let mut slug = format!("case_{idx:02}_");
  let mut prev_us = true;
  for ch in label.chars() {
    if ch.is_ascii_alphanumeric() {
      slug.push(ch.to_ascii_lowercase());
      prev_us = false;
    } else if !prev_us {
      slug.push('_');
      prev_us = true;
    }
    if slug.len() >= 56 {
      break;
    }
  }
  slug.trim_end_matches('_').to_owned()
}

fn median_f64(values: &mut [f64]) -> f64 {
  values.sort_by(f64::total_cmp);
  let mid = values.len() / 2;
  if values.len() % 2 == 1 {
    values[mid]
  } else {
    f64::midpoint(values[mid - 1], values[mid])
  }
}

fn mutate_pin_package_blake3(pin_bytes: &[u8]) -> Result<Vec<u8>, String> {
  let mut pin: Value = serde_json::from_slice(pin_bytes)
    .map_err(|e| format!("invalid pin JSON: {e}"))?;
  let hex = pin
    .get("package_blake3")
    .and_then(Value::as_str)
    .ok_or("pin JSON missing package_blake3")?;
  let mut mutated = hex.to_owned();
  let first = mutated
    .as_bytes()
    .first()
    .copied()
    .ok_or("pin JSON has empty package_blake3")?;
  let flipped = if first == b'0' { "1" } else { "0" };
  mutated.replace_range(0..1, flipped);
  pin["package_blake3"] = Value::String(mutated);
  serde_json::to_vec(&pin).map_err(|e| e.to_string())
}

fn verify_pin_with_control(
  pin_path: &Path,
  raw_artifact: &[u8],
  digest: Digest,
  policy: ixvm::pin::PinPolicy,
) -> Result<Value, Box<dyn Error>> {
  let report = ixvm::pin::check_pin_with_policy(
    pin_path,
    raw_artifact,
    digest,
    Some("IxVM::verify_claim"),
    policy,
  )?;
  let pin_bytes = std::fs::read(pin_path)?;
  let bad_bytes = mutate_pin_package_blake3(&pin_bytes)?;
  let wrong_pin_err = match ixvm::pin::check_pin_bytes_with_policy(
    "<wrong-pin-control>",
    &bad_bytes,
    raw_artifact,
    digest,
    Some("IxVM::verify_claim"),
    policy,
  ) {
    Ok(_) => {
      return Err(
        "CONTROL FAILED: check_pin_bytes accepted mutated package_blake3"
          .into(),
      );
    },
    Err(err) => err,
  };
  Ok(json!({
    "pin": report,
    "wrong_pin_rejected": true,
    "wrong_pin_error": wrong_pin_err,
  }))
}

pub(super) fn resolve_sibling_bin(
  explicit: Option<&str>,
  relative: &[&str],
  label: &str,
) -> Result<PathBuf, Box<dyn Error>> {
  if let Some(path) = explicit {
    let p = PathBuf::from(path);
    if !p.exists() {
      return Err(
        format!("{label} binary not found at {}", p.display()).into(),
      );
    }
    return Ok(p);
  }
  let exe = std::env::current_exe()?;
  let dir = exe.parent().ok_or_else(|| {
    format!("cannot determine directory of {}", exe.display())
  })?;
  let mut candidate = dir.to_path_buf();
  for part in relative {
    candidate.push(part);
  }
  if candidate.exists() {
    return Ok(candidate);
  }
  Err(
    format!(
      "cannot locate sibling {label} binary at {} (pass explicit binary flag)",
      candidate.display()
    )
    .into(),
  )
}

struct LoadedArtifact {
  path: String,
  bytes: usize,
  digest: Digest,
  program: CheckedProgram<NativeField<Val>>,
  trace: Option<aiur::trace::TraceArtifact<u64>>,
}

fn load_artifact(path: &str) -> Result<LoadedArtifact, Box<dyn Error>> {
  let (raw, digest) = aiur::artifact::read(Path::new(path))?;
  let bytes = raw.len();
  let package = Package::decode(&raw)?;
  let trace = package.trace;
  let mut program = package.program.check_field::<Val>()?;
  if let Some(t) = &trace {
    program.track_depth(t)?;
  }
  Ok(LoadedArtifact { path: path.to_owned(), bytes, digest, program, trace })
}

struct ExecOutcome {
  accepted: bool,
  cold_ms: f64,
  warm_ms: Option<f64>,
  queries: usize,
  instructions: u64,
  error: Option<String>,
}

fn run_exec_case(
  program: &CheckedProgram<NativeField<Val>>,
  invocation: &Invocation,
  advice_program: Option<&Program>,
  needed_assumed: Option<Arc<HashSet<[u8; 32]>>>,
  info_observer: Option<Arc<ixvm::InfoKeyObserver>>,
  exec_samples: usize,
) -> Result<ExecOutcome, Box<dyn Error>> {
  let args = program.field().decode(&invocation.args)?;
  let cfg = ixvm::AdviceConfig {
    program: advice_program,
    needed_assumed,
    info_observer,
    ..ixvm::AdviceConfig::default()
  };
  let prepared =
    ixvm::prepare_streams_with(program, &invocation.streams, &cfg)?;
  let start = Instant::now();
  let res = prepared.hints.execute(&invocation.entry, args.clone());
  let cold_ms = start.elapsed().as_secs_f64() * 1_000.0;
  match res {
    Ok(record) => {
      if !record.output.is_empty() {
        return Ok(ExecOutcome {
          accepted: false,
          cold_ms,
          warm_ms: None,
          queries: record.queries.len(),
          instructions: record.instructions,
          error: Some("claim verifier returned a value".into()),
        });
      }
      let queries = record.queries.len();
      let instructions = record.instructions;
      drop(record);
      let warm_ms = if exec_samples > 1 {
        let mut samples = Vec::with_capacity(exec_samples);
        for _ in 0..exec_samples {
          let t0 = Instant::now();
          let rec = prepared.hints.execute(&invocation.entry, args.clone())?;
          samples.push(t0.elapsed().as_secs_f64() * 1_000.0);
          drop(rec);
        }
        Some(median_f64(&mut samples))
      } else {
        None
      };
      Ok(ExecOutcome {
        accepted: true,
        cold_ms,
        warm_ms,
        queries,
        instructions,
        error: None,
      })
    },
    Err(err) => Ok(ExecOutcome {
      accepted: false,
      cold_ms,
      warm_ms: None,
      queries: 0,
      instructions: 0,
      error: Some(err.to_string()),
    }),
  }
}

struct ProveSideResult {
  impl_label: &'static str,
  active_circuits: usize,
  total_circuits: usize,
  active_stage1_cols: usize,
  raw_rows: usize,
  padded_rows: usize,
  stage1_words: usize,
  exec_ms: f64,
  trace_ms: f64,
  prove_ms: f64,
  verify_ms: f64,
  proof_bytes: usize,
  shards: usize,
  security_bits: usize,
  key_digest: String,
  fft: FftSummary,
  controls: Option<Value>,
  wrap_check: Option<Value>,
}

impl ProveSideResult {
  fn to_json(&self) -> Value {
    json!({
      "impl": self.impl_label,
      "active_circuits": self.active_circuits,
      "total_circuits": self.total_circuits,
      "active_stage1_cols": self.active_stage1_cols,
      "raw_rows": self.raw_rows,
      "padded_rows": self.padded_rows,
      "stage1_words": self.stage1_words,
      "exec_ms": self.exec_ms,
      "trace_ms": self.trace_ms,
      "prove_ms": self.prove_ms,
      "verify_ms": self.verify_ms,
      "proof_bytes": self.proof_bytes,
      "shards": self.shards,
      "conjectured_security_bits": self.security_bits,
      "key_digest": self.key_digest,
      "ms_per_gbfly": ms_per_gbfly(self.prove_ms, self.fft.total_fft_butterflies),
      "fft": self.fft.to_json_top(15),
      "controls": self.controls,
      "wrap_check": self.wrap_check,
    })
  }
}

fn run_wrap_check(
  ix_prover_bin: &Path,
  vk_path: &Path,
  claims_path: &Path,
  proof_path: &Path,
) -> Result<Value, Box<dyn Error>> {
  let out = Command::new(ix_prover_bin)
    .arg("wrap-check")
    .arg(vk_path)
    .arg(claims_path)
    .arg(proof_path)
    .output()?;
  if !out.status.success() {
    let stderr = String::from_utf8_lossy(&out.stderr);
    let stdout = String::from_utf8_lossy(&out.stdout);
    return Err(
      format!(
        "ix-prover wrap-check failed ({}):\nstdout: {stdout}\nstderr: {stderr}",
        out.status
      )
      .into(),
    );
  }
  let parsed: Value = serde_json::from_slice(&out.stdout)?;
  let ok = parsed["verified"].as_bool() == Some(true)
    && parsed["rejected_tampered_claim"].as_bool() == Some(true)
    && parsed["rejected_tampered_proof"].as_bool() == Some(true)
    && parsed["rejected_wrong_key_pin"].as_bool() == Some(true);
  if !ok {
    return Err(
      format!("ix-prover wrap-check did not pass all checks: {parsed}").into(),
    );
  }
  Ok(parsed)
}

fn prove_one(
  impl_label: &'static str,
  program: &CheckedProgram<NativeField<Val>>,
  plan: &TracePlan<'_, NativeField<Val>>,
  backend: &Backend<'_, '_, NativeField<Val>>,
  invocation: &Invocation,
  advice_program: Option<&Program>,
  needed_assumed: Option<Arc<HashSet<[u8; 32]>>>,
  run_controls: bool,
  wrap_check_bin: Option<&Path>,
  out_prefix: &Path,
) -> Result<ProveSideResult, Box<dyn Error>> {
  let args = program.field().decode(&invocation.args)?;
  let divmod64_counter = run_controls.then(|| Arc::new(AtomicUsize::new(0)));
  let read_observer =
    run_controls.then(|| Arc::new(ReadChannelObserver::new()));
  let cfg = ixvm::AdviceConfig {
    program: advice_program,
    tamper_channel: None,
    divmod64_override: None,
    divmod64_calls: divmod64_counter.clone(),
    read_observer: read_observer.clone(),
    needed_assumed,
    needed_blobs: None,
    info_observer: None,
  };
  let prepared =
    ixvm::prepare_streams_with(program, &invocation.streams, &cfg)?;
  let guess_channels = prepared.guess_channels;
  let start = Instant::now();
  let record = prepared.hints.execute(&invocation.entry, args.clone())?;
  let exec_ms = start.elapsed().as_secs_f64() * 1_000.0;
  if !record.output.is_empty() {
    return Err(
      format!("{impl_label}: claim verifier returned a value").into(),
    );
  }
  let divmod64_calls =
    divmod64_counter.as_ref().map_or(0, |c| c.load(Ordering::Relaxed));
  let options = Options::read(None, None, None)?;
  let batch = backend.plan_batch(&record, &options)?;
  if !batch.fits {
    return Err(
      format!("{impl_label}: trace exceeds default memory budget").into(),
    );
  }
  let layout = batch
    .layout
    .as_ref()
    .ok_or("the proving plan has no incremental layout")?;
  let exec_stats = backend.execution_statistics(&record);
  let summary = super::summarize_statistics(&exec_stats);
  let fft = FftSummary::from_layout(&exec_stats, layout);
  let run = backend.prove_incremental_timed(
    &record,
    &invocation.entry,
    &args,
    &[],
    layout,
    batch.retention(),
    batch.pipelined,
  )?;
  drop(record);
  let proof = run.proof;
  let raw = proof.to_bytes()?;
  let mut bytes = super::MAGIC.to_vec();
  bytes.extend(&raw);
  let key = backend.verifying_key_bytes()?;
  let claim = backend.claim(&invocation.entry, &args, &[])?;
  let vk = VerifyingKey::from_bytes(&key)?;
  let v0 = Instant::now();
  vk.verify(std::slice::from_ref(&claim), &proof)?;
  let verify_ms = v0.elapsed().as_secs_f64() * 1_000.0;

  let prefix = out_prefix.display();
  let proof_path = PathBuf::from(format!("{prefix}.proof"));
  let vk_path = PathBuf::from(format!("{prefix}.vk"));
  let claims_path = PathBuf::from(format!("{prefix}.claims"));
  std::fs::write(&proof_path, bytes)?;
  std::fs::write(&vk_path, &key)?;
  let mut claims = 1u64.to_le_bytes().to_vec();
  claims.extend_from_slice(&(claim.len() as u64).to_le_bytes());
  for v in claim {
    claims.extend_from_slice(&v.as_canonical_u64().to_le_bytes());
  }
  std::fs::write(&claims_path, claims)?;

  let controls = if let Some(observer) = read_observer {
    Some(super::run_prove_controls(
      program,
      plan,
      backend,
      &vk,
      &proof,
      &options,
      &invocation.entry,
      &args,
      &invocation.streams,
      advice_program,
      None,
      &guess_channels,
      divmod64_calls,
      &observer,
    )?)
  } else {
    None
  };

  let wrap_check = match wrap_check_bin {
    Some(bin) => {
      Some(run_wrap_check(bin, &vk_path, &claims_path, &proof_path)?)
    },
    None => None,
  };

  let as_usize = |k: &str| -> usize {
    summary[k].as_u64().and_then(|v| usize::try_from(v).ok()).unwrap_or(0)
  };
  Ok(ProveSideResult {
    impl_label,
    active_circuits: as_usize("active_circuits"),
    total_circuits: as_usize("total_circuits"),
    active_stage1_cols: as_usize("active_stage1_cols"),
    raw_rows: as_usize("raw_rows"),
    padded_rows: as_usize("padded_rows"),
    stage1_words: as_usize("stage1_words"),
    exec_ms,
    trace_ms: run.trace_seconds * 1_000.0,
    prove_ms: run.proving_seconds * 1_000.0,
    verify_ms,
    proof_bytes: raw.len(),
    shards: proof.proofs.len(),
    security_bits: backend.parameters().conjectured_bits(),
    key_digest: blake3::hash(&key).to_hex().to_string(),
    fft,
    controls,
    wrap_check,
  })
}

fn run_single_circuit_case(
  bin: &Path,
  compiled_path: &str,
  layout_path: &str,
  fixed_path: &str,
  invocation: &Invocation,
  pin_path: Option<&str>,
  advice_path: Option<&str>,
  controls: bool,
  out_prefix: &Path,
) -> Result<Value, Box<dyn Error>> {
  let prefix = out_prefix.display();
  let ixi_path = PathBuf::from(format!("{prefix}.ixi"));
  let report_path = PathBuf::from(format!("{prefix}.single_circuit.json"));
  invocation.store(&ixi_path)?;
  let mut cmd = Command::new(bin);
  cmd
    .arg(compiled_path)
    .arg(layout_path)
    .arg(fixed_path)
    .arg("--ixvm-io")
    .arg(&ixi_path)
    .arg("--report-out")
    .arg(&report_path);
  if let Some(pin) = pin_path {
    cmd.arg("--pin").arg(pin);
  }
  if let Some(adv) = advice_path {
    cmd.arg("--advice").arg(adv);
  }
  if controls {
    cmd.arg("--controls");
  }
  let out = cmd.output()?;
  if !out.status.success() {
    let stderr = String::from_utf8_lossy(&out.stderr);
    let stdout = String::from_utf8_lossy(&out.stdout);
    return Err(
      format!(
        "single_circuit_prove failed ({}):\nstdout: {stdout}\nstderr: {stderr}",
        out.status
      )
      .into(),
    );
  }
  let report: Value = serde_json::from_slice(&std::fs::read(&report_path)?)?;
  if report["verified"].as_bool() != Some(true) {
    return Err(format!("single_circuit_prove not verified: {report}").into());
  }
  if controls && report["controls"]["all_passed"].as_bool() != Some(true) {
    return Err(
      format!("single_circuit_prove controls failed: {}", report["controls"])
        .into(),
    );
  }
  Ok(report)
}

fn escape_md(s: &str) -> String {
  s.replace('|', "\\|")
}

#[allow(clippy::cast_precision_loss)]
fn mb(bytes: usize) -> f64 {
  bytes as f64 / (1024.0 * 1024.0)
}

fn short_hex(hex: &str) -> &str {
  &hex[..hex.len().min(12)]
}

struct ParityRow {
  label: String,
  expected_accept: bool,
  compiled: ExecOutcome,
  handwritten: ExecOutcome,
  parity_ok: bool,
  verdict_ok: bool,
}

struct ProveCaseReport {
  label: String,
  compiled: ProveSideResult,
  handwritten: ProveSideResult,
  single_circuit: Option<Value>,
}

fn render_markdown(
  compiled: &LoadedArtifact,
  handwritten: &LoadedArtifact,
  pin_report: Option<&Value>,
  advice_digest: Option<Digest>,
  exec_samples: usize,
  parity_rows: &[ParityRow],
  proved: &[ProveCaseReport],
) -> String {
  let mut md = String::new();
  let total = parity_rows.len();
  let parity_pass = parity_rows.iter().filter(|r| r.parity_ok).count();
  let verdict_pass = parity_rows.iter().filter(|r| r.verdict_ok).count();
  let compiled_hex = compiled.digest.to_string();
  let hand_hex = handwritten.digest.to_string();

  let _ = writeln!(
    md,
    "## IxVM Compiled vs Hand-Written Benchmark & Parity Report\n"
  );
  let _ = writeln!(
    md,
    "- **Compiled `.ixa`:** `{}` ({:.2} MB, blake3 `{}`)",
    compiled.path,
    mb(compiled.bytes),
    short_hex(&compiled_hex)
  );
  let _ = writeln!(
    md,
    "- **Hand-written `.ixa`:** `{}` ({:.2} MB, blake3 `{}`)",
    handwritten.path,
    mb(handwritten.bytes),
    short_hex(&hand_hex)
  );
  if let Some(pin) = pin_report {
    let checked = pin["pin"]["checked"].as_bool() == Some(true);
    let wrong_rej = pin["wrong_pin_rejected"].as_bool() == Some(true);
    let _ = writeln!(
      md,
      "- **Pin (`ixcc-aiur-pin/1`):** {} (wrong-pin negative control: {})",
      if checked { "PASS" } else { "FAIL" },
      if wrong_rej { "PASS (rejected)" } else { "FAIL" }
    );
  }
  if let Some(dig) = advice_digest {
    let adv_hex = dig.to_string();
    let _ =
      writeln!(md, "- **Advice `.ixa`:** blake3 `{}`", short_hex(&adv_hex));
  }
  let _ = writeln!(
    md,
    "- **Verdict Parity:** **{parity_pass}/{total}** bit-exact (`{verdict_pass}/{total}` expected verdicts)\n"
  );

  let _ = writeln!(md, "### 1. Case Parity & Execution Sweep\n");
  if exec_samples > 1 {
    let _ = writeln!(
      md,
      "| Case | Expect | Compiled | Hand-written | Parity | Comp Cold (ms) | Hand Cold (ms) | Comp Warm ({exec_samples}x med ms) | Hand Warm ({exec_samples}x med ms) | Warm Ratio | Comp Queries | Hand Queries |"
    );
    let _ = writeln!(
      md,
      "| --- | --- | --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"
    );
  } else {
    let _ = writeln!(
      md,
      "| Case | Expect | Compiled | Hand-written | Parity | Comp Exec (ms) | Hand Exec (ms) | Ratio | Comp Queries | Hand Queries |"
    );
    let _ = writeln!(
      md,
      "| --- | --- | --- | --- | --- | ---: | ---: | ---: | ---: | ---: |"
    );
  }
  for row in parity_rows {
    let exp = if row.expected_accept { "accept" } else { "reject" };
    let comp_v = if row.compiled.accepted { "accept" } else { "reject" };
    let hand_v = if row.handwritten.accepted { "accept" } else { "reject" };
    let parity = if row.parity_ok && row.verdict_ok {
      "PASS"
    } else if row.parity_ok {
      "UNEXPECTED"
    } else {
      "MISMATCH"
    };
    if exec_samples > 1 {
      let cw = row.compiled.warm_ms.unwrap_or(row.compiled.cold_ms);
      let hw = row.handwritten.warm_ms.unwrap_or(row.handwritten.cold_ms);
      let ratio = if hw > 0.0 { cw / hw } else { 0.0 };
      let _ = writeln!(
        md,
        "| {} | {} | {} | {} | {} | {:.2} | {:.2} | {:.2} | {:.2} | {:.2}x | {} | {} |",
        escape_md(&row.label),
        exp,
        comp_v,
        hand_v,
        parity,
        row.compiled.cold_ms,
        row.handwritten.cold_ms,
        cw,
        hw,
        ratio,
        row.compiled.queries,
        row.handwritten.queries,
      );
    } else {
      let ratio = if row.handwritten.cold_ms > 0.0 {
        row.compiled.cold_ms / row.handwritten.cold_ms
      } else {
        0.0
      };
      let _ = writeln!(
        md,
        "| {} | {} | {} | {} | {} | {:.2} | {:.2} | {:.2}x | {} | {} |",
        escape_md(&row.label),
        exp,
        comp_v,
        hand_v,
        parity,
        row.compiled.cold_ms,
        row.handwritten.cold_ms,
        ratio,
        row.compiled.queries,
        row.handwritten.queries,
      );
    }
  }

  if !proved.is_empty() {
    let _ = writeln!(
      md,
      "\n### 2. Multi-Chip STARK Prove / Verify / Negative Controls / CompressWrap\n"
    );
    let _ = writeln!(
      md,
      "| Case | Impl | Active Circuits | Active S1 Cols | S1 Words | FFT (M-bfly) | LDE (M-cells) | Exec (ms) | Trace (ms) | Prove (ms) | ms/G-bfly | Verify (ms) | Proof (MB) | Controls | CompressWrap |"
    );
    let _ = writeln!(
      md,
      "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |"
    );
    for item in proved {
      for side in [&item.compiled, &item.handwritten] {
        let ctrl = match &side.controls {
          Some(c) if c["all_passed"].as_bool() == Some(true) => {
            let wc = c["rejected_wrong_claims"].as_u64().unwrap_or(0);
            let ts = c["rejected_tampered_streams"].as_u64().unwrap_or(0);
            format!("PASS ({wc}c/{ts}s)")
          },
          Some(_) => "FAIL".to_owned(),
          None => "-".to_owned(),
        };
        let wrap = match &side.wrap_check {
          Some(w) if w["verified"].as_bool() == Some(true) => {
            "PASS (3/3)".to_owned()
          },
          Some(_) => "FAIL".to_owned(),
          None => "-".to_owned(),
        };
        let _ = writeln!(
          md,
          "| {} | {} | {}/{} | {} | {} | {:.3} | {:.3} | {:.2} | {:.2} | {:.1} | {:.1} | {:.2} | {:.2} | {} | {} |",
          escape_md(&item.label),
          side.impl_label,
          side.active_circuits,
          side.total_circuits,
          side.active_stage1_cols,
          side.stage1_words,
          mega(side.fft.total_fft_butterflies),
          mega(side.fft.lde_cells),
          side.exec_ms,
          side.trace_ms,
          side.prove_ms,
          ms_per_gbfly(side.prove_ms, side.fft.total_fft_butterflies),
          side.verify_ms,
          mb(side.proof_bytes),
          ctrl,
          wrap,
        );
      }
    }

    let _ = writeln!(
      md,
      "\n### 2b. MultiSTARK v6 FFT/NTT Cost Breakdown & Top-15 Circuits\n"
    );
    let _ = writeln!(
      md,
      "| Case | Impl | S1 (M-bfly) | S2 (M-bfly) | Q (M-bfly) | Exact Total (M-bfly) | Full-Domain (M-bfly) | LDE Cells (M) | FRI LDE (M) | S1 / S2 / Q Words (M) | ms/G-bfly |"
    );
    let _ = writeln!(
      md,
      "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"
    );
    for item in proved {
      for side in [&item.compiled, &item.handwritten] {
        let f = &side.fft;
        let _ = writeln!(
          md,
          "| {} | {} | {:.3} | {:.3} | {:.3} | {:.3} | {:.3} | {:.3} | {:.3} | {:.3} / {:.3} / {:.3} | {:.1} |",
          escape_md(&item.label),
          side.impl_label,
          mega(f.s1_fft_butterflies),
          mega(f.s2_fft_butterflies),
          mega(f.q_fft_butterflies),
          mega(f.total_fft_butterflies),
          mega(f.full_domain_butterflies),
          mega(f.lde_cells),
          mega(f.fri_lde_cells),
          mega(f.stage1_words),
          mega(f.stage2_words),
          mega(f.quotient_words),
          ms_per_gbfly(side.prove_ms, f.total_fft_butterflies),
        );
      }
      let cf = &item.compiled.fft;
      let hf = &item.handwritten.fft;
      let prove_ratio = if item.handwritten.prove_ms > 0.0 {
        item.compiled.prove_ms / item.handwritten.prove_ms
      } else {
        0.0
      };
      let _ = writeln!(
        md,
        "| {} | **Ratio (Comp/Hand)** | {:.2}x | {:.2}x | {:.2}x | **{:.2}x** | {:.2}x | {:.2}x | {:.2}x | {:.2}x / {:.2}x / {:.2}x | prove {:.2}x |",
        escape_md(&item.label),
        ratio_u128(cf.s1_fft_butterflies, hf.s1_fft_butterflies),
        ratio_u128(cf.s2_fft_butterflies, hf.s2_fft_butterflies),
        ratio_u128(cf.q_fft_butterflies, hf.q_fft_butterflies),
        ratio_u128(cf.total_fft_butterflies, hf.total_fft_butterflies),
        ratio_u128(cf.full_domain_butterflies, hf.full_domain_butterflies),
        ratio_u128(cf.lde_cells, hf.lde_cells),
        ratio_u128(cf.fri_lde_cells, hf.fri_lde_cells),
        ratio_u128(cf.stage1_words, hf.stage1_words),
        ratio_u128(cf.stage2_words, hf.stage2_words),
        ratio_u128(cf.quotient_words, hf.quotient_words),
        prove_ratio,
      );
    }

    for item in proved {
      for side in [&item.compiled, &item.handwritten] {
        let top = side.fft.top_circuits(15);
        if top.is_empty() {
          continue;
        }
        let _ = writeln!(
          md,
          "\n#### Top {} Circuits by FFT Cost — {} ({})\n",
          top.len(),
          escape_md(&item.label),
          side.impl_label
        );
        let _ = writeln!(
          md,
          "| # | Circuit | Raw Rows | Padded H | W1 | W2 | Q | Exact FFT (M-bfly) | Share | Full-Domain (M-bfly) | LDE Cells (M) |"
        );
        let _ = writeln!(
          md,
          "| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"
        );
        for (rank, c) in top.iter().enumerate() {
          let _ = writeln!(
            md,
            "| {} | `{}` | {} | {} | {} | {} | {} | {:.3} | {:.1}% | {:.3} | {:.3} |",
            rank + 1,
            escape_md(&c.name),
            c.raw_rows,
            c.padded_rows,
            c.stage1_cols,
            c.stage2_cols,
            c.quotient_degree,
            mega(c.total_fft_butterflies),
            pct(c.total_fft_ops, side.fft.total_fft_ops),
            mega(c.full_domain_butterflies),
            mega(c.lde_cells),
          );
        }
      }
    }
  }

  let has_sc = proved.iter().any(|p| p.single_circuit.is_some());
  if has_sc {
    let _ = writeln!(
      md,
      "\n### 3. Endpoint 1 Formally Certified Single-Circuit STARK (`single_circuit_prove`)\n"
    );
    let _ = writeln!(
      md,
      "| Case | Geometry (rows x main x fixed x s2) | Prove (ms) | Verify (ms) | Proof (MB) | Pin | Controls |"
    );
    let _ = writeln!(md, "| --- | --- | ---: | ---: | ---: | --- | --- |");
    for item in proved {
      let Some(sc) = &item.single_circuit else { continue };
      let rows = sc["rows"].as_u64().unwrap_or(0);
      let main_w = sc["main_width"].as_u64().unwrap_or(0);
      let fixed_w = sc["fixed_width"].as_u64().unwrap_or(0);
      let s2_w = sc["stage2_width"].as_u64().unwrap_or(0);
      let prove_ms = sc["prove_ms"]
        .as_f64()
        .or_else(|| sc["prove_seconds"].as_f64().map(|s| s * 1_000.0))
        .unwrap_or(0.0);
      let verify_ms = sc["verify_ms"]
        .as_f64()
        .or_else(|| sc["verify_seconds"].as_f64().map(|s| s * 1_000.0))
        .unwrap_or(0.0);
      let proof_bytes = sc["proof_bytes"]
        .as_u64()
        .and_then(|v| usize::try_from(v).ok())
        .unwrap_or(0);
      let pin_s = if sc["pin"]["checked"].as_bool() == Some(true) {
        "PASS"
      } else if sc["pin"].is_null() {
        "-"
      } else {
        "FAIL"
      };
      let ctrl_s = if sc["controls"]["all_passed"].as_bool() == Some(true) {
        "PASS"
      } else if sc["controls"]["enabled"].as_bool() == Some(false) {
        "-"
      } else {
        "FAIL"
      };
      let _ = writeln!(
        md,
        "| {} | {} x {} x {} x {} | {:.1} | {:.2} | {:.2} | {} | {} |",
        escape_md(&item.label),
        rows,
        main_w,
        fixed_w,
        s2_w,
        prove_ms,
        verify_ms,
        mb(proof_bytes),
        pin_s,
        ctrl_s,
      );
    }
  }

  md
}

pub(super) fn run(
  args: impl Iterator<Item = String>,
) -> Result<(), Box<dyn Error>> {
  let cfg = parse_config(args)?;
  ixvm::register_compiled_trace();

  let (compiled_raw, compiled_digest) =
    aiur::artifact::read(Path::new(&cfg.compiled))?;
  let pin_policy = if cfg.allow_uncertified_pin {
    ixvm::pin::PinPolicy::AllowUncertified
  } else {
    ixvm::pin::PinPolicy::CertifiedIxvm
  };
  let pin_report = match &cfg.pin {
    Some(pin_path) => Some(verify_pin_with_control(
      Path::new(pin_path),
      &compiled_raw,
      compiled_digest,
      pin_policy,
    )?),
    None => None,
  };
  drop(compiled_raw);

  let compiled = load_artifact(&cfg.compiled)?;
  let handwritten = load_artifact(&cfg.handwritten)?;
  let (advice_program, advice_digest) = match &cfg.advice {
    Some(path) => {
      let (prog, dig) = ixvm::load_advice_program(Path::new(path))?;
      (Some(prog), Some(dig))
    },
    None => (None, None),
  };

  let mut all_cases: Vec<Case> = Vec::new();
  if let Some(cases_path) = &cfg.cases {
    all_cases.extend(load_cases(Path::new(cases_path))?);
  }
  if let Some(fixture_path) = &cfg.fixture {
    let fixture = ixvm::fixture::Fixture::load(Path::new(fixture_path))?;
    all_cases.extend(fixture.check_claim_cases()?);
  }
  let cases: Vec<Case> = if cfg.filters.is_empty() {
    all_cases
  } else {
    all_cases
      .into_iter()
      .filter(|c| matches_any(&c.label, &cfg.filters))
      .collect()
  };
  if cases.is_empty() {
    return Err("bench-compare matched 0 cases".into());
  }

  let mut parity_rows = Vec::with_capacity(cases.len());
  let mut case_needed: Vec<Option<Arc<HashSet<[u8; 32]>>>> =
    Vec::with_capacity(cases.len());
  for case in &cases {
    let info_obs =
      cfg.lazy_assumed.then(|| Arc::new(ixvm::InfoKeyObserver::new()));
    let hand_exec = run_exec_case(
      &handwritten.program,
      &case.invocation,
      None,
      None,
      info_obs.clone(),
      cfg.exec_samples,
    )?;
    let needed_assumed = info_obs.and_then(|obs| {
      (hand_exec.accepted && !obs.is_empty())
        .then(|| Arc::new(obs.snapshot_ch2()))
    });
    let comp_exec = run_exec_case(
      &compiled.program,
      &case.invocation,
      advice_program.as_ref(),
      needed_assumed.clone(),
      None,
      cfg.exec_samples,
    )?;
    case_needed.push(needed_assumed);
    let parity_ok = comp_exec.accepted == hand_exec.accepted;
    let verdict_ok =
      comp_exec.accepted == case.accept && hand_exec.accepted == case.accept;
    parity_rows.push(ParityRow {
      label: case.label.clone(),
      expected_accept: case.accept,
      compiled: comp_exec,
      handwritten: hand_exec,
      parity_ok,
      verdict_ok,
    });
  }

  let prove_indices: Vec<usize> = cases
    .iter()
    .enumerate()
    .filter(|(idx, case)| {
      case.accept
        && parity_rows[*idx].verdict_ok
        && (cfg.prove_all
          || (!cfg.prove_filters.is_empty()
            && matches_any(&case.label, &cfg.prove_filters)))
    })
    .map(|(idx, _)| idx)
    .collect();

  let mut proved = Vec::with_capacity(prove_indices.len());
  if !prove_indices.is_empty() {
    let out_dir = match &cfg.out_dir {
      Some(d) => PathBuf::from(d),
      None => std::env::temp_dir()
        .join(format!("ixvm-bench-compare-{}", std::process::id())),
    };
    std::fs::create_dir_all(&out_dir)?;

    let wrap_bin = if cfg.wrap_check {
      Some(resolve_sibling_bin(
        cfg.ix_prover_bin.as_deref(),
        &["ix-prover"],
        "ix-prover",
      )?)
    } else {
      None
    };
    let sc_bin = if cfg.single_circuit.is_some() {
      Some(resolve_sibling_bin(
        cfg.single_circuit_bin.as_deref(),
        &["examples", "single_circuit_prove"],
        "single_circuit_prove",
      )?)
    } else {
      None
    };

    let compiled_trace = compiled
      .trace
      .as_ref()
      .ok_or("compiled artifact has no trace circuits")?
      .clone();
    let hand_trace = handwritten
      .trace
      .as_ref()
      .ok_or("hand-written artifact has no trace circuits")?
      .clone();
    let options = Options::read(None, None, None)?;
    let compiled_plan = TracePlan::new(&compiled.program, compiled_trace)?;
    let hand_plan = TracePlan::new(&handwritten.program, hand_trace)?;
    let compiled_backend =
      Backend::for_batch_on_device_with_lookup_group_policy(
        &compiled_plan,
        Parameters::default(),
        options.device,
        LookupGroupPolicy::FriAware,
      )?;
    let hand_backend = Backend::for_batch_on_device(
      &hand_plan,
      Parameters::default(),
      options.device,
    )?;

    for idx in prove_indices {
      let case = &cases[idx];
      let slug = slugify(&case.label, idx);
      let comp_prefix = out_dir.join(format!("{slug}.compiled"));
      let hand_prefix = out_dir.join(format!("{slug}.handwritten"));
      let comp_res = prove_one(
        "Compiled (IxCK)",
        &compiled.program,
        &compiled_plan,
        &compiled_backend,
        &case.invocation,
        advice_program.as_ref(),
        case_needed[idx].clone(),
        cfg.controls,
        wrap_bin.as_deref(),
        &comp_prefix,
      )?;
      let hand_res = prove_one(
        "Hand-written",
        &handwritten.program,
        &hand_plan,
        &hand_backend,
        &case.invocation,
        None,
        None,
        cfg.controls,
        wrap_bin.as_deref(),
        &hand_prefix,
      )?;
      let single_circuit = match (&cfg.single_circuit, &sc_bin) {
        (Some((layout, fixed)), Some(bin)) => Some(run_single_circuit_case(
          bin,
          &cfg.compiled,
          layout,
          fixed,
          &case.invocation,
          cfg.pin.as_deref(),
          cfg.advice.as_deref(),
          cfg.controls,
          &out_dir.join(&slug),
        )?),
        _ => None,
      };
      proved.push(ProveCaseReport {
        label: case.label.clone(),
        compiled: comp_res,
        handwritten: hand_res,
        single_circuit,
      });
    }
  }

  let markdown = render_markdown(
    &compiled,
    &handwritten,
    pin_report.as_ref(),
    advice_digest,
    cfg.exec_samples,
    &parity_rows,
    &proved,
  );
  if let Some(md_path) = &cfg.markdown_out {
    std::fs::write(md_path, &markdown)?;
  }
  print!("{markdown}");

  let all_parity = parity_rows.iter().all(|r| r.parity_ok);
  let all_verdicts = parity_rows.iter().all(|r| r.verdict_ok);
  let json_report = json!({
    "compiled": {
      "path": compiled.path,
      "bytes": compiled.bytes,
      "blake3": compiled.digest.to_string(),
    },
    "handwritten": {
      "path": handwritten.path,
      "bytes": handwritten.bytes,
      "blake3": handwritten.digest.to_string(),
    },
    "pin": pin_report,
    "advice_blake3": advice_digest.map(|d| d.to_string()),
    "all_parity": all_parity,
    "all_verdicts": all_verdicts,
    "cases": parity_rows.iter().map(|r| json!({
      "label": r.label,
      "expected_accept": r.expected_accept,
      "parity_ok": r.parity_ok,
      "verdict_ok": r.verdict_ok,
      "compiled": {
        "accepted": r.compiled.accepted,
        "cold_ms": r.compiled.cold_ms,
        "warm_ms": r.compiled.warm_ms,
        "queries": r.compiled.queries,
        "instructions": r.compiled.instructions,
        "error": r.compiled.error,
      },
      "handwritten": {
        "accepted": r.handwritten.accepted,
        "cold_ms": r.handwritten.cold_ms,
        "warm_ms": r.handwritten.warm_ms,
        "queries": r.handwritten.queries,
        "instructions": r.handwritten.instructions,
        "error": r.handwritten.error,
      },
    })).collect::<Vec<_>>(),
    "proved": proved.iter().map(|p| json!({
      "label": p.label,
      "compiled": p.compiled.to_json(),
      "handwritten": p.handwritten.to_json(),
      "single_circuit": p.single_circuit,
    })).collect::<Vec<_>>(),
  });
  if let Some(report_path) = &cfg.report_out {
    std::fs::write(report_path, serde_json::to_vec_pretty(&json_report)?)?;
  }

  if !all_parity || !all_verdicts {
    let failed: Vec<&str> = parity_rows
      .iter()
      .filter(|r| !r.parity_ok || !r.verdict_ok)
      .map(|r| r.label.as_str())
      .collect();
    return Err(
      format!(
        "bench-compare failed parity/verdict check on {} case(s): {:?}",
        failed.len(),
        failed
      )
      .into(),
    );
  }
  Ok(())
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn slugify_and_median_and_pin_mutation() {
    assert_eq!(
      slugify("Claim Reveal Defn (kind+safety+asserts)", 16),
      "case_16_claim_reveal_defn_kind_safety_asserts"
    );
    assert!((median_f64(&mut [3.0, 1.0, 2.0]) - 2.0).abs() < 1e-9);
    assert!((median_f64(&mut [4.0, 1.0, 3.0, 2.0]) - 2.5).abs() < 1e-9);
    let pin = br#"{"format":"ixcc-aiur-pin/1","package_blake3":"00ff"}"#;
    let mutated = mutate_pin_package_blake3(pin).unwrap();
    let v: Value = serde_json::from_slice(&mutated).unwrap();
    assert_eq!(v["package_blake3"].as_str(), Some("10ff"));
  }

  #[test]
  fn parse_config_validates_required_inputs() {
    assert!(parse_config(Vec::<String>::new().into_iter()).is_err());
    assert!(
      parse_config(["a.ixa", "b.ixa"].into_iter().map(str::to_owned)).is_err()
    );
    let cfg = parse_config(
      [
        "comp.ixa",
        "hand.ixa",
        "--cases",
        "claims.ixt",
        "--fixture",
        "nat-add-comm.ixf",
        "--filter",
        "Reveal",
        "--prove",
        "Defn",
        "--pin",
        "comp.pin.json",
        "--lazy-assumed",
        "--controls",
        "--wrap-check",
        "--exec-samples",
        "5",
      ]
      .into_iter()
      .map(str::to_owned),
    )
    .unwrap();
    assert_eq!(cfg.compiled, "comp.ixa");
    assert_eq!(cfg.handwritten, "hand.ixa");
    assert_eq!(cfg.cases.as_deref(), Some("claims.ixt"));
    assert_eq!(cfg.fixture.as_deref(), Some("nat-add-comm.ixf"));
    assert_eq!(cfg.filters, vec!["Reveal"]);
    assert_eq!(cfg.prove_filters, vec!["Defn"]);
    assert!(cfg.lazy_assumed);
    assert!(cfg.controls);
    assert!(cfg.wrap_check);
    assert_eq!(cfg.exec_samples, 5);
  }
}

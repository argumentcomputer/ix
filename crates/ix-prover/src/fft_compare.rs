//! Full-environment (`InitStd`) MultiSTARK v6 FFT/NTT & LDE cost comparison
//! between an `IxCCAiur`-compiled IxVM `.ixa` artifact and hand-written `IxVM`.
//!
//! Builds exact `CheckEnv` shard witnesses directly from an `.ixe` environment
//! (and optional `.ixes` [`ShardManifest`]), executes BOTH artifacts on every
//! non-empty shard in parallel asserting 100% parity, computes exact
//! `multi-stark` Goldilocks v6 FFT/NTT butterflies (`S1`, `S2`, `Q`, full-domain
//! `H log2 H + L log2 L`, LDE + FRI Merkle cells, and per-circuit totals) via
//! [`ixvm::fft`], and optionally calibrates wall-clock `ms / G-bfly` and
//! projects full-environment proving time by proving and verifying `K`
//! representative shards (`--prove-sample K`).

use crate::request::{Environment, IXVM_ENTRY, witness_advice};
use aiur::{
  artifact::{Digest, Package},
  bytecode::CheckedProgram,
  field::{FieldBackend, NativeField},
  library::ixcc::PreparedAdviceProgram,
  trace::{
    TraceArtifact, TracePlan,
    stark::{
      Backend, CircuitWireStats, Parameters, VerifyingKey, planning::Options,
    },
  },
};
use ix_common::address::Address;
use ixon::{
  model_advice::ModelAdvice,
  shard::ShardManifest,
  witness::{WitnessError, WitnessRequest},
};
use ixvm::fft::{
  FftAggregate, FftSummary, chip_grouping_metrics, giga, mega, ms_per_gbfly,
  pct, ratio_u128,
};
use multi_stark::types::Val;
use rayon::prelude::*;
use serde_json::{Value, json};
use std::{
  collections::{BTreeMap, BTreeSet},
  fmt::Write as _,
  fs,
  path::Path,
  sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
  },
  time::Instant,
};

const USAGE: &str = "usage: ix-prover fft-compare COMPILED.ixa HANDWRITTEN.ixa \
  --ixe ENV.ixe [--manifest SHARDS.ixes] [--models MODELS.ixm] \
  [--advice ADVICE.ixa] [--pin PIN.json] [--max-shards N] [--shard-id ID]... \
  [--jobs J] [--assume-binding] [--prove-sample K] [--top N] \
  [--dump-vk-overflow] [--continue-on-error] [--dump-profile PATH] \
  [--markdown-out PATH] [--report-out PATH]";

struct FftCompareConfig {
  compiled: String,
  handwritten: String,
  ixe: String,
  manifest: Option<String>,
  models: Option<String>,
  advice: Option<String>,
  pin: Option<String>,
  max_shards: Option<usize>,
  shard_ids: BTreeSet<u32>,
  jobs: Option<usize>,
  assume_binding: bool,
  prove_sample: usize,
  top: usize,
  dump_vk_overflow: bool,
  continue_on_error: bool,
  dump_profile: Option<String>,
  markdown_out: Option<String>,
  report_out: Option<String>,
}

fn parse_config(
  mut raw: impl Iterator<Item = String>,
) -> Result<FftCompareConfig, String> {
  let mut pos = Vec::new();
  let mut ixe = None;
  let mut manifest = None;
  let mut models = None;
  let mut advice = None;
  let mut pin = None;
  let mut max_shards = None;
  let mut shard_ids = BTreeSet::new();
  let mut jobs = None;
  let mut assume_binding = false;
  let mut prove_sample = 0usize;
  let mut top = 15usize;
  let mut dump_vk_overflow = false;
  let mut continue_on_error = false;
  let mut dump_profile = None;
  let mut markdown_out = None;
  let mut report_out = None;

  while let Some(arg) = raw.next() {
    match arg.as_str() {
      "--ixe" => {
        ixe = Some(raw.next().ok_or("--ixe requires ENV.ixe")?);
      },
      "--manifest" => {
        manifest = Some(raw.next().ok_or("--manifest requires SHARDS.ixes")?);
      },
      "--models" => {
        models = Some(raw.next().ok_or("--models requires MODELS.ixm")?);
      },
      "--advice" => {
        advice = Some(raw.next().ok_or("--advice requires ADVICE.ixa")?);
      },
      "--pin" => {
        pin = Some(raw.next().ok_or("--pin requires PIN.json")?);
      },
      "--max-shards" => {
        let s = raw.next().ok_or("--max-shards requires a positive integer")?;
        let n = s
          .parse::<usize>()
          .map_err(|e| format!("invalid --max-shards {s:?}: {e}"))?;
        if n == 0 {
          return Err("--max-shards must be at least 1".into());
        }
        max_shards = Some(n);
      },
      "--shard-id" => {
        let s = raw.next().ok_or("--shard-id requires a u32 shard ID")?;
        let id = s
          .parse::<u32>()
          .map_err(|e| format!("invalid --shard-id {s:?}: {e}"))?;
        shard_ids.insert(id);
      },
      "--jobs" => {
        let s = raw.next().ok_or("--jobs requires a positive integer")?;
        let j = s
          .parse::<usize>()
          .map_err(|e| format!("invalid --jobs {s:?}: {e}"))?;
        if j == 0 {
          return Err("--jobs must be at least 1".into());
        }
        jobs = Some(j);
      },
      "--assume-binding" => assume_binding = true,
      "--prove-sample" => {
        let s = raw.next().ok_or("--prove-sample requires an integer >= 0")?;
        prove_sample = s
          .parse::<usize>()
          .map_err(|e| format!("invalid --prove-sample {s:?}: {e}"))?;
      },
      "--top" => {
        let s = raw.next().ok_or("--top requires a positive integer")?;
        top = s
          .parse::<usize>()
          .map_err(|e| format!("invalid --top {s:?}: {e}"))?;
        if top == 0 {
          return Err("--top must be at least 1".into());
        }
      },
      "--dump-vk-overflow" => dump_vk_overflow = true,
      "--continue-on-error" => continue_on_error = true,
      "--dump-profile" => {
        dump_profile = Some(raw.next().ok_or("--dump-profile requires PATH")?);
      },
      "--markdown-out" => {
        markdown_out = Some(raw.next().ok_or("--markdown-out requires PATH")?);
      },
      "--report-out" => {
        report_out = Some(raw.next().ok_or("--report-out requires PATH")?);
      },
      "-h" | "--help" => return Err(USAGE.into()),
      other if other.starts_with("--") => {
        return Err(format!("unknown fft-compare option {other}\n{USAGE}"));
      },
      other => pos.push(other.to_owned()),
    }
  }
  if pos.len() != 2 {
    return Err(USAGE.into());
  }
  let ixe = ixe.ok_or_else(|| format!("--ixe ENV.ixe is required\n{USAGE}"))?;
  let mut iter = pos.into_iter();
  Ok(FftCompareConfig {
    compiled: iter.next().unwrap(),
    handwritten: iter.next().unwrap(),
    ixe,
    manifest,
    models,
    advice,
    pin,
    max_shards,
    shard_ids,
    jobs,
    assume_binding,
    prove_sample,
    top,
    dump_vk_overflow,
    continue_on_error,
    dump_profile,
    markdown_out,
    report_out,
  })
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
) -> Result<Value, String> {
  let report =
    ixvm::pin::check_pin(pin_path, raw_artifact, digest, Some(IXVM_ENTRY))?;
  let pin_bytes = fs::read(pin_path).map_err(|e| e.to_string())?;
  let bad_bytes = mutate_pin_package_blake3(&pin_bytes)?;
  let wrong_pin_err = match ixvm::pin::check_pin_bytes(
    "<wrong-pin-control>",
    &bad_bytes,
    raw_artifact,
    digest,
    Some(IXVM_ENTRY),
  ) {
    Ok(_) => {
      return Err(
        "CONTROL FAILED: check_pin_bytes accepted mutated package_blake3".into(),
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

struct LoadedArtifact {
  path: String,
  bytes: usize,
  digest: Digest,
  program: CheckedProgram<NativeField<Val>>,
  trace: TraceArtifact<u64>,
}

fn load_artifact(
  path: &str,
  pin_path: Option<&Path>,
) -> Result<(LoadedArtifact, Option<Value>), String> {
  let (raw, digest) = aiur::artifact::read(Path::new(path))?;
  let pin_report = match pin_path {
    Some(p) => Some(verify_pin_with_control(p, &raw, digest)?),
    None => None,
  };
  let bytes = raw.len();
  let package = Package::decode(&raw)?;
  drop(raw);
  let (program_raw, trace) = package.traced()?;
  let mut program = program_raw.check_field::<Val>()?;
  program.track_depth(&trace)?;
  Ok((
    LoadedArtifact { path: path.to_owned(), bytes, digest, program, trace },
    pin_report,
  ))
}

struct ShardTask {
  shard_id: u32,
  /// Manifest block addresses (`None` means whole-environment single shard).
  blocks: Option<Vec<Address>>,
}

struct ShardExecRow {
  shard_id: u32,
  owned_constants: usize,
  claim_digest: String,
  compiled_fft: FftSummary,
  handwritten_fft: FftSummary,
  compiled_exec_ms: f64,
  handwritten_exec_ms: f64,
  compiled_queries: usize,
  handwritten_queries: usize,
  compiled_instructions: u64,
  handwritten_instructions: u64,
  /// Per-function unique query counts (populated only when `--dump-profile` is set).
  compiled_fn_rows: Vec<usize>,
}

struct ShardFailRow {
  shard_id: u32,
  owned_constants: usize,
  claim_digest: String,
  compiled_error: Option<String>,
  handwritten_error: Option<String>,
}

enum ShardExecStatus {
  SkippedEmpty,
  Executed(Box<ShardExecRow>),
  Failed(Box<ShardFailRow>),
}

struct VkSideAudit {
  total_circuits: usize,
  overflowing: Vec<CircuitWireStats>,
  top: Vec<CircuitWireStats>,
}

fn audit_vk_wire_limits(
  backend: &Backend<'_, '_, NativeField<Val>>,
  top_k: usize,
) -> VkSideAudit {
  let mut stats = backend.vk_wire_stats();
  let total_circuits = stats.len();
  stats.sort_by(|a, b| {
    b.max_u16_field()
      .cmp(&a.max_u16_field())
      .then_with(|| b.nodes.cmp(&a.nodes))
      .then_with(|| a.index.cmp(&b.index))
  });
  let overflowing: Vec<CircuitWireStats> =
    stats.iter().filter(|s| !s.violations().is_empty()).cloned().collect();
  let top: Vec<CircuitWireStats> = stats.into_iter().take(top_k).collect();
  VkSideAudit { total_circuits, overflowing, top }
}

fn log_vk_audit(label: &str, audit: &VkSideAudit) {
  let u16_max = usize::from(u16::MAX);
  eprintln!(
    "[fft-compare] vk-audit ({label}): total_circuits={} (limit {u16_max}), overflowing={}",
    audit.total_circuits,
    audit.overflowing.len()
  );
  for s in audit.overflowing.iter().take(20) {
    eprintln!(
      "  OVERFLOW {}: {} (nodes={}, zeros={}, lookup_prefix_len={}, lookups={}, main_width={})",
      s.label(),
      s.violations().join(", "),
      s.nodes,
      s.zeros,
      s.lookup_prefix_len,
      s.lookups,
      s.main_width,
    );
  }
  if audit.overflowing.len() > 20 {
    eprintln!(
      "  ... and {} more overflowing circuit(s)",
      audit.overflowing.len() - 20
    );
  }
}

fn vk_wire_stat_json(s: &CircuitWireStats) -> Value {
  json!({
    "index": s.index,
    "name": s.name,
    "main_width": s.main_width,
    "preprocessed_width": s.preprocessed_width,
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
    "violations": s.violations(),
  })
}

fn vk_side_audit_json(audit: &VkSideAudit) -> Value {
  json!({
    "total_circuits": audit.total_circuits,
    "u16_max": usize::from(u16::MAX),
    "overflowing_count": audit.overflowing.len(),
    "overflowing": audit.overflowing.iter().map(vk_wire_stat_json).collect::<Vec<_>>(),
    "top_circuits": audit.top.iter().map(vk_wire_stat_json).collect::<Vec<_>>(),
  })
}

struct ProveSideSample {
  fft: FftSummary,
  exec_ms: f64,
  trace_ms: f64,
  prove_ms: f64,
  verify_ms: f64,
  proof_bytes: usize,
  trace_shards: usize,
}

struct ShardProveSample {
  shard_id: u32,
  owned_constants: usize,
  claim_digest: String,
  compiled: ProveSideSample,
  handwritten: ProveSideSample,
}

struct CalibrationReport {
  device: Option<i32>,
  security_bits: usize,
  samples: Vec<ShardProveSample>,
  compiled_ms_per_gbfly: f64,
  handwritten_ms_per_gbfly: f64,
  compiled_projected_seconds: f64,
  handwritten_projected_seconds: f64,
}

fn owned_for_task(
  env: &Environment,
  task: &ShardTask,
) -> Result<Vec<Address>, String> {
  match &task.blocks {
    Some(blocks) => env.owned(blocks),
    None => {
      let mut all: Vec<Address> =
        env.env().consts.iter().map(|e| e.key().clone()).collect();
      all.sort_unstable();
      all.dedup();
      Ok(all)
    },
  }
}

fn execute_shard(
  env: &Environment,
  task: &ShardTask,
  assume_binding: bool,
  continue_on_error: bool,
  collect_fn_rows: bool,
  compiled_prog: &CheckedProgram<NativeField<Val>>,
  compiled_backend: &Backend<'_, '_, NativeField<Val>>,
  compiled_advice: Option<&PreparedAdviceProgram<NativeField<Val>>>,
  hand_prog: &CheckedProgram<NativeField<Val>>,
  hand_backend: &Backend<'_, '_, NativeField<Val>>,
) -> Result<ShardExecStatus, String> {
  let owned = owned_for_task(env, task)?;
  if owned.is_empty() {
    return Ok(ShardExecStatus::SkippedEmpty);
  }
  let request = WitnessRequest::ShardCheckEnv {
    owned: &owned,
    inert: env.inert(),
    assume_binding,
  };
  let claim_witness = match ixon::witness::witness(env.env(), request) {
    Ok(w) => w,
    Err(WitnessError::EmptyOwned) => return Ok(ShardExecStatus::SkippedEmpty),
    Err(err) => {
      return Err(format!("shard {}: witness error: {err}", task.shard_id));
    },
  };
  let field = compiled_prog.field();
  let advice = witness_advice(field, &claim_witness)
    .map_err(|e| format!("shard {}: advice error: {e}", task.shard_id))?;
  let raw_args = claim_witness.digest_words();
  let args = field
    .decode(&raw_args)
    .map_err(|e| format!("shard {}: args decode: {e}", task.shard_id))?;
  let claim_digest = claim_witness.digest.hex();
  drop(claim_witness);

  let comp_hints =
    ixvm::prepare_advice_with_shared(compiled_prog, &advice, compiled_advice)
      .map_err(|e| {
        format!("shard {}: compiled hint prep failed: {e}", task.shard_id)
      })?;
  let t0 = Instant::now();
  let comp_res = comp_hints.execute(IXVM_ENTRY, args.clone());
  let compiled_exec_ms = t0.elapsed().as_secs_f64() * 1_000.0;
  let comp_ok = match comp_res {
    Ok(rec) if !rec.output.is_empty() => {
      Err("compiled verifier returned non-empty output".to_owned())
    },
    Ok(rec) => {
      let queries = rec.queries.len();
      let instructions = rec.instructions;
      let fn_rows = if collect_fn_rows {
        let mut counts = vec![0usize; compiled_prog.program().functions.len()];
        for key in rec.queries.keys() {
          if let Some(slot) = counts.get_mut(key.function) {
            *slot += 1;
          }
        }
        counts
      } else {
        Vec::new()
      };
      let stats = compiled_backend.execution_statistics(&rec);
      let fft = FftSummary::from_execution_statistics(&stats);
      drop(rec);
      Ok((fft, queries, instructions, fn_rows))
    },
    Err(err) => Err(err.to_string()),
  };
  drop(comp_hints);
  if !continue_on_error && let Err(err) = &comp_ok {
    return Err(format!("shard {}: compiled exec failed: {err}", task.shard_id));
  }

  let hand_hints = ixvm::prepare_advice(hand_prog, &advice).map_err(|e| {
    format!("shard {}: hand-written hint prep failed: {e}", task.shard_id)
  })?;
  let t1 = Instant::now();
  let hand_res = hand_hints.execute(IXVM_ENTRY, args);
  let handwritten_exec_ms = t1.elapsed().as_secs_f64() * 1_000.0;
  let hand_ok = match hand_res {
    Ok(rec) if !rec.output.is_empty() => {
      Err("hand-written verifier returned non-empty output".to_owned())
    },
    Ok(rec) => {
      let queries = rec.queries.len();
      let instructions = rec.instructions;
      let stats = hand_backend.execution_statistics(&rec);
      let fft = FftSummary::from_execution_statistics(&stats);
      drop(rec);
      Ok((fft, queries, instructions))
    },
    Err(err) => Err(err.to_string()),
  };
  drop(hand_hints);

  match (comp_ok, hand_ok) {
    (
      Ok((
        compiled_fft,
        compiled_queries,
        compiled_instructions,
        compiled_fn_rows,
      )),
      Ok((handwritten_fft, handwritten_queries, handwritten_instructions)),
    ) => Ok(ShardExecStatus::Executed(Box::new(ShardExecRow {
      shard_id: task.shard_id,
      owned_constants: owned.len(),
      claim_digest,
      compiled_fft,
      handwritten_fft,
      compiled_exec_ms,
      handwritten_exec_ms,
      compiled_queries,
      handwritten_queries,
      compiled_instructions,
      handwritten_instructions,
      compiled_fn_rows,
    }))),
    (comp_res, hand_res) => {
      let compiled_error = comp_res.err();
      let handwritten_error = hand_res.err();
      if !continue_on_error {
        return Err(format!(
          "shard {}: hand-written exec failed: {}",
          task.shard_id,
          handwritten_error.as_deref().unwrap_or("unknown error")
        ));
      }
      Ok(ShardExecStatus::Failed(Box::new(ShardFailRow {
        shard_id: task.shard_id,
        owned_constants: owned.len(),
        claim_digest,
        compiled_error,
        handwritten_error,
      })))
    },
  }
}

fn prove_side(
  label: &str,
  shard_id: u32,
  program: &CheckedProgram<NativeField<Val>>,
  backend: &Backend<'_, '_, NativeField<Val>>,
  shared_advice: Option<&PreparedAdviceProgram<NativeField<Val>>>,
  advice: &aiur::library::advice::Advice<NativeField<Val>>,
  args: &[Val],
  options: &Options,
) -> Result<ProveSideSample, String> {
  let hints = match shared_advice {
    Some(_) => ixvm::prepare_advice_with_shared(program, advice, shared_advice)?,
    None => ixvm::prepare_advice(program, advice)?,
  };
  let t0 = Instant::now();
  let record = hints
    .execute(IXVM_ENTRY, args.to_vec())
    .map_err(|e| format!("shard {shard_id} ({label}): exec failed: {e}"))?;
  let exec_ms = t0.elapsed().as_secs_f64() * 1_000.0;
  if !record.output.is_empty() {
    return Err(format!(
      "shard {shard_id} ({label}): verifier returned non-empty output"
    ));
  }
  let batch = backend.plan_batch(&record, options)?;
  if !batch.fits {
    return Err(format!(
      "shard {shard_id} ({label}): trace exceeds default memory budget"
    ));
  }
  let layout = batch
    .layout
    .as_ref()
    .ok_or("proving plan has no incremental layout")?;
  let stats = backend.execution_statistics(&record);
  let fft = FftSummary::from_layout(&stats, layout);
  let run = backend.prove_incremental_timed(
    &record,
    IXVM_ENTRY,
    args,
    &[],
    layout,
    batch.retention(),
    batch.pipelined,
  )?;
  drop(record);
  let raw_proof = run
    .proof
    .to_bytes()
    .map_err(|e| format!("shard {shard_id} ({label}): proof encode: {e}"))?;
  let key = backend.verifying_key_bytes()?;
  let claim = backend.claim(IXVM_ENTRY, args, &[])?;
  let vk = VerifyingKey::from_bytes(&key)?;
  let v0 = Instant::now();
  vk.verify(std::slice::from_ref(&claim), &run.proof)?;
  let verify_ms = v0.elapsed().as_secs_f64() * 1_000.0;
  Ok(ProveSideSample {
    fft,
    exec_ms,
    trace_ms: run.trace_seconds * 1_000.0,
    prove_ms: run.proving_seconds * 1_000.0,
    verify_ms,
    proof_bytes: raw_proof.len(),
    trace_shards: run.proof.proofs.len(),
  })
}

/// Deterministically select up to `k` representative shard indices spanning
/// the compiled FFT cost distribution (lightest -> median -> heaviest).
/// `ranked_indices` must be ordered ascending by compiled `total_fft_butterflies`.
fn pick_representative_indices(
  ranked_indices: &[usize],
  k: usize,
) -> Vec<usize> {
  let n = ranked_indices.len();
  if k == 0 || n == 0 {
    return Vec::new();
  }
  if k >= n {
    return ranked_indices.to_vec();
  }
  if k == 1 {
    return vec![ranked_indices[n / 2]];
  }
  if k == 2 {
    return vec![ranked_indices[n / 2], ranked_indices[n - 1]];
  }
  let mut picked = Vec::with_capacity(k);
  for i in 0..k {
    let pos = i * (n - 1) / (k - 1);
    let idx = ranked_indices[pos];
    if picked.last() != Some(&idx) {
      picked.push(idx);
    }
  }
  picked
}

fn escape_md(s: &str) -> String {
  s.replace('|', "\\|")
}

#[allow(clippy::cast_precision_loss)]
fn mb(bytes: usize) -> f64 {
  bytes as f64 / (1024.0 * 1024.0)
}

#[allow(clippy::cast_precision_loss)]
fn mega_u64(v: u64) -> f64 {
  v as f64 / 1e6
}

#[allow(clippy::cast_precision_loss)]
fn giga_u64(v: u64) -> f64 {
  v as f64 / 1e9
}

#[allow(clippy::cast_precision_loss)]
fn ratio_u64(num: u64, den: u64) -> f64 {
  if den == 0 { 0.0 } else { (num as f64) / (den as f64) }
}

fn short_hex(hex: &str) -> &str {
  &hex[..hex.len().min(12)]
}

fn format_duration(seconds: f64) -> String {
  if seconds >= 3600.0 {
    format!("{:.1} s ({:.2} hr)", seconds, seconds / 3600.0)
  } else if seconds >= 60.0 {
    format!("{:.1} s ({:.2} min)", seconds, seconds / 60.0)
  } else {
    format!("{seconds:.2} s")
  }
}

fn write_top_circuits_md(
  md: &mut String,
  heading: &str,
  summary: &FftSummary,
  top_k: usize,
) {
  let top = summary.top_circuits(top_k);
  let _ = writeln!(md, "\n### {heading}\n");
  if top.is_empty() {
    let _ = writeln!(md, "_No active circuits._");
    return;
  }
  let _ = writeln!(
    md,
    "| # | Circuit | Shards | Raw Rows (M) | Sum H (M) | Max H | W1 | W2 | Q | Exact FFT (G-bfly) | Share | Full-Domain (G-bfly) | LDE Cells (G) |"
  );
  let _ = writeln!(
    md,
    "| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"
  );
  for (rank, c) in top.iter().enumerate() {
    let _ = writeln!(
      md,
      "| {} | `{}` | {} | {:.3} | {:.3} | {} | {} | {} | {} | {:.3} | {:.1}% | {:.3} | {:.3} |",
      rank + 1,
      escape_md(&c.name),
      c.active_shards,
      mega(c.raw_rows),
      mega(c.padded_rows),
      c.max_padded_rows,
      c.stage1_cols,
      c.stage2_cols,
      c.quotient_degree,
      giga(c.total_fft_butterflies),
      pct(c.total_fft_ops, summary.total_fft_ops),
      giga(c.full_domain_butterflies),
      giga(c.lde_cells),
    );
  }
}

fn write_vk_audit_md(
  md: &mut String,
  label: &str,
  audit: &VkSideAudit,
) {
  let u16_max = usize::from(u16::MAX);
  let _ = writeln!(
    md,
    "\n#### {label} (`{}` circuits, **{}** overflowing `u16`/`u8` limit `{u16_max}`)\n",
    audit.total_circuits,
    audit.overflowing.len()
  );
  let rows: &[CircuitWireStats] = if audit.overflowing.is_empty() {
    &audit.top[..audit.top.len().min(10)]
  } else {
    &audit.overflowing
  };
  let _ = writeln!(
    md,
    "| Index | Circuit | Main W | Nodes | Zeros | Lookup Prefix | Lookups | Max Deg | Status / Violations |"
  );
  let _ = writeln!(
    md,
    "| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |"
  );
  for s in rows {
    let violations = s.violations();
    let status = if violations.is_empty() {
      "OK".to_owned()
    } else {
      violations.join("; ")
    };
    let _ = writeln!(
      md,
      "| {} | `{}` | {} | {} | {} | {} | {} | {} | {} |",
      s.index,
      escape_md(s.name.as_deref().unwrap_or("-")),
      s.main_width,
      s.nodes,
      s.zeros,
      s.lookup_prefix_len,
      s.lookups,
      s.max_constraint_degree,
      escape_md(&status),
    );
  }
}

#[derive(Debug)]
struct ModelsMeta {
  path: String,
  bytes: usize,
  blake3: String,
  records: usize,
  hints: usize,
  blobs: usize,
  payloads: usize,
}

fn decode_models_bytes(
  label: &str,
  bytes: &[u8],
) -> Result<(ModelAdvice, ModelsMeta), String> {
  let blake3 = blake3::hash(bytes).to_hex().to_string();
  let decoded = ModelAdvice::decode(bytes)
    .map_err(|e| format!("invalid model advice {label}: {e}"))?;
  let meta = ModelsMeta {
    path: label.to_owned(),
    bytes: bytes.len(),
    blake3,
    records: decoded.records.len(),
    hints: decoded.hints.len(),
    blobs: decoded.blobs.len(),
    payloads: decoded.payloads.len(),
  };
  Ok((decoded, meta))
}

fn render_markdown(
  cfg: &FftCompareConfig,
  compiled: &LoadedArtifact,
  handwritten: &LoadedArtifact,
  pin_report: Option<&Value>,
  advice_digest: Option<Digest>,
  guess_channels: &[String],
  models_meta: Option<&ModelsMeta>,
  vk_audit: Option<(&VkSideAudit, &VkSideAudit)>,
  total_env_constants: usize,
  shards_selected: usize,
  shards_skipped_empty: usize,
  sweep_wall_seconds: f64,
  comp_agg: &FftSummary,
  hand_agg: &FftSummary,
  rows: &[ShardExecRow],
  failed_rows: &[ShardFailRow],
  calibration: Option<&CalibrationReport>,
) -> String {
  let mut md = String::new();
  let comp_hex = compiled.digest.to_string();
  let hand_hex = handwritten.digest.to_string();

  let _ = writeln!(
    md,
    "## MultiSTARK v6 FFT/NTT Cost Comparison (`InitStd` Compiled vs Hand-Written)\n"
  );
  let _ = writeln!(
    md,
    "- **Compiled `.ixa`:** `{}` ({:.2} MB, blake3 `{}`)",
    compiled.path,
    mb(compiled.bytes),
    short_hex(&comp_hex)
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
    let _ = writeln!(
      md,
      "- **Advice `.ixa`:** blake3 `{}` ({} `ixcc.guess.*` channel(s))",
      short_hex(&adv_hex),
      guess_channels.len()
    );
  }
  let manifest_desc = cfg
    .manifest
    .as_deref()
    .map_or_else(|| "none (single whole-env CheckEnv shard)".into(), |p| format!("`{p}`"));
  let _ = writeln!(
    md,
    "- **Environment:** `{}` ({total_env_constants} constants), **Manifest:** {manifest_desc}, **assume_binding:** `{}`",
    cfg.ixe, cfg.assume_binding
  );
  if let Some(m) = models_meta {
    let _ = writeln!(
      md,
      "- **Models (`.ixm`):** `{}` ({:.2} MB, blake3 `{}`, {} payloads, {} records, {} hints, {} blobs)",
      m.path,
      mb(m.bytes),
      short_hex(&m.blake3),
      m.payloads,
      m.records,
      m.hints,
      m.blobs,
    );
  }
  let parity_desc = if failed_rows.is_empty() {
    "**100% parity** (both accepted)".to_owned()
  } else {
    format!(
      "**{}/{} passed**, **{} failed** (`--continue-on-error`)",
      rows.len(),
      rows.len() + failed_rows.len(),
      failed_rows.len()
    )
  };
  let _ = writeln!(
    md,
    "- **Shards Executed:** **{}/{}** non-empty ({shards_skipped_empty} empty skipped), {parity_desc}, sweep wall time **{:.2} s**",
    rows.len(),
    shards_selected,
    sweep_wall_seconds
  );
  let _ = writeln!(
    md,
    "- **STARK Parameters:** Goldilocks v6 (`log_blowup = {}`, `B = {}`, `ExtVal3` `D = {}`)\n",
    comp_agg.log_blowup,
    1usize << comp_agg.log_blowup,
    comp_agg.extension_degree
  );

  if let Some((comp_vk, hand_vk)) = vk_audit {
    let _ = writeln!(
      md,
      "### 0. Protocol v6 Verifying-Key Wire-Format (`u16`) Audit\n"
    );
    write_vk_audit_md(&mut md, "Compiled (IxCK)", comp_vk);
    write_vk_audit_md(&mut md, "Hand-written (IxVM)", hand_vk);
    let _ = writeln!(md);
  }

  let comp_queries: u64 = rows
    .iter()
    .map(|r| u64::try_from(r.compiled_queries).unwrap_or(u64::MAX))
    .fold(0u64, u64::saturating_add);
  let hand_queries: u64 = rows
    .iter()
    .map(|r| u64::try_from(r.handwritten_queries).unwrap_or(u64::MAX))
    .fold(0u64, u64::saturating_add);
  let comp_insns: u64 = rows
    .iter()
    .map(|r| r.compiled_instructions)
    .fold(0u64, u64::saturating_add);
  let hand_insns: u64 = rows
    .iter()
    .map(|r| r.handwritten_instructions)
    .fold(0u64, u64::saturating_add);
  let comp_exec_s: f64 = rows.iter().map(|r| r.compiled_exec_ms).sum::<f64>() / 1_000.0;
  let hand_exec_s: f64 =
    rows.iter().map(|r| r.handwritten_exec_ms).sum::<f64>() / 1_000.0;
  let exec_ratio = if hand_exec_s > 0.0 { comp_exec_s / hand_exec_s } else { 0.0 };

  let _ = writeln!(md, "### 1. Aggregate MultiSTARK v6 FFT/NTT & Trace Cost\n");
  let _ = writeln!(
    md,
    "| Metric | Compiled (IxCK) | Hand-written (IxVM) | Ratio (Comp / Hand) |"
  );
  let _ = writeln!(md, "| --- | ---: | ---: | ---: |");
  let _ = writeln!(
    md,
    "| **Exact Total FFT Butterflies (G-bfly)** | **{:.3}** | **{:.3}** | **{:.2}x** |",
    giga(comp_agg.total_fft_butterflies),
    giga(hand_agg.total_fft_butterflies),
    ratio_u128(comp_agg.total_fft_butterflies, hand_agg.total_fft_butterflies),
  );
  let _ = writeln!(
    md,
    "| Stage 1 FFT Butterflies (G-bfly) | {:.3} | {:.3} | {:.2}x |",
    giga(comp_agg.s1_fft_butterflies),
    giga(hand_agg.s1_fft_butterflies),
    ratio_u128(comp_agg.s1_fft_butterflies, hand_agg.s1_fft_butterflies),
  );
  let _ = writeln!(
    md,
    "| Stage 2 / LogUp FFT Butterflies (G-bfly) | {:.3} | {:.3} | {:.2}x |",
    giga(comp_agg.s2_fft_butterflies),
    giga(hand_agg.s2_fft_butterflies),
    ratio_u128(comp_agg.s2_fft_butterflies, hand_agg.s2_fft_butterflies),
  );
  let _ = writeln!(
    md,
    "| Quotient FFT Butterflies (G-bfly) | {:.3} | {:.3} | {:.2}x |",
    giga(comp_agg.q_fft_butterflies),
    giga(hand_agg.q_fft_butterflies),
    ratio_u128(comp_agg.q_fft_butterflies, hand_agg.q_fft_butterflies),
  );
  let _ = writeln!(
    md,
    "| Exact Total FFT Element-Ops (G-ops) | {:.3} | {:.3} | {:.2}x |",
    giga(comp_agg.total_fft_ops),
    giga(hand_agg.total_fft_ops),
    ratio_u128(comp_agg.total_fft_ops, hand_agg.total_fft_ops),
  );
  let _ = writeln!(
    md,
    "| Full-Domain `H log H + L log L` (G-bfly) | {:.3} | {:.3} | {:.2}x |",
    giga(comp_agg.full_domain_butterflies),
    giga(hand_agg.full_domain_butterflies),
    ratio_u128(
      comp_agg.full_domain_butterflies,
      hand_agg.full_domain_butterflies
    ),
  );
  let _ = writeln!(
    md,
    "| LDE Merkle Cells (G-cells) | {:.3} | {:.3} | {:.2}x |",
    giga(comp_agg.lde_cells),
    giga(hand_agg.lde_cells),
    ratio_u128(comp_agg.lde_cells, hand_agg.lde_cells),
  );
  let _ = writeln!(
    md,
    "| FRI LDE Merkle Cells (G-cells) | {:.3} | {:.3} | {:.2}x |",
    giga(comp_agg.fri_lde_cells),
    giga(hand_agg.fri_lde_cells),
    ratio_u128(comp_agg.fri_lde_cells, hand_agg.fri_lde_cells),
  );
  let _ = writeln!(
    md,
    "| Stage 1 Trace Words (M) | {:.3} | {:.3} | {:.2}x |",
    mega(comp_agg.stage1_words),
    mega(hand_agg.stage1_words),
    ratio_u128(comp_agg.stage1_words, hand_agg.stage1_words),
  );
  let _ = writeln!(
    md,
    "| Stage 2 Trace Words (M) | {:.3} | {:.3} | {:.2}x |",
    mega(comp_agg.stage2_words),
    mega(hand_agg.stage2_words),
    ratio_u128(comp_agg.stage2_words, hand_agg.stage2_words),
  );
  let _ = writeln!(
    md,
    "| Quotient Trace Words (M) | {:.3} | {:.3} | {:.2}x |",
    mega(comp_agg.quotient_words),
    mega(hand_agg.quotient_words),
    ratio_u128(comp_agg.quotient_words, hand_agg.quotient_words),
  );
  let _ = writeln!(
    md,
    "| Total Raw Rows (M) | {:.3} | {:.3} | {:.2}x |",
    mega(comp_agg.raw_rows),
    mega(hand_agg.raw_rows),
    ratio_u128(comp_agg.raw_rows, hand_agg.raw_rows),
  );
  let _ = writeln!(
    md,
    "| Total Padded Rows `sum H` (M) | {:.3} | {:.3} | {:.2}x |",
    mega(comp_agg.padded_rows),
    mega(hand_agg.padded_rows),
    ratio_u128(comp_agg.padded_rows, hand_agg.padded_rows),
  );
  let _ = writeln!(
    md,
    "| Active Circuits (union / total) | {}/{} | {}/{} | {:.2}x |",
    comp_agg.active_circuits,
    comp_agg.total_circuits,
    hand_agg.active_circuits,
    hand_agg.total_circuits,
    ratio_u128(
      comp_agg.active_circuits as u128,
      hand_agg.active_circuits as u128
    ),
  );
  let _ = writeln!(
    md,
    "| Interpreter Queries (M) | {:.3} | {:.3} | {:.2}x |",
    mega_u64(comp_queries),
    mega_u64(hand_queries),
    ratio_u64(comp_queries, hand_queries),
  );
  let _ = writeln!(
    md,
    "| Interpreter Instructions (G) | {:.3} | {:.3} | {:.2}x |",
    giga_u64(comp_insns),
    giga_u64(hand_insns),
    ratio_u64(comp_insns, hand_insns),
  );
  let _ = writeln!(
    md,
    "| Sum CPU Execution Time (s) | {:.2} | {:.2} | {:.2}x |",
    comp_exec_s, hand_exec_s, exec_ratio,
  );

  write_top_circuits_md(
    &mut md,
    &format!("2. Top {} Compiled Circuits by Aggregate FFT Cost", cfg.top),
    comp_agg,
    cfg.top,
  );
  write_top_circuits_md(
    &mut md,
    &format!("3. Top {} Hand-Written Circuits by Aggregate FFT Cost", cfg.top),
    hand_agg,
    cfg.top,
  );

  if !rows.is_empty() {
    let mut by_comp_fft: Vec<usize> = (0..rows.len()).collect();
    by_comp_fft.sort_by(|&a, &b| {
      rows[b]
        .compiled_fft
        .total_fft_butterflies
        .cmp(&rows[a].compiled_fft.total_fft_butterflies)
        .then_with(|| rows[a].shard_id.cmp(&rows[b].shard_id))
    });
    let n = by_comp_fft.len();
    let max_b = rows[by_comp_fft[0]].compiled_fft.total_fft_butterflies;
    let p90_b = rows[by_comp_fft[n / 10]].compiled_fft.total_fft_butterflies;
    let p50_b = rows[by_comp_fft[n / 2]].compiled_fft.total_fft_butterflies;
    let min_b = rows[by_comp_fft[n - 1]].compiled_fft.total_fft_butterflies;

    let show = n.min(10);
    let _ = writeln!(
      md,
      "\n### 4. Heaviest {show} Shards by Compiled FFT Cost\n"
    );
    let _ = writeln!(
      md,
      "Compiled per-shard FFT distribution across {n} shard(s): min **{:.2} M-bfly**, p50 **{:.2} M-bfly**, p90 **{:.2} M-bfly**, max **{:.2} M-bfly**.\n",
      mega(min_b),
      mega(p50_b),
      mega(p90_b),
      mega(max_b),
    );
    let _ = writeln!(
      md,
      "| Shard ID | Owned Consts | Comp FFT (M-bfly) | Hand FFT (M-bfly) | Ratio | Comp LDE (M) | Hand LDE (M) | Comp Exec (ms) | Hand Exec (ms) |"
    );
    let _ = writeln!(
      md,
      "| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"
    );
    for &idx in &by_comp_fft[..show] {
      let r = &rows[idx];
      let _ = writeln!(
        md,
        "| {} | {} | {:.2} | {:.2} | {:.2}x | {:.2} | {:.2} | {:.1} | {:.1} |",
        r.shard_id,
        r.owned_constants,
        mega(r.compiled_fft.total_fft_butterflies),
        mega(r.handwritten_fft.total_fft_butterflies),
        ratio_u128(
          r.compiled_fft.total_fft_butterflies,
          r.handwritten_fft.total_fft_butterflies
        ),
        mega(r.compiled_fft.lde_cells),
        mega(r.handwritten_fft.lde_cells),
        r.compiled_exec_ms,
        r.handwritten_exec_ms,
      );
    }
  }

  if let Some(cal) = calibration {
    let dev_label = cal
      .device
      .map_or_else(|| "CPU".to_owned(), |d| format!("CUDA device {d}"));
    let _ = writeln!(
      md,
      "\n### 5. Wall-Clock Prove Calibration (`--prove-sample {}`, {dev_label}, {}-bit security)\n",
      cal.samples.len(),
      cal.security_bits
    );
    let _ = writeln!(
      md,
      "| Shard ID | Owned | Impl | Trace Shards | Exact FFT (M-bfly) | Trace (ms) | Prove (ms) | ms/G-bfly | Verify (ms) | Proof (MB) |"
    );
    let _ = writeln!(
      md,
      "| ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"
    );
    for s in &cal.samples {
      for (label, side) in
        [("Compiled (IxCK)", &s.compiled), ("Hand-written", &s.handwritten)]
      {
        let _ = writeln!(
          md,
          "| {} | {} | {} | {} | {:.2} | {:.1} | {:.1} | {:.1} | {:.2} | {:.2} |",
          s.shard_id,
          s.owned_constants,
          label,
          side.trace_shards,
          mega(side.fft.total_fft_butterflies),
          side.trace_ms,
          side.prove_ms,
          ms_per_gbfly(side.prove_ms, side.fft.total_fft_butterflies),
          side.verify_ms,
          mb(side.proof_bytes),
        );
      }
    }
    let proj_ratio = if cal.handwritten_projected_seconds > 0.0 {
      cal.compiled_projected_seconds / cal.handwritten_projected_seconds
    } else {
      0.0
    };
    let _ = writeln!(
      md,
      "\n- **Compiled weighted calibration:** **{:.1} ms / G-bfly** -> projected full-run STARK prove time **{}**",
      cal.compiled_ms_per_gbfly,
      format_duration(cal.compiled_projected_seconds),
    );
    let _ = writeln!(
      md,
      "- **Hand-written weighted calibration:** **{:.1} ms / G-bfly** -> projected full-run STARK prove time **{}**",
      cal.handwritten_ms_per_gbfly,
      format_duration(cal.handwritten_projected_seconds),
    );
    let _ = writeln!(
      md,
      "- **Projected Prove Time Ratio (Compiled / Hand-written):** **{proj_ratio:.2}x** (exact FFT butterfly ratio: **{:.2}x**)",
      ratio_u128(comp_agg.total_fft_butterflies, hand_agg.total_fft_butterflies),
    );
  }

  if !failed_rows.is_empty() {
    let mut by_err: BTreeMap<String, usize> = BTreeMap::new();
    for f in failed_rows {
      let key = match (&f.compiled_error, &f.handwritten_error) {
        (Some(c), Some(h)) => format!("compiled: {c} | handwritten: {h}"),
        (Some(c), None) => format!("compiled: {c}"),
        (None, Some(h)) => format!("handwritten: {h}"),
        (None, None) => "unknown".to_owned(),
      };
      *by_err.entry(key).or_insert(0) += 1;
    }
    let _ = writeln!(
      md,
      "\n### 6. Failed Shards (`--continue-on-error`, {} shard(s))\n",
      failed_rows.len()
    );
    let _ = writeln!(md, "| Count | Error |");
    let _ = writeln!(md, "| ---: | --- |");
    for (err, count) in &by_err {
      let _ = writeln!(md, "| {count} | `{}` |", escape_md(err));
    }
    let show = failed_rows.len().min(20);
    let _ = writeln!(md, "\nFirst {show} failed shard(s):\n");
    let _ = writeln!(
      md,
      "| Shard ID | Owned Consts | Compiled Error | Hand-written Error |"
    );
    let _ = writeln!(md, "| ---: | ---: | --- | --- |");
    for f in failed_rows.iter().take(show) {
      let _ = writeln!(
        md,
        "| {} | {} | {} | {} |",
        f.shard_id,
        f.owned_constants,
        escape_md(f.compiled_error.as_deref().unwrap_or("ok")),
        escape_md(f.handwritten_error.as_deref().unwrap_or("ok")),
      );
    }
  }

  md
}

fn write_grouping_profile(
  path: &str,
  compiled: &LoadedArtifact,
  params: Parameters,
  comp_agg: &FftSummary,
  hand_agg: &FftSummary,
  rows: &[ShardExecRow],
) -> Result<(), String> {
  let t0 = Instant::now();
  let mut ungrouped_trace = compiled.trace.clone();
  ungrouped_trace.groups.clear();
  let ungrouped_plan = TracePlan::new(&compiled.program, ungrouped_trace)?;
  let ungrouped_backend = Backend::for_statistics(&ungrouped_plan, params)?;

  let mut vk_by_name: BTreeMap<String, (usize, usize)> = BTreeMap::new();
  for s in ungrouped_backend.vk_wire_stats() {
    if let Some(name) = s.name {
      vk_by_name.insert(name, (s.nodes, s.zeros));
    }
  }

  let chips_metrics: Vec<_> = compiled
    .trace
    .chips
    .par_iter()
    .map(|chip| {
      let (nodes, zeros) = vk_by_name.get(&chip.name).copied().unwrap_or((0, 0));
      chip_grouping_metrics(chip, nodes, zeros)
    })
    .collect();

  let chip_index_by_name: BTreeMap<&str, usize> = compiled
    .trace
    .chips
    .iter()
    .enumerate()
    .map(|(i, c)| (c.name.as_str(), i))
    .collect();
  let fn_plan_by_name: BTreeMap<&str, &str> = compiled
    .trace
    .functions
    .iter()
    .map(|p| (p.name.as_str(), p.chip.as_str()))
    .collect();
  let functions: Vec<(&str, &str, Option<usize>)> = compiled
    .program
    .program()
    .functions
    .iter()
    .map(|f| {
      let chip =
        fn_plan_by_name.get(f.name.as_str()).copied().unwrap_or(f.name.as_str());
      let chip_idx = chip_index_by_name.get(chip).copied();
      (f.name.as_str(), chip, chip_idx)
    })
    .collect();

  let mut entries: Vec<String> = Vec::new();
  for entry in &compiled.program.program().entries {
    if let Some(&(_, chip, _)) = functions.get(entry.function)
      && !entries.iter().any(|e| e == chip)
    {
      entries.push(chip.to_owned());
    }
  }
  let representatives: Vec<[&str; 2]> =
    functions.iter().map(|&(name, chip, _)| [name, chip]).collect();
  let groups: Vec<Value> = compiled
    .trace
    .groups
    .iter()
    .map(|g| {
      let members: Vec<&str> =
        g.members.iter().map(|m| m.name.as_str()).collect();
      json!([g.name, members])
    })
    .collect();

  let circuits: Vec<Value> = ungrouped_backend
    .statistics()
    .into_iter()
    .map(|s| {
      let (nodes, zeros) = vk_by_name.get(&s.name).copied().unwrap_or((0, 0));
      json!({
        "name": s.name,
        "stage1_width": s.stage1_width,
        "stage2_width": s.stage2_width,
        "preprocessed_width": s.preprocessed_width,
        "preprocessed_height": s.preprocessed_height,
        "lookups": s.lookups,
        "lookup_group_size": s.lookup_group_size,
        "quotient_degree": s.quotient_degree,
        "nodes": nodes,
        "zeros": zeros,
      })
    })
    .collect();

  let num_fns = functions.len();
  let mut fn_total = vec![0u128; num_fns];
  let mut fn_active = vec![0usize; num_fns];
  let mut fn_max = vec![0usize; num_fns];
  let num_chips = compiled.trace.chips.len();
  let mut shards_json: Vec<Value> = Vec::with_capacity(rows.len());
  let mut chip_totals = vec![0usize; num_chips];
  for r in rows {
    chip_totals.fill(0);
    for (f, &cnt) in r.compiled_fn_rows.iter().enumerate() {
      if cnt == 0 {
        continue;
      }
      if f < num_fns {
        fn_total[f] = fn_total[f].saturating_add(cnt as u128);
        fn_active[f] += 1;
        fn_max[f] = fn_max[f].max(cnt);
        if let Some(ci) = functions[f].2 {
          chip_totals[ci] = chip_totals[ci].saturating_add(cnt);
        }
      }
    }
    let sparse: Vec<[usize; 2]> = chip_totals
      .iter()
      .enumerate()
      .filter_map(|(ci, &cnt)| if cnt > 0 { Some([ci, cnt]) } else { None })
      .collect();
    shards_json.push(json!({
      "shard_id": r.shard_id,
      "owned_constants": r.owned_constants,
      "chip_rows": sparse,
    }));
  }

  let function_rows: Vec<Value> = functions
    .iter()
    .enumerate()
    .map(|(f, &(name, chip, _))| {
      json!({
        "name": name,
        "chip": chip,
        "rows": fn_total[f],
        "active_shards": fn_active[f],
        "max_shard_rows": fn_max[f],
      })
    })
    .collect();
  let chip_names: Vec<&str> =
    compiled.trace.chips.iter().map(|c| c.name.as_str()).collect();

  let payload = json!({
    "schema": "ixvm-grouping-profile/1",
    "artifact": {
      "path": compiled.path,
      "blake3": compiled.digest.to_string(),
    },
    "log_blowup": comp_agg.log_blowup,
    "extension_degree": comp_agg.extension_degree,
    "entries": entries,
    "representatives": representatives,
    "groups": groups,
    "chips": chips_metrics,
    "circuits": circuits,
    "function_rows": function_rows,
    "chip_names": chip_names,
    "shards": shards_json,
    "grouped_baseline": {
      "active_circuits": comp_agg.active_circuits,
      "total_circuits": comp_agg.total_circuits,
      "total_fft_ops": comp_agg.total_fft_ops,
      "total_fft_butterflies": comp_agg.total_fft_butterflies,
      "s1_fft_butterflies": comp_agg.s1_fft_butterflies,
      "s2_fft_butterflies": comp_agg.s2_fft_butterflies,
      "q_fft_butterflies": comp_agg.q_fft_butterflies,
      "lde_cells": comp_agg.lde_cells,
      "stage1_words": comp_agg.stage1_words,
      "stage2_words": comp_agg.stage2_words,
      "quotient_words": comp_agg.quotient_words,
    },
    "handwritten_baseline": {
      "active_circuits": hand_agg.active_circuits,
      "total_circuits": hand_agg.total_circuits,
      "total_fft_ops": hand_agg.total_fft_ops,
      "total_fft_butterflies": hand_agg.total_fft_butterflies,
      "lde_cells": hand_agg.lde_cells,
    },
  });
  let encoded = serde_json::to_vec(&payload).map_err(|e| e.to_string())?;
  let bytes_len = encoded.len();
  fs::write(path, encoded).map_err(|e| e.to_string())?;
  eprintln!(
    "[fft-compare] wrote grouping profile -> {path} ({num_chips} chips, {} shards, {:.2} MB, {:.2}s)",
    rows.len(),
    mb(bytes_len),
    t0.elapsed().as_secs_f64()
  );
  Ok(())
}

/// CLI entrypoint for `ix-prover fft-compare` (and `ixvm-proof fft-compare`).
pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
  let cfg = parse_config(args)?;
  ixvm::register_compiled_trace();

  let (compiled, pin_report) =
    load_artifact(&cfg.compiled, cfg.pin.as_deref().map(Path::new))?;
  let (handwritten, _) = load_artifact(&cfg.handwritten, None)?;

  let (prepared_advice, advice_digest, guess_channels) = match &cfg.advice {
    Some(path) => {
      let (raw_adv, dig) = ixvm::load_advice_program(Path::new(path))?;
      let checked_adv = raw_adv.check_with(compiled.program.field())?;
      let prepared =
        PreparedAdviceProgram::prepare(&compiled.program, checked_adv)?;
      let channels = prepared.channel_names();
      (Some(prepared), Some(dig), channels)
    },
    None => (None, None, Vec::new()),
  };

  let compiled_plan = TracePlan::new(&compiled.program, compiled.trace.clone())?;
  let hand_plan =
    TracePlan::new(&handwritten.program, handwritten.trace.clone())?;
  let params = Parameters::default();
  let compiled_stats_backend = Backend::for_statistics(&compiled_plan, params)?;
  let hand_stats_backend = Backend::for_statistics(&hand_plan, params)?;

  let vk_audit = if cfg.dump_vk_overflow {
    let comp_vk = audit_vk_wire_limits(&compiled_stats_backend, cfg.top);
    let hand_vk = audit_vk_wire_limits(&hand_stats_backend, cfg.top);
    log_vk_audit("Compiled (IxCK)", &comp_vk);
    log_vk_audit("Hand-written (IxVM)", &hand_vk);
    Some((comp_vk, hand_vk))
  } else {
    None
  };

  let mut env = Environment::open(Path::new(&cfg.ixe))?;
  let models_meta = match &cfg.models {
    Some(path) => {
      let bytes = fs::read(path)
        .map_err(|e| format!("failed to read models {path}: {e}"))?;
      let (decoded, meta) = decode_models_bytes(path, &bytes)?;
      env = env.with_models(Arc::new(decoded));
      Some(meta)
    },
    None => None,
  };
  let env = Arc::new(env);
  let total_env_constants = env.env().consts.len();
  // Pre-warm OnceLock indexes before Rayon fan-out.
  let _ = env.inert();
  let _ = env.owned(&[])?;

  let mut tasks: Vec<ShardTask> = match &cfg.manifest {
    Some(manifest_path) => {
      let raw = fs::read(manifest_path)
        .map_err(|e| format!("failed to read manifest {manifest_path}: {e}"))?;
      let manifest = ShardManifest::from_bytes(&raw)?;
      manifest
        .shards
        .into_iter()
        .filter(|s| cfg.shard_ids.is_empty() || cfg.shard_ids.contains(&s.id))
        .map(|s| ShardTask { shard_id: s.id, blocks: Some(s.blocks) })
        .collect()
    },
    None => {
      if !cfg.shard_ids.is_empty() && !cfg.shard_ids.contains(&0) {
        Vec::new()
      } else {
        vec![ShardTask { shard_id: 0, blocks: None }]
      }
    },
  };
  if let Some(limit) = cfg.max_shards {
    tasks.truncate(limit);
  }
  if tasks.is_empty() {
    return Err("fft-compare matched 0 shards".into());
  }
  let shards_selected = tasks.len();

  let collect_fn_rows = cfg.dump_profile.is_some();
  let sweep_t0 = Instant::now();
  let completed = AtomicUsize::new(0);
  let run_sweep = || -> Result<Vec<ShardExecStatus>, String> {
    tasks
      .par_iter()
      .map(|task| {
        let res = execute_shard(
          &env,
          task,
          cfg.assume_binding,
          cfg.continue_on_error,
          collect_fn_rows,
          &compiled.program,
          &compiled_stats_backend,
          prepared_advice.as_ref(),
          &handwritten.program,
          &hand_stats_backend,
        );
        let done = completed.fetch_add(1, Ordering::Relaxed) + 1;
        if done.is_multiple_of(25) || done == shards_selected {
          eprintln!(
            "[fft-compare] executed {done}/{shards_selected} shards ({:.1}s)",
            sweep_t0.elapsed().as_secs_f64()
          );
        }
        res
      })
      .collect()
  };

  let statuses = match cfg.jobs {
    Some(threads) => {
      let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()
        .map_err(|e| format!("failed to build rayon thread pool: {e}"))?;
      pool.install(run_sweep)?
    },
    None => run_sweep()?,
  };
  let sweep_wall_seconds = sweep_t0.elapsed().as_secs_f64();

  let mut skipped_empty = 0usize;
  let mut executed_rows: Vec<(usize, ShardExecRow)> =
    Vec::with_capacity(statuses.len());
  let mut failed_rows: Vec<ShardFailRow> = Vec::new();
  for (task_idx, status) in statuses.into_iter().enumerate() {
    match status {
      ShardExecStatus::SkippedEmpty => skipped_empty += 1,
      ShardExecStatus::Executed(row) => executed_rows.push((task_idx, *row)),
      ShardExecStatus::Failed(fail) => failed_rows.push(*fail),
    }
  }
  if executed_rows.is_empty() {
    if !failed_rows.is_empty() {
      let sample = failed_rows
        .iter()
        .take(5)
        .map(|f| {
          format!(
            "shard {}: compiled={:?} handwritten={:?}",
            f.shard_id, f.compiled_error, f.handwritten_error
          )
        })
        .collect::<Vec<_>>()
        .join("; ");
      return Err(format!(
        "fft-compare had 0 passing shards ({} failed; sample: {sample})",
        failed_rows.len()
      ));
    }
    return Err("fft-compare found 0 non-empty claimable shards".into());
  }

  let mut comp_agg_builder = FftAggregate::new();
  let mut hand_agg_builder = FftAggregate::new();
  for (_, row) in &executed_rows {
    comp_agg_builder.add_shard(&row.compiled_fft);
    hand_agg_builder.add_shard(&row.handwritten_fft);
  }
  let comp_agg = comp_agg_builder.finish();
  let hand_agg = hand_agg_builder.finish();
  drop(compiled_stats_backend);
  drop(hand_stats_backend);

  let calibration = if cfg.prove_sample > 0 {
    let mut ranked: Vec<usize> = (0..executed_rows.len()).collect();
    ranked.sort_by(|&a, &b| {
      executed_rows[a]
        .1
        .compiled_fft
        .total_fft_butterflies
        .cmp(&executed_rows[b].1.compiled_fft.total_fft_butterflies)
        .then_with(|| executed_rows[a].1.shard_id.cmp(&executed_rows[b].1.shard_id))
    });
    let sample_positions =
      pick_representative_indices(&ranked, cfg.prove_sample);

    let options = Options::read(None, None, None)?;
    eprintln!(
      "[fft-compare] building proving backends for {} sample shard(s)...",
      sample_positions.len()
    );
    let comp_prove_backend =
      Backend::for_batch_on_device(&compiled_plan, params, options.device)?;
    let hand_prove_backend =
      Backend::for_batch_on_device(&hand_plan, params, options.device)?;

    let mut samples = Vec::with_capacity(sample_positions.len());
    let mut sum_comp_prove_ms = 0.0f64;
    let mut sum_comp_bfly = 0u128;
    let mut sum_hand_prove_ms = 0.0f64;
    let mut sum_hand_bfly = 0u128;

    for pos in sample_positions {
      let (task_idx, row) = &executed_rows[pos];
      let task = &tasks[*task_idx];
      let owned = owned_for_task(&env, task)?;
      let claim_witness = ixon::witness::witness(
        env.env(),
        WitnessRequest::ShardCheckEnv {
          owned: &owned,
          inert: env.inert(),
          assume_binding: cfg.assume_binding,
        },
      )
      .map_err(|e| format!("shard {}: sample witness failed: {e}", row.shard_id))?;
      let field = compiled.program.field();
      let advice = witness_advice(field, &claim_witness)?;
      let raw_args = claim_witness.digest_words();
      let args = field.decode(&raw_args)?;
      drop(claim_witness);

      eprintln!(
        "[fft-compare] proving sample shard {} ({} owned consts, compiled {:.2} M-bfly)...",
        row.shard_id,
        row.owned_constants,
        mega(row.compiled_fft.total_fft_butterflies),
      );
      let comp_sample = prove_side(
        "Compiled (IxCK)",
        row.shard_id,
        &compiled.program,
        &comp_prove_backend,
        prepared_advice.as_ref(),
        &advice,
        &args,
        &options,
      )?;
      let hand_sample = prove_side(
        "Hand-written",
        row.shard_id,
        &handwritten.program,
        &hand_prove_backend,
        None,
        &advice,
        &args,
        &options,
      )?;
      sum_comp_prove_ms += comp_sample.prove_ms;
      sum_comp_bfly =
        sum_comp_bfly.saturating_add(comp_sample.fft.total_fft_butterflies);
      sum_hand_prove_ms += hand_sample.prove_ms;
      sum_hand_bfly =
        sum_hand_bfly.saturating_add(hand_sample.fft.total_fft_butterflies);
      samples.push(ShardProveSample {
        shard_id: row.shard_id,
        owned_constants: row.owned_constants,
        claim_digest: row.claim_digest.clone(),
        compiled: comp_sample,
        handwritten: hand_sample,
      });
    }

    let compiled_ms_per_gbfly = ms_per_gbfly(sum_comp_prove_ms, sum_comp_bfly);
    let handwritten_ms_per_gbfly =
      ms_per_gbfly(sum_hand_prove_ms, sum_hand_bfly);
    let compiled_projected_seconds =
      giga(comp_agg.total_fft_butterflies) * (compiled_ms_per_gbfly / 1_000.0);
    let handwritten_projected_seconds =
      giga(hand_agg.total_fft_butterflies) * (handwritten_ms_per_gbfly / 1_000.0);

    Some(CalibrationReport {
      device: options.device,
      security_bits: comp_prove_backend.parameters().conjectured_bits(),
      samples,
      compiled_ms_per_gbfly,
      handwritten_ms_per_gbfly,
      compiled_projected_seconds,
      handwritten_projected_seconds,
    })
  } else {
    None
  };

  let rows_only: Vec<ShardExecRow> =
    executed_rows.into_iter().map(|(_, r)| r).collect();
  if let Some(profile_path) = &cfg.dump_profile {
    write_grouping_profile(
      profile_path,
      &compiled,
      params,
      &comp_agg,
      &hand_agg,
      &rows_only,
    )?;
  }
  let vk_audit_ref = vk_audit.as_ref().map(|(c, h)| (c, h));
  let markdown = render_markdown(
    &cfg,
    &compiled,
    &handwritten,
    pin_report.as_ref(),
    advice_digest,
    &guess_channels,
    models_meta.as_ref(),
    vk_audit_ref,
    total_env_constants,
    shards_selected,
    skipped_empty,
    sweep_wall_seconds,
    &comp_agg,
    &hand_agg,
    &rows_only,
    &failed_rows,
    calibration.as_ref(),
  );
  if let Some(md_path) = &cfg.markdown_out {
    fs::write(md_path, &markdown).map_err(|e| e.to_string())?;
  }
  print!("{markdown}");

  if let Some(report_path) = &cfg.report_out {
    let comp_queries: u64 = rows_only
      .iter()
      .map(|r| u64::try_from(r.compiled_queries).unwrap_or(u64::MAX))
      .fold(0u64, u64::saturating_add);
    let hand_queries: u64 = rows_only
      .iter()
      .map(|r| u64::try_from(r.handwritten_queries).unwrap_or(u64::MAX))
      .fold(0u64, u64::saturating_add);
    let comp_insns: u64 = rows_only
      .iter()
      .map(|r| r.compiled_instructions)
      .fold(0u64, u64::saturating_add);
    let hand_insns: u64 = rows_only
      .iter()
      .map(|r| r.handwritten_instructions)
      .fold(0u64, u64::saturating_add);
    let comp_exec_ms_sum: f64 =
      rows_only.iter().map(|r| r.compiled_exec_ms).sum();
    let hand_exec_ms_sum: f64 =
      rows_only.iter().map(|r| r.handwritten_exec_ms).sum();

    let cal_json = calibration.as_ref().map(|cal| {
      json!({
        "device": cal.device,
        "conjectured_security_bits": cal.security_bits,
        "compiled_ms_per_gbfly": cal.compiled_ms_per_gbfly,
        "handwritten_ms_per_gbfly": cal.handwritten_ms_per_gbfly,
        "compiled_projected_seconds": cal.compiled_projected_seconds,
        "handwritten_projected_seconds": cal.handwritten_projected_seconds,
        "projected_prove_ratio": if cal.handwritten_projected_seconds > 0.0 {
          cal.compiled_projected_seconds / cal.handwritten_projected_seconds
        } else {
          0.0
        },
        "samples": cal.samples.iter().map(|s| json!({
          "shard_id": s.shard_id,
          "owned_constants": s.owned_constants,
          "claim_digest": s.claim_digest,
          "compiled": {
            "trace_shards": s.compiled.trace_shards,
            "exec_ms": s.compiled.exec_ms,
            "trace_ms": s.compiled.trace_ms,
            "prove_ms": s.compiled.prove_ms,
            "verify_ms": s.compiled.verify_ms,
            "proof_bytes": s.compiled.proof_bytes,
            "ms_per_gbfly": ms_per_gbfly(
              s.compiled.prove_ms,
              s.compiled.fft.total_fft_butterflies
            ),
            "fft": s.compiled.fft.to_json_top(cfg.top),
          },
          "handwritten": {
            "trace_shards": s.handwritten.trace_shards,
            "exec_ms": s.handwritten.exec_ms,
            "trace_ms": s.handwritten.trace_ms,
            "prove_ms": s.handwritten.prove_ms,
            "verify_ms": s.handwritten.verify_ms,
            "proof_bytes": s.handwritten.proof_bytes,
            "ms_per_gbfly": ms_per_gbfly(
              s.handwritten.prove_ms,
              s.handwritten.fft.total_fft_butterflies
            ),
            "fft": s.handwritten.fft.to_json_top(cfg.top),
          },
        })).collect::<Vec<_>>(),
      })
    });

    let report = json!({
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
      "guess_channels": guess_channels,
      "vk_wire_limits": vk_audit.as_ref().map(|(c, h)| json!({
        "compiled": vk_side_audit_json(c),
        "handwritten": vk_side_audit_json(h),
      })),
      "ixe": cfg.ixe,
      "manifest": cfg.manifest,
      "models": models_meta.as_ref().map(|m| json!({
        "path": m.path,
        "bytes": m.bytes,
        "blake3": m.blake3,
        "records": m.records,
        "hints": m.hints,
        "blobs": m.blobs,
        "payloads": m.payloads,
      })),
      "assume_binding": cfg.assume_binding,
      "total_env_constants": total_env_constants,
      "shards_selected": shards_selected,
      "shards_executed": rows_only.len(),
      "shards_failed": failed_rows.len(),
      "shards_skipped_empty": skipped_empty,
      "sweep_wall_seconds": sweep_wall_seconds,
      "all_parity": failed_rows.is_empty(),
      "aggregate": {
        "compiled": comp_agg.to_json_top(cfg.top),
        "handwritten": hand_agg.to_json_top(cfg.top),
        "ratios": {
          "total_fft_butterflies": ratio_u128(
            comp_agg.total_fft_butterflies,
            hand_agg.total_fft_butterflies
          ),
          "s1_fft_butterflies": ratio_u128(
            comp_agg.s1_fft_butterflies,
            hand_agg.s1_fft_butterflies
          ),
          "s2_fft_butterflies": ratio_u128(
            comp_agg.s2_fft_butterflies,
            hand_agg.s2_fft_butterflies
          ),
          "q_fft_butterflies": ratio_u128(
            comp_agg.q_fft_butterflies,
            hand_agg.q_fft_butterflies
          ),
          "full_domain_butterflies": ratio_u128(
            comp_agg.full_domain_butterflies,
            hand_agg.full_domain_butterflies
          ),
          "lde_cells": ratio_u128(comp_agg.lde_cells, hand_agg.lde_cells),
          "fri_lde_cells": ratio_u128(
            comp_agg.fri_lde_cells,
            hand_agg.fri_lde_cells
          ),
          "stage1_words": ratio_u128(
            comp_agg.stage1_words,
            hand_agg.stage1_words
          ),
          "stage2_words": ratio_u128(
            comp_agg.stage2_words,
            hand_agg.stage2_words
          ),
          "quotient_words": ratio_u128(
            comp_agg.quotient_words,
            hand_agg.quotient_words
          ),
          "raw_rows": ratio_u128(comp_agg.raw_rows, hand_agg.raw_rows),
          "padded_rows": ratio_u128(comp_agg.padded_rows, hand_agg.padded_rows),
        },
        "interpreter": {
          "compiled_queries": comp_queries,
          "handwritten_queries": hand_queries,
          "compiled_instructions": comp_insns,
          "handwritten_instructions": hand_insns,
          "compiled_exec_ms_sum": comp_exec_ms_sum,
          "handwritten_exec_ms_sum": hand_exec_ms_sum,
        },
      },
      "shards": rows_only.iter().map(|r| json!({
        "shard_id": r.shard_id,
        "owned_constants": r.owned_constants,
        "claim_digest": r.claim_digest,
        "compiled_fft_butterflies": r.compiled_fft.total_fft_butterflies,
        "handwritten_fft_butterflies": r.handwritten_fft.total_fft_butterflies,
        "ratio": ratio_u128(
          r.compiled_fft.total_fft_butterflies,
          r.handwritten_fft.total_fft_butterflies
        ),
        "compiled_full_domain_butterflies": r.compiled_fft.full_domain_butterflies,
        "handwritten_full_domain_butterflies": r.handwritten_fft.full_domain_butterflies,
        "compiled_lde_cells": r.compiled_fft.lde_cells,
        "handwritten_lde_cells": r.handwritten_fft.lde_cells,
        "compiled_stage1_words": r.compiled_fft.stage1_words,
        "handwritten_stage1_words": r.handwritten_fft.stage1_words,
        "compiled_exec_ms": r.compiled_exec_ms,
        "handwritten_exec_ms": r.handwritten_exec_ms,
        "compiled_queries": r.compiled_queries,
        "handwritten_queries": r.handwritten_queries,
        "compiled_instructions": r.compiled_instructions,
        "handwritten_instructions": r.handwritten_instructions,
      })).collect::<Vec<_>>(),
      "failed_shards": failed_rows.iter().map(|f| json!({
        "shard_id": f.shard_id,
        "owned_constants": f.owned_constants,
        "claim_digest": f.claim_digest,
        "compiled_error": f.compiled_error,
        "handwritten_error": f.handwritten_error,
      })).collect::<Vec<_>>(),
      "prove_sample": cal_json,
    });
    let encoded =
      serde_json::to_vec_pretty(&report).map_err(|e| e.to_string())?;
    fs::write(report_path, encoded).map_err(|e| e.to_string())?;
  }

  Ok(())
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn parse_config_validates_flags_and_defaults() {
    assert!(parse_config(Vec::<String>::new().into_iter()).is_err());
    assert!(
      parse_config(["a.ixa", "b.ixa"].into_iter().map(str::to_owned)).is_err()
    );
    let cfg = parse_config(
      [
        "comp.ixa",
        "hand.ixa",
        "--ixe",
        "initstd.ixe",
        "--manifest",
        "initstd.ixes",
        "--models",
        "initstd.ixm",
        "--advice",
        "adv.ixa",
        "--pin",
        "comp.pin.json",
        "--max-shards",
        "10",
        "--shard-id",
        "3",
        "--shard-id",
        "7",
        "--jobs",
        "8",
        "--assume-binding",
        "--prove-sample",
        "3",
        "--top",
        "20",
        "--dump-vk-overflow",
        "--continue-on-error",
        "--dump-profile",
        "initstd.profile.json",
        "--markdown-out",
        "out.md",
        "--report-out",
        "out.json",
      ]
      .into_iter()
      .map(str::to_owned),
    )
    .unwrap();
    assert_eq!(cfg.compiled, "comp.ixa");
    assert_eq!(cfg.handwritten, "hand.ixa");
    assert_eq!(cfg.ixe, "initstd.ixe");
    assert_eq!(cfg.manifest.as_deref(), Some("initstd.ixes"));
    assert_eq!(cfg.models.as_deref(), Some("initstd.ixm"));
    assert_eq!(cfg.advice.as_deref(), Some("adv.ixa"));
    assert_eq!(cfg.pin.as_deref(), Some("comp.pin.json"));
    assert_eq!(cfg.max_shards, Some(10));
    assert_eq!(cfg.shard_ids, BTreeSet::from([3u32, 7u32]));
    assert_eq!(cfg.jobs, Some(8));
    assert!(cfg.assume_binding);
    assert_eq!(cfg.prove_sample, 3);
    assert_eq!(cfg.top, 20);
    assert!(cfg.dump_vk_overflow);
    assert!(cfg.continue_on_error);
    assert_eq!(cfg.dump_profile.as_deref(), Some("initstd.profile.json"));
    assert_eq!(cfg.markdown_out.as_deref(), Some("out.md"));
    assert_eq!(cfg.report_out.as_deref(), Some("out.json"));
  }

  #[test]
  fn pick_representative_indices_spans_distribution() {
    let ranked: Vec<usize> = (10..20).collect();
    assert_eq!(pick_representative_indices(&ranked, 0), Vec::<usize>::new());
    assert_eq!(pick_representative_indices(&ranked, 1), vec![15]);
    assert_eq!(pick_representative_indices(&ranked, 2), vec![15, 19]);
    assert_eq!(pick_representative_indices(&ranked, 3), vec![10, 14, 19]);
    assert_eq!(pick_representative_indices(&ranked, 25), ranked);
  }

  #[test]
  fn decode_models_bytes_attaches_valid_ixvmdl_and_rejects_bad_magic() {
    let mut bytes = Vec::new();
    bytes.extend_from_slice(b"IXVMMDL\0");
    bytes.extend_from_slice(&1u64.to_le_bytes()); // version
    bytes.extend_from_slice(&0u64.to_le_bytes()); // records
    bytes.extend_from_slice(&0u64.to_le_bytes()); // hints
    bytes.extend_from_slice(&0u64.to_le_bytes()); // blobs
    bytes.extend_from_slice(&1u64.to_le_bytes()); // payloads
    let addr = Address::from_slice(&[7u8; 32]).unwrap();
    bytes.extend_from_slice(addr.as_bytes());
    bytes.extend_from_slice(&3u64.to_le_bytes());
    bytes.extend_from_slice(b"mdl");
    bytes.extend_from_slice(&0u64.to_le_bytes()); // deps

    let (decoded, meta) = decode_models_bytes("test.ixm", &bytes).unwrap();
    assert_eq!(meta.payloads, 1);
    assert_eq!(meta.records, 0);
    assert_eq!(decoded.payloads.get(&addr).map(Vec::as_slice), Some(&b"mdl"[..]));

    let env = Environment::new(ixon::Env::new()).with_models(Arc::new(decoded));
    assert_eq!(env.env().models.payloads.len(), 1);

    let err = decode_models_bytes("bad.ixm", b"NOTMAGIC").unwrap_err();
    assert!(err.contains("bad magic"), "{err}");
  }
}

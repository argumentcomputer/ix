//! Full-environment (`InitStd`) MultiSTARK v6 FFT/NTT & LDE cost comparison
//! between an `IxCCAiur`-compiled IxVM `.ixa` artifact and hand-written `IxVM`.
//!
//! Builds exact `CheckEnv` shard witnesses directly from an `.ixe` environment
//! (and optional `.ixes` [`ShardManifest`]), executes BOTH artifacts on every
//! non-empty shard in parallel checking accept/reject parity, computes exact
//! `multi-stark` Goldilocks v6 FFT/NTT butterflies (`S1`, `S2`, `Q`, full-domain
//! `H log2 H + L log2 L`, LDE + FRI Merkle cells, and per-circuit totals) via
//! [`ixvm::fft`], and optionally calibrates wall-clock `ms / G-bfly` and
//! projects full-environment proving time by proving and verifying `K`
//! representative shards (`--prove-sample K`).

use crate::request::{
  Environment, IXVM_ENTRY, LazyAssumedCache, witness_advice,
};
use aiur::{
  artifact::{Digest, Package},
  bytecode::CheckedProgram,
  field::{FieldBackend, NativeField},
  library::ixcc::PreparedAdviceProgram,
  trace::{
    TraceArtifact, TracePlan,
    stark::{
      Backend, CircuitWireStats, LookupGroupPolicy, Parameters, VerifyingKey,
      fri_opening_bytes,
      planning::{Options, PopulationProvider, PopulationStatistics},
    },
  },
};
use ix_common::address::Address;
use ixon::{
  assumption_tree::AssumptionTree,
  lazy::BytesSource,
  model_advice::ModelAdvice,
  proof::{Claim, ClaimContext},
  shard::ShardManifest,
  shard_claim::{outside_logic_at, shard_check_env_claim},
  witness::{
    AdviceStream, CLAIM_CHANNEL, ClaimWitness, ModelForm, Payload,
    ROLE_CHANNEL, StreamKey, WitnessError, claim_context, scope_streams,
    tree_stream, witness_scope,
  },
};
use ixvm::fft::{
  CircuitFftCost, FftAggregate, FftSummary, chip_grouping_metrics_with_gpu,
  giga, mega, ms_per_gbfly, pct, ratio_u128, trace_chip_gpu_eligible,
};
use multi_stark::types::Val;
use rayon::prelude::*;
use rustc_hash::FxHashSet;
use serde_json::{Value, json};
use std::{
  collections::{BTreeMap, BTreeSet, HashMap, HashSet},
  fmt::Write as _,
  fs,
  path::Path,
  sync::{
    Arc, Mutex,
    atomic::{AtomicUsize, Ordering},
  },
  time::Instant,
};

const USAGE: &str = "usage: ix-prover fft-compare COMPILED.ixa HANDWRITTEN.ixa \
  --ixe ENV.ixe [--manifest SHARDS.ixes] [--models MODELS.ixm] \
  [--advice ADVICE.ixa] [--pin PIN.json] [--max-shards N] [--shard-id ID]... \
  [--shard-range LO..HI] [--sample-stride K] [--drill-shard ID]... \
  [--drill-only] [--drill-block-rss-cap G] [--drill-top N] \
  [--no-names] [--jobs J] [--assume-binding] [--no-lazy-assumed] \
  [--no-fast-demand] [--verify-fast-demand] \
  [--lookup-group-policy fft|fri] \
  [--prove-sample K] [--top N] [--dump-vk-overflow] [--continue-on-error] \
  [--dump-profile PATH] [--dump-lazy-assumed PATH] \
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
  /// Inclusive `(lo, hi)` shard ID range (`--shard-range LO..HI` or `LO..=HI`).
  shard_range: Option<(u32, u32)>,
  /// Keep every `sample_stride`-th matched shard (`>= 1`).
  sample_stride: usize,
  /// Outlier / failing shard IDs to drill down per manifest block.
  drill_shards: BTreeSet<u32>,
  /// Skip whole-shard execution and go directly into per-block `--drill-shard`.
  drill_only: bool,
  /// Optional per-block memory cap (bytes) during `--drill-shard` execution.
  drill_block_budget_bytes: Option<usize>,
  /// Number of top individual declarations to report per drilled shard.
  drill_top: usize,
  /// Whether to load §5 Lean constant names from `--ixe` for reports & drill-down.
  load_names: bool,
  jobs: Option<usize>,
  assume_binding: bool,
  lazy_assumed: bool,
  fast_demand: bool,
  verify_fast_demand: bool,
  lookup_group_policy: LookupGroupPolicy,
  prove_sample: usize,
  top: usize,
  dump_vk_overflow: bool,
  continue_on_error: bool,
  dump_profile: Option<String>,
  dump_lazy_assumed: Option<String>,
  markdown_out: Option<String>,
  report_out: Option<String>,
}

fn parse_shard_range(raw: &str) -> Result<(u32, u32), String> {
  if let Some((a, b)) = raw.split_once("..=") {
    let lo = a
      .parse::<u32>()
      .map_err(|e| format!("invalid --shard-range start {a:?}: {e}"))?;
    let hi = b
      .parse::<u32>()
      .map_err(|e| format!("invalid --shard-range end {b:?}: {e}"))?;
    if lo > hi {
      return Err(format!("invalid --shard-range {raw:?}: start > end"));
    }
    return Ok((lo, hi));
  }
  if let Some((a, b)) = raw.split_once("..") {
    let lo = a
      .parse::<u32>()
      .map_err(|e| format!("invalid --shard-range start {a:?}: {e}"))?;
    let end = b
      .parse::<u32>()
      .map_err(|e| format!("invalid --shard-range end {b:?}: {e}"))?;
    if lo >= end {
      return Err(format!(
        "invalid --shard-range {raw:?}: start must be < exclusive end"
      ));
    }
    return Ok((lo, end - 1));
  }
  Err(format!("invalid --shard-range {raw:?}: expected LO..HI or LO..=HI"))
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
  let mut shard_range = None;
  let mut sample_stride = 1usize;
  let mut drill_shards = BTreeSet::new();
  let mut drill_only = false;
  let mut drill_block_budget_bytes = None;
  let mut drill_top = 20usize;
  let mut load_names = true;
  let mut jobs = None;
  let mut assume_binding = false;
  let mut lazy_assumed = true;
  let mut fast_demand = crate::lazy_assumed::fast_demand_enabled();
  let mut verify_fast_demand =
    crate::lazy_assumed::verify_fast_demand_enabled();
  let mut lookup_group_policy = LookupGroupPolicy::FftDominance;
  let mut prove_sample = 0usize;
  let mut top = 15usize;
  let mut dump_vk_overflow = false;
  let mut continue_on_error = false;
  let mut dump_profile = None;
  let mut dump_lazy_assumed = None;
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
      "--shard-range" => {
        let s = raw.next().ok_or("--shard-range requires LO..HI or LO..=HI")?;
        shard_range = Some(parse_shard_range(&s)?);
      },
      "--sample-stride" => {
        let s =
          raw.next().ok_or("--sample-stride requires a positive integer")?;
        let k = s
          .parse::<usize>()
          .map_err(|e| format!("invalid --sample-stride {s:?}: {e}"))?;
        if k == 0 {
          return Err("--sample-stride must be at least 1".into());
        }
        sample_stride = k;
      },
      "--drill-shard" => {
        let s = raw.next().ok_or("--drill-shard requires a u32 shard ID")?;
        let id = s
          .parse::<u32>()
          .map_err(|e| format!("invalid --drill-shard {s:?}: {e}"))?;
        drill_shards.insert(id);
      },
      "--drill-only" => drill_only = true,
      "--drill-block-rss-cap" => {
        let s = raw
          .next()
          .ok_or("--drill-block-rss-cap requires GiB (e.g. 32 or 32G)")?;
        let trimmed = s
          .trim()
          .trim_end_matches("GiB")
          .trim_end_matches("GB")
          .trim_end_matches(['G', 'g']);
        let gib = trimmed
          .parse::<f64>()
          .map_err(|e| format!("invalid --drill-block-rss-cap {s:?}: {e}"))?;
        if !gib.is_finite() || gib <= 0.0 {
          return Err("--drill-block-rss-cap must be positive".into());
        }
        #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
        let bytes = (gib * f64::from(1u32 << 30)).round() as u128;
        let cap = usize::try_from(bytes).unwrap_or(usize::MAX / 2);
        drill_block_budget_bytes = Some(cap.max(64 << 20));
      },
      "--drill-top" => {
        let s = raw.next().ok_or("--drill-top requires a positive integer")?;
        let n = s
          .parse::<usize>()
          .map_err(|e| format!("invalid --drill-top {s:?}: {e}"))?;
        if n == 0 {
          return Err("--drill-top must be at least 1".into());
        }
        drill_top = n;
      },
      "--no-names" => load_names = false,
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
      "--no-lazy-assumed" => lazy_assumed = false,
      "--no-fast-demand" => fast_demand = false,
      "--verify-fast-demand" => verify_fast_demand = true,
      "--lookup-group-policy" => {
        let s = raw
          .next()
          .ok_or("--lookup-group-policy requires \"fft\" or \"fri\"")?;
        lookup_group_policy = LookupGroupPolicy::parse(&s)?;
      },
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
      "--dump-lazy-assumed" => {
        dump_lazy_assumed =
          Some(raw.next().ok_or("--dump-lazy-assumed requires PATH")?);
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
  if dump_lazy_assumed.is_some() && !lazy_assumed {
    return Err(
      "--dump-lazy-assumed cannot be combined with --no-lazy-assumed".into(),
    );
  }
  if verify_fast_demand && (!lazy_assumed || !fast_demand) {
    return Err(
      "--verify-fast-demand requires lazy_assumed and fast_demand to be enabled"
        .into(),
    );
  }
  if drill_only && drill_shards.is_empty() {
    return Err("--drill-only requires at least one --drill-shard ID".into());
  }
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
    shard_range,
    sample_stride,
    drill_shards,
    drill_only,
    drill_block_budget_bytes,
    drill_top,
    load_names,
    jobs,
    assume_binding,
    lazy_assumed,
    fast_demand,
    verify_fast_demand,
    lookup_group_policy,
    prove_sample,
    top,
    dump_vk_overflow,
    continue_on_error,
    dump_profile,
    dump_lazy_assumed,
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
  claim_digest_bytes: [u8; 32],
  compiled_fft: FftSummary,
  handwritten_fft: FftSummary,
  compiled_demand_exec_ms: f64,
  compiled_lean_exec_ms: f64,
  compiled_exec_ms: f64,
  handwritten_exec_ms: f64,
  compiled_queries: usize,
  handwritten_queries: usize,
  compiled_instructions: u64,
  handwritten_instructions: u64,
  compiled_ch2_constants: usize,
  handwritten_ch2_constants: usize,
  /// Per-function unique query counts (populated only when `--dump-profile` is set).
  compiled_fn_rows: Vec<usize>,
  /// Sorted Channel-8 allowlist addresses (populated only when `--dump-lazy-assumed` is set).
  lazy_assumed_addrs: Vec<[u8; 32]>,
  /// Up to 4 representative Lean declaration names owned by this shard.
  decl_sample: Vec<String>,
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

struct DrillBlockRow {
  block_hex: String,
  label: String,
  kind: &'static str,
  is_modeled: bool,
  owned_constants: usize,
  compiled_fft: FftSummary,
  handwritten_fft: FftSummary,
  compiled_demand_exec_ms: f64,
  compiled_lean_exec_ms: f64,
  compiled_exec_ms: f64,
  handwritten_exec_ms: f64,
  compiled_ch2_constants: usize,
  handwritten_ch2_constants: usize,
}

struct DrillBlockFail {
  block_hex: String,
  label: String,
  kind: &'static str,
  is_modeled: bool,
  owned_constants: usize,
  compiled_error: Option<String>,
  handwritten_error: Option<String>,
}

enum DrillBlockStatus {
  SkippedEmpty,
  Executed(Box<DrillBlockRow>),
  Failed(Box<DrillBlockFail>),
}

struct ShardDrillReport {
  shard_id: u32,
  total_blocks: usize,
  skipped_empty: usize,
  wall_seconds: f64,
  blocks: Vec<DrillBlockRow>,
  failed: Vec<DrillBlockFail>,
}

#[derive(Default)]
struct SweepProgress {
  done: usize,
  failed: usize,
  comp_bfly_sum: u128,
  hand_bfly_sum: u128,
  worst_ratio: Option<(f64, u32)>,
  worst_delta: Option<(i128, u32)>,
  comp_agg: FftAggregate,
  hand_agg: FftAggregate,
}

/// Best-effort host allocator purge between shard executions so multi-gigabyte
/// `Execution` arenas (e.g. `aiur`'s 512 KiB `Chunks` slabs under glibc)
/// return to the OS promptly instead of ratcheting RSS across 150+ shards.
fn release_host_memory() {
  #[cfg(all(target_os = "linux", target_env = "gnu"))]
  {
    use std::ffi::{c_char, c_void};
    unsafe extern "C" {
      fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
      fn malloc_trim(pad: usize) -> i32;
    }
    static TRIM_LOCK: Mutex<()> = Mutex::new(());
    let _guard =
      TRIM_LOCK.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    // RTLD_DEFAULT is NULL on glibc Linux. If mimalloc is linked dynamically,
    // ask it to purge abandoned arenas before trimming glibc heaps.
    let mi_collect =
      unsafe { dlsym(std::ptr::null_mut(), c"mi_collect".as_ptr()) };
    if !mi_collect.is_null() {
      // SAFETY: `mi_collect` has C signature `void mi_collect(bool force)`.
      let collect: unsafe extern "C" fn(bool) =
        unsafe { std::mem::transmute(mi_collect) };
      unsafe { collect(true) };
    }
    let _ = unsafe { malloc_trim(0) };
  }
}

/// Best-effort current resident set size (`VmRSS`) and kernel high-water mark
/// (`VmHWM`) in GiB on Linux (`/proc/self/status`).
#[allow(clippy::cast_precision_loss)]
fn process_memory_gib() -> Option<(f64, f64)> {
  #[cfg(target_os = "linux")]
  {
    let status = fs::read_to_string("/proc/self/status").ok()?;
    let mut rss_kib = None;
    let mut hwm_kib = None;
    for line in status.lines() {
      if let Some(rest) = line.strip_prefix("VmRSS:") {
        rss_kib =
          rest.split_whitespace().next().and_then(|s| s.parse::<u64>().ok());
      } else if let Some(rest) = line.strip_prefix("VmHWM:") {
        hwm_kib =
          rest.split_whitespace().next().and_then(|s| s.parse::<u64>().ok());
      }
      if rss_kib.is_some() && hwm_kib.is_some() {
        break;
      }
    }
    let rss = rss_kib? as f64 / (1024.0 * 1024.0);
    let hwm = hwm_kib.unwrap_or(0) as f64 / (1024.0 * 1024.0);
    Some((rss, hwm))
  }
  #[cfg(not(target_os = "linux"))]
  {
    None
  }
}

/// Retain only the top `keep` circuits (already sorted descending by
/// `total_fft_ops`) once a shard/block summary has been folded into the global
/// aggregate, freeing hundreds of per-shard `CircuitFftCost` heap strings.
fn compact_fft_summary(summary: &mut FftSummary, keep: usize) {
  if summary.circuits.len() > keep {
    summary.circuits.truncate(keep);
    summary.circuits.shrink_to_fit();
  }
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

#[derive(Clone, Debug, Default)]
struct GpuTraceSummary {
  active_circuits: usize,
  cpu_circuits: usize,
  gpu_interpreter_circuits: usize,
  gpu_codegen_circuits: usize,
  cpu_stage1_cells: u64,
  gpu_interpreter_stage1_cells: u64,
  gpu_codegen_stage1_cells: u64,
  /// Active circuits populated on CPU: `(circuit, stage1_cells, reason)`,
  /// sorted descending by `stage1_cells`.
  cpu_fallback_circuits: Vec<(String, u64, String)>,
}

impl GpuTraceSummary {
  fn from_population(pop: &[PopulationStatistics]) -> Self {
    let mut out = Self::default();
    for p in pop {
      if p.real_rows == 0 {
        continue;
      }
      out.active_circuits += 1;
      match p.provider {
        PopulationProvider::Cpu => {
          out.cpu_circuits += 1;
          out.cpu_stage1_cells =
            out.cpu_stage1_cells.saturating_add(p.stage1_cells);
          out.cpu_fallback_circuits.push((
            p.circuit.clone(),
            p.stage1_cells,
            p.reason.clone(),
          ));
        },
        PopulationProvider::GpuInterpreter => {
          out.gpu_interpreter_circuits += 1;
          out.gpu_interpreter_stage1_cells =
            out.gpu_interpreter_stage1_cells.saturating_add(p.stage1_cells);
        },
        PopulationProvider::GpuCodegen => {
          out.gpu_codegen_circuits += 1;
          out.gpu_codegen_stage1_cells =
            out.gpu_codegen_stage1_cells.saturating_add(p.stage1_cells);
        },
      }
    }
    out
      .cpu_fallback_circuits
      .sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    out
  }

  fn gpu_circuits(&self) -> usize {
    self.gpu_codegen_circuits + self.gpu_interpreter_circuits
  }

  fn gpu_stage1_cells(&self) -> u64 {
    self
      .gpu_codegen_stage1_cells
      .saturating_add(self.gpu_interpreter_stage1_cells)
  }

  fn total_stage1_cells(&self) -> u64 {
    self.cpu_stage1_cells.saturating_add(self.gpu_stage1_cells())
  }

  fn gpu_stage1_cells_pct(&self) -> f64 {
    pct(
      u128::from(self.gpu_stage1_cells()),
      u128::from(self.total_stage1_cells()),
    )
  }

  fn short_label(&self) -> String {
    if self.gpu_circuits() == 0 {
      format!("cpu({})", self.cpu_circuits)
    } else {
      format!(
        "{}cg/{}int/{}cpu ({:.0}%)",
        self.gpu_codegen_circuits,
        self.gpu_interpreter_circuits,
        self.cpu_circuits,
        self.gpu_stage1_cells_pct(),
      )
    }
  }
}

struct ProveSideSample {
  fft: FftSummary,
  demand_exec_ms: f64,
  lean_exec_ms: f64,
  exec_ms: f64,
  trace_ms: f64,
  prove_ms: f64,
  stall_ms: f64,
  verify_ms: f64,
  proof_bytes: usize,
  trace_shards: usize,
  gpu_trace: GpuTraceSummary,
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

fn describe_const_kind(env: &ixon::Env, raw: &[u8; 32]) -> &'static str {
  let Ok(addr) = Address::from_slice(raw) else {
    return "invalid-addr";
  };
  let classify = |lazy: &ixon::lazy::LazyConstant| match lazy.get() {
    Ok(c) => match &c.info {
      ixon::constant::ConstantInfo::Defn(d) => match d.kind {
        ixon::constant::DefKind::Definition => "Defn(Definition)",
        ixon::constant::DefKind::Opaque => "Defn(Opaque)",
        ixon::constant::DefKind::Theorem => "Defn(Theorem)",
      },
      ixon::constant::ConstantInfo::Recr(_) => "Recr",
      ixon::constant::ConstantInfo::Axio(_) => "Axio",
      ixon::constant::ConstantInfo::Quot(_) => "Quot",
      ixon::constant::ConstantInfo::CPrj(_) => "CPrj",
      ixon::constant::ConstantInfo::RPrj(_) => "RPrj",
      ixon::constant::ConstantInfo::IPrj(_) => "IPrj",
      ixon::constant::ConstantInfo::DPrj(_) => "DPrj",
      ixon::constant::ConstantInfo::Muts(_) => "Muts",
    },
    Err(_) => "decode-err",
  };
  if let Some(lazy) = env.consts.get(&addr) {
    return classify(lazy.value());
  }
  if let Some(lazy) = env.models.records.get(&addr) {
    return classify(lazy);
  }
  "missing"
}

fn short_addr_hex(bytes: &[u8; 32]) -> String {
  let mut out = String::with_capacity(12);
  for b in &bytes[..6] {
    let _ = write!(out, "{b:02x}");
  }
  out
}

/// Compact O(1) reverse map from content address to Lean declaration names,
/// covering direct top-level/projection addresses, anonymous `Muts` owner
/// blocks (via `check_block`), and synthetic `env.models` advice records.
#[derive(Default)]
struct NameIndex {
  by_addr: HashMap<[u8; 32], Vec<String>>,
  by_block: HashMap<[u8; 32], Vec<String>>,
  model_owner: HashMap<[u8; 32], [u8; 32]>,
}

impl NameIndex {
  const MAX_ALIASES: usize = 4;

  fn push_capped(
    map: &mut HashMap<[u8; 32], Vec<String>>,
    key: [u8; 32],
    name: String,
  ) {
    let slot = map.entry(key).or_default();
    if slot.len() < Self::MAX_ALIASES && !slot.iter().any(|s| s == &name) {
      slot.push(name);
    }
  }

  fn populate_models(&mut self, env: &ixon::Env) {
    for (block, deps) in &env.models.deps {
      let block_raw = *block.as_bytes();
      for dep in deps {
        self.model_owner.entry(*dep.as_bytes()).or_insert(block_raw);
      }
    }
  }

  fn finish_sort(&mut self) {
    for names in self.by_addr.values_mut() {
      names.sort_unstable();
      names.dedup();
    }
    for names in self.by_block.values_mut() {
      names.sort_unstable();
      names.dedup();
    }
  }

  fn from_env_only(env: &ixon::Env) -> Self {
    let mut idx = Self::default();
    idx.populate_models(env);
    for entry in env.named.iter() {
      let name = entry.key().to_string();
      let addr = &entry.value().addr;
      Self::push_capped(&mut idx.by_addr, *addr.as_bytes(), name.clone());
      if let Some(lazy) = env.consts.get(addr)
        && let Ok(block) = ixon::shard_claim::check_block(addr, lazy.value())
        && block != *addr
      {
        Self::push_capped(&mut idx.by_block, *block.as_bytes(), name);
      }
    }
    idx.finish_sort();
    idx
  }

  /// Load Lean declaration names from `--ixe` §5 via `ixon::Env::parse_lazy_index`
  /// (since `Environment::open` uses `get_anon_mmap` which skips §4-§5).
  /// Immediately drops the raw `.ixe` buffer and `LazyIndex` once extracted.
  fn load(ixe_path: &Path, env: &ixon::Env) -> Self {
    if !env.named.is_empty() {
      return Self::from_env_only(env);
    }
    let t0 = Instant::now();
    let mut idx = Self::default();
    idx.populate_models(env);
    let Ok(bytes) = fs::read(ixe_path) else {
      return idx;
    };
    let parsed = ixon::Env::parse_lazy_index(&bytes);
    drop(bytes);
    match parsed {
      Ok(lazy_idx) => {
        for entry in lazy_idx.named {
          let name = entry.name.to_string();
          let raw = *entry.addr.as_bytes();
          Self::push_capped(&mut idx.by_addr, raw, name.clone());
          if let Some(lazy) = env.consts.get(&entry.addr)
            && let Ok(block) =
              ixon::shard_claim::check_block(&entry.addr, lazy.value())
            && block != entry.addr
          {
            Self::push_capped(&mut idx.by_block, *block.as_bytes(), name);
          }
        }
        idx.finish_sort();
        eprintln!(
          "[fft-compare] loaded NameIndex: {} addrs, {} muts blocks, {} model-advice mappings ({:.2}s)",
          idx.by_addr.len(),
          idx.by_block.len(),
          idx.model_owner.len(),
          t0.elapsed().as_secs_f64(),
        );
      },
      Err(err) => {
        eprintln!(
          "[fft-compare] warning: skipped NameIndex for {} ({err})",
          ixe_path.display()
        );
      },
    }
    release_host_memory();
    idx
  }

  fn label(&self, raw: &[u8; 32]) -> Option<String> {
    if let Some(names) = self.by_addr.get(raw)
      && !names.is_empty()
    {
      return Some(if names.len() == 1 {
        names[0].clone()
      } else {
        format!("{} (+{})", names[0], names.len() - 1)
      });
    }
    if let Some(names) = self.by_block.get(raw)
      && !names.is_empty()
    {
      let head: Vec<&str> = names.iter().take(2).map(String::as_str).collect();
      let suffix = if names.len() > 2 {
        format!(", +{}", names.len() - 2)
      } else {
        String::new()
      };
      return Some(format!("Muts[{}{suffix}]", head.join(", ")));
    }
    if let Some(owner) = self.model_owner.get(raw) {
      let owner_lbl = self
        .by_addr
        .get(owner)
        .or_else(|| self.by_block.get(owner))
        .and_then(|v| v.first())
        .cloned()
        .unwrap_or_else(|| short_addr_hex(owner));
      return Some(format!("model({owner_lbl})"));
    }
    None
  }

  fn sample_decl_names(
    &self,
    blocks: Option<&[Address]>,
    owned: &[Address],
    max_names: usize,
  ) -> Vec<String> {
    if max_names == 0 {
      return Vec::new();
    }
    let source = blocks.unwrap_or(owned);
    let mut picked: BTreeSet<String> = BTreeSet::new();
    for addr in source {
      if let Some(lbl) = self.label(addr.as_bytes()) {
        picked.insert(lbl);
        if picked.len() >= max_names {
          break;
        }
      }
    }
    picked.into_iter().collect()
  }
}

/// Environment-wide witness & Channel-8 metadata precomputed ONCE before the
/// parallel shard loop so every shard (and every drilled block) executes in
/// strict `O(|shard|)` with zero `O(|env|)` per-shard scans.
struct PrecomputedEnv {
  ctx: ClaimContext,
  user_axiom_tree: Option<AssumptionTree>,
  user_axioms: Vec<Address>,
  role_binding: Option<(Address, Arc<[u8]>)>,
  roles: crate::lazy_assumed::RoleMaps,
}

impl PrecomputedEnv {
  fn build(env: &ixon::Env, assume_binding: bool) -> Result<Self, String> {
    let t0 = Instant::now();
    let ctx = claim_context(env, assume_binding)
      .map_err(|e| format!("failed to build ClaimContext: {e}"))?;
    let user_axiom_tree = ctx.axioms.as_ref().and_then(|root| {
      ClaimContext::user_axiom_tree(env).filter(|tree| tree.root() == *root)
    });
    let user_axioms = if user_axiom_tree.is_some() {
      ClaimContext::user_axioms(env)
    } else {
      Vec::new()
    };
    let role_binding = env
      .role_binding
      .as_ref()
      .map(|b| (b.address.clone(), Arc::clone(&b.bytes)));
    let roles = crate::lazy_assumed::RoleMaps::extract(env);
    let pre = Self { ctx, user_axiom_tree, user_axioms, role_binding, roles };
    eprintln!(
      "[fft-compare] precomputed env context: {} user axiom(s), {} bound role(s), {} role evidence group(s) ({:.2}s)",
      pre.user_axioms.len(),
      pre.roles.role_by_addr.len(),
      pre.roles.ev_proofs_by_role.len(),
      t0.elapsed().as_secs_f64(),
    );
    Ok(pre)
  }
}

/// Strict `O(|owned|)` shard witness builder using [`PrecomputedEnv`],
/// avoiding the `O(|env|)` `ClaimContext::user_axioms` scan on every shard.
/// Produces bit-identical `ClaimWitness` digests and advice streams to
/// `ixon::witness::witness(env, WitnessRequest::ShardCheckEnv { .. })`.
fn build_shard_witness(
  pre: &PrecomputedEnv,
  env: &ixon::Env,
  inert: &FxHashSet<Address>,
  owned: &[Address],
  form: ModelForm,
) -> Result<ClaimWitness, WitnessError> {
  let ctx = &pre.ctx;
  let (binding_addr, binding_bytes) =
    pre.role_binding.as_ref().ok_or(WitnessError::Unbound)?;
  let claimable: Vec<Address> = owned
    .iter()
    .filter(|a| !outside_logic_at(env, a) && !inert.contains(*a))
    .cloned()
    .collect();
  let (claim, frontier) = shard_check_env_claim(ctx, env, inert, &claimable)
    .ok_or(WitnessError::EmptyOwned)?;
  let subject =
    AssumptionTree::canonical(&claimable).ok_or(WitnessError::EmptyOwned)?;
  let assumptions = AssumptionTree::canonical(&frontier);
  let consistent = matches!(
    &claim,
    Claim::CheckEnv { root, assumptions: asm, .. }
      if *root == subject.root()
        && *asm == assumptions.as_ref().map(AssumptionTree::root)
  );
  if !consistent {
    return Err(WitnessError::TreeMismatch);
  }
  let mut trees = vec![subject];
  trees.extend(assumptions);

  if ctx.axioms.is_some() && pre.user_axiom_tree.is_none() {
    return Err(WitnessError::AxiomsMismatch);
  }
  let mut claim_bytes = Vec::new();
  claim.put(&mut claim_bytes);
  let digest = Address::hash(&claim_bytes);
  let mut streams = vec![AdviceStream {
    channel: CLAIM_CHANNEL,
    key: StreamKey::ClaimDigest(digest.clone()),
    payload: Payload::Bytes(claim_bytes.clone().into()),
  }];
  streams.extend(trees.iter().map(tree_stream));
  let mut roots = claimable;
  if let Some(tree) = &pre.user_axiom_tree {
    if !trees.iter().any(|t| t.root() == tree.root()) {
      streams.push(tree_stream(tree));
    }
    roots.extend(pre.user_axioms.iter().cloned());
  }
  let assumed: FxHashSet<Address> = frontier.iter().cloned().collect();
  let scope = witness_scope(env, &roots, &assumed, form);
  streams.extend(scope_streams(env, &scope));
  streams.push(AdviceStream {
    channel: ROLE_CHANNEL,
    key: StreamKey::Address(binding_addr.clone()),
    payload: Payload::Bytes(BytesSource::Heap(Arc::clone(binding_bytes))),
  });
  Ok(ClaimWitness { claim, claim_bytes, digest, streams })
}

struct CompiledCtx<'a, 'b, 'c> {
  shard_id: u32,
  program: &'a CheckedProgram<NativeField<Val>>,
  backend: &'a Backend<'b, 'c, NativeField<Val>>,
  shared_advice: Option<&'a PreparedAdviceProgram<NativeField<Val>>>,
  locator: Option<&'a crate::lazy_assumed::FinalTrieLocator>,
  fast_demand: bool,
  verify_fast_demand: bool,
  budget_bytes: Option<usize>,
  advice: &'a aiur::library::advice::Advice<NativeField<Val>>,
  args: &'a [Val],
}

type CompiledExecPayload = (FftSummary, usize, u64, Vec<usize>);

struct CompiledExecResult {
  outcome: Result<CompiledExecPayload, String>,
  demand_exec_ms: f64,
  lean_exec_ms: f64,
  exec_ms: f64,
  ch2_constants: usize,
}

fn execute_hints_with_budget(
  hints: &aiur::hints::PreparedHints<'_, NativeField<Val>>,
  args: Vec<Val>,
  budget_bytes: Option<usize>,
) -> Result<aiur::Execution<NativeField<Val>>, String> {
  match budget_bytes {
    Some(cap_bytes) => {
      let pool = record_pool::RecordPool::new(cap_bytes, 16 << 20);
      let reservation = pool
        .try_admit()
        .map_err(|e| format!("record pool admission error: {e}"))?
        .ok_or_else(|| "record pool refused admission".to_owned())?;
      hints.execute_reserved(IXVM_ENTRY, args, &reservation).map_err(|err| {
        if err.resource.is_some() {
          format!("OOM / budget exceeded (>{:.1} GiB): {err}", gib(cap_bytes))
        } else {
          err.to_string()
        }
      })
    },
    None => hints.execute(IXVM_ENTRY, args).map_err(|err| err.to_string()),
  }
}

fn execute_demand_with_budget(
  hints: &aiur::hints::PreparedHints<'_, NativeField<Val>>,
  args: Vec<Val>,
  plan: &aiur::DemandPlan,
  budget_bytes: Option<usize>,
) -> Result<aiur::DemandExecution<NativeField<Val>>, String> {
  match budget_bytes {
    Some(cap_bytes) => {
      let pool = record_pool::RecordPool::new(cap_bytes, 16 << 20);
      let reservation = pool
        .try_admit()
        .map_err(|e| format!("record pool admission error: {e}"))?
        .ok_or_else(|| "record pool refused admission".to_owned())?;
      hints
        .execute_demand_reserved(IXVM_ENTRY, args, plan, &reservation)
        .map_err(|err| {
          if err.resource.is_some() {
            format!("OOM / budget exceeded (>{:.1} GiB): {err}", gib(cap_bytes))
          } else {
            err.to_string()
          }
        })
    },
    None => hints
      .execute_demand(IXVM_ENTRY, args, plan)
      .map_err(|err| err.to_string()),
  }
}

/// Execution also records lookup queries beyond the program's function range.
fn function_rows(
  record: &aiur::Execution<NativeField<Val>>,
  functions: usize,
) -> Vec<usize> {
  let mut counts = vec![0; functions];
  for key in record.queries.keys() {
    if let Some(slot) = counts.get_mut(key.function) {
      *slot += 1;
    }
  }
  counts
}

fn run_compiled_exec(
  ctx: &CompiledCtx<'_, '_, '_>,
  needed_assumed: Option<Arc<HashSet<[u8; 32]>>>,
  needed_blobs: Option<&HashSet<[u8; 32]>>,
  collect_fn_rows: bool,
) -> Result<CompiledExecResult, String> {
  let obs = Arc::new(ixvm::InfoKeyObserver::new());
  let hints = ixvm::prepare_advice_with_shared_and_params(
    ctx.program,
    ctx.advice,
    ctx.shared_advice,
    needed_assumed,
    needed_blobs,
    Some(Arc::clone(&obs)),
  )
  .map_err(|e| {
    format!("shard {}: compiled hint prep failed: {e}", ctx.shard_id)
  })?;
  let t0 = Instant::now();
  let res =
    execute_hints_with_budget(&hints, ctx.args.to_vec(), ctx.budget_bytes);
  let exec_ms = t0.elapsed().as_secs_f64() * 1_000.0;
  let outcome = match res {
    Ok(rec) if !rec.output.is_empty() => {
      Err("compiled verifier returned non-empty output".to_owned())
    },
    Ok(rec) => {
      let queries = rec.queries.len();
      let instructions = rec.instructions;
      let fn_rows = if collect_fn_rows {
        function_rows(&rec, ctx.program.program().functions.len())
      } else {
        Vec::new()
      };
      let stats = ctx.backend.execution_statistics(&rec);
      let fft = FftSummary::from_execution_statistics(&stats);
      drop(rec);
      Ok((fft, queries, instructions, fn_rows))
    },
    Err(err) => Err(err),
  };
  drop(hints);
  release_host_memory();
  Ok(CompiledExecResult {
    outcome,
    demand_exec_ms: 0.0,
    lean_exec_ms: exec_ms,
    exec_ms,
    ch2_constants: obs.len(),
  })
}

/// Run the compiled `IxVM` artifact on one shard/block.
///
/// - When `lazy_assumed == false` (`--no-lazy-assumed`), executes a single
///   eager pass (`demand_exec_ms = 0`, `lean_exec_ms = exec_ms`).
/// - When `lazy_assumed == true`, executes Pass 1 (eager demand extraction via
///   [`crate::lazy_assumed::FinalTrieLocator`], timed as `demand_exec_ms`)
///   followed by a single Pass 2 lean run under the extracted allowlist (timed
///   as `lean_exec_ms`), with `exec_ms = demand_exec_ms + lean_exec_ms`.
///   There is zero probe-healing and zero fallback to eager or hand-written
///   `IxVM`: any lean rejection fails loudly.
fn run_compiled_shard(
  env: &ixon::Env,
  pre: &PrecomputedEnv,
  owned: &[Address],
  lazy_assumed: bool,
  collect_fn_rows: bool,
  collect_lazy_cache: bool,
  comp_ctx: &CompiledCtx<'_, '_, '_>,
) -> Result<(CompiledExecResult, Vec<[u8; 32]>), String> {
  if !lazy_assumed {
    let res = run_compiled_exec(comp_ctx, None, None, collect_fn_rows)?;
    return Ok((res, Vec::new()));
  }
  let locator = comp_ctx.locator.ok_or_else(|| {
    format!(
      "shard {}: lazy_assumed enabled without self-contained FinalTrieLocator",
      comp_ctx.shard_id
    )
  })?;

  let uses_params = ixvm::uses_params_channels(comp_ctx.program);
  let (pass1_consts, pass1_blobs) = if uses_params {
    let (sc, sb) =
      crate::lazy_assumed::pure_verify_static_scope(env, &pre.roles, owned);
    (Some(Arc::new(sc)), Some(Arc::new(sb)))
  } else {
    (None, None)
  };
  let eager_obs = Arc::new(ixvm::InfoKeyObserver::new());
  let eager_hints = ixvm::prepare_advice_with_shared_and_params(
    comp_ctx.program,
    comp_ctx.advice,
    comp_ctx.shared_advice,
    pass1_consts,
    pass1_blobs.as_deref(),
    Some(Arc::clone(&eager_obs)),
  )
  .map_err(|e| {
    format!("shard {}: compiled eager hint prep failed: {e}", comp_ctx.shard_id)
  })?;
  let (extracted, demand_exec_ms) = if comp_ctx.fast_demand {
    let t_demand = Instant::now();
    let demand_res = execute_demand_with_budget(
      &eager_hints,
      comp_ctx.args.to_vec(),
      locator.demand_plan(),
      comp_ctx.budget_bytes,
    );
    let demand_exec_ms = t_demand.elapsed().as_secs_f64() * 1_000.0;
    let demand_rec = match demand_res {
      Ok(rec) if rec.output.is_empty() => rec,
      Ok(rec) => {
        drop(rec);
        drop(eager_hints);
        release_host_memory();
        return Ok((
          CompiledExecResult {
            outcome: Err(
              "compiled verifier returned non-empty output (fast demand pass)"
                .to_owned(),
            ),
            demand_exec_ms,
            lean_exec_ms: 0.0,
            exec_ms: demand_exec_ms,
            ch2_constants: eager_obs.len(),
          },
          Vec::new(),
        ));
      },
      Err(err) => {
        drop(eager_hints);
        release_host_memory();
        return Ok((
          CompiledExecResult {
            outcome: Err(err),
            demand_exec_ms,
            lean_exec_ms: 0.0,
            exec_ms: demand_exec_ms,
            ch2_constants: eager_obs.len(),
          },
          Vec::new(),
        ));
      },
    };
    let fast_extracted = locator.extract_needed_assumed_demand(
      comp_ctx.program.field(),
      env,
      &pre.roles,
      owned,
      &demand_rec,
    );
    if crate::lazy_assumed::demand_stats_enabled() {
      let s = &demand_rec.stats;
      let rom_w3 = demand_rec
        .memory
        .width_counts()
        .find_map(|(w, c)| (w == 3).then_some(c))
        .unwrap_or(0);
      let rom_total: usize =
        demand_rec.memory.width_counts().map(|(_, c)| c).sum();
      eprintln!(
        "[fast-demand] shard {}: demand={demand_exec_ms:.1}ms ins={} intercept_hits={} fallbacks={} evicted={} rom_w3={} rom_total={}",
        comp_ctx.shard_id,
        demand_rec.instructions,
        s.intercept_hits,
        s.intercept_fallbacks,
        s.evicted_tables,
        rom_w3,
        rom_total,
      );
      if !s.fn_steps.is_empty() {
        let mut ranked: Vec<(usize, u64, u64)> = s
          .fn_steps
          .iter()
          .enumerate()
          .filter(|&(_, &steps)| steps > 0)
          .map(|(id, &steps)| (id, steps, s.fn_calls[id]))
          .collect();
        ranked.sort_unstable_by_key(|r| std::cmp::Reverse(r.1));
        let total_steps: u64 = ranked.iter().map(|&(_, st, _)| st).sum();
        let funcs = &comp_ctx.program.program().functions;
        for (rank, &(id, steps, calls)) in ranked.iter().take(20).enumerate() {
          #[allow(clippy::cast_precision_loss)]
          let pct = if total_steps > 0 {
            (steps as f64) * 100.0 / (total_steps as f64)
          } else {
            0.0
          };
          eprintln!(
            "  #{:02} {:>5.1}% steps={:>11} calls={:>9} fn={}",
            rank + 1,
            pct,
            steps,
            calls,
            funcs[id].name,
          );
        }
      }
    }
    drop(demand_rec);
    release_host_memory();

    if comp_ctx.verify_fast_demand {
      let eager_rec = execute_hints_with_budget(
        &eager_hints,
        comp_ctx.args.to_vec(),
        comp_ctx.budget_bytes,
      )
      .map_err(|err| {
        format!(
          "shard {}: --verify-fast-demand eager pass failed: {err}",
          comp_ctx.shard_id
        )
      })?;
      if !eager_rec.output.is_empty() {
        return Err(format!(
          "shard {}: --verify-fast-demand eager pass returned non-empty output",
          comp_ctx.shard_id
        ));
      }
      let eager_extracted = locator.extract_needed_assumed(
        comp_ctx.program.field(),
        env,
        &pre.roles,
        owned,
        &eager_rec,
      );
      drop(eager_rec);
      release_host_memory();
      crate::lazy_assumed::verify_demand_parity(
        &fast_extracted,
        &eager_extracted,
      )
      .map_err(|err| format!("shard {}: {err}", comp_ctx.shard_id))?;
    }
    (fast_extracted, demand_exec_ms)
  } else {
    let t_demand = Instant::now();
    let eager_res = execute_hints_with_budget(
      &eager_hints,
      comp_ctx.args.to_vec(),
      comp_ctx.budget_bytes,
    );
    let demand_exec_ms = t_demand.elapsed().as_secs_f64() * 1_000.0;
    let eager_rec = match eager_res {
      Ok(rec) if rec.output.is_empty() => rec,
      Ok(rec) => {
        drop(rec);
        drop(eager_hints);
        release_host_memory();
        return Ok((
          CompiledExecResult {
            outcome: Err(
              "compiled verifier returned non-empty output (demand pass)"
                .to_owned(),
            ),
            demand_exec_ms,
            lean_exec_ms: 0.0,
            exec_ms: demand_exec_ms,
            ch2_constants: eager_obs.len(),
          },
          Vec::new(),
        ));
      },
      Err(err) => {
        drop(eager_hints);
        release_host_memory();
        return Ok((
          CompiledExecResult {
            outcome: Err(err),
            demand_exec_ms,
            lean_exec_ms: 0.0,
            exec_ms: demand_exec_ms,
            ch2_constants: eager_obs.len(),
          },
          Vec::new(),
        ));
      },
    };
    let eager_extracted = locator.extract_needed_assumed(
      comp_ctx.program.field(),
      env,
      &pre.roles,
      owned,
      &eager_rec,
    );
    drop(eager_rec);
    (eager_extracted, demand_exec_ms)
  };
  drop(eager_hints);
  release_host_memory();

  let (lean_consts, lean_blobs) = if uses_params {
    let (c, b) =
      crate::lazy_assumed::expand_params_filter(env, extracted.needed);
    (c, Some(b))
  } else {
    (extracted.needed, None)
  };
  let lazy_assumed_addrs = if collect_lazy_cache {
    let mut list: Vec<[u8; 32]> = lean_consts.iter().copied().collect();
    list.sort_unstable();
    list
  } else {
    Vec::new()
  };

  let mut comp_run = run_compiled_exec(
    comp_ctx,
    Some(Arc::new(lean_consts)),
    lean_blobs.as_ref(),
    collect_fn_rows,
  )?;
  comp_run.demand_exec_ms = demand_exec_ms;
  comp_run.exec_ms = demand_exec_ms + comp_run.lean_exec_ms;
  if let Err(err) = comp_run.outcome {
    comp_run.outcome =
      Err(format!("self-contained ch8 lean pass failed: {err}"));
  }
  Ok((comp_run, lazy_assumed_addrs))
}

#[allow(clippy::too_many_arguments)]
fn execute_shard(
  env: &Environment,
  pre: &PrecomputedEnv,
  names: &NameIndex,
  task: &ShardTask,
  lazy_assumed: bool,
  fast_demand: bool,
  verify_fast_demand: bool,
  continue_on_error: bool,
  collect_fn_rows: bool,
  collect_lazy_cache: bool,
  compiled_prog: &CheckedProgram<NativeField<Val>>,
  compiled_backend: &Backend<'_, '_, NativeField<Val>>,
  compiled_advice: Option<&PreparedAdviceProgram<NativeField<Val>>>,
  compiled_locator: Option<&crate::lazy_assumed::FinalTrieLocator>,
  hand_prog: &CheckedProgram<NativeField<Val>>,
  hand_backend: &Backend<'_, '_, NativeField<Val>>,
) -> Result<ShardExecStatus, String> {
  let owned = owned_for_task(env, task)?;
  if owned.is_empty() {
    return Ok(ShardExecStatus::SkippedEmpty);
  }
  let hand_form = crate::request::model_form(hand_prog);
  let claim_witness =
    match build_shard_witness(pre, env.env(), env.inert(), &owned, hand_form) {
      Ok(w) => w,
      Err(WitnessError::EmptyOwned) => {
        return Ok(ShardExecStatus::SkippedEmpty);
      },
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
  let claim_digest_bytes = *claim_witness.digest.as_bytes();
  let claim_digest = claim_witness.digest.hex();
  drop(claim_witness);

  let hand_info_obs = Arc::new(ixvm::InfoKeyObserver::new());
  let hand_hints = ixvm::prepare_advice_with_shared_and_lazy(
    hand_prog,
    &advice,
    None,
    None,
    Some(Arc::clone(&hand_info_obs)),
  )
  .map_err(|e| {
    format!("shard {}: hand-written hint prep failed: {e}", task.shard_id)
  })?;
  let t1 = Instant::now();
  let hand_res = hand_hints.execute(IXVM_ENTRY, args.clone());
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
  release_host_memory();
  let handwritten_ch2_constants = hand_info_obs.len();
  if !continue_on_error && let Err(err) = &hand_ok {
    return Err(format!(
      "shard {}: hand-written exec failed: {err}",
      task.shard_id
    ));
  }

  let compiled_witness = build_shard_witness(
    pre,
    env.env(),
    env.inert(),
    &owned,
    crate::request::model_form(compiled_prog),
  )
  .map_err(|e| format!("shard {}: witness error: {e}", task.shard_id))?;
  let compiled_witness_advice = witness_advice(field, &compiled_witness)
    .map_err(|e| format!("shard {}: advice error: {e}", task.shard_id))?;
  drop(compiled_witness);
  let comp_ctx = CompiledCtx {
    shard_id: task.shard_id,
    program: compiled_prog,
    backend: compiled_backend,
    shared_advice: compiled_advice,
    locator: compiled_locator,
    fast_demand,
    verify_fast_demand,
    budget_bytes: None,
    advice: &compiled_witness_advice,
    args: &args,
  };
  let (comp_run, lazy_assumed_addrs) = run_compiled_shard(
    env.env(),
    pre,
    &owned,
    lazy_assumed,
    collect_fn_rows,
    collect_lazy_cache,
    &comp_ctx,
  )?;

  let CompiledExecResult {
    outcome: comp_ok,
    demand_exec_ms: compiled_demand_exec_ms,
    lean_exec_ms: compiled_lean_exec_ms,
    exec_ms: compiled_exec_ms,
    ch2_constants: compiled_ch2_constants,
  } = comp_run;
  if !continue_on_error && let Err(err) = &comp_ok {
    return Err(format!(
      "shard {}: compiled exec failed: {err}",
      task.shard_id
    ));
  }

  let decl_sample = names.sample_decl_names(task.blocks.as_deref(), &owned, 4);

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
      claim_digest_bytes,
      compiled_fft,
      handwritten_fft,
      compiled_demand_exec_ms,
      compiled_lean_exec_ms,
      compiled_exec_ms,
      handwritten_exec_ms,
      compiled_queries,
      handwritten_queries,
      compiled_instructions,
      handwritten_instructions,
      compiled_ch2_constants,
      handwritten_ch2_constants,
      compiled_fn_rows,
      lazy_assumed_addrs,
      decl_sample,
    }))),
    (comp_res, hand_res) => {
      Ok(ShardExecStatus::Failed(Box::new(ShardFailRow {
        shard_id: task.shard_id,
        owned_constants: owned.len(),
        claim_digest,
        compiled_error: comp_res.err(),
        handwritten_error: hand_res.err(),
      })))
    },
  }
}

#[allow(clippy::too_many_arguments)]
fn execute_drill_block(
  env: &Environment,
  pre: &PrecomputedEnv,
  names: &NameIndex,
  shard_id: u32,
  block: &Address,
  lazy_assumed: bool,
  fast_demand: bool,
  verify_fast_demand: bool,
  drill_block_budget_bytes: Option<usize>,
  compiled_prog: &CheckedProgram<NativeField<Val>>,
  compiled_backend: &Backend<'_, '_, NativeField<Val>>,
  compiled_advice: Option<&PreparedAdviceProgram<NativeField<Val>>>,
  compiled_locator: Option<&crate::lazy_assumed::FinalTrieLocator>,
  hand_prog: &CheckedProgram<NativeField<Val>>,
  hand_backend: &Backend<'_, '_, NativeField<Val>>,
) -> Result<DrillBlockStatus, String> {
  let owned = env.owned(std::slice::from_ref(block))?;
  if owned.is_empty() {
    return Ok(DrillBlockStatus::SkippedEmpty);
  }
  let hand_form = crate::request::model_form(hand_prog);
  let claim_witness =
    match build_shard_witness(pre, env.env(), env.inert(), &owned, hand_form) {
      Ok(w) => w,
      Err(WitnessError::EmptyOwned) => {
        return Ok(DrillBlockStatus::SkippedEmpty);
      },
      Err(err) => {
        return Err(format!(
          "drill shard {shard_id} block {}: witness error: {err}",
          block.hex()
        ));
      },
    };
  let raw = *block.as_bytes();
  let block_hex = block.hex();
  let kind = describe_const_kind(env.env(), &raw);
  let label = names.label(&raw).unwrap_or_else(|| short_addr_hex(&raw));
  let is_modeled = env
    .env()
    .models
    .payloads
    .get(block)
    .is_some_and(|v| ixon::model_advice::carries_model(v));
  eprintln!(
    "[fft-compare] [drill s{shard_id}] START {label} ({}, {kind}, modeled={is_modeled}, owned={})",
    short_hex(&block_hex),
    owned.len()
  );

  let field = compiled_prog.field();
  let advice = witness_advice(field, &claim_witness)?;
  let raw_args = claim_witness.digest_words();
  let args = field.decode(&raw_args)?;
  drop(claim_witness);

  let hand_obs = Arc::new(ixvm::InfoKeyObserver::new());
  let hand_hints = ixvm::prepare_advice_with_shared_and_lazy(
    hand_prog,
    &advice,
    None,
    None,
    Some(Arc::clone(&hand_obs)),
  )?;
  let t1 = Instant::now();
  let hand_res = execute_hints_with_budget(
    &hand_hints,
    args.clone(),
    drill_block_budget_bytes,
  );
  let handwritten_exec_ms = t1.elapsed().as_secs_f64() * 1_000.0;
  let hand_ok = match hand_res {
    Ok(rec) if !rec.output.is_empty() => {
      Err("hand-written verifier returned non-empty output".to_owned())
    },
    Ok(rec) => {
      let stats = hand_backend.execution_statistics(&rec);
      let fft = FftSummary::from_execution_statistics(&stats);
      drop(rec);
      Ok(fft)
    },
    Err(err) => Err(err),
  };
  drop(hand_hints);
  release_host_memory();
  let handwritten_ch2_constants = hand_obs.len();
  eprintln!(
    "[fft-compare] [drill s{shard_id}] HAND {label}: {} ({handwritten_exec_ms:.1}ms, ch2={handwritten_ch2_constants})",
    if hand_ok.is_ok() { "ok" } else { "err" }
  );

  let compiled_witness = build_shard_witness(
    pre,
    env.env(),
    env.inert(),
    &owned,
    crate::request::model_form(compiled_prog),
  )
  .map_err(|e| {
    format!("drill shard {shard_id} block {}: witness error: {e}", block.hex())
  })?;
  let compiled_witness_advice = witness_advice(field, &compiled_witness)?;
  drop(compiled_witness);
  let comp_ctx = CompiledCtx {
    shard_id,
    program: compiled_prog,
    backend: compiled_backend,
    shared_advice: compiled_advice,
    locator: compiled_locator,
    fast_demand,
    verify_fast_demand,
    budget_bytes: drill_block_budget_bytes,
    advice: &compiled_witness_advice,
    args: &args,
  };
  let (comp_run, _) = run_compiled_shard(
    env.env(),
    pre,
    &owned,
    lazy_assumed,
    false,
    false,
    &comp_ctx,
  )?;
  let CompiledExecResult {
    outcome: comp_ok,
    demand_exec_ms: compiled_demand_exec_ms,
    lean_exec_ms: compiled_lean_exec_ms,
    exec_ms: compiled_exec_ms,
    ch2_constants: compiled_ch2_constants,
  } = comp_run;

  match (comp_ok, hand_ok) {
    (Ok((mut compiled_fft, _, _, _)), Ok(mut handwritten_fft)) => {
      compact_fft_summary(&mut compiled_fft, 5);
      compact_fft_summary(&mut handwritten_fft, 5);
      let mem_str = process_memory_gib()
        .map_or_else(String::new, |(rss, hwm)| {
          format!(" rss={rss:.1}G/{hwm:.1}G")
        });
      eprintln!(
        "[fft-compare] [drill s{shard_id}] DONE {label}: comp={compiled_exec_ms:.1}ms (dem={compiled_demand_exec_ms:.1}ms+lean={compiled_lean_exec_ms:.1}ms) hw={handwritten_exec_ms:.1}ms ch2={compiled_ch2_constants}/{handwritten_ch2_constants}{mem_str}"
      );
      Ok(DrillBlockStatus::Executed(Box::new(DrillBlockRow {
        block_hex,
        label,
        kind,
        is_modeled,
        owned_constants: owned.len(),
        compiled_fft,
        handwritten_fft,
        compiled_demand_exec_ms,
        compiled_lean_exec_ms,
        compiled_exec_ms,
        handwritten_exec_ms,
        compiled_ch2_constants,
        handwritten_ch2_constants,
      })))
    },
    (comp_res, hand_res) => {
      let compiled_error = comp_res.err();
      let handwritten_error = hand_res.err();
      eprintln!(
        "[fft-compare] [drill s{shard_id}] FAIL {label} ({}, {kind}, modeled={is_modeled}, owned={}): compiled={} handwritten={}",
        short_hex(&block_hex),
        owned.len(),
        compiled_error.as_deref().unwrap_or("ok"),
        handwritten_error.as_deref().unwrap_or("ok"),
      );
      Ok(DrillBlockStatus::Failed(Box::new(DrillBlockFail {
        block_hex,
        label,
        kind,
        is_modeled,
        owned_constants: owned.len(),
        compiled_error,
        handwritten_error,
      })))
    },
  }
}

#[allow(clippy::too_many_arguments)]
fn run_drill_shard(
  env: &Environment,
  pre: &PrecomputedEnv,
  names: &NameIndex,
  shard_id: u32,
  blocks: &[Address],
  lazy_assumed: bool,
  fast_demand: bool,
  verify_fast_demand: bool,
  drill_block_budget_bytes: Option<usize>,
  compiled_prog: &CheckedProgram<NativeField<Val>>,
  compiled_backend: &Backend<'_, '_, NativeField<Val>>,
  compiled_advice: Option<&PreparedAdviceProgram<NativeField<Val>>>,
  compiled_locator: Option<&crate::lazy_assumed::FinalTrieLocator>,
  hand_prog: &CheckedProgram<NativeField<Val>>,
  hand_backend: &Backend<'_, '_, NativeField<Val>>,
) -> Result<ShardDrillReport, String> {
  let total_blocks = blocks.len();
  let t0 = Instant::now();
  let done_count = AtomicUsize::new(0);
  let cap_note = drill_block_budget_bytes
    .map_or_else(String::new, |b| format!(", block_rss_cap={:.1}G", gib(b)));
  eprintln!(
    "[fft-compare] drilling shard {shard_id}: {total_blocks} block(s) (lazy_assumed={lazy_assumed}, fast_demand={fast_demand}{cap_note})..."
  );
  let run_one = |block: &Address| {
    let res = execute_drill_block(
      env,
      pre,
      names,
      shard_id,
      block,
      lazy_assumed,
      fast_demand,
      verify_fast_demand,
      drill_block_budget_bytes,
      compiled_prog,
      compiled_backend,
      compiled_advice,
      compiled_locator,
      hand_prog,
      hand_backend,
    );
    let done = done_count.fetch_add(1, Ordering::Relaxed) + 1;
    if done.is_multiple_of(50) || done == total_blocks {
      eprintln!(
        "[fft-compare] [drill s{shard_id}] {done}/{total_blocks} blocks ({:.1}s)",
        t0.elapsed().as_secs_f64()
      );
    }
    res
  };
  let statuses: Vec<DrillBlockStatus> = if rayon::current_num_threads() <= 1 {
    blocks.iter().map(run_one).collect::<Result<Vec<_>, String>>()?
  } else {
    blocks.par_iter().map(run_one).collect::<Result<Vec<_>, String>>()?
  };

  let mut skipped_empty = 0usize;
  let mut passed = Vec::new();
  let mut failed = Vec::new();
  for status in statuses {
    match status {
      DrillBlockStatus::SkippedEmpty => skipped_empty += 1,
      DrillBlockStatus::Executed(row) => passed.push(*row),
      DrillBlockStatus::Failed(fail) => failed.push(*fail),
    }
  }
  Ok(ShardDrillReport {
    shard_id,
    total_blocks,
    skipped_empty,
    wall_seconds: t0.elapsed().as_secs_f64(),
    blocks: passed,
    failed,
  })
}

fn texray_enabled() -> bool {
  std::env::var_os("IX_TEXRAY").is_some_and(|v| v == "1")
    || std::env::var_os("IX_TEXRAY_JSON").is_some_and(|v| !v.is_empty())
}

#[allow(clippy::too_many_arguments)]
fn prove_side(
  label: &str,
  shard_id: u32,
  program: &CheckedProgram<NativeField<Val>>,
  backend: &Backend<'_, '_, NativeField<Val>>,
  shared_advice: Option<&PreparedAdviceProgram<NativeField<Val>>>,
  needed_assumed: Option<Arc<HashSet<[u8; 32]>>>,
  needed_blobs: Option<&HashSet<[u8; 32]>>,
  demand_exec_ms: f64,
  advice: &aiur::library::advice::Advice<NativeField<Val>>,
  args: &[Val],
  options: &Options,
) -> Result<ProveSideSample, String> {
  let hints = ixvm::prepare_advice_with_shared_and_params(
    program,
    advice,
    shared_advice,
    needed_assumed,
    needed_blobs,
    None,
  )?;
  let t0 = Instant::now();
  let record = hints
    .execute(IXVM_ENTRY, args.to_vec())
    .map_err(|e| format!("shard {shard_id} ({label}): exec failed: {e}"))?;
  let lean_exec_ms = t0.elapsed().as_secs_f64() * 1_000.0;
  let exec_ms = demand_exec_ms + lean_exec_ms;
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
  let layout =
    batch.layout.as_ref().ok_or("proving plan has no incremental layout")?;
  let stats = backend.execution_statistics(&record);
  let fft = FftSummary::from_layout(&stats, layout);
  let gpu_trace = GpuTraceSummary::from_population(&batch.population);
  let prove = || {
    backend.prove_incremental_timed(
      &record,
      IXVM_ENTRY,
      args,
      &[],
      layout,
      batch.retention(),
      batch.pipelined,
    )
  };
  let run = if texray_enabled() {
    crate::init_tracing(true);
    tracing_texray::examine(tracing::info_span!("aiur/prove", label, shard_id))
      .in_scope(prove)?
  } else {
    prove()?
  };
  drop(record);
  release_host_memory();
  #[cfg(feature = "cuda")]
  multi_stark::cuda::release_device_memory();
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
  let trace_ms = run.trace_seconds * 1_000.0;
  let inline_verify_ms = run.verify_seconds * 1_000.0;
  let prove_ms = (run.proving_seconds - run.verify_seconds).max(0.0) * 1_000.0;
  let stall_ms = run.population.stall_seconds * 1_000.0;
  eprintln!(
    "[fft-compare] shard {shard_id} ({label}): {} trace shard(s), \
     trace {trace_ms:.1} ms, prove {prove_ms:.1} ms (stall {stall_ms:.1} ms, \
     inline_verify {inline_verify_ms:.1} ms), verify {verify_ms:.2} ms, \
     gpu_trace: {}",
    run.proof.proofs.len(),
    gpu_trace.short_label(),
  );
  if gpu_trace.gpu_circuits() > 0 && !gpu_trace.cpu_fallback_circuits.is_empty()
  {
    let top_cpu: Vec<String> = gpu_trace
      .cpu_fallback_circuits
      .iter()
      .take(5)
      .map(|(name, cells, reason)| {
        format!("{name} ({:.2} M-cells: {reason})", mega(u128::from(*cells)))
      })
      .collect();
    eprintln!(
      "[fft-compare] shard {shard_id} ({label}) CPU-fallback circuits ({} of {} active): {}",
      gpu_trace.cpu_circuits,
      gpu_trace.active_circuits,
      top_cpu.join("; "),
    );
  }
  Ok(ProveSideSample {
    fft,
    demand_exec_ms,
    lean_exec_ms,
    exec_ms,
    trace_ms,
    prove_ms,
    stall_ms,
    verify_ms,
    proof_bytes: raw_proof.len(),
    trace_shards: run.proof.proofs.len(),
    gpu_trace,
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
fn gib(bytes: usize) -> f64 {
  bytes as f64 / f64::from(1u32 << 30)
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

fn write_vk_audit_md(md: &mut String, label: &str, audit: &VkSideAudit) {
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

fn signed_delta(comp: u128, hand: u128) -> i128 {
  let c = i128::try_from(comp).unwrap_or(i128::MAX);
  let h = i128::try_from(hand).unwrap_or(i128::MAX);
  c.saturating_sub(h)
}

#[allow(clippy::cast_precision_loss)]
fn format_signed_mega(delta: i128) -> String {
  format!("{:+.2}", delta as f64 / 1e6)
}

#[allow(clippy::cast_precision_loss)]
fn format_signed_giga(delta: i128) -> String {
  format!("{:+.3}", delta as f64 / 1e9)
}

fn format_top_circuits_inline(summary: &FftSummary, k: usize) -> String {
  let top = summary.top_circuits(k);
  if top.is_empty() {
    return "-".to_owned();
  }
  top
    .iter()
    .map(|c| {
      format!(
        "`{}` ({:.1}M, {:.0}%)",
        escape_md(&c.name),
        mega(c.total_fft_butterflies),
        pct(c.total_fft_ops, summary.total_fft_ops),
      )
    })
    .collect::<Vec<_>>()
    .join(", ")
}

fn circuit_brief_json(c: &CircuitFftCost, total_ops: u128) -> Value {
  json!({
    "name": c.name,
    "raw_rows": c.raw_rows,
    "padded_rows": c.padded_rows,
    "fft_butterflies": c.total_fft_butterflies,
    "share_pct": pct(c.total_fft_ops, total_ops),
  })
}

fn outlier_shard_json(r: &ShardExecRow) -> Value {
  let comp_b = r.compiled_fft.total_fft_butterflies;
  let hand_b = r.handwritten_fft.total_fft_butterflies;
  json!({
    "shard_id": r.shard_id,
    "owned_constants": r.owned_constants,
    "claim_digest": r.claim_digest,
    "ratio": ratio_u128(comp_b, hand_b),
    "delta_fft_butterflies": signed_delta(comp_b, hand_b),
    "compiled_fft_butterflies": comp_b,
    "handwritten_fft_butterflies": hand_b,
    "compiled_ch2_constants": r.compiled_ch2_constants,
    "handwritten_ch2_constants": r.handwritten_ch2_constants,
    "decl_sample": r.decl_sample,
    "top_compiled_circuits": r.compiled_fft
      .top_circuits(5)
      .iter()
      .map(|c| circuit_brief_json(c, r.compiled_fft.total_fft_ops))
      .collect::<Vec<_>>(),
    "top_handwritten_circuits": r.handwritten_fft
      .top_circuits(5)
      .iter()
      .map(|c| circuit_brief_json(c, r.handwritten_fft.total_fft_ops))
      .collect::<Vec<_>>(),
  })
}

fn drill_block_json(b: &DrillBlockRow) -> Value {
  let comp_b = b.compiled_fft.total_fft_butterflies;
  let hand_b = b.handwritten_fft.total_fft_butterflies;
  json!({
    "block": b.block_hex,
    "label": b.label,
    "kind": b.kind,
    "is_modeled": b.is_modeled,
    "owned_constants": b.owned_constants,
    "ratio": ratio_u128(comp_b, hand_b),
    "delta_fft_butterflies": signed_delta(comp_b, hand_b),
    "compiled_fft_butterflies": comp_b,
    "handwritten_fft_butterflies": hand_b,
    "compiled_demand_exec_ms": b.compiled_demand_exec_ms,
    "compiled_lean_exec_ms": b.compiled_lean_exec_ms,
    "compiled_exec_ms": b.compiled_exec_ms,
    "handwritten_exec_ms": b.handwritten_exec_ms,
    "compiled_ch2_constants": b.compiled_ch2_constants,
    "handwritten_ch2_constants": b.handwritten_ch2_constants,
    "top_compiled_circuits": b.compiled_fft
      .top_circuits(3)
      .iter()
      .map(|c| circuit_brief_json(c, b.compiled_fft.total_fft_ops))
      .collect::<Vec<_>>(),
    "top_handwritten_circuits": b.handwritten_fft
      .top_circuits(3)
      .iter()
      .map(|c| circuit_brief_json(c, b.handwritten_fft.total_fft_ops))
      .collect::<Vec<_>>(),
  })
}

fn models_meta_json(m: &ModelsMeta) -> Value {
  json!({
    "path": m.path,
    "bytes": m.bytes,
    "blake3": m.blake3,
    "records": m.records,
    "hints": m.hints,
    "blobs": m.blobs,
    "payloads": m.payloads,
  })
}

fn shard_row_json(r: &ShardExecRow) -> Value {
  let comp_b = r.compiled_fft.total_fft_butterflies;
  let hand_b = r.handwritten_fft.total_fft_butterflies;
  let mut map = serde_json::Map::new();
  map.insert("shard_id".into(), json!(r.shard_id));
  map.insert("owned_constants".into(), json!(r.owned_constants));
  map.insert("claim_digest".into(), json!(r.claim_digest));
  map.insert("decl_sample".into(), json!(r.decl_sample));
  map.insert("compiled_fft_butterflies".into(), json!(comp_b));
  map.insert("handwritten_fft_butterflies".into(), json!(hand_b));
  map.insert(
    "delta_fft_butterflies".into(),
    json!(signed_delta(comp_b, hand_b)),
  );
  map.insert("ratio".into(), json!(ratio_u128(comp_b, hand_b)));
  map.insert(
    "compiled_full_domain_butterflies".into(),
    json!(r.compiled_fft.full_domain_butterflies),
  );
  map.insert(
    "handwritten_full_domain_butterflies".into(),
    json!(r.handwritten_fft.full_domain_butterflies),
  );
  map.insert("compiled_lde_cells".into(), json!(r.compiled_fft.lde_cells));
  map
    .insert("handwritten_lde_cells".into(), json!(r.handwritten_fft.lde_cells));
  map
    .insert("compiled_stage1_words".into(), json!(r.compiled_fft.stage1_words));
  map.insert(
    "handwritten_stage1_words".into(),
    json!(r.handwritten_fft.stage1_words),
  );
  map
    .insert("compiled_demand_exec_ms".into(), json!(r.compiled_demand_exec_ms));
  map.insert("compiled_lean_exec_ms".into(), json!(r.compiled_lean_exec_ms));
  map.insert("compiled_exec_ms".into(), json!(r.compiled_exec_ms));
  map.insert("handwritten_exec_ms".into(), json!(r.handwritten_exec_ms));
  map.insert("compiled_ch2_constants".into(), json!(r.compiled_ch2_constants));
  map.insert(
    "handwritten_ch2_constants".into(),
    json!(r.handwritten_ch2_constants),
  );
  map.insert("compiled_queries".into(), json!(r.compiled_queries));
  map.insert("handwritten_queries".into(), json!(r.handwritten_queries));
  map.insert("compiled_instructions".into(), json!(r.compiled_instructions));
  map.insert(
    "handwritten_instructions".into(),
    json!(r.handwritten_instructions),
  );
  Value::Object(map)
}

fn failed_shard_json(f: &ShardFailRow) -> Value {
  json!({
    "shard_id": f.shard_id,
    "owned_constants": f.owned_constants,
    "claim_digest": f.claim_digest,
    "compiled_error": f.compiled_error,
    "handwritten_error": f.handwritten_error,
  })
}

fn drill_fail_json(f: &DrillBlockFail) -> Value {
  json!({
    "block": f.block_hex,
    "label": f.label,
    "kind": f.kind,
    "is_modeled": f.is_modeled,
    "owned_constants": f.owned_constants,
    "compiled_error": f.compiled_error,
    "handwritten_error": f.handwritten_error,
  })
}

fn drill_report_json(rep: &ShardDrillReport, drill_top: usize) -> Value {
  let mut by_d: Vec<usize> = (0..rep.blocks.len()).collect();
  by_d.sort_by(|&a, &b| {
    let da = signed_delta(
      rep.blocks[a].compiled_fft.total_fft_butterflies,
      rep.blocks[a].handwritten_fft.total_fft_butterflies,
    );
    let db = signed_delta(
      rep.blocks[b].compiled_fft.total_fft_butterflies,
      rep.blocks[b].handwritten_fft.total_fft_butterflies,
    );
    db.cmp(&da).then_with(|| rep.blocks[a].label.cmp(&rep.blocks[b].label))
  });
  let mut by_r: Vec<usize> = (0..rep.blocks.len()).collect();
  by_r.sort_by(|&a, &b| {
    let ra = ratio_u128(
      rep.blocks[a].compiled_fft.total_fft_butterflies,
      rep.blocks[a].handwritten_fft.total_fft_butterflies,
    );
    let rb = ratio_u128(
      rep.blocks[b].compiled_fft.total_fft_butterflies,
      rep.blocks[b].handwritten_fft.total_fft_butterflies,
    );
    rb.total_cmp(&ra)
      .then_with(|| {
        rep.blocks[b]
          .compiled_fft
          .total_fft_butterflies
          .cmp(&rep.blocks[a].compiled_fft.total_fft_butterflies)
      })
      .then_with(|| rep.blocks[a].label.cmp(&rep.blocks[b].label))
  });
  let failed_blocks: Vec<Value> =
    rep.failed.iter().map(drill_fail_json).collect();
  let top_by_delta: Vec<Value> = by_d
    .iter()
    .take(drill_top)
    .map(|&i| drill_block_json(&rep.blocks[i]))
    .collect();
  let top_by_ratio: Vec<Value> = by_r
    .iter()
    .take(drill_top)
    .map(|&i| drill_block_json(&rep.blocks[i]))
    .collect();
  json!({
    "shard_id": rep.shard_id,
    "total_blocks": rep.total_blocks,
    "passed_blocks": rep.blocks.len(),
    "failed_blocks_count": rep.failed.len(),
    "skipped_empty": rep.skipped_empty,
    "wall_seconds": rep.wall_seconds,
    "failed_blocks": failed_blocks,
    "top_by_delta": top_by_delta,
    "top_by_ratio": top_by_ratio,
  })
}

fn prove_side_json(side: &ProveSideSample, top: usize) -> Value {
  let top_cpu_fallback: Vec<Value> = side
    .gpu_trace
    .cpu_fallback_circuits
    .iter()
    .take(top)
    .map(|(circuit, stage1_cells, reason)| {
      json!({
        "circuit": circuit,
        "stage1_cells": stage1_cells,
        "reason": reason,
      })
    })
    .collect();
  json!({
    "trace_shards": side.trace_shards,
    "demand_exec_ms": side.demand_exec_ms,
    "lean_exec_ms": side.lean_exec_ms,
    "exec_ms": side.exec_ms,
    "trace_ms": side.trace_ms,
    "prove_ms": side.prove_ms,
    "stall_ms": side.stall_ms,
    "verify_ms": side.verify_ms,
    "proof_bytes": side.proof_bytes,
    "ms_per_gbfly": ms_per_gbfly(side.prove_ms, side.fft.total_fft_butterflies),
    "gpu_trace": {
      "active_circuits": side.gpu_trace.active_circuits,
      "cpu_circuits": side.gpu_trace.cpu_circuits,
      "gpu_interpreter_circuits": side.gpu_trace.gpu_interpreter_circuits,
      "gpu_codegen_circuits": side.gpu_trace.gpu_codegen_circuits,
      "cpu_stage1_cells": side.gpu_trace.cpu_stage1_cells,
      "gpu_interpreter_stage1_cells": side.gpu_trace.gpu_interpreter_stage1_cells,
      "gpu_codegen_stage1_cells": side.gpu_trace.gpu_codegen_stage1_cells,
      "gpu_stage1_cells_pct": side.gpu_trace.gpu_stage1_cells_pct(),
      "top_cpu_fallback_circuits": top_cpu_fallback,
    },
    "fft": side.fft.to_json_top(top),
  })
}

fn calibration_report_json(cal: &CalibrationReport, top: usize) -> Value {
  let samples: Vec<Value> = cal
    .samples
    .iter()
    .map(|s| {
      json!({
        "shard_id": s.shard_id,
        "owned_constants": s.owned_constants,
        "claim_digest": s.claim_digest,
        "compiled": prove_side_json(&s.compiled, top),
        "handwritten": prove_side_json(&s.handwritten, top),
      })
    })
    .collect();
  let projected_prove_ratio = if cal.handwritten_projected_seconds > 0.0 {
    cal.compiled_projected_seconds / cal.handwritten_projected_seconds
  } else {
    0.0
  };
  json!({
    "device": cal.device,
    "conjectured_security_bits": cal.security_bits,
    "compiled_ms_per_gbfly": cal.compiled_ms_per_gbfly,
    "handwritten_ms_per_gbfly": cal.handwritten_ms_per_gbfly,
    "compiled_projected_seconds": cal.compiled_projected_seconds,
    "handwritten_projected_seconds": cal.handwritten_projected_seconds,
    "projected_prove_ratio": projected_prove_ratio,
    "samples": samples,
  })
}

fn aggregate_ratios_json(
  comp_agg: &FftSummary,
  hand_agg: &FftSummary,
) -> Value {
  json!({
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
    "fri_lde_cells": ratio_u128(comp_agg.fri_lde_cells, hand_agg.fri_lde_cells),
    "stage1_words": ratio_u128(comp_agg.stage1_words, hand_agg.stage1_words),
    "stage2_words": ratio_u128(comp_agg.stage2_words, hand_agg.stage2_words),
    "quotient_words": ratio_u128(
      comp_agg.quotient_words,
      hand_agg.quotient_words
    ),
    "raw_rows": ratio_u128(comp_agg.raw_rows, hand_agg.raw_rows),
    "padded_rows": ratio_u128(comp_agg.padded_rows, hand_agg.padded_rows),
  })
}

fn aggregate_interpreter_json(rows: &[ShardExecRow]) -> Value {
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
  let comp_ch2: u64 = rows
    .iter()
    .map(|r| u64::try_from(r.compiled_ch2_constants).unwrap_or(u64::MAX))
    .fold(0u64, u64::saturating_add);
  let hand_ch2: u64 = rows
    .iter()
    .map(|r| u64::try_from(r.handwritten_ch2_constants).unwrap_or(u64::MAX))
    .fold(0u64, u64::saturating_add);
  let comp_demand_exec_ms_sum: f64 =
    rows.iter().map(|r| r.compiled_demand_exec_ms).sum();
  let comp_lean_exec_ms_sum: f64 =
    rows.iter().map(|r| r.compiled_lean_exec_ms).sum();
  let comp_exec_ms_sum: f64 = rows.iter().map(|r| r.compiled_exec_ms).sum();
  let hand_exec_ms_sum: f64 = rows.iter().map(|r| r.handwritten_exec_ms).sum();
  json!({
    "compiled_ch2_constants": comp_ch2,
    "handwritten_ch2_constants": hand_ch2,
    "compiled_queries": comp_queries,
    "handwritten_queries": hand_queries,
    "compiled_instructions": comp_insns,
    "handwritten_instructions": hand_insns,
    "compiled_demand_exec_ms_sum": comp_demand_exec_ms_sum,
    "compiled_lean_exec_ms_sum": comp_lean_exec_ms_sum,
    "compiled_exec_ms_sum": comp_exec_ms_sum,
    "handwritten_exec_ms_sum": hand_exec_ms_sum,
  })
}

fn rank_indices_by_ratio(rows: &[ShardExecRow]) -> Vec<usize> {
  let mut idxs: Vec<usize> = (0..rows.len()).collect();
  idxs.sort_by(|&a, &b| {
    let ra = ratio_u128(
      rows[a].compiled_fft.total_fft_butterflies,
      rows[a].handwritten_fft.total_fft_butterflies,
    );
    let rb = ratio_u128(
      rows[b].compiled_fft.total_fft_butterflies,
      rows[b].handwritten_fft.total_fft_butterflies,
    );
    rb.total_cmp(&ra)
      .then_with(|| {
        rows[b]
          .compiled_fft
          .total_fft_butterflies
          .cmp(&rows[a].compiled_fft.total_fft_butterflies)
      })
      .then_with(|| rows[a].shard_id.cmp(&rows[b].shard_id))
  });
  idxs
}

fn rank_indices_by_delta(rows: &[ShardExecRow]) -> Vec<usize> {
  let mut idxs: Vec<usize> = (0..rows.len()).collect();
  idxs.sort_by(|&a, &b| {
    let da = signed_delta(
      rows[a].compiled_fft.total_fft_butterflies,
      rows[a].handwritten_fft.total_fft_butterflies,
    );
    let db = signed_delta(
      rows[b].compiled_fft.total_fft_butterflies,
      rows[b].handwritten_fft.total_fft_butterflies,
    );
    db.cmp(&da).then_with(|| rows[a].shard_id.cmp(&rows[b].shard_id))
  });
  idxs
}

fn write_outlier_shards_md(
  md: &mut String,
  heading: &str,
  rows: &[ShardExecRow],
  ranked: &[usize],
  limit: usize,
) {
  let show = ranked.len().min(limit);
  if show == 0 {
    return;
  }
  let _ = writeln!(md, "\n### {heading}\n");
  let _ = writeln!(
    md,
    "| Shard | Owned | Ratio | Delta (M-bfly) | Comp (M) | Hand (M) | Ch2 (C/H) | Top Compiled Circuits | Top Hand-Written Circuits | Sample Declarations |"
  );
  let _ = writeln!(
    md,
    "| ---: | ---: | ---: | ---: | ---: | ---: | --- | --- | --- | --- |"
  );
  for &idx in &ranked[..show] {
    let r = &rows[idx];
    let comp_b = r.compiled_fft.total_fft_butterflies;
    let hand_b = r.handwritten_fft.total_fft_butterflies;
    let decls = if r.decl_sample.is_empty() {
      "-".to_owned()
    } else {
      escape_md(&r.decl_sample.join(", "))
    };
    let _ = writeln!(
      md,
      "| {} | {} | {:.2}x | {} | {:.2} | {:.2} | {}/{} | {} | {} | {} |",
      r.shard_id,
      r.owned_constants,
      ratio_u128(comp_b, hand_b),
      format_signed_mega(signed_delta(comp_b, hand_b)),
      mega(comp_b),
      mega(hand_b),
      r.compiled_ch2_constants,
      r.handwritten_ch2_constants,
      format_top_circuits_inline(&r.compiled_fft, 5),
      format_top_circuits_inline(&r.handwritten_fft, 5),
      decls,
    );
  }
}

fn write_drill_reports_md(
  md: &mut String,
  reports: &[ShardDrillReport],
  drill_top: usize,
) {
  if reports.is_empty() {
    return;
  }
  let _ = writeln!(
    md,
    "\n### 7. Single-Constant / Block Outlier Drill-Down (`--drill-shard`)\n"
  );
  for rep in reports {
    let _ = writeln!(
      md,
      "#### Shard {} ({} blocks: {} passed, {} failed, {} empty skipped, {:.2}s)\n",
      rep.shard_id,
      rep.total_blocks,
      rep.blocks.len(),
      rep.failed.len(),
      rep.skipped_empty,
      rep.wall_seconds,
    );
    if !rep.failed.is_empty() {
      let _ = writeln!(md, "**Failed Blocks ({}):**\n", rep.failed.len());
      let _ = writeln!(
        md,
        "| Declaration / Block | Address | Kind | Modeled | Owned | Compiled Error | Hand-written Error |"
      );
      let _ = writeln!(md, "| --- | --- | --- | --- | ---: | --- | --- |");
      for f in &rep.failed {
        let _ = writeln!(
          md,
          "| `{}` | `{}` | {} | {} | {} | {} | {} |",
          escape_md(&f.label),
          short_hex(&f.block_hex),
          f.kind,
          f.is_modeled,
          f.owned_constants,
          escape_md(f.compiled_error.as_deref().unwrap_or("ok")),
          escape_md(f.handwritten_error.as_deref().unwrap_or("ok")),
        );
      }
      let _ = writeln!(md);
    }
    if rep.blocks.is_empty() {
      continue;
    }
    let mut by_delta: Vec<usize> = (0..rep.blocks.len()).collect();
    by_delta.sort_by(|&a, &b| {
      let da = signed_delta(
        rep.blocks[a].compiled_fft.total_fft_butterflies,
        rep.blocks[a].handwritten_fft.total_fft_butterflies,
      );
      let db = signed_delta(
        rep.blocks[b].compiled_fft.total_fft_butterflies,
        rep.blocks[b].handwritten_fft.total_fft_butterflies,
      );
      db.cmp(&da).then_with(|| rep.blocks[a].label.cmp(&rep.blocks[b].label))
    });
    let mut by_ratio: Vec<usize> = (0..rep.blocks.len()).collect();
    by_ratio.sort_by(|&a, &b| {
      let ra = ratio_u128(
        rep.blocks[a].compiled_fft.total_fft_butterflies,
        rep.blocks[a].handwritten_fft.total_fft_butterflies,
      );
      let rb = ratio_u128(
        rep.blocks[b].compiled_fft.total_fft_butterflies,
        rep.blocks[b].handwritten_fft.total_fft_butterflies,
      );
      rb.total_cmp(&ra)
        .then_with(|| {
          rep.blocks[b]
            .compiled_fft
            .total_fft_butterflies
            .cmp(&rep.blocks[a].compiled_fft.total_fft_butterflies)
        })
        .then_with(|| rep.blocks[a].label.cmp(&rep.blocks[b].label))
    });
    for (title, order) in [
      ("Top Declarations by Worst FFT Delta (Comp - Hand)", &by_delta),
      ("Top Declarations by Worst Ratio (Comp / Hand)", &by_ratio),
    ] {
      let show = order.len().min(drill_top);
      let _ = writeln!(md, "**{title} (top {show}):**\n");
      let _ = writeln!(
        md,
        "| Declaration | Kind | Modeled | Ratio | Delta (M-bfly) | Comp (M) | Hand (M) | Ch2 (C/H) | Top Compiled Circuits | Top Hand-Written Circuits |"
      );
      let _ = writeln!(
        md,
        "| --- | --- | --- | ---: | ---: | ---: | ---: | --- | --- | --- |"
      );
      for &idx in &order[..show] {
        let b = &rep.blocks[idx];
        let comp_b = b.compiled_fft.total_fft_butterflies;
        let hand_b = b.handwritten_fft.total_fft_butterflies;
        let _ = writeln!(
          md,
          "| `{}` | {} | {} | {:.2}x | {} | {:.2} | {:.2} | {}/{} | {} | {} |",
          escape_md(&b.label),
          b.kind,
          b.is_modeled,
          ratio_u128(comp_b, hand_b),
          format_signed_mega(signed_delta(comp_b, hand_b)),
          mega(comp_b),
          mega(hand_b),
          b.compiled_ch2_constants,
          b.handwritten_ch2_constants,
          format_top_circuits_inline(&b.compiled_fft, 3),
          format_top_circuits_inline(&b.handwritten_fft, 3),
        );
      }
      let _ = writeln!(md);
    }
  }
}

#[allow(clippy::too_many_arguments)]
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
  drill_reports: &[ShardDrillReport],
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
  let manifest_desc = cfg.manifest.as_deref().map_or_else(
    || "none (single whole-env CheckEnv shard)".into(),
    |p| format!("`{p}`"),
  );
  let _ = writeln!(
    md,
    "- **Environment:** `{}` ({total_env_constants} constants), **Manifest:** {manifest_desc}, **assume_binding:** `{}`, **lazy_assumed (ch 8):** `{}`",
    cfg.ixe, cfg.assume_binding, cfg.lazy_assumed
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
  let total_non_empty = rows.len() + failed_rows.len();
  let drill_passed_blocks: usize =
    drill_reports.iter().map(|r| r.blocks.len()).sum();
  let drill_failed_blocks: usize =
    drill_reports.iter().map(|r| r.failed.len()).sum();
  let parity_desc = if total_non_empty == 0 {
    let drill_total = drill_passed_blocks + drill_failed_blocks;
    if drill_failed_blocks == 0 {
      format!(
        "**drill accept parity** ({drill_passed_blocks}/{drill_total} drilled blocks accepted by both)"
      )
    } else {
      format!(
        "**{drill_passed_blocks}/{drill_total} drilled blocks passed**, **{drill_failed_blocks} failed/OOM**"
      )
    }
  } else if failed_rows.is_empty() && drill_failed_blocks == 0 {
    format!(
      "**accept parity** ({}/{total_non_empty} non-empty shards accepted by both; positive-claim accept check)",
      rows.len()
    )
  } else if drill_failed_blocks == 0 {
    format!(
      "**{}/{total_non_empty} shards passed**, **{} failed/OOM**",
      rows.len(),
      failed_rows.len()
    )
  } else {
    format!(
      "**{}/{total_non_empty} shards passed**, **{} shard(s) + {drill_failed_blocks} drilled block(s) failed/OOM**",
      rows.len(),
      failed_rows.len()
    )
  };
  let _ = writeln!(
    md,
    "- **Shards Attempted:** **{total_non_empty}/{shards_selected}** non-empty ({} passed, {} failed/OOM, {shards_skipped_empty} empty skipped), {parity_desc}, sweep wall time **{sweep_wall_seconds:.2} s**",
    rows.len(),
    failed_rows.len(),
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
  let comp_ch2: u64 = rows
    .iter()
    .map(|r| u64::try_from(r.compiled_ch2_constants).unwrap_or(u64::MAX))
    .fold(0u64, u64::saturating_add);
  let hand_ch2: u64 = rows
    .iter()
    .map(|r| u64::try_from(r.handwritten_ch2_constants).unwrap_or(u64::MAX))
    .fold(0u64, u64::saturating_add);
  let comp_demand_s: f64 =
    rows.iter().map(|r| r.compiled_demand_exec_ms).sum::<f64>() / 1_000.0;
  let comp_lean_s: f64 =
    rows.iter().map(|r| r.compiled_lean_exec_ms).sum::<f64>() / 1_000.0;
  let comp_exec_s: f64 =
    rows.iter().map(|r| r.compiled_exec_ms).sum::<f64>() / 1_000.0;
  let hand_exec_s: f64 =
    rows.iter().map(|r| r.handwritten_exec_ms).sum::<f64>() / 1_000.0;
  let exec_ratio =
    if hand_exec_s > 0.0 { comp_exec_s / hand_exec_s } else { 0.0 };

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
    "| Channel-2 Constants Loaded | {} | {} | {:.2}x |",
    comp_ch2,
    hand_ch2,
    ratio_u64(comp_ch2, hand_ch2),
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
    "| Sum CPU Execution Time — Total (s) | {comp_exec_s:.2} | {hand_exec_s:.2} | {exec_ratio:.2}x |",
  );
  if cfg.lazy_assumed {
    let _ = writeln!(
      md,
      "| Sum CPU Execution Time — Compiled Demand Pass (s) | {comp_demand_s:.2} | - | - |",
    );
    let _ = writeln!(
      md,
      "| Sum CPU Execution Time — Compiled Lean Pass (s) | {comp_lean_s:.2} | - | - |",
    );
  }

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
    let _ =
      writeln!(md, "\n### 4. Heaviest {show} Shards by Compiled FFT Cost\n");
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
      "| Shard ID | Owned Consts | Comp FFT (M-bfly) | Hand FFT (M-bfly) | Ratio | Comp LDE (M) | Hand LDE (M) | Comp Exec Total (ms) | Hand Exec (ms) |"
    );
    let _ = writeln!(
      md,
      "| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"
    );
    for &idx in &by_comp_fft[..show] {
      let r = &rows[idx];
      let comp_exec_str = if cfg.lazy_assumed {
        format!(
          "{:.1} ({:.1}+{:.1})",
          r.compiled_exec_ms,
          r.compiled_demand_exec_ms,
          r.compiled_lean_exec_ms
        )
      } else {
        format!("{:.1}", r.compiled_exec_ms)
      };
      let _ = writeln!(
        md,
        "| {} | {} | {:.2} | {:.2} | {:.2}x | {:.2} | {:.2} | {} | {:.1} |",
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
        comp_exec_str,
        r.handwritten_exec_ms,
      );
    }

    let by_ratio = rank_indices_by_ratio(rows);
    let by_delta = rank_indices_by_delta(rows);
    let outlier_limit = cfg.top.min(rows.len());
    write_outlier_shards_md(
      &mut md,
      &format!(
        "4b. Top {outlier_limit} Outlier Shards by Worst Ratio (Comp / Hand)"
      ),
      rows,
      &by_ratio,
      outlier_limit,
    );
    write_outlier_shards_md(
      &mut md,
      &format!(
        "4c. Top {outlier_limit} Outlier Shards by Worst FFT Delta (Comp - Hand)"
      ),
      rows,
      &by_delta,
      outlier_limit,
    );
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
      "| Shard ID | Owned | Impl | Trace Shards | Exact FFT (M-bfly) | Exec (ms) | Trace (ms) | GPU Trace | Prove (ms) | ms/G-bfly | Verify (ms) | Proof (MB) |"
    );
    let _ = writeln!(
      md,
      "| ---: | ---: | --- | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: |"
    );
    for s in &cal.samples {
      for (label, side) in
        [("Compiled (IxCK)", &s.compiled), ("Hand-written", &s.handwritten)]
      {
        let exec_str = if side.demand_exec_ms > 0.0 {
          format!(
            "{:.1} ({:.1}+{:.1})",
            side.exec_ms, side.demand_exec_ms, side.lean_exec_ms
          )
        } else {
          format!("{:.1}", side.exec_ms)
        };
        let _ = writeln!(
          md,
          "| {} | {} | {} | {} | {:.2} | {} | {:.1} | {} | {:.1} | {:.1} | {:.2} | {:.2} |",
          s.shard_id,
          s.owned_constants,
          label,
          side.trace_shards,
          mega(side.fft.total_fft_butterflies),
          exec_str,
          side.trace_ms,
          side.gpu_trace.short_label(),
          side.prove_ms,
          ms_per_gbfly(side.prove_ms, side.fft.total_fft_butterflies),
          side.verify_ms,
          mb(side.proof_bytes),
        );
      }
    }
    for s in &cal.samples {
      for (label, side) in
        [("Compiled (IxCK)", &s.compiled), ("Hand-written", &s.handwritten)]
      {
        if side.gpu_trace.gpu_circuits() > 0
          && !side.gpu_trace.cpu_fallback_circuits.is_empty()
        {
          let top_cpu: Vec<String> = side
            .gpu_trace
            .cpu_fallback_circuits
            .iter()
            .take(5)
            .map(|(name, cells, reason)| {
              format!(
                "`{name}` ({:.2} M-cells: {reason})",
                mega(u128::from(*cells))
              )
            })
            .collect();
          let _ = writeln!(
            md,
            "- **Shard {} ({label}) CPU-fallback circuits ({} of {} active):** {}",
            s.shard_id,
            side.gpu_trace.cpu_circuits,
            side.gpu_trace.active_circuits,
            top_cpu.join("; "),
          );
        }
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
      ratio_u128(
        comp_agg.total_fft_butterflies,
        hand_agg.total_fft_butterflies
      ),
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

  write_drill_reports_md(&mut md, drill_reports, cfg.drill_top);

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

  let map_names: HashSet<&str> =
    compiled.program.program().maps.iter().map(|m| m.name.as_str()).collect();
  let gpu_eligible = trace_chip_gpu_eligible(&compiled.trace, &map_names);
  let chips_metrics: Vec<_> = compiled
    .trace
    .chips
    .par_iter()
    .map(|chip| {
      let (nodes, zeros) =
        vk_by_name.get(&chip.name).copied().unwrap_or((0, 0));
      let eligible = gpu_eligible.get(&chip.name).copied().unwrap_or(true);
      chip_grouping_metrics_with_gpu(chip, nodes, zeros, eligible)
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
      let chip = fn_plan_by_name
        .get(f.name.as_str())
        .copied()
        .unwrap_or(f.name.as_str());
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

/// Measure a binding and each nonempty ownership shard on the compiled
/// verifier. Profiling must also work while the two backends have different
/// witness formats. Only successful executions contribute to the output.
pub fn profile_compiled(
  args: impl Iterator<Item = String>,
) -> Result<(), String> {
  let args = args.collect::<Vec<_>>();
  let [artifact, image, shards, output] = args.as_slice() else {
    return Err("usage: ix-prover profile-compiled COMPILED.ixa ENV.ixe SHARDS.ixes PROFILE.json".into());
  };
  let (compiled, _) = load_artifact(artifact, None)?;
  let env = Environment::open(Path::new(image))?;
  let manifest = ShardManifest::from_bytes(
    &fs::read(shards).map_err(|err| err.to_string())?,
  )?;
  let mut ids = BTreeSet::from([999]);
  let mut tasks = Vec::new();
  for shard in manifest.shards {
    if !ids.insert(shard.id) {
      return Err(format!("duplicate or reserved shard id {}", shard.id));
    }
    let owned = env.owned(&shard.blocks)?;
    if !owned.is_empty() {
      tasks.push((shard.id, Some(owned)));
    }
  }
  if tasks.is_empty() {
    return Err("no nonempty shards to profile".into());
  }
  tasks.push((999, None));
  let pre = PrecomputedEnv::build(env.env(), true)?;
  let field = compiled.program.field();
  let counts = tasks
    .par_iter()
    .map(|(id, owned)| {
      use ixon::witness::{WitnessRequest, witness};
      let witness = match owned {
        Some(owned) => build_shard_witness(
          &pre,
          env.env(),
          env.inert(),
          owned,
          ModelForm::RecordsOnly,
        ),
        None => {
          witness(env.env(), WitnessRequest::Binding, ModelForm::RecordsOnly)
        },
      }
      .map_err(|e| format!("shard {id}: {e}"))?;
      let advice = witness_advice(field, &witness)?;
      let input = field.decode(&witness.digest_words())?;
      let hints = ixvm::prepare_advice_with_shared_and_params(
        &compiled.program,
        &advice,
        None,
        None,
        None,
        None,
      )
      .map_err(|e| format!("shard {id}: {e}"))?;
      let record = execute_hints_with_budget(&hints, input, None)
        .map_err(|e| format!("shard {id}: {e}"))?;
      if !record.output.is_empty() {
        return Err(format!("shard {id}: unexpected output"));
      }
      let counts =
        function_rows(&record, compiled.program.program().functions.len());
      eprintln!(
        "shard {id}: {} queries, {} instructions",
        record.queries.len(),
        record.instructions
      );
      Ok((*id, counts))
    })
    .collect::<Result<Vec<_>, String>>()?;

  let chip_names =
    compiled.trace.chips.iter().map(|c| c.name.as_str()).collect::<Vec<_>>();
  let chip_index = chip_names
    .iter()
    .copied()
    .enumerate()
    .map(|(i, n)| (n, i))
    .collect::<BTreeMap<_, _>>();
  let fn_chips = compiled
    .trace
    .functions
    .iter()
    .map(|f| (f.name.as_str(), f.chip.as_str()))
    .collect::<BTreeMap<_, _>>();
  let functions = &compiled.program.program().functions;
  let mut totals = BTreeMap::<&str, usize>::new();
  let mut measured = Vec::new();
  for (id, rows) in counts {
    let mut chips = vec![0_usize; chip_names.len()];
    for (f, n) in functions.iter().zip(rows) {
      if n == 0 {
        continue;
      }
      let name = f.name.as_str();
      let chip = fn_chips.get(name).copied().unwrap_or(name);
      if let Some(&i) = chip_index.get(chip) {
        chips[i] += n;
        *totals.entry(name).or_default() += n;
      }
    }
    let sparse = chips
      .into_iter()
      .enumerate()
      .filter(|&(_, cnt)| cnt > 0)
      .collect::<Vec<_>>();
    if sparse.is_empty() {
      return Err(format!("shard {id}: no traced rows"));
    }
    measured.push(json!({"shard_id":id,"chip_rows":sparse}));
  }
  let function_rows = totals
    .into_iter()
    .map(|(name, rows)| json!({"name":name,"rows":rows}))
    .collect::<Vec<_>>();
  crate::protocol::atomic_json(
    Path::new(output),
    &json!({
      "schema":"ixvm-grouping-profile/1", "chip_names":chip_names, "shards":measured, "function_rows":function_rows,
    }),
  )
}

/// CLI entrypoint for `ix-prover fft-compare` (and `ixvm-proof fft-compare`).
pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
  let cfg = parse_config(args)?;
  crate::register_compiled_traces();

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

  let compiled_plan =
    TracePlan::new(&compiled.program, compiled.trace.clone())?;
  let hand_plan =
    TracePlan::new(&handwritten.program, handwritten.trace.clone())?;
  let params = Parameters::default();
  let compiled_stats_backend =
    Backend::for_statistics_with_lookup_group_policy(
      &compiled_plan,
      params,
      cfg.lookup_group_policy,
    )?;
  let hand_stats_backend = Backend::for_statistics_with_lookup_group_policy(
    &hand_plan,
    params,
    cfg.lookup_group_policy,
  )?;
  let lookup_group_summary = |backend: &Backend<'_, '_, NativeField<Val>>| {
    let stats = backend.statistics();
    let mut stage2_cols = 0usize;
    let mut quotient_cols = 0usize;
    let mut q4_circuits = 0usize;
    let mut fri_bytes = 0u128;
    for c in &stats {
      stage2_cols += c.stage2_width;
      quotient_cols += c.quotient_degree * 3;
      if c.quotient_degree >= 4 {
        q4_circuits += 1;
      }
      fri_bytes = fri_bytes.saturating_add(
        fri_opening_bytes(
          c.stage2_width,
          c.quotient_degree,
          3,
          false,
          params.num_queries,
        )
        .unwrap_or(0),
      );
    }
    json!({
      "circuits": stats.len(),
      "q4_circuits": q4_circuits,
      "stage2_cols": stage2_cols,
      "quotient_cols": quotient_cols,
      "opened_s2_q_cols": stage2_cols + quotient_cols,
      "fri_opening_bytes_all_circuits": u64::try_from(fri_bytes).unwrap_or(u64::MAX),
    })
  };
  let comp_lg_summary = lookup_group_summary(&compiled_stats_backend);
  let hand_lg_summary = lookup_group_summary(&hand_stats_backend);
  eprintln!(
    "[fft-compare] lookup-group policy={}: compiled s2={} q={} opened={} (q4={}, fri={} B) | hand s2={} q={} opened={} (q4={}, fri={} B)",
    cfg.lookup_group_policy.as_str(),
    comp_lg_summary["stage2_cols"],
    comp_lg_summary["quotient_cols"],
    comp_lg_summary["opened_s2_q_cols"],
    comp_lg_summary["q4_circuits"],
    comp_lg_summary["fri_opening_bytes_all_circuits"],
    hand_lg_summary["stage2_cols"],
    hand_lg_summary["quotient_cols"],
    hand_lg_summary["opened_s2_q_cols"],
    hand_lg_summary["q4_circuits"],
    hand_lg_summary["fri_opening_bytes_all_circuits"],
  );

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
  // Pre-warm OnceLock indexes + env-wide witness/closure/name tables ONCE
  // before the Rayon fan-out so every shard and drilled block is O(|shard|).
  let _ = env.inert();
  let _ = env.owned(&[])?;
  let pre = PrecomputedEnv::build(env.env(), cfg.assume_binding)?;
  let names = if cfg.load_names {
    NameIndex::load(Path::new(&cfg.ixe), env.env())
  } else {
    NameIndex::from_env_only(env.env())
  };

  let all_manifest_tasks: Vec<ShardTask> = match &cfg.manifest {
    Some(manifest_path) => {
      let raw = fs::read(manifest_path)
        .map_err(|e| format!("failed to read manifest {manifest_path}: {e}"))?;
      let manifest = ShardManifest::from_bytes(&raw)?;
      manifest
        .shards
        .into_iter()
        .map(|s| ShardTask { shard_id: s.id, blocks: Some(s.blocks) })
        .collect()
    },
    None => vec![ShardTask { shard_id: 0, blocks: None }],
  };

  // Validate every requested `--drill-shard` exists and capture its block list.
  let mut drill_targets: Vec<(u32, Vec<Address>)> = Vec::new();
  for &drill_id in &cfg.drill_shards {
    let Some(task) = all_manifest_tasks.iter().find(|t| t.shard_id == drill_id)
    else {
      return Err(format!(
        "--drill-shard {drill_id} not found in manifest/environment"
      ));
    };
    let blocks = match &task.blocks {
      Some(b) => b.clone(),
      None => {
        let mut all_blocks: BTreeSet<Address> = BTreeSet::new();
        for entry in env.env().consts.iter() {
          if let Ok(blk) =
            ixon::shard_claim::check_block(entry.key(), entry.value())
          {
            all_blocks.insert(blk);
          }
        }
        all_blocks.into_iter().collect()
      },
    };
    drill_targets.push((drill_id, blocks));
  }

  let explicit_selector = !cfg.shard_ids.is_empty()
    || cfg.shard_range.is_some()
    || cfg.sample_stride > 1
    || cfg.max_shards.is_some();
  let compiled_locator = if cfg.lazy_assumed {
    match crate::lazy_assumed::FinalTrieLocator::locate_verbose(
      &compiled.program,
    ) {
      Ok(loc) => {
        let plan = loc.demand_plan();
        eprintln!(
          "[fft-compare] self-contained Channel-8 demand locator: enabled ({} KeyTrie handle(s), fast_demand={}, verify_fast_demand={}, intercepts={}, static_no_memo={}, retained_reach={}; zero hand-written IxVM dependency)",
          loc.handle_count(),
          cfg.fast_demand,
          cfg.verify_fast_demand,
          plan.intercept_count(),
          plan.static_no_memo_count(),
          plan.retained_reach_count(),
        );
        if crate::lazy_assumed::demand_stats_enabled() {
          let names = plan.intercept_names(&compiled.program);
          eprintln!(
            "[fft-compare] fast-demand matched intercepts ({}): {}",
            names.len(),
            names.join(", ")
          );
        }
        Some(loc)
      },
      Err(reason) => {
        return Err(format!(
          "self-contained Channel-8 demand locator failed for compiled artifact `{}`: {reason} (pass --no-lazy-assumed for explicit eager mode)",
          cfg.compiled
        ));
      },
    }
  } else {
    eprintln!(
      "[fft-compare] lazy_assumed disabled (--no-lazy-assumed): running compiled artifact in explicit eager mode"
    );
    None
  };

  let tasks: Vec<ShardTask> = if cfg.drill_only {
    eprintln!(
      "[fft-compare] --drill-only active: skipping whole-shard sweep, drilling {:?} directly",
      cfg.drill_shards
    );
    Vec::new()
  } else if !cfg.drill_shards.is_empty() && !explicit_selector {
    eprintln!(
      "[fft-compare] --drill-shard active: scoping shard sweep to {:?}",
      cfg.drill_shards
    );
    all_manifest_tasks
      .into_iter()
      .filter(|t| cfg.drill_shards.contains(&t.shard_id))
      .collect()
  } else {
    let mut filtered: Vec<ShardTask> = all_manifest_tasks
      .into_iter()
      .filter(|t| {
        let id_ok =
          cfg.shard_ids.is_empty() || cfg.shard_ids.contains(&t.shard_id);
        let range_ok = cfg
          .shard_range
          .is_none_or(|(lo, hi)| t.shard_id >= lo && t.shard_id <= hi);
        id_ok && range_ok
      })
      .collect();
    if cfg.sample_stride > 1 {
      filtered = filtered
        .into_iter()
        .enumerate()
        .filter(|(idx, _)| idx.is_multiple_of(cfg.sample_stride))
        .map(|(_, t)| t)
        .collect();
    }
    if let Some(limit) = cfg.max_shards {
      filtered.truncate(limit);
    }
    filtered
  };
  if tasks.is_empty() && drill_targets.is_empty() {
    return Err("fft-compare matched 0 shards".into());
  }
  let shards_selected = tasks.len();

  let collect_fn_rows = cfg.dump_profile.is_some();
  let collect_lazy_cache = cfg.dump_lazy_assumed.is_some();
  let sweep_t0 = Instant::now();
  let progress = Mutex::new(SweepProgress::default());
  let run_sweep_and_drill =
    || -> Result<(Vec<ShardExecStatus>, Vec<ShardDrillReport>), String> {
      let statuses: Vec<ShardExecStatus> = if tasks.is_empty() {
        Vec::new()
      } else {
        tasks
          .par_iter()
          .map(|task| {
            let allow_err = cfg.continue_on_error
              || cfg.drill_shards.contains(&task.shard_id);
            let mut res = execute_shard(
              &env,
              &pre,
              &names,
              task,
              cfg.lazy_assumed,
              cfg.fast_demand,
              cfg.verify_fast_demand,
              allow_err,
              collect_fn_rows,
              collect_lazy_cache,
              &compiled.program,
              &compiled_stats_backend,
              prepared_advice.as_ref(),
              compiled_locator.as_ref(),
              &handwritten.program,
              &hand_stats_backend,
            );
            if let Ok(status) = &mut res {
              let mut p = progress
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
              p.done += 1;
              let elapsed = sweep_t0.elapsed().as_secs_f64();
              let mem_str = process_memory_gib().map_or_else(
                String::new,
                |(rss, hwm)| format!(" rss={rss:.1}G/{hwm:.1}G"),
              );
              match status {
                ShardExecStatus::Executed(row) => {
                  p.comp_agg.add_shard(&row.compiled_fft);
                  p.hand_agg.add_shard(&row.handwritten_fft);
                  compact_fft_summary(&mut row.compiled_fft, 5);
                  compact_fft_summary(&mut row.handwritten_fft, 5);
                  let comp_b = row.compiled_fft.total_fft_butterflies;
                  let hand_b = row.handwritten_fft.total_fft_butterflies;
                  let ratio = ratio_u128(comp_b, hand_b);
                  let delta = signed_delta(comp_b, hand_b);
                  p.comp_bfly_sum = p.comp_bfly_sum.saturating_add(comp_b);
                  p.hand_bfly_sum = p.hand_bfly_sum.saturating_add(hand_b);
                  if p.worst_ratio.is_none_or(|(wr, _)| ratio > wr) {
                    p.worst_ratio = Some((ratio, row.shard_id));
                  }
                  if p.worst_delta.is_none_or(|(wd, _)| delta > wd) {
                    p.worst_delta = Some((delta, row.shard_id));
                  }
                  let cum = ratio_u128(p.comp_bfly_sum, p.hand_bfly_sum);
                  let wr_str = p.worst_ratio.map_or_else(
                    || "-".to_owned(),
                    |(r, s)| format!("{r:.2}x(s{s})"),
                  );
                  let wd_str = p.worst_delta.map_or_else(
                    || "-".to_owned(),
                    |(d, s)| format!("{}G(s{s})", format_signed_giga(d)),
                  );
                  eprintln!(
                    "[fft-compare] [{}/{shards_selected}] shard {}: ratio={ratio:.2}x delta={}G (comp={:.2}G hw={:.2}G ch2={}/{} {elapsed:.1}s{mem_str}) | cum={cum:.2}x worst_ratio={wr_str} worst_delta={wd_str}",
                    p.done,
                    row.shard_id,
                    format_signed_giga(delta),
                    giga(comp_b),
                    giga(hand_b),
                    row.compiled_ch2_constants,
                    row.handwritten_ch2_constants,
                  );
                },
                ShardExecStatus::Failed(fail) => {
                  p.failed += 1;
                  eprintln!(
                    "[fft-compare] [{}/{shards_selected}] shard {}: FAILED (total_failed={}, {elapsed:.1}s{mem_str}) compiled={} handwritten={}",
                    p.done,
                    fail.shard_id,
                    p.failed,
                    fail.compiled_error.as_deref().unwrap_or("ok"),
                    fail.handwritten_error.as_deref().unwrap_or("ok"),
                  );
                },
                ShardExecStatus::SkippedEmpty => {
                  eprintln!(
                    "[fft-compare] [{}/{shards_selected}] shard {}: skipped (empty, {elapsed:.1}s{mem_str})",
                    p.done, task.shard_id
                  );
                },
              }
            }
            res
          })
          .collect::<Result<Vec<_>, String>>()?
      };

      let mut drill_reports = Vec::with_capacity(drill_targets.len());
      for (drill_id, blocks) in &drill_targets {
        let rep = run_drill_shard(
          &env,
          &pre,
          &names,
          *drill_id,
          blocks,
          cfg.lazy_assumed,
          cfg.fast_demand,
          cfg.verify_fast_demand,
          cfg.drill_block_budget_bytes,
          &compiled.program,
          &compiled_stats_backend,
          prepared_advice.as_ref(),
          compiled_locator.as_ref(),
          &handwritten.program,
          &hand_stats_backend,
        )?;
        drill_reports.push(rep);
      }
      Ok((statuses, drill_reports))
    };

  let (statuses, drill_reports) = match cfg.jobs {
    Some(threads) => {
      let pool =
        rayon::ThreadPoolBuilder::new()
          .num_threads(threads)
          .build()
          .map_err(|e| format!("failed to build rayon thread pool: {e}"))?;
      pool.install(run_sweep_and_drill)?
    },
    None => run_sweep_and_drill()?,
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
  if executed_rows.is_empty() && drill_reports.is_empty() {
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

  let final_progress =
    progress.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner);
  let comp_agg = final_progress.comp_agg.finish();
  let hand_agg = final_progress.hand_agg.finish();
  drop(compiled_stats_backend);
  drop(hand_stats_backend);

  let calibration = if cfg.prove_sample > 0 && !executed_rows.is_empty() {
    let mut ranked: Vec<usize> = (0..executed_rows.len()).collect();
    ranked.sort_by(|&a, &b| {
      executed_rows[a]
        .1
        .compiled_fft
        .total_fft_butterflies
        .cmp(&executed_rows[b].1.compiled_fft.total_fft_butterflies)
        .then_with(|| {
          executed_rows[a].1.shard_id.cmp(&executed_rows[b].1.shard_id)
        })
    });
    let sample_positions =
      pick_representative_indices(&ranked, cfg.prove_sample);

    let options = Options::read(None, None, None)?;
    #[cfg(feature = "cuda")]
    let effective_device = Some(options.device.unwrap_or_else(|| {
      std::env::var("MULTI_STARK_CUDA_DEVICE")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(0)
    }));
    #[cfg(not(feature = "cuda"))]
    let effective_device = options.device;
    eprintln!(
      "[fft-compare] building Compiled (IxCK) proving backend for {} sample shard(s)...",
      sample_positions.len()
    );
    let comp_prove_backend =
      Backend::for_batch_on_device_with_lookup_group_policy(
        &compiled_plan,
        params,
        options.device,
        cfg.lookup_group_policy,
      )?;
    eprintln!(
      "[fft-compare] building Hand-written proving backend for {} sample shard(s)...",
      sample_positions.len()
    );
    let hand_prove_backend =
      Backend::for_batch_on_device_with_lookup_group_policy(
        &hand_plan,
        params,
        options.device,
        cfg.lookup_group_policy,
      )?;

    let mut samples = Vec::with_capacity(sample_positions.len());
    let mut sum_comp_prove_ms = 0.0f64;
    let mut sum_comp_bfly = 0u128;
    let mut sum_hand_prove_ms = 0.0f64;
    let mut sum_hand_bfly = 0u128;

    for pos in sample_positions {
      let (task_idx, row) = &executed_rows[pos];
      let task = &tasks[*task_idx];
      let owned = owned_for_task(&env, task)?;
      let claim_witness = build_shard_witness(
        &pre,
        env.env(),
        env.inert(),
        &owned,
        crate::request::model_form(&compiled.program),
      )
      .map_err(|e| {
        format!("shard {}: sample witness failed: {e}", row.shard_id)
      })?;
      let field = compiled.program.field();
      let advice = witness_advice(field, &claim_witness)?;
      let raw_args = claim_witness.digest_words();
      let args = field.decode(&raw_args)?;
      drop(claim_witness);

      let (sample_needed, sample_blobs, sample_demand_ms) = if cfg.lazy_assumed
      {
        let locator = compiled_locator.as_ref().ok_or_else(|| {
          format!(
            "shard {}: lazy_assumed enabled without self-contained FinalTrieLocator",
            row.shard_id
          )
        })?;
        let uses_params = ixvm::uses_params_channels(&compiled.program);
        let (p1_consts, p1_blobs) = if uses_params {
          let (sc, sb) = crate::lazy_assumed::pure_verify_static_scope(
            env.env(),
            &pre.roles,
            &owned,
          );
          (Some(Arc::new(sc)), Some(Arc::new(sb)))
        } else {
          (None, None)
        };
        let eager_hints = ixvm::prepare_advice_with_shared_and_params(
          &compiled.program,
          &advice,
          prepared_advice.as_ref(),
          p1_consts,
          p1_blobs.as_deref(),
          None,
        )?;
        let (extracted, demand_ms) = if cfg.fast_demand {
          let t_demand = Instant::now();
          let demand_rec = eager_hints
            .execute_demand(IXVM_ENTRY, args.clone(), locator.demand_plan())
            .map_err(|e| {
              format!(
                "shard {}: compiled fast demand pass failed: {e}",
                row.shard_id
              )
            })?;
          let demand_ms = t_demand.elapsed().as_secs_f64() * 1_000.0;
          if !demand_rec.output.is_empty() {
            return Err(format!(
              "shard {}: compiled fast demand pass returned non-empty output",
              row.shard_id
            ));
          }
          let fast_extracted = locator.extract_needed_assumed_demand(
            compiled.program.field(),
            env.env(),
            &pre.roles,
            &owned,
            &demand_rec,
          );
          drop(demand_rec);
          release_host_memory();
          if cfg.verify_fast_demand {
            let eager_rec =
              eager_hints.execute(IXVM_ENTRY, args.clone()).map_err(|e| {
                format!(
                  "shard {}: --verify-fast-demand eager pass failed: {e}",
                  row.shard_id
                )
              })?;
            if !eager_rec.output.is_empty() {
              return Err(format!(
                "shard {}: --verify-fast-demand eager pass returned non-empty output",
                row.shard_id
              ));
            }
            let eager_extracted = locator.extract_needed_assumed(
              compiled.program.field(),
              env.env(),
              &pre.roles,
              &owned,
              &eager_rec,
            );
            drop(eager_rec);
            release_host_memory();
            crate::lazy_assumed::verify_demand_parity(
              &fast_extracted,
              &eager_extracted,
            )
            .map_err(|e| format!("shard {}: {e}", row.shard_id))?;
          }
          (fast_extracted, demand_ms)
        } else {
          let t_demand = Instant::now();
          let eager_rec =
            eager_hints.execute(IXVM_ENTRY, args.clone()).map_err(|e| {
              format!(
                "shard {}: compiled demand pass failed: {e}",
                row.shard_id
              )
            })?;
          let demand_ms = t_demand.elapsed().as_secs_f64() * 1_000.0;
          if !eager_rec.output.is_empty() {
            return Err(format!(
              "shard {}: compiled demand pass returned non-empty output",
              row.shard_id
            ));
          }
          let extracted = locator.extract_needed_assumed(
            compiled.program.field(),
            env.env(),
            &pre.roles,
            &owned,
            &eager_rec,
          );
          drop(eager_rec);
          (extracted, demand_ms)
        };
        drop(eager_hints);
        release_host_memory();
        let (c, b) = if uses_params {
          let (ec, eb) = crate::lazy_assumed::expand_params_filter(
            env.env(),
            extracted.needed,
          );
          (Some(Arc::new(ec)), Some(eb))
        } else {
          (Some(Arc::new(extracted.needed)), None)
        };
        (c, b, demand_ms)
      } else {
        (None, None, 0.0)
      };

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
        sample_needed,
        sample_blobs.as_ref(),
        sample_demand_ms,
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
        None,
        None,
        0.0,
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
    let handwritten_projected_seconds = giga(hand_agg.total_fft_butterflies)
      * (handwritten_ms_per_gbfly / 1_000.0);

    Some(CalibrationReport {
      device: effective_device,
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
  if let Some(cache_path) = &cfg.dump_lazy_assumed {
    let entries: Vec<([u8; 32], Vec<[u8; 32]>)> = rows_only
      .iter()
      .map(|r| (r.claim_digest_bytes, r.lazy_assumed_addrs.clone()))
      .collect();
    let encoded = LazyAssumedCache::encode(&entries);
    fs::write(cache_path, &encoded).map_err(|e| e.to_string())?;
    eprintln!(
      "[fft-compare] wrote Channel-8 lazy-assumed cache -> {cache_path} ({} shard(s), {:.2} MB)",
      entries.len(),
      mb(encoded.len()),
    );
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
    &drill_reports,
  );
  if let Some(md_path) = &cfg.markdown_out {
    fs::write(md_path, &markdown).map_err(|e| e.to_string())?;
  }
  print!("{markdown}");

  let drill_failed_blocks: usize =
    drill_reports.iter().map(|r| r.failed.len()).sum();
  let all_accept_parity = failed_rows.is_empty()
    && drill_failed_blocks == 0
    && (!rows_only.is_empty() || !drill_reports.is_empty());

  if let Some(report_path) = &cfg.report_out {
    let by_ratio = rank_indices_by_ratio(&rows_only);
    let by_delta = rank_indices_by_delta(&rows_only);
    let outliers_by_ratio: Vec<Value> = by_ratio
      .iter()
      .take(cfg.top)
      .map(|&idx| outlier_shard_json(&rows_only[idx]))
      .collect();
    let outliers_by_delta: Vec<Value> = by_delta
      .iter()
      .take(cfg.top)
      .map(|&idx| outlier_shard_json(&rows_only[idx]))
      .collect();
    let drill_json: Vec<Value> = drill_reports
      .iter()
      .map(|rep| drill_report_json(rep, cfg.drill_top))
      .collect();
    let cal_json =
      calibration.as_ref().map(|cal| calibration_report_json(cal, cfg.top));
    let shards_json: Vec<Value> =
      rows_only.iter().map(shard_row_json).collect();
    let failed_shards_json: Vec<Value> =
      failed_rows.iter().map(failed_shard_json).collect();
    let vk_json = vk_audit.as_ref().map(|(c, h)| {
      json!({
        "compiled": vk_side_audit_json(c),
        "handwritten": vk_side_audit_json(h),
      })
    });
    let models_json = models_meta.as_ref().map(models_meta_json);
    let agg_json = json!({
      "compiled": comp_agg.to_json_top(cfg.top),
      "handwritten": hand_agg.to_json_top(cfg.top),
      "ratios": aggregate_ratios_json(&comp_agg, &hand_agg),
      "interpreter": aggregate_interpreter_json(&rows_only),
    });

    let mut report = serde_json::Map::new();
    report.insert(
      "compiled".into(),
      json!({
        "path": compiled.path,
        "bytes": compiled.bytes,
        "blake3": compiled.digest.to_string(),
      }),
    );
    report.insert(
      "handwritten".into(),
      json!({
        "path": handwritten.path,
        "bytes": handwritten.bytes,
        "blake3": handwritten.digest.to_string(),
      }),
    );
    report.insert("pin".into(), json!(pin_report));
    report.insert(
      "advice_blake3".into(),
      json!(advice_digest.map(|d| d.to_string())),
    );
    report.insert("guess_channels".into(), json!(guess_channels));
    report.insert("vk_wire_limits".into(), json!(vk_json));
    report.insert("ixe".into(), json!(cfg.ixe));
    report.insert("manifest".into(), json!(cfg.manifest));
    report.insert("models".into(), json!(models_json));
    report.insert("assume_binding".into(), json!(cfg.assume_binding));
    report.insert("lazy_assumed".into(), json!(cfg.lazy_assumed));
    report.insert("fast_demand".into(), json!(cfg.fast_demand));
    report.insert("verify_fast_demand".into(), json!(cfg.verify_fast_demand));
    report.insert(
      "lookup_group_policy".into(),
      json!(cfg.lookup_group_policy.as_str()),
    );
    report.insert(
      "lookup_group_summary".into(),
      json!({
        "compiled": comp_lg_summary,
        "handwritten": hand_lg_summary,
      }),
    );
    report.insert("total_env_constants".into(), json!(total_env_constants));
    report.insert("shards_selected".into(), json!(shards_selected));
    report.insert(
      "shards_attempted".into(),
      json!(rows_only.len() + failed_rows.len()),
    );
    report.insert("shards_executed".into(), json!(rows_only.len()));
    report.insert("shards_failed".into(), json!(failed_rows.len()));
    report.insert("shards_skipped_empty".into(), json!(skipped_empty));
    report.insert("drill_failed_blocks".into(), json!(drill_failed_blocks));
    report.insert("sweep_wall_seconds".into(), json!(sweep_wall_seconds));
    report.insert("all_accept_parity".into(), json!(all_accept_parity));
    report.insert("all_parity".into(), json!(all_accept_parity));
    report.insert("aggregate".into(), agg_json);
    report.insert(
      "outliers".into(),
      json!({
        "by_ratio": outliers_by_ratio,
        "by_delta": outliers_by_delta,
      }),
    );
    report.insert("shards".into(), Value::Array(shards_json));
    report.insert("failed_shards".into(), Value::Array(failed_shards_json));
    report.insert("drill_down".into(), Value::Array(drill_json));
    report.insert("prove_sample".into(), json!(cal_json));

    let encoded = serde_json::to_vec_pretty(&Value::Object(report))
      .map_err(|e| e.to_string())?;
    fs::write(report_path, encoded).map_err(|e| e.to_string())?;
  }

  if !cfg.continue_on_error
    && (!failed_rows.is_empty() || drill_failed_blocks > 0)
  {
    let ids: Vec<String> =
      failed_rows.iter().map(|f| f.shard_id.to_string()).collect();
    return Err(format!(
      "fft-compare detected {} failed shard(s) [{}] and {} failed drill block(s) (see report above)",
      failed_rows.len(),
      ids.join(", "),
      drill_failed_blocks,
    ));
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
        "--shard-range",
        "10..20",
        "--sample-stride",
        "4",
        "--drill-shard",
        "30",
        "--drill-shard",
        "82",
        "--drill-only",
        "--drill-block-rss-cap",
        "32G",
        "--drill-top",
        "25",
        "--no-names",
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
        "--dump-lazy-assumed",
        "initstd.lazy.bin",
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
    assert_eq!(cfg.shard_range, Some((10, 19)));
    assert_eq!(cfg.sample_stride, 4);
    assert_eq!(cfg.drill_shards, BTreeSet::from([30u32, 82u32]));
    assert!(cfg.drill_only);
    assert_eq!(cfg.drill_block_budget_bytes, Some(32usize << 30));
    assert_eq!(cfg.drill_top, 25);
    assert!(!cfg.load_names);
    assert_eq!(cfg.jobs, Some(8));
    assert!(cfg.assume_binding);
    assert!(cfg.lazy_assumed);
    assert_eq!(cfg.prove_sample, 3);
    assert_eq!(cfg.top, 20);
    assert!(cfg.dump_vk_overflow);
    assert!(cfg.continue_on_error);
    assert_eq!(cfg.dump_profile.as_deref(), Some("initstd.profile.json"));
    assert_eq!(cfg.dump_lazy_assumed.as_deref(), Some("initstd.lazy.bin"));
    assert_eq!(cfg.markdown_out.as_deref(), Some("out.md"));
    assert_eq!(cfg.report_out.as_deref(), Some("out.json"));

    assert_eq!(parse_shard_range("0..=5").unwrap(), (0, 5));
    assert_eq!(parse_shard_range("3..4").unwrap(), (3, 3));
    assert!(parse_shard_range("5..5").is_err());
    assert!(parse_shard_range("6..=5").is_err());
    assert!(parse_shard_range("123").is_err());

    let cfg_no_lazy = parse_config(
      ["comp.ixa", "hand.ixa", "--ixe", "initstd.ixe", "--no-lazy-assumed"]
        .into_iter()
        .map(str::to_owned),
    )
    .unwrap();
    assert!(!cfg_no_lazy.lazy_assumed);
    assert!(!cfg_no_lazy.verify_fast_demand);
    let cfg_no_fast = parse_config(
      ["comp.ixa", "hand.ixa", "--ixe", "initstd.ixe", "--no-fast-demand"]
        .into_iter()
        .map(str::to_owned),
    )
    .unwrap();
    assert!(cfg_no_fast.lazy_assumed);
    assert!(!cfg_no_fast.fast_demand);
    let cfg_verify = parse_config(
      ["comp.ixa", "hand.ixa", "--ixe", "initstd.ixe", "--verify-fast-demand"]
        .into_iter()
        .map(str::to_owned),
    )
    .unwrap();
    assert!(cfg_verify.fast_demand);
    assert!(cfg_verify.verify_fast_demand);
    assert_eq!(cfg_verify.lookup_group_policy, LookupGroupPolicy::FftDominance);
    let cfg_fri = parse_config(
      [
        "comp.ixa",
        "hand.ixa",
        "--ixe",
        "initstd.ixe",
        "--lookup-group-policy",
        "fri",
      ]
      .into_iter()
      .map(str::to_owned),
    )
    .unwrap();
    assert_eq!(cfg_fri.lookup_group_policy, LookupGroupPolicy::FriAware);
    assert!(
      parse_config(
        [
          "comp.ixa",
          "hand.ixa",
          "--ixe",
          "initstd.ixe",
          "--lookup-group-policy",
          "invalid",
        ]
        .into_iter()
        .map(str::to_owned),
      )
      .is_err()
    );
    assert!(
      parse_config(
        [
          "comp.ixa",
          "hand.ixa",
          "--ixe",
          "initstd.ixe",
          "--no-fast-demand",
          "--verify-fast-demand",
        ]
        .into_iter()
        .map(str::to_owned),
      )
      .is_err()
    );
    assert!(!cfg_no_lazy.drill_only);
    assert_eq!(cfg_no_lazy.drill_block_budget_bytes, None);
    assert!(cfg_no_lazy.load_names);
    assert_eq!(cfg_no_lazy.sample_stride, 1);
    assert_eq!(cfg_no_lazy.drill_top, 20);
    assert!(
      parse_config(
        ["comp.ixa", "hand.ixa", "--ixe", "initstd.ixe", "--drill-only"]
          .into_iter()
          .map(str::to_owned),
      )
      .is_err()
    );
    assert!(
      parse_config(
        [
          "comp.ixa",
          "hand.ixa",
          "--ixe",
          "initstd.ixe",
          "--drill-block-rss-cap",
          "0",
        ]
        .into_iter()
        .map(str::to_owned),
      )
      .is_err()
    );
    // Deleted healing option must be rejected as an unknown option.
    assert!(
      parse_config(
        [
          "comp.ixa",
          "hand.ixa",
          "--ixe",
          "initstd.ixe",
          "--heal-max-probes",
          "64",
        ]
        .into_iter()
        .map(str::to_owned),
      )
      .is_err()
    );
    assert!(
      parse_config(
        [
          "comp.ixa",
          "hand.ixa",
          "--ixe",
          "initstd.ixe",
          "--no-lazy-assumed",
          "--dump-lazy-assumed",
          "x.bin",
        ]
        .into_iter()
        .map(str::to_owned),
      )
      .is_err()
    );
  }

  #[test]
  fn build_shard_witness_matches_reference_and_name_index_resolves_labels() {
    use ix_common::env::DefinitionSafety;
    use ixon::{
      constant::{
        Axiom, Constant, ConstantInfo, Constructor, DefKind, Definition,
        Inductive, InductiveProj, MutConst,
      },
      env::RoleBinding,
      expr::Expr,
      lazy::LazyConstant,
      modes::{DefAsserts, FieldModes},
      role_table::RoleTable,
      univ::Univ,
    };

    let mut env = ixon::Env::new();

    let field_ty_c = Constant::new(ConstantInfo::Axio(Axiom {
      is_unsafe: false,
      lvls: 0,
      typ: Arc::new(Expr::Sort(0)),
    }));
    let field_ty_lazy = LazyConstant::from_constant(field_ty_c);
    let field_ty_addr = Address::hash(field_ty_lazy.raw_bytes());
    env.consts.insert(field_ty_addr.clone(), field_ty_lazy);

    let block_c = Constant::with_tables(
      ConstantInfo::Muts(vec![MutConst::Indc(Inductive {
        is_unsafe: false,
        lvls: 0,
        params: 0,
        indices: 0,
        typ: Arc::new(Expr::Sort(0)),
        ctors: vec![Constructor {
          is_unsafe: false,
          lvls: 0,
          cidx: 0,
          params: 0,
          fields: 1,
          field_modes: FieldModes::Inherited,
          typ: Arc::new(Expr::Ref(0, vec![])),
        }],
      })]),
      vec![],
      vec![field_ty_addr],
      vec![Univ::zero()],
    );
    let block_lazy = LazyConstant::from_constant(block_c);
    let block_addr = Address::hash(block_lazy.raw_bytes());
    env.consts.insert(block_addr.clone(), block_lazy);

    let iprj_c = Constant::new(ConstantInfo::IPrj(InductiveProj {
      idx: 0,
      block: block_addr.clone(),
    }));
    let iprj_lazy = LazyConstant::from_constant(iprj_c);
    let iprj_addr = Address::hash(iprj_lazy.raw_bytes());
    env.consts.insert(iprj_addr.clone(), iprj_lazy);

    let model_dep_c = Constant::new(ConstantInfo::Defn(Definition {
      kind: DefKind::Theorem,
      safety: DefinitionSafety::Safe,
      asserts: DefAsserts::default(),
      lvls: 0,
      typ: Arc::new(Expr::Sort(0)),
      value: Arc::new(Expr::Sort(0)),
    }));
    let model_dep_lazy = LazyConstant::from_constant(model_dep_c);
    let model_dep_addr = Address::hash(model_dep_lazy.raw_bytes());
    let mut models = ModelAdvice::default();
    models.records.insert(model_dep_addr.clone(), model_dep_lazy);
    models.deps.insert(block_addr.clone(), vec![model_dep_addr.clone()]);
    env.models = Arc::new(models);

    let table_bytes = RoleTable { version: 5, bound: vec![], evidence: vec![] }
      .to_bytes()
      .unwrap();
    env.role_binding = Some(RoleBinding {
      address: Address::hash(&table_bytes),
      bytes: Arc::from(table_bytes),
    });

    let owned = vec![iprj_addr.clone()];
    let pre_full = PrecomputedEnv::build(&env, true).unwrap();
    let inert = ixon::shard_claim::inert_users(&env);
    for form in [ModelForm::Locators, ModelForm::RecordsOnly] {
      let fast_w =
        build_shard_witness(&pre_full, &env, &inert, &owned, form).unwrap();
      let ref_w = ixon::witness::witness(
        &env,
        ixon::witness::WitnessRequest::ShardCheckEnv {
          owned: &owned,
          inert: &inert,
          assume_binding: true,
        },
        form,
      )
      .unwrap();
      assert_eq!(fast_w.digest, ref_w.digest);
      assert_eq!(fast_w.claim_bytes, ref_w.claim_bytes);
      assert_eq!(fast_w.streams.len(), ref_w.streams.len());
      for (a, b) in fast_w.streams.iter().zip(ref_w.streams.iter()) {
        assert_eq!(a.channel, b.channel);
        assert_eq!(a.key, b.key);
        assert_eq!(a.payload.values(), b.payload.values());
      }
    }

    env.register_name(
      ix_common::env::Name::str(
        ix_common::env::Name::anon(),
        "MyStruct".into(),
      ),
      ixon::env::Named::with_addr(iprj_addr.clone()),
    );
    let idx = NameIndex::from_env_only(&env);
    assert_eq!(idx.label(iprj_addr.as_bytes()).as_deref(), Some("MyStruct"));
    assert_eq!(
      idx.label(block_addr.as_bytes()).as_deref(),
      Some("Muts[MyStruct]")
    );
    assert_eq!(
      idx.label(model_dep_addr.as_bytes()).as_deref(),
      Some("model(MyStruct)")
    );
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
    assert_eq!(
      decoded.payloads.get(&addr).map(Vec::as_slice),
      Some(&b"mdl"[..])
    );

    let env = Environment::new(ixon::Env::new()).with_models(Arc::new(decoded));
    assert_eq!(env.env().models.payloads.len(), 1);

    let err = decode_models_bytes("bad.ixm", b"NOTMAGIC").unwrap_err();
    assert!(err.contains("bad magic"), "{err}");
  }

  #[test]
  fn compact_fft_summary_preserves_scalars_top5_and_shard_json() {
    let mk_circuit = |idx: usize, bfly: u128| CircuitFftCost {
      name: format!("c{idx}"),
      active_shards: 1,
      raw_rows: 10,
      padded_rows: 16,
      max_padded_rows: 16,
      total_fft_ops: bfly * 2,
      total_fft_butterflies: bfly,
      ..CircuitFftCost::default()
    };
    let circuits: Vec<CircuitFftCost> = (0..10)
      .map(|i| mk_circuit(i, u128::try_from(1000 - i * 50).unwrap()))
      .collect();
    let total_bfly: u128 =
      circuits.iter().map(|c| c.total_fft_butterflies).sum();
    let mut comp = FftSummary {
      log_blowup: 1,
      extension_degree: 3,
      trace_shards: 1,
      total_circuits: 10,
      active_circuits: 10,
      total_fft_ops: total_bfly * 2,
      total_fft_butterflies: total_bfly,
      circuits,
      ..FftSummary::default()
    };
    let hand = FftSummary {
      total_fft_ops: (total_bfly + 200) * 2,
      total_fft_butterflies: total_bfly + 200,
      ..FftSummary::default()
    };
    let mut agg = FftAggregate::new();
    agg.add_shard(&comp);
    compact_fft_summary(&mut comp, 5);
    assert_eq!(comp.circuits.len(), 5);
    assert_eq!(comp.total_fft_butterflies, total_bfly);
    let finished = agg.finish();
    assert_eq!(finished.active_circuits, 10);
    assert_eq!(finished.total_fft_butterflies, total_bfly);

    let row = ShardExecRow {
      shard_id: 42,
      owned_constants: 3,
      claim_digest: "deadbeef".into(),
      claim_digest_bytes: [0u8; 32],
      compiled_fft: comp,
      handwritten_fft: hand,
      compiled_demand_exec_ms: 4.5,
      compiled_lean_exec_ms: 8.0,
      compiled_exec_ms: 12.5,
      handwritten_exec_ms: 10.0,
      compiled_queries: 100,
      handwritten_queries: 90,
      compiled_instructions: 500,
      handwritten_instructions: 450,
      compiled_ch2_constants: 7,
      handwritten_ch2_constants: 7,
      compiled_fn_rows: Vec::new(),
      lazy_assumed_addrs: Vec::new(),
      decl_sample: vec!["Nat.add".into()],
    };
    let sj = shard_row_json(&row);
    assert_eq!(sj["shard_id"], 42);
    assert_eq!(sj["delta_fft_butterflies"], -200);
    assert_eq!(sj["compiled_demand_exec_ms"], 4.5);
    assert_eq!(sj["compiled_lean_exec_ms"], 8.0);
    assert_eq!(sj["compiled_exec_ms"], 12.5);
    let agg_interp = aggregate_interpreter_json(std::slice::from_ref(&row));
    assert_eq!(agg_interp["compiled_demand_exec_ms_sum"], 4.5);
    assert_eq!(agg_interp["compiled_lean_exec_ms_sum"], 8.0);
    assert_eq!(agg_interp["compiled_exec_ms_sum"], 12.5);
    let oj = outlier_shard_json(&row);
    assert_eq!(oj["top_compiled_circuits"].as_array().unwrap().len(), 5);
    #[cfg(target_os = "linux")]
    assert!(process_memory_gib().is_some());
  }
}

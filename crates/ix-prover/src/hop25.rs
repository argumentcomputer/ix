//! `Hop 2.5` Narrow-Tiling Pure Protocol `v7` (`FixedHopV7Full` / `Option B`
//! `A1d`: `2 × W=20` narrow shards + `Blake2b512::g_fn` wide unit + `2` compact
//! tables) execution, sizing, proving, and `Hop 3` (`CoreChipAir` v2) bridging.
//!
//! The layout must pass transparent v7 admission before loading fixed
//! matrices. Hop 3 storage limits are checked separately from the profile.

use std::{
  collections::{BTreeMap, BTreeSet},
  fs,
  path::{Path, PathBuf},
  time::Instant,
};

use aiur::{
  artifact::Package,
  field::NativeField,
  trace::{TracePlan, stark::V7Parameters},
};
use multi_stark::{
  p3_field::{PrimeCharacteristicRing, PrimeField64},
  types::Val,
};
use serde_json::json;
use stark_shrinker::{
  TILING2_V7_DEFAULT_PARAMS, Tiling2ClaimShape, Tiling2FixedMatrices, Tiling2Layout,
  Tiling2V7Config, Tiling2V7Prover, Tiling2V7VkStats, Tiling2V7Witness,
  decode_v7_claims_bytes, encode_v7_claims_bytes, v7_claim_digest_64,
};

use crate::whir_d2::strip_v7_batch_proof_framing;

/// Canonical `FixedHopV7Full` entrypoint name (`MultiStark/Modules/V7/FixedHopV7Full.lean`).
pub const HOP25_ENTRYPOINT: &str = "FixedHopV7Full::verify_root";

/// Default wide-unit selection for layout generation. The resulting
/// padded heights and quotient domains must pass the transparent profile.
pub const HOP25_WIDE_CHIPS: &str =
  "Blake2b512::g_fn,MmcsV7::b2_step_2g_driver,ProofDeserializeV7::read_u64p_vec_n,PcsV7::ro_dot_base8";

/// Default `A1d` narrow tile width (`W = 20`, matching `PureVerifierV7.v7NumPublics = 20`).
pub const HOP25_DEFAULT_WIDTH: usize = 20;

/// Default `A1d` narrow shard count (`4 × W=20` narrow shards sharing one `Arc` fixed table).
pub const HOP25_DEFAULT_SHARDS: usize = 4;

/// Default `FixedHopV7Full` entry bus code in `hop25-a1d.layout.json` (`request = [[1, 0, ...]]`).
pub const HOP25_DEFAULT_BUS_CODE: u64 = 1;

/// Call tag word used by `Aiur` entry claims (`[CALL_TAG = 1, entry_idx, args...]`).
const AIUR_CALL_TAG: u64 = 1;

/// Unpack a 64-byte `BLAKE2b-512` digest into the 16 canonical little-endian
/// `u32` Goldilocks field words matching `FixedHopV7Full::pack_digest64`
/// (`[lo32(d[0]), hi32(d[0]), ..., lo32(d[7]), hi32(d[7])]`).
pub fn digest64_to_16_u32_vals(digest: &[u8; 64]) -> [Val; 16] {
  let mut out = [Val::ZERO; 16];
  for (i, chunk) in digest.as_chunks::<4>().0.iter().enumerate() {
    let word = u32::from_le_bytes(*chunk);
    out[i] = Val::from_u64(u64::from(word));
  }
  out
}

/// Deterministically derive the canonical `Hop 2.5` narrow `W = 20` bincode
/// claims (`[[bus_code, w0..w15, 0, 0, 0]]`) from the inner 1-shard
/// `aggregation-v7` bincode `inner_claims_bytes`, returning:
/// `(hop25_claims_bytes, inner_claim_digest_64, hop25_claim_digest_64)`.
pub fn hop25_narrow_claims_from_inner_claims(
  bus_code: u64,
  inner_claims_bytes: &[u8],
) -> Result<(Vec<u8>, [u8; 64], [u8; 64]), String> {
  if bus_code == 0 || bus_code >= Val::ORDER_U64 {
    return Err(format!("invalid Hop 2.5 bus_code {bus_code}"));
  }
  let inner_claims = decode_v7_claims_bytes(inner_claims_bytes)?;
  let inner_claim_digest_64 = v7_claim_digest_64(&inner_claims);
  let words16 = digest64_to_16_u32_vals(&inner_claim_digest_64);
  let mut narrow_row = Vec::with_capacity(HOP25_DEFAULT_WIDTH);
  narrow_row.push(Val::from_u64(bus_code));
  narrow_row.extend_from_slice(&words16);
  narrow_row.resize(HOP25_DEFAULT_WIDTH, Val::ZERO);
  let narrow_claims = vec![narrow_row];
  let hop25_claims_bytes = encode_v7_claims_bytes(&narrow_claims);
  let hop25_claim_digest_64 = v7_claim_digest_64(&narrow_claims);
  Ok((hop25_claims_bytes, inner_claim_digest_64, hop25_claim_digest_64))
}

/// Resolved file paths for a `Hop 2.5` (`FixedHopV7Full` + `tiling_export2`)
/// bundle directory (`--hop25-dir` or `IX_HOP25_DIR`).
#[derive(Clone, Debug)]
pub struct Hop25BundleDir {
  pub root: PathBuf,
  pub ixa_path: PathBuf,
  pub layout_path: PathBuf,
  pub fixed_path: PathBuf,
  pub tables_path: Option<PathBuf>,
}

fn find_first_existing(dir: &Path, candidates: &[&str]) -> Option<PathBuf> {
  for name in candidates {
    let p = dir.join(name);
    if p.is_file() {
      return Some(p);
    }
  }
  None
}

impl Hop25BundleDir {
  /// Resolve `(ixa, layout.json, fixed.bin, tables.bin?)` inside `dir`,
  /// supporting both canonical names (`hop25.ixa`, `layout.json`, `fixed.bin`,
  /// `tables.bin`) and `hop25-a1d.*` / `hop25-aggr-v7-a.ixa` naming.
  pub fn open(dir: &Path) -> Result<Self, String> {
    if !dir.is_dir() {
      return Err(format!(
        "Hop 2.5 bundle directory does not exist: {}",
        dir.display()
      ));
    }
    let ixa_path = find_first_existing(
      dir,
      &[
        "hop25.ixa",
        "hop25-fixed.ixa",
        "hop25-aggr-v7-a.ixa",
        "hop25-aggr-v7-c.ixa",
        "hop25-aggr-v7.ixa",
      ],
    )
    .or_else(|| {
      fs::read_dir(dir).ok().and_then(|rd| {
        let mut ixas: Vec<PathBuf> = rd
          .filter_map(Result::ok)
          .map(|e| e.path())
          .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("ixa"))
          .collect();
        ixas.sort();
        (ixas.len() == 1).then(|| ixas.remove(0))
      })
    })
    .ok_or_else(|| {
      format!(
        "Hop 2.5 dir {} missing FixedHopV7Full .ixa (expected hop25.ixa or single *.ixa)",
        dir.display()
      )
    })?;

    let layout_path = find_first_existing(
      dir,
      &["layout.json", "hop25-a1d.layout.json", "hop25.layout.json"],
    )
    .ok_or_else(|| {
      format!(
        "Hop 2.5 dir {} missing layout.json (or hop25-a1d.layout.json)",
        dir.display()
      )
    })?;

    let fixed_path = find_first_existing(
      dir,
      &["fixed.bin", "hop25-a1d.fixed.bin", "hop25.fixed.bin"],
    )
    .ok_or_else(|| {
      format!(
        "Hop 2.5 dir {} missing fixed.bin (or hop25-a1d.fixed.bin)",
        dir.display()
      )
    })?;

    let tables_path = find_first_existing(
      dir,
      &["tables.bin", "hop25-a1d.tables.bin", "hop25.tables.bin"],
    );

    Ok(Self {
      root: dir.to_path_buf(),
      ixa_path,
      layout_path,
      fixed_path,
      tables_path,
    })
  }

  /// Resolve `--hop25-dir` CLI arg, else `IX_HOP25_DIR` env var, else automatic
  /// discovery next to `aggr_artifact` (`<aggr_dir>/hop25`, `<aggr_dir>/hop25-a1d`)
  /// or `tools/hop25` under current working directory.
  pub fn resolve(
    cli_override: Option<&Path>,
    aggr_artifact: Option<&Path>,
  ) -> Result<Option<Self>, String> {
    if let Some(dir) = cli_override {
      return Self::open(dir).map(Some);
    }
    if let Ok(raw) = std::env::var("IX_HOP25_DIR") {
      let trimmed = raw.trim();
      if !trimmed.is_empty() {
        return Self::open(Path::new(trimmed)).map(Some);
      }
    }
    let mut candidates = Vec::new();
    if let Some(aggr) = aggr_artifact
      && let Some(parent) = aggr.parent()
    {
      candidates.push(parent.join("hop25"));
      candidates.push(parent.join("hop25-a1d"));
    }
    candidates.push(PathBuf::from("tools/hop25"));
    candidates.push(PathBuf::from("tools/hop25-a1d"));
    for cand in candidates {
      if cand.is_dir() && Self::open(&cand).is_ok() {
        return Self::open(&cand).map(Some);
      }
    }
    Ok(None)
  }
}

/// Verified output of executing & proving `Hop 2.5` (`FixedHopV7Full::verify_root`
/// via `Tiling2V7Prover::prove_v7_pinned_dropping_key`).
#[derive(Clone, Debug)]
pub struct Hop25ProofOutput {
  pub hop25_vk_bytes: Vec<u8>,
  pub hop25_vk_digest_64: [u8; 64],
  pub hop25_claims_bytes: Vec<u8>,
  pub hop25_proof_bytes: Vec<u8>,
  pub hop25_f900_envelope: Vec<u8>,
  pub inner_claim_digest_64: [u8; 64],
  pub hop25_claim_digest_64: [u8; 64],
  pub hop3_witness_scalar_len: usize,
  pub hop3_witness_ext_len: usize,
  pub vk_stats: Tiling2V7VkStats,
  pub exec_ms: f64,
  pub trace_ms: f64,
  pub prepare_ms: f64,
  pub pack_ms: f64,
  pub prove_ms: f64,
  pub verify_ms: f64,
}

fn load_hop25_ixa(
  ixa_path: &Path,
) -> Result<
  (
    String,
    aiur::bytecode::CheckedProgram<NativeField<Val>>,
    aiur::trace::TraceArtifact,
  ),
  String,
> {
  let raw = fs::read(ixa_path)
    .map_err(|e| format!("read Hop 2.5 .ixa {}: {e}", ixa_path.display()))?;
  let pkg_blake3 = blake3::hash(&raw).to_hex().to_string();
  let pkg = Package::decode(&raw)
    .map_err(|e| format!("decode Hop 2.5 .ixa {}: {e}", ixa_path.display()))?;
  drop(raw);
  let (prog_raw, trace) = pkg.traced()?;
  let mut program = prog_raw.check_field::<Val>()?;
  program.track_depth(&trace)?;
  Ok((pkg_blake3, program, trace))
}

fn resolve_hop25_entry_index(
  program: &aiur::bytecode::CheckedProgram<NativeField<Val>>,
) -> Result<usize, String> {
  let index = program
    .program()
    .entries
    .iter()
    .find(|e| e.name == HOP25_ENTRYPOINT)
    .map(|e| e.function)
    .ok_or_else(|| {
      format!("Hop 2.5 .ixa missing required entry `{HOP25_ENTRYPOINT}`")
    })?;
  if program.input_width(index) != Some(16) || program.output_width(index) != Some(0) {
    return Err(format!(
      "Hop 2.5 {HOP25_ENTRYPOINT} must take 16 public words and return unit"
    ));
  }
  Ok(index)
}

// The generic tiling format supports split requests and optional artifact
// digests. The v7 Hop 2.5 verifier reconstructs a single W=20 row on bus 1.
// Require that ABI and the exact package used by the exporter in both paths.
fn check_hop25_binding(
  shape: &Tiling2ClaimShape,
  expected: Option<&str>,
  actual: &str,
) -> Result<(), String> {
  let expected = expected
    .filter(|s| !s.is_empty())
    .ok_or("Hop 2.5 layout missing artifact_blake3")?;
  if expected != actual {
    return Err(format!(
      "Hop 2.5 .ixa BLAKE3 mismatch: layout expects {expected}, got {actual}"
    ));
  }
  let mut request = [0u64; HOP25_DEFAULT_WIDTH];
  request[0] = HOP25_DEFAULT_BUS_CODE;
  if shape.shard_width != HOP25_DEFAULT_WIDTH
    || !matches!(shape.request_template.as_slice(), [row] if row.as_slice() == request)
  {
    return Err("Hop 2.5 requires one W=20 request on bus 1 with zero payload".into());
  }
  Ok(())
}

/// Execute `FixedHopV7Full::verify_root` on a 1-shard Pure Protocol `v7` root
/// proof + claims, prove it into a 5-circuit `A1d` `F9 00` proof via
/// `Tiling2V7Prover::prove_v7_pinned_dropping_key`, verify all `Hop 3`
/// `CoreChipAir` v2 static & dynamic limits, and drop the `Tiling2V7Prover`
/// + CUDA memory pools BEFORE returning so host RAM & VRAM are clean for `Hop 3`!
pub fn prove_hop25_for_root(
  bundle: &Hop25BundleDir,
  inner_claims_bytes: &[u8],
  inner_proof_bytes: &[u8],
  device: Option<i32>,
  spill_dir: Option<PathBuf>,
  params: V7Parameters,
) -> Result<Hop25ProofOutput, String> {
  let raw_inner_proof = strip_v7_batch_proof_framing(inner_proof_bytes)
    .map_err(|e| e.to_string())?;
  let inner_claims = decode_v7_claims_bytes(inner_claims_bytes)?;
  let inner_claim_digest_64 = v7_claim_digest_64(&inner_claims);
  let claim_digest_words = digest64_to_16_u32_vals(&inner_claim_digest_64);

  // 1. Load `FixedHopV7Full` .ixa and verify layout artifact BLAKE3 binding!
  let layout_bytes = fs::read(&bundle.layout_path).map_err(|e| {
    format!("read Hop 2.5 layout {}: {e}", bundle.layout_path.display())
  })?;
  let layout = Tiling2Layout::parse(&layout_bytes)?;
  drop(layout_bytes);

  let mut cfg = Tiling2V7Config::hop25_default(device);
  cfg.params = params;
  cfg.spill_dir = spill_dir;
  cfg.check_layout(&layout)?;

  let (ixa_blake3, program, trace_artifact) = load_hop25_ixa(&bundle.ixa_path)?;
  let claim_shape = layout.claim_shape()?;
  check_hop25_binding(&claim_shape, layout.artifact_blake3(), &ixa_blake3)?;
  let entry_idx = resolve_hop25_entry_index(&program)?;

  // 2. Execute `FixedHopV7Full::verify_root(claim_digest_words)` on the 1-shard root proof.
  let t_exec = Instant::now();
  let advice = stark_verifier::advice(
    program.field(),
    &[],
    inner_claims_bytes,
    raw_inner_proof,
  )?;
  let prepared = stark_verifier::prepare_advice(&program, &advice)?;
  let record = prepared
    .execute(HOP25_ENTRYPOINT, claim_digest_words.to_vec())
    .map_err(|e| format!("Hop 2.5 `{HOP25_ENTRYPOINT}` execution failed: {e}"))?;
  if !record.output.is_empty() {
    return Err(format!(
      "Hop 2.5 `{HOP25_ENTRYPOINT}` returned non-unit output ({} words)",
      record.output.len()
    ));
  }
  let exec_ms = t_exec.elapsed().as_secs_f64() * 1000.0;
  drop(prepared);
  drop(advice);

  // 3. Generate wide intermediate `Trace<Val>`.
  let t_trace = Instant::now();
  let plan = TracePlan::new(&program, trace_artifact)?;
  let trace =
    plan.generate(&record, HOP25_ENTRYPOINT, &claim_digest_words, false)?;
  let trace_ms = t_trace.elapsed().as_secs_f64() * 1000.0;

  // 4. Stream fixed matrices directly from disk, pack the witness in parallel,
  //    and drop ALL wide Aiur execution structures (`trace`, `record`, `plan`,
  //    `program`) BEFORE `Tiling2V7Prover::prepare_with_config` commits the
  //    preprocessed LDEs — cutting Full-`Mathlib` Peak Host RSS by ~100 GiB!
  let fixed = Tiling2FixedMatrices::load_from_paths(
    &layout,
    &bundle.fixed_path,
    bundle.tables_path.as_deref(),
  )?;

  let mut wide_claim = Vec::with_capacity(2 + claim_digest_words.len());
  wide_claim.push(Val::from_u64(AIUR_CALL_TAG));
  wide_claim.push(Val::from_u64(
    u64::try_from(entry_idx)
      .map_err(|e| format!("Hop 2.5 entry index overflow: {e}"))?,
  ));
  wide_claim.extend_from_slice(&claim_digest_words);

  let t_pack = Instant::now();
  let (traces, narrow_claims) = Tiling2V7Prover::pack_witness_before_prepare(
    &layout,
    &fixed,
    &cfg,
    &plan,
    &record,
    &trace,
    &wide_claim,
  )?;
  let pack_ms = t_pack.elapsed().as_secs_f64() * 1000.0;

  // Verify narrow claims match the deterministic `Tiling2ClaimShape` binding.
  let expected_narrow = claim_shape.encode_claims(&claim_digest_words)?;
  if narrow_claims != expected_narrow {
    return Err(
      "Hop 2.5 packed narrow claims disagree with Tiling2ClaimShape::encode_claims"
        .into(),
    );
  }
  // Drop ALL wide Aiur execution structures BEFORE preprocessed commitment & proving!
  drop(trace);
  drop(record);
  drop(plan);
  drop(program);
  ix_common::release_host_memory();
  eprintln!(
    "[hop25] exec={:.1}s trace={:.1}s pack={:.1}s (wide dropped; starting prepare_with_config)",
    exec_ms / 1000.0,
    trace_ms / 1000.0,
    pack_ms / 1000.0,
  );

  let t_prep = Instant::now();
  let mut prover = Tiling2V7Prover::prepare_with_config(layout, fixed, cfg)?;
  let vk_stats = prover.check_hop3_ram_layout()?;
  let prepare_ms = t_prep.elapsed().as_secs_f64() * 1000.0;
  eprintln!(
    "[hop25] prepare={:.1}s n_circ={} claimed={} max_width={} (starting prove_v7_pinned_dropping_key)",
    prepare_ms / 1000.0,
    vk_stats.n_circ,
    vk_stats.claimed,
    vk_stats.max_width,
  );

  // 5. Prove 1-shard Pure v7 (`F9 00`) dropping ProverKey & CUDA pools on completion.
  let t_prove = Instant::now();
  let (hop25_proof_bytes, hop25_claims_bytes, hop25_f900_envelope) = prover
    .prove_v7_pinned_dropping_key(
      Tiling2V7Witness::PrePacked { traces },
      &claim_digest_words,
      device,
    )?;
  let prove_ms = t_prove.elapsed().as_secs_f64() * 1000.0;
  eprintln!(
    "[hop25] prove={:.1}s proof={} B f900={} B (starting verify + dynamic Hop 3 check)",
    prove_ms / 1000.0,
    hop25_proof_bytes.len(),
    hop25_f900_envelope.len(),
  );

  // 6. Verify `F9 00` envelope + dynamic `Hop 3` (`max_dag_nodes <= 4096`) caps!
  let t_ver = Instant::now();
  let hdr = prover
    .verify_v7_f900_envelope(&hop25_claims_bytes, &hop25_f900_envelope)?;
  let hop25_claim_digest_64 = v7_claim_digest_64(&narrow_claims);
  if hdr.claim_digest_64 != hop25_claim_digest_64 {
    return Err("Hop 2.5 F9 00 envelope claim_digest_64 mismatch".into());
  }
  let (hop3_witness_scalar_len, hop3_witness_ext_len) =
    prover.check_hop3_proof_limits(&hop25_proof_bytes)?;
  let verify_ms = t_ver.elapsed().as_secs_f64() * 1000.0;

  let hop25_vk_bytes = prover.vk_bytes().to_vec();
  let hop25_vk_digest_64 = prover.vk_digest_64();

  // Drop `Tiling2V7Prover` and flush CUDA pools BEFORE returning so `Hop 3`
  // (`CoreChipAir` v2 `m=26`) starts with 100% clean Host RAM & VRAM!
  drop(prover);
  if device.is_some() {
    #[cfg(feature = "cuda")]
    multi_stark::cuda::release_device_memory();
  }
  ix_common::release_host_memory();

  Ok(Hop25ProofOutput {
    hop25_vk_bytes,
    hop25_vk_digest_64,
    hop25_claims_bytes,
    hop25_proof_bytes,
    hop25_f900_envelope,
    inner_claim_digest_64,
    hop25_claim_digest_64,
    hop3_witness_scalar_len,
    hop3_witness_ext_len,
    vk_stats,
    exec_ms,
    trace_ms,
    prepare_ms,
    pack_ms,
    prove_ms,
    verify_ms,
  })
}

fn apply_headroom(rows: usize, headroom_pct: usize, min_cap: usize) -> usize {
  if rows == 0 {
    return min_cap;
  }
  let scaled = rows
    .saturating_mul(100usize.saturating_add(headroom_pct))
    .div_ceil(100);
  scaled.max(min_cap)
}

fn ceil_log2(n: usize) -> usize {
  if n <= 1 { 0 } else { n.next_power_of_two().trailing_zeros() as usize }
}

// Narrow caps are already per shard. The exporter computes places from
// cap * template.rows.len() before replicating the layout across shards.
// Here we can only estimate the template height from its width.
fn estimate_narrow_shard(
  entries: &[(String, usize, usize, usize)],
  width: usize,
) -> (usize, usize) {
  let rows = entries
    .iter()
    .map(|(_, _, w, cap)| cap.saturating_mul(w.div_ceil(width).max(1)))
    .sum();
  (rows, ceil_log2(rows))
}

/// CLI `ix-prover hop25-size --ixa HOP25.ixa --claims CLAIMS.bin --proof PROOF.bin --out-dir DIR [...]`
///
/// Executes `FixedHopV7Full::verify_root` on a real 1-shard Pure `v7` proof,
/// measures exact active chip and ROM row counts, and emits an
/// `ix-tiling-v2-input-2` JSON file (`hop25-a1d.input.json`) for
/// `tiling_export2 --goldilocks` (with headroom and non-zero floor caps on all
/// chips/ROM widths so the exported VK handles every 1-shard root proof).
pub fn run_hop25_size(
  mut args: impl Iterator<Item = String>,
) -> Result<(), String> {
  let mut ixa_path: Option<PathBuf> = None;
  let mut claims_path: Option<PathBuf> = None;
  let mut proof_path: Option<PathBuf> = None;
  let mut out_dir: Option<PathBuf> = None;
  let mut width = HOP25_DEFAULT_WIDTH;
  let mut shards = HOP25_DEFAULT_SHARDS;
  let mut headroom_pct = 25usize;
  let mut inactive_chip_cap = 16usize;
  let mut inactive_rom_cap = 64usize;
  let mut wide_chip = HOP25_WIDE_CHIPS.to_owned();
  let mut active_only = false;

  while let Some(arg) = args.next() {
    match arg.as_str() {
      "--ixa" => ixa_path = Some(PathBuf::from(args.next().ok_or("--ixa requires PATH")?)),
      "--claims" => claims_path = Some(PathBuf::from(args.next().ok_or("--claims requires PATH")?)),
      "--proof" => proof_path = Some(PathBuf::from(args.next().ok_or("--proof requires PATH")?)),
      "--out-dir" => out_dir = Some(PathBuf::from(args.next().ok_or("--out-dir requires DIR")?)),
      "--width" => {
        let s = args.next().ok_or("--width requires W")?;
        width = s.parse().map_err(|e| format!("invalid --width {s:?}: {e}"))?;
      },
      "--shards" => {
        let s = args.next().ok_or("--shards requires S")?;
        shards = s.parse().map_err(|e| format!("invalid --shards {s:?}: {e}"))?;
      },
      "--headroom" => {
        let s = args.next().ok_or("--headroom requires PCT")?;
        headroom_pct = s.parse().map_err(|e| format!("invalid --headroom {s:?}: {e}"))?;
      },
      "--inactive-chip-cap" => {
        let s = args.next().ok_or("--inactive-chip-cap requires N")?;
        inactive_chip_cap =
          s.parse().map_err(|e| format!("invalid --inactive-chip-cap {s:?}: {e}"))?;
      },
      "--inactive-rom-cap" => {
        let s = args.next().ok_or("--inactive-rom-cap requires N")?;
        inactive_rom_cap =
          s.parse().map_err(|e| format!("invalid --inactive-rom-cap {s:?}: {e}"))?;
      },
      "--wide-chip" => {
        wide_chip = args.next().ok_or("--wide-chip requires NAME")?;
      },
      "--active-only" => active_only = true,
      other => return Err(format!("unknown flag {other} for `ix-prover hop25-size`")),
    }
  }

  if width == 0 || shards == 0 {
    return Err("Hop 2.5 --width and --shards must be positive".into());
  }
  let ixa_path = ixa_path.ok_or("--ixa is required")?;
  let claims_path = claims_path.ok_or("--claims is required")?;
  let proof_path = proof_path.ok_or("--proof is required")?;
  let out_dir = out_dir.ok_or("--out-dir is required")?;
  fs::create_dir_all(&out_dir)
    .map_err(|e| format!("mkdir {}: {e}", out_dir.display()))?;

  let claims_bytes = fs::read(&claims_path)
    .map_err(|e| format!("read {}: {e}", claims_path.display()))?;
  let raw_proof_file = fs::read(&proof_path)
    .map_err(|e| format!("read {}: {e}", proof_path.display()))?;
  let proof_bytes = strip_v7_batch_proof_framing(&raw_proof_file)
    .map_err(|e| e.to_string())?;
  let inner_claims = decode_v7_claims_bytes(&claims_bytes)?;
  let inner_claim_digest_64 = v7_claim_digest_64(&inner_claims);
  let claim_words = digest64_to_16_u32_vals(&inner_claim_digest_64);

  let (pkg_blake3, program, trace_artifact) = load_hop25_ixa(&ixa_path)?;
  let _ = resolve_hop25_entry_index(&program)?;

  let t0 = Instant::now();
  let advice = stark_verifier::advice(
    program.field(),
    &[],
    &claims_bytes,
    proof_bytes,
  )?;
  let prepared = stark_verifier::prepare_advice(&program, &advice)?;
  let record = prepared
    .execute(HOP25_ENTRYPOINT, claim_words.to_vec())
    .map_err(|e| format!("Hop 2.5 execute failed: {e}"))?;
  let exec_s = t0.elapsed().as_secs_f64();
  drop(prepared);
  drop(advice);

  let t1 = Instant::now();
  let plan = TracePlan::new(&program, trace_artifact)?;
  let trace = plan.generate(&record, HOP25_ENTRYPOINT, &claim_words, false)?;
  let trace_s = t1.elapsed().as_secs_f64();

  let chips_meta = &plan.artifact().chips;
  let wide_set: BTreeSet<&str> = wide_chip
    .split(',')
    .map(str::trim)
    .filter(|s| !s.is_empty())
    .collect();

  let mut narrow_entries: Vec<(String, usize, usize, usize)> = Vec::new();
  let mut wide_entries: Vec<(String, usize, usize, usize)> = Vec::new();
  let mut all_chip_rows: Vec<(String, usize, usize)> = Vec::new();
  for (i, m) in trace.matrices.iter().enumerate() {
    let w = chips_meta.get(i).map_or(m.width, |c| c.width);
    let rows = m.unpadded_height;
    let is_entry = m.chip == HOP25_ENTRYPOINT;
    all_chip_rows.push((m.chip.clone(), rows, w));
    if active_only && rows == 0 && !is_entry {
      continue;
    }
    let min_cap = if is_entry { 1 } else { inactive_chip_cap };
    let total_cap = apply_headroom(rows, headroom_pct, min_cap);
    if wide_set.contains(m.chip.as_str()) {
      wide_entries.push((m.chip.clone(), rows, w, total_cap));
    } else {
      // `tiling_export2` interprets narrow `cap` per shard (`total = shards * cap`).
      let per_shard_cap = total_cap
        .div_ceil(shards)
        .max(if is_entry { 1 } else { 4 });
      narrow_entries.push((m.chip.clone(), rows, w, per_shard_cap));
    }
  }
  if let Some(pos) =
    narrow_entries.iter().position(|(name, _, _, _)| name == HOP25_ENTRYPOINT)
  {
    narrow_entries.swap(0, pos);
  }

  let mem_counts: BTreeMap<usize, usize> =
    record.memory.width_counts().collect();
  let mut rom_widths: BTreeSet<usize> = BTreeSet::new();
  for chip in chips_meta {
    for mem in &chip.memory {
      rom_widths.insert(mem.values.len());
    }
  }
  for (&w, &cnt) in &mem_counts {
    if cnt > 0 {
      rom_widths.insert(w);
    }
  }
  let roms: Vec<(usize, usize, usize)> = rom_widths
    .into_iter()
    .map(|w| {
      let rows = mem_counts.get(&w).copied().unwrap_or(0);
      let cap = apply_headroom(rows, headroom_pct, inactive_rom_cap);
      (w, rows, cap)
    })
    .collect();

  let artifact_abs = fs::canonicalize(&ixa_path)
    .unwrap_or_else(|_| ixa_path.clone())
    .display()
    .to_string();

  let input_doc = json!({
    "format": "ix-tiling-v2-input-2",
    "width": width,
    "shards": shards,
    "artifact": artifact_abs,
    "artifact_blake3": pkg_blake3,
    "entry": HOP25_ENTRYPOINT,
    "circuits": narrow_entries
      .iter()
      .map(|(name, _, _, cap)| json!({ "chip": name, "cap": cap }))
      .collect::<Vec<_>>(),
    "wide": wide_entries
      .iter()
      .map(|(name, _, _, cap)| json!({ "chip": name, "cap": cap }))
      .collect::<Vec<_>>(),
    "rom": roms
      .iter()
      .map(|(w, _, cap)| json!([w, cap]))
      .collect::<Vec<_>>(),
  });

  let input_path = out_dir.join("hop25-a1d.input.json");
  fs::write(
    &input_path,
    serde_json::to_string_pretty(&input_doc).map_err(|e| e.to_string())?,
  )
  .map_err(|e| format!("write {}: {e}", input_path.display()))?;

  let active_chips = all_chip_rows.iter().filter(|(_, r, _)| *r > 0).count();
  let total_exec_rows: usize = all_chip_rows.iter().map(|(_, r, _)| *r).sum();
  let wide_exec_rows: usize = wide_entries.iter().map(|(_, r, _, _)| *r).sum();
  let wide_cap_rows: usize = wide_entries.iter().map(|(_, _, _, c)| *c).sum();
  let rom_exec_rows: usize = roms.iter().map(|(_, r, _)| *r).sum();
  let rom_cap_rows: usize = roms.iter().map(|(_, _, c)| *c).sum();
  let (est_narrow_rows, est_narrow_per_shard_log2) =
    estimate_narrow_shard(&narrow_entries, width);
  let mut by_work: Vec<(String, usize, usize, usize)> = all_chip_rows
    .iter()
    .map(|(n, r, w)| (n.clone(), *r, *w, r.saturating_mul(*w)))
    .collect();
  by_work.sort_by_key(|x| std::cmp::Reverse(x.3));

  let summary = json!({
    "ixa": ixa_path.display().to_string(),
    "ixa_blake3": pkg_blake3,
    "input_json": input_path.display().to_string(),
    "width": width,
    "shards": shards,
    "headroom_pct": headroom_pct,
    "exec_s": exec_s,
    "trace_s": trace_s,
    "total_chips": all_chip_rows.len(),
    "active_chips": active_chips,
    "narrow_chips_in_json": narrow_entries.len(),
    "wide_chips": wide_entries.iter().map(|(n, r, w, c)| json!({
      "chip": n, "rows": r, "width": w, "cap": c, "log2_cap": ceil_log2(*c)
    })).collect::<Vec<_>>(),
    "total_exec_rows": total_exec_rows,
    "wide_exec_rows": wide_exec_rows,
    "wide_cap_rows": wide_cap_rows,
    "est_narrow_rows": est_narrow_rows,
    "est_narrow_per_shard_log2": est_narrow_per_shard_log2,
    "rom_exec_rows": rom_exec_rows,
    "rom_cap_rows": rom_cap_rows,
    "rom_widths": roms.iter().map(|(w, r, c)| json!({
      "width": w, "rows": r, "cap": c
    })).collect::<Vec<_>>(),
    "top_15_chips": by_work.iter().take(15).map(|(n, r, w, cells)| json!({
      "chip": n, "rows": r, "width": w, "cells": cells
    })).collect::<Vec<_>>(),
  });
  let pretty =
    serde_json::to_string_pretty(&summary).map_err(|e| e.to_string())?;
  fs::write(out_dir.join("hop25-size-summary.json"), &pretty)
    .map_err(|e| e.to_string())?;
  println!("{pretty}");
  Ok(())
}

/// CLI `ix-prover hop25-vk --hop25-dir DIR [--out-vk PATH] [--device cpu|N]`
///
/// Loads a `Hop 2.5` `tiling_export2` bundle (`layout.json`, `fixed.bin`,
/// optional `tables.bin`), computes its exact `Tiling2V7Prover` dense layout-8
/// verifying key under `TILING2_V7_DEFAULT_PARAMS` (`lb=4, q=142, mla=4, lfp=8,
/// qpow=28`), verifies `check_hop3_ram_layout()`, and prints its exact
/// `vk_digest_64`, `vk_b2m16`, `vk_blake3`, and `Hop3RamLayout` stats.
pub fn run_hop25_vk(
  mut args: impl Iterator<Item = String>,
) -> Result<(), String> {
  let mut hop25_dir: Option<PathBuf> = None;
  let mut out_vk: Option<PathBuf> = None;
  let mut device: Option<i32> = None;

  while let Some(arg) = args.next() {
    match arg.as_str() {
      "--hop25-dir" => {
        hop25_dir = Some(PathBuf::from(args.next().ok_or("--hop25-dir requires DIR")?));
      },
      "--out-vk" => {
        out_vk = Some(PathBuf::from(args.next().ok_or("--out-vk requires PATH")?));
      },
      "--device" => {
        let s = args.next().ok_or("--device requires cpu|N")?;
        device = if s.eq_ignore_ascii_case("cpu") || s.eq_ignore_ascii_case("none") {
          None
        } else {
          Some(s.parse().map_err(|e| format!("invalid --device {s:?}: {e}"))?)
        };
      },
      other => return Err(format!("unknown flag {other} for `ix-prover hop25-vk`")),
    }
  }
  let dir = hop25_dir.ok_or("--hop25-dir is required")?;
  let bundle = Hop25BundleDir::open(&dir)?;

  let t0 = Instant::now();
  let layout_bytes = fs::read(&bundle.layout_path)
    .map_err(|e| format!("read {}: {e}", bundle.layout_path.display()))?;
  let layout = Tiling2Layout::parse(&layout_bytes)?;
  drop(layout_bytes);
  let mut cfg = Tiling2V7Config::hop25_default(device);
  cfg.keep_prover_key = device.is_some();
  cfg.check_layout(&layout)?;
  let (ixa_blake3, program, trace) = load_hop25_ixa(&bundle.ixa_path)?;
  resolve_hop25_entry_index(&program)?;
  check_hop25_binding(&layout.claim_shape()?, layout.artifact_blake3(), &ixa_blake3)?;
  drop((program, trace));
  let fixed = Tiling2FixedMatrices::load_from_paths(
    &layout,
    &bundle.fixed_path,
    bundle.tables_path.as_deref(),
  )?;
  let prover = Tiling2V7Prover::prepare_with_config(layout, fixed, cfg)?;
  let stats = prover.check_hop3_ram_layout()?;
  let vk_bytes = prover.vk_bytes().to_vec();
  let vk64 = prover.vk_digest_64();
  drop(prover);
  if device.is_some() {
    #[cfg(feature = "cuda")]
    multi_stark::cuda::release_device_memory();
  }

  if let Some(out) = &out_vk {
    if let Some(parent) = out.parent()
      && !parent.as_os_str().is_empty()
    {
      fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }
    fs::write(out, &vk_bytes).map_err(|e| format!("write {}: {e}", out.display()))?;
  }

  let vk_blake3 = blake3::hash(&vk_bytes).to_hex().to_string();
  let vk_b2m16 = ix_common::address::Address::hash(&vk_bytes).hex();
  let vk_auth64 = crate::whir_d2::extract_v7_vk_auth64_from_key_bytes(&vk_bytes, true)
    .map_err(|e| format!("compute Hop 2.5 Option 1A vk_auth_64: {e}"))?;
  let vk_auth_64_hex = crate::whir_d2::digest64_to_hex(&vk_auth64);
  let mut vk_digest_64_hex = String::with_capacity(128);
  for b in vk64 {
    use std::fmt::Write as _;
    let _ = write!(vk_digest_64_hex, "{b:02x}");
  }
  let out_json = json!({
    "hop25_dir": dir.display().to_string(),
    "ixa": bundle.ixa_path.display().to_string(),
    "artifact_blake3": ixa_blake3,
    "layout": bundle.layout_path.display().to_string(),
    "elapsed_s": t0.elapsed().as_secs_f64(),
    "params": {
      "log_blowup": TILING2_V7_DEFAULT_PARAMS.log_blowup,
      "max_log_arity": TILING2_V7_DEFAULT_PARAMS.max_log_arity,
      "log_final_poly_len": TILING2_V7_DEFAULT_PARAMS.log_final_poly_len,
      "num_queries": TILING2_V7_DEFAULT_PARAMS.num_queries,
      "commit_pow_bits": TILING2_V7_DEFAULT_PARAMS.commit_proof_of_work_bits,
      "query_pow_bits": TILING2_V7_DEFAULT_PARAMS.query_proof_of_work_bits,
    },
    "vk_bytes": vk_bytes.len(),
    "vk_blake3": vk_blake3,
    "vk_b2m16": vk_b2m16,
    "vk_digest_64": vk_digest_64_hex,
    "vk_auth_64": vk_auth_64_hex,
    "fits_hop3_ram_layout": true,
    "stats": {
      "n_circ": stats.n_circ,
      "total_nodes": stats.total_nodes,
      "total_consts": stats.total_consts,
      "total_zeros": stats.total_zeros,
      "total_lookups": stats.total_lookups,
      "total_lookup_args": stats.total_lookup_args,
      "max_width": stats.max_width,
      "mats": stats.mats,
      "pinned": stats.pinned,
      "claimed": stats.claimed,
      "max_open": stats.max_open,
      "max_leaf_vals": stats.max_leaf_vals,
      "total_opened_cols_per_query": stats.total_opened_cols_per_query,
      "num_claims": stats.num_claims,
      "total_claim_vals": stats.total_claim_vals,
      "final_poly_len": stats.final_poly_len,
      "num_queries": stats.num_queries,
      "fri_rounds": stats.fri_rounds,
      "circuit_log_heights": stats.circuit_log_heights,
      "circuit_names": stats.circuit_names,
    }
  });
  println!(
    "{}",
    serde_json::to_string_pretty(&out_json).map_err(|e| e.to_string())?
  );
  Ok(())
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn hop25_requires_the_exported_program_and_exact_claim_abi() {
    let digest = blake3::hash(b"fixed-hop").to_hex().to_string();
    let other = blake3::hash(b"other").to_hex().to_string();
    let mut row = vec![0; 20];
    row[0] = 1;
    let good = Tiling2ClaimShape { shard_width: 20, request_template: vec![row.clone()] };
    let check = |shape: &Tiling2ClaimShape| {
      check_hop25_binding(shape, Some(&digest), &digest)
    };
    check(&good).unwrap();
    for pin in [None, Some(""), Some(other.as_str())] {
      assert!(check_hop25_binding(&good, pin, &digest).is_err());
    }
    for width in [16, 17, 19, 21] {
      let mut bad = good.clone();
      bad.shard_width = width;
      assert!(check(&bad).is_err());
      let mut bad = good.clone();
      bad.request_template[0].resize(width, 0);
      assert!(check(&bad).is_err());
    }
    for requests in [vec![], vec![row.clone(), row]] {
      let mut bad = good.clone();
      bad.request_template = requests;
      assert!(check(&bad).is_err());
    }
    for i in 0..20 {
      let mut bad = good.clone();
      bad.request_template[0][i] ^= 1;
      assert!(check(&bad).is_err());
    }
  }

  #[test]
  fn hop25_size_rejects_zero_dimensions_before_loading_the_trace() {
    for option in ["--width", "--shards"] {
      let err = run_hop25_size([option, "0"].into_iter().map(str::to_owned)).unwrap_err();
      assert!(err.contains("must be positive"));
    }
  }

  #[test]
  fn hop25_size_counts_narrow_caps_once_per_shard() {
    // Match build_option_b_a1d_fixture in stark-shrinker/tests/tiling2_v7.rs:
    // verify_root has 23 columns and two template rows at W = 20.
    let estimate = |total: usize, shards: usize| {
      let cap = total.div_ceil(shards);
      let entry = (HOP25_ENTRYPOINT.to_owned(), 1, 23, cap);
      estimate_narrow_shard(&[entry], HOP25_DEFAULT_WIDTH)
    };
    assert_eq!(estimate(8192, 2), (8192, 13));
    assert_eq!(estimate(256, 1), (512, 9));
    // Four copies each need room for 257 instances after rounding up.
    assert_eq!(estimate(1025, 4), (514, 10));
  }

  #[test]
  fn digest64_to_16_u32_vals_matches_le_limbs() {
    let mut dig = [0u8; 64];
    for (i, b) in dig.iter_mut().enumerate() {
      *b = u8::try_from((i * 7 + 3) & 0xFF).unwrap();
    }
    let vals = digest64_to_16_u32_vals(&dig);
    for i in 0..16 {
      let expected = u32::from_le_bytes(dig[4 * i..4 * i + 4].try_into().unwrap());
      assert_eq!(vals[i].as_canonical_u64(), u64::from(expected));
    }
  }

  #[test]
  fn hop25_narrow_claims_binds_inner_claims_deterministically() {
    let inner = vec![vec![Val::from_u64(42), Val::from_u64(7)]];
    let inner_bytes = encode_v7_claims_bytes(&inner);
    let (h25_bytes, inner_dig, h25_dig) =
      hop25_narrow_claims_from_inner_claims(1, &inner_bytes).unwrap();
    let decoded = decode_v7_claims_bytes(&h25_bytes).unwrap();
    assert_eq!(decoded.len(), 1);
    assert_eq!(decoded[0].len(), 20);
    assert_eq!(decoded[0][0].as_canonical_u64(), 1);
    assert_eq!(decoded[0][17..20], [Val::ZERO, Val::ZERO, Val::ZERO]);
    assert_eq!(inner_dig, v7_claim_digest_64(&inner));
    assert_eq!(h25_dig, v7_claim_digest_64(&decoded));

    // Flipping 1 bit in inner claims changes BOTH inner_dig and h25_dig!
    let inner2 = vec![vec![Val::from_u64(42), Val::from_u64(8)]];
    let inner2_bytes = encode_v7_claims_bytes(&inner2);
    let (_, inner_dig2, h25_dig2) =
      hop25_narrow_claims_from_inner_claims(1, &inner2_bytes).unwrap();
    assert_ne!(inner_dig, inner_dig2);
    assert_ne!(h25_dig, h25_dig2);
  }
}

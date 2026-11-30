//! Zero-panic Lean FFI bridge for Endpoint 1 native `Fp^3` STARK shrinking
//! (`--stark-128` transparent `v6` and `--stark-128-zk` hiding `v6-zk`).
//!
//! - `rs_stark_shrinker_shrink_fixed_root` / `rs_stark_shrinker_verify_fixed_root`:
//!   the default 1-circuit Plonkish shrinker (`IXSTARK6\0` v2).
//! - `rs_stark_shrinker_shrink` / `rs_stark_shrinker_verify`: the standalone
//!   `.ixa` Aiur shrinker (`IXSTARK6\0` v1); `rs_stark_shrinker_verify` also
//!   accepts v3 envelopes.
//! - `rs_stark_shrinker_shrink_aiur` / `rs_stark_shrinker_verify_aiur`: the
//!   opt-in Lean-compiled Aiur shrinker (`IXSTARK6\0` v3).

use aiur::trace::stark::{
  BatchProof as AiurBatchProof, VerifyingKey as AiurVerifyingKey,
};
use ix_proof_compression::pipeline::FixedRoot;
use lean_ffi::object::{
  LeanBorrowed, LeanByteArray, LeanIOResult, LeanOwned, LeanString,
};
use stark_shrinker::{
  AIUR_COMPACT_PARAMS, AIUR_DEFAULT_PARAMS, AIUR_FAST_PARAMS,
  AIUR_WIDE_ENVELOPE_VERSION, AiurShrinkerOptions, COMPACT_PARAMS,
  CompiledVerifier, DEFAULT_PARAMS, Hop1Layout, MAX_PLONKISH_HOPS,
  OuterFriParams, PlonkishCircuitVerifier, PlonkishOptions, StarkShrinker,
  WideExportTool, decode_single_claim_bytes,
  envelope::{ENVELOPE_VERSION, ShrinkMode, envelope_version},
  hash_publics, peek_plonkish_header,
  plonkish::{ENDPOINT1_PROFILES, admitted_profile},
  shrink_aiur_1hop_with_package, shrink_aiur_2hop_with_packages,
  shrink_fixed_root, verify_aiur_with_package, verify_v1_pinned,
};
use stark_verifier::compress_wrap::{LayoutConfig, WideExporter};
use std::path::{Path, PathBuf};

fn parse_digest32(
  label: &str,
  bytes: &LeanByteArray<LeanBorrowed<'_>>,
) -> Result<[u8; 32], String> {
  let slice = bytes.as_bytes();
  slice.try_into().map_err(|err| {
    format!("{label} must be exactly 32 bytes (got {}): {err}", slice.len())
  })
}

fn load_pinned_verifier(
  verifier_artifact: &LeanString<LeanBorrowed<'_>>,
  expected_artifact_digest: &LeanByteArray<LeanBorrowed<'_>>,
) -> Result<CompiledVerifier, String> {
  let expected = parse_digest32(
    "expected verifier artifact digest",
    expected_artifact_digest,
  )?;
  let path = verifier_artifact.to_string();
  let compiled = CompiledVerifier::from_package_path(Path::new(&path))?;
  if compiled.artifact_digest() != &expected {
    return Err(format!(
      "verifier artifact digest mismatch: pinned {} != loaded {}",
      blake3::Hash::from_bytes(expected).to_hex(),
      blake3::Hash::from_bytes(*compiled.artifact_digest()).to_hex()
    ));
  }
  Ok(compiled)
}

/// Check the BLAKE3 digest of the file at `path` against `expected_bytes`.
///
/// An empty pin is accepted (the artifact is then trusted as the local file it
/// names) and a warning is printed; any non-empty pin must be exactly 32 bytes
/// and equal the loaded file's digest.
fn check_artifact_pin(
  label: &str,
  path: &Path,
  expected_bytes: &[u8],
) -> Result<(), String> {
  if expected_bytes.is_empty() {
    eprintln!(
      "warning: {label} artifact {} is not pinned by digest",
      path.display()
    );
    return Ok(());
  }
  let expected: [u8; 32] = expected_bytes.try_into().map_err(|err| {
    format!(
      "{label} artifact digest must be 0 or 32 bytes (got {}): {err}",
      expected_bytes.len()
    )
  })?;
  let raw = std::fs::read(path)
    .map_err(|e| format!("reading {label} artifact {}: {e}", path.display()))?;
  let actual = *blake3::hash(&raw).as_bytes();
  if actual != expected {
    return Err(format!(
      "{label} artifact digest mismatch for {}: pinned {} != loaded {}",
      path.display(),
      blake3::Hash::from_bytes(expected).to_hex(),
      blake3::Hash::from_bytes(actual).to_hex()
    ));
  }
  Ok(())
}

const fn aiur_outer_params(compact: bool, fast_pow: bool) -> OuterFriParams {
  if compact {
    AIUR_COMPACT_PARAMS
  } else if fast_pow {
    AIUR_FAST_PARAMS
  } else {
    AIUR_DEFAULT_PARAMS
  }
}

fn fast_pow_requested() -> bool {
  matches!(
    std::env::var("IX_AIUR_SHRINK_FAST_POW").as_deref(),
    Ok("1" | "true" | "TRUE")
  )
}

/// The `wide_export` tool named by `bin`/`cache`, else by `IX_WIDE_EXPORT` /
/// `IX_WIDE_EXPORT_CACHE`, else none (standalone Rust lowering).
fn resolve_wide_exporter(
  bin: &str,
  cache: &str,
) -> Result<Option<WideExportTool>, String> {
  if !bin.is_empty() && !cache.is_empty() {
    let bin_path = PathBuf::from(bin);
    if bin_path.is_file() {
      return Ok(Some(WideExportTool {
        binary: bin_path,
        cache: PathBuf::from(cache),
      }));
    }
    return Err(format!(
      "wide_export binary not found at {}; build MultiStark wide_export or unset IX_WIDE_EXPORT",
      bin_path.display()
    ));
  }
  if std::env::var_os("IX_WIDE_EXPORT").is_some()
    || std::env::var_os("IX_WIDE_EXPORT_CACHE").is_some()
  {
    return Ok(Some(WideExportTool::from_env()?));
  }
  Ok(None)
}

/// A Hop-1 layout from `path`, either a versioned [`LayoutConfig`] or a bare
/// [`Hop1Layout`]; `None` when `path` is empty.
fn load_hop1_layout(path: &str) -> Result<Option<Hop1Layout>, String> {
  if path.is_empty() {
    return Ok(None);
  }
  let bytes = std::fs::read(path)
    .map_err(|e| format!("reading Hop-1 layout {path}: {e}"))?;
  if let Ok(cfg) = serde_json::from_slice::<LayoutConfig>(&bytes) {
    return Ok(Some(cfg.layout));
  }
  let layout: Hop1Layout = serde_json::from_slice(&bytes)
    .map_err(|e| format!("parsing Hop-1 layout {path}: {e}"))?;
  Ok(Some(layout))
}

#[allow(clippy::too_many_arguments)]
fn verify_aiur_bytes(
  outer_path: &Path,
  hop1_path: Option<&Path>,
  hop1_layout_path: &str,
  envelope_bytes: &[u8],
  expected_inner: &[u8; 32],
  expected_claim: &[u8; 32],
  wide_export_bin: &str,
  wide_export_cache: &str,
) -> Result<String, String> {
  let hop1_layout = load_hop1_layout(hop1_layout_path)?;
  let exporter_tool =
    resolve_wide_exporter(wide_export_bin, wide_export_cache)?;
  let exporter_ref =
    exporter_tool.as_ref().map(|tool| tool as &dyn WideExporter);
  let report = verify_aiur_with_package(
    outer_path,
    hop1_path,
    hop1_layout.as_ref(),
    envelope_bytes,
    None,
    Some(expected_inner),
    Some(expected_claim),
    &AiurShrinkerOptions::default(),
    exporter_ref,
  )?;
  Ok(report.banner())
}

/// Shrink an inner Protocol `v6` proof (e.g., an `IXAGGR2` `CheckEnv` or
/// `Catalog` aggregate root) into a self-verified `IXSTARK6\0` v3 envelope
/// using the Lean-compiled Aiur shrinker.
///
/// - Non-empty `hop1_artifact`: 2 hops (`CompressWrap` Hop 1, then the outer
///   `StarkShrink` hop under `OuterFriParams`).
/// - Empty `hop1_artifact`: 1 hop verifying the inner proof directly.
/// - `wide_export_bin`/`wide_export_cache` (or `IX_WIDE_EXPORT` /
///   `IX_WIDE_EXPORT_CACHE`) select the Lean `WideExport` lowering.
///
/// `expected_outer_digest` and `expected_hop1_digest` pin the two packages
/// (empty means unpinned).
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
extern "C" fn rs_stark_shrinker_shrink_aiur(
  outer_artifact: LeanString<LeanBorrowed<'_>>,
  expected_outer_digest: LeanByteArray<LeanBorrowed<'_>>,
  hop1_artifact: LeanString<LeanBorrowed<'_>>,
  expected_hop1_digest: LeanByteArray<LeanBorrowed<'_>>,
  hop1_layout_path: LeanString<LeanBorrowed<'_>>,
  inner_vk: LeanByteArray<LeanBorrowed<'_>>,
  inner_claims: LeanByteArray<LeanBorrowed<'_>>,
  inner_proof: LeanByteArray<LeanBorrowed<'_>>,
  is_zk: bool,
  compact: bool,
  has_device: bool,
  device: u32,
  wide_export_bin: LeanString<LeanBorrowed<'_>>,
  wide_export_cache: LeanString<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  let result = (|| -> Result<Vec<u8>, String> {
    let outer_path_str = outer_artifact.to_string();
    let outer_path = Path::new(&outer_path_str);
    check_artifact_pin("outer", outer_path, expected_outer_digest.as_bytes())?;

    let device = if has_device {
      let d = i32::try_from(device).map_err(|err| {
        format!("GPU device index {device} exceeds i32::MAX: {err}")
      })?;
      Some(d)
    } else {
      None
    };

    let mode =
      if is_zk { ShrinkMode::Stark128Zk } else { ShrinkMode::Stark128 };
    let params = aiur_outer_params(compact, fast_pow_requested());
    let options = AiurShrinkerOptions::default();
    let exporter_tool = resolve_wide_exporter(
      &wide_export_bin.to_string(),
      &wide_export_cache.to_string(),
    )?;
    let exporter_ref =
      exporter_tool.as_ref().map(|tool| tool as &dyn WideExporter);

    let hop1_str = hop1_artifact.to_string();
    let output = if hop1_str.is_empty() {
      shrink_aiur_1hop_with_package(
        outer_path,
        inner_vk.as_bytes(),
        inner_claims.as_bytes(),
        inner_proof.as_bytes(),
        mode,
        params,
        options,
        device,
        exporter_ref,
      )?
    } else {
      let hop1_path = Path::new(&hop1_str);
      check_artifact_pin("Hop-1", hop1_path, expected_hop1_digest.as_bytes())?;
      let hop1_layout = load_hop1_layout(&hop1_layout_path.to_string())?;
      shrink_aiur_2hop_with_packages(
        hop1_path,
        hop1_layout.as_ref(),
        outer_path,
        inner_vk.as_bytes(),
        inner_claims.as_bytes(),
        inner_proof.as_bytes(),
        mode,
        params,
        options,
        device,
        exporter_ref,
      )?
    };
    eprintln!("{}", output.report.banner());
    eprintln!("  Breakdown : {}", output.breakdown.summary_line());
    Ok(output.envelope_bytes)
  })();
  match result {
    Ok(bytes) => LeanIOResult::ok(LeanByteArray::from_bytes(bytes.as_slice())),
    Err(err) => LeanIOResult::error_string(&err),
  }
}

/// Independently verify an `IXSTARK6\0` v3 Aiur shrunk proof envelope against
/// trusted local `.ixa` package(s), `expected_inner_vk_digest`, and
/// `expected_claim_digest`, returning the formatted honest trust & ZK banner.
///
/// The mode and outer FRI parameters must be an admitted v3 profile
/// (`AIUR_PROFILES`); `expected_outer_digest` / `expected_hop1_digest` pin the
/// packages (empty means unpinned).
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
extern "C" fn rs_stark_shrinker_verify_aiur(
  outer_artifact: LeanString<LeanBorrowed<'_>>,
  expected_outer_digest: LeanByteArray<LeanBorrowed<'_>>,
  hop1_artifact: LeanString<LeanBorrowed<'_>>,
  expected_hop1_digest: LeanByteArray<LeanBorrowed<'_>>,
  hop1_layout_path: LeanString<LeanBorrowed<'_>>,
  envelope: LeanByteArray<LeanBorrowed<'_>>,
  expected_inner_vk_digest: LeanByteArray<LeanBorrowed<'_>>,
  expected_claim_digest: LeanByteArray<LeanBorrowed<'_>>,
  wide_export_bin: LeanString<LeanBorrowed<'_>>,
  wide_export_cache: LeanString<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  let result = (|| -> Result<String, String> {
    let outer_path_str = outer_artifact.to_string();
    let outer_path = Path::new(&outer_path_str);
    check_artifact_pin("outer", outer_path, expected_outer_digest.as_bytes())?;
    let expected_inner =
      parse_digest32("expected inner VK digest", &expected_inner_vk_digest)?;
    let expected_claim =
      parse_digest32("expected claim digest", &expected_claim_digest)?;
    let hop1_str = hop1_artifact.to_string();
    let hop1_path = (!hop1_str.is_empty()).then(|| Path::new(&hop1_str));
    if let Some(path) = hop1_path {
      check_artifact_pin("Hop-1", path, expected_hop1_digest.as_bytes())?;
    }
    verify_aiur_bytes(
      outer_path,
      hop1_path,
      &hop1_layout_path.to_string(),
      envelope.as_bytes(),
      &expected_inner,
      &expected_claim,
      &wide_export_bin.to_string(),
      &wide_export_cache.to_string(),
    )
  })();
  match result {
    Ok(banner) => LeanIOResult::ok(LeanString::new(&banner)),
    Err(err) => LeanIOResult::error_string(&err),
  }
}

/// Shrink an inner Protocol `v6` proof (e.g., an `IXAGGR2` aggregate root) into
/// a self-verified `IXSTARK6\0` envelope using `--stark-128` (`is_zk = false`)
/// or `--stark-128-zk` (`is_zk = true`).
///
/// Logs the honest trust/ZK metadata banner to stderr and returns the canonical
/// `IXSTARK6\0` envelope bytes.
#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_shrink(
  verifier_artifact: LeanString<LeanBorrowed<'_>>,
  expected_artifact_digest: LeanByteArray<LeanBorrowed<'_>>,
  inner_vk: LeanByteArray<LeanBorrowed<'_>>,
  inner_claims: LeanByteArray<LeanBorrowed<'_>>,
  inner_proof: LeanByteArray<LeanBorrowed<'_>>,
  is_zk: bool,
  compact: bool,
  has_device: bool,
  device: u32,
) -> LeanIOResult<LeanOwned> {
  let result = (|| -> Result<Vec<u8>, String> {
    let compiled =
      load_pinned_verifier(&verifier_artifact, &expected_artifact_digest)?;
    let device = if has_device {
      let d = i32::try_from(device).map_err(|err| {
        format!("GPU device index {device} exceeds i32::MAX: {err}")
      })?;
      Some(d)
    } else {
      None
    };
    let mode =
      if is_zk { ShrinkMode::Stark128Zk } else { ShrinkMode::Stark128 };
    let params = if compact { COMPACT_PARAMS } else { DEFAULT_PARAMS };
    let plan = compiled.trace_plan()?;
    let shrinker = StarkShrinker::new(&compiled, &plan, mode, params, device)?;
    let output = shrinker.shrink(
      inner_vk.as_bytes(),
      inner_claims.as_bytes(),
      inner_proof.as_bytes(),
    )?;
    eprintln!("{}", output.report.banner());
    Ok(output.envelope_bytes)
  })();
  match result {
    Ok(bytes) => LeanIOResult::ok(LeanByteArray::from_bytes(bytes.as_slice())),
    Err(err) => LeanIOResult::error_string(&err),
  }
}

/// Independently verify an `IXSTARK6\0` v1 or v3 Aiur shrunk proof envelope
/// against a pinned artifact, `expected_inner_vk_digest`, and
/// `expected_claim_digest`, returning the formatted honest trust & ZK banner.
///
/// - v1: `verifier_artifact` is the `MultiStark::verify_multi_stark_proof`
///   package and must hash to `expected_artifact_digest`.
/// - v3: the outer `StarkShrink` package is `IX_STARK_SHRINK_ARTIFACT` when
///   set, else `verifier_artifact`; it must hash to a non-empty
///   `expected_artifact_digest`. A 2-hop envelope's `CompressWrap` package is
///   `IX_COMPRESS_WRAP_ARTIFACT` (with optional `IX_COMPRESS_WRAP_LAYOUT`),
///   which is not pinned here; use `rs_stark_shrinker_verify_aiur` to pin it.
#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_verify(
  verifier_artifact: LeanString<LeanBorrowed<'_>>,
  expected_artifact_digest: LeanByteArray<LeanBorrowed<'_>>,
  envelope: LeanByteArray<LeanBorrowed<'_>>,
  expected_inner_vk_digest: LeanByteArray<LeanBorrowed<'_>>,
  expected_claim_digest: LeanByteArray<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  let result = (|| -> Result<String, String> {
    let envelope_bytes = envelope.as_bytes();
    let expected_inner =
      parse_digest32("expected inner VK digest", &expected_inner_vk_digest)?;
    let expected_claim =
      parse_digest32("expected claim digest", &expected_claim_digest)?;
    match envelope_version(envelope_bytes)? {
      ENVELOPE_VERSION => {
        let compiled =
          load_pinned_verifier(&verifier_artifact, &expected_artifact_digest)?;
        // Mode and parameters must be a shipped v1 profile; the backend is
        // built from that constant, not from the envelope.
        let report = verify_v1_pinned(
          &compiled,
          envelope_bytes,
          &expected_inner,
          &expected_claim,
        )?;
        Ok(report.banner())
      },
      AIUR_WIDE_ENVELOPE_VERSION => {
        let outer_path = match std::env::var("IX_STARK_SHRINK_ARTIFACT") {
          Ok(p) if !p.is_empty() => PathBuf::from(p),
          _ => PathBuf::from(verifier_artifact.to_string()),
        };
        let pin = parse_digest32(
          "expected outer artifact digest",
          &expected_artifact_digest,
        )?;
        check_artifact_pin("outer", &outer_path, &pin)?;
        let hop1_path = std::env::var("IX_COMPRESS_WRAP_ARTIFACT")
          .ok()
          .filter(|s| !s.is_empty())
          .map(PathBuf::from);
        let hop1_layout =
          std::env::var("IX_COMPRESS_WRAP_LAYOUT").unwrap_or_default();
        verify_aiur_bytes(
          &outer_path,
          hop1_path.as_deref(),
          &hop1_layout,
          envelope_bytes,
          &expected_inner,
          &expected_claim,
          "",
          "",
        )
      },
      other => Err(format!(
        "unsupported IXSTARK6 envelope version {other} for this verifier (expected {ENVELOPE_VERSION} or {AIUR_WIDE_ENVELOPE_VERSION}; v2 Plonkish envelopes use rs_stark_shrinker_verify_fixed_root)"
      )),
    }
  })();
  match result {
    Ok(banner) => LeanIOResult::ok(LeanString::new(&banner)),
    Err(err) => LeanIOResult::error_string(&err),
  }
}

const fn fixed_root_params(compact: bool) -> OuterFriParams {
  if compact {
    OuterFriParams::ULTRA_COMPACT_400KB_ZK
  } else {
    OuterFriParams::COMPACT_400KB_BALANCED
  }
}

fn shrink_fixed_root_with_params(
  inner_vk_bytes: &[u8],
  layout_bytes: &[u8],
  inner_proof_bytes: &[u8],
  expected_claim_bytes: &[u8],
  is_zk: bool,
  params: OuterFriParams,
  device: Option<i32>,
) -> Result<(Vec<u8>, String), String> {
  let inner_key = AiurVerifyingKey::from_bytes(inner_vk_bytes)
    .map_err(|e| format!("inner verifying key rejected: {e}"))?;
  let layout = FixedRoot::from_bytes(layout_bytes)
    .map_err(|e| format!("fixed root layout rejected: {e}"))?;
  let inner_proof = AiurBatchProof::from_bytes(inner_proof_bytes)
    .map_err(|e| format!("normalized root proof decode failed: {e}"))?;
  let canonical = inner_proof
    .to_bytes()
    .map_err(|e| format!("normalized root proof re-encode failed: {e}"))?;
  if canonical != inner_proof_bytes {
    return Err("noncanonical or trailing normalized root proof bytes".into());
  }
  let claim_vals = decode_single_claim_bytes(expected_claim_bytes)?;
  let mode = if is_zk { ShrinkMode::Stark128Zk } else { ShrinkMode::Stark128 };
  let (output, _verifier) = shrink_fixed_root(
    &inner_key,
    &layout,
    &inner_proof,
    &claim_vals,
    mode,
    params,
    PlonkishOptions::default(),
    device,
  )?;
  Ok((output.envelope_bytes, output.report.banner()))
}

/// Verify an Endpoint 1 v2 envelope as `ix verify` does: the outer FRI
/// parameters and mode come from [`ENDPOINT1_PROFILES`], the verifier's
/// constants, never from the envelope.
fn verify_fixed_root_bytes(
  inner_vk_bytes: &[u8],
  layout_bytes: &[u8],
  envelope_bytes: &[u8],
  expected_claim_bytes: &[u8],
) -> Result<String, String> {
  verify_fixed_root_bytes_admitting(
    inner_vk_bytes,
    layout_bytes,
    envelope_bytes,
    expected_claim_bytes,
    &ENDPOINT1_PROFILES,
  )
}

/// [`verify_fixed_root_bytes`] under an explicit list of admitted
/// `(mode, params)` profiles: the verifier is derived from the admitted
/// constant equal to the header; any other header is rejected first.
fn verify_fixed_root_bytes_admitting(
  inner_vk_bytes: &[u8],
  layout_bytes: &[u8],
  envelope_bytes: &[u8],
  expected_claim_bytes: &[u8],
  admitted: &[(ShrinkMode, OuterFriParams)],
) -> Result<String, String> {
  let header = peek_plonkish_header(envelope_bytes)?;
  let (mode, params) = admitted_profile(&header, admitted)?;
  if !(1..=MAX_PLONKISH_HOPS).contains(&header.hops) {
    return Err(format!(
      "FixedRoot Plonkish verifier expects 1..={MAX_PLONKISH_HOPS} hops (got {} hops)",
      header.hops
    ));
  }
  if !header.compact_encoding {
    return Err(
      "FixedRoot Plonkish verifier expects compact-v1 payload encoding".into(),
    );
  }
  let inner_key = AiurVerifyingKey::from_bytes(inner_vk_bytes)
    .map_err(|e| format!("inner verifying key rejected: {e}"))?;
  let layout = FixedRoot::from_bytes(layout_bytes)
    .map_err(|e| format!("fixed root layout rejected: {e}"))?;
  let claim_vals = decode_single_claim_bytes(expected_claim_bytes)?;
  let expected_inner_vk = layout.identity(&inner_key);
  let expected_claim = hash_publics(&claim_vals);
  let verifier = PlonkishCircuitVerifier::derive_fixed_root(
    &inner_key,
    &layout,
    mode,
    params,
    PlonkishOptions::default(),
  )?;
  if verifier.num_outer_circuits() != 1 {
    return Err(format!(
      "Endpoint 1 outer system must be one circuit (derived {})",
      verifier.num_outer_circuits()
    ));
  }
  let report = verifier.verify_report(
    envelope_bytes,
    &claim_vals,
    &expected_inner_vk,
    &expected_claim,
  )?;
  Ok(report.banner())
}

/// Shrink a normalized `FixedRoot` Protocol `v6` aggregate root into a compact
/// `~400 KiB` 1-circuit Plonkish `IXSTARK6\0` v2 envelope using `--stark-128`
/// (`is_zk = false`) or `--stark-128-zk` (`is_zk = true`).
///
/// Uses `OuterFriParams::COMPACT_400KB_BALANCED` by default and
/// `OuterFriParams::ULTRA_COMPACT_400KB_ZK` when `compact = true`.
/// Logs the honest trust/ZK metadata banner to stderr and returns the canonical
/// `IXSTARK6\0` v2 envelope bytes.
#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_shrink_fixed_root(
  inner_vk: LeanByteArray<LeanBorrowed<'_>>,
  layout_bytes: LeanByteArray<LeanBorrowed<'_>>,
  inner_proof: LeanByteArray<LeanBorrowed<'_>>,
  expected_claim: LeanByteArray<LeanBorrowed<'_>>,
  is_zk: bool,
  compact: bool,
  has_device: bool,
  device: u32,
) -> LeanIOResult<LeanOwned> {
  let result = (|| -> Result<Vec<u8>, String> {
    let device = if has_device {
      let d = i32::try_from(device).map_err(|err| {
        format!("GPU device index {device} exceeds i32::MAX: {err}")
      })?;
      Some(d)
    } else {
      None
    };
    let (envelope_bytes, banner) = shrink_fixed_root_with_params(
      inner_vk.as_bytes(),
      layout_bytes.as_bytes(),
      inner_proof.as_bytes(),
      expected_claim.as_bytes(),
      is_zk,
      fixed_root_params(compact),
      device,
    )?;
    eprintln!("{banner}");
    Ok(envelope_bytes)
  })();
  match result {
    Ok(bytes) => LeanIOResult::ok(LeanByteArray::from_bytes(bytes.as_slice())),
    Err(err) => LeanIOResult::error_string(&err),
  }
}

/// Independently verify a compact 1-circuit Plonkish `IXSTARK6\0` v2 envelope
/// against the trusted aggregate `inner_vk`, release `FixedRoot` layout bytes,
/// and serialized `expected_claim` statement (no `.ixa` recursive verifier
/// artifact required), returning the formatted honest trust & ZK banner.
#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_verify_fixed_root(
  inner_vk: LeanByteArray<LeanBorrowed<'_>>,
  layout_bytes: LeanByteArray<LeanBorrowed<'_>>,
  envelope: LeanByteArray<LeanBorrowed<'_>>,
  expected_claim: LeanByteArray<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  let result = verify_fixed_root_bytes(
    inner_vk.as_bytes(),
    layout_bytes.as_bytes(),
    envelope.as_bytes(),
    expected_claim.as_bytes(),
  );
  match result {
    Ok(banner) => LeanIOResult::ok(LeanString::new(&banner)),
    Err(err) => LeanIOResult::error_string(&err),
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use aiur::trace::stark::MEMSEG;
  use multi_stark::{
    batch::{BatchMessage, ShardInput},
    expr::Expr,
    lookup::Lookup,
    p3_field::PrimeCharacteristicRing,
    p3_matrix::dense::RowMajorMatrix,
    system::{CircuitInputs, System, SystemWitness},
    types::{
      CommitmentParameters, FriParameters, GoldilocksBlake3V6Config, Val,
    },
  };

  fn fixed_root_fixture_bytes() -> (Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>) {
    let cp = CommitmentParameters { log_blowup: 4, cap_height: 0 };
    let fp = FriParameters {
      log_final_poly_len: 0,
      max_log_arity: 1,
      num_queries: 66,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 20,
    };
    let channel = Val::from_u64(MEMSEG);
    let (system, pk) = System::new(
      GoldilocksBlake3V6Config::new(cp, fp),
      [(2usize, 4usize), (1, 2)].into_iter().map(|(width, height)| {
        CircuitInputs {
          main_width: width + 3,
          preprocessed: Some(RowMajorMatrix::new_col(vec![Val::ZERO; height])),
          lookups: vec![
            Lookup::pull(
              if width == 2 { Expr::main(2) } else { Val::ZERO.into() },
              vec![Expr::main(0), Expr::main(1)],
            ),
            Lookup::push(
              Expr::main(2),
              vec![
                channel.into(),
                Val::from_usize(width).into(),
                Val::ZERO.into(),
              ],
            ),
            Lookup::pull(
              Expr::main(2),
              vec![
                channel.into(),
                Val::from_usize(width).into(),
                Expr::main(3),
              ],
            ),
          ],
          ..Default::default()
        }
      }),
    );
    let vk_bytes = stark_key::to_bytes(&system, cp, fp);
    let layout = FixedRoot::new(vec![2, 1], vec![(1, 1), (2, 0)], 2).unwrap();
    let expected = vec![Val::from_u32(19), Val::from_u32(39)];
    let messages = [(1u32, 2u32), (2, 4)]
      .into_iter()
      .flat_map(|(width, end)| {
        [
          BatchMessage::pull(vec![channel, Val::from_u32(width), Val::ZERO]),
          BatchMessage::push(vec![
            channel,
            Val::from_u32(width),
            Val::from_u32(end),
          ]),
        ]
      })
      .collect();
    let traces = [(2usize, 4u32, 4usize), (1, 2, 2)]
      .into_iter()
      .map(|(width, end, height)| {
        let row_width = width + 3;
        let mut values = vec![Val::ZERO; row_width * height];
        values[..4].copy_from_slice(&[
          expected[0],
          expected[1],
          Val::ONE,
          Val::from_u32(end),
        ]);
        RowMajorMatrix::new(values, row_width)
      })
      .collect();
    let proof = system.prove_batch(
      &pk,
      vec![ShardInput {
        claims: vec![expected.clone()],
        witness: SystemWitness::from_stage_1(traces, &system),
      }],
      messages,
    );
    let proof_bytes = proof.to_bytes().unwrap();
    let claim_bytes =
      stark_verifier::claims_bytes(std::slice::from_ref(&expected));
    (vk_bytes, layout.to_bytes(), proof_bytes, claim_bytes)
  }

  #[test]
  fn fixed_root_ffi_params_select_c2_profiles() {
    assert_eq!(
      fixed_root_params(false),
      OuterFriParams::COMPACT_400KB_BALANCED
    );
    assert_eq!(fixed_root_params(true), OuterFriParams::ULTRA_COMPACT_400KB_ZK);
  }

  #[test]
  fn aiur_ffi_params_select_expected_profiles() {
    assert_eq!(
      aiur_outer_params(false, false),
      OuterFriParams::COMPACT_400KB_BALANCED
    );
    assert_eq!(
      aiur_outer_params(false, true),
      OuterFriParams::COMPACT_400KB_FAST
    );
    assert_eq!(
      aiur_outer_params(true, false),
      OuterFriParams::ULTRA_COMPACT_400KB_ZK
    );
    assert_eq!(
      aiur_outer_params(true, true),
      OuterFriParams::ULTRA_COMPACT_400KB_ZK
    );
  }

  #[test]
  fn aiur_ffi_artifact_pin_rejects_mismatch_and_bad_length() {
    let dir = std::env::temp_dir()
      .join(format!("ix-ffi-aiur-pin-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("outer.ixa");
    std::fs::write(&path, b"outer package bytes").unwrap();
    let good = *blake3::hash(b"outer package bytes").as_bytes();
    check_artifact_pin("outer", &path, &good).unwrap();
    check_artifact_pin("outer", &path, &[]).unwrap();
    let mut bad = good;
    bad[0] ^= 1;
    assert!(check_artifact_pin("outer", &path, &bad).is_err());
    assert!(check_artifact_pin("outer", &path, &good[..31]).is_err());
    std::fs::remove_dir_all(&dir).ok();
  }

  #[test]
  fn fixed_root_ffi_v2_roundtrip_and_negative_controls() {
    let (vk_bytes, layout_bytes, proof_bytes, claim_bytes) =
      fixed_root_fixture_bytes();

    // Production 128-bit floor for both v6 and v6-zk (lb=3 >= 3, 129.13b Johnson,
    // 82.25b CertiFRI UD, 245b conjectured, 8-ary FRI, lfp=8): keeps the 2^20-row
    // FixedRoot FFI roundtrip well within 61.8 GiB CI runners (production preset
    // selection is checked separately in `fixed_root_ffi_params_select_c2_profiles`).
    let test_params = OuterFriParams {
      log_blowup: 3,
      num_queries: 75,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 20,
      cap_height: 0,
      max_log_arity: 3,
      log_final_poly_len: 8,
    };

    // Noncanonical trailing byte on normalized inner proof is rejected fail-closed.
    let mut trailing_proof = proof_bytes.clone();
    trailing_proof.push(0);
    assert!(
      shrink_fixed_root_with_params(
        &vk_bytes,
        &layout_bytes,
        &trailing_proof,
        &claim_bytes,
        false,
        test_params,
        None,
      )
      .is_err()
    );

    // Capped / higher-arity shapes (cap 4 / 8-ary, cap 12 / 16-ary) can no
    // longer be produced: the floor runs on the real values.
    for (cap_height, max_log_arity) in [(4, 3), (12, 4)] {
      let err = shrink_fixed_root_with_params(
        &vk_bytes,
        &layout_bytes,
        &proof_bytes,
        &claim_bytes,
        false,
        OuterFriParams { cap_height, max_log_arity, ..test_params },
        None,
      )
      .expect_err("shrank under a capped outer shape");
      assert!(err.contains("cap_height"), "{err}");
    }

    let test_profiles = [
      (ShrinkMode::Stark128, test_params),
      (ShrinkMode::Stark128Zk, test_params),
    ];
    for (is_zk, expected_tag) in [(false, "NON-ZK"), (true, "BLINDED")] {
      let (env_bytes, shrink_banner) = shrink_fixed_root_with_params(
        &vk_bytes,
        &layout_bytes,
        &proof_bytes,
        &claim_bytes,
        is_zk,
        test_params,
        None,
      )
      .unwrap();
      assert!(shrink_banner.contains(expected_tag));
      assert_eq!(
        u16::from_le_bytes([env_bytes[9], env_bytes[10]]),
        stark_shrinker::PLONKISH_ENVELOPE_VERSION
      );

      let verify_banner = verify_fixed_root_bytes_admitting(
        &vk_bytes,
        &layout_bytes,
        &env_bytes,
        &claim_bytes,
        &test_profiles,
      )
      .unwrap();
      assert!(verify_banner.contains(expected_tag));
      assert!(verify_banner.contains("1 outer circuit(s)"));

      // `ix verify`'s entry admits only the shipped profiles, so this
      // honest envelope under a test profile is rejected there.
      let err = verify_fixed_root_bytes(
        &vk_bytes,
        &layout_bytes,
        &env_bytes,
        &claim_bytes,
      )
      .unwrap_err();
      assert!(err.contains("not an admitted Endpoint 1 profile"), "{err}");

      // A header rewritten to a shipped profile no longer matches its proof.
      let mut relabelled =
        stark_shrinker::PlonkishEnvelope::from_bytes(&env_bytes).unwrap();
      relabelled.header.params = fixed_root_params(false);
      relabelled.header.min_log_degree =
        u16::try_from(relabelled.header.mode.expected_min_log_degree(
          relabelled.header.params.num_queries,
          relabelled.header.params.max_log_arity,
        ))
        .unwrap();
      assert!(
        verify_fixed_root_bytes(
          &vk_bytes,
          &layout_bytes,
          &relabelled.to_bytes().unwrap(),
          &claim_bytes,
        )
        .is_err()
      );

      // Wrong expected claim rejected fail-closed.
      let wrong_claim = stark_verifier::claims_bytes(&[vec![
        Val::from_u32(20),
        Val::from_u32(39),
      ]]);
      assert!(
        verify_fixed_root_bytes_admitting(
          &vk_bytes,
          &layout_bytes,
          &env_bytes,
          &wrong_claim,
          &test_profiles,
        )
        .is_err()
      );

      // Tampered layout rejected fail-closed.
      let mut bad_layout = layout_bytes.clone();
      bad_layout[0] ^= 1;
      assert!(
        verify_fixed_root_bytes_admitting(
          &vk_bytes,
          &bad_layout,
          &env_bytes,
          &claim_bytes,
          &test_profiles,
        )
        .is_err()
      );

      // v1 envelope version rejected by v2 verifier.
      let mut v1_like = env_bytes.clone();
      v1_like[9..11].copy_from_slice(&1u16.to_le_bytes());
      assert!(
        verify_fixed_root_bytes_admitting(
          &vk_bytes,
          &layout_bytes,
          &v1_like,
          &claim_bytes,
          &test_profiles,
        )
        .is_err()
      );
    }
  }

  /// Honest envelopes under the shipped presets (`--stark-128` default,
  /// `--stark-128-zk --compact`) verify through `ix verify`'s entry, which
  /// admits only the shipped profiles.
  #[test]
  #[ignore = "proves two lb=4 FixedRoot envelopes: 813 s and 62.0 GB peak RSS \
              at 16 threads, beyond the 61.8 GiB CI runner; run with \
              --ignored on a larger host"]
  fn fixed_root_ffi_release_profiles_verify() {
    let (vk_bytes, layout_bytes, proof_bytes, claim_bytes) =
      fixed_root_fixture_bytes();
    for (is_zk, compact) in [(false, false), (true, true)] {
      let (env_bytes, _) = shrink_fixed_root_with_params(
        &vk_bytes,
        &layout_bytes,
        &proof_bytes,
        &claim_bytes,
        is_zk,
        fixed_root_params(compact),
        None,
      )
      .unwrap();
      let banner = verify_fixed_root_bytes(
        &vk_bytes,
        &layout_bytes,
        &env_bytes,
        &claim_bytes,
      )
      .unwrap();
      assert!(banner.contains("1 outer circuit(s)"), "{banner}");
      assert!(banner.contains("cap=0"), "{banner}");
      eprintln!("{banner}");
    }
  }

  #[test]
  fn shipped_presets_are_the_admitted_endpoint1_profiles() {
    for mode in [ShrinkMode::Stark128, ShrinkMode::Stark128Zk] {
      for compact in [false, true] {
        assert!(
          ENDPOINT1_PROFILES.contains(&(mode, fixed_root_params(compact))),
          "{mode:?} compact={compact}"
        );
      }
    }
    assert_eq!(ENDPOINT1_PROFILES.len(), 4);
  }
}

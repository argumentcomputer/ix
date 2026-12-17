//! Zero-panic Lean FFI bridge for Endpoint 1 native `Fp^3` STARK shrinking
//! (`--stark-128` transparent `v6` and `--stark-128-zk` hiding `v6-zk`).
//!
//! - `rs_stark_shrinker_shrink_aiur` / `rs_stark_shrinker_verify_aiur`: the
//!   Lean-compiled Aiur shrinker (`IXSTARK6\0` v3), checked against the
//!   `shrinker` pins of `tools/formal-aiur.keys` unless development keys are
//!   requested; `rs_stark_shrinker_aiur_pins` derives those pins.

use lean_ffi::object::{
  LeanBorrowed, LeanByteArray, LeanIOResult, LeanOwned, LeanString,
};
use stark_shrinker::{
  AIUR_COMPACT_PARAMS, AIUR_DEFAULT_PARAMS, AIUR_FAST_PARAMS,
  AIUR_LB5_COMPACT_PARAMS, AIUR_LB5_DEFAULT_PARAMS, AIUR_LB5_FAST_PARAMS,
  AiurEntrypoint, AiurKeys, AiurPackages, AiurPins, AiurProveConfig,
  AiurShrinkVerifyReport, AiurShrinkerOptions, COMPRESS_WRAP_ENTRYPOINT,
  DEFAULT_TILING2_LOOKUP_GROUP_SIZE, FIXED_HOP_PINNED_ENTRYPOINT,
  FIXED_HOP_ROOT_ENTRYPOINT, Hop1Layout, HopPin, InnerProof,
  LazyIntermediateHopSpec, OuterFriParams, OuterProofInputs, Tiling2ClaimShape,
  Tiling2HopFiles, Tiling2PinnedVkArtifact, WideExportTool, aiur_profile_name,
  derive_aiur_pins, derive_tiling2_chain_artifacts_lazy,
  envelope::{ENTRYPOINT, ShrinkMode},
  read_package, shrink_aiur_1hop_with_package, shrink_aiur_2hop_with_packages,
  shrink_aiur_nhop_tiling2_lazy, tiling2_intermediate_hop_key,
  verify_aiur_tiling2_pinned_inputs, verify_aiur_with_package_inputs,
};
use stark_verifier::compress_wrap::{
  LayoutConfig, Statement, WideExporter, interpreter_allowed,
};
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

/// Read the `.ixa` package at `path` once, checking those bytes against
/// `expected_bytes`.
///
/// An empty pin is accepted only with development keys (the package is then
/// the local file it names); otherwise the pin must be exactly 32 bytes and
/// equal the BLAKE3 digest of the bytes returned.
fn read_pinned_package(
  label: &str,
  path: &Path,
  expected_bytes: &[u8],
  dev_keys: bool,
) -> Result<Vec<u8>, String> {
  if expected_bytes.is_empty() && dev_keys {
    return read_package(path, None)
      .map_err(|e| format!("{label} artifact: {e}"));
  }
  let expected: [u8; 32] = expected_bytes.try_into().map_err(|err| {
    format!(
      "{label} artifact digest must be 32 bytes (got {}): {err}",
      expected_bytes.len()
    )
  })?;
  read_package(path, Some(&expected))
    .map_err(|e| format!("{label} artifact: {e}"))
}

/// The shrinker pins of the pin file text `pins` (`tools/formal-aiur.keys`),
/// or `None` with development keys, in which case they are not read.
fn load_pins(pins: &str, dev_keys: bool) -> Result<Option<AiurPins>, String> {
  if dev_keys {
    return Ok(None);
  }
  AiurPins::parse(pins)
    .map(Some)
    .map_err(|e| format!("tools/formal-aiur.keys: {e}"))
}

fn keys_of(pins: Option<&AiurPins>) -> AiurKeys<'_> {
  pins.map_or(AiurKeys::Development, AiurKeys::Pinned)
}

/// Refuse custom packages, layouts and exporters unless development keys are
/// in use: the pinned configuration takes none of them.
fn require_dev_keys_for_custom_inputs(
  dev_keys: bool,
  inputs: &[(&str, &str)],
) -> Result<(), String> {
  if dev_keys {
    return Ok(());
  }
  match inputs.iter().find(|(_, value)| !value.is_empty()) {
    Some((label, value)) => Err(format!(
      "{label} {value} is used only with development keys (--dev-keys); the pinned shrinker configuration takes no custom artifacts or exporters"
    )),
    None => Ok(()),
  }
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

const fn aiur_tiling2_outer_params(
  compact: bool,
  fast_pow: bool,
) -> OuterFriParams {
  if compact {
    AIUR_LB5_COMPACT_PARAMS
  } else if fast_pow {
    AIUR_LB5_FAST_PARAMS
  } else {
    AIUR_LB5_DEFAULT_PARAMS
  }
}

fn aiur_outer_params_from_code(profile: u8) -> Result<OuterFriParams, String> {
  match profile {
    0 => Ok(aiur_outer_params(false, false)),
    1 => Ok(aiur_outer_params(true, false)),
    2 => Ok(aiur_outer_params(false, true)),
    other => Err(format!("invalid shrinker outer profile code {other}")),
  }
}

fn aiur_tiling2_outer_params_from_code(
  profile: u8,
) -> Result<OuterFriParams, String> {
  match profile {
    0 => Ok(aiur_tiling2_outer_params(false, false)),
    1 => Ok(aiur_tiling2_outer_params(true, false)),
    2 => Ok(aiur_tiling2_outer_params(false, true)),
    other => Err(format!("invalid shrinker outer profile code {other}")),
  }
}

fn device_index(has_device: bool, device: u32) -> Result<Option<i32>, String> {
  if !has_device {
    return Ok(None);
  }
  i32::try_from(device)
    .map(Some)
    .map_err(|err| format!("GPU device index {device} exceeds i32::MAX: {err}"))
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

/// Shrink an inner Protocol `v6` proof (e.g., an `IXAGGR2` `CheckEnv` or
/// `Catalog` aggregate root) into a self-verified `IXSTARK6\0` v3 envelope
/// using the Lean-compiled Aiur shrinker.
///
/// Without `dev_keys`, the shrink runs in the pinned configuration (1 hop,
/// `compiled-trace-v1`) over `outer_artifact`, which must hash to
/// `expected_outer_digest`, and the derived key must equal its `shrinker` pin
/// in `pins` (the text of `tools/formal-aiur.keys`) before anything is proved;
/// `hop1_artifact`, `hop1_layout_path` and the exporter must be empty.
///
/// With `dev_keys`, the pins are not read, an empty `expected_outer_digest`
/// leaves the package unpinned, and the envelope is marked as a development
/// proof:
/// - Non-empty `hop1_artifact`: 2 hops (`CompressWrap` Hop 1, then the outer
///   `StarkShrink` hop under `OuterFriParams`).
/// - Empty `hop1_artifact`: 1 hop verifying the inner proof directly.
/// - `wide_export_bin`/`wide_export_cache` (or `IX_WIDE_EXPORT` /
///   `IX_WIDE_EXPORT_CACHE`) select the Lean `WideExport` lowering.
#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_shrink_aiur(
  outer_artifact: LeanString<LeanBorrowed<'_>>,
  expected_outer_digest: LeanByteArray<LeanBorrowed<'_>>,
  hop1_artifact: LeanString<LeanBorrowed<'_>>,
  hop1_layout_path: LeanString<LeanBorrowed<'_>>,
  inner_vk: LeanByteArray<LeanBorrowed<'_>>,
  inner_claims: LeanByteArray<LeanBorrowed<'_>>,
  inner_proof: LeanByteArray<LeanBorrowed<'_>>,
  is_zk: bool,
  profile: u8,
  has_device: bool,
  device: u32,
  wide_export_bin: LeanString<LeanBorrowed<'_>>,
  wide_export_cache: LeanString<LeanBorrowed<'_>>,
  spill_dir: LeanString<LeanBorrowed<'_>>,
  pins: LeanString<LeanBorrowed<'_>>,
  dev_keys: bool,
) -> LeanIOResult<LeanOwned> {
  let result = (|| -> Result<Vec<u8>, String> {
    let hop1_str = hop1_artifact.to_string();
    let layout_str = hop1_layout_path.to_string();
    let wide_bin = wide_export_bin.to_string();
    let wide_cache = wide_export_cache.to_string();
    let spill_str = spill_dir.to_string();
    require_dev_keys_for_custom_inputs(
      dev_keys,
      &[
        ("Hop-1 artifact", &hop1_str),
        ("Hop-1 layout", &layout_str),
        ("wide_export binary", &wide_bin),
        ("wide_export cache", &wide_cache),
      ],
    )?;
    let pins = load_pins(&pins.to_string(), dev_keys)?;
    let outer = read_pinned_package(
      "outer",
      Path::new(&outer_artifact.to_string()),
      expected_outer_digest.as_bytes(),
      dev_keys,
    )?;
    let exporter_tool = if dev_keys {
      resolve_wide_exporter(&wide_bin, &wide_cache)?
    } else {
      None
    };
    let mut options = AiurShrinkerOptions {
      native_execute: Some(stark_shrinker::NativeExecuteHook(
        ix_prover::try_execute_native,
      )),
      allow_interpreter: interpreter_allowed(),
      ..AiurShrinkerOptions::default()
    };
    if !spill_str.is_empty() {
      options.spill_dir = Some(PathBuf::from(spill_str));
    }
    let config = AiurProveConfig {
      mode: if is_zk { ShrinkMode::Stark128Zk } else { ShrinkMode::Stark128 },
      params: aiur_outer_params_from_code(profile)?,
      options,
      device: device_index(has_device, device)?,
      exporter: exporter_tool.as_ref().map(|tool| tool as &dyn WideExporter),
      keys: keys_of(pins.as_ref()),
    };
    let inner = InnerProof {
      key: inner_vk.as_bytes(),
      claims: inner_claims.as_bytes(),
      proof: inner_proof.as_bytes(),
    };
    let run_shrink = || {
      if hop1_str.is_empty() {
        shrink_aiur_1hop_with_package(&outer, inner, &config)
      } else {
        let hop1 = read_package(Path::new(&hop1_str), None)
          .map_err(|e| format!("Hop-1 artifact: {e}"))?;
        let hop1_layout = load_hop1_layout(&layout_str)?;
        shrink_aiur_2hop_with_packages(
          &hop1,
          hop1_layout.as_ref(),
          &outer,
          inner,
          &config,
        )
      }
    };
    // Return freed allocator pages to OS MemAvailable before multi-stark sizes
    // host LDE spill headroom for the outer proof.
    ix_common::release_host_memory();
    let output = if crate::texray::enabled() {
      tracing_texray::examine(tracing::info_span!("aiur/shrink"))
        .in_scope(run_shrink)?
    } else {
      run_shrink()?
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
/// (`AIUR_PROFILES`). Without `dev_keys`, the envelope must be a pinned-key
/// proof of the pinned configuration, `outer_artifact` must hash to
/// `expected_outer_digest`, and the key derived from it must equal its
/// `shrinker` pin in `pins` (the text of `tools/formal-aiur.keys`); the Hop-1
/// and exporter arguments must be empty. With `dev_keys` the pins are not
/// read and the packages, layout and exporter are used as given (an empty
/// `expected_outer_digest` leaves the outer package unpinned).
#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_verify_aiur(
  outer_artifact: LeanString<LeanBorrowed<'_>>,
  expected_outer_digest: LeanByteArray<LeanBorrowed<'_>>,
  hop1_artifact: LeanString<LeanBorrowed<'_>>,
  hop1_layout_path: LeanString<LeanBorrowed<'_>>,
  envelope: LeanByteArray<LeanBorrowed<'_>>,
  expected_inner_vk_digest: LeanByteArray<LeanBorrowed<'_>>,
  expected_claim_digest: LeanByteArray<LeanBorrowed<'_>>,
  wide_export_bin: LeanString<LeanBorrowed<'_>>,
  wide_export_cache: LeanString<LeanBorrowed<'_>>,
  pins: LeanString<LeanBorrowed<'_>>,
  dev_keys: bool,
) -> LeanIOResult<LeanOwned> {
  match verify_aiur_inputs(
    &outer_artifact,
    &expected_outer_digest,
    &hop1_artifact,
    &hop1_layout_path,
    &envelope,
    &expected_inner_vk_digest,
    &expected_claim_digest,
    &wide_export_bin,
    &wide_export_cache,
    &pins,
    dev_keys,
  ) {
    Ok((report, _)) => LeanIOResult::ok(LeanString::new(&report.banner())),
    Err(err) => LeanIOResult::error_string(&err),
  }
}

/// [`rs_stark_shrinker_verify_aiur`], returning the banner and what an
/// independent verifier of the outer proof reads, as one byte string: the
/// banner after its length as a little-endian `u32`, then
/// `OuterProofInputs::to_bytes`.
#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_verify_aiur_inputs(
  outer_artifact: LeanString<LeanBorrowed<'_>>,
  expected_outer_digest: LeanByteArray<LeanBorrowed<'_>>,
  hop1_artifact: LeanString<LeanBorrowed<'_>>,
  hop1_layout_path: LeanString<LeanBorrowed<'_>>,
  envelope: LeanByteArray<LeanBorrowed<'_>>,
  expected_inner_vk_digest: LeanByteArray<LeanBorrowed<'_>>,
  expected_claim_digest: LeanByteArray<LeanBorrowed<'_>>,
  wide_export_bin: LeanString<LeanBorrowed<'_>>,
  wide_export_cache: LeanString<LeanBorrowed<'_>>,
  pins: LeanString<LeanBorrowed<'_>>,
  dev_keys: bool,
) -> LeanIOResult<LeanOwned> {
  let result = verify_aiur_inputs(
    &outer_artifact,
    &expected_outer_digest,
    &hop1_artifact,
    &hop1_layout_path,
    &envelope,
    &expected_inner_vk_digest,
    &expected_claim_digest,
    &wide_export_bin,
    &wide_export_cache,
    &pins,
    dev_keys,
  )
  .and_then(|(report, inputs)| {
    let banner = report.banner();
    let len = u32::try_from(banner.len())
      .map_err(|e| format!("banner too long: {e}"))?;
    let mut out = len.to_le_bytes().to_vec();
    out.extend_from_slice(banner.as_bytes());
    out.extend_from_slice(&inputs.to_bytes()?);
    Ok(out)
  });
  match result {
    Ok(bytes) => LeanIOResult::ok(LeanByteArray::from_bytes(bytes.as_slice())),
    Err(err) => LeanIOResult::error_string(&err),
  }
}

fn verify_aiur_inputs(
  outer_artifact: &LeanString<LeanBorrowed<'_>>,
  expected_outer_digest: &LeanByteArray<LeanBorrowed<'_>>,
  hop1_artifact: &LeanString<LeanBorrowed<'_>>,
  hop1_layout_path: &LeanString<LeanBorrowed<'_>>,
  envelope: &LeanByteArray<LeanBorrowed<'_>>,
  expected_inner_vk_digest: &LeanByteArray<LeanBorrowed<'_>>,
  expected_claim_digest: &LeanByteArray<LeanBorrowed<'_>>,
  wide_export_bin: &LeanString<LeanBorrowed<'_>>,
  wide_export_cache: &LeanString<LeanBorrowed<'_>>,
  pins: &LeanString<LeanBorrowed<'_>>,
  dev_keys: bool,
) -> Result<(AiurShrinkVerifyReport, OuterProofInputs), String> {
  let hop1_str = hop1_artifact.to_string();
  let layout_str = hop1_layout_path.to_string();
  let wide_bin = wide_export_bin.to_string();
  let wide_cache = wide_export_cache.to_string();
  require_dev_keys_for_custom_inputs(
    dev_keys,
    &[
      ("Hop-1 artifact", &hop1_str),
      ("Hop-1 layout", &layout_str),
      ("wide_export binary", &wide_bin),
      ("wide_export cache", &wide_cache),
    ],
  )?;
  let pins = load_pins(&pins.to_string(), dev_keys)?;
  let expected = Statement {
    key_digest: parse_digest32(
      "expected inner VK digest",
      expected_inner_vk_digest,
    )?,
    claims_digest: parse_digest32(
      "expected claim digest",
      expected_claim_digest,
    )?,
  };
  let outer = read_pinned_package(
    "outer",
    Path::new(&outer_artifact.to_string()),
    expected_outer_digest.as_bytes(),
    dev_keys,
  )?;
  let hop1 = if hop1_str.is_empty() {
    None
  } else {
    Some(
      read_package(Path::new(&hop1_str), None)
        .map_err(|e| format!("Hop-1 artifact: {e}"))?,
    )
  };
  let hop1_layout = load_hop1_layout(&layout_str)?;
  let exporter_tool = if dev_keys {
    resolve_wide_exporter(&wide_bin, &wide_cache)?
  } else {
    None
  };
  verify_aiur_with_package_inputs(
    AiurPackages {
      outer: &outer,
      hop1: hop1.as_deref(),
      hop1_layout: hop1_layout.as_ref(),
    },
    envelope.as_bytes(),
    None,
    &expected,
    &AiurShrinkerOptions::default(),
    exporter_tool.as_ref().map(|tool| tool as &dyn WideExporter),
    keys_of(pins.as_ref()),
  )
}

/// The `shrinker` lines of `tools/formal-aiur.keys`: the key of the pinned
/// shrinker configuration for every admitted profile, derived from
/// `outer_artifact`, which must hash to `expected_outer_digest`. CPU-only;
/// builds each profile's outer system without proving.
#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_aiur_pins(
  outer_artifact: LeanString<LeanBorrowed<'_>>,
  expected_outer_digest: LeanByteArray<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  let result = (|| -> Result<String, String> {
    let outer = read_pinned_package(
      "outer",
      Path::new(&outer_artifact.to_string()),
      expected_outer_digest.as_bytes(),
      false,
    )?;
    Ok(derive_aiur_pins(&outer, &AiurShrinkerOptions::default())?.render())
  })();
  match result {
    Ok(lines) => LeanIOResult::ok(LeanString::new(&lines)),
    Err(err) => LeanIOResult::error_string(&err),
  }
}

#[derive(serde::Deserialize)]
struct Tiling2BundleIntermediateJson {
  kind: String,
  package: String,
  #[serde(default)]
  package_blake3: Option<String>,
  #[serde(default)]
  fri: Option<String>,
  #[serde(default)]
  layout: Option<String>,
  #[serde(default)]
  layout_json: Option<String>,
  #[serde(default)]
  fixed_bin: Option<String>,
  #[serde(default)]
  tables_bin: Option<String>,
  #[serde(default)]
  lookup_group_size: Option<usize>,
}

#[derive(serde::Deserialize)]
struct Tiling2BundleOuterJson {
  package: String,
  #[serde(default)]
  package_blake3: Option<String>,
  layout_json: String,
  fixed_bin: String,
  #[serde(default)]
  tables_bin: Option<String>,
}

#[derive(serde::Deserialize)]
struct Tiling2BundleJson {
  version: u32,
  hops: u8,
  #[serde(default)]
  intermediate: Vec<Tiling2BundleIntermediateJson>,
  outer: Tiling2BundleOuterJson,
}

struct LazyTiling2Bundle {
  intermediate: Vec<LazyIntermediateHopSpec>,
  outer: Tiling2HopFiles,
}

fn resolve_bundle_file(dir: &Path, rel: &str) -> PathBuf {
  let p = Path::new(rel);
  if p.is_absolute() { p.to_path_buf() } else { dir.join(p) }
}

/// The certified fixed-hop source checks CertiFRI's one-claim Aiur profile.
/// Every row of the predecessor's public request becomes a separate claim.
#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_check_fixed_predecessor_layout(
  layout: LeanString<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  #[derive(serde::Deserialize)]
  struct PublicRequest {
    request: Vec<serde::de::IgnoredAny>,
  }
  let path = layout.to_string();
  let result = (|| -> Result<(), String> {
    let file = std::fs::File::open(&path).map_err(|e| e.to_string())?;
    let header: PublicRequest =
      serde_json::from_reader(std::io::BufReader::new(file)).map_err(|e| e.to_string())?;
    let rows = header.request.len();
    if rows != 1 {
      return Err(format!(
        "the layout emits {rows} public claim rows. A certified FixedHop predecessor needs one. \
         Export a layout wide enough for the whole public request (W20 for the 16-word entry)."
      ));
    }
    Ok(())
  })();
  match result {
    Ok(()) => LeanIOResult::ok(LeanOwned::box_usize(0)),
    Err(err) => LeanIOResult::error_string(&format!("fixed-hop predecessor {path}: {err}")),
  }
}

fn parse_optional_digest32(
  label: &str,
  expected_hex: Option<&str>,
) -> Result<Option<[u8; 32]>, String> {
  match expected_hex {
    Some(hex) => Ok(Some(parse_hex32_str(label, hex)?)),
    None => Ok(None),
  }
}

fn parse_bundle_fri(
  name: Option<&str>,
) -> Result<Option<OuterFriParams>, String> {
  match name.unwrap_or("binary") {
    "binary" => Ok(None),
    "balanced" => Ok(Some(AIUR_DEFAULT_PARAMS)),
    "fast" => Ok(Some(AIUR_FAST_PARAMS)),
    "compact" => Ok(Some(AIUR_COMPACT_PARAMS)),
    other => Err(format!(
      "unknown tiling2 bundle FRI preset `{other}` (expected binary, balanced, fast, or compact)"
    )),
  }
}

impl LazyTiling2Bundle {
  fn load(bundle_dir: &Path) -> Result<Self, String> {
    let manifest_path = bundle_dir.join("bundle.json");
    let manifest_text = std::fs::read_to_string(&manifest_path)
      .map_err(|e| format!("reading {}: {e}", manifest_path.display()))?;
    let doc: Tiling2BundleJson = serde_json::from_str(&manifest_text)
      .map_err(|e| format!("invalid {}: {e}", manifest_path.display()))?;
    if doc.version != 1 {
      return Err(format!(
        "unsupported tiling2 bundle version {} in {} (expected 1)",
        doc.version,
        manifest_path.display()
      ));
    }
    if usize::from(doc.hops) != doc.intermediate.len() + 1 {
      return Err(format!(
        "{}: hops={} disagrees with {} intermediate hop(s)",
        manifest_path.display(),
        doc.hops,
        doc.intermediate.len()
      ));
    }
    let mut intermediate = Vec::with_capacity(doc.intermediate.len());
    for (idx, h) in doc.intermediate.iter().enumerate() {
      let label = format!("intermediate[{idx}]");
      let package_path = resolve_bundle_file(bundle_dir, &h.package);
      let expected_package_blake3 =
        parse_optional_digest32(&label, h.package_blake3.as_deref())?;
      let outer_fri = parse_bundle_fri(h.fri.as_deref())?;
      match h.kind.as_str() {
        "wide" => {
          let layout = match h.layout.as_deref() {
            Some(rel) if !rel.is_empty() => {
              let path = resolve_bundle_file(bundle_dir, rel);
              load_hop1_layout(&path.to_string_lossy())?
            },
            _ => None,
          };
          intermediate.push(LazyIntermediateHopSpec::Wide {
            package_path,
            expected_package_blake3,
            params: aiur::trace::stark::Parameters::DEFAULT,
            outer_fri,
            layout,
          });
        },
        "tiling2" => {
          let layout_rel = h.layout_json.as_deref().ok_or_else(|| {
            format!("{label}: tiling2 hop requires layout_json")
          })?;
          let fixed_rel = h.fixed_bin.as_deref().ok_or_else(|| {
            format!("{label}: tiling2 hop requires fixed_bin")
          })?;
          let layout_json_path = resolve_bundle_file(bundle_dir, layout_rel);
          let fixed_bin_path = resolve_bundle_file(bundle_dir, fixed_rel);
          let tables_bin_path = h
            .tables_bin
            .as_deref()
            .filter(|rel| !rel.is_empty())
            .map(|rel| resolve_bundle_file(bundle_dir, rel));
          intermediate.push(LazyIntermediateHopSpec::Tiling2 {
            files: Tiling2HopFiles {
              package_path,
              expected_package_blake3,
              layout_json_path,
              fixed_bin_path,
              tables_bin_path,
            },
            params: outer_fri.unwrap_or(OuterFriParams::BINARY_DEFAULT),
            lookup_group_size: h
              .lookup_group_size
              .unwrap_or(DEFAULT_TILING2_LOOKUP_GROUP_SIZE),
          });
        },
        other => {
          return Err(format!(
            "{label}: unknown intermediate hop kind `{other}` (expected `wide` or `tiling2`)"
          ));
        },
      }
    }
    let outer = Tiling2HopFiles {
      package_path: resolve_bundle_file(bundle_dir, &doc.outer.package),
      expected_package_blake3: parse_optional_digest32(
        "outer",
        doc.outer.package_blake3.as_deref(),
      )?,
      layout_json_path: resolve_bundle_file(bundle_dir, &doc.outer.layout_json),
      fixed_bin_path: resolve_bundle_file(bundle_dir, &doc.outer.fixed_bin),
      tables_bin_path: doc
        .outer
        .tables_bin
        .as_deref()
        .filter(|rel| !rel.is_empty())
        .map(|rel| resolve_bundle_file(bundle_dir, rel)),
    };
    Ok(Self { intermediate, outer })
  }
}

/// Shrink an inner Protocol `v6` proof (`CheckEnv` or `Catalog`) through a
/// `1..=8`-hop `lean-tiling2-v1` bundle (`<bundle_dir>/bundle.json`) into a
/// compact (~400 KiB) self-verified `IXSTARK6\0` v3 envelope.
#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_shrink_aiur_tiling2(
  bundle_dir: LeanString<LeanBorrowed<'_>>,
  inner_vk: LeanByteArray<LeanBorrowed<'_>>,
  inner_claims: LeanByteArray<LeanBorrowed<'_>>,
  inner_proof: LeanByteArray<LeanBorrowed<'_>>,
  is_zk: bool,
  profile: u8,
  has_device: bool,
  device: u32,
  spill_dir: LeanString<LeanBorrowed<'_>>,
  prover_cache_dir: LeanString<LeanBorrowed<'_>>,
  pins: LeanString<LeanBorrowed<'_>>,
  dev_keys: bool,
) -> LeanIOResult<LeanOwned> {
  let result = (|| -> Result<Vec<u8>, String> {
    let bundle_str = bundle_dir.to_string();
    let spill_str = spill_dir.to_string();
    let cache_str = prover_cache_dir.to_string();
    let bundle = LazyTiling2Bundle::load(Path::new(&bundle_str))?;
    let pins = load_pins(&pins.to_string(), dev_keys)?;
    let mut options = AiurShrinkerOptions {
      native_execute: Some(stark_shrinker::NativeExecuteHook(
        ix_prover::try_execute_native,
      )),
      allow_interpreter: interpreter_allowed(),
      ..AiurShrinkerOptions::default()
    };
    if !spill_str.is_empty() {
      options.spill_dir = Some(PathBuf::from(spill_str));
    }
    if !cache_str.is_empty() {
      options.prover_cache_dir = Some(PathBuf::from(cache_str));
    }
    let config = AiurProveConfig {
      mode: if is_zk { ShrinkMode::Stark128Zk } else { ShrinkMode::Stark128 },
      params: aiur_tiling2_outer_params_from_code(profile)?,
      options,
      device: device_index(has_device, device)?,
      exporter: None,
      keys: keys_of(pins.as_ref()),
    };
    let inner = InnerProof {
      key: inner_vk.as_bytes(),
      claims: inner_claims.as_bytes(),
      proof: inner_proof.as_bytes(),
    };
    let run_shrink = || {
      shrink_aiur_nhop_tiling2_lazy(
        &bundle.intermediate,
        &bundle.outer,
        inner,
        &config,
      )
    };
    // Return freed allocator pages to OS MemAvailable before multi-stark sizes
    // host LDE spill headroom for the multi-hop chain.
    ix_common::release_host_memory();
    let output = if crate::texray::enabled() {
      tracing_texray::examine(tracing::info_span!("aiur/shrink"))
        .in_scope(run_shrink)?
    } else {
      run_shrink()?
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

/// Write, for each intermediate hop `i` (from 1) of a `tiling2` bundle
/// directory, its verifying key to `out_dir/hop<i>.vk` and the fixed traces the
/// key commits to (`fixed_trace_bytes`) to `out_dir/hop<i>.fixed.bin`. Returns
/// one line per hop: `<i> <package blake3 hex> <vk blake3 hex>`.
#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_tiling2_hop_keys(
  bundle_dir: LeanString<LeanBorrowed<'_>>,
  out_dir: LeanString<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  let result = (|| -> Result<String, String> {
    let bundle = LazyTiling2Bundle::load(Path::new(&bundle_dir.to_string()))?;
    let out_path = PathBuf::from(out_dir.to_string());
    std::fs::create_dir_all(&out_path)
      .map_err(|e| format!("create {}: {e}", out_path.display()))?;
    let options = AiurShrinkerOptions::default();
    let mut lines = String::new();
    for (i, lazy) in bundle.intermediate.iter().enumerate() {
      let hop = i + 1;
      let LazyIntermediateHopSpec::Tiling2 { files, params, lookup_group_size } = lazy else {
        return Err(format!("hop {hop}: expected a tiling2 intermediate hop"));
      };
      let package = std::fs::read(&files.package_path)
        .map_err(|e| format!("reading {}: {e}", files.package_path.display()))?;
      if let Some(expected) = files.expected_package_blake3 {
        let actual = *blake3::hash(&package).as_bytes();
        if actual != expected {
          return Err(format!("hop {hop}: package digest mismatch"));
        }
      }
      let layout_json = std::fs::read_to_string(&files.layout_json_path)
        .map_err(|e| format!("reading {}: {e}", files.layout_json_path.display()))?;
      let fixed_bin = std::fs::read(&files.fixed_bin_path)
        .map_err(|e| format!("reading {}: {e}", files.fixed_bin_path.display()))?;
      let tables_bin = match &files.tables_bin_path {
        Some(p) => Some(std::fs::read(p).map_err(|e| format!("reading {}: {e}", p.display()))?),
        None => None,
      };
      let spec = stark_shrinker::IntermediateHopSpec {
        package: &package,
        params: aiur::trace::stark::Parameters::DEFAULT,
        outer_fri: None,
        layout: None,
        exporter: None,
        tiling2: Some(stark_shrinker::IntermediateTiling2Spec {
          layout_json: layout_json.as_bytes(),
          fixed_bin: &fixed_bin,
          tables_bin: tables_bin.as_deref(),
          params: *params,
          lookup_group_size: *lookup_group_size,
        }),
      };
      let fixed = std::fs::File::create(out_path.join(format!("hop{hop}.fixed.bin")))
        .map_err(|e| format!("create hop{hop}.fixed.bin: {e}"))?;
      let key = tiling2_intermediate_hop_key(&spec, &options, std::io::BufWriter::new(fixed))
        .map_err(|e| format!("hop {hop}: {e}"))?;
      std::fs::write(out_path.join(format!("hop{hop}.vk")), &key)
        .map_err(|e| format!("write hop{hop}.vk: {e}"))?;
      lines.push_str(&format!(
        "{hop} {} {}\n",
        blake3::hash(&package).to_hex(),
        blake3::hash(&key).to_hex()
      ));
    }
    Ok(lines)
  })();
  match result {
    Ok(lines) => LeanIOResult::ok(LeanString::new(&lines)),
    Err(err) => LeanIOResult::error_string(&err),
  }
}

/// Derive the 6 `shrinker ... lean-tiling2-v1` pin lines plus compact
/// `outer-{stark|stark-zk}-{balanced|fast|compact}-lb5.vk`, `outer-meta.json`,
/// and `manifest.json` into `out_dir` from a `tiling2` bundle directory.
#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_export_tiling2_pins(
  bundle_dir: LeanString<LeanBorrowed<'_>>,
  out_dir: LeanString<LeanBorrowed<'_>>,
  has_device: bool,
  device: u32,
  prover_cache_dir: LeanString<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  let result = (|| -> Result<String, String> {
    let bundle = LazyTiling2Bundle::load(Path::new(&bundle_dir.to_string()))?;
    let out_path = PathBuf::from(out_dir.to_string());
    let cache_str = prover_cache_dir.to_string();
    let mut options = AiurShrinkerOptions::default();
    if !cache_str.is_empty() {
      options.prover_cache_dir = Some(PathBuf::from(cache_str));
    }
    let artifacts = derive_tiling2_chain_artifacts_lazy(
      &bundle.intermediate,
      &bundle.outer,
      &options,
      device_index(has_device, device)?,
    )?;
    std::fs::create_dir_all(&out_path)
      .map_err(|e| format!("create {}: {e}", out_path.display()))?;
    let meta_json = artifacts.render_pinned_meta_json()?;
    let meta_digest = blake3::hash(meta_json.as_bytes()).to_hex().to_string();
    std::fs::write(out_path.join("outer-meta.json"), &meta_json)
      .map_err(|e| format!("write outer-meta.json: {e}"))?;
    let mut entries = serde_json::Map::new();
    let mut written_vk_files = std::collections::HashSet::new();
    for (mode, params, vk_bytes) in &artifacts.outer_vks {
      let mode_name = if mode.is_zk() { "stark-zk" } else { "stark" };
      let prof_name = aiur_profile_name(*params)
        .ok_or_else(|| format!("unadmitted outer FRI profile {params:?}"))?;
      let key = format!("{mode_name}-{prof_name}");
      let vk_file = format!("outer-{key}.vk");
      let vk_digest = blake3::hash(vk_bytes).to_hex().to_string();
      std::fs::write(out_path.join(&vk_file), vk_bytes)
        .map_err(|e| format!("write {vk_file}: {e}"))?;
      written_vk_files.insert(vk_file.clone());
      entries.insert(
        key,
        serde_json::json!({
          "vk_file": vk_file,
          "vk_blake3": vk_digest,
        }),
      );
    }
    if let Ok(dir_entries) = std::fs::read_dir(&out_path) {
      for entry in dir_entries.flatten() {
        let name = entry.file_name();
        let Some(name_str) = name.to_str() else {
          continue;
        };
        if name_str.starts_with("outer-")
          && name_str.ends_with(".vk")
          && !written_vk_files.contains(name_str)
        {
          let _ = std::fs::remove_file(entry.path());
        }
      }
    }
    let manifest = serde_json::json!({
      "version": 1,
      "hops": artifacts.hops,
      "meta_file": "outer-meta.json",
      "meta_blake3": meta_digest,
      "entries": entries,
    });
    let manifest_text = serde_json::to_string_pretty(&manifest)
      .map(|s| format!("{s}\n"))
      .map_err(|e| format!("serialize tiling2 manifest.json: {e}"))?;
    std::fs::write(out_path.join("manifest.json"), manifest_text)
      .map_err(|e| format!("write manifest.json: {e}"))?;
    Ok(artifacts.pins.render())
  })();
  match result {
    Ok(lines) => LeanIOResult::ok(LeanString::new(&lines)),
    Err(err) => LeanIOResult::error_string(&err),
  }
}

#[derive(serde::Deserialize)]
struct Tiling2ClaimShapeJson {
  shard_width: usize,
  request_template: Vec<Vec<u64>>,
}

#[derive(serde::Deserialize)]
struct Tiling2HopPinJson {
  vk_digest: String,
  entry_call_channel: u64,
  entry_fn_index: u64,
  #[serde(default)]
  tiling2_claim_shape: Option<Tiling2ClaimShapeJson>,
}

#[derive(serde::Deserialize)]
struct Tiling2PinnedMetaJson {
  entrypoint: String,
  shard_width: usize,
  request_template: Vec<Vec<u64>>,
  #[serde(default)]
  hop_pins: Vec<Tiling2HopPinJson>,
}

fn parse_hex32_str(label: &str, hex: &str) -> Result<[u8; 32], String> {
  if hex.len() != 64
    || !hex.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
  {
    return Err(format!("{label}: expected 64 lowercase hex digits"));
  }
  let mut out = [0u8; 32];
  for (byte, pair) in out.iter_mut().zip(hex.as_bytes().chunks(2)) {
    let s = std::str::from_utf8(pair)
      .map_err(|e| format!("{label}: invalid utf-8 hex: {e}"))?;
    *byte = u8::from_str_radix(s, 16)
      .map_err(|e| format!("{label}: invalid hex byte {s:?}: {e}"))?;
  }
  Ok(out)
}

fn parse_tiling2_entrypoint(name: &str) -> Result<AiurEntrypoint, String> {
  match name {
    COMPRESS_WRAP_ENTRYPOINT => Ok(AiurEntrypoint::CompressWrapVerifyRoot),
    ENTRYPOINT => Ok(AiurEntrypoint::VerifyMultiStarkProof),
    FIXED_HOP_ROOT_ENTRYPOINT => Ok(AiurEntrypoint::FixedHopVerifyRoot),
    FIXED_HOP_PINNED_ENTRYPOINT => Ok(AiurEntrypoint::FixedHopVerifyPinned),
    other => Err(format!(
      "unknown lean-tiling2-v1 entrypoint `{other}` (expected one of `{COMPRESS_WRAP_ENTRYPOINT}`, `{ENTRYPOINT}`, `{FIXED_HOP_ROOT_ENTRYPOINT}`, `{FIXED_HOP_PINNED_ENTRYPOINT}`)"
    )),
  }
}

fn parse_tiling2_pinned_meta(
  meta_json: &str,
) -> Result<(AiurEntrypoint, Tiling2ClaimShape, Vec<HopPin>), String> {
  let meta: Tiling2PinnedMetaJson =
    serde_json::from_str(meta_json).map_err(|e| {
      format!("invalid lean-tiling2-v1 pinned metadata JSON: {e}")
    })?;
  let entrypoint = parse_tiling2_entrypoint(&meta.entrypoint)?;
  if meta.request_template.is_empty() {
    return Err(
      "lean-tiling2-v1 pinned metadata request_template must be non-empty"
        .into(),
    );
  }
  let claim_shape = Tiling2ClaimShape {
    shard_width: meta.shard_width,
    request_template: meta.request_template,
  };
  claim_shape.validate().map_err(|e| {
    format!("invalid lean-tiling2-v1 pinned metadata claim shape: {e}")
  })?;
  let mut hop_pins = Vec::with_capacity(meta.hop_pins.len());
  for (i, hp) in meta.hop_pins.iter().enumerate() {
    let vk_digest =
      parse_hex32_str(&format!("hop_pins[{i}].vk_digest"), &hp.vk_digest)?;
    let pin = match &hp.tiling2_claim_shape {
      Some(cs) => {
        let shape = Tiling2ClaimShape {
          shard_width: cs.shard_width,
          request_template: cs.request_template.clone(),
        };
        shape.validate().map_err(|e| {
          format!("hop_pins[{i}].tiling2_claim_shape invalid: {e}")
        })?;
        let (w0, w1) = shape.entry_header_words();
        if hp.entry_call_channel != w0 || hp.entry_fn_index != w1 {
          return Err(format!(
            "hop_pins[{i}] entry words ({}, {}) disagree with tiling2_claim_shape ({w0}, {w1})",
            hp.entry_call_channel, hp.entry_fn_index
          ));
        }
        HopPin::tiling2(vk_digest, shape)
      },
      None => HopPin::wide(vk_digest, hp.entry_call_channel, hp.entry_fn_index),
    };
    pin.validate().map_err(|e| format!("hop_pins[{i}]: {e}"))?;
    hop_pins.push(pin);
  }
  Ok((entrypoint, claim_shape, hop_pins))
}

fn verify_aiur_tiling2_pinned_ffi(
  outer_vk_bytes: &[u8],
  expected_outer_vk_digest: &[u8],
  meta_json: &str,
  expected_outer_meta_digest: &[u8],
  envelope: &[u8],
  expected_inner_vk_digest: &[u8],
  expected_claim_digest: &[u8],
  pins_text: &str,
  dev_keys: bool,
) -> Result<(AiurShrinkVerifyReport, OuterProofInputs), String> {
  if !(expected_outer_vk_digest.is_empty() && dev_keys) {
    let want: [u8; 32] =
      expected_outer_vk_digest.try_into().map_err(|err| {
        format!(
          "outer VK digest must be 32 bytes (got {}): {err}",
          expected_outer_vk_digest.len()
        )
      })?;
    let got = *blake3::hash(outer_vk_bytes).as_bytes();
    if got != want {
      return Err("outer VK bytes do not match expected BLAKE3 digest".into());
    }
  }
  let require_meta_digest = !dev_keys || !expected_outer_vk_digest.is_empty();
  if require_meta_digest || !expected_outer_meta_digest.is_empty() {
    let want_meta: [u8; 32] =
      expected_outer_meta_digest.try_into().map_err(|err| {
        format!(
          "outer meta digest must be 32 bytes (got {}): {err} \
           (--outer-meta-digest is required whenever --outer-vk-digest is set or --dev-keys is not set)",
          expected_outer_meta_digest.len()
        )
      })?;
    let got_meta = *blake3::hash(meta_json.as_bytes()).as_bytes();
    if got_meta != want_meta {
      return Err(
        "outer meta JSON bytes do not match expected BLAKE3 digest".into(),
      );
    }
  }
  let pins = load_pins(pins_text, dev_keys)?;
  let (entrypoint, claim_shape, hop_pins) =
    parse_tiling2_pinned_meta(meta_json)?;
  let expected = Statement {
    key_digest: expected_inner_vk_digest.try_into().map_err(|err| {
      format!(
        "expected inner VK digest must be exactly 32 bytes (got {}): {err}",
        expected_inner_vk_digest.len()
      )
    })?,
    claims_digest: expected_claim_digest.try_into().map_err(|err| {
      format!(
        "expected claim digest must be exactly 32 bytes (got {}): {err}",
        expected_claim_digest.len()
      )
    })?,
  };
  let pinned = Tiling2PinnedVkArtifact {
    vk_bytes: outer_vk_bytes,
    claim_shape: &claim_shape,
    entrypoint,
  };
  verify_aiur_tiling2_pinned_inputs(
    pinned,
    &hop_pins,
    envelope,
    None,
    &expected,
    true,
    keys_of(pins.as_ref()),
  )
}

/// Independently verify a `lean-tiling2-v1` `IXSTARK6\0` v3 envelope directly
/// from compact pinned outer VK bytes and JSON claim-shape/hop-pin metadata,
/// gated by `tools/formal-aiur.keys` (`4 lean-tiling2-v1` pins) unless
/// `dev_keys` is explicitly set.
#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_verify_aiur_tiling2_pinned(
  outer_vk_bytes: LeanByteArray<LeanBorrowed<'_>>,
  expected_outer_vk_digest: LeanByteArray<LeanBorrowed<'_>>,
  meta_json: LeanString<LeanBorrowed<'_>>,
  expected_outer_meta_digest: LeanByteArray<LeanBorrowed<'_>>,
  envelope: LeanByteArray<LeanBorrowed<'_>>,
  expected_inner_vk_digest: LeanByteArray<LeanBorrowed<'_>>,
  expected_claim_digest: LeanByteArray<LeanBorrowed<'_>>,
  pins: LeanString<LeanBorrowed<'_>>,
  dev_keys: bool,
) -> LeanIOResult<LeanOwned> {
  match verify_aiur_tiling2_pinned_ffi(
    outer_vk_bytes.as_bytes(),
    expected_outer_vk_digest.as_bytes(),
    &meta_json.to_string(),
    expected_outer_meta_digest.as_bytes(),
    envelope.as_bytes(),
    expected_inner_vk_digest.as_bytes(),
    expected_claim_digest.as_bytes(),
    &pins.to_string(),
    dev_keys,
  ) {
    Ok((report, _)) => LeanIOResult::ok(LeanString::new(&report.banner())),
    Err(err) => LeanIOResult::error_string(&err),
  }
}

/// [`rs_stark_shrinker_verify_aiur_tiling2_pinned`], returning the banner and
/// [`OuterProofInputs::to_bytes`] (with empty `fixed_bytes` for Lean Decision
/// #7 pinned-VK structural checking).
#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_verify_aiur_tiling2_pinned_inputs(
  outer_vk_bytes: LeanByteArray<LeanBorrowed<'_>>,
  expected_outer_vk_digest: LeanByteArray<LeanBorrowed<'_>>,
  meta_json: LeanString<LeanBorrowed<'_>>,
  expected_outer_meta_digest: LeanByteArray<LeanBorrowed<'_>>,
  envelope: LeanByteArray<LeanBorrowed<'_>>,
  expected_inner_vk_digest: LeanByteArray<LeanBorrowed<'_>>,
  expected_claim_digest: LeanByteArray<LeanBorrowed<'_>>,
  pins: LeanString<LeanBorrowed<'_>>,
  dev_keys: bool,
) -> LeanIOResult<LeanOwned> {
  let result = verify_aiur_tiling2_pinned_ffi(
    outer_vk_bytes.as_bytes(),
    expected_outer_vk_digest.as_bytes(),
    &meta_json.to_string(),
    expected_outer_meta_digest.as_bytes(),
    envelope.as_bytes(),
    expected_inner_vk_digest.as_bytes(),
    expected_claim_digest.as_bytes(),
    &pins.to_string(),
    dev_keys,
  )
  .and_then(|(report, inputs)| {
    let banner = report.banner();
    let len = u32::try_from(banner.len())
      .map_err(|e| format!("banner too long: {e}"))?;
    let mut out = len.to_le_bytes().to_vec();
    out.extend_from_slice(banner.as_bytes());
    out.extend_from_slice(&inputs.to_bytes()?);
    Ok(out)
  });
  match result {
    Ok(bytes) => LeanIOResult::ok(LeanByteArray::from_bytes(bytes.as_slice())),
    Err(err) => LeanIOResult::error_string(&err),
  }
}

/// Validate a raw Protocol `v6` Multi-STARK external verifying key on the host
/// via `stark_key::from_bytes` (structural DAG, derived degrees, blowup budget,
/// `lookup_prefix_len`, `Stage2` isolation, canonical `vk_digest`, preprocessed
/// trailer, and full Protocol `v6` security floor), `admitted_budget`, and
/// unsegmented-ROM rejection (blocking multi-shard ROM equivocation inside
/// Shape-17 `Aggregation::aggr_dynamic_link`), and return its 32-byte BLAKE3
/// content digest (matching Shape 17 `Aggregation.lean:1408` `ext_vk_addr`).
pub(crate) fn validate_external_vk_v6(
  bytes: &[u8],
) -> Result<[u8; 32], String> {
  let (system, _, _) = stark_key::from_bytes(bytes)?;
  let _ = stark_key::admission::admitted_budget(&system)?;
  if aiur::trace::stark::batch::has_unsegmented_rom(&system.circuits) {
    return Err(
      "external verifying key contains an unsegmented ROM circuit \
       (unsupported by multi-shard in-circuit Aggregation::aggr_dynamic_link)"
        .into(),
    );
  }
  if aiur::trace::stark::batch::has_dynamic_vk_unsafe_weight(&system.circuits) {
    return Err(
      "external verifying key contains an unsafe CALL/ROM lookup weight shape \
       (excess per-row send sum, non-canonical pull, or multi-lane preprocessed pull)"
        .into(),
    );
  }
  Ok(*blake3::hash(bytes).as_bytes())
}

#[unsafe(no_mangle)]
extern "C" fn rs_stark_key_validate_v6(
  vk_bytes: LeanByteArray<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  match validate_external_vk_v6(vk_bytes.as_bytes()) {
    Ok(digest) => LeanIOResult::ok(LeanByteArray::from_bytes(&digest)),
    Err(err) => LeanIOResult::error_string(&err),
  }
}

#[cfg(test)]
mod tests {
  use super::*;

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
    assert_eq!(
      aiur_outer_params_from_code(0).unwrap(),
      OuterFriParams::COMPACT_400KB_BALANCED
    );
    assert_eq!(
      aiur_outer_params_from_code(1).unwrap(),
      OuterFriParams::ULTRA_COMPACT_400KB_ZK
    );
    assert_eq!(
      aiur_outer_params_from_code(2).unwrap(),
      OuterFriParams::COMPACT_400KB_FAST
    );
    assert!(aiur_outer_params_from_code(3).is_err());
    assert_eq!(
      aiur_tiling2_outer_params_from_code(0).unwrap(),
      OuterFriParams::COMPACT_400KB_BALANCED_LB5
    );
    assert_eq!(
      aiur_tiling2_outer_params_from_code(1).unwrap(),
      OuterFriParams::ULTRA_COMPACT_400KB_ZK_LB5
    );
    assert_eq!(
      aiur_tiling2_outer_params_from_code(2).unwrap(),
      OuterFriParams::COMPACT_400KB_FAST_LB5
    );
    assert!(aiur_tiling2_outer_params_from_code(3).is_err());
  }

  #[test]
  fn aiur_ffi_artifact_pin_rejects_mismatch_and_bad_length() {
    let dir = std::env::temp_dir()
      .join(format!("ix-ffi-aiur-pin-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("outer.ixa");
    let contents = b"outer package bytes";
    std::fs::write(&path, contents).unwrap();
    let good = *blake3::hash(contents).as_bytes();
    for dev_keys in [false, true] {
      assert_eq!(
        read_pinned_package("outer", &path, &good, dev_keys).unwrap(),
        contents
      );
      let mut bad = good;
      bad[0] ^= 1;
      assert!(read_pinned_package("outer", &path, &bad, dev_keys).is_err());
      assert!(
        read_pinned_package("outer", &path, &good[..31], dev_keys).is_err()
      );
    }
    // Only development keys admit an unpinned package.
    assert!(read_pinned_package("outer", &path, &[], false).is_err());
    assert_eq!(
      read_pinned_package("outer", &path, &[], true).unwrap(),
      contents
    );
    std::fs::remove_dir_all(&dir).ok();
  }

  #[test]
  fn aiur_ffi_custom_inputs_and_pins_require_dev_keys_or_parse() {
    let inputs = [("Hop-1 artifact", ""), ("wide_export binary", "/x/wide")];
    let err = require_dev_keys_for_custom_inputs(false, &inputs).unwrap_err();
    assert!(err.contains("wide_export binary /x/wide"), "{err}");
    assert!(err.contains("--dev-keys"), "{err}");
    require_dev_keys_for_custom_inputs(true, &inputs).unwrap();
    require_dev_keys_for_custom_inputs(false, &[("Hop-1 artifact", "")])
      .unwrap();

    // Development keys never read the pin file; pinned keys refuse a
    // malformed one.
    assert!(load_pins("shrinker garbage", true).unwrap().is_none());
    assert!(load_pins("shrinker garbage", false).is_err());
    let pins = load_pins("# none\n", false).unwrap().unwrap();
    assert!(pins.is_empty());
    assert!(matches!(keys_of(Some(&pins)), AiurKeys::Pinned(_)));
    assert!(matches!(keys_of(None), AiurKeys::Development));

    // P0 #4: load_pins cleanly parses 4-hop lean-tiling2-v1 (lb=4 and lb=5) alongside 1-hop compiled-trace-v1.
    let d1 = "11".repeat(32);
    let d4 = "44".repeat(32);
    let d5 = "55".repeat(32);
    let mixed_pins = format!(
      "parameters log_blowup 2 num_queries 128\n\
       shrinker stark balanced 1 compiled-trace-v1 {d1}\n\
       shrinker stark fast 4 lean-tiling2-v1 {d4}\n\
       shrinker stark-zk compact-lb5 4 lean-tiling2-v1 {d5}\n"
    );
    let parsed = load_pins(&mixed_pins, false).unwrap().unwrap();
    assert!(parsed.get(ShrinkMode::Stark128, AIUR_DEFAULT_PARAMS).is_some());
    assert!(
      parsed
        .get_for(
          ShrinkMode::Stark128,
          AIUR_FAST_PARAMS,
          stark_shrinker::PINNED_TILING2_HOPS,
          stark_shrinker::PINNED_TILING2_LOWERING,
        )
        .is_some()
    );
    assert!(
      parsed
        .get_for(
          ShrinkMode::Stark128Zk,
          AIUR_LB5_COMPACT_PARAMS,
          stark_shrinker::PINNED_TILING2_HOPS,
          stark_shrinker::PINNED_TILING2_LOWERING,
        )
        .is_some()
    );
  }

  #[test]
  fn tiling2_pinned_ffi_enforces_vk_digest_and_pin_policy() {
    let vk_bytes = b"dummy-outer-vk";
    let vk_digest = *blake3::hash(vk_bytes).as_bytes();
    let mut wrong_vk_digest = vk_digest;
    wrong_vk_digest[0] ^= 0x01;
    let meta = serde_json::json!({
      "entrypoint": COMPRESS_WRAP_ENTRYPOINT,
      "shard_width": 8,
      "request_template": [
        [100, 7, 0, 0, 0, 0, 0, 0],
        [101, 7, 0, 0, 0, 0, 0, 0],
        [102, 7, 0, 0, 0, 0, 0, 0]
      ],
      "hop_pins": [
        { "vk_digest": "11".repeat(32), "entry_call_channel": 1, "entry_fn_index": 0 },
        { "vk_digest": "22".repeat(32), "entry_call_channel": 1, "entry_fn_index": 0 },
        { "vk_digest": "33".repeat(32), "entry_call_channel": 1, "entry_fn_index": 0 }
      ]
    })
    .to_string();
    let inner_vk = [0x22u8; 32];
    let claim = [0x33u8; 32];
    let meta_digest = *blake3::hash(meta.as_bytes()).as_bytes();
    let mut wrong_meta_digest = meta_digest;
    wrong_meta_digest[0] ^= 0x01;

    // Mismatched outer VK digest rejected even before touching envelope.
    let err = verify_aiur_tiling2_pinned_ffi(
      vk_bytes,
      &wrong_vk_digest,
      &meta,
      &meta_digest,
      &[],
      &inner_vk,
      &claim,
      "",
      false,
    )
    .err()
    .expect("mismatched outer VK digest must fail");
    assert!(err.contains("expected BLAKE3 digest"), "{err}");

    // Empty outer VK digest rejected when dev_keys=false.
    let err = verify_aiur_tiling2_pinned_ffi(
      vk_bytes,
      &[],
      &meta,
      &meta_digest,
      &[],
      &inner_vk,
      &claim,
      "",
      false,
    )
    .err()
    .expect("empty outer VK digest must fail when dev_keys=false");
    assert!(err.contains("must be 32 bytes"), "{err}");

    // P1-3: Missing outer meta digest rejected when outer VK digest is set (even with dev_keys=true!).
    let err = verify_aiur_tiling2_pinned_ffi(
      vk_bytes,
      &vk_digest,
      &meta,
      &[],
      &[],
      &inner_vk,
      &claim,
      "",
      true,
    )
    .err()
    .expect("omitted outer meta digest must fail when outer VK digest is set");
    assert!(err.contains("outer meta digest must be 32 bytes"), "{err}");

    // P1-3: Missing outer meta digest rejected when dev_keys=false.
    let err = verify_aiur_tiling2_pinned_ffi(
      vk_bytes,
      &vk_digest,
      &meta,
      &[],
      &[],
      &inner_vk,
      &claim,
      "",
      false,
    )
    .err()
    .expect("omitted outer meta digest must fail when dev_keys=false");
    assert!(err.contains("outer meta digest must be 32 bytes"), "{err}");

    // P1-3: Tampered outer meta JSON rejected against pinned meta digest (even with dev_keys=true!).
    let err = verify_aiur_tiling2_pinned_ffi(
      vk_bytes,
      &vk_digest,
      &meta,
      &wrong_meta_digest,
      &[],
      &inner_vk,
      &claim,
      "",
      true,
    )
    .err()
    .expect("tampered outer meta must fail against expected meta digest");
    assert!(
      err.contains("outer meta JSON bytes do not match expected BLAKE3 digest"),
      "{err}"
    );

    // Development-policy 4-hop lean-tiling2-v1 envelope rejected when dev_keys=false.
    let dev_env = stark_shrinker::AiurShrinkEnvelope {
      header: stark_shrinker::AiurShrinkHeader {
        mode: ShrinkMode::Stark128,
        params: AIUR_FAST_PARAMS,
        hops: 4,
        lowering: stark_shrinker::AiurLowering::LeanTiling2V1,
        zk_randomizer_width: 0,
        min_log_degree: 0,
        shrinker_vk_digest: [0x55; 32],
        inner_vk_digest: inner_vk,
        claim_digest: claim,
        key_policy: stark_shrinker::AiurKeyPolicy::Development,
        proof_len: 4,
      },
      proof_bytes: vec![1, 2, 3, 4],
    }
    .to_bytes()
    .unwrap();
    let pins_text =
      format!("shrinker stark fast 4 lean-tiling2-v1 {}\n", "55".repeat(32));
    let err = verify_aiur_tiling2_pinned_ffi(
      vk_bytes,
      &vk_digest,
      &meta,
      &meta_digest,
      &dev_env,
      &inner_vk,
      &claim,
      &pins_text,
      false,
    )
    .err()
    .expect("dev-policy 4-hop envelope must be rejected without dev_keys");
    assert!(err.contains("unpinned development keys"), "{err}");

    // Pinned-policy 4-hop envelope rejected when pin file lacks a matching 4-hop pin.
    let pinned_env = stark_shrinker::AiurShrinkEnvelope {
      header: stark_shrinker::AiurShrinkHeader {
        mode: ShrinkMode::Stark128,
        params: AIUR_FAST_PARAMS,
        hops: 4,
        lowering: stark_shrinker::AiurLowering::LeanTiling2V1,
        zk_randomizer_width: 0,
        min_log_degree: 0,
        shrinker_vk_digest: [0x55; 32],
        inner_vk_digest: inner_vk,
        claim_digest: claim,
        key_policy: stark_shrinker::AiurKeyPolicy::Pinned,
        proof_len: 4,
      },
      proof_bytes: vec![1, 2, 3, 4],
    }
    .to_bytes()
    .unwrap();
    let err = verify_aiur_tiling2_pinned_ffi(
      vk_bytes,
      &vk_digest,
      &meta,
      &meta_digest,
      &pinned_env,
      &inner_vk,
      &claim,
      "# no tiling2 pin\n",
      false,
    )
    .err()
    .expect("unpinned 4-hop envelope must fail closed when dev_keys=false");
    assert!(err.contains("pins no shrinker verifying key"), "{err}");
  }

  #[test]
  fn device_index_rejects_out_of_range_ordinals() {
    assert_eq!(device_index(false, u32::MAX), Ok(None));
    assert_eq!(device_index(true, 3), Ok(Some(3)));
    assert!(device_index(true, u32::MAX).is_err());
  }

  fn sample_v6_vk_bytes() -> Vec<u8> {
    use aiur::trace::stark::{MEMSEG, Parameters};
    const ROM_CHANNEL: u64 = 2;
    use multi_stark::{
      expr::Expr,
      lookup::Lookup,
      p3_field::PrimeCharacteristicRing,
      p3_matrix::dense::RowMajorMatrix,
      system::{CircuitInputs, System},
      types::{GoldilocksBlake3V6Config, Val},
    };
    let cp = Parameters::DEFAULT.commitment();
    let fp = Parameters::DEFAULT.fri();
    let (system, _pk) = System::new(
      GoldilocksBlake3V6Config::new(cp, fp).with_stage_1_pinning(true),
      [
        // Canonical scalar segmented `<ROM:2>` (`main_width = 5`, non-preprocessed).
        CircuitInputs {
          main_width: 5,
          constraints: vec![
            Expr::main(1) * (Expr::main(1) - Expr::constant(Val::ONE)),
            Expr::main(0) * (Expr::constant(Val::ONE) - Expr::main(1)),
            Expr::IsTransition
              * Expr::main_next(1)
              * (Expr::main(1) - Expr::constant(Val::ONE)),
            Expr::IsTransition
              * Expr::main_next(1)
              * (Expr::main_next(2) - Expr::main(2) - Expr::constant(Val::ONE)),
          ],
          lookups: vec![
            Lookup::pull(
              Expr::main(0),
              vec![
                Val::from_u64(ROM_CHANNEL).into(),
                Val::from_u64(2).into(),
                Expr::main(2),
                Expr::main(3),
                Expr::main(4),
              ],
            ),
            Lookup::push(
              Expr::main(1),
              vec![
                Val::from_u64(MEMSEG).into(),
                Val::from_u64(2).into(),
                Expr::main(2),
              ],
            ),
            Lookup::pull(
              Expr::main(1),
              vec![
                Val::from_u64(MEMSEG).into(),
                Val::from_u64(2).into(),
                Expr::main(2) + Expr::constant(Val::ONE),
              ],
            ),
          ],
          ..Default::default()
        },
        // Read-only fixed table (`preprocessed_height = 2`, args only read Preprocessed).
        CircuitInputs {
          main_width: 1,
          preprocessed: Some(RowMajorMatrix::new_col(vec![Val::ZERO; 2])),
          lookups: vec![Lookup::pull(
            Expr::main(0),
            vec![Val::from_u64(3).into(), Expr::preprocessed(0)],
          )],
          ..Default::default()
        },
      ],
    );
    stark_key::to_bytes(&system, cp, fp)
  }

  #[test]
  fn external_vk_v6_host_validation_rejects_malformed_and_tampered_keys() {
    assert!(validate_external_vk_v6(&[]).is_err());
    assert!(validate_external_vk_v6(&[0u8; 64]).is_err());
    let vk_bytes = sample_v6_vk_bytes();
    // Production-floor fixture VK must pass and return its exact BLAKE3 digest.
    let digest = validate_external_vk_v6(&vk_bytes)
      .expect("production-floor v6 VK must pass");
    assert_eq!(digest, *blake3::hash(&vk_bytes).as_bytes());
    // Tampered vk_digest header byte must be rejected.
    let mut tampered = vk_bytes.clone();
    tampered[6] ^= 1;
    assert!(
      validate_external_vk_v6(&tampered).is_err(),
      "tampered vk_digest must be rejected"
    );
    // Below-floor parameters (weak num_queries=16, query_pow=0) must be rejected.
    let (system, cp, mut weak_fp) =
      stark_key::from_bytes(&vk_bytes).expect("decode fixture VK");
    weak_fp.num_queries = 16;
    weak_fp.query_proof_of_work_bits = 0;
    let weak_bytes = stark_key::to_bytes(&system, cp, weak_fp);
    assert!(
      validate_external_vk_v6(&weak_bytes).is_err(),
      "below-floor VK must be rejected by production validate_external_vk_v6"
    );
  }

  /// Build a self-consistent single-circuit Protocol v6 VK (valid header,
  /// default 128-bit floor params with `log_blowup = 2, stage_1_pinning = 1`,
  /// canonical `vk_digest`, and optional preprocessed commitment) for
  /// adversarial admission & `quotientFits` negative controls.
  fn build_raw_v6_vk(
    main_width: u16,
    prep_width: u16,
    prep_height: u32,
    max_constraint_degree: u16,
    nodes: &[(u8, &[u8])],
    zeros: &[u16],
  ) -> Vec<u8> {
    use aiur::trace::stark::Parameters;
    use multi_stark::{
      p3_field::PrimeCharacteristicRing,
      types::{ExtVal3, Val},
    };
    let cp = Parameters::DEFAULT.commitment();
    let fp = Parameters::DEFAULT.fri();
    let mut buf = Vec::new();
    buf.extend_from_slice(&stark_key::KEY_LAYOUT_VERSION.to_le_bytes());
    buf.extend_from_slice(&3u16.to_le_bytes()); // extension_degree = 3
    buf.extend_from_slice(&1u16.to_le_bytes()); // FriBatching::Tensor
    let digest_off = buf.len();
    buf.extend_from_slice(&[0u8; 32]); // placeholder vk_digest
    buf.extend_from_slice(&u16::try_from(cp.log_blowup).unwrap().to_le_bytes());
    buf.extend_from_slice(&u16::try_from(cp.cap_height).unwrap().to_le_bytes());
    buf.extend_from_slice(
      &u16::try_from(fp.log_final_poly_len).unwrap().to_le_bytes(),
    );
    buf.extend_from_slice(
      &u16::try_from(fp.max_log_arity).unwrap().to_le_bytes(),
    );
    buf
      .extend_from_slice(&u16::try_from(fp.num_queries).unwrap().to_le_bytes());
    buf.extend_from_slice(
      &u16::try_from(fp.commit_proof_of_work_bits).unwrap().to_le_bytes(),
    );
    buf.extend_from_slice(
      &u16::try_from(fp.query_proof_of_work_bits).unwrap().to_le_bytes(),
    );
    buf.extend_from_slice(&1u16.to_le_bytes()); // stage_1_pinning = 1
    buf.extend_from_slice(&1u16.to_le_bytes()); // 1 circuit
    buf.extend_from_slice(&main_width.to_le_bytes());
    buf.extend_from_slice(&prep_width.to_le_bytes());
    buf.extend_from_slice(&prep_height.to_le_bytes());
    buf.extend_from_slice(&max_constraint_degree.to_le_bytes());
    buf.push(1u8); // lookup_group_size = 1
    buf.extend_from_slice(&u16::try_from(nodes.len()).unwrap().to_le_bytes());
    buf.extend_from_slice(&0u16.to_le_bytes()); // lookup_prefix_len = 0
    for &(tag, payload) in nodes {
      buf.push(tag);
      buf.extend_from_slice(payload);
    }
    buf.extend_from_slice(&u16::try_from(zeros.len()).unwrap().to_le_bytes());
    for &z in zeros {
      buf.extend_from_slice(&z.to_le_bytes());
    }
    buf.extend_from_slice(&0u16.to_le_bytes()); // lookup_count = 0
    if prep_height > 0 {
      // cap_height = 0 => 1 root (32 bytes) and preprocessed_indices = [Some(0)]
      buf.push(1u8);
      buf.extend_from_slice(&1u16.to_le_bytes());
      buf.extend_from_slice(&[0x11u8; 32]);
      buf.extend_from_slice(&0u16.to_le_bytes());
    } else {
      buf.push(0u8);
      buf.extend_from_slice(&0xFFFFu16.to_le_bytes());
    }
    // Compute the exact canonical vk_digest by mirroring multi-stark's preimage
    // or decoding via multi_stark::system::Circuit if needed.
    let mut parsed_nodes = Vec::with_capacity(nodes.len());
    let mut degrees = Vec::with_capacity(nodes.len());
    for &(tag, payload) in nodes {
      let (node, deg): (multi_stark::graph::Node<Val>, u32) = match tag {
        2 => (multi_stark::graph::Node::Public(u32::from(payload[0])), 0),
        5 => (multi_stark::graph::Node::IsTransition, 0),
        12 => {
          let col = u16::from_le_bytes([payload[0], payload[1]]);
          (
            multi_stark::graph::Node::Var(multi_stark::expr::ColRef {
              source: multi_stark::expr::Source::Main,
              offset: multi_stark::expr::RowOffset::Current,
              index: u32::from(col),
            }),
            1,
          )
        },
        14 => {
          let col = u16::from_le_bytes([payload[0], payload[1]]);
          (
            multi_stark::graph::Node::Var(multi_stark::expr::ColRef {
              source: multi_stark::expr::Source::Stage2,
              offset: multi_stark::expr::RowOffset::Current,
              index: u32::from(col),
            }),
            1,
          )
        },
        8 => {
          let a = u16::from_le_bytes([payload[0], payload[1]]);
          let b = u16::from_le_bytes([payload[2], payload[3]]);
          (
            multi_stark::graph::Node::Mul(
              multi_stark::graph::NodeId(u32::from(a)),
              multi_stark::graph::NodeId(u32::from(b)),
            ),
            degrees[usize::from(a)] + degrees[usize::from(b)],
          )
        },
        _ => (multi_stark::graph::Node::Const(Val::ZERO), 0),
      };
      parsed_nodes.push(node);
      degrees.push(deg);
    }
    let user_max =
      zeros.iter().map(|&z| degrees[usize::from(z)]).max().unwrap_or(0);
    let circ = multi_stark::system::Circuit {
      graph: multi_stark::graph::ConstraintGraph {
        nodes: parsed_nodes,
        degrees,
        zeros: zeros
          .iter()
          .map(|&z| multi_stark::graph::NodeId(u32::from(z)))
          .collect(),
        lookups: vec![],
        lookup_prefix_len: 0,
        max_constraint_degree: user_max,
      },
      main_width: usize::from(main_width),
      preprocessed: None,
      preprocessed_width: usize::from(prep_width),
      preprocessed_height: prep_height as usize,
      num_lookups: 0,
      stage_2_width: 3,
      num_publics: 12,
      lookup_group_size: 1,
      constraint_count: zeros.len() + 3,
      max_constraint_degree: usize::from(max_constraint_degree),
    };
    let vk_digest =
      multi_stark::system::compute_vk_digest::<Val, ExtVal3>(&[circ]);
    buf[digest_off..digest_off + 32].copy_from_slice(&vk_digest);
    buf
  }

  #[test]
  fn external_vk_v6_rejects_all_four_admission_and_quotient_attacks() {
    // Attack 1: 65-node `isTransition^(2^64)` graph (`zeros = [64]`,
    // `max_constraint_degree = 1`) fails `check_quotient_fits`.
    let mut mul_payloads: Vec<[u8; 4]> = Vec::new();
    for i in 0..64u16 {
      let mut p = [0u8; 4];
      p[..2].copy_from_slice(&i.to_le_bytes());
      p[2..].copy_from_slice(&i.to_le_bytes());
      mul_payloads.push(p);
    }
    let mut is_trans_nodes: Vec<(u8, &[u8])> = vec![(5, &[])]; // IsTransition
    for p in &mul_payloads {
      is_trans_nodes.push((8, p.as_slice())); // Mul(i, i)
    }
    let atk1 = build_raw_v6_vk(1, 0, 0, 1, &is_trans_nodes, &[64]);
    let err1 = validate_external_vk_v6(&atk1)
      .expect_err("Attack 1 (isTransition^(2^64)) must be rejected");
    assert!(err1.contains("quotient chunks"), "{err1}");

    // Attack 2: `main_width == 0` passes `stark_key::from_bytes` alone,
    // yet MUST be rejected by `validate_external_vk_v6` via `admitted_budget`!
    let atk2 = build_raw_v6_vk(0, 0, 0, 1, &[], &[]);
    assert!(
      stark_key::from_bytes(&atk2).is_ok(),
      "Attack 2 isolates admitted_budget (main_width == 0)"
    );
    let err2 = validate_external_vk_v6(&atk2)
      .expect_err("Attack 2 (main_width == 0) must be rejected");
    assert!(err2.contains("main width false"), "{err2}");

    // Attack 3: `preprocessed_height = 2^31` at `log_blowup = 2` (exceeds
    // `2^(32 - 2) = 2^30`) passes `stark_key::from_bytes` alone, yet MUST be
    // rejected by `validate_external_vk_v6` via `admitted_budget`!
    let atk3 = build_raw_v6_vk(1, 1, 1u32 << 31, 1, &[], &[]);
    assert!(
      stark_key::from_bytes(&atk3).is_ok(),
      "Attack 3 isolates admitted_budget (preprocessed_height = 2^31 at log_blowup = 2)"
    );
    let err3 = validate_external_vk_v6(&atk3)
      .expect_err("Attack 3 (preprocessed_height = 2^31) must be rejected");
    assert!(err3.contains("admissible false"), "{err3}");

    // Attack 4: `zetaBound > ROUND_BUDGET` via 32-node dead `var^(2^31)` chain
    // (`zeros = []`, `max_constraint_degree = 1`, `main_width = 1`): passes
    // `stark_key::from_bytes` alone (`2^31 <= u32::MAX`), yet `5 * zetaBound >=
    // 5 * 2^62 > ROUND_BUDGET`, so `validate_external_vk_v6` MUST reject it!
    let idx0 = 0u16.to_le_bytes();
    let mut zeta_nodes: Vec<(u8, &[u8])> = vec![(12, &idx0)]; // Var(Main, Current, 0)
    for p in &mul_payloads[..31] {
      zeta_nodes.push((8, p.as_slice())); // Mul(i, i) -> degree 2^31 at node 31
    }
    let atk4 = build_raw_v6_vk(1, 0, 0, 1, &zeta_nodes, &[]);
    assert!(
      stark_key::from_bytes(&atk4).is_ok(),
      "Attack 4 isolates admitted_budget (zetaBound > ROUND_BUDGET)"
    );
    let err4 = validate_external_vk_v6(&atk4)
      .expect_err("Attack 4 (zetaBound > ROUND_BUDGET) must be rejected");
    assert!(err4.contains("pinning false"), "{err4}");

    // Attack 5 (Finding 30): `Public(0)` inside `zeros` (`zeros = [0]`),
    // unused `Public(0)` before plain `zeros = [1]`, and unused `Stage2(0)`
    // before plain `zeros = [1]` MUST all be rejected by `validate_external_vk_v6`!
    let pub0 = [0u8];
    let atk5a = build_raw_v6_vk(1, 0, 0, 0, &[(2, &pub0)], &[0]);
    let err5a = validate_external_vk_v6(&atk5a)
      .expect_err("Attack 5a (Public(0) in zeros) must be rejected");
    assert!(err5a.contains("constraintsPlainOk"), "{err5a}");

    let atk5b = build_raw_v6_vk(1, 0, 0, 1, &[(2, &pub0), (12, &idx0)], &[1]);
    let err5b = validate_external_vk_v6(&atk5b)
      .expect_err("Attack 5b (unused Public(0) before zeros) must be rejected");
    assert!(err5b.contains("constraintsPlainOk"), "{err5b}");

    let atk5c = build_raw_v6_vk(1, 0, 0, 1, &[(14, &idx0), (12, &idx0)], &[1]);
    let err5c = validate_external_vk_v6(&atk5c)
      .expect_err("Attack 5c (unused Stage2(0) before zeros) must be rejected");
    assert!(err5c.contains("constraintsPlainOk"), "{err5c}");
  }

  /// Regression test for Finding 17A Vector 2 (Shape-17 `aggr_dynamic_link`
  /// external VK host admission): `validate_external_vk_v6` MUST reject any
  /// external VK carrying an unsegmented `ROM = 2` circuit, a preprocessed
  /// `Periodic.Compact.circuit`-style circuit, or a `SingleCircuit.pack`-style
  /// circuit, while still admitting segmented `MEMSEG` VKs and read-only fixed
  /// map table VKs.
  #[test]
  fn external_vk_v6_rejects_unsegmented_rom_and_periodic_compact_keys() {
    use aiur::trace::stark::Parameters;
    use multi_stark::{
      expr::Expr,
      lookup::Lookup,
      p3_field::PrimeCharacteristicRing,
      p3_matrix::dense::RowMajorMatrix,
      system::{CircuitInputs, System},
      types::{GoldilocksBlake3V6Config, Val},
    };
    const ROM_CHANNEL: u64 = 2;

    let cp = Parameters::DEFAULT.commitment();
    let fp = Parameters::DEFAULT.fri();
    let build_vk = |circuits: Vec<CircuitInputs<Val>>| -> Vec<u8> {
      let (system, _pk) = System::new(
        GoldilocksBlake3V6Config::new(cp, fp).with_stage_1_pinning(true),
        circuits,
      );
      stark_key::to_bytes(&system, cp, fp)
    };

    // 1. Standalone unsegmented `<ROM:1>` (`preprocessed_height = 0`, no MEMSEG).
    let unseg_rom_vk = build_vk(vec![CircuitInputs {
      main_width: 3, // [addr, count, val]
      constraints: vec![],
      lookups: vec![Lookup::pull(
        Expr::main(1),
        vec![
          Expr::constant(Val::from_u64(ROM_CHANNEL)),
          Expr::constant(Val::ONE),
          Expr::main(0),
          Expr::main(2),
        ],
      )],
      ..Default::default()
    }]);
    assert!(
      stark_key::from_bytes(&unseg_rom_vk).is_ok(),
      "unsegmented ROM VK parses under stark_key::from_bytes"
    );
    let err = validate_external_vk_v6(&unseg_rom_vk)
      .expect_err("unsegmented ROM=2 external VK must be rejected");
    assert!(err.contains("unsegmented ROM"), "{err}");

    // 2. `Periodic.Compact.circuit`-style external VK (`preprocessed_height = 8`,
    //    args = [Var(Preprocessed, 2), Var(Preprocessed, 3), Var(Main, 1)],
    //    mult = Sub(0, Mul(Var(Preprocessed, 0), Var(Main, 0)))).
    let mut compact_prep = Val::zero_vec(8 * 4);
    for row in 0..8usize {
      compact_prep[row * 4] = Val::ONE;
      compact_prep[row * 4 + 2] = Val::from_u64(ROM_CHANNEL);
      compact_prep[row * 4 + 3] = Val::from_usize(row);
    }
    let compact_vk = build_vk(vec![CircuitInputs {
      main_width: 2,
      preprocessed: Some(RowMajorMatrix::new(compact_prep, 4)),
      constraints: vec![],
      lookups: vec![Lookup::push(
        Expr::constant(Val::ZERO) - Expr::preprocessed(0) * Expr::main(0),
        vec![Expr::preprocessed(2), Expr::preprocessed(3), Expr::main(1)],
      )],
      ..Default::default()
    }]);
    assert!(
      stark_key::from_bytes(&compact_vk).is_ok(),
      "Periodic.Compact VK parses under stark_key::from_bytes"
    );
    let err = validate_external_vk_v6(&compact_vk)
      .expect_err("Periodic.Compact-style external VK must be rejected");
    assert!(err.contains("unsegmented ROM"), "{err}");

    // 3. `SingleCircuit.pack`-style external VK (`preprocessed_height = 8`,
    //    args containing `Add(Const(1), Var(Main, 2))`).
    let single_vk = build_vk(vec![CircuitInputs {
      main_width: 3,
      preprocessed: Some(RowMajorMatrix::new(vec![Val::ONE; 8], 1)),
      constraints: vec![],
      lookups: vec![Lookup::push(
        Expr::preprocessed(0) * Expr::main(0),
        vec![Expr::preprocessed(0), Expr::constant(Val::ONE) + Expr::main(2)],
      )],
      ..Default::default()
    }]);
    let err = validate_external_vk_v6(&single_vk)
      .expect_err("SingleCircuit.pack-style external VK must be rejected");
    assert!(err.contains("unsegmented ROM"), "{err}");

    // 4. Positive control: read-only fixed map table (`preprocessed_height = 256`,
    //    `mult = Neg(Var(Main, 0))`, `args = [Const(3), Var(Preprocessed, 0),
    //    Var(Preprocessed, 1)]`) MUST STILL be accepted.
    let mut table_prep = Vec::with_capacity(256 * 2);
    for row in 0..256usize {
      table_prep.push(Val::from_usize(row));
      table_prep.push(Val::from_usize((row * row) & 0xff));
    }
    let fixed_map_vk = build_vk(vec![CircuitInputs {
      main_width: 1,
      preprocessed: Some(RowMajorMatrix::new(table_prep, 2)),
      constraints: vec![],
      lookups: vec![Lookup::pull(
        Expr::main(0),
        vec![
          Expr::constant(Val::from_u64(3)),
          Expr::preprocessed(0),
          Expr::preprocessed(1),
        ],
      )],
      ..Default::default()
    }]);
    let digest = validate_external_vk_v6(&fixed_map_vk)
      .expect("read-only fixed map table external VK must be accepted");
    assert_eq!(digest, *blake3::hash(&fixed_map_vk).as_bytes());

    // 5. Finding 31 negative controls: appending an inert zero-multiplicity
    //    `MEMSEG = 16` lookup to `unseg_rom_vk`, `compact_vk`, or `single_vk`,
    //    or using `Mul(Const(p - 1), count)` on `ROM = 2`, MUST still be
    //    rejected by `validate_external_vk_v6`!
    let inert_memseg = || {
      Lookup::push(
        Expr::constant(Val::ZERO),
        vec![
          Expr::constant(Val::from_u64(aiur::trace::stark::MEMSEG)),
          Expr::constant(Val::ONE),
          Expr::constant(Val::ZERO),
        ],
      )
    };

    let unseg_rom_spoof_vk = build_vk(vec![CircuitInputs {
      main_width: 3,
      constraints: vec![],
      lookups: vec![
        Lookup::pull(
          Expr::main(1),
          vec![
            Expr::constant(Val::from_u64(ROM_CHANNEL)),
            Expr::constant(Val::ONE),
            Expr::main(0),
            Expr::main(2),
          ],
        ),
        inert_memseg(),
      ],
      ..Default::default()
    }]);
    let err = validate_external_vk_v6(&unseg_rom_spoof_vk)
      .expect_err("unseg_rom_vk + inert MEMSEG spoof must be rejected");
    assert!(err.contains("unsegmented ROM"), "{err}");

    let mut compact_prep2 = Val::zero_vec(8 * 4);
    for row in 0..8usize {
      compact_prep2[row * 4] = Val::ONE;
      compact_prep2[row * 4 + 2] = Val::from_u64(ROM_CHANNEL);
      compact_prep2[row * 4 + 3] = Val::from_usize(row);
    }
    let compact_spoof_vk = build_vk(vec![CircuitInputs {
      main_width: 2,
      preprocessed: Some(RowMajorMatrix::new(compact_prep2, 4)),
      constraints: vec![],
      lookups: vec![
        Lookup::push(
          Expr::constant(Val::ZERO) - Expr::preprocessed(0) * Expr::main(0),
          vec![Expr::preprocessed(2), Expr::preprocessed(3), Expr::main(1)],
        ),
        inert_memseg(),
      ],
      ..Default::default()
    }]);
    let err = validate_external_vk_v6(&compact_spoof_vk)
      .expect_err("compact_vk + inert MEMSEG spoof must be rejected");
    assert!(err.contains("unsegmented ROM"), "{err}");

    let single_spoof_vk = build_vk(vec![CircuitInputs {
      main_width: 3,
      preprocessed: Some(RowMajorMatrix::new(vec![Val::ONE; 8], 1)),
      constraints: vec![],
      lookups: vec![
        Lookup::push(
          Expr::preprocessed(0) * Expr::main(0),
          vec![Expr::preprocessed(0), Expr::constant(Val::ONE) + Expr::main(2)],
        ),
        inert_memseg(),
      ],
      ..Default::default()
    }]);
    let err = validate_external_vk_v6(&single_spoof_vk)
      .expect_err("single_vk + inert MEMSEG spoof must be rejected");
    assert!(err.contains("unsegmented ROM"), "{err}");

    let neg_one = Val::ZERO - Val::ONE;
    let mul_neg1_rom_vk = build_vk(vec![CircuitInputs {
      main_width: 3,
      constraints: vec![],
      lookups: vec![Lookup::push(
        Expr::constant(neg_one) * Expr::main(1),
        vec![
          Expr::constant(Val::from_u64(ROM_CHANNEL)),
          Expr::constant(Val::ONE),
          Expr::main(0),
          Expr::main(2),
        ],
      )],
      ..Default::default()
    }]);
    let err = validate_external_vk_v6(&mul_neg1_rom_vk)
      .expect_err("Mul(Const(p-1), count) ROM=2 pull must be rejected");
    assert!(err.contains("unsegmented ROM"), "{err}");
  }

  #[test]
  fn parse_tiling2_pinned_meta_rejects_malformed_claim_shapes_without_panic() {
    let valid_hop_vk = "11".repeat(32);
    // Valid chunked W=12 outer + chunked W=12 & unchunked W=20 intermediate hops.
    let valid_json = format!(
      r#"{{
        "entrypoint": "FixedHop::verify_root",
        "shard_width": 12,
        "request_template": [
          [100, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          [101, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        ],
        "hop_pins": [
          {{
            "vk_digest": "{valid_hop_vk}",
            "entry_call_channel": 100,
            "entry_fn_index": 1,
            "tiling2_claim_shape": {{
              "shard_width": 12,
              "request_template": [
                [100, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
                [101, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
              ]
            }}
          }},
          {{
            "vk_digest": "{valid_hop_vk}",
            "entry_call_channel": 200,
            "entry_fn_index": 0,
            "tiling2_claim_shape": {{
              "shard_width": 20,
              "request_template": [
                [200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
              ]
            }}
          }}
        ]
      }}"#
    );
    let (_, _, pins) =
      parse_tiling2_pinned_meta(&valid_json).expect("valid meta must parse");
    assert_eq!(pins.len(), 2);

    // Malformed hop_pins[0].tiling2_claim_shape (shard_width=3 < 4, bad chunk count)
    // must return Err rather than panicking inside FFI.
    let bad_hop_shape = format!(
      r#"{{
        "entrypoint": "FixedHop::verify_root",
        "shard_width": 12,
        "request_template": [
          [100, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          [101, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        ],
        "hop_pins": [
          {{
            "vk_digest": "{valid_hop_vk}",
            "entry_call_channel": 100,
            "entry_fn_index": 1,
            "tiling2_claim_shape": {{
              "shard_width": 3,
              "request_template": [[100, 1, 0]]
            }}
          }}
        ]
      }}"#
    );
    assert!(parse_tiling2_pinned_meta(&bad_hop_shape).is_err());

    // Malformed outer claim shape (wrong row length) must also return Err.
    let bad_outer_shape = r#"{
      "entrypoint": "FixedHop::verify_root",
      "shard_width": 8,
      "request_template": [[100, 1, 0, 0]],
      "hop_pins": []
    }"#;
    assert!(parse_tiling2_pinned_meta(bad_outer_shape).is_err());
  }
}

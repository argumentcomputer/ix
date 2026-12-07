//! Zero-panic Lean FFI bridge for Endpoint 1 native `Fp^3` STARK shrinking
//! (`--stark` transparent `v6` and `--stark-zk` hiding `v6-zk`, `1..=8` hops
//! via `MAX_AIUR_HOPS = 8`).
//!
//! - `rs_stark_shrinker_shrink_aiur` / `rs_stark_shrinker_verify_aiur`: the
//!   Lean-compiled Aiur shrinker (`IXSTARK6\0` v3), supporting disk-backed LDE
//!   spilling (`--spill-dir` / `IX_SHRINK_SPILL_DIR`) and checked against the
//!   `shrinker` pins of `tools/formal-aiur.keys` (`1 compiled-trace-v1` and
//!   `1..=8 lean-tiling2-v1`) unless `--dev-keys` is requested;
//!   `rs_stark_shrinker_aiur_pins` derives those pins.
//! - `rs_stark_shrinker_verify_aiur_tiling2_pinned` /
//!   `rs_stark_shrinker_verify_aiur_tiling2_pinned_inputs`: zero-LDE pinned-VK
//!   verification for `1..=8`-hop `LeanTiling2V1` envelopes.

use lean_ffi::object::{
  LeanBorrowed, LeanByteArray, LeanIOResult, LeanOwned, LeanString,
};
use stark_shrinker::{
  AIUR_COMPACT_PARAMS, AIUR_DEFAULT_PARAMS, AIUR_FAST_PARAMS, AiurEntrypoint,
  AiurKeys, AiurPackages, AiurPins, AiurProveConfig, AiurShrinkVerifyReport,
  AiurShrinkerOptions, COMPRESS_WRAP_ENTRYPOINT, FIXED_HOP_PINNED_ENTRYPOINT,
  FIXED_HOP_ROOT_ENTRYPOINT, Hop1Layout, HopPin, InnerProof, OuterFriParams,
  OuterProofInputs, Tiling2ClaimShape, Tiling2PinnedVkArtifact, WideExportTool,
  derive_aiur_pins,
  envelope::{ENTRYPOINT, ShrinkMode},
  read_package, shrink_aiur_1hop_with_package, shrink_aiur_2hop_with_packages,
  verify_aiur_tiling2_pinned_inputs, verify_aiur_with_package_inputs,
};
use stark_verifier::compress_wrap::{LayoutConfig, Statement, WideExporter};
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

fn fast_pow_requested() -> bool {
  matches!(
    std::env::var("IX_AIUR_SHRINK_FAST_POW").as_deref(),
    Ok("1" | "true" | "TRUE")
  )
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
  compact: bool,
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
    let mut options = AiurShrinkerOptions::default();
    if !spill_str.is_empty() {
      options.spill_dir = Some(PathBuf::from(spill_str));
    }
    let config = AiurProveConfig {
      mode: if is_zk { ShrinkMode::Stark128Zk } else { ShrinkMode::Stark128 },
      params: aiur_outer_params(compact, fast_pow_requested()),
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
/// gated by `tools/formal-aiur.keys` (`1..=8 lean-tiling2-v1` pins) unless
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
/// trailer, and full Protocol `v6` security floor) and return its 32-byte
/// BLAKE3 content digest (matching Shape 17 `Aggregation.lean:1408` `ext_vk_addr`).
pub(crate) fn validate_external_vk_v6(
  bytes: &[u8],
) -> Result<[u8; 32], String> {
  let _ = stark_key::from_bytes(bytes)?;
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

    // P0 #4: load_pins cleanly parses 4-hop lean-tiling2-v1 alongside 1-hop compiled-trace-v1.
    let d1 = "11".repeat(32);
    let d4 = "44".repeat(32);
    let mixed_pins = format!(
      "parameters log_blowup 2 num_queries 128\n\
       shrinker stark balanced 1 compiled-trace-v1 {d1}\n\
       shrinker stark fast 4 lean-tiling2-v1 {d4}\n"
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
    let channel = Val::from_u64(MEMSEG);
    let (system, _pk) = System::new(
      GoldilocksBlake3V6Config::new(cp, fp).with_stage_1_pinning(true),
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

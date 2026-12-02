//! Zero-panic Lean FFI bridge for Endpoint 1 native `Fp^3` STARK shrinking
//! (`--stark-128` transparent `v6` and `--stark-128-zk` hiding `v6-zk`).
//!
//! - `rs_stark_shrinker_shrink` / `rs_stark_shrinker_verify`: the standalone
//!   `.ixa` Aiur shrinker (`IXSTARK6\0` v1).
//! - `rs_stark_shrinker_shrink_aiur` / `rs_stark_shrinker_verify_aiur`: the
//!   Lean-compiled Aiur shrinker (`IXSTARK6\0` v3), checked against the
//!   `shrinker` pins of `tools/formal-aiur.keys` unless development keys are
//!   requested; `rs_stark_shrinker_aiur_pins` derives those pins.

use lean_ffi::object::{
  LeanBorrowed, LeanByteArray, LeanIOResult, LeanOwned, LeanString,
};
use stark_shrinker::{
  AIUR_COMPACT_PARAMS, AIUR_DEFAULT_PARAMS, AIUR_FAST_PARAMS, AiurKeys,
  AiurPackages, AiurPins, AiurProveConfig, AiurShrinkerOptions, COMPACT_PARAMS,
  CompiledVerifier, DEFAULT_PARAMS, Hop1Layout, InnerProof, OuterFriParams,
  StarkShrinker, WideExportTool, derive_aiur_pins,
  envelope::{ENVELOPE_VERSION, ShrinkMode, envelope_version},
  read_package, shrink_aiur_1hop_with_package, shrink_aiur_2hop_with_packages,
  verify_aiur_with_package, verify_v1_pinned,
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
  pins: LeanString<LeanBorrowed<'_>>,
  dev_keys: bool,
) -> LeanIOResult<LeanOwned> {
  let result = (|| -> Result<Vec<u8>, String> {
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
    let config = AiurProveConfig {
      mode: if is_zk { ShrinkMode::Stark128Zk } else { ShrinkMode::Stark128 },
      params: aiur_outer_params(compact, fast_pow_requested()),
      options: AiurShrinkerOptions::default(),
      device: device_index(has_device, device)?,
      exporter: exporter_tool.as_ref().map(|tool| tool as &dyn WideExporter),
      keys: keys_of(pins.as_ref()),
    };
    let inner = InnerProof {
      key: inner_vk.as_bytes(),
      claims: inner_claims.as_bytes(),
      proof: inner_proof.as_bytes(),
    };
    let output = if hop1_str.is_empty() {
      shrink_aiur_1hop_with_package(&outer, inner, &config)?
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
  let result = (|| -> Result<String, String> {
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
        &expected_inner_vk_digest,
      )?,
      claims_digest: parse_digest32(
        "expected claim digest",
        &expected_claim_digest,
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
    let report = verify_aiur_with_package(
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
    )?;
    Ok(report.banner())
  })();
  match result {
    Ok(banner) => LeanIOResult::ok(LeanString::new(&banner)),
    Err(err) => LeanIOResult::error_string(&err),
  }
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

/// Shrink an inner Protocol `v6` proof (e.g., an `IXAGGR2` aggregate root) into
/// a self-verified `IXSTARK6\0` v1 envelope using `--stark-128`
/// (`is_zk = false`) or `--stark-128-zk` (`is_zk = true`).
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
    let device = device_index(has_device, device)?;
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

/// Independently verify an `IXSTARK6\0` v1 Aiur shrunk proof envelope against
/// the pinned `MultiStark::verify_multi_stark_proof` package
/// `verifier_artifact` (which must hash to `expected_artifact_digest`),
/// `expected_inner_vk_digest`, and `expected_claim_digest`, returning the
/// formatted honest trust & ZK banner. v3 envelopes are verified by
/// `rs_stark_shrinker_verify_aiur`.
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
    let version = envelope_version(envelope_bytes)?;
    if version != ENVELOPE_VERSION {
      return Err(format!(
        "unsupported IXSTARK6 envelope version {version} for the v1 verifier (expected {ENVELOPE_VERSION})"
      ));
    }
    let expected_inner =
      parse_digest32("expected inner VK digest", &expected_inner_vk_digest)?;
    let expected_claim =
      parse_digest32("expected claim digest", &expected_claim_digest)?;
    let compiled =
      load_pinned_verifier(&verifier_artifact, &expected_artifact_digest)?;
    // Mode and parameters must be a shipped v1 profile; the backend is built
    // from that constant, not from the envelope.
    let report = verify_v1_pinned(
      &compiled,
      envelope_bytes,
      &expected_inner,
      &expected_claim,
    )?;
    Ok(report.banner())
  })();
  match result {
    Ok(banner) => LeanIOResult::ok(LeanString::new(&banner)),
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
    // Each of the 4 custom inputs must be refused individually when dev_keys = false.
    let all_custom = [
      ("Hop-1 artifact", "/tmp/hop1.ixa"),
      ("Hop-1 layout", "/tmp/hop1.layout.json"),
      ("wide_export binary", "/x/wide"),
      ("wide_export cache", "/x/cache"),
    ];
    for &(label, val) in &all_custom {
      let err =
        require_dev_keys_for_custom_inputs(false, &[(label, val)]).unwrap_err();
      assert!(err.contains(label) && err.contains(val), "{err}");
      assert!(err.contains("--dev-keys"), "{err}");
      require_dev_keys_for_custom_inputs(true, &[(label, val)]).unwrap();
    }
    require_dev_keys_for_custom_inputs(true, &all_custom).unwrap();
    require_dev_keys_for_custom_inputs(
      false,
      &[
        ("Hop-1 artifact", ""),
        ("Hop-1 layout", ""),
        ("wide_export binary", ""),
        ("wide_export cache", ""),
      ],
    )
    .unwrap();

    // Development keys never read the pin file; pinned keys refuse malformed,
    // 2-hop, lean-wide-v1, uppercase, and duplicate pin lines.
    let digest = "ab".repeat(32);
    for bad_pins in [
      "shrinker garbage".to_owned(),
      format!("shrinker stark-128 balanced 2 compiled-trace-v1 {digest}"),
      format!("shrinker stark-128 balanced 1 lean-wide-v1 {digest}"),
      format!(
        "shrinker stark-128 balanced 1 compiled-trace-v1 {}",
        "AB".repeat(32)
      ),
      format!(
        "shrinker stark-128 fast 1 compiled-trace-v1 {digest}\nshrinker stark-128 fast 1 compiled-trace-v1 {digest}"
      ),
    ] {
      assert!(load_pins(&bad_pins, true).unwrap().is_none(), "{bad_pins}");
      assert!(load_pins(&bad_pins, false).is_err(), "{bad_pins}");
    }
    let pins = load_pins("# none\n", false).unwrap().unwrap();
    assert!(pins.is_empty());
    assert!(matches!(keys_of(Some(&pins)), AiurKeys::Pinned(_)));
    assert!(matches!(keys_of(None), AiurKeys::Development));

    // load_hop1_layout & resolve_wide_exporter fail closed on missing/corrupt inputs.
    assert!(load_hop1_layout("").unwrap().is_none());
    let dir = std::env::temp_dir()
      .join(format!("ix-ffi-shrinker-neg-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let bad_layout = dir.join("bad-layout.json");
    std::fs::write(&bad_layout, b"{truncated json").unwrap();
    assert!(load_hop1_layout(bad_layout.to_str().unwrap()).is_err());
    assert!(
      load_hop1_layout(dir.join("missing.json").to_str().unwrap()).is_err()
    );
    let err_bin = match resolve_wide_exporter(
      dir.join("missing-wide-export").to_str().unwrap(),
      dir.to_str().unwrap(),
    ) {
      Ok(_) => panic!("missing wide_export binary must fail"),
      Err(err) => err,
    };
    assert!(err_bin.contains("wide_export binary not found"), "{err_bin}");
    let _ = std::fs::remove_dir_all(&dir);
  }

  #[test]
  fn device_index_rejects_out_of_range_ordinals() {
    assert_eq!(device_index(false, u32::MAX), Ok(None));
    assert_eq!(device_index(true, 3), Ok(Some(3)));
    assert!(device_index(true, u32::MAX).is_err());
  }

  fn sample_v6_vk_bytes() -> Vec<u8> {
    use aiur::trace::stark::MEMSEG;
    use multi_stark::{
      expr::Expr,
      lookup::Lookup,
      p3_field::PrimeCharacteristicRing,
      p3_matrix::dense::RowMajorMatrix,
      system::{CircuitInputs, System},
      types::{
        CommitmentParameters, FriParameters, GoldilocksBlake3V6Config, Val,
      },
    };
    let cp = CommitmentParameters { log_blowup: 4, cap_height: 0 };
    let fp = FriParameters {
      log_final_poly_len: 0,
      max_log_arity: 1,
      num_queries: 66,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 20,
    };
    let channel = Val::from_u64(MEMSEG);
    let (system, _pk) = System::new(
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
    let (system, cp, fp) =
      stark_key::from_bytes(&vk_bytes).expect("decode fixture VK");
    let mut weak_fp = fp;
    weak_fp.num_queries = 16;
    weak_fp.query_proof_of_work_bits = 0;
    let weak_bytes = stark_key::to_bytes(&system, cp, weak_fp);
    assert!(
      validate_external_vk_v6(&weak_bytes).is_err(),
      "below-floor VK must be rejected by production validate_external_vk_v6"
    );

    // Truncated and trailing-byte VKs must be rejected fail-closed.
    assert!(
      validate_external_vk_v6(&vk_bytes[..vk_bytes.len() - 1]).is_err(),
      "truncated v6 VK must be rejected"
    );
    let mut extended = vk_bytes.clone();
    extended.push(0);
    assert!(
      validate_external_vk_v6(&extended).is_err(),
      "trailing byte on v6 VK must be rejected"
    );

    // Protocol v5 downgrade, Fp^2 extension downgrade, Horner batching downgrade,
    // tampered preprocessed trailer, and bad FRI shape must all be rejected.
    let mut v5 = vk_bytes.clone();
    v5[8..10].copy_from_slice(&5u16.to_le_bytes());
    assert!(
      validate_external_vk_v6(&v5).is_err(),
      "Protocol v5 VK downgrade must be rejected"
    );
    let mut fp2 = vk_bytes.clone();
    fp2[10..12].copy_from_slice(&2u16.to_le_bytes());
    assert!(
      validate_external_vk_v6(&fp2).is_err(),
      "Fp^2 VK downgrade must be rejected"
    );
    let mut tampered_tail = vk_bytes.clone();
    *tampered_tail.last_mut().unwrap() ^= 1;
    assert!(
      validate_external_vk_v6(&tampered_tail).is_err(),
      "tampered preprocessed trailer/root must be rejected"
    );
    let mut bad_cp = cp;
    bad_cp.cap_height = 1;
    let bad_cap_bytes = stark_key::to_bytes(&system, bad_cp, fp);
    assert!(
      validate_external_vk_v6(&bad_cap_bytes).is_err(),
      "non-zero cap_height VK must be rejected"
    );
    let mut bad_fp = fp;
    bad_fp.max_log_arity = 0;
    let bad_arity_bytes = stark_key::to_bytes(&system, cp, bad_fp);
    assert!(
      validate_external_vk_v6(&bad_arity_bytes).is_err(),
      "max_log_arity=0 VK must be rejected"
    );
  }
}

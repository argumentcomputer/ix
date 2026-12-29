//! Verification of `ixcc-aiur` JSON pins (`PACKAGE.ixa.pin.json`, format
//! `"ixcc-aiur-pin/1"`) against raw `.ixa` artifact bytes before decoding for
//! execution or proving.
//!
//! By default (`PinPolicy::CertifiedIxvm`), verification fails closed unless
//! both the JSON provenance and decoded bytecode satisfy the certified
//! compiled-IxVM `--params-entry` contract:
//! - `certified_build == true`, `certified_artifact == true`,
//!   `params_entry == true`,
//! - `const_fold` present (`true` or `false`; adds `+1024` fuel slack when
//!   `true`), `inline_fuse` present (`true` or `false`; enforces `8×` `2^56`
//!   depth cap and `8×` clock slope when `true`),
//! - `fuel_erase_min >= 2^55` (`MIN_FUEL_ERASE_55`),
//! - `row_cap ∈ [1, 2^39]` (`GOLDILOCKS_MAX_ROW_CAP`),
//!   `static_hfuel_ok == true`, and re-evaluated `S8-04`
//!   [`check_static_hfuel_parametric`] inequality holds from the pinned
//!   `inlined_fn_count`/`max_expand_depth`/`bind_slope`/`bind_slack` fields,
//! - `vectorized` and `vectorized_count` both present and mutually consistent
//!   (`vectorized == (vectorized_count > 0)`),
//! - no uncertified structured-entry or fragment markers
//!   (`params_stream_entry`, `recursive_entry`, `bignat_proof_fragment`,
//!   `aggregation_*`),
//! - recognized IxVM entrypoint (`IxVM::verify_claim`, or `Prog::verify_claim`
//!   only under [`PinPolicy::AllowUncertified`]) taking 8 field inputs and
//!   returning unit,
//! - all five `ixvm.params.{claim_len,count,key,span,tagkey}` hint channels
//!   present in the decoded bytecode, and zero `"ixcc.guess.*"` channels.
//!
//! Callers benchmarking uncertified builds must opt in explicitly with
//! [`PinPolicy::AllowUncertified`] via [`check_pin_with_policy`] or
//! [`check_pin_bytes_with_policy`].
use aiur::{
  artifact::{
    Digest, EXECUTION_MAGIC, ExecutionPackage, PACKAGE_MAGIC, Package,
  },
  bytecode::{Instruction, Program, Type},
  value::IoType,
};
use serde::Serialize;
use std::path::Path;

/// Expected `"format"` field of an `ixcc-aiur` artifact pin.
pub const FORMAT: &str = "ixcc-aiur-pin/1";

/// Minimum `fuel_erase_min` bound required for certified compiled IxVM builds
/// (`2^55 = 36_028_797_018_963_968`, matching `FuelErase.minFuel55Bound`).
pub const MIN_FUEL_ERASE_55: u64 = 1u64 << 55;

/// Goldilocks depth-acyclicity ceiling at `cfg.bits = 24`: `2^39` logical rows
/// (`2^39 * 2^24 = 2^63 < 2^64 - 2^32 + 1`, matching
/// `CertifiedBuild.goldilocksMaxRowCap`).
pub const GOLDILOCKS_MAX_ROW_CAP: u64 = 1u64 << 39;

/// Goldilocks `natLimit` depth ceiling (`2^56`), matching
/// `CertifiedBindings23.natLimit` and `CertifiedBuild.groupedCallDepthLimit`.
pub const NAT_LIMIT_56: u128 = 1u128 << 56;

/// Extra FIR fuel slack required when certified `--const-fold` is enabled,
/// matching `ConstFoldProof.constFoldFuelSlack true = 1024`.
pub const CONST_FOLD_FUEL_SLACK: u128 = 1024;

/// Minimum `u32_d` specialization depth required when `--inline-fuse` is
/// enabled, matching `InlineFuseDriverBridge.u32SpecDepth = 16`.
pub const U32_SPEC_DEPTH: u64 = 16;

/// A 64-byte (512-bit) `B2M16` digest formatted as 128 lowercase hex characters.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Digest64(pub [u8; 64]);

impl Digest64 {
  /// Parse a 128-character ASCII hexadecimal digest.
  pub fn from_hex(s: &str) -> Result<Self, String> {
    if s.len() != 128 {
      return Err(format!("expected 128 hex characters, got {}", s.len()));
    }
    let bytes = s.as_bytes();
    let hex_val = |b: u8| -> Result<u8, String> {
      match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(format!("invalid hex byte 0x{b:02x}")),
      }
    };
    let mut out = [0u8; 64];
    for i in 0..64 {
      let hi = hex_val(bytes[2 * i])?;
      let lo = hex_val(bytes[2 * i + 1])?;
      out[i] = (hi << 4) | lo;
    }
    Ok(Self(out))
  }
}

impl std::fmt::Display for Digest64 {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    for b in self.0 {
      write!(f, "{b:02x}")?;
    }
    Ok(())
  }
}

/// Either a 32-byte BLAKE3 digest (64 hex chars, used by v0.5 frontend pins)
/// or a 64-byte `B2M16` digest (128 hex chars, used by v0.6 IxVM-C pins).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum HashDigest {
  D32(Digest),
  D64(Digest64),
}

impl HashDigest {
  fn from_hex(s: &str) -> Result<Self, String> {
    match s.len() {
      64 => Digest::from_hex(s).map(Self::D32).map_err(|e| e.to_string()),
      128 => Digest64::from_hex(s).map(Self::D64),
      n => Err(format!("expected 64 or 128 hex characters, got {n}")),
    }
  }
}

impl std::fmt::Display for HashDigest {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    match self {
      Self::D32(d) => write!(f, "{d}"),
      Self::D64(d) => write!(f, "{d}"),
    }
  }
}

/// Canonical count of audited certified bindings pinned in
/// `tools/ixvm-c.certified-bindings.json` (Ix 0.6.0 native 64-byte `B2M16`,
/// 29 non-BLAKE3 primitives including `b2m16.compress64` and `ixvm.bytes.pack16_mod`).
pub const CANONICAL_IXVM_ALLOWLIST_COUNT: u64 = 29;

/// Canonical count of audited certified bindings pinned in
/// `tools/frontend.certified-bindings.json` (`blake3.hash_words` +
/// `ixvm.bytes.digest_words_eq`).
pub const CANONICAL_FRONTEND_ALLOWLIST_COUNT: u64 = 2;

/// Committed `tools/frontend.certified-bindings.json` embedded at compile time
/// so certified frontend pin checks always match the checked-in allowlist.
pub const EMBEDDED_FRONTEND_ALLOWLIST_BYTES: &[u8] =
  include_bytes!("../../../tools/frontend.certified-bindings.json");

/// Canonical BLAKE3 digest of `tools/frontend.certified-bindings.json`.
pub fn canonical_frontend_allowlist_blake3() -> Digest {
  Digest::of(EMBEDDED_FRONTEND_ALLOWLIST_BYTES)
}

/// Fallback canonical 64-byte `B2M16` digest of
/// `tools/ixvm-c.certified-bindings.json` (Ix 0.6.0 native `B2M16` cutover).
pub const CANONICAL_IXVM_ALLOWLIST_BLAKE3: &str =
  "d1f4e8ce82eba4f3319554964f48d8bcb404b9a768bd26311bcfd94462fa9cc66248be5b9c5cf44308e66064f65812e6d64c122e01c59c9e689c105b21ec23bd";

/// Fallback canonical 64-byte `B2M16` content-addressed Ixon hash of
/// `IxCCAiur.IxVM.verify` (Ix 0.6.0 native `B2M16` cutover).
pub const CANONICAL_IXVM_ROOT_ADDRESS: &str =
  "7e9f70da9ce12add0fd833a64ebd1124b8958cf101a80dd24638752005f537456589bfa1b2d29472773033fd2fa57d72a56c26c0420db9757ec203cd3359232f";

/// Committed `tools/ixvm-c.pin.json` embedded at compile time so Stage 2 key
/// rotation updates `tools/ixvm-c.pin.json` and auto-syncs `pin.rs`.
pub const EMBEDDED_IXVM_C_PIN_JSON: &str =
  include_str!("../../../tools/ixvm-c.pin.json");

fn embedded_pin_digest64_field(key: &str, fallback: &str) -> Digest64 {
  serde_json::from_str::<serde_json::Value>(EMBEDDED_IXVM_C_PIN_JSON)
    .ok()
    .and_then(|v| v.get(key)?.as_str().map(str::to_owned))
    .and_then(|hex| Digest64::from_hex(&hex).ok())
    .unwrap_or_else(|| {
      Digest64::from_hex(fallback)
        .expect("canonical fallback digest is valid 128-hex")
    })
}

/// Canonical 64-byte `B2M16` content-addressed Ixon hash of
/// `IxCCAiur.IxVM.verify`, derived from [`EMBEDDED_IXVM_C_PIN_JSON`] with
/// fallback to [`CANONICAL_IXVM_ROOT_ADDRESS`].
pub fn canonical_ixvm_root_address() -> Digest64 {
  embedded_pin_digest64_field("root_address", CANONICAL_IXVM_ROOT_ADDRESS)
}

/// Canonical 64-byte `B2M16` digest of `tools/ixvm-c.certified-bindings.json`,
/// derived from [`EMBEDDED_IXVM_C_PIN_JSON`] with fallback to
/// [`CANONICAL_IXVM_ALLOWLIST_BLAKE3`].
pub fn canonical_ixvm_allowlist_blake3() -> Digest64 {
  embedded_pin_digest64_field(
    "certified_bindings_allowlist_blake3",
    CANONICAL_IXVM_ALLOWLIST_BLAKE3,
  )
}

/// Overflow-safe `S8-04` grouped call-depth ceiling check (`natLimit = 2^56`),
/// matching `CertifiedBuild.checkGroupedCallDepthCap`:
/// - Unfused (`inline_fuse == false`): `grouped + 1 <= 2^56`,
/// - Fused (`inline_fuse == true`): `u32_d >= U32_SPEC_DEPTH` (16) and
///   `8 * grouped + 15 * u32_d + 22 + 1 <= 2^56`,
///
/// where `grouped = (row_cap * inlined_fn_count) * (max_expand_depth + 1) +
/// max_expand_depth`.
pub fn check_grouped_call_depth_cap(
  row_cap: u64,
  inlined_fn_count: u64,
  max_expand_depth: u64,
  inline_fuse: bool,
  u32_d: u64,
) -> bool {
  if inline_fuse && u32_d < U32_SPEC_DEPTH {
    return false;
  }
  let rc = u128::from(row_cap);
  let ifc = u128::from(inlined_fn_count);
  let med = u128::from(max_expand_depth);
  let ud = u128::from(u32_d);
  let Some(med1) = med.checked_add(1) else { return false };
  let Some(grouped) = rc
    .checked_mul(ifc)
    .and_then(|v| v.checked_mul(med1))
    .and_then(|v| v.checked_add(med))
  else {
    return false;
  };
  let eff_depth = if inline_fuse {
    8u128
      .checked_mul(grouped)
      .and_then(|v| ud.checked_mul(15).and_then(|u| v.checked_add(u)))
      .and_then(|v| v.checked_add(22))
  } else {
    Some(grouped)
  };
  eff_depth
    .and_then(|v| v.checked_add(1))
    .is_some_and(|depth_plus_1| depth_plus_1 <= NAT_LIMIT_56)
}

/// Checks consistency of optional `rom_depth_per_row` with `rom_depth` and
/// `row_cap` in overflow-safe `u128` arithmetic, covering both `ptr_slope == 0`
/// (`rom_depth == 0, rom_depth_per_row == 0`) and `ptr_slope > 0`
/// (`rom_depth == row_cap * rom_depth_per_row`).
pub fn check_rom_depth_per_row(
  row_cap: u64,
  ptr_slope: u64,
  rom_depth: u64,
  rom_depth_per_row: Option<u64>,
) -> bool {
  if row_cap == 0 {
    return false;
  }
  match rom_depth_per_row {
    None => true,
    Some(rdpr) => {
      if ptr_slope == 0 && rom_depth == 0 && rdpr == 0 {
        return true;
      }
      u128::from(row_cap).checked_mul(u128::from(rdpr))
        == Some(u128::from(rom_depth))
    },
  }
}

/// Re-evaluate `S8-04` / `S5-11` `CertifiedBuild.checkStaticHfuelParametric`:
/// `row_cap * slope + slack <= min_fuel` in overflow-safe `u128` arithmetic
/// (including `+1024` fuel slack when `const_fold == true`), preventing a
/// spoofed `"static_hfuel_ok": true` in unsigned pin JSON.
#[allow(clippy::too_many_arguments)]
pub fn check_static_hfuel_parametric(
  inline_fuse: bool,
  row_cap: u64,
  min_fuel: u64,
  inlined_fn_count: u64,
  max_expand_depth: u64,
  bind_slope: u64,
  bind_slack: u64,
  ptr_slope: u64,
  ptr_slack: u64,
  rom_depth: u64,
  u32_d: u64,
  const_fold: bool,
) -> bool {
  let rc = u128::from(row_cap);
  let mf = u128::from(min_fuel);
  let ifc = u128::from(inlined_fn_count);
  let med = u128::from(max_expand_depth);
  let bs = u128::from(bind_slope);
  let bsl = u128::from(bind_slack);
  let ps = u128::from(ptr_slope);
  let psl = u128::from(ptr_slack);
  let rd = u128::from(rom_depth);
  let ud = u128::from(u32_d);
  let Some(bs1) = bs.checked_add(1) else { return false };
  let Some(med1) = med.checked_add(1) else { return false };
  let Some(ptr_term) = ps.checked_mul(rd).and_then(|v| v.checked_add(psl))
  else {
    return false;
  };
  let max_slack = bsl.max(ptr_term);
  let cf_slack = if const_fold { CONST_FOLD_FUEL_SLACK } else { 0 };
  let slope = if inline_fuse {
    8u128
      .checked_mul(bs1)
      .and_then(|v| v.checked_mul(ifc))
      .and_then(|v| v.checked_mul(med1))
  } else {
    bs1.checked_mul(ifc).and_then(|v| v.checked_mul(med1))
  };
  let slack = if inline_fuse {
    8u128
      .checked_mul(med)
      .and_then(|v| ud.checked_mul(15).and_then(|u| v.checked_add(u)))
      .and_then(|v| v.checked_add(22))
      .and_then(|v| bs1.checked_mul(v))
      .and_then(|v| v.checked_add(max_slack))
      .and_then(|v| v.checked_add(cf_slack))
  } else {
    bs1
      .checked_mul(med)
      .and_then(|v| v.checked_add(max_slack))
      .and_then(|v| v.checked_add(cf_slack))
  };
  let (Some(slope), Some(slack)) = (slope, slack) else { return false };
  rc.checked_mul(slope)
    .and_then(|v| v.checked_add(slack))
    .is_some_and(|bound| bound <= mf)
}

/// Admission policy for `.ixa.pin.json` provenance and bytecode ABI checks.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum PinPolicy {
  /// Production fail-closed policy: require certified compiled IxVM
  /// `--params-entry` provenance and bytecode ABI invariants.
  #[default]
  CertifiedIxvm,
  /// Production fail-closed policy for a certified compiled frontend circuit
  /// (`verifyParsePure`, `verifyElabStxPure`, `verifyElabPure`,
  /// `verifyElabIxonLitePure`): enforces every `--params-entry`, `S8-04`
  /// clock/row-cap, and bytecode ABI invariant while pinning the frontend
  /// circuit's `root_address` and certified-bindings allowlist (unfused:
  /// `inline_fuse == false`, `const_fold == false`,
  /// `params_stream_entry != true`).
  CertifiedFrontend {
    expected_root_address: Digest,
    expected_allowlist_blake3: Digest,
    expected_allowlist_count: u64,
  },
  /// Explicit opt-in for uncertified/benchmark artifacts: still checks format,
  /// digests, byte lengths, embedding, and entry match, while permitting
  /// uncertified build flags.
  AllowUncertified,
}

impl PinPolicy {
  /// Convenience constructor for [`PinPolicy::CertifiedFrontend`] using the
  /// canonical committed `tools/frontend.certified-bindings.json` allowlist.
  pub fn certified_frontend(expected_root_address: Digest) -> Self {
    Self::CertifiedFrontend {
      expected_root_address,
      expected_allowlist_blake3: canonical_frontend_allowlist_blake3(),
      expected_allowlist_count: CANONICAL_FRONTEND_ALLOWLIST_COUNT,
    }
  }

  /// Whether this policy enforces the full certified `--params-entry` contract.
  pub fn is_certified(self) -> bool {
    matches!(self, Self::CertifiedIxvm | Self::CertifiedFrontend { .. })
  }
}

/// Verified metadata recorded in execution and proof reports.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PinReport {
  pub pin: String,
  pub format: String,
  pub entry: Option<String>,
  pub package_blake3: String,
  pub program_blake3: String,
  #[serde(skip_serializing_if = "Option::is_none")]
  pub vk_blake3: Option<String>,
  #[serde(skip_serializing_if = "Option::is_none")]
  pub entry_index: Option<u64>,
  #[serde(skip_serializing_if = "Option::is_none")]
  pub root_address: Option<String>,
  #[serde(skip_serializing_if = "Option::is_none")]
  pub certified_bindings_allowlist_count: Option<u64>,
  #[serde(skip_serializing_if = "Option::is_none")]
  pub certified_bindings_allowlist_blake3: Option<String>,
  pub certified_build: Option<bool>,
  pub certified_artifact: Option<bool>,
  pub params_entry: Option<bool>,
  pub const_fold: Option<bool>,
  pub inline_fuse: Option<bool>,
  pub fuel_erase_min: Option<u64>,
  #[serde(skip_serializing_if = "Option::is_none")]
  pub row_cap: Option<u64>,
  #[serde(skip_serializing_if = "Option::is_none")]
  pub static_hfuel_ok: Option<bool>,
  pub vectorized: Option<bool>,
  pub certified_policy_enforced: bool,
  pub checked: bool,
}

/// The compiled program alone, as `ixcc-aiur` hashes it for `program_blake3`:
/// a `Package` holding the artifact's program with no trace section.
fn program_only(program: &Program) -> Vec<u8> {
  Package { program: program.clone(), trace: None }.encode()
}

/// Whether `program` (a package without a trace section) is, up to its final
/// byte (the `Option<TraceArtifact>` tag), the embedded package's prefix in
/// `file`.
fn embedded(file: &[u8], program: &[u8]) -> bool {
  let Some((_, prefix)) = program.split_last() else { return false };
  let Some(start) =
    file.windows(PACKAGE_MAGIC.len()).take(32).position(|w| w == PACKAGE_MAGIC)
  else {
    return false;
  };
  file.get(start..start + prefix.len()) == Some(prefix)
}

fn opt_bool_field(
  pin: &serde_json::Value,
  pin_label: &str,
  key: &str,
) -> Result<Option<bool>, String> {
  match pin.get(key) {
    None | Some(serde_json::Value::Null) => Ok(None),
    Some(serde_json::Value::Bool(b)) => Ok(Some(*b)),
    Some(_) => Err(format!("pin {pin_label}: invalid boolean field {key}")),
  }
}

fn opt_u64_field(
  pin: &serde_json::Value,
  pin_label: &str,
  key: &str,
) -> Result<Option<u64>, String> {
  match pin.get(key) {
    None | Some(serde_json::Value::Null) => Ok(None),
    Some(v) => v
      .as_u64()
      .map(Some)
      .ok_or_else(|| format!("pin {pin_label}: invalid u64 field {key}")),
  }
}

fn opt_digest_field(
  pin: &serde_json::Value,
  pin_label: &str,
  key: &str,
) -> Result<Option<Digest>, String> {
  match pin.get(key) {
    None | Some(serde_json::Value::Null) => Ok(None),
    Some(serde_json::Value::String(s)) => Digest::from_hex(s)
      .map(Some)
      .map_err(|e| format!("pin {pin_label}: {key}: {e}")),
    Some(_) => Err(format!("pin {pin_label}: invalid digest field {key}")),
  }
}

fn opt_hash_digest_field(
  pin: &serde_json::Value,
  pin_label: &str,
  key: &str,
) -> Result<Option<HashDigest>, String> {
  match pin.get(key) {
    None | Some(serde_json::Value::Null) => Ok(None),
    Some(serde_json::Value::String(s)) => HashDigest::from_hex(s)
      .map(Some)
      .map_err(|e| format!("pin {pin_label}: {key}: {e}")),
    Some(_) => Err(format!("pin {pin_label}: invalid digest field {key}")),
  }
}

fn is_unit_io_output(output: &Option<IoType>) -> bool {
  match output {
    None => true,
    Some(IoType::Tuple { items }) => items.is_empty(),
    Some(_) => false,
  }
}

fn is_unit_type(ty: &Type) -> bool {
  matches!(ty, Type::Tuple { items } if items.is_empty())
}

fn check_certified_program_abi(
  prog: &Program,
  pinned_entry: Option<&str>,
  mismatches: &mut Vec<String>,
) {
  if let Some(entry_name) = pinned_entry {
    match prog.entries.iter().find(|e| e.name == entry_name) {
      None => mismatches.push(format!(
        "certified ABI: entry {entry_name:?} not found in artifact entries"
      )),
      Some(entry) => {
        let inputs_ok = entry.inputs.len() == 8
          && entry.inputs.iter().all(|ty| matches!(ty, IoType::Field));
        if !inputs_ok || !is_unit_io_output(&entry.output) {
          mismatches.push(format!(
            "certified ABI: entry {entry_name:?} must take 8 Field inputs and return unit"
          ));
        }
        match prog.functions.get(entry.function) {
          None => mismatches.push(format!(
            "certified ABI: entry {entry_name:?} references invalid function {}",
            entry.function
          )),
          Some(func) => {
            let params_ok = func.params.len() == 8
              && func.params.iter().all(|ty| matches!(ty, Type::Field));
            if !params_ok || !is_unit_type(&func.result) {
              mismatches.push(format!(
                "certified ABI: function {:?} for {entry_name:?} must take 8 Field params and return unit",
                func.name
              ));
            }
          },
        }
      },
    }
  }
  let guess_channels: Vec<&str> = prog
    .functions
    .iter()
    .flat_map(|f| f.code.iter())
    .filter_map(|op| match op {
      Instruction::Hint { channel, .. }
        if channel.starts_with("ixcc.guess.") =>
      {
        Some(channel.as_str())
      },
      _ => None,
    })
    .collect();
  if !guess_channels.is_empty() {
    mismatches.push(format!(
      "certified ABI: artifact uses uncertified guess hint channel(s): {}",
      guess_channels.join(", ")
    ));
  }
  let missing_params = crate::missing_params_channels(prog);
  if !missing_params.is_empty() {
    mismatches.push(format!(
      "certified ABI: artifact is missing --params-entry hint channel(s): {}",
      missing_params.join(", ")
    ));
  }
}

/// Read `pin_path` and verify it against raw artifact bytes `file` and their
/// precomputed BLAKE3 `digest` under the fail-closed
/// [`PinPolicy::CertifiedIxvm`] policy.
pub fn check_pin(
  pin_path: &Path,
  file: &[u8],
  digest: Digest,
  expected_entry: Option<&str>,
) -> Result<PinReport, String> {
  check_pin_with_policy(
    pin_path,
    file,
    digest,
    expected_entry,
    PinPolicy::CertifiedIxvm,
  )
}

/// Read `pin_path` and verify it against raw artifact bytes `file` and their
/// precomputed BLAKE3 `digest` under an explicit [`PinPolicy`].
pub fn check_pin_with_policy(
  pin_path: &Path,
  file: &[u8],
  digest: Digest,
  expected_entry: Option<&str>,
  policy: PinPolicy,
) -> Result<PinReport, String> {
  let label = pin_path.display().to_string();
  let pin_bytes = std::fs::read(pin_path)
    .map_err(|e| format!("cannot read pin {label}: {e}"))?;
  check_pin_bytes_with_policy(
    &label,
    &pin_bytes,
    file,
    digest,
    expected_entry,
    policy,
  )
}

/// Verify JSON pin bytes against raw artifact bytes `file` and their BLAKE3
/// `digest` under the fail-closed [`PinPolicy::CertifiedIxvm`] policy.
pub fn check_pin_bytes(
  pin_label: &str,
  pin_bytes: &[u8],
  file: &[u8],
  digest: Digest,
  expected_entry: Option<&str>,
) -> Result<PinReport, String> {
  check_pin_bytes_with_policy(
    pin_label,
    pin_bytes,
    file,
    digest,
    expected_entry,
    PinPolicy::CertifiedIxvm,
  )
}

/// Verify JSON pin bytes against raw artifact bytes `file` and their BLAKE3
/// `digest` under an explicit [`PinPolicy`]. Fails closed on format, digest,
/// byte-length, embedding, entry, or (under [`PinPolicy::CertifiedIxvm`])
/// certified provenance / `--params-entry` ABI mismatch.
pub fn check_pin_bytes_with_policy(
  pin_label: &str,
  pin_bytes: &[u8],
  file: &[u8],
  digest: Digest,
  expected_entry: Option<&str>,
  policy: PinPolicy,
) -> Result<PinReport, String> {
  let pin: serde_json::Value = serde_json::from_slice(pin_bytes)
    .map_err(|e| format!("invalid pin JSON {pin_label}: {e}"))?;
  let format = pin
    .get("format")
    .and_then(serde_json::Value::as_str)
    .ok_or_else(|| format!("pin {pin_label}: missing format"))?;
  if format != FORMAT {
    return Err(format!(
      "pin {pin_label} refused: unsupported format {format:?} (expected {FORMAT:?})"
    ));
  }
  let pinned = |key: &str| -> Result<Digest, String> {
    let hex = pin
      .get(key)
      .and_then(serde_json::Value::as_str)
      .ok_or_else(|| format!("pin {pin_label}: missing {key}"))?;
    Digest::from_hex(hex).map_err(|e| format!("pin {pin_label}: {key}: {e}"))
  };
  let package_pin = pinned("package_blake3")?;
  let program_pin = pinned("program_blake3")?;
  let vk_pin = opt_digest_field(&pin, pin_label, "vk_blake3")?;
  let entry_index = opt_u64_field(&pin, pin_label, "entry_index")?;
  let root_address = opt_hash_digest_field(&pin, pin_label, "root_address")?;
  let certified_bindings_allowlist_count =
    opt_u64_field(&pin, pin_label, "certified_bindings_allowlist_count")?;
  let certified_bindings_allowlist_blake3 = opt_hash_digest_field(
    &pin,
    pin_label,
    "certified_bindings_allowlist_blake3",
  )?;
  let certified_build = opt_bool_field(&pin, pin_label, "certified_build")?;
  let certified_artifact =
    opt_bool_field(&pin, pin_label, "certified_artifact")?;
  let params_entry = opt_bool_field(&pin, pin_label, "params_entry")?;
  let const_fold = opt_bool_field(&pin, pin_label, "const_fold")?;
  let inline_fuse = opt_bool_field(&pin, pin_label, "inline_fuse")?;
  let fuel_erase_min = opt_u64_field(&pin, pin_label, "fuel_erase_min")?;
  let row_cap = opt_u64_field(&pin, pin_label, "row_cap")?;
  let static_hfuel_ok = opt_bool_field(&pin, pin_label, "static_hfuel_ok")?;
  let inlined_fn_count = opt_u64_field(&pin, pin_label, "inlined_fn_count")?;
  let max_expand_depth = opt_u64_field(&pin, pin_label, "max_expand_depth")?;
  let bind_slope = opt_u64_field(&pin, pin_label, "bind_slope")?;
  let bind_slack = opt_u64_field(&pin, pin_label, "bind_slack")?;
  let ptr_slope = opt_u64_field(&pin, pin_label, "ptr_slope")?;
  let ptr_slack = opt_u64_field(&pin, pin_label, "ptr_slack")?;
  let rom_depth = opt_u64_field(&pin, pin_label, "rom_depth")?;
  let rom_depth_per_row = opt_u64_field(&pin, pin_label, "rom_depth_per_row")?;
  let u32_d = opt_u64_field(&pin, pin_label, "u32_d")?;
  let vectorized = opt_bool_field(&pin, pin_label, "vectorized")?;
  let vectorized_count = opt_u64_field(&pin, pin_label, "vectorized_count")?;
  let params_stream_entry =
    opt_bool_field(&pin, pin_label, "params_stream_entry")?;
  let byte_list_elim = opt_bool_field(&pin, pin_label, "byte_list_elim")?;
  let recursive_entry = opt_bool_field(&pin, pin_label, "recursive_entry")?;
  let bignat_proof_fragment =
    opt_bool_field(&pin, pin_label, "bignat_proof_fragment")?;

  let mut mismatches = Vec::new();
  if let Some(rc) = row_cap
    && (rc == 0 || rc > GOLDILOCKS_MAX_ROW_CAP)
  {
    mismatches.push(format!(
      "row_cap: {rc} out of certified Goldilocks range 1..={GOLDILOCKS_MAX_ROW_CAP} (2^39)"
    ));
  }
  if digest != package_pin {
    mismatches
      .push(format!("package_blake3: file {digest}, pin {package_pin}"));
  }
  if let Some(val) = pin.get("package_bytes").filter(|v| !v.is_null()) {
    let expected_len = val
      .as_u64()
      .ok_or_else(|| format!("pin {pin_label}: invalid package_bytes"))?;
    let actual_len = u64::try_from(file.len())
      .map_err(|e| format!("artifact length overflow: {e}"))?;
    if actual_len != expected_len {
      mismatches
        .push(format!("package_bytes: file {actual_len}, pin {expected_len}"));
    }
  }
  let entry = match pin.get("entry") {
    None | Some(serde_json::Value::Null) => None,
    Some(serde_json::Value::String(s)) => Some(s.clone()),
    Some(_) => {
      return Err(format!("pin {pin_label}: invalid entry field"));
    },
  };
  if let (Some(want), Some(got)) = (expected_entry, entry.as_deref())
    && got != want
  {
    mismatches.push(format!("entry: expected {want:?}, pin {got:?}"));
  }
  if policy.is_certified() {
    match entry.as_deref() {
      None => mismatches.push("entry: missing required IxVM entrypoint".into()),
      Some(got) if got != crate::IXVM_ENTRY => mismatches
        .push(format!("entry: expected {:?}, pin {got:?}", crate::IXVM_ENTRY,)),
      Some(_) => {},
    }
    if certified_build != Some(true) {
      mismatches.push(format!(
        "certified_build: expected true, pin {certified_build:?}"
      ));
    }
    if certified_artifact != Some(true) {
      mismatches.push(format!(
        "certified_artifact: expected true, pin {certified_artifact:?}"
      ));
    }
    if params_entry != Some(true) {
      mismatches
        .push(format!("params_entry: expected true, pin {params_entry:?}"));
    }
    if const_fold.is_none() {
      mismatches.push(
        "const_fold: missing required boolean field (expected true or false)"
          .into(),
      );
    }
    if inline_fuse.is_none() {
      mismatches.push(
        "inline_fuse: missing required boolean field (expected true or false)"
          .into(),
      );
    }
    match fuel_erase_min {
      Some(v) if v >= MIN_FUEL_ERASE_55 => {},
      other => mismatches.push(format!(
        "fuel_erase_min: expected >= {MIN_FUEL_ERASE_55} (2^55), pin {other:?}"
      )),
    }
    if row_cap.is_none() {
      mismatches.push(format!(
        "row_cap: missing required S8-04 row_cap (expected 1..={GOLDILOCKS_MAX_ROW_CAP})"
      ));
    }
    if static_hfuel_ok != Some(true) {
      mismatches.push(format!(
        "static_hfuel_ok: expected true, pin {static_hfuel_ok:?}"
      ));
    }
    match inlined_fn_count {
      None => mismatches.push(
        "inlined_fn_count: missing required S8-04 clock-bound parameter".into(),
      ),
      Some(0) => mismatches.push(
        "inlined_fn_count: must be >= 1 (0 zeroes the S8-04 clock slope)"
          .into(),
      ),
      Some(_) => {},
    }
    if max_expand_depth.is_none() {
      mismatches.push(
        "max_expand_depth: missing required S8-04 clock-bound parameter".into(),
      );
    }
    let require_clock_param = |val: Option<u64>, name: &str| {
      val.ok_or_else(|| {
        format!("{name}: missing required S8-04 clock-bound parameter")
      })
    };
    for res in [
      require_clock_param(bind_slope, "bind_slope"),
      require_clock_param(bind_slack, "bind_slack"),
      require_clock_param(ptr_slope, "ptr_slope"),
      require_clock_param(ptr_slack, "ptr_slack"),
      require_clock_param(rom_depth, "rom_depth"),
      require_clock_param(u32_d, "u32_d"),
    ] {
      if let Err(msg) = res {
        mismatches.push(msg);
      }
    }
    if inline_fuse == Some(true)
      && let Some(ud) = u32_d
      && ud < U32_SPEC_DEPTH
    {
      mismatches.push(format!(
        "u32_d: inline_fuse=true requires u32_d >= {U32_SPEC_DEPTH}, pin {ud}"
      ));
    }
    if let (Some(rc), Some(ifc), Some(med), Some(inf), Some(ud)) =
      (row_cap, inlined_fn_count, max_expand_depth, inline_fuse, u32_d)
      && rc > 0
      && rc <= GOLDILOCKS_MAX_ROW_CAP
      && (!inf || ud >= U32_SPEC_DEPTH)
      && !check_grouped_call_depth_cap(rc, ifc, med, inf, ud)
    {
      mismatches.push(format!(
        "grouped_call_depth: inline_fuse={inf}, u32_d={ud}, row_cap={rc}, \
         inlined_fn_count={ifc}, max_expand_depth={med} exceeds \
         natLimit {NAT_LIMIT_56} (2^56)",
      ));
    }
    if let (Some(rc), Some(psl), Some(rd), Some(rdpr)) =
      (row_cap, ptr_slope, rom_depth, rom_depth_per_row)
      && !check_rom_depth_per_row(rc, psl, rd, Some(rdpr))
    {
      let expected = u128::from(rc).saturating_mul(u128::from(rdpr));
      mismatches.push(format!(
        "rom_depth_per_row: {rdpr} inconsistent with rom_depth={rd} at \
         row_cap={rc} (ptr_slope={psl}, expected {expected})",
      ));
    }
    if let (
      Some(rc),
      Some(mf),
      Some(ifc),
      Some(med),
      Some(bsl),
      Some(bsk),
      Some(psl),
      Some(psk),
      Some(rd),
      Some(ud),
      Some(inf),
      Some(cf),
    ) = (
      row_cap,
      fuel_erase_min,
      inlined_fn_count,
      max_expand_depth,
      bind_slope,
      bind_slack,
      ptr_slope,
      ptr_slack,
      rom_depth,
      u32_d,
      inline_fuse,
      const_fold,
    ) && rc > 0
      && rc <= GOLDILOCKS_MAX_ROW_CAP
      && !check_static_hfuel_parametric(
        inf, rc, mf, ifc, med, bsl, bsk, psl, psk, rd, ud, cf,
      )
    {
      mismatches.push(format!(
        "static_hfuel_ok: S8-04 parametric clock bound failed for \
         inline_fuse={inf}, const_fold={cf}, row_cap={rc}, \
         fuel_erase_min={mf}, inlined_fn_count={ifc}, max_expand_depth={med}, \
         bind_slope={bsl}, bind_slack={bsk}, ptr_slope={psl}, ptr_slack={psk}, \
         rom_depth={rd}, u32_d={ud}",
      ));
    }
    let (
      expected_root,
      expected_allowlist_count,
      expected_allowlist,
      root_label,
      require_unfused,
    ) = match policy {
      PinPolicy::CertifiedIxvm => (
        HashDigest::D64(canonical_ixvm_root_address()),
        CANONICAL_IXVM_ALLOWLIST_COUNT,
        HashDigest::D64(canonical_ixvm_allowlist_blake3()),
        "canonical IxVM verify root",
        false,
      ),
      PinPolicy::CertifiedFrontend {
        expected_root_address,
        expected_allowlist_blake3,
        expected_allowlist_count,
      } => (
        HashDigest::D32(expected_root_address),
        expected_allowlist_count,
        HashDigest::D32(expected_allowlist_blake3),
        "pinned certified frontend root",
        true,
      ),
      PinPolicy::AllowUncertified => {
        unreachable!("checked policy.is_certified()")
      },
    };
    if require_unfused {
      if inline_fuse != Some(false) {
        mismatches.push(format!(
          "inline_fuse: certified frontend policy requires unfused inline_fuse=false, pin {inline_fuse:?}"
        ));
      }
      if const_fold != Some(false) {
        mismatches.push(format!(
          "const_fold: certified frontend policy requires const_fold=false, pin {const_fold:?}"
        ));
      }
      if params_stream_entry == Some(true) || byte_list_elim == Some(true) {
        mismatches.push(
          "params_stream_entry/byte_list_elim: refused under certified frontend policy".into(),
        );
      }
    }
    match root_address {
      Some(addr) if addr == expected_root => {},
      Some(addr) => mismatches.push(format!(
        "root_address: expected {root_label} {expected_root}, pin {addr}"
      )),
      None => mismatches.push(format!(
        "root_address: missing required {root_label} {expected_root}"
      )),
    }
    match certified_bindings_allowlist_count {
      Some(c) if c == expected_allowlist_count => {},
      other => mismatches.push(format!(
        "certified_bindings_allowlist_count: expected {expected_allowlist_count}, pin {other:?}"
      )),
    }
    match certified_bindings_allowlist_blake3 {
      Some(al_digest) if al_digest == expected_allowlist => {},
      Some(al_digest) => mismatches.push(format!(
        "certified_bindings_allowlist_blake3: expected canonical allowlist digest {expected_allowlist}, pin {al_digest}"
      )),
      None => mismatches.push(format!(
        "certified_bindings_allowlist_blake3: missing required canonical allowlist digest {expected_allowlist}"
      )),
    }
    match (vectorized, vectorized_count) {
      (Some(v), Some(vc)) if v == (vc > 0) => {},
      (Some(v), Some(vc)) => mismatches.push(format!(
        "vectorized/vectorized_count: inconsistent pair (vectorized={v}, vectorized_count={vc})"
      )),
      (None, Some(_)) => {
        mismatches.push("vectorized: missing required boolean field".into());
      },
      (Some(_), None) => {
        mismatches.push("vectorized_count: missing required u64 field".into());
      },
      (None, None) => {
        mismatches.push("vectorized: missing required boolean field".into());
        mismatches.push("vectorized_count: missing required u64 field".into());
      },
    }
    if params_stream_entry == Some(true) && byte_list_elim != Some(true) {
      mismatches.push(
        "params_stream_entry: true requires byte_list_elim=true under certified IxVM policy"
          .into(),
      );
    }
    if byte_list_elim == Some(true) && params_stream_entry != Some(true) {
      mismatches.push(
        "byte_list_elim: true requires params_stream_entry=true under certified IxVM policy"
          .into(),
      );
    }
    if byte_list_elim == Some(true) && inline_fuse != Some(true) {
      mismatches.push(
        "byte_list_elim: true requires inline_fuse=true under certified IxVM policy"
          .into(),
      );
    }
    if recursive_entry == Some(true) {
      mismatches.push(
        "recursive_entry: true is refused under certified IxVM policy".into(),
      );
    }
    if bignat_proof_fragment == Some(true) {
      mismatches.push(
        "bignat_proof_fragment: true is refused under certified IxVM policy"
          .into(),
      );
    }
    for aggr_key in [
      "aggregation_envelope_version",
      "aggregation_range_shape",
      "aggregation_wrap_shape",
      "aggregation_pair_shape",
    ] {
      if pin.get(aggr_key).is_some_and(|v| !v.is_null()) {
        mismatches.push(format!(
          "{aggr_key}: aggregation artifact refused under certified IxVM policy"
        ));
      }
    }
  }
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
      if let Some(val) = pin.get("program_bytes").filter(|v| !v.is_null()) {
        let expected_len = val
          .as_u64()
          .ok_or_else(|| format!("pin {pin_label}: invalid program_bytes"))?;
        let actual_len = u64::try_from(program.len())
          .map_err(|e| format!("program length overflow: {e}"))?;
        if actual_len != expected_len {
          mismatches.push(format!(
            "program_bytes: file {actual_len}, pin {expected_len}"
          ));
        }
      }
      if !embedded(file, &program) {
        mismatches.push(
          "program_blake3: re-encoded program is not the file's embedded prefix"
            .into(),
        );
      }
      if policy.is_certified() {
        check_certified_program_abi(&prog, entry.as_deref(), &mut mismatches);
      }
    },
    Err(error) => mismatches
      .push(format!("program_blake3: artifact does not decode ({error})")),
  }
  if !mismatches.is_empty() {
    return Err(format!("pin {pin_label} refused: {}", mismatches.join("; ")));
  }
  Ok(PinReport {
    pin: pin_label.to_owned(),
    format: format.to_owned(),
    entry,
    package_blake3: package_pin.to_string(),
    program_blake3: program_pin.to_string(),
    vk_blake3: vk_pin.map(|d| d.to_string()),
    entry_index,
    root_address: root_address.map(|d| d.to_string()),
    certified_bindings_allowlist_count,
    certified_bindings_allowlist_blake3: certified_bindings_allowlist_blake3
      .map(|d| d.to_string()),
    certified_build,
    certified_artifact,
    params_entry,
    const_fold,
    inline_fuse,
    fuel_erase_min,
    row_cap,
    static_hfuel_ok,
    vectorized,
    certified_policy_enforced: policy.is_certified(),
    checked: true,
  })
}

/// Logical entry weight per row of `circuit` for `MAX_BATCH_ROWS` (`2^39`)
/// accounting, delegated directly to the single-source admission spec
/// `aiur::trace::stark::batch::circuit_row_weight` (Wave 18 F40/F59-V4).
#[cfg(feature = "stark")]
pub fn circuit_row_weight(
  circuit: &multi_stark::system::Circuit<multi_stark::types::Val>,
) -> u64 {
  aiur::trace::stark::batch::circuit_row_weight(circuit)
}

/// Precompute [`circuit_row_weight`] for every circuit in `circuits`.
#[cfg(feature = "stark")]
pub fn circuit_row_weights(
  circuits: &[multi_stark::system::Circuit<multi_stark::types::Val>],
) -> Vec<u64> {
  aiur::trace::stark::batch::analyze_system_admission(circuits).row_weights
}

/// Sum `C6`-weighted logical trace rows `∑ 2^ld * weight(c)` across every
/// shard header of `proof` using precomputed per-circuit `weights`.
#[cfg(feature = "stark")]
pub fn batch_proof_trace_rows_weighted(
  weights: &[u64],
  proof: &aiur::trace::stark::BatchProof,
) -> Result<u128, String> {
  if proof.preamble.headers.is_empty() {
    return Err("batch proof has no shard headers".into());
  }
  let mut total: u128 = 0;
  for (shard_idx, header) in proof.preamble.headers.iter().enumerate() {
    if header.active.len() != weights.len() {
      return Err(format!(
        "shard {shard_idx}: active circuit count {} != key circuit count {}",
        header.active.len(),
        weights.len(),
      ));
    }
    let active_count = header.active.iter().filter(|&&on| on).count();
    if active_count != header.log_degrees.len() {
      return Err(format!(
        "shard {shard_idx}: active circuit count {active_count} != log_degrees count {}",
        header.log_degrees.len()
      ));
    }
    let mut deg_idx = 0usize;
    for (circuit_idx, &on) in header.active.iter().enumerate() {
      if !on {
        continue;
      }
      let &log = header
        .log_degrees
        .get(deg_idx)
        .ok_or_else(|| format!("shard {shard_idx}: missing trace height"))?;
      deg_idx += 1;
      if u32::from(log) > 39 {
        return Err(format!(
          "shard {shard_idx}: circuit {circuit_idx}: trace log_degree {log} exceeds Goldilocks ceiling 39"
        ));
      }
      let weight = u128::from(weights[circuit_idx]);
      let weighted_rows = (1u128 << u32::from(log))
        .checked_mul(weight)
        .ok_or_else(|| "shard trace row weight overflow".to_owned())?;
      total = total
        .checked_add(weighted_rows)
        .ok_or_else(|| "shard trace row sum overflow".to_owned())?;
    }
  }
  Ok(total)
}

/// Sum `C6`-weighted logical trace rows across every shard header of `proof`
/// against `vk`.
#[cfg(feature = "stark")]
pub fn batch_proof_trace_rows(
  vk: &aiur::trace::stark::VerifyingKey,
  proof: &aiur::trace::stark::BatchProof,
) -> Result<u128, String> {
  batch_proof_trace_rows_weighted(&vk.admission().row_weights, proof)
}

/// Enforce `row_cap` (defaulting to [`GOLDILOCKS_MAX_ROW_CAP`] = `2^39` when
/// `None`) against `C6`-weighted logical trace rows using `weights`.
#[cfg(feature = "stark")]
pub fn check_proof_row_cap_weighted(
  weights: &[u64],
  proof: &aiur::trace::stark::BatchProof,
  row_cap: Option<u64>,
) -> Result<u128, String> {
  let total = batch_proof_trace_rows_weighted(weights, proof)?;
  let cap = row_cap.unwrap_or(GOLDILOCKS_MAX_ROW_CAP);
  if cap == 0 || cap > GOLDILOCKS_MAX_ROW_CAP {
    return Err(format!(
      "S8-04 row_cap {cap} out of valid Goldilocks range 1..={GOLDILOCKS_MAX_ROW_CAP}"
    ));
  }
  if total > u128::from(cap) {
    return Err(format!(
      "S8-04 row_cap refused: proof shard trace row sum {total} exceeds pinned row_cap {cap}"
    ));
  }
  Ok(total)
}

/// Enforce `row_cap` (defaulting to [`GOLDILOCKS_MAX_ROW_CAP`] = `2^39` when
/// `None`) against `vk`-weighted logical trace rows of `proof`.
#[cfg(feature = "stark")]
pub fn check_proof_row_cap(
  vk: &aiur::trace::stark::VerifyingKey,
  proof: &aiur::trace::stark::BatchProof,
  row_cap: Option<u64>,
) -> Result<u128, String> {
  check_proof_row_cap_weighted(&vk.admission().row_weights, proof, row_cap)
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::{
    PARAMS_CLAIM_LEN_CHANNEL, PARAMS_COUNT_CHANNEL, PARAMS_KEY_CHANNEL,
    PARAMS_SPAN_CHANNEL, PARAMS_TAGKEY_CHANNEL,
  };
  use aiur::{
    bytecode::{Entry, Function, Instruction, Type, VERSION},
    value::IoType,
  };
  use serde_json::json;

  fn sample_certified_program() -> Program {
    let pair = Type::Tuple { items: vec![Type::Field; 2] };
    let words8 = Type::Tuple { items: vec![Type::Field; 8] };
    let bytes64 = Type::Tuple { items: vec![Type::Field; 64] };
    let code = vec![
      Instruction::Literal { dest: 8, value: 0 },
      Instruction::Literal { dest: 9, value: 2 },
      Instruction::Literal { dest: 10, value: 3 },
      Instruction::Hint {
        channel: PARAMS_CLAIM_LEN_CHANNEL.into(),
        key_type: Type::Field,
        r#type: Type::Field,
        key: vec![8],
        dest: vec![11],
      },
      Instruction::Hint {
        channel: PARAMS_COUNT_CHANNEL.into(),
        key_type: Type::Field,
        r#type: Type::Field,
        key: vec![9],
        dest: vec![12],
      },
      Instruction::Hint {
        channel: PARAMS_KEY_CHANNEL.into(),
        key_type: pair.clone(),
        r#type: words8,
        key: vec![9, 8],
        dest: (13..21).collect(),
      },
      Instruction::Hint {
        channel: PARAMS_SPAN_CHANNEL.into(),
        key_type: pair.clone(),
        r#type: pair.clone(),
        key: vec![9, 8],
        dest: vec![21, 22],
      },
      Instruction::Hint {
        channel: PARAMS_TAGKEY_CHANNEL.into(),
        key_type: pair,
        r#type: bytes64,
        key: vec![10, 8],
        dest: (23..87).collect(),
      },
      Instruction::Ret { value: vec![] },
    ];
    Program {
      version: VERSION,
      modulus: 0xffff_ffff_0000_0001,
      no_memoize: false,
      functions: vec![Function {
        name: "IxVM::verify_claim".into(),
        params: vec![Type::Field; 8],
        result: Type::Tuple { items: vec![] },
        registers: 87,
        is_mutable: false,
        code,
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "IxVM::verify_claim".into(),
        function: 0,
        inputs: vec![IoType::Field; 8],
        output: None,
      }],
    }
  }

  fn sample_bare_program() -> Program {
    Program {
      version: VERSION,
      modulus: 0xffff_ffff_0000_0001,
      no_memoize: false,
      functions: vec![Function {
        name: "IxVM::verify_claim".into(),
        params: vec![Type::Field; 8],
        result: Type::Tuple { items: vec![] },
        registers: 8,
        is_mutable: false,
        code: vec![Instruction::Ret { value: vec![] }],
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "IxVM::verify_claim".into(),
        function: 0,
        inputs: vec![IoType::Field; 8],
        output: None,
      }],
    }
  }

  fn make_certified_pin(
    pkg_bytes: &[u8],
    prog: &Program,
    entry: &str,
  ) -> serde_json::Value {
    let prog_bytes = program_only(prog);
    json!({
      "format": FORMAT,
      "entry": entry,
      "program_bytes": prog_bytes.len(),
      "program_blake3": Digest::of(&prog_bytes).to_string(),
      "package_bytes": pkg_bytes.len(),
      "package_blake3": Digest::of(pkg_bytes).to_string(),
      "certified_build": true,
      "certified_artifact": true,
      "params_entry": true,
      "const_fold": false,
      "inline_fuse": false,
      "fuel_erase_min": MIN_FUEL_ERASE_55,
      "row_cap": 1u64 << 30,
      "static_hfuel_ok": true,
      "inlined_fn_count": 3394u64,
      "max_expand_depth": 5u64,
      "bind_slope": 63u64,
      "bind_slack": 256u64,
      "ptr_slope": 0u64,
      "ptr_slack": 0u64,
      "rom_depth": 0u64,
      "u32_d": 0u64,
      "root_address": canonical_ixvm_root_address().to_string(),
      "certified_bindings_allowlist_count": CANONICAL_IXVM_ALLOWLIST_COUNT,
      "certified_bindings_allowlist_blake3": canonical_ixvm_allowlist_blake3().to_string(),
      "vectorized": false,
      "vectorized_count": 0,
    })
  }

  #[test]
  fn accepts_valid_certified_package_and_execution_pins() {
    let prog = sample_certified_program();
    let pkg_bytes = Package { program: prog.clone(), trace: None }.encode();
    let pin = make_certified_pin(&pkg_bytes, &prog, "IxVM::verify_claim");
    let pin_bytes = serde_json::to_vec(&pin).unwrap();
    let report = check_pin_bytes(
      "pkg.pin.json",
      &pin_bytes,
      &pkg_bytes,
      Digest::of(&pkg_bytes),
      Some("IxVM::verify_claim"),
    )
    .unwrap();
    assert!(report.checked);
    assert!(report.certified_policy_enforced);
    assert_eq!(report.certified_build, Some(true));
    assert_eq!(report.certified_artifact, Some(true));
    assert_eq!(report.params_entry, Some(true));
    assert_eq!(report.const_fold, Some(false));
    assert_eq!(report.inline_fuse, Some(false));
    assert_eq!(report.fuel_erase_min, Some(MIN_FUEL_ERASE_55));
    assert_eq!(report.entry.as_deref(), Some("IxVM::verify_claim"));
    assert_eq!(
      report.root_address.as_deref(),
      Some(canonical_ixvm_root_address().to_string().as_str())
    );
    assert_eq!(
      report.certified_bindings_allowlist_count,
      Some(CANONICAL_IXVM_ALLOWLIST_COUNT)
    );
    assert_eq!(
      report.certified_bindings_allowlist_blake3.as_deref(),
      Some(canonical_ixvm_allowlist_blake3().to_string().as_str())
    );

    let exec_bytes = ExecutionPackage {
      package: Package { program: prog.clone(), trace: None },
      package_digest: Digest::of(&pkg_bytes),
      args: vec![0; 8],
      invalid_args: vec![],
      hints: vec![],
    }
    .encode();
    let exec_pin = make_certified_pin(&exec_bytes, &prog, "IxVM::verify_claim");
    let exec_pin_bytes = serde_json::to_vec(&exec_pin).unwrap();
    let exec_report = check_pin_bytes(
      "exec.pin.json",
      &exec_pin_bytes,
      &exec_bytes,
      Digest::of(&exec_bytes),
      Some("IxVM::verify_claim"),
    )
    .unwrap();
    assert!(exec_report.checked);
    assert!(exec_report.certified_policy_enforced);

    // Stage A certified stream-entry pin (`params_stream_entry=true` +
    // `byte_list_elim=true` + `inline_fuse=true`) is accepted under
    // CertifiedIxvm.
    let mut stream_pin =
      make_certified_pin(&pkg_bytes, &prog, "IxVM::verify_claim");
    stream_pin["inline_fuse"] = json!(true);
    stream_pin["u32_d"] = json!(U32_SPEC_DEPTH);
    stream_pin["params_stream_entry"] = json!(true);
    stream_pin["byte_list_elim"] = json!(true);
    let stream_pin_bytes = serde_json::to_vec(&stream_pin).unwrap();
    let stream_report = check_pin_bytes(
      "stream.pin.json",
      &stream_pin_bytes,
      &pkg_bytes,
      Digest::of(&pkg_bytes),
      Some("IxVM::verify_claim"),
    )
    .unwrap();
    assert!(stream_report.checked);
    assert!(stream_report.certified_policy_enforced);
    assert_eq!(stream_report.inline_fuse, Some(true));
  }

  #[test]
  fn refuses_wrong_format_digest_length_or_entry() {
    let prog = sample_certified_program();
    let pkg_bytes = Package { program: prog.clone(), trace: None }.encode();
    let digest = Digest::of(&pkg_bytes);
    let base = make_certified_pin(&pkg_bytes, &prog, "IxVM::verify_claim");

    // Wrong format.
    let mut bad_fmt = base.clone();
    bad_fmt["format"] = json!("ixcc-aiur-pin/99");
    assert!(
      check_pin_bytes(
        "bad-fmt",
        &serde_json::to_vec(&bad_fmt).unwrap(),
        &pkg_bytes,
        digest,
        Some("IxVM::verify_claim"),
      )
      .unwrap_err()
      .contains("unsupported format")
    );

    // Wrong package_blake3.
    let mut bad_pkg = base.clone();
    bad_pkg["package_blake3"] = json!("00".repeat(32));
    assert!(
      check_pin_bytes(
        "bad-pkg",
        &serde_json::to_vec(&bad_pkg).unwrap(),
        &pkg_bytes,
        digest,
        Some("IxVM::verify_claim"),
      )
      .unwrap_err()
      .contains("package_blake3")
    );

    // Wrong program_blake3.
    let mut bad_prog = base.clone();
    bad_prog["program_blake3"] = json!("ff".repeat(32));
    assert!(
      check_pin_bytes(
        "bad-prog",
        &serde_json::to_vec(&bad_prog).unwrap(),
        &pkg_bytes,
        digest,
        Some("IxVM::verify_claim"),
      )
      .unwrap_err()
      .contains("program_blake3")
    );

    // Wrong package_bytes.
    let mut bad_len = base.clone();
    bad_len["package_bytes"] = json!(pkg_bytes.len() + 1);
    assert!(
      check_pin_bytes(
        "bad-len",
        &serde_json::to_vec(&bad_len).unwrap(),
        &pkg_bytes,
        digest,
        Some("IxVM::verify_claim"),
      )
      .unwrap_err()
      .contains("package_bytes")
    );

    // Wrong entry.
    assert!(
      check_pin_bytes(
        "bad-entry",
        &serde_json::to_vec(&base).unwrap(),
        &pkg_bytes,
        digest,
        Some("Other::entry"),
      )
      .unwrap_err()
      .contains("entry")
    );
  }

  #[test]
  fn refuses_uncertified_metadata_by_default_and_allows_explicit_opt_in() {
    let prog = sample_certified_program();
    let pkg_bytes = Package { program: prog.clone(), trace: None }.encode();
    let digest = Digest::of(&pkg_bytes);
    let base = make_certified_pin(&pkg_bytes, &prog, "IxVM::verify_claim");

    let mut cases: Vec<(&str, serde_json::Value, &str)> = Vec::new();
    let mut push_case = |label: &'static str,
                         mutate: fn(&mut serde_json::Value),
                         needle: &'static str| {
      let mut v = base.clone();
      mutate(&mut v);
      cases.push((label, v, needle));
    };

    push_case(
      "certified_build=false",
      |v| v["certified_build"] = json!(false),
      "certified_build",
    );
    push_case(
      "certified_build missing",
      |v| {
        v.as_object_mut().unwrap().remove("certified_build");
      },
      "certified_build",
    );
    push_case(
      "certified_artifact=false",
      |v| v["certified_artifact"] = json!(false),
      "certified_artifact",
    );
    push_case(
      "params_entry=false",
      |v| v["params_entry"] = json!(false),
      "params_entry",
    );
    push_case(
      "const_fold missing",
      |v| {
        v.as_object_mut().unwrap().remove("const_fold");
      },
      "const_fold",
    );
    push_case(
      "inline_fuse missing",
      |v| {
        v.as_object_mut().unwrap().remove("inline_fuse");
      },
      "inline_fuse",
    );
    push_case(
      "fuel_erase_min below 2^55",
      |v| v["fuel_erase_min"] = json!(MIN_FUEL_ERASE_55 - 1),
      "fuel_erase_min",
    );
    push_case(
      "fuel_erase_min=100",
      |v| v["fuel_erase_min"] = json!(100u64),
      "fuel_erase_min",
    );
    push_case(
      "fuel_erase_min missing",
      |v| {
        v.as_object_mut().unwrap().remove("fuel_erase_min");
      },
      "fuel_erase_min",
    );
    push_case(
      "vectorized=true with vectorized_count=0",
      |v| v["vectorized"] = json!(true),
      "vectorized",
    );
    push_case(
      "vectorized missing",
      |v| {
        v.as_object_mut().unwrap().remove("vectorized");
      },
      "vectorized",
    );
    push_case(
      "vectorized=false with vectorized_count=1",
      |v| v["vectorized_count"] = json!(1u64),
      "vectorized_count",
    );
    push_case(
      "vectorized_count missing",
      |v| {
        v.as_object_mut().unwrap().remove("vectorized_count");
      },
      "vectorized_count",
    );
    push_case(
      "row_cap missing",
      |v| {
        v.as_object_mut().unwrap().remove("row_cap");
      },
      "row_cap",
    );
    push_case(
      "static_hfuel_ok=false",
      |v| v["static_hfuel_ok"] = json!(false),
      "static_hfuel_ok",
    );
    push_case(
      "static_hfuel_ok missing",
      |v| {
        v.as_object_mut().unwrap().remove("static_hfuel_ok");
      },
      "static_hfuel_ok",
    );
    push_case(
      "spoofed static_hfuel_ok=true at row_cap=2^39 with blake3 bind_slope=63",
      |v| v["row_cap"] = json!(GOLDILOCKS_MAX_ROW_CAP),
      "S8-04 parametric clock bound failed",
    );
    push_case(
      "inlined_fn_count missing",
      |v| {
        v.as_object_mut().unwrap().remove("inlined_fn_count");
      },
      "inlined_fn_count",
    );
    push_case(
      "inlined_fn_count=0",
      |v| v["inlined_fn_count"] = json!(0),
      "inlined_fn_count",
    );
    push_case(
      "max_expand_depth missing",
      |v| {
        v.as_object_mut().unwrap().remove("max_expand_depth");
      },
      "max_expand_depth",
    );
    push_case(
      "bind_slope missing",
      |v| {
        v.as_object_mut().unwrap().remove("bind_slope");
      },
      "bind_slope",
    );
    push_case(
      "bind_slack missing",
      |v| {
        v.as_object_mut().unwrap().remove("bind_slack");
      },
      "bind_slack",
    );
    push_case(
      "ptr_slope missing",
      |v| {
        v.as_object_mut().unwrap().remove("ptr_slope");
      },
      "ptr_slope",
    );
    push_case(
      "ptr_slack missing",
      |v| {
        v.as_object_mut().unwrap().remove("ptr_slack");
      },
      "ptr_slack",
    );
    push_case(
      "rom_depth missing",
      |v| {
        v.as_object_mut().unwrap().remove("rom_depth");
      },
      "rom_depth",
    );
    push_case(
      "u32_d missing",
      |v| {
        v.as_object_mut().unwrap().remove("u32_d");
      },
      "u32_d",
    );
    push_case(
      "params_stream_entry=true",
      |v| v["params_stream_entry"] = json!(true),
      "params_stream_entry",
    );
    push_case(
      "byte_list_elim=true without params_stream_entry",
      |v| {
        v["inline_fuse"] = json!(true);
        v["u32_d"] = json!(U32_SPEC_DEPTH);
        v["byte_list_elim"] = json!(true);
      },
      "byte_list_elim",
    );
    push_case(
      "byte_list_elim=true without inline_fuse",
      |v| {
        v["inline_fuse"] = json!(false);
        v["params_stream_entry"] = json!(true);
        v["byte_list_elim"] = json!(true);
      },
      "byte_list_elim",
    );
    push_case(
      "recursive_entry=true",
      |v| v["recursive_entry"] = json!(true),
      "recursive_entry",
    );
    push_case(
      "bignat_proof_fragment=true",
      |v| v["bignat_proof_fragment"] = json!(true),
      "bignat_proof_fragment",
    );
    push_case(
      "aggregation_wrap_shape",
      |v| v["aggregation_wrap_shape"] = json!(0u64),
      "aggregation_wrap_shape",
    );
    push_case(
      "aggregation_pair_shape",
      |v| v["aggregation_pair_shape"] = json!(1u64),
      "aggregation_pair_shape",
    );
    push_case(
      "missing entry",
      |v| {
        v.as_object_mut().unwrap().remove("entry");
      },
      "entry",
    );

    for (label, bad_pin, needle) in cases {
      let bytes = serde_json::to_vec(&bad_pin).unwrap();
      let err = check_pin_bytes(
        label,
        &bytes,
        &pkg_bytes,
        digest,
        Some("IxVM::verify_claim"),
      )
      .expect_err(&format!("{label} must be refused under CertifiedIxvm"));
      assert!(
        err.contains(needle),
        "{label}: expected error containing {needle:?}, got {err:?}"
      );

      // Explicit opt-in succeeds (for cases with valid format/digests/entry).
      let report = check_pin_bytes_with_policy(
        label,
        &bytes,
        &pkg_bytes,
        digest,
        Some("IxVM::verify_claim"),
        PinPolicy::AllowUncertified,
      )
      .unwrap_or_else(|e| {
        panic!("{label} should pass under AllowUncertified: {e}")
      });
      assert!(report.checked);
      assert!(!report.certified_policy_enforced);
    }
    // Valid certified vectorized pin (`vectorized=true`, `vectorized_count=3`)
    // is accepted under `PinPolicy::CertifiedIxvm`.
    let mut vec_ok = base.clone();
    vec_ok["vectorized"] = json!(true);
    vec_ok["vectorized_count"] = json!(3u64);
    let vec_ok_bytes = serde_json::to_vec(&vec_ok).unwrap();
    let vec_report = check_pin_bytes(
      "vectorized=true, vectorized_count=3",
      &vec_ok_bytes,
      &pkg_bytes,
      digest,
      Some("IxVM::verify_claim"),
    )
    .expect("consistent vectorized pin (true/3) must pass under CertifiedIxvm");
    assert!(vec_report.checked);
    assert!(vec_report.certified_policy_enforced);
    assert_eq!(vec_report.vectorized, Some(true));

    // Out-of-range row_cap (0 or > 2^39) fails closed under BOTH policies.
    for (label, bad_rc) in
      [("row_cap=0", 0u64), ("row_cap=2^39+1", GOLDILOCKS_MAX_ROW_CAP + 1)]
    {
      let mut bad = base.clone();
      bad["row_cap"] = json!(bad_rc);
      let bytes = serde_json::to_vec(&bad).unwrap();
      for policy in [PinPolicy::CertifiedIxvm, PinPolicy::AllowUncertified] {
        let err = check_pin_bytes_with_policy(
          label,
          &bytes,
          &pkg_bytes,
          digest,
          Some("IxVM::verify_claim"),
          policy,
        )
        .expect_err(&format!("{label} must fail under {policy:?}"));
        assert!(err.contains("row_cap"), "{label}: {err}");
      }
    }

    // Direct check_static_hfuel_parametric sanity (matching CertifiedBuild.lean).
    assert!(check_static_hfuel_parametric(
      false,
      1u64 << 30,
      MIN_FUEL_ERASE_55,
      3394,
      5,
      63,
      256,
      0,
      0,
      0,
      0,
      false
    ));
    assert!(!check_static_hfuel_parametric(
      false,
      GOLDILOCKS_MAX_ROW_CAP,
      MIN_FUEL_ERASE_55,
      3394,
      5,
      63,
      256,
      0,
      0,
      0,
      0,
      false
    ));
    assert!(check_static_hfuel_parametric(
      false,
      GOLDILOCKS_MAX_ROW_CAP,
      1u64 << 61,
      3394,
      5,
      63,
      256,
      0,
      0,
      0,
      0,
      false
    ));
  }

  #[test]
  fn refuses_missing_params_entry_abi_or_guess_hints_in_bytecode() {
    // 1. Artifact missing ixvm.params.* channels is refused under CertifiedIxvm.
    let bare = sample_bare_program();
    let bare_bytes = Package { program: bare.clone(), trace: None }.encode();
    let bare_digest = Digest::of(&bare_bytes);
    let bare_pin = make_certified_pin(&bare_bytes, &bare, "IxVM::verify_claim");
    let err = check_pin_bytes(
      "bare-abi",
      &serde_json::to_vec(&bare_pin).unwrap(),
      &bare_bytes,
      bare_digest,
      Some("IxVM::verify_claim"),
    )
    .unwrap_err();
    assert!(
      err.contains("missing --params-entry hint channel"),
      "unexpected error: {err}"
    );
    // Opt-in accepts the digest-matched bare program.
    check_pin_bytes_with_policy(
      "bare-abi-opt-in",
      &serde_json::to_vec(&bare_pin).unwrap(),
      &bare_bytes,
      bare_digest,
      Some("IxVM::verify_claim"),
      PinPolicy::AllowUncertified,
    )
    .unwrap();

    // 2. Artifact containing an uncertified `ixcc.guess.*` hint is refused.
    let mut guessed = sample_certified_program();
    guessed.functions[0].registers += 1;
    let guess_dest = guessed.functions[0].registers - 1;
    let ret_pos = guessed.functions[0].code.len() - 1;
    guessed.functions[0].code.insert(
      ret_pos,
      Instruction::Hint {
        channel: "ixcc.guess.helper".into(),
        key_type: Type::Field,
        r#type: Type::Field,
        key: vec![0],
        dest: vec![guess_dest],
      },
    );
    let g_bytes = Package { program: guessed.clone(), trace: None }.encode();
    let g_digest = Digest::of(&g_bytes);
    let g_pin = make_certified_pin(&g_bytes, &guessed, "IxVM::verify_claim");
    let err = check_pin_bytes(
      "guessed-abi",
      &serde_json::to_vec(&g_pin).unwrap(),
      &g_bytes,
      g_digest,
      Some("IxVM::verify_claim"),
    )
    .unwrap_err();
    assert!(
      err.contains("uncertified guess hint channel"),
      "unexpected error: {err}"
    );
  }

  #[test]
  fn certified_policy_requires_canonical_ixvm_entry_while_uncertified_allows_params_entry()
   {
    let mut prog = sample_certified_program();
    prog.functions[0].name = crate::PARAMS_ENTRY.into();
    prog.entries[0].name = crate::PARAMS_ENTRY.into();
    let pkg_bytes = Package { program: prog.clone(), trace: None }.encode();
    let digest = Digest::of(&pkg_bytes);
    let pin = make_certified_pin(&pkg_bytes, &prog, crate::PARAMS_ENTRY);
    let pin_bytes = serde_json::to_vec(&pin).unwrap();

    let err = check_pin_bytes(
      "params-entry-pin",
      &pin_bytes,
      &pkg_bytes,
      digest,
      Some(crate::PARAMS_ENTRY),
    )
    .unwrap_err();
    assert!(
      err.contains("entry: expected \"IxVM::verify_claim\""),
      "unexpected error: {err}"
    );

    let report = check_pin_bytes_with_policy(
      "params-entry-pin",
      &pin_bytes,
      &pkg_bytes,
      digest,
      Some(crate::PARAMS_ENTRY),
      PinPolicy::AllowUncertified,
    )
    .unwrap();
    assert!(!report.certified_policy_enforced);
    assert_eq!(report.entry.as_deref(), Some(crate::PARAMS_ENTRY));
  }

  #[cfg(feature = "stark")]
  #[test]
  fn circuit_row_weight_handles_vectorized_rom_k8() {
    use aiur::{
      bytecode::{Entry, Function, Instruction, Program, Type, VERSION},
      trace::{
        Action, Chip, ChipDepth, ColumnWrite, FunctionPlan, MemoryLookup,
        Polynomial, PopulationStep, TraceArtifact, TracePlan,
        stark::{Backend, Parameters, VerifyingKey, planning::Options},
      },
      value::IoType,
    };
    use multi_stark::p3_field::PrimeCharacteristicRing;

    let tup3 = Type::Tuple { items: vec![Type::Field; 3] };
    let program = Program {
      version: VERSION,
      modulus: 0xffff_ffff_0000_0001,
      no_memoize: false,
      functions: vec![Function {
        name: "main".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 2,
        is_mutable: false,
        code: vec![
          Instruction::Store {
            r#type: tup3.clone(),
            value: vec![0, 0, 0],
            dest: 1,
          },
          Instruction::Ret { value: vec![0] },
        ],
      }],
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
    let trace = TraceArtifact {
      version: 4,
      modulus: 0xffff_ffff_0000_0001,
      limbs: vec![],
      chips: vec![Chip {
        name: "main".into(),
        width: 3,
        activation: 2,
        inputs: vec![0],
        output: vec![Polynomial::Var(0)],
        constraints: vec![Polynomial::Mul(Box::new([
          Polynomial::Var(2),
          Polynomial::Sub(Box::new([Polynomial::Var(2), Polynomial::Const(1)])),
        ]))],
        sends: vec![],
        memory: vec![MemoryLookup {
          r#type: tup3.clone(),
          address: Polynomial::Var(1),
          values: vec![Polynomial::Var(0); 3],
          enable: Polynomial::Var(2),
        }],
        depth: ChipDepth::default(),
      }],
      functions: vec![FunctionPlan {
        name: "main".into(),
        chip: "main".into(),
        witnesses: 2,
        inputs: vec![0],
        output: vec![0],
        steps: vec![PopulationStep {
          guard: Polynomial::Const(1),
          action: Action::Store {
            r#type: tup3,
            values: vec![Polynomial::Var(0); 3],
            dest: 1,
          },
        }],
        writes: (0..2)
          .map(|col| ColumnWrite {
            column: col,
            source: col,
            guard: Polynomial::Const(1),
          })
          .collect(),
      }],
      groups: vec![],
      vectorized: vec![],
    };

    let checked = program.check_field::<multi_stark::types::Val>().unwrap();
    let plan = TracePlan::new(&checked, trace).unwrap();
    let backend =
      Backend::for_batch_on_device(&plan, Parameters::default(), None).unwrap();
    let vk = VerifyingKey::from_bytes(&backend.verifying_key_bytes().unwrap())
      .unwrap();
    let weights = circuit_row_weights(&vk.system().circuits);
    assert_eq!(weights, vec![1, 8]);

    let record =
      checked.execute("main", vec![multi_stark::types::Val::ONE]).unwrap();
    let plan_summary =
      backend.plan_batch(&record, &Options::default()).unwrap();
    let layout = plan_summary.layout.as_ref().unwrap();
    let batch = backend
      .prove_incremental(
        &record,
        "main",
        &[multi_stark::types::Val::ONE],
        &record.output,
        layout,
        plan_summary.retention(),
      )
      .unwrap();
    let rows = batch_proof_trace_rows(&vk, &batch).unwrap();
    assert_eq!(rows, 9);
    let err =
      check_proof_row_cap_weighted(&weights, &batch, Some(8)).unwrap_err();
    assert!(err.contains("S8-04 row_cap refused"), "{err}");
  }

  #[test]
  fn refuses_omitted_s804_clock_params_under_certified_policy() {
    let prog = sample_certified_program();
    let pkg_bytes = Package { program: prog.clone(), trace: None }.encode();
    let digest = Digest::of(&pkg_bytes);
    let base = make_certified_pin(&pkg_bytes, &prog, "IxVM::verify_claim");

    for field in [
      "bind_slope",
      "bind_slack",
      "ptr_slope",
      "ptr_slack",
      "rom_depth",
      "u32_d",
    ] {
      let mut tampered = base.clone();
      tampered.as_object_mut().unwrap().remove(field);
      let bytes = serde_json::to_vec(&tampered).unwrap();
      let err = check_pin_bytes_with_policy(
        field,
        &bytes,
        &pkg_bytes,
        digest,
        Some("IxVM::verify_claim"),
        PinPolicy::CertifiedIxvm,
      )
      .unwrap_err();
      assert!(
        err.contains(field)
          && err.contains("missing required S8-04 clock-bound parameter"),
        "omitting `{field}` should fail closed with explicit error, got: {err}"
      );
    }
  }

  #[test]
  fn refuses_grouped_call_depth_above_nat_limit_56() {
    let prog = sample_certified_program();
    let pkg_bytes = Package { program: prog.clone(), trace: None }.encode();
    let digest = Digest::of(&pkg_bytes);

    // Wave 16 Finding 1A counterexample:
    // row_cap = 2^39, inlined_fn_count = 16384, max_expand_depth = 8,
    // bind_slope = 63, bind_slack = 256, fuel_erase_min = 2^63.
    // check_static_hfuel_parametric passes, yet groupedCallDepth + 1 = 9 * 2^53 + 9 > 2^56!
    assert!(check_static_hfuel_parametric(
      false,
      GOLDILOCKS_MAX_ROW_CAP,
      1u64 << 63,
      16384,
      8,
      63,
      256,
      0,
      0,
      0,
      0,
      false
    ));
    assert!(!check_grouped_call_depth_cap(
      GOLDILOCKS_MAX_ROW_CAP,
      16384,
      8,
      false,
      0
    ));
    // Overflow safety: extreme u64::MAX inputs fail closed without panic.
    assert!(!check_grouped_call_depth_cap(
      u64::MAX,
      u64::MAX,
      u64::MAX,
      false,
      0
    ));
    assert!(!check_grouped_call_depth_cap(1, 1, u64::MAX, false, 0));
    assert!(!check_grouped_call_depth_cap(u64::MAX, 1, 0, true, u64::MAX));

    let mut overflow_pin =
      make_certified_pin(&pkg_bytes, &prog, "IxVM::verify_claim");
    let obj = overflow_pin.as_object_mut().unwrap();
    obj.insert("row_cap".into(), json!(GOLDILOCKS_MAX_ROW_CAP));
    obj.insert("inlined_fn_count".into(), json!(16384u64));
    obj.insert("max_expand_depth".into(), json!(8u64));
    obj.insert("bind_slope".into(), json!(63u64));
    obj.insert("bind_slack".into(), json!(256u64));
    obj.insert("fuel_erase_min".into(), json!(1u64 << 63));
    let bytes = serde_json::to_vec(&overflow_pin).unwrap();

    let err = check_pin_bytes_with_policy(
      "depth-overflow-56",
      &bytes,
      &pkg_bytes,
      digest,
      Some("IxVM::verify_claim"),
      PinPolicy::CertifiedIxvm,
    )
    .expect_err(
      "grouped_call_depth + 1 > 2^56 must be refused under CertifiedIxvm",
    );
    assert!(
      err.contains("grouped_call_depth") && err.contains("2^56"),
      "unexpected error: {err}"
    );
    // Explicit AllowUncertified opt-in still accepts matching digests.
    check_pin_bytes_with_policy(
      "depth-overflow-56-optin",
      &bytes,
      &pkg_bytes,
      digest,
      Some("IxVM::verify_claim"),
      PinPolicy::AllowUncertified,
    )
    .expect("AllowUncertified opt-in should accept digest-matched pin");

    // Positive control: row_cap = 2^39, ifc = 3394, med = 5, fuel = 2^61 has
    // groupedCallDepth + 1 = 2^39 * 3394 * 6 + 6 < 2^56 and passes CertifiedIxvm.
    assert!(check_grouped_call_depth_cap(
      GOLDILOCKS_MAX_ROW_CAP,
      3394,
      5,
      false,
      0
    ));
    let mut valid_pin =
      make_certified_pin(&pkg_bytes, &prog, "IxVM::verify_claim");
    let vobj = valid_pin.as_object_mut().unwrap();
    vobj.insert("row_cap".into(), json!(GOLDILOCKS_MAX_ROW_CAP));
    vobj.insert("inlined_fn_count".into(), json!(3394u64));
    vobj.insert("max_expand_depth".into(), json!(5u64));
    vobj.insert("fuel_erase_min".into(), json!(1u64 << 61));
    check_pin_bytes_with_policy(
      "depth-ok-56",
      &serde_json::to_vec(&valid_pin).unwrap(),
      &pkg_bytes,
      digest,
      Some("IxVM::verify_claim"),
      PinPolicy::CertifiedIxvm,
    )
    .expect("valid 2^39 pin within 2^56 depth cap must pass CertifiedIxvm");
  }

  #[test]
  fn validates_optional_rom_depth_per_row_consistency() {
    let prog = sample_certified_program();
    let pkg_bytes = Package { program: prog.clone(), trace: None }.encode();
    let digest = Digest::of(&pkg_bytes);
    let rc: u64 = 1u64 << 30;
    let rdpr: u64 = 100_000;
    let rd: u64 = rc * rdpr;

    let mut consistent_pin =
      make_certified_pin(&pkg_bytes, &prog, "IxVM::verify_claim");
    let obj = consistent_pin.as_object_mut().unwrap();
    obj.insert("row_cap".into(), json!(rc));
    obj.insert("inlined_fn_count".into(), json!(100u64));
    obj.insert("max_expand_depth".into(), json!(5u64));
    obj.insert("ptr_slope".into(), json!(50u64));
    obj.insert("ptr_slack".into(), json!(0u64));
    obj.insert("rom_depth".into(), json!(rd));
    obj.insert("rom_depth_per_row".into(), json!(rdpr));
    obj.insert("fuel_erase_min".into(), json!(1u64 << 61));

    check_pin_bytes_with_policy(
      "rdpr-consistent",
      &serde_json::to_vec(&consistent_pin).unwrap(),
      &pkg_bytes,
      digest,
      Some("IxVM::verify_claim"),
      PinPolicy::CertifiedIxvm,
    )
    .expect("consistent rom_depth_per_row must pass CertifiedIxvm");

    // Inconsistent rom_depth_per_row (rom_depth != row_cap * rom_depth_per_row) fails closed.
    let mut bad_rdpr = consistent_pin.clone();
    bad_rdpr["rom_depth_per_row"] = json!(1u64);
    let err = check_pin_bytes_with_policy(
      "rdpr-mismatch",
      &serde_json::to_vec(&bad_rdpr).unwrap(),
      &pkg_bytes,
      digest,
      Some("IxVM::verify_claim"),
      PinPolicy::CertifiedIxvm,
    )
    .expect_err("inconsistent rom_depth_per_row must fail closed");
    assert!(
      err.contains("rom_depth_per_row") && err.contains("inconsistent"),
      "unexpected error: {err}"
    );

    // Overflowing rom_depth_per_row fails closed without panicking.
    let mut overflow_rdpr = consistent_pin.clone();
    overflow_rdpr["rom_depth_per_row"] = json!(u64::MAX);
    let err_ovf = check_pin_bytes_with_policy(
      "rdpr-overflow",
      &serde_json::to_vec(&overflow_rdpr).unwrap(),
      &pkg_bytes,
      digest,
      Some("IxVM::verify_claim"),
      PinPolicy::CertifiedIxvm,
    )
    .expect_err("overflowing rom_depth_per_row must fail closed");
    assert!(err_ovf.contains("rom_depth_per_row"), "{err_ovf}");

    // Non-u64 rom_depth_per_row fails closed.
    let mut bad_type = consistent_pin.clone();
    bad_type["rom_depth_per_row"] = json!("not-a-u64");
    let err_ty = check_pin_bytes_with_policy(
      "rdpr-bad-type",
      &serde_json::to_vec(&bad_type).unwrap(),
      &pkg_bytes,
      digest,
      Some("IxVM::verify_claim"),
      PinPolicy::CertifiedIxvm,
    )
    .expect_err("non-u64 rom_depth_per_row must fail closed");
    assert!(err_ty.contains("rom_depth_per_row"), "{err_ty}");

    // ptr_slope == 0 with rom_depth == 0 and rom_depth_per_row == 0 passes,
    // while mismatched non-zero rom_depth_per_row or rom_depth fails closed.
    let mut zero_rom = consistent_pin;
    zero_rom["ptr_slope"] = json!(0u64);
    zero_rom["rom_depth"] = json!(0u64);
    zero_rom["rom_depth_per_row"] = json!(0u64);
    check_pin_bytes_with_policy(
      "rdpr-zero-ok",
      &serde_json::to_vec(&zero_rom).unwrap(),
      &pkg_bytes,
      digest,
      Some("IxVM::verify_claim"),
      PinPolicy::CertifiedIxvm,
    )
    .expect("ptr_slope=0 with rom_depth=0, rom_depth_per_row=0 must pass");
    assert!(check_rom_depth_per_row(rc, 0, 0, Some(0)));
    assert!(!check_rom_depth_per_row(rc, 0, 0, Some(1)));
    assert!(!check_rom_depth_per_row(rc, 0, 1, Some(0)));
    assert!(!check_rom_depth_per_row(0, 0, 0, Some(0)));

    let mut zero_rom_bad = zero_rom;
    zero_rom_bad["rom_depth_per_row"] = json!(1u64);
    let err_zero = check_pin_bytes_with_policy(
      "rdpr-zero-bad",
      &serde_json::to_vec(&zero_rom_bad).unwrap(),
      &pkg_bytes,
      digest,
      Some("IxVM::verify_claim"),
      PinPolicy::CertifiedIxvm,
    )
    .expect_err("ptr_slope=0 with mismatched rom_depth_per_row must fail");
    assert!(
      err_zero.contains("rom_depth_per_row")
        && err_zero.contains("inconsistent"),
      "{err_zero}"
    );
  }

  #[test]
  fn accepts_certified_fused_const_fold_pin_and_refuses_8x_depth_overflow() {
    let prog = sample_certified_program();
    let pkg_bytes = Package { program: prog.clone(), trace: None }.encode();
    let digest = Digest::of(&pkg_bytes);
    let row_cap_37: u64 = 1u64 << 37;

    // Positive certified fused + const_fold preset pin:
    // row_cap = 2^37, fuel_erase_min = 2^61, ifc = 3394, med = 5,
    // bind_slope = 63, bind_slack = 256, u32_d = 16.
    assert!(check_grouped_call_depth_cap(row_cap_37, 3394, 5, true, 16));
    assert!(check_static_hfuel_parametric(
      true,
      row_cap_37,
      1u64 << 61,
      3394,
      5,
      63,
      256,
      0,
      0,
      0,
      16,
      true
    ));
    let mut fused_pin =
      make_certified_pin(&pkg_bytes, &prog, "IxVM::verify_claim");
    let fobj = fused_pin.as_object_mut().unwrap();
    fobj.insert("const_fold".into(), json!(true));
    fobj.insert("inline_fuse".into(), json!(true));
    fobj.insert("row_cap".into(), json!(row_cap_37));
    fobj.insert("fuel_erase_min".into(), json!(1u64 << 61));
    fobj.insert("u32_d".into(), json!(16u64));
    let report = check_pin_bytes(
      "fused-const-fold-2p37",
      &serde_json::to_vec(&fused_pin).unwrap(),
      &pkg_bytes,
      digest,
      Some("IxVM::verify_claim"),
    )
    .expect("certified fused + const_fold pin at row_cap=2^37 must pass");
    assert!(report.checked);
    assert!(report.certified_policy_enforced);
    assert_eq!(report.const_fold, Some(true));
    assert_eq!(report.inline_fuse, Some(true));
    assert_eq!(report.row_cap, Some(row_cap_37));

    // Negative 8x 2^56 depth-cap control: at inline_fuse = true,
    // row_cap = 2^39, ifc = 3394, med = 5, u32_d = 16, fuel_erase_min = 2^63
    // passes check_static_hfuel_parametric, yet 8 * grouped + 263 > 2^56!
    assert!(check_static_hfuel_parametric(
      true,
      GOLDILOCKS_MAX_ROW_CAP,
      1u64 << 63,
      3394,
      5,
      63,
      256,
      0,
      0,
      0,
      16,
      true
    ));
    assert!(!check_grouped_call_depth_cap(
      GOLDILOCKS_MAX_ROW_CAP,
      3394,
      5,
      true,
      16
    ));
    let mut fused_overflow = fused_pin;
    let ovf_obj = fused_overflow.as_object_mut().unwrap();
    ovf_obj.insert("row_cap".into(), json!(GOLDILOCKS_MAX_ROW_CAP));
    ovf_obj.insert("fuel_erase_min".into(), json!(1u64 << 63));
    let err = check_pin_bytes(
      "fused-depth-overflow-2p39",
      &serde_json::to_vec(&fused_overflow).unwrap(),
      &pkg_bytes,
      digest,
      Some("IxVM::verify_claim"),
    )
    .expect_err("fused row_cap=2^39 must be rejected by 8x 2^56 depth cap");
    assert!(
      err.contains("grouped_call_depth") && err.contains("2^56"),
      "unexpected error: {err}"
    );

    // Negative control: inline_fuse = true with u32_d < U32_SPEC_DEPTH (16)
    // must be refused by both check_grouped_call_depth_cap and CertifiedIxvm.
    assert!(!check_grouped_call_depth_cap(row_cap_37, 3394, 5, true, 0));
    assert!(!check_grouped_call_depth_cap(
      row_cap_37,
      3394,
      5,
      true,
      U32_SPEC_DEPTH - 1
    ));
    assert!(check_grouped_call_depth_cap(
      row_cap_37,
      3394,
      5,
      true,
      U32_SPEC_DEPTH
    ));
    let mut low_u32_d =
      make_certified_pin(&pkg_bytes, &prog, "IxVM::verify_claim");
    let lobj = low_u32_d.as_object_mut().unwrap();
    lobj.insert("const_fold".into(), json!(true));
    lobj.insert("inline_fuse".into(), json!(true));
    lobj.insert("row_cap".into(), json!(row_cap_37));
    lobj.insert("fuel_erase_min".into(), json!(1u64 << 61));
    lobj.insert("u32_d".into(), json!(U32_SPEC_DEPTH - 1));
    let err_u32 = check_pin_bytes(
      "fused-low-u32-d",
      &serde_json::to_vec(&low_u32_d).unwrap(),
      &pkg_bytes,
      digest,
      Some("IxVM::verify_claim"),
    )
    .expect_err("inline_fuse=true with u32_d < 16 must be rejected");
    assert!(
      err_u32.contains("u32_d") && err_u32.contains("16"),
      "unexpected error: {err_u32}"
    );

    // Exact +1024 const_fold fuel-slack boundary check.
    let base_bound: u64 = 64 * ((1u64 << 30) * 3394 * 6 + 5) + 256;
    assert!(check_static_hfuel_parametric(
      false,
      1u64 << 30,
      base_bound,
      3394,
      5,
      63,
      256,
      0,
      0,
      0,
      0,
      false
    ));
    assert!(check_static_hfuel_parametric(
      false,
      1u64 << 30,
      base_bound + 1024,
      3394,
      5,
      63,
      256,
      0,
      0,
      0,
      0,
      true
    ));
    assert!(!check_static_hfuel_parametric(
      false,
      1u64 << 30,
      base_bound + 1023,
      3394,
      5,
      63,
      256,
      0,
      0,
      0,
      0,
      true
    ));
  }

  #[test]
  fn refuses_missing_null_tampered_and_malformed_f47_identity_fields() {
    let prog = sample_certified_program();
    let pkg_bytes = Package { program: prog.clone(), trace: None }.encode();
    let digest = Digest::of(&pkg_bytes);
    let base = make_certified_pin(&pkg_bytes, &prog, "IxVM::verify_claim");
    let tampered = "ee".repeat(64);

    // Omitted, null, and tampered values fail closed under CertifiedIxvm
    // and are allowed only under explicit AllowUncertified opt-in.
    let policy_cases: Vec<(&str, serde_json::Value, &str)> = vec![
      (
        "omitted root_address",
        {
          let mut v = base.clone();
          v.as_object_mut().unwrap().remove("root_address");
          v
        },
        "root_address",
      ),
      (
        "null root_address",
        {
          let mut v = base.clone();
          v["root_address"] = json!(null);
          v
        },
        "root_address",
      ),
      (
        "tampered root_address",
        {
          let mut v = base.clone();
          v["root_address"] = json!(tampered);
          v
        },
        "root_address",
      ),
      (
        "omitted certified_bindings_allowlist_count",
        {
          let mut v = base.clone();
          v.as_object_mut()
            .unwrap()
            .remove("certified_bindings_allowlist_count");
          v
        },
        "certified_bindings_allowlist_count",
      ),
      (
        "null certified_bindings_allowlist_count",
        {
          let mut v = base.clone();
          v["certified_bindings_allowlist_count"] = json!(null);
          v
        },
        "certified_bindings_allowlist_count",
      ),
      (
        "tampered certified_bindings_allowlist_count=21",
        {
          let mut v = base.clone();
          v["certified_bindings_allowlist_count"] = json!(21u64);
          v
        },
        "certified_bindings_allowlist_count",
      ),
      (
        "tampered certified_bindings_allowlist_count=23",
        {
          let mut v = base.clone();
          v["certified_bindings_allowlist_count"] = json!(23u64);
          v
        },
        "certified_bindings_allowlist_count",
      ),
      (
        "tampered certified_bindings_allowlist_count=22",
        {
          let mut v = base.clone();
          v["certified_bindings_allowlist_count"] = json!(22u64);
          v
        },
        "certified_bindings_allowlist_count",
      ),
      (
        "tampered certified_bindings_allowlist_count=26",
        {
          let mut v = base.clone();
          v["certified_bindings_allowlist_count"] = json!(26u64);
          v
        },
        "certified_bindings_allowlist_count",
      ),
      (
        "tampered certified_bindings_allowlist_count=28",
        {
          let mut v = base.clone();
          v["certified_bindings_allowlist_count"] = json!(28u64);
          v
        },
        "certified_bindings_allowlist_count",
      ),
      (
        "tampered certified_bindings_allowlist_count=31",
        {
          let mut v = base.clone();
          v["certified_bindings_allowlist_count"] = json!(31u64);
          v
        },
        "certified_bindings_allowlist_count",
      ),
      (
        "omitted certified_bindings_allowlist_blake3",
        {
          let mut v = base.clone();
          v.as_object_mut()
            .unwrap()
            .remove("certified_bindings_allowlist_blake3");
          v
        },
        "certified_bindings_allowlist_blake3",
      ),
      (
        "null certified_bindings_allowlist_blake3",
        {
          let mut v = base.clone();
          v["certified_bindings_allowlist_blake3"] = json!(null);
          v
        },
        "certified_bindings_allowlist_blake3",
      ),
      (
        "tampered certified_bindings_allowlist_blake3",
        {
          let mut v = base.clone();
          v["certified_bindings_allowlist_blake3"] = json!(tampered);
          v
        },
        "certified_bindings_allowlist_blake3",
      ),
    ];

    for (label, pin_val, needle) in policy_cases {
      let bytes = serde_json::to_vec(&pin_val).unwrap();
      let err = check_pin_bytes_with_policy(
        label,
        &bytes,
        &pkg_bytes,
        digest,
        Some("IxVM::verify_claim"),
        PinPolicy::CertifiedIxvm,
      )
      .unwrap_err();
      assert!(
        err.contains(needle),
        "{label}: expected error containing {needle:?}, got {err:?}"
      );
      let uncert = check_pin_bytes_with_policy(
        label,
        &bytes,
        &pkg_bytes,
        digest,
        Some("IxVM::verify_claim"),
        PinPolicy::AllowUncertified,
      )
      .unwrap_or_else(|e| {
        panic!("{label}: AllowUncertified unexpectedly rejected: {e}")
      });
      assert!(!uncert.certified_policy_enforced);
    }

    // Malformed types / non-64-hex digests MUST fail unconditionally under
    // BOTH PinPolicy::CertifiedIxvm AND PinPolicy::AllowUncertified.
    let malformed_cases: Vec<(&str, serde_json::Value, &str)> = vec![
      (
        "malformed root_address short hex",
        {
          let mut v = base.clone();
          v["root_address"] = json!("deadbeef");
          v
        },
        "root_address",
      ),
      (
        "malformed root_address wrong type",
        {
          let mut v = base.clone();
          v["root_address"] = json!(42u64);
          v
        },
        "root_address",
      ),
      (
        "malformed allowlist_count string",
        {
          let mut v = base.clone();
          v["certified_bindings_allowlist_count"] = json!("22");
          v
        },
        "certified_bindings_allowlist_count",
      ),
      (
        "malformed allowlist_count bool",
        {
          let mut v = base.clone();
          v["certified_bindings_allowlist_count"] = json!(true);
          v
        },
        "certified_bindings_allowlist_count",
      ),
      (
        "malformed allowlist_blake3 short hex",
        {
          let mut v = base.clone();
          v["certified_bindings_allowlist_blake3"] = json!("not-64-hex");
          v
        },
        "certified_bindings_allowlist_blake3",
      ),
      (
        "malformed allowlist_blake3 wrong type",
        {
          let mut v = base.clone();
          v["certified_bindings_allowlist_blake3"] = json!(7u64);
          v
        },
        "certified_bindings_allowlist_blake3",
      ),
    ];

    for (label, pin_val, needle) in malformed_cases {
      let bytes = serde_json::to_vec(&pin_val).unwrap();
      for policy in [PinPolicy::CertifiedIxvm, PinPolicy::AllowUncertified] {
        let err = check_pin_bytes_with_policy(
          label,
          &bytes,
          &pkg_bytes,
          digest,
          Some("IxVM::verify_claim"),
          policy,
        )
        .unwrap_err();
        assert!(
          err.contains(needle),
          "{label} ({policy:?}): expected {needle:?}, got {err:?}"
        );
      }
    }
  }

  /// Minimal pure-Rust RFC 7693 `BLAKE2b-512` + `B2M16` test oracle matching
  /// `IxCC.Crypto.B2M16.root` without adding any `Cargo.toml`/`Cargo.lock`
  /// dependency to `crates/ixvm`.
  fn b2m16_hash(bytes: &[u8]) -> Digest64 {
    const IV: [u64; 8] = [
      0x6a09e667f3bcc908,
      0xbb67ae8584caa73b,
      0x3c6ef372fe94f82b,
      0xa54ff53a5f1d36f1,
      0x510e527fade682d1,
      0x9b05688c2b3e6c1f,
      0x1f83d9abfb41bd6b,
      0x5be0cd19137e2179,
    ];
    const SIGMA: [[usize; 16]; 10] = [
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
      [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
      [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
      [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
      [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
      [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
      [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
      [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
      [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
      [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
    ];
    fn g(v: &mut [u64; 16], a: usize, b: usize, c: usize, d: usize, x: u64, y: u64) {
      v[a] = v[a].wrapping_add(v[b]).wrapping_add(x);
      v[d] = (v[d] ^ v[a]).rotate_right(32);
      v[c] = v[c].wrapping_add(v[d]);
      v[b] = (v[b] ^ v[c]).rotate_right(24);
      v[a] = v[a].wrapping_add(v[b]).wrapping_add(y);
      v[d] = (v[d] ^ v[a]).rotate_right(16);
      v[c] = v[c].wrapping_add(v[d]);
      v[b] = (v[b] ^ v[c]).rotate_right(63);
    }
    fn compress(h: [u64; 8], m: [u64; 16], t_lo: u64, t_hi: u64, last: bool) -> [u64; 8] {
      let mut v = [
        h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
        IV[0], IV[1], IV[2], IV[3],
        IV[4] ^ t_lo, IV[5] ^ t_hi,
        IV[6] ^ if last { u64::MAX } else { 0 }, IV[7],
      ];
      for r in 0..12 {
        let s = &SIGMA[r % 10];
        g(&mut v, 0, 4, 8, 12, m[s[0]], m[s[1]]);
        g(&mut v, 1, 5, 9, 13, m[s[2]], m[s[3]]);
        g(&mut v, 2, 6, 10, 14, m[s[4]], m[s[5]]);
        g(&mut v, 3, 7, 11, 15, m[s[6]], m[s[7]]);
        g(&mut v, 0, 5, 10, 15, m[s[8]], m[s[9]]);
        g(&mut v, 1, 6, 11, 12, m[s[10]], m[s[11]]);
        g(&mut v, 2, 7, 8, 13, m[s[12]], m[s[13]]);
        g(&mut v, 3, 4, 9, 14, m[s[14]], m[s[15]]);
      }
      let mut out = [0u64; 8];
      for i in 0..8 {
        out[i] = h[i] ^ v[i] ^ v[i + 8];
      }
      out
    }
    fn le_u64(src: &[u8], off: usize) -> u64 {
      let mut buf = [0u8; 8];
      for i in 0..8 {
        if off + i < src.len() {
          buf[i] = src[off + i];
        }
      }
      u64::from_le_bytes(buf)
    }
    fn init_state(salt: [u8; 16], personal: [u8; 16]) -> [u64; 8] {
      let mut h = IV;
      h[0] ^= 0x01010040u64;
      h[4] ^= le_u64(&salt, 0);
      h[5] ^= le_u64(&salt, 8);
      h[6] ^= le_u64(&personal, 0);
      h[7] ^= le_u64(&personal, 8);
      h
    }
    fn hash_sp(salt: [u8; 16], personal: [u8; 16], data: &[u8]) -> [u64; 8] {
      let mut h = init_state(salt, personal);
      if data.is_empty() {
        return compress(h, [0u64; 16], 0, 0, true);
      }
      let n_full = (data.len() - 1) / 128;
      let mut t: u128 = 0;
      for blk in 0..n_full {
        t += 128;
        let mut m = [0u64; 16];
        for i in 0..16 {
          m[i] = le_u64(data, blk * 128 + i * 8);
        }
        h = compress(h, m, t as u64, (t >> 64) as u64, false);
      }
      let rem = data.len() - n_full * 128;
      t += rem as u128;
      let mut m = [0u64; 16];
      for i in 0..16 {
        m[i] = le_u64(data, n_full * 128 + i * 8);
      }
      compress(h, m, t as u64, (t >> 64) as u64, true)
    }
    fn hash_subtree(bytes: &[u8], start: usize, count: usize, is_root: bool) -> [u64; 8] {
      const CHUNK: usize = 16384;
      const LEAF_P: [u8; 16] = *b"ix/b2m/leaf/v1\0\0";
      const NODE_P: [u8; 16] = *b"ix/b2m/node/v1\0\0";
      if count <= 1 {
        let off = start * CHUNK;
        let end = (off + CHUNK).min(bytes.len());
        let chunk = if off < bytes.len() { &bytes[off..end] } else { &[] };
        let mut salt = [0u8; 16];
        salt[0..8].copy_from_slice(&(start as u64).to_le_bytes());
        salt[8..12].copy_from_slice(&(chunk.len() as u32).to_le_bytes());
        salt[12..16].copy_from_slice(&(u32::from(is_root)).to_le_bytes());
        hash_sp(salt, LEAF_P, chunk)
      } else {
        let mut split = 1usize;
        while split * 2 < count {
          split *= 2;
        }
        let l = hash_subtree(bytes, start, split, false);
        let r = hash_subtree(bytes, start + split, count - split, false);
        let mut salt = [0u8; 16];
        salt[0..4].copy_from_slice(&(u32::from(is_root)).to_le_bytes());
        let mut m = [0u64; 16];
        m[0..8].copy_from_slice(&l);
        m[8..16].copy_from_slice(&r);
        compress(init_state(salt, NODE_P), m, 128, 0, true)
      }
    }
    let n = if bytes.is_empty() { 1 } else { bytes.len().div_ceil(16384) };
    let ws = hash_subtree(bytes, 0, n, true);
    let mut out = [0u8; 64];
    for (i, w) in ws.iter().enumerate() {
      out[i * 8..(i + 1) * 8].copy_from_slice(&w.to_le_bytes());
    }
    Digest64(out)
  }

  #[test]
  fn committed_ixvm_c_allowlist_and_pin_match_canonical_f47_constants() {
    let allowlist_path = Path::new(env!("CARGO_MANIFEST_DIR"))
      .join("../../tools/ixvm-c.certified-bindings.json");
    let allowlist_bytes = std::fs::read(&allowlist_path).unwrap_or_else(|e| {
      panic!("failed to read {}: {e}", allowlist_path.display())
    });
    let actual_digest = b2m16_hash(&allowlist_bytes);
    assert_eq!(
      actual_digest.to_string(),
      CANONICAL_IXVM_ALLOWLIST_BLAKE3,
      "tools/ixvm-c.certified-bindings.json B2M16 diverged from CANONICAL_IXVM_ALLOWLIST_BLAKE3"
    );
    assert_eq!(
      actual_digest,
      canonical_ixvm_allowlist_blake3(),
      "tools/ixvm-c.certified-bindings.json B2M16 diverged from canonical_ixvm_allowlist_blake3()"
    );
    let allowlist_json: serde_json::Value =
      serde_json::from_slice(&allowlist_bytes).unwrap();
    let bindings = allowlist_json["bindings"].as_array().unwrap();
    assert_eq!(
      bindings.len() as u64,
      CANONICAL_IXVM_ALLOWLIST_COUNT,
      "tools/ixvm-c.certified-bindings.json entry count diverged from CANONICAL_IXVM_ALLOWLIST_COUNT"
    );

    let embedded_pin: serde_json::Value =
      serde_json::from_str(EMBEDDED_IXVM_C_PIN_JSON).unwrap();
    assert_eq!(
      embedded_pin["root_address"].as_str(),
      Some(canonical_ixvm_root_address().to_string().as_str())
    );
    assert_eq!(
      embedded_pin["certified_bindings_allowlist_count"].as_u64(),
      Some(CANONICAL_IXVM_ALLOWLIST_COUNT)
    );
    assert_eq!(
      embedded_pin["certified_bindings_allowlist_blake3"].as_str(),
      Some(actual_digest.to_string().as_str())
    );
  }

  #[cfg(feature = "stark")]
  #[test]
  fn circuit_row_weight_delegates_f40_f59_v4_preprocessed_sub_calls() {
    use multi_stark::{
      expr::Expr,
      lookup::Lookup,
      p3_adapter::fri_batching::FriBatching,
      p3_field::PrimeCharacteristicRing,
      p3_matrix::dense::RowMajorMatrix,
      system::{CircuitInputs, System},
      types::{
        CommitmentParameters, FriParameters, GoldilocksBlake3V6Config, Val,
      },
    };

    let cp = CommitmentParameters { log_blowup: 2, cap_height: 0 };
    let fp = FriParameters {
      num_queries: 8,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 1,
      log_final_poly_len: 0,
    };
    let build_one = |ci: CircuitInputs<Val>| {
      let (sys, _) = System::new(
        GoldilocksBlake3V6Config::with_device(
          cp,
          fp,
          FriBatching::Tensor,
          None,
        )
        .with_stage_1_pinning(true),
        vec![ci],
      );
      sys.circuits.into_iter().next().unwrap()
    };

    // F40 + F59 Vector 4: circuit with non-zero preprocessed_height = 256 and
    // 4 CALL = 1 pulls whose multiplicity is Sub(Const 0, Main) MUST return
    // weight 4 (NOT 1!).
    let prep_sub_calls = build_one(CircuitInputs {
      main_width: 2,
      preprocessed: Some(RowMajorMatrix::new(vec![Val::ONE; 256], 1)),
      constraints: vec![],
      lookups: (0..4)
        .map(|_| {
          Lookup::push(
            Expr::constant(Val::ZERO) - Expr::main(0),
            vec![Expr::constant(Val::from_u64(1)), Expr::preprocessed(0)],
          )
        })
        .collect(),
      ..Default::default()
    });
    assert_eq!(prep_sub_calls.preprocessed_height, 256);
    assert_eq!(circuit_row_weight(&prep_sub_calls), 4);
    assert_eq!(
      circuit_row_weight(&prep_sub_calls),
      aiur::trace::stark::batch::circuit_row_weight(&prep_sub_calls)
    );

    // Also verify Neg(Main) 4-CALL pulls on preprocessed_height = 256 -> weight 4.
    let prep_neg_calls = build_one(CircuitInputs {
      main_width: 2,
      preprocessed: Some(RowMajorMatrix::new(vec![Val::ONE; 256], 1)),
      constraints: vec![],
      lookups: (0..4)
        .map(|_| {
          Lookup::pull(
            Expr::main(0),
            vec![Expr::constant(Val::from_u64(1)), Expr::preprocessed(0)],
          )
        })
        .collect(),
      ..Default::default()
    });
    assert_eq!(prep_neg_calls.preprocessed_height, 256);
    assert_eq!(circuit_row_weight(&prep_neg_calls), 4);
    assert_eq!(
      circuit_row_weight(&prep_neg_calls),
      aiur::trace::stark::batch::circuit_row_weight(&prep_neg_calls)
    );
  }

  #[test]
  fn certified_frontend_pin_policy_accepts_valid_and_refuses_tampered() {
    let prog = sample_certified_program();
    let pkg_bytes = Package { program: prog.clone(), trace: None }.encode();
    let root = Digest::of(b"IxCCAiur.Frontend.verifyElabIxonLitePure");
    let mut pin = make_certified_pin(&pkg_bytes, &prog, "IxVM::verify_claim");
    pin["root_address"] = json!(root.to_string());
    pin["certified_bindings_allowlist_count"] =
      json!(CANONICAL_FRONTEND_ALLOWLIST_COUNT);
    pin["certified_bindings_allowlist_blake3"] =
      json!(canonical_frontend_allowlist_blake3().to_string());

    let policy = PinPolicy::certified_frontend(root);
    let pin_bytes = serde_json::to_vec(&pin).unwrap();
    let report = check_pin_bytes_with_policy(
      "frontend.pin.json",
      &pin_bytes,
      &pkg_bytes,
      Digest::of(&pkg_bytes),
      Some("IxVM::verify_claim"),
      policy,
    )
    .unwrap();
    assert!(report.checked);
    assert!(report.certified_policy_enforced);

    // Must be refused under PinPolicy::CertifiedIxvm (different root & allowlist).
    assert!(
      check_pin_bytes(
        "frontend.pin.json",
        &pin_bytes,
        &pkg_bytes,
        Digest::of(&pkg_bytes),
        Some("IxVM::verify_claim"),
      )
      .is_err()
    );

    // Wrong root address refused.
    let wrong_root = PinPolicy::certified_frontend(Digest::of(b"wrong-root"));
    assert!(
      check_pin_bytes_with_policy(
        "frontend.pin.json",
        &pin_bytes,
        &pkg_bytes,
        Digest::of(&pkg_bytes),
        Some("IxVM::verify_claim"),
        wrong_root,
      )
      .is_err()
    );

    // Tampered allowlist count (e.g. 31-binding IxVM-C allowlist) refused.
    let mut bad_allow = pin.clone();
    bad_allow["certified_bindings_allowlist_count"] =
      json!(CANONICAL_IXVM_ALLOWLIST_COUNT);
    let bad_bytes = serde_json::to_vec(&bad_allow).unwrap();
    assert!(
      check_pin_bytes_with_policy(
        "frontend.pin.json",
        &bad_bytes,
        &pkg_bytes,
        Digest::of(&pkg_bytes),
        Some("IxVM::verify_claim"),
        policy,
      )
      .is_err()
    );

    // Fused build refused under CertifiedFrontend.
    let mut fused = pin.clone();
    fused["inline_fuse"] = json!(true);
    fused["u32_d"] = json!(16u64);
    let fused_bytes = serde_json::to_vec(&fused).unwrap();
    assert!(
      check_pin_bytes_with_policy(
        "frontend.pin.json",
        &fused_bytes,
        &pkg_bytes,
        Digest::of(&pkg_bytes),
        Some("IxVM::verify_claim"),
        policy,
      )
      .is_err()
    );
  }
}

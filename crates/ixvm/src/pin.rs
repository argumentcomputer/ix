//! Verification of `ixcc-aiur` JSON pins (`PACKAGE.ixa.pin.json`, format
//! `"ixcc-aiur-pin/1"`) against raw `.ixa` artifact bytes before decoding for
//! execution or proving.
//!
//! By default (`PinPolicy::CertifiedIxvm`), verification fails closed unless
//! both the JSON provenance and decoded bytecode satisfy the certified
//! compiled-IxVM `--params-entry` contract:
//! - `certified_build == true`, `certified_artifact == true`,
//!   `params_entry == true`,
//! - `const_fold == false`, `inline_fuse == false`,
//! - `fuel_erase_min >= 2^55` (`MIN_FUEL_ERASE_55`),
//! - `row_cap ∈ [1, 2^39]` (`GOLDILOCKS_MAX_ROW_CAP`),
//!   `static_hfuel_ok == true`, and re-evaluated `S8-04`
//!   [`check_static_hfuel_parametric`] inequality holds from the pinned
//!   `inlined_fn_count`/`max_expand_depth`/`bind_slope`/`bind_slack` fields,
//! - `vectorized == false` and `vectorized_count == 0` (both mandatory),
//! - no uncertified structured-entry or fragment markers
//!   (`params_stream_entry`, `recursive_entry`, `bignat_proof_fragment`,
//!   `aggregation_*`),
//! - recognized IxVM entrypoint (`IxVM::verify_claim` or `Prog::verify_claim`)
//!   taking 8 field inputs and returning unit,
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

/// Re-evaluate `S8-04` / `S5-11` `CertifiedBuild.checkStaticHfuelParametric`:
/// `row_cap * slope + slack <= min_fuel` in overflow-safe `u128` arithmetic,
/// preventing a spoofed `"static_hfuel_ok": true` in unsigned pin JSON.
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
  } else {
    bs1.checked_mul(med).and_then(|v| v.checked_add(max_slack))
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
  /// Explicit opt-in for uncertified/benchmark artifacts: still checks format,
  /// digests, byte lengths, embedding, and entry match, while permitting
  /// uncertified build flags.
  AllowUncertified,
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
  let u32_d = opt_u64_field(&pin, pin_label, "u32_d")?;
  let vectorized = opt_bool_field(&pin, pin_label, "vectorized")?;
  let vectorized_count = opt_u64_field(&pin, pin_label, "vectorized_count")?;
  let params_stream_entry =
    opt_bool_field(&pin, pin_label, "params_stream_entry")?;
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
  if policy == PinPolicy::CertifiedIxvm {
    match entry.as_deref() {
      None => mismatches.push("entry: missing required IxVM entrypoint".into()),
      Some(got) if !crate::is_ixvm_entry(got) => mismatches.push(format!(
        "entry: expected {:?} or {:?}, pin {got:?}",
        crate::IXVM_ENTRY,
        crate::PARAMS_ENTRY,
      )),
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
    if const_fold != Some(false) {
      mismatches
        .push(format!("const_fold: expected false, pin {const_fold:?}"));
    }
    if inline_fuse != Some(false) {
      mismatches
        .push(format!("inline_fuse: expected false, pin {inline_fuse:?}"));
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
        "inlined_fn_count: must be >= 1 (0 zeroes the S8-04 clock slope)".into(),
      ),
      Some(_) => {},
    }
    if max_expand_depth.is_none() {
      mismatches.push(
        "max_expand_depth: missing required S8-04 clock-bound parameter".into(),
      );
    }
    if let (Some(rc), Some(mf), Some(ifc), Some(med)) =
      (row_cap, fuel_erase_min, inlined_fn_count, max_expand_depth)
      && rc > 0
      && rc <= GOLDILOCKS_MAX_ROW_CAP
      && !check_static_hfuel_parametric(
        inline_fuse.unwrap_or(false),
        rc,
        mf,
        ifc,
        med,
        bind_slope.unwrap_or(0),
        bind_slack.unwrap_or(0),
        ptr_slope.unwrap_or(0),
        ptr_slack.unwrap_or(0),
        rom_depth.unwrap_or(0),
        u32_d.unwrap_or(0),
      )
    {
      mismatches.push(format!(
        "static_hfuel_ok: S8-04 parametric clock bound failed for row_cap={rc}, \
         fuel_erase_min={mf}, inlined_fn_count={ifc}, max_expand_depth={med}, \
         bind_slope={}, bind_slack={}",
        bind_slope.unwrap_or(0),
        bind_slack.unwrap_or(0),
      ));
    }
    if vectorized != Some(false) {
      mismatches
        .push(format!("vectorized: expected false, pin {vectorized:?}"));
    }
    if vectorized_count != Some(0) {
      mismatches.push(format!(
        "vectorized_count: expected 0, pin {vectorized_count:?}"
      ));
    }
    if params_stream_entry == Some(true) {
      mismatches.push(
        "params_stream_entry: true is refused under certified IxVM policy"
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
      if policy == PinPolicy::CertifiedIxvm {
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
    certified_build,
    certified_artifact,
    params_entry,
    const_fold,
    inline_fuse,
    fuel_erase_min,
    row_cap,
    static_hfuel_ok,
    vectorized,
    certified_policy_enforced: policy == PinPolicy::CertifiedIxvm,
    checked: true,
  })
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
    let bytes32 = Type::Tuple { items: vec![Type::Field; 32] };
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
        r#type: bytes32,
        key: vec![10, 8],
        dest: (23..55).collect(),
      },
      Instruction::Ret { value: vec![] },
    ];
    Program {
      version: VERSION,
      modulus: 0xffff_ffff_0000_0001,
      functions: vec![Function {
        name: "IxVM::verify_claim".into(),
        params: vec![Type::Field; 8],
        result: Type::Tuple { items: vec![] },
        registers: 55,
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
      functions: vec![Function {
        name: "IxVM::verify_claim".into(),
        params: vec![Type::Field; 8],
        result: Type::Tuple { items: vec![] },
        registers: 8,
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
      "const_fold=true",
      |v| v["const_fold"] = json!(true),
      "const_fold",
    );
    push_case(
      "inline_fuse=true",
      |v| v["inline_fuse"] = json!(true),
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
      "vectorized=true",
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
      "vectorized_count=1",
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
      "params_stream_entry=true",
      |v| v["params_stream_entry"] = json!(true),
      "params_stream_entry",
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
    // Out-of-range row_cap (0 or > 2^39) fails closed under BOTH policies.
    for (label, bad_rc) in [
      ("row_cap=0", 0u64),
      ("row_cap=2^39+1", GOLDILOCKS_MAX_ROW_CAP + 1),
    ] {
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
      0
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
      0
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
      0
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
}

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
//! - `vectorized != true` and `vectorized_count == 0` (when present),
//! - no uncertified structured-entry markers (`params_stream_entry`,
//!   `recursive_entry`, `aggregation_*`),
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
  let vectorized = opt_bool_field(&pin, pin_label, "vectorized")?;
  let vectorized_count = opt_u64_field(&pin, pin_label, "vectorized_count")?;
  let params_stream_entry =
    opt_bool_field(&pin, pin_label, "params_stream_entry")?;
  let recursive_entry = opt_bool_field(&pin, pin_label, "recursive_entry")?;

  let mut mismatches = Vec::new();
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
    if vectorized == Some(true) {
      mismatches.push("vectorized: expected false, pin true".into());
    }
    if let Some(count) = vectorized_count
      && count != 0
    {
      mismatches.push(format!("vectorized_count: expected 0, pin {count}"));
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
    for aggr_key in [
      "aggregation_envelope_version",
      "aggregation_range_shape",
      "aggregation_wrap_shape",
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
      "vectorized_count=1",
      |v| v["vectorized_count"] = json!(1u64),
      "vectorized_count",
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
      "aggregation_wrap_shape",
      |v| v["aggregation_wrap_shape"] = json!(0u64),
      "aggregation_wrap_shape",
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

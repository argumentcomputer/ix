//! Verification of `ixcc-aiur` JSON pins (`PACKAGE.ixa.pin.json`, format
//! `"ixcc-aiur-pin/1"`) against raw `.ixa` artifact bytes before decoding for
//! execution or proving.
use aiur::{
  artifact::{
    Digest, EXECUTION_MAGIC, ExecutionPackage, PACKAGE_MAGIC, Package,
  },
  bytecode::Program,
};
use serde::Serialize;
use std::path::Path;

/// Expected `"format"` field of an `ixcc-aiur` artifact pin.
pub const FORMAT: &str = "ixcc-aiur-pin/1";

/// Verified metadata recorded in execution and proof reports.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PinReport {
  pub pin: String,
  pub format: String,
  pub entry: Option<String>,
  pub package_blake3: String,
  pub program_blake3: String,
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

/// Read `pin_path` and verify it against raw artifact bytes `file` and their
/// precomputed BLAKE3 `digest`.
pub fn check_pin(
  pin_path: &Path,
  file: &[u8],
  digest: Digest,
  expected_entry: Option<&str>,
) -> Result<PinReport, String> {
  let label = pin_path.display().to_string();
  let pin_bytes = std::fs::read(pin_path)
    .map_err(|e| format!("cannot read pin {label}: {e}"))?;
  check_pin_bytes(&label, &pin_bytes, file, digest, expected_entry)
}

/// Verify JSON pin bytes against raw artifact bytes `file` and their BLAKE3
/// `digest`. Fails closed on format, digest, byte-length, embedding, or entry
/// mismatch.
pub fn check_pin_bytes(
  pin_label: &str,
  pin_bytes: &[u8],
  file: &[u8],
  digest: Digest,
  expected_entry: Option<&str>,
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
    checked: true,
  })
}

#[cfg(test)]
mod tests {
  use super::*;
  use aiur::{
    bytecode::{Entry, Function, Instruction, Type, VERSION},
    value::IoType,
  };
  use serde_json::json;

  fn sample_program() -> Program {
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

  fn make_pin(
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
    })
  }

  #[test]
  fn accepts_valid_package_and_execution_pins() {
    let prog = sample_program();
    let pkg_bytes = Package { program: prog.clone(), trace: None }.encode();
    let pin = make_pin(&pkg_bytes, &prog, "IxVM::verify_claim");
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
    assert_eq!(report.entry.as_deref(), Some("IxVM::verify_claim"));

    let exec_bytes = ExecutionPackage {
      package: Package { program: prog.clone(), trace: None },
      package_digest: Digest::of(&pkg_bytes),
      args: vec![0; 8],
      invalid_args: vec![],
      hints: vec![],
    }
    .encode();
    let exec_pin = make_pin(&exec_bytes, &prog, "IxVM::verify_claim");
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
  }

  #[test]
  fn refuses_wrong_format_digest_length_or_entry() {
    let prog = sample_program();
    let pkg_bytes = Package { program: prog.clone(), trace: None }.encode();
    let digest = Digest::of(&pkg_bytes);
    let base = make_pin(&pkg_bytes, &prog, "IxVM::verify_claim");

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
}

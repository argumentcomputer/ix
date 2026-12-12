//! Compression helpers shared by the CLI's Aiur compression paths.
use ix_proof_compression::kzg::srs::ignition::IGNITION_SRS_SHA256;
use lean_ffi::object::{
  LeanBorrowed, LeanByteArray, LeanIOResult, LeanOwned, LeanString,
};
use sha2::{Digest, Sha256};
use std::{fs::File, path::Path};

/// Check that the serialized root statement `statement` belongs to `claim`.
#[unsafe(no_mangle)]
extern "C" fn rs_compression_check_claim(
  claim: LeanByteArray<LeanBorrowed<'_>>,
  statement: LeanByteArray<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  match ix_proof_compression::statement::check_claim(
    claim.as_bytes(),
    statement.as_bytes(),
  ) {
    Ok(_statement) => LeanIOResult::ok(LeanOwned::box_usize(0)),
    Err(e) => LeanIOResult::error_string(&e.to_string()),
  }
}

/// Check that the file at `path` is the released gnark-format Aztec Ignition
/// SRS: its SHA-256 must equal `IGNITION_SRS_SHA256`. The file is streamed,
/// not loaded.
fn check_ignition_srs(path: &Path) -> Result<(), String> {
  let mut file = File::open(path)
    .map_err(|e| format!("opening Ignition SRS {}: {e}", path.display()))?;
  let mut hasher = Sha256::new();
  std::io::copy(&mut file, &mut hasher)
    .map_err(|e| format!("reading Ignition SRS {}: {e}", path.display()))?;
  let actual = hex(hasher.finalize().as_slice());
  if actual != IGNITION_SRS_SHA256 {
    return Err(format!(
      "{} is not the released Ignition SRS: SHA-256 {actual} != pinned {IGNITION_SRS_SHA256}",
      path.display()
    ));
  }
  Ok(())
}

fn hex(bytes: &[u8]) -> String {
  bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

#[unsafe(no_mangle)]
extern "C" fn rs_compression_check_ignition_srs(
  path: LeanString<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  match check_ignition_srs(Path::new(&path.to_string())) {
    Ok(()) => LeanIOResult::ok(LeanOwned::box_usize(0)),
    Err(e) => LeanIOResult::error_string(&e),
  }
}

/// Return the GPU memory the Aiur prover's allocation pool retains to the
/// driver, and purge retained host allocator arenas, so compression starts
/// with the whole device and reclaimed host RAM. A CPU build releases host
/// memory only.
#[unsafe(no_mangle)]
extern "C" fn rs_compression_release_gpu_memory() -> LeanIOResult<LeanOwned> {
  #[cfg(feature = "cuda")]
  {
    ix_proof_compression::kzg::cuda::release_device_memory();
    multi_stark::cuda::release_device_memory();
  }
  ix_common::release_host_memory();
  LeanIOResult::ok(LeanOwned::box_usize(0))
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn ignition_srs_check_rejects_other_and_missing_files() {
    let dir = std::env::temp_dir()
      .join(format!("ix-ffi-ignition-srs-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("srs.bin");
    std::fs::write(&path, b"not the ceremony").unwrap();
    let err = check_ignition_srs(&path).unwrap_err();
    assert!(err.contains(IGNITION_SRS_SHA256), "{err}");
    assert!(check_ignition_srs(&dir.join("absent.bin")).is_err());
    std::fs::remove_dir_all(&dir).ok();
  }
}

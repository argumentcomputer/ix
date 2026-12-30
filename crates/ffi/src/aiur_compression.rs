//! Retired legacy Aiur KZG compression FFI exports.
//!
//! Legacy BN254 (`EP3`) was removed in Ix 0.6.0, and pairing-based KZG/PLONK
//! compression (`ix-proof-compression`) is retired in `Ix 1.0`. All exported
//! `extern "C"` symbols remain solely as fail-closed stubs so link closure
//! stays intact.

use lean_ffi::object::{LeanBorrowed, LeanByteArray, LeanIOResult, LeanOwned, LeanString};

const RETIRED_ERR: &str =
  "legacy pairing/KZG compression retired in Ix 1.0; use ix compress --stark / --stark-zk";

#[unsafe(no_mangle)]
extern "C" fn rs_aiur_compression_reset_output(
  _out: LeanString<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_aiur_compression_preflight(
  _artifact_path: LeanString<LeanBorrowed<'_>>,
  _artifact_pin: LeanString<LeanBorrowed<'_>>,
  _key_path: LeanString<LeanBorrowed<'_>>,
  _key_pin: LeanString<LeanBorrowed<'_>>,
  _max_log: u8,
  _quotient: u32,
  _development: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_aiur_compression_prepare_key(
  _artifact_path: LeanString<LeanBorrowed<'_>>,
  _artifact_pin: LeanString<LeanBorrowed<'_>>,
  _out: LeanString<LeanBorrowed<'_>>,
  _max_log: u8,
  _quotient: u32,
  _development: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_aiur_compression_run(
  _vk: LeanByteArray<LeanBorrowed<'_>>,
  _raw: LeanByteArray<LeanBorrowed<'_>>,
  _claim: LeanByteArray<LeanBorrowed<'_>>,
  _rows: LeanByteArray<LeanBorrowed<'_>>,
  _artifact_path: LeanString<LeanBorrowed<'_>>,
  _artifact_pin: LeanString<LeanBorrowed<'_>>,
  _key_path: LeanString<LeanBorrowed<'_>>,
  _key_pin: LeanString<LeanBorrowed<'_>>,
  _out: LeanString<LeanBorrowed<'_>>,
  _max_log: u8,
  _quotient: u32,
  _development: bool,
  _fresh: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_aiur_compression_verify(
  _proof: LeanByteArray<LeanBorrowed<'_>>,
  _vk: LeanByteArray<LeanBorrowed<'_>>,
  _claim: LeanByteArray<LeanBorrowed<'_>>,
  _rows: LeanByteArray<LeanBorrowed<'_>>,
  _artifact_path: LeanString<LeanBorrowed<'_>>,
  _artifact_pin: LeanString<LeanBorrowed<'_>>,
  _key_path: LeanString<LeanBorrowed<'_>>,
  _key_pin: LeanString<LeanBorrowed<'_>>,
  _max_log: u8,
  _quotient: u32,
  _development: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_ERR)
}

//! Retired legacy Aiur KZG chain FFI exports.
//!
//! Legacy BN254 (`EP3`) was removed in Ix 0.6.0, and pairing-based KZG/PLONK
//! compression (`ix-proof-compression`) is retired in `Ix 1.0`. All exported
//! `extern "C"` symbols remain solely as fail-closed stubs so link closure
//! stays intact.

use lean_ffi::object::{LeanBorrowed, LeanByteArray, LeanIOResult, LeanOwned, LeanString};

const RETIRED_ERR: &str =
  "legacy pairing/KZG compression retired in Ix 1.0; use ix compress --stark / --stark-zk";

#[unsafe(no_mangle)]
extern "C" fn rs_aiur_chain_preflight(
  _manifest: LeanString<LeanBorrowed<'_>>,
  _manifest_pin: LeanString<LeanBorrowed<'_>>,
  _development: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_aiur_chain_run(
  _vk: LeanByteArray<LeanBorrowed<'_>>,
  _raw: LeanByteArray<LeanBorrowed<'_>>,
  _claim: LeanByteArray<LeanBorrowed<'_>>,
  _rows: LeanByteArray<LeanBorrowed<'_>>,
  _manifest: LeanString<LeanBorrowed<'_>>,
  _manifest_pin: LeanString<LeanBorrowed<'_>>,
  _out: LeanString<LeanBorrowed<'_>>,
  _development: bool,
  _fresh: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_aiur_chain_verify(
  _proof: LeanByteArray<LeanBorrowed<'_>>,
  _vk: LeanByteArray<LeanBorrowed<'_>>,
  _claim: LeanByteArray<LeanBorrowed<'_>>,
  _rows: LeanByteArray<LeanBorrowed<'_>>,
  _manifest: LeanString<LeanBorrowed<'_>>,
  _manifest_pin: LeanString<LeanBorrowed<'_>>,
  _development: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_aiur_chain_prepare(
  _template: LeanString<LeanBorrowed<'_>>,
  _output: LeanString<LeanBorrowed<'_>>,
  _development: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_ERR)
}

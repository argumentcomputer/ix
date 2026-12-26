//! Retired legacy pairing compression stages FFI exports.
//!
//! Legacy BN254 (`EP3`) was removed in Ix 0.6.0, and pairing-based KZG/PLONK
//! compression (`ix-proof-compression`) is retired in `Ix 1.0`. All exported
//! `extern "C"` symbols remain solely as fail-closed stubs so link closure
//! stays intact.

use lean_ffi::object::{
  LeanBorrowed, LeanByteArray, LeanExternal, LeanIOResult, LeanOwned, LeanString,
};

const RETIRED_ERR: &str =
  "legacy pairing/KZG compression retired in Ix 1.0; use ix compress --stark / --stark-zk";

pub(crate) struct StagesHandle;

#[unsafe(no_mangle)]
extern "C" fn rs_stages_check_manifest(
  _manifest: LeanString<LeanBorrowed<'_>>,
  _pin: LeanString<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_stages_open(
  _manifest: LeanString<LeanBorrowed<'_>>,
  _pin: LeanString<LeanBorrowed<'_>>,
  _options: LeanString<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_stages_next_export(
  _handle: LeanExternal<StagesHandle, LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_stages_complete_export(
  _handle: LeanExternal<StagesHandle, LeanBorrowed<'_>>,
  _id: u64,
  _error: LeanString<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_stages_run(
  _handle: LeanExternal<StagesHandle, LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_l3_verify_bundle(
  _proof: LeanByteArray<LeanBorrowed<'_>>,
  _claim: LeanByteArray<LeanBorrowed<'_>>,
  _bundle_path: LeanString<LeanBorrowed<'_>>,
  _bundle_pin: LeanString<LeanBorrowed<'_>>,
  _allow_development: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_ERR)
}

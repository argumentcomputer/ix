//! Compression helpers shared by the CLI.
//!
//! Legacy BN254 (`EP3`) was removed in Ix 0.6.0, and pairing/KZG claim &
//! Ignition SRS checks (`ix-proof-compression`) are retired fail-closed in
//! `Ix 1.0`. Host/GPU memory release remains active for `ix compress --stark`
//! / `--stark-zk`.

use lean_ffi::object::{LeanBorrowed, LeanByteArray, LeanIOResult, LeanOwned, LeanString};

const RETIRED_ERR: &str =
  "legacy pairing/KZG compression retired in Ix 1.0; use ix compress --stark / --stark-zk";

#[unsafe(no_mangle)]
extern "C" fn rs_compression_check_claim(
  _claim: LeanByteArray<LeanBorrowed<'_>>,
  _statement: LeanByteArray<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_compression_check_ignition_srs(
  _path: LeanString<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_ERR)
}

/// Return the GPU memory the Aiur prover's allocation pool retains to the
/// driver, and purge retained host allocator arenas, so compression starts
/// with the whole device and reclaimed host RAM. A CPU build releases host
/// memory only.
#[unsafe(no_mangle)]
extern "C" fn rs_compression_release_gpu_memory() -> LeanIOResult<LeanOwned> {
  #[cfg(feature = "cuda")]
  {
    multi_stark::cuda::release_device_memory();
  }
  ix_common::release_host_memory();
  LeanIOResult::ok(LeanOwned::box_usize(0))
}

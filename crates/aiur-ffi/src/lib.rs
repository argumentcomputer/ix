//! C ABI static library exporting `aiur_execute` and `aiur_free_bytes` for
//! Lean's `Aiur/c/execution.c` adapter. Kept in its own crate so `aiur` stays
//! an `rlib`-only crate and downstream prover crates (`stark-verifier`,
//! `ix-prover`, `stark-shrinker`, `ix-proof-compression`) can pipeline against
//! `libaiur.rmeta` without waiting for `libaiur.a` codegen and archiving.

/// # Safety
/// Each pointer must address its length in readable bytes for the duration of
/// this call (a null pointer only with length zero), and `response_length`
/// must be writable. The returned buffer of `*response_length` bytes must be
/// released exactly once with `aiur_free_bytes`.
#[unsafe(no_mangle)]
#[allow(unreachable_pub)] // Exported through the C ABI, not Rust paths.
pub unsafe extern "C" fn aiur_execute(
  package: *const u8,
  package_length: usize,
  hints: *const u8,
  hints_length: usize,
  request: *const u8,
  request_length: usize,
  response_length: *mut usize,
) -> *mut u8 {
  // SAFETY: forwarded verbatim from the C caller's contract.
  unsafe {
    aiur::ffi::execute_raw(
      package,
      package_length,
      hints,
      hints_length,
      request,
      request_length,
      response_length,
    )
  }
}

/// # Safety
/// `bytes` must be a live buffer of `length` bytes returned by
/// `aiur_execute`.
#[unsafe(no_mangle)]
#[allow(unreachable_pub)] // Exported through the C ABI, not Rust paths.
pub unsafe extern "C" fn aiur_free_bytes(bytes: *mut u8, length: usize) {
  // SAFETY: forwarded verbatim from the C caller's contract.
  unsafe {
    aiur::ffi::free_bytes_raw(bytes, length);
  }
}

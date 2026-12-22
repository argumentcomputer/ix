//! Lean 4 FFI bridge (`ix-ffi`) linking the `ix` CLI to Ix's Rust crates:
//! Ixon serialization/diffing/catalogs (`ixon`), formal IxVM/aggregation
//! proving (`ix-prover`), Endpoint 1 transparent/hiding STARK shrinking
//! (`stark-shrinker`), optional `iroh` P2P transport (`net` feature), and
//! legacy pairing-based KZG/PLONK compression (`ix-proof-compression`, gated
//! behind `ix legacy` / `--allow-legacy`).
//!
//! ### Conventions & Boundaries
//! - Uses `lean-ffi` bindgen bindings to `lean.h` so Lean retains ownership and
//!   RC control over Lean objects; exported Rust symbols use the `rs_` prefix.
//! - Certified kernel (`IxCK`) and codec paths run pure Lean and reject project
//!   FFI in runtime audits (`Ix.Kernel.Audit.Roots`).
//! - `c/linear.h` holds an unused legacy mutable-object API; current FFI clones
//!   on mutation. No Go/gnark CGo backend exists (0 `.go` files).
//! - Configures Lean's bundled `mimalloc` (when exported via `dlsym` on
//!   Linux glibc) for immediate page purging (`rs_configure_allocator`) so
//!   released execution records return RSS to the OS promptly under the
//!   controller's host budget.

// `_iroh` provides dummy fallbacks when the `net` feature is disabled or on
// `aarch64-darwin` (where iroh doesn't work). Lean and C don't support feature
// flags, so we always expose iroh symbols — they just panic with an error
// message when called without `net`.
#[cfg(any(
  not(feature = "net"),
  all(target_os = "macos", target_arch = "aarch64")
))]
pub mod _iroh;
#[cfg(all(
  feature = "net",
  not(all(target_os = "macos", target_arch = "aarch64"))
))]
pub mod iroh;
pub mod keccak;
#[cfg(all(
  feature = "net",
  not(all(target_os = "macos", target_arch = "aarch64"))
))]
pub mod lean_iroh;
pub mod texray;
pub mod unsigned;

mod aiur_chain;
mod aiur_compression;
mod aiur_stages;
pub mod catalog;
mod compression;
pub mod formal;
pub mod lean_ixon;
pub mod primitives;
#[cfg(feature = "test-ffi")]
pub mod refcount;
mod shrinker;

pub mod lean;
mod sha256;

/// Lean may share an external value and finalize it on another thread.
/// Require this of every payload even when lean-ffi omits these bounds.
fn register_external<T: Send + Sync + 'static>()
-> lean_ffi::object::ExternalClass {
  lean_ffi::object::ExternalClass::register_with_drop::<T>()
}

use lean_ffi::object::{LeanIOResult, LeanOwned};

unsafe extern "C" {
  fn lean_internal_set_thread_stack_size(size: usize);
}

/// `mi_option_purge_delay` in Lean v4.37.1's bundled mimalloc v3.4.5
/// `mi_option_t` (`include/lean/mimalloc.h`).
#[cfg(all(target_os = "linux", target_env = "gnu"))]
const MI_OPTION_PURGE_DELAY: core::ffi::c_int = 15;

/// Make Lean's bundled mimalloc return freed pages to the OS immediately. The
/// default delay keeps a freed execution record resident for seconds after the
/// record pool has released its budget, so RSS overruns the host budget by up
/// to one record. An explicit `MIMALLOC_PURGE_DELAY` in the environment wins.
///
/// Looks up `mi_option_set` dynamically via `dlsym(RTLD_DEFAULT, ...)` on
/// Linux glibc so `ix-ffi` never links a duplicate static `mimalloc` copy
/// against Lean v4.37.1's `libleanrt.a` and still links cleanly in standalone
/// `cargo test -p ix-ffi` binaries.
#[unsafe(no_mangle)]
pub extern "C" fn rs_configure_allocator() -> LeanIOResult<LeanOwned> {
  #[cfg(all(target_os = "linux", target_env = "gnu"))]
  if std::env::var_os("MIMALLOC_PURGE_DELAY").is_none() {
    use core::ffi::{c_char, c_int, c_long, c_void};
    unsafe extern "C" {
      fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    }
    let sym = unsafe { dlsym(std::ptr::null_mut(), c"mi_option_set".as_ptr()) };
    if !sym.is_null() {
      // SAFETY: `mi_option_set` has C signature `void mi_option_set(mi_option_t, long)`.
      // mimalloc options are plain atomics that may be set at any time; the
      // purge delay is read on every purge decision.
      let set_opt: unsafe extern "C" fn(c_int, c_long) =
        unsafe { std::mem::transmute(sym) };
      unsafe { set_opt(MI_OPTION_PURGE_DELAY, 0) };
    }
  }
  LeanIOResult::ok(LeanOwned::box_usize(0))
}

/// Set the stack size (in bytes) for subsequently spawned Lean runtime threads,
/// adapting the bare `void lean_internal_set_thread_stack_size(size_t)` runtime
/// call to the `BaseIO Unit` ABI (which returns `Unit` = `lean_box(0)`).
#[unsafe(no_mangle)]
pub extern "C" fn rs_lean_set_thread_stack_size(size: usize) -> LeanOwned {
  // SAFETY: a plain call into the Lean runtime with no Lean objects, which
  // lean-ffi does not wrap; it only records the size used for threads the
  // runtime spawns later.
  unsafe {
    lean_internal_set_thread_stack_size(size);
  }
  LeanOwned::box_usize(0)
}

#[cfg(test)]
mod tests {
  /// `aiur::ixon` carries the Aiur crate's copy of Ixon's TagN integer code
  /// (Aiur may not depend on `ixon`). Both directions must agree with
  /// `ixon::tag::TagN` at a zero-bit flag on every rung boundary.
  #[test]
  fn aiur_artifact_integers_are_ixon_tagn() {
    use ixon::tag::TagN;
    let mut values = vec![0, 1, u64::MAX - 1, u64::MAX];
    for end in [
      TagN::end1(0),
      TagN::end2(0),
      TagN::end3(0),
      TagN::end4(0),
      TagN::end5(0),
    ] {
      values.extend([end - 1, end, end + 1]);
    }
    for value in values {
      let mut expected = vec![];
      TagN::put(0, 0, value, &mut expected);
      let mut writer = aiur::ixon::Writer::new();
      writer.nat(value);
      assert_eq!(writer.into_bytes(), expected, "{value}");
      let mut reader = aiur::ixon::Reader::new(&expected);
      assert_eq!(reader.nat().unwrap(), value);
      reader.finish().unwrap();
    }
  }
}

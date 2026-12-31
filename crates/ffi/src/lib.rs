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

use lean_ffi::object::{LeanBorrowed, LeanByteArray, LeanIOResult, LeanOwned, LeanString};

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

/// Immediately terminate the process via POSIX `_exit` after flushing all C
/// stdio streams, skipping multi-hundred-millisecond C++ / mimalloc / Lean
/// exit destructors once outputs have been written and workers have joined.
/// Falls back to `std::process::exit` when `SIGPROF_OUT` is set so profiling
/// destructors still flush their output.
#[unsafe(no_mangle)]
pub extern "C" fn rs_fast_exit(code: u32) -> LeanIOResult<LeanOwned> {
  let status = i32::from(u8::try_from(code & 0xFF).unwrap_or(1));
  #[cfg(unix)]
  {
    unsafe extern "C" {
      fn fflush(stream: *mut core::ffi::c_void) -> core::ffi::c_int;
      fn _exit(status: core::ffi::c_int) -> !;
    }
    // SAFETY: `fflush(NULL)` flushes all open C stdio output streams.
    unsafe {
      fflush(std::ptr::null_mut());
    }
    if std::env::var_os("SIGPROF_OUT").is_some() {
      std::process::exit(status);
    }
    // SAFETY: callers have joined worker tasks and flushed output handles;
    // `_exit` terminates the process immediately without exit destructors.
    unsafe { _exit(status) }
  }
  #[cfg(not(unix))]
  {
    std::process::exit(status)
  }
}

/// Read a regular file directly into a single exact-size Lean `ByteArray`,
/// using parallel `pread` across up to 16 threads for large files (`>= 4 MiB`
/// when `workers > 1`) so both kernel page-cache copies and minor page faults
/// on the fresh buffer parallelize across cores. Returns an IO error on
/// non-regular files, concurrent size changes, or I/O failures so Lean callers
/// can fall back cleanly to `IO.FS.readBinFile`.
#[unsafe(no_mangle)]
pub extern "C" fn rs_read_file_fast(
  path: LeanString<LeanBorrowed<'_>>,
  workers: u32,
) -> LeanIOResult<LeanOwned> {
  use std::fs::File;
  use std::io::Read;

  let path_str = path.as_str();
  let mut file = match File::open(path_str) {
    Ok(f) => f,
    Err(e) => return LeanIOResult::error_string(&e.to_string()),
  };
  let meta = match file.metadata() {
    Ok(m) => m,
    Err(e) => return LeanIOResult::error_string(&e.to_string()),
  };
  if !meta.is_file() {
    return LeanIOResult::error_string("not a regular file");
  }
  let Ok(len) = usize::try_from(meta.len()) else {
    return LeanIOResult::error_string("file exceeds address space");
  };

  if len > isize::MAX as usize {
    return LeanIOResult::error_string("file exceeds slice length limit");
  }
  let arr = LeanByteArray::alloc(len);
  if len == 0 {
    let mut probe = [0u8; 1];
    match file.read(&mut probe) {
      Ok(0) => return LeanIOResult::ok(arr),
      Ok(_) => return LeanIOResult::error_string("file size changed during read"),
      Err(e) => return LeanIOResult::error_string(&e.to_string()),
    }
  }

  // SAFETY: `arr` was just allocated exclusively (`rc == 1`) with `len` bytes
  // of capacity and size, so `lean_sarray_cptr` points to `len` writable bytes.
  let buf: &mut [u8] = unsafe {
    let ptr = lean_ffi::include::lean_sarray_cptr(arr.as_raw());
    // Lean allocates storage without initializing the payload. A Rust
    // byte slice and Read::read_exact both require initialized elements.
    ptr.write_bytes(0, len);
    std::slice::from_raw_parts_mut(ptr, len)
  };

  #[cfg(unix)]
  {
    use std::os::unix::fs::FileExt;
    const PAR_MIN_BYTES: usize = 4 * 1024 * 1024;
    const MAX_READ_THREADS: usize = 16;

    let n_workers = usize::try_from(workers).unwrap_or(1);
    if len >= PAR_MIN_BYTES && n_workers > 1 {
      let max_chunks = len / PAR_MIN_BYTES;
      let n_threads = n_workers.min(MAX_READ_THREADS).min(max_chunks).max(1);
      // Align chunk size to 4 KiB page boundaries so threads never contend on
      // the same 4 KiB page during minor page-fault population.
      let raw_chunk = len.div_ceil(n_threads);
      let chunk_size = raw_chunk.div_ceil(4096) * 4096;

      let file_ref = &file;
      let read_res: std::io::Result<()> = std::thread::scope(|scope| {
        let mut iter = buf.chunks_mut(chunk_size).enumerate();
        let first = iter.next();
        let mut handles = Vec::with_capacity(n_threads.saturating_sub(1));
        for (idx, chunk) in iter {
          let offset = u64::try_from(idx.saturating_mul(chunk_size))
            .map_err(|_| std::io::Error::other("offset overflow"))?;
          handles.push(scope.spawn(move || file_ref.read_exact_at(chunk, offset)));
        }
        let mut first_err: Option<std::io::Error> = None;
        if let Some((_, chunk0)) = first {
          if let Err(e) = file_ref.read_exact_at(chunk0, 0) {
            first_err = Some(e);
          }
        }
        for h in handles {
          match h.join() {
            Ok(Ok(())) => {},
            Ok(Err(e)) => {
              if first_err.is_none() {
                first_err = Some(e);
              }
            },
            Err(_) => {
              if first_err.is_none() {
                first_err = Some(std::io::Error::other("reader thread panicked"));
              }
            },
          }
        }
        match first_err {
          Some(e) => Err(e),
          None => Ok(()),
        }
      });
      if let Err(e) = read_res {
        return LeanIOResult::error_string(&e.to_string());
      }
      let mut probe = [0u8; 1];
      let Ok(end_off) = u64::try_from(len) else {
        return LeanIOResult::error_string("offset overflow");
      };
      match file.read_at(&mut probe, end_off) {
        Ok(0) => return LeanIOResult::ok(arr),
        Ok(_) => return LeanIOResult::error_string("file grew during read"),
        Err(e) => return LeanIOResult::error_string(&e.to_string()),
      }
    }
  }

  if let Err(e) = file.read_exact(buf) {
    return LeanIOResult::error_string(&e.to_string());
  }
  let mut probe = [0u8; 1];
  match file.read(&mut probe) {
    Ok(0) => LeanIOResult::ok(arr),
    Ok(_) => LeanIOResult::error_string("file grew during read"),
    Err(e) => LeanIOResult::error_string(&e.to_string()),
  }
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

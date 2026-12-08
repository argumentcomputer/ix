//! Crash-safe file publication and page-cache hints for large stage files.
use std::{
  fs::{self, File},
  io,
  path::{Path, PathBuf},
  sync::atomic::{AtomicU64, Ordering},
};

/// A staging path beside `path` that no other writer, in this process or
/// another, stages to. The suffix follows the whole file name, so a partial
/// file left behind by a crash never carries the name or extension of a
/// finished one.
fn temporary_path(path: &Path) -> PathBuf {
  static NEXT: AtomicU64 = AtomicU64::new(0);
  let mut name =
    path.file_name().map_or_else(Default::default, ToOwned::to_owned);
  name.push(format!(
    ".partial-{}-{}",
    std::process::id(),
    NEXT.fetch_add(1, Ordering::Relaxed)
  ));
  path.with_file_name(name)
}

/// Move a completely written `temporary` file to `path` so that both its
/// contents and the rename survive a crash: the temporary is synced before
/// the rename and the containing directory after it.
fn persist(temporary: &Path, path: &Path) -> io::Result<()> {
  File::open(temporary)?.sync_all()?;
  fs::rename(temporary, path)?;
  let directory = path.parent().unwrap_or_else(|| Path::new("."));
  let directory =
    if directory.as_os_str().is_empty() { Path::new(".") } else { directory };
  File::open(directory)?.sync_all()
}

/// Write `bytes` to `path` through a staged file, so a crash leaves either
/// the previous file or the complete new one.
pub(crate) fn write_atomic(path: &Path, bytes: &[u8]) -> io::Result<()> {
  let temp = temporary_path(path);
  fs::write(&temp, bytes)?;
  persist(&temp, path)
}

#[cfg(all(
  target_os = "linux",
  any(
    target_arch = "x86_64",
    target_arch = "aarch64",
    target_arch = "riscv64"
  )
))]
fn fadvise(fd: std::os::fd::RawFd, offset: i64, len: i64, advice: i32) {
  unsafe extern "C" {
    fn posix_fadvise(fd: i32, offset: i64, len: i64, advice: i32) -> i32;
  }
  // Best-effort kernel page-cache hint; ignoring errors never affects results.
  let _ = unsafe { posix_fadvise(fd, offset, len, advice) };
}

/// Hint to the OS that `file` will be read sequentially.
pub(crate) fn fadvise_sequential(file: &File) {
  #[cfg(all(
    target_os = "linux",
    any(
      target_arch = "x86_64",
      target_arch = "aarch64",
      target_arch = "riscv64"
    )
  ))]
  {
    use std::os::fd::AsRawFd;
    const POSIX_FADV_SEQUENTIAL: i32 = 2;
    fadvise(file.as_raw_fd(), 0, 0, POSIX_FADV_SEQUENTIAL);
  }
  #[cfg(not(all(
    target_os = "linux",
    any(
      target_arch = "x86_64",
      target_arch = "aarch64",
      target_arch = "riscv64"
    )
  )))]
  let _ = file;
}

/// Total host RAM in GiB, cached for the lifetime of the process.
#[cfg(all(
  target_os = "linux",
  any(
    target_arch = "x86_64",
    target_arch = "aarch64",
    target_arch = "riscv64"
  )
))]
fn total_host_gib() -> Option<usize> {
  static TOTAL: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
  *TOTAL.get_or_init(|| {
    let meminfo = fs::read_to_string("/proc/meminfo").ok()?;
    let kib = meminfo
      .lines()
      .find_map(|line| line.strip_prefix("MemTotal:"))?
      .split_whitespace()
      .next()?
      .parse::<usize>()
      .ok()?;
    Some(kib >> 20)
  })
}

/// Whether `fadvise_dontneed` should evict page-cache entries. On hosts with
/// `< 192 GiB` total RAM (or when `IX_KZG_DISK_SPILL` is explicitly enabled),
/// evicting prevents multi-gigabyte cache scans from competing with prover
/// working sets; on high-RAM hosts keeping cached columns hot in the page
/// cache avoids redundant disk I/O across cosets and stages.
#[cfg(all(
  target_os = "linux",
  any(
    target_arch = "x86_64",
    target_arch = "aarch64",
    target_arch = "riscv64"
  )
))]
fn should_evict_page_cache() -> bool {
  const PAGE_CACHE_KEEP_RAM_GIB: usize = 192;
  let explicit_spill = matches!(
    std::env::var("IX_KZG_DISK_SPILL").as_deref(),
    Ok("1" | "true" | "yes")
  );
  explicit_spill
    || total_host_gib().is_none_or(|gib| gib < PAGE_CACHE_KEEP_RAM_GIB)
}

/// Hint to the OS that `[offset, offset + len)` of `file` (`len == 0` for the
/// whole file) can be evicted from the page cache to bound resident memory.
pub(crate) fn fadvise_dontneed(file: &File, offset: u64, len: u64) {
  #[cfg(all(
    target_os = "linux",
    any(
      target_arch = "x86_64",
      target_arch = "aarch64",
      target_arch = "riscv64"
    )
  ))]
  {
    if !should_evict_page_cache() {
      return;
    }
    use std::os::fd::AsRawFd;
    const POSIX_FADV_DONTNEED: i32 = 4;
    if let (Ok(offset), Ok(len)) = (i64::try_from(offset), i64::try_from(len)) {
      fadvise(file.as_raw_fd(), offset, len, POSIX_FADV_DONTNEED);
    }
  }
  #[cfg(not(all(
    target_os = "linux",
    any(
      target_arch = "x86_64",
      target_arch = "aarch64",
      target_arch = "riscv64"
    )
  )))]
  let _ = (file, offset, len);
}

//! Parallel `mmap` loader for Lean 4 `.olean` module collections.

use std::fs::File;
use std::path::{Path, PathBuf};
use std::time::Duration;

use memmap2::Mmap;
use rayon::prelude::*;

use crate::decode::{ConstantCounts, summarize_module};
use crate::header::{OleanError, OleanHeader, parse_header};
use crate::region::{RegionSet, RegionSlice};

/// Per-module summary produced by [`load_modules_parallel`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleSummary {
  pub path: PathBuf,
  pub file_bytes: usize,
  pub format_version: u8,
  pub lean_version: String,
  pub is_module: bool,
  pub imports_count: usize,
  pub counts: ConstantCounts,
  pub extra_const_names_count: usize,
}

/// Aggregate statistics returned by [`load_modules_parallel`].
#[derive(Clone, Debug)]
pub struct BatchSummary {
  pub modules: Vec<ModuleSummary>,
  pub total_bytes: u64,
  pub total_imports: usize,
  pub total_counts: ConstantCounts,
  pub elapsed: Duration,
}

impl BatchSummary {
  /// Throughput in MiB/s across all mapped `.olean` files.
  pub fn throughput_mib_per_sec(&self) -> f64 {
    let secs = self.elapsed.as_secs_f64();
    if secs <= 0.0 {
      0.0
    } else {
      (self.total_bytes as f64) / (1024.0 * 1024.0) / secs
    }
  }
}

/// Maps and summarizes a single `.olean` file using read-only `mmap`.
pub fn summarize_olean_file(path: &Path) -> Result<ModuleSummary, OleanError> {
  let file = File::open(path).map_err(|e| OleanError::Io(e.to_string()))?;
  // SAFETY: `.olean` files are read-only immutable build artifacts opened solely
  // for bounded read access; we never mutate the backing file or cast pointers
  // out of the byte slice.
  let mmap = unsafe { Mmap::map(&file) }.map_err(|e| OleanError::Io(e.to_string()))?;
  let header: OleanHeader = parse_header(&mmap)?;
  let regions = RegionSet::single(RegionSlice::from_header(&mmap, &header));
  let (imports_count, counts, extra_const_names_count) = summarize_module(&regions, &header)?;
  let is_module = header.is_module();
  Ok(ModuleSummary {
    path: path.to_path_buf(),
    file_bytes: mmap.len(),
    format_version: header.format_version,
    lean_version: header.lean_version,
    is_module,
    imports_count,
    counts,
    extra_const_names_count,
  })
}

/// Recursively collects all `*.olean` files under `root` in deterministic sorted order.
pub fn collect_olean_paths(root: &Path) -> Result<Vec<PathBuf>, OleanError> {
  let mut out = Vec::new();
  let mut stack = vec![root.to_path_buf()];
  while let Some(dir) = stack.pop() {
    let entries = std::fs::read_dir(&dir).map_err(|e| OleanError::Io(e.to_string()))?;
    for entry in entries {
      let entry = entry.map_err(|e| OleanError::Io(e.to_string()))?;
      let path = entry.path();
      let ft = entry.file_type().map_err(|e| OleanError::Io(e.to_string()))?;
      if ft.is_dir() {
        stack.push(path);
      } else if ft.is_file() && path.extension().and_then(|s| s.to_str()) == Some("olean") {
        out.push(path);
      }
    }
  }
  out.sort();
  Ok(out)
}

/// Loads and summarizes all given `.olean` files in parallel via `rayon` + `mmap`.
/// Output `modules` are returned in deterministic path-sorted order.
pub fn load_modules_parallel(paths: &[PathBuf]) -> Result<BatchSummary, OleanError> {
  let start = std::time::Instant::now();
  let mut modules: Vec<ModuleSummary> = paths
    .par_iter()
    .map(|p| summarize_olean_file(p))
    .collect::<Result<Vec<_>, OleanError>>()?;
  let elapsed = start.elapsed();
  modules.sort_by(|a, b| a.path.cmp(&b.path));
  let mut total_bytes = 0u64;
  let mut total_imports = 0usize;
  let mut total_counts = ConstantCounts::default();
  for m in &modules {
    total_bytes += m.file_bytes as u64;
    total_imports += m.imports_count;
    total_counts.add_assign(m.counts);
  }
  Ok(BatchSummary {
    modules,
    total_bytes,
    total_imports,
    total_counts,
    elapsed,
  })
}

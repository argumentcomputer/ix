//! Standalone cross-version parallel `mmap` reader for Lean 4 `.olean` files
//! (`v4.28`–`v4.37.1+`).
//!
//! Uses strictly bounds-checked slice reads over read-only `memmap2::Mmap`
//! buffers (zero raw pointer dereferences, zero transmutes). Handles both
//! pre-`4.36` format `v1`/`v2` headers (e.g., Lean `4.28`–`4.34.1`) and
//! `4.36+` format `v3`/`v4` headers with explicit `region_size` (e.g., Lean
//! `4.37.1+`).

pub mod decode;
pub mod header;
pub mod parallel;
pub mod region;

use std::fs::File;
use std::path::Path;

use memmap2::Mmap;

pub use decode::{
  BinderInfo, ConstantCounts, ConstantInfo, ConstantKind, Expr, ImportInfo,
  Level, Literal, ModuleData, Name, NatValue, decode_expr, decode_level,
  decode_module_data, decode_name, decode_name_string, summarize_module,
};
pub use header::{FLAG_IS_MODULE, OLEAN_BASE_HEADER_LEN, OLEAN_MAGIC, OleanError, OleanHeader, parse_header};
pub use parallel::{BatchSummary, ModuleSummary, collect_olean_paths, load_modules_parallel, summarize_olean_file};
pub use region::{ObjHeader, RegionSet, RegionSlice};

/// Parsed `.olean` header + decoded `ModuleData`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OleanFile {
  pub header: OleanHeader,
  pub module: ModuleData,
}

/// Parses an `.olean` byte slice (optionally decoding every constant's `Expr` type).
pub fn parse_olean_bytes(bytes: &[u8], decode_types: bool) -> Result<OleanFile, OleanError> {
  let header = parse_header(bytes)?;
  let regions = RegionSet::single(RegionSlice::from_header(bytes, &header));
  let module = decode_module_data(&regions, &header, decode_types)?;
  Ok(OleanFile { header, module })
}

/// Memory-maps and parses a single `.olean` file.
pub fn parse_olean_file(path: &Path, decode_types: bool) -> Result<OleanFile, OleanError> {
  let file = File::open(path).map_err(|e| OleanError::Io(e.to_string()))?;
  // SAFETY: `.olean` files are read-only immutable artifacts; all reads go
  // through bounds-checked slice helpers in `region.rs`.
  let mmap = unsafe { Mmap::map(&file) }.map_err(|e| OleanError::Io(e.to_string()))?;
  parse_olean_bytes(&mmap, decode_types)
}

/// Maps `.olean` alongside optional `.olean.server` / `.olean.private` companion
/// files when present, enabling cross-region pointer resolution.
pub fn parse_olean_with_companions(
  path: &Path,
  decode_types: bool,
) -> Result<OleanFile, OleanError> {
  let file = File::open(path).map_err(|e| OleanError::Io(e.to_string()))?;
  // SAFETY: read-only immutable `.olean` artifact; all accesses are bounds-checked.
  let main_map = unsafe { Mmap::map(&file) }.map_err(|e| OleanError::Io(e.to_string()))?;
  let header = parse_header(&main_map)?;
  let mut extra_maps: Vec<(Mmap, OleanHeader)> = Vec::new();
  for ext in ["server", "private"] {
    let mut comp_os = path.as_os_str().to_os_string();
    comp_os.push(".");
    comp_os.push(ext);
    let comp_path = std::path::PathBuf::from(comp_os);
    if comp_path.is_file() {
      let f = File::open(&comp_path).map_err(|e| OleanError::Io(e.to_string()))?;
      // SAFETY: read-only immutable companion `.olean` artifact.
      let m = unsafe { Mmap::map(&f) }.map_err(|e| OleanError::Io(e.to_string()))?;
      let h = parse_header(&m)?;
      extra_maps.push((m, h));
    }
  }
  let mut slices = Vec::with_capacity(1 + extra_maps.len());
  slices.push(RegionSlice::from_header(&main_map, &header));
  for (m, h) in &extra_maps {
    slices.push(RegionSlice::from_header(m, h));
  }
  let regions = RegionSet::new(slices);
  let module = decode_module_data(&regions, &header, decode_types)?;
  Ok(OleanFile { header, module })
}

//! Cross-version Lean 4 `.olean` binary header parser (`v4.28`–`v4.37.1+`).

use core::fmt;

/// Required 5-byte magic prefix of every Lean 4 `.olean` file.
pub const OLEAN_MAGIC: [u8; 5] = *b"olean";

/// Fixed base header size shared across Lean 4 `.olean` formats `v1`–`v4`.
///
/// Layout:
/// - `[0..5]`:   magic `b"olean"`
/// - `[5]`:      format version (`1`/`2` pre-4.36, `3`/`4` Lean 4.36+)
/// - `[6]`:      flags (`bit 0`: `is_module` / split `.olean` + `.server` + `.private`)
/// - `[7..40]`:  `lean_version` (33-byte NUL-padded ASCII)
/// - `[40..80]`: `githash` (40-byte ASCII hex SHA)
/// - `[80..88]`: `base_addr` (`u64` LE virtual relocation base of file offset 0)
pub const OLEAN_BASE_HEADER_LEN: usize = 88;

/// Format version flag indicating a module-system split `.olean`.
pub const FLAG_IS_MODULE: u8 = 0x01;

/// Parsed `.olean` header metadata.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OleanHeader {
  /// Format version byte (`1`, `2`, `3`, or `4`).
  pub format_version: u8,
  /// Raw flags byte (`bit 0` = `is_module`).
  pub flags: u8,
  /// Lean toolchain version string (e.g., `"4.34.1"`, `"4.37.1"`).
  pub lean_version: String,
  /// Lean commit hash (up to 40 ASCII chars).
  pub githash: String,
  /// Original virtual base address corresponding to byte offset `0` of this file.
  pub base_addr: u64,
  /// Optional compacted region payload size (present in format `v3`/`v4`, Lean `4.36+`).
  pub region_size: Option<u64>,
  /// Virtual pointer to the root `ModuleData` object.
  pub root_ptr: u64,
  /// Byte offset in the file where the compacted object heap begins.
  pub data_offset: usize,
  /// Exclusive byte offset where the compacted object heap ends.
  pub data_end: usize,
}

impl OleanHeader {
  /// Returns `true` when the `.olean` was emitted with the module system flag (`flags & 1`).
  #[inline]
  pub fn is_module(&self) -> bool {
    (self.flags & FLAG_IS_MODULE) != 0
  }

  /// Parses `(major, minor, patch)` from `lean_version` if well-formed.
  pub fn parsed_version(&self) -> Option<(u32, u32, u32)> {
    let mut parts = self.lean_version.split('.');
    let major = parts.next()?.parse().ok()?;
    let minor = parts.next()?.parse().ok()?;
    let patch_raw = parts.next().unwrap_or("0");
    let patch_digits: String =
      patch_raw.chars().take_while(|c| c.is_ascii_digit()).collect();
    let patch = if patch_digits.is_empty() { 0 } else { patch_digits.parse().ok()? };
    Some((major, minor, patch))
  }
}

/// Errors returned by `.olean` header and object decoding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OleanError {
  Io(String),
  Truncated { needed: usize, available: usize },
  BadMagic([u8; 5]),
  UnsupportedFormatVersion(u8),
  InvalidVersionField,
  RegionSizeMismatch { declared: u64, available: u64 },
  InvalidRootPointer { root_ptr: u64, base_addr: u64, file_len: usize },
  PointerOutOfBounds { ptr: u64 },
  UnalignedPointer { ptr: u64 },
  InvalidTag { offset: usize, tag: u8 },
  InvalidString { offset: usize, reason: &'static str },
  InvalidArray { offset: usize, reason: &'static str },
  InvalidCtor { offset: usize, reason: &'static str },
  DepthLimitExceeded,
  NodeBudgetExceeded,
  InvalidModuleData(&'static str),
}

impl fmt::Display for OleanError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(f, "olean-reader: {self:?}")
  }
}

impl std::error::Error for OleanError {}

fn read_u64_le(bytes: &[u8], off: usize) -> Result<u64, OleanError> {
  let end = off
    .checked_add(8)
    .ok_or(OleanError::Truncated { needed: usize::MAX, available: bytes.len() })?;
  let slice = bytes
    .get(off..end)
    .ok_or(OleanError::Truncated { needed: end, available: bytes.len() })?;
  Ok(u64::from_le_bytes(slice.try_into().unwrap()))
}

fn read_ascii_padded(bytes: &[u8]) -> Result<String, OleanError> {
  let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
  let s = core::str::from_utf8(&bytes[..end])
    .map_err(|_| OleanError::InvalidVersionField)?;
  Ok(s.to_owned())
}

/// Parses and validates an `.olean` header across Lean `v4.0`–`v4.37.1+`.
///
/// Format layout differences:
/// - `v1` / `v2` (Lean `<= 4.35`, incl. `4.28`–`4.34.1`): `root_ptr` at byte `88`,
///   compacted heap at `[96..file_len)`.
/// - `v3` / `v4` (Lean `4.36+`, incl. `4.37.1`): `region_size` at byte `88`,
///   `root_ptr` at byte `96`, compacted heap at `[104..104 + region_size)`.
pub fn parse_header(bytes: &[u8]) -> Result<OleanHeader, OleanError> {
  if bytes.len() < OLEAN_BASE_HEADER_LEN + 8 {
    return Err(OleanError::Truncated {
      needed: OLEAN_BASE_HEADER_LEN + 8,
      available: bytes.len(),
    });
  }
  let magic: [u8; 5] = bytes[0..5].try_into().unwrap();
  if magic != OLEAN_MAGIC {
    return Err(OleanError::BadMagic(magic));
  }
  let format_version = bytes[5];
  if !(1..=4).contains(&format_version) {
    return Err(OleanError::UnsupportedFormatVersion(format_version));
  }
  let flags = bytes[6];
  let lean_version = read_ascii_padded(&bytes[7..40])?;
  let githash = read_ascii_padded(&bytes[40..80])?;
  let base_addr = read_u64_le(bytes, 80)?;

  // Format v1/v2 store root_ptr directly at offset 88; v3/v4 store
  // (region_size, root_ptr) at offsets 88 and 96.
  let has_region_size = if format_version >= 4 {
    true
  } else if format_version <= 2 {
    false
  } else {
    // Format v3: disambiguate cleanly using pointer bounds vs exact region_size.
    let w88 = read_u64_le(bytes, 88)?;
    let avail_v3 = bytes.len().saturating_sub(104) as u64;
    w88 == avail_v3 && bytes.len() >= 104
  };

  let (region_size, root_ptr, data_offset, data_end) = if has_region_size {
    if bytes.len() < 104 {
      return Err(OleanError::Truncated {
        needed: 104,
        available: bytes.len(),
      });
    }
    let rsz = read_u64_le(bytes, 88)?;
    let root = read_u64_le(bytes, 96)?;
    let avail = (bytes.len() - 104) as u64;
    if rsz > avail {
      return Err(OleanError::RegionSizeMismatch { declared: rsz, available: avail });
    }
    let end = 104usize
      .checked_add(usize::try_from(rsz).map_err(|_| OleanError::RegionSizeMismatch {
        declared: rsz,
        available: avail,
      })?)
      .ok_or(OleanError::RegionSizeMismatch { declared: rsz, available: avail })?;
    (Some(rsz), root, 104, end)
  } else {
    let root = read_u64_le(bytes, 88)?;
    (None, root, 96, bytes.len())
  };

  if (root_ptr & 1) == 0 {
    let rel = root_ptr.checked_sub(base_addr).ok_or(OleanError::InvalidRootPointer {
      root_ptr,
      base_addr,
      file_len: bytes.len(),
    })?;
    let rel_usize = usize::try_from(rel).map_err(|_| OleanError::InvalidRootPointer {
      root_ptr,
      base_addr,
      file_len: bytes.len(),
    })?;
    if rel_usize < data_offset || rel_usize.checked_add(8).is_none_or(|e| e > data_end) {
      return Err(OleanError::InvalidRootPointer {
        root_ptr,
        base_addr,
        file_len: bytes.len(),
      });
    }
  }

  Ok(OleanHeader {
    format_version,
    flags,
    lean_version,
    githash,
    base_addr,
    region_size,
    root_ptr,
    data_offset,
    data_end,
  })
}

//! Bounds-checked compacted-region object reader (zero raw pointer dereferences).

use crate::header::{OleanError, OleanHeader};

/// Lean runtime object tags (`lean.h`).
pub const MAX_CTOR_TAG: u8 = 243;
pub const TAG_ARRAY: u8 = 246;
pub const TAG_STRUCT_ARRAY: u8 = 247;
pub const TAG_SCALAR_ARRAY: u8 = 248;
pub const TAG_STRING: u8 = 249;
pub const TAG_MPZ: u8 = 250;
pub const TAG_THUNK: u8 = 251;
pub const TAG_TASK: u8 = 252;
pub const TAG_REF: u8 = 253;
pub const TAG_EXTERNAL: u8 = 254;
pub const TAG_RESERVED: u8 = 255;

/// Parsed 8-byte `lean_object` header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ObjHeader {
  pub rc: i32,
  pub cs_sz: u16,
  pub other: u8,
  pub tag: u8,
}

/// Zero-copy view of one Lean compacted region backed by an immutable byte slice
/// (typically a read-only `memmap2::Mmap`).
#[derive(Clone, Copy)]
pub struct RegionSlice<'a> {
  pub bytes: &'a [u8],
  pub base_addr: u64,
  pub data_offset: usize,
  pub data_end: usize,
}

impl<'a> RegionSlice<'a> {
  pub fn from_header(bytes: &'a [u8], header: &OleanHeader) -> Self {
    Self {
      bytes,
      base_addr: header.base_addr,
      data_offset: header.data_offset,
      data_end: header.data_end,
    }
  }

  /// Resolves a virtual Lean pointer to `(file_offset)` within this region.
  #[inline]
  pub fn resolve(&self, ptr: u64) -> Option<usize> {
    if (ptr & 1) != 0 {
      return None;
    }
    let rel = ptr.checked_sub(self.base_addr)?;
    let off = usize::try_from(rel).ok()?;
    if off < self.data_offset || off >= self.data_end || (off & 7) != 0 {
      return None;
    }
    Some(off)
  }
}

/// Multi-region resolver linking `.olean` + optional `.olean.server` /
/// `.olean.private` regions so cross-file pointers resolve safely with strict
/// bounds checking.
pub struct RegionSet<'a> {
  regions: Vec<RegionSlice<'a>>,
}

impl<'a> RegionSet<'a> {
  pub fn single(region: RegionSlice<'a>) -> Self {
    Self { regions: vec![region] }
  }

  pub fn new(regions: Vec<RegionSlice<'a>>) -> Self {
    Self { regions }
  }

  #[inline]
  pub fn resolve(&self, ptr: u64) -> Result<(&RegionSlice<'a>, usize), OleanError> {
    if (ptr & 7) != 0 {
      return Err(OleanError::UnalignedPointer { ptr });
    }
    for r in &self.regions {
      if let Some(off) = r.resolve(ptr) {
        return Ok((r, off));
      }
    }
    Err(OleanError::PointerOutOfBounds { ptr })
  }

  #[inline]
  pub fn read_u64(&self, r: &RegionSlice<'a>, off: usize) -> Result<u64, OleanError> {
    let end = off
      .checked_add(8)
      .ok_or(OleanError::PointerOutOfBounds { ptr: r.base_addr })?;
    if end > r.data_end {
      return Err(OleanError::Truncated { needed: end, available: r.data_end });
    }
    let slice = r
      .bytes
      .get(off..end)
      .ok_or(OleanError::Truncated { needed: end, available: r.bytes.len() })?;
    Ok(u64::from_le_bytes(slice.try_into().unwrap()))
  }

  #[inline]
  pub fn read_header(&self, ptr: u64) -> Result<(&RegionSlice<'a>, usize, ObjHeader), OleanError> {
    let (r, off) = self.resolve(ptr)?;
    let end = off
      .checked_add(8)
      .ok_or(OleanError::PointerOutOfBounds { ptr })?;
    if end > r.data_end {
      return Err(OleanError::Truncated { needed: end, available: r.data_end });
    }
    let h = &r.bytes[off..end];
    let rc = i32::from_le_bytes(h[0..4].try_into().unwrap());
    let cs_sz = u16::from_le_bytes(h[4..6].try_into().unwrap());
    let other = h[6];
    let tag = h[7];
    Ok((r, off, ObjHeader { rc, cs_sz, other, tag }))
  }

  /// Reads the `i`-th object pointer field of a constructor at `(r, off, hdr)`.
  #[inline]
  pub fn ctor_field(
    &self,
    r: &RegionSlice<'a>,
    off: usize,
    hdr: ObjHeader,
    index: usize,
  ) -> Result<u64, OleanError> {
    if hdr.tag > MAX_CTOR_TAG {
      return Err(OleanError::InvalidCtor { offset: off, reason: "tag > MaxCtorTag" });
    }
    if index >= usize::from(hdr.other) {
      return Err(OleanError::InvalidCtor { offset: off, reason: "field index out of bounds" });
    }
    let field_off = off
      .checked_add(8 + index * 8)
      .ok_or(OleanError::InvalidCtor { offset: off, reason: "offset overflow" })?;
    self.read_u64(r, field_off)
  }

  /// Reads a scalar byte at `scalar_index` past the object pointer fields of a constructor.
  #[inline]
  pub fn ctor_scalar_u8(
    &self,
    r: &RegionSlice<'a>,
    off: usize,
    hdr: ObjHeader,
    scalar_index: usize,
  ) -> Result<u8, OleanError> {
    if hdr.tag > MAX_CTOR_TAG {
      return Err(OleanError::InvalidCtor { offset: off, reason: "tag > MaxCtorTag" });
    }
    let byte_off = off
      .checked_add(8 + usize::from(hdr.other) * 8 + scalar_index)
      .ok_or(OleanError::InvalidCtor { offset: off, reason: "scalar offset overflow" });
    let byte_off = byte_off?;
    if byte_off >= r.data_end {
      return Err(OleanError::InvalidCtor { offset: off, reason: "scalar byte out of bounds" });
    }
    Ok(r.bytes[byte_off])
  }

  /// Reads a Lean `String` object as a zero-copy UTF-8 `&str` (excluding trailing NUL).
  pub fn read_string(&self, ptr: u64) -> Result<&'a str, OleanError> {
    let (r, off, hdr) = self.read_header(ptr)?;
    if hdr.tag != TAG_STRING {
      return Err(OleanError::InvalidString { offset: off, reason: "expected String tag 249" });
    }
    let size = usize::try_from(self.read_u64(r, off + 8)?)
      .map_err(|_| OleanError::InvalidString { offset: off, reason: "size overflow" })?;
    if size == 0 {
      return Err(OleanError::InvalidString { offset: off, reason: "zero byte size (missing NUL)" });
    }
    let start = off
      .checked_add(32)
      .ok_or(OleanError::InvalidString { offset: off, reason: "offset overflow" })?;
    let end = start
      .checked_add(size)
      .ok_or(OleanError::InvalidString { offset: off, reason: "end overflow" })?;
    if end > r.data_end {
      return Err(OleanError::InvalidString { offset: off, reason: "string bytes out of bounds" });
    }
    let raw = &r.bytes[start..end - 1];
    core::str::from_utf8(raw)
      .map_err(|_| OleanError::InvalidString { offset: off, reason: "invalid UTF-8" })
  }

  /// Reads element pointers of a Lean `Array` object into a slice of raw LE 8-byte chunks.
  pub fn read_array_ptrs(&self, ptr: u64) -> Result<Vec<u64>, OleanError> {
    let (r, off, hdr) = self.read_header(ptr)?;
    if hdr.tag != TAG_ARRAY && hdr.tag != TAG_STRUCT_ARRAY {
      return Err(OleanError::InvalidArray { offset: off, reason: "expected Array tag 246/247" });
    }
    let size = usize::try_from(self.read_u64(r, off + 8)?)
      .map_err(|_| OleanError::InvalidArray { offset: off, reason: "size overflow" })?;
    let start = off
      .checked_add(24)
      .ok_or(OleanError::InvalidArray { offset: off, reason: "offset overflow" })?;
    let byte_len = size
      .checked_mul(8)
      .ok_or(OleanError::InvalidArray { offset: off, reason: "byte len overflow" })?;
    let end = start
      .checked_add(byte_len)
      .ok_or(OleanError::InvalidArray { offset: off, reason: "end overflow" })?;
    if end > r.data_end {
      return Err(OleanError::InvalidArray { offset: off, reason: "array bytes out of bounds" });
    }
    let mut out = Vec::with_capacity(size);
    let data = &r.bytes[start..end];
    for ch in data.chunks_exact(8) {
      out.push(u64::from_le_bytes(ch.try_into().unwrap()));
    }
    Ok(out)
  }

  /// Reads the length of a Lean `Array` without allocating element pointers.
  pub fn read_array_len(&self, ptr: u64) -> Result<usize, OleanError> {
    let (r, off, hdr) = self.read_header(ptr)?;
    if hdr.tag != TAG_ARRAY && hdr.tag != TAG_STRUCT_ARRAY {
      return Err(OleanError::InvalidArray { offset: off, reason: "expected Array tag 246/247" });
    }
    let size = usize::try_from(self.read_u64(r, off + 8)?)
      .map_err(|_| OleanError::InvalidArray { offset: off, reason: "size overflow" })?;
    let byte_len = size
      .checked_mul(8)
      .ok_or(OleanError::InvalidArray { offset: off, reason: "byte len overflow" })?;
    let end = off
      .checked_add(24)
      .and_then(|s| s.checked_add(byte_len))
      .ok_or(OleanError::InvalidArray { offset: off, reason: "end overflow" })?;
    if end > r.data_end {
      return Err(OleanError::InvalidArray { offset: off, reason: "array bytes out of bounds" });
    }
    Ok(size)
  }
}

/// Returns `Some(val)` when `ptr` is a tagged Lean scalar (`(ptr & 1) == 1`).
#[inline]
pub const fn unbox_scalar(ptr: u64) -> Option<u64> {
  if (ptr & 1) != 0 {
    Some(ptr >> 1)
  } else {
    None
  }
}

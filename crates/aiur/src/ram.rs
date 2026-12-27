//! Append-only, width-bucketed mutable RAM for Aiur mutable functions.
//!
//! Unlike immutable ROM ([`crate::memory::Memory`]), mutable RAM performs NO
//! content-addressed interning, NO hashing, and NO `RowIndex` probing:
//! - Each payload width `w` owns a flat contiguous bucket (`words: Vec<F>` and
//!   `last_ts: Vec<u64>`).
//! - `alloc` appends a fresh cell `(words, ts)` at address `bucket.len()`. Two
//!   allocations of identical payloads ALWAYS receive distinct addresses.
//! - `read` and `write` index directly in `O(1)` into the bucket, validate
//!   bounds and strict timestamp monotonicity (`cur_ts > prev_ts`), and append
//!   a chronological [`RamEventHeader`] to [`RamAccessLog`].
//! - For STARK witness generation, `<ALLOC:w>` is simply `0..bucket.len()` and
//!   `<RAM_FINAL:w>` is literally `bucket`'s final `(addr, last_ts, words)`
//!   state as-is.
use serde::Serialize;
use std::fmt;

/// Direct `O(1)` width-to-bucket table size for small payload widths.
const SMALL_WIDTH_TABLE: usize = 64;
const NO_BUCKET: u16 = u16::MAX;

/// Kind of mutable RAM operation recorded in [`RamAccessLog`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RamOpKind {
  Alloc,
  Read,
  Write,
}

/// Errors returned by [`RamStore`] operations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RamError {
  WidthMismatch {
    expected: usize,
    got: usize,
  },
  DanglingAddress {
    width: usize,
    addr: usize,
    len: usize,
  },
  TimestampNotIncreasing {
    width: usize,
    addr: usize,
    prev_ts: u64,
    cur_ts: u64,
  },
  AddressOverflow,
}

impl fmt::Display for RamError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::WidthMismatch { expected, got } => {
        write!(f, "RAM value width mismatch: expected {expected}, got {got}")
      },
      Self::DanglingAddress { width, addr, len } => {
        write!(
          f,
          "dangling mutable pointer: width={width}, addr={addr}, allocated={len}"
        )
      },
      Self::TimestampNotIncreasing { width, addr, prev_ts, cur_ts } => {
        write!(
          f,
          "RAM timestamp did not strictly increase: width={width}, addr={addr}, prev_ts={prev_ts}, cur_ts={cur_ts}"
        )
      },
      Self::AddressOverflow => write!(f, "RAM address overflow (exceeds u32)"),
    }
  }
}

impl std::error::Error for RamError {}

/// Flat SoA header for one chronological RAM event inside [`RamAccessLog`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RamEventHeader {
  pub width: usize,
  pub kind: RamOpKind,
  pub addr: usize,
  pub prev_ts: u64,
  pub cur_ts: u64,
  old_offset: usize,
  new_offset: usize,
}

/// Zero-copy view of one recorded RAM event in [`RamAccessLog`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RamEventRef<'a, F = u64> {
  pub width: usize,
  pub kind: RamOpKind,
  pub addr: usize,
  pub prev_ts: u64,
  pub cur_ts: u64,
  /// Previous cell words (`&[]` for [`RamOpKind::Alloc`], equal to `new_words`
  /// for [`RamOpKind::Read`], overwritten words for [`RamOpKind::Write`]).
  pub old_words: &'a [F],
  /// Cell words after the operation.
  pub new_words: &'a [F],
}

impl<F: Copy> RamEventRef<'_, F> {
  pub fn to_owned_event(self) -> RamEvent<F> {
    RamEvent {
      width: self.width,
      kind: self.kind,
      addr: self.addr,
      prev_ts: self.prev_ts,
      cur_ts: self.cur_ts,
      old_words: self.old_words.to_vec(),
      new_words: self.new_words.to_vec(),
    }
  }
}

/// Owned representation of a recorded RAM event.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RamEvent<F = u64> {
  pub width: usize,
  pub kind: RamOpKind,
  pub addr: usize,
  pub prev_ts: u64,
  pub cur_ts: u64,
  pub old_words: Vec<F>,
  pub new_words: Vec<F>,
}

/// Compact record of one non-empty `AllocSlice` execution for `<SLICE_INIT:w>`
/// trace population in `MutableStarkBackend`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SliceInitRecord<F = u64> {
  pub width: usize,
  pub start_ts: u64,
  pub len: usize,
  pub init_words: Vec<F>,
  pub base_addr: usize,
  pub end_ts: u64,
}

/// Chronological, append-only log of every RAM operation executed in a session.
///
/// Uses flat Structure-of-Arrays storage (`headers` + `words`) so recording an
/// event performs zero per-event heap allocations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RamAccessLog<F = u64> {
  headers: Vec<RamEventHeader>,
  words: Vec<F>,
}

impl<F> Default for RamAccessLog<F> {
  fn default() -> Self {
    Self { headers: Vec::new(), words: Vec::new() }
  }
}

impl<F: Copy> RamAccessLog<F> {
  pub fn new() -> Self {
    Self::default()
  }

  #[inline]
  pub fn len(&self) -> usize {
    self.headers.len()
  }

  #[inline]
  pub fn is_empty(&self) -> bool {
    self.headers.is_empty()
  }

  #[inline]
  fn push_alloc(
    &mut self,
    width: usize,
    addr: usize,
    cur_ts: u64,
    words: &[F],
  ) {
    let new_offset = self.words.len();
    self.words.extend_from_slice(words);
    self.headers.push(RamEventHeader {
      width,
      kind: RamOpKind::Alloc,
      addr,
      prev_ts: 0,
      cur_ts,
      old_offset: new_offset,
      new_offset,
    });
  }

  #[inline]
  fn push_read(
    &mut self,
    width: usize,
    addr: usize,
    prev_ts: u64,
    cur_ts: u64,
    words: &[F],
  ) {
    let offset = self.words.len();
    self.words.extend_from_slice(words);
    self.headers.push(RamEventHeader {
      width,
      kind: RamOpKind::Read,
      addr,
      prev_ts,
      cur_ts,
      old_offset: offset,
      new_offset: offset,
    });
  }

  #[inline]
  fn push_write(
    &mut self,
    width: usize,
    addr: usize,
    prev_ts: u64,
    cur_ts: u64,
    old_words: &[F],
    new_words: &[F],
  ) {
    let old_offset = self.words.len();
    self.words.extend_from_slice(old_words);
    let new_offset = self.words.len();
    self.words.extend_from_slice(new_words);
    self.headers.push(RamEventHeader {
      width,
      kind: RamOpKind::Write,
      addr,
      prev_ts,
      cur_ts,
      old_offset,
      new_offset,
    });
  }

  #[inline]
  pub fn get(&self, index: usize) -> Option<RamEventRef<'_, F>> {
    let header = *self.headers.get(index)?;
    let old_words = match header.kind {
      RamOpKind::Alloc => &[],
      RamOpKind::Read | RamOpKind::Write => {
        &self.words[header.old_offset..header.old_offset + header.width]
      },
    };
    let new_words =
      &self.words[header.new_offset..header.new_offset + header.width];
    Some(RamEventRef {
      width: header.width,
      kind: header.kind,
      addr: header.addr,
      prev_ts: header.prev_ts,
      cur_ts: header.cur_ts,
      old_words,
      new_words,
    })
  }

  pub fn get_owned(&self, index: usize) -> Option<RamEvent<F>> {
    self.get(index).map(RamEventRef::to_owned_event)
  }

  pub fn iter(&self) -> impl ExactSizeIterator<Item = RamEventRef<'_, F>> {
    (0..self.len()).map(|i| self.get(i).unwrap())
  }

  pub fn headers(&self) -> &[RamEventHeader] {
    &self.headers
  }
}

/// Contiguous mutable RAM bucket for one payload width `w`.
///
/// Cells are addressed `0..len()` in allocation order. `words` holds `len * w`
/// elements tightly packed in address order, and `last_ts[addr]` holds the
/// timestamp of the most recent `Alloc`, `Read`, or `Write` on cell `addr`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RamBucket<F = u64> {
  width: usize,
  words: Vec<F>,
  last_ts: Vec<u64>,
}

impl<F: Copy> RamBucket<F> {
  pub fn new(width: usize) -> Self {
    Self { width, words: Vec::new(), last_ts: Vec::new() }
  }

  #[inline]
  pub fn width(&self) -> usize {
    self.width
  }

  #[inline]
  pub fn len(&self) -> usize {
    self.last_ts.len()
  }

  #[inline]
  pub fn is_empty(&self) -> bool {
    self.last_ts.is_empty()
  }

  #[inline]
  pub fn cell_words(&self, addr: usize) -> Option<&[F]> {
    if addr >= self.last_ts.len() {
      return None;
    }
    let start = addr * self.width;
    Some(&self.words[start..start + self.width])
  }

  #[inline]
  pub fn cell_last_ts(&self, addr: usize) -> Option<u64> {
    self.last_ts.get(addr).copied()
  }

  /// Final `(addr, last_ts, words)` entries for `<RAM_FINAL:w>`.
  pub fn iter(&self) -> impl ExactSizeIterator<Item = (usize, u64, &[F])> {
    let width = self.width;
    let words = &self.words;
    self.last_ts.iter().enumerate().map(move |(addr, &ts)| {
      let start = addr * width;
      (addr, ts, &words[start..start + width])
    })
  }
}

/// Width-bucketed mutable RAM store paired with its chronological access log.
///
/// Performs zero hashing, zero interning, and zero `RowIndex` probing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RamStore<F = u64> {
  buckets: Vec<RamBucket<F>>,
  small_widths: [u16; SMALL_WIDTH_TABLE],
  log: RamAccessLog<F>,
  slice_inits: Vec<SliceInitRecord<F>>,
}

impl<F: Copy> Default for RamStore<F> {
  fn default() -> Self {
    Self::new()
  }
}

impl<F: Copy> RamStore<F> {
  pub fn new() -> Self {
    Self {
      buckets: Vec::new(),
      small_widths: [NO_BUCKET; SMALL_WIDTH_TABLE],
      log: RamAccessLog::new(),
      slice_inits: Vec::new(),
    }
  }

  /// Pre-allocate empty buckets for the given payload widths.
  pub fn with_widths(widths: impl IntoIterator<Item = usize>) -> Self {
    let mut store = Self::new();
    let mut sorted: Vec<usize> = widths.into_iter().collect();
    sorted.sort_unstable();
    sorted.dedup();
    for width in sorted {
      store.ensure_bucket(width);
    }
    store
  }

  #[inline(always)]
  fn bucket_index(&self, width: usize) -> Option<usize> {
    if width < SMALL_WIDTH_TABLE {
      let idx = self.small_widths[width];
      if idx != NO_BUCKET {
        return Some(usize::from(idx));
      }
      return None;
    }
    self.buckets.iter().position(|b| b.width == width)
  }

  fn ensure_bucket(&mut self, width: usize) -> usize {
    if let Some(idx) = self.bucket_index(width) {
      return idx;
    }
    let idx = self.buckets.len();
    self.buckets.push(RamBucket::new(width));
    if width < SMALL_WIDTH_TABLE
      && let Ok(slot) = u16::try_from(idx)
      && slot != NO_BUCKET
    {
      self.small_widths[width] = slot;
    }
    idx
  }

  /// Allocate a fresh cell of `width` words initialized to `words` at
  /// timestamp `ts`, returning its width-local address `bucket.len() - 1`.
  ///
  /// Panics if `words.len() != width` or if allocation count exceeds `u32::MAX`.
  /// Use [`Self::try_alloc`] for fallible bounds/width checking.
  pub fn alloc(&mut self, width: usize, words: &[F], ts: u64) -> usize {
    self
      .try_alloc(width, words, ts)
      .expect("RamStore::alloc: width mismatch or address overflow")
  }

  /// Fallible version of [`Self::alloc`].
  pub fn try_alloc(
    &mut self,
    width: usize,
    words: &[F],
    ts: u64,
  ) -> Result<usize, RamError> {
    if words.len() != width {
      return Err(RamError::WidthMismatch {
        expected: width,
        got: words.len(),
      });
    }
    let idx = self.ensure_bucket(width);
    let bucket = &mut self.buckets[idx];
    let addr = bucket.last_ts.len();
    if u32::try_from(addr).is_err() {
      return Err(RamError::AddressOverflow);
    }
    bucket.words.extend_from_slice(words);
    bucket.last_ts.push(ts);
    self.log.push_alloc(width, addr, ts, words);
    Ok(addr)
  }

  /// Allocate a contiguous slice of `len` cells of `width` words, each
  /// initialized to `init_words`, starting at timestamp `start_ts`.
  ///
  /// - When `len == 0`: allocates 0 cells, logs 0 events, and returns
  ///   `(0, start_ts)`.
  /// - When `len > 0`: allocates `len` contiguous cells in `bucket(width)`
  ///   starting at `base = bucket.len()`, logging `len` [`RamOpKind::Alloc`]
  ///   events at timestamps `start_ts .. start_ts + len`, recording a
  ///   [`SliceInitRecord`] for `<SLICE_INIT:w>`, and returning
  ///   `(base, start_ts + len)`.
  pub fn alloc_slice(
    &mut self,
    width: usize,
    init_words: &[F],
    len: usize,
    start_ts: u64,
  ) -> Result<(usize, u64), RamError> {
    if init_words.len() != width {
      return Err(RamError::WidthMismatch {
        expected: width,
        got: init_words.len(),
      });
    }
    if len == 0 {
      return Ok((0, start_ts));
    }
    let len_u64 = u64::try_from(len).map_err(|_e| RamError::AddressOverflow)?;
    let end_ts =
      start_ts.checked_add(len_u64).ok_or(RamError::AddressOverflow)?;
    let idx = self.ensure_bucket(width);
    let bucket = &mut self.buckets[idx];
    let base = bucket.last_ts.len();
    let end_addr = base.checked_add(len).ok_or(RamError::AddressOverflow)?;
    if u32::try_from(end_addr - 1).is_err() {
      return Err(RamError::AddressOverflow);
    }
    let total_words =
      len.checked_mul(width).ok_or(RamError::AddressOverflow)?;
    bucket.words.reserve(total_words);
    bucket.last_ts.reserve(len);
    let mut ts = start_ts;
    for k in 0..len {
      let addr = base + k;
      bucket.words.extend_from_slice(init_words);
      bucket.last_ts.push(ts);
      self.log.push_alloc(width, addr, ts, init_words);
      ts += 1;
    }
    self.slice_inits.push(SliceInitRecord {
      width,
      start_ts,
      len,
      init_words: init_words.to_vec(),
      base_addr: base,
      end_ts,
    });
    Ok((base, end_ts))
  }

  /// Recorded non-empty `AllocSlice` calls in chronological order, for
  /// `<SLICE_INIT:w>` STARK trace generation.
  #[inline]
  pub fn slice_inits(&self) -> &[SliceInitRecord<F>] {
    &self.slice_inits
  }

  /// Read cell `addr` in bucket `width` at timestamp `ts`, recording a
  /// [`RamOpKind::Read`] event, updating `last_ts[addr] = ts`, and returning
  /// `(words, old_ts)` without heap allocation.
  pub fn read(
    &mut self,
    width: usize,
    addr: usize,
    ts: u64,
  ) -> Result<(&[F], u64), RamError> {
    let Some(idx) = self.bucket_index(width) else {
      return Err(RamError::DanglingAddress { width, addr, len: 0 });
    };
    let bucket = &mut self.buckets[idx];
    let len = bucket.last_ts.len();
    if addr >= len {
      return Err(RamError::DanglingAddress { width, addr, len });
    }
    let prev_ts = bucket.last_ts[addr];
    if ts <= prev_ts {
      return Err(RamError::TimestampNotIncreasing {
        width,
        addr,
        prev_ts,
        cur_ts: ts,
      });
    }
    let start = addr * width;
    let slice = &bucket.words[start..start + width];
    self.log.push_read(width, addr, prev_ts, ts, slice);
    bucket.last_ts[addr] = ts;
    Ok((slice, prev_ts))
  }

  /// Overwrite cell `addr` in bucket `width` with `new_words` at timestamp `ts`,
  /// recording a [`RamOpKind::Write`] event and returning `(old_words, old_ts)`.
  pub fn write(
    &mut self,
    width: usize,
    addr: usize,
    new_words: &[F],
    ts: u64,
  ) -> Result<(Vec<F>, u64), RamError> {
    if new_words.len() != width {
      return Err(RamError::WidthMismatch {
        expected: width,
        got: new_words.len(),
      });
    }
    let Some(idx) = self.bucket_index(width) else {
      return Err(RamError::DanglingAddress { width, addr, len: 0 });
    };
    let bucket = &mut self.buckets[idx];
    let len = bucket.last_ts.len();
    if addr >= len {
      return Err(RamError::DanglingAddress { width, addr, len });
    }
    let prev_ts = bucket.last_ts[addr];
    if ts <= prev_ts {
      return Err(RamError::TimestampNotIncreasing {
        width,
        addr,
        prev_ts,
        cur_ts: ts,
      });
    }
    let start = addr * width;
    let cell = &mut bucket.words[start..start + width];
    let old_words = cell.to_vec();
    self.log.push_write(width, addr, prev_ts, ts, &old_words, new_words);
    cell.copy_from_slice(new_words);
    bucket.last_ts[addr] = ts;
    Ok((old_words, prev_ts))
  }

  /// Like [`Self::write`], avoiding allocating a returned `Vec<F>` because
  /// `old_words` is already captured inside [`Self::log`].
  pub fn write_in_place(
    &mut self,
    width: usize,
    addr: usize,
    new_words: &[F],
    ts: u64,
  ) -> Result<u64, RamError> {
    if new_words.len() != width {
      return Err(RamError::WidthMismatch {
        expected: width,
        got: new_words.len(),
      });
    }
    let Some(idx) = self.bucket_index(width) else {
      return Err(RamError::DanglingAddress { width, addr, len: 0 });
    };
    let bucket = &mut self.buckets[idx];
    let len = bucket.last_ts.len();
    if addr >= len {
      return Err(RamError::DanglingAddress { width, addr, len });
    }
    let prev_ts = bucket.last_ts[addr];
    if ts <= prev_ts {
      return Err(RamError::TimestampNotIncreasing {
        width,
        addr,
        prev_ts,
        cur_ts: ts,
      });
    }
    let start = addr * width;
    let cell = &mut bucket.words[start..start + width];
    self.log.push_write(width, addr, prev_ts, ts, cell, new_words);
    cell.copy_from_slice(new_words);
    bucket.last_ts[addr] = ts;
    Ok(prev_ts)
  }

  /// Chronological access log for STARK trace generation.
  #[inline]
  pub fn log(&self) -> &RamAccessLog<F> {
    &self.log
  }

  /// Bucket for payload width `width`, if present.
  #[inline]
  pub fn bucket(&self, width: usize) -> Option<&RamBucket<F>> {
    self.bucket_index(width).map(|idx| &self.buckets[idx])
  }

  /// All buckets (note: use [`Self::non_empty_widths`] for sorted width order).
  pub fn buckets(&self) -> &[RamBucket<F>] {
    &self.buckets
  }

  /// Sorted payload widths that have at least one allocated cell.
  pub fn non_empty_widths(&self) -> Vec<usize> {
    let mut widths: Vec<usize> = self
      .buckets
      .iter()
      .filter(|b| !b.is_empty())
      .map(RamBucket::width)
      .collect();
    widths.sort_unstable();
    widths
  }

  /// Total allocated cells across all width buckets.
  pub fn total_cells(&self) -> usize {
    self.buckets.iter().map(RamBucket::len).sum()
  }

  pub fn is_empty(&self) -> bool {
    self.total_cells() == 0 && self.log.is_empty()
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn alloc_assigns_distinct_addresses_without_interning() {
    let mut ram = RamStore::<u64>::new();
    let a0 = ram.alloc(1, &[0], 1);
    let a1 = ram.alloc(1, &[0], 2);
    assert_eq!(a0, 0);
    assert_eq!(a1, 1);
    assert_eq!(ram.bucket(1).unwrap().len(), 2);
    assert_eq!(ram.log().len(), 2);
    assert_eq!(ram.log().get(0).unwrap().kind, RamOpKind::Alloc);
    assert_eq!(ram.log().get(1).unwrap().addr, 1);
  }

  #[test]
  fn read_write_update_last_ts_and_log_chronologically() {
    let mut ram = RamStore::<u64>::new();
    let p = ram.alloc(2, &[10, 20], 1);
    assert_eq!(p, 0);
    let (words, prev_ts) = ram.read(2, p, 2).unwrap();
    assert_eq!(words, &[10, 20]);
    assert_eq!(prev_ts, 1);
    let (old, prev_ts) = ram.write(2, p, &[30, 40], 5).unwrap();
    assert_eq!(old, vec![10, 20]);
    assert_eq!(prev_ts, 2);
    let (words, prev_ts) = ram.read(2, p, 9).unwrap();
    assert_eq!(words, &[30, 40]);
    assert_eq!(prev_ts, 5);

    // Non-increasing timestamp is rejected.
    assert!(matches!(
      ram.read(2, p, 9),
      Err(RamError::TimestampNotIncreasing { prev_ts: 9, cur_ts: 9, .. })
    ));
    // Dangling pointer is rejected.
    assert!(matches!(
      ram.read(2, 1, 10),
      Err(RamError::DanglingAddress { width: 2, addr: 1, len: 1 })
    ));

    // Final bucket matches <RAM_FINAL:2> directly.
    let final_cells: Vec<_> = ram
      .bucket(2)
      .unwrap()
      .iter()
      .map(|(a, ts, w)| (a, ts, w.to_vec()))
      .collect();
    assert_eq!(final_cells, vec![(0, 9, vec![30, 40])]);
    assert_eq!(ram.log().len(), 4);
    assert_eq!(ram.log().get(2).unwrap().old_words, &[10, 20]);
    assert_eq!(ram.log().get(2).unwrap().new_words, &[30, 40]);
  }

  #[test]
  fn zero_width_cells_track_count_and_timestamps() {
    let mut ram = RamStore::<u64>::new();
    let p = ram.alloc(0, &[], 1);
    let q = ram.alloc(0, &[], 2);
    assert_eq!((p, q), (0, 1));
    let (w, prev) = ram.read(0, p, 3).unwrap();
    assert!(w.is_empty());
    assert_eq!(prev, 1);
    let (old, prev) = ram.write(0, q, &[], 4).unwrap();
    assert!(old.is_empty());
    assert_eq!(prev, 2);
    assert_eq!(ram.bucket(0).unwrap().len(), 2);
    assert_eq!(ram.bucket(0).unwrap().cell_last_ts(0), Some(3));
    assert_eq!(ram.bucket(0).unwrap().cell_last_ts(1), Some(4));
  }

  #[test]
  fn alloc_slice_handles_empty_and_contiguous_multi_word_blocks() {
    let mut ram = RamStore::<u64>::new();
    // Empty slice: 0 cells, 0 log events, 0 slice_inits, ts unchanged.
    assert_eq!(ram.alloc_slice(2, &[7, 8], 0, 5).unwrap(), (0, 5));
    assert!(ram.is_empty());
    assert!(ram.slice_inits().is_empty());

    // Non-empty slice of 3 two-word elements at ts=5..8.
    let (base0, end_ts0) = ram.alloc_slice(2, &[7, 8], 3, 5).unwrap();
    assert_eq!((base0, end_ts0), (0, 8));
    assert_eq!(ram.bucket(2).unwrap().len(), 3);
    assert_eq!(ram.log().len(), 3);
    for k in 0..3 {
      let ev = ram.log().get(k).unwrap();
      assert_eq!(ev.kind, RamOpKind::Alloc);
      assert_eq!(ev.addr, k);
      assert_eq!(ev.cur_ts, 5 + k as u64);
      assert_eq!(ev.new_words, &[7, 8]);
    }
    assert_eq!(ram.slice_inits().len(), 1);
    assert_eq!(ram.slice_inits()[0].base_addr, 0);
    assert_eq!(ram.slice_inits()[0].len, 3);
    assert_eq!(ram.slice_inits()[0].start_ts, 5);
    assert_eq!(ram.slice_inits()[0].end_ts, 8);

    // Second slice starts contiguously at base=3.
    let (base1, end_ts1) = ram.alloc_slice(2, &[9, 10], 2, 10).unwrap();
    assert_eq!((base1, end_ts1), (3, 12));
    assert_eq!(ram.bucket(2).unwrap().len(), 5);
    assert_eq!(ram.slice_inits().len(), 2);
  }
}

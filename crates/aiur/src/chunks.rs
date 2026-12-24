//! Append-only rows of a fixed stride, stored in chunks of a bounded number
//! of rows. Growth never moves a full chunk, so no allocation is ever copied
//! to twice its size and the capacity beyond the live rows is at most one
//! chunk. The first chunk grows by doubling until it is full, so a small
//! store stays small.
//!
//! A full chunk holds as many rows as fit a power of two bytes, not a power
//! of two rows. mimalloc rounds a block up to its size class (up to 25%
//! above the request between powers of two) and packs whole blocks into its
//! 512 KiB and 4 MiB pages, leaving the page's tail unused; with transparent
//! huge pages that rounding and tail are resident although never written
//! or charged. A power-of-two block is its own size class and divides its
//! page, so a full chunk wastes less than one row.
//!
//! Once a store holds a full chunk of at least [`PREFETCH_BYTES`], it asks
//! [`crate::prefetch`] for its next chunk while it fills the current one.
//! That allocation is charged when requested and counts as capacity, so
//! during execution a store may hold one chunk more than the bound above;
//! [`Chunks::drop_prefetched`] restores it.
use crate::budget::{Budget, BudgetError};
use crate::prefetch::Pending;

/// Rows the first chunk starts with.
const FIRST_ROWS: usize = 16;

/// The smallest chunk worth faulting in ahead of use.
const PREFETCH_BYTES: usize = 1 << 16;

#[derive(Debug)]
pub(crate) struct Chunks<T> {
  chunks: Vec<Vec<T>>,
  stride: usize,
  // Rows per full chunk.
  rows: usize,
  // When `rows` is a power of two (including 1), `locate` computes
  // `(row >> shift, row & mask)` with zero multiplication. Otherwise `shift`
  // is `u32::MAX` and `locate` falls back to Lemire's 128-bit fast division.
  shift: u32,
  mask: usize,
  // `2^64 / rows` rounded up: a row below `fast_below` divides by `rows`
  // as a multiply. `fast_below` is `2^32`, or zero when `rows` is 1 or not
  // below `2^32`.
  magic: u64,
  fast_below: usize,
  len: usize,
  next: Option<Pending<T>>,
}

// A clone holds only the live chunks: a pending allocation is not copied.
impl<T: Clone> Clone for Chunks<T> {
  fn clone(&self) -> Self {
    Self {
      chunks: self.chunks.clone(),
      stride: self.stride,
      rows: self.rows,
      shift: self.shift,
      mask: self.mask,
      magic: self.magic,
      fast_below: self.fast_below,
      len: self.len,
      next: None,
    }
  }
}

impl<T: Copy> Chunks<T> {
  /// Rows of `stride` values in chunks of as many rows as fit the largest
  /// power of two bytes not above `chunk_bytes` (one row, if a row is
  /// larger).
  pub(crate) fn new(stride: usize, chunk_bytes: usize) -> Self {
    let row_bytes = stride * size_of::<T>().max(1);
    // A zero stride keeps every row in one empty chunk.
    let rows = if stride == 0 {
      usize::MAX
    } else {
      let bytes = 1 << chunk_bytes.max(1).ilog2();
      (bytes / row_bytes).max(1)
    };
    let (shift, mask) = if rows.is_power_of_two() {
      (rows.trailing_zeros(), rows - 1)
    } else {
      (u32::MAX, 0)
    };
    let (magic, fast_below) =
      if shift == u32::MAX && (2..1 << 32).contains(&rows) {
        (u64::MAX / rows as u64 + 1, 1 << 32)
      } else {
        (0, 0)
      };
    Self {
      chunks: vec![],
      stride,
      rows,
      shift,
      mask,
      magic,
      fast_below,
      len: 0,
      next: None,
    }
  }

  /// A row's chunk and its place there.
  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)] // the quotient is below `2^32`
  fn locate(&self, row: usize) -> (usize, usize) {
    if self.shift != u32::MAX {
      return (row >> self.shift, row & self.mask);
    }
    let chunk = if row < self.fast_below {
      // Exact for a row and a divisor both below `2^32` (Lemire, Kaser and
      // Kurz, "Faster remainder by direct computation", 2019).
      ((u128::from(self.magic) * row as u128) >> 64) as usize
    } else {
      row / self.rows
    };
    (chunk, row - chunk * self.rows)
  }

  #[inline(always)]
  pub(crate) fn len(&self) -> usize {
    self.len
  }

  #[inline(always)]
  pub(crate) fn row(&self, row: usize) -> &[T] {
    let (chunk, at) = self.locate(row);
    let start = at * self.stride;
    &self.chunks[chunk][start..start + self.stride]
  }

  #[inline(always)]
  pub(crate) fn row_mut(&mut self, row: usize) -> &mut [T] {
    let (chunk, at) = self.locate(row);
    let start = at * self.stride;
    &mut self.chunks[chunk][start..start + self.stride]
  }

  #[inline(always)]
  pub(crate) fn at(&self, row: usize) -> &T {
    debug_assert_eq!(self.stride, 1);
    let (chunk, at) = self.locate(row);
    &self.chunks[chunk][at]
  }

  #[inline(always)]
  pub(crate) fn at_mut(&mut self, row: usize) -> &mut T {
    debug_assert_eq!(self.stride, 1);
    let (chunk, at) = self.locate(row);
    &mut self.chunks[chunk][at]
  }

  #[inline(always)]
  pub(crate) fn stride(&self) -> usize {
    self.stride
  }

  /// Append a single stride-1 value into room made by [`Self::reserve`].
  #[inline(always)]
  pub(crate) fn push_one(&mut self, value: T) {
    debug_assert_eq!(self.stride, 1);
    let chunk = self.locate(self.len).0;
    let last = &mut self.chunks[chunk];
    debug_assert!(last.len() < last.capacity());
    last.push(value);
    self.len += 1;
  }

  /// Make room for one more row, charging any allocation, so the next
  /// [`Self::push`] cannot fail.
  #[inline]
  pub(crate) fn reserve(&mut self, budget: &Budget) -> Result<(), BudgetError> {
    let chunk = self.locate(self.len).0;
    if chunk == self.chunks.len() {
      self.grow(chunk, budget)?;
    }
    let last = &mut self.chunks[chunk];
    if last.len() + self.stride > last.capacity() {
      let rows = (last.capacity() / self.stride * 2).min(self.rows);
      budget.resize(last, rows * self.stride)?;
      if rows == self.rows {
        self.prefetch(budget);
      }
    }
    Ok(())
  }

  /// Start chunk `chunk`, taking the prefetched allocation if it is ready.
  #[cold]
  fn grow(&mut self, chunk: usize, budget: &Budget) -> Result<(), BudgetError> {
    let rows = if chunk == 0 { FIRST_ROWS.min(self.rows) } else { self.rows };
    let capacity = rows * self.stride;
    budget.vector(&mut self.chunks, 1)?;
    let prefetched = match &self.next {
      Some(next) if next.capacity() == capacity => match next.take() {
        Ok(values) => Some(values),
        Err(failed) => {
          if failed {
            self.next = None;
            budget.release(capacity * size_of::<T>());
          }
          None
        },
      },
      _ => None,
    };
    if let Some(values) = prefetched {
      // Charged when it was requested.
      self.next = None;
      self.chunks.push(values);
    } else {
      budget.reserve(capacity * size_of::<T>())?;
      self.chunks.push(Vec::with_capacity(capacity));
    }
    if rows == self.rows {
      self.prefetch(budget);
    }
    Ok(())
  }

  /// Request the next full chunk, if none is pending and the budget admits
  /// it.
  fn prefetch(&mut self, budget: &Budget) {
    let capacity = self.rows * self.stride;
    let bytes = capacity * size_of::<T>();
    if self.next.is_some() || bytes < PREFETCH_BYTES {
      return;
    }
    if budget.reserve(bytes).is_ok() {
      self.next = Pending::new(capacity);
      if self.next.is_none() {
        budget.release(bytes);
      }
    }
  }

  /// Give up the prefetched chunk, if any, and its charge: a finished
  /// record keeps only the chunks it filled.
  pub(crate) fn drop_prefetched(&mut self, budget: &Budget) {
    if let Some(next) = self.next.take() {
      let bytes = next.capacity() * size_of::<T>();
      drop(next);
      budget.release(bytes);
    }
  }

  /// Free every allocated chunk and any pending prefetch, releasing their
  /// exact charged bytes back to `budget`.
  pub(crate) fn clear_and_release(&mut self, budget: &Budget) {
    let bytes = self.capacity_bytes();
    self.next = None;
    self.chunks = Vec::new();
    self.len = 0;
    budget.release(bytes);
  }

  /// Append one row of `stride` values into room made by [`Self::reserve`].
  #[inline]
  pub(crate) fn push(&mut self, values: &[T]) {
    debug_assert_eq!(values.len(), self.stride);
    let chunk = self.locate(self.len).0;
    let last = &mut self.chunks[chunk];
    debug_assert!(last.len() + self.stride <= last.capacity());
    last.extend_from_slice(values);
    self.len += 1;
  }

  /// Append a row of `values` followed by copies of `pad`, into room made
  /// by [`Self::reserve`].
  #[inline]
  pub(crate) fn push_padded(&mut self, values: &[T], pad: T) {
    debug_assert!(values.len() <= self.stride);
    let chunk = self.locate(self.len).0;
    let last = &mut self.chunks[chunk];
    debug_assert!(last.len() + self.stride <= last.capacity());
    let end = last.len() + self.stride;
    last.extend_from_slice(values);
    last.resize(end, pad);
    self.len += 1;
  }

  /// Append a row of copies of `pad`, into room made by [`Self::reserve`],
  /// and return it.
  #[inline(always)]
  pub(crate) fn push_row(&mut self, pad: T) -> &mut [T] {
    let chunk = self.locate(self.len).0;
    let last = &mut self.chunks[chunk];
    debug_assert!(last.len() + self.stride <= last.capacity());
    let end = last.len() + self.stride;
    last.resize(end, pad);
    self.len += 1;
    &mut last[end - self.stride..]
  }

  /// Drop the last row, keeping its storage.
  #[inline]
  pub(crate) fn pop(&mut self) {
    debug_assert!(self.len > 0);
    self.len -= 1;
    let chunk = self.locate(self.len).0;
    let last = &mut self.chunks[chunk];
    last.truncate(last.len() - self.stride);
  }

  /// The chunks in order, each but the last holding
  /// [`Self::rows_per_chunk`] rows.
  #[cfg_attr(not(feature = "cuda"), allow(dead_code))]
  pub(crate) fn chunks(&self) -> &[Vec<T>] {
    &self.chunks
  }

  #[cfg_attr(not(feature = "cuda"), allow(dead_code))]
  pub(crate) fn rows_per_chunk(&self) -> usize {
    self.rows
  }

  /// Drop any prefetched chunk and take ownership of the live chunks and
  /// layout metadata so a caller can compact them in place while accounting
  /// for their exact charged bytes against `budget`.
  #[cfg_attr(not(feature = "stark"), allow(dead_code))]
  pub(crate) fn take_chunks_for_compact(
    &mut self,
    budget: &Budget,
  ) -> (Vec<Vec<T>>, usize, usize, u32, usize, u64, usize, usize) {
    self.drop_prefetched(budget);
    let chunks = std::mem::take(&mut self.chunks);
    let len = std::mem::take(&mut self.len);
    (
      chunks,
      self.stride,
      self.rows,
      self.shift,
      self.mask,
      self.magic,
      self.fast_below,
      len,
    )
  }

  /// Bytes of the live rows.
  pub(crate) fn payload_bytes(&self) -> usize {
    self.len * self.stride * size_of::<T>()
  }

  /// Bytes allocated, as charged.
  pub(crate) fn capacity_bytes(&self) -> usize {
    (self.chunks.iter().map(Vec::capacity).sum::<usize>()
      + self.next.as_ref().map_or(0, Pending::capacity))
      * size_of::<T>()
      + self.chunks.capacity() * size_of::<Vec<T>>()
  }
}

/// One chunk of dynamically narrowed query rows for `u64`-packable fields.
#[derive(Clone, Debug)]
pub(crate) enum QueryChunk {
  /// `stride` canonical `u32` words per row (`4 * stride` bytes/row).
  Narrow(Vec<u32>),
  /// `stride` canonical `u64` words per row (`8 * stride` bytes/row).
  Wide(Vec<u64>),
  /// `packed_words` `u32` words per row (mixed low words + wide high words).
  Mixed(Vec<u32>),
}

/// Append-only fixed-stride row storage that starts every chunk as compact
/// `u32` (`4 B/word`) and lazily widens only individual chunks that encounter
/// a canonical word `>= 2^32` into `u64` (`packed_words == 0`) or mixed
/// `u32` high/low words (`packed_words > 0`).
#[derive(Clone, Debug)]
pub(crate) struct DynamicChunks {
  chunks: Vec<QueryChunk>,
  stride: usize,
  packed_words: usize,
  rows: usize,
  shift: u32,
  mask: usize,
  magic: u64,
  fast_below: usize,
  len: usize,
}

impl DynamicChunks {
  /// Create empty dynamic row storage. When `packed_words == 0`, widening
  /// promotes a chunk to `QueryChunk::Wide(Vec<u64>)`; otherwise it promotes
  /// to `QueryChunk::Mixed(Vec<u32>)` with `packed_words` `u32`s per row.
  pub(crate) fn new(
    stride: usize,
    packed_words: usize,
    chunk_bytes: usize,
  ) -> Self {
    let row_bytes = stride * size_of::<u32>();
    let rows = if stride == 0 {
      usize::MAX
    } else {
      let bytes = 1 << chunk_bytes.max(1).ilog2();
      (bytes / row_bytes).max(1)
    };
    let (shift, mask) = if rows.is_power_of_two() {
      (rows.trailing_zeros(), rows - 1)
    } else {
      (u32::MAX, 0)
    };
    let (magic, fast_below) =
      if shift == u32::MAX && (2..1 << 32).contains(&rows) {
        (u64::MAX / rows as u64 + 1, 1 << 32)
      } else {
        (0, 0)
      };
    Self {
      chunks: vec![],
      stride,
      packed_words,
      rows,
      shift,
      mask,
      magic,
      fast_below,
      len: 0,
    }
  }

  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)]
  pub(crate) fn locate(&self, row: usize) -> (usize, usize) {
    if self.shift != u32::MAX {
      return (row >> self.shift, row & self.mask);
    }
    let chunk = if row < self.fast_below {
      ((u128::from(self.magic) * row as u128) >> 64) as usize
    } else {
      row / self.rows
    };
    (chunk, row - chunk * self.rows)
  }

  #[cfg_attr(not(feature = "cuda"), allow(dead_code))]
  #[inline(always)]
  pub(crate) fn chunks(&self) -> &[QueryChunk] {
    &self.chunks
  }

  #[cfg_attr(not(feature = "cuda"), allow(dead_code))]
  #[inline(always)]
  pub(crate) fn rows_per_chunk(&self) -> usize {
    self.rows
  }

  #[inline(always)]
  pub(crate) fn row_chunk(&self, row: usize) -> (&QueryChunk, usize) {
    let (chunk, at) = self.locate(row);
    (&self.chunks[chunk], at)
  }

  #[inline(always)]
  pub(crate) fn row_chunk_mut(
    &mut self,
    row: usize,
  ) -> (&mut QueryChunk, usize) {
    let (chunk, at) = self.locate(row);
    (&mut self.chunks[chunk], at)
  }

  /// Lazily widen `self.chunks[chunk_idx]` from `Narrow` to `Wide` (when
  /// `packed_words == 0`) or `Mixed` (when `packed_words > 0`), preserving
  /// its row capacity and charging the new allocation before freeing the old.
  #[cold]
  #[inline(never)]
  pub(crate) fn widen_chunk(
    &mut self,
    chunk_idx: usize,
    budget: &Budget,
  ) -> Result<(), BudgetError> {
    let (cap_rows, live_rows, old_bytes) = match &self.chunks[chunk_idx] {
      QueryChunk::Narrow(v) => {
        if self.stride == 0 {
          return Ok(());
        }
        (
          v.capacity() / self.stride,
          v.len() / self.stride,
          v.capacity().saturating_mul(size_of::<u32>()),
        )
      },
      QueryChunk::Wide(_) | QueryChunk::Mixed(_) => return Ok(()),
    };
    if self.packed_words == 0 {
      let new_cap = cap_rows * self.stride;
      let new_bytes = new_cap.saturating_mul(size_of::<u64>());
      budget.reserve(new_bytes)?;
      let mut wide = Vec::with_capacity(new_cap);
      if let QueryChunk::Narrow(v) = &self.chunks[chunk_idx] {
        for &w in v {
          wide.push(u64::from(w));
        }
      }
      self.chunks[chunk_idx] = QueryChunk::Wide(wide);
      budget.release(old_bytes);
    } else {
      let new_cap = cap_rows * self.packed_words;
      let new_bytes = new_cap.saturating_mul(size_of::<u32>());
      budget.reserve(new_bytes)?;
      let mut mixed = Vec::with_capacity(new_cap);
      let extra_zeros = self.packed_words - self.stride;
      if let QueryChunk::Narrow(v) = &self.chunks[chunk_idx] {
        for r in 0..live_rows {
          let lo = r * self.stride;
          mixed.extend_from_slice(&v[lo..lo + self.stride]);
          mixed.resize(mixed.len() + extra_zeros, 0);
        }
      }
      self.chunks[chunk_idx] = QueryChunk::Mixed(mixed);
      budget.release(old_bytes);
    }
    Ok(())
  }

  /// Ensure room for one more row (widening the target chunk if `wide` is true)
  /// so the immediately following push cannot fail.
  #[inline]
  pub(crate) fn reserve_for_push(
    &mut self,
    wide: bool,
    budget: &Budget,
  ) -> Result<(), BudgetError> {
    let chunk = self.locate(self.len).0;
    if chunk == self.chunks.len() {
      let init_rows =
        if chunk == 0 { FIRST_ROWS.min(self.rows) } else { self.rows };
      budget.vector(&mut self.chunks, 1)?;
      if !wide {
        let cap = init_rows * self.stride;
        budget.reserve(cap.saturating_mul(size_of::<u32>()))?;
        self.chunks.push(QueryChunk::Narrow(Vec::with_capacity(cap)));
      } else if self.packed_words == 0 {
        let cap = init_rows * self.stride;
        budget.reserve(cap.saturating_mul(size_of::<u64>()))?;
        self.chunks.push(QueryChunk::Wide(Vec::with_capacity(cap)));
      } else {
        let cap = init_rows * self.packed_words;
        budget.reserve(cap.saturating_mul(size_of::<u32>()))?;
        self.chunks.push(QueryChunk::Mixed(Vec::with_capacity(cap)));
      }
      return Ok(());
    }
    if wide && matches!(self.chunks[chunk], QueryChunk::Narrow(_)) {
      self.widen_chunk(chunk, budget)?;
    }
    match &mut self.chunks[chunk] {
      QueryChunk::Narrow(v) => {
        if self.stride > 0 && v.len() + self.stride > v.capacity() {
          let rows = (v.capacity() / self.stride * 2).min(self.rows);
          budget.resize(v, rows * self.stride)?;
        }
      },
      QueryChunk::Wide(v) => {
        if self.stride > 0 && v.len() + self.stride > v.capacity() {
          let rows = (v.capacity() / self.stride * 2).min(self.rows);
          budget.resize(v, rows * self.stride)?;
        }
      },
      QueryChunk::Mixed(v) => {
        if self.packed_words > 0 && v.len() + self.packed_words > v.capacity() {
          let rows = (v.capacity() / self.packed_words * 2).min(self.rows);
          budget.resize(v, rows * self.packed_words)?;
        }
      },
    }
    Ok(())
  }

  /// Ensure the chunk holding existing `row` can store values `>= 2^32`.
  #[inline]
  pub(crate) fn ensure_wide_row(
    &mut self,
    row: usize,
    budget: &Budget,
  ) -> Result<(), BudgetError> {
    let chunk = self.locate(row).0;
    if matches!(self.chunks[chunk], QueryChunk::Narrow(_)) {
      self.widen_chunk(chunk, budget)?;
    }
    Ok(())
  }

  /// Append a zero-initialized row into room made by [`Self::reserve_for_push`]
  /// and return the owning chunk and row index within it.
  #[inline(always)]
  pub(crate) fn push_zero_row(&mut self) -> (&mut QueryChunk, usize) {
    let (chunk, at) = self.locate(self.len);
    self.len += 1;
    let c = &mut self.chunks[chunk];
    match c {
      QueryChunk::Narrow(v) => v.resize(v.len() + self.stride, 0),
      QueryChunk::Wide(v) => v.resize(v.len() + self.stride, 0),
      QueryChunk::Mixed(v) => v.resize(v.len() + self.packed_words, 0),
    }
    (c, at)
  }

  /// Drop the last row, keeping its chunk storage.
  #[inline]
  pub(crate) fn pop(&mut self) {
    debug_assert!(self.len > 0);
    self.len -= 1;
    let chunk = self.locate(self.len).0;
    match &mut self.chunks[chunk] {
      QueryChunk::Narrow(v) => v.truncate(v.len() - self.stride),
      QueryChunk::Wide(v) => v.truncate(v.len() - self.stride),
      QueryChunk::Mixed(v) => v.truncate(v.len() - self.packed_words),
    }
  }

  /// Free every chunk and release exact charged bytes back to `budget`.
  pub(crate) fn clear_and_release(&mut self, budget: &Budget) {
    let bytes = self.capacity_bytes();
    self.chunks = Vec::new();
    self.len = 0;
    budget.release(bytes);
  }

  pub(crate) fn payload_bytes(&self) -> usize {
    self
      .chunks
      .iter()
      .map(|c| match c {
        QueryChunk::Narrow(v) | QueryChunk::Mixed(v) => {
          v.len() * size_of::<u32>()
        },
        QueryChunk::Wide(v) => v.len() * size_of::<u64>(),
      })
      .sum()
  }

  pub(crate) fn capacity_bytes(&self) -> usize {
    self
      .chunks
      .iter()
      .map(|c| match c {
        QueryChunk::Narrow(v) | QueryChunk::Mixed(v) => {
          v.capacity() * size_of::<u32>()
        },
        QueryChunk::Wide(v) => v.capacity() * size_of::<u64>(),
      })
      .sum::<usize>()
      + self.chunks.capacity() * size_of::<QueryChunk>()
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::budget::RecordPool;

  #[test]
  fn rows_stay_in_place_and_capacity_is_charged() {
    let pool = RecordPool::new(1 << 24, 8);
    let reservation = pool.try_admit().unwrap().unwrap();
    let budget = Budget(Some(reservation.clone()));
    let mut rows = Chunks::<u64>::new(3, 256);
    let mut empty = Chunks::<u64>::new(0, 256);
    for i in 0..1000u64 {
      rows.reserve(&budget).unwrap();
      rows.push(&[i, i + 1, i + 2]);
      empty.reserve(&budget).unwrap();
      empty.push(&[]);
    }
    assert_eq!(rows.len(), 1000);
    assert_eq!(empty.len(), 1000);
    for i in 0..1000 {
      assert_eq!(rows.row(i), [i as u64, i as u64 + 1, i as u64 + 2]);
      assert!(empty.row(i).is_empty());
    }
    rows.row_mut(7)[1] = 0;
    assert_eq!(rows.row(7), [7, 0, 9]);
    // 10 rows of 24 bytes fit a 256-byte chunk.
    assert_eq!(rows.rows_per_chunk(), 10);
    assert_eq!(rows.payload_bytes(), 24_000);
    assert!(rows.capacity_bytes() - rows.payload_bytes() < 10 * 24 + 128 * 24);
    assert_eq!(
      reservation.bytes(),
      rows.capacity_bytes() + empty.capacity_bytes()
    );
  }

  #[test]
  fn rows_locate_by_division() {
    for row_bytes in
      [1, 8, 16, 24, 72, 88, 4096, 1 << 19, 1 << 20, (1 << 19) + 8]
    {
      let rows = Chunks::<u8>::new(row_bytes, 1 << 19);
      assert_eq!(rows.rows_per_chunk(), ((1 << 19) / row_bytes).max(1));
      let n = rows.rows_per_chunk();
      for k in [0, 1, 2, 1000, (1 << 32) / n - 1, (1 << 32) / n, 1 << 40] {
        for row in [k * n, k * n + n / 2, (k + 1) * n - 1] {
          assert_eq!(rows.locate(row), (row / n, row % n), "{row_bytes} {row}");
        }
      }
    }
    // The largest power of two not above `chunk_bytes` bounds a chunk.
    assert_eq!(Chunks::<u32>::new(3, 300).rows_per_chunk(), 21);
  }

  #[test]
  fn prefetched_chunks_are_charged_and_used_in_order() {
    let pool = RecordPool::new(1 << 26, 8);
    let reservation = pool.try_admit().unwrap().unwrap();
    let budget = Budget(Some(reservation.clone()));
    let mut rows = Chunks::<u64>::new(2, PREFETCH_BYTES);
    let per_chunk = rows.rows_per_chunk() as u64;
    for i in 0..per_chunk * 9 + 3 {
      rows.reserve(&budget).unwrap();
      rows.push(&[i, !i]);
      assert_eq!(reservation.bytes(), rows.capacity_bytes());
      if i % per_chunk == per_chunk / 2 {
        std::thread::sleep(std::time::Duration::from_millis(1));
      }
    }
    for i in 0..per_chunk * 9 + 3 {
      assert_eq!(rows.row(usize::try_from(i).unwrap()), [i, !i]);
    }
    let copy = rows.clone();
    assert_eq!(copy.len(), rows.len());
    drop(rows);
    assert_eq!(copy.row(5), [5, !5]);
  }

  #[test]
  fn dynamic_chunks_stay_narrow_and_widen_per_chunk_with_exact_charges() {
    let pool = RecordPool::new(1 << 24, 8);
    let reservation = pool.try_admit().unwrap().unwrap();
    let budget = Budget(Some(reservation.clone()));
    // 256-byte chunk at stride=4 u32s -> 16 rows/chunk.
    let mut wide = DynamicChunks::new(4, 0, 256);
    for i in 0..32u32 {
      wide.reserve_for_push(false, &budget).unwrap();
      let (chunk, at) = wide.push_zero_row();
      match chunk {
        QueryChunk::Narrow(v) => {
          let s = at * 4;
          v[s..s + 4].copy_from_slice(&[i, i + 1, i + 2, i + 3]);
        },
        _ => panic!("expected narrow chunk"),
      }
      assert_eq!(reservation.bytes(), wide.capacity_bytes());
    }
    assert_eq!(wide.chunks().len(), 2);
    // Widening row 20 (in chunk 1) promotes chunk 1 to Wide while chunk 0 stays Narrow.
    wide.ensure_wide_row(20, &budget).unwrap();
    assert!(matches!(wide.chunks()[0], QueryChunk::Narrow(_)));
    assert!(matches!(wide.chunks()[1], QueryChunk::Wide(_)));
    assert_eq!(reservation.bytes(), wide.capacity_bytes());
    if let (QueryChunk::Wide(v), at) = wide.row_chunk(20) {
      assert_eq!(&v[at * 4..at * 4 + 4], &[20, 21, 22, 23]);
    } else {
      panic!("expected wide chunk 1");
    }
    wide.clear_and_release(&budget);
    assert_eq!(reservation.bytes(), 0);
  }
}

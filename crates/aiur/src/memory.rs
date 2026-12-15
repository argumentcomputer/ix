//! Width-local, interned ROM. The record has stable indices for accounting;
//! pointers are indices within a width bucket. A representative store type is
//! retained only for host diagnostics, never for interning or circuit lookups.
use crate::bytecode::Type;
use crate::chunks::Chunks;
use crate::field::Word;
use crate::index::{Probe, RowIndex, tag};
use serde::{Serialize, Serializer};
use std::hash::{Hash, Hasher};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, Serialize)]
pub struct CellRef<'a, F = u64> {
  pub r#type: &'a Type,
  pub value: &'a [F],
}

#[derive(Clone, Copy, Debug, Serialize)]
pub struct MemoryEntryRef<'a, F = u64> {
  pub address: usize,
  pub cell: CellRef<'a, F>,
  pub multiplicity: u64,
}

/// A cell's place in its width's bucket and its representative type.
#[derive(Clone, Copy, Debug)]
struct Slot {
  address: u32,
  type_id: u32,
}

/// Maximum tag value tracked by per-bucket monotonic word-bound fast paths
/// (`tag_max[tag][col]`).
const ROM_TAG_TRACK_LIMIT: usize = 16;
/// Maximum ROM cell width tracked by `tag_max`.
const ROM_MAX_TRACKED_WIDTH: usize = 8;
/// Inline prefetch-batched deferred `RowIndex` insert buffer capacity.
const ROM_PENDING_CAP: usize = 16;
/// Direct-mapped L1 hit cache size (`1024 * 8 B = 8 KiB`) lazily allocated for
/// large ROM width buckets once they exceed [`ROM_HOT_CACHE_MIN_CELLS`].
const ROM_HOT_CACHE_LEN: usize = 1024;
const ROM_HOT_CACHE_MASK: usize = ROM_HOT_CACHE_LEN - 1;
const ROM_HOT_CACHE_MIN_CELLS: usize = 8192;

/// The cells of one width, in address order: their words, and for each its
/// record index and its load and store count ([`INDEX`], [`COUNT`]), plus its
/// width-local hash index. A cell is reached by its address alone, so a load
/// or a repeated store touches its words and its count independently, never
/// through its [`Slot`].
#[derive(Clone, Debug)]
struct Bucket<F> {
  words: Chunks<F>,
  cells: Chunks<u32>,
  // Width-local cell addresses, tagged with their hashes, with no second
  // payload copy. Retained after execution so trace population can resolve
  // stores directly without cross-width hash collisions.
  index: RowIndex,
  index_bytes: usize,
  // Per-tag monotonic upper bounds on canonical cell words (`words[1..N]` for
  // `words[0] == t < ROM_TAG_TRACK_LIMIT`). When `tag_bounds_valid` is true,
  // every cell in `index ∪ pending_inserts` with `words[0] == t` has
  // `words[i] <= tag_max[t][i]`, so any store with `words[i] > tag_max[t][i]`
  // is guaranteed absent without probing `index`.
  tag_bounds_valid: bool,
  tag_seen_mask: u16,
  tag_max: [[u64; ROM_MAX_TRACKED_WIDTH]; ROM_TAG_TRACK_LIMIT],
  // Inline prefetch-batched deferred `(tag, address)` inserts for
  // guaranteed-new cells (`index.len() + pending_len <= index.grow_at()`).
  pending_inserts: [(u32, u32); ROM_PENDING_CAP],
  pending_len: u8,
  // Optional 8 KiB direct-mapped `(tag, address + 1)` front cache for temporal
  // repeat hits on large buckets.
  hot_cache: Vec<(u32, u32)>,
}

impl<F: Copy> Bucket<F> {
  #[inline(always)]
  fn flush_pending(&mut self) {
    let n = self.pending_len as usize;
    if n == 0 {
      return;
    }
    debug_assert!(self.index.len() + n <= self.index.grow_at());
    for i in 0..n {
      let (tg, addr) = self.pending_inserts[i];
      self.index.insert(tg, addr);
    }
    self.pending_len = 0;
  }

  #[inline(always)]
  fn record_hot(&mut self, tg: u32, address_u32: u32) {
    if !self.hot_cache.is_empty() {
      self.hot_cache[(tg as usize) & ROM_HOT_CACHE_MASK] =
        (tg, address_u32 + 1);
    }
  }

  #[inline]
  fn maybe_init_hot_cache(&mut self, budget: &crate::budget::Budget) {
    if self.hot_cache.is_empty()
      && self.words.len() >= ROM_HOT_CACHE_MIN_CELLS
      && budget.vector(&mut self.hot_cache, ROM_HOT_CACHE_LEN).is_ok()
    {
      self.hot_cache.resize(ROM_HOT_CACHE_LEN, (0, 0));
    }
  }
}

const INDEX: usize = 0;
const COUNT: usize = 1;

/// A cell by its width bucket and its address there.
#[cfg(any(test, feature = "native"))]
#[derive(Clone, Copy, Debug)]
pub(crate) struct CellAt {
  bucket: usize,
  pub(crate) address: usize,
}

/// Bytes of one storage chunk.
const CHUNK_BYTES: usize = 1 << 19;

/// Direct width-to-bucket table size for O(1) width resolution.
const SMALL_WIDTH_TABLE: usize = 64;
const NO_BUCKET: u16 = u16::MAX;

/// Immutable type-to-bucket layout shared across all executions of a checked
/// program so [`Memory::from_layout`] avoids cloning [`Type`] trees and
/// re-sorting widths per invocation.
#[derive(Debug)]
pub(crate) struct MemoryLayout {
  types: Vec<(Type, usize)>,
  widths: Vec<usize>,
  type_buckets: Vec<usize>,
  small_widths: [u16; SMALL_WIDTH_TABLE],
}

impl MemoryLayout {
  pub(crate) fn new(types: impl Iterator<Item = (Type, usize)>) -> Self {
    let types: Vec<_> = types.collect();
    let mut widths: Vec<_> = types.iter().map(|(_, width)| *width).collect();
    widths.sort_unstable();
    widths.dedup();
    let type_buckets =
      types.iter().map(|(_, w)| widths.binary_search(w).unwrap()).collect();
    let mut small_widths = [NO_BUCKET; SMALL_WIDTH_TABLE];
    for (bucket_id, &w) in widths.iter().enumerate() {
      if w < SMALL_WIDTH_TABLE
        && let Ok(id) = u16::try_from(bucket_id)
        && id != NO_BUCKET
      {
        small_widths[w] = id;
      }
    }
    Self { types, widths, type_buckets, small_widths }
  }

  #[inline(always)]
  fn bucket_for_width(&self, width: usize) -> Option<usize> {
    if width < SMALL_WIDTH_TABLE {
      let id = self.small_widths[width];
      if id != NO_BUCKET {
        return Some(usize::from(id));
      }
      if self.widths.len() < usize::from(NO_BUCKET) {
        return None;
      }
    }
    self.widths.binary_search(&width).ok()
  }
}

/// Errors from [`Memory::load_and_bump`].
#[derive(Debug)]
pub(crate) enum LoadError {
  Dangling,
  MultiplicityOverflow,
}

/// Errors from [`Memory::intern_and_bump`].
#[derive(Debug)]
pub(crate) enum InternBumpError {
  Storage(crate::budget::StorageError),
  MultiplicityOverflow,
}

#[derive(Clone, Debug)]
pub struct Memory<F = u64> {
  layout: Arc<MemoryLayout>,
  slots: Chunks<Slot>,
  buckets: Vec<Bucket<F>>,
  /// When `false` (demand-only pass), `slots` and per-cell `cells` metadata
  /// are omitted to halve ROM RSS and keep loads read-only.
  track_meta: bool,
  // Release the charge after the payload and indexes have been freed.
  pub(crate) budget: crate::budget::Budget,
}

/// The cells of one width, by width-local address.
#[derive(Clone, Copy)]
pub(crate) struct WidthCells<'a, F> {
  memory: &'a Memory<F>,
  bucket: Option<&'a Bucket<F>>,
}

impl<'a, F: Copy + Eq + Hash + Send + Sync> WidthCells<'a, F> {
  #[cfg(feature = "stark")]
  pub(crate) fn len(&self) -> usize {
    self.bucket.map_or(0, |bucket| bucket.words.len())
  }

  #[inline]
  pub(crate) fn get(&self, address: usize) -> Option<MemoryEntryRef<'a, F>> {
    let bucket = self.bucket?;
    if address >= bucket.cells.len() {
      return None;
    }
    self.memory.get(bucket.cells.row(address)[INDEX] as usize)
  }
}

impl<F: Copy + Eq + Hash + Send + Sync> Memory<F> {
  pub(crate) fn from_layout(layout: Arc<MemoryLayout>) -> Self {
    Self::from_layout_inner(layout, true)
  }

  /// Demand-only ROM that retains exact width-local content-addressed interning
  /// and `cell_words` lookup while omitting per-cell `slots` and multiplicity
  /// counts.
  pub(crate) fn from_layout_demand(layout: Arc<MemoryLayout>) -> Self {
    Self::from_layout_inner(layout, false)
  }

  fn from_layout_inner(layout: Arc<MemoryLayout>, track_meta: bool) -> Self {
    let buckets = layout
      .widths
      .iter()
      .map(|&width| Bucket {
        words: Chunks::new(width, CHUNK_BYTES),
        cells: Chunks::new(2, CHUNK_BYTES),
        index: RowIndex::default(),
        index_bytes: 0,
        tag_bounds_valid: true,
        tag_seen_mask: 0,
        tag_max: [[0u64; ROM_MAX_TRACKED_WIDTH]; ROM_TAG_TRACK_LIMIT],
        pending_inserts: [(0u32, 0u32); ROM_PENDING_CAP],
        pending_len: 0,
        hot_cache: Vec::new(),
      })
      .collect();
    Self {
      budget: Default::default(),
      layout,
      slots: Chunks::new(1, CHUNK_BYTES),
      buckets,
      track_meta,
    }
  }

  #[cfg(test)]
  pub(crate) fn new(types: impl Iterator<Item = (Type, usize)>) -> Self {
    Self::from_layout(Arc::new(MemoryLayout::new(types)))
  }

  pub fn len(&self) -> usize {
    self.slots.len()
  }
  pub fn is_empty(&self) -> bool {
    self.slots.len() == 0
  }

  pub(crate) fn bucket_count(&self) -> usize {
    self.buckets.len()
  }

  /// Free the chunks prefetched for cells that never came and materialize any
  /// deferred prefetch-batched `RowIndex` inserts.
  pub(crate) fn drop_prefetched(&mut self) {
    self.slots.drop_prefetched(&self.budget);
    for bucket in &mut self.buckets {
      bucket.flush_pending();
      bucket.words.drop_prefetched(&self.budget);
      bucket.cells.drop_prefetched(&self.budget);
    }
  }

  /// Drop every bucket's content-addressed lookup index while keeping cell
  /// words and multiplicities readable by address for ROM trace generation.
  #[cfg(feature = "stark")]
  pub(crate) fn drop_indexes(&mut self) {
    for bucket in &mut self.buckets {
      bucket.pending_len = 0;
      let index_bytes = std::mem::take(&mut bucket.index_bytes);
      bucket.index = RowIndex::default();
      self.budget.release(index_bytes);
      let hot_bytes =
        bucket.hot_cache.capacity().saturating_mul(size_of::<(u32, u32)>());
      bucket.hot_cache = Vec::new();
      self.budget.release(hot_bytes);
    }
  }

  /// Free the storage of one width bucket after its ROM trace has been filled.
  #[cfg(feature = "stark")]
  pub(crate) fn clear_width(&mut self, width: usize) {
    let Some(idx) = self.layout.bucket_for_width(width) else {
      return;
    };
    let bucket = &mut self.buckets[idx];
    bucket.pending_len = 0;
    bucket.words.clear_and_release(&self.budget);
    bucket.cells.clear_and_release(&self.budget);
    let index_bytes = std::mem::take(&mut bucket.index_bytes);
    bucket.index = RowIndex::default();
    self.budget.release(index_bytes);
    let hot_bytes =
      bucket.hot_cache.capacity().saturating_mul(size_of::<(u32, u32)>());
    bucket.hot_cache = Vec::new();
    self.budget.release(hot_bytes);
  }

  /// Distinct interned cells per payload width, including empty width buckets.
  pub fn width_counts(
    &self,
  ) -> impl ExactSizeIterator<Item = (usize, usize)> + '_ {
    self
      .layout
      .widths
      .iter()
      .copied()
      .zip(self.buckets.iter().map(|bucket| bucket.words.len()))
  }

  pub(crate) fn storage_usage(&self) -> (usize, usize, usize) {
    let payload =
      self.buckets.iter().map(|b| b.words.payload_bytes()).sum::<usize>();
    let vectors = self.slots.capacity_bytes()
      + self
        .buckets
        .iter()
        .map(|b| {
          b.words.capacity_bytes()
            + b.cells.capacity_bytes()
            + b.hot_cache.capacity() * size_of::<(u32, u32)>()
        })
        .sum::<usize>()
      + self.buckets.capacity() * size_of::<Bucket<F>>();
    let index =
      self.buckets.iter().map(|b| b.index.allocated_bytes()).sum::<usize>();
    (payload, vectors, index)
  }

  #[inline]
  pub fn get(&self, index: usize) -> Option<MemoryEntryRef<'_, F>> {
    if index >= self.slots.len() {
      return None;
    }
    let slot = *self.slots.at(index);
    let type_id = slot.type_id as usize;
    let address = slot.address as usize;
    let bucket = &self.buckets[self.layout.type_buckets[type_id]];
    Some(MemoryEntryRef {
      address,
      cell: CellRef {
        r#type: &self.layout.types[type_id].0,
        value: bucket.words.row(address),
      },
      multiplicity: u64::from(bucket.cells.row(address)[COUNT]),
    })
  }

  pub fn iter(&self) -> impl ExactSizeIterator<Item = MemoryEntryRef<'_, F>> {
    (0..self.len()).map(|i| self.get(i).unwrap())
  }

  #[cfg(feature = "parallel")]
  pub(crate) fn par_iter(
    &self,
  ) -> impl rayon::iter::IndexedParallelIterator<Item = MemoryEntryRef<'_, F>>
  {
    use rayon::prelude::*;
    (0..self.len()).into_par_iter().map(|i| self.get(i).unwrap())
  }

  /// The cell at `address` among those of `type_id`'s width.
  #[cfg(feature = "native")]
  #[inline(always)]
  pub(crate) fn cell(&self, type_id: usize, address: usize) -> Option<CellAt> {
    let bucket = self.layout.type_buckets[type_id];
    let len = if self.track_meta {
      self.buckets[bucket].cells.len()
    } else {
      self.buckets[bucket].words.len()
    };
    (address < len).then_some(CellAt { bucket, address })
  }

  /// Increment the cell's multiplicity and return its words in one bucket lookup.
  #[inline(always)]
  pub(crate) fn load_and_bump(
    &mut self,
    type_id: usize,
    address: usize,
  ) -> Result<&[F], LoadError> {
    debug_assert!(self.track_meta);
    let bucket = &mut self.buckets[self.layout.type_buckets[type_id]];
    if address >= bucket.cells.len() {
      return Err(LoadError::Dangling);
    }
    let count = &mut bucket.cells.row_mut(address)[COUNT];
    *count = count.checked_add(1).ok_or(LoadError::MultiplicityOverflow)?;
    Ok(bucket.words.row(address))
  }

  /// Read a cell's words without mutating multiplicities (demand-only pass).
  #[inline(always)]
  pub(crate) fn load_demand(
    &self,
    type_id: usize,
    address: usize,
  ) -> Result<&[F], LoadError> {
    let bucket = &self.buckets[self.layout.type_buckets[type_id]];
    if address >= bucket.words.len() {
      return Err(LoadError::Dangling);
    }
    Ok(bucket.words.row(address))
  }

  /// A cell's words.
  #[cfg(test)]
  #[inline(always)]
  pub(crate) fn words(&self, cell: CellAt) -> &[F] {
    self.buckets[cell.bucket].words.row(cell.address)
  }

  /// A cell's count of loads and stores. Callers fail loudly rather than
  /// wrap at `u32::MAX`.
  #[cfg(test)]
  #[inline(always)]
  pub(crate) fn count_mut(&mut self, cell: CellAt) -> &mut u32 {
    &mut self.buckets[cell.bucket].cells.row_mut(cell.address)[COUNT]
  }

  /// The cell stored at width-local `address` in the `width`-word ROM bucket,
  /// without mutating multiplicities.
  #[inline]
  pub fn cell_words(&self, width: usize, address: usize) -> Option<&[F]> {
    self.words_by_width(width, address)
  }

  /// The cells of `width`, consecutive from address zero. The caller may
  /// have an unused circuit width absent from this execution's type layouts.
  pub(crate) fn width_cells(&self, width: usize) -> WidthCells<'_, F> {
    WidthCells {
      memory: self,
      bucket: self.layout.bucket_for_width(width).map(|i| &self.buckets[i]),
    }
  }

  /// Width-bucket index for `width`, if the program uses cells of `width`.
  #[inline(always)]
  pub(crate) fn bucket_for_width(&self, width: usize) -> Option<usize> {
    self.layout.bucket_for_width(width)
  }

  /// Number of cells stored in resolved `bucket`.
  #[inline(always)]
  pub(crate) fn bucket_len(&self, bucket: usize) -> usize {
    self.buckets[bucket].words.len()
  }

  /// Directly fetch the payload words at `address` in resolved `bucket`.
  #[inline(always)]
  pub(crate) fn bucket_words(
    &self,
    bucket: usize,
    address: usize,
  ) -> Option<&[F]> {
    let b = &self.buckets[bucket];
    (address < b.words.len()).then(|| b.words.row(address))
  }

  /// Directly fetch the payload words at `address` in `width`'s bucket without
  /// traversing [`Slot`] or nominal type metadata.
  #[inline(always)]
  pub(crate) fn words_by_width(
    &self,
    width: usize,
    address: usize,
  ) -> Option<&[F]> {
    let bucket = &self.buckets[self.layout.bucket_for_width(width)?];
    (address < bucket.words.len()).then(|| bucket.words.row(address))
  }

  pub fn get_by_width(
    &self,
    width: usize,
    address: usize,
  ) -> Option<MemoryEntryRef<'_, F>> {
    self.width_cells(width).get(address)
  }

  /// Whether the cell at `address` of `bucket` holds `words`.
  #[cfg(test)]
  #[inline(always)]
  fn matches(&self, bucket: usize, address: usize, words: &[F]) -> bool {
    let bucket = &self.buckets[bucket];
    address < bucket.cells.len() && bucket.words.row(address) == words
  }

  #[inline(always)]
  fn hash(words: &[F]) -> u64 {
    let mut hasher = rustc_hash::FxHasher::default();
    match words {
      [w0] => {
        w0.hash(&mut hasher);
      },
      [w0, w1] => {
        w0.hash(&mut hasher);
        w1.hash(&mut hasher);
      },
      [w0, w1, w2] => {
        w0.hash(&mut hasher);
        w1.hash(&mut hasher);
        w2.hash(&mut hasher);
      },
      [w0, w1, w2, w3] => {
        w0.hash(&mut hasher);
        w1.hash(&mut hasher);
        w2.hash(&mut hasher);
        w3.hash(&mut hasher);
      },
      _ => {
        for word in words {
          word.hash(&mut hasher);
        }
      },
    }
    hasher.finish()
  }

  // Keep this in the store/population hot loops, as QueryTable::lookup does.
  // Otherwise returning the hash plus an optional index spills to the stack.
  #[inline(always)]
  fn lookup(&self, bucket_id: usize, words: &[F]) -> (u64, Option<usize>) {
    let hash = Self::hash(words);
    let tg = tag(hash);
    let bucket = &self.buckets[bucket_id];
    let address = bucket
      .index
      .find(tg, |address| bucket.words.row(address as usize) == words);
    if let Some(addr) = address {
      return (hash, Some(addr as usize));
    }
    let pending = bucket.pending_len as usize;
    if pending != 0 {
      for &(ptg, paddr) in &bucket.pending_inserts[..pending] {
        if ptg == tg && bucket.words.row(paddr as usize) == words {
          return (hash, Some(paddr as usize));
        }
      }
    }
    (hash, None)
  }

  #[inline]
  pub(crate) fn address_of(&self, words: &[F]) -> Option<usize> {
    let bucket = self.layout.bucket_for_width(words.len())?;
    self.lookup(bucket, words).1
  }

  /// Start loading the index bucket [`Self::intern_and_bump`] reads first for
  /// `words`.
  #[cfg(feature = "native")]
  #[inline(always)]
  pub(crate) fn prefetch_intern(&self, words: &[F]) {
    if let Some(bucket_id) = self.layout.bucket_for_width(words.len()) {
      self.buckets[bucket_id].index.prefetch(tag(Self::hash(words)));
    }
  }

  /// Start loading the words and the count of `cell`.
  #[cfg(feature = "native")]
  #[inline(always)]
  pub(crate) fn prefetch_cell(&self, cell: CellAt) {
    let bucket = &self.buckets[cell.bucket];
    crate::index::prefetch(bucket.words.row(cell.address).as_ptr());
    if self.track_meta {
      crate::index::prefetch(bucket.cells.row(cell.address).as_ptr());
    }
  }

  /// The only insertion path: equal encodings share one cell, regardless of
  /// nominal type, and each width's addresses form a consecutive prefix.
  /// Each width bucket owns its own index holding local cell addresses, so a
  /// repeated store reads only that width's index and words.
  #[cfg(test)]
  #[inline]
  pub(crate) fn intern<W: Word>(
    &mut self,
    type_id: usize,
    words: &[F],
    modulus: W,
  ) -> Result<CellAt, crate::budget::StorageError> {
    debug_assert_eq!(words.len(), self.layout.types[type_id].1);
    let bucket_id = self.layout.type_buckets[type_id];
    self.buckets[bucket_id].flush_pending();
    let (hash, found) = self.lookup(bucket_id, words);
    if let Some(address) = found {
      return Ok(CellAt { bucket: bucket_id, address });
    }
    let index = self.slots.len();
    let entry = self.budget.row(
      index,
      size_of_val(words) + size_of::<Slot>() + 2 * size_of::<u32>(),
    )?;
    let bucket = &mut self.buckets[bucket_id];
    let address = bucket.cells.len();
    // Record indices are below `u32::MAX` ([`crate::budget::MAX_ROWS`]),
    // and a width's addresses are at most its record indices.
    if W::from(address as u64) >= modulus {
      return Err("ROM exceeds field capacity".into());
    }
    bucket.words.reserve(&self.budget)?;
    bucket.cells.reserve(&self.budget)?;
    self.slots.reserve(&self.budget)?;
    let replaced =
      self.budget.index(bucket.index.growth(), &mut bucket.index_bytes)?;
    #[allow(clippy::cast_possible_truncation)]
    let address_u32 = address as u32;
    #[allow(clippy::cast_possible_truncation)]
    let type_id_u32 = type_id as u32;
    let tg = tag(hash);
    bucket.tag_bounds_valid = false;
    bucket.index.insert(tg, address_u32);
    bucket.record_hot(tg, address_u32);
    drop(replaced);
    bucket.words.push(words);
    bucket.cells.push(&[entry, 0]);
    self.slots.push(&[Slot { address: address_u32, type_id: type_id_u32 }]);
    Ok(CellAt { bucket: bucket_id, address })
  }

  /// Intern `words` and increment its store/load multiplicity in one pass.
  #[inline(always)]
  pub(crate) fn intern_and_bump<W: Word>(
    &mut self,
    type_id: usize,
    words: &[F],
    modulus: W,
  ) -> Result<u64, InternBumpError> {
    debug_assert!(self.track_meta);
    debug_assert_eq!(words.len(), self.layout.types[type_id].1);
    let bucket_id = self.layout.type_buckets[type_id];
    self.buckets[bucket_id].flush_pending();
    let hash = Self::hash(words);
    let probe = {
      let bucket = &self.buckets[bucket_id];
      bucket.index.find_or_slot(tag(hash), |address| {
        bucket.words.row(address as usize) == words
      })
    };
    match probe {
      Probe::Found(address) => {
        let address = address as usize;
        let count = &mut self.buckets[bucket_id].cells.row_mut(address)[COUNT];
        *count =
          count.checked_add(1).ok_or(InternBumpError::MultiplicityOverflow)?;
        Ok(address as u64)
      },
      Probe::Empty { bucket: idx_bucket, slot } => {
        self.buckets[bucket_id].tag_bounds_valid = false;
        self.intern_and_bump_miss(
          type_id, bucket_id, words, hash, idx_bucket, slot, modulus,
        )
      },
    }
  }

  /// Fixed-width variant of [`Self::intern_and_bump`] for native execution:
  /// uses per-tag monotonic word bounds to prove fresh bottom-up DAG cells
  /// absent without probing `RowIndex` (batching inserts with software
  /// prefetching for 16× MLP), checks a small L1 hit cache on temporal repeats,
  /// and inserts misses directly at `(bucket, slot)` via `find_or_slot`.
  #[cfg(feature = "native")]
  #[inline(always)]
  pub(crate) fn intern_and_bump_fixed<const N: usize, W: Word>(
    &mut self,
    type_id: usize,
    words: &[F; N],
    canon: &[u64; N],
    modulus: W,
  ) -> Result<u64, InternBumpError> {
    debug_assert!(self.track_meta);
    debug_assert_eq!(N, self.layout.types[type_id].1);
    let bucket_id = self.layout.type_buckets[type_id];
    let mut hasher = rustc_hash::FxHasher::default();
    for word in words {
      word.hash(&mut hasher);
    }
    let hash = hasher.finish();
    let tg = tag(hash);

    // 1. Tag-bounded guaranteed-new fast path (proves absence in O(1) L1
    //    without touching `RowIndex`, prefetch-batching up to 16 inserts).
    let track_tag = if N >= 2 && N <= ROM_MAX_TRACKED_WIDTH {
      usize::try_from(canon[0]).ok().filter(|&t| t < ROM_TAG_TRACK_LIMIT)
    } else {
      None
    };
    if let Some(t) = track_tag {
      let bucket = &self.buckets[bucket_id];
      if bucket.tag_bounds_valid {
        let bit = 1u16 << t;
        let guaranteed_new = if (bucket.tag_seen_mask & bit) == 0 {
          true
        } else {
          let maxes = &bucket.tag_max[t];
          (1..N).any(|i| canon[i] > maxes[i])
        };
        if guaranteed_new {
          return self.intern_and_bump_guaranteed_new::<N, W>(
            type_id, bucket_id, t, words, canon, tg, modulus,
          );
        }
      }
    }

    // 2. Direct-mapped L1 temporal hit cache (avoids `RowIndex` DRAM miss on
    //    repeated small/common cells without even flushing `pending_inserts`).
    {
      let bucket = &self.buckets[bucket_id];
      if !bucket.hot_cache.is_empty() {
        let (ctag, caddr) =
          bucket.hot_cache[(tg as usize) & ROM_HOT_CACHE_MASK];
        if caddr != 0 && ctag == tg {
          let addr = (caddr - 1) as usize;
          let stored = bucket.words.row(addr);
          if (0..N).all(|i| stored[i] == words[i]) {
            let count = &mut self.buckets[bucket_id].cells.row_mut(addr)[COUNT];
            *count = count
              .checked_add(1)
              .ok_or(InternBumpError::MultiplicityOverflow)?;
            return Ok(addr as u64);
          }
        }
      }
    }

    // 3. Flush any pending guaranteed-new inserts, then single `find_or_slot`.
    self.buckets[bucket_id].flush_pending();
    let probe = {
      let bucket = &self.buckets[bucket_id];
      bucket.index.find_or_slot(tg, |address| {
        let stored = bucket.words.row(address as usize);
        (0..N).all(|i| stored[i] == words[i])
      })
    };
    match probe {
      Probe::Found(address) => {
        let bucket = &mut self.buckets[bucket_id];
        bucket.record_hot(tg, address);
        let address = address as usize;
        let count = &mut bucket.cells.row_mut(address)[COUNT];
        *count =
          count.checked_add(1).ok_or(InternBumpError::MultiplicityOverflow)?;
        Ok(address as u64)
      },
      Probe::Empty { bucket: idx_bucket, slot } => {
        let addr = self.intern_and_bump_miss(
          type_id, bucket_id, words, hash, idx_bucket, slot, modulus,
        )?;
        let bucket = &mut self.buckets[bucket_id];
        if let Some(t) = track_tag
          && bucket.tag_bounds_valid
        {
          bucket.tag_seen_mask |= 1u16 << t;
          let maxes = &mut bucket.tag_max[t];
          for i in 1..N {
            if canon[i] > maxes[i] {
              maxes[i] = canon[i];
            }
          }
        }
        bucket.maybe_init_hot_cache(&self.budget);
        #[allow(clippy::cast_possible_truncation)]
        bucket.record_hot(tg, addr as u32);
        Ok(addr)
      },
    }
  }

  #[cfg(feature = "native")]
  #[inline(always)]
  #[allow(clippy::too_many_arguments)]
  fn intern_and_bump_guaranteed_new<const N: usize, W: Word>(
    &mut self,
    type_id: usize,
    bucket_id: usize,
    tag_idx: usize,
    words: &[F; N],
    canon: &[u64; N],
    tg: u32,
    modulus: W,
  ) -> Result<u64, InternBumpError> {
    let index = self.slots.len();
    let entry = self
      .budget
      .row(index, size_of_val(words) + size_of::<Slot>() + 2 * size_of::<u32>())
      .map_err(|e| InternBumpError::Storage(e.into()))?;
    let bucket = &mut self.buckets[bucket_id];
    let address = bucket.cells.len();
    if W::from(address as u64) >= modulus {
      return Err(InternBumpError::Storage(
        "ROM exceeds field capacity".into(),
      ));
    }
    let pending = bucket.pending_len as usize;
    if pending == ROM_PENDING_CAP
      || bucket.index.len() + pending >= bucket.index.grow_at()
    {
      bucket.flush_pending();
      if let Some(growth) = bucket.index.growth() {
        let replaced = self
          .budget
          .index(Some(growth), &mut bucket.index_bytes)
          .map_err(|e| InternBumpError::Storage(e.into()))?;
        bucket.index.reserve(bucket.index.len() + 1);
        drop(replaced);
      }
    }
    bucket
      .words
      .reserve(&self.budget)
      .map_err(|e| InternBumpError::Storage(e.into()))?;
    bucket
      .cells
      .reserve(&self.budget)
      .map_err(|e| InternBumpError::Storage(e.into()))?;
    self
      .slots
      .reserve(&self.budget)
      .map_err(|e| InternBumpError::Storage(e.into()))?;
    #[allow(clippy::cast_possible_truncation)]
    let address_u32 = address as u32;
    #[allow(clippy::cast_possible_truncation)]
    let type_id_u32 = type_id as u32;
    bucket.words.push(words);
    bucket.cells.push(&[entry, 1]);
    self.slots.push(&[Slot { address: address_u32, type_id: type_id_u32 }]);
    bucket.tag_seen_mask |= 1u16 << tag_idx;
    let maxes = &mut bucket.tag_max[tag_idx];
    for i in 1..N {
      if canon[i] > maxes[i] {
        maxes[i] = canon[i];
      }
    }
    bucket.index.prefetch(tg);
    let slot_idx = bucket.pending_len as usize;
    bucket.pending_inserts[slot_idx] = (tg, address_u32);
    bucket.pending_len += 1;
    bucket.maybe_init_hot_cache(&self.budget);
    bucket.record_hot(tg, address_u32);
    Ok(address as u64)
  }

  #[inline(always)]
  #[allow(clippy::too_many_arguments)]
  fn intern_and_bump_miss<W: Word>(
    &mut self,
    type_id: usize,
    bucket_id: usize,
    words: &[F],
    hash: u64,
    idx_bucket: usize,
    slot: usize,
    modulus: W,
  ) -> Result<u64, InternBumpError> {
    let index = self.slots.len();
    let entry = self
      .budget
      .row(index, size_of_val(words) + size_of::<Slot>() + 2 * size_of::<u32>())
      .map_err(|e| InternBumpError::Storage(e.into()))?;
    let bucket = &mut self.buckets[bucket_id];
    let address = bucket.cells.len();
    if W::from(address as u64) >= modulus {
      return Err(InternBumpError::Storage(
        "ROM exceeds field capacity".into(),
      ));
    }
    bucket
      .words
      .reserve(&self.budget)
      .map_err(|e| InternBumpError::Storage(e.into()))?;
    bucket
      .cells
      .reserve(&self.budget)
      .map_err(|e| InternBumpError::Storage(e.into()))?;
    self
      .slots
      .reserve(&self.budget)
      .map_err(|e| InternBumpError::Storage(e.into()))?;
    let replaced = self
      .budget
      .index(bucket.index.growth(), &mut bucket.index_bytes)
      .map_err(|e| InternBumpError::Storage(e.into()))?;
    #[allow(clippy::cast_possible_truncation)]
    let address_u32 = address as u32;
    #[allow(clippy::cast_possible_truncation)]
    let type_id_u32 = type_id as u32;
    bucket.index.insert_at(tag(hash), address_u32, idx_bucket, slot);
    drop(replaced);
    bucket.words.push(words);
    bucket.cells.push(&[entry, 1]);
    self.slots.push(&[Slot { address: address_u32, type_id: type_id_u32 }]);
    Ok(address as u64)
  }

  /// Intern `words` into an already-resolved width bucket without allocating
  /// `slots` or per-cell multiplicity counters (demand-only pass), using a
  /// single `find_or_slot` + `insert_at` probe.
  #[inline(always)]
  fn intern_demand_bucket<W: Word>(
    &mut self,
    bucket_id: usize,
    words: &[F],
    modulus: W,
  ) -> Result<u64, InternBumpError> {
    debug_assert!(!self.track_meta);
    self.buckets[bucket_id].flush_pending();
    let hash = Self::hash(words);
    let tg = tag(hash);
    let probe = {
      let bucket = &self.buckets[bucket_id];
      bucket
        .index
        .find_or_slot(tg, |address| bucket.words.row(address as usize) == words)
    };
    match probe {
      Probe::Found(address) => Ok(u64::from(address)),
      Probe::Empty { bucket: idx_bucket, slot } => {
        self.buckets[bucket_id].tag_bounds_valid = false;
        self.intern_demand_miss_at(
          bucket_id, words, hash, idx_bucket, slot, modulus,
        )
      },
    }
  }

  /// Fixed-width demand interning (`store_demand::<N>` and width-3 intercepts):
  /// uses tag-bounded guaranteed-new prefetch batching, L1 hit cache, and
  /// single `find_or_slot` while preserving `tag_bounds_valid`.
  #[inline(always)]
  pub(crate) fn intern_demand_fixed<const N: usize, W: Word>(
    &mut self,
    type_id: usize,
    words: &[F; N],
    canon: &[u64; N],
    modulus: W,
  ) -> Result<u64, InternBumpError> {
    debug_assert!(!self.track_meta);
    debug_assert_eq!(N, self.layout.types[type_id].1);
    let bucket_id = self.layout.type_buckets[type_id];
    let mut hasher = rustc_hash::FxHasher::default();
    for word in words {
      word.hash(&mut hasher);
    }
    let hash = hasher.finish();
    let tg = tag(hash);

    let track_tag = if N >= 2 && N <= ROM_MAX_TRACKED_WIDTH {
      usize::try_from(canon[0]).ok().filter(|&t| t < ROM_TAG_TRACK_LIMIT)
    } else {
      None
    };
    if let Some(t) = track_tag {
      let bucket = &self.buckets[bucket_id];
      if bucket.tag_bounds_valid {
        let bit = 1u16 << t;
        let guaranteed_new = if (bucket.tag_seen_mask & bit) == 0 {
          true
        } else {
          let maxes = &bucket.tag_max[t];
          (1..N).any(|i| canon[i] > maxes[i])
        };
        if guaranteed_new {
          return self.intern_demand_guaranteed_new::<N, W>(
            bucket_id, t, words, canon, tg, modulus,
          );
        }
      }
    }

    {
      let bucket = &self.buckets[bucket_id];
      if !bucket.hot_cache.is_empty() {
        let (ctag, caddr) =
          bucket.hot_cache[(tg as usize) & ROM_HOT_CACHE_MASK];
        if caddr != 0 && ctag == tg {
          let addr = (caddr - 1) as usize;
          let stored = bucket.words.row(addr);
          if (0..N).all(|i| stored[i] == words[i]) {
            return Ok(addr as u64);
          }
        }
      }
    }

    self.buckets[bucket_id].flush_pending();
    let probe = {
      let bucket = &self.buckets[bucket_id];
      bucket.index.find_or_slot(tg, |address| {
        let stored = bucket.words.row(address as usize);
        (0..N).all(|i| stored[i] == words[i])
      })
    };
    match probe {
      Probe::Found(address) => {
        self.buckets[bucket_id].record_hot(tg, address);
        Ok(u64::from(address))
      },
      Probe::Empty { bucket: idx_bucket, slot } => {
        let addr = self.intern_demand_miss_at(
          bucket_id, words, hash, idx_bucket, slot, modulus,
        )?;
        let bucket = &mut self.buckets[bucket_id];
        if let Some(t) = track_tag
          && bucket.tag_bounds_valid
        {
          bucket.tag_seen_mask |= 1u16 << t;
          let maxes = &mut bucket.tag_max[t];
          for i in 1..N {
            if canon[i] > maxes[i] {
              maxes[i] = canon[i];
            }
          }
        }
        bucket.maybe_init_hot_cache(&self.budget);
        #[allow(clippy::cast_possible_truncation)]
        bucket.record_hot(tg, addr as u32);
        Ok(addr)
      },
    }
  }

  #[inline(always)]
  fn intern_demand_guaranteed_new<const N: usize, W: Word>(
    &mut self,
    bucket_id: usize,
    tag_idx: usize,
    words: &[F; N],
    canon: &[u64; N],
    tg: u32,
    modulus: W,
  ) -> Result<u64, InternBumpError> {
    let bucket = &mut self.buckets[bucket_id];
    let address = bucket.words.len();
    let _entry = self
      .budget
      .row(address, size_of_val(words))
      .map_err(|e| InternBumpError::Storage(e.into()))?;
    if W::from(address as u64) >= modulus {
      return Err(InternBumpError::Storage(
        "ROM exceeds field capacity".into(),
      ));
    }
    let pending = bucket.pending_len as usize;
    if pending == ROM_PENDING_CAP
      || bucket.index.len() + pending >= bucket.index.grow_at()
    {
      bucket.flush_pending();
      if let Some(growth) = bucket.index.growth() {
        let replaced = self
          .budget
          .index(Some(growth), &mut bucket.index_bytes)
          .map_err(|e| InternBumpError::Storage(e.into()))?;
        bucket.index.reserve(bucket.index.len() + 1);
        drop(replaced);
      }
    }
    bucket
      .words
      .reserve(&self.budget)
      .map_err(|e| InternBumpError::Storage(e.into()))?;
    #[allow(clippy::cast_possible_truncation)]
    let address_u32 = address as u32;
    bucket.words.push(words);
    bucket.tag_seen_mask |= 1u16 << tag_idx;
    let maxes = &mut bucket.tag_max[tag_idx];
    for i in 1..N {
      if canon[i] > maxes[i] {
        maxes[i] = canon[i];
      }
    }
    bucket.index.prefetch(tg);
    let slot_idx = bucket.pending_len as usize;
    bucket.pending_inserts[slot_idx] = (tg, address_u32);
    bucket.pending_len += 1;
    bucket.maybe_init_hot_cache(&self.budget);
    bucket.record_hot(tg, address_u32);
    Ok(address as u64)
  }

  #[inline]
  fn intern_demand_miss_at<W: Word>(
    &mut self,
    bucket_id: usize,
    words: &[F],
    hash: u64,
    idx_bucket: usize,
    slot: usize,
    modulus: W,
  ) -> Result<u64, InternBumpError> {
    let bucket = &mut self.buckets[bucket_id];
    let address = bucket.words.len();
    let _entry = self
      .budget
      .row(address, size_of_val(words))
      .map_err(|e| InternBumpError::Storage(e.into()))?;
    if W::from(address as u64) >= modulus {
      return Err(InternBumpError::Storage(
        "ROM exceeds field capacity".into(),
      ));
    }
    bucket
      .words
      .reserve(&self.budget)
      .map_err(|e| InternBumpError::Storage(e.into()))?;
    let replaced = self
      .budget
      .index(bucket.index.growth(), &mut bucket.index_bytes)
      .map_err(|e| InternBumpError::Storage(e.into()))?;
    #[allow(clippy::cast_possible_truncation)]
    let address_u32 = address as u32;
    bucket.index.insert_at(tag(hash), address_u32, idx_bucket, slot);
    drop(replaced);
    bucket.words.push(words);
    Ok(address as u64)
  }

  /// Intern `words` in content-addressed width-local storage without
  /// allocating `slots` or per-cell multiplicity counters (demand-only pass).
  #[inline(always)]
  pub(crate) fn intern_demand<W: Word>(
    &mut self,
    type_id: usize,
    words: &[F],
    modulus: W,
  ) -> Result<u64, InternBumpError> {
    debug_assert!(!self.track_meta);
    debug_assert_eq!(words.len(), self.layout.types[type_id].1);
    let bucket_id = self.layout.type_buckets[type_id];
    self.intern_demand_bucket(bucket_id, words, modulus)
  }

  /// Bump-allocate `bytes` onto `tail_ptr` as 3-word `Lists::Node::Cons(b, tail)`
  /// cells in `bucket.words` without touching `bucket.index` (demand-only IO
  /// streams, which are read by value and cached by `(channel, offset, len)`).
  #[inline]
  #[allow(clippy::too_many_arguments)]
  pub(crate) fn alloc_demand_byte_stream<W: Word>(
    &mut self,
    type_id: usize,
    cons_tag: F,
    bytes: &[u8],
    mut cur_ptr: u64,
    from_byte: impl Fn(u8) -> F,
    from_u64: impl Fn(u64) -> F,
    modulus: W,
  ) -> Result<u64, InternBumpError> {
    debug_assert!(!self.track_meta);
    debug_assert_eq!(3, self.layout.types[type_id].1);
    if bytes.is_empty() {
      return Ok(cur_ptr);
    }
    let bucket_id = self.layout.type_buckets[type_id];
    let bucket = &mut self.buckets[bucket_id];
    let cell_bytes = 3 * size_of::<F>();
    let end_addr =
      bucket.words.len().checked_add(bytes.len()).ok_or_else(|| {
        InternBumpError::Storage("ROM exceeds field capacity".into())
      })?;
    if W::from((end_addr - 1) as u64) >= modulus {
      return Err(InternBumpError::Storage(
        "ROM exceeds field capacity".into(),
      ));
    }
    for &b in bytes.iter().rev() {
      let address = bucket.words.len();
      let _entry = self
        .budget
        .row(address, cell_bytes)
        .map_err(|e| InternBumpError::Storage(e.into()))?;
      bucket
        .words
        .reserve(&self.budget)
        .map_err(|e| InternBumpError::Storage(e.into()))?;
      let cell = [cons_tag, from_byte(b), from_u64(cur_ptr)];
      bucket.words.push(&cell);
      cur_ptr = address as u64;
    }
    Ok(cur_ptr)
  }

  /// Prepend `bytes` onto `tail_ptr` as content-addressed 3-word
  /// `Lists::Node::Cons(b, tail)` cells in one resolved-bucket loop.
  #[inline]
  #[allow(clippy::too_many_arguments)]
  pub(crate) fn intern_demand_byte_stream<W: Word>(
    &mut self,
    type_id: usize,
    cons_tag_u64: u64,
    cons_tag: F,
    bytes: &[u8],
    mut cur_ptr: u64,
    from_byte: impl Fn(u8) -> F,
    from_u64: impl Fn(u64) -> F,
    modulus: W,
  ) -> Result<u64, InternBumpError> {
    debug_assert!(!self.track_meta);
    debug_assert_eq!(3, self.layout.types[type_id].1);
    for &b in bytes.iter().rev() {
      let cell = [cons_tag, from_byte(b), from_u64(cur_ptr)];
      let canon = [cons_tag_u64, u64::from(b), cur_ptr];
      cur_ptr = self.intern_demand_fixed(type_id, &cell, &canon, modulus)?;
    }
    Ok(cur_ptr)
  }

  /// Prepend field `elems` onto `tail_ptr` as content-addressed 3-word
  /// `Lists::Node::Cons(e, tail)` cells in one resolved-bucket loop.
  #[inline]
  #[allow(clippy::too_many_arguments)]
  pub(crate) fn intern_demand_elem_stream<W: Word>(
    &mut self,
    type_id: usize,
    cons_tag_u64: u64,
    cons_tag: F,
    elems: &[F],
    mut cur_ptr: u64,
    to_u64: impl Fn(F) -> Option<u64>,
    from_u64: impl Fn(u64) -> F,
    modulus: W,
  ) -> Result<u64, InternBumpError> {
    debug_assert!(!self.track_meta);
    debug_assert_eq!(3, self.layout.types[type_id].1);
    let bucket_id = self.layout.type_buckets[type_id];
    for &e in elems.iter().rev() {
      let cell = [cons_tag, e, from_u64(cur_ptr)];
      if let Some(e_u64) = to_u64(e) {
        let canon = [cons_tag_u64, e_u64, cur_ptr];
        cur_ptr = self.intern_demand_fixed(type_id, &cell, &canon, modulus)?;
      } else {
        cur_ptr = self.intern_demand_bucket(bucket_id, &cell, modulus)?;
      }
    }
    Ok(cur_ptr)
  }

  /// Size each width bucket's index up front, so growing to `counts` does not
  /// rehash.
  pub(crate) fn reserve_bucket_indexes(
    &mut self,
    counts: &[usize],
  ) -> Result<(), crate::budget::BudgetError> {
    for (bucket, &cells) in self.buckets.iter_mut().zip(counts) {
      bucket.flush_pending();
      if cells == 0 {
        continue;
      }
      let replaced = self
        .budget
        .index(bucket.index.reservation(cells), &mut bucket.index_bytes)?;
      bucket.index.reserve(cells);
      drop(replaced);
    }
    Ok(())
  }

  /// The count of the cell with record index `index`.
  #[cfg(test)]
  pub(crate) fn multiplicity_mut(&mut self, index: usize) -> &mut u32 {
    let slot = *self.slots.at(index);
    let cell = CellAt {
      bucket: self.layout.type_buckets[slot.type_id as usize],
      address: slot.address as usize,
    };
    self.count_mut(cell)
  }
}

impl<F: Copy + Eq + Hash + Send + Sync + Serialize> Serialize for Memory<F> {
  fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
    serializer.collect_seq(self.iter())
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::execute::{Cell, MemoryEntry};

  #[test]
  fn retained_index_survives_growth_cloning_and_width_aliases() {
    let mut memory = Memory::new(
      [
        (Type::Field, 1),
        (Type::Tuple { items: vec![Type::Field] }, 1),
        (Type::Tuple { items: vec![Type::Field; 2] }, 2),
        (Type::Tuple { items: vec![] }, 0),
      ]
      .into_iter(),
    );
    for value in 0..1024 {
      memory.intern(2, &[value, 0], 65537u64).unwrap();
      memory.intern(3, &[], 65537u64).unwrap();
      let cell = memory.intern(0, &[1023 - value], 65537u64).unwrap();
      let alias = memory.intern(1, &[1023 - value], 65537u64).unwrap();
      assert_eq!((alias.bucket, alias.address), (cell.bucket, cell.address));
    }
    assert_eq!(memory.len(), 2049);
    let mut copy = memory.clone();
    for value in 1024..4096 {
      copy.intern(0, &[value], 65537u64).unwrap();
    }
    // Independently scan the record: indices refer to cells, not allocations
    // or the other width's local address, even after clone/arena/hash growth.
    for record in [&memory, &copy] {
      for entry in record.iter() {
        assert_eq!(record.address_of(entry.cell.value), Some(entry.address));
      }
      assert_eq!(record.address_of(&[7]), Some(1016));
      assert_eq!(record.address_of(&[7, 0]), Some(7));
      assert_eq!(record.address_of(&[]), Some(0));
      assert_eq!(record.address_of(&[7, 0, 0]), None);
    }
    assert_eq!(memory.address_of(&[1024]), None);
    assert_eq!(copy.address_of(&[1024]), Some(1024));
  }

  #[test]
  fn borrowed_cells_preserve_wire_format_and_zero_width_addresses() {
    let unit = Type::Tuple { items: vec![] };
    let mut memory =
      Memory::new([(Type::Field, 1), (unit.clone(), 0)].into_iter());
    memory.intern(0, &[7], 17u64).unwrap();
    memory.intern(1, &[], 17u64).unwrap();
    *memory.multiplicity_mut(0) = 3;
    *memory.multiplicity_mut(1) = 1;
    assert!(memory.get(2).is_none());
    assert!(memory.matches(0, 0, &[]));
    assert!(!memory.matches(0, 1, &[]));
    assert_eq!(memory.get_by_width(1, 0).unwrap().cell.value, &[7]);
    assert!(memory.get_by_width(0, 0).unwrap().cell.value.is_empty());
    let expected = vec![
      MemoryEntry {
        address: 0,
        cell: Cell { r#type: Type::Field, value: vec![7] },
        multiplicity: 3,
      },
      MemoryEntry {
        address: 0,
        cell: Cell { r#type: unit, value: vec![] },
        multiplicity: 1,
      },
    ];
    assert_eq!(
      serde_json::to_value(&memory).unwrap(),
      serde_json::to_value(expected).unwrap()
    );
    let mut copy = memory.clone();
    *copy.multiplicity_mut(0) = 8;
    assert_eq!(memory.get(0).unwrap().multiplicity, 3);
  }

  #[test]
  fn wide_modulus_and_payloads_preserve_addresses_and_identity() {
    use crate::FieldWord;

    let modulus = FieldWord::from_limbs_le([0, 2, 0, 0]);
    let low = FieldWord::from(7);
    let high = FieldWord::from_limbs_le([7, 1, 0, 0]);
    let mut memory = Memory::new([(Type::Field, 1)].into_iter());
    let low_cell = memory.intern(0, &[low], modulus).unwrap();
    let high_cell = memory.intern(0, &[high], modulus).unwrap();
    assert_ne!(low_cell.address, high_cell.address);
    let again = memory.intern(0, &[high], modulus).unwrap();
    assert_eq!(
      (again.bucket, again.address),
      (high_cell.bucket, high_cell.address)
    );
    assert_eq!(memory.address_of(&[low]), Some(0));
    assert_eq!(memory.address_of(&[high]), Some(1));
    assert_eq!(memory.words(high_cell), &[high]);

    let mut limited = Memory::new([(Type::Field, 1)].into_iter());
    for value in 0..2 {
      limited.intern(0, &[value], FieldWord::from(2)).unwrap();
    }
    assert!(limited.intern(0, &[2], FieldWord::from(2)).is_err());
    assert_eq!(limited.len(), 2);
    assert_eq!(limited.intern(0, &[1], FieldWord::from(2)).unwrap().address, 1);
  }

  #[test]
  fn per_width_indexes_and_direct_words_work_for_small_and_large_widths() {
    let wide = Type::Tuple { items: vec![Type::Field; 70] };
    let mut memory = Memory::new(
      [
        (Type::Field, 1),
        (Type::Tuple { items: vec![Type::Field; 2] }, 2),
        (wide, 70),
      ]
      .into_iter(),
    );
    memory.reserve_bucket_indexes(&[4, 4, 2]).unwrap();
    let a0 = memory.intern_and_bump(0, &[42], 65537u64).unwrap();
    let a1 = memory.intern_and_bump(0, &[42], 65537u64).unwrap();
    assert_eq!((a0, a1), (0, 0));
    assert_eq!(memory.words_by_width(1, 0), Some(&[42][..]));
    assert_eq!(memory.words_by_width(1, 1), None);
    assert_eq!(memory.words_by_width(3, 0), None);
    let loaded = memory.load_and_bump(0, 0).unwrap().to_vec();
    assert_eq!(loaded, vec![42]);
    assert_eq!(memory.get(0).unwrap().multiplicity, 3);

    let big: Vec<u64> = (0..70).collect();
    let w0 = memory.intern_and_bump(2, &big, 65537u64).unwrap();
    assert_eq!(w0, 0);
    assert_eq!(memory.address_of(&big), Some(0));
    assert_eq!(memory.words_by_width(70, 0), Some(big.as_slice()));
    assert_eq!(memory.words_by_width(71, 0), None);
    assert_eq!(memory.load_and_bump(2, 0).unwrap(), big.as_slice());
    assert!(memory.load_and_bump(2, 1).is_err());
  }

  #[test]
  fn demand_memory_interns_and_reads_without_slots_or_cell_counts() {
    let layout = Arc::new(MemoryLayout::new(
      [
        (Type::Field, 1),
        (Type::Tuple { items: vec![Type::Field; 3] }, 3),
        (Type::Tuple { items: vec![] }, 0),
      ]
      .into_iter(),
    ));
    let mut mem = Memory::<u64>::from_layout_demand(layout);
    let a0 = mem.intern_demand(0, &[42], 65537u64).unwrap();
    let a1 = mem.intern_demand(0, &[42], 65537u64).unwrap();
    let a2 = mem.intern_demand(0, &[99], 65537u64).unwrap();
    assert_eq!((a0, a1, a2), (0, 0, 1));
    let b0 = mem.intern_demand(1, &[1, 2, 3], 65537u64).unwrap();
    let z0 = mem.intern_demand(2, &[], 65537u64).unwrap();
    assert_eq!((b0, z0), (0, 0));
    assert_eq!(mem.load_demand(0, 0).unwrap(), &[42]);
    assert_eq!(mem.load_demand(0, 1).unwrap(), &[99]);
    assert!(mem.load_demand(0, 2).is_err());
    assert_eq!(mem.cell_words(3, 0), Some(&[1, 2, 3][..]));
    assert_eq!(mem.cell_words(0, 0), Some(&[][..]));
    assert_eq!(mem.bucket_len(mem.bucket_for_width(1).unwrap()), 2);
    assert_eq!(mem.bucket_len(mem.bucket_for_width(3).unwrap()), 1);
    assert_eq!(mem.bucket_len(mem.bucket_for_width(0).unwrap()), 1);
    assert_eq!(mem.slots.capacity_bytes(), 0);
    assert!(mem.buckets.iter().all(|b| b.cells.capacity_bytes() == 0));
  }

  #[cfg(feature = "native")]
  #[test]
  fn guaranteed_new_pending_batch_and_hot_cache_preserve_exact_addresses() {
    let layout = Arc::new(MemoryLayout::new(
      [(Type::Tuple { items: vec![Type::Field; 3] }, 3)].into_iter(),
    ));
    let mut fixed = Memory::<u64>::from_layout(Arc::clone(&layout));
    let mut ref_mem = Memory::<u64>::from_layout(Arc::clone(&layout));
    let mut ptr = 0u64;
    let mut ref_ptr = 0u64;
    // Build a 10,000-node bottom-up Cons list (crossing ROM_HOT_CACHE_MIN_CELLS
    // and multiple RowIndex growth boundaries via pending_inserts).
    for i in 0..10_000u64 {
      let cell = [1, i & 255, ptr];
      ptr = fixed.intern_and_bump_fixed(0, &cell, &cell, 1u64 << 60).unwrap();
      let ref_cell = [1, i & 255, ref_ptr];
      ref_ptr = ref_mem.intern_and_bump(0, &ref_cell, 1u64 << 60).unwrap();
      assert_eq!(ptr, ref_ptr);
      // Verify `&self` lookup sees even un-flushed pending entries.
      assert_eq!(fixed.address_of(&cell), Some(usize::try_from(ptr).unwrap()));
    }
    // Re-intern every 17th cell (mix of hot_cache hits and RowIndex hits) and
    // verify exact addresses and multiplicities match.
    for i in (0..10_000u64).step_by(17) {
      let cell = [1, i & 255, if i == 0 { 0 } else { i - 1 }];
      let a = fixed.intern_and_bump_fixed(0, &cell, &cell, 1u64 << 60).unwrap();
      let b = ref_mem.intern_and_bump(0, &cell, 1u64 << 60).unwrap();
      assert_eq!(a, b);
    }
    fixed.drop_prefetched();
    assert_eq!(fixed.len(), ref_mem.len());
    for i in 0..fixed.len() {
      let e1 = fixed.get(i).unwrap();
      let e2 = ref_mem.get(i).unwrap();
      assert_eq!(e1.address, e2.address);
      assert_eq!(e1.cell.value, e2.cell.value);
      assert_eq!(e1.multiplicity, e2.multiplicity);
    }
  }
}

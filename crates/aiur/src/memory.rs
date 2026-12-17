//! Width-local, interned ROM. The record has stable indices for accounting;
//! pointers are indices within a width bucket. A representative store type is
//! retained only for host diagnostics, never for interning or circuit lookups.
use crate::bytecode::Type;
use crate::chunks::Chunks;
use crate::field::{FieldBackend, Word};
use crate::index::{Probe, RowIndex, tag};
use serde::{Serialize, Serializer};
use std::hash::{Hash, Hasher};
use std::sync::{Arc, OnceLock};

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

/// View of one ROM cell's payload words, either in full field-element form or
/// post-preparation narrow `u32` form when every word in its chunk fit `u32`.
#[cfg_attr(not(feature = "stark"), allow(dead_code))]
#[derive(Clone, Copy, Debug)]
pub(crate) enum RomRow<'a, F> {
  Wide(&'a [F]),
  Narrow(&'a [u32]),
}

#[derive(Clone, Debug)]
enum CompactChunk<F> {
  Narrow(Vec<u32>),
  Wide(Vec<F>),
}

#[derive(Clone, Debug)]
enum RomWords<F> {
  Live(Chunks<F>),
  Compacted {
    chunks: Vec<CompactChunk<F>>,
    stride: usize,
    rows: usize,
    shift: u32,
    mask: usize,
    magic: u64,
    fast_below: usize,
    len: usize,
    from_u32: fn(u32) -> F,
  },
}

impl<F: Copy> RomWords<F> {
  fn new(width: usize, chunk_bytes: usize) -> Self {
    Self::Live(Chunks::new(width, chunk_bytes))
  }

  #[inline(always)]
  fn len(&self) -> usize {
    match self {
      Self::Live(chunks) => chunks.len(),
      Self::Compacted { len, .. } => *len,
    }
  }

  #[inline(always)]
  fn live(&self) -> &Chunks<F> {
    match self {
      Self::Live(chunks) => chunks,
      Self::Compacted { .. } => {
        panic!("attempted live ROM slice access after proving compaction")
      },
    }
  }

  #[inline(always)]
  fn live_mut(&mut self) -> &mut Chunks<F> {
    match self {
      Self::Live(chunks) => chunks,
      Self::Compacted { .. } => {
        panic!("attempted ROM mutation after proving compaction")
      },
    }
  }

  fn drop_prefetched(&mut self, budget: &crate::budget::Budget) {
    if let Self::Live(chunks) = self {
      chunks.drop_prefetched(budget);
    }
  }

  #[cfg(feature = "stark")]
  fn clear_and_release(&mut self, budget: &crate::budget::Budget) {
    match self {
      Self::Live(chunks) => chunks.clear_and_release(budget),
      Self::Compacted { chunks, len, .. } => {
        let bytes = chunks
          .iter()
          .map(|c| match c {
            CompactChunk::Narrow(v) => v.capacity() * size_of::<u32>(),
            CompactChunk::Wide(v) => v.capacity() * size_of::<F>(),
          })
          .sum::<usize>()
          + chunks.capacity() * size_of::<CompactChunk<F>>();
        *chunks = Vec::new();
        *len = 0;
        budget.release(bytes);
      },
    }
  }

  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)]
  fn locate_compacted(
    rows: usize,
    shift: u32,
    mask: usize,
    magic: u64,
    fast_below: usize,
    row: usize,
  ) -> (usize, usize) {
    if shift != u32::MAX {
      return (row >> shift, row & mask);
    }
    let chunk = if row < fast_below {
      ((u128::from(magic) * row as u128) >> 64) as usize
    } else {
      row / rows
    };
    (chunk, row - chunk * rows)
  }

  #[inline(always)]
  fn row_view(&self, address: usize) -> RomRow<'_, F> {
    match self {
      Self::Live(chunks) => RomRow::Wide(chunks.row(address)),
      Self::Compacted {
        chunks,
        stride,
        rows,
        shift,
        mask,
        magic,
        fast_below,
        ..
      } => {
        let (chunk, at) = Self::locate_compacted(
          *rows,
          *shift,
          *mask,
          *magic,
          *fast_below,
          address,
        );
        let start = at * *stride;
        match &chunks[chunk] {
          CompactChunk::Narrow(v) => RomRow::Narrow(&v[start..start + *stride]),
          CompactChunk::Wide(v) => RomRow::Wide(&v[start..start + *stride]),
        }
      },
    }
  }

  #[inline]
  fn copy_row_into(&self, address: usize, out: &mut [F]) {
    match self {
      Self::Live(chunks) => out.copy_from_slice(chunks.row(address)),
      Self::Compacted {
        chunks,
        stride,
        rows,
        shift,
        mask,
        magic,
        fast_below,
        from_u32,
        ..
      } => {
        let (chunk, at) = Self::locate_compacted(
          *rows,
          *shift,
          *mask,
          *magic,
          *fast_below,
          address,
        );
        let start = at * *stride;
        match &chunks[chunk] {
          CompactChunk::Wide(v) => {
            out.copy_from_slice(&v[start..start + *stride])
          },
          CompactChunk::Narrow(v) => {
            for (dst, &w) in out.iter_mut().zip(&v[start..start + *stride]) {
              *dst = from_u32(w);
            }
          },
        }
      },
    }
  }
}

impl<F: Copy + Eq + Hash> RomWords<F> {
  #[inline]
  fn matches(&self, address: usize, words: &[F]) -> bool {
    match self {
      Self::Live(chunks) => chunks.row(address) == words,
      Self::Compacted {
        chunks,
        stride,
        rows,
        shift,
        mask,
        magic,
        fast_below,
        from_u32,
        ..
      } => {
        let (chunk, at) = Self::locate_compacted(
          *rows,
          *shift,
          *mask,
          *magic,
          *fast_below,
          address,
        );
        let start = at * *stride;
        match &chunks[chunk] {
          CompactChunk::Wide(v) => &v[start..start + *stride] == words,
          CompactChunk::Narrow(v) => {
            let slice = &v[start..start + *stride];
            slice.len() == words.len()
              && slice.iter().zip(words).all(|(&w, &e)| from_u32(w) == e)
          },
        }
      },
    }
  }

  #[inline]
  fn hash_row(&self, address: usize) -> u64 {
    match self {
      Self::Live(chunks) => hash_rom_words(chunks.row(address)),
      Self::Compacted {
        chunks,
        stride,
        rows,
        shift,
        mask,
        magic,
        fast_below,
        from_u32,
        ..
      } => {
        let (chunk, at) = Self::locate_compacted(
          *rows,
          *shift,
          *mask,
          *magic,
          *fast_below,
          address,
        );
        let start = at * *stride;
        match &chunks[chunk] {
          CompactChunk::Wide(v) => hash_rom_words(&v[start..start + *stride]),
          CompactChunk::Narrow(v) => {
            let mut hasher = rustc_hash::FxHasher::default();
            for &w in &v[start..start + *stride] {
              from_u32(w).hash(&mut hasher);
            }
            hasher.finish()
          },
        }
      },
    }
  }
}

impl<F: Copy> RomWords<F> {
  fn payload_bytes(&self) -> usize {
    match self {
      Self::Live(chunks) => chunks.payload_bytes(),
      Self::Compacted { chunks, .. } => chunks
        .iter()
        .map(|c| match c {
          CompactChunk::Narrow(v) => v.len() * size_of::<u32>(),
          CompactChunk::Wide(v) => v.len() * size_of::<F>(),
        })
        .sum(),
    }
  }

  fn capacity_bytes(&self) -> usize {
    match self {
      Self::Live(chunks) => chunks.capacity_bytes(),
      Self::Compacted { chunks, .. } => {
        chunks
          .iter()
          .map(|c| match c {
            CompactChunk::Narrow(v) => v.capacity() * size_of::<u32>(),
            CompactChunk::Wide(v) => v.capacity() * size_of::<F>(),
          })
          .sum::<usize>()
          + chunks.capacity() * size_of::<CompactChunk<F>>()
      },
    }
  }

  /// Compact chunks whose canonical words all fit in `u32` from `Vec<F>` to
  /// `Vec<u32>`, releasing the freed capacity back to `budget`.
  #[cfg_attr(not(feature = "stark"), allow(dead_code))]
  fn compact_u32(
    &mut self,
    budget: &crate::budget::Budget,
    try_u32: impl Fn(F) -> Option<u32>,
    from_u32: fn(u32) -> F,
  ) -> usize {
    if size_of::<F>() <= size_of::<u32>() {
      return 0;
    }
    let Self::Live(live) = self else {
      return 0;
    };
    if live.stride() == 0 || live.len() == 0 {
      return 0;
    }
    let chunk_count = live.chunks().len();
    let mut out = Vec::new();
    out.reserve_exact(chunk_count);
    let actual_outer_bytes =
      out.capacity().saturating_mul(size_of::<CompactChunk<F>>());
    if budget.reserve(actual_outer_bytes).is_err() {
      return 0;
    }
    let (raw_chunks, stride, rows, shift, mask, magic, fast_below, len) =
      live.take_chunks_for_compact(budget);
    let old_outer_bytes =
      raw_chunks.capacity().saturating_mul(size_of::<Vec<F>>());
    let mut freed = 0usize;
    for vec in raw_chunks {
      let old_bytes = vec.capacity().saturating_mul(size_of::<F>());
      let new_len = vec.len();
      if new_len.saturating_mul(size_of::<u32>()) < old_bytes
        && vec.iter().all(|&x| try_u32(x).is_some())
      {
        let mut narrow = Vec::new();
        narrow.reserve_exact(new_len);
        let actual_new = narrow.capacity().saturating_mul(size_of::<u32>());
        if actual_new < old_bytes && budget.reserve(actual_new).is_ok() {
          for &x in &vec {
            narrow.push(try_u32(x).unwrap());
          }
          drop(vec);
          budget.release(old_bytes);
          freed += old_bytes - actual_new;
          out.push(CompactChunk::Narrow(narrow));
          continue;
        }
      }
      out.push(CompactChunk::Wide(vec));
    }
    budget.release(old_outer_bytes);
    freed =
      freed.saturating_add(old_outer_bytes).saturating_sub(actual_outer_bytes);
    *self = Self::Compacted {
      chunks: out,
      stride,
      rows,
      shift,
      mask,
      magic,
      fast_below,
      len,
      from_u32,
    };
    freed
  }
}

/// The cells of one width, in address order: their words, their load and store
/// counts (`counts`), their global record indices (`indices`, dropped after
/// host preparation), plus their width-local hash index. A cell is reached by
/// its address alone, so a load or a repeated store touches only its words and
/// its stride-1 count.
#[derive(Clone, Debug)]
struct Bucket<F> {
  words: RomWords<F>,
  counts: Chunks<u32>,
  indices: Chunks<u32>,
  // Width-local cell addresses, tagged with their hashes, with no second
  // payload copy. Dropped after host preparation when no host-populated
  // circuit stores cells of this width (and rebuilt lazily on fallback).
  index: RowIndex,
  index_bytes: usize,
  index_dropped: bool,
  rebuilt_index: OnceLock<RowIndex>,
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

impl<F: Copy + Eq + Hash> Bucket<F> {
  fn rebuild_index(&self) -> RowIndex {
    let len = self.words.len();
    let mut index = RowIndex::default();
    if len == 0 {
      return index;
    }
    index.reserve(len);
    for address in 0..len {
      let hash = self.words.hash_row(address);
      #[allow(clippy::cast_possible_truncation)]
      index.insert(tag(hash), address as u32);
    }
    index
  }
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
  total_cells: usize,
  slots_dropped: bool,
  buckets: Vec<Bucket<F>>,
  /// When `false` (demand-only pass), `slots` and per-cell `counts`/`indices`
  /// metadata are omitted to halve ROM RSS and keep loads read-only.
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
    if address >= bucket.indices.len() {
      return None;
    }
    self.memory.get(*bucket.indices.at(address) as usize)
  }

  /// Directly fetch the cell's payload words (wide or compacted `u32`) without
  /// touching [`Slot`] or per-cell global index arrays.
  #[cfg_attr(not(feature = "stark"), allow(dead_code))]
  #[inline(always)]
  pub(crate) fn row_words(&self, address: usize) -> Option<RomRow<'a, F>> {
    let bucket = self.bucket?;
    (address < bucket.words.len()).then(|| bucket.words.row_view(address))
  }

  /// Directly fetch the cell's multiplicity without touching [`Slot`].
  #[cfg_attr(not(feature = "stark"), allow(dead_code))]
  #[inline(always)]
  pub(crate) fn multiplicity(&self, address: usize) -> Option<u64> {
    let bucket = self.bucket?;
    (address < bucket.counts.len())
      .then(|| u64::from(*bucket.counts.at(address)))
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
        words: RomWords::new(width, CHUNK_BYTES),
        counts: Chunks::new(1, CHUNK_BYTES),
        indices: Chunks::new(1, CHUNK_BYTES),
        index: RowIndex::default(),
        index_bytes: 0,
        index_dropped: false,
        rebuilt_index: OnceLock::new(),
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
      total_cells: 0,
      slots_dropped: false,
      buckets,
      track_meta,
    }
  }

  #[cfg(test)]
  pub(crate) fn new(types: impl Iterator<Item = (Type, usize)>) -> Self {
    Self::from_layout(Arc::new(MemoryLayout::new(types)))
  }

  pub fn len(&self) -> usize {
    self.total_cells
  }
  pub fn is_empty(&self) -> bool {
    self.total_cells == 0
  }

  /// Whether [`Self::compact_for_proving`] has already dropped per-cell type
  /// slots after validation.
  pub(crate) fn slots_dropped(&self) -> bool {
    self.slots_dropped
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
      bucket.counts.drop_prefetched(&self.budget);
      bucket.indices.drop_prefetched(&self.budget);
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
      bucket.index_dropped = true;
      bucket.rebuilt_index = OnceLock::new();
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
    bucket.counts.clear_and_release(&self.budget);
    bucket.indices.clear_and_release(&self.budget);
    let index_bytes = std::mem::take(&mut bucket.index_bytes);
    bucket.index = RowIndex::default();
    self.budget.release(index_bytes);
    bucket.index_dropped = true;
    bucket.rebuilt_index = OnceLock::new();
    let hot_bytes =
      bucket.hot_cache.capacity().saturating_mul(size_of::<(u32, u32)>());
    bucket.hot_cache = Vec::new();
    self.budget.release(hot_bytes);
  }

  /// Release post-validation dead structures (`slots`, `indices`, `hot_cache`,
  /// hash indexes for widths not stored by host-populated circuits) and compact
  /// narrow ROM word chunks from `F` to `u32`, crediting every freed byte back
  /// to `self.budget`. Any subsequent lookup on a dropped width index rebuilds
  /// lazily on demand so host fallbacks remain lossless.
  #[cfg_attr(not(feature = "stark"), allow(dead_code))]
  pub(crate) fn compact_for_proving<B: FieldBackend<Element = F>>(
    &mut self,
    field: B,
    keep_rom_widths: &rustc_hash::FxHashSet<usize>,
  ) -> usize {
    let mut freed = 0usize;
    let slots_bytes = self.slots.capacity_bytes();
    if slots_bytes > 0 {
      self.slots.clear_and_release(&self.budget);
      freed += slots_bytes;
    }
    if self.total_cells > 0 {
      self.slots_dropped = true;
    }
    let decoder = field.u32_decoder();
    for (bucket_id, bucket) in self.buckets.iter_mut().enumerate() {
      let width = self.layout.widths[bucket_id];
      bucket.flush_pending();
      let idx_col_bytes = bucket.indices.capacity_bytes();
      if idx_col_bytes > 0 {
        bucket.indices.clear_and_release(&self.budget);
        freed += idx_col_bytes;
      }
      let hot_bytes =
        bucket.hot_cache.capacity().saturating_mul(size_of::<(u32, u32)>());
      if hot_bytes > 0 {
        bucket.hot_cache = Vec::new();
        self.budget.release(hot_bytes);
        freed += hot_bytes;
      }
      if !keep_rom_widths.contains(&width) && !bucket.index_dropped {
        let ib = std::mem::take(&mut bucket.index_bytes);
        bucket.index = RowIndex::default();
        self.budget.release(ib);
        freed += ib;
        bucket.index_dropped = true;
        bucket.rebuilt_index = OnceLock::new();
      }
      if let Some(from_u32) = decoder {
        freed += bucket.words.compact_u32(
          &self.budget,
          |e| field.try_to_u64(e).ok().and_then(|v| u32::try_from(v).ok()),
          from_u32,
        );
      }
    }
    freed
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
            + b.counts.capacity_bytes()
            + b.indices.capacity_bytes()
            + b.hot_cache.capacity() * size_of::<(u32, u32)>()
        })
        .sum::<usize>()
      + self.buckets.capacity() * size_of::<Bucket<F>>();
    let index = self
      .buckets
      .iter()
      .map(|b| {
        b.index.allocated_bytes()
          + b.rebuilt_index.get().map_or(0, RowIndex::allocated_bytes)
      })
      .sum::<usize>();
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
        value: bucket.words.live().row(address),
      },
      multiplicity: u64::from(*bucket.counts.at(address)),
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
      self.buckets[bucket].counts.len()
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
    if address >= bucket.counts.len() {
      return Err(LoadError::Dangling);
    }
    let count = bucket.counts.at_mut(address);
    *count = count.checked_add(1).ok_or(LoadError::MultiplicityOverflow)?;
    Ok(bucket.words.live().row(address))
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
    Ok(bucket.words.live().row(address))
  }

  /// A cell's words.
  #[cfg(test)]
  #[inline(always)]
  pub(crate) fn words(&self, cell: CellAt) -> &[F] {
    self.buckets[cell.bucket].words.live().row(cell.address)
  }

  /// A cell's count of loads and stores. Callers fail loudly rather than
  /// wrap at `u32::MAX`.
  #[cfg(test)]
  #[inline(always)]
  pub(crate) fn count_mut(&mut self, cell: CellAt) -> &mut u32 {
    self.buckets[cell.bucket].counts.at_mut(cell.address)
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
    (address < b.words.len()).then(|| b.words.live().row(address))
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
    (address < bucket.words.len()).then(|| bucket.words.live().row(address))
  }

  /// Copy the payload words at `address` in `width`'s bucket into `out`,
  /// handling both live and post-preparation compacted `u32` ROM buckets.
  #[inline]
  pub(crate) fn read_words_by_width(
    &self,
    width: usize,
    address: usize,
    out: &mut [F],
  ) -> bool {
    let Some(bucket_id) = self.layout.bucket_for_width(width) else {
      return false;
    };
    let bucket = &self.buckets[bucket_id];
    if address >= bucket.words.len() || out.len() != width {
      return false;
    }
    bucket.words.copy_row_into(address, out);
    true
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
    address < bucket.counts.len() && bucket.words.matches(address, words)
  }

  #[inline(always)]
  fn hash(words: &[F]) -> u64 {
    hash_rom_words(words)
  }
}

#[inline(always)]
fn hash_rom_words<F: Hash>(words: &[F]) -> u64 {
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

impl<F: Copy + Eq + Hash + Send + Sync> Memory<F> {
  // Keep this in the store/population hot loops, as QueryTable::lookup does.
  // Otherwise returning the hash plus an optional index spills to the stack.
  #[inline(always)]
  fn lookup(&self, bucket_id: usize, words: &[F]) -> (u64, Option<usize>) {
    let hash = Self::hash(words);
    let tg = tag(hash);
    let bucket = &self.buckets[bucket_id];
    let index = if bucket.index_dropped {
      bucket.rebuilt_index.get_or_init(|| bucket.rebuild_index())
    } else {
      &bucket.index
    };
    let address =
      index.find(tg, |address| bucket.words.matches(address as usize, words));
    if let Some(addr) = address {
      return (hash, Some(addr as usize));
    }
    let pending = bucket.pending_len as usize;
    if pending != 0 {
      for &(ptg, paddr) in &bucket.pending_inserts[..pending] {
        if ptg == tg && bucket.words.matches(paddr as usize, words) {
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
    crate::index::prefetch(bucket.words.live().row(cell.address).as_ptr());
    if self.track_meta {
      crate::index::prefetch(bucket.counts.at(cell.address) as *const u32);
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
    let address = bucket.counts.len();
    // Record indices are below `u32::MAX` ([`crate::budget::MAX_ROWS`]),
    // and a width's addresses are at most its record indices.
    if W::from(address as u64) >= modulus {
      return Err("ROM exceeds field capacity".into());
    }
    bucket.words.live_mut().reserve(&self.budget)?;
    bucket.counts.reserve(&self.budget)?;
    bucket.indices.reserve(&self.budget)?;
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
    bucket.words.live_mut().push(words);
    bucket.counts.push_one(0);
    bucket.indices.push_one(entry);
    self.slots.push_one(Slot { address: address_u32, type_id: type_id_u32 });
    self.total_cells += 1;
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
        bucket.words.live().row(address as usize) == words
      })
    };
    match probe {
      Probe::Found(address) => {
        let address = address as usize;
        let count = self.buckets[bucket_id].counts.at_mut(address);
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
  /// Canonicalizes words lazily only for tag-tracked widths (`2..=16`) while
  /// tag bounds remain valid, avoiding wasted `to_u64` conversions on width-1
  /// and 32-word digest cells.
  #[cfg(feature = "native")]
  #[inline(always)]
  pub(crate) fn intern_and_bump_fixed<
    const N: usize,
    B: FieldBackend<Element = F, Word = u64>,
  >(
    &mut self,
    type_id: usize,
    words: &[F; N],
    field: B,
  ) -> Result<u64, InternBumpError> {
    debug_assert!(self.track_meta);
    debug_assert_eq!(N, self.layout.types[type_id].1);
    let bucket_id = self.layout.type_buckets[type_id];
    let modulus = field.modulus();
    let mut hasher = rustc_hash::FxHasher::default();
    for word in words {
      word.hash(&mut hasher);
    }
    let hash = hasher.finish();
    let tg = tag(hash);

    // 1. Tag-bounded guaranteed-new fast path (proves absence in O(1) L1
    //    without touching `RowIndex`, prefetch-batching up to 16 inserts).
    let mut track_tag: Option<usize> = None;
    let mut canon = [0u64; N];
    if N >= 2 && N <= ROM_MAX_TRACKED_WIDTH {
      let bucket = &self.buckets[bucket_id];
      if bucket.tag_bounds_valid {
        let c0 = field.to_u64(words[0]);
        if let Ok(t) = usize::try_from(c0)
          && t < ROM_TAG_TRACK_LIMIT
        {
          canon[0] = c0;
          for i in 1..N {
            canon[i] = field.to_u64(words[i]);
          }
          track_tag = Some(t);
          let bit = 1u16 << t;
          let guaranteed_new = if (bucket.tag_seen_mask & bit) == 0 {
            true
          } else {
            let maxes = &bucket.tag_max[t];
            (1..N).any(|i| canon[i] > maxes[i])
          };
          if guaranteed_new {
            return self.intern_and_bump_guaranteed_new::<N, u64>(
              type_id, bucket_id, t, words, &canon, tg, modulus,
            );
          }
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
          let stored = bucket.words.live().row(addr);
          if (0..N).all(|i| stored[i] == words[i]) {
            let count = self.buckets[bucket_id].counts.at_mut(addr);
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
        let stored = bucket.words.live().row(address as usize);
        (0..N).all(|i| stored[i] == words[i])
      })
    };
    match probe {
      Probe::Found(address) => {
        let bucket = &mut self.buckets[bucket_id];
        bucket.record_hot(tg, address);
        let address = address as usize;
        let count = bucket.counts.at_mut(address);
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
    let address = bucket.counts.len();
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
      .live_mut()
      .reserve(&self.budget)
      .map_err(|e| InternBumpError::Storage(e.into()))?;
    bucket
      .counts
      .reserve(&self.budget)
      .map_err(|e| InternBumpError::Storage(e.into()))?;
    bucket
      .indices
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
    bucket.words.live_mut().push(words);
    bucket.counts.push_one(1);
    bucket.indices.push_one(entry);
    self.slots.push_one(Slot { address: address_u32, type_id: type_id_u32 });
    self.total_cells += 1;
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
    let address = bucket.counts.len();
    if W::from(address as u64) >= modulus {
      return Err(InternBumpError::Storage(
        "ROM exceeds field capacity".into(),
      ));
    }
    bucket
      .words
      .live_mut()
      .reserve(&self.budget)
      .map_err(|e| InternBumpError::Storage(e.into()))?;
    bucket
      .counts
      .reserve(&self.budget)
      .map_err(|e| InternBumpError::Storage(e.into()))?;
    bucket
      .indices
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
    bucket.words.live_mut().push(words);
    bucket.counts.push_one(1);
    bucket.indices.push_one(entry);
    self.slots.push_one(Slot { address: address_u32, type_id: type_id_u32 });
    self.total_cells += 1;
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
      bucket.index.find_or_slot(tg, |address| {
        bucket.words.live().row(address as usize) == words
      })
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
          let stored = bucket.words.live().row(addr);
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
        let stored = bucket.words.live().row(address as usize);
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
      .live_mut()
      .reserve(&self.budget)
      .map_err(|e| InternBumpError::Storage(e.into()))?;
    #[allow(clippy::cast_possible_truncation)]
    let address_u32 = address as u32;
    bucket.words.live_mut().push(words);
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
      .live_mut()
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
    bucket.words.live_mut().push(words);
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
        .live_mut()
        .reserve(&self.budget)
        .map_err(|e| InternBumpError::Storage(e.into()))?;
      let cell = [cons_tag, from_byte(b), from_u64(cur_ptr)];
      bucket.words.live_mut().push(&cell);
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

  /// Pre-size a single width bucket's hash index, returning `Err` on budget
  /// exhaustion without mutating other buckets.
  pub(crate) fn reserve_bucket_index(
    &mut self,
    bucket_id: usize,
    cells: usize,
  ) -> Result<(), crate::budget::BudgetError> {
    if cells == 0 {
      return Ok(());
    }
    let bucket = &mut self.buckets[bucket_id];
    bucket.flush_pending();
    let replaced = self
      .budget
      .index(bucket.index.reservation(cells), &mut bucket.index_bytes)?;
    bucket.index.reserve(cells);
    drop(replaced);
    Ok(())
  }

  /// Bytes [`Self::reserve_bucket_index`] would allocate for `cells` entries.
  pub(crate) fn bucket_index_reservation_bytes(
    &self,
    bucket_id: usize,
    cells: usize,
  ) -> usize {
    self.buckets[bucket_id].index.reservation(cells).unwrap_or(0)
  }

  /// Current hash-index entry count per width bucket (including any pending
  /// batched inserts).
  pub(crate) fn bucket_hash_index_lens(&self) -> Vec<usize> {
    self
      .buckets
      .iter()
      .map(|b| b.index.len() + b.pending_len as usize)
      .collect()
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
    assert!(mem.buckets.iter().all(|b| {
      b.counts.capacity_bytes() == 0 && b.indices.capacity_bytes() == 0
    }));
  }

  #[test]
  fn compact_for_proving_releases_dead_metadata_and_narrows_words_losslessly() {
    use crate::budget::RecordPool;
    use crate::field::PrimeField;

    let field = PrimeField::new(0xffff_ffff_0000_0001).unwrap();
    let pool = RecordPool::new(1 << 26, 8);
    let reservation = pool.try_admit().unwrap().unwrap();
    let mut mem = Memory::new(
      [
        (Type::Tuple { items: vec![Type::Field; 2] }, 2),
        (Type::Tuple { items: vec![Type::Field; 3] }, 3),
      ]
      .into_iter(),
    );
    mem.budget = crate::budget::Budget(Some(reservation.clone()));
    // Narrow width-2 bucket (all values < 2^32) + wide width-3 bucket (> 2^32).
    for i in 0..2048u64 {
      mem.intern_and_bump(0, &[i, i + 1], field.modulus()).unwrap();
    }
    let big = 1u64 << 40;
    for i in 0..128u64 {
      mem.intern_and_bump(1, &[big + i, i, 7], field.modulus()).unwrap();
    }
    mem.drop_prefetched();
    let before = reservation.bytes();
    let keep = rustc_hash::FxHashSet::default();
    let freed = mem.compact_for_proving(field, &keep);
    assert!(freed > 0);
    assert!(reservation.bytes() < before);
    assert!(mem.slots_dropped());
    assert_eq!(mem.len(), 2048 + 128);

    // Narrow bucket uses compacted u32 rows; wide bucket stays wide.
    let w2 = mem.width_cells(2);
    assert!(matches!(w2.row_words(0), Some(RomRow::Narrow(&[0, 1]))));
    assert_eq!(w2.multiplicity(100), Some(1));
    let w3 = mem.width_cells(3);
    assert!(
      matches!(w3.row_words(0), Some(RomRow::Wide(&[v, 0, 7])) if v == big)
    );
    assert_eq!(w3.multiplicity(0), Some(1));

    // Host read_words_by_width and lazy fallback address_of remain exact.
    let mut buf = [0u64; 2];
    assert!(mem.read_words_by_width(2, 777, &mut buf));
    assert_eq!(buf, [777, 778]);
    assert_eq!(mem.address_of(&[777, 778]), Some(777));
    assert_eq!(mem.address_of(&[big + 5, 5, 7]), Some(5));
    assert_eq!(mem.address_of(&[99999, 0]), None);
  }

  #[cfg(feature = "native")]
  #[test]
  fn guaranteed_new_pending_batch_and_hot_cache_preserve_exact_addresses() {
    let field = crate::field::PrimeField::new(0xffff_ffff_0000_0001).unwrap();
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
      ptr = fixed.intern_and_bump_fixed(0, &cell, field).unwrap();
      let ref_cell = [1, i & 255, ref_ptr];
      ref_ptr = ref_mem.intern_and_bump(0, &ref_cell, field.modulus()).unwrap();
      assert_eq!(ptr, ref_ptr);
      // Verify `&self` lookup sees even un-flushed pending entries.
      assert_eq!(fixed.address_of(&cell), Some(usize::try_from(ptr).unwrap()));
    }
    // Re-intern every 17th cell (mix of hot_cache hits and RowIndex hits) and
    // verify exact addresses and multiplicities match.
    for i in (0..10_000u64).step_by(17) {
      let cell = [1, i & 255, if i == 0 { 0 } else { i - 1 }];
      let a = fixed.intern_and_bump_fixed(0, &cell, field).unwrap();
      let b = ref_mem.intern_and_bump(0, &cell, field.modulus()).unwrap();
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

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

  /// Free the chunks prefetched for cells that never came.
  pub(crate) fn drop_prefetched(&mut self) {
    self.slots.drop_prefetched(&self.budget);
    for bucket in &mut self.buckets {
      bucket.words.drop_prefetched(&self.budget);
      bucket.cells.drop_prefetched(&self.budget);
    }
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
        .map(|b| b.words.capacity_bytes() + b.cells.capacity_bytes())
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
    let bucket = &self.buckets[bucket_id];
    let address = bucket
      .index
      .find(tag(hash), |address| bucket.words.row(address as usize) == words);
    (hash, address.map(|address| address as usize))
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
    bucket.index.insert(tag(hash), address_u32);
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
      Probe::Empty { bucket: idx_bucket, slot } => self.intern_and_bump_miss(
        type_id, bucket_id, words, hash, idx_bucket, slot, modulus,
      ),
    }
  }

  /// Fixed-width variant of [`Self::intern_and_bump`] for native execution:
  /// unrolls hashing and row equality over constant `N` and inserts misses
  /// directly at the open `(bucket, slot)` returned by [`RowIndex::find_or_slot`].
  #[cfg(feature = "native")]
  #[inline(always)]
  pub(crate) fn intern_and_bump_fixed<const N: usize, W: Word>(
    &mut self,
    type_id: usize,
    words: &[F; N],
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
    let probe = {
      let bucket = &self.buckets[bucket_id];
      bucket.index.find_or_slot(tag(hash), |address| {
        let stored = bucket.words.row(address as usize);
        (0..N).all(|i| stored[i] == words[i])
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
      Probe::Empty { bucket: idx_bucket, slot } => self.intern_and_bump_miss(
        type_id, bucket_id, words, hash, idx_bucket, slot, modulus,
      ),
    }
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
  /// `slots` or per-cell multiplicity counters (demand-only pass).
  #[inline(always)]
  fn intern_demand_bucket<W: Word>(
    &mut self,
    bucket_id: usize,
    words: &[F],
    modulus: W,
  ) -> Result<u64, InternBumpError> {
    debug_assert!(!self.track_meta);
    let (hash, found) = self.lookup(bucket_id, words);
    if let Some(address) = found {
      return Ok(address as u64);
    }
    self.intern_demand_miss(bucket_id, words, hash, modulus)
  }

  #[inline]
  fn intern_demand_miss<W: Word>(
    &mut self,
    bucket_id: usize,
    words: &[F],
    hash: u64,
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
    bucket.index.insert(tag(hash), address_u32);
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

  /// Prepend `bytes` onto `tail_ptr` as content-addressed 3-word
  /// `Lists::Node::Cons(b, tail)` cells in one resolved-bucket loop.
  #[inline]
  #[allow(clippy::too_many_arguments)]
  pub(crate) fn intern_demand_byte_stream<W: Word>(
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
    let bucket_id = self.layout.type_buckets[type_id];
    for &b in bytes.iter().rev() {
      let cell = [cons_tag, from_byte(b), from_u64(cur_ptr)];
      cur_ptr = self.intern_demand_bucket(bucket_id, &cell, modulus)?;
    }
    Ok(cur_ptr)
  }

  /// Prepend field `elems` onto `tail_ptr` as content-addressed 3-word
  /// `Lists::Node::Cons(e, tail)` cells in one resolved-bucket loop.
  #[inline]
  pub(crate) fn intern_demand_elem_stream<W: Word>(
    &mut self,
    type_id: usize,
    cons_tag: F,
    elems: &[F],
    mut cur_ptr: u64,
    from_u64: impl Fn(u64) -> F,
    modulus: W,
  ) -> Result<u64, InternBumpError> {
    debug_assert!(!self.track_meta);
    debug_assert_eq!(3, self.layout.types[type_id].1);
    let bucket_id = self.layout.type_buckets[type_id];
    for &e in elems.iter().rev() {
      let cell = [cons_tag, e, from_u64(cur_ptr)];
      cur_ptr = self.intern_demand_bucket(bucket_id, &cell, modulus)?;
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
}

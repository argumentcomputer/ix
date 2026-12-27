//! Fixed-width query storage, indexed independently for each callable. Keys and
//! outputs live in flat arenas; hash buckets contain stable row numbers. No
//! pointer into a hash table is held while recursive calls can grow it.
use crate::budget::StorageError;
use crate::chunks::{Chunks, DynamicChunks, QueryChunk};
use crate::execute::QueryInput;
use crate::field::{FieldBackend, PrimeField};
#[cfg(feature = "native")]
use crate::index::Probe;
use crate::index::{RowIndex, tag};
use serde::Serialize;
use std::borrow::Cow;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, OnceLock};

/// Page shift (`2^10 = 1024` entries = 4 KiB/page) for the unary 2-level
/// paged direct index (`direct_pages` -> `direct_data`).
const DIRECT_PAGE_SHIFT: usize = 10;
const DIRECT_PAGE_SIZE: usize = 1 << DIRECT_PAGE_SHIFT;
const DIRECT_PAGE_MASK: usize = DIRECT_PAGE_SIZE - 1;
/// Maximum unary key eligible for direct paging (`64M` keys -> at most 64K
/// directory entries = 256 KiB). Covers all ROM addresses on Mathlib shards
/// while leaving hash-like 64-bit keys in `RowIndex`.
const DIRECT_MAX_KEY: usize = 1 << 26;
const DIRECT_MAX_PAGES: usize = DIRECT_MAX_KEY >> DIRECT_PAGE_SHIFT;
/// Unconditional low-key direct pages (`0..16383`, at most 16 * 4 KiB = 64 KiB
/// lazily allocated per touched 4 KiB page) so hot `u8`/`u14` keys are never
/// permanently banished to `RowIndex` by early random 24-bit keys. Larger dense
/// unary tables promote to the flat `64 MiB` `direct_u24` LUT at 512K rows.
const DIRECT_LOW_PAGES: usize = 16;
/// Unconditional startup allowance in direct pages (`16 * 4 KiB = 64 KiB`,
/// fitting in the first `Chunks` allocation).
const DIRECT_MIN_PAGES: usize = 16;
/// Flat 24-bit unary direct-LUT (`16,777,216 * 4 B = 64 MiB`, hugepage-backed)
/// opportunistically promoted once a massive `N == 1` table crosses
/// `DIRECT_U24_PROMOTE_ROWS` with dense `< 2^24` keys (e.g. `check_u56`,
/// `divmod_256_56`), eliminating `RowIndex` probes, `matches_u64` DRAM misses,
/// and `RowIndex::rehash` growth for all 16M 24-bit keys.
const DIRECT_U24_SLOTS: usize = 1 << 24;
#[cfg_attr(not(feature = "native"), allow(dead_code))]
const DIRECT_U24_PROMOTE_ROWS: usize = 1 << 19;
#[cfg_attr(not(feature = "native"), allow(dead_code))]
const DIRECT_U24_MIN_SMALL_ROWS: usize = 1 << 16;
/// Maximum average sparsity (`allocated_slots <= rows * 6`, i.e., `<= 24 B/row`
/// ceiling, `4–10 B/row` on dense codec/ROM-pointer functions).
const DIRECT_MAX_SPARSITY: usize = 6;
/// Directory sentinel: no key in this 1024-key page has ever been inserted.
const PAGE_UNALLOCATED: u32 = u32::MAX;
/// Directory sentinel: keys in this 1024-key page live exclusively in `index`.
const PAGE_HASH_OWNED: u32 = u32::MAX - 1;

/// Flat L2 direct-LUT capacity for binary small-domain `(u8, u8)` tables
/// (`65,536 * 8 B = 512 KiB`, fitting inside a single core's L2 cache while
/// packing both `row` and cached scalar `out0` into the same cache line).
const DIRECT_U8_PAIR_SLOTS: usize = 1 << 16;

/// One slot in the flat `(u8, u8)` L2 direct-LUT: holds the row number and
/// (when `output_width == 1` and the completed output fits in `< u32::MAX`)
/// the scalar output itself so hits skip `DynamicChunks::row_chunk`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct DirectU8PairSlot {
  row: u32,
  out0: u32,
}

impl DirectU8PairSlot {
  const EMPTY: Self = Self { row: u32::MAX, out0: u32::MAX };
}
/// Distinct `(a | b) < 256` rows required before promoting an `N == 2` table
/// to the flat `256 KiB` direct-LUT.
const DIRECT_U8_PAIR_THRESHOLD: u16 = 64;
/// Maximum total rows when considering promotion so one-time backfill stays
/// strictly bounded (`<= 512` rows) and large hash tables stay zero-overhead.
const DIRECT_U8_PAIR_MAX_BACKFILL_ROWS: usize = 512;
/// Sentinel disabling further promotion attempts until `clear_storage`.
const DIRECT_U8_PAIR_DISABLED: u16 = u16::MAX;

#[cfg(feature = "native")]
#[inline(always)]
fn hash_u64s<const N: usize>(words: &[u64; N]) -> u64 {
  let mut hash = rustc_hash::FxHasher::default();
  for &word in words {
    hash.write_u64(word);
  }
  hash.finish()
}

// Arity belongs to the table. Hash canonical `B::Word` values so equal field
// values always share a key and `lookup`/`prefetch` always produce the exact
// same hash as `lookup_fixed`/`lookup_or_start_fixed` (even when `B::Element`
// hashes differently from `B::Word`, e.g., a `u32` element with `Word = u64`).
#[inline(always)]
pub(crate) fn hash_words<B: FieldBackend>(
  field: B,
  words: &[B::Element],
) -> u64 {
  let mut hash = rustc_hash::FxHasher::default();
  match words {
    [w0] => {
      field.to_word(*w0).hash(&mut hash);
    },
    [w0, w1] => {
      field.to_word(*w0).hash(&mut hash);
      field.to_word(*w1).hash(&mut hash);
    },
    [w0, w1, w2] => {
      field.to_word(*w0).hash(&mut hash);
      field.to_word(*w1).hash(&mut hash);
      field.to_word(*w2).hash(&mut hash);
    },
    [w0, w1, w2, w3] => {
      field.to_word(*w0).hash(&mut hash);
      field.to_word(*w1).hash(&mut hash);
      field.to_word(*w2).hash(&mut hash);
      field.to_word(*w3).hash(&mut hash);
    },
    _ => {
      for word in words {
        field.to_word(*word).hash(&mut hash);
      }
    },
  }
  hash.finish()
}

/// A recorded query's key. `args` is borrowed when the table stores its
/// inputs as field elements and decoded when some are `u32` columns.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct QueryInputRef<'a, F: Clone = u64> {
  pub function: usize,
  pub args: Cow<'a, [F]>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct QueryOutputRef<'a, F: Clone = u64> {
  pub output: Cow<'a, [F]>,
  pub multiplicity: u64,
}

/// Bytes of one storage chunk.
const CHUNK_BYTES: usize = 1 << 19;

/// Rows a storage chunk is sized for, below [`CHUNK_BYTES`]; the chunk's
/// bytes round up to a power of two, which may fit up to twice as many.
const CHUNK_ROWS: usize = 4096;

/// Why a value cannot be stored in a `u32` column.
pub(crate) const NARROW_OVERFLOW: &str =
  "pointer or enum tag value does not fit 32 bits";

/// A table's row storage, fixed by its function's types
/// ([`crate::bytecode::Layout::narrow_words`]). Pointers, enum tags and enum
/// payload words no constructor fills with a field element are `u32`
/// columns; every other column holds a field element.
///
/// A table with no `u32` column stores its rows as field elements. Any
/// other table packs each row into `u32` words: first the low 32 bits of
/// every column in row order (inputs, then outputs), then the high 32 bits
/// of each field-element column in the same order. A column is then read or
/// compared in one pass in row order, joining its low word with the high
/// word `high` locates (masked to zero for `u32` columns).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StorageKind {
  /// Non-packable (>64-bit) field elements or zero-stride rows in `wide`.
  Wide,
  /// Statically all-`u32` rows (pointers/enum tags) in `packed`.
  AllNarrow,
  /// All-`Field` rows on a `u64`-packable backend stored dynamically per chunk
  /// as `u32` (`Narrow`) or `u64` (`Wide`) in `dynamic`.
  DynamicWide,
  /// Mixed statically-`u32` and `Field` rows on a `u64`-packable backend stored
  /// dynamically per chunk as `u32` (`Narrow`) or high/low `u32` (`Mixed`) in
  /// `dynamic`.
  DynamicMixed,
}

#[derive(Clone, Debug)]
struct Columns {
  kind: StorageKind,
  // Each column's high word in a packed row and its mask: `u32::MAX` for a
  // field-element column, and for a `u32` column `0` (its slot is then any
  // valid one). Empty unless `kind == StorageKind::DynamicMixed`.
  high: Arc<[(u32, u32)]>,
  // Words per packed row (`stride` for `AllNarrow`, `stride + wide_cols` for
  // `DynamicMixed`, `0` otherwise).
  words: usize,
}

impl Columns {
  fn new(narrow: &[bool]) -> Self {
    let stride = narrow.len();
    if stride == 0 {
      return Self { kind: StorageKind::Wide, high: Arc::from([]), words: 0 };
    }
    if narrow.iter().all(|&is_narrow| is_narrow) {
      return Self {
        kind: StorageKind::AllNarrow,
        high: Arc::from([]),
        words: stride,
      };
    }
    if !narrow.contains(&true) {
      return Self {
        kind: StorageKind::DynamicWide,
        high: Arc::from([]),
        words: 0,
      };
    }
    let mut next = stride;
    let high: Vec<(u32, u32)> = narrow
      .iter()
      .map(|&narrow| {
        if narrow {
          (0, 0)
        } else {
          next += 1;
          (u32::try_from(next - 1).expect("row width fits u32"), u32::MAX)
        }
      })
      .collect();
    Self { kind: StorageKind::DynamicMixed, high: Arc::from(high), words: next }
  }
}

/// Precomputed immutable row layout for one function's [`QueryTable`].
#[derive(Clone, Debug)]
pub(crate) struct QueryTableTemplate {
  input_width: usize,
  stride: usize,
  columns: Columns,
}

impl QueryTableTemplate {
  pub(crate) fn new(
    input_width: usize,
    narrow: &[bool],
    packable: bool,
  ) -> Self {
    let stride = narrow.len();
    let columns = if packable {
      Columns::new(narrow)
    } else {
      Columns { kind: StorageKind::Wide, high: Arc::from([]), words: 0 }
    };
    Self { input_width, stride, columns }
  }
}

/// A row's storage when accessed directly by CUDA gather helpers.
#[cfg(feature = "cuda")]
#[derive(Clone, Copy, Debug)]
pub(crate) enum Stored<'a, N: ?Sized, W: ?Sized> {
  Narrow(&'a N),
  Wide(&'a W),
  WideU64(&'a [u64]),
  Mixed,
}

/// Bulk chunk view of a query table's rows for CUDA staged upload.
#[cfg(feature = "cuda")]
#[derive(Clone, Copy, Debug)]
pub(crate) enum RowChunks<'a, E> {
  Narrow(&'a [Vec<u32>]),
  Wide(&'a [Vec<E>]),
  Dynamic(&'a [QueryChunk]),
}

/// Failure modes when bumping a cached query row in [`QueryTable::bump_completed_and_depth`].
#[cfg(feature = "native")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum HitError {
  /// The row has count 0, so a recursive call hit a pending query.
  Pending,
  /// Incrementing the row's multiplicity would overflow `u32`.
  Overflow,
}

/// Outcome of [`QueryTable::lookup_or_start_fixed`].
#[cfg(feature = "native")]
pub(crate) enum FixedStep {
  Cached(usize, u64),
  Started(usize),
  HitErr(HitError),
  StorageErr(StorageError),
}

/// Outcome of [`QueryTable::lookup_or_start_demand_fixed`].
#[cfg(feature = "native")]
pub(crate) enum DemandFixedStep {
  Cached(usize),
  Started { row: usize, evicted: bool },
  HitErr(HitError),
  StorageErr(StorageError),
}

/// Outcome of [`QueryTable::lookup_or_prepare_leaf_fixed`]: either a cache hit
/// (already bumped and output written) or the exact probed insertion slot to
/// hand to [`QueryTable::insert_completed_leaf_u64`] after the pure-leaf body
/// computes its output.
#[cfg(feature = "native")]
pub(crate) enum LeafProbe {
  Hit(usize),
  MissDirectU24 { key: usize },
  MissDirectSlot { slot: usize, key: usize },
  MissDirectUnalloc { key: usize },
  MissDirectU8Pair { slot: usize },
  MissIndex { hash: u64, bucket: usize, slot: usize },
}

#[derive(Clone, Debug)]
pub(crate) struct QueryTable<B: FieldBackend = PrimeField> {
  field: B,
  pub(crate) static_map: Option<crate::maps::MapRecord<B>>,
  input_width: usize,
  output_width: usize,
  stride: usize,
  columns: Columns,
  // Statically all-narrow `u32` rows (`AllNarrow`), non-packable/zero-stride
  // field-element rows (`Wide`), or dynamically narrowed per-chunk rows
  // (`DynamicWide` / `DynamicMixed`); inactive stores have stride 0.
  packed: Chunks<u32>,
  wide: Chunks<B::Element>,
  dynamic: DynamicChunks,
  // Each row's multiplicity and, when tracked, its honest height (depth
  // pass), as `u32`s: a count fails loudly rather than wrap, and a height
  // saturates at `u32::MAX`, which record validation rejects.
  track_depth: bool,
  meta: Chunks<u32>,
  index: RowIndex,
  index_bytes: usize,
  index_dropped: bool,
  rebuilt_index: OnceLock<RowIndex>,
  // 3-state 2-level paged direct index for unary keys `k < DIRECT_MAX_KEY`
  // (especially ROM addresses, which often begin at non-zero offsets and reach
  // 13M–35M on Mathlib shards). Each 1024-key page `p = k >> 10` is in one of
  // three permanent states (reset only by `clear_storage`):
  // - `PAGE_UNALLOCATED` (or `p >= direct_pages.len()`): no key in page `p` has
  //   ever been inserted (proves absence without probing `index`);
  // - `slot < PAGE_HASH_OWNED`: every inserted key in page `p` lives
  //   exclusively in `direct_data.row(slot)[k & 1023]` (`u32::MAX` = absent);
  // - `PAGE_HASH_OWNED`: every inserted key in page `p` lives exclusively in
  //   `index`.
  direct_pages: Vec<u32>,
  direct_data: Chunks<u32>,
  // Flat hugepage-backed 24-bit direct-LUT (`64 MiB` when active, `0 B` for
  // all tables below `DIRECT_U24_PROMOTE_ROWS`). Once non-empty, every unary
  // key `< 2^24` is served exclusively by `direct_u24[key]` (bypassing
  // `direct_pages`, `FxHash`, `RowIndex`, and `matches_u64`).
  direct_u24: Vec<u32>,
  direct_u24_checked: bool,
  // Flat L2 direct-LUT (`65,536` 8 B slots = `512 KiB`) for binary (`N == 2`)
  // small-domain tables whose keys satisfy `(a | b) < 256` (e.g. `xorByte`,
  // `divmod_u8`, `sub_borrow_u8`). Once non-empty, every key with `(a | b) < 256`
  // is served exclusively by `direct_u8_pair[(a<<8)|b]` (bypassing FxHash,
  // `RowIndex`, key equality checks, and for `M == 1` even `DynamicChunks`
  // output reads), while any key with `(a | b) >= 256` lives in `self.index`.
  direct_u8_pair: Vec<DirectU8PairSlot>,
  direct_u8_pair_small_rows: u16,
  // 2-entry L1 MRU cache for `N == 1` and `N == 2` tables: eliminates
  // redundant DRAM `RowIndex` probes both on back-to-back identical calls
  // (`divmod_256_56(x)` in `xor32`, `divmod_56(x, 2^32)` in `add64_32`) and on
  // 2-value alternating calls (`mul_56(0|1, 2^32)` inside `divmod_56`).
  mru_row: [u32; 2],
  #[cfg_attr(not(feature = "native"), allow(dead_code))]
  mru_k0: [u64; 2],
  #[cfg_attr(not(feature = "native"), allow(dead_code))]
  mru_k1: [u64; 2],
  // Each row's references, when this function's rows record them.
  pub(crate) refs: Option<crate::refs::TableRefs>,
  // Storage drops before its reservation can admit another allocation.
  pub(crate) budget: crate::budget::Budget,
}

impl<B: FieldBackend> Drop for QueryTable<B> {
  fn drop(&mut self) {
    crate::index::advise_nohugepages_slice(&self.direct_u24);
  }
}

impl<B: FieldBackend> QueryTable<B> {
  /// A table built from a precomputed [`QueryTableTemplate`] with zero
  /// layout recomputation or metadata allocation.
  fn from_template(template: &QueryTableTemplate, field: B) -> Self {
    fn store<T: Copy>(values: usize) -> Chunks<T> {
      let bytes = size_of::<T>().max(1);
      let chunk = (CHUNK_ROWS * values * bytes).next_power_of_two();
      Chunks::new(values, chunk.min(CHUNK_BYTES))
    }
    let columns = template.columns.clone();
    let stride = template.stride;
    let (packed_stride, wide_stride, dyn_stride, dyn_packed) =
      match columns.kind {
        StorageKind::AllNarrow => (stride, 0, 0, 0),
        StorageKind::Wide => (0, stride, 0, 0),
        StorageKind::DynamicWide => (0, 0, stride, 0),
        StorageKind::DynamicMixed => (0, 0, stride, columns.words),
      };
    let dyn_chunk = (CHUNK_ROWS * dyn_stride.max(1) * size_of::<u32>())
      .next_power_of_two()
      .min(CHUNK_BYTES);
    Self {
      budget: Default::default(),
      field,
      track_depth: false,
      meta: Chunks::new(1, CHUNK_BYTES),
      static_map: None,
      input_width: template.input_width,
      output_width: stride - template.input_width,
      stride,
      packed: store(packed_stride),
      wide: store(wide_stride),
      dynamic: DynamicChunks::new(dyn_stride, dyn_packed, dyn_chunk),
      columns,
      index: RowIndex::default(),
      index_bytes: 0,
      index_dropped: false,
      rebuilt_index: OnceLock::new(),
      direct_pages: vec![],
      direct_data: Chunks::new(
        if template.input_width == 1 { DIRECT_PAGE_SIZE } else { 0 },
        CHUNK_BYTES,
      ),
      direct_u24: vec![],
      direct_u24_checked: false,
      direct_u8_pair: vec![],
      direct_u8_pair_small_rows: 0,
      mru_row: [u32::MAX; 2],
      mru_k0: [0; 2],
      mru_k1: [0; 2],
      refs: None,
    }
  }

  /// A table of `input_width` inputs, then outputs, whose columns
  /// `narrow` marks hold values below 2^32.
  #[cfg(test)]
  fn new(input_width: usize, narrow: &[bool], field: B) -> Self {
    let packable = field.try_to_u64(field.neg(field.one())).is_ok();
    let template = QueryTableTemplate::new(input_width, narrow, packable);
    Self::from_template(&template, field)
  }

  /// A table whose columns all hold field elements.
  #[cfg(test)]
  fn wide(input_width: usize, output_width: usize, field: B) -> Self {
    Self::new(input_width, &vec![false; input_width + output_width], field)
  }

  #[inline(always)]
  fn rows_len(&self) -> usize {
    self.meta.len()
  }

  /// A stored row (inputs, then outputs), when it is stored whole.
  #[cfg(feature = "cuda")]
  #[inline(always)]
  pub(crate) fn stored(&self, row: usize) -> Stored<'_, [u32], [B::Element]> {
    match self.columns.kind {
      StorageKind::Wide => Stored::Wide(self.wide.row(row)),
      StorageKind::AllNarrow => Stored::Narrow(self.packed.row(row)),
      StorageKind::DynamicWide | StorageKind::DynamicMixed => {
        let (chunk, at) = self.dynamic.row_chunk(row);
        let s = at * self.stride;
        match chunk {
          QueryChunk::Narrow(v) => Stored::Narrow(&v[s..s + self.stride]),
          QueryChunk::Wide(v) => Stored::WideU64(&v[s..s + self.stride]),
          QueryChunk::Mixed(_) => Stored::Mixed,
        }
      },
    }
  }

  /// Recorded rows in storage order for bulk transfer: chunks of
  /// `rows_per_chunk` rows of `stride` words (inputs, then outputs). Static
  /// maps keep their rows elsewhere and have none here.
  #[cfg(feature = "cuda")]
  pub(crate) fn row_chunks(&self) -> (RowChunks<'_, B::Element>, usize, usize) {
    match self.columns.kind {
      StorageKind::Wide => (
        RowChunks::Wide(self.wide.chunks()),
        self.stride,
        self.wide.rows_per_chunk(),
      ),
      StorageKind::AllNarrow => (
        RowChunks::Narrow(self.packed.chunks()),
        self.stride,
        self.packed.rows_per_chunk(),
      ),
      StorageKind::DynamicWide | StorageKind::DynamicMixed => (
        RowChunks::Dynamic(self.dynamic.chunks()),
        self.stride,
        self.dynamic.rows_per_chunk(),
      ),
    }
  }

  /// Track rows' honest heights, from the first row on.
  fn set_track_depth(&mut self, track: bool) {
    debug_assert_eq!(self.rows_len(), 0);
    self.track_depth = track;
    self.meta = Chunks::new(1 + usize::from(track), CHUNK_BYTES);
  }

  /// Number of recorded row heights (`0` when heights are not tracked).
  pub(crate) fn depths_len(&self) -> usize {
    if self.track_depth && self.static_map.is_none() {
      self.meta.len()
    } else {
      0
    }
  }

  /// A row's honest height: the longest call path below it within its SCC
  /// (zero for untracked tables and static maps).
  #[inline(always)]
  pub(crate) fn depth(&self, row: usize) -> u64 {
    if !self.track_depth || row >= self.meta.len() {
      return 0;
    }
    u64::from(self.meta.row(row)[1])
  }

  #[inline(always)]
  pub(crate) fn set_depth(&mut self, row: usize, depth: u64) {
    if self.track_depth && row < self.meta.len() {
      self.meta.row_mut(row)[1] = u32::try_from(depth).unwrap_or(u32::MAX);
    }
  }

  /// The canonical values of packed or dynamic `row`'s columns `start..start +
  /// out.len()`, mapped by `f` into `out`.
  #[inline(always)]
  fn unpack<T>(
    &self,
    row: usize,
    start: usize,
    out: &mut [T],
    f: impl Fn(u64) -> T,
  ) {
    let columns = start..start + out.len();
    match self.columns.kind {
      StorageKind::AllNarrow => {
        let words = self.packed.row(row);
        for (out, &low) in out.iter_mut().zip(&words[columns]) {
          *out = f(u64::from(low));
        }
      },
      StorageKind::DynamicWide | StorageKind::DynamicMixed => {
        let (chunk, at) = self.dynamic.row_chunk(row);
        match chunk {
          QueryChunk::Narrow(v) => {
            let base = at * self.stride;
            for (out, &low) in
              out.iter_mut().zip(&v[base + columns.start..base + columns.end])
            {
              *out = f(u64::from(low));
            }
          },
          QueryChunk::Wide(v) => {
            let base = at * self.stride;
            for (out, &val) in
              out.iter_mut().zip(&v[base + columns.start..base + columns.end])
            {
              *out = f(val);
            }
          },
          QueryChunk::Mixed(v) => {
            let words =
              &v[at * self.columns.words..(at + 1) * self.columns.words];
            let high = &self.columns.high[columns.clone()];
            for ((out, &low), &(slot, mask)) in
              out.iter_mut().zip(&words[columns]).zip(high)
            {
              *out = f(
                u64::from(low) | u64::from(words[slot as usize] & mask) << 32
              );
            }
          },
        }
      },
      StorageKind::Wide => unreachable!("unpack called on Wide table"),
    }
  }

  /// Write `row`'s outputs directly into `regs[dest_regs[i]]` without an
  /// intermediate buffer.
  #[inline(always)]
  pub(crate) fn write_output_to_regs(
    &self,
    row: usize,
    dest_regs: &[u32],
    regs: &mut [B::Element],
  ) {
    debug_assert_eq!(dest_regs.len(), self.output_width);
    debug_assert!(self.static_map.is_none());
    let field = self.field;
    match self.columns.kind {
      StorageKind::Wide => {
        let output = &self.wide.row(row)[self.input_width..];
        if let ([reg], [val]) = (dest_regs, output) {
          regs[*reg as usize] = *val;
        } else {
          for (&reg, &val) in dest_regs.iter().zip(output) {
            regs[reg as usize] = val;
          }
        }
      },
      StorageKind::AllNarrow => {
        let words = &self.packed.row(row)
          [self.input_width..self.input_width + self.output_width];
        if let ([reg], [low]) = (dest_regs, words) {
          regs[*reg as usize] = field.from_canonical_u64(u64::from(*low));
        } else {
          for (&reg, &low) in dest_regs.iter().zip(words) {
            regs[reg as usize] = field.from_canonical_u64(u64::from(low));
          }
        }
      },
      StorageKind::DynamicWide | StorageKind::DynamicMixed => {
        let (chunk, at) = self.dynamic.row_chunk(row);
        match chunk {
          QueryChunk::Narrow(v) => {
            let base = at * self.stride + self.input_width;
            let words = &v[base..base + self.output_width];
            if let ([reg], [low]) = (dest_regs, words) {
              regs[*reg as usize] = field.from_canonical_u64(u64::from(*low));
            } else {
              for (&reg, &low) in dest_regs.iter().zip(words) {
                regs[reg as usize] = field.from_canonical_u64(u64::from(low));
              }
            }
          },
          QueryChunk::Wide(v) => {
            let base = at * self.stride + self.input_width;
            let words = &v[base..base + self.output_width];
            if let ([reg], [val]) = (dest_regs, words) {
              regs[*reg as usize] = field.from_canonical_u64(*val);
            } else {
              for (&reg, &val) in dest_regs.iter().zip(words) {
                regs[reg as usize] = field.from_canonical_u64(val);
              }
            }
          },
          QueryChunk::Mixed(v) => {
            let words =
              &v[at * self.columns.words..(at + 1) * self.columns.words];
            let columns =
              self.input_width..self.input_width + self.output_width;
            let high = &self.columns.high[columns.clone()];
            for ((&reg, &low), &(slot, mask)) in
              dest_regs.iter().zip(&words[columns]).zip(high)
            {
              regs[reg as usize] = field.from_canonical_u64(
                u64::from(low) | u64::from(words[slot as usize] & mask) << 32,
              );
            }
          },
        }
      },
    }
  }

  /// Expected per-row byte size used for [`crate::budget::Budget::row`] overflow
  /// error reporting.
  #[inline(always)]
  fn approx_row_bytes(&self) -> usize {
    match self.columns.kind {
      StorageKind::Wide => self.stride * size_of::<B::Element>(),
      StorageKind::AllNarrow | StorageKind::DynamicWide => {
        self.stride * size_of::<u32>()
      },
      StorageKind::DynamicMixed => self.columns.words * size_of::<u32>(),
    }
  }

  /// Reserve and append one pending row from pre-canonicalized `u64` inputs
  /// (`args` is used only on non-packable `Wide` tables).
  #[cfg(feature = "native")]
  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)]
  fn push_row_u64s<const N: usize>(
    &mut self,
    canon: &[u64; N],
    args: &[B::Element; N],
  ) -> Result<(), StorageError> {
    match self.columns.kind {
      StorageKind::Wide => {
        self.wide.reserve(&self.budget)?;
        self.wide.push_padded(args, self.field.zero());
        Ok(())
      },
      StorageKind::AllNarrow => {
        let mut overflow = 0u64;
        for &w in canon {
          overflow |= w >> 32;
        }
        if overflow != 0 {
          return Err(StorageError::Invalid(NARROW_OVERFLOW));
        }
        self.packed.reserve(&self.budget)?;
        let words = self.packed.push_row(0);
        for i in 0..N {
          words[i] = canon[i] as u32;
        }
        Ok(())
      },
      StorageKind::DynamicWide => {
        let mut hi = 0u64;
        for &w in canon {
          hi |= w;
        }
        self.dynamic.reserve_for_push((hi >> 32) != 0, &self.budget)?;
        let stride = self.stride;
        let (chunk, at) = self.dynamic.push_zero_row();
        match chunk {
          QueryChunk::Narrow(v) => {
            let dst = &mut v[at * stride..at * stride + N];
            for i in 0..N {
              dst[i] = canon[i] as u32;
            }
          },
          QueryChunk::Wide(v) => {
            v[at * stride..at * stride + N].copy_from_slice(canon);
          },
          QueryChunk::Mixed(_) => unreachable!(),
        }
        Ok(())
      },
      StorageKind::DynamicMixed => {
        let high = &self.columns.high[..N];
        let mut overflow = 0u64;
        let mut wide_bits = 0u64;
        for i in 0..N {
          let hi32 = canon[i] >> 32;
          if high[i].1 == 0 {
            overflow |= hi32;
          } else {
            wide_bits |= hi32;
          }
        }
        if overflow != 0 {
          return Err(StorageError::Invalid(NARROW_OVERFLOW));
        }
        self.dynamic.reserve_for_push(wide_bits != 0, &self.budget)?;
        let stride = self.stride;
        let packed_words = self.columns.words;
        let (chunk, at) = self.dynamic.push_zero_row();
        match chunk {
          QueryChunk::Narrow(v) => {
            let dst = &mut v[at * stride..at * stride + N];
            for i in 0..N {
              dst[i] = canon[i] as u32;
            }
          },
          QueryChunk::Mixed(v) => {
            let words = &mut v[at * packed_words..(at + 1) * packed_words];
            for i in 0..N {
              let value = canon[i];
              let (slot, mask) = high[i];
              words[i] = value as u32;
              if mask != 0 {
                words[slot as usize] = (value >> 32) as u32;
              }
            }
          },
          QueryChunk::Wide(_) => unreachable!(),
        }
        Ok(())
      },
    }
  }

  /// Reserve and append one already-completed row (inputs + outputs together)
  /// from pre-canonicalized `u64` slices. Used by pure-leaf sound execution to
  /// avoid a separate `finish` write pass and post-hoc `DynamicChunks` widening.
  #[cfg(feature = "native")]
  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)]
  fn push_row_with_output_u64s<const N: usize, const M: usize>(
    &mut self,
    in_canon: &[u64; N],
    in_args: &[B::Element; N],
    out_canon: &[u64; M],
    out_args: &[B::Element; M],
  ) -> Result<(), StorageError> {
    match self.columns.kind {
      StorageKind::Wide => {
        self.wide.reserve(&self.budget)?;
        let dst = self.wide.push_row(self.field.zero());
        dst[..N].copy_from_slice(in_args);
        dst[N..N + M].copy_from_slice(out_args);
        Ok(())
      },
      StorageKind::AllNarrow => {
        let mut overflow = 0u64;
        for &w in in_canon {
          overflow |= w >> 32;
        }
        for &w in out_canon {
          overflow |= w >> 32;
        }
        if overflow != 0 {
          return Err(StorageError::Invalid(NARROW_OVERFLOW));
        }
        self.packed.reserve(&self.budget)?;
        let words = self.packed.push_row(0);
        for i in 0..N {
          words[i] = in_canon[i] as u32;
        }
        for i in 0..M {
          words[N + i] = out_canon[i] as u32;
        }
        Ok(())
      },
      StorageKind::DynamicWide => {
        let mut hi = 0u64;
        for &w in in_canon {
          hi |= w;
        }
        for &w in out_canon {
          hi |= w;
        }
        self.dynamic.reserve_for_push((hi >> 32) != 0, &self.budget)?;
        let stride = self.stride;
        let (chunk, at) = self.dynamic.push_zero_row();
        match chunk {
          QueryChunk::Narrow(v) => {
            let base = at * stride;
            let dst = &mut v[base..base + N + M];
            for i in 0..N {
              dst[i] = in_canon[i] as u32;
            }
            for i in 0..M {
              dst[N + i] = out_canon[i] as u32;
            }
          },
          QueryChunk::Wide(v) => {
            let base = at * stride;
            v[base..base + N].copy_from_slice(in_canon);
            v[base + N..base + N + M].copy_from_slice(out_canon);
          },
          QueryChunk::Mixed(_) => unreachable!(),
        }
        Ok(())
      },
      StorageKind::DynamicMixed => {
        let high = &self.columns.high[..N + M];
        let mut overflow = 0u64;
        let mut wide_bits = 0u64;
        for i in 0..N {
          let hi32 = in_canon[i] >> 32;
          if high[i].1 == 0 {
            overflow |= hi32;
          } else {
            wide_bits |= hi32;
          }
        }
        for i in 0..M {
          let hi32 = out_canon[i] >> 32;
          if high[N + i].1 == 0 {
            overflow |= hi32;
          } else {
            wide_bits |= hi32;
          }
        }
        if overflow != 0 {
          return Err(StorageError::Invalid(NARROW_OVERFLOW));
        }
        self.dynamic.reserve_for_push(wide_bits != 0, &self.budget)?;
        let stride = self.stride;
        let packed_words = self.columns.words;
        let (chunk, at) = self.dynamic.push_zero_row();
        match chunk {
          QueryChunk::Narrow(v) => {
            let base = at * stride;
            let dst = &mut v[base..base + N + M];
            for i in 0..N {
              dst[i] = in_canon[i] as u32;
            }
            for i in 0..M {
              dst[N + i] = out_canon[i] as u32;
            }
          },
          QueryChunk::Mixed(v) => {
            let words = &mut v[at * packed_words..(at + 1) * packed_words];
            for i in 0..N {
              let value = in_canon[i];
              let (slot, mask) = high[i];
              words[i] = value as u32;
              if mask != 0 {
                words[slot as usize] = (value >> 32) as u32;
              }
            }
            for i in 0..M {
              let value = out_canon[i];
              let (slot, mask) = high[N + i];
              words[N + i] = value as u32;
              if mask != 0 {
                words[slot as usize] = (value >> 32) as u32;
              }
            }
          },
          QueryChunk::Wide(_) => unreachable!(),
        }
        Ok(())
      },
    }
  }

  /// Reserve and append one pending row from field elements `args`.
  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)]
  fn push_row_elements(
    &mut self,
    args: &[B::Element],
  ) -> Result<(), StorageError> {
    let field = self.field;
    match self.columns.kind {
      StorageKind::Wide => {
        self.wide.reserve(&self.budget)?;
        self.wide.push_padded(args, field.zero());
        Ok(())
      },
      StorageKind::AllNarrow => {
        let mut stack_buf = [0u32; 32];
        if args.len() <= stack_buf.len() {
          let mut overflow = 0u64;
          for (i, &arg) in args.iter().enumerate() {
            let v = field
              .try_to_u64(arg)
              .map_err(|_err| StorageError::Invalid(NARROW_OVERFLOW))?;
            stack_buf[i] = v as u32;
            overflow |= v >> 32;
          }
          if overflow != 0 {
            return Err(StorageError::Invalid(NARROW_OVERFLOW));
          }
          self.packed.reserve(&self.budget)?;
          let words = self.packed.push_row(0);
          words[..args.len()].copy_from_slice(&stack_buf[..args.len()]);
          return Ok(());
        }
        self.packed.reserve(&self.budget)?;
        let words = self.packed.push_row(0);
        let mut overflow = 0u64;
        for (&arg, dst) in args.iter().zip(&mut words[..args.len()]) {
          let Ok(v) = field.try_to_u64(arg) else {
            self.packed.pop();
            return Err(StorageError::Invalid(NARROW_OVERFLOW));
          };
          *dst = v as u32;
          overflow |= v >> 32;
        }
        if overflow != 0 {
          self.packed.pop();
          return Err(StorageError::Invalid(NARROW_OVERFLOW));
        }
        Ok(())
      },
      StorageKind::DynamicWide => {
        let mut wide = false;
        for &arg in args {
          let v = field
            .try_to_u64(arg)
            .map_err(|_err| StorageError::Invalid(NARROW_OVERFLOW))?;
          if v >> 32 != 0 {
            wide = true;
          }
        }
        self.dynamic.reserve_for_push(wide, &self.budget)?;
        let stride = self.stride;
        let (chunk, at) = self.dynamic.push_zero_row();
        match chunk {
          QueryChunk::Narrow(v) => {
            let dst = &mut v[at * stride..at * stride + args.len()];
            for (d, &arg) in dst.iter_mut().zip(args) {
              *d = field.try_to_u64(arg).unwrap() as u32;
            }
          },
          QueryChunk::Wide(v) => {
            let dst = &mut v[at * stride..at * stride + args.len()];
            for (d, &arg) in dst.iter_mut().zip(args) {
              *d = field.try_to_u64(arg).unwrap();
            }
          },
          QueryChunk::Mixed(_) => unreachable!(),
        }
        Ok(())
      },
      StorageKind::DynamicMixed => {
        let high = &self.columns.high[..args.len()];
        let mut overflow = 0u64;
        let mut wide_bits = 0u64;
        for (&arg, &(_, mask)) in args.iter().zip(high) {
          let v = field
            .try_to_u64(arg)
            .map_err(|_err| StorageError::Invalid(NARROW_OVERFLOW))?;
          let hi32 = v >> 32;
          if mask == 0 {
            overflow |= hi32;
          } else {
            wide_bits |= hi32;
          }
        }
        if overflow != 0 {
          return Err(StorageError::Invalid(NARROW_OVERFLOW));
        }
        self.dynamic.reserve_for_push(wide_bits != 0, &self.budget)?;
        let stride = self.stride;
        let packed_words = self.columns.words;
        let (chunk, at) = self.dynamic.push_zero_row();
        match chunk {
          QueryChunk::Narrow(v) => {
            let dst = &mut v[at * stride..at * stride + args.len()];
            for (d, &arg) in dst.iter_mut().zip(args) {
              *d = field.try_to_u64(arg).unwrap() as u32;
            }
          },
          QueryChunk::Mixed(v) => {
            let words = &mut v[at * packed_words..(at + 1) * packed_words];
            for ((i, &arg), &(slot, mask)) in args.iter().enumerate().zip(high)
            {
              let val = field.try_to_u64(arg).unwrap();
              words[i] = val as u32;
              if mask != 0 {
                words[slot as usize] = (val >> 32) as u32;
              }
            }
          },
          QueryChunk::Wide(_) => unreachable!(),
        }
        Ok(())
      },
    }
  }

  #[inline(always)]
  fn pop_last_row(&mut self) {
    match self.columns.kind {
      StorageKind::Wide => self.wide.pop(),
      StorageKind::AllNarrow => self.packed.pop(),
      StorageKind::DynamicWide | StorageKind::DynamicMixed => {
        self.dynamic.pop()
      },
    }
  }

  /// Write outputs into pending `row`, validating `u32` columns and widening
  /// the row's chunk if a `Field` output exceeds `u32::MAX`.
  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)]
  fn write_outputs(
    &mut self,
    row: usize,
    output: &[B::Element],
  ) -> Result<(), StorageError> {
    let field = self.field;
    match self.columns.kind {
      StorageKind::Wide => {
        self.wide.row_mut(row)[self.input_width..].copy_from_slice(output);
        Ok(())
      },
      StorageKind::AllNarrow => {
        let words = self.packed.row_mut(row);
        let mut overflow = 0u64;
        for (&value, dst) in output
          .iter()
          .zip(&mut words[self.input_width..self.input_width + output.len()])
        {
          let value = field
            .try_to_u64(value)
            .map_err(|_err| StorageError::Invalid(NARROW_OVERFLOW))?;
          *dst = value as u32;
          overflow |= value >> 32;
        }
        if overflow == 0 {
          Ok(())
        } else {
          Err(StorageError::Invalid(NARROW_OVERFLOW))
        }
      },
      StorageKind::DynamicWide => {
        let stride = self.stride;
        let inp = self.input_width;
        let mut buf = [0u64; 32];
        if output.len() <= buf.len() {
          let mut hi = 0u64;
          for (i, &val) in output.iter().enumerate() {
            let w = field
              .try_to_u64(val)
              .map_err(|_err| StorageError::Invalid(NARROW_OVERFLOW))?;
            buf[i] = w;
            hi |= w;
          }
          if hi >> 32 != 0 {
            self.dynamic.ensure_wide_row(row, &self.budget)?;
          }
          let (chunk, at) = self.dynamic.row_chunk_mut(row);
          match chunk {
            QueryChunk::Narrow(v) => {
              let dst =
                &mut v[at * stride + inp..at * stride + inp + output.len()];
              for (i, d) in dst.iter_mut().enumerate() {
                *d = buf[i] as u32;
              }
            },
            QueryChunk::Wide(v) => {
              let dst =
                &mut v[at * stride + inp..at * stride + inp + output.len()];
              dst.copy_from_slice(&buf[..output.len()]);
            },
            QueryChunk::Mixed(_) => unreachable!(),
          }
          return Ok(());
        }
        let mut hi = 0u64;
        for &val in output {
          let w = field
            .try_to_u64(val)
            .map_err(|_err| StorageError::Invalid(NARROW_OVERFLOW))?;
          hi |= w;
        }
        if hi >> 32 != 0 {
          self.dynamic.ensure_wide_row(row, &self.budget)?;
        }
        let (chunk, at) = self.dynamic.row_chunk_mut(row);
        match chunk {
          QueryChunk::Narrow(v) => {
            let dst =
              &mut v[at * stride + inp..at * stride + inp + output.len()];
            for (d, &val) in dst.iter_mut().zip(output) {
              *d = field.try_to_u64(val).unwrap() as u32;
            }
          },
          QueryChunk::Wide(v) => {
            let dst =
              &mut v[at * stride + inp..at * stride + inp + output.len()];
            for (d, &val) in dst.iter_mut().zip(output) {
              *d = field.try_to_u64(val).unwrap();
            }
          },
          QueryChunk::Mixed(_) => unreachable!(),
        }
        Ok(())
      },
      StorageKind::DynamicMixed => {
        let stride = self.stride;
        let inp = self.input_width;
        let packed_words = self.columns.words;
        let high = &self.columns.high[inp..inp + output.len()];
        let mut buf = [0u64; 32];
        if output.len() <= buf.len() {
          let mut overflow = 0u64;
          let mut wide_bits = 0u64;
          for (i, (&val, &(_, mask))) in output.iter().zip(high).enumerate() {
            let w = field
              .try_to_u64(val)
              .map_err(|_err| StorageError::Invalid(NARROW_OVERFLOW))?;
            buf[i] = w;
            let hi32 = w >> 32;
            if mask == 0 {
              overflow |= hi32;
            } else {
              wide_bits |= hi32;
            }
          }
          if overflow != 0 {
            return Err(StorageError::Invalid(NARROW_OVERFLOW));
          }
          if wide_bits != 0 {
            self.dynamic.ensure_wide_row(row, &self.budget)?;
          }
          let (chunk, at) = self.dynamic.row_chunk_mut(row);
          match chunk {
            QueryChunk::Narrow(v) => {
              let dst =
                &mut v[at * stride + inp..at * stride + inp + output.len()];
              for (i, d) in dst.iter_mut().enumerate() {
                *d = buf[i] as u32;
              }
            },
            QueryChunk::Mixed(v) => {
              let words = &mut v[at * packed_words..(at + 1) * packed_words];
              for (i, &(slot, mask)) in high.iter().enumerate() {
                let val = buf[i];
                words[inp + i] = val as u32;
                if mask != 0 {
                  words[slot as usize] = (val >> 32) as u32;
                }
              }
            },
            QueryChunk::Wide(_) => unreachable!(),
          }
          return Ok(());
        }
        let mut overflow = 0u64;
        let mut wide_bits = 0u64;
        for (&val, &(_, mask)) in output.iter().zip(high) {
          let w = field
            .try_to_u64(val)
            .map_err(|_err| StorageError::Invalid(NARROW_OVERFLOW))?;
          let hi32 = w >> 32;
          if mask == 0 {
            overflow |= hi32;
          } else {
            wide_bits |= hi32;
          }
        }
        if overflow != 0 {
          return Err(StorageError::Invalid(NARROW_OVERFLOW));
        }
        if wide_bits != 0 {
          self.dynamic.ensure_wide_row(row, &self.budget)?;
        }
        let (chunk, at) = self.dynamic.row_chunk_mut(row);
        match chunk {
          QueryChunk::Narrow(v) => {
            let dst =
              &mut v[at * stride + inp..at * stride + inp + output.len()];
            for (d, &val) in dst.iter_mut().zip(output) {
              *d = field.try_to_u64(val).unwrap() as u32;
            }
          },
          QueryChunk::Mixed(v) => {
            let words = &mut v[at * packed_words..(at + 1) * packed_words];
            for ((i, &val), &(slot, mask)) in
              output.iter().enumerate().zip(high)
            {
              let w = field.try_to_u64(val).unwrap();
              words[inp + i] = w as u32;
              if mask != 0 {
                words[slot as usize] = (w >> 32) as u32;
              }
            }
          },
          QueryChunk::Wide(_) => unreachable!(),
        }
        Ok(())
      },
    }
  }

  /// Fixed-width variant of [`Self::write_outputs`] for native `finish::<M>`,
  /// keeping stack buffers sized to `M` and letting LLVM fully unroll small
  /// outputs (`M = 1..4`).
  #[cfg(feature = "native")]
  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)]
  fn write_outputs_fixed<const M: usize>(
    &mut self,
    row: usize,
    output: &[B::Element; M],
  ) -> Result<(), StorageError>
  where
    B: FieldBackend<Word = u64>,
  {
    let field = self.field;
    match self.columns.kind {
      StorageKind::Wide => {
        self.wide.row_mut(row)[self.input_width..].copy_from_slice(output);
        Ok(())
      },
      StorageKind::AllNarrow => {
        let words = self.packed.row_mut(row);
        let dst = &mut words[self.input_width..self.input_width + M];
        let mut overflow = 0u64;
        for i in 0..M {
          let value = field.to_u64(output[i]);
          dst[i] = value as u32;
          overflow |= value >> 32;
        }
        if overflow == 0 {
          Ok(())
        } else {
          Err(StorageError::Invalid(NARROW_OVERFLOW))
        }
      },
      StorageKind::DynamicWide => {
        let stride = self.stride;
        let inp = self.input_width;
        let mut buf = [0u64; M];
        let mut hi = 0u64;
        for i in 0..M {
          let w = field.to_u64(output[i]);
          buf[i] = w;
          hi |= w;
        }
        if hi >> 32 != 0 {
          self.dynamic.ensure_wide_row(row, &self.budget)?;
        }
        let (chunk, at) = self.dynamic.row_chunk_mut(row);
        match chunk {
          QueryChunk::Narrow(v) => {
            let dst = &mut v[at * stride + inp..at * stride + inp + M];
            for i in 0..M {
              dst[i] = buf[i] as u32;
            }
          },
          QueryChunk::Wide(v) => {
            v[at * stride + inp..at * stride + inp + M].copy_from_slice(&buf);
          },
          QueryChunk::Mixed(_) => unreachable!(),
        }
        Ok(())
      },
      StorageKind::DynamicMixed => {
        let stride = self.stride;
        let inp = self.input_width;
        let packed_words = self.columns.words;
        let high = &self.columns.high[inp..inp + M];
        let mut buf = [0u64; M];
        let mut overflow = 0u64;
        let mut wide_bits = 0u64;
        for i in 0..M {
          let w = field.to_u64(output[i]);
          buf[i] = w;
          let hi32 = w >> 32;
          if high[i].1 == 0 {
            overflow |= hi32;
          } else {
            wide_bits |= hi32;
          }
        }
        if overflow != 0 {
          return Err(StorageError::Invalid(NARROW_OVERFLOW));
        }
        if wide_bits != 0 {
          self.dynamic.ensure_wide_row(row, &self.budget)?;
        }
        let (chunk, at) = self.dynamic.row_chunk_mut(row);
        match chunk {
          QueryChunk::Narrow(v) => {
            let dst = &mut v[at * stride + inp..at * stride + inp + M];
            for i in 0..M {
              dst[i] = buf[i] as u32;
            }
          },
          QueryChunk::Mixed(v) => {
            let words = &mut v[at * packed_words..(at + 1) * packed_words];
            for i in 0..M {
              let val = buf[i];
              let (slot, mask) = high[i];
              words[inp + i] = val as u32;
              if mask != 0 {
                words[slot as usize] = (val >> 32) as u32;
              }
            }
          },
          QueryChunk::Wide(_) => unreachable!(),
        }
        Ok(())
      },
    }
  }

  /// Write `row`'s inputs, then its outputs, as canonical words into
  /// `out`, which is the table's stride long.
  #[cfg(feature = "cuda")]
  #[inline(always)]
  pub(crate) fn row_words(&self, row: usize, out: &mut [u64])
  where
    B: FieldBackend<Word = u64>,
  {
    debug_assert!(self.static_map.is_none());
    if self.columns.kind != StorageKind::Wide {
      self.unpack(row, 0, out, |value| value);
    } else {
      for (out, &value) in out.iter_mut().zip(self.wide.row(row)) {
        *out = self.field.to_u64(value);
      }
    }
  }

  /// Write `row`'s inputs, then its outputs, into `out`, which is the
  /// table's input and output widths long.
  #[inline(always)]
  pub(crate) fn read_row(&self, row: usize, out: &mut [B::Element]) {
    if let Some(map) = &self.static_map {
      let (input, output) = out.split_at_mut(self.input_width);
      input.copy_from_slice(map.binding.input(row));
      output.copy_from_slice(map.binding.output(row));
      return;
    }
    if self.columns.kind != StorageKind::Wide {
      let field = self.field;
      self.unpack(row, 0, out, |value| field.from_canonical_u64(value));
    } else {
      out.copy_from_slice(self.wide.row(row));
    }
  }

  /// Write `row`'s outputs into `out`, which is the output width long.
  #[inline(always)]
  pub(crate) fn read_output(&self, row: usize, out: &mut [B::Element]) {
    if let Some(map) = &self.static_map {
      out.copy_from_slice(map.binding.output(row));
      return;
    }
    if self.columns.kind != StorageKind::Wide {
      let field = self.field;
      self.unpack(row, self.input_width, out, |value| {
        field.from_canonical_u64(value)
      });
    } else {
      out.copy_from_slice(&self.wide.row(row)[self.input_width..]);
    }
  }

  /// Fixed-width output read for non-map function tables, skipping the
  /// `static_map` branch and exposing constant length `M` to the optimizer.
  #[cfg(feature = "native")]
  #[inline(always)]
  pub(crate) fn read_output_fixed<const M: usize>(
    &self,
    row: usize,
    out: &mut [B::Element; M],
  ) {
    debug_assert!(self.static_map.is_none());
    debug_assert_eq!(M, self.output_width);
    let field = self.field;
    let inp = self.input_width;
    match self.columns.kind {
      StorageKind::Wide => {
        out.copy_from_slice(&self.wide.row(row)[inp..inp + M]);
      },
      StorageKind::AllNarrow => {
        let words = &self.packed.row(row)[inp..inp + M];
        for i in 0..M {
          out[i] = field.from_canonical_u64(u64::from(words[i]));
        }
      },
      StorageKind::DynamicWide | StorageKind::DynamicMixed => {
        let (chunk, at) = self.dynamic.row_chunk(row);
        match chunk {
          QueryChunk::Narrow(v) => {
            let base = at * self.stride + inp;
            let words = &v[base..base + M];
            for i in 0..M {
              out[i] = field.from_canonical_u64(u64::from(words[i]));
            }
          },
          QueryChunk::Wide(v) => {
            let base = at * self.stride + inp;
            let words = &v[base..base + M];
            for i in 0..M {
              out[i] = field.from_canonical_u64(words[i]);
            }
          },
          QueryChunk::Mixed(v) => {
            let words =
              &v[at * self.columns.words..(at + 1) * self.columns.words];
            let high = &self.columns.high[inp..inp + M];
            for i in 0..M {
              let (slot, mask) = high[i];
              let val = u64::from(words[inp + i])
                | (u64::from(words[slot as usize] & mask) << 32);
              out[i] = field.from_canonical_u64(val);
            }
          },
        }
      },
    }
  }

  /// `row`'s inputs, when stored as field elements (or held by a map).
  #[inline(always)]
  fn stored_input(&self, row: usize) -> Option<&[B::Element]> {
    if let Some(map) = &self.static_map {
      return Some(map.binding.input(row));
    }
    (self.columns.kind == StorageKind::Wide)
      .then(|| &self.wide.row(row)[..self.input_width])
  }

  /// `row`'s outputs, when stored as field elements (or held by a map).
  #[inline(always)]
  fn stored_output(&self, row: usize) -> Option<&[B::Element]> {
    if let Some(map) = &self.static_map {
      return Some(map.binding.output(row));
    }
    (self.columns.kind == StorageKind::Wide)
      .then(|| &self.wide.row(row)[self.input_width..])
  }

  /// `row`'s inputs, borrowed when stored as field elements and otherwise
  /// decoded into `buffer`.
  #[inline(always)]
  pub(crate) fn input_in<'a>(
    &'a self,
    row: usize,
    buffer: &'a mut Vec<B::Element>,
  ) -> &'a [B::Element] {
    if let Some(input) = self.stored_input(row) {
      return input;
    }
    let field = self.field;
    buffer.resize(self.input_width, field.zero());
    self.unpack(row, 0, buffer, |value| field.from_canonical_u64(value));
    buffer
  }

  /// `row`'s outputs, borrowed when stored as field elements and otherwise
  /// decoded into `buffer`.
  #[inline(always)]
  pub(crate) fn output_in<'a>(
    &'a self,
    row: usize,
    buffer: &'a mut Vec<B::Element>,
  ) -> &'a [B::Element] {
    if let Some(output) = self.stored_output(row) {
      return output;
    }
    let field = self.field;
    buffer.resize(self.output_width, field.zero());
    self.unpack(row, self.input_width, buffer, |value| {
      field.from_canonical_u64(value)
    });
    buffer
  }

  /// `row`'s inputs, decoded when packed.
  pub(crate) fn input(&self, row: usize) -> Cow<'_, [B::Element]> {
    match self.stored_input(row) {
      Some(input) => Cow::Borrowed(input),
      None => {
        let mut buffer = vec![];
        self.input_in(row, &mut buffer);
        Cow::Owned(buffer)
      },
    }
  }

  /// `row`'s outputs and count, decoded when packed.
  pub(crate) fn output(&self, row: usize) -> QueryOutputRef<'_, B::Element> {
    let multiplicity = self.count(row);
    let output = match self.stored_output(row) {
      Some(output) => Cow::Borrowed(output),
      None => {
        let mut buffer = vec![];
        self.output_in(row, &mut buffer);
        Cow::Owned(buffer)
      },
    };
    QueryOutputRef { output, multiplicity }
  }

  /// Whether stored `row`'s inputs equal canonical `canon` words.
  #[cfg(feature = "native")]
  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)] // Both halves are compared.
  fn matches_u64<const N: usize>(&self, row: usize, canon: &[u64; N]) -> bool
  where
    B: FieldBackend<Word = u64>,
  {
    match self.columns.kind {
      StorageKind::Wide => {
        let stored = self.wide.row(row);
        for i in 0..N {
          if self.field.to_u64(stored[i]) != canon[i] {
            return false;
          }
        }
        true
      },
      StorageKind::AllNarrow => {
        let words = self.packed.row(row);
        for i in 0..N {
          if canon[i] != u64::from(words[i]) {
            return false;
          }
        }
        true
      },
      StorageKind::DynamicWide | StorageKind::DynamicMixed => {
        let (chunk, at) = self.dynamic.row_chunk(row);
        match chunk {
          QueryChunk::Narrow(v) => {
            let words = &v[at * self.stride..at * self.stride + N];
            for i in 0..N {
              if canon[i] != u64::from(words[i]) {
                return false;
              }
            }
            true
          },
          QueryChunk::Wide(v) => {
            let words = &v[at * self.stride..at * self.stride + N];
            for i in 0..N {
              if canon[i] != words[i] {
                return false;
              }
            }
            true
          },
          QueryChunk::Mixed(v) => {
            let words =
              &v[at * self.columns.words..(at + 1) * self.columns.words];
            let high = &self.columns.high[..N];
            for i in 0..N {
              let value = canon[i];
              let (slot, mask) = high[i];
              if words[i] != value as u32
                || (words[slot as usize] & mask) != (value >> 32) as u32
              {
                return false;
              }
            }
            true
          },
        }
      },
    }
  }

  /// Whether stored `row`'s inputs equal `args`, which has the input width.
  /// An argument of 2^32 or more in a `u32` column matches no row, since
  /// its high word is compared with zero.
  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)] // Both halves are compared.
  fn matches(&self, row: usize, args: &[B::Element]) -> bool {
    match self.columns.kind {
      StorageKind::Wide => self.wide.row(row)[..self.input_width] == *args,
      StorageKind::AllNarrow => {
        let words = self.packed.row(row);
        for (&arg, &low) in args.iter().zip(words) {
          let Ok(value) = self.field.try_to_u64(arg) else {
            return false;
          };
          if value != u64::from(low) {
            return false;
          }
        }
        true
      },
      StorageKind::DynamicWide | StorageKind::DynamicMixed => {
        let (chunk, at) = self.dynamic.row_chunk(row);
        match chunk {
          QueryChunk::Narrow(v) => {
            let words = &v[at * self.stride..at * self.stride + args.len()];
            for (&arg, &low) in args.iter().zip(words) {
              let Ok(value) = self.field.try_to_u64(arg) else {
                return false;
              };
              if value != u64::from(low) {
                return false;
              }
            }
            true
          },
          QueryChunk::Wide(v) => {
            let words = &v[at * self.stride..at * self.stride + args.len()];
            for (&arg, &word) in args.iter().zip(words) {
              let Ok(value) = self.field.try_to_u64(arg) else {
                return false;
              };
              if value != word {
                return false;
              }
            }
            true
          },
          QueryChunk::Mixed(v) => {
            let words =
              &v[at * self.columns.words..(at + 1) * self.columns.words];
            let high = &self.columns.high[..args.len()];
            for ((&arg, &low), &(slot, mask)) in
              args.iter().zip(words).zip(high)
            {
              // A value beyond 64 bits was never packed, so it matches no row.
              let Ok(value) = self.field.try_to_u64(arg) else {
                return false;
              };
              if low != value as u32
                || (words[slot as usize] & mask) != (value >> 32) as u32
              {
                return false;
              }
            }
            true
          },
        }
      },
    }
  }

  #[inline(always)]
  fn direct_page_state(&self, key: usize) -> Option<u32> {
    if key >= DIRECT_MAX_KEY {
      return None;
    }
    let page = key >> DIRECT_PAGE_SHIFT;
    Some(self.direct_pages.get(page).copied().unwrap_or(PAGE_UNALLOCATED))
  }

  #[inline(always)]
  fn allow_new_direct_page(&self, row: usize, page: usize) -> bool {
    let allocated = self.direct_data.len();
    page < DIRECT_LOW_PAGES
      || allocated < DIRECT_MIN_PAGES
      || allocated.saturating_mul(DIRECT_PAGE_SIZE)
        <= row.saturating_mul(DIRECT_MAX_SPARSITY)
  }

  /// Read the single canonical `u64` input word of stored `row` for one-time
  /// `direct_u24` backfill (`self.input_width == 1`).
  #[cfg_attr(not(feature = "native"), allow(dead_code))]
  fn row_input_u64(&self, row: usize) -> Option<u64> {
    debug_assert_eq!(self.input_width, 1);
    match self.columns.kind {
      StorageKind::Wide => self.field.try_to_u64(self.wide.row(row)[0]).ok(),
      StorageKind::AllNarrow => Some(u64::from(self.packed.row(row)[0])),
      StorageKind::DynamicWide | StorageKind::DynamicMixed => {
        let mut word = [0u64; 1];
        self.unpack(row, 0, &mut word, |v| v);
        Some(word[0])
      },
    }
  }

  /// Opportunistically promote a massive unary (`N == 1`) table with dense
  /// `< 2^24` keys (e.g. `check_u56`, `divmod_256_56`) to a flat hugepage-
  /// backed `64 MiB` `direct_u24` LUT once it crosses `DIRECT_U24_PROMOTE_ROWS`.
  /// Fails silently (staying on `direct_pages` + `index`) if the record budget
  /// cannot admit the `64 MiB` allocation.
  #[cold]
  #[inline(never)]
  #[cfg_attr(not(feature = "native"), allow(dead_code))]
  fn maybe_promote_direct_u24(&mut self) {
    if self.input_width != 1
      || self.index_dropped
      || self.direct_u24_checked
      || !self.direct_u24.is_empty()
    {
      return;
    }
    self.direct_u24_checked = true;
    let rows = self.rows_len();
    let mut small_count = 0usize;
    for r in 0..rows {
      if let Some(k) = self.row_input_u64(r)
        && k < DIRECT_U24_SLOTS as u64
      {
        small_count += 1;
      }
    }
    if small_count < DIRECT_U24_MIN_SMALL_ROWS {
      return;
    }
    if self.budget.resize(&mut self.direct_u24, DIRECT_U24_SLOTS).is_err() {
      return;
    }
    self.direct_u24.resize(DIRECT_U24_SLOTS, u32::MAX);
    crate::index::advise_hugepages_slice(&self.direct_u24);
    for r in 0..rows {
      if let Some(k) = self.row_input_u64(r)
        && k < DIRECT_U24_SLOTS as u64
      {
        #[allow(clippy::cast_possible_truncation)]
        {
          // SAFETY: `k < DIRECT_U24_SLOTS == self.direct_u24.len()`.
          unsafe {
            *self.direct_u24.get_unchecked_mut(k as usize) = r as u32;
          }
        }
      }
    }
  }

  #[cfg(feature = "native")]
  #[inline(always)]
  pub(crate) fn has_direct_u8_pair(&self) -> bool {
    !self.direct_u8_pair.is_empty()
  }

  #[cfg(feature = "native")]
  #[inline(always)]
  fn prefetch_meta(&self, row: usize) {
    crate::index::prefetch(&raw const self.meta.row(row)[0]);
  }

  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)]
  fn direct_u8_pair_slot(a: u64, b: u64) -> Option<usize> {
    ((a | b) < 256).then_some(((a as usize) << 8) | (b as usize))
  }

  /// Read the first two canonical `u64` input words of stored `row` for
  /// one-time `direct_u8_pair` backfill (`self.input_width == 2`).
  fn row_input_pair_u64(&self, row: usize) -> Option<(u64, u64)> {
    debug_assert_eq!(self.input_width, 2);
    match self.columns.kind {
      StorageKind::Wide => {
        let words = self.wide.row(row);
        Some((
          self.field.try_to_u64(words[0]).ok()?,
          self.field.try_to_u64(words[1]).ok()?,
        ))
      },
      StorageKind::AllNarrow => {
        let words = self.packed.row(row);
        Some((u64::from(words[0]), u64::from(words[1])))
      },
      StorageKind::DynamicWide | StorageKind::DynamicMixed => {
        let mut pair = [0u64; 2];
        self.unpack(row, 0, &mut pair, |v| v);
        Some((pair[0], pair[1]))
      },
    }
  }

  /// Opportunistically promote a dense small-domain `N == 2` table to a flat
  /// `256 KiB` L2 direct-LUT after seeing `DIRECT_U8_PAIR_THRESHOLD` distinct
  /// `(a | b) < 256` keys within the first `DIRECT_U8_PAIR_MAX_BACKFILL_ROWS`
  /// rows. Fails silently (staying on `self.index`) if the record budget cannot
  /// admit the `256 KiB` allocation.
  #[cold]
  #[inline(never)]
  fn maybe_promote_direct_u8_pair(&mut self) {
    if self.input_width != 2
      || self.index_dropped
      || !self.direct_u8_pair.is_empty()
      || self.direct_u8_pair_small_rows == DIRECT_U8_PAIR_DISABLED
    {
      return;
    }
    let rows = self.rows_len();
    if rows > DIRECT_U8_PAIR_MAX_BACKFILL_ROWS {
      self.direct_u8_pair_small_rows = DIRECT_U8_PAIR_DISABLED;
      return;
    }
    self.direct_u8_pair_small_rows += 1;
    if self.direct_u8_pair_small_rows < DIRECT_U8_PAIR_THRESHOLD
      || usize::from(self.direct_u8_pair_small_rows).saturating_mul(2) < rows
    {
      return;
    }
    if self.budget.resize(&mut self.direct_u8_pair, DIRECT_U8_PAIR_SLOTS).is_err()
    {
      self.direct_u8_pair_small_rows = DIRECT_U8_PAIR_DISABLED;
      return;
    }
    self.direct_u8_pair.resize(DIRECT_U8_PAIR_SLOTS, DirectU8PairSlot::EMPTY);
    for r in 0..rows {
      if let Some((a, b)) = self.row_input_pair_u64(r)
        && let Some(slot) = Self::direct_u8_pair_slot(a, b)
      {
        let mut out0 = u32::MAX;
        if self.output_width == 1 && self.meta.row(r)[0] != 0 {
          let mut out_val = [self.field.zero(); 1];
          self.read_output(r, &mut out_val);
          if let Ok(v) = self.field.try_to_u64(out_val[0])
            && v < u64::from(u32::MAX)
          {
            #[allow(clippy::cast_possible_truncation)]
            {
              out0 = v as u32;
            }
          }
        }
        #[allow(clippy::cast_possible_truncation)]
        {
          self.direct_u8_pair[slot] = DirectU8PairSlot { row: r as u32, out0 };
        }
      }
    }
  }

  #[cfg(feature = "native")]
  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)]
  fn remember_mru<const N: usize>(&mut self, canon: &[u64; N], row: usize) {
    if N == 1 {
      let r = row as u32;
      if self.mru_row[0] != r {
        self.mru_row[1] = self.mru_row[0];
        self.mru_k0[1] = self.mru_k0[0];
        self.mru_row[0] = r;
        self.mru_k0[0] = canon[0];
      }
    } else if N == 2 {
      let r = row as u32;
      if self.mru_row[0] != r {
        self.mru_row[1] = self.mru_row[0];
        self.mru_k0[1] = self.mru_k0[0];
        self.mru_k1[1] = self.mru_k1[0];
        self.mru_row[0] = r;
        self.mru_k0[0] = canon[0];
        self.mru_k1[0] = canon[1];
      }
    }
  }

  #[cfg(feature = "native")]
  #[inline(always)]
  fn match_mru<const N: usize>(&self, canon: &[u64; N]) -> Option<usize> {
    if N == 1 {
      if self.mru_row[0] != u32::MAX && self.mru_k0[0] == canon[0] {
        return Some(self.mru_row[0] as usize);
      }
      if self.mru_row[1] != u32::MAX && self.mru_k0[1] == canon[0] {
        return Some(self.mru_row[1] as usize);
      }
    } else if N == 2 {
      if self.mru_row[0] != u32::MAX
        && self.mru_k0[0] == canon[0]
        && self.mru_k1[0] == canon[1]
      {
        return Some(self.mru_row[0] as usize);
      }
      if self.mru_row[1] != u32::MAX
        && self.mru_k0[1] == canon[0]
        && self.mru_k1[1] == canon[1]
      {
        return Some(self.mru_row[1] as usize);
      }
    }
    None
  }

  /// Like [`Self::match_mru`], promoting an MRU[1] hit into MRU[0] so
  /// `self.mru_row[0]` always identifies the most recently accessed row.
  #[cfg(feature = "native")]
  #[inline(always)]
  fn match_mru_promote<const N: usize>(
    &mut self,
    canon: &[u64; N],
  ) -> Option<usize> {
    if N == 1 {
      if self.mru_row[0] != u32::MAX && self.mru_k0[0] == canon[0] {
        return Some(self.mru_row[0] as usize);
      }
      if self.mru_row[1] != u32::MAX && self.mru_k0[1] == canon[0] {
        let row = self.mru_row[1] as usize;
        self.mru_row.swap(0, 1);
        self.mru_k0.swap(0, 1);
        return Some(row);
      }
    } else if N == 2 {
      if self.mru_row[0] != u32::MAX
        && self.mru_k0[0] == canon[0]
        && self.mru_k1[0] == canon[1]
      {
        return Some(self.mru_row[0] as usize);
      }
      if self.mru_row[1] != u32::MAX
        && self.mru_k0[1] == canon[0]
        && self.mru_k1[1] == canon[1]
      {
        let row = self.mru_row[1] as usize;
        self.mru_row.swap(0, 1);
        self.mru_k0.swap(0, 1);
        self.mru_k1.swap(0, 1);
        return Some(row);
      }
    }
    None
  }

  /// Increment multiplicity and read honest depth of `self.mru_row[0]` for an
  /// immediately repeated identical call to a non-recursive function.
  #[cfg(feature = "native")]
  #[inline(always)]
  pub(crate) fn bump_mru0_and_depth(&mut self) -> Result<(usize, u64), HitError> {
    debug_assert_ne!(self.mru_row[0], u32::MAX);
    let row = self.mru_row[0] as usize;
    let height = self.bump_completed_and_depth(row)?;
    Ok((row, height))
  }

  #[cfg(feature = "native")]
  #[inline(always)]
  fn bump_completed_leaf(&mut self, row: usize) -> Result<(), HitError> {
    debug_assert!(self.static_map.is_none());
    let meta = self.meta.row_mut(row);
    let count = meta[0];
    if count == 0 {
      return Err(HitError::Pending);
    }
    let Some(next) = count.checked_add(1) else {
      return Err(HitError::Overflow);
    };
    meta[0] = next;
    Ok(())
  }

  #[inline(always)]
  pub(crate) fn lookup(&self, args: &[B::Element]) -> (u64, Option<usize>) {
    debug_assert!(
      self.static_map.is_none(),
      "static maps use their prepared row index"
    );
    if self.index_dropped {
      let hash = hash_words(self.field, args);
      if args.len() != self.input_width {
        return (hash, None);
      }
      let index = self.rebuilt_index.get_or_init(|| self.rebuild_index());
      let found = index.find(tag(hash), |row| self.matches(row as usize, args));
      return (hash, found.map(|row| row as usize));
    }
    if let [key] = args
      && self.input_width == 1
      && let Ok(key) = self.field.try_to_u64(*key)
      && let Ok(key) = usize::try_from(key)
    {
      if !self.direct_u24.is_empty() && key < DIRECT_U24_SLOTS {
        // SAFETY: `direct_u24` has `DIRECT_U24_SLOTS` entries when non-empty.
        let row = *unsafe { self.direct_u24.get_unchecked(key) };
        return if row != u32::MAX {
          (0, Some(row as usize))
        } else {
          (0, None)
        };
      }
      if let Some(state) = self.direct_page_state(key) {
        if state < PAGE_HASH_OWNED {
          let row = self.direct_data.row(state as usize)[key & DIRECT_PAGE_MASK];
          return if row != u32::MAX {
            (0, Some(row as usize))
          } else {
            (0, None)
          };
        }
        if state == PAGE_UNALLOCATED {
          return (0, None);
        }
      }
    }
    if let [k0, k1] = args
      && !self.direct_u8_pair.is_empty()
      && let (Ok(a), Ok(b)) =
        (self.field.try_to_u64(*k0), self.field.try_to_u64(*k1))
      && let Some(slot) = Self::direct_u8_pair_slot(a, b)
    {
      // SAFETY: `direct_u8_pair` always has `DIRECT_U8_PAIR_SLOTS` entries when non-empty.
      let row = unsafe { self.direct_u8_pair.get_unchecked(slot).row };
      return if row != u32::MAX {
        (0, Some(row as usize))
      } else {
        (0, None)
      };
    }
    let hash = hash_words(self.field, args);
    if args.len() != self.input_width {
      return (hash, None);
    }
    let found =
      self.index.find(tag(hash), |row| self.matches(row as usize, args));
    (hash, found.map(|row| row as usize))
  }

  /// Fixed-arity lookup for native tests: eliminates the paged-direct branch
  /// at compile time when `N != 1` and the flat `u8 × u8` LUT branch when `N != 2`.
  #[cfg(all(test, feature = "native"))]
  #[inline(always)]
  pub(crate) fn lookup_fixed<const N: usize>(
    &mut self,
    args: &[B::Element; N],
  ) -> (u64, Option<usize>)
  where
    B: FieldBackend<Word = u64>,
  {
    debug_assert!(
      self.static_map.is_none(),
      "static maps use their prepared row index"
    );
    debug_assert_eq!(N, self.input_width);
    let canon: [u64; N] = std::array::from_fn(|i| self.field.to_u64(args[i]));
    if N == 1
      && let Ok(key) = usize::try_from(canon[0])
    {
      if !self.direct_u24.is_empty() && key < DIRECT_U24_SLOTS {
        // SAFETY: `direct_u24` has `DIRECT_U24_SLOTS` entries when non-empty.
        let row = *unsafe { self.direct_u24.get_unchecked(key) };
        return if row != u32::MAX {
          (0, Some(row as usize))
        } else {
          (0, None)
        };
      }
      if let Some(state) = self.direct_page_state(key) {
        if state < PAGE_HASH_OWNED {
          let row = self.direct_data.row(state as usize)[key & DIRECT_PAGE_MASK];
          return if row != u32::MAX {
            (0, Some(row as usize))
          } else {
            (0, None)
          };
        }
        if state == PAGE_UNALLOCATED {
          return (0, None);
        }
      }
    }
    if N == 2
      && !self.direct_u8_pair.is_empty()
      && let Some(slot) = Self::direct_u8_pair_slot(canon[0], canon[1])
    {
      // SAFETY: `direct_u8_pair` always has `DIRECT_U8_PAIR_SLOTS` entries when non-empty.
      let row = unsafe { self.direct_u8_pair.get_unchecked(slot).row };
      return if row != u32::MAX {
        (0, Some(row as usize))
      } else {
        (0, None)
      };
    }
    let hash = hash_u64s(&canon);
    let found =
      self.index.find(tag(hash), |row| self.matches_u64(row as usize, &canon));
    (hash, found.map(|row| row as usize))
  }

  /// Fused lookup + hit-bump (+ optional output read) / miss-insert for native
  /// `begin` and `begin_or_read`: canonicalizes `args` once, checks the 1-entry
  /// L1 MRU cache (`N == 1 | 2`), inlines `matches_u64`, uses the 3-state paged
  /// direct index for `N == 1` and the flat `512 KiB` L2 direct-LUT (with
  /// inline scalar `out0` when `M == 1`) for small-domain `N == 2` tables, and
  /// inserts misses directly at the empty `(bucket, slot)` found during the
  /// probe without re-probing `RowIndex`.
  #[cfg(feature = "native")]
  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)]
  pub(crate) fn lookup_or_start_fixed<const N: usize, const M: usize>(
    &mut self,
    args: &[B::Element; N],
    output: Option<&mut [B::Element; M]>,
  ) -> FixedStep
  where
    B: FieldBackend<Word = u64>,
  {
    debug_assert!(self.static_map.is_none());
    debug_assert_eq!(N, self.input_width);
    debug_assert_eq!(M, self.output_width);
    let canon: [u64; N] = std::array::from_fn(|i| self.field.to_u64(args[i]));
    if N == 2
      && !self.direct_u8_pair.is_empty()
      && let Some(slot) = Self::direct_u8_pair_slot(canon[0], canon[1])
    {
      // SAFETY: `direct_u8_pair` always has `DIRECT_U8_PAIR_SLOTS` entries when non-empty.
      let entry = *unsafe { self.direct_u8_pair.get_unchecked(slot) };
      if entry.row != u32::MAX {
        let row = entry.row as usize;
        return match self.bump_completed_and_depth(row) {
          Ok(height) => {
            if let Some(out) = output {
              if M == 1 && entry.out0 != u32::MAX {
                out[0] = self.field.from_canonical_u64(u64::from(entry.out0));
              } else {
                self.read_output_fixed(row, out);
                if M == 1 {
                  let v = self.field.to_u64(out[0]);
                  if v < u64::from(u32::MAX) {
                    // SAFETY: `direct_u8_pair` has `DIRECT_U8_PAIR_SLOTS` entries.
                    unsafe {
                      self.direct_u8_pair.get_unchecked_mut(slot).out0 =
                        v as u32;
                    }
                  }
                }
              }
            }
            self.mru_row[0] = row as u32;
            self.mru_k0[0] = canon[0];
            self.mru_k1[0] = canon[1];
            FixedStep::Cached(row, height)
          },
          Err(e) => FixedStep::HitErr(e),
        };
      }
      return match self.start_direct_u8_pair_u64(slot, &canon, args) {
        Ok(row) => {
          self.mru_row[0] = row as u32;
          self.mru_k0[0] = canon[0];
          self.mru_k1[0] = canon[1];
          FixedStep::Started(row)
        },
        Err(e) => FixedStep::StorageErr(e),
      };
    }
    if let Some(row) = self.match_mru_promote(&canon) {
      return match self.bump_completed_and_depth(row) {
        Ok(height) => {
          if let Some(out) = output {
            self.read_output_fixed(row, out);
          }
          FixedStep::Cached(row, height)
        },
        Err(e) => FixedStep::HitErr(e),
      };
    }
    if N == 1
      && let Ok(key) = usize::try_from(canon[0])
    {
      if !self.direct_u24.is_empty() && key < DIRECT_U24_SLOTS {
        // SAFETY: `direct_u24` has `DIRECT_U24_SLOTS` entries when non-empty.
        let row = *unsafe { self.direct_u24.get_unchecked(key) };
        if row != u32::MAX {
          let row = row as usize;
          return match self.bump_completed_and_depth(row) {
            Ok(height) => {
              if let Some(out) = output {
                self.read_output_fixed(row, out);
              }
              self.remember_mru(&canon, row);
              FixedStep::Cached(row, height)
            },
            Err(e) => FixedStep::HitErr(e),
          };
        }
        return match self.start_direct_u24_u64(key, &canon, args) {
          Ok(row) => {
            self.remember_mru(&canon, row);
            FixedStep::Started(row)
          },
          Err(e) => FixedStep::StorageErr(e),
        };
      }
      if let Some(state) = self.direct_page_state(key) {
        if state < PAGE_HASH_OWNED {
          let slot = state as usize;
          let row = self.direct_data.row(slot)[key & DIRECT_PAGE_MASK];
          if row != u32::MAX {
            let row = row as usize;
            return match self.bump_completed_and_depth(row) {
              Ok(height) => {
                if let Some(out) = output {
                  self.read_output_fixed(row, out);
                }
                self.remember_mru(&canon, row);
                FixedStep::Cached(row, height)
              },
              Err(e) => FixedStep::HitErr(e),
            };
          }
          return match self.start_direct_slot_u64(slot, key, &canon, args) {
            Ok(row) => {
              self.remember_mru(&canon, row);
              if !self.direct_u24_checked && row + 1 == DIRECT_U24_PROMOTE_ROWS
              {
                self.maybe_promote_direct_u24();
              }
              FixedStep::Started(row)
            },
            Err(e) => FixedStep::StorageErr(e),
          };
        }
        if state == PAGE_UNALLOCATED {
          return match self.start_unallocated_direct_u64(key, &canon, args) {
            Ok(row) => {
              self.remember_mru(&canon, row);
              if !self.direct_u24_checked && row + 1 == DIRECT_U24_PROMOTE_ROWS
              {
                self.maybe_promote_direct_u24();
              }
              FixedStep::Started(row)
            },
            Err(e) => FixedStep::StorageErr(e),
          };
        }
      }
    }
    let hash = hash_u64s(&canon);
    let probe = self.index.find_or_slot(tag(hash), |row| {
      self.prefetch_meta(row as usize);
      self.matches_u64(row as usize, &canon)
    });
    match probe {
      Probe::Found(row) => {
        let row = row as usize;
        match self.bump_completed_and_depth(row) {
          Ok(height) => {
            if let Some(out) = output {
              self.read_output_fixed(row, out);
            }
            self.remember_mru(&canon, row);
            FixedStep::Cached(row, height)
          },
          Err(e) => FixedStep::HitErr(e),
        }
      },
      Probe::Empty { bucket, slot } => {
        match self.start_index_miss_u64(&canon, args, hash, bucket, slot) {
          Ok(row) => {
            self.remember_mru(&canon, row);
            if N == 1
              && !self.direct_u24_checked
              && row + 1 == DIRECT_U24_PROMOTE_ROWS
            {
              self.maybe_promote_direct_u24();
            }
            if N == 2
              && self.direct_u8_pair.is_empty()
              && self.direct_u8_pair_small_rows != DIRECT_U8_PAIR_DISABLED
              && (canon[0] | canon[1]) < 256
            {
              self.maybe_promote_direct_u8_pair();
            }
            FixedStep::Started(row)
          },
          Err(e) => FixedStep::StorageErr(e),
        }
      },
    }
  }

  /// Sound pure-leaf lookup: on a hit bumps multiplicity, optionally writes
  /// `output` when `READ_OUTPUT == true`, and returns `Ok(LeafProbe::Hit(row))`;
  /// on a miss returns the probed insertion location without mutating storage so
  /// the caller can compute `output` and commit the already-completed row in one
  /// shot via [`Self::insert_completed_leaf_u64`].
  #[cfg(feature = "native")]
  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)]
  pub(crate) fn lookup_or_prepare_leaf_fixed<
    const N: usize,
    const M: usize,
    const READ_OUTPUT: bool,
  >(
    &mut self,
    canon: &[u64; N],
    output: &mut [B::Element; M],
  ) -> Result<LeafProbe, HitError>
  where
    B: FieldBackend<Word = u64>,
  {
    debug_assert!(self.static_map.is_none());
    debug_assert_eq!(N, self.input_width);
    debug_assert_eq!(M, self.output_width);
    if N == 2
      && !self.direct_u8_pair.is_empty()
      && let Some(slot) = Self::direct_u8_pair_slot(canon[0], canon[1])
    {
      // SAFETY: `direct_u8_pair` always has `DIRECT_U8_PAIR_SLOTS` entries when non-empty.
      let entry = *unsafe { self.direct_u8_pair.get_unchecked(slot) };
      if entry.row != u32::MAX {
        let row = entry.row as usize;
        self.bump_completed_leaf(row)?;
        if READ_OUTPUT {
          if M == 1 && entry.out0 != u32::MAX {
            output[0] = self.field.from_canonical_u64(u64::from(entry.out0));
          } else if M > 0 {
            self.read_output_fixed(row, output);
            if M == 1 {
              let v = self.field.to_u64(output[0]);
              if v < u64::from(u32::MAX) {
                // SAFETY: `direct_u8_pair` has `DIRECT_U8_PAIR_SLOTS` entries.
                unsafe {
                  self.direct_u8_pair.get_unchecked_mut(slot).out0 = v as u32;
                }
              }
            }
          }
        }
        self.mru_row[0] = row as u32;
        self.mru_k0[0] = canon[0];
        self.mru_k1[0] = canon[1];
        return Ok(LeafProbe::Hit(row));
      }
      return Ok(LeafProbe::MissDirectU8Pair { slot });
    }
    if let Some(row) = self.match_mru_promote(canon) {
      self.bump_completed_leaf(row)?;
      if READ_OUTPUT && M > 0 {
        self.read_output_fixed(row, output);
      }
      return Ok(LeafProbe::Hit(row));
    }
    if N == 1
      && let Ok(key) = usize::try_from(canon[0])
    {
      if !self.direct_u24.is_empty() && key < DIRECT_U24_SLOTS {
        // SAFETY: `direct_u24` has `DIRECT_U24_SLOTS` entries when non-empty.
        let row = *unsafe { self.direct_u24.get_unchecked(key) };
        if row != u32::MAX {
          let row = row as usize;
          self.bump_completed_leaf(row)?;
          if READ_OUTPUT && M > 0 {
            self.read_output_fixed(row, output);
          }
          self.remember_mru(canon, row);
          return Ok(LeafProbe::Hit(row));
        }
        return Ok(LeafProbe::MissDirectU24 { key });
      }
      if let Some(state) = self.direct_page_state(key) {
        if state < PAGE_HASH_OWNED {
          let slot = state as usize;
          let row = self.direct_data.row(slot)[key & DIRECT_PAGE_MASK];
          if row != u32::MAX {
            let row = row as usize;
            self.bump_completed_leaf(row)?;
            if READ_OUTPUT && M > 0 {
              self.read_output_fixed(row, output);
            }
            self.remember_mru(canon, row);
            return Ok(LeafProbe::Hit(row));
          }
          return Ok(LeafProbe::MissDirectSlot { slot, key });
        }
        if state == PAGE_UNALLOCATED {
          return Ok(LeafProbe::MissDirectUnalloc { key });
        }
      }
    }
    let hash = hash_u64s(canon);
    match self.index.find_or_slot(tag(hash), |row| {
      self.prefetch_meta(row as usize);
      self.matches_u64(row as usize, canon)
    }) {
      Probe::Found(row) => {
        let row = row as usize;
        self.bump_completed_leaf(row)?;
        if READ_OUTPUT && M > 0 {
          self.read_output_fixed(row, output);
        }
        self.remember_mru(canon, row);
        Ok(LeafProbe::Hit(row))
      },
      Probe::Empty { bucket, slot } => {
        Ok(LeafProbe::MissIndex { hash, bucket, slot })
      },
    }
  }

  /// Commit an already-completed pure-leaf row `(in_args, out_args)` at the
  /// exact probed location from [`Self::lookup_or_prepare_leaf_fixed`]: single
  /// combined row write, single `meta` write (`count = 1, depth = 0`), zero
  /// `finish` call and zero second probe.
  #[cfg(feature = "native")]
  #[inline(always)]
  pub(crate) fn insert_completed_leaf_u64<const N: usize, const M: usize>(
    &mut self,
    in_canon: &[u64; N],
    in_args: &[B::Element; N],
    out_args: &[B::Element; M],
    probe: LeafProbe,
  ) -> Result<usize, StorageError>
  where
    B: FieldBackend<Word = u64>,
  {
    let out_canon: [u64; M] =
      std::array::from_fn(|i| self.field.to_u64(out_args[i]));
    self.insert_completed_leaf_with_canon(
      in_canon, in_args, &out_canon, out_args, probe,
    )
  }

  /// Like [`Self::insert_completed_leaf_u64`], accepting pre-canonicalized
  /// `out_canon` directly so native `u64` fast paths avoid redundant
  /// `B::Element -> u64` round-trips.
  #[cfg(feature = "native")]
  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)]
  pub(crate) fn insert_completed_leaf_with_canon<
    const N: usize,
    const M: usize,
  >(
    &mut self,
    in_canon: &[u64; N],
    in_args: &[B::Element; N],
    out_canon: &[u64; M],
    out_args: &[B::Element; M],
    probe: LeafProbe,
  ) -> Result<usize, StorageError>
  where
    B: FieldBackend<Word = u64>,
  {
    let row = self.rows_len();
    let entry = self.budget.row(row, self.approx_row_bytes())?;
    self.meta.reserve(&self.budget)?;
    match probe {
      LeafProbe::MissDirectU24 { key } => {
        self.push_row_with_output_u64s(in_canon, in_args, out_canon, out_args)?;
        self.meta.push_padded(&[1], 0);
        // SAFETY: `direct_u24` has `DIRECT_U24_SLOTS` entries when `MissDirectU24` is returned.
        unsafe {
          *self.direct_u24.get_unchecked_mut(key) = entry;
        }
      },
      LeafProbe::MissDirectSlot { slot, key } => {
        self.push_row_with_output_u64s(in_canon, in_args, out_canon, out_args)?;
        self.meta.push_padded(&[1], 0);
        self.direct_data.row_mut(slot)[key & DIRECT_PAGE_MASK] = entry;
      },
      LeafProbe::MissDirectUnalloc { key } => {
        let page = key >> DIRECT_PAGE_SHIFT;
        if page >= self.direct_pages.len() {
          let new_len = (page + 1).next_power_of_two().min(DIRECT_MAX_PAGES);
          let extra = new_len - self.direct_pages.len();
          self.budget.vector(&mut self.direct_pages, extra)?;
          self.direct_pages.resize(new_len, PAGE_UNALLOCATED);
        }
        if self.allow_new_direct_page(row, page) {
          self.direct_data.reserve(&self.budget)?;
          self.push_row_with_output_u64s(
            in_canon, in_args, out_canon, out_args,
          )?;
          self.meta.push_padded(&[1], 0);
          let slot = self.direct_data.len();
          let page_slice = self.direct_data.push_row(u32::MAX);
          page_slice[key & DIRECT_PAGE_MASK] = entry;
          self.direct_pages[page] = slot as u32;
        } else {
          self.push_row_with_output_u64s(
            in_canon, in_args, out_canon, out_args,
          )?;
          let replaced = match self
            .budget
            .index(self.index.growth(), &mut self.index_bytes)
          {
            Ok(replaced) => replaced,
            Err(e) => {
              self.pop_last_row();
              return Err(e.into());
            },
          };
          self.meta.push_padded(&[1], 0);
          self.direct_pages[page] = PAGE_HASH_OWNED;
          let hash = hash_u64s(in_canon);
          self.index.insert(tag(hash), entry);
          drop(replaced);
        }
      },
      LeafProbe::MissDirectU8Pair { slot } => {
        self.push_row_with_output_u64s(in_canon, in_args, out_canon, out_args)?;
        self.meta.push_padded(&[1], 0);
        let out0 = if M == 1 && out_canon[0] < u64::from(u32::MAX) {
          out_canon[0] as u32
        } else {
          u32::MAX
        };
        // SAFETY: `direct_u8_pair` always has `DIRECT_U8_PAIR_SLOTS` entries when non-empty.
        unsafe {
          *self.direct_u8_pair.get_unchecked_mut(slot) =
            DirectU8PairSlot { row: entry, out0 };
        }
      },
      LeafProbe::MissIndex { hash, bucket, slot } => {
        self.push_row_with_output_u64s(in_canon, in_args, out_canon, out_args)?;
        let replaced =
          match self.budget.index(self.index.growth(), &mut self.index_bytes) {
            Ok(replaced) => replaced,
            Err(e) => {
              self.pop_last_row();
              return Err(e.into());
            },
          };
        self.meta.push_padded(&[1], 0);
        self.index.insert_at(tag(hash), entry, bucket, slot);
        drop(replaced);
        if N == 2
          && self.direct_u8_pair.is_empty()
          && self.direct_u8_pair_small_rows != DIRECT_U8_PAIR_DISABLED
          && (in_canon[0] | in_canon[1]) < 256
        {
          self.maybe_promote_direct_u8_pair();
        }
      },
      LeafProbe::Hit(_) => unreachable!("insert_completed_leaf_u64 on Hit"),
    }
    if N == 1 && !self.direct_u24_checked && row + 1 == DIRECT_U24_PROMOTE_ROWS
    {
      self.maybe_promote_direct_u24();
    }
    self.remember_mru(in_canon, row);
    Ok(row)
  }

  /// Fused lookup + hit/miss insert for untrusted native Pass-1 demand
  /// execution (`MemoRetained`, `MemoKeep`, `MemoAdaptive`): single hash probe
  /// via `find_or_slot` + `insert_at`, O(1) paged direct index for `N == 1`,
  /// O(1) flat L2 direct-LUT for small-domain `N == 2`, read-only cache hits
  /// when `bump_hit == false`, and optional window eviction before inserting a
  /// miss.
  #[cfg(feature = "native")]
  #[inline(always)]
  pub(crate) fn lookup_or_start_demand_fixed<const N: usize, const M: usize>(
    &mut self,
    args: &[B::Element; N],
    output: Option<&mut [B::Element; M]>,
    bump_hit: bool,
    check_pending: bool,
    should_evict: impl FnOnce(usize) -> bool,
  ) -> DemandFixedStep
  where
    B: FieldBackend<Word = u64>,
  {
    debug_assert!(self.static_map.is_none());
    debug_assert_eq!(N, self.input_width);
    debug_assert_eq!(M, self.output_width);
    let canon: [u64; N] = std::array::from_fn(|i| self.field.to_u64(args[i]));
    if N == 1
      && let Ok(key) = usize::try_from(canon[0])
      && let Some(state) = self.direct_page_state(key)
    {
      if state < PAGE_HASH_OWNED {
        let slot = state as usize;
        let row = self.direct_data.row(slot)[key & DIRECT_PAGE_MASK];
        if row != u32::MAX {
          return self.finish_demand_hit(
            row as usize,
            output,
            bump_hit,
            check_pending,
          );
        }
        if should_evict(self.rows_len()) {
          self.clear_storage();
          return match self.start_unallocated_direct_u64(key, &canon, args) {
            Ok(row) => DemandFixedStep::Started { row, evicted: true },
            Err(e) => DemandFixedStep::StorageErr(e),
          };
        }
        return match self.start_direct_slot_u64(slot, key, &canon, args) {
          Ok(row) => DemandFixedStep::Started { row, evicted: false },
          Err(e) => DemandFixedStep::StorageErr(e),
        };
      }
      if state == PAGE_UNALLOCATED {
        let evicted = if should_evict(self.rows_len()) {
          self.clear_storage();
          true
        } else {
          false
        };
        return match self.start_unallocated_direct_u64(key, &canon, args) {
          Ok(row) => DemandFixedStep::Started { row, evicted },
          Err(e) => DemandFixedStep::StorageErr(e),
        };
      }
    }
    if N == 2
      && !self.direct_u8_pair.is_empty()
      && let Some(slot) = Self::direct_u8_pair_slot(canon[0], canon[1])
    {
      // SAFETY: `direct_u8_pair` always has `DIRECT_U8_PAIR_SLOTS` entries when non-empty.
      let row = unsafe { self.direct_u8_pair.get_unchecked(slot).row };
      if row != u32::MAX {
        return self.finish_demand_hit(
          row as usize,
          output,
          bump_hit,
          check_pending,
        );
      }
      if should_evict(self.rows_len()) {
        self.clear_storage();
        let hash = hash_u64s(&canon);
        return match self.start_fresh_index_u64(&canon, args, hash) {
          Ok(row) => {
            self.maybe_promote_direct_u8_pair();
            DemandFixedStep::Started { row, evicted: true }
          },
          Err(e) => DemandFixedStep::StorageErr(e),
        };
      }
      return match self.start_direct_u8_pair_u64(slot, &canon, args) {
        Ok(row) => DemandFixedStep::Started { row, evicted: false },
        Err(e) => DemandFixedStep::StorageErr(e),
      };
    }
    let hash = hash_u64s(&canon);
    let probe = self
      .index
      .find_or_slot(tag(hash), |row| self.matches_u64(row as usize, &canon));
    match probe {
      Probe::Found(row) => {
        self.finish_demand_hit(row as usize, output, bump_hit, check_pending)
      },
      Probe::Empty { bucket, slot } => {
        if should_evict(self.rows_len()) {
          self.clear_storage();
          if N == 1
            && let Ok(key) = usize::try_from(canon[0])
            && key < DIRECT_MAX_KEY
          {
            return match self.start_unallocated_direct_u64(key, &canon, args) {
              Ok(row) => DemandFixedStep::Started { row, evicted: true },
              Err(e) => DemandFixedStep::StorageErr(e),
            };
          }
          return match self.start_fresh_index_u64(&canon, args, hash) {
            Ok(row) => {
              if N == 2 && (canon[0] | canon[1]) < 256 {
                self.maybe_promote_direct_u8_pair();
              }
              DemandFixedStep::Started { row, evicted: true }
            },
            Err(e) => DemandFixedStep::StorageErr(e),
          };
        }
        match self.start_index_miss_u64(&canon, args, hash, bucket, slot) {
          Ok(row) => {
            if N == 2
              && self.direct_u8_pair.is_empty()
              && self.direct_u8_pair_small_rows != DIRECT_U8_PAIR_DISABLED
              && (canon[0] | canon[1]) < 256
            {
              self.maybe_promote_direct_u8_pair();
            }
            DemandFixedStep::Started { row, evicted: false }
          },
          Err(e) => DemandFixedStep::StorageErr(e),
        }
      },
    }
  }

  #[cfg(feature = "native")]
  #[inline(always)]
  fn finish_demand_hit<const M: usize>(
    &mut self,
    row: usize,
    output: Option<&mut [B::Element; M]>,
    bump_hit: bool,
    check_pending: bool,
  ) -> DemandFixedStep {
    if bump_hit {
      let count = &mut self.meta.row_mut(row)[0];
      if *count == 0 {
        return DemandFixedStep::HitErr(HitError::Pending);
      }
      let Some(next) = count.checked_add(1) else {
        return DemandFixedStep::HitErr(HitError::Overflow);
      };
      *count = next;
    } else if check_pending && self.meta.row(row)[0] == 0 {
      return DemandFixedStep::HitErr(HitError::Pending);
    }
    if let Some(out) = output {
      self.read_output_fixed(row, out);
    }
    DemandFixedStep::Cached(row)
  }

  /// Fast-path unary insert into the flat `64 MiB` `direct_u24` LUT.
  #[cfg(feature = "native")]
  #[inline(always)]
  fn start_direct_u24_u64<const N: usize>(
    &mut self,
    key: usize,
    canon: &[u64; N],
    args: &[B::Element; N],
  ) -> Result<usize, StorageError> {
    let row = self.rows_len();
    let entry = self.budget.row(row, self.approx_row_bytes())?;
    self.meta.reserve(&self.budget)?;
    self.push_row_u64s(canon, args)?;
    self.meta.push_padded(&[], 0);
    // SAFETY: `direct_u24` has `DIRECT_U24_SLOTS` entries when active and `key < DIRECT_U24_SLOTS`.
    unsafe {
      *self.direct_u24.get_unchecked_mut(key) = entry;
    }
    Ok(row)
  }

  /// Fast-path unary insert into an already-materialized direct page `slot`.
  #[cfg(feature = "native")]
  #[inline(always)]
  fn start_direct_slot_u64<const N: usize>(
    &mut self,
    slot: usize,
    key: usize,
    canon: &[u64; N],
    args: &[B::Element; N],
  ) -> Result<usize, StorageError> {
    let row = self.rows_len();
    let entry = self.budget.row(row, self.approx_row_bytes())?;
    self.meta.reserve(&self.budget)?;
    self.push_row_u64s(canon, args)?;
    self.meta.push_padded(&[], 0);
    self.direct_data.row_mut(slot)[key & DIRECT_PAGE_MASK] = entry;
    Ok(row)
  }

  /// Fast-path binary small-domain insert into the flat `512 KiB` L2 LUT.
  #[cfg(feature = "native")]
  #[inline(always)]
  fn start_direct_u8_pair_u64<const N: usize>(
    &mut self,
    slot: usize,
    canon: &[u64; N],
    args: &[B::Element; N],
  ) -> Result<usize, StorageError> {
    let row = self.rows_len();
    let entry = self.budget.row(row, self.approx_row_bytes())?;
    self.meta.reserve(&self.budget)?;
    self.push_row_u64s(canon, args)?;
    self.meta.push_padded(&[], 0);
    // SAFETY: `direct_u8_pair` always has `DIRECT_U8_PAIR_SLOTS` entries when non-empty.
    unsafe {
      *self.direct_u8_pair.get_unchecked_mut(slot) =
        DirectU8PairSlot { row: entry, out0: u32::MAX };
    }
    Ok(row)
  }

  /// Unary miss on an `UNALLOCATED` page: materializes a direct page when
  /// within the sparsity budget, otherwise marks the page `PAGE_HASH_OWNED`
  /// and inserts into `self.index`.
  #[cfg(feature = "native")]
  #[inline]
  fn start_unallocated_direct_u64<const N: usize>(
    &mut self,
    key: usize,
    canon: &[u64; N],
    args: &[B::Element; N],
  ) -> Result<usize, StorageError> {
    let row = self.rows_len();
    let page = key >> DIRECT_PAGE_SHIFT;
    let entry = self.budget.row(row, self.approx_row_bytes())?;
    self.meta.reserve(&self.budget)?;
    if page >= self.direct_pages.len() {
      let new_len = (page + 1).next_power_of_two().min(DIRECT_MAX_PAGES);
      let extra = new_len - self.direct_pages.len();
      self.budget.vector(&mut self.direct_pages, extra)?;
      self.direct_pages.resize(new_len, PAGE_UNALLOCATED);
    }
    if self.allow_new_direct_page(row, page) {
      self.direct_data.reserve(&self.budget)?;
      self.push_row_u64s(canon, args)?;
      self.meta.push_padded(&[], 0);
      let slot = self.direct_data.len();
      let page_slice = self.direct_data.push_row(u32::MAX);
      page_slice[key & DIRECT_PAGE_MASK] = entry;
      #[allow(clippy::cast_possible_truncation)]
      {
        self.direct_pages[page] = slot as u32;
      }
      return Ok(row);
    }
    self.push_row_u64s(canon, args)?;
    let replaced =
      match self.budget.index(self.index.growth(), &mut self.index_bytes) {
        Ok(replaced) => replaced,
        Err(e) => {
          self.pop_last_row();
          return Err(e.into());
        },
      };
    self.meta.push_padded(&[], 0);
    self.direct_pages[page] = PAGE_HASH_OWNED;
    let hash = hash_u64s(canon);
    self.index.insert(tag(hash), entry);
    drop(replaced);
    Ok(row)
  }

  /// Fixed-arity miss insert into `self.index` after clearing storage.
  #[cfg(feature = "native")]
  #[inline]
  fn start_fresh_index_u64<const N: usize>(
    &mut self,
    canon: &[u64; N],
    args: &[B::Element; N],
    hash: u64,
  ) -> Result<usize, StorageError> {
    let row = self.rows_len();
    let entry = self.budget.row(row, self.approx_row_bytes())?;
    self.meta.reserve(&self.budget)?;
    self.push_row_u64s(canon, args)?;
    let replaced =
      match self.budget.index(self.index.growth(), &mut self.index_bytes) {
        Ok(replaced) => replaced,
        Err(e) => {
          self.pop_last_row();
          return Err(e.into());
        },
      };
    self.meta.push_padded(&[], 0);
    self.index.insert(tag(hash), entry);
    drop(replaced);
    Ok(row)
  }

  /// Fixed-arity miss insert using pre-canonicalized `canon` and the empty
  /// `(bucket, slot)` reported by [`RowIndex::find_or_slot`].
  #[cfg(feature = "native")]
  #[inline(always)]
  fn start_index_miss_u64<const N: usize>(
    &mut self,
    canon: &[u64; N],
    args: &[B::Element; N],
    hash: u64,
    bucket: usize,
    slot: usize,
  ) -> Result<usize, StorageError> {
    let row = self.rows_len();
    let entry = self.budget.row(row, self.approx_row_bytes())?;
    self.meta.reserve(&self.budget)?;
    self.push_row_u64s(canon, args)?;
    let replaced =
      match self.budget.index(self.index.growth(), &mut self.index_bytes) {
        Ok(replaced) => replaced,
        Err(e) => {
          self.pop_last_row();
          return Err(e.into());
        },
      };
    self.meta.push_padded(&[], 0);
    self.index.insert_at(tag(hash), entry, bucket, slot);
    drop(replaced);
    Ok(row)
  }

  /// Check that `row` is completed (non-zero count), increment its
  /// multiplicity, and read its honest depth in one metadata lookup.
  #[cfg(feature = "native")]
  #[inline(always)]
  pub(crate) fn bump_completed_and_depth(
    &mut self,
    row: usize,
  ) -> Result<u64, HitError> {
    debug_assert!(self.static_map.is_none());
    let meta = self.meta.row_mut(row);
    let count = meta[0];
    if count == 0 {
      return Err(HitError::Pending);
    }
    let Some(next) = count.checked_add(1) else {
      return Err(HitError::Overflow);
    };
    meta[0] = next;
    Ok(if self.track_depth { u64::from(meta[1]) } else { 0 })
  }

  /// Record the outputs of pending `row`, mark it complete (`count = 1`), and
  /// optionally store its depth in the same metadata lookup.
  #[cfg(all(test, feature = "native"))]
  #[inline(always)]
  pub(crate) fn finish_with_depth(
    &mut self,
    row: usize,
    output: &[B::Element],
    depth: Option<u64>,
  ) -> Result<(), StorageError> {
    debug_assert_eq!(self.count(row), 0);
    debug_assert_eq!(output.len(), self.output_width);
    self.write_outputs(row, output)?;
    let meta = self.meta.row_mut(row);
    meta[0] = 1;
    if self.track_depth
      && let Some(d) = depth
    {
      meta[1] = u32::try_from(d).unwrap_or(u32::MAX);
    }
    Ok(())
  }

  /// Fixed-width variant of [`Self::finish_with_depth`] for native
  /// `Runtime::finish::<M>`.
  #[cfg(feature = "native")]
  #[inline(always)]
  pub(crate) fn finish_with_depth_fixed<const M: usize>(
    &mut self,
    row: usize,
    output: &[B::Element; M],
    depth: Option<u64>,
  ) -> Result<(), StorageError>
  where
    B: FieldBackend<Word = u64>,
  {
    debug_assert_eq!(self.count(row), 0);
    debug_assert_eq!(M, self.output_width);
    self.write_outputs_fixed(row, output)?;
    let meta = self.meta.row_mut(row);
    meta[0] = 1;
    if self.track_depth
      && let Some(d) = depth
    {
      meta[1] = u32::try_from(d).unwrap_or(u32::MAX);
    }
    Ok(())
  }

  /// Start loading the index entry [`Self::lookup`] reads first for
  /// `args`.
  #[cfg(feature = "native")]
  #[inline(always)]
  pub(crate) fn prefetch_fixed<const N: usize>(&self, args: &[B::Element; N])
  where
    B: FieldBackend<Word = u64>,
  {
    let canon: [u64; N] = std::array::from_fn(|i| self.field.to_u64(args[i]));
    if self.match_mru(&canon).is_some() {
      return;
    }
    if N == 1
      && let Ok(key) = usize::try_from(canon[0])
    {
      if !self.direct_u24.is_empty() && key < DIRECT_U24_SLOTS {
        // SAFETY: `direct_u24` has `DIRECT_U24_SLOTS` entries when non-empty.
        crate::index::prefetch(unsafe { self.direct_u24.as_ptr().add(key) });
        return;
      }
      if let Some(state) = self.direct_page_state(key) {
        if state < PAGE_HASH_OWNED {
          crate::index::prefetch(
            &raw const self.direct_data.row(state as usize)
              [key & DIRECT_PAGE_MASK],
          );
        }
        return;
      }
    }
    if N == 2
      && !self.direct_u8_pair.is_empty()
      && let Some(slot) = Self::direct_u8_pair_slot(canon[0], canon[1])
    {
      // SAFETY: `direct_u8_pair` always has `DIRECT_U8_PAIR_SLOTS` entries when non-empty.
      crate::index::prefetch(unsafe { self.direct_u8_pair.as_ptr().add(slot) });
      return;
    }
    self.index.prefetch(tag(hash_u64s(&canon)));
  }

  /// Start loading the index entry [`Self::lookup`] reads first for
  /// `args`.
  #[cfg(feature = "native")]
  #[inline(always)]
  #[allow(dead_code)]
  pub(crate) fn prefetch(&self, args: &[B::Element]) {
    if let [key] = args
      && self.input_width == 1
      && let Ok(key) = self.field.try_to_u64(*key)
      && let Ok(key) = usize::try_from(key)
    {
      if !self.direct_u24.is_empty() && key < DIRECT_U24_SLOTS {
        // SAFETY: `direct_u24` has `DIRECT_U24_SLOTS` entries when non-empty.
        crate::index::prefetch(unsafe { self.direct_u24.as_ptr().add(key) });
        return;
      }
      if let Some(state) = self.direct_page_state(key) {
        if state < PAGE_HASH_OWNED {
          crate::index::prefetch(
            &raw const self.direct_data.row(state as usize)
              [key & DIRECT_PAGE_MASK],
          );
          return;
        }
        if state == PAGE_UNALLOCATED {
          return;
        }
      }
    }
    if let [k0, k1] = args
      && !self.direct_u8_pair.is_empty()
      && let (Ok(a), Ok(b)) =
        (self.field.try_to_u64(*k0), self.field.try_to_u64(*k1))
      && let Some(slot) = Self::direct_u8_pair_slot(a, b)
    {
      crate::index::prefetch(&raw const self.direct_u8_pair[slot]);
      return;
    }
    self.index.prefetch(tag(hash_words(self.field, args)));
  }

  /// A zero count marks a pending query, which must never supply an output.
  /// `outputs` is the table's output width, passed by callers that know it
  /// statically. An input in a `u32` column of 2^32 or more is an invalid
  /// value, not truncated, and leaves the table as it was.
  #[inline(always)]
  pub(crate) fn start(
    &mut self,
    args: &[B::Element],
    outputs: usize,
    hash: u64,
  ) -> Result<usize, StorageError> {
    debug_assert!(self.static_map.is_none());
    // Rows are written in place at the table's stride; a caller with other
    // widths would misalign every later row.
    assert!(
      args.len() == self.input_width && outputs == self.output_width,
      "query of widths ({}, {outputs}) started in a ({}, {}) table",
      args.len(),
      self.input_width,
      self.output_width
    );
    let field = self.field;
    let row = self.len();
    let entry = self.budget.row(row, self.approx_row_bytes())?;
    self.meta.reserve(&self.budget)?;
    if let [key] = args
      && let Ok(key) = field.try_to_u64(*key)
      && let Ok(key) = usize::try_from(key)
    {
      if !self.direct_u24.is_empty() && key < DIRECT_U24_SLOTS {
        self.push_row_elements(args)?;
        self.meta.push_padded(&[], 0);
        // SAFETY: `direct_u24` has `DIRECT_U24_SLOTS` entries when non-empty.
        unsafe {
          *self.direct_u24.get_unchecked_mut(key) = entry;
        }
        return Ok(row);
      }
      if let Some(state) = self.direct_page_state(key) {
        if state < PAGE_HASH_OWNED {
          self.push_row_elements(args)?;
          self.meta.push_padded(&[], 0);
          self.direct_data.row_mut(state as usize)[key & DIRECT_PAGE_MASK] =
            entry;
          return Ok(row);
        }
        if state == PAGE_UNALLOCATED {
          let page = key >> DIRECT_PAGE_SHIFT;
          if page >= self.direct_pages.len() {
            let new_len = (page + 1).next_power_of_two().min(DIRECT_MAX_PAGES);
            let extra = new_len - self.direct_pages.len();
            self.budget.vector(&mut self.direct_pages, extra)?;
            self.direct_pages.resize(new_len, PAGE_UNALLOCATED);
          }
          if self.allow_new_direct_page(row, page) {
            self.direct_data.reserve(&self.budget)?;
            self.push_row_elements(args)?;
            self.meta.push_padded(&[], 0);
            let slot = self.direct_data.len();
            let page_slice = self.direct_data.push_row(u32::MAX);
            page_slice[key & DIRECT_PAGE_MASK] = entry;
            #[allow(clippy::cast_possible_truncation)]
            {
              self.direct_pages[page] = slot as u32;
            }
            return Ok(row);
          }
          self.push_row_elements(args)?;
          let replaced =
            match self.budget.index(self.index.growth(), &mut self.index_bytes)
            {
              Ok(replaced) => replaced,
              Err(e) => {
                self.pop_last_row();
                return Err(e.into());
              },
            };
          self.meta.push_padded(&[], 0);
          self.direct_pages[page] = PAGE_HASH_OWNED;
          // `lookup` returned `(0, None)` on `PAGE_UNALLOCATED` without hashing.
          let actual_hash = hash_words(field, args);
          self.index.insert(tag(actual_hash), entry);
          drop(replaced);
          return Ok(row);
        }
      }
    }
    if let [k0, k1] = args
      && !self.direct_u8_pair.is_empty()
      && let (Ok(a), Ok(b)) = (field.try_to_u64(*k0), field.try_to_u64(*k1))
      && let Some(slot) = Self::direct_u8_pair_slot(a, b)
    {
      self.push_row_elements(args)?;
      self.meta.push_padded(&[], 0);
      // SAFETY: `direct_u8_pair` always has `DIRECT_U8_PAIR_SLOTS` entries when non-empty.
      unsafe {
        *self.direct_u8_pair.get_unchecked_mut(slot) =
          DirectU8PairSlot { row: entry, out0: u32::MAX };
      }
      return Ok(row);
    }
    self.push_row_elements(args)?;
    let replaced =
      match self.budget.index(self.index.growth(), &mut self.index_bytes) {
        Ok(replaced) => replaced,
        Err(e) => {
          self.pop_last_row();
          return Err(e.into());
        },
      };
    self.meta.push_padded(&[], 0);
    self.index.insert(tag(hash), entry);
    drop(replaced);
    if let [k0, k1] = args
      && self.direct_u8_pair.is_empty()
      && self.direct_u8_pair_small_rows != DIRECT_U8_PAIR_DISABLED
      && let (Ok(a), Ok(b)) = (field.try_to_u64(*k0), field.try_to_u64(*k1))
      && (a | b) < 256
    {
      self.maybe_promote_direct_u8_pair();
    }
    Ok(row)
  }
  /// Size the index for `rows` rows, so growing to them does not rehash.
  pub(crate) fn reserve_index(
    &mut self,
    rows: usize,
  ) -> Result<(), crate::budget::BudgetError> {
    if self.static_map.is_none() {
      let replaced = self
        .budget
        .index(self.index.reservation(rows), &mut self.index_bytes)?;
      self.index.reserve(rows);
      drop(replaced);
    }
    Ok(())
  }

  /// Bytes [`Self::reserve_index`] would allocate for `rows` entries, if any.
  pub(crate) fn index_reservation_bytes(&self, rows: usize) -> usize {
    if self.static_map.is_some() {
      0
    } else {
      self.index.reservation(rows).unwrap_or(0)
    }
  }

  /// Number of entries currently stored in this table's hash [`RowIndex`]
  /// (excluding rows served solely by the unary direct-paged index).
  pub(crate) fn hash_index_len(&self) -> usize {
    if self.static_map.is_some() { 0 } else { self.index.len() }
  }

  /// Record the outputs of the pending `row`. An output in a `u32` column
  /// of 2^32 or more is an invalid value, not truncated, and leaves the row
  /// pending.
  #[inline(always)]
  pub(crate) fn finish(
    &mut self,
    row: usize,
    output: &[B::Element],
  ) -> Result<(), StorageError> {
    debug_assert_eq!(self.count(row), 0);
    debug_assert_eq!(output.len(), self.output_width);
    self.write_outputs(row, output)?;
    self.meta.row_mut(row)[0] = 1;
    Ok(())
  }

  #[inline(always)]
  pub(crate) fn count(&self, row: usize) -> u64 {
    if let Some(map) = &self.static_map {
      return map.counts[row];
    }
    u64::from(self.meta.row(row)[0])
  }

  /// Number of stored slots. Fixed tables include rows with zero uses.
  pub(crate) fn len(&self) -> usize {
    if let Some(map) = &self.static_map {
      return map.counts.len();
    }
    self.rows_len()
  }

  pub(crate) fn widths(&self) -> (usize, usize) {
    (self.input_width, self.output_width)
  }

  fn drop_prefetched(&mut self) {
    self.packed.drop_prefetched(&self.budget);
    self.wide.drop_prefetched(&self.budget);
    self.meta.drop_prefetched(&self.budget);
    self.direct_data.drop_prefetched(&self.budget);
  }

  /// Drop this table's hash and direct-paged lookup indexes after host
  /// preparation when no host-populated circuit probes this table, releasing
  /// every freed byte back to `self.budget`. Any subsequent host fallback
  /// `lookup` rebuilds a temporary `RowIndex` lazily on demand.
  #[cfg_attr(not(feature = "stark"), allow(dead_code))]
  pub(crate) fn drop_index(&mut self) -> usize {
    if self.static_map.is_some() || self.index_dropped {
      return 0;
    }
    let mut freed = 0usize;
    let direct_bytes = self.direct_data.capacity_bytes();
    if direct_bytes > 0 {
      self.direct_data.clear_and_release(&self.budget);
      freed += direct_bytes;
    }
    let pages_bytes =
      self.direct_pages.capacity().saturating_mul(size_of::<u32>());
    if pages_bytes > 0 {
      self.direct_pages = Vec::new();
      self.budget.release(pages_bytes);
      freed += pages_bytes;
    }
    let u24_bytes =
      self.direct_u24.capacity().saturating_mul(size_of::<u32>());
    if u24_bytes > 0 {
      crate::index::advise_nohugepages_slice(&self.direct_u24);
      self.direct_u24 = Vec::new();
      self.budget.release(u24_bytes);
      freed += u24_bytes;
    }
    self.direct_u24_checked = false;
    let pair_bytes = self
      .direct_u8_pair
      .capacity()
      .saturating_mul(size_of::<DirectU8PairSlot>());
    if pair_bytes > 0 {
      self.direct_u8_pair = Vec::new();
      self.budget.release(pair_bytes);
      freed += pair_bytes;
    }
    self.direct_u8_pair_small_rows = 0;
    self.mru_row = [u32::MAX; 2];
    let index_bytes = std::mem::take(&mut self.index_bytes);
    self.index = RowIndex::default();
    if index_bytes > 0 {
      self.budget.release(index_bytes);
      freed += index_bytes;
    }
    self.index_dropped = true;
    self.rebuilt_index = OnceLock::new();
    freed
  }

  fn rebuild_index(&self) -> RowIndex {
    let rows = self.rows_len();
    let mut index = RowIndex::default();
    if rows == 0 {
      return index;
    }
    index.reserve(rows);
    let mut buffer = Vec::with_capacity(self.input_width);
    for row in 0..rows {
      let key = self.input_in(row, &mut buffer);
      let hash = hash_words(self.field, key);
      #[allow(clippy::cast_possible_truncation)]
      index.insert(tag(hash), row as u32);
    }
    index
  }

  /// Drop all recorded rows and indexes for a non-static table, releasing its
  /// exact charged storage back to `self.budget`. Used only by untrusted
  /// demand-extraction passes when evicting low-hit-rate non-locator tables.
  pub(crate) fn clear_storage(&mut self) {
    debug_assert!(self.static_map.is_none());
    debug_assert!(self.refs.is_none());
    self.packed.clear_and_release(&self.budget);
    self.wide.clear_and_release(&self.budget);
    self.dynamic.clear_and_release(&self.budget);
    self.meta.clear_and_release(&self.budget);
    self.direct_data.clear_and_release(&self.budget);
    let pages_bytes =
      self.direct_pages.capacity().saturating_mul(size_of::<u32>());
    self.direct_pages = Vec::new();
    self.budget.release(pages_bytes);
    let u24_bytes =
      self.direct_u24.capacity().saturating_mul(size_of::<u32>());
    if u24_bytes > 0 {
      crate::index::advise_nohugepages_slice(&self.direct_u24);
      self.direct_u24 = Vec::new();
      self.budget.release(u24_bytes);
    }
    self.direct_u24_checked = false;
    let pair_bytes = self
      .direct_u8_pair
      .capacity()
      .saturating_mul(size_of::<DirectU8PairSlot>());
    self.direct_u8_pair = Vec::new();
    self.budget.release(pair_bytes);
    self.direct_u8_pair_small_rows = 0;
    self.mru_row = [u32::MAX; 2];
    let index_bytes = std::mem::take(&mut self.index_bytes);
    self.index = RowIndex::default();
    self.budget.release(index_bytes);
    self.index_dropped = false;
    self.rebuilt_index = OnceLock::new();
  }

  pub(crate) fn storage_usage(&self) -> (usize, usize, usize) {
    let payload = self.packed.payload_bytes()
      + self.wide.payload_bytes()
      + self.dynamic.payload_bytes();
    let vectors = self.packed.capacity_bytes()
      + self.wide.capacity_bytes()
      + self.dynamic.capacity_bytes()
      + self.meta.capacity_bytes()
      + self.direct_data.capacity_bytes()
      + self.direct_pages.capacity() * size_of::<u32>()
      + self.direct_u24.capacity() * size_of::<u32>()
      + self.direct_u8_pair.capacity() * size_of::<DirectU8PairSlot>()
      + self.static_map.as_ref().map_or(0, |map| map.counts.len() * 8);
    (
      payload,
      vectors,
      self.index.allocated_bytes()
        + self.rebuilt_index.get().map_or(0, RowIndex::allocated_bytes),
    )
  }

  #[inline(always)]
  pub(crate) fn bump(&mut self, row: usize) -> Option<()> {
    if let Some(map) = &mut self.static_map {
      if !map.track_counts {
        return Some(());
      }
      let count = &mut map.counts[row];
      *count = count.checked_add(1)?;
      return Some(());
    }
    let count = &mut self.meta.row_mut(row)[0];
    *count = count.checked_add(1)?;
    Some(())
  }
}

/// Read-only views of completed function queries and fixed-table row counts.
/// Map views borrow canonical inputs/results from the original tables; native
/// candidate results are checked by the caller circuits, not retained here.
/// Iteration allocates nothing and omits unused fixed-table rows. Query order
/// is unspecified for both functions and tables; it has no semantic meaning.
#[derive(Clone, Debug)]
pub struct QueryMap<B: FieldBackend = PrimeField> {
  pub(crate) tables: Vec<QueryTable<B>>,
  /// Callable ID of `tables[0]`. Zero for memoized programs; equal to
  /// `num_functions` when `program.no_memoize` is enabled (so zero function
  /// `QueryTable`s are allocated, and `tables` holds only static `Map`s).
  pub(crate) table_offset: usize,
  pub(crate) budget: crate::budget::Budget,
}

impl<B: FieldBackend> QueryMap<B> {
  /// Tables built from precomputed [`QueryTableTemplate`]s (zero per-execution
  /// layout recomputation).
  pub(crate) fn from_templates(
    templates: &[QueryTableTemplate],
    field: B,
  ) -> Self {
    Self {
      tables: templates
        .iter()
        .map(|template| QueryTable::from_template(template, field))
        .collect(),
      table_offset: 0,
      budget: Default::default(),
    }
  }

  /// Allocate only static-map slots (`num_functions..num_functions + num_maps`)
  /// when `program.no_memoize` is enabled, avoiding any function `QueryTable`
  /// allocation whatsoever.
  pub(crate) fn from_maps_only(
    num_functions: usize,
    map_templates: &[QueryTableTemplate],
    field: B,
  ) -> Self {
    Self {
      tables: map_templates
        .iter()
        .map(|template| QueryTable::from_template(template, field))
        .collect(),
      table_offset: num_functions,
      budget: Default::default(),
    }
  }

  #[inline]
  pub(crate) fn table(&self, callable: usize) -> Option<&QueryTable<B>> {
    callable.checked_sub(self.table_offset).and_then(|i| self.tables.get(i))
  }

  #[inline]
  pub(crate) fn table_mut(
    &mut self,
    callable: usize,
  ) -> Option<&mut QueryTable<B>> {
    callable.checked_sub(self.table_offset).and_then(|i| self.tables.get_mut(i))
  }

  /// Tables of the given input widths whose row columns (inputs, then
  /// outputs) are `u32`s where marked, else field elements.
  #[cfg(test)]
  pub(crate) fn new<'a>(
    tables: impl Iterator<Item = (usize, &'a [bool])>,
    field: B,
  ) -> Self {
    Self {
      tables: tables
        .map(|(inputs, narrow)| QueryTable::new(inputs, narrow, field))
        .collect(),
      table_offset: 0,
      budget: Default::default(),
    }
  }
  /// Record the references of the functions `plan` names.
  pub(crate) fn record_refs(&mut self, plan: &crate::refs::RefPlan) {
    if self.table_offset != 0 {
      return;
    }
    for (table, function) in self.tables.iter_mut().zip(&plan.functions) {
      table.refs = function.as_ref().map(|_| Default::default());
    }
  }
  /// Free the chunks prefetched for rows that never came.
  pub(crate) fn drop_prefetched(&mut self) {
    self.tables.iter_mut().for_each(QueryTable::drop_prefetched);
  }
  /// Drop lookup indexes for every non-static table not marked in `keep_table`,
  /// returning total bytes released back to the record reservation.
  #[cfg_attr(not(feature = "stark"), allow(dead_code))]
  pub(crate) fn drop_indexes(&mut self, keep_table: &[bool]) -> usize {
    let mut freed = 0usize;
    for (idx, table) in self.tables.iter_mut().enumerate() {
      if !keep_table.get(self.table_offset + idx).copied().unwrap_or(false) {
        freed += table.drop_index();
      }
    }
    freed
  }
  /// Regroup every table's recorded references by block of rows
  /// ([`crate::refs`]).
  pub(crate) fn compact_refs(
    &mut self,
  ) -> Result<(), crate::budget::BudgetError> {
    let start = std::time::Instant::now();
    let compact = |table: &mut QueryTable<B>| {
      let rows = table.rows_len();
      match &mut table.refs {
        Some(refs) => refs.compact(rows, &table.budget),
        None => Ok(()),
      }
    };
    #[cfg(feature = "parallel")]
    {
      use rayon::prelude::*;
      self.tables.par_iter_mut().try_for_each(compact)?;
    }
    #[cfg(not(feature = "parallel"))]
    self.tables.iter_mut().try_for_each(compact)?;
    if std::env::var_os("AIUR_POPULATION_REPORT").is_some() {
      eprintln!(
        "[aiur] row references compacted in {:.2}s",
        start.elapsed().as_secs_f64()
      );
    }
    Ok(())
  }
  /// Track honest heights for the functions whose SCC `sccs` names.
  pub(crate) fn track_depth(&mut self, sccs: &[u32]) {
    if self.table_offset != 0 {
      return;
    }
    for (table, &scc) in self.tables.iter_mut().zip(sccs) {
      table.set_track_depth(scc != crate::trace::depth::NO_SCC);
    }
  }
  pub(crate) fn reserve_with(
    &mut self,
    reservation: Option<&crate::budget::RecordReservation>,
  ) {
    self.budget = crate::budget::Budget(reservation.cloned());
    for table in &mut self.tables {
      table.budget = self.budget.clone();
    }
  }
  pub fn len(&self) -> usize {
    self
      .tables
      .iter()
      .map(|table| match &table.static_map {
        Some(map) => map.counts.iter().filter(|&&count| count != 0).count(),
        None => table.len(),
      })
      .sum()
  }
  pub fn is_empty(&self) -> bool {
    self.tables.iter().all(|table| match &table.static_map {
      Some(map) => map.counts.iter().all(|&count| count == 0),
      None => table.len() == 0,
    })
  }
  /// Multiplicities in the original fixed map's row order, including unused
  /// rows. Function callables and unknown IDs have no fixed counts.
  pub fn fixed_counts(&self, callable: usize) -> Option<&[u64]> {
    self.table(callable)?.static_map.as_ref().map(|map| &*map.counts)
  }
  /// Stored rows for one callable. Fixed maps include unused rows; function
  /// callables count distinct memoized queries (0 when `program.no_memoize`
  /// skips function table allocation), without scanning their payloads.
  pub fn callable_rows(&self, callable: usize) -> Option<usize> {
    if callable < self.table_offset {
      return Some(0);
    }
    self.table(callable).map(QueryTable::len)
  }
  /// Number of allocated `QueryTable` slots (0 for functions when
  /// `program.no_memoize` is enabled; only static maps remain).
  pub fn allocated_table_count(&self) -> usize {
    self.tables.len()
  }
  /// Iterate over the recorded `(args, output)` rows of one callable without
  /// scanning other tables. Fixed maps omit unused rows.
  pub fn callable_iter(
    &self,
    callable: usize,
  ) -> impl Iterator<Item = (Cow<'_, [B::Element]>, QueryOutputRef<'_, B::Element>)>
  {
    self.table(callable).into_iter().flat_map(|table| {
      (0..table.len())
        .filter(move |&row| table.static_map.is_none() || table.count(row) != 0)
        .map(move |row| (table.input(row), table.output(row)))
    })
  }
  /// Visit every recorded `(args, output, multiplicity)` row of `callable`
  /// reusing caller-supplied `in_buf` and `out_buf` so packed/dynamic tables
  /// incur zero per-row heap allocations. Fixed maps omit unused rows.
  pub fn for_each_row_in<F>(
    &self,
    callable: usize,
    in_buf: &mut Vec<B::Element>,
    out_buf: &mut Vec<B::Element>,
    mut f: F,
  ) where
    F: FnMut(&[B::Element], &[B::Element], u64),
  {
    let Some(table) = self.table(callable) else {
      return;
    };
    let rows = table.len();
    if table.static_map.is_some() {
      for row in 0..rows {
        let mult = table.count(row);
        if mult == 0 {
          continue;
        }
        let args = table.input_in(row, in_buf);
        let out = table.output_in(row, out_buf);
        f(args, out, mult);
      }
    } else {
      for row in 0..rows {
        let mult = table.count(row);
        let args = table.input_in(row, in_buf);
        let out = table.output_in(row, out_buf);
        f(args, out, mult);
      }
    }
  }
  pub fn get(
    &self,
    key: &QueryInput<B::Element>,
  ) -> Option<QueryOutputRef<'_, B::Element>> {
    self.get_ref(key.function, &key.args)
  }
  fn get_ref(
    &self,
    function: usize,
    args: &[B::Element],
  ) -> Option<QueryOutputRef<'_, B::Element>> {
    let table = self.table(function)?;
    if let Some(map) = &table.static_map {
      let row = map.binding.row(args).ok()?;
      let multiplicity = *map.counts.get(row)?;
      return (multiplicity != 0).then(|| QueryOutputRef {
        output: Cow::Borrowed(map.binding.output(row)),
        multiplicity,
      });
    }
    table.lookup(args).1.map(|row| table.output(row))
  }
  pub(crate) fn bind_maps(
    &mut self,
    maps: &[Arc<crate::maps::PreparedMap<B>>],
  ) {
    let offset = self.tables.len() - maps.len();
    for (table, binding) in self.tables[offset..].iter_mut().zip(maps) {
      table.static_map = Some(crate::maps::MapRecord::new(binding.clone()));
    }
  }
  /// Bind static maps without allocating multiplicity count buffers (used by
  /// pure advice evaluation where only the return value is consumed).
  pub(crate) fn bind_maps_uncounted(
    &mut self,
    maps: &[Arc<crate::maps::PreparedMap<B>>],
  ) {
    let offset = self.tables.len() - maps.len();
    for (table, binding) in self.tables[offset..].iter_mut().zip(maps) {
      table.static_map =
        Some(crate::maps::MapRecord::new_uncounted(binding.clone()));
    }
  }
  pub fn iter(
    &self,
  ) -> impl Iterator<
    Item = (QueryInputRef<'_, B::Element>, QueryOutputRef<'_, B::Element>),
  > {
    let table_offset = self.table_offset;
    self.tables.iter().enumerate().flat_map(move |(idx, table)| {
      let function = table_offset + idx;
      (0..table.len())
        .filter(move |&row| table.static_map.is_none() || table.count(row) != 0)
        .map(move |row| {
          (
            QueryInputRef { function, args: table.input(row) },
            table.output(row),
          )
        })
    })
  }
  pub fn keys(&self) -> impl Iterator<Item = QueryInputRef<'_, B::Element>> {
    self.iter().map(|(key, _)| key)
  }
  pub fn values(&self) -> impl Iterator<Item = QueryOutputRef<'_, B::Element>> {
    self.iter().map(|(_, output)| output)
  }
}

impl<B: FieldBackend> PartialEq for QueryMap<B> {
  fn eq(&self, other: &Self) -> bool {
    self.len() == other.len()
      && self.iter().all(|(key, value)| {
        other.get_ref(key.function, &key.args) == Some(value)
      })
  }
}
impl<B: FieldBackend> Eq for QueryMap<B> {}

/// Per-call metadata for one invocation of a mutable function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct MutableCallMeta {
  t_in: u64,
  t_out: u64,
  ram_event_start: usize,
  ram_event_end: usize,
  direct_ram_start: usize,
  direct_ram_end: usize,
  subcalls_start: usize,
  subcalls_end: usize,
}

/// Zero-copy view of one recorded mutable function invocation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MutableCallRecordRef<'a, F = u64> {
  pub t_in: u64,
  pub args: &'a [F],
  pub t_out: u64,
  pub output: &'a [F],
  /// Dynamic span `[ram_event_start, ram_event_end)` in [`crate::ram::RamAccessLog`]
  /// covering this call and all its descendants.
  pub ram_event_start: usize,
  pub ram_event_end: usize,
  /// Exact indices in [`crate::ram::RamAccessLog`] of direct `Alloc`/`Read`/`Write`
  /// operations executed directly by this frame, in chronological order.
  pub direct_ram_events: &'a [usize],
  /// Direct mutable subcalls `(callee_fn_id, child_record_idx)` executed by
  /// this frame, in chronological order.
  pub mutable_subcalls: &'a [(usize, usize)],
}

/// Owned snapshot of one recorded mutable function invocation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct MutableCallRecord<F = u64> {
  pub t_in: u64,
  pub args: Vec<F>,
  pub t_out: u64,
  pub output: Vec<F>,
  pub ram_event_start: usize,
  pub ram_event_end: usize,
  pub direct_ram_events: Vec<usize>,
  pub mutable_subcalls: Vec<(usize, usize)>,
}

impl<F: Copy> MutableCallRecordRef<'_, F> {
  pub fn to_owned_record(self) -> MutableCallRecord<F> {
    MutableCallRecord {
      t_in: self.t_in,
      args: self.args.to_vec(),
      t_out: self.t_out,
      output: self.output.to_vec(),
      ram_event_start: self.ram_event_start,
      ram_event_end: self.ram_event_end,
      direct_ram_events: self.direct_ram_events.to_vec(),
      mutable_subcalls: self.mutable_subcalls.to_vec(),
    }
  }
}

/// Append-only call record table for a single push-log function (either a
/// mutable function or any pure function in a `Program.no_memoize` program).
///
/// Unlike [`QueryTable`], this stores **no** `RowIndex`, **no** hash table,
/// **no** probing, and **no** multiplicity column: every call gets its own
/// distinct row with fixed multiplicity `active = 1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MutableCallTable<F = u64> {
  input_width: usize,
  output_width: usize,
  records: Vec<MutableCallMeta>,
  args: Vec<F>,
  outputs: Vec<F>,
  direct_ram_events: Vec<usize>,
  mutable_subcalls: Vec<(usize, usize)>,
}

impl<F: Copy> MutableCallTable<F> {
  pub fn new(input_width: usize, output_width: usize) -> Self {
    Self {
      input_width,
      output_width,
      records: Vec::new(),
      args: Vec::new(),
      outputs: Vec::new(),
      direct_ram_events: Vec::new(),
      mutable_subcalls: Vec::new(),
    }
  }

  #[inline]
  pub fn input_width(&self) -> usize {
    self.input_width
  }

  #[inline]
  pub fn output_width(&self) -> usize {
    self.output_width
  }

  #[inline]
  pub fn len(&self) -> usize {
    self.records.len()
  }

  #[inline]
  pub fn is_empty(&self) -> bool {
    self.records.is_empty()
  }

  /// Reserve the next append-only record slot on entry to a mutable call.
  #[inline]
  pub fn start(
    &mut self,
    t_in: u64,
    args: &[F],
    zero: F,
    ram_event_start: usize,
  ) -> usize {
    debug_assert_eq!(args.len(), self.input_width);
    let idx = self.records.len();
    self.args.extend_from_slice(args);
    self.outputs.resize(self.outputs.len() + self.output_width, zero);
    self.records.push(MutableCallMeta {
      t_in,
      t_out: t_in,
      ram_event_start,
      ram_event_end: ram_event_start,
      direct_ram_start: 0,
      direct_ram_end: 0,
      subcalls_start: 0,
      subcalls_end: 0,
    });
    idx
  }

  /// Complete a started mutable call record on return.
  #[inline]
  pub fn finish(
    &mut self,
    idx: usize,
    t_out: u64,
    output: &[F],
    ram_event_end: usize,
    direct_ram: &[usize],
    subcalls: &[(usize, usize)],
  ) {
    debug_assert_eq!(output.len(), self.output_width);
    let out_start = idx * self.output_width;
    self.outputs[out_start..out_start + self.output_width]
      .copy_from_slice(output);
    let direct_ram_start = self.direct_ram_events.len();
    self.direct_ram_events.extend_from_slice(direct_ram);
    let direct_ram_end = self.direct_ram_events.len();
    let subcalls_start = self.mutable_subcalls.len();
    self.mutable_subcalls.extend_from_slice(subcalls);
    let subcalls_end = self.mutable_subcalls.len();
    let meta = &mut self.records[idx];
    meta.t_out = t_out;
    meta.ram_event_end = ram_event_end;
    meta.direct_ram_start = direct_ram_start;
    meta.direct_ram_end = direct_ram_end;
    meta.subcalls_start = subcalls_start;
    meta.subcalls_end = subcalls_end;
  }

  /// Borrow record `idx`.
  #[inline]
  pub fn get(&self, idx: usize) -> Option<MutableCallRecordRef<'_, F>> {
    let meta = *self.records.get(idx)?;
    let arg_start = idx * self.input_width;
    let out_start = idx * self.output_width;
    Some(MutableCallRecordRef {
      t_in: meta.t_in,
      args: &self.args[arg_start..arg_start + self.input_width],
      t_out: meta.t_out,
      output: &self.outputs[out_start..out_start + self.output_width],
      ram_event_start: meta.ram_event_start,
      ram_event_end: meta.ram_event_end,
      direct_ram_events: &self.direct_ram_events
        [meta.direct_ram_start..meta.direct_ram_end],
      mutable_subcalls: &self.mutable_subcalls
        [meta.subcalls_start..meta.subcalls_end],
    })
  }

  /// Iterate over all recorded calls of this mutable function in entry order.
  pub fn iter(
    &self,
  ) -> impl ExactSizeIterator<Item = MutableCallRecordRef<'_, F>> {
    (0..self.len()).map(|i| self.get(i).unwrap())
  }
}

/// Per-function collection of append-only [`MutableCallTable`]s.
///
/// When `program.no_memoize` is `false`, pure functions leave their table
/// empty and continue using memoized [`QueryMap`]. When `program.no_memoize`
/// is `true`, EVERY function (mutable and pure alike) bump-pushes its calls
/// here with zero `QueryMap` allocation or hashing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MutableQueryLog<F = u64> {
  tables: Vec<MutableCallTable<F>>,
}

impl<F> Default for MutableQueryLog<F> {
  fn default() -> Self {
    Self { tables: Vec::new() }
  }
}

impl<F: Copy> MutableQueryLog<F> {
  pub fn new() -> Self {
    Self::default()
  }

  pub fn from_widths(widths: impl IntoIterator<Item = (usize, usize)>) -> Self {
    Self {
      tables: widths
        .into_iter()
        .map(|(in_w, out_w)| MutableCallTable::new(in_w, out_w))
        .collect(),
    }
  }

  #[inline]
  pub fn function_count(&self) -> usize {
    self.tables.len()
  }

  #[inline]
  pub fn table(&self, function: usize) -> Option<&MutableCallTable<F>> {
    self.tables.get(function)
  }

  #[inline]
  pub fn table_mut(
    &mut self,
    function: usize,
  ) -> Option<&mut MutableCallTable<F>> {
    self.tables.get_mut(function)
  }

  pub fn tables(&self) -> &[MutableCallTable<F>] {
    &self.tables
  }

  /// Total number of recorded mutable calls across all functions.
  pub fn len(&self) -> usize {
    self.tables.iter().map(MutableCallTable::len).sum()
  }

  pub fn is_empty(&self) -> bool {
    self.tables.iter().all(MutableCallTable::is_empty)
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  #[should_panic(expected = "started in a (1, 1) table")]
  fn rows_of_other_widths_are_rejected() {
    let mut table = QueryTable::wide(1, 1, PrimeField::new(97).unwrap());
    let _ = table.start(&[1], 2, 0);
  }

  #[test]
  fn fixed_tables_skip_unused_rows_and_compare_without_query_order() {
    let field = PrimeField::new(97).unwrap();
    let program: crate::Program = serde_json::from_value(serde_json::json!({
            "version": 1, "modulus": 97, "enums": [], "functions": [], "entries": [],
            "maps": [{"name": "id", "params": [{"kind": "field"}],
                "result": {"kind": "tuple", "items": [{"kind": "field"}]},
                "input": 0, "output": 0}],
            "tables": [{"name": "values", "type": {"kind": "tuple", "items": [{"kind": "field"}]},
                "rows": [[2], [0], [1]]}]
        }))
        .unwrap();
    let program = program.check().unwrap();
    let bindings = crate::maps::MapOverrides::new().bind(&program).unwrap();
    let mut queries =
      QueryMap::new([(1, &[false, false][..])].into_iter(), field);
    queries.bind_maps(&bindings);
    assert!(queries.is_empty());
    assert_eq!(queries.len(), 0);
    assert_eq!(queries.iter().count(), 0);
    let mut reordered = queries.clone();
    for (record, order) in
      [(&mut queries, [1, 2, 1]), (&mut reordered, [2, 1, 1])]
    {
      for input in order {
        record.tables[0]
          .static_map
          .as_mut()
          .unwrap()
          .call(&[input], &mut [0])
          .unwrap();
      }
    }
    assert_eq!(queries, reordered);
    assert!(!queries.is_empty());
    assert_eq!(queries.len(), 2);
    assert_eq!(queries.iter().count(), 2);
    assert!(queries.get_ref(0, &[0]).is_none());
    assert_eq!(queries.get_ref(0, &[1]).unwrap().multiplicity, 2);
    assert_eq!(queries.get_ref(0, &[2]).unwrap().multiplicity, 1);
    assert!(queries.values().all(|value| value.multiplicity != 0));
  }

  #[test]
  fn dense_front_index_keeps_sparse_keys_and_arity_checks() {
    let mut table = QueryTable::wide(1, 1, PrimeField::new(97).unwrap());
    let early =
      table.start(&[80], table.widths().1, table.lookup(&[80]).0).unwrap();
    table.finish(early, &[5]).unwrap();
    let large = table
      .start(&[u64::MAX], table.widths().1, table.lookup(&[u64::MAX]).0)
      .unwrap();
    table.finish(large, &[6]).unwrap();
    for key in 0..200 {
      if key != 80 {
        let row = table
          .start(&[key], table.widths().1, table.lookup(&[key]).0)
          .unwrap();
        table.finish(row, &[key]).unwrap();
      }
    }
    assert_eq!(table.lookup(&[80]).1, Some(early));
    assert_eq!(table.lookup(&[u64::MAX]).1, Some(large));
    assert!(table.lookup(&[0, 1]).1.is_none());
    assert!(table.lookup(&[]).1.is_none());
    assert_eq!(table.direct_data.len(), 1);
  }

  #[test]
  fn mixed_columns_round_trip_and_keep_charges_exact() {
    use crate::budget::{Budget, RecordPool};
    let pool = RecordPool::new(1 << 30, 8);
    let reservation = pool.try_admit().unwrap().unwrap();
    // The Goldilocks modulus.
    let field = PrimeField::new(0xffff_ffff_0000_0001).unwrap();
    let wide = 0xffff_ffff_0000_0000;
    // Inputs (u32, field, u32), outputs (field, u32).
    let mut table =
      QueryTable::new(3, &[true, false, true, false, true], field);
    table.budget = Budget(Some(reservation.clone()));
    let rows = 10_000u64;
    let key = |i: u64| [i, wide - i, u64::from(u32::MAX) - i];
    for i in 0..rows {
      let args = key(i);
      let row = table.start(&args, 2, table.lookup(&args).0).unwrap();
      table.finish(row, &[wide - 2 * i, i * 3]).unwrap();
    }
    let (payload, vectors, index) = table.storage_usage();
    assert_eq!(reservation.bytes(), vectors + index);
    assert_eq!(payload, 10_000 * (3 * 4 + 2 * 8));
    let mut buffer = vec![];
    for i in 0..rows {
      let args = key(i);
      let row = table.lookup(&args).1.unwrap();
      assert_eq!(row, usize::try_from(i).unwrap());
      assert!(
        table.lookup(&[i, wide - i - 1, u64::from(u32::MAX) - i]).1.is_none()
      );
      assert_eq!(*table.input(row), args);
      assert_eq!(*table.output(row).output, [wide - 2 * i, i * 3]);
      assert_eq!(table.input_in(row, &mut buffer), args);
      assert_eq!(table.output_in(row, &mut buffer), [wide - 2 * i, i * 3]);
      let mut out = [0; 5];
      table.read_row(row, &mut out);
      assert_eq!(out, [args[0], args[1], args[2], wide - 2 * i, i * 3]);
      let mut out = [0; 2];
      table.read_output(row, &mut out);
      assert_eq!(out, [wide - 2 * i, i * 3]);
    }
    drop(table);
    reservation.release(reservation.bytes());
  }

  #[test]
  fn values_beyond_u32_columns_fail_loudly() {
    let field = PrimeField::new(0xffff_ffff_0000_0001).unwrap();
    let mut table = QueryTable::new(2, &[true, false, true], field);
    let too_wide = 1 << 32;
    let args = [too_wide, 5];
    let error = table.start(&args, 1, table.lookup(&args).0).unwrap_err();
    assert!(matches!(error, StorageError::Invalid(NARROW_OVERFLOW)));
    assert_eq!(table.len(), 0);
    assert!(table.lookup(&args).1.is_none());
    let args = [u64::from(u32::MAX), too_wide];
    let row = table.start(&args, 1, table.lookup(&args).0).unwrap();
    let error = table.finish(row, &[too_wide]).unwrap_err();
    assert!(matches!(error, StorageError::Invalid(NARROW_OVERFLOW)));
    assert_eq!(table.count(row), 0);
    table.finish(row, &[u64::from(u32::MAX)]).unwrap();
    assert_eq!(*table.output(row).output, [u64::from(u32::MAX)]);
    assert_eq!(*table.input(row), args);
  }

  #[test]
  fn narrow_lookups_compare_canonical_values() {
    let mut table =
      QueryTable::new(1, &[true, true], PrimeField::new(97).unwrap());
    // Keys beyond the dense index go through the hash index.
    for key in [5u64, 96, 1 << 20] {
      let row = table.start(&[key], 1, table.lookup(&[key]).0).unwrap();
      table.finish(row, &[key % 7]).unwrap();
    }
    assert_eq!(table.storage_usage().0, 3 * 2 * 4);
    assert_eq!(table.lookup(&[1 << 20]).1, Some(2));
    assert_eq!(table.lookup(&[(1 << 20) + 1]).1, None);
    let mut buffer = vec![];
    assert_eq!(table.output_in(2, &mut buffer), [(1 << 20) % 7]);
    assert_eq!(table.input_in(1, &mut buffer), [96]);
  }

  #[test]
  fn equal_tags_still_compare_keys() {
    let mut table = QueryTable::wide(2, 1, PrimeField::new(97).unwrap());
    // Two keys whose hashes share a tag (here the whole hash): the index
    // must tell them apart by their rows.
    let hash = 0xdead_beef_0000_0001;
    let first = table.start(&[1, 2], table.widths().1, hash).unwrap();
    table.finish(first, &[3]).unwrap();
    let second = table.start(&[2, 1], table.widths().1, hash).unwrap();
    table.finish(second, &[4]).unwrap();
    let find = |args: &[u64]| {
      table
        .index
        .find(tag(hash), |row| *table.input(row as usize) == *args)
        .map(|row| row as usize)
    };
    assert_eq!(find(&[1, 2]), Some(first));
    assert_eq!(find(&[2, 1]), Some(second));
    assert_eq!(find(&[1, 1]), None);
    assert_eq!(*table.output(second).output, [4]);
  }

  #[test]
  fn pending_rows_survive_growth_and_counts_do_not_wrap() {
    let mut table = QueryTable::wide(1, 1, PrimeField::new(97).unwrap());
    let first =
      table.start(&[0], table.widths().1, table.lookup(&[0]).0).unwrap();
    for i in 1..10_000 {
      let (hash, found) = table.lookup(&[i]);
      assert!(found.is_none());
      let row = table.start(&[i], table.widths().1, hash).unwrap();
      table.finish(row, &[i + 1]).unwrap();
    }
    assert_eq!(table.lookup(&[0]).1, Some(first));
    assert_eq!(table.count(first), 0);
    table.finish(first, &[42]).unwrap();
    assert_eq!(*table.output(first).output, [42]);
    table.meta.row_mut(first)[0] = u32::MAX;
    assert_eq!(table.bump(first), None);
    assert_eq!(table.count(first), u64::from(u32::MAX));
  }

  #[test]
  fn clear_storage_releases_exact_budget_and_allows_reuse() {
    use crate::budget::{Budget, RecordPool};
    let pool = RecordPool::new(1 << 24, 8);
    let reservation = pool.try_admit().unwrap().unwrap();
    let mut table =
      QueryTable::new(1, &[true, false], PrimeField::new(97).unwrap());
    table.budget = Budget(Some(reservation.clone()));
    for i in 0..2048u64 {
      let args = [i];
      let row = table.start(&args, 1, table.lookup(&args).0).unwrap();
      table.finish(row, &[i % 97]).unwrap();
    }
    assert!(reservation.bytes() > 0);
    assert_eq!(table.len(), 2048);
    table.clear_storage();
    assert_eq!(table.len(), 0);
    assert_eq!(reservation.bytes(), 0);
    assert_eq!(table.lookup(&[42]).1, None);
    // Table remains usable if written again.
    let row = table.start(&[42], 1, table.lookup(&[42]).0).unwrap();
    table.finish(row, &[7]).unwrap();
    assert_eq!(table.lookup(&[42]).1, Some(0));
    assert_eq!(*table.output(0).output, [7]);
    table.clear_storage();
    assert_eq!(reservation.bytes(), 0);
  }

  #[test]
  fn paged_direct_index_handles_nonzero_offset_sparsity_and_clear() {
    let field = PrimeField::new(0xffff_ffff_0000_0001).unwrap();
    let mut table = QueryTable::new(1, &[true, true], field);
    // Keys starting at a large non-zero ROM offset (e.g. 10M) land in a direct
    // page without `min_skipped_key` poisoning or touching `RowIndex`.
    let base = 10_000_000u64;
    for offset in [100u64, 0, 50, 1023, 2048] {
      let key = base + offset;
      let (h, found) = table.lookup(&[key]);
      assert_eq!(found, None);
      let r = table.start(&[key], 1, h).unwrap();
      table.finish(r, &[key * 3]).unwrap();
    }
    assert_eq!(table.index.allocated_bytes(), 0);
    for offset in [100u64, 0, 50, 1023, 2048] {
      let key = base + offset;
      let row = table.lookup(&[key]).1.unwrap();
      assert_eq!(*table.output(row).output, [key * 3]);
    }

    // Exceeding `DIRECT_MIN_PAGES` with strictly 1 key per page switches new
    // pages to `PAGE_HASH_OWNED` (`index`) without shadowing earlier direct
    // pages.
    for p in 0..(DIRECT_MIN_PAGES + 8) {
      let key = ((p + 50) * DIRECT_PAGE_SIZE + 7) as u64;
      let (h, found) = table.lookup(&[key]);
      assert_eq!(found, None);
      let r = table.start(&[key], 1, h).unwrap();
      table.finish(r, &[key * 5]).unwrap();
    }
    assert!(table.index.allocated_bytes() > 0);
    assert_eq!(table.direct_data.len(), DIRECT_MIN_PAGES);
    for p in 0..(DIRECT_MIN_PAGES + 8) {
      let key = ((p + 50) * DIRECT_PAGE_SIZE + 7) as u64;
      let row = table.lookup(&[key]).1.unwrap();
      assert_eq!(*table.output(row).output, [key * 5]);
    }

    // `clear_storage` resets direct pages and index cleanly.
    table.clear_storage();
    assert!(table.direct_pages.is_empty());
    assert_eq!(table.direct_data.len(), 0);
    assert_eq!(table.index.allocated_bytes(), 0);
    for key in 0..300u64 {
      let (h, found) = table.lookup(&[key]);
      assert_eq!(found, None);
      let r = table.start(&[key], 1, h).unwrap();
      table.finish(r, &[key]).unwrap();
    }
    assert_eq!(table.direct_data.len(), 1);
    assert_eq!(table.index.allocated_bytes(), 0);
  }

  #[cfg(feature = "native")]
  #[test]
  fn lookup_and_fixed_paths_share_hashes_for_u32_element_backend() {
    // A `FieldBackend<Word = u64>` whose `Element` is a `u32` (whose `Hash`
    // writes a `u32`, NOT a `u64`), exercising hash agreement between
    // `lookup_or_start_fixed` / `lookup_fixed` and `lookup` / `start`.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
    struct Small(u32);
    impl std::fmt::Display for Small {
      fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
      }
    }
    #[derive(Clone, Copy, Debug)]
    struct SmallField;
    impl FieldBackend for SmallField {
      type Word = u64;
      type Element = Small;
      fn modulus(self) -> u64 {
        97
      }
      fn from_word(self, x: u64) -> Small {
        Small(u32::try_from(x % 97).unwrap())
      }
      fn to_word(self, x: Small) -> u64 {
        u64::from(x.0)
      }
      fn add(self, a: Small, b: Small) -> Small {
        Small((a.0 + b.0) % 97)
      }
      fn sub(self, a: Small, b: Small) -> Small {
        Small((a.0 + 97 - b.0) % 97)
      }
      fn neg(self, a: Small) -> Small {
        Small((97 - a.0) % 97)
      }
      fn mul(self, a: Small, b: Small) -> Small {
        Small((a.0 * b.0) % 97)
      }
      fn inverse(self, a: Small) -> Option<Small> {
        (1..97).map(Small).find(|&b| self.mul(a, b) == Small(1))
      }
    }

    let mut table = QueryTable::wide(2, 1, SmallField);
    // Populate via `lookup_or_start_fixed`, verify `lookup` & `lookup_fixed` hit.
    for a in 0..10u32 {
      for b in 0..10u32 {
        let args = [Small(a), Small(b)];
        let FixedStep::Started(row) =
          table.lookup_or_start_fixed::<2, 1>(&args, None)
        else {
          panic!("expected miss for ({a}, {b})");
        };
        table.finish_with_depth(row, &[Small((a + b) % 97)], None).unwrap();
        let (h_lookup, found_lookup) = table.lookup(&args);
        let (h_fixed, found_fixed) = table.lookup_fixed(&args);
        assert_eq!(h_lookup, h_fixed);
        assert_eq!(found_lookup, Some(row));
        assert_eq!(found_fixed, Some(row));
      }
    }
    // Populate via `lookup` + `start`, verify `lookup_or_start_fixed` hits and reads output.
    let extra_args = [Small(42), Small(55)];
    let (h, found) = table.lookup(&extra_args);
    assert_eq!(found, None);
    let row = table.start(&extra_args, 1, h).unwrap();
    table.finish(row, &[Small(0)]).unwrap();
    let mut out = [Small(96)];
    let step = table.lookup_or_start_fixed::<2, 1>(&extra_args, Some(&mut out));
    assert!(matches!(step, FixedStep::Cached(r, 0) if r == row));
    assert_eq!(out, [Small(0)]);
  }

  #[test]
  fn drop_index_releases_budget_and_rebuilds_lazily_on_lookup() {
    use crate::budget::RecordPool;

    let field = PrimeField::new(0xffff_ffff_0000_0001).unwrap();
    let pool = RecordPool::new(1 << 26, 8);
    let reservation = pool.try_admit().unwrap().unwrap();
    let mut table = QueryTable::wide(2, 1, field);
    table.budget = crate::budget::Budget(Some(reservation.clone()));
    for i in 0..512u64 {
      let args = [i, i * 3 + 1];
      let (hash, found) = table.lookup(&args);
      assert_eq!(found, None);
      let row = table.start(&args, 1, hash).unwrap();
      table.finish(row, &[i + 7]).unwrap();
    }
    table.drop_prefetched();
    let before = reservation.bytes();
    let freed = table.drop_index();
    assert!(freed > 0);
    assert_eq!(reservation.bytes(), before - freed);
    assert_eq!(table.len(), 512);
    // Row reads still work without rebuilding the index.
    let mut out = [0u64; 1];
    table.read_output(42, &mut out);
    assert_eq!(out, [49]);
    // Fallback lookup lazily rebuilds the index and finds every row.
    for i in 0..512u64 {
      let row = usize::try_from(i).unwrap();
      assert_eq!(table.lookup(&[i, i * 3 + 1]).1, Some(row));
    }
    assert_eq!(table.lookup(&[9999, 0]).1, None);
  }

  #[test]
  fn dynamic_chunks_pack_u32_and_widen_selectively_with_exact_budget() {
    use crate::budget::{Budget, RecordPool};

    let field = PrimeField::new(0xffff_ffff_0000_0001).unwrap();
    let big = 0xffff_ffff_0000_0000u64;
    let pool = RecordPool::new(1 << 28, 8);
    let reservation = pool.try_admit().unwrap().unwrap();

    // All-field table (`DynamicWide`): narrow rows stay 4 B/word; only a chunk
    // receiving a value >= 2^32 (either in `start` or `finish`) widens to 8 B.
    let mut wide_tbl = QueryTable::wide(2, 1, field);
    wide_tbl.budget = Budget(Some(reservation.clone()));
    let rows_per_chunk = wide_tbl.dynamic.rows_per_chunk();
    let total_rows = rows_per_chunk * 2 + 5;
    for i in 0..total_rows {
      let args = [i as u64, (i * 3) as u64];
      let (h, found) = wide_tbl.lookup(&args);
      assert_eq!(found, None);
      let row = wide_tbl.start(&args, 1, h).unwrap();
      // Only chunk 1 gets a wide value, written on `finish`.
      let out = if i == rows_per_chunk + 7 { big - 1 } else { (i + 11) as u64 };
      wide_tbl.finish(row, &[out]).unwrap();
    }
    let (payload, vectors, index) = wide_tbl.storage_usage();
    assert_eq!(reservation.bytes(), vectors + index);
    // Chunks 0 and 2 stayed `Narrow` (12 B/row); chunk 1 widened (24 B/row).
    let expected_payload =
      (rows_per_chunk + 5) * 3 * 4 + rows_per_chunk * 3 * 8;
    assert_eq!(payload, expected_payload);
    for i in 0..total_rows {
      let args = [i as u64, (i * 3) as u64];
      let row = wide_tbl.lookup(&args).1.unwrap();
      assert_eq!(row, i);
      let expected_out =
        if i == rows_per_chunk + 7 { big - 1 } else { (i + 11) as u64 };
      assert_eq!(*wide_tbl.output(row).output, [expected_out]);
    }
    wide_tbl.clear_storage();
    assert_eq!(reservation.bytes(), 0);

    // Mixed `(u32, field) -> (field, u32)` table (`DynamicMixed`): stays narrow
    // when field columns hold < 2^32 values, widens selectively to `Mixed`
    // only on chunks that see a wide field value, and still rejects u32
    // column overflow.
    let mut mixed_tbl = QueryTable::new(2, &[true, false, false, true], field);
    mixed_tbl.budget = Budget(Some(reservation.clone()));
    let mixed_per_chunk = mixed_tbl.dynamic.rows_per_chunk();
    for i in 0..(mixed_per_chunk + 4) {
      let wide_arg =
        if i == mixed_per_chunk + 1 { big } else { (i * 5) as u64 };
      let args = [i as u64, wide_arg];
      let (h, found) = mixed_tbl.lookup(&args);
      assert_eq!(found, None);
      let row = mixed_tbl.start(&args, 2, h).unwrap();
      mixed_tbl.finish(row, &[wide_arg.saturating_sub(1), i as u64]).unwrap();
    }
    let (payload, vectors, index) = mixed_tbl.storage_usage();
    assert_eq!(reservation.bytes(), vectors + index);
    // Chunk 0 stayed `Narrow` (4*4 = 16 B/row); chunk 1 widened to `Mixed` (6*4 = 24 B/row).
    assert_eq!(payload, mixed_per_chunk * 16 + 4 * 24);
    assert!(matches!(
      mixed_tbl.start(&[1u64 << 32, 0], 2, 0),
      Err(StorageError::Invalid(NARROW_OVERFLOW))
    ));
    mixed_tbl.drop_index();
    for i in 0..(mixed_per_chunk + 4) {
      let wide_arg =
        if i == mixed_per_chunk + 1 { big } else { (i * 5) as u64 };
      let row = mixed_tbl.lookup(&[i as u64, wide_arg]).1.unwrap();
      assert_eq!(row, i);
      assert_eq!(
        *mixed_tbl.output(row).output,
        [wide_arg.saturating_sub(1), i as u64]
      );
    }
    mixed_tbl.clear_storage();
    assert_eq!(reservation.bytes(), 0);
  }

  #[test]
  fn flat_u8_pair_lut_promotes_serves_mixed_keys_and_tracks_budget() {
    use crate::budget::{Budget, RecordPool};

    let field = PrimeField::new(0xffff_ffff_0000_0001).unwrap();
    let pool = RecordPool::new(1 << 24, 4);
    let reservation = pool.try_admit().unwrap().unwrap();

    let mut table = QueryTable::wide(2, 1, field);
    table.budget = Budget(Some(reservation.clone()));

    // Insert 300 distinct (u8, u8) pairs (e.g. xorByte): promotes at threshold.
    for i in 0..300u64 {
      let a = (i * 7) & 0xff;
      let b = (i * 13 + 3) & 0xff;
      let args = [a, b];
      let (h, found) = table.lookup(&args);
      if found.is_none() {
        let row = table.start(&args, 1, h).unwrap();
        table.finish(row, &[a ^ b]).unwrap();
      }
    }
    assert_eq!(table.direct_u8_pair.len(), DIRECT_U8_PAIR_SLOTS);
    let index_len_after_small = table.hash_index_len();
    assert!(index_len_after_small <= usize::from(DIRECT_U8_PAIR_THRESHOLD));

    // Large keys `(a | b) >= 256` coexist cleanly in `self.index`.
    for i in 0..32u64 {
      let args = [1000 + i, i];
      let (h, found) = table.lookup(&args);
      assert_eq!(found, None);
      let row = table.start(&args, 1, h).unwrap();
      table.finish(row, &[args[0] ^ args[1]]).unwrap();
    }
    assert_eq!(table.hash_index_len(), index_len_after_small + 32);

    // Every small and large key hits with exact output.
    for i in 0..300u64 {
      let a = (i * 7) & 0xff;
      let b = (i * 13 + 3) & 0xff;
      let row = table.lookup(&[a, b]).1.unwrap();
      assert_eq!(*table.output(row).output, [a ^ b]);
    }
    for i in 0..32u64 {
      let args = [1000 + i, i];
      let row = table.lookup(&args).1.unwrap();
      assert_eq!(*table.output(row).output, [args[0] ^ args[1]]);
    }

    // Exact budget parity before and after `drop_index` & `clear_storage`.
    table.drop_prefetched();
    let (_, vectors, index) = table.storage_usage();
    assert_eq!(reservation.bytes(), vectors + index);
    let freed = table.drop_index();
    assert!(freed >= DIRECT_U8_PAIR_SLOTS * size_of::<DirectU8PairSlot>());
    assert!(table.direct_u8_pair.is_empty());
    // Lazy rebuild finds both small and large keys.
    assert_eq!(
      *table.output(table.lookup(&[0, 3]).1.unwrap()).output,
      [3]
    );
    assert_eq!(
      *table.output(table.lookup(&[1005, 5]).1.unwrap()).output,
      [1005 ^ 5]
    );
    table.clear_storage();
    assert_eq!(reservation.bytes(), 0);

    // Tight budget (< 256 KiB) skips promotion cleanly without failing inserts.
    let tiny_pool = RecordPool::new(128 * 1024, 2);
    let tiny_res = tiny_pool.try_admit().unwrap().unwrap();
    let mut tiny = QueryTable::wide(2, 1, field);
    tiny.budget = Budget(Some(tiny_res.clone()));
    for a in 0..10u64 {
      for b in 0..10u64 {
        let args = [a, b];
        let (h, found) = tiny.lookup(&args);
        assert_eq!(found, None);
        let row = tiny.start(&args, 1, h).unwrap();
        tiny.finish(row, &[a ^ b]).unwrap();
      }
    }
    assert!(tiny.direct_u8_pair.is_empty());
    assert_eq!(tiny.direct_u8_pair_small_rows, DIRECT_U8_PAIR_DISABLED);
    for a in 0..10u64 {
      for b in 0..10u64 {
        let row = tiny.lookup(&[a, b]).1.unwrap();
        assert_eq!(*tiny.output(row).output, [a ^ b]);
      }
    }
    tiny.clear_storage();
    assert_eq!(tiny_res.bytes(), 0);
  }

  #[cfg(feature = "native")]
  #[test]
  fn leaf_fused_insert_mru_and_inline_u8_pair_out0_match_exact_rows() {
    let field = PrimeField::new(0xffff_ffff_0000_0001).unwrap();
    let mut leaf = QueryTable::wide(2, 1, field);
    let mut ref_tbl = QueryTable::wide(2, 1, field);

    // Exercise promotion into `direct_u8_pair`, inline `out0` cache hits, MRU
    // hits (back-to-back identical keys), and large keys (`>= 256` in RowIndex).
    let keys: Vec<(u64, u64)> = (0..120u64)
      .map(|i| ((i * 11) & 0xff, (i * 19 + 5) & 0xff))
      .chain([
        (100_000, 4_294_967_296),
        (100_000, 4_294_967_296),
        (7, 9),
        (7, 9),
      ])
      .collect();

    for &(a, b) in &keys {
      let args = [a, b];
      let canon = [a, b];
      let mut out_leaf = [0u64; 1];
      match leaf
        .lookup_or_prepare_leaf_fixed::<2, 1, true>(&canon, &mut out_leaf)
        .unwrap()
      {
        LeafProbe::Hit(_) => {},
        miss => {
          out_leaf[0] = a ^ b;
          leaf
            .insert_completed_leaf_u64::<2, 1>(&canon, &args, &out_leaf, miss)
            .unwrap();
        },
      }
      let mut out_ref = [0u64; 1];
      match ref_tbl.lookup_or_start_fixed::<2, 1>(&args, Some(&mut out_ref)) {
        FixedStep::Cached(_, _) => {},
        FixedStep::Started(row) => {
          out_ref[0] = a ^ b;
          ref_tbl.finish_with_depth_fixed::<1>(row, &out_ref, None).unwrap();
        },
        FixedStep::HitErr(e) => panic!("unexpected hit err: {e:?}"),
        FixedStep::StorageErr(e) => panic!("unexpected storage err: {e:?}"),
      }
      assert_eq!(out_leaf, out_ref);
    }

    // Re-query every key (both small and large) and verify exact row, count,
    // and output parity (including `out0` cached slots).
    assert_eq!(leaf.direct_u8_pair.len(), DIRECT_U8_PAIR_SLOTS);
    for &(a, b) in &keys {
      let args = [a, b];
      let canon = [a, b];
      let mut o1 = [0u64; 1];
      let mut o2 = [0u64; 1];
      assert!(matches!(
        leaf.lookup_or_prepare_leaf_fixed::<2, 1, true>(&canon, &mut o1).unwrap(),
        LeafProbe::Hit(_)
      ));
      assert!(matches!(
        ref_tbl.lookup_or_start_fixed::<2, 1>(&args, Some(&mut o2)),
        FixedStep::Cached(_, _)
      ));
      assert_eq!(o1, o2);
      assert_eq!(o1[0], a ^ b);
    }
    assert_eq!(leaf.len(), ref_tbl.len());
    for row in 0..leaf.len() {
      assert_eq!(leaf.input(row), ref_tbl.input(row));
      assert_eq!(leaf.output(row), ref_tbl.output(row));
    }
  }

  #[cfg(feature = "native")]
  #[test]
  fn low_pages_never_banished_and_mru0_repeat_bump_matches() {
    let field = PrimeField::new(0xffff_ffff_0000_0001).unwrap();
    let mut tbl = QueryTable::new(1, &[false, false], field);
    // Exhaust `DIRECT_MIN_PAGES` with 20 spread-out high-page keys (`>= 65536`).
    for i in 0..20u64 {
      let k = 65_536 + i * 2048;
      let mut out = [0u64; 1];
      let probe = tbl
        .lookup_or_prepare_leaf_fixed::<1, 1, true>(&[k], &mut out)
        .unwrap();
      out[0] = k + 1;
      tbl
        .insert_completed_leaf_u64::<1, 1>(&[k], &[k], &out, probe)
        .unwrap();
    }
    // Keys in `0..16383` (pages `0..15`) must STILL allocate direct pages
    // rather than being permanently marked `PAGE_HASH_OWNED`.
    for k in [0u64, 255, 1024, 8_192, 16_383] {
      let mut out = [0u64; 1];
      let probe = tbl
        .lookup_or_prepare_leaf_fixed::<1, 1, true>(&[k], &mut out)
        .unwrap();
      out[0] = k + 1;
      let row = tbl
        .insert_completed_leaf_u64::<1, 1>(&[k], &[k], &out, probe)
        .unwrap();
      let page = (k as usize) >> DIRECT_PAGE_SHIFT;
      assert!(tbl.direct_pages[page] < PAGE_HASH_OWNED);
      // Verify `bump_mru0_and_depth` targets the exact last row (`row`).
      let (bumped_row, depth) = tbl.bump_mru0_and_depth().unwrap();
      assert_eq!(bumped_row, row);
      assert_eq!(depth, 0);
      assert_eq!(tbl.count(row), 2);
    }
  }
}

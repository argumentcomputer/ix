//! A hash index of row numbers in cache-line buckets, for query tables and the
//! ROM. Keys live in their row arenas; the index keeps only a 32-bit tag
//! folded from each key's hash and the key's row number, side by side, so a
//! probe loads one cache line before the row it confirms.
//!
//! A bucket is 16 `u32` words on one 64-byte line:
//!
//! ```text
//! [ tag0 … tag7 | row0 + 1 … row7 + 1 ]
//! ```
//!
//! A zero row word marks an empty slot, so a zeroed allocation is an empty
//! index, and slots fill in order.
//!
//! A key's home bucket is a function of its tag alone, so growth rehashes
//! from the tags without loading rows. Full buckets overflow into the next
//! one (linear probing). Entries are never removed, so a bucket that is not
//! full ends every probe that reaches it.
//!
//! Sizes follow hashbrown's: an index of size class `k` holds `7/8 · 2^k`
//! entries in `9 · 2^k` bytes (`9/8 · 2^(k-3)` buckets of 8 slots, a load
//! factor of 7/9), so it grows at the same points and to the same size as the
//! `HashTable` of 8-byte entries it replaces.

/// Entries per bucket.
const SLOTS: usize = 8;
/// `u32` words per bucket.
const WORDS: usize = 16;
/// The first row word.
const ROWS: usize = SLOTS;
/// The occupancy of a full bucket.
const FULL: u32 = (1 << SLOTS) - 1;
/// Bucket size and alignment in bytes.
const LINE: usize = 64;
/// The smallest size class: 9 buckets, holding 56 entries.
const MIN_CLASS: u32 = 6;

/// The tag of a key with `hash`: its 32-bit fold.
#[inline(always)]
#[allow(clippy::cast_possible_truncation)] // The tag keeps the low 32 bits of the folded hash.
pub(crate) fn tag(hash: u64) -> u32 {
  (hash ^ (hash >> 32)) as u32
}

/// Buckets of size class `class`.
#[inline]
const fn buckets(class: u32) -> usize {
  9 << (class - MIN_CLASS)
}

/// Entries an index of size class `class` holds before it grows.
#[inline]
const fn limit(class: u32) -> usize {
  7 << (class - 3)
}

/// Bytes allocated for `buckets` buckets, including a spare bucket that lets
/// the first one start on a line boundary.
#[inline]
const fn bytes(buckets: usize) -> usize {
  if buckets == 0 { 0 } else { (buckets + 1) * LINE }
}

/// One bit per lane of `lanes` equal to `value`: one vector compare and a
/// move-mask. A scalar loop over the lanes does not vectorize this way. The
/// lanes are gathered by value, which the compiler folds into one 32-byte
/// load, so no pointer is dereferenced.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[inline(always)]
#[allow(clippy::cast_possible_wrap, clippy::cast_sign_loss)] // bit patterns only
fn lanes_equal(lanes: &[u32; SLOTS], value: u32) -> u32 {
  use std::arch::x86_64::{
    _mm256_castsi256_ps, _mm256_cmpeq_epi32, _mm256_movemask_ps,
    _mm256_set1_epi32, _mm256_setr_epi32,
  };
  let [a, b, c, d, e, f, g, h] = lanes.map(|lane| lane as i32);
  // SAFETY: these intrinsics only require AVX and AVX2, which this build
  // targets (the `cfg` above), so every CPU that runs it supports them. They
  // take and return values and touch no memory.
  unsafe {
    let lanes = _mm256_setr_epi32(a, b, c, d, e, f, g, h);
    let equal = _mm256_cmpeq_epi32(lanes, _mm256_set1_epi32(value as i32));
    _mm256_movemask_ps(_mm256_castsi256_ps(equal)) as u32
  }
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
#[inline(always)]
fn lanes_equal(lanes: &[u32; SLOTS], value: u32) -> u32 {
  let mut mask = 0u32;
  for (i, &lane) in lanes.iter().enumerate() {
    mask |= u32::from(lane == value) << i;
  }
  mask
}

/// Hint that the line at `address` will be read soon.
#[cfg(feature = "native")]
#[inline(always)]
pub(crate) fn prefetch<T>(address: *const T) {
  #[cfg(target_arch = "x86_64")]
  // SAFETY: a prefetch is a hint that never dereferences `address` and so
  // never faults, whatever it points to.
  unsafe {
    use std::arch::x86_64::{_MM_HINT_T0, _mm_prefetch};
    _mm_prefetch::<_MM_HINT_T0>(address.cast());
  }
  #[cfg(not(target_arch = "x86_64"))]
  let _ = address;
}

/// Hint that the line at `address` will be read soon (available unconditionally
/// for internal rehash prefetching).
#[inline(always)]
fn prefetch_read<T>(address: *const T) {
  #[cfg(target_arch = "x86_64")]
  // SAFETY: a prefetch is a hint that never dereferences `address` and so
  // never faults, whatever it points to.
  unsafe {
    use std::arch::x86_64::{_MM_HINT_T0, _mm_prefetch};
    _mm_prefetch::<_MM_HINT_T0>(address.cast());
  }
  #[cfg(not(target_arch = "x86_64"))]
  let _ = address;
}

/// Parse `/sys/kernel/mm/transparent_hugepage/enabled` contents and report
/// whether Linux THP is configured in `[madvise]` mode.
#[cfg(any(target_os = "linux", test))]
fn is_thp_madvise_mode(contents: &str) -> bool {
  contents.split_whitespace().any(|token| token == "[madvise]")
}

/// Cached check for Linux `transparent_hugepage=madvise`.
///
/// On `[always]` hosts every anonymous allocation already gets huge pages and
/// stamping `MADV_NOHUGEPAGE` on drop would poison reused `mimalloc` arena VMAs
/// with `VM_NOHUGEPAGE` (hurting subsequent executions). On `[never]` hosts
/// both hints are no-ops. Only `[madvise]` hosts benefit from explicit
/// `MADV_HUGEPAGE` / `MADV_NOHUGEPAGE`.
#[cfg(target_os = "linux")]
fn thp_is_madvise() -> bool {
  static IS_MADVISE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
  *IS_MADVISE.get_or_init(|| {
    std::fs::read_to_string("/sys/kernel/mm/transparent_hugepage/enabled")
      .is_ok_and(|contents| is_thp_madvise_mode(&contents))
  })
}

/// Apply `advice` (`MADV_HUGEPAGE` / `MADV_NOHUGEPAGE`) to the strictly inner
/// 2 MiB-aligned portion of a large index allocation on Linux when THP is in
/// `[madvise]` mode.
///
/// Aligning `[start, end)` strictly inside `[ptr, ptr + byte_len)` guarantees
/// we never touch neighboring allocator blocks or inflate RSS with page
/// rounding, while eliminating 4-level dTLB page-table walks on multi-hundred-
/// MiB hash tables under the default `transparent_hugepage=madvise` policy.
#[cfg(target_os = "linux")]
fn madvise_inner_hugepages<T>(slice: &[T], advice: libc::c_int) {
  const HUGE_PAGE: usize = 2 << 20;
  let byte_len = size_of_val(slice);
  if byte_len < HUGE_PAGE || !thp_is_madvise() {
    return;
  }
  let ptr = slice.as_ptr() as usize;
  let start = (ptr.saturating_add(HUGE_PAGE - 1)) & !(HUGE_PAGE - 1);
  let end = (ptr.saturating_add(byte_len)) & !(HUGE_PAGE - 1);
  if end > start {
    // SAFETY: `[start, end)` lies strictly within the live allocation `slice`
    // and is 2 MiB-aligned (hence page-aligned). `MADV_HUGEPAGE` and
    // `MADV_NOHUGEPAGE` are advisory kernel hints that do not alter memory
    // contents.
    unsafe {
      let _ = libc::madvise(start as *mut libc::c_void, end - start, advice);
    }
  }
}

pub(crate) fn advise_hugepages_slice<T>(slice: &[T]) {
  #[cfg(target_os = "linux")]
  madvise_inner_hugepages(slice, libc::MADV_HUGEPAGE);
  #[cfg(not(target_os = "linux"))]
  let _ = slice;
}

/// Clear `MADV_HUGEPAGE` on the strictly inner 2 MiB-aligned portion of a
/// large index allocation before freeing it so arena allocators (such as
/// `mimalloc`) do not inadvertently inherit `VM_HUGEPAGE` if virtual address
/// ranges are later reused for smaller allocations.
pub(crate) fn advise_nohugepages_slice<T>(slice: &[T]) {
  #[cfg(target_os = "linux")]
  madvise_inner_hugepages(slice, libc::MADV_NOHUGEPAGE);
  #[cfg(not(target_os = "linux"))]
  let _ = slice;
}

/// Outcome of probing a [`RowIndex`] for a key while capturing the first open
/// slot on a miss so insertion does not re-probe the home bucket.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Probe {
  Found(u32),
  Empty { bucket: usize, slot: usize },
}

#[derive(Default)]
pub(crate) struct RowIndex {
  // Zero-initialized words; bucket `b` starts at word `base + WORDS * b`.
  words: Vec<u32>,
  base: usize,
  buckets: usize,
  class: u32,
  len: usize,
  grow_at: usize,
}

impl std::fmt::Debug for RowIndex {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("RowIndex")
      .field("len", &self.len)
      .field("buckets", &self.buckets)
      .finish()
  }
}

impl Clone for RowIndex {
  // A derived clone would copy the words into an allocation with another
  // alignment, so the bucket offset is recomputed.
  fn clone(&self) -> Self {
    let mut index = Self::with_class(self.class);
    let n = self.buckets * WORDS;
    index.words[index.base..index.base + n]
      .copy_from_slice(&self.words[self.base..self.base + n]);
    index.len = self.len;
    index
  }
}

impl Drop for RowIndex {
  fn drop(&mut self) {
    advise_nohugepages_slice(&self.words);
  }
}

impl RowIndex {
  fn with_class(class: u32) -> Self {
    if class == 0 {
      return Self::default();
    }
    let buckets = buckets(class);
    // `vec![0; n]` takes zeroed memory from the allocator, so large tables
    // are faulted in only as buckets are first written.
    let words = vec![0u32; (buckets + 1) * WORDS];
    advise_hugepages_slice(&words);
    let base = match words.as_ptr().align_offset(LINE) {
      offset if offset < WORDS => offset,
      _ => 0,
    };
    Self { words, base, buckets, class, len: 0, grow_at: limit(class) }
  }

  #[inline(always)]
  pub(crate) fn len(&self) -> usize {
    self.len
  }

  #[inline(always)]
  pub(crate) fn grow_at(&self) -> usize {
    self.grow_at
  }

  /// Bytes of the index's allocation.
  pub(crate) fn allocated_bytes(&self) -> usize {
    self.words.capacity() * size_of::<u32>()
  }

  /// The size class that holds `entries` without growing.
  fn class_for(entries: usize) -> u32 {
    let mut class = MIN_CLASS;
    while limit(class) < entries {
      class += 1;
    }
    class
  }

  /// The allocation the next insertion makes, in bytes, if it must grow.
  #[inline(always)]
  pub(crate) fn growth(&self) -> Option<usize> {
    (self.len >= self.grow_at)
      .then(|| bytes(buckets(Self::class_for(self.len + 1))))
  }

  /// The allocation [`Self::reserve`] would make for `entries`, if any.
  pub(crate) fn reservation(&self, entries: usize) -> Option<usize> {
    (entries > self.grow_at).then(|| bytes(buckets(Self::class_for(entries))))
  }

  /// Grow now so that `entries` fit without a later rehash.
  pub(crate) fn reserve(&mut self, entries: usize) {
    if entries > self.grow_at {
      self.rehash(Self::class_for(entries));
    }
  }

  /// The home bucket of `tag`: the top 32 bits of its multiplicative hash,
  /// which mix every tag bit, scaled to the bucket count.
  #[inline(always)]
  fn home(&self, tag: u32) -> usize {
    let mixed = u64::from(tag).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32;
    #[allow(clippy::cast_possible_truncation)] // less than `self.buckets`
    let home = ((mixed * self.buckets as u64) >> 32) as usize;
    home
  }

  #[inline(always)]
  fn next(&self, bucket: usize) -> usize {
    if bucket + 1 == self.buckets { 0 } else { bucket + 1 }
  }

  #[inline(always)]
  fn bucket(&self, bucket: usize) -> &[u32; WORDS] {
    let start = self.base + bucket * WORDS;
    self.words[start..start + WORDS].try_into().unwrap()
  }

  #[inline(always)]
  fn bucket_mut(&mut self, bucket: usize) -> &mut [u32; WORDS] {
    let start = self.base + bucket * WORDS;
    (&mut self.words[start..start + WORDS]).try_into().unwrap()
  }

  /// One bit per occupied slot of `bucket`.
  #[inline(always)]
  fn occupied(bucket: &[u32; WORDS]) -> u32 {
    !lanes_equal(bucket[ROWS..].try_into().unwrap(), 0) & FULL
  }

  /// One bit per slot of `bucket` whose tag is `tag`.
  #[inline(always)]
  fn matches(bucket: &[u32; WORDS], tag: u32) -> u32 {
    lanes_equal(bucket[..ROWS].try_into().unwrap(), tag)
  }

  /// The row of a key with `tag` for which `eq` holds, or the first empty
  /// `(bucket, slot)` encountered on a miss so a subsequent [`Self::insert_at`]
  /// avoids re-probing when no growth is needed.
  #[inline(always)]
  pub(crate) fn find_or_slot(
    &self,
    tag: u32,
    mut eq: impl FnMut(u32) -> bool,
  ) -> Probe {
    if self.len == 0 {
      let bucket = if self.buckets == 0 { 0 } else { self.home(tag) };
      return Probe::Empty { bucket, slot: 0 };
    }
    let mut b = self.home(tag);
    loop {
      let bucket = self.bucket(b);
      let occupied = Self::occupied(bucket);
      let mut mask = Self::matches(bucket, tag) & occupied;
      while mask != 0 {
        let row = bucket[ROWS + mask.trailing_zeros() as usize] - 1;
        if eq(row) {
          return Probe::Found(row);
        }
        mask &= mask - 1;
      }
      if occupied != FULL {
        return Probe::Empty {
          bucket: b,
          slot: occupied.trailing_ones() as usize,
        };
      }
      b = self.next(b);
    }
  }

  /// The row of a key with `tag` for which `eq` holds.
  #[inline(always)]
  pub(crate) fn find(
    &self,
    tag: u32,
    eq: impl FnMut(u32) -> bool,
  ) -> Option<u32> {
    match self.find_or_slot(tag, eq) {
      Probe::Found(row) => Some(row),
      Probe::Empty { .. } => None,
    }
  }

  /// Start loading the home bucket of `tag` into the cache, so a probe that
  /// follows other work finds it there. A hint only: it reads nothing and
  /// cannot fault.
  #[cfg(feature = "native")]
  #[inline(always)]
  pub(crate) fn prefetch(&self, tag: u32) {
    if self.buckets != 0 {
      prefetch(
        self.words[self.base..].as_ptr().wrapping_add(WORDS * self.home(tag)),
      );
    }
  }

  /// Add a key known to be absent, using the `(bucket, slot)` reported by an
  /// immediately preceding [`Self::find_or_slot`] miss whenever the table does
  /// not need to grow.
  #[inline(always)]
  pub(crate) fn insert_at(
    &mut self,
    tag: u32,
    row: u32,
    bucket: usize,
    slot: usize,
  ) {
    if self.len >= self.grow_at {
      self.grow();
      self.place(tag, row);
    } else {
      let target = self.bucket_mut(bucket);
      debug_assert!(slot < SLOTS);
      debug_assert_eq!(target[ROWS + slot], 0);
      target[slot] = tag;
      target[ROWS + slot] = row + 1;
    }
    self.len += 1;
  }

  /// Add a key known to be absent. Rows are below `u32::MAX`
  /// ([`crate::budget::MAX_ROWS`]).
  #[inline(always)]
  pub(crate) fn insert(&mut self, tag: u32, row: u32) {
    if self.len >= self.grow_at {
      self.grow();
    }
    self.place(tag, row);
    self.len += 1;
  }

  #[inline(always)]
  fn place(&mut self, tag: u32, row: u32) {
    let mut b = self.home(tag);
    loop {
      let next = self.next(b);
      let bucket = self.bucket_mut(b);
      let occupied = Self::occupied(bucket);
      if occupied != FULL {
        let slot = occupied.trailing_ones() as usize;
        bucket[slot] = tag;
        bucket[ROWS + slot] = row + 1;
        return;
      }
      b = next;
    }
  }

  #[cold]
  #[inline(never)]
  fn grow(&mut self) {
    self.rehash(Self::class_for(self.len + 1));
  }

  fn rehash(&mut self, class: u32) {
    let old = std::mem::replace(self, Self::with_class(class));
    self.len = old.len;
    let doubling = self.buckets == old.buckets.saturating_mul(2);
    let old_base = old.words.as_ptr().wrapping_add(old.base);
    let new_base = self.words.as_ptr().wrapping_add(self.base);
    for b in 0..old.buckets {
      if b + 8 < old.buckets {
        prefetch_read(old_base.wrapping_add((b + 8) * WORDS));
      }
      if doubling && (b + 4) * 2 + 1 < self.buckets {
        let dst = (b + 4) * 2;
        prefetch_read(new_base.wrapping_add(dst * WORDS));
        prefetch_read(new_base.wrapping_add((dst + 1) * WORDS));
      }
      let bucket = old.bucket(b);
      for slot in 0..Self::occupied(bucket).trailing_ones() as usize {
        self.place(bucket[slot], bucket[ROWS + slot] - 1);
      }
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn finds_every_row_across_growth_overflow_and_clones() {
    let mut index = RowIndex::default();
    assert_eq!(index.find(0, |_| true), None);
    // Every fourth key shares a tag, so buckets overflow into their
    // neighbours and tag matches must defer to the key comparison.
    let tag_of = |key: u32| key / 4;
    for key in 0..20_000u32 {
      assert_eq!(index.find(tag_of(key), |row| row == key), None);
      index.insert(tag_of(key), key);
    }
    let copy = index.clone();
    for index in [&index, &copy] {
      assert_eq!(index.len(), 20_000);
      for key in 0..20_000u32 {
        assert_eq!(index.find(tag_of(key), |row| row == key), Some(key));
      }
      assert_eq!(index.find(tag_of(20_001), |row| row == 20_001), None);
    }
    assert_eq!((index.words.as_ptr() as usize + index.base * 4) % LINE, 0);
  }

  #[test]
  fn reserve_presizes_and_growth_reports_its_allocation() {
    let mut index = RowIndex::default();
    assert_eq!(index.growth(), Some(bytes(buckets(MIN_CLASS))));
    index.reserve(1000);
    let allocated = index.allocated_bytes();
    assert_eq!(index.reservation(1000), None);
    for key in 0..1000 {
      assert_eq!(index.growth(), None);
      index.insert(key, key);
    }
    assert_eq!(index.allocated_bytes(), allocated);
    // hashbrown's size for 1000 entries: 2048 slots of 9 bytes.
    assert_eq!(allocated, 9 * 2048 + LINE);
    for key in 1000..u32::try_from(limit(11)).unwrap() {
      index.insert(key, key);
    }
    assert!(index.growth().is_some());
  }

  #[test]
  fn find_or_slot_and_insert_at_match_find_across_growth_and_collisions() {
    let mut index = RowIndex::default();
    let tag_of = |key: u32| key / 5;
    for key in 0..25_000u32 {
      let t = tag_of(key);
      match index.find_or_slot(t, |row| row == key) {
        Probe::Empty { bucket, slot } => {
          index.insert_at(t, key, bucket, slot);
        },
        Probe::Found(row) => panic!("unexpected hit {row} for absent {key}"),
      }
    }
    for key in 0..25_000u32 {
      assert_eq!(
        index.find_or_slot(tag_of(key), |row| row == key),
        Probe::Found(key)
      );
    }
    assert!(matches!(
      index.find_or_slot(tag_of(25_000), |row| row == 25_000),
      Probe::Empty { .. }
    ));

    // Also verify the pre-reserved empty table path (`len == 0`, `buckets > 0`).
    let mut reserved = RowIndex::default();
    reserved.reserve(1000);
    for key in 0..1000u32 {
      let t = key.wrapping_mul(2654435761);
      match reserved.find_or_slot(t, |row| row == key) {
        Probe::Empty { bucket, slot } => {
          reserved.insert_at(t, key, bucket, slot)
        },
        Probe::Found(row) => panic!("unexpected hit {row} for {key}"),
      }
    }
    for key in 0..1000u32 {
      let t = key.wrapping_mul(2654435761);
      assert_eq!(reserved.find(t, |row| row == key), Some(key));
    }
  }

  #[test]
  fn thp_mode_parser_matches_only_madvise() {
    assert!(is_thp_madvise_mode("always [madvise] never\n"));
    assert!(is_thp_madvise_mode("[madvise]"));
    assert!(!is_thp_madvise_mode("[always] madvise never\n"));
    assert!(!is_thp_madvise_mode("always madvise [never]\n"));
    assert!(!is_thp_madvise_mode(""));
    assert!(!is_thp_madvise_mode("always [madvise_extra] never"));
  }
}

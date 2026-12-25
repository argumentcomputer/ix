//! 256-way MSB radix SoA `.ixe` v6 (`[0xE9, 0x00, 0x00, 0x06]`) deterministic
//! writer and `O(1)` `mmap` reader.
//!
//! Mirrors `Ix/IxonV6/IxeContainerV6.lean` bit-for-bit:
//! - Prefix (64-byte padded): `[0xE9, 0x00, 0x00, 0x06] | flags:u32_le | reserved:u64_le = 0`.
//! - 64-byte aligned sections (zero-padded to 64 B boundaries):
//!   - `§1`  `SEC_BLOBS_DATA`   (`0x01`)
//!   - `§2`  `SEC_CONSTS_DATA`  (`0x02`)
//!   - `§1i` `SEC_BLOBS_IDX`    (`0x11`): SoA `addrs[64B] | offs[u64] | lens[u64] | kinds[u8]`
//!   - `§2i` `SEC_CONSTS_IDX`   (`0x12`): SoA `addrs[64B] | offs[u64] | lens[u32] | flags[u32]`
//!   - `§3`  `SEC_ANON_HINTS`   (`0x03`): sparse `(rank:u32, hint:u32)` if `< 40% Nc`, else dense `[u32]`
//!   - `§R`  `SEC_ROLE_BINDING` (`0x04`)
//!   - `§A`  `SEC_ASSUMPTIONS`  (`0x05`)
//!   - `§2m` `SEC_COST_INDEX`   (`0x20`): SoA `dag_nodes[u32] | max_nat_limbs[u32] | est_trace_log2[u8]`
//!   - `§6`  `SEC_COMMS`        (`0x06`): sorted 192 B `CommV1` records
//!   - `§7`  `SEC_CIRCUIT_META` (`0x07`)
//!   - `§D`  directory: `n_sections:u32 | pad:u32 = 0 | stored_root[64B] | [DirEntry64; n_sections]`
//! - Fixed 64-byte footer:
//!   `dir_off:u64 | dir_len:u64 | main_rank:u32 | flags_mirror:u32 | footer_b2m16_prefix32:32B | header_tag_mirror:4B | reserved:u32 = 0`.
//!
//! Zero-move 16-byte index 256-way MSB radix partitioning, zero-copy parallel
//! SoA section assembly directly into the final container buffer, chunk-parallel
//! `B2M16` section hashing, and L1-blocked parallel `MerkleV1` root computation
//! produce **100% bit-identical** output bytes regardless of input permutation
//! or thread count (`1T == 16T == 64T`).

use core::fmt;
use std::fs::File;
use std::path::Path;

use ix_common::b2m16;
use ix_common::domain::{Digest64, DomainTag};
use ix_common::version::IxVersion;
use memmap2::Mmap;

use crate::tag_registry::{HeaderError, ObjectTag, encode_header, peek_header};

/// Header flags matching `Ix.IxonV6.IxeContainerV6`.
pub const FLAG_HAS_NAMES: u32 = 1;
pub const FLAG_HAS_CIRCUIT_META: u32 = 2;
pub const FLAG_HAS_COST_INDEX: u32 = 4;
pub const FLAG_ROLE_BOUND: u32 = 8;

/// Canonical `§D` directory section IDs matching `Ix.IxonV6.IxeContainerV6`.
pub const SEC_BLOBS_DATA: u32 = 0x01;
pub const SEC_CONSTS_DATA: u32 = 0x02;
pub const SEC_BLOBS_IDX: u32 = 0x11;
pub const SEC_CONSTS_IDX: u32 = 0x12;
pub const SEC_ANON_HINTS: u32 = 0x03;
pub const SEC_ROLE_BINDING: u32 = 0x04;
pub const SEC_ASSUMPTIONS: u32 = 0x05;
pub const SEC_COST_INDEX: u32 = 0x20;
pub const SEC_COMMS: u32 = 0x06;
pub const SEC_CIRCUIT_META: u32 = 0x07;
/// Optional compact topological SoA `§4 names` (`parent_ranks[u32] | offs[u32; N+1] | kinds[u8] | payloads`).
pub const SEC_NAMES: u32 = 0x14;

/// Fixed byte alignment for every section in `.ixe` v6.
pub const SECTION_ALIGN: usize = 64;
/// Fixed footer size in bytes.
pub const FOOTER_SIZE: usize = 64;
/// Fixed `DirEntry64` size in bytes.
pub const DIR_ENTRY_SIZE: usize = 64;
/// Fixed `§D` directory header size (`n_sections:u32 | pad:u32 | stored_root:64B`).
pub const DIR_HEADER_SIZE: usize = 72;

/// Minimum bytes in a valid `.ixe` v6 container (64 B prefix + 64 B footer).
pub const MIN_CONTAINER_SIZE: usize = SECTION_ALIGN + FOOTER_SIZE;

const ZERO_DIGEST64: Digest64 = [0u8; 64];
const ZERO_SALT16: [u8; 16] = [0u8; 16];

/// Minimum item count before dispatching parallel radix sort.
const PAR_RADIX_MIN_ITEMS: usize = 512;
/// Minimum 16 KiB chunk count before parallelizing intra-section `B2M16` leaves.
const PAR_B2M16_MIN_CHUNKS: usize = 4;
/// Power-of-two L1-cache-resident MerkleV1 subtree size (`2^9 = 512` leaves).
const MERKLE_SUBTREE_LOG2: usize = 9;
const MERKLE_SUBTREE_LEAVES: usize = 1 << MERKLE_SUBTREE_LOG2;

/// Canonical 4-byte `.ixe` v6 header (`[0xE9, 0x00, 0x00, 0x06]`).
#[inline]
pub fn header_bytes() -> [u8; 4] {
  let v = encode_header(ObjectTag::IxeEnv, IxVersion::CURRENT);
  [v[0], v[1], v[2], v[3]]
}

#[inline]
pub const fn align64(n: usize) -> usize {
  (n + 63) & !63
}

/// Zero-outboard sequential `B2M16` subtree root (bit-identical to `b2m16::root`).
fn b2m16_subtree_seq(
  bytes: &[u8],
  start_chunk: u64,
  count: u64,
  is_root: bool,
) -> Digest64 {
  if count <= 1 {
    let start = (start_chunk as usize) * b2m16::CHUNK_SIZE;
    let len = b2m16::chunk_len(bytes.len() as u64, start_chunk);
    return b2m16::hash_leaf(&bytes[start..start + len], start_chunk, is_root);
  }
  let split = b2m16::left_split(count);
  let left_cv = b2m16_subtree_seq(bytes, start_chunk, split, false);
  let right_cv =
    b2m16_subtree_seq(bytes, start_chunk + split, count - split, false);
  b2m16::hash_node(&left_cv, &right_cv, is_root)
}

/// Zero-outboard sequential `B2M16` root (bit-identical to `ix_common::b2m16::root`).
#[inline]
fn b2m16_root_seq(bytes: &[u8]) -> Digest64 {
  let n = b2m16::chunk_count(bytes.len() as u64);
  if n <= 1 {
    b2m16::hash_leaf(bytes, 0, true)
  } else {
    b2m16_subtree_seq(bytes, 0, n, true)
  }
}

#[cfg(not(target_arch = "riscv64"))]
fn b2m16_fold_leaves_par(
  leaves: &[Digest64],
  is_root: bool,
  parallel: bool,
) -> Digest64 {
  let count = leaves.len();
  debug_assert!(count >= 1);
  if count == 1 {
    return leaves[0];
  }
  let split = b2m16::left_split(count as u64) as usize;
  let (left_slice, right_slice) = leaves.split_at(split);
  let (left_cv, right_cv) = if parallel && count >= 128 {
    rayon::join(
      || b2m16_fold_leaves_par(left_slice, false, true),
      || b2m16_fold_leaves_par(right_slice, false, true),
    )
  } else {
    (
      b2m16_fold_leaves_par(left_slice, false, false),
      b2m16_fold_leaves_par(right_slice, false, false),
    )
  };
  b2m16::hash_node(&left_cv, &right_cv, is_root)
}

/// Compute `B2M16` root in the currently active rayon pool (parallel across
/// 16 KiB leaf chunks and upper Merkle levels when `parallel && n >= 4`),
/// producing **100% bit-identical** output to `ix_common::b2m16::root`.
fn b2m16_root_in_pool(bytes: &[u8], parallel: bool) -> Digest64 {
  let n = b2m16::chunk_count(bytes.len() as u64) as usize;
  if n <= 1 {
    return b2m16::hash_leaf(bytes, 0, true);
  }
  #[cfg(not(target_arch = "riscv64"))]
  if parallel && n >= PAR_B2M16_MIN_CHUNKS {
    use rayon::prelude::*;
    let leaves: Vec<Digest64> = (0..n)
      .into_par_iter()
      .with_min_len(4)
      .map(|idx| {
        let start = idx * b2m16::CHUNK_SIZE;
        let end = (start + b2m16::CHUNK_SIZE).min(bytes.len());
        b2m16::hash_leaf(&bytes[start..end], idx as u64, false)
      })
      .collect();
    return b2m16_fold_leaves_par(&leaves, true, true);
  }
  let _ = parallel;
  b2m16_subtree_seq(bytes, 0, n as u64, true)
}

/// Compute the 64-byte `B2M16` root digest using `num_threads` rayon workers.
/// Guaranteed bit-identical to `ix_common::b2m16::root` for every byte length.
pub fn b2m16_root_parallel(bytes: &[u8], num_threads: usize) -> Digest64 {
  if num_threads <= 1 {
    return b2m16_root_seq(bytes);
  }
  #[cfg(not(target_arch = "riscv64"))]
  {
    match with_thread_pool(num_threads, || b2m16_root_in_pool(bytes, true)) {
      Ok(d) => d,
      Err(_) => b2m16_root_seq(bytes),
    }
  }
  #[cfg(target_arch = "riscv64")]
  {
    b2m16_root_seq(bytes)
  }
}

#[inline]
fn b2m16_prefix32_in_pool(bytes: &[u8], parallel: bool) -> [u8; 32] {
  let full = b2m16_root_in_pool(bytes, parallel);
  let mut out = [0u8; 32];
  out.copy_from_slice(&full[..32]);
  out
}

#[inline]
fn b2m16_prefix32_seq(bytes: &[u8]) -> [u8; 32] {
  b2m16_prefix32_in_pool(bytes, false)
}

/// Reduce a slice of `1..=512` 64-byte leaf addresses through exact
/// `MERKLE_SUBTREE_LOG2` (= 9) levels of `MerkleV1` in L1 cache, padding odd
/// lengths with `ZERO_DIGEST64` at every level. Exact match to level 9 of
/// `merkle_root_canonical_sorted_v1` whenever the overall tree has `> 512` leaves.
fn merkle_v1_reduce_block512(block_bytes: &[u8]) -> Digest64 {
  let leaf_count = block_bytes.len() / 64;
  debug_assert!((1..=MERKLE_SUBTREE_LEAVES).contains(&leaf_count));
  // Hash leaves directly into first pairwise reduction (level 1, <= 256 nodes)
  // so peak stack footprint is just 16 KiB (fits in L1 data cache!).
  let mut cur = [ZERO_DIGEST64; MERKLE_SUBTREE_LEAVES / 2];
  let mut len = leaf_count.div_ceil(2);
  for i in 0..len {
    let l = DomainTag::IxMrkLeaf.hash_bytes(&block_bytes[i * 128..i * 128 + 64]);
    let r = if i * 2 + 1 < leaf_count {
      DomainTag::IxMrkLeaf
        .hash_bytes(&block_bytes[i * 128 + 64..i * 128 + 128])
    } else {
      ZERO_DIGEST64
    };
    cur[i] =
      DomainTag::IxMrkNode.compress_pair_with_salt(&ZERO_SALT16, &l, &r);
  }
  for _ in 1..MERKLE_SUBTREE_LOG2 {
    let next_len = len.div_ceil(2);
    for i in 0..next_len {
      let l = cur[i * 2];
      let r = if i * 2 + 1 < len { cur[i * 2 + 1] } else { ZERO_DIGEST64 };
      cur[i] =
        DomainTag::IxMrkNode.compress_pair_with_salt(&ZERO_SALT16, &l, &r);
    }
    len = next_len;
  }
  debug_assert_eq!(len, 1);
  cur[0]
}

/// Compute canonical `Ix 1.0` `MerkleV1` root directly from contiguous
/// strictly-ascending 64-byte address bytes (`count * 64` bytes), matching
/// `crate::merkle::merkle_root_canonical_sorted_v1` bit-for-bit.
///
/// Uses L1-cache-resident 512-leaf subtree reduction for `count > 512` (1 single
/// rayon barrier + zero per-level heap churn on multi-core hosts!).
fn merkle_root_v1_from_addr_bytes_in_pool(
  addrs_bytes: &[u8],
  parallel: bool,
) -> Digest64 {
  debug_assert_eq!(addrs_bytes.len() % 64, 0);
  let count = addrs_bytes.len() / 64;
  if count == 0 {
    return ZERO_DIGEST64;
  }
  if count == 1 {
    return DomainTag::IxMrkLeaf.hash_bytes(&addrs_bytes[..64]);
  }
  if count <= MERKLE_SUBTREE_LEAVES {
    let mut level: Vec<Digest64> = addrs_bytes
      .chunks_exact(64)
      .map(|a| DomainTag::IxMrkLeaf.hash_bytes(a))
      .collect();
    while level.len() > 1 {
      let next_len = level.len().div_ceil(2);
      for i in 0..next_len {
        let l = level[i * 2];
        let r = level.get(i * 2 + 1).copied().unwrap_or(ZERO_DIGEST64);
        level[i] =
          DomainTag::IxMrkNode.compress_pair_with_salt(&ZERO_SALT16, &l, &r);
      }
      level.truncate(next_len);
    }
    return level[0];
  }

  let block_bytes_len = MERKLE_SUBTREE_LEAVES * 64;
  #[cfg(not(target_arch = "riscv64"))]
  let mut level: Vec<Digest64> = if parallel {
    use rayon::prelude::*;
    addrs_bytes
      .par_chunks(block_bytes_len)
      .map(merkle_v1_reduce_block512)
      .collect()
  } else {
    addrs_bytes
      .chunks(block_bytes_len)
      .map(merkle_v1_reduce_block512)
      .collect()
  };
  #[cfg(target_arch = "riscv64")]
  let mut level: Vec<Digest64> = {
    let _ = parallel;
    addrs_bytes
      .chunks(block_bytes_len)
      .map(merkle_v1_reduce_block512)
      .collect()
  };

  while level.len() > 1 {
    let next_len = level.len().div_ceil(2);
    for i in 0..next_len {
      let l = level[i * 2];
      let r = level.get(i * 2 + 1).copied().unwrap_or(ZERO_DIGEST64);
      level[i] =
        DomainTag::IxMrkNode.compress_pair_with_salt(&ZERO_SALT16, &l, &r);
    }
    level.truncate(next_len);
  }
  level[0]
}

#[cfg(not(target_arch = "riscv64"))]
fn with_thread_pool<R: Send>(
  num_threads: usize,
  f: impl FnOnce() -> R + Send,
) -> Result<R, SoaRadixError> {
  use std::sync::{Arc, Mutex, OnceLock};
  static POOLS: OnceLock<Mutex<Vec<(usize, Arc<rayon::ThreadPool>)>>> =
    OnceLock::new();
  let cache = POOLS.get_or_init(|| Mutex::new(Vec::new()));
  let pool = {
    let mut guard = cache.lock().unwrap_or_else(|e| e.into_inner());
    if let Some((_, existing)) = guard.iter().find(|(n, _)| *n == num_threads) {
      Arc::clone(existing)
    } else {
      let built = Arc::new(
        rayon::ThreadPoolBuilder::new()
          .num_threads(num_threads)
          .build()
          .map_err(|e| SoaRadixError::Io(e.to_string()))?,
      );
      if guard.len() < 16 {
        guard.push((num_threads, Arc::clone(&built)));
      }
      built
    }
  };
  Ok(pool.install(f))
}

fn split_mut_by_sizes<'a>(
  mut slice: &'a mut [u8],
  sizes: impl IntoIterator<Item = usize>,
) -> Vec<&'a mut [u8]> {
  let mut out = Vec::new();
  for sz in sizes {
    let (head, tail) = slice.split_at_mut(sz);
    out.push(head);
    slice = tail;
  }
  out
}

/// Errors produced by `.ixe` v6 writer and `mmap` reader.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SoaRadixError {
  Io(String),
  Header(HeaderError),
  WrongTag(ObjectTag),
  FileTooSmall { actual: usize },
  NonZeroPrefixReserved(u64),
  FooterTagMirrorMismatch([u8; 4]),
  NonZeroFooterReserved(u32),
  FlagsMirrorMismatch { prefix: u32, footer: u32 },
  InvalidDirectoryBounds { dir_off: u64, dir_len: u64, footer_off: usize },
  NonZeroDirectoryPad(u32),
  DirectoryLengthMismatch { declared: usize, expected: usize },
  FooterDigestMismatch,
  SectionMisalignedOrOutOfBounds { id: u32, off: u64, len: u64 },
  SectionDigestMismatch { id: u32 },
  TruncatedIndex { id: u32, needed: usize, actual: usize },
  DuplicateKey { section: &'static str, index: usize },
  UnsortedKeys { section: &'static str, index: usize },
  PartialCostIndex,
  MerkleRootMismatch,
  EntryTooLarge { index: usize, len: usize },
  InvalidNameEntry { index: usize },
  OffsetOverflow,
}

impl fmt::Display for SoaRadixError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(f, "SoaRadix(.ixe v6): {self:?}")
  }
}

impl std::error::Error for SoaRadixError {}

/// Unhashed `§2m cost_index` row for a single constant.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CostRowV6 {
  pub dag_nodes: u32,
  pub max_nat_limbs: u32,
  pub est_trace_log2: u8,
}

/// 192-byte `§6 CommV1` record (`commit[64] || secret[64] || payload[64]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CommEntry192 {
  pub commit: Digest64,
  pub secret: Digest64,
  pub payload: Digest64,
}

/// One blob entry in `§1` / `§1i`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlobEntryV6 {
  pub addr: Digest64,
  pub kind: u8,
  pub bytes: Vec<u8>,
}

/// One constant entry in `§2` / `§2i`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstEntryV6 {
  pub addr: Digest64,
  pub flags: u32,
  pub bytes: Vec<u8>,
  pub cost: Option<CostRowV6>,
  pub hint: Option<u32>,
}

/// Compact topological `§4` name component in `.ixe` v6 (`SEC_NAMES = 0x14`).
///
/// Replaces the v4/v5 wire format's two 64-byte addresses (`key` + `parent`)
/// with a 4-byte `u32` topological `parent_rank` (`0` for the root anonymous
/// component at rank `0`, strictly `< rank` for every child component).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NameEntryV6 {
  pub parent_rank: u32,
  /// `0` = anonymous (rank 0 only, empty payload), `1` = UTF-8 string, `2` = LE nat bytes.
  pub kind: u8,
  pub payload: Vec<u8>,
}

/// Zero-copy view of one compact `§4` name component inside a mapped `.ixe` v6 container.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NameView<'a> {
  pub rank: usize,
  pub parent_rank: u32,
  pub kind: u8,
  pub payload: &'a [u8],
}

/// Fixed 64-byte `§D` directory entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DirEntry64 {
  pub id: u32,
  pub flags: u32,
  pub off: u64,
  pub len: u64,
  pub count: u64,
  pub b2m16_prefix32: [u8; 32],
}

impl DirEntry64 {
  pub fn encode(&self, out: &mut Vec<u8>) {
    out.extend_from_slice(&self.id.to_le_bytes());
    out.extend_from_slice(&self.flags.to_le_bytes());
    out.extend_from_slice(&self.off.to_le_bytes());
    out.extend_from_slice(&self.len.to_le_bytes());
    out.extend_from_slice(&self.count.to_le_bytes());
    out.extend_from_slice(&self.b2m16_prefix32);
  }

  fn encode_into(&self, dst: &mut [u8]) {
    dst[0..4].copy_from_slice(&self.id.to_le_bytes());
    dst[4..8].copy_from_slice(&self.flags.to_le_bytes());
    dst[8..16].copy_from_slice(&self.off.to_le_bytes());
    dst[16..24].copy_from_slice(&self.len.to_le_bytes());
    dst[24..32].copy_from_slice(&self.count.to_le_bytes());
    dst[32..64].copy_from_slice(&self.b2m16_prefix32);
  }

  pub fn decode(bytes: &[u8], off: usize) -> Result<Self, SoaRadixError> {
    let end =
      off.checked_add(DIR_ENTRY_SIZE).ok_or(SoaRadixError::OffsetOverflow)?;
    let s = bytes
      .get(off..end)
      .ok_or(SoaRadixError::FileTooSmall { actual: bytes.len() })?;
    let mut prefix = [0u8; 32];
    prefix.copy_from_slice(&s[32..64]);
    Ok(Self {
      id: u32::from_le_bytes(s[0..4].try_into().unwrap()),
      flags: u32::from_le_bytes(s[4..8].try_into().unwrap()),
      off: u64::from_le_bytes(s[8..16].try_into().unwrap()),
      len: u64::from_le_bytes(s[16..24].try_into().unwrap()),
      count: u64::from_le_bytes(s[24..32].try_into().unwrap()),
      b2m16_prefix32: prefix,
    })
  }
}

/// Complete `.ixe` v6 container builder input.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct IxeContainerV6 {
  pub blobs: Vec<BlobEntryV6>,
  pub consts: Vec<ConstEntryV6>,
  pub role_binding: Option<Vec<u8>>,
  pub assumptions: Vec<Digest64>,
  pub comms: Vec<CommEntry192>,
  pub circuit_meta: Option<Vec<u8>>,
  pub names: Vec<NameEntryV6>,
  pub main_rank: u32,
}

/// Compact 16-byte sort entry carrying the big-endian 8-byte key prefix
/// (resolving >99.999999% of comparisons without dereferencing the 64-byte key)
/// alongside the original slice index.
#[derive(Clone, Copy)]
struct PrefixIdx {
  prefix: u64,
  idx: u32,
}

#[inline]
fn key_prefix_u64(k: &Digest64) -> u64 {
  u64::from_be_bytes([k[0], k[1], k[2], k[3], k[4], k[5], k[6], k[7]])
}

/// Zero-move 256-way MSB radix index sort over `&[T]`: computes exact 256
/// sorted buckets of `u32` indices without moving `T` elements, rejecting
/// duplicate 64-byte keys fail-closed.
///
/// For large parallel inputs (`items.len() >= PAR_RADIX_MIN_ITEMS`), uses a
/// 2-level L2-cache-local parallel scatter (each worker partitions its own
/// contiguous chunk into 256 local slices, then all 256 buckets are gathered
/// and sorted in parallel) so zero single-threaded scatter bottleneck remains.
fn radix_sort_index_buckets_in_pool<T: Sync>(
  items: &[T],
  parallel: bool,
  key_of: &(impl Fn(&T) -> &Digest64 + Sync),
  section: &'static str,
) -> Result<Vec<Vec<u32>>, SoaRadixError> {
  if items.is_empty() {
    return Ok(Vec::new());
  }
  if items.len() == 1 {
    return Ok(vec![vec![0u32]]);
  }
  debug_assert!(u32::try_from(items.len()).is_ok());

  let sort_one = |mut b: Vec<PrefixIdx>| -> Result<Vec<u32>, SoaRadixError> {
    if b.len() <= 1 {
      return Ok(b.into_iter().map(|e| e.idx).collect());
    }
    b.sort_unstable_by(|a, c| {
      a.prefix.cmp(&c.prefix).then_with(|| {
        key_of(&items[a.idx as usize]).cmp(key_of(&items[c.idx as usize]))
      })
    });
    for w in b.windows(2) {
      if w[0].prefix == w[1].prefix
        && key_of(&items[w[0].idx as usize]) == key_of(&items[w[1].idx as usize])
      {
        return Err(SoaRadixError::DuplicateKey { section, index: 0 });
      }
    }
    Ok(b.into_iter().map(|e| e.idx).collect())
  };

  #[cfg(not(target_arch = "riscv64"))]
  if parallel && items.len() >= PAR_RADIX_MIN_ITEMS {
    use rayon::prelude::*;
    struct ChunkBuckets {
      offs: [usize; 257],
      buf: Vec<PrefixIdx>,
    }

    let n_chunks = rayon::current_num_threads().clamp(1, 32);
    let chunk_len = items.len().div_ceil(n_chunks).max(2048);
    let chunk_parts: Vec<ChunkBuckets> = items
      .par_chunks(chunk_len)
      .enumerate()
      .map(|(chunk_idx, ch)| {
        let base = chunk_idx * chunk_len;
        let mut counts = [0usize; 256];
        for item in ch {
          counts[usize::from(key_of(item)[0])] += 1;
        }
        let mut offs = [0usize; 257];
        let mut acc = 0usize;
        for b in 0..256 {
          offs[b] = acc;
          acc += counts[b];
        }
        offs[256] = acc;
        let mut write_pos = [0usize; 256];
        write_pos.copy_from_slice(&offs[..256]);
        let mut buf = vec![PrefixIdx { prefix: 0, idx: 0 }; ch.len()];
        for (local_i, item) in ch.iter().enumerate() {
          let k = key_of(item);
          let b = usize::from(k[0]);
          let dst = write_pos[b];
          write_pos[b] = dst + 1;
          buf[dst] = PrefixIdx { prefix: key_prefix_u64(k), idx: (base + local_i) as u32 };
        }
        ChunkBuckets { offs, buf }
      })
      .collect();

    return (0..256usize)
      .into_par_iter()
      .with_min_len(4)
      .map(|b| {
        let total: usize = chunk_parts
          .iter()
          .map(|p| p.offs[b + 1] - p.offs[b])
          .sum();
        if total == 0 {
          return Ok(Vec::new());
        }
        let mut bucket = Vec::with_capacity(total);
        for p in &chunk_parts {
          let lo = p.offs[b];
          let hi = p.offs[b + 1];
          if lo < hi {
            bucket.extend_from_slice(&p.buf[lo..hi]);
          }
        }
        sort_one(bucket)
      })
      .collect::<Result<Vec<_>, SoaRadixError>>();
  }
  let _ = parallel;

  let mut counts = [0usize; 256];
  for item in items {
    counts[usize::from(key_of(item)[0])] += 1;
  }
  let mut buckets: Vec<Vec<PrefixIdx>> =
    (0..256).map(|b| Vec::with_capacity(counts[b])).collect();
  for (i, item) in items.iter().enumerate() {
    let k = key_of(item);
    let b = usize::from(k[0]);
    buckets[b].push(PrefixIdx { prefix: key_prefix_u64(k), idx: i as u32 });
  }
  buckets
    .into_iter()
    .map(sort_one)
    .collect::<Result<Vec<_>, SoaRadixError>>()
}

/// Parallel 256-way MSB radix partition + sort by 64-byte key, rejecting
/// duplicates fail-closed.
///
/// Output order is strictly ascending lexicographic order over `[u8; 64]`,
/// independent of `num_threads` and input order.
pub fn radix_sort_unique_by_addr64<T: Send>(
  items: Vec<T>,
  num_threads: usize,
  key_of: impl Fn(&T) -> &Digest64 + Sync,
  section: &'static str,
) -> Result<Vec<T>, SoaRadixError> {
  if items.len() <= 1 {
    return Ok(items);
  }
  let mut counts = [0usize; 256];
  for item in &items {
    counts[usize::from(key_of(item)[0])] += 1;
  }
  let total = items.len();
  let mut buckets: Vec<Vec<T>> =
    (0..256).map(|b| Vec::with_capacity(counts[b])).collect();
  for item in items {
    let b = usize::from(key_of(&item)[0]);
    buckets[b].push(item);
  }

  let sort_bucket = |bucket: Vec<T>| -> Result<Vec<T>, SoaRadixError> {
    if bucket.len() <= 1 {
      return Ok(bucket);
    }
    let sorted = radix_sort_bucket_vec(bucket, 1, &key_of);
    for w in sorted.windows(2) {
      if key_of(&w[0]) == key_of(&w[1]) {
        return Err(SoaRadixError::DuplicateKey { section, index: 0 });
      }
    }
    Ok(sorted)
  };

  let sorted_buckets: Vec<Vec<T>> =
    if num_threads <= 1 || total < PAR_RADIX_MIN_ITEMS {
      buckets
        .into_iter()
        .map(sort_bucket)
        .collect::<Result<Vec<_>, SoaRadixError>>()?
    } else {
      #[cfg(not(target_arch = "riscv64"))]
      {
        use rayon::prelude::*;
        with_thread_pool(num_threads, || {
          buckets
            .into_par_iter()
            .with_min_len(4)
            .map(sort_bucket)
            .collect::<Result<Vec<_>, SoaRadixError>>()
        })??
      }
      #[cfg(target_arch = "riscv64")]
      {
        buckets
          .into_iter()
          .map(sort_bucket)
          .collect::<Result<Vec<_>, SoaRadixError>>()?
      }
    };

  let mut out = Vec::with_capacity(total);
  for mut b in sorted_buckets {
    out.append(&mut b);
  }
  Ok(out)
}

fn radix_sort_bucket_vec<T>(
  mut items: Vec<T>,
  depth: usize,
  key_of: &impl Fn(&T) -> &Digest64,
) -> Vec<T> {
  if items.len() <= 256 || depth >= 64 {
    items.sort_unstable_by(|a, b| key_of(a).cmp(key_of(b)));
    return items;
  }
  let mut counts = [0usize; 256];
  for item in &items {
    counts[usize::from(key_of(item)[depth])] += 1;
  }
  if counts.iter().filter(|&&c| c > 0).count() <= 1 {
    return radix_sort_bucket_vec(items, depth + 1, key_of);
  }
  let mut buckets: Vec<Vec<T>> =
    (0..256).map(|b| Vec::with_capacity(counts[b])).collect();
  for item in items {
    buckets[usize::from(key_of(&item)[depth])].push(item);
  }
  let mut out = Vec::with_capacity(counts.iter().sum());
  for b in buckets {
    if !b.is_empty() {
      let mut sorted = radix_sort_bucket_vec(b, depth + 1, key_of);
      out.append(&mut sorted);
    }
  }
  out
}

fn check_strictly_ascending<T>(
  items: &[T],
  key_of: impl Fn(&T) -> &Digest64,
  section: &'static str,
) -> Result<(), SoaRadixError> {
  for i in 1..items.len() {
    let prev = key_of(&items[i - 1]);
    let cur = key_of(&items[i]);
    if cur == prev {
      return Err(SoaRadixError::DuplicateKey { section, index: i });
    }
    if cur < prev {
      return Err(SoaRadixError::UnsortedKeys { section, index: i });
    }
  }
  Ok(())
}

/// Partition, deterministically sort (via zero-move 256-way MSB radix index
/// sort using `num_threads`), and encode an `.ixe` v6 (`[0xE9, 0x00, 0x00, 0x06]`)
/// container.
///
/// Guarantees **bit-identical** bytes across `num_threads = 1, 2, ..., 64+` and
/// across any permutation of input entries.
pub fn encode_ixe_v6_parallel(
  container: IxeContainerV6,
  num_threads: usize,
) -> Result<Vec<u8>, SoaRadixError> {
  let run = |parallel: bool| -> Result<Vec<u8>, SoaRadixError> {
    let blob_idx = radix_sort_index_buckets_in_pool(
      &container.blobs,
      parallel,
      &|b| &b.addr,
      "blobs",
    )?;
    let const_idx = radix_sort_index_buckets_in_pool(
      &container.consts,
      parallel,
      &|c| &c.addr,
      "consts",
    )?;
    let asm_idx = radix_sort_index_buckets_in_pool(
      &container.assumptions,
      parallel,
      &|a| a,
      "assumptions",
    )?;
    let comm_idx = radix_sort_index_buckets_in_pool(
      &container.comms,
      parallel,
      &|c| &c.commit,
      "comms",
    )?;

    encode_ixe_v6_indexed_in_pool(
      &container.blobs,
      &blob_idx,
      &container.consts,
      &const_idx,
      container.role_binding.as_deref(),
      &container.assumptions,
      &asm_idx,
      &container.comms,
      &comm_idx,
      container.circuit_meta.as_deref(),
      &container.names,
      container.main_rank,
      parallel,
    )
  };

  if num_threads <= 1 {
    run(false)
  } else {
    #[cfg(not(target_arch = "riscv64"))]
    {
      with_thread_pool(num_threads, || run(true))?
    }
    #[cfg(target_arch = "riscv64")]
    {
      run(false)
    }
  }
}

/// Encode an `.ixe` v6 container whose slices are already strictly ascending.
/// Fails closed if any key slice is unsorted or contains duplicates.
pub fn encode_ixe_v6_sorted(c: &IxeContainerV6) -> Result<Vec<u8>, SoaRadixError> {
  check_strictly_ascending(&c.blobs, |b| &b.addr, "blobs")?;
  check_strictly_ascending(&c.consts, |r| &r.addr, "consts")?;
  check_strictly_ascending(&c.assumptions, |a| a, "assumptions")?;
  check_strictly_ascending(&c.comms, |cm| &cm.commit, "comms")?;

  let blob_idx: Vec<Vec<u32>> = if c.blobs.is_empty() {
    Vec::new()
  } else {
    vec![(0..c.blobs.len() as u32).collect()]
  };
  let const_idx: Vec<Vec<u32>> = if c.consts.is_empty() {
    Vec::new()
  } else {
    vec![(0..c.consts.len() as u32).collect()]
  };
  let asm_idx: Vec<Vec<u32>> = if c.assumptions.is_empty() {
    Vec::new()
  } else {
    vec![(0..c.assumptions.len() as u32).collect()]
  };
  let comm_idx: Vec<Vec<u32>> = if c.comms.is_empty() {
    Vec::new()
  } else {
    vec![(0..c.comms.len() as u32).collect()]
  };

  encode_ixe_v6_indexed_in_pool(
    &c.blobs,
    &blob_idx,
    &c.consts,
    &const_idx,
    c.role_binding.as_deref(),
    &c.assumptions,
    &asm_idx,
    &c.comms,
    &comm_idx,
    c.circuit_meta.as_deref(),
    &c.names,
    c.main_rank,
    false,
  )
}

#[derive(Clone, Copy, Default)]
struct ConstChunkMeta {
  rows: usize,
  data_bytes: usize,
  hints: usize,
  cost_some: usize,
  bad_entry: Option<(usize, usize)>,
}

#[derive(Clone, Copy, Default)]
struct BlobChunkMeta {
  rows: usize,
  data_bytes: usize,
}

#[derive(Clone, Copy)]
struct SectionPlan {
  id: u32,
  count: u64,
  off: usize,
  len: usize,
}

#[allow(clippy::too_many_arguments)]
fn encode_ixe_v6_indexed_in_pool(
  blobs: &[BlobEntryV6],
  blob_buckets: &[Vec<u32>],
  consts: &[ConstEntryV6],
  const_buckets: &[Vec<u32>],
  role_binding: Option<&[u8]>,
  assumptions: &[Digest64],
  asm_buckets: &[Vec<u32>],
  comms: &[CommEntry192],
  comm_buckets: &[Vec<u32>],
  circuit_meta: Option<&[u8]>,
  names: &[NameEntryV6],
  main_rank: u32,
  parallel: bool,
) -> Result<Vec<u8>, SoaRadixError> {
  let blob_slices: Vec<&[u32]> =
    blob_buckets.iter().map(Vec::as_slice).filter(|s| !s.is_empty()).collect();
  let const_slices: Vec<&[u32]> =
    const_buckets.iter().map(Vec::as_slice).filter(|s| !s.is_empty()).collect();

  // Pass 1: per-bucket counts & byte-length totals (parallel over buckets).
  let blob_metas: Vec<BlobChunkMeta> = blob_slices
    .iter()
    .map(|idxs| BlobChunkMeta {
      rows: idxs.len(),
      data_bytes: idxs.iter().map(|&i| blobs[i as usize].bytes.len()).sum(),
    })
    .collect();

  let compute_const_meta = |idxs: &[u32]| -> ConstChunkMeta {
    let mut m = ConstChunkMeta { rows: idxs.len(), ..Default::default() };
    for (local_i, &idx) in idxs.iter().enumerate() {
      let r = &consts[idx as usize];
      let blen = r.bytes.len();
      if u32::try_from(blen).is_err() && m.bad_entry.is_none() {
        m.bad_entry = Some((local_i, blen));
      }
      m.data_bytes += blen;
      if r.hint.is_some() {
        m.hints += 1;
      }
      if r.cost.is_some() {
        m.cost_some += 1;
      }
    }
    m
  };

  #[cfg(not(target_arch = "riscv64"))]
  let const_metas: Vec<ConstChunkMeta> = if parallel && const_slices.len() > 1 {
    use rayon::prelude::*;
    const_slices
      .par_iter()
      .with_min_len(4)
      .map(|s| compute_const_meta(s))
      .collect()
  } else {
    const_slices.iter().map(|s| compute_const_meta(s)).collect()
  };
  #[cfg(target_arch = "riscv64")]
  let const_metas: Vec<ConstChunkMeta> =
    const_slices.iter().map(|s| compute_const_meta(s)).collect();

  let mut total_blobs = 0usize;
  let mut total_blob_bytes = 0usize;
  let mut blob_data_offs = Vec::with_capacity(blob_metas.len());
  for m in &blob_metas {
    blob_data_offs.push(total_blob_bytes);
    total_blobs += m.rows;
    total_blob_bytes += m.data_bytes;
  }

  let mut total_consts = 0usize;
  let mut total_const_bytes = 0usize;
  let mut total_hints = 0usize;
  let mut total_cost_some = 0usize;
  let mut const_row_offs = Vec::with_capacity(const_metas.len());
  let mut const_data_offs = Vec::with_capacity(const_metas.len());
  for m in &const_metas {
    if let Some((local_i, len)) = m.bad_entry {
      return Err(SoaRadixError::EntryTooLarge {
        index: total_consts + local_i,
        len,
      });
    }
    const_row_offs.push(total_consts);
    const_data_offs.push(total_const_bytes);
    total_consts += m.rows;
    total_const_bytes += m.data_bytes;
    total_hints += m.hints;
    total_cost_some += m.cost_some;
  }

  let has_cost = total_cost_some > 0;
  if has_cost && total_cost_some != total_consts {
    return Err(SoaRadixError::PartialCostIndex);
  }
  let has_names = !names.is_empty();
  let mut total_name_payload = 0usize;
  if has_names {
    if names[0].kind != 0 || names[0].parent_rank != 0 || !names[0].payload.is_empty() {
      return Err(SoaRadixError::InvalidNameEntry { index: 0 });
    }
    for (i, row) in names.iter().enumerate().skip(1) {
      if (row.kind != 1 && row.kind != 2) || (row.parent_rank as usize) >= i {
        return Err(SoaRadixError::InvalidNameEntry { index: i });
      }
      total_name_payload = total_name_payload
        .checked_add(row.payload.len())
        .ok_or(SoaRadixError::OffsetOverflow)?;
    }
    if u32::try_from(total_name_payload).is_err() || u32::try_from(names.len()).is_err() {
      return Err(SoaRadixError::OffsetOverflow);
    }
  }
  let flags: u32 =
    (if has_names { FLAG_HAS_NAMES } else { 0 })
      | (if circuit_meta.is_some() { FLAG_HAS_CIRCUIT_META } else { 0 })
      | (if has_cost { FLAG_HAS_COST_INDEX } else { 0 })
      | (if role_binding.is_some() { FLAG_ROLE_BOUND } else { 0 });

  let total_asm = assumptions.len();
  let total_comms = comms.len();
  let use_sparse_hints = total_hints * 5 < total_consts * 2;
  let hints_len = if total_hints == 0 {
    0
  } else if use_sparse_hints {
    1 + total_hints * 8
  } else {
    1 + total_consts * 4
  };

  // Plan exact 64-byte-aligned layout of every section directly in `buf`.
  let mut plans: Vec<SectionPlan> = Vec::with_capacity(11);
  let mut cursor = SECTION_ALIGN;
  let mut push_sec = |id: u32, count: u64, len: usize| -> usize {
    let off = cursor;
    plans.push(SectionPlan { id, count, off, len });
    cursor = align64(off + len);
    off
  };

  let _ = push_sec(SEC_BLOBS_DATA, total_blobs as u64, total_blob_bytes);
  let _ = push_sec(SEC_CONSTS_DATA, total_consts as u64, total_const_bytes);
  let _ = push_sec(SEC_BLOBS_IDX, total_blobs as u64, total_blobs * 81);
  let consts_idx_off =
    push_sec(SEC_CONSTS_IDX, total_consts as u64, total_consts * 80);
  if total_hints > 0 {
    let _ = push_sec(SEC_ANON_HINTS, total_hints as u64, hints_len);
  }
  if let Some(rb) = role_binding {
    let _ = push_sec(SEC_ROLE_BINDING, 1, rb.len());
  }
  if total_asm > 0 {
    let _ = push_sec(SEC_ASSUMPTIONS, total_asm as u64, total_asm * 64);
  }
  if has_cost {
    let _ = push_sec(SEC_COST_INDEX, total_consts as u64, total_consts * 9);
  }
  if total_comms > 0 {
    let _ = push_sec(SEC_COMMS, total_comms as u64, total_comms * 192);
  }
  if let Some(cm) = circuit_meta {
    let _ = push_sec(SEC_CIRCUIT_META, 1, cm.len());
  }
  if has_names {
    let names_sec_len = names.len() * 9 + 4 + total_name_payload;
    let _ = push_sec(SEC_NAMES, names.len() as u64, names_sec_len);
  }

  let dir_off = cursor;
  let dir_len = DIR_HEADER_SIZE + plans.len() * DIR_ENTRY_SIZE;
  let footer_off = align64(dir_off + dir_len);
  let total_size = footer_off + FOOTER_SIZE;

  // Allocate final container buffer ONCE (all alignment padding is zero-initialized).
  let mut buf = vec![0u8; total_size];

  // Write 64-byte header prefix.
  let hdr = header_bytes();
  buf[0..4].copy_from_slice(&hdr);
  buf[4..8].copy_from_slice(&flags.to_le_bytes());

  // Split mutable payload slices in ascending section order for zero-copy assembly.
  let mut sec_slices: Vec<(u32, &mut [u8])> = Vec::with_capacity(plans.len());
  {
    let mut rem = &mut buf[SECTION_ALIGN..dir_off];
    let mut pos = SECTION_ALIGN;
    for plan in &plans {
      let skip = plan.off - pos;
      let (_, after_skip) = rem.split_at_mut(skip);
      let (payload, after_payload) = after_skip.split_at_mut(plan.len);
      sec_slices.push((plan.id, payload));
      pos = plan.off + plan.len;
      rem = after_payload;
    }
  }

  let mut blobs_data_dst: &mut [u8] = &mut [];
  let mut consts_data_dst: &mut [u8] = &mut [];
  let mut blobs_idx_dst: &mut [u8] = &mut [];
  let mut consts_idx_dst: &mut [u8] = &mut [];
  let mut hints_dst: Option<&mut [u8]> = None;
  let mut role_dst: Option<&mut [u8]> = None;
  let mut asm_dst: Option<&mut [u8]> = None;
  let mut cost_dst: Option<&mut [u8]> = None;
  let mut comms_dst: Option<&mut [u8]> = None;
  let mut cmeta_dst: Option<&mut [u8]> = None;
  let mut names_dst: Option<&mut [u8]> = None;

  for (id, slice) in sec_slices {
    match id {
      SEC_BLOBS_DATA => blobs_data_dst = slice,
      SEC_CONSTS_DATA => consts_data_dst = slice,
      SEC_BLOBS_IDX => blobs_idx_dst = slice,
      SEC_CONSTS_IDX => consts_idx_dst = slice,
      SEC_ANON_HINTS => hints_dst = Some(slice),
      SEC_ROLE_BINDING => role_dst = Some(slice),
      SEC_ASSUMPTIONS => asm_dst = Some(slice),
      SEC_COST_INDEX => cost_dst = Some(slice),
      SEC_COMMS => comms_dst = Some(slice),
      SEC_CIRCUIT_META => cmeta_dst = Some(slice),
      SEC_NAMES => names_dst = Some(slice),
      _ => {},
    }
  }

  // Fill blobs directly into `buf`.
  if total_blobs > 0 {
    let (b_addrs, rem) = blobs_idx_dst.split_at_mut(total_blobs * 64);
    let (b_offs, rem) = rem.split_at_mut(total_blobs * 8);
    let (b_lens, b_kinds) = rem.split_at_mut(total_blobs * 8);

    let data_chunks = split_mut_by_sizes(
      blobs_data_dst,
      blob_metas.iter().map(|m| m.data_bytes),
    );
    let addr_chunks =
      split_mut_by_sizes(b_addrs, blob_metas.iter().map(|m| m.rows * 64));
    let off_chunks =
      split_mut_by_sizes(b_offs, blob_metas.iter().map(|m| m.rows * 8));
    let len_chunks =
      split_mut_by_sizes(b_lens, blob_metas.iter().map(|m| m.rows * 8));
    let kind_chunks =
      split_mut_by_sizes(b_kinds, blob_metas.iter().map(|m| m.rows));

    let fill_blob_chunk =
      |(((idxs, base_off), (d_out, a_out)), ((o_out, l_out), k_out)): (
        ((&[u32], usize), (&mut [u8], &mut [u8])),
        ((&mut [u8], &mut [u8]), &mut [u8]),
      )| {
        let mut d_pos = 0usize;
        for (i, &idx) in idxs.iter().enumerate() {
          let row = &blobs[idx as usize];
          let blen = row.bytes.len();
          d_out[d_pos..d_pos + blen].copy_from_slice(&row.bytes);
          let abs_off = (base_off + d_pos) as u64;
          d_pos += blen;
          a_out[i * 64..(i + 1) * 64].copy_from_slice(&row.addr);
          o_out[i * 8..(i + 1) * 8].copy_from_slice(&abs_off.to_le_bytes());
          l_out[i * 8..(i + 1) * 8].copy_from_slice(&(blen as u64).to_le_bytes());
          k_out[i] = row.kind;
        }
      };

    #[cfg(not(target_arch = "riscv64"))]
    if parallel && total_blobs >= PAR_RADIX_MIN_ITEMS && blob_slices.len() > 1 {
      use rayon::prelude::*;
      blob_slices
        .par_iter()
        .copied()
        .zip(blob_data_offs.par_iter().copied())
        .zip(data_chunks.into_par_iter().zip(addr_chunks.into_par_iter()))
        .zip(
          off_chunks
            .into_par_iter()
            .zip(len_chunks.into_par_iter())
            .zip(kind_chunks.into_par_iter()),
        )
        .for_each(fill_blob_chunk);
    } else {
      blob_slices
        .iter()
        .copied()
        .zip(blob_data_offs.iter().copied())
        .zip(data_chunks.into_iter().zip(addr_chunks.into_iter()))
        .zip(
          off_chunks
            .into_iter()
            .zip(len_chunks.into_iter())
            .zip(kind_chunks.into_iter()),
        )
        .for_each(fill_blob_chunk);
    }
    #[cfg(target_arch = "riscv64")]
    {
      blob_slices
        .iter()
        .copied()
        .zip(blob_data_offs.iter().copied())
        .zip(data_chunks.into_iter().zip(addr_chunks.into_iter()))
        .zip(
          off_chunks
            .into_iter()
            .zip(len_chunks.into_iter())
            .zip(kind_chunks.into_iter()),
        )
        .for_each(fill_blob_chunk);
    }
  }

  // Fill consts (§2 data, §2i SoA index, §2m cost_index, §3 anon_hints) in parallel
  // directly into their final positions in `buf`!
  if total_consts > 0 {
    let (c_addrs, rem) = consts_idx_dst.split_at_mut(total_consts * 64);
    let (c_offs, rem) = rem.split_at_mut(total_consts * 8);
    let (c_lens, c_flags) = rem.split_at_mut(total_consts * 4);

    let data_chunks = split_mut_by_sizes(
      consts_data_dst,
      const_metas.iter().map(|m| m.data_bytes),
    );
    let addr_chunks =
      split_mut_by_sizes(c_addrs, const_metas.iter().map(|m| m.rows * 64));
    let off_chunks =
      split_mut_by_sizes(c_offs, const_metas.iter().map(|m| m.rows * 8));
    let len_chunks =
      split_mut_by_sizes(c_lens, const_metas.iter().map(|m| m.rows * 4));
    let flag_chunks =
      split_mut_by_sizes(c_flags, const_metas.iter().map(|m| m.rows * 4));

    let (cost_nodes_chunks, cost_limbs_chunks, cost_log2_chunks) =
      if let Some(cdst) = cost_dst {
        let (dn, rem) = cdst.split_at_mut(total_consts * 4);
        let (ml, el) = rem.split_at_mut(total_consts * 4);
        (
          split_mut_by_sizes(dn, const_metas.iter().map(|m| m.rows * 4)),
          split_mut_by_sizes(ml, const_metas.iter().map(|m| m.rows * 4)),
          split_mut_by_sizes(el, const_metas.iter().map(|m| m.rows)),
        )
      } else {
        (
          (0..const_metas.len()).map(|_| &mut [][..]).collect(),
          (0..const_metas.len()).map(|_| &mut [][..]).collect(),
          (0..const_metas.len()).map(|_| &mut [][..]).collect(),
        )
      };

    let hint_chunks = if let Some(hdst) = hints_dst {
      hdst[0] = u8::from(use_sparse_hints);
      let body = &mut hdst[1..];
      if use_sparse_hints {
        split_mut_by_sizes(body, const_metas.iter().map(|m| m.hints * 8))
      } else {
        split_mut_by_sizes(body, const_metas.iter().map(|m| m.rows * 4))
      }
    } else {
      (0..const_metas.len()).map(|_| &mut [][..]).collect()
    };

    struct ConstWriteTask<'a> {
      idxs: &'a [u32],
      base_row: usize,
      base_data_off: usize,
      d_out: &'a mut [u8],
      a_out: &'a mut [u8],
      o_out: &'a mut [u8],
      l_out: &'a mut [u8],
      f_out: &'a mut [u8],
      dn_out: &'a mut [u8],
      ml_out: &'a mut [u8],
      el_out: &'a mut [u8],
      h_out: &'a mut [u8],
    }

    let mut tasks: Vec<ConstWriteTask<'_>> =
      Vec::with_capacity(const_slices.len());
    for (
      ((((((((idxs, base_row), base_data_off), d_out), a_out), o_out), l_out), f_out), (dn_out, ml_out, el_out)),
      h_out,
    ) in const_slices
      .iter()
      .copied()
      .zip(const_row_offs.iter().copied())
      .zip(const_data_offs.iter().copied())
      .zip(data_chunks)
      .zip(addr_chunks)
      .zip(off_chunks)
      .zip(len_chunks)
      .zip(flag_chunks)
      .zip(
        cost_nodes_chunks
          .into_iter()
          .zip(cost_limbs_chunks)
          .zip(cost_log2_chunks)
          .map(|((a, b), c)| (a, b, c)),
      )
      .zip(hint_chunks)
    {
      tasks.push(ConstWriteTask {
        idxs,
        base_row,
        base_data_off,
        d_out,
        a_out,
        o_out,
        l_out,
        f_out,
        dn_out,
        ml_out,
        el_out,
        h_out,
      });
    }

    let run_task = |t: ConstWriteTask<'_>| {
      let mut d_pos = 0usize;
      let mut h_pos = 0usize;
      for (i, &idx) in t.idxs.iter().enumerate() {
        let row = &consts[idx as usize];
        let blen = row.bytes.len();
        t.d_out[d_pos..d_pos + blen].copy_from_slice(&row.bytes);
        let abs_off = (t.base_data_off + d_pos) as u64;
        d_pos += blen;

        t.a_out[i * 64..(i + 1) * 64].copy_from_slice(&row.addr);
        t.o_out[i * 8..(i + 1) * 8].copy_from_slice(&abs_off.to_le_bytes());
        t.l_out[i * 4..(i + 1) * 4]
          .copy_from_slice(&(blen as u32).to_le_bytes());
        t.f_out[i * 4..(i + 1) * 4].copy_from_slice(&row.flags.to_le_bytes());

        if has_cost {
          let cr = row.cost.unwrap_or_default();
          t.dn_out[i * 4..(i + 1) * 4]
            .copy_from_slice(&cr.dag_nodes.to_le_bytes());
          t.ml_out[i * 4..(i + 1) * 4]
            .copy_from_slice(&cr.max_nat_limbs.to_le_bytes());
          t.el_out[i] = cr.est_trace_log2;
        }
        if total_hints > 0 {
          if use_sparse_hints {
            if let Some(hv) = row.hint {
              let rank = (t.base_row + i) as u32;
              t.h_out[h_pos..h_pos + 4].copy_from_slice(&rank.to_le_bytes());
              t.h_out[h_pos + 4..h_pos + 8].copy_from_slice(&hv.to_le_bytes());
              h_pos += 8;
            }
          } else {
            let hv = row.hint.unwrap_or(0);
            t.h_out[i * 4..(i + 1) * 4].copy_from_slice(&hv.to_le_bytes());
          }
        }
      }
    };

    #[cfg(not(target_arch = "riscv64"))]
    if parallel && tasks.len() > 1 {
      use rayon::prelude::*;
      tasks.into_par_iter().with_min_len(4).for_each(run_task);
    } else {
      tasks.into_iter().for_each(run_task);
    }
    #[cfg(target_arch = "riscv64")]
    {
      tasks.into_iter().for_each(run_task);
    }
  }

  // Copy remaining optional sections directly into `buf`.
  if let (Some(dst), Some(rb)) = (role_dst, role_binding) {
    dst.copy_from_slice(rb);
  }
  if let Some(dst) = asm_dst {
    let mut pos = 0usize;
    for bucket in asm_buckets {
      for &idx in bucket {
        dst[pos..pos + 64].copy_from_slice(&assumptions[idx as usize]);
        pos += 64;
      }
    }
  }
  if let Some(dst) = comms_dst {
    let mut pos = 0usize;
    for bucket in comm_buckets {
      for &idx in bucket {
        let cm = &comms[idx as usize];
        dst[pos..pos + 64].copy_from_slice(&cm.commit);
        dst[pos + 64..pos + 128].copy_from_slice(&cm.secret);
        dst[pos + 128..pos + 192].copy_from_slice(&cm.payload);
        pos += 192;
      }
    }
  }
  if let (Some(dst), Some(cm)) = (cmeta_dst, circuit_meta) {
    dst.copy_from_slice(cm);
  }
  if let Some(dst) = names_dst {
    let n = names.len();
    let (parents_out, rem) = dst.split_at_mut(n * 4);
    let (offs_out, rem) = rem.split_at_mut((n + 1) * 4);
    let (kinds_out, payloads_out) = rem.split_at_mut(n);
    #[cfg(not(target_arch = "riscv64"))]
    let filled_parallel = if parallel && n >= PAR_RADIX_MIN_ITEMS * 4 {
      use rayon::prelude::*;
      let n_chunks = rayon::current_num_threads().clamp(1, 32);
      let chunk_len = n.div_ceil(n_chunks).max(4096);
      let row_chunks: Vec<&[NameEntryV6]> = names.chunks(chunk_len).collect();
      let payload_lens: Vec<usize> = row_chunks
        .par_iter()
        .map(|ch| ch.iter().map(|r| r.payload.len()).sum())
        .collect();
      let mut payload_offs = Vec::with_capacity(payload_lens.len());
      let mut acc = 0usize;
      for &l in &payload_lens {
        payload_offs.push(acc);
        acc += l;
      }
      let p_chunks = split_mut_by_sizes(parents_out, row_chunks.iter().map(|c| c.len() * 4));
      let o_chunks = split_mut_by_sizes(&mut offs_out[..n * 4], row_chunks.iter().map(|c| c.len() * 4));
      let k_chunks = split_mut_by_sizes(kinds_out, row_chunks.iter().map(|c| c.len()));
      let d_chunks = split_mut_by_sizes(payloads_out, payload_lens.iter().copied());
      row_chunks
        .into_par_iter()
        .zip(payload_offs.into_par_iter())
        .zip(p_chunks.into_par_iter().zip(o_chunks.into_par_iter()))
        .zip(k_chunks.into_par_iter().zip(d_chunks.into_par_iter()))
        .for_each(|(((ch, base_off), (p_out, o_out)), (k_out, d_out))| {
          let mut d_pos = 0usize;
          for (i, row) in ch.iter().enumerate() {
            p_out[i * 4..(i + 1) * 4].copy_from_slice(&row.parent_rank.to_le_bytes());
            o_out[i * 4..(i + 1) * 4].copy_from_slice(&((base_off + d_pos) as u32).to_le_bytes());
            k_out[i] = row.kind;
            let plen = row.payload.len();
            if plen > 0 {
              d_out[d_pos..d_pos + plen].copy_from_slice(&row.payload);
              d_pos += plen;
            }
          }
        });
      offs_out[n * 4..(n + 1) * 4].copy_from_slice(&(acc as u32).to_le_bytes());
      true
    } else {
      false
    };
    #[cfg(target_arch = "riscv64")]
    let filled_parallel = false;
    if !filled_parallel {
      let mut p_off = 0usize;
      for (i, row) in names.iter().enumerate() {
        parents_out[i * 4..(i + 1) * 4]
          .copy_from_slice(&row.parent_rank.to_le_bytes());
        offs_out[i * 4..(i + 1) * 4]
          .copy_from_slice(&(p_off as u32).to_le_bytes());
        kinds_out[i] = row.kind;
        let plen = row.payload.len();
        if plen > 0 {
          payloads_out[p_off..p_off + plen].copy_from_slice(&row.payload);
          p_off += plen;
        }
      }
      offs_out[n * 4..(n + 1) * 4]
        .copy_from_slice(&(p_off as u32).to_le_bytes());
    }
  }

  // Compute all section B2M16 digests (parallel across sections AND across 16 KiB
  // chunks inside large sections) concurrently with L1-blocked parallel MerkleV1!
  let const_addrs_slice = &buf[consts_idx_off..consts_idx_off + total_consts * 64];
  let (digests, stored_root): (Vec<[u8; 32]>, Digest64) = {
    #[cfg(not(target_arch = "riscv64"))]
    if parallel {
      use rayon::prelude::*;
      let buf_ref: &[u8] = &buf;
      rayon::join(
        || {
          plans
            .par_iter()
            .map(|p| b2m16_prefix32_in_pool(&buf_ref[p.off..p.off + p.len], true))
            .collect()
        },
        || merkle_root_v1_from_addr_bytes_in_pool(const_addrs_slice, true),
      )
    } else {
      (
        plans
          .iter()
          .map(|p| b2m16_prefix32_in_pool(&buf[p.off..p.off + p.len], false))
          .collect(),
        merkle_root_v1_from_addr_bytes_in_pool(const_addrs_slice, false),
      )
    }
    #[cfg(target_arch = "riscv64")]
    {
      (
        plans
          .iter()
          .map(|p| b2m16_prefix32_in_pool(&buf[p.off..p.off + p.len], false))
          .collect(),
        merkle_root_v1_from_addr_bytes_in_pool(const_addrs_slice, false),
      )
    }
  };

  // Write §D directory directly into `buf`.
  buf[dir_off..dir_off + 4].copy_from_slice(&(plans.len() as u32).to_le_bytes());
  buf[dir_off + 4..dir_off + 8].copy_from_slice(&0u32.to_le_bytes());
  buf[dir_off + 8..dir_off + 72].copy_from_slice(&stored_root);
  for (i, (plan, digest)) in plans.iter().zip(digests).enumerate() {
    let entry = DirEntry64 {
      id: plan.id,
      flags: 0,
      off: plan.off as u64,
      len: plan.len as u64,
      count: plan.count,
      b2m16_prefix32: digest,
    };
    let e_off = dir_off + DIR_HEADER_SIZE + i * DIR_ENTRY_SIZE;
    entry.encode_into(&mut buf[e_off..e_off + DIR_ENTRY_SIZE]);
  }

  // Write fixed 64-byte footer directly into `buf`.
  let mut footer_core = [0u8; 24];
  footer_core[0..8].copy_from_slice(&(dir_off as u64).to_le_bytes());
  footer_core[8..16].copy_from_slice(&(dir_len as u64).to_le_bytes());
  footer_core[16..20].copy_from_slice(&main_rank.to_le_bytes());
  footer_core[20..24].copy_from_slice(&flags.to_le_bytes());
  let mut footer_pre = [0u8; 24 + 64];
  footer_pre[..24].copy_from_slice(&footer_core);
  footer_pre[24..88].copy_from_slice(&stored_root);
  let footer_digest = b2m16_prefix32_seq(&footer_pre);

  buf[footer_off..footer_off + 24].copy_from_slice(&footer_core);
  buf[footer_off + 24..footer_off + 56].copy_from_slice(&footer_digest);
  buf[footer_off + 56..footer_off + 60].copy_from_slice(&hdr);
  buf[footer_off + 60..footer_off + 64].copy_from_slice(&0u32.to_le_bytes());

  Ok(buf)
}

/// Zero-copy view of one constant located inside a mapped `.ixe` v6 container.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConstView<'a> {
  pub rank: usize,
  pub addr: &'a Digest64,
  pub flags: u32,
  pub bytes: &'a [u8],
}

/// Backing storage for [`IxeV6Reader`]: owned buffer or read-only `mmap`.
enum Backing {
  Mmap(Mmap),
  Owned(Vec<u8>),
}

impl Backing {
  #[inline]
  fn as_bytes(&self) -> &[u8] {
    match self {
      Backing::Mmap(m) => m.as_ref(),
      Backing::Owned(v) => v.as_slice(),
    }
  }
}

/// `O(1)` `mmap` reader for `.ixe` v6 containers with a 256-bucket MSB radix
/// prefix index enabling zero-copy lookup by 64-byte `B2M16` address.
pub struct IxeV6Reader {
  backing: Backing,
  flags: u32,
  main_rank: u32,
  stored_root: Digest64,
  entries: Vec<DirEntry64>,
  consts_data_off: usize,
  consts_data_len: usize,
  consts_idx_off: usize,
  const_count: usize,
  blobs_data_off: usize,
  blobs_data_len: usize,
  blobs_idx_off: usize,
  blob_count: usize,
  names_off: usize,
  names_len: usize,
  name_count: usize,
  /// `radix_bounds[b]..radix_bounds[b + 1]` is the rank range of constants
  /// whose `addr[0] == b`.
  radix_bounds: [usize; 257],
}

fn verify_consts_ascending(
  payload: &[u8],
  cnt_u: usize,
  parallel: bool,
) -> Result<(), SoaRadixError> {
  if cnt_u <= 1 {
    return Ok(());
  }
  #[cfg(not(target_arch = "riscv64"))]
  if parallel && cnt_u >= 4096 {
    use rayon::prelude::*;
    let chunk_items = (cnt_u / 32).max(2048);
    let n_chunks = cnt_u.div_ceil(chunk_items);
    let errs: Vec<Option<SoaRadixError>> = (0..n_chunks)
      .into_par_iter()
      .map(|c| {
        let lo = (c * chunk_items).max(1);
        let hi = ((c + 1) * chunk_items).min(cnt_u);
        for j in lo..hi {
          let prev = &payload[(j - 1) * 64..j * 64];
          let cur = &payload[j * 64..(j + 1) * 64];
          if cur == prev {
            return Some(SoaRadixError::DuplicateKey {
              section: "consts_idx",
              index: j,
            });
          }
          if cur < prev {
            return Some(SoaRadixError::UnsortedKeys {
              section: "consts_idx",
              index: j,
            });
          }
        }
        None
      })
      .collect();
    for err in errs.into_iter().flatten() {
      return Err(err);
    }
    return Ok(());
  }
  let _ = parallel;
  for j in 1..cnt_u {
    let prev = &payload[(j - 1) * 64..j * 64];
    let cur = &payload[j * 64..(j + 1) * 64];
    if cur == prev {
      return Err(SoaRadixError::DuplicateKey {
        section: "consts_idx",
        index: j,
      });
    }
    if cur < prev {
      return Err(SoaRadixError::UnsortedKeys {
        section: "consts_idx",
        index: j,
      });
    }
  }
  Ok(())
}

fn verify_names_section(
  payload: &[u8],
  nc: usize,
  parallel: bool,
) -> Result<(), SoaRadixError> {
  let fixed = nc
    .checked_mul(9)
    .and_then(|v| v.checked_add(4))
    .ok_or(SoaRadixError::OffsetOverflow)?;
  if payload.len() < fixed {
    return Err(SoaRadixError::TruncatedIndex {
      id: SEC_NAMES,
      needed: fixed,
      actual: payload.len(),
    });
  }
  if nc == 0 {
    return Err(SoaRadixError::InvalidNameEntry { index: 0 });
  }
  let parents_bytes = &payload[0..nc * 4];
  let offs_bytes = &payload[nc * 4..nc * 8 + 4];
  let kinds_bytes = &payload[nc * 8 + 4..fixed];
  let data_len = payload.len() - fixed;

  let read_u32 = |buf: &[u8], i: usize| -> u32 {
    u32::from_le_bytes(buf[i * 4..(i + 1) * 4].try_into().unwrap())
  };
  if read_u32(parents_bytes, 0) != 0
    || kinds_bytes[0] != 0
    || read_u32(offs_bytes, 0) != 0
    || read_u32(offs_bytes, 1) != 0
  {
    return Err(SoaRadixError::InvalidNameEntry { index: 0 });
  }
  if read_u32(offs_bytes, nc) as usize != data_len {
    return Err(SoaRadixError::InvalidNameEntry { index: nc - 1 });
  }

  #[cfg(not(target_arch = "riscv64"))]
  if parallel && nc >= 4096 {
    use rayon::prelude::*;
    let chunk_items = (nc / 32).max(2048);
    let n_chunks = nc.div_ceil(chunk_items);
    let errs: Vec<Option<usize>> = (0..n_chunks)
      .into_par_iter()
      .map(|c| {
        let lo = (c * chunk_items).max(1);
        let hi = ((c + 1) * chunk_items).min(nc);
        for i in lo..hi {
          let pr = read_u32(parents_bytes, i) as usize;
          let k = kinds_bytes[i];
          let o0 = read_u32(offs_bytes, i);
          let o1 = read_u32(offs_bytes, i + 1);
          if pr >= i || (k != 1 && k != 2) || o0 > o1 || (o1 as usize) > data_len {
            return Some(i);
          }
        }
        None
      })
      .collect();
    for bad in errs.into_iter().flatten() {
      return Err(SoaRadixError::InvalidNameEntry { index: bad });
    }
    return Ok(());
  }
  let _ = parallel;
  for i in 1..nc {
    let pr = read_u32(parents_bytes, i) as usize;
    let k = kinds_bytes[i];
    let o0 = read_u32(offs_bytes, i);
    let o1 = read_u32(offs_bytes, i + 1);
    if pr >= i || (k != 1 && k != 2) || o0 > o1 || (o1 as usize) > data_len {
      return Err(SoaRadixError::InvalidNameEntry { index: i });
    }
  }
  Ok(())
}

impl IxeV6Reader {
  /// Opens and validates an `.ixe` v6 file via read-only `mmap`.
  /// When `verify_digests` is `false`, validates header, footer, alignment,
  /// bounds, and footer B2M16 digest in `O(1)` (`<< 1 ms`). When `true`, also
  /// verifies every section's `B2M16` prefix digest, strict ascending key order,
  /// optional `SEC_NAMES` topology, and the canonical `MerkleV1` `stored_root`
  /// in parallel across available cores.
  pub fn open_mmap(path: &Path, verify_digests: bool) -> Result<Self, SoaRadixError> {
    let default_threads = std::thread::available_parallelism()
      .map(|n| usize::from(n).min(32))
      .unwrap_or(1);
    Self::open_mmap_parallel(path, verify_digests, default_threads)
  }

  /// Opens via `mmap` with explicit verification thread count (`1` = sequential).
  pub fn open_mmap_parallel(
    path: &Path,
    verify_digests: bool,
    num_threads: usize,
  ) -> Result<Self, SoaRadixError> {
    let file = File::open(path).map_err(|e| SoaRadixError::Io(e.to_string()))?;
    // SAFETY: read-only immutable `.ixe` v6 file; all accesses use bounds-checked
    // slice operations with zero raw pointer casts.
    let mmap = unsafe { Mmap::map(&file) }.map_err(|e| SoaRadixError::Io(e.to_string()))?;
    Self::from_backing(Backing::Mmap(mmap), verify_digests, num_threads)
  }

  /// Opens from an in-memory byte vector (for tests and embedded buffers).
  pub fn from_bytes(bytes: Vec<u8>, verify_digests: bool) -> Result<Self, SoaRadixError> {
    let default_threads = std::thread::available_parallelism()
      .map(|n| usize::from(n).min(32))
      .unwrap_or(1);
    Self::from_bytes_parallel(bytes, verify_digests, default_threads)
  }

  /// Opens from an in-memory byte vector with explicit verification thread count.
  pub fn from_bytes_parallel(
    bytes: Vec<u8>,
    verify_digests: bool,
    num_threads: usize,
  ) -> Result<Self, SoaRadixError> {
    Self::from_backing(Backing::Owned(bytes), verify_digests, num_threads)
  }

  fn from_backing(
    backing: Backing,
    verify_digests: bool,
    num_threads: usize,
  ) -> Result<Self, SoaRadixError> {
    let bytes = backing.as_bytes();
    if bytes.len() < MIN_CONTAINER_SIZE {
      return Err(SoaRadixError::FileTooSmall { actual: bytes.len() });
    }
    let hdr = peek_header(bytes, false, None).map_err(SoaRadixError::Header)?;
    if hdr.tag != ObjectTag::IxeEnv {
      return Err(SoaRadixError::WrongTag(hdr.tag));
    }
    let flags = u32::from_le_bytes(bytes[4..8].try_into().unwrap());
    let reserved = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
    if reserved != 0 {
      return Err(SoaRadixError::NonZeroPrefixReserved(reserved));
    }

    let f_off = bytes.len() - FOOTER_SIZE;
    let dir_off = u64::from_le_bytes(bytes[f_off..f_off + 8].try_into().unwrap());
    let dir_len = u64::from_le_bytes(bytes[f_off + 8..f_off + 16].try_into().unwrap());
    let main_rank = u32::from_le_bytes(bytes[f_off + 16..f_off + 20].try_into().unwrap());
    let flags_mirror = u32::from_le_bytes(bytes[f_off + 20..f_off + 24].try_into().unwrap());
    let footer_digest = &bytes[f_off + 24..f_off + 56];
    let tag_mirror: [u8; 4] = bytes[f_off + 56..f_off + 60].try_into().unwrap();
    let footer_res = u32::from_le_bytes(bytes[f_off + 60..f_off + 64].try_into().unwrap());

    if tag_mirror != header_bytes() {
      return Err(SoaRadixError::FooterTagMirrorMismatch(tag_mirror));
    }
    if footer_res != 0 {
      return Err(SoaRadixError::NonZeroFooterReserved(footer_res));
    }
    if flags_mirror != flags {
      return Err(SoaRadixError::FlagsMirrorMismatch { prefix: flags, footer: flags_mirror });
    }
    let dir_off_u = usize::try_from(dir_off).map_err(|_| SoaRadixError::OffsetOverflow)?;
    let dir_len_u = usize::try_from(dir_len).map_err(|_| SoaRadixError::OffsetOverflow)?;
    let dir_end = dir_off_u.checked_add(dir_len_u).ok_or(SoaRadixError::OffsetOverflow)?;
    if dir_off_u % SECTION_ALIGN != 0 || dir_end > f_off || dir_len_u < DIR_HEADER_SIZE {
      return Err(SoaRadixError::InvalidDirectoryBounds {
        dir_off,
        dir_len,
        footer_off: f_off,
      });
    }
    let n_secs = usize::try_from(u32::from_le_bytes(
      bytes[dir_off_u..dir_off_u + 4].try_into().unwrap(),
    ))
    .map_err(|_| SoaRadixError::OffsetOverflow)?;
    let dir_pad = u32::from_le_bytes(bytes[dir_off_u + 4..dir_off_u + 8].try_into().unwrap());
    if dir_pad != 0 {
      return Err(SoaRadixError::NonZeroDirectoryPad(dir_pad));
    }
    let expected_dir_len = DIR_HEADER_SIZE
      .checked_add(n_secs.checked_mul(DIR_ENTRY_SIZE).ok_or(SoaRadixError::OffsetOverflow)?)
      .ok_or(SoaRadixError::OffsetOverflow)?;
    if dir_len_u != expected_dir_len {
      return Err(SoaRadixError::DirectoryLengthMismatch {
        declared: dir_len_u,
        expected: expected_dir_len,
      });
    }
    let mut stored_root = [0u8; 64];
    stored_root.copy_from_slice(&bytes[dir_off_u + 8..dir_off_u + 72]);

    // Verify footer B2M16 digest (single 88-byte compression — O(1)!).
    let mut footer_pre = [0u8; 24 + 64];
    footer_pre[..24].copy_from_slice(&bytes[f_off..f_off + 24]);
    footer_pre[24..88].copy_from_slice(&stored_root);
    if b2m16_prefix32_seq(&footer_pre) != footer_digest {
      return Err(SoaRadixError::FooterDigestMismatch);
    }

    let mut entries = Vec::with_capacity(n_secs);
    let mut sec_spans: Vec<(u32, usize, usize, [u8; 32])> = Vec::with_capacity(n_secs);
    let mut consts_data_off = 0usize;
    let mut consts_data_len = 0usize;
    let mut consts_idx_off = 0usize;
    let mut const_count = 0usize;
    let mut blobs_data_off = 0usize;
    let mut blobs_data_len = 0usize;
    let mut blobs_idx_off = 0usize;
    let mut blob_count = 0usize;
    let mut names_off = 0usize;
    let mut names_len = 0usize;
    let mut name_count = 0usize;

    for i in 0..n_secs {
      let e = DirEntry64::decode(bytes, dir_off_u + DIR_HEADER_SIZE + i * DIR_ENTRY_SIZE)?;
      let off_u = usize::try_from(e.off).map_err(|_| SoaRadixError::OffsetOverflow)?;
      let len_u = usize::try_from(e.len).map_err(|_| SoaRadixError::OffsetOverflow)?;
      let end_u = off_u.checked_add(len_u).ok_or(SoaRadixError::OffsetOverflow)?;
      if off_u % SECTION_ALIGN != 0 || end_u > dir_off_u {
        return Err(SoaRadixError::SectionMisalignedOrOutOfBounds {
          id: e.id,
          off: e.off,
          len: e.len,
        });
      }
      let payload = &bytes[off_u..end_u];
      let cnt_u = usize::try_from(e.count).map_err(|_| SoaRadixError::OffsetOverflow)?;
      match e.id {
        SEC_CONSTS_DATA => {
          consts_data_off = off_u;
          consts_data_len = len_u;
        },
        SEC_CONSTS_IDX => {
          let needed = cnt_u.checked_mul(80).ok_or(SoaRadixError::OffsetOverflow)?;
          if payload.len() < needed {
            return Err(SoaRadixError::TruncatedIndex {
              id: e.id,
              needed,
              actual: payload.len(),
            });
          }
          consts_idx_off = off_u;
          const_count = cnt_u;
        },
        SEC_BLOBS_DATA => {
          blobs_data_off = off_u;
          blobs_data_len = len_u;
        },
        SEC_BLOBS_IDX => {
          let needed = cnt_u.checked_mul(81).ok_or(SoaRadixError::OffsetOverflow)?;
          if payload.len() < needed {
            return Err(SoaRadixError::TruncatedIndex {
              id: e.id,
              needed,
              actual: payload.len(),
            });
          }
          blobs_idx_off = off_u;
          blob_count = cnt_u;
        },
        SEC_NAMES => {
          let needed = cnt_u
            .checked_mul(9)
            .and_then(|v| v.checked_add(4))
            .ok_or(SoaRadixError::OffsetOverflow)?;
          if payload.len() < needed {
            return Err(SoaRadixError::TruncatedIndex {
              id: e.id,
              needed,
              actual: payload.len(),
            });
          }
          names_off = off_u;
          names_len = len_u;
          name_count = cnt_u;
        },
        _ => {},
      }
      sec_spans.push((e.id, off_u, end_u, e.b2m16_prefix32));
      entries.push(e);
    }

    if verify_digests {
      let const_addr_bytes =
        &bytes[consts_idx_off..consts_idx_off + const_count * 64];
      let names_payload = &bytes[names_off..names_off + names_len];
      let use_parallel = num_threads > 1 && bytes.len() >= 64 * 1024;

      let verify_all = |parallel: bool| -> Result<(), SoaRadixError> {
        #[cfg(not(target_arch = "riscv64"))]
        if parallel {
          use rayon::prelude::*;
          let (sec_res, (asc_and_names_res, root_ok)) = rayon::join(
            || -> Vec<Option<u32>> {
              sec_spans
                .par_iter()
                .map(|&(id, off_u, end_u, expected)| {
                  if b2m16_prefix32_in_pool(&bytes[off_u..end_u], true) != expected {
                    Some(id)
                  } else {
                    None
                  }
                })
                .collect()
            },
            || {
              rayon::join(
                || -> Result<(), SoaRadixError> {
                  verify_consts_ascending(const_addr_bytes, const_count, true)?;
                  if name_count > 0 {
                    verify_names_section(names_payload, name_count, true)?;
                  }
                  Ok(())
                },
                || {
                  merkle_root_v1_from_addr_bytes_in_pool(const_addr_bytes, true)
                    == stored_root
                },
              )
            },
          );
          for bad_id in sec_res.into_iter().flatten() {
            return Err(SoaRadixError::SectionDigestMismatch { id: bad_id });
          }
          asc_and_names_res?;
          if !root_ok {
            return Err(SoaRadixError::MerkleRootMismatch);
          }
          return Ok(());
        }
        let _ = parallel;
        for &(id, off_u, end_u, expected) in &sec_spans {
          if b2m16_prefix32_seq(&bytes[off_u..end_u]) != expected {
            return Err(SoaRadixError::SectionDigestMismatch { id });
          }
        }
        verify_consts_ascending(const_addr_bytes, const_count, false)?;
        if name_count > 0 {
          verify_names_section(names_payload, name_count, false)?;
        }
        if merkle_root_v1_from_addr_bytes_in_pool(const_addr_bytes, false)
          != stored_root
        {
          return Err(SoaRadixError::MerkleRootMismatch);
        }
        Ok(())
      };

      #[cfg(not(target_arch = "riscv64"))]
      if use_parallel {
        with_thread_pool(num_threads, || verify_all(true))??;
      } else {
        verify_all(false)?;
      }
      #[cfg(target_arch = "riscv64")]
      {
        let _ = use_parallel;
        verify_all(false)?;
      }
    }

    // Build 256-bucket MSB radix boundary table in O(256 log N) (~0.02 ms on 100k).
    let mut radix_bounds = [0usize; 257];
    if const_count > 0 {
      let addrs = &bytes[consts_idx_off..consts_idx_off + const_count * 64];
      for b in 0..256usize {
        let target = b as u8;
        let mut lo = if b == 0 { 0 } else { radix_bounds[b] };
        let mut hi = const_count;
        while lo < hi {
          let mid = lo + (hi - lo) / 2;
          if addrs[mid * 64] < target {
            lo = mid + 1;
          } else {
            hi = mid;
          }
        }
        radix_bounds[b] = lo;
      }
      radix_bounds[256] = const_count;
    }

    Ok(Self {
      backing,
      flags,
      main_rank,
      stored_root,
      entries,
      consts_data_off,
      consts_data_len,
      consts_idx_off,
      const_count,
      blobs_data_off,
      blobs_data_len,
      blobs_idx_off,
      blob_count,
      names_off,
      names_len,
      name_count,
      radix_bounds,
    })
  }

  #[inline]
  pub fn flags(&self) -> u32 {
    self.flags
  }

  #[inline]
  pub fn main_rank(&self) -> u32 {
    self.main_rank
  }

  #[inline]
  pub fn stored_root(&self) -> &Digest64 {
    &self.stored_root
  }

  #[inline]
  pub fn entries(&self) -> &[DirEntry64] {
    &self.entries
  }

  #[inline]
  pub fn const_count(&self) -> usize {
    self.const_count
  }

  #[inline]
  pub fn blob_count(&self) -> usize {
    self.blob_count
  }

  #[inline]
  pub fn name_count(&self) -> usize {
    self.name_count
  }

  /// Zero-copy `O(1)` access to a compact `§4` name component by topological rank.
  pub fn name_at(&self, rank: usize) -> Option<NameView<'_>> {
    if rank >= self.name_count {
      return None;
    }
    let sec = &self.backing.as_bytes()[self.names_off..self.names_off + self.names_len];
    let n = self.name_count;
    let fixed = n.checked_mul(9)?.checked_add(4)?;
    if sec.len() < fixed {
      return None;
    }
    let parent_rank = u32::from_le_bytes(sec[rank * 4..(rank + 1) * 4].try_into().ok()?);
    let offs_base = n * 4;
    let o0 = u32::from_le_bytes(
      sec[offs_base + rank * 4..offs_base + (rank + 1) * 4].try_into().ok()?,
    ) as usize;
    let o1 = u32::from_le_bytes(
      sec[offs_base + (rank + 1) * 4..offs_base + (rank + 2) * 4].try_into().ok()?,
    ) as usize;
    let kind = sec[n * 8 + 4 + rank];
    let payloads = &sec[fixed..];
    if o0 > o1 || o1 > payloads.len() {
      return None;
    }
    Some(NameView {
      rank,
      parent_rank,
      kind,
      payload: &payloads[o0..o1],
    })
  }

  #[inline]
  pub fn as_bytes(&self) -> &[u8] {
    self.backing.as_bytes()
  }

  /// Zero-copy access to the `i`-th constant's 64-byte address.
  #[inline]
  pub fn const_addr(&self, rank: usize) -> Option<&Digest64> {
    if rank >= self.const_count {
      return None;
    }
    let off = self.consts_idx_off + rank * 64;
    let slice = &self.backing.as_bytes()[off..off + 64];
    slice.try_into().ok()
  }

  /// Zero-copy constant lookup by 64-byte `B2M16` address via 256-bucket MSB
  /// radix range narrowing + binary search.
  pub fn lookup_const(&self, addr: &Digest64) -> Option<ConstView<'_>> {
    let b = usize::from(addr[0]);
    let mut lo = self.radix_bounds[b];
    let mut hi = self.radix_bounds[b + 1];
    let bytes = self.backing.as_bytes();
    while lo < hi {
      let mid = lo + (hi - lo) / 2;
      let key_off = self.consts_idx_off + mid * 64;
      let key: &Digest64 = bytes[key_off..key_off + 64].try_into().unwrap();
      match key.cmp(addr) {
        core::cmp::Ordering::Less => lo = mid + 1,
        core::cmp::Ordering::Greater => hi = mid,
        core::cmp::Ordering::Equal => return self.const_at(mid),
      }
    }
    None
  }

  /// Zero-copy constant access by sorted rank.
  pub fn const_at(&self, rank: usize) -> Option<ConstView<'_>> {
    if rank >= self.const_count {
      return None;
    }
    let bytes = self.backing.as_bytes();
    let addr_off = self.consts_idx_off + rank * 64;
    let addr: &Digest64 = bytes[addr_off..addr_off + 64].try_into().ok()?;
    let offs_base = self.consts_idx_off + self.const_count * 64;
    let lens_base = offs_base + self.const_count * 8;
    let flags_base = lens_base + self.const_count * 4;
    let rel_off = u64::from_le_bytes(
      bytes[offs_base + rank * 8..offs_base + (rank + 1) * 8].try_into().ok()?,
    );
    let len = u32::from_le_bytes(
      bytes[lens_base + rank * 4..lens_base + (rank + 1) * 4].try_into().ok()?,
    ) as usize;
    let flags = u32::from_le_bytes(
      bytes[flags_base + rank * 4..flags_base + (rank + 1) * 4].try_into().ok()?,
    );
    let rel_u = usize::try_from(rel_off).ok()?;
    let end_u = rel_u.checked_add(len)?;
    if end_u > self.consts_data_len {
      return None;
    }
    let start = self.consts_data_off + rel_u;
    Some(ConstView {
      rank,
      addr,
      flags,
      bytes: &bytes[start..start + len],
    })
  }

  /// Zero-copy blob access by sorted rank.
  pub fn blob_at(&self, rank: usize) -> Option<(&Digest64, u8, &[u8])> {
    if rank >= self.blob_count {
      return None;
    }
    let bytes = self.backing.as_bytes();
    let addr_off = self.blobs_idx_off + rank * 64;
    let addr: &Digest64 = bytes[addr_off..addr_off + 64].try_into().ok()?;
    let offs_base = self.blobs_idx_off + self.blob_count * 64;
    let lens_base = offs_base + self.blob_count * 8;
    let kinds_base = lens_base + self.blob_count * 8;
    let rel_off = u64::from_le_bytes(
      bytes[offs_base + rank * 8..offs_base + (rank + 1) * 8].try_into().ok()?,
    );
    let len = u64::from_le_bytes(
      bytes[lens_base + rank * 8..lens_base + (rank + 1) * 8].try_into().ok()?,
    );
    let kind = bytes[kinds_base + rank];
    let rel_u = usize::try_from(rel_off).ok()?;
    let len_u = usize::try_from(len).ok()?;
    let end_u = rel_u.checked_add(len_u)?;
    if end_u > self.blobs_data_len {
      return None;
    }
    let start = self.blobs_data_off + rel_u;
    Some((addr, kind, &bytes[start..start + len_u]))
  }
}

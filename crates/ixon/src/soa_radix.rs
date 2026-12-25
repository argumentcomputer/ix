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
//! Parallel 256-way MSB radix partitioning (`radix_sort_by_addr64`) produces
//! **bit-identical** output bytes regardless of input permutation or thread count.

use core::fmt;
use std::fs::File;
use std::path::Path;

use ix_common::address::AddressV1;
use ix_common::b2m16;
use ix_common::domain::Digest64;
use ix_common::version::IxVersion;
use memmap2::Mmap;

use crate::merkle::merkle_root_canonical_sorted_v1;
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

#[inline]
fn pad_to_64(buf: &mut Vec<u8>) {
  let target = align64(buf.len());
  if target > buf.len() {
    buf.resize(target, 0u8);
  }
}

#[inline]
fn b2m16_prefix32(bytes: &[u8]) -> [u8; 32] {
  let full = b2m16::root(bytes);
  let mut out = [0u8; 32];
  out.copy_from_slice(&full[..32]);
  out
}

fn merkle_root_v1(sorted_addrs: &[Digest64]) -> Digest64 {
  if sorted_addrs.is_empty() {
    return [0u8; 64];
  }
  let v1: Vec<AddressV1> =
    sorted_addrs.iter().copied().map(AddressV1::from_bytes).collect();
  merkle_root_canonical_sorted_v1(&v1)
    .map(AddressV1::to_bytes)
    .unwrap_or([0u8; 64])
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

  pub fn decode(bytes: &[u8], off: usize) -> Result<Self, SoaRadixError> {
    let end = off.checked_add(DIR_ENTRY_SIZE).ok_or(SoaRadixError::OffsetOverflow)?;
    let s = bytes.get(off..end).ok_or(SoaRadixError::FileTooSmall {
      actual: bytes.len(),
    })?;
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
  pub main_rank: u32,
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
  // Phase 1: 256-way MSB histogram on byte 0.
  let mut counts = [0usize; 256];
  for item in &items {
    counts[usize::from(key_of(item)[0])] += 1;
  }
  let mut offsets = [0usize; 256];
  let mut cursor = 0usize;
  for b in 0..256 {
    offsets[b] = cursor;
    cursor += counts[b];
  }
  // Deterministic 256-bucket scatter (preserves bucket membership identically
  // regardless of thread count).
  let mut buckets: Vec<Vec<T>> = (0..256)
    .map(|b| Vec::with_capacity(counts[b]))
    .collect();
  for item in items {
    let b = usize::from(key_of(&item)[0]);
    buckets[b].push(item);
  }

  // Phase 2: sort each bucket independently (sequential for <= 1 thread,
  // rayon thread-pool for > 1 thread), using recursive 256-way MSB radix
  // above 256 items.
  let sort_bucket = |bucket: Vec<T>, depth: usize| -> Result<Vec<T>, SoaRadixError> {
    let sorted = radix_sort_bucket_vec(bucket, depth, &key_of);
    for w in sorted.windows(2) {
      if key_of(&w[0]) == key_of(&w[1]) {
        return Err(SoaRadixError::DuplicateKey { section, index: 0 });
      }
    }
    Ok(sorted)
  };

  let sorted_buckets: Vec<Vec<T>> = if num_threads <= 1 {
    buckets
      .into_iter()
      .map(|b| sort_bucket(b, 1))
      .collect::<Result<Vec<_>, SoaRadixError>>()?
  } else {
    #[cfg(not(target_arch = "riscv64"))]
    {
      use rayon::prelude::*;
      let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(num_threads)
        .build()
        .map_err(|e| SoaRadixError::Io(e.to_string()))?;
      pool.install(|| {
        buckets
          .into_par_iter()
          .map(|b| sort_bucket(b, 1))
          .collect::<Result<Vec<_>, SoaRadixError>>()
      })?
    }
    #[cfg(target_arch = "riscv64")]
    {
      buckets
        .into_iter()
        .map(|b| sort_bucket(b, 1))
        .collect::<Result<Vec<_>, SoaRadixError>>()?
    }
  };

  let mut out = Vec::with_capacity(cursor);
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
  let mut buckets: Vec<Vec<T>> = (0..256)
    .map(|b| Vec::with_capacity(counts[b]))
    .collect();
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

/// Partition, deterministically sort (via 256-way MSB radix using `num_threads`),
/// and encode an `.ixe` v6 (`[0xE9, 0x00, 0x00, 0x06]`) container.
///
/// Guarantees **bit-identical** bytes across `num_threads = 1, 2, ..., 64+` and
/// across any permutation of input entries.
pub fn encode_ixe_v6_parallel(
  mut container: IxeContainerV6,
  num_threads: usize,
) -> Result<Vec<u8>, SoaRadixError> {
  container.blobs = radix_sort_unique_by_addr64(
    container.blobs,
    num_threads,
    |b| &b.addr,
    "blobs",
  )?;
  container.consts = radix_sort_unique_by_addr64(
    container.consts,
    num_threads,
    |c| &c.addr,
    "consts",
  )?;
  container.assumptions = radix_sort_unique_by_addr64(
    container.assumptions,
    num_threads,
    |a| a,
    "assumptions",
  )?;
  container.comms = radix_sort_unique_by_addr64(
    container.comms,
    num_threads,
    |c| &c.commit,
    "comms",
  )?;
  encode_ixe_v6_sorted_parallel(&container, num_threads)
}

/// Encode an `.ixe` v6 container whose slices are already strictly ascending.
/// Fails closed if any key slice is unsorted or contains duplicates.
pub fn encode_ixe_v6_sorted(c: &IxeContainerV6) -> Result<Vec<u8>, SoaRadixError> {
  encode_ixe_v6_sorted_parallel(c, 1)
}

fn encode_ixe_v6_sorted_parallel(
  c: &IxeContainerV6,
  num_threads: usize,
) -> Result<Vec<u8>, SoaRadixError> {
  check_strictly_ascending(&c.blobs, |b| &b.addr, "blobs")?;
  check_strictly_ascending(&c.consts, |r| &r.addr, "consts")?;
  check_strictly_ascending(&c.assumptions, |a| a, "assumptions")?;
  check_strictly_ascending(&c.comms, |cm| &cm.commit, "comms")?;

  let has_cost = c.consts.iter().any(|r| r.cost.is_some());
  if has_cost && !c.consts.iter().all(|r| r.cost.is_some()) {
    return Err(SoaRadixError::PartialCostIndex);
  }
  let flags: u32 = (if c.circuit_meta.is_some() { FLAG_HAS_CIRCUIT_META } else { 0 })
    | (if has_cost { FLAG_HAS_COST_INDEX } else { 0 })
    | (if c.role_binding.is_some() { FLAG_ROLE_BOUND } else { 0 });

  // Build section payloads deterministically.
  let mut blobs_data = Vec::new();
  let mut b_addrs = Vec::with_capacity(c.blobs.len() * 64);
  let mut b_offs = Vec::with_capacity(c.blobs.len() * 8);
  let mut b_lens = Vec::with_capacity(c.blobs.len() * 8);
  let mut b_kinds = Vec::with_capacity(c.blobs.len());
  for row in &c.blobs {
    let off = blobs_data.len() as u64;
    blobs_data.extend_from_slice(&row.bytes);
    b_addrs.extend_from_slice(&row.addr);
    b_offs.extend_from_slice(&off.to_le_bytes());
    b_lens.extend_from_slice(&(row.bytes.len() as u64).to_le_bytes());
    b_kinds.push(row.kind);
  }
  let mut blobs_idx =
    Vec::with_capacity(b_addrs.len() + b_offs.len() + b_lens.len() + b_kinds.len());
  blobs_idx.extend_from_slice(&b_addrs);
  blobs_idx.extend_from_slice(&b_offs);
  blobs_idx.extend_from_slice(&b_lens);
  blobs_idx.extend_from_slice(&b_kinds);

  let mut consts_data = Vec::new();
  let mut c_addrs_vec: Vec<Digest64> = Vec::with_capacity(c.consts.len());
  let mut c_addrs = Vec::with_capacity(c.consts.len() * 64);
  let mut c_offs = Vec::with_capacity(c.consts.len() * 8);
  let mut c_lens = Vec::with_capacity(c.consts.len() * 4);
  let mut c_flags = Vec::with_capacity(c.consts.len() * 4);
  for (i, row) in c.consts.iter().enumerate() {
    let len_u32 = u32::try_from(row.bytes.len())
      .map_err(|_| SoaRadixError::EntryTooLarge { index: i, len: row.bytes.len() })?;
    let off = consts_data.len() as u64;
    consts_data.extend_from_slice(&row.bytes);
    c_addrs_vec.push(row.addr);
    c_addrs.extend_from_slice(&row.addr);
    c_offs.extend_from_slice(&off.to_le_bytes());
    c_lens.extend_from_slice(&len_u32.to_le_bytes());
    c_flags.extend_from_slice(&row.flags.to_le_bytes());
  }
  let mut consts_idx =
    Vec::with_capacity(c_addrs.len() + c_offs.len() + c_lens.len() + c_flags.len());
  consts_idx.extend_from_slice(&c_addrs);
  consts_idx.extend_from_slice(&c_offs);
  consts_idx.extend_from_slice(&c_lens);
  consts_idx.extend_from_slice(&c_flags);

  // Ordered section list matching `Ix.IxonV6.IxeContainerV6.encode`.
  let mut sections: Vec<(u32, u64, Vec<u8>)> = vec![
    (SEC_BLOBS_DATA, c.blobs.len() as u64, blobs_data),
    (SEC_CONSTS_DATA, c.consts.len() as u64, consts_data),
    (SEC_BLOBS_IDX, c.blobs.len() as u64, blobs_idx),
    (SEC_CONSTS_IDX, c.consts.len() as u64, consts_idx),
  ];

  // §3 anon_hints (sparse if < 40% Nc else dense)
  let sparse_hints: Vec<(u32, u32)> = c
    .consts
    .iter()
    .enumerate()
    .filter_map(|(i, r)| r.hint.map(|h| (i as u32, h)))
    .collect();
  if !sparse_hints.is_empty() {
    let use_sparse = sparse_hints.len() * 5 < c.consts.len() * 2;
    let mut h_bytes = Vec::new();
    h_bytes.push(u8::from(use_sparse));
    if use_sparse {
      h_bytes.reserve(sparse_hints.len() * 8);
      for (rank, hv) in &sparse_hints {
        h_bytes.extend_from_slice(&rank.to_le_bytes());
        h_bytes.extend_from_slice(&hv.to_le_bytes());
      }
    } else {
      h_bytes.reserve(c.consts.len() * 4);
      for row in &c.consts {
        h_bytes.extend_from_slice(&row.hint.unwrap_or(0).to_le_bytes());
      }
    }
    sections.push((SEC_ANON_HINTS, sparse_hints.len() as u64, h_bytes));
  }
  if let Some(rb) = &c.role_binding {
    sections.push((SEC_ROLE_BINDING, 1, rb.clone()));
  }
  if !c.assumptions.is_empty() {
    let mut a_bytes = Vec::with_capacity(c.assumptions.len() * 64);
    for a in &c.assumptions {
      a_bytes.extend_from_slice(a);
    }
    sections.push((SEC_ASSUMPTIONS, c.assumptions.len() as u64, a_bytes));
  }
  if has_cost {
    let mut d_nodes = Vec::with_capacity(c.consts.len() * 4);
    let mut m_limbs = Vec::with_capacity(c.consts.len() * 4);
    let mut e_log2 = Vec::with_capacity(c.consts.len());
    for row in &c.consts {
      let cr = row.cost.unwrap_or_default();
      d_nodes.extend_from_slice(&cr.dag_nodes.to_le_bytes());
      m_limbs.extend_from_slice(&cr.max_nat_limbs.to_le_bytes());
      e_log2.push(cr.est_trace_log2);
    }
    let mut ci_bytes = Vec::with_capacity(d_nodes.len() + m_limbs.len() + e_log2.len());
    ci_bytes.extend_from_slice(&d_nodes);
    ci_bytes.extend_from_slice(&m_limbs);
    ci_bytes.extend_from_slice(&e_log2);
    sections.push((SEC_COST_INDEX, c.consts.len() as u64, ci_bytes));
  }
  if !c.comms.is_empty() {
    let mut cm_bytes = Vec::with_capacity(c.comms.len() * 192);
    for cm in &c.comms {
      cm_bytes.extend_from_slice(&cm.commit);
      cm_bytes.extend_from_slice(&cm.secret);
      cm_bytes.extend_from_slice(&cm.payload);
    }
    sections.push((SEC_COMMS, c.comms.len() as u64, cm_bytes));
  }
  if let Some(cm) = &c.circuit_meta {
    sections.push((SEC_CIRCUIT_META, 1, cm.clone()));
  }

  // Compute section B2M16 digests (optionally in parallel) — pure function of
  // each section's exact bytes, so order & thread count never change output!
  let digests: Vec<[u8; 32]> = if num_threads <= 1 {
    sections.iter().map(|(_, _, b)| b2m16_prefix32(b)).collect()
  } else {
    #[cfg(not(target_arch = "riscv64"))]
    {
      use rayon::prelude::*;
      let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(num_threads)
        .build()
        .map_err(|e| SoaRadixError::Io(e.to_string()))?;
      pool.install(|| {
        sections.par_iter().map(|(_, _, b)| b2m16_prefix32(b)).collect()
      })
    }
    #[cfg(target_arch = "riscv64")]
    {
      sections.iter().map(|(_, _, b)| b2m16_prefix32(b)).collect()
    }
  };

  let hdr = header_bytes();
  let mut buf = Vec::with_capacity(
    SECTION_ALIGN
      + sections.iter().map(|(_, _, b)| align64(b.len())).sum::<usize>()
      + align64(DIR_HEADER_SIZE + sections.len() * DIR_ENTRY_SIZE)
      + FOOTER_SIZE,
  );
  // 16-byte fixed prefix padded to 64 bytes.
  buf.extend_from_slice(&hdr);
  buf.extend_from_slice(&flags.to_le_bytes());
  buf.extend_from_slice(&0u64.to_le_bytes());
  pad_to_64(&mut buf);

  let mut dir = Vec::with_capacity(sections.len());
  for ((id, count, payload), digest) in sections.into_iter().zip(digests) {
    pad_to_64(&mut buf);
    let off = buf.len() as u64;
    let len = payload.len() as u64;
    buf.extend_from_slice(&payload);
    pad_to_64(&mut buf);
    dir.push(DirEntry64 {
      id,
      flags: 0,
      off,
      len,
      count,
      b2m16_prefix32: digest,
    });
  }

  // §D directory.
  let stored_root = merkle_root_v1(&c_addrs_vec);
  let mut dir_bytes = Vec::with_capacity(DIR_HEADER_SIZE + dir.len() * DIR_ENTRY_SIZE);
  dir_bytes.extend_from_slice(&(dir.len() as u32).to_le_bytes());
  dir_bytes.extend_from_slice(&0u32.to_le_bytes());
  dir_bytes.extend_from_slice(&stored_root);
  for entry in &dir {
    entry.encode(&mut dir_bytes);
  }
  pad_to_64(&mut buf);
  let dir_off = buf.len() as u64;
  let dir_len = dir_bytes.len() as u64;
  buf.extend_from_slice(&dir_bytes);
  pad_to_64(&mut buf);

  // Fixed 64-byte footer.
  let mut footer_core = [0u8; 24];
  footer_core[0..8].copy_from_slice(&dir_off.to_le_bytes());
  footer_core[8..16].copy_from_slice(&dir_len.to_le_bytes());
  footer_core[16..20].copy_from_slice(&c.main_rank.to_le_bytes());
  footer_core[20..24].copy_from_slice(&flags.to_le_bytes());
  let mut footer_pre = [0u8; 24 + 64];
  footer_pre[..24].copy_from_slice(&footer_core);
  footer_pre[24..88].copy_from_slice(&stored_root);
  let footer_digest = b2m16_prefix32(&footer_pre);

  buf.extend_from_slice(&footer_core);
  buf.extend_from_slice(&footer_digest);
  buf.extend_from_slice(&hdr);
  buf.extend_from_slice(&0u32.to_le_bytes());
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
  /// `radix_bounds[b]..radix_bounds[b + 1]` is the rank range of constants
  /// whose `addr[0] == b`.
  radix_bounds: [usize; 257],
}

impl IxeV6Reader {
  /// Opens and validates an `.ixe` v6 file via read-only `mmap`.
  /// When `verify_digests` is `false`, validates header, footer, alignment,
  /// bounds, and footer B2M16 digest in `O(1)` (`<< 1 ms`). When `true`, also
  /// verifies every section's `B2M16` prefix digest, strict ascending key order,
  /// and the canonical `MerkleV1` `stored_root`.
  pub fn open_mmap(path: &Path, verify_digests: bool) -> Result<Self, SoaRadixError> {
    let file = File::open(path).map_err(|e| SoaRadixError::Io(e.to_string()))?;
    // SAFETY: read-only immutable `.ixe` v6 file; all accesses use bounds-checked
    // slice operations with zero raw pointer casts.
    let mmap = unsafe { Mmap::map(&file) }.map_err(|e| SoaRadixError::Io(e.to_string()))?;
    Self::from_backing(Backing::Mmap(mmap), verify_digests)
  }

  /// Opens from an in-memory byte vector (for tests and embedded buffers).
  pub fn from_bytes(bytes: Vec<u8>, verify_digests: bool) -> Result<Self, SoaRadixError> {
    Self::from_backing(Backing::Owned(bytes), verify_digests)
  }

  fn from_backing(backing: Backing, verify_digests: bool) -> Result<Self, SoaRadixError> {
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
    if b2m16_prefix32(&footer_pre) != footer_digest {
      return Err(SoaRadixError::FooterDigestMismatch);
    }

    let mut entries = Vec::with_capacity(n_secs);
    let mut consts_data_off = 0usize;
    let mut consts_data_len = 0usize;
    let mut consts_idx_off = 0usize;
    let mut const_count = 0usize;
    let mut blobs_data_off = 0usize;
    let mut blobs_data_len = 0usize;
    let mut blobs_idx_off = 0usize;
    let mut blob_count = 0usize;
    let mut const_addrs_for_merkle: Vec<Digest64> = Vec::new();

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
      if verify_digests && b2m16_prefix32(payload) != e.b2m16_prefix32 {
        return Err(SoaRadixError::SectionDigestMismatch { id: e.id });
      }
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
          if verify_digests {
            const_addrs_for_merkle.reserve(cnt_u);
            for j in 0..cnt_u {
              let mut a = [0u8; 64];
              a.copy_from_slice(&payload[j * 64..(j + 1) * 64]);
              if let Some(prev) = const_addrs_for_merkle.last() {
                if a == *prev {
                  return Err(SoaRadixError::DuplicateKey { section: "consts_idx", index: j });
                }
                if a < *prev {
                  return Err(SoaRadixError::UnsortedKeys { section: "consts_idx", index: j });
                }
              }
              const_addrs_for_merkle.push(a);
            }
          }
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
        _ => {},
      }
      entries.push(e);
    }

    if verify_digests && merkle_root_v1(&const_addrs_for_merkle) != stored_root {
      return Err(SoaRadixError::MerkleRootMismatch);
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

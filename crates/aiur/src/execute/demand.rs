//! Untrusted Pass-1 demand-extraction execution engine.
//!
//! Runs compiled or hand-written Aiur programs strictly to extract the minimal
//! retained function query tables (e.g. `FinalTrieLocator`'s `KeyTrie.find?`
//! and `RoleTrie.findGo`) and ROM contents needed to build a Channel-8
//! lazy-assumed allowlist.
//!
//! ## Soundness boundary (zero TCB)
//! The output type [`DemandExecution`] is intentionally distinct from
//! [`Execution`](super::Execution) so it can **never** be passed into STARK
//! trace population or proof generation. Pass 2 always runs full sound
//! execution (with in-circuit BLAKE3 and full trace records).
//!
//! ## Optimizations
//! 1. **Native primitive intercepts**: replaces in-circuit `Blake3::*`,
//!    `IxVMIO::*`, `BytesPrim::*`, `Bytes::address_eq*`, `IxCodec::*`,
//!    `ContainerPrim` leaf helpers, `UInt32::less_than_fields`, and `UInt64::*`
//!    with exact native Rust equivalents while preserving bit-identical ROM
//!    contents, hint-observer calls, and outputs.
//! 2. **Zero proving metadata & untrusted hot loop**: omits SCC depth tracking,
//!    row-reference recording (`simple_memo` always active), static-map
//!    multiplicity arrays, `AIUR_INDEX_SIZES`, per-store/return register
//!    validation, and ROM `slots`/`cells` multiplicity arrays (keeping ROM
//!    loads purely read-only).
//! 3. **Single-dispatch [`CallPolicy`] & read-only memo hits**: preserves exact
//!    multiplicities on `retain_functions` (`KeyTrie.find?`, `RoleTrie.findGo`),
//!    keeps transitive callers memoized with read-only cache hits (zero
//!    multiplicity writes), bypasses storage for streaming-unique helpers, and
//!    adaptively clears low-hit-rate (`< 3.125%`) non-reaching tables once they
//!    reach [`ADAPTIVE_EVICT_ROWS`] rows (resetting the window while keeping
//!    memoization enabled so later DAG-shared subterms still hit in O(1)).

use super::{
  ExecutionError, FrameDest, QueryInput, dispatch, format_assert_eq_mismatch,
  write_compact, write_dest, write_wide,
};
use crate::budget::RecordReservation;
use crate::bytecode::{Binary as BinOp, CheckedProgram, Instruction, Type};
use crate::field::{FieldBackend, PrimeField};
use crate::hints::{ArenaData, DeviceArenas, HintSite, PreparedHints};
use crate::memory::{InternBumpError, LoadError, Memory};
use crate::query::QueryMap;
use rustc_hash::FxHashMap;
use std::collections::VecDeque;
use std::sync::Arc;

/// Sentinel `Frame::query` value for non-memoized calls in demand mode.
pub(crate) const NO_MEMO_QUERY: usize = usize::MAX;

/// Hard frame-stack depth cap guarding non-memoized calls against malformed
/// cyclic programs. Must stay comfortably above deep non-TCO worklist DFS loops
/// (e.g. `collectStoreFuel` on 3-shard `Init+Std` exceeds `1 << 20` frames).
pub(crate) const MAX_DEMAND_FRAME_DEPTH: usize = 1 << 24;

/// Minimum recorded rows before a non-reaching `MemoAdaptive` table is cleared
/// on low hit rate when no frames of that function are active.
pub(crate) const ADAPTIVE_EVICT_ROWS: usize = 2048;

/// Minimum recorded rows before an in-flight `MemoAdaptive` table is cleared
/// mid-recursion on low hit rate (preventing deep non-TCO loops whose
/// `active > 0` never drops to zero during descent from retaining millions of
/// unique query rows), while keeping [`CallPolicy::MemoAdaptive`] active so
/// subsequent DAG-shared subterms still memoize in O(1).
pub(crate) const ADAPTIVE_EVICT_ACTIVE_ROWS: usize = 16_384;

/// Inverse hit-rate threshold (`hits * 32 < rows`, i.e. `< 3.125%` cache hits)
/// below which a `MemoAdaptive` table clears its entries and resets its window
/// counters (keeping memoization active rather than switching to `NoMemo`).
pub(crate) const ADAPTIVE_EVICT_INV_RATE: u64 = 32;

/// Whether an idle (`active == 0`) `MemoAdaptive` table has reached
/// [`ADAPTIVE_EVICT_ROWS`] with a low hit rate and should clear its window.
#[inline(always)]
pub(crate) fn should_evict_idle(table_len: usize, hits: u32) -> bool {
  table_len >= ADAPTIVE_EVICT_ROWS
    && u64::from(hits).saturating_mul(ADAPTIVE_EVICT_INV_RATE)
      < table_len as u64
}

/// Whether an in-flight `MemoAdaptive` table has grown past
/// [`ADAPTIVE_EVICT_ACTIVE_ROWS`] with a low hit rate and should clear its
/// storage, advance its epoch, and continue memoizing in a fresh window.
#[inline(always)]
pub(crate) fn should_evict_active(table_len: usize, hits: u32) -> bool {
  table_len >= ADAPTIVE_EVICT_ACTIVE_ROWS
    && u64::from(hits).saturating_mul(ADAPTIVE_EVICT_INV_RATE)
      < table_len as u64
}

/// Minimum recorded rows before a zero-hit idle `MemoKeep` table is cleared.
#[cfg(feature = "native")]
pub(crate) const KEEP_ZERO_HIT_IDLE_ROWS: usize = 2048;

/// Minimum recorded rows before a zero-hit in-flight `MemoKeep` table is
/// cleared mid-recursion. Evicting strictly zero-hit tables preserves exact
/// call-multiplicity parity for every retained locator table while bounding
/// state-passing/streaming `reaches_retained` tables inside L2 cache.
#[cfg(feature = "native")]
pub(crate) const KEEP_ZERO_HIT_ACTIVE_ROWS: usize = 8192;

/// Whether an idle (`active == 0`) `MemoKeep` table has accumulated
/// [`KEEP_ZERO_HIT_IDLE_ROWS`] with zero cache hits and can safely clear its
/// storage without changing retained multiplicities.
#[cfg(feature = "native")]
#[inline(always)]
pub(crate) fn should_evict_keep_idle(table_len: usize, hits: u32) -> bool {
  hits == 0 && table_len >= KEEP_ZERO_HIT_IDLE_ROWS
}

/// Whether an active `MemoKeep` table has accumulated
/// [`KEEP_ZERO_HIT_ACTIVE_ROWS`] with zero cache hits and can safely clear its
/// storage.
#[cfg(feature = "native")]
#[inline(always)]
pub(crate) fn should_evict_keep_active(table_len: usize, hits: u32) -> bool {
  hits == 0 && table_len >= KEEP_ZERO_HIT_ACTIVE_ROWS
}

/// Advances a `MemoAdaptive` table's cache epoch, skipping `u32::MAX` so
/// packed native tokens can never collide with sentinel rows.
#[inline(always)]
pub(crate) fn next_adaptive_epoch(epoch: u32) -> u32 {
  let next = epoch.wrapping_add(1);
  if next == u32::MAX { 0 } else { next }
}

/// Exclusive upper bound (`2^56`) for checked 7-byte field scalars.
const U56_LIMIT: u64 = 1u64 << 56;

/// Canonical BLAKE3 IV words as 32 little-endian bytes (`Blake3::iv()`).
const BLAKE3_IV_BYTES: [u8; 32] = [
  103, 230, 9, 106, // 0x6A09E667
  133, 174, 103, 187, // 0xBB67AE85
  114, 243, 110, 60, // 0x3C6EF372
  58, 245, 79, 165, // 0xA54FF53A
  127, 82, 14, 81, // 0x510E527F
  140, 104, 5, 155, // 0x9B05688C
  171, 217, 131, 31, // 0x1F83D9AB
  25, 205, 224, 91, // 0x5BE0CD19
];

/// Official BLAKE3 message-word permutation (`Blake3::compress`).
const MSG_PERMUTATION: [usize; 16] =
  [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

/// Lightweight diagnostic counters collected during a demand execution.
#[derive(Clone, Debug, Default)]
pub struct DemandStats {
  pub intercept_hits: u64,
  pub intercept_fallbacks: u64,
  pub evicted_tables: usize,
  /// Populated only when `IX_DEMAND_PROFILE=1` is set in the environment.
  pub fn_steps: Vec<u64>,
  /// Populated only when `IX_DEMAND_PROFILE=1` is set in the environment.
  pub fn_calls: Vec<u64>,
}

/// Untrusted Pass-1 demand-extraction result returned by
/// [`PreparedHints::execute_demand`] and
/// [`PreparedHints::execute_demand_reserved`].
///
/// Deliberately distinct from [`Execution`](super::Execution) so it cannot be
/// fed to STARK trace population or proof generation.
#[derive(Clone, Debug)]
pub struct DemandExecution<B: FieldBackend = PrimeField> {
  pub output: Vec<B::Element>,
  pub queries: QueryMap<B>,
  pub memory: Memory<B::Element>,
  pub instructions: u64,
  pub stats: DemandStats,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum DemandIntercept {
  // BLAKE3
  Blake3Compress,
  Blake3CompressDirect,
  Blake3HashBlocks {
    stream_cons_tag: u64,
    stream_nil_tag: u64,
    layer_memory_type: usize,
    layer_push_tag: u64,
    layer_nil_tag: u64,
  },
  Blake3CompressLayer {
    layer_push_tag: u64,
    layer_nil_tag: u64,
  },
  Blake3VerifyBytesAgainst {
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
  Blake3BytesToAddr {
    stream_cons_tag: u64,
    stream_nil_tag: u64,
    addr_memory_type: usize,
  },
  BytesPrimHashLeaf33,
  BytesPrimHashNode65,
  BytesPrimHashProj38,
  BytesPrimHashProj39,
  BytesPrimHashProj,

  // Witness IO
  IxvmIoReadByteStream {
    stream_memory_type: usize,
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
  IxvmIoReadInfo {
    info_site: (usize, usize),
    stream_memory_type: usize,
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
  IxvmIoReadInfoWords {
    info_site: (usize, usize),
    stream_memory_type: usize,
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
  IxvmIoReadClaim {
    claim_site: (usize, usize),
    stream_memory_type: usize,
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
  IxvmIoReadTag {
    tag_site: (usize, usize),
    key_len: usize,
  },
  IxvmIoReadTagWords {
    tag_site: (usize, usize),
  },
  IxvmIoAddressToStream {
    stream_memory_type: usize,
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
  IxvmIoStreamToAddr32 {
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },

  // BytesPrim / Bytes
  BytesPrimByteCrumbs4,
  BytesPrimDigestWordsEq,
  BytesPrimWordToU8s,
  BytesPrimCons4U8 {
    stream_memory_type: usize,
    stream_cons_tag: u64,
  },
  BytesPrimAddrEq {
    start_byte: usize,
  },
  BytesPrimDigestToAddr {
    addr_memory_type: usize,
  },
  BytesPrimAddrToDigest,
  BytesPrimPrependDigest {
    stream_memory_type: usize,
    stream_cons_tag: u64,
  },
  BytesPrimDigestToStream {
    stream_memory_type: usize,
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
  BytesPrimAddrToStream {
    stream_memory_type: usize,
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
  BytesPrimTake7 {
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
  BytesPrimBytesEq8 {
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
  BytesPrimU64ToLe,
  BytesPrimU64FromLe,
  BytesPrimU64ToStream {
    stream_memory_type: usize,
    stream_cons_tag: u64,
  },
  BytesPrimU64FromStream {
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },

  // IxCodec
  IxCodecReadU64Le {
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
  IxCodecReadTagU64Add {
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
  IxCodecReadTagWide {
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
  IxCodecReadTagTail {
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
  IxCodecReadTag0 {
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
  IxCodecReadTag2 {
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
  IxCodecReadTag4 {
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
  IxCodecReadAddr32 {
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
  IxCodecReadBytesSlice {
    stream_memory_type: usize,
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
  IxCodecSkipBytesN {
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
  IxCodecWriteU32Le {
    stream_memory_type: usize,
    stream_cons_tag: u64,
  },
  IxCodecWriteTag0 {
    stream_memory_type: usize,
    stream_cons_tag: u64,
  },
  IxCodecWriteTag4 {
    stream_memory_type: usize,
    stream_cons_tag: u64,
  },
  IxCodecSplit568To3232,

  // ContainerPrim leaf helpers
  ContainerPrimNibbleBits,
  ContainerPrimSplitU16,
  ContainerPrimAddrHead2,

  // UInt32 / UInt64
  UInt32LessThanFields,
  UInt64IsZero,
  UInt64Eq,
  UInt64Add,
  UInt64SubWithBorrow,
  UInt64WrappingSucc,
  UInt64SaturatingPred,
  UInt64Mul,
  UInt64And,
  UInt64Or,
  UInt64Xor,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum CallPolicy {
  Intercept(DemandIntercept),
  NoMemo,
  MemoRetained,
  MemoKeep,
  MemoAdaptive,
}

/// Precomputed per-program demand-execution plan (build once per
/// [`CheckedProgram`] and reuse across every shard).
#[derive(Clone, Debug)]
pub struct DemandPlan {
  pub(crate) policies: Vec<CallPolicy>,
  io_read_hint_sites: Vec<(usize, usize)>,
}

struct StreamLayout {
  cons_tag: u64,
  nil_tag: u64,
  memory_type: Option<usize>,
}

struct LayerLayout {
  push_tag: u64,
  nil_tag: u64,
  memory_type: usize,
}

#[derive(Clone, Copy)]
struct IoHintSites {
  info: Option<(usize, usize)>,
  claim: Option<(usize, usize)>,
  tag32: Option<(usize, usize)>,
  tag64: Option<(usize, usize)>,
}

#[derive(Clone, Copy)]
struct FieldCaps {
  u8_ok: bool,
  u16_ok: bool,
  u32_ok: bool,
  u56_ok: bool,
}

fn find_memory_type<B: FieldBackend>(
  program: &CheckedProgram<B>,
  target: &Type,
) -> Option<usize> {
  program.memory_types.iter().position(|(ty, _)| ty == target)
}

fn stream_enum_layout<B: FieldBackend>(
  program: &CheckedProgram<B>,
  ty: &Type,
) -> Option<StreamLayout> {
  let Type::Ptr { target } = ty else { return None };
  let Type::Enum { name } = target.as_ref() else { return None };
  let decl = program.program.enums.iter().find(|e| e.name == *name)?;
  if decl.constructors.len() != 2 {
    return None;
  }
  let cons_idx = decl.constructors.iter().position(|c| c.name == "Cons")?;
  let nil_idx = decl.constructors.iter().position(|c| c.name == "Nil")?;
  if !decl.constructors[nil_idx].fields.is_empty() {
    return None;
  }
  let cons_fields = &decl.constructors[cons_idx].fields;
  if cons_fields.len() != 2
    || cons_fields[0] != Type::Field
    || cons_fields[1] != *ty
  {
    return None;
  }
  let memory_type = find_memory_type(program, target.as_ref());
  if let Some(mt) = memory_type
    && program.memory_types[mt].1.width() != 3
  {
    return None;
  }
  Some(StreamLayout {
    cons_tag: cons_idx as u64,
    nil_tag: nil_idx as u64,
    memory_type,
  })
}

fn layer_enum_layout<B: FieldBackend>(
  program: &CheckedProgram<B>,
  ty: &Type,
) -> Option<LayerLayout> {
  let Type::Ptr { target } = ty else { return None };
  let Type::Enum { name } = target.as_ref() else { return None };
  let decl = program.program.enums.iter().find(|e| e.name == *name)?;
  if decl.constructors.len() != 2 {
    return None;
  }
  let push_idx = decl.constructors.iter().position(|c| c.name == "Push")?;
  let nil_idx = decl.constructors.iter().position(|c| c.name == "Nil")?;
  if !decl.constructors[nil_idx].fields.is_empty() {
    return None;
  }
  let push_fields = &decl.constructors[push_idx].fields;
  if push_fields.len() != 2 || push_fields[0] != *ty {
    return None;
  }
  let digest_width = push_fields[1]
    .layout(&program.program.enums, &mut Vec::new())
    .ok()?
    .width();
  if digest_width != 32 {
    return None;
  }
  let memory_type = find_memory_type(program, target.as_ref())?;
  if program.memory_types[memory_type].1.width() != 34 {
    return None;
  }
  Some(LayerLayout {
    push_tag: push_idx as u64,
    nil_tag: nil_idx as u64,
    memory_type,
  })
}

fn ptr_target_info<B: FieldBackend>(
  program: &CheckedProgram<B>,
  ty: &Type,
) -> Option<(usize, usize)> {
  let Type::Ptr { target } = ty else { return None };
  let mem_ty = find_memory_type(program, target.as_ref())?;
  Some((mem_ty, program.memory_types[mem_ty].1.width()))
}

#[allow(clippy::too_many_lines)]
fn detect_intercept<B: FieldBackend>(
  program: &CheckedProgram<B>,
  fn_id: usize,
  caps: FieldCaps,
  io_sites: IoHintSites,
) -> Option<DemandIntercept> {
  let func = &program.program.functions[fn_id];
  let in_w = program.inputs[fn_id].width();
  let out_w = program.outputs[fn_id].width();
  match func.name.as_str() {
    // --- BLAKE3 ---
    "Blake3::compress" if caps.u8_ok && in_w == 129 && out_w == 32 => {
      Some(DemandIntercept::Blake3Compress)
    },
    "Blake3::compress" if caps.u8_ok && in_w == 106 && out_w == 32 => {
      Some(DemandIntercept::Blake3CompressDirect)
    },
    "Blake3::hash_blocks"
      if caps.u8_ok
        && in_w == 5
        && out_w == 1
        && func.params.len() == 5
        && func.result == func.params[4] =>
    {
      let stream = stream_enum_layout(program, &func.params[0])?;
      let (_, cc_w) = ptr_target_info(program, &func.params[2])?;
      let (_, cv_w) = ptr_target_info(program, &func.params[3])?;
      if cc_w != 8 || cv_w != 32 {
        return None;
      }
      let layer = layer_enum_layout(program, &func.params[4])?;
      Some(DemandIntercept::Blake3HashBlocks {
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
        layer_memory_type: layer.memory_type,
        layer_push_tag: layer.push_tag,
        layer_nil_tag: layer.nil_tag,
      })
    },
    "Blake3::compress_layer"
      if caps.u8_ok && in_w == 1 && out_w == 32 && func.params.len() == 1 =>
    {
      let layer = layer_enum_layout(program, &func.params[0])?;
      Some(DemandIntercept::Blake3CompressLayer {
        layer_push_tag: layer.push_tag,
        layer_nil_tag: layer.nil_tag,
      })
    },
    "Blake3::verify_bytes_against"
      if caps.u8_ok && in_w == 33 && out_w == 0 && func.params.len() == 2 =>
    {
      let stream = stream_enum_layout(program, &func.params[0])?;
      Some(DemandIntercept::Blake3VerifyBytesAgainst {
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "Blake3::bytes_to_addr"
      if caps.u8_ok && in_w == 1 && out_w == 1 && func.params.len() == 1 =>
    {
      let stream = stream_enum_layout(program, &func.params[0])?;
      let (addr_memory_type, addr_w) = ptr_target_info(program, &func.result)?;
      if addr_w != 32 {
        return None;
      }
      Some(DemandIntercept::Blake3BytesToAddr {
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
        addr_memory_type,
      })
    },
    "BytesPrim::blake3_hash_leaf33"
      if caps.u32_ok && in_w == 8 && out_w == 8 =>
    {
      Some(DemandIntercept::BytesPrimHashLeaf33)
    },
    "BytesPrim::blake3_hash_node65"
      if caps.u32_ok && in_w == 16 && out_w == 8 =>
    {
      Some(DemandIntercept::BytesPrimHashNode65)
    },
    "BytesPrim::blake3_hash_proj38"
      if caps.u32_ok && in_w == 10 && out_w == 8 =>
    {
      Some(DemandIntercept::BytesPrimHashProj38)
    },
    "BytesPrim::blake3_hash_proj39"
      if caps.u32_ok && in_w == 11 && out_w == 8 =>
    {
      Some(DemandIntercept::BytesPrimHashProj39)
    },
    "BytesPrim::blake3_hash_proj"
      if caps.u32_ok && in_w == 12 && out_w == 8 =>
    {
      Some(DemandIntercept::BytesPrimHashProj)
    },

    // --- Witness IO ---
    "IxVMIO::read_byte_stream"
      if caps.u32_ok && in_w == 3 && out_w == 1 && func.params.len() == 3 =>
    {
      let stream = stream_enum_layout(program, &func.result)?;
      let stream_memory_type = stream.memory_type?;
      Some(DemandIntercept::IxvmIoReadByteStream {
        stream_memory_type,
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "IxVMIO::read_info" if caps.u32_ok && in_w == 33 && out_w == 1 => {
      let info_site = io_sites.info?;
      let stream = stream_enum_layout(program, &func.result)?;
      let stream_memory_type = stream.memory_type?;
      Some(DemandIntercept::IxvmIoReadInfo {
        info_site,
        stream_memory_type,
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "IxVMIO::read_info_words" if caps.u32_ok && in_w == 9 && out_w == 1 => {
      let info_site = io_sites.info?;
      let stream = stream_enum_layout(program, &func.result)?;
      let stream_memory_type = stream.memory_type?;
      Some(DemandIntercept::IxvmIoReadInfoWords {
        info_site,
        stream_memory_type,
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "IxVMIO::read_claim" if caps.u32_ok && in_w == 8 && out_w == 1 => {
      let claim_site = io_sites.claim?;
      let stream = stream_enum_layout(program, &func.result)?;
      let stream_memory_type = stream.memory_type?;
      Some(DemandIntercept::IxvmIoReadClaim {
        claim_site,
        stream_memory_type,
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "IxVMIO::read_tag" | "IxVMIO::read_tag32"
      if caps.u56_ok && in_w == 33 && out_w == 1 =>
    {
      let tag_site = io_sites.tag32?;
      Some(DemandIntercept::IxvmIoReadTag { tag_site, key_len: 33 })
    },
    "IxVMIO::read_tag64" if caps.u56_ok && in_w == 65 && out_w == 1 => {
      let tag_site = io_sites.tag64?;
      Some(DemandIntercept::IxvmIoReadTag { tag_site, key_len: 65 })
    },
    "IxVMIO::read_tag_words" if caps.u56_ok && in_w == 9 && out_w == 1 => {
      let tag_site = io_sites.tag32?;
      Some(DemandIntercept::IxvmIoReadTagWords { tag_site })
    },
    "IxVMIO::address_to_stream" if caps.u8_ok && in_w == 32 && out_w == 1 => {
      let stream = stream_enum_layout(program, &func.result)?;
      let stream_memory_type = stream.memory_type?;
      Some(DemandIntercept::IxvmIoAddressToStream {
        stream_memory_type,
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "IxVMIO::stream_to_addr32"
      if caps.u8_ok && in_w == 1 && out_w == 32 && func.params.len() == 1 =>
    {
      let stream = stream_enum_layout(program, &func.params[0])?;
      Some(DemandIntercept::IxvmIoStreamToAddr32 {
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },

    // --- BytesPrim / Bytes ---
    "BytesPrim::byte_crumbs4" if caps.u8_ok && in_w == 1 && out_w == 4 => {
      Some(DemandIntercept::BytesPrimByteCrumbs4)
    },
    "BytesPrim::digest_words_eq" if in_w == 16 && out_w == 1 => {
      Some(DemandIntercept::BytesPrimDigestWordsEq)
    },
    "BytesPrim::word_to_u8s" | "ContainerPrim::word32_to_bytes4"
      if caps.u32_ok && in_w == 1 && out_w == 4 =>
    {
      Some(DemandIntercept::BytesPrimWordToU8s)
    },
    "BytesPrim::cons4_u8" if caps.u8_ok && in_w == 5 && out_w == 1 => {
      let stream = stream_enum_layout(program, &func.result)?;
      let stream_memory_type = stream.memory_type?;
      Some(DemandIntercept::BytesPrimCons4U8 {
        stream_memory_type,
        stream_cons_tag: stream.cons_tag,
      })
    },
    "BytesPrim::addr_eq" | "Bytes::address_eq"
      if caps.u56_ok && in_w == 2 && out_w == 1 && func.params.len() == 2 =>
    {
      let (_, w0) = ptr_target_info(program, &func.params[0])?;
      let (_, w1) = ptr_target_info(program, &func.params[1])?;
      if w0 != 32 || w1 != 32 {
        return None;
      }
      Some(DemandIntercept::BytesPrimAddrEq { start_byte: 0 })
    },
    "BytesPrim::addr_eq_tail" | "Bytes::address_eq_tail"
      if caps.u56_ok && in_w == 2 && out_w == 1 && func.params.len() == 2 =>
    {
      let (_, w0) = ptr_target_info(program, &func.params[0])?;
      let (_, w1) = ptr_target_info(program, &func.params[1])?;
      if w0 != 32 || w1 != 32 {
        return None;
      }
      Some(DemandIntercept::BytesPrimAddrEq { start_byte: 1 })
    },
    "BytesPrim::digest_to_addr" | "ContainerPrim::addr_of_words8"
      if caps.u32_ok && in_w == 8 && out_w == 1 =>
    {
      let (addr_memory_type, addr_w) = ptr_target_info(program, &func.result)?;
      if addr_w != 32 {
        return None;
      }
      Some(DemandIntercept::BytesPrimDigestToAddr { addr_memory_type })
    },
    "BytesPrim::addr_to_digest"
      if caps.u32_ok && in_w == 1 && out_w == 8 && func.params.len() == 1 =>
    {
      let (_, addr_w) = ptr_target_info(program, &func.params[0])?;
      if addr_w != 32 {
        return None;
      }
      Some(DemandIntercept::BytesPrimAddrToDigest)
    },
    "BytesPrim::prepend_digest" if caps.u32_ok && in_w == 9 && out_w == 1 => {
      let stream = stream_enum_layout(program, &func.result)?;
      let stream_memory_type = stream.memory_type?;
      Some(DemandIntercept::BytesPrimPrependDigest {
        stream_memory_type,
        stream_cons_tag: stream.cons_tag,
      })
    },
    "BytesPrim::digest_to_stream" if caps.u32_ok && in_w == 8 && out_w == 1 => {
      let stream = stream_enum_layout(program, &func.result)?;
      let stream_memory_type = stream.memory_type?;
      Some(DemandIntercept::BytesPrimDigestToStream {
        stream_memory_type,
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "BytesPrim::addr_to_stream"
      if caps.u8_ok && in_w == 1 && out_w == 1 && func.params.len() == 1 =>
    {
      let (_, addr_w) = ptr_target_info(program, &func.params[0])?;
      if addr_w != 32 {
        return None;
      }
      let stream = stream_enum_layout(program, &func.result)?;
      let stream_memory_type = stream.memory_type?;
      Some(DemandIntercept::BytesPrimAddrToStream {
        stream_memory_type,
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "BytesPrim::take7"
      if caps.u56_ok && in_w == 1 && out_w == 3 && func.params.len() == 1 =>
    {
      let stream = stream_enum_layout(program, &func.params[0])?;
      Some(DemandIntercept::BytesPrimTake7 {
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "BytesPrim::bytes_eq_8"
      if caps.u56_ok && in_w == 2 && out_w == 1 && func.params.len() == 2 =>
    {
      let stream = stream_enum_layout(program, &func.params[0])?;
      if func.params[0] != func.params[1] {
        return None;
      }
      Some(DemandIntercept::BytesPrimBytesEq8 {
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "BytesPrim::u64_to_le" | "UInt64::from_field"
      if caps.u56_ok && in_w == 1 && out_w == 8 =>
    {
      Some(DemandIntercept::BytesPrimU64ToLe)
    },
    "BytesPrim::u64_from_le" | "UInt64::to_field"
      if caps.u56_ok && in_w == 8 && out_w == 1 =>
    {
      Some(DemandIntercept::BytesPrimU64FromLe)
    },
    "BytesPrim::u64_to_stream" if caps.u56_ok && in_w == 2 && out_w == 1 => {
      let stream = stream_enum_layout(program, &func.result)?;
      let stream_memory_type = stream.memory_type?;
      Some(DemandIntercept::BytesPrimU64ToStream {
        stream_memory_type,
        stream_cons_tag: stream.cons_tag,
      })
    },
    "BytesPrim::u64_from_stream"
      if caps.u56_ok && in_w == 1 && out_w == 3 && func.params.len() == 1 =>
    {
      let stream = stream_enum_layout(program, &func.params[0])?;
      Some(DemandIntercept::BytesPrimU64FromStream {
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },

    // --- IxCodec ---
    "IxCodec::read_u64_le"
      if caps.u56_ok && in_w == 2 && out_w == 4 && func.params.len() == 2 =>
    {
      let stream = stream_enum_layout(program, &func.params[1])?;
      Some(DemandIntercept::IxCodecReadU64Le {
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "IxCodec::read_tag_u64_add"
      if caps.u56_ok && in_w == 2 && out_w == 4 && func.params.len() == 2 =>
    {
      let stream = stream_enum_layout(program, &func.params[1])?;
      Some(DemandIntercept::IxCodecReadTagU64Add {
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "IxCodec::read_tag_wide"
      if caps.u56_ok && in_w == 3 && out_w == 4 && func.params.len() == 3 =>
    {
      let stream = stream_enum_layout(program, &func.params[2])?;
      Some(DemandIntercept::IxCodecReadTagWide {
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "IxCodec::read_tag_tail"
      if caps.u56_ok && in_w == 3 && out_w == 4 && func.params.len() == 3 =>
    {
      let stream = stream_enum_layout(program, &func.params[2])?;
      Some(DemandIntercept::IxCodecReadTagTail {
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "IxCodec::read_tag0"
      if caps.u56_ok && in_w == 1 && out_w == 4 && func.params.len() == 1 =>
    {
      let stream = stream_enum_layout(program, &func.params[0])?;
      Some(DemandIntercept::IxCodecReadTag0 {
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "IxCodec::read_tag2"
      if caps.u56_ok && in_w == 1 && out_w == 5 && func.params.len() == 1 =>
    {
      let stream = stream_enum_layout(program, &func.params[0])?;
      Some(DemandIntercept::IxCodecReadTag2 {
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "IxCodec::read_tag4"
      if caps.u56_ok && in_w == 1 && out_w == 5 && func.params.len() == 1 =>
    {
      let stream = stream_enum_layout(program, &func.params[0])?;
      Some(DemandIntercept::IxCodecReadTag4 {
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "IxCodec::read_addr32"
      if caps.u32_ok && in_w == 1 && out_w == 10 && func.params.len() == 1 =>
    {
      let stream = stream_enum_layout(program, &func.params[0])?;
      Some(DemandIntercept::IxCodecReadAddr32 {
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "IxCodec::read_bytes_slice"
      if caps.u8_ok && in_w == 2 && out_w == 3 && func.params.len() == 2 =>
    {
      let stream = stream_enum_layout(program, &func.params[1])?;
      let stream_memory_type = stream.memory_type?;
      Some(DemandIntercept::IxCodecReadBytesSlice {
        stream_memory_type,
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "IxCodec::skip_bytes_n"
      if caps.u8_ok && in_w == 2 && out_w == 2 && func.params.len() == 2 =>
    {
      let stream = stream_enum_layout(program, &func.params[1])?;
      Some(DemandIntercept::IxCodecSkipBytesN {
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "IxCodec::write_u32_le" if caps.u32_ok && in_w == 2 && out_w == 1 => {
      let stream = stream_enum_layout(program, &func.result)?;
      let stream_memory_type = stream.memory_type?;
      Some(DemandIntercept::IxCodecWriteU32Le {
        stream_memory_type,
        stream_cons_tag: stream.cons_tag,
      })
    },
    "IxCodec::write_tag0" if caps.u56_ok && in_w == 2 && out_w == 1 => {
      let stream = stream_enum_layout(program, &func.result)?;
      let stream_memory_type = stream.memory_type?;
      Some(DemandIntercept::IxCodecWriteTag0 {
        stream_memory_type,
        stream_cons_tag: stream.cons_tag,
      })
    },
    "IxCodec::write_tag4" if caps.u56_ok && in_w == 3 && out_w == 1 => {
      let stream = stream_enum_layout(program, &func.result)?;
      let stream_memory_type = stream.memory_type?;
      Some(DemandIntercept::IxCodecWriteTag4 {
        stream_memory_type,
        stream_cons_tag: stream.cons_tag,
      })
    },
    "IxCodec::split_56_8_to_32_32"
      if caps.u56_ok && in_w == 2 && out_w == 2 =>
    {
      Some(DemandIntercept::IxCodecSplit568To3232)
    },

    // --- ContainerPrim leaf helpers ---
    "ContainerPrim::nibble_bits" if caps.u8_ok && in_w == 3 && out_w == 4 => {
      Some(DemandIntercept::ContainerPrimNibbleBits)
    },
    "ContainerPrim::split_u16" if caps.u16_ok && in_w == 1 && out_w == 2 => {
      Some(DemandIntercept::ContainerPrimSplitU16)
    },
    "ContainerPrim::addr_head2"
      if caps.u8_ok && in_w == 1 && out_w == 2 && func.params.len() == 1 =>
    {
      let (_, addr_w) = ptr_target_info(program, &func.params[0])?;
      if addr_w != 32 {
        return None;
      }
      Some(DemandIntercept::ContainerPrimAddrHead2)
    },

    // --- UInt32 / UInt64 ---
    "UInt32::less_than_fields" if caps.u32_ok && in_w == 2 && out_w == 1 => {
      Some(DemandIntercept::UInt32LessThanFields)
    },
    "UInt64::is_zero" if in_w == 8 && out_w == 1 => {
      Some(DemandIntercept::UInt64IsZero)
    },
    "UInt64::eq" if in_w == 16 && out_w == 1 => Some(DemandIntercept::UInt64Eq),
    "UInt64::add" if caps.u8_ok && in_w == 16 && out_w == 9 => {
      Some(DemandIntercept::UInt64Add)
    },
    "UInt64::sub_with_borrow" if caps.u8_ok && in_w == 16 && out_w == 9 => {
      Some(DemandIntercept::UInt64SubWithBorrow)
    },
    "UInt64::wrapping_succ" if caps.u8_ok && in_w == 8 && out_w == 8 => {
      Some(DemandIntercept::UInt64WrappingSucc)
    },
    "UInt64::saturating_pred" if caps.u8_ok && in_w == 8 && out_w == 8 => {
      Some(DemandIntercept::UInt64SaturatingPred)
    },
    "UInt64::mul" if caps.u8_ok && in_w == 16 && out_w == 16 => {
      Some(DemandIntercept::UInt64Mul)
    },
    "UInt64::and" if caps.u8_ok && in_w == 16 && out_w == 8 => {
      Some(DemandIntercept::UInt64And)
    },
    "UInt64::or" if caps.u8_ok && in_w == 16 && out_w == 8 => {
      Some(DemandIntercept::UInt64Or)
    },
    "UInt64::xor" if caps.u8_ok && in_w == 16 && out_w == 8 => {
      Some(DemandIntercept::UInt64Xor)
    },
    _ => None,
  }
}

/// Non-intercepted streaming-unique helpers whose inputs almost never repeat;
/// excluding them statically avoids filling and evicting 2048-row tables.
/// Small-domain or reusable functions stay memoized (with adaptive eviction for
/// non-reaching low-hit tables).
fn is_streaming_no_memo_name(name: &str) -> bool {
  matches!(
    name,
    "IxVMIO::read_chunks16"
      | "IxVMIO::read_chunks4"
      | "IxVMIO::read_tail4"
      | "Blake3::take_block"
      | "Blake3::compress_chunks"
      | "Blake3::compress_block"
      | "Blake3::pad_block"
      | "Blake3::finish"
      | "Blake3::bytes_to_block"
      | "Blake3::next_layer"
  )
}

impl DemandPlan {
  /// Build a demand-execution plan for `program` that preserves exact
  /// memoization and query multiplicities for every function in
  /// `retain_functions` and exact memoization for every transitive caller that
  /// can reach them.
  pub fn prepare<B: FieldBackend>(
    program: &CheckedProgram<B>,
    retain_functions: &[usize],
  ) -> Self {
    let n = program.program.functions.len();
    let mut callers: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut io_read_hint_sites = Vec::new();
    let mut io_sites =
      IoHintSites { info: None, claim: None, tag32: None, tag64: None };
    for (caller_id, func) in program.program.functions.iter().enumerate() {
      for (pc, op) in func.code.iter().enumerate() {
        match op {
          Instruction::Call { function: callee, .. } if *callee < n => {
            callers[*callee].push(caller_id);
          },
          Instruction::Hint { channel, key, .. } => match channel.as_str() {
            "ixvm.io.read" => io_read_hint_sites.push((caller_id, pc)),
            "ixvm.io.info" if io_sites.info.is_none() => {
              io_sites.info = Some((caller_id, pc));
            },
            "ixvm.io.claim" if io_sites.claim.is_none() => {
              io_sites.claim = Some((caller_id, pc));
            },
            "ixvm.io.tag" if key.len() == 33 && io_sites.tag32.is_none() => {
              io_sites.tag32 = Some((caller_id, pc));
            },
            "ixvm.io.tag" if key.len() == 65 && io_sites.tag64.is_none() => {
              io_sites.tag64 = Some((caller_id, pc));
            },
            _ => {},
          },
          _ => {},
        }
      }
    }

    let mut is_retained = vec![false; n];
    let mut reaches_retained = vec![false; n];
    let mut queue = VecDeque::new();
    for &f in retain_functions {
      if f < n {
        is_retained[f] = true;
        if !reaches_retained[f] {
          reaches_retained[f] = true;
          queue.push_back(f);
        }
      }
    }
    while let Some(f) = queue.pop_front() {
      for &caller in &callers[f] {
        if !reaches_retained[caller] {
          reaches_retained[caller] = true;
          queue.push_back(caller);
        }
      }
    }

    let caps = FieldCaps {
      u8_ok: program.field.contains(B::Word::from(u64::from(u8::MAX))),
      u16_ok: program.field.contains(B::Word::from(u64::from(u16::MAX))),
      u32_ok: program.field.contains(B::Word::from(u64::from(u32::MAX))),
      u56_ok: program.field.contains(B::Word::from(U56_LIMIT - 1)),
    };

    let mut policies = Vec::with_capacity(n);
    for fn_id in 0..n {
      if is_retained[fn_id] {
        policies.push(CallPolicy::MemoRetained);
      } else if reaches_retained[fn_id] {
        policies.push(CallPolicy::MemoKeep);
      } else if let Some(ic) = detect_intercept(program, fn_id, caps, io_sites)
      {
        policies.push(CallPolicy::Intercept(ic));
      } else if is_streaming_no_memo_name(
        &program.program.functions[fn_id].name,
      ) {
        policies.push(CallPolicy::NoMemo);
      } else {
        policies.push(CallPolicy::MemoAdaptive);
      }
    }

    Self { policies, io_read_hint_sites }
  }

  /// Number of functions bound to native fast-path intercepts.
  pub fn intercept_count(&self) -> usize {
    self
      .policies
      .iter()
      .filter(|p| matches!(p, CallPolicy::Intercept(_)))
      .count()
  }

  /// Names of every function bound to a native fast-path intercept.
  pub fn intercept_names<'a, B: FieldBackend>(
    &self,
    program: &'a CheckedProgram<B>,
  ) -> Vec<&'a str> {
    self
      .policies
      .iter()
      .enumerate()
      .filter(|(_, p)| matches!(p, CallPolicy::Intercept(_)))
      .map(|(id, _)| program.program.functions[id].name.as_str())
      .collect()
  }

  /// Number of functions statically excluded from `QueryTable` storage
  /// (including native intercepts and streaming-unique helpers).
  pub fn static_no_memo_count(&self) -> usize {
    self
      .policies
      .iter()
      .filter(|p| matches!(p, CallPolicy::Intercept(_) | CallPolicy::NoMemo))
      .count()
  }

  /// Number of functions kept memoized because they are retained or can reach
  /// retained locator tables.
  pub fn retained_reach_count(&self) -> usize {
    self
      .policies
      .iter()
      .filter(|p| matches!(p, CallPolicy::MemoRetained | CallPolicy::MemoKeep))
      .count()
  }

  /// Mark `fn_id` as `NoMemo` so tail calls between `NoMemo` frames run in
  /// constant stack space via in-place frame reuse (TCO). Does not override
  /// `MemoRetained` or `MemoKeep` functions.
  pub fn mark_no_memo(&mut self, fn_id: usize) {
    if let Some(slot) = self.policies.get_mut(fn_id)
      && !matches!(slot, CallPolicy::MemoRetained | CallPolicy::MemoKeep)
    {
      *slot = CallPolicy::NoMemo;
    }
  }

  pub(crate) fn resolve_io_read_arenas<F>(
    &self,
    sites: &[Vec<Option<HintSite<F>>>],
  ) -> Option<Arc<dyn DeviceArenas>> {
    for &(fn_id, pc) in &self.io_read_hint_sites {
      if let Some(arenas) = sites
        .get(fn_id)
        .and_then(|s| s.get(pc))
        .and_then(Option::as_ref)
        .and_then(|site| site.arenas.as_ref())
      {
        return Some(Arc::clone(arenas));
      }
    }
    None
  }
}

#[inline(always)]
fn blake3_g(
  v: &mut [u32; 16],
  a: usize,
  b: usize,
  c: usize,
  d: usize,
  mx: u32,
  my: u32,
) {
  v[a] = v[a].wrapping_add(v[b]).wrapping_add(mx);
  v[d] = (v[d] ^ v[a]).rotate_right(16);
  v[c] = v[c].wrapping_add(v[d]);
  v[b] = (v[b] ^ v[c]).rotate_right(12);
  v[a] = v[a].wrapping_add(v[b]).wrapping_add(my);
  v[d] = (v[d] ^ v[a]).rotate_right(8);
  v[c] = v[c].wrapping_add(v[d]);
  v[b] = (v[b] ^ v[c]).rotate_right(7);
}

#[inline(always)]
fn blake3_round(v: &mut [u32; 16], m: &[u32; 16]) {
  blake3_g(v, 0, 4, 8, 12, m[0], m[1]);
  blake3_g(v, 1, 5, 9, 13, m[2], m[3]);
  blake3_g(v, 2, 6, 10, 14, m[4], m[5]);
  blake3_g(v, 3, 7, 11, 15, m[6], m[7]);
  blake3_g(v, 0, 5, 10, 15, m[8], m[9]);
  blake3_g(v, 1, 6, 11, 12, m[10], m[11]);
  blake3_g(v, 2, 7, 8, 13, m[12], m[13]);
  blake3_g(v, 3, 4, 9, 14, m[14], m[15]);
}

#[inline(always)]
fn blake3_permute(m: &[u32; 16]) -> [u32; 16] {
  std::array::from_fn(|i| m[MSG_PERMUTATION[i]])
}

fn blake3_compress_from_stage(
  stage: u64,
  mut v: [u32; 16],
  mut m: [u32; 16],
) -> [u32; 8] {
  let extra_pairs = 3 - stage;
  for _ in 0..extra_pairs {
    blake3_round(&mut v, &m);
    m = blake3_permute(&m);
    blake3_round(&mut v, &m);
    m = blake3_permute(&m);
  }
  blake3_round(&mut v, &m);
  std::array::from_fn(|i| v[i] ^ v[i + 8])
}

#[inline(always)]
fn elem_to_u8<B: FieldBackend>(field: B, v: B::Element) -> Option<u8> {
  u8::try_from(field.try_to_u64(v).ok()?).ok()
}

#[inline(always)]
fn elem_to_usize<B: FieldBackend>(field: B, v: B::Element) -> Option<usize> {
  usize::try_from(field.try_to_u64(v).ok()?).ok()
}

#[inline]
fn decode_u32_word<B: FieldBackend>(
  field: B,
  bytes: &[B::Element],
) -> Option<u32> {
  let b0 = elem_to_u8(field, bytes[0])?;
  let b1 = elem_to_u8(field, bytes[1])?;
  let b2 = elem_to_u8(field, bytes[2])?;
  let b3 = elem_to_u8(field, bytes[3])?;
  Some(u32::from_le_bytes([b0, b1, b2, b3]))
}

#[inline]
fn decode_u64_bytes<B: FieldBackend>(
  field: B,
  bytes: &[B::Element],
) -> Option<u64> {
  let mut buf = [0u8; 8];
  for (dst, &e) in buf.iter_mut().zip(bytes.iter().take(8)) {
    *dst = elem_to_u8(field, e)?;
  }
  Some(u64::from_le_bytes(buf))
}

#[inline]
fn encode_u64_bytes<B: FieldBackend>(
  field: B,
  val: u64,
  out: &mut [B::Element],
) {
  for (slot, b) in out.iter_mut().take(8).zip(val.to_le_bytes()) {
    *slot = field.from_u64(u64::from(b));
  }
}

#[inline]
fn decode_digest_words<B: FieldBackend>(
  field: B,
  words: &[B::Element],
  dst: &mut [u8; 32],
) -> Option<()> {
  for (i, &w) in words.iter().enumerate() {
    let u = u32::try_from(field.try_to_u64(w).ok()?).ok()?;
    dst[i * 4..i * 4 + 4].copy_from_slice(&u.to_le_bytes());
  }
  Some(())
}

#[inline]
fn encode_digest_words<B: FieldBackend>(
  field: B,
  digest: &[u8; 32],
  out: &mut [B::Element],
) {
  for (i, slot) in out.iter_mut().take(8).enumerate() {
    let w = u32::from_le_bytes([
      digest[i * 4],
      digest[i * 4 + 1],
      digest[i * 4 + 2],
      digest[i * 4 + 3],
    ]);
    *slot = field.from_u64(u64::from(w));
  }
}

pub(crate) struct DemandScratch<E> {
  stream_digest_cache: FxHashMap<u64, [u8; 32]>,
  stream_arena_spans: FxHashMap<u64, (usize, usize, usize)>,
  stream_ptr_cache: FxHashMap<(usize, usize, usize), u64>,
  stream_nil_ptr: Option<u64>,
  stream_bucket: Option<usize>,
  addr_bucket: Option<usize>,
  scratch_bytes: Vec<u8>,
  io_key_buf: [E; 33],
  pub(crate) intercept_out: [E; 32],
}

impl<E: Copy> DemandScratch<E> {
  pub(crate) fn new(
    zero: E,
    stream_bucket: Option<usize>,
    addr_bucket: Option<usize>,
  ) -> Self {
    Self {
      stream_digest_cache: FxHashMap::default(),
      stream_arena_spans: FxHashMap::default(),
      stream_ptr_cache: FxHashMap::default(),
      stream_nil_ptr: None,
      stream_bucket,
      addr_bucket,
      scratch_bytes: Vec::new(),
      io_key_buf: [zero; 33],
      intercept_out: [zero; 32],
    }
  }
}

pub(crate) enum InterceptOutcome {
  Handled(usize),
  Fallback,
}

#[inline(always)]
fn map_intern_err<B: FieldBackend>(
  program: &CheckedProgram<B>,
  caller_fn: usize,
  caller_pc: usize,
  err: &InternBumpError,
) -> ExecutionError {
  match err {
    InternBumpError::Storage(crate::budget::StorageError::Resource(e)) => {
      ExecutionError::from(*e)
    },
    InternBumpError::Storage(crate::budget::StorageError::Invalid(e)) => {
      site_error(program, caller_fn, caller_pc, *e)
    },
    InternBumpError::MultiplicityOverflow => ExecutionError {
      function: "<ROM>".into(),
      instruction: 0,
      resource: None,
      message: "ROM multiplicity overflow".into(),
    },
  }
}

#[inline(always)]
fn get_or_intern_nil<B: FieldBackend>(
  memory: &mut Memory<B::Element>,
  field: B,
  scratch: &mut DemandScratch<B::Element>,
  stream_memory_type: usize,
  stream_nil_tag: u64,
  program: &CheckedProgram<B>,
  caller_fn: usize,
  caller_pc: usize,
) -> Result<u64, ExecutionError> {
  if let Some(ptr) = scratch.stream_nil_ptr {
    return Ok(ptr);
  }
  let nil_cell = [field.from_u64(stream_nil_tag), field.zero(), field.zero()];
  let nil_canon = [stream_nil_tag, 0, 0];
  let ptr = memory
    .intern_demand_fixed(
      stream_memory_type,
      &nil_cell,
      &nil_canon,
      field.modulus(),
    )
    .map_err(|e| map_intern_err(program, caller_fn, caller_pc, &e))?;
  scratch.stream_nil_ptr = Some(ptr);
  Ok(ptr)
}

enum PopByte {
  Byte(u8, u64),
  Nil,
  Invalid,
}

#[inline(always)]
fn pop_stream_byte<B: FieldBackend>(
  memory: &Memory<B::Element>,
  stream_bucket: usize,
  field: B,
  ptr: u64,
  cons_tag: u64,
  nil_tag: u64,
) -> PopByte {
  let Ok(addr) = usize::try_from(ptr) else {
    return PopByte::Invalid;
  };
  let Some(words) = memory.bucket_words(stream_bucket, addr) else {
    return PopByte::Invalid;
  };
  let Ok(tag) = field.try_to_u64(words[0]) else {
    return PopByte::Invalid;
  };
  if tag == cons_tag {
    let Some(byte) = elem_to_u8(field, words[1]) else {
      return PopByte::Invalid;
    };
    let Ok(next) = field.try_to_u64(words[2]) else {
      return PopByte::Invalid;
    };
    PopByte::Byte(byte, next)
  } else if tag == nil_tag {
    if words[1] == field.zero() && words[2] == field.zero() {
      PopByte::Nil
    } else {
      PopByte::Invalid
    }
  } else {
    PopByte::Invalid
  }
}

#[inline]
fn pop_exact_bytes<const N: usize, B: FieldBackend>(
  memory: &Memory<B::Element>,
  stream_bucket: usize,
  field: B,
  mut ptr: u64,
  cons_tag: u64,
  nil_tag: u64,
) -> Result<Option<([u8; N], u64)>, ()> {
  let mut buf = [0u8; N];
  for slot in &mut buf {
    match pop_stream_byte(memory, stream_bucket, field, ptr, cons_tag, nil_tag)
    {
      PopByte::Byte(b, next) => {
        *slot = b;
        ptr = next;
      },
      PopByte::Nil => return Ok(None),
      PopByte::Invalid => return Err(()),
    }
  }
  Ok(Some((buf, ptr)))
}

#[inline]
fn decode_u64_le_stream<B: FieldBackend>(
  memory: &Memory<B::Element>,
  stream_bucket: usize,
  field: B,
  n: u64,
  ptr: u64,
  cons_tag: u64,
  nil_tag: u64,
) -> Result<Option<(u64, u64, u64)>, ()> {
  match n {
    2 => Ok(
      pop_exact_bytes::<2, _>(
        memory,
        stream_bucket,
        field,
        ptr,
        cons_tag,
        nil_tag,
      )?
      .map(|(b, rest)| (u64::from(u16::from_le_bytes(b)), 0, rest)),
    ),
    3 => Ok(
      pop_exact_bytes::<3, _>(
        memory,
        stream_bucket,
        field,
        ptr,
        cons_tag,
        nil_tag,
      )?
      .map(|(b, rest)| {
        let v =
          u64::from(b[0]) | (u64::from(b[1]) << 8) | (u64::from(b[2]) << 16);
        (v, 0, rest)
      }),
    ),
    4 => Ok(
      pop_exact_bytes::<4, _>(
        memory,
        stream_bucket,
        field,
        ptr,
        cons_tag,
        nil_tag,
      )?
      .map(|(b, rest)| (u64::from(u32::from_le_bytes(b)), 0, rest)),
    ),
    8 => Ok(
      pop_exact_bytes::<8, _>(
        memory,
        stream_bucket,
        field,
        ptr,
        cons_tag,
        nil_tag,
      )?
      .map(|(b, rest)| {
        let lo56 =
          u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], 0]);
        (lo56, u64::from(b[7]), rest)
      }),
    ),
    _ => Ok(None),
  }
}

#[inline]
fn tag_rungs(h: u64) -> (u64, u64, u64, u64, u64) {
  let r1 = 2 * h;
  let r2 = r1 + 256 * h;
  let r3 = r2 + 65_536;
  let r4 = r3 + 16_777_216;
  let r5 = r4 + 4_294_967_296;
  (r1, r2, r3, r4, r5)
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn decode_tag_u64_add_stream<B: FieldBackend>(
  memory: &Memory<B::Element>,
  stream_bucket: usize,
  field: B,
  h: u64,
  ptr: u64,
  cons_tag: u64,
  nil_tag: u64,
) -> Result<Option<(u64, u64, u64)>, ()> {
  let Some((b, rest)) = pop_exact_bytes::<8, _>(
    memory,
    stream_bucket,
    field,
    ptr,
    cons_tag,
    nil_tag,
  )?
  else {
    return Ok(None);
  };
  let (_, _, _, _, r5) = tag_rungs(h);
  let x = u64::from_le_bytes(b);
  let Some(total) = r5.checked_add(x) else {
    return Ok(None);
  };
  Ok(Some((total & (U56_LIMIT - 1), total >> 56, rest)))
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn decode_tag_wide_stream<B: FieldBackend>(
  memory: &Memory<B::Element>,
  stream_bucket: usize,
  field: B,
  c: u64,
  h: u64,
  ptr: u64,
  cons_tag: u64,
  nil_tag: u64,
) -> Result<Option<(u64, u64, u64)>, ()> {
  let (_, r2, r3, r4, _) = tag_rungs(h);
  match c {
    0 => Ok(
      decode_u64_le_stream(
        memory,
        stream_bucket,
        field,
        2,
        ptr,
        cons_tag,
        nil_tag,
      )?
      .map(|(lo, _, rest)| (r2 + lo, 0, rest)),
    ),
    1 => Ok(
      decode_u64_le_stream(
        memory,
        stream_bucket,
        field,
        3,
        ptr,
        cons_tag,
        nil_tag,
      )?
      .map(|(lo, _, rest)| (r3 + lo, 0, rest)),
    ),
    2 => Ok(
      decode_u64_le_stream(
        memory,
        stream_bucket,
        field,
        4,
        ptr,
        cons_tag,
        nil_tag,
      )?
      .map(|(lo, _, rest)| (r4 + lo, 0, rest)),
    ),
    3 => decode_tag_u64_add_stream(
      memory,
      stream_bucket,
      field,
      h,
      ptr,
      cons_tag,
      nil_tag,
    ),
    _ => Ok(None),
  }
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn decode_tag_tail_stream<B: FieldBackend>(
  memory: &Memory<B::Element>,
  stream_bucket: usize,
  field: B,
  q: u64,
  h: u64,
  ptr: u64,
  cons_tag: u64,
  nil_tag: u64,
) -> Result<Option<(u64, u64, u64)>, ()> {
  if q < h {
    match pop_stream_byte(memory, stream_bucket, field, ptr, cons_tag, nil_tag)
    {
      PopByte::Byte(lo, rest) => {
        Ok(Some((2 * h + 256 * q + u64::from(lo), 0, rest)))
      },
      PopByte::Nil => Ok(None),
      PopByte::Invalid => Err(()),
    }
  } else {
    decode_tag_wide_stream(
      memory,
      stream_bucket,
      field,
      q - h,
      h,
      ptr,
      cons_tag,
      nil_tag,
    )
  }
}

fn encode_tag_n(fshift: u8, h: u64, v: u64, out: &mut [u8; 9]) -> usize {
  let (r1, r2, r3, r4, r5) = tag_rungs(h);
  let h3 = u8::try_from(3 * h).expect("3*h fits in u8 for h <= 64");
  if v < r1 {
    out[0] = fshift + u8::try_from(v).unwrap();
    1
  } else if v < r2 {
    let d = v - r1;
    out[0] = fshift + u8::try_from(r1 + (d >> 8)).unwrap();
    out[1] = d.to_le_bytes()[0];
    2
  } else if v < r3 {
    let d = v - r2;
    let bs = d.to_le_bytes();
    out[0] = fshift + h3;
    out[1] = bs[0];
    out[2] = bs[1];
    3
  } else if v < r4 {
    let d = v - r3;
    let bs = d.to_le_bytes();
    out[0] = fshift + h3 + 1;
    out[1] = bs[0];
    out[2] = bs[1];
    out[3] = bs[2];
    4
  } else if v < r5 {
    let d = v - r4;
    let bs = d.to_le_bytes();
    out[0] = fshift + h3 + 2;
    out[1..5].copy_from_slice(&bs[0..4]);
    5
  } else {
    let d = v - r5;
    let bs = d.to_le_bytes();
    out[0] = fshift + h3 + 3;
    out[1..8].copy_from_slice(&bs[0..7]);
    out[8] = 0;
    9
  }
}

#[allow(clippy::too_many_arguments)]
fn read_byte_stream_impl<B: FieldBackend>(
  channel_elem: B::Element,
  idx_elem: B::Element,
  len_elem: B::Element,
  stream_memory_type: usize,
  stream_cons_tag: u64,
  stream_nil_tag: u64,
  memory: &mut Memory<B::Element>,
  field: B,
  arenas: Option<&[ArenaData<'_>]>,
  scratch: &mut DemandScratch<B::Element>,
  program: &CheckedProgram<B>,
  caller_fn: usize,
  caller_pc: usize,
) -> Result<InterceptOutcome, ExecutionError> {
  let Some(arenas) = arenas else {
    return Ok(InterceptOutcome::Fallback);
  };
  let (Some(channel), Some(idx), Some(len_u64)) = (
    elem_to_usize(field, channel_elem),
    elem_to_usize(field, idx_elem),
    field.try_to_u64(len_elem).ok(),
  ) else {
    return Ok(InterceptOutcome::Fallback);
  };
  if u32::try_from(len_u64).is_err() {
    return Ok(InterceptOutcome::Fallback);
  }
  let Ok(len) = usize::try_from(len_u64) else {
    return Ok(InterceptOutcome::Fallback);
  };
  let Some(end) = idx.checked_add(len) else {
    return Ok(InterceptOutcome::Fallback);
  };
  let nil_ptr = get_or_intern_nil(
    memory,
    field,
    scratch,
    stream_memory_type,
    stream_nil_tag,
    program,
    caller_fn,
    caller_pc,
  )?;
  if len == 0 {
    scratch.intercept_out[0] = field.from_u64(nil_ptr);
    return Ok(InterceptOutcome::Handled(1));
  }
  let Some(arena) = arenas.get(channel) else {
    return Ok(InterceptOutcome::Fallback);
  };
  let cons_tag_elem = field.from_u64(stream_cons_tag);
  let cur_ptr = match arena {
    ArenaData::Bytes(bytes) => {
      if let Some(&cached_ptr) =
        scratch.stream_ptr_cache.get(&(channel, idx, len))
      {
        cached_ptr
      } else {
        let Some(slice) = bytes.get(idx..end) else {
          return Ok(InterceptOutcome::Fallback);
        };
        let ptr = memory
          .alloc_demand_byte_stream(
            stream_memory_type,
            cons_tag_elem,
            slice,
            nil_ptr,
            |b| field.from_u64(u64::from(b)),
            |p| field.from_u64(p),
            field.modulus(),
          )
          .map_err(|e| map_intern_err(program, caller_fn, caller_pc, &e))?;
        scratch.stream_ptr_cache.insert((channel, idx, len), ptr);
        scratch.stream_arena_spans.insert(ptr, (channel, idx, len));
        ptr
      }
    },
    ArenaData::Words(words) => {
      let Some(slice) = words.get(idx..end) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if slice.iter().any(|&w| u8::try_from(w).is_err()) {
        return Ok(InterceptOutcome::Fallback);
      }
      let mut ptr = nil_ptr;
      for &w in slice.iter().rev() {
        let cell = [cons_tag_elem, field.from_u64(w), field.from_u64(ptr)];
        let canon = [stream_cons_tag, w, ptr];
        ptr = memory
          .intern_demand_fixed(
            stream_memory_type,
            &cell,
            &canon,
            field.modulus(),
          )
          .map_err(|e| map_intern_err(program, caller_fn, caller_pc, &e))?;
      }
      ptr
    },
  };
  scratch.intercept_out[0] = field.from_u64(cur_ptr);
  Ok(InterceptOutcome::Handled(1))
}

#[allow(clippy::too_many_arguments)]
fn stream_digest<B: FieldBackend>(
  memory: &Memory<B::Element>,
  field: B,
  stream_ptr: u64,
  stream_cons_tag: u64,
  stream_nil_tag: u64,
  arenas: Option<&[ArenaData<'_>]>,
  scratch: &mut DemandScratch<B::Element>,
) -> Option<[u8; 32]> {
  if let Some(&digest) = scratch.stream_digest_cache.get(&stream_ptr) {
    return Some(digest);
  }
  if let Some(&(channel, offset, len)) =
    scratch.stream_arena_spans.get(&stream_ptr)
    && let Some(arenas) = arenas
    && let Some(ArenaData::Bytes(bytes)) = arenas.get(channel)
    && let Some(end) = offset.checked_add(len)
    && let Some(slice) = bytes.get(offset..end)
  {
    let digest = *blake3::hash(slice).as_bytes();
    scratch.stream_digest_cache.insert(stream_ptr, digest);
    return Some(digest);
  }
  let stream_bucket = scratch.stream_bucket?;
  scratch.scratch_bytes.clear();
  let max_steps = memory.bucket_len(stream_bucket);
  let mut cur = stream_ptr;
  let mut steps = 0usize;
  loop {
    match pop_stream_byte(
      memory,
      stream_bucket,
      field,
      cur,
      stream_cons_tag,
      stream_nil_tag,
    ) {
      PopByte::Nil => break,
      PopByte::Byte(byte, next) => {
        if steps >= max_steps {
          return None;
        }
        scratch.scratch_bytes.push(byte);
        cur = next;
        steps += 1;
      },
      PopByte::Invalid => return None,
    }
  }
  let digest = *blake3::hash(&scratch.scratch_bytes).as_bytes();
  scratch.stream_digest_cache.insert(stream_ptr, digest);
  Some(digest)
}

#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
pub(crate) fn try_intercept<B: FieldBackend>(
  intercept: DemandIntercept,
  args: &[B::Element],
  memory: &mut Memory<B::Element>,
  field: B,
  hints: &[Vec<Option<HintSite<B::Element>>>],
  arenas: Option<&[ArenaData<'_>]>,
  scratch: &mut DemandScratch<B::Element>,
  program: &CheckedProgram<B>,
  caller_fn: usize,
  caller_pc: usize,
) -> Result<InterceptOutcome, ExecutionError> {
  match intercept {
    // --- BLAKE3 ---
    DemandIntercept::Blake3Compress => {
      let Ok(stage) = field.try_to_u64(args[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if stage > 3 {
        return Ok(InterceptOutcome::Fallback);
      }
      let mut v = [0u32; 16];
      let mut m = [0u32; 16];
      for i in 0..16 {
        let Some(w) = decode_u32_word(field, &args[1 + i * 4..1 + (i + 1) * 4])
        else {
          return Ok(InterceptOutcome::Fallback);
        };
        v[i] = w;
      }
      for i in 0..16 {
        let Some(w) =
          decode_u32_word(field, &args[65 + i * 4..65 + (i + 1) * 4])
        else {
          return Ok(InterceptOutcome::Fallback);
        };
        m[i] = w;
      }
      let out = blake3_compress_from_stage(stage, v, m);
      for (i, w) in out.into_iter().enumerate() {
        for (j, b) in w.to_le_bytes().into_iter().enumerate() {
          scratch.intercept_out[i * 4 + j] = field.from_u64(u64::from(b));
        }
      }
      Ok(InterceptOutcome::Handled(32))
    },
    DemandIntercept::Blake3CompressDirect => {
      let mut v = [0u32; 16];
      let mut m = [0u32; 16];
      for i in 0..8 {
        let Some(w) = decode_u32_word(field, &args[i * 4..(i + 1) * 4]) else {
          return Ok(InterceptOutcome::Fallback);
        };
        v[i] = w;
      }
      for i in 0..4 {
        v[8 + i] = u32::from_le_bytes([
          BLAKE3_IV_BYTES[i * 4],
          BLAKE3_IV_BYTES[i * 4 + 1],
          BLAKE3_IV_BYTES[i * 4 + 2],
          BLAKE3_IV_BYTES[i * 4 + 3],
        ]);
      }
      let (Some(counter_lo), Some(counter_hi), Some(block_len), Some(flags)) = (
        decode_u32_word(field, &args[96..100]),
        decode_u32_word(field, &args[100..104]),
        elem_to_u8(field, args[104]),
        elem_to_u8(field, args[105]),
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      v[12] = counter_lo;
      v[13] = counter_hi;
      v[14] = u32::from(block_len);
      v[15] = u32::from(flags);
      for i in 0..16 {
        let Some(w) =
          decode_u32_word(field, &args[32 + i * 4..32 + (i + 1) * 4])
        else {
          return Ok(InterceptOutcome::Fallback);
        };
        m[i] = w;
      }
      let out = blake3_compress_from_stage(0, v, m);
      for (i, w) in out.into_iter().enumerate() {
        for (j, b) in w.to_le_bytes().into_iter().enumerate() {
          scratch.intercept_out[i * 4 + j] = field.from_u64(u64::from(b));
        }
      }
      Ok(InterceptOutcome::Handled(32))
    },
    DemandIntercept::Blake3HashBlocks {
      stream_cons_tag,
      stream_nil_tag,
      layer_memory_type,
      layer_push_tag,
      layer_nil_tag,
    } => {
      if args[1] != field.zero() {
        return Ok(InterceptOutcome::Fallback);
      }
      let (Some(input_ptr), Some(cc_ptr), Some(cv_ptr), Some(layer_ptr)) = (
        field.try_to_u64(args[0]).ok(),
        elem_to_usize(field, args[2]),
        elem_to_usize(field, args[3]),
        elem_to_usize(field, args[4]),
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Some(cc_words) = memory.cell_words(8, cc_ptr) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if cc_words.iter().any(|&w| w != field.zero()) {
        return Ok(InterceptOutcome::Fallback);
      }
      let Some(cv_words) = memory.cell_words(32, cv_ptr) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if !cv_words
        .iter()
        .zip(BLAKE3_IV_BYTES)
        .all(|(&w, b)| w == field.from_u64(u64::from(b)))
      {
        return Ok(InterceptOutcome::Fallback);
      }
      let Some(layer_words) = memory.cell_words(34, layer_ptr) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if layer_words[0] != field.from_u64(layer_nil_tag)
        || layer_words[1..].iter().any(|&w| w != field.zero())
      {
        return Ok(InterceptOutcome::Fallback);
      }
      let Some(digest) = stream_digest(
        memory,
        field,
        input_ptr,
        stream_cons_tag,
        stream_nil_tag,
        arenas,
        scratch,
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let mut push_cell = [field.zero(); 34];
      push_cell[0] = field.from_u64(layer_push_tag);
      push_cell[1] = args[4];
      for (slot, b) in push_cell[2..34].iter_mut().zip(digest) {
        *slot = field.from_u64(u64::from(b));
      }
      let push_ptr = memory
        .intern_demand(layer_memory_type, &push_cell, field.modulus())
        .map_err(|e| map_intern_err(program, caller_fn, caller_pc, &e))?;
      scratch.intercept_out[0] = field.from_u64(push_ptr);
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::Blake3CompressLayer { layer_push_tag, layer_nil_tag } => {
      let Some(layer_addr) = elem_to_usize(field, args[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Some(layer_words) = memory.cell_words(34, layer_addr) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if layer_words[0] != field.from_u64(layer_push_tag) {
        return Ok(InterceptOutcome::Fallback);
      }
      let Some(rest_addr) = elem_to_usize(field, layer_words[1]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Some(rest_words) = memory.cell_words(34, rest_addr) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if rest_words[0] != field.from_u64(layer_nil_tag) {
        return Ok(InterceptOutcome::Fallback);
      }
      scratch.intercept_out.copy_from_slice(&layer_words[2..34]);
      Ok(InterceptOutcome::Handled(32))
    },
    DemandIntercept::Blake3VerifyBytesAgainst {
      stream_cons_tag,
      stream_nil_tag,
    } => {
      let Ok(input_ptr) = field.try_to_u64(args[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Some(digest) = stream_digest(
        memory,
        field,
        input_ptr,
        stream_cons_tag,
        stream_nil_tag,
        arenas,
        scratch,
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let matches = args[1..33]
        .iter()
        .zip(digest)
        .all(|(&w, b)| w == field.from_u64(u64::from(b)));
      if !matches {
        return Ok(InterceptOutcome::Fallback);
      }
      Ok(InterceptOutcome::Handled(0))
    },
    DemandIntercept::Blake3BytesToAddr {
      stream_cons_tag,
      stream_nil_tag,
      addr_memory_type,
    } => {
      let Ok(input_ptr) = field.try_to_u64(args[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Some(digest) = stream_digest(
        memory,
        field,
        input_ptr,
        stream_cons_tag,
        stream_nil_tag,
        arenas,
        scratch,
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let addr_cell: [B::Element; 32] =
        std::array::from_fn(|i| field.from_u64(u64::from(digest[i])));
      let addr_ptr = memory
        .intern_demand(addr_memory_type, &addr_cell, field.modulus())
        .map_err(|e| map_intern_err(program, caller_fn, caller_pc, &e))?;
      scratch.intercept_out[0] = field.from_u64(addr_ptr);
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::BytesPrimHashLeaf33 => {
      let mut buf = [0u8; 33];
      let mut d_bytes = [0u8; 32];
      if decode_digest_words(field, &args[..8], &mut d_bytes).is_none() {
        return Ok(InterceptOutcome::Fallback);
      }
      buf[0] = 0;
      buf[1..33].copy_from_slice(&d_bytes);
      let digest = blake3::hash(&buf);
      encode_digest_words(field, digest.as_bytes(), &mut scratch.intercept_out);
      Ok(InterceptOutcome::Handled(8))
    },
    DemandIntercept::BytesPrimHashNode65 => {
      let mut buf = [0u8; 65];
      let mut l_bytes = [0u8; 32];
      let mut r_bytes = [0u8; 32];
      if decode_digest_words(field, &args[..8], &mut l_bytes).is_none()
        || decode_digest_words(field, &args[8..16], &mut r_bytes).is_none()
      {
        return Ok(InterceptOutcome::Fallback);
      }
      buf[0] = 1;
      buf[1..33].copy_from_slice(&l_bytes);
      buf[33..65].copy_from_slice(&r_bytes);
      let digest = blake3::hash(&buf);
      encode_digest_words(field, digest.as_bytes(), &mut scratch.intercept_out);
      Ok(InterceptOutcome::Handled(8))
    },
    DemandIntercept::BytesPrimHashProj38 => {
      let (Some(tb), Some(ib)) =
        (elem_to_u8(field, args[0]), elem_to_u8(field, args[1]))
      else {
        return Ok(InterceptOutcome::Fallback);
      };
      let mut blk = [0u8; 32];
      if decode_digest_words(field, &args[2..10], &mut blk).is_none() {
        return Ok(InterceptOutcome::Fallback);
      }
      let mut buf = [0u8; 38];
      buf[0] = tb;
      buf[1] = ib;
      buf[2..34].copy_from_slice(&blk);
      let digest = blake3::hash(&buf);
      encode_digest_words(field, digest.as_bytes(), &mut scratch.intercept_out);
      Ok(InterceptOutcome::Handled(8))
    },
    DemandIntercept::BytesPrimHashProj39 => {
      let (Some(tb), Some(ib), Some(cb)) = (
        elem_to_u8(field, args[0]),
        elem_to_u8(field, args[1]),
        elem_to_u8(field, args[2]),
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let mut blk = [0u8; 32];
      if decode_digest_words(field, &args[3..11], &mut blk).is_none() {
        return Ok(InterceptOutcome::Fallback);
      }
      let mut buf = [0u8; 39];
      buf[0] = tb;
      buf[1] = ib;
      buf[2] = cb;
      buf[3..35].copy_from_slice(&blk);
      let digest = blake3::hash(&buf);
      encode_digest_words(field, digest.as_bytes(), &mut scratch.intercept_out);
      Ok(InterceptOutcome::Handled(8))
    },
    DemandIntercept::BytesPrimHashProj => {
      let (Some(tb), Some(ib), Some(has_cidx), Some(cb)) = (
        elem_to_u8(field, args[0]),
        elem_to_u8(field, args[1]),
        field.try_to_u64(args[2]).ok(),
        elem_to_u8(field, args[3]),
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if has_cidx > 1 {
        return Ok(InterceptOutcome::Fallback);
      }
      let mut blk = [0u8; 32];
      if decode_digest_words(field, &args[4..12], &mut blk).is_none() {
        return Ok(InterceptOutcome::Fallback);
      }
      let digest = if has_cidx == 0 {
        let mut buf = [0u8; 38];
        buf[0] = tb;
        buf[1] = ib;
        buf[2..34].copy_from_slice(&blk);
        blake3::hash(&buf)
      } else {
        let mut buf = [0u8; 39];
        buf[0] = tb;
        buf[1] = ib;
        buf[2] = cb;
        buf[3..35].copy_from_slice(&blk);
        blake3::hash(&buf)
      };
      encode_digest_words(field, digest.as_bytes(), &mut scratch.intercept_out);
      Ok(InterceptOutcome::Handled(8))
    },

    // --- Witness IO ---
    DemandIntercept::IxvmIoReadByteStream {
      stream_memory_type,
      stream_cons_tag,
      stream_nil_tag,
    } => read_byte_stream_impl(
      args[0],
      args[1],
      args[2],
      stream_memory_type,
      stream_cons_tag,
      stream_nil_tag,
      memory,
      field,
      arenas,
      scratch,
      program,
      caller_fn,
      caller_pc,
    ),
    DemandIntercept::IxvmIoReadInfo {
      info_site,
      stream_memory_type,
      stream_cons_tag,
      stream_nil_tag,
    } => {
      if arenas.is_none() {
        return Ok(InterceptOutcome::Fallback);
      }
      let Some(site) = hints
        .get(info_site.0)
        .and_then(|s| s.get(info_site.1))
        .and_then(Option::as_ref)
      else {
        return Ok(InterceptOutcome::Fallback);
      };
      let mut out = [field.zero(); 2];
      if site.evaluate(&args[..33], &mut out, field).is_err() {
        return Ok(InterceptOutcome::Fallback);
      }
      read_byte_stream_impl(
        args[0],
        out[0],
        out[1],
        stream_memory_type,
        stream_cons_tag,
        stream_nil_tag,
        memory,
        field,
        arenas,
        scratch,
        program,
        caller_fn,
        caller_pc,
      )
    },
    DemandIntercept::IxvmIoReadInfoWords {
      info_site,
      stream_memory_type,
      stream_cons_tag,
      stream_nil_tag,
    } => {
      if arenas.is_none() {
        return Ok(InterceptOutcome::Fallback);
      }
      let Some(site) = hints
        .get(info_site.0)
        .and_then(|s| s.get(info_site.1))
        .and_then(Option::as_ref)
      else {
        return Ok(InterceptOutcome::Fallback);
      };
      scratch.io_key_buf[0] = args[0];
      for i in 0..8 {
        let Ok(w) = field.try_to_u64(args[1 + i]) else {
          return Ok(InterceptOutcome::Fallback);
        };
        let bs = w.to_le_bytes();
        scratch.io_key_buf[1 + i * 4] = field.from_u64(u64::from(bs[0]));
        scratch.io_key_buf[2 + i * 4] = field.from_u64(u64::from(bs[1]));
        scratch.io_key_buf[3 + i * 4] = field.from_u64(u64::from(bs[2]));
        scratch.io_key_buf[4 + i * 4] = field.from_u64(u64::from(bs[3]));
      }
      let mut out = [field.zero(); 2];
      if site.evaluate(&scratch.io_key_buf, &mut out, field).is_err() {
        return Ok(InterceptOutcome::Fallback);
      }
      read_byte_stream_impl(
        args[0],
        out[0],
        out[1],
        stream_memory_type,
        stream_cons_tag,
        stream_nil_tag,
        memory,
        field,
        arenas,
        scratch,
        program,
        caller_fn,
        caller_pc,
      )
    },
    DemandIntercept::IxvmIoReadClaim {
      claim_site,
      stream_memory_type,
      stream_cons_tag,
      stream_nil_tag,
    } => {
      if arenas.is_none() {
        return Ok(InterceptOutcome::Fallback);
      }
      let Some(site) = hints
        .get(claim_site.0)
        .and_then(|s| s.get(claim_site.1))
        .and_then(Option::as_ref)
      else {
        return Ok(InterceptOutcome::Fallback);
      };
      let mut out = [field.zero(); 2];
      if site.evaluate(&args[..8], &mut out, field).is_err() {
        return Ok(InterceptOutcome::Fallback);
      }
      read_byte_stream_impl(
        field.zero(),
        out[0],
        out[1],
        stream_memory_type,
        stream_cons_tag,
        stream_nil_tag,
        memory,
        field,
        arenas,
        scratch,
        program,
        caller_fn,
        caller_pc,
      )
    },
    DemandIntercept::IxvmIoReadTag { tag_site, key_len } => {
      let Some(site) = hints
        .get(tag_site.0)
        .and_then(|s| s.get(tag_site.1))
        .and_then(Option::as_ref)
      else {
        return Ok(InterceptOutcome::Fallback);
      };
      let mut out = [field.zero(); 1];
      if site.evaluate(&args[..key_len], &mut out, field).is_err() {
        return Ok(InterceptOutcome::Fallback);
      }
      let Ok(tag) = field.try_to_u64(out[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if tag >= U56_LIMIT {
        return Ok(InterceptOutcome::Fallback);
      }
      scratch.intercept_out[0] = out[0];
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::IxvmIoReadTagWords { tag_site } => {
      let Some(site) = hints
        .get(tag_site.0)
        .and_then(|s| s.get(tag_site.1))
        .and_then(Option::as_ref)
      else {
        return Ok(InterceptOutcome::Fallback);
      };
      scratch.io_key_buf[0] = args[0];
      for i in 0..8 {
        let Ok(w) = field.try_to_u64(args[1 + i]) else {
          return Ok(InterceptOutcome::Fallback);
        };
        let bs = w.to_le_bytes();
        scratch.io_key_buf[1 + i * 4] = field.from_u64(u64::from(bs[0]));
        scratch.io_key_buf[2 + i * 4] = field.from_u64(u64::from(bs[1]));
        scratch.io_key_buf[3 + i * 4] = field.from_u64(u64::from(bs[2]));
        scratch.io_key_buf[4 + i * 4] = field.from_u64(u64::from(bs[3]));
      }
      let mut out = [field.zero(); 1];
      if site.evaluate(&scratch.io_key_buf, &mut out, field).is_err() {
        return Ok(InterceptOutcome::Fallback);
      }
      let Ok(tag) = field.try_to_u64(out[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if tag >= U56_LIMIT {
        return Ok(InterceptOutcome::Fallback);
      }
      scratch.intercept_out[0] = out[0];
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::IxvmIoAddressToStream {
      stream_memory_type,
      stream_cons_tag,
      stream_nil_tag,
    } => {
      let nil_ptr = get_or_intern_nil(
        memory,
        field,
        scratch,
        stream_memory_type,
        stream_nil_tag,
        program,
        caller_fn,
        caller_pc,
      )?;
      let ptr = memory
        .intern_demand_elem_stream(
          stream_memory_type,
          stream_cons_tag,
          field.from_u64(stream_cons_tag),
          &args[..32],
          nil_ptr,
          |e| field.try_to_u64(e).ok(),
          |p| field.from_u64(p),
          field.modulus(),
        )
        .map_err(|e| map_intern_err(program, caller_fn, caller_pc, &e))?;
      scratch.intercept_out[0] = field.from_u64(ptr);
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::IxvmIoStreamToAddr32 {
      stream_cons_tag,
      stream_nil_tag,
    } => {
      let Some(stream_bucket) = scratch.stream_bucket else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Ok(start_ptr) = field.try_to_u64(args[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Ok(Some((bytes, rest))) = pop_exact_bytes::<32, _>(
        memory,
        stream_bucket,
        field,
        start_ptr,
        stream_cons_tag,
        stream_nil_tag,
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if !matches!(
        pop_stream_byte(
          memory,
          stream_bucket,
          field,
          rest,
          stream_cons_tag,
          stream_nil_tag
        ),
        PopByte::Nil
      ) {
        return Ok(InterceptOutcome::Fallback);
      }
      for (slot, b) in scratch.intercept_out.iter_mut().zip(bytes) {
        *slot = field.from_u64(u64::from(b));
      }
      Ok(InterceptOutcome::Handled(32))
    },

    // --- BytesPrim / Bytes ---
    DemandIntercept::BytesPrimByteCrumbs4 => {
      let Some(b) = elem_to_u8(field, args[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let b = u64::from(b);
      scratch.intercept_out[0] = field.from_u64(b & 3);
      scratch.intercept_out[1] = field.from_u64((b >> 2) & 3);
      scratch.intercept_out[2] = field.from_u64((b >> 4) & 3);
      scratch.intercept_out[3] = field.from_u64((b >> 6) & 3);
      Ok(InterceptOutcome::Handled(4))
    },
    DemandIntercept::BytesPrimDigestWordsEq | DemandIntercept::UInt64Eq => {
      let eq = args[..8] == args[8..16];
      scratch.intercept_out[0] = field.from_u64(u64::from(eq));
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::BytesPrimWordToU8s => {
      let Ok(w_u64) = field.try_to_u64(args[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Ok(w) = u32::try_from(w_u64) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let bs = w.to_le_bytes();
      scratch.intercept_out[0] = field.from_u64(u64::from(bs[0]));
      scratch.intercept_out[1] = field.from_u64(u64::from(bs[1]));
      scratch.intercept_out[2] = field.from_u64(u64::from(bs[2]));
      scratch.intercept_out[3] = field.from_u64(u64::from(bs[3]));
      Ok(InterceptOutcome::Handled(4))
    },
    DemandIntercept::BytesPrimCons4U8 {
      stream_memory_type,
      stream_cons_tag,
    } => {
      let Ok(tail_ptr) = field.try_to_u64(args[4]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let ptr = memory
        .intern_demand_elem_stream(
          stream_memory_type,
          stream_cons_tag,
          field.from_u64(stream_cons_tag),
          &args[..4],
          tail_ptr,
          |e| field.try_to_u64(e).ok(),
          |p| field.from_u64(p),
          field.modulus(),
        )
        .map_err(|e| map_intern_err(program, caller_fn, caller_pc, &e))?;
      scratch.intercept_out[0] = field.from_u64(ptr);
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::BytesPrimAddrEq { start_byte } => {
      let Some(addr_bucket) = scratch.addr_bucket else {
        return Ok(InterceptOutcome::Fallback);
      };
      let (Some(a_idx), Some(b_idx)) =
        (elem_to_usize(field, args[0]), elem_to_usize(field, args[1]))
      else {
        return Ok(InterceptOutcome::Fallback);
      };
      let (Some(av), Some(bv)) = (
        memory.bucket_words(addr_bucket, a_idx),
        memory.bucket_words(addr_bucket, b_idx),
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if a_idx == b_idx {
        scratch.intercept_out[0] = field.one();
        return Ok(InterceptOutcome::Handled(1));
      }
      if av[start_byte..]
        .iter()
        .chain(&bv[start_byte..])
        .any(|&w| elem_to_u8(field, w).is_none())
      {
        return Ok(InterceptOutcome::Fallback);
      }
      let eq = av[start_byte..] == bv[start_byte..];
      scratch.intercept_out[0] = field.from_u64(u64::from(eq));
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::BytesPrimDigestToAddr { addr_memory_type } => {
      let mut bytes = [0u8; 32];
      if decode_digest_words(field, &args[..8], &mut bytes).is_none() {
        return Ok(InterceptOutcome::Fallback);
      }
      let addr_cell: [B::Element; 32] =
        std::array::from_fn(|i| field.from_u64(u64::from(bytes[i])));
      let ptr = memory
        .intern_demand(addr_memory_type, &addr_cell, field.modulus())
        .map_err(|e| map_intern_err(program, caller_fn, caller_pc, &e))?;
      scratch.intercept_out[0] = field.from_u64(ptr);
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::BytesPrimAddrToDigest => {
      let Some(addr_bucket) = scratch.addr_bucket else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Some(a_idx) = elem_to_usize(field, args[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Some(av) = memory.bucket_words(addr_bucket, a_idx) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let mut bytes = [0u8; 32];
      for (dst, &e) in bytes.iter_mut().zip(av) {
        let Some(b) = elem_to_u8(field, e) else {
          return Ok(InterceptOutcome::Fallback);
        };
        *dst = b;
      }
      encode_digest_words(field, &bytes, &mut scratch.intercept_out);
      Ok(InterceptOutcome::Handled(8))
    },
    DemandIntercept::BytesPrimPrependDigest {
      stream_memory_type,
      stream_cons_tag,
    } => {
      let mut bytes = [0u8; 32];
      if decode_digest_words(field, &args[..8], &mut bytes).is_none() {
        return Ok(InterceptOutcome::Fallback);
      }
      let Ok(tail_ptr) = field.try_to_u64(args[8]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let ptr = memory
        .intern_demand_byte_stream(
          stream_memory_type,
          stream_cons_tag,
          field.from_u64(stream_cons_tag),
          &bytes,
          tail_ptr,
          |b| field.from_u64(u64::from(b)),
          |p| field.from_u64(p),
          field.modulus(),
        )
        .map_err(|e| map_intern_err(program, caller_fn, caller_pc, &e))?;
      scratch.intercept_out[0] = field.from_u64(ptr);
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::BytesPrimDigestToStream {
      stream_memory_type,
      stream_cons_tag,
      stream_nil_tag,
    } => {
      let mut bytes = [0u8; 32];
      if decode_digest_words(field, &args[..8], &mut bytes).is_none() {
        return Ok(InterceptOutcome::Fallback);
      }
      let nil_ptr = get_or_intern_nil(
        memory,
        field,
        scratch,
        stream_memory_type,
        stream_nil_tag,
        program,
        caller_fn,
        caller_pc,
      )?;
      let ptr = memory
        .intern_demand_byte_stream(
          stream_memory_type,
          stream_cons_tag,
          field.from_u64(stream_cons_tag),
          &bytes,
          nil_ptr,
          |b| field.from_u64(u64::from(b)),
          |p| field.from_u64(p),
          field.modulus(),
        )
        .map_err(|e| map_intern_err(program, caller_fn, caller_pc, &e))?;
      scratch.intercept_out[0] = field.from_u64(ptr);
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::BytesPrimAddrToStream {
      stream_memory_type,
      stream_cons_tag,
      stream_nil_tag,
    } => {
      let Some(addr_bucket) = scratch.addr_bucket else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Some(a_idx) = elem_to_usize(field, args[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Some(av) = memory.bucket_words(addr_bucket, a_idx) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let mut elems = [field.zero(); 32];
      elems.copy_from_slice(av);
      let nil_ptr = get_or_intern_nil(
        memory,
        field,
        scratch,
        stream_memory_type,
        stream_nil_tag,
        program,
        caller_fn,
        caller_pc,
      )?;
      let ptr = memory
        .intern_demand_elem_stream(
          stream_memory_type,
          stream_cons_tag,
          field.from_u64(stream_cons_tag),
          &elems,
          nil_ptr,
          |e| field.try_to_u64(e).ok(),
          |p| field.from_u64(p),
          field.modulus(),
        )
        .map_err(|e| map_intern_err(program, caller_fn, caller_pc, &e))?;
      scratch.intercept_out[0] = field.from_u64(ptr);
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::BytesPrimTake7 { stream_cons_tag, stream_nil_tag } => {
      let Some(stream_bucket) = scratch.stream_bucket else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Ok(mut cur) = field.try_to_u64(args[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let mut count = 0u64;
      let mut packed = 0u64;
      for i in 0..7u32 {
        match pop_stream_byte(
          memory,
          stream_bucket,
          field,
          cur,
          stream_cons_tag,
          stream_nil_tag,
        ) {
          PopByte::Byte(b, next) => {
            packed |= u64::from(b) << (8 * i);
            count += 1;
            cur = next;
          },
          PopByte::Nil => break,
          PopByte::Invalid => return Ok(InterceptOutcome::Fallback),
        }
      }
      scratch.intercept_out[0] = field.from_u64(count);
      scratch.intercept_out[1] = field.from_u64(packed);
      scratch.intercept_out[2] = field.from_u64(cur);
      Ok(InterceptOutcome::Handled(3))
    },
    DemandIntercept::BytesPrimBytesEq8 { stream_cons_tag, stream_nil_tag } => {
      let Some(stream_bucket) = scratch.stream_bucket else {
        return Ok(InterceptOutcome::Fallback);
      };
      let (Ok(mut a), Ok(mut b)) =
        (field.try_to_u64(args[0]), field.try_to_u64(args[1]))
      else {
        return Ok(InterceptOutcome::Fallback);
      };
      let max_steps = memory.bucket_len(stream_bucket);
      let mut steps = 0usize;
      let eq = loop {
        match (
          pop_stream_byte(
            memory,
            stream_bucket,
            field,
            a,
            stream_cons_tag,
            stream_nil_tag,
          ),
          pop_stream_byte(
            memory,
            stream_bucket,
            field,
            b,
            stream_cons_tag,
            stream_nil_tag,
          ),
        ) {
          (PopByte::Nil, PopByte::Nil) => break true,
          (PopByte::Byte(ba, na), PopByte::Byte(bb, nb)) => {
            if ba != bb {
              break false;
            }
            if steps >= max_steps {
              return Ok(InterceptOutcome::Fallback);
            }
            a = na;
            b = nb;
            steps += 1;
          },
          (PopByte::Nil, PopByte::Byte(..))
          | (PopByte::Byte(..), PopByte::Nil) => break false,
          _ => return Ok(InterceptOutcome::Fallback),
        }
      };
      scratch.intercept_out[0] = field.from_u64(u64::from(eq));
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::BytesPrimU64ToLe => {
      let Ok(x) = field.try_to_u64(args[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if x >= U56_LIMIT {
        return Ok(InterceptOutcome::Fallback);
      }
      encode_u64_bytes(field, x, &mut scratch.intercept_out);
      Ok(InterceptOutcome::Handled(8))
    },
    DemandIntercept::BytesPrimU64FromLe => {
      let Some(val) = decode_u64_bytes(field, &args[..8]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if val >= U56_LIMIT {
        return Ok(InterceptOutcome::Fallback);
      }
      scratch.intercept_out[0] = field.from_u64(val);
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::BytesPrimU64ToStream {
      stream_memory_type,
      stream_cons_tag,
    } => {
      let (Ok(x), Ok(tail_ptr)) =
        (field.try_to_u64(args[0]), field.try_to_u64(args[1]))
      else {
        return Ok(InterceptOutcome::Fallback);
      };
      if x >= U56_LIMIT {
        return Ok(InterceptOutcome::Fallback);
      }
      let bs = x.to_le_bytes();
      let ptr = memory
        .intern_demand_byte_stream(
          stream_memory_type,
          stream_cons_tag,
          field.from_u64(stream_cons_tag),
          &bs,
          tail_ptr,
          |b| field.from_u64(u64::from(b)),
          |p| field.from_u64(p),
          field.modulus(),
        )
        .map_err(|e| map_intern_err(program, caller_fn, caller_pc, &e))?;
      scratch.intercept_out[0] = field.from_u64(ptr);
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::BytesPrimU64FromStream {
      stream_cons_tag,
      stream_nil_tag,
    } => {
      let Some(stream_bucket) = scratch.stream_bucket else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Ok(start_ptr) = field.try_to_u64(args[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Ok(popped) = pop_exact_bytes::<8, _>(
        memory,
        stream_bucket,
        field,
        start_ptr,
        stream_cons_tag,
        stream_nil_tag,
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if let Some((b, rest)) = popped
        && b[7] == 0
      {
        let val =
          u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], 0]);
        scratch.intercept_out[0] = field.one();
        scratch.intercept_out[1] = field.from_u64(val);
        scratch.intercept_out[2] = field.from_u64(rest);
      } else {
        scratch.intercept_out[0] = field.zero();
        scratch.intercept_out[1] = field.zero();
        scratch.intercept_out[2] = args[0];
      }
      Ok(InterceptOutcome::Handled(3))
    },

    // --- IxCodec ---
    DemandIntercept::IxCodecReadU64Le { stream_cons_tag, stream_nil_tag } => {
      let Some(stream_bucket) = scratch.stream_bucket else {
        return Ok(InterceptOutcome::Fallback);
      };
      let (Ok(n), Ok(s_ptr)) =
        (field.try_to_u64(args[0]), field.try_to_u64(args[1]))
      else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Ok(res) = decode_u64_le_stream(
        memory,
        stream_bucket,
        field,
        n,
        s_ptr,
        stream_cons_tag,
        stream_nil_tag,
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if let Some((lo56, hi8, rest)) = res {
        scratch.intercept_out[0] = field.one();
        scratch.intercept_out[1] = field.from_u64(lo56);
        scratch.intercept_out[2] = field.from_u64(hi8);
        scratch.intercept_out[3] = field.from_u64(rest);
      } else {
        scratch.intercept_out[0] = field.zero();
        scratch.intercept_out[1] = field.zero();
        scratch.intercept_out[2] = field.zero();
        scratch.intercept_out[3] = args[1];
      }
      Ok(InterceptOutcome::Handled(4))
    },
    DemandIntercept::IxCodecReadTagU64Add {
      stream_cons_tag,
      stream_nil_tag,
    } => {
      let Some(stream_bucket) = scratch.stream_bucket else {
        return Ok(InterceptOutcome::Fallback);
      };
      let (Ok(h), Ok(s_ptr)) =
        (field.try_to_u64(args[0]), field.try_to_u64(args[1]))
      else {
        return Ok(InterceptOutcome::Fallback);
      };
      if !matches!(h, 4 | 16 | 64) {
        return Ok(InterceptOutcome::Fallback);
      }
      let Ok(res) = decode_tag_u64_add_stream(
        memory,
        stream_bucket,
        field,
        h,
        s_ptr,
        stream_cons_tag,
        stream_nil_tag,
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if let Some((lo56, hi8, rest)) = res {
        scratch.intercept_out[0] = field.one();
        scratch.intercept_out[1] = field.from_u64(lo56);
        scratch.intercept_out[2] = field.from_u64(hi8);
        scratch.intercept_out[3] = field.from_u64(rest);
      } else {
        scratch.intercept_out[0] = field.zero();
        scratch.intercept_out[1] = field.zero();
        scratch.intercept_out[2] = field.zero();
        scratch.intercept_out[3] = args[1];
      }
      Ok(InterceptOutcome::Handled(4))
    },
    DemandIntercept::IxCodecReadTagWide { stream_cons_tag, stream_nil_tag } => {
      let Some(stream_bucket) = scratch.stream_bucket else {
        return Ok(InterceptOutcome::Fallback);
      };
      let (Ok(c), Ok(h), Ok(s_ptr)) = (
        field.try_to_u64(args[0]),
        field.try_to_u64(args[1]),
        field.try_to_u64(args[2]),
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if !matches!(h, 4 | 16 | 64) {
        return Ok(InterceptOutcome::Fallback);
      }
      let Ok(res) = decode_tag_wide_stream(
        memory,
        stream_bucket,
        field,
        c,
        h,
        s_ptr,
        stream_cons_tag,
        stream_nil_tag,
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if let Some((lo56, hi8, rest)) = res {
        scratch.intercept_out[0] = field.one();
        scratch.intercept_out[1] = field.from_u64(lo56);
        scratch.intercept_out[2] = field.from_u64(hi8);
        scratch.intercept_out[3] = field.from_u64(rest);
      } else {
        scratch.intercept_out[0] = field.zero();
        scratch.intercept_out[1] = field.zero();
        scratch.intercept_out[2] = field.zero();
        scratch.intercept_out[3] = args[2];
      }
      Ok(InterceptOutcome::Handled(4))
    },
    DemandIntercept::IxCodecReadTagTail { stream_cons_tag, stream_nil_tag } => {
      let Some(stream_bucket) = scratch.stream_bucket else {
        return Ok(InterceptOutcome::Fallback);
      };
      let (Ok(q), Ok(h), Ok(s_ptr)) = (
        field.try_to_u64(args[0]),
        field.try_to_u64(args[1]),
        field.try_to_u64(args[2]),
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if q >= 256 || !matches!(h, 4 | 16 | 64) {
        return Ok(InterceptOutcome::Fallback);
      }
      let Ok(res) = decode_tag_tail_stream(
        memory,
        stream_bucket,
        field,
        q,
        h,
        s_ptr,
        stream_cons_tag,
        stream_nil_tag,
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if let Some((lo56, hi8, rest)) = res {
        scratch.intercept_out[0] = field.one();
        scratch.intercept_out[1] = field.from_u64(lo56);
        scratch.intercept_out[2] = field.from_u64(hi8);
        scratch.intercept_out[3] = field.from_u64(rest);
      } else {
        scratch.intercept_out[0] = field.zero();
        scratch.intercept_out[1] = field.zero();
        scratch.intercept_out[2] = field.zero();
        scratch.intercept_out[3] = args[2];
      }
      Ok(InterceptOutcome::Handled(4))
    },
    DemandIntercept::IxCodecReadTag0 { stream_cons_tag, stream_nil_tag } => {
      let Some(stream_bucket) = scratch.stream_bucket else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Ok(s_ptr) = field.try_to_u64(args[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      match pop_stream_byte(
        memory,
        stream_bucket,
        field,
        s_ptr,
        stream_cons_tag,
        stream_nil_tag,
      ) {
        PopByte::Byte(b, rest) => {
          if b < 128 {
            scratch.intercept_out[0] = field.one();
            scratch.intercept_out[1] = field.from_u64(u64::from(b));
            scratch.intercept_out[2] = field.zero();
            scratch.intercept_out[3] = field.from_u64(rest);
            return Ok(InterceptOutcome::Handled(4));
          }
          let Ok(res) = decode_tag_tail_stream(
            memory,
            stream_bucket,
            field,
            u64::from(b - 128),
            64,
            rest,
            stream_cons_tag,
            stream_nil_tag,
          ) else {
            return Ok(InterceptOutcome::Fallback);
          };
          if let Some((lo56, hi8, final_rest)) = res {
            scratch.intercept_out[0] = field.one();
            scratch.intercept_out[1] = field.from_u64(lo56);
            scratch.intercept_out[2] = field.from_u64(hi8);
            scratch.intercept_out[3] = field.from_u64(final_rest);
          } else {
            scratch.intercept_out[0] = field.zero();
            scratch.intercept_out[1] = field.zero();
            scratch.intercept_out[2] = field.zero();
            scratch.intercept_out[3] = args[0];
          }
          Ok(InterceptOutcome::Handled(4))
        },
        PopByte::Nil => {
          scratch.intercept_out[0] = field.zero();
          scratch.intercept_out[1] = field.zero();
          scratch.intercept_out[2] = field.zero();
          scratch.intercept_out[3] = args[0];
          Ok(InterceptOutcome::Handled(4))
        },
        PopByte::Invalid => Ok(InterceptOutcome::Fallback),
      }
    },
    DemandIntercept::IxCodecReadTag2 { stream_cons_tag, stream_nil_tag } => {
      let Some(stream_bucket) = scratch.stream_bucket else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Ok(s_ptr) = field.try_to_u64(args[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      match pop_stream_byte(
        memory,
        stream_bucket,
        field,
        s_ptr,
        stream_cons_tag,
        stream_nil_tag,
      ) {
        PopByte::Byte(b, rest) => {
          let flag = u64::from(b >> 6);
          let payload = b & 63;
          if payload < 32 {
            scratch.intercept_out[0] = field.one();
            scratch.intercept_out[1] = field.from_u64(flag);
            scratch.intercept_out[2] = field.from_u64(u64::from(payload));
            scratch.intercept_out[3] = field.zero();
            scratch.intercept_out[4] = field.from_u64(rest);
            return Ok(InterceptOutcome::Handled(5));
          }
          let Ok(res) = decode_tag_tail_stream(
            memory,
            stream_bucket,
            field,
            u64::from(payload - 32),
            16,
            rest,
            stream_cons_tag,
            stream_nil_tag,
          ) else {
            return Ok(InterceptOutcome::Fallback);
          };
          if let Some((lo56, hi8, final_rest)) = res {
            scratch.intercept_out[0] = field.one();
            scratch.intercept_out[1] = field.from_u64(flag);
            scratch.intercept_out[2] = field.from_u64(lo56);
            scratch.intercept_out[3] = field.from_u64(hi8);
            scratch.intercept_out[4] = field.from_u64(final_rest);
          } else {
            scratch.intercept_out[0] = field.zero();
            scratch.intercept_out[1] = field.zero();
            scratch.intercept_out[2] = field.zero();
            scratch.intercept_out[3] = field.zero();
            scratch.intercept_out[4] = args[0];
          }
          Ok(InterceptOutcome::Handled(5))
        },
        PopByte::Nil => {
          scratch.intercept_out[0] = field.zero();
          scratch.intercept_out[1] = field.zero();
          scratch.intercept_out[2] = field.zero();
          scratch.intercept_out[3] = field.zero();
          scratch.intercept_out[4] = args[0];
          Ok(InterceptOutcome::Handled(5))
        },
        PopByte::Invalid => Ok(InterceptOutcome::Fallback),
      }
    },
    DemandIntercept::IxCodecReadTag4 { stream_cons_tag, stream_nil_tag } => {
      let Some(stream_bucket) = scratch.stream_bucket else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Ok(s_ptr) = field.try_to_u64(args[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      match pop_stream_byte(
        memory,
        stream_bucket,
        field,
        s_ptr,
        stream_cons_tag,
        stream_nil_tag,
      ) {
        PopByte::Byte(b, rest) => {
          let flag = u64::from(b >> 4);
          let payload = b & 15;
          if payload < 8 {
            scratch.intercept_out[0] = field.one();
            scratch.intercept_out[1] = field.from_u64(flag);
            scratch.intercept_out[2] = field.from_u64(u64::from(payload));
            scratch.intercept_out[3] = field.zero();
            scratch.intercept_out[4] = field.from_u64(rest);
            return Ok(InterceptOutcome::Handled(5));
          }
          let Ok(res) = decode_tag_tail_stream(
            memory,
            stream_bucket,
            field,
            u64::from(payload - 8),
            4,
            rest,
            stream_cons_tag,
            stream_nil_tag,
          ) else {
            return Ok(InterceptOutcome::Fallback);
          };
          if let Some((lo56, hi8, final_rest)) = res {
            scratch.intercept_out[0] = field.one();
            scratch.intercept_out[1] = field.from_u64(flag);
            scratch.intercept_out[2] = field.from_u64(lo56);
            scratch.intercept_out[3] = field.from_u64(hi8);
            scratch.intercept_out[4] = field.from_u64(final_rest);
          } else {
            scratch.intercept_out[0] = field.zero();
            scratch.intercept_out[1] = field.zero();
            scratch.intercept_out[2] = field.zero();
            scratch.intercept_out[3] = field.zero();
            scratch.intercept_out[4] = args[0];
          }
          Ok(InterceptOutcome::Handled(5))
        },
        PopByte::Nil => {
          scratch.intercept_out[0] = field.zero();
          scratch.intercept_out[1] = field.zero();
          scratch.intercept_out[2] = field.zero();
          scratch.intercept_out[3] = field.zero();
          scratch.intercept_out[4] = args[0];
          Ok(InterceptOutcome::Handled(5))
        },
        PopByte::Invalid => Ok(InterceptOutcome::Fallback),
      }
    },
    DemandIntercept::IxCodecReadAddr32 { stream_cons_tag, stream_nil_tag } => {
      let Some(stream_bucket) = scratch.stream_bucket else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Ok(s_ptr) = field.try_to_u64(args[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Ok(popped) = pop_exact_bytes::<32, _>(
        memory,
        stream_bucket,
        field,
        s_ptr,
        stream_cons_tag,
        stream_nil_tag,
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if let Some((bytes, rest)) = popped {
        scratch.intercept_out[0] = field.one();
        encode_digest_words(field, &bytes, &mut scratch.intercept_out[1..9]);
        scratch.intercept_out[9] = field.from_u64(rest);
      } else {
        scratch.intercept_out[..9].fill(field.zero());
        scratch.intercept_out[9] = args[0];
      }
      Ok(InterceptOutcome::Handled(10))
    },
    DemandIntercept::IxCodecReadBytesSlice {
      stream_memory_type,
      stream_cons_tag,
      stream_nil_tag,
    } => {
      let (Some(n), Ok(s_ptr)) =
        (elem_to_usize(field, args[0]), field.try_to_u64(args[1]))
      else {
        return Ok(InterceptOutcome::Fallback);
      };
      let nil_ptr = get_or_intern_nil(
        memory,
        field,
        scratch,
        stream_memory_type,
        stream_nil_tag,
        program,
        caller_fn,
        caller_pc,
      )?;
      if n == 0 {
        scratch.intercept_out[0] = field.one();
        scratch.intercept_out[1] = field.from_u64(nil_ptr);
        scratch.intercept_out[2] = args[1];
        return Ok(InterceptOutcome::Handled(3));
      }
      let Some(stream_bucket) = scratch.stream_bucket else {
        return Ok(InterceptOutcome::Fallback);
      };
      let max_steps = memory.bucket_len(stream_bucket);
      scratch.scratch_bytes.clear();
      let mut cur = s_ptr;
      let mut eof = false;
      for steps in 0..n {
        match pop_stream_byte(
          memory,
          stream_bucket,
          field,
          cur,
          stream_cons_tag,
          stream_nil_tag,
        ) {
          PopByte::Byte(b, next) => {
            if steps >= max_steps {
              return Ok(InterceptOutcome::Fallback);
            }
            scratch.scratch_bytes.push(b);
            cur = next;
          },
          PopByte::Nil => {
            eof = true;
            break;
          },
          PopByte::Invalid => return Ok(InterceptOutcome::Fallback),
        }
      }
      if eof {
        scratch.intercept_out[0] = field.zero();
        scratch.intercept_out[1] = field.from_u64(nil_ptr);
        scratch.intercept_out[2] = args[1];
        return Ok(InterceptOutcome::Handled(3));
      }
      let slice_ptr = memory
        .intern_demand_byte_stream(
          stream_memory_type,
          stream_cons_tag,
          field.from_u64(stream_cons_tag),
          &scratch.scratch_bytes,
          nil_ptr,
          |b| field.from_u64(u64::from(b)),
          |p| field.from_u64(p),
          field.modulus(),
        )
        .map_err(|e| map_intern_err(program, caller_fn, caller_pc, &e))?;
      if let Some(&(ch, off, total)) = scratch.stream_arena_spans.get(&s_ptr)
        && n <= total
      {
        scratch.stream_arena_spans.insert(slice_ptr, (ch, off, n));
        scratch.stream_arena_spans.insert(cur, (ch, off + n, total - n));
      }
      scratch.intercept_out[0] = field.one();
      scratch.intercept_out[1] = field.from_u64(slice_ptr);
      scratch.intercept_out[2] = field.from_u64(cur);
      Ok(InterceptOutcome::Handled(3))
    },
    DemandIntercept::IxCodecSkipBytesN { stream_cons_tag, stream_nil_tag } => {
      let (Some(n), Ok(s_ptr)) =
        (elem_to_usize(field, args[0]), field.try_to_u64(args[1]))
      else {
        return Ok(InterceptOutcome::Fallback);
      };
      if n == 0 {
        scratch.intercept_out[0] = field.one();
        scratch.intercept_out[1] = args[1];
        return Ok(InterceptOutcome::Handled(2));
      }
      let Some(stream_bucket) = scratch.stream_bucket else {
        return Ok(InterceptOutcome::Fallback);
      };
      let max_steps = memory.bucket_len(stream_bucket);
      let mut cur = s_ptr;
      for steps in 0..n {
        match pop_stream_byte(
          memory,
          stream_bucket,
          field,
          cur,
          stream_cons_tag,
          stream_nil_tag,
        ) {
          PopByte::Byte(_, next) => {
            if steps >= max_steps {
              return Ok(InterceptOutcome::Fallback);
            }
            cur = next;
          },
          PopByte::Nil => {
            scratch.intercept_out[0] = field.zero();
            scratch.intercept_out[1] = args[1];
            return Ok(InterceptOutcome::Handled(2));
          },
          PopByte::Invalid => return Ok(InterceptOutcome::Fallback),
        }
      }
      if let Some(&(ch, off, total)) = scratch.stream_arena_spans.get(&s_ptr)
        && n <= total
      {
        scratch.stream_arena_spans.insert(cur, (ch, off + n, total - n));
      }
      scratch.intercept_out[0] = field.one();
      scratch.intercept_out[1] = field.from_u64(cur);
      Ok(InterceptOutcome::Handled(2))
    },
    DemandIntercept::IxCodecWriteU32Le {
      stream_memory_type,
      stream_cons_tag,
    } => {
      let (Ok(w_u64), Ok(tail_ptr)) =
        (field.try_to_u64(args[0]), field.try_to_u64(args[1]))
      else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Ok(w) = u32::try_from(w_u64) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let bs = w.to_le_bytes();
      let ptr = memory
        .intern_demand_byte_stream(
          stream_memory_type,
          stream_cons_tag,
          field.from_u64(stream_cons_tag),
          &bs,
          tail_ptr,
          |b| field.from_u64(u64::from(b)),
          |p| field.from_u64(p),
          field.modulus(),
        )
        .map_err(|e| map_intern_err(program, caller_fn, caller_pc, &e))?;
      scratch.intercept_out[0] = field.from_u64(ptr);
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::IxCodecWriteTag0 {
      stream_memory_type,
      stream_cons_tag,
    } => {
      let (Ok(v), Ok(tail_ptr)) =
        (field.try_to_u64(args[0]), field.try_to_u64(args[1]))
      else {
        return Ok(InterceptOutcome::Fallback);
      };
      if v >= U56_LIMIT {
        return Ok(InterceptOutcome::Fallback);
      }
      let mut buf = [0u8; 9];
      let len = encode_tag_n(0, 64, v, &mut buf);
      let ptr = memory
        .intern_demand_byte_stream(
          stream_memory_type,
          stream_cons_tag,
          field.from_u64(stream_cons_tag),
          &buf[..len],
          tail_ptr,
          |b| field.from_u64(u64::from(b)),
          |p| field.from_u64(p),
          field.modulus(),
        )
        .map_err(|e| map_intern_err(program, caller_fn, caller_pc, &e))?;
      scratch.intercept_out[0] = field.from_u64(ptr);
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::IxCodecWriteTag4 {
      stream_memory_type,
      stream_cons_tag,
    } => {
      let (Ok(flag), Ok(v), Ok(tail_ptr)) = (
        field.try_to_u64(args[0]),
        field.try_to_u64(args[1]),
        field.try_to_u64(args[2]),
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if flag >= 16 || v >= U56_LIMIT {
        return Ok(InterceptOutcome::Fallback);
      }
      let mut buf = [0u8; 9];
      let len = encode_tag_n(u8::try_from(flag).unwrap() * 16, 4, v, &mut buf);
      let ptr = memory
        .intern_demand_byte_stream(
          stream_memory_type,
          stream_cons_tag,
          field.from_u64(stream_cons_tag),
          &buf[..len],
          tail_ptr,
          |b| field.from_u64(u64::from(b)),
          |p| field.from_u64(p),
          field.modulus(),
        )
        .map_err(|e| map_intern_err(program, caller_fn, caller_pc, &e))?;
      scratch.intercept_out[0] = field.from_u64(ptr);
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::IxCodecSplit568To3232 => {
      let (Ok(lo56), Ok(hi8)) =
        (field.try_to_u64(args[0]), field.try_to_u64(args[1]))
      else {
        return Ok(InterceptOutcome::Fallback);
      };
      if lo56 >= U56_LIMIT || hi8 >= 256 {
        return Ok(InterceptOutcome::Fallback);
      }
      let v = lo56 | (hi8 << 56);
      scratch.intercept_out[0] = field.from_u64(v & 0xffff_ffff);
      scratch.intercept_out[1] = field.from_u64(v >> 32);
      Ok(InterceptOutcome::Handled(2))
    },

    // --- ContainerPrim leaf helpers ---
    DemandIntercept::ContainerPrimNibbleBits => {
      let Ok(depth) = field.try_to_u64(args[2]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let (byte_elem, shift) = match depth {
        0 => (args[0], 0u32),
        1 => (args[0], 4u32),
        2 => (args[1], 0u32),
        _ => (args[1], 4u32),
      };
      let Some(b) = elem_to_u8(field, byte_elem) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let b = u64::from(b);
      scratch.intercept_out[0] = field.from_u64((b >> shift) & 1);
      scratch.intercept_out[1] = field.from_u64((b >> (shift + 1)) & 1);
      scratch.intercept_out[2] = field.from_u64((b >> (shift + 2)) & 1);
      scratch.intercept_out[3] = field.from_u64((b >> (shift + 3)) & 1);
      Ok(InterceptOutcome::Handled(4))
    },
    DemandIntercept::ContainerPrimSplitU16 => {
      let Ok(idx) = field.try_to_u64(args[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if idx >= 65_536 {
        return Ok(InterceptOutcome::Fallback);
      }
      scratch.intercept_out[0] = field.from_u64(idx & 0xff);
      scratch.intercept_out[1] = field.from_u64(idx >> 8);
      Ok(InterceptOutcome::Handled(2))
    },
    DemandIntercept::ContainerPrimAddrHead2 => {
      let Some(addr_bucket) = scratch.addr_bucket else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Some(a_idx) = elem_to_usize(field, args[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Some(av) = memory.bucket_words(addr_bucket, a_idx) else {
        return Ok(InterceptOutcome::Fallback);
      };
      scratch.intercept_out[0] = av[0];
      scratch.intercept_out[1] = av[1];
      Ok(InterceptOutcome::Handled(2))
    },

    // --- UInt32 / UInt64 ---
    DemandIntercept::UInt32LessThanFields => {
      let (Ok(a), Ok(b)) =
        (field.try_to_u64(args[0]), field.try_to_u64(args[1]))
      else {
        return Ok(InterceptOutcome::Fallback);
      };
      if u32::try_from(a).is_err() || u32::try_from(b).is_err() {
        return Ok(InterceptOutcome::Fallback);
      }
      scratch.intercept_out[0] = field.from_u64(u64::from(a < b));
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::UInt64IsZero => {
      let is_z = args[..8].iter().all(|&x| x == field.zero());
      scratch.intercept_out[0] = field.from_u64(u64::from(is_z));
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::UInt64Add => {
      let (Some(a), Some(b)) = (
        decode_u64_bytes(field, &args[..8]),
        decode_u64_bytes(field, &args[8..16]),
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let (sum, carry) = a.overflowing_add(b);
      encode_u64_bytes(field, sum, &mut scratch.intercept_out[..8]);
      scratch.intercept_out[8] = field.from_u64(u64::from(carry));
      Ok(InterceptOutcome::Handled(9))
    },
    DemandIntercept::UInt64SubWithBorrow => {
      let (Some(a), Some(b)) = (
        decode_u64_bytes(field, &args[..8]),
        decode_u64_bytes(field, &args[8..16]),
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let (diff, borrow) = a.overflowing_sub(b);
      encode_u64_bytes(field, diff, &mut scratch.intercept_out[..8]);
      scratch.intercept_out[8] = field.from_u64(u64::from(borrow));
      Ok(InterceptOutcome::Handled(9))
    },
    DemandIntercept::UInt64WrappingSucc => {
      let Some(a) = decode_u64_bytes(field, &args[..8]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      encode_u64_bytes(
        field,
        a.wrapping_add(1),
        &mut scratch.intercept_out[..8],
      );
      Ok(InterceptOutcome::Handled(8))
    },
    DemandIntercept::UInt64SaturatingPred => {
      let Some(a) = decode_u64_bytes(field, &args[..8]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      encode_u64_bytes(
        field,
        a.saturating_sub(1),
        &mut scratch.intercept_out[..8],
      );
      Ok(InterceptOutcome::Handled(8))
    },
    DemandIntercept::UInt64Mul => {
      let (Some(a), Some(b)) = (
        decode_u64_bytes(field, &args[..8]),
        decode_u64_bytes(field, &args[8..16]),
      ) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let prod = u128::from(a) * u128::from(b);
      for (slot, byte) in
        scratch.intercept_out[..16].iter_mut().zip(prod.to_le_bytes())
      {
        *slot = field.from_u64(u64::from(byte));
      }
      Ok(InterceptOutcome::Handled(16))
    },
    DemandIntercept::UInt64And => {
      for i in 0..8 {
        let (Some(a), Some(b)) =
          (elem_to_u8(field, args[i]), elem_to_u8(field, args[8 + i]))
        else {
          return Ok(InterceptOutcome::Fallback);
        };
        scratch.intercept_out[i] = field.from_u64(u64::from(a & b));
      }
      Ok(InterceptOutcome::Handled(8))
    },
    DemandIntercept::UInt64Or => {
      for i in 0..8 {
        let (Some(a), Some(b)) =
          (elem_to_u8(field, args[i]), elem_to_u8(field, args[8 + i]))
        else {
          return Ok(InterceptOutcome::Fallback);
        };
        scratch.intercept_out[i] = field.from_u64(u64::from(a | b));
      }
      Ok(InterceptOutcome::Handled(8))
    },
    DemandIntercept::UInt64Xor => {
      for i in 0..8 {
        let (Some(a), Some(b)) =
          (elem_to_u8(field, args[i]), elem_to_u8(field, args[8 + i]))
        else {
          return Ok(InterceptOutcome::Fallback);
        };
        scratch.intercept_out[i] = field.from_u64(u64::from(a ^ b));
      }
      Ok(InterceptOutcome::Handled(8))
    },
  }
}

#[inline(always)]
fn site_error<B: FieldBackend>(
  program: &CheckedProgram<B>,
  function: usize,
  instruction: usize,
  message: impl Into<String>,
) -> ExecutionError {
  ExecutionError {
    function: program.callable_name(function).unwrap_or("<unknown>").to_owned(),
    instruction,
    resource: None,
    message: message.into(),
  }
}

struct DemandFrame<'a> {
  function: usize,
  query: usize,
  /// Adaptive cache epoch when this frame started; stale frames from a cleared
  /// `MemoAdaptive` window skip `table.finish` on return.
  epoch: u32,
  reg_base: usize,
  reg_end: usize,
  pc: usize,
  cursor: usize,
  destination: FrameDest<'a>,
}

struct DemandMachine<'a, 'b, B: FieldBackend> {
  program: &'a CheckedProgram<B>,
  hints: &'a [Vec<Option<HintSite<B::Element>>>],
  dispatch: &'a dispatch::DispatchProgram<B::Element>,
  arenas: Option<&'b [ArenaData<'b>]>,
  frames: Vec<DemandFrame<'a>>,
  reg_stack: Vec<B::Element>,
  arguments: Vec<B::Element>,
  output_buffer: Vec<B::Element>,
  policies: Vec<CallPolicy>,
  hits: Vec<u32>,
  active: Vec<u32>,
  epochs: Vec<u32>,
  max_frame_depth: usize,
  profile: bool,
  scratch: DemandScratch<B::Element>,
  record: DemandExecution<B>,
}

impl<'a, B: FieldBackend> DemandMachine<'a, '_, B> {
  fn storage_error(
    &self,
    error: &crate::budget::StorageError,
  ) -> ExecutionError {
    match *error {
      crate::budget::StorageError::Resource(e) => e.into(),
      crate::budget::StorageError::Invalid(e) => self.error(e),
    }
  }

  fn error(&self, message: impl Into<String>) -> ExecutionError {
    let (function, instruction) =
      self.frames.last().map_or(("<entry>".into(), 0), |f| {
        (
          self
            .program
            .callable_name(f.function)
            .unwrap_or("<unknown>")
            .to_owned(),
          f.pc,
        )
      });
    ExecutionError {
      function,
      instruction,
      message: message.into(),
      resource: None,
    }
  }

  fn start_frame_memo(
    &mut self,
    function_id: usize,
    hash: u64,
    track_active: bool,
    destination: FrameDest<'a>,
  ) -> Result<(), ExecutionError> {
    if self.frames.len() >= self.max_frame_depth {
      return Err(self.error("demand frame depth limit exceeded"));
    }
    let budget = &self.record.queries.budget;
    let table = &mut self.record.queries.tables[function_id];
    let num_regs = self.program.function_registers[function_id];
    let reg_base = self.frames.last().map_or(0, |f| f.reg_end);
    let reg_end = reg_base + num_regs;
    if reg_end > self.reg_stack.len() {
      let extra = reg_end - self.reg_stack.len();
      budget.vector(&mut self.reg_stack, extra)?;
      self.reg_stack.resize(reg_end, self.program.field.zero());
    }
    let registers = &mut self.reg_stack[reg_base..reg_end];
    for &(reg, value) in &self.program.initial_registers[function_id] {
      registers[reg] = value;
    }
    registers[..self.arguments.len()].copy_from_slice(&self.arguments);
    let outputs = table.widths().1;
    let started = table.start(&self.arguments, outputs, hash);
    let query = started.map_err(|e| self.storage_error(&e))?;
    if track_active {
      self.active[function_id] = self.active[function_id].saturating_add(1);
    }
    if self.profile {
      self.record.stats.fn_calls[function_id] += 1;
    }
    let budget = &self.record.queries.budget;
    budget.vector(&mut self.frames, 1)?;
    self.frames.push(DemandFrame {
      function: function_id,
      query,
      epoch: self.epochs[function_id],
      reg_base,
      reg_end,
      pc: 0,
      cursor: 0,
      destination,
    });
    Ok(())
  }

  fn start_frame_no_memo(
    &mut self,
    function_id: usize,
    destination: FrameDest<'a>,
  ) -> Result<(), ExecutionError> {
    if self.frames.len() >= self.max_frame_depth {
      return Err(self.error("demand frame depth limit exceeded"));
    }
    let budget = &self.record.queries.budget;
    let num_regs = self.program.function_registers[function_id];
    let reg_base = self.frames.last().map_or(0, |f| f.reg_end);
    let reg_end = reg_base + num_regs;
    if reg_end > self.reg_stack.len() {
      let extra = reg_end - self.reg_stack.len();
      budget.vector(&mut self.reg_stack, extra)?;
      self.reg_stack.resize(reg_end, self.program.field.zero());
    }
    let registers = &mut self.reg_stack[reg_base..reg_end];
    for &(reg, value) in &self.program.initial_registers[function_id] {
      registers[reg] = value;
    }
    registers[..self.arguments.len()].copy_from_slice(&self.arguments);
    if self.profile {
      self.record.stats.fn_calls[function_id] += 1;
    }
    budget.vector(&mut self.frames, 1)?;
    self.frames.push(DemandFrame {
      function: function_id,
      query: NO_MEMO_QUERY,
      epoch: 0,
      reg_base,
      reg_end,
      pc: 0,
      cursor: 0,
      destination,
    });
    Ok(())
  }

  fn tail_replace_no_memo(
    &mut self,
    callee: usize,
    tail_ret_instructions: u64,
  ) -> Result<(), ExecutionError> {
    let frame_idx = self.frames.len() - 1;
    let old_fn = self.frames[frame_idx].function;
    let reg_base = self.frames[frame_idx].reg_base;
    self.record.instructions =
      self.record.instructions.wrapping_add(tail_ret_instructions);
    if self.profile {
      self.record.stats.fn_steps[old_fn] += tail_ret_instructions;
      self.record.stats.fn_calls[callee] += 1;
    }
    let callee_regs = self.program.function_registers[callee];
    let callee_end = reg_base + callee_regs;
    if callee_end > self.reg_stack.len() {
      let extra = callee_end - self.reg_stack.len();
      self.record.queries.budget.vector(&mut self.reg_stack, extra)?;
      self.reg_stack.resize(callee_end, self.program.field.zero());
    }
    let child_regs = &mut self.reg_stack[reg_base..callee_end];
    for &(reg, value) in &self.program.initial_registers[callee] {
      child_regs[reg] = value;
    }
    child_regs[..self.arguments.len()].copy_from_slice(&self.arguments);
    let frame = &mut self.frames[frame_idx];
    frame.function = callee;
    frame.reg_end = callee_end;
    frame.pc = 0;
    frame.cursor = 0;
    Ok(())
  }

  fn finish_return(&mut self) -> Result<(), ExecutionError> {
    let frame = self.frames.pop().unwrap();
    if frame.query != NO_MEMO_QUERY {
      let stale =
        matches!(self.policies[frame.function], CallPolicy::MemoAdaptive)
          && frame.epoch != self.epochs[frame.function];
      if !stale {
        let finished = self.record.queries.tables[frame.function]
          .finish(frame.query, &self.arguments);
        finished.map_err(|e| self.storage_error(&e))?;
        match self.policies[frame.function] {
          CallPolicy::MemoKeep => {
            self.active[frame.function] -= 1;
          },
          CallPolicy::MemoAdaptive => {
            self.active[frame.function] -= 1;
            let table = &mut self.record.queries.tables[frame.function];
            if self.active[frame.function] == 0
              && should_evict_idle(table.len(), self.hits[frame.function])
            {
              table.clear_storage();
              self.hits[frame.function] = 0;
              self.epochs[frame.function] =
                next_adaptive_epoch(self.epochs[frame.function]);
              self.record.stats.evicted_tables += 1;
            }
          },
          CallPolicy::NoMemo
          | CallPolicy::Intercept(_)
          | CallPolicy::MemoRetained => {},
        }
      }
    }
    if let Some(parent) = self.frames.last_mut() {
      write_dest(
        &mut self.reg_stack[parent.reg_base..parent.reg_end],
        frame.destination,
        &self.arguments,
      );
    } else {
      self.record.output = self.arguments.clone();
    }
    Ok(())
  }

  fn run_query(
    &mut self,
    root: QueryInput<B::Element>,
  ) -> Result<(), ExecutionError> {
    let num_functions = self.program.program.functions.len();
    if root.function >= num_functions {
      self.record.output.resize(
        self.program.outputs[root.function].width(),
        self.program.field.zero(),
      );
      let called = self.record.queries.tables[root.function]
        .static_map
        .as_mut()
        .unwrap()
        .call(&root.args, &mut self.record.output);
      called.map_err(|e| self.error(e))?;
      return Ok(());
    }
    if let CallPolicy::Intercept(ic) = self.policies[root.function] {
      match try_intercept(
        ic,
        &root.args,
        &mut self.record.memory,
        self.program.field,
        self.hints,
        self.arenas,
        &mut self.scratch,
        self.program,
        root.function,
        0,
      )? {
        InterceptOutcome::Handled(len) => {
          self.record.stats.intercept_hits += 1;
          self.record.output.clear();
          self
            .record
            .output
            .extend_from_slice(&self.scratch.intercept_out[..len]);
          return Ok(());
        },
        InterceptOutcome::Fallback => {
          self.record.stats.intercept_fallbacks += 1;
        },
      }
    }
    self.arguments = root.args;
    match self.policies[root.function] {
      CallPolicy::Intercept(_) | CallPolicy::NoMemo => {
        self.start_frame_no_memo(root.function, FrameDest::Wide(&[]))?;
      },
      CallPolicy::MemoRetained => {
        let (hash, _) =
          self.record.queries.tables[root.function].lookup(&self.arguments);
        self.start_frame_memo(
          root.function,
          hash,
          false,
          FrameDest::Wide(&[]),
        )?;
      },
      CallPolicy::MemoKeep | CallPolicy::MemoAdaptive => {
        let (hash, _) =
          self.record.queries.tables[root.function].lookup(&self.arguments);
        self.start_frame_memo(
          root.function,
          hash,
          true,
          FrameDest::Wide(&[]),
        )?;
      },
    }
    if self.profile {
      self.run_loop::<true>()
    } else {
      self.run_loop::<false>()
    }
  }

  #[allow(clippy::too_many_lines)]
  fn run_loop<const PROFILE: bool>(&mut self) -> Result<(), ExecutionError> {
    let program = self.program;
    let field = program.field;
    let hints = self.hints;
    let dispatch_fns = &self.dispatch.functions;
    let reg_lists = &self.dispatch.reg_lists;
    let tests_arena = &self.dispatch.tests;
    let initial_registers = &program.initial_registers;
    let function_registers = &program.function_registers;
    let arenas = self.arenas;

    enum StepExit {
      Done,
      Return,
      Bytecode { pc: usize, next: usize, memory_type: usize, branch: usize },
    }

    while !self.frames.is_empty() {
      let exit = {
        let frames = &mut self.frames;
        let reg_stack = &mut self.reg_stack;
        let tables = &mut self.record.queries.tables;
        let budget = &self.record.queries.budget;
        let memory = &mut self.record.memory;
        let instructions = &mut self.record.instructions;
        let stats = &mut self.record.stats;
        let arguments = &mut self.arguments;
        let record_output = &mut self.record.output;
        let policies = &self.policies;
        let hits = &mut self.hits;
        let active = &mut self.active;
        let epochs = &mut self.epochs;
        let max_frame_depth = self.max_frame_depth;
        let scratch = &mut self.scratch;

        let mut frame_idx = frames.len() - 1;
        let mut cur_fn = frames[frame_idx].function;
        let mut cur_reg_base = frames[frame_idx].reg_base;
        let mut cur_reg_end = frames[frame_idx].reg_end;
        let mut cursor = frames[frame_idx].cursor;
        let mut code = dispatch_fns[cur_fn].as_slice();

        loop {
          let step = &code[cursor];
          *instructions = instructions.wrapping_add(step.instructions);
          if PROFILE {
            stats.fn_steps[cur_fn] += step.instructions;
          }
          let regs = &mut reg_stack[cur_reg_base..cur_reg_end];
          match &step.action {
            dispatch::Action::Literal { dest, value } => {
              regs[*dest as usize] = *value;
              cursor = step.next;
            },
            dispatch::Action::Copy1 { dest, src } => {
              regs[*dest as usize] = regs[*src as usize];
              cursor = step.next;
            },
            dispatch::Action::CopyDisjoint { dest_off, src_off, len } => {
              let len = *len as usize;
              let dsts =
                &reg_lists[*dest_off as usize..*dest_off as usize + len];
              let srcs = &reg_lists[*src_off as usize..*src_off as usize + len];
              for (&d, &s) in dsts.iter().zip(srcs) {
                regs[d as usize] = regs[s as usize];
              }
              cursor = step.next;
            },
            dispatch::Action::Neg { dest, src } => {
              regs[*dest as usize] = field.neg(regs[*src as usize]);
              cursor = step.next;
            },
            dispatch::Action::Add { dest, left, right } => {
              regs[*dest as usize] =
                field.add(regs[*left as usize], regs[*right as usize]);
              cursor = step.next;
            },
            dispatch::Action::Sub { dest, left, right } => {
              regs[*dest as usize] =
                field.sub(regs[*left as usize], regs[*right as usize]);
              cursor = step.next;
            },
            dispatch::Action::Mul { dest, left, right } => {
              regs[*dest as usize] =
                field.mul(regs[*left as usize], regs[*right as usize]);
              cursor = step.next;
            },
            dispatch::Action::DivConst { dest, left, inv } => {
              regs[*dest as usize] = field.mul(regs[*left as usize], *inv);
              cursor = step.next;
            },
            dispatch::Action::DivDyn { dest, left, right } => {
              let Some(inv) = field.inverse(regs[*right as usize]) else {
                return Err(site_error(
                  program,
                  cur_fn,
                  step.pc,
                  "division by zero",
                ));
              };
              regs[*dest as usize] = field.mul(regs[*left as usize], inv);
              cursor = step.next;
            },
            dispatch::Action::PtrEq { dest, left, right } => {
              regs[*dest as usize] = field.from_u64(u64::from(
                regs[*left as usize] == regs[*right as usize],
              ));
              cursor = step.next;
            },
            dispatch::Action::BranchEq1 { reg, otherwise_cursor, value } => {
              if regs[*reg as usize] == *value {
                cursor = step.next;
              } else {
                cursor = *otherwise_cursor as usize;
              }
            },
            dispatch::Action::BranchEqN {
              tests_off,
              tests_len,
              otherwise_cursor,
            } => {
              let slice = &tests_arena[*tests_off as usize
                ..*tests_off as usize + *tests_len as usize];
              if slice.iter().all(|&(reg, value)| regs[reg as usize] == value) {
                cursor = step.next;
              } else {
                cursor = *otherwise_cursor as usize;
              }
            },
            dispatch::Action::GuardEq1 { reg, value } => {
              if regs[*reg as usize] != *value {
                let message =
                  match &program.execution_functions[cur_fn].code[step.pc] {
                    Instruction::Guard { message, .. } => message.as_str(),
                    _ => "guard failed",
                  };
                return Err(site_error(program, cur_fn, step.pc, message));
              }
              cursor = step.next;
            },
            dispatch::Action::GuardEqN { tests_off, tests_len } => {
              let slice = &tests_arena[*tests_off as usize
                ..*tests_off as usize + *tests_len as usize];
              if !slice.iter().all(|&(reg, value)| regs[reg as usize] == value)
              {
                let message =
                  match &program.execution_functions[cur_fn].code[step.pc] {
                    Instruction::Guard { message, .. } => message.as_str(),
                    _ => "guard failed",
                  };
                return Err(site_error(program, cur_fn, step.pc, message));
              }
              cursor = step.next;
            },
            dispatch::Action::AssertEq1 { left, right } => {
              let lhs = regs[*left as usize];
              let rhs = regs[*right as usize];
              if lhs != rhs {
                let message =
                  match &program.execution_functions[cur_fn].code[step.pc] {
                    Instruction::AssertEq { message, .. } => {
                      message.as_deref().unwrap_or("equality assertion failed")
                    },
                    _ => "equality assertion failed",
                  };
                return Err(site_error(
                  program,
                  cur_fn,
                  step.pc,
                  format_assert_eq_mismatch(field, message, lhs, rhs, None),
                ));
              }
              cursor = step.next;
            },
            dispatch::Action::AssertEqSlice { left_off, right_off, len } => {
              let len = *len as usize;
              let lhs =
                &reg_lists[*left_off as usize..*left_off as usize + len];
              let rhs =
                &reg_lists[*right_off as usize..*right_off as usize + len];
              if let Some((idx, (&l, &r))) = lhs
                .iter()
                .zip(rhs)
                .enumerate()
                .find(|&(_, (&l, &r))| regs[l as usize] != regs[r as usize])
              {
                let message =
                  match &program.execution_functions[cur_fn].code[step.pc] {
                    Instruction::AssertEq { message, .. } => {
                      message.as_deref().unwrap_or("equality assertion failed")
                    },
                    _ => "equality assertion failed",
                  };
                return Err(site_error(
                  program,
                  cur_fn,
                  step.pc,
                  format_assert_eq_mismatch(
                    field,
                    message,
                    regs[l as usize],
                    regs[r as usize],
                    (len > 1).then_some(idx),
                  ),
                ));
              }
              cursor = step.next;
            },
            dispatch::Action::Jump { target_cursor } => {
              cursor = *target_cursor as usize;
            },
            dispatch::Action::Load {
              pointer,
              memory_type,
              dest_off,
              dest_len,
            } => {
              let Some(address) = field
                .try_to_u64(regs[*pointer as usize])
                .ok()
                .and_then(|address| usize::try_from(address).ok())
              else {
                return Err(site_error(
                  program,
                  cur_fn,
                  step.pc,
                  "ROM address overflow",
                ));
              };
              let value =
                match memory.load_demand(*memory_type as usize, address) {
                  Ok(value) => value,
                  Err(LoadError::Dangling) => {
                    return Err(site_error(
                      program,
                      cur_fn,
                      step.pc,
                      "dangling pointer",
                    ));
                  },
                  Err(LoadError::MultiplicityOverflow) => {
                    return Err(ExecutionError {
                      function: "<ROM>".into(),
                      instruction: 0,
                      resource: None,
                      message: "ROM multiplicity overflow".into(),
                    });
                  },
                };
              let dest_regs = &reg_lists
                [*dest_off as usize..*dest_off as usize + *dest_len as usize];
              write_compact(regs, dest_regs, value);
              cursor = step.next;
            },
            dispatch::Action::Store {
              dest,
              memory_type,
              value_off,
              value_len,
            } => {
              let memory_type = *memory_type as usize;
              let value_off = *value_off as usize;
              let value_len = *value_len as usize;
              let address = match value_len {
                1 => {
                  let vals = [regs[reg_lists[value_off] as usize]];
                  memory.intern_demand(memory_type, &vals, field.modulus())
                },
                2 => {
                  let r = &reg_lists[value_off..value_off + 2];
                  let vals = [regs[r[0] as usize], regs[r[1] as usize]];
                  memory.intern_demand(memory_type, &vals, field.modulus())
                },
                3 => {
                  let r = &reg_lists[value_off..value_off + 3];
                  let vals = [
                    regs[r[0] as usize],
                    regs[r[1] as usize],
                    regs[r[2] as usize],
                  ];
                  memory.intern_demand(memory_type, &vals, field.modulus())
                },
                4 => {
                  let r = &reg_lists[value_off..value_off + 4];
                  let vals = [
                    regs[r[0] as usize],
                    regs[r[1] as usize],
                    regs[r[2] as usize],
                    regs[r[3] as usize],
                  ];
                  memory.intern_demand(memory_type, &vals, field.modulus())
                },
                _ => {
                  arguments.clear();
                  for &r in &reg_lists[value_off..value_off + value_len] {
                    arguments.push(regs[r as usize]);
                  }
                  memory.intern_demand(
                    memory_type,
                    arguments.as_slice(),
                    field.modulus(),
                  )
                },
              }
              .map_err(|e| map_intern_err(program, cur_fn, step.pc, &e))?;
              regs[*dest as usize] = field.from_u64(address);
              cursor = step.next;
            },
            dispatch::Action::DirectMap { op, .. } => {
              if let Err(message) = op.eval(field, regs, reg_lists, None) {
                return Err(site_error(program, cur_fn, step.pc, message));
              }
              cursor = step.next;
            },
            dispatch::Action::DirectHint { kind, regs_off } => {
              if let Err(message) = dispatch::eval_direct_hint(
                *kind,
                field,
                regs,
                &reg_lists[*regs_off as usize..],
              ) {
                return Err(site_error(program, cur_fn, step.pc, message));
              }
              cursor = step.next;
            },
            dispatch::Action::Map { call, .. } => {
              if let Err(message) = call(regs, None) {
                return Err(site_error(program, cur_fn, step.pc, message));
              }
              cursor = step.next;
            },
            dispatch::Action::Hint { call } => {
              if let Err(message) = call(regs) {
                return Err(site_error(program, cur_fn, step.pc, message));
              }
              cursor = step.next;
            },
            dispatch::Action::Call {
              callee,
              args_off,
              args_len,
              dest_off,
              dest_len,
            } => {
              let callee = *callee as usize;
              let args_off = *args_off as usize;
              let args_len = *args_len as usize;
              let dest_regs = &reg_lists
                [*dest_off as usize..*dest_off as usize + *dest_len as usize];
              let mut stack_args = [field.zero(); 8];
              let call_args: &[B::Element] = match args_len {
                0 => &[],
                1 => {
                  stack_args[0] = regs[reg_lists[args_off] as usize];
                  &stack_args[..1]
                },
                2 => {
                  let src = &reg_lists[args_off..args_off + 2];
                  stack_args[0] = regs[src[0] as usize];
                  stack_args[1] = regs[src[1] as usize];
                  &stack_args[..2]
                },
                3 => {
                  let src = &reg_lists[args_off..args_off + 3];
                  stack_args[0] = regs[src[0] as usize];
                  stack_args[1] = regs[src[1] as usize];
                  stack_args[2] = regs[src[2] as usize];
                  &stack_args[..3]
                },
                4 => {
                  let src = &reg_lists[args_off..args_off + 4];
                  stack_args[0] = regs[src[0] as usize];
                  stack_args[1] = regs[src[1] as usize];
                  stack_args[2] = regs[src[2] as usize];
                  stack_args[3] = regs[src[3] as usize];
                  &stack_args[..4]
                },
                5..=8 => {
                  let src = &reg_lists[args_off..args_off + args_len];
                  for (dst, &r) in stack_args[..args_len].iter_mut().zip(src) {
                    *dst = regs[r as usize];
                  }
                  &stack_args[..args_len]
                },
                _ => {
                  arguments.clear();
                  for &r in &reg_lists[args_off..args_off + args_len] {
                    arguments.push(regs[r as usize]);
                  }
                  arguments.as_slice()
                },
              };

              let is_tco = step.tail_ret_instructions > 0
                && frames[frame_idx].query == NO_MEMO_QUERY;
              let query = match policies[callee] {
                CallPolicy::Intercept(ic) => {
                  match try_intercept(
                    ic, call_args, memory, field, hints, arenas, scratch,
                    program, cur_fn, step.pc,
                  )? {
                    InterceptOutcome::Handled(out_len) => {
                      stats.intercept_hits += 1;
                      write_compact(
                        regs,
                        dest_regs,
                        &scratch.intercept_out[..out_len],
                      );
                      cursor = step.next;
                      continue;
                    },
                    InterceptOutcome::Fallback => {
                      stats.intercept_fallbacks += 1;
                      if !is_tco && frames.len() >= max_frame_depth {
                        return Err(site_error(
                          program,
                          cur_fn,
                          step.pc,
                          "demand frame depth limit exceeded",
                        ));
                      }
                      NO_MEMO_QUERY
                    },
                  }
                },
                CallPolicy::NoMemo => {
                  if !is_tco && frames.len() >= max_frame_depth {
                    return Err(site_error(
                      program,
                      cur_fn,
                      step.pc,
                      "demand frame depth limit exceeded",
                    ));
                  }
                  NO_MEMO_QUERY
                },
                CallPolicy::MemoKeep => {
                  let table = &mut tables[callee];
                  let (hash, found) = table.lookup(call_args);
                  if let Some(id) = found {
                    if active[callee] != 0 && table.count(id) == 0 {
                      return Err(site_error(
                        program,
                        cur_fn,
                        step.pc,
                        "recursive query is already being evaluated",
                      ));
                    }
                    table.write_output_to_regs(id, dest_regs, regs);
                    cursor = step.next;
                    continue;
                  }
                  if frames.len() >= max_frame_depth {
                    return Err(site_error(
                      program,
                      cur_fn,
                      step.pc,
                      "demand frame depth limit exceeded",
                    ));
                  }
                  let outputs = table.widths().1;
                  let query = match table.start(call_args, outputs, hash) {
                    Ok(query) => query,
                    Err(crate::budget::StorageError::Resource(e)) => {
                      return Err(ExecutionError::from(e));
                    },
                    Err(crate::budget::StorageError::Invalid(e)) => {
                      return Err(site_error(program, cur_fn, step.pc, e));
                    },
                  };
                  active[callee] = active[callee].saturating_add(1);
                  query
                },
                CallPolicy::MemoRetained => {
                  let table = &mut tables[callee];
                  let (hash, found) = table.lookup(call_args);
                  if let Some(id) = found {
                    if table.count(id) == 0 {
                      return Err(site_error(
                        program,
                        cur_fn,
                        step.pc,
                        "recursive query is already being evaluated",
                      ));
                    }
                    if table.bump(id).is_none() {
                      return Err(ExecutionError {
                        function: "<query>".into(),
                        instruction: 0,
                        resource: None,
                        message: "query multiplicity overflow".into(),
                      });
                    }
                    table.write_output_to_regs(id, dest_regs, regs);
                    cursor = step.next;
                    continue;
                  }
                  if frames.len() >= max_frame_depth {
                    return Err(site_error(
                      program,
                      cur_fn,
                      step.pc,
                      "demand frame depth limit exceeded",
                    ));
                  }
                  let outputs = table.widths().1;
                  match table.start(call_args, outputs, hash) {
                    Ok(query) => query,
                    Err(crate::budget::StorageError::Resource(e)) => {
                      return Err(ExecutionError::from(e));
                    },
                    Err(crate::budget::StorageError::Invalid(e)) => {
                      return Err(site_error(program, cur_fn, step.pc, e));
                    },
                  }
                },
                CallPolicy::MemoAdaptive => {
                  let table = &mut tables[callee];
                  let (hash, found) = table.lookup(call_args);
                  if let Some(id) = found {
                    if active[callee] != 0 && table.count(id) == 0 {
                      return Err(site_error(
                        program,
                        cur_fn,
                        step.pc,
                        "recursive query is already being evaluated",
                      ));
                    }
                    hits[callee] = hits[callee].saturating_add(1);
                    table.write_output_to_regs(id, dest_regs, regs);
                    cursor = step.next;
                    continue;
                  }
                  if frames.len() >= max_frame_depth {
                    return Err(site_error(
                      program,
                      cur_fn,
                      step.pc,
                      "demand frame depth limit exceeded",
                    ));
                  }
                  if should_evict_active(table.len(), hits[callee]) {
                    table.clear_storage();
                    hits[callee] = 0;
                    active[callee] = 0;
                    epochs[callee] = next_adaptive_epoch(epochs[callee]);
                    stats.evicted_tables += 1;
                  }
                  let outputs = table.widths().1;
                  let query = match table.start(call_args, outputs, hash) {
                    Ok(query) => query,
                    Err(crate::budget::StorageError::Resource(e)) => {
                      return Err(ExecutionError::from(e));
                    },
                    Err(crate::budget::StorageError::Invalid(e)) => {
                      return Err(site_error(program, cur_fn, step.pc, e));
                    },
                  };
                  active[callee] = active[callee].saturating_add(1);
                  query
                },
              };

              if PROFILE {
                stats.fn_calls[callee] += 1;
              }
              if is_tco && query == NO_MEMO_QUERY {
                *instructions =
                  instructions.wrapping_add(step.tail_ret_instructions);
                if PROFILE {
                  stats.fn_steps[cur_fn] += step.tail_ret_instructions;
                }
                let callee_regs = function_registers[callee];
                let callee_end = cur_reg_base + callee_regs;
                if callee_end > reg_stack.len() {
                  let extra = callee_end - reg_stack.len();
                  budget.vector(reg_stack, extra)?;
                  reg_stack.resize(callee_end, field.zero());
                }
                let child_regs = &mut reg_stack[cur_reg_base..callee_end];
                for &(reg, value) in &initial_registers[callee] {
                  child_regs[reg] = value;
                }
                child_regs[..call_args.len()].copy_from_slice(call_args);
                frames[frame_idx].function = callee;
                frames[frame_idx].reg_end = callee_end;
                frames[frame_idx].pc = 0;
                frames[frame_idx].cursor = 0;
                cur_fn = callee;
                cur_reg_end = callee_end;
                cursor = 0;
                code = dispatch_fns[callee].as_slice();
                continue;
              }
              frames[frame_idx].pc = step.pc + 1;
              frames[frame_idx].cursor = step.next;
              let callee_regs = function_registers[callee];
              let callee_base = cur_reg_end;
              let callee_end = callee_base + callee_regs;
              if callee_end > reg_stack.len() {
                let extra = callee_end - reg_stack.len();
                budget.vector(reg_stack, extra)?;
                reg_stack.resize(callee_end, field.zero());
              }
              let child_regs = &mut reg_stack[callee_base..callee_end];
              for &(reg, value) in &initial_registers[callee] {
                child_regs[reg] = value;
              }
              child_regs[..call_args.len()].copy_from_slice(call_args);
              if frames.len() == frames.capacity() {
                budget.vector(frames, 1)?;
              }
              frames.push(DemandFrame {
                function: callee,
                query,
                epoch: epochs[callee],
                reg_base: callee_base,
                reg_end: callee_end,
                pc: 0,
                cursor: 0,
                destination: FrameDest::Compact(dest_regs),
              });
              frame_idx += 1;
              cur_fn = callee;
              cur_reg_base = callee_base;
              cur_reg_end = callee_end;
              cursor = 0;
              code = dispatch_fns[callee].as_slice();
            },
            dispatch::Action::Return { vals_off, vals_len } => {
              let vals_off = *vals_off as usize;
              let vals_len = *vals_len as usize;
              let mut stack_rets = [field.zero(); 4];
              let ret_vals: &[B::Element] = match vals_len {
                0 => &[],
                1 => {
                  stack_rets[0] = regs[reg_lists[vals_off] as usize];
                  &stack_rets[..1]
                },
                2 => {
                  let src = &reg_lists[vals_off..vals_off + 2];
                  stack_rets[0] = regs[src[0] as usize];
                  stack_rets[1] = regs[src[1] as usize];
                  &stack_rets[..2]
                },
                3 => {
                  let src = &reg_lists[vals_off..vals_off + 3];
                  stack_rets[0] = regs[src[0] as usize];
                  stack_rets[1] = regs[src[1] as usize];
                  stack_rets[2] = regs[src[2] as usize];
                  &stack_rets[..3]
                },
                4 => {
                  let src = &reg_lists[vals_off..vals_off + 4];
                  stack_rets[0] = regs[src[0] as usize];
                  stack_rets[1] = regs[src[1] as usize];
                  stack_rets[2] = regs[src[2] as usize];
                  stack_rets[3] = regs[src[3] as usize];
                  &stack_rets[..4]
                },
                _ => {
                  arguments.clear();
                  for &r in &reg_lists[vals_off..vals_off + vals_len] {
                    arguments.push(regs[r as usize]);
                  }
                  arguments.as_slice()
                },
              };
              let frame = frames.pop().unwrap();
              if frame.query != NO_MEMO_QUERY {
                let stale =
                  matches!(policies[cur_fn], CallPolicy::MemoAdaptive)
                    && frame.epoch != epochs[cur_fn];
                if !stale {
                  let table = &mut tables[cur_fn];
                  match table.finish(frame.query, ret_vals) {
                    Ok(()) => {},
                    Err(crate::budget::StorageError::Resource(e)) => {
                      return Err(ExecutionError::from(e));
                    },
                    Err(crate::budget::StorageError::Invalid(e)) => {
                      return Err(site_error(program, cur_fn, step.pc, e));
                    },
                  }
                  match policies[cur_fn] {
                    CallPolicy::MemoKeep => {
                      active[cur_fn] -= 1;
                    },
                    CallPolicy::MemoAdaptive => {
                      active[cur_fn] -= 1;
                      if active[cur_fn] == 0
                        && should_evict_idle(table.len(), hits[cur_fn])
                      {
                        table.clear_storage();
                        hits[cur_fn] = 0;
                        epochs[cur_fn] = next_adaptive_epoch(epochs[cur_fn]);
                        stats.evicted_tables += 1;
                      }
                    },
                    CallPolicy::NoMemo
                    | CallPolicy::Intercept(_)
                    | CallPolicy::MemoRetained => {},
                  }
                }
              }
              if let Some(parent) = frames.last_mut() {
                let parent_regs =
                  &mut reg_stack[parent.reg_base..parent.reg_end];
                write_dest(parent_regs, frame.destination, ret_vals);
                frame_idx -= 1;
                cur_fn = parent.function;
                cur_reg_base = parent.reg_base;
                cur_reg_end = parent.reg_end;
                cursor = parent.cursor;
                code = dispatch_fns[cur_fn].as_slice();
                continue;
              }
              record_output.clear();
              record_output.extend_from_slice(ret_vals);
              break StepExit::Done;
            },
            dispatch::Action::ReturnPlan { plan } => {
              let ret = program.returns[cur_fn][*plan].as_ref().unwrap();
              arguments.clear();
              arguments.extend(ret.values.iter().map(|r| regs[*r]));
              frames[frame_idx].pc = step.pc;
              frames[frame_idx].cursor = cursor;
              break StepExit::Return;
            },
            dispatch::Action::Bytecode { memory_type, branch } => {
              frames[frame_idx].pc = step.pc;
              frames[frame_idx].cursor = cursor;
              break StepExit::Bytecode {
                pc: step.pc,
                next: step.next,
                memory_type: *memory_type,
                branch: *branch,
              };
            },
          }
        }
      };

      match exit {
        StepExit::Done => break,
        StepExit::Return => {
          self.finish_return()?;
        },
        StepExit::Bytecode { pc, next, memory_type, branch } => {
          let frame_idx = self.frames.len() - 1;
          let cur_fn = self.frames[frame_idx].function;
          let reg_base = self.frames[frame_idx].reg_base;
          let reg_end = self.frames[frame_idx].reg_end;
          let instruction = &program.execution_functions[cur_fn].code[pc];
          use Instruction::{
            AssertEq, Binary, Branch, Call, Copy, Fail, Guard, Hint, Jump,
            Literal, Load, Neg, PtrEq, Ret, Store,
          };
          match instruction {
            Literal { dest, value } => {
              self.reg_stack[reg_base + *dest] = *value;
            },
            Copy { dest, source } => {
              let regs = &mut self.reg_stack[reg_base..reg_end];
              self.arguments.clear();
              self.arguments.extend(source.iter().map(|r| regs[*r]));
              write_wide(regs, dest, &self.arguments);
            },
            Neg { dest, source } => {
              let regs = &mut self.reg_stack[reg_base..reg_end];
              regs[*dest] = field.neg(regs[*source]);
            },
            Binary { dest, operator, left, right } => {
              let (a, b) = (
                self.reg_stack[reg_base + *left],
                self.reg_stack[reg_base + *right],
              );
              let result = match operator {
                BinOp::Add => field.add(a, b),
                BinOp::Sub => field.sub(a, b),
                BinOp::Mul => field.mul(a, b),
                BinOp::Div => match program.division_inverses[cur_fn][pc]
                  .or_else(|| field.inverse(b))
                {
                  Some(inv) => field.mul(a, inv),
                  None => return Err(self.error("division by zero")),
                },
              };
              self.reg_stack[reg_base + *dest] = result;
            },
            Guard { tests, message } => {
              let regs = &self.reg_stack[reg_base..reg_end];
              if !tests.iter().all(|(reg, value)| regs[*reg] == *value) {
                return Err(self.error(message));
              }
            },
            Branch { tests, otherwise } => {
              let regs = &self.reg_stack[reg_base..reg_end];
              if !tests.iter().all(|(reg, value)| regs[*reg] == *value) {
                self.frames[frame_idx].pc = *otherwise;
                self.frames[frame_idx].cursor = branch;
                continue;
              }
            },
            Jump { target } => {
              self.frames[frame_idx].pc = *target;
              self.frames[frame_idx].cursor = branch;
              continue;
            },
            Call { function, args, dest } => {
              if let Some(map) =
                &mut self.record.queries.tables[*function].static_map
              {
                let regs = &mut self.reg_stack[reg_base..reg_end];
                self.arguments.clear();
                self.arguments.extend(args.iter().map(|r| regs[*r]));
                self.output_buffer.resize(dest.len(), field.zero());
                map
                  .call(&self.arguments, &mut self.output_buffer)
                  .map(|()| write_wide(regs, dest, &self.output_buffer))
                  .map_err(|message| {
                    site_error(program, cur_fn, pc, message)
                  })?;
                self.frames[frame_idx].pc = pc + 1;
                self.frames[frame_idx].cursor = next;
                continue;
              }
              let regs = &self.reg_stack[reg_base..reg_end];
              self.arguments.clear();
              self.arguments.extend(args.iter().map(|r| regs[*r]));
              let bc_tail_ret =
                self.dispatch.functions[cur_fn][self.frames[frame_idx].cursor]
                  .tail_ret_instructions;
              let is_bc_tco = bc_tail_ret > 0
                && self.frames[frame_idx].query == NO_MEMO_QUERY;
              match self.policies[*function] {
                CallPolicy::Intercept(ic) => {
                  match try_intercept(
                    ic,
                    &self.arguments,
                    &mut self.record.memory,
                    field,
                    hints,
                    arenas,
                    &mut self.scratch,
                    program,
                    cur_fn,
                    pc,
                  )? {
                    InterceptOutcome::Handled(out_len) => {
                      self.record.stats.intercept_hits += 1;
                      write_wide(
                        &mut self.reg_stack[reg_base..reg_end],
                        dest,
                        &self.scratch.intercept_out[..out_len],
                      );
                      self.frames[frame_idx].pc = pc + 1;
                      self.frames[frame_idx].cursor = next;
                      continue;
                    },
                    InterceptOutcome::Fallback => {
                      self.record.stats.intercept_fallbacks += 1;
                      if is_bc_tco {
                        self.tail_replace_no_memo(*function, bc_tail_ret)?;
                        continue;
                      }
                      self.start_frame_no_memo(
                        *function,
                        FrameDest::Wide(dest),
                      )?;
                    },
                  }
                },
                CallPolicy::NoMemo => {
                  if is_bc_tco {
                    self.tail_replace_no_memo(*function, bc_tail_ret)?;
                    continue;
                  }
                  self.start_frame_no_memo(*function, FrameDest::Wide(dest))?;
                },
                CallPolicy::MemoKeep => {
                  let table = &mut self.record.queries.tables[*function];
                  let (hash, found) = table.lookup(&self.arguments);
                  if let Some(id) = found {
                    if self.active[*function] != 0 && table.count(id) == 0 {
                      return Err(
                        self
                          .error("recursive query is already being evaluated"),
                      );
                    }
                    let output = table.output_in(id, &mut self.arguments);
                    write_wide(
                      &mut self.reg_stack[reg_base..reg_end],
                      dest,
                      output,
                    );
                  } else {
                    self.start_frame_memo(
                      *function,
                      hash,
                      true,
                      FrameDest::Wide(dest),
                    )?;
                  }
                },
                CallPolicy::MemoRetained => {
                  let table = &mut self.record.queries.tables[*function];
                  let (hash, found) = table.lookup(&self.arguments);
                  if let Some(id) = found {
                    if table.count(id) == 0 {
                      return Err(
                        self
                          .error("recursive query is already being evaluated"),
                      );
                    }
                    table.bump(id).ok_or_else(|| ExecutionError {
                      function: "<query>".into(),
                      instruction: 0,
                      resource: None,
                      message: "query multiplicity overflow".into(),
                    })?;
                    let output = table.output_in(id, &mut self.arguments);
                    write_wide(
                      &mut self.reg_stack[reg_base..reg_end],
                      dest,
                      output,
                    );
                  } else {
                    self.start_frame_memo(
                      *function,
                      hash,
                      false,
                      FrameDest::Wide(dest),
                    )?;
                  }
                },
                CallPolicy::MemoAdaptive => {
                  let table = &mut self.record.queries.tables[*function];
                  let (hash, found) = table.lookup(&self.arguments);
                  if let Some(id) = found {
                    if self.active[*function] != 0 && table.count(id) == 0 {
                      return Err(
                        self
                          .error("recursive query is already being evaluated"),
                      );
                    }
                    self.hits[*function] =
                      self.hits[*function].saturating_add(1);
                    let output = table.output_in(id, &mut self.arguments);
                    write_wide(
                      &mut self.reg_stack[reg_base..reg_end],
                      dest,
                      output,
                    );
                  } else {
                    let table_len = table.len();
                    if self.frames.len() >= self.max_frame_depth {
                      return Err(
                        self.error("demand frame depth limit exceeded"),
                      );
                    }
                    if should_evict_active(table_len, self.hits[*function]) {
                      self.record.queries.tables[*function].clear_storage();
                      self.hits[*function] = 0;
                      self.active[*function] = 0;
                      self.epochs[*function] =
                        next_adaptive_epoch(self.epochs[*function]);
                      self.record.stats.evicted_tables += 1;
                    }
                    self.start_frame_memo(
                      *function,
                      hash,
                      true,
                      FrameDest::Wide(dest),
                    )?;
                  }
                },
              }
              self.frames[frame_idx].pc = pc + 1;
              self.frames[frame_idx].cursor = next;
              continue;
            },
            Store { value, dest, .. } => {
              let regs = &self.reg_stack[reg_base..reg_end];
              self.arguments.clear();
              self.arguments.extend(value.iter().map(|r| regs[*r]));
              let address = self
                .record
                .memory
                .intern_demand(memory_type, &self.arguments, field.modulus())
                .map_err(|e| map_intern_err(program, cur_fn, pc, &e))?;
              self.reg_stack[reg_base + *dest] = field.from_u64(address);
            },
            Load { pointer, dest, .. } => {
              let address = usize::try_from(
                field.try_to_u64(self.reg_stack[reg_base + *pointer]).map_err(
                  |error| self.error(format!("ROM address overflow: {error}")),
                )?,
              )
              .ok()
              .ok_or_else(|| self.error("ROM address overflow"))?;
              let value =
                match self.record.memory.load_demand(memory_type, address) {
                  Ok(value) => value,
                  Err(LoadError::Dangling) => {
                    return Err(self.error("dangling pointer"));
                  },
                  Err(LoadError::MultiplicityOverflow) => {
                    return Err(ExecutionError {
                      function: "<ROM>".into(),
                      instruction: 0,
                      resource: None,
                      message: "ROM multiplicity overflow".into(),
                    });
                  },
                };
              write_wide(&mut self.reg_stack[reg_base..reg_end], dest, value);
            },
            Hint { key, dest, .. } => {
              let site = self.hints[cur_fn][pc].as_ref().unwrap();
              let regs = &mut self.reg_stack[reg_base..reg_end];
              self.arguments.clear();
              self.arguments.extend(key.iter().map(|r| regs[*r]));
              self.output_buffer.resize(dest.len(), field.zero());
              site
                .evaluate(&self.arguments, &mut self.output_buffer, field)
                .map(|()| write_wide(regs, dest, &self.output_buffer))
                .map_err(|message| site_error(program, cur_fn, pc, message))?;
            },
            AssertEq { left, right, message, runtime_check } => {
              let regs = &self.reg_stack[reg_base..reg_end];
              if *runtime_check
                && let Some((idx, (&a, &b))) = left
                  .iter()
                  .zip(right)
                  .enumerate()
                  .find(|&(_, (&a, &b))| regs[a] != regs[b])
              {
                let base =
                  message.as_deref().unwrap_or("equality assertion failed");
                let detail = format_assert_eq_mismatch(
                  field,
                  base,
                  regs[a],
                  regs[b],
                  (left.len() > 1).then_some(idx),
                );
                return Err(self.error(detail));
              }
            },
            Ret { value } => {
              let regs = &self.reg_stack[reg_base..reg_end];
              self.arguments.clear();
              self.arguments.extend(value.iter().map(|r| regs[*r]));
              self.finish_return()?;
              continue;
            },
            Fail { message } => return Err(self.error(message)),
            PtrEq { dest, left, right } => {
              let regs = &mut self.reg_stack[reg_base..reg_end];
              regs[*dest] =
                field.from_u64(u64::from(regs[*left] == regs[*right]));
            },
          }
          self.frames[frame_idx].pc = pc + 1;
          self.frames[frame_idx].cursor = next;
        },
      }
    }
    Ok(())
  }
}

pub(super) fn execute_demand_inner<B: FieldBackend>(
  hints: &PreparedHints<'_, B>,
  entry: &str,
  args: Vec<B::Element>,
  plan: &DemandPlan,
  reservation: Option<&RecordReservation>,
) -> Result<DemandExecution<B>, ExecutionError> {
  execute_demand_with_max_depth(
    hints,
    entry,
    args,
    plan,
    reservation,
    MAX_DEMAND_FRAME_DEPTH,
  )
}

fn execute_demand_with_max_depth<B: FieldBackend>(
  hints: &PreparedHints<'_, B>,
  entry: &str,
  args: Vec<B::Element>,
  plan: &DemandPlan,
  reservation: Option<&RecordReservation>,
  max_frame_depth: usize,
) -> Result<DemandExecution<B>, ExecutionError> {
  let error = |message| ExecutionError {
    function: entry.into(),
    instruction: 0,
    resource: None,
    message,
  };
  let selected = hints.program.entry(entry).map_err(error)?;
  hints.program.inputs[selected.function]
    .validate(&args, hints.program.field)
    .map_err(error)?;
  let root = QueryInput { function: selected.function, args };

  let mut queries = QueryMap::from_templates(
    &hints.program.query_templates,
    hints.program.field,
  );
  queries.reserve_with(reservation);
  queries.bind_maps_uncounted(&hints.maps);

  let mut memory =
    Memory::from_layout_demand(hints.program.memory_layout.clone());
  memory.budget = queries.budget.clone();
  let stream_bucket = memory.bucket_for_width(3);
  let addr_bucket = memory.bucket_for_width(32);

  let num_functions = hints.program.program.functions.len();
  let device_arenas = plan.resolve_io_read_arenas(&hints.bindings.sites);
  let arena_views = device_arenas.as_ref().map(|a| a.arenas());
  let profile = matches!(
    std::env::var("IX_DEMAND_PROFILE").ok().as_deref(),
    Some("1" | "true" | "TRUE")
  );
  let stats = DemandStats {
    intercept_hits: 0,
    intercept_fallbacks: 0,
    evicted_tables: 0,
    fn_steps: if profile { vec![0; num_functions] } else { Vec::new() },
    fn_calls: if profile { vec![0; num_functions] } else { Vec::new() },
  };

  let mut machine = DemandMachine {
    program: hints.program,
    hints: &hints.bindings.sites,
    dispatch: hints.dispatch(),
    arenas: arena_views.as_deref(),
    frames: Vec::new(),
    reg_stack: Vec::new(),
    arguments: Vec::new(),
    output_buffer: Vec::new(),
    policies: plan.policies.clone(),
    hits: vec![0; num_functions],
    active: vec![0; num_functions],
    epochs: vec![0; num_functions],
    max_frame_depth,
    profile,
    scratch: DemandScratch::new(
      hints.program.field.zero(),
      stream_bucket,
      addr_bucket,
    ),
    record: DemandExecution {
      output: Vec::new(),
      queries,
      memory,
      instructions: 0,
      stats,
    },
  };
  machine.run_query(root)?;
  machine.record.queries.drop_prefetched();
  machine.record.memory.drop_prefetched();
  Ok(machine.record)
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::bytecode::{Constructor, Entry, Enum, Function, Program, VERSION};
  use crate::hints::HintChannels;
  use crate::library::advice::{Advice, AdviceBuilder};
  use crate::library::io::StreamAdvice;
  use crate::value::IoType;

  const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;

  fn blake3_words(bytes: &[u8]) -> [u64; 8] {
    let digest = blake3::hash(bytes);
    let raw = digest.as_bytes();
    std::array::from_fn(|i| {
      u64::from(u32::from_le_bytes([
        raw[i * 4],
        raw[i * 4 + 1],
        raw[i * 4 + 2],
        raw[i * 4 + 3],
      ]))
    })
  }

  #[test]
  fn blake3_compress_from_stage_matches_official_blake3_all_stages() {
    let mut input = [0u8; 33];
    for (i, b) in input.iter_mut().enumerate() {
      *b = u8::try_from((i * 17 + 3) % 256).unwrap();
    }
    let iv: [u32; 8] = std::array::from_fn(|i| {
      u32::from_le_bytes([
        BLAKE3_IV_BYTES[i * 4],
        BLAKE3_IV_BYTES[i * 4 + 1],
        BLAKE3_IV_BYTES[i * 4 + 2],
        BLAKE3_IV_BYTES[i * 4 + 3],
      ])
    });
    let mut block = [0u8; 64];
    block[..33].copy_from_slice(&input);
    let m0: [u32; 16] = std::array::from_fn(|i| {
      u32::from_le_bytes([
        block[i * 4],
        block[i * 4 + 1],
        block[i * 4 + 2],
        block[i * 4 + 3],
      ])
    });
    let v0: [u32; 16] = [
      iv[0], iv[1], iv[2], iv[3], iv[4], iv[5], iv[6], iv[7], iv[0], iv[1],
      iv[2], iv[3], 0, 0, 33, 11,
    ];
    let expected = blake3_words(&input);
    let out0 = blake3_compress_from_stage(0, v0, m0);
    assert_eq!(out0.map(u64::from), expected);

    let mut v = v0;
    let mut m = m0;
    for stage in 1..=3u64 {
      blake3_round(&mut v, &m);
      m = blake3_permute(&m);
      blake3_round(&mut v, &m);
      m = blake3_permute(&m);
      assert_eq!(
        blake3_compress_from_stage(stage, v, m).map(u64::from),
        expected
      );
    }
  }

  #[test]
  fn blake3_compress_direct_intercept_matches_official_blake3_and_falls_back_on_bad_input()
   {
    let cv_ty = Type::Tuple { items: vec![Type::Field; 32] };
    let block_ty = Type::Tuple { items: vec![Type::Field; 64] };
    let counter_ty = Type::Tuple { items: vec![Type::Field; 8] };
    let io_cv = IoType::Tuple { items: vec![IoType::Field; 32] };
    let io_block = IoType::Tuple { items: vec![IoType::Field; 64] };
    let io_counter = IoType::Tuple { items: vec![IoType::Field; 8] };
    let prog = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      functions: vec![Function {
        name: "Blake3::compress".into(),
        params: vec![
          cv_ty.clone(),
          block_ty,
          counter_ty,
          Type::Field,
          Type::Field,
        ],
        result: cv_ty,
        registers: 106,
        code: vec![Instruction::Fail {
          message: "blake3 compress direct fallback".into(),
        }],
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "compress".into(),
        function: 0,
        inputs: vec![
          io_cv.clone(),
          io_block,
          io_counter,
          IoType::Field,
          IoType::Field,
        ],
        output: Some(io_cv),
      }],
    }
    .check()
    .unwrap();
    let plan = DemandPlan::prepare(&prog, &[]);
    assert_eq!(plan.intercept_count(), 1);
    let hints = prog.prepare_hints(&[]).unwrap();

    let mut input = [0u8; 33];
    for (i, b) in input.iter_mut().enumerate() {
      *b = u8::try_from((i * 17 + 3) % 256).unwrap();
    }
    let mut args = Vec::with_capacity(106);
    args.extend(BLAKE3_IV_BYTES.iter().map(|&b| u64::from(b)));
    args.extend(input.iter().map(|&b| u64::from(b)));
    args.extend(std::iter::repeat_n(0u64, 64 - input.len()));
    args.extend(std::iter::repeat_n(0u64, 8)); // counter = 0
    args.push(33); // block_len
    args.push(11); // CHUNK_START | CHUNK_END | ROOT

    let expected: Vec<u64> =
      blake3::hash(&input).as_bytes().iter().map(|&b| u64::from(b)).collect();
    let got = hints.execute_demand("compress", args.clone(), &plan).unwrap();
    assert_eq!(got.output, expected);
    assert_eq!(got.stats.intercept_hits, 1);

    let mut bad_len = args.clone();
    bad_len[104] = 256;
    assert!(hints.execute_demand("compress", bad_len, &plan).is_err());

    let mut bad_flags = args.clone();
    bad_flags[105] = 256;
    assert!(hints.execute_demand("compress", bad_flags, &plan).is_err());

    let mut bad_cv = args;
    bad_cv[0] = 256;
    assert!(hints.execute_demand("compress", bad_cv, &plan).is_err());
  }

  #[test]
  fn bytes_prim_blake3_intercepts_match_official_blake3_and_fallback_on_bad_input()
   {
    let w8 = Type::Tuple { items: vec![Type::Field; 8] };
    let io_w8 = IoType::Tuple { items: vec![IoType::Field; 8] };
    let prog = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      functions: vec![
        Function {
          name: "BytesPrim::blake3_hash_leaf33".into(),
          params: vec![w8.clone()],
          result: w8.clone(),
          registers: 8,
          code: vec![Instruction::Fail { message: "leaf33 fallback".into() }],
        },
        Function {
          name: "BytesPrim::blake3_hash_node65".into(),
          params: vec![w8.clone(), w8.clone()],
          result: w8.clone(),
          registers: 16,
          code: vec![Instruction::Fail { message: "node65 fallback".into() }],
        },
        Function {
          name: "BytesPrim::blake3_hash_proj38".into(),
          params: vec![Type::Field, Type::Field, w8.clone()],
          result: w8.clone(),
          registers: 10,
          code: vec![Instruction::Fail { message: "proj38 fallback".into() }],
        },
        Function {
          name: "BytesPrim::blake3_hash_proj39".into(),
          params: vec![Type::Field, Type::Field, Type::Field, w8.clone()],
          result: w8.clone(),
          registers: 11,
          code: vec![Instruction::Fail { message: "proj39 fallback".into() }],
        },
        Function {
          name: "BytesPrim::blake3_hash_proj".into(),
          params: vec![
            Type::Field,
            Type::Field,
            Type::Field,
            Type::Field,
            w8.clone(),
          ],
          result: w8.clone(),
          registers: 12,
          code: vec![Instruction::Fail { message: "proj fallback".into() }],
        },
      ],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![
        Entry {
          name: "leaf33".into(),
          function: 0,
          inputs: vec![io_w8.clone()],
          output: Some(io_w8.clone()),
        },
        Entry {
          name: "node65".into(),
          function: 1,
          inputs: vec![io_w8.clone(), io_w8.clone()],
          output: Some(io_w8.clone()),
        },
        Entry {
          name: "proj38".into(),
          function: 2,
          inputs: vec![IoType::Field, IoType::Field, io_w8.clone()],
          output: Some(io_w8.clone()),
        },
        Entry {
          name: "proj39".into(),
          function: 3,
          inputs: vec![
            IoType::Field,
            IoType::Field,
            IoType::Field,
            io_w8.clone(),
          ],
          output: Some(io_w8.clone()),
        },
        Entry {
          name: "proj".into(),
          function: 4,
          inputs: vec![
            IoType::Field,
            IoType::Field,
            IoType::Field,
            IoType::Field,
            io_w8.clone(),
          ],
          output: Some(io_w8),
        },
      ],
    }
    .check()
    .unwrap();
    let plan = DemandPlan::prepare(&prog, &[]);
    assert_eq!(plan.intercept_count(), 5);
    let hints = prog.prepare_hints(&[]).unwrap();

    let a_bytes: [u8; 32] =
      std::array::from_fn(|i| u8::try_from(i + 1).unwrap());
    let b_bytes: [u8; 32] =
      std::array::from_fn(|i| u8::try_from(100 + i).unwrap());
    let to_words = |bs: &[u8; 32]| -> Vec<u64> {
      (0..8)
        .map(|i| {
          u64::from(u32::from_le_bytes([
            bs[i * 4],
            bs[i * 4 + 1],
            bs[i * 4 + 2],
            bs[i * 4 + 3],
          ]))
        })
        .collect()
    };
    let a_words = to_words(&a_bytes);
    let b_words = to_words(&b_bytes);

    let mut leaf_in = vec![0u8];
    leaf_in.extend_from_slice(&a_bytes);
    let got_leaf =
      hints.execute_demand("leaf33", a_words.clone(), &plan).unwrap();
    assert_eq!(got_leaf.output, blake3_words(&leaf_in));
    assert_eq!(got_leaf.stats.intercept_hits, 1);

    let mut node_in = vec![1u8];
    node_in.extend_from_slice(&a_bytes);
    node_in.extend_from_slice(&b_bytes);
    let mut node_args = a_words.clone();
    node_args.extend_from_slice(&b_words);
    let got_node = hints.execute_demand("node65", node_args, &plan).unwrap();
    assert_eq!(got_node.output, blake3_words(&node_in));

    let mut proj38_in = vec![7u8, 3u8];
    proj38_in.extend_from_slice(&a_bytes);
    proj38_in.extend_from_slice(&[0u8; 4]);
    let mut p38_args = vec![7, 3];
    p38_args.extend_from_slice(&a_words);
    let got_p38 = hints.execute_demand("proj38", p38_args, &plan).unwrap();
    assert_eq!(got_p38.output, blake3_words(&proj38_in));

    let mut proj39_in = vec![4u8, 5u8, 9u8];
    proj39_in.extend_from_slice(&a_bytes);
    proj39_in.extend_from_slice(&[0u8; 4]);
    let mut p39_args = vec![4, 5, 9];
    p39_args.extend_from_slice(&a_words);
    let got_p39 = hints.execute_demand("proj39", p39_args, &plan).unwrap();
    assert_eq!(got_p39.output, blake3_words(&proj39_in));

    let mut p0_args = vec![7, 3, 0, 0];
    p0_args.extend_from_slice(&a_words);
    assert_eq!(
      hints.execute_demand("proj", p0_args, &plan).unwrap().output,
      blake3_words(&proj38_in)
    );
    let mut p1_args = vec![4, 5, 1, 9];
    p1_args.extend_from_slice(&a_words);
    assert_eq!(
      hints.execute_demand("proj", p1_args, &plan).unwrap().output,
      blake3_words(&proj39_in)
    );

    let mut bad_args = vec![4, 5, 2, 9];
    bad_args.extend_from_slice(&a_words);
    let err = hints.execute_demand("proj", bad_args, &plan).unwrap_err();
    assert_eq!(err.message, "proj fallback");
  }

  #[test]
  fn io_read_stream_and_hash_blocks_compress_layer_roundtrip_multi_chunk() {
    let stream_enum = Type::Enum { name: "Lists::Node<Field>".into() };
    let stream_ptr = Type::Ptr { target: Box::new(stream_enum.clone()) };
    let layer_enum = Type::Enum { name: "Blake3::LayerNode".into() };
    let layer_ptr = Type::Ptr { target: Box::new(layer_enum.clone()) };
    let u64_ty = Type::Tuple { items: vec![Type::Field; 8] };
    let u64_ptr = Type::Ptr { target: Box::new(u64_ty.clone()) };
    let cv_ty = Type::Tuple { items: vec![Type::Field; 32] };
    let cv_ptr = Type::Ptr { target: Box::new(cv_ty.clone()) };
    let io_cv = IoType::Tuple { items: vec![IoType::Field; 32] };

    let mut main_code = Vec::new();
    main_code.push(Instruction::Call {
      function: 0,
      args: vec![0, 1, 2],
      dest: vec![3],
    });
    main_code.push(Instruction::Literal { dest: 4, value: 0 });
    main_code.push(Instruction::Store {
      r#type: u64_ty.clone(),
      value: vec![4; 8],
      dest: 5,
    });
    for (i, &b) in BLAKE3_IV_BYTES.iter().enumerate() {
      main_code.push(Instruction::Literal { dest: 6 + i, value: u64::from(b) });
    }
    main_code.push(Instruction::Store {
      r#type: cv_ty.clone(),
      value: (6..38).collect(),
      dest: 38,
    });
    main_code.push(Instruction::Literal { dest: 39, value: 1 });
    let mut nil_vals = vec![39];
    nil_vals.extend(std::iter::repeat_n(4, 33));
    main_code.push(Instruction::Store {
      r#type: layer_enum.clone(),
      value: nil_vals,
      dest: 40,
    });
    main_code.push(Instruction::Call {
      function: 1,
      args: vec![3, 4, 5, 38, 40],
      dest: vec![41],
    });
    main_code.push(Instruction::Call {
      function: 2,
      args: vec![41],
      dest: (42..74).collect(),
    });
    main_code.push(Instruction::Ret { value: (42..74).collect() });

    let prog = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      enums: vec![
        Enum {
          name: "Lists::Node<Field>".into(),
          constructors: vec![
            Constructor {
              name: "Cons".into(),
              fields: vec![Type::Field, stream_ptr.clone()],
            },
            Constructor { name: "Nil".into(), fields: vec![] },
          ],
        },
        Enum {
          name: "Blake3::LayerNode".into(),
          constructors: vec![
            Constructor {
              name: "Push".into(),
              fields: vec![layer_ptr.clone(), cv_ty.clone()],
            },
            Constructor { name: "Nil".into(), fields: vec![] },
          ],
        },
      ],
      functions: vec![
        Function {
          name: "IxVMIO::read_byte_stream".into(),
          params: vec![Type::Field, Type::Field, Type::Field],
          result: stream_ptr.clone(),
          registers: 8,
          code: vec![
            Instruction::Hint {
              channel: "ixvm.io.read".into(),
              r#type: Type::Field,
              key_type: Type::Tuple { items: vec![Type::Field; 2] },
              key: vec![0, 1],
              dest: vec![3],
            },
            Instruction::Literal { dest: 4, value: 1 },
            Instruction::Literal { dest: 5, value: 0 },
            Instruction::Store {
              r#type: stream_enum,
              value: vec![4, 5, 5],
              dest: 6,
            },
            Instruction::Fail { message: "read_byte_stream fallback".into() },
          ],
        },
        Function {
          name: "Blake3::hash_blocks".into(),
          params: vec![
            stream_ptr,
            Type::Field,
            u64_ptr,
            cv_ptr,
            layer_ptr.clone(),
          ],
          result: layer_ptr.clone(),
          registers: 5,
          code: vec![Instruction::Fail {
            message: "hash_blocks fallback".into(),
          }],
        },
        Function {
          name: "Blake3::compress_layer".into(),
          params: vec![layer_ptr],
          result: cv_ty,
          registers: 1,
          code: vec![Instruction::Fail {
            message: "compress_layer fallback".into(),
          }],
        },
        Function {
          name: "main".into(),
          params: vec![Type::Field, Type::Field, Type::Field],
          result: Type::Tuple { items: vec![Type::Field; 32] },
          registers: 74,
          code: main_code,
        },
      ],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "main".into(),
        function: 3,
        inputs: vec![IoType::Field, IoType::Field, IoType::Field],
        output: Some(io_cv),
      }],
    }
    .check()
    .unwrap();

    let field = prog.field();
    let payload: Vec<u8> = (0..2500usize)
      .map(|i| u8::try_from((i * 31 + 7) % 256).unwrap())
      .collect();
    let mut builder = AdviceBuilder::new(field).unwrap();
    builder.push_bytes(2, &[0], &payload).unwrap();
    let advice: Advice<_> = builder.finish();
    let mut channels = HintChannels::new();
    advice.register_read::<1>("ixvm.io.read", true, &mut channels).unwrap();
    let hints = prog.prepare_hint_channels(&[], &channels).unwrap();
    let plan = DemandPlan::prepare(&prog, &[]);
    assert_eq!(plan.intercept_count(), 3);

    for (off, len) in [
      (0usize, 0usize),
      (0, 1),
      (5, 33),
      (10, 64),
      (3, 65),
      (0, 1024),
      (7, 2049),
    ] {
      let res = hints
        .execute_demand("main", vec![2, off as u64, len as u64], &plan)
        .unwrap();
      let expected: Vec<u64> = blake3::hash(&payload[off..off + len])
        .as_bytes()
        .iter()
        .map(|&b| u64::from(b))
        .collect();
      assert_eq!(
        res.output,
        expected,
        "mismatch for slice {off}..{}",
        off + len
      );
      assert_eq!(res.stats.intercept_hits, 3);
      assert_eq!(res.stats.intercept_fallbacks, 0);
      assert_eq!(res.queries.callable_rows(0), Some(0));
      assert_eq!(res.queries.callable_rows(1), Some(0));
      assert_eq!(res.queries.callable_rows(2), Some(0));
    }
  }

  #[test]
  fn codec_bytes_container_and_word_intercepts_roundtrip_exact() {
    let stream_enum = Type::Enum { name: "Lists::Node<Field>".into() };
    let stream_ptr = Type::Ptr { target: Box::new(stream_enum.clone()) };
    let w4 = Type::Tuple { items: vec![Type::Field; 4] };
    let w8 = Type::Tuple { items: vec![Type::Field; 8] };
    let io_w4 = IoType::Tuple { items: vec![IoType::Field; 4] };
    let io_w8 = IoType::Tuple { items: vec![IoType::Field; 8] };

    // Entry 0 (`tag0_roundtrip(v)`): write_tag0(v, Nil) -> read_tag0 -> (ok, lo, hi)
    // Entry 1 (`tag4_roundtrip(flag, v)`): write_tag4(flag, v, Nil) -> read_tag4 -> (ok, flag, lo, hi)
    // Entry 2 (`crumbs_and_eq(b, a0..a7, b0..b7)`): byte_crumbs4(b), digest_words_eq(a, b), u32_lt(a0, b0)
    // Entry 3 (`addr32_and_slice(d0..d7)`): digest_to_stream(d) -> read_addr32 -> (ok, w0..w7)
    // Entry 4 (`u64_ops(a0..a7, b0..b7)`): u64_add -> (sum, carry)
    let prog = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      enums: vec![Enum {
        name: "Lists::Node<Field>".into(),
        constructors: vec![
          Constructor {
            name: "Cons".into(),
            fields: vec![Type::Field, stream_ptr.clone()],
          },
          Constructor { name: "Nil".into(), fields: vec![] },
        ],
      }],
      tables: vec![],
      maps: vec![],
      functions: vec![
        // 0: IxCodec::write_tag0
        Function {
          name: "IxCodec::write_tag0".into(),
          params: vec![Type::Field, stream_ptr.clone()],
          result: stream_ptr.clone(),
          registers: 4,
          code: vec![
            Instruction::Literal { dest: 2, value: 1 },
            Instruction::Literal { dest: 3, value: 0 },
            Instruction::Store {
              r#type: stream_enum.clone(),
              value: vec![2, 3, 3],
              dest: 2,
            },
            Instruction::Fail { message: "write_tag0 fallback".into() },
          ],
        },
        // 1: IxCodec::read_tag0
        Function {
          name: "IxCodec::read_tag0".into(),
          params: vec![stream_ptr.clone()],
          result: Type::Tuple {
            items: vec![
              Type::Field,
              Type::Field,
              Type::Field,
              stream_ptr.clone(),
            ],
          },
          registers: 1,
          code: vec![Instruction::Fail {
            message: "read_tag0 fallback".into(),
          }],
        },
        // 2: IxCodec::write_tag4
        Function {
          name: "IxCodec::write_tag4".into(),
          params: vec![Type::Field, Type::Field, stream_ptr.clone()],
          result: stream_ptr.clone(),
          registers: 3,
          code: vec![Instruction::Fail {
            message: "write_tag4 fallback".into(),
          }],
        },
        // 3: IxCodec::read_tag4
        Function {
          name: "IxCodec::read_tag4".into(),
          params: vec![stream_ptr.clone()],
          result: Type::Tuple {
            items: vec![
              Type::Field,
              Type::Field,
              Type::Field,
              Type::Field,
              stream_ptr.clone(),
            ],
          },
          registers: 1,
          code: vec![Instruction::Fail {
            message: "read_tag4 fallback".into(),
          }],
        },
        // 4: BytesPrim::byte_crumbs4
        Function {
          name: "BytesPrim::byte_crumbs4".into(),
          params: vec![Type::Field],
          result: w4.clone(),
          registers: 1,
          code: vec![Instruction::Fail { message: "crumbs fallback".into() }],
        },
        // 5: BytesPrim::digest_words_eq
        Function {
          name: "BytesPrim::digest_words_eq".into(),
          params: vec![w8.clone(), w8.clone()],
          result: Type::Field,
          registers: 16,
          code: vec![Instruction::Fail { message: "eq fallback".into() }],
        },
        // 6: UInt32::less_than_fields
        Function {
          name: "UInt32::less_than_fields".into(),
          params: vec![Type::Field, Type::Field],
          result: Type::Field,
          registers: 2,
          code: vec![Instruction::Fail { message: "u32_lt fallback".into() }],
        },
        // 7: BytesPrim::digest_to_stream
        Function {
          name: "BytesPrim::digest_to_stream".into(),
          params: vec![w8.clone()],
          result: stream_ptr.clone(),
          registers: 8,
          code: vec![Instruction::Fail { message: "d2s fallback".into() }],
        },
        // 8: IxCodec::read_addr32
        Function {
          name: "IxCodec::read_addr32".into(),
          params: vec![stream_ptr.clone()],
          result: Type::Tuple {
            items: vec![Type::Field, w8.clone(), stream_ptr.clone()],
          },
          registers: 1,
          code: vec![Instruction::Fail { message: "addr32 fallback".into() }],
        },
        // 9: UInt64::add
        Function {
          name: "UInt64::add".into(),
          params: vec![w8.clone(), w8.clone()],
          result: Type::Tuple { items: vec![w8.clone(), Type::Field] },
          registers: 16,
          code: vec![Instruction::Fail { message: "u64_add fallback".into() }],
        },
        // 10: tag0_roundtrip(v) -> (ok, lo, hi)
        Function {
          name: "tag0_roundtrip".into(),
          params: vec![Type::Field],
          result: Type::Tuple { items: vec![Type::Field; 3] },
          registers: 8,
          code: vec![
            Instruction::Literal { dest: 1, value: 1 },
            Instruction::Literal { dest: 2, value: 0 },
            Instruction::Store {
              r#type: stream_enum.clone(),
              value: vec![1, 2, 2],
              dest: 3,
            },
            Instruction::Call { function: 0, args: vec![0, 3], dest: vec![4] },
            Instruction::Call {
              function: 1,
              args: vec![4],
              dest: vec![5, 6, 7, 3],
            },
            Instruction::Ret { value: vec![5, 6, 7] },
          ],
        },
        // 11: tag4_roundtrip(flag, v) -> (ok, flag, lo, hi)
        Function {
          name: "tag4_roundtrip".into(),
          params: vec![Type::Field, Type::Field],
          result: w4.clone(),
          registers: 10,
          code: vec![
            Instruction::Literal { dest: 2, value: 1 },
            Instruction::Literal { dest: 3, value: 0 },
            Instruction::Store {
              r#type: stream_enum,
              value: vec![2, 3, 3],
              dest: 4,
            },
            Instruction::Call {
              function: 2,
              args: vec![0, 1, 4],
              dest: vec![5],
            },
            Instruction::Call {
              function: 3,
              args: vec![5],
              dest: vec![6, 7, 8, 9, 4],
            },
            Instruction::Ret { value: vec![6, 7, 8, 9] },
          ],
        },
        // 12: addr32_roundtrip(d0..d7) -> (ok, w0..w7)
        Function {
          name: "addr32_roundtrip".into(),
          params: vec![w8.clone()],
          result: Type::Tuple { items: vec![Type::Field, w8.clone()] },
          registers: 19,
          code: vec![
            Instruction::Call {
              function: 7,
              args: (0..8).collect(),
              dest: vec![8],
            },
            Instruction::Call {
              function: 8,
              args: vec![8],
              dest: (9..19).collect(),
            },
            Instruction::Ret { value: (9..18).collect() },
          ],
        },
      ],
      entries: vec![
        Entry {
          name: "tag0_roundtrip".into(),
          function: 10,
          inputs: vec![IoType::Field],
          output: Some(IoType::Tuple { items: vec![IoType::Field; 3] }),
        },
        Entry {
          name: "tag4_roundtrip".into(),
          function: 11,
          inputs: vec![IoType::Field, IoType::Field],
          output: Some(io_w4.clone()),
        },
        Entry {
          name: "crumbs".into(),
          function: 4,
          inputs: vec![IoType::Field],
          output: Some(io_w4),
        },
        Entry {
          name: "digest_eq".into(),
          function: 5,
          inputs: vec![io_w8.clone(), io_w8.clone()],
          output: Some(IoType::Field),
        },
        Entry {
          name: "u32_lt".into(),
          function: 6,
          inputs: vec![IoType::Field, IoType::Field],
          output: Some(IoType::Field),
        },
        Entry {
          name: "addr32_roundtrip".into(),
          function: 12,
          inputs: vec![io_w8.clone()],
          output: Some(IoType::Tuple {
            items: vec![IoType::Field, io_w8.clone()],
          }),
        },
        Entry {
          name: "u64_add".into(),
          function: 9,
          inputs: vec![io_w8.clone(), io_w8.clone()],
          output: Some(IoType::Tuple { items: vec![io_w8, IoType::Field] }),
        },
      ],
    }
    .check()
    .unwrap();

    let plan = DemandPlan::prepare(&prog, &[]);
    assert_eq!(plan.intercept_count(), 10);
    let hints = prog.prepare_hints(&[]).unwrap();

    // Test every TagN(0) rung (1-, 2-, 3-, 4-, 5-, and 9-byte rungs).
    for v in [
      0u64,
      127,
      128,
      16_511,
      16_512,
      82_047,
      82_048,
      16_859_263,
      16_859_264,
      4_311_826_559,
      4_311_826_560,
      U56_LIMIT - 1,
    ] {
      let res = hints.execute_demand("tag0_roundtrip", vec![v], &plan).unwrap();
      assert_eq!(res.output, vec![1, v, 0], "tag0 mismatch for {v}");
      assert_eq!(res.stats.intercept_hits, 2);
      assert_eq!(res.stats.intercept_fallbacks, 0);
    }

    // Test every TagN(4) rung and flags 0..15.
    for (flag, v) in [
      (0u64, 0u64),
      (5, 7),
      (15, 8),
      (3, 1_031),
      (7, 1_032),
      (9, 66_568),
      (11, 16_843_784),
      (14, 4_311_811_080),
      (15, U56_LIMIT - 1),
    ] {
      let res =
        hints.execute_demand("tag4_roundtrip", vec![flag, v], &plan).unwrap();
      assert_eq!(
        res.output,
        vec![1, flag, v, 0],
        "tag4 mismatch ({flag}, {v})"
      );
    }

    // byte_crumbs4 exactness for all 256 byte values.
    for b in 0..=255u64 {
      let res = hints.execute_demand("crumbs", vec![b], &plan).unwrap();
      assert_eq!(
        res.output,
        vec![b & 3, (b >> 2) & 3, (b >> 4) & 3, (b >> 6) & 3]
      );
    }

    // digest_words_eq, u32_lt, addr32_roundtrip, u64_add.
    let w: Vec<u64> =
      vec![0x0102_0304, 0x1122_3344, 5, 6, 7, 8, 9, 0xffff_fffe];
    let mut eq_args = w.clone();
    eq_args.extend_from_slice(&w);
    assert_eq!(
      hints.execute_demand("digest_eq", eq_args, &plan).unwrap().output,
      vec![1]
    );
    let mut neq_args = w.clone();
    neq_args.extend_from_slice(&w);
    neq_args[15] = 0;
    assert_eq!(
      hints.execute_demand("digest_eq", neq_args, &plan).unwrap().output,
      vec![0]
    );

    assert_eq!(
      hints.execute_demand("u32_lt", vec![10, 20], &plan).unwrap().output,
      vec![1]
    );
    assert_eq!(
      hints.execute_demand("u32_lt", vec![20, 20], &plan).unwrap().output,
      vec![0]
    );

    let mut expected_addr = vec![1u64];
    expected_addr.extend_from_slice(&w);
    assert_eq!(
      hints.execute_demand("addr32_roundtrip", w, &plan).unwrap().output,
      expected_addr
    );

    let a_u64 = u64::MAX - 5;
    let b_u64 = 12u64;
    let add_args: Vec<u64> = a_u64
      .to_le_bytes()
      .into_iter()
      .chain(b_u64.to_le_bytes())
      .map(u64::from)
      .collect();
    let (sum, carry) = a_u64.overflowing_add(b_u64);
    let mut expected_add: Vec<u64> =
      sum.to_le_bytes().into_iter().map(u64::from).collect();
    expected_add.push(u64::from(carry));
    assert_eq!(
      hints.execute_demand("u64_add", add_args, &plan).unwrap().output,
      expected_add
    );
  }

  #[test]
  fn retained_multiplicities_exact_while_non_reaching_low_hit_table_evicts() {
    let prog = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      enums: vec![],
      tables: vec![],
      maps: vec![],
      functions: vec![
        Function {
          name: "locator_fn".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 3,
          code: vec![
            Instruction::Literal { dest: 1, value: 1 },
            Instruction::Binary {
              dest: 2,
              operator: BinOp::Add,
              left: 0,
              right: 1,
            },
            Instruction::Ret { value: vec![2] },
          ],
        },
        Function {
          name: "oneshot_fn".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 3,
          code: vec![
            Instruction::Literal { dest: 1, value: 7 },
            Instruction::Binary {
              dest: 2,
              operator: BinOp::Add,
              left: 0,
              right: 1,
            },
            Instruction::Ret { value: vec![2] },
          ],
        },
        Function {
          name: "main".into(),
          params: vec![Type::Field, Type::Field],
          result: Type::Field,
          registers: 10,
          code: vec![
            Instruction::Branch { tests: vec![(0, 0)], otherwise: 2 },
            Instruction::Ret { value: vec![1] },
            Instruction::Call { function: 1, args: vec![0], dest: vec![2] },
            Instruction::Literal { dest: 3, value: 0 },
            Instruction::Call { function: 0, args: vec![3], dest: vec![4] },
            Instruction::Binary {
              dest: 5,
              operator: BinOp::Add,
              left: 1,
              right: 2,
            },
            Instruction::Binary {
              dest: 6,
              operator: BinOp::Add,
              left: 5,
              right: 4,
            },
            Instruction::Literal { dest: 7, value: 1 },
            Instruction::Binary {
              dest: 8,
              operator: BinOp::Sub,
              left: 0,
              right: 7,
            },
            Instruction::Call { function: 2, args: vec![8, 6], dest: vec![9] },
            Instruction::Ret { value: vec![9] },
          ],
        },
      ],
      entries: vec![Entry {
        name: "main".into(),
        function: 2,
        inputs: vec![IoType::Field, IoType::Field],
        output: Some(IoType::Field),
      }],
    }
    .check()
    .unwrap();

    let hints = prog.prepare_hints(&[]).unwrap();
    let plan = DemandPlan::prepare(&prog, &[0]);
    assert_eq!(plan.retained_reach_count(), 2);

    let full = hints.execute("main", vec![2500, 0]).unwrap();
    let demand = hints.execute_demand("main", vec![2500, 0], &plan).unwrap();

    assert_eq!(demand.output, full.output);
    let full_loc: Vec<_> = full
      .queries
      .callable_iter(0)
      .map(|(a, o)| (a.into_owned(), o.output.into_owned(), o.multiplicity))
      .collect();
    let demand_loc: Vec<_> = demand
      .queries
      .callable_iter(0)
      .map(|(a, o)| (a.into_owned(), o.output.into_owned(), o.multiplicity))
      .collect();
    assert_eq!(demand_loc, full_loc);
    assert_eq!(demand_loc[0].2, 2500);
    assert_eq!(full.queries.callable_rows(1), Some(2500));
    assert_eq!(
      demand.queries.callable_rows(1),
      Some(2500 - ADAPTIVE_EVICT_ROWS)
    );
    assert_eq!(demand.stats.evicted_tables, 1);

    let pool_full = crate::budget::RecordPool::new(1 << 24, 8);
    let res_full = pool_full.try_admit().unwrap().unwrap();
    let _full_res =
      hints.execute_reserved("main", vec![2500, 0], &res_full).unwrap();
    let pool_dem = crate::budget::RecordPool::new(1 << 24, 8);
    let res_dem = pool_dem.try_admit().unwrap().unwrap();
    let dem_res = hints
      .execute_demand_reserved("main", vec![2500, 0], &plan, &res_dem)
      .unwrap();
    assert_eq!(dem_res.output, full.output);
    assert!(
      res_dem.bytes() < res_full.bytes(),
      "demand reservation ({}) should be below full reservation ({})",
      res_dem.bytes(),
      res_full.bytes()
    );
  }

  #[test]
  fn demand_deep_active_memo_adaptive_evicts_and_drains_cleanly() {
    // fn 0: retained locator leaf
    // fn 1: deep non-TCO countdown (MemoAdaptive, stays active > 0 during full
    //       descent past ADAPTIVE_EVICT_ACTIVE_ROWS)
    // fn 2: entry calling fn 1 twice and fn 0 once
    let prog = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      enums: vec![],
      tables: vec![],
      maps: vec![],
      functions: vec![
        Function {
          name: "retained_leaf".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 1,
          code: vec![Instruction::Ret { value: vec![0] }],
        },
        Function {
          name: "deep_countdown".into(),
          params: vec![Type::Field, Type::Field],
          result: Type::Field,
          registers: 6,
          code: vec![
            Instruction::Branch { tests: vec![(0, 0)], otherwise: 2 },
            Instruction::Ret { value: vec![1] },
            Instruction::Literal { dest: 2, value: 1 },
            Instruction::Binary {
              dest: 3,
              operator: BinOp::Sub,
              left: 0,
              right: 2,
            },
            Instruction::Binary {
              dest: 4,
              operator: BinOp::Add,
              left: 1,
              right: 2,
            },
            Instruction::Call { function: 1, args: vec![3, 4], dest: vec![5] },
            Instruction::Ret { value: vec![5] },
          ],
        },
        Function {
          name: "main".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 5,
          code: vec![
            Instruction::Literal { dest: 1, value: 0 },
            Instruction::Call { function: 1, args: vec![0, 1], dest: vec![2] },
            Instruction::Call { function: 1, args: vec![0, 2], dest: vec![3] },
            Instruction::Call { function: 0, args: vec![3], dest: vec![4] },
            Instruction::Ret { value: vec![4] },
          ],
        },
      ],
      entries: vec![Entry {
        name: "main".into(),
        function: 2,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    }
    .check()
    .unwrap();

    let depth = (ADAPTIVE_EVICT_ACTIVE_ROWS + 512) as u64;
    let hints = prog.prepare_hints(&[]).unwrap();
    let plan = DemandPlan::prepare(&prog, &[0]);

    let full = hints.execute("main", vec![depth]).unwrap();
    let demand = hints.execute_demand("main", vec![depth], &plan).unwrap();

    assert_eq!(demand.output, full.output);
    assert_eq!(demand.output, vec![depth * 2]);
    let remaining = demand.queries.callable_rows(1).unwrap();
    assert!(
      remaining < ADAPTIVE_EVICT_ROWS,
      "bounded window should retain < {ADAPTIVE_EVICT_ROWS} rows, \
       got {remaining}"
    );
    assert_eq!(demand.stats.evicted_tables, 2);
  }

  #[test]
  fn memo_adaptive_clear_preserves_dag_memoization_after_low_hit_stream() {
    // fn 0: retained leaf
    // fn 1: MemoAdaptive worker supporting:
    //   mode=0: unique leaf (`n + 1`), clears every ADAPTIVE_EVICT_ROWS
    //   mode=1: shared binary DAG (`f(0)=1`, `f(n)=f(n-1)+f(n-1)` == 2^n)
    //   mode=2: deep active descent past ADAPTIVE_EVICT_ACTIVE_ROWS that runs
    //           `mode=1, n=45` at the bottom while outer frames remain active
    // fn 2: loop driving 20,000 unique mode=0 calls into fn 1
    // fn 3: entry running 20k unique calls, then d=45 DAG, then 17k active
    //       descent + d=45 DAG, passing final sum through retained fn 0.
    let prog = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      enums: vec![],
      tables: vec![],
      maps: vec![],
      functions: vec![
        Function {
          name: "retained_leaf".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 1,
          code: vec![Instruction::Ret { value: vec![0] }],
        },
        Function {
          name: "adaptive_dag".into(),
          params: vec![Type::Field, Type::Field],
          result: Type::Field,
          registers: 8,
          code: vec![
            // 0: mode == 0 -> unique leaf
            Instruction::Branch { tests: vec![(0, 0)], otherwise: 4 },
            Instruction::Literal { dest: 2, value: 1 },
            Instruction::Binary {
              dest: 3,
              operator: BinOp::Add,
              left: 1,
              right: 2,
            },
            Instruction::Ret { value: vec![3] },
            // 4: mode == 1 -> binary DAG f(n) = f(n-1) + f(n-1)
            Instruction::Branch { tests: vec![(0, 1)], otherwise: 14 },
            Instruction::Branch { tests: vec![(1, 0)], otherwise: 8 },
            Instruction::Literal { dest: 2, value: 1 },
            Instruction::Ret { value: vec![2] },
            Instruction::Literal { dest: 2, value: 1 },
            Instruction::Binary {
              dest: 3,
              operator: BinOp::Sub,
              left: 1,
              right: 2,
            },
            Instruction::Call { function: 1, args: vec![0, 3], dest: vec![4] },
            Instruction::Call { function: 1, args: vec![0, 3], dest: vec![5] },
            Instruction::Binary {
              dest: 6,
              operator: BinOp::Add,
              left: 4,
              right: 5,
            },
            Instruction::Ret { value: vec![6] },
            // 14: mode == 2 -> deep active descent then d=45 DAG at bottom
            Instruction::Branch { tests: vec![(1, 0)], otherwise: 19 },
            Instruction::Literal { dest: 2, value: 1 },
            Instruction::Literal { dest: 3, value: 45 },
            Instruction::Call { function: 1, args: vec![2, 3], dest: vec![4] },
            Instruction::Ret { value: vec![4] },
            Instruction::Literal { dest: 2, value: 1 },
            Instruction::Binary {
              dest: 3,
              operator: BinOp::Sub,
              left: 1,
              right: 2,
            },
            Instruction::Call { function: 1, args: vec![0, 3], dest: vec![4] },
            Instruction::Ret { value: vec![4] },
          ],
        },
        Function {
          name: "unique_loop".into(),
          params: vec![Type::Field, Type::Field],
          result: Type::Field,
          registers: 8,
          code: vec![
            Instruction::Branch { tests: vec![(0, 0)], otherwise: 2 },
            Instruction::Ret { value: vec![1] },
            Instruction::Literal { dest: 2, value: 0 },
            Instruction::Call { function: 1, args: vec![2, 0], dest: vec![3] },
            Instruction::Binary {
              dest: 4,
              operator: BinOp::Add,
              left: 1,
              right: 3,
            },
            Instruction::Literal { dest: 5, value: 1 },
            Instruction::Binary {
              dest: 6,
              operator: BinOp::Sub,
              left: 0,
              right: 5,
            },
            Instruction::Call { function: 2, args: vec![6, 4], dest: vec![7] },
            Instruction::Ret { value: vec![7] },
          ],
        },
        Function {
          name: "main".into(),
          params: vec![Type::Field, Type::Field, Type::Field],
          result: Type::Field,
          registers: 12,
          code: vec![
            Instruction::Literal { dest: 3, value: 0 },
            Instruction::Call { function: 2, args: vec![0, 3], dest: vec![4] },
            Instruction::Literal { dest: 5, value: 1 },
            Instruction::Call { function: 1, args: vec![5, 1], dest: vec![6] },
            Instruction::Literal { dest: 7, value: 2 },
            Instruction::Call { function: 1, args: vec![7, 2], dest: vec![8] },
            Instruction::Binary {
              dest: 9,
              operator: BinOp::Add,
              left: 6,
              right: 8,
            },
            Instruction::Binary {
              dest: 10,
              operator: BinOp::Add,
              left: 9,
              right: 4,
            },
            Instruction::Call { function: 0, args: vec![10], dest: vec![11] },
            Instruction::Ret { value: vec![11] },
          ],
        },
      ],
      entries: vec![Entry {
        name: "main".into(),
        function: 3,
        inputs: vec![IoType::Field, IoType::Field, IoType::Field],
        output: Some(IoType::Field),
      }],
    }
    .check()
    .unwrap();

    let unique_calls: u64 = 20_000;
    let dag_depth: u64 = 45;
    let active_depth: u64 = (ADAPTIVE_EVICT_ACTIVE_ROWS + 616) as u64;
    let hints = prog.prepare_hints(&[]).unwrap();
    let plan = DemandPlan::prepare(&prog, &[0]);

    let full = hints
      .execute("main", vec![unique_calls, dag_depth, active_depth])
      .unwrap();
    let start = std::time::Instant::now();
    let demand = hints
      .execute_demand(
        "main",
        vec![unique_calls, dag_depth, active_depth],
        &plan,
      )
      .unwrap();
    let elapsed = start.elapsed();

    // unique_loop sums (i + 1) for i = 1..=20_000 = 20_000 * 20_003 / 2.
    let expected_unique_sum = unique_calls * (unique_calls + 3) / 2;
    let expected = expected_unique_sum + (1u64 << dag_depth) * 2;
    assert_eq!(demand.output, vec![expected]);
    assert_eq!(demand.output, full.output);
    assert!(
      elapsed < std::time::Duration::from_secs(5),
      "d={dag_depth} shared binary DAG after 20k unique calls took {elapsed:?}"
    );
    assert!(
      demand.stats.evicted_tables >= 10,
      "expected bounded clears across 20k unique + 17k active calls, got {}",
      demand.stats.evicted_tables
    );
    let retained_rows = demand.queries.callable_rows(1).unwrap();
    assert!(
      retained_rows <= ADAPTIVE_EVICT_ACTIVE_ROWS,
      "MemoAdaptive table should stay bounded, got {retained_rows}"
    );
  }

  #[test]
  fn no_memo_tail_call_200k_runs_on_tiny_stack_and_matches_instructions() {
    // fn 0: sum_loop(n, acc) = if n == 0 then acc else sum_loop(n - 1, acc + n)
    let prog = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      enums: vec![],
      tables: vec![],
      maps: vec![],
      functions: vec![Function {
        name: "sum_loop".into(),
        params: vec![Type::Field, Type::Field],
        result: Type::Field,
        registers: 6,
        code: vec![
          Instruction::Branch { tests: vec![(0, 0)], otherwise: 2 },
          Instruction::Ret { value: vec![1] },
          Instruction::Literal { dest: 2, value: 1 },
          Instruction::Binary {
            dest: 3,
            operator: BinOp::Sub,
            left: 0,
            right: 2,
          },
          Instruction::Binary {
            dest: 4,
            operator: BinOp::Add,
            left: 1,
            right: 0,
          },
          Instruction::Call { function: 0, args: vec![3, 4], dest: vec![5] },
          Instruction::Ret { value: vec![5] },
        ],
      }],
      entries: vec![Entry {
        name: "sum_loop".into(),
        function: 0,
        inputs: vec![IoType::Field, IoType::Field],
        output: Some(IoType::Field),
      }],
    }
    .check()
    .unwrap();

    let hints = prog.prepare_hints(&[]).unwrap();
    let mut plan = DemandPlan::prepare(&prog, &[]);
    plan.mark_no_memo(0);

    // Exact instruction count & output parity vs non-TCO oracle at n = 500.
    let full = hints.execute("sum_loop", vec![500, 0]).unwrap();
    let tco_500 = hints.execute_demand("sum_loop", vec![500, 0], &plan).unwrap();
    assert_eq!(tco_500.output, full.output);
    assert_eq!(tco_500.instructions, full.instructions);

    // 200,000 tail calls on a tiny 256 KiB stack with max_frame_depth = 4 and
    // a tiny 64 KiB RecordPool budget: proves strictly O(1) frame & stack usage.
    let n: u64 = 200_000;
    let expected = n * (n + 1) / 2;
    let result = std::thread::Builder::new()
      .stack_size(256 * 1024)
      .spawn(move || {
        let hints = prog.prepare_hints(&[]).unwrap();
        let mut plan = DemandPlan::prepare(&prog, &[]);
        plan.mark_no_memo(0);
        let pool = crate::budget::RecordPool::new(64 * 1024, 1);
        let reservation = pool.try_admit().unwrap().unwrap();
        let exec = execute_demand_with_max_depth(
          &hints,
          "sum_loop",
          vec![n, 0],
          &plan,
          Some(&reservation),
          4,
        )
        .unwrap();
        (exec.output, exec.instructions, exec.queries.callable_rows(0))
      })
      .unwrap()
      .join()
      .unwrap();
    assert_eq!(result.0, vec![expected]);
    // Per iteration: Branch(1) + Lit(1) + Sub(1) + Add(1) + Call(1) + Ret(1) = 6;
    // base case: Branch(1) + Ret(1) = 2.
    assert_eq!(result.1, n * 6 + 2);
    assert_eq!(result.2, Some(0));
  }

  #[test]
  fn no_memo_mutual_tail_call_200k_with_different_reg_counts() {
    // fn 0 (12 regs): even(n, acc) -> if n == 0 then acc else odd(n - 1, acc + 1)
    // fn 1 (24 regs): odd(n, acc)  -> if n == 0 then acc else even(n - 1, acc + 2)
    let prog = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      enums: vec![],
      tables: vec![],
      maps: vec![],
      functions: vec![
        Function {
          name: "even".into(),
          params: vec![Type::Field, Type::Field],
          result: Type::Field,
          registers: 12,
          code: vec![
            Instruction::Branch { tests: vec![(0, 0)], otherwise: 2 },
            Instruction::Ret { value: vec![1] },
            Instruction::Literal { dest: 2, value: 1 },
            Instruction::Binary { dest: 3, operator: BinOp::Sub, left: 0, right: 2 },
            Instruction::Binary { dest: 4, operator: BinOp::Add, left: 1, right: 2 },
            Instruction::Call { function: 1, args: vec![3, 4], dest: vec![5] },
            Instruction::Ret { value: vec![5] },
          ],
        },
        Function {
          name: "odd".into(),
          params: vec![Type::Field, Type::Field],
          result: Type::Field,
          registers: 24,
          code: vec![
            Instruction::Branch { tests: vec![(0, 0)], otherwise: 2 },
            Instruction::Ret { value: vec![1] },
            Instruction::Literal { dest: 2, value: 1 },
            Instruction::Literal { dest: 10, value: 2 },
            Instruction::Binary { dest: 3, operator: BinOp::Sub, left: 0, right: 2 },
            Instruction::Binary { dest: 4, operator: BinOp::Add, left: 1, right: 10 },
            Instruction::Call { function: 0, args: vec![3, 4], dest: vec![20] },
            Instruction::Copy { dest: vec![23], source: vec![20] },
            Instruction::Jump { target: 9 },
            Instruction::Ret { value: vec![23] },
          ],
        },
      ],
      entries: vec![Entry {
        name: "even".into(),
        function: 0,
        inputs: vec![IoType::Field, IoType::Field],
        output: Some(IoType::Field),
      }],
    }
    .check()
    .unwrap();

    let n: u64 = 200_000;
    let res = std::thread::Builder::new()
      .stack_size(256 * 1024)
      .spawn(move || {
        let hints = prog.prepare_hints(&[]).unwrap();
        let mut plan = DemandPlan::prepare(&prog, &[]);
        plan.mark_no_memo(0);
        plan.mark_no_memo(1);
        execute_demand_with_max_depth(&hints, "even", vec![n, 0], &plan, None, 2)
          .unwrap()
          .output
      })
      .unwrap()
      .join()
      .unwrap();
    // 100,000 even steps (+1) + 100,000 odd steps (+2) = 300,000.
    assert_eq!(res, vec![300_000]);
  }

  #[test]
  fn no_memo_deep_store_build_and_collect_200k_iterative() {
    let node_enum = Type::Enum { name: "StoreNode".into() };
    let node_ptr = Type::Ptr { target: Box::new(node_enum.clone()) };
    let prog = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      enums: vec![Enum {
        name: "StoreNode".into(),
        constructors: vec![
          Constructor { name: "Nil".into(), fields: vec![] },
          Constructor {
            name: "Cons".into(),
            fields: vec![Type::Field, node_ptr.clone()],
          },
        ],
      }],
      tables: vec![],
      maps: vec![],
      functions: vec![
        // fn 0: build_list(n, head) -> tail-recursive Store builder
        Function {
          name: "build_list".into(),
          params: vec![Type::Field, node_ptr.clone()],
          result: node_ptr.clone(),
          registers: 8,
          code: vec![
            Instruction::Branch { tests: vec![(0, 0)], otherwise: 2 },
            Instruction::Ret { value: vec![1] },
            Instruction::Literal { dest: 2, value: 1 },
            Instruction::Store {
              r#type: node_enum.clone(),
              value: vec![2, 0, 1],
              dest: 3,
            },
            Instruction::Binary { dest: 4, operator: BinOp::Sub, left: 0, right: 2 },
            Instruction::Call { function: 0, args: vec![4, 3], dest: vec![5] },
            Instruction::Ret { value: vec![5] },
          ],
        },
        // fn 1: collect_list(head, acc) -> tail-recursive Load collector
        Function {
          name: "collect_list".into(),
          params: vec![node_ptr.clone(), Type::Field],
          result: Type::Field,
          registers: 8,
          code: vec![
            Instruction::Load {
              r#type: node_enum.clone(),
              pointer: 0,
              dest: vec![2, 3, 4],
            },
            Instruction::Branch { tests: vec![(2, 0)], otherwise: 3 },
            Instruction::Ret { value: vec![1] },
            Instruction::Binary { dest: 5, operator: BinOp::Add, left: 1, right: 3 },
            Instruction::Call { function: 1, args: vec![4, 5], dest: vec![6] },
            Instruction::Ret { value: vec![6] },
          ],
        },
        // fn 2: main(n) -> build_list then collect_list
        Function {
          name: "main".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 6,
          code: vec![
            Instruction::Literal { dest: 1, value: 0 },
            Instruction::Store {
              r#type: node_enum,
              value: vec![1, 1, 1],
              dest: 2,
            },
            Instruction::Call { function: 0, args: vec![0, 2], dest: vec![3] },
            Instruction::Call { function: 1, args: vec![3, 1], dest: vec![4] },
            Instruction::Ret { value: vec![4] },
          ],
        },
      ],
      entries: vec![Entry {
        name: "main".into(),
        function: 2,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    }
    .check()
    .unwrap();

    let n: u64 = 200_000;
    let expected = n * (n + 1) / 2;
    let got = std::thread::Builder::new()
      .stack_size(256 * 1024)
      .spawn(move || {
        let hints = prog.prepare_hints(&[]).unwrap();
        let mut plan = DemandPlan::prepare(&prog, &[]);
        plan.mark_no_memo(0);
        plan.mark_no_memo(1);
        plan.mark_no_memo(2);
        execute_demand_with_max_depth(&hints, "main", vec![n], &plan, None, 4)
          .unwrap()
          .output
      })
      .unwrap()
      .join()
      .unwrap();
    assert_eq!(got, vec![expected]);
  }

  #[test]
  fn no_memo_tail_call_over_8_args() {
    // 10-argument tail-recursive loop exercises the heap `arguments` buffer.
    let params = vec![Type::Field; 10];
    let io_params = vec![IoType::Field; 10];
    let prog = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      enums: vec![],
      tables: vec![],
      maps: vec![],
      functions: vec![Function {
        name: "wide_tail".into(),
        params,
        result: Type::Field,
        registers: 16,
        code: vec![
          Instruction::Branch { tests: vec![(0, 0)], otherwise: 2 },
          Instruction::Ret { value: vec![9] },
          Instruction::Literal { dest: 10, value: 1 },
          Instruction::Binary { dest: 11, operator: BinOp::Sub, left: 0, right: 10 },
          Instruction::Binary { dest: 12, operator: BinOp::Add, left: 9, right: 1 },
          Instruction::Call {
            function: 0,
            args: vec![11, 1, 2, 3, 4, 5, 6, 7, 8, 12],
            dest: vec![13],
          },
          Instruction::Ret { value: vec![13] },
        ],
      }],
      entries: vec![Entry {
        name: "wide_tail".into(),
        function: 0,
        inputs: io_params,
        output: Some(IoType::Field),
      }],
    }
    .check()
    .unwrap();

    let hints = prog.prepare_hints(&[]).unwrap();
    let mut plan = DemandPlan::prepare(&prog, &[]);
    plan.mark_no_memo(0);
    let exec = execute_demand_with_max_depth(
      &hints,
      "wide_tail",
      vec![50_000, 3, 0, 0, 0, 0, 0, 0, 0, 10],
      &plan,
      None,
      2,
    )
    .unwrap();
    assert_eq!(exec.output, vec![10 + 50_000 * 3]);
  }

  #[test]
  fn memo_retained_and_memo_keep_enforce_depth_guard() {
    let prog = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      enums: vec![],
      tables: vec![],
      maps: vec![],
      functions: vec![
        Function {
          name: "retained_rec".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 5,
          code: vec![
            Instruction::Branch { tests: vec![(0, 0)], otherwise: 3 },
            Instruction::Literal { dest: 1, value: 0 },
            Instruction::Ret { value: vec![1] },
            Instruction::Literal { dest: 1, value: 1 },
            Instruction::Binary { dest: 2, operator: BinOp::Sub, left: 0, right: 1 },
            Instruction::Call { function: 0, args: vec![2], dest: vec![3] },
            Instruction::Binary { dest: 4, operator: BinOp::Add, left: 3, right: 1 },
            Instruction::Ret { value: vec![4] },
          ],
        },
        Function {
          name: "keep_wrapper".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 5,
          code: vec![
            Instruction::Branch { tests: vec![(0, 0)], otherwise: 3 },
            Instruction::Call { function: 0, args: vec![0], dest: vec![1] },
            Instruction::Ret { value: vec![1] },
            Instruction::Literal { dest: 1, value: 1 },
            Instruction::Binary { dest: 2, operator: BinOp::Sub, left: 0, right: 1 },
            Instruction::Call { function: 1, args: vec![2], dest: vec![3] },
            Instruction::Binary { dest: 4, operator: BinOp::Add, left: 3, right: 1 },
            Instruction::Ret { value: vec![4] },
          ],
        },
      ],
      entries: vec![
        Entry {
          name: "retained_rec".into(),
          function: 0,
          inputs: vec![IoType::Field],
          output: Some(IoType::Field),
        },
        Entry {
          name: "keep_wrapper".into(),
          function: 1,
          inputs: vec![IoType::Field],
          output: Some(IoType::Field),
        },
      ],
    }
    .check()
    .unwrap();

    let hints = prog.prepare_hints(&[]).unwrap();
    let plan = DemandPlan::prepare(&prog, &[0]);

    // Within depth limit succeeds.
    assert_eq!(
      execute_demand_with_max_depth(&hints, "retained_rec", vec![20], &plan, None, 32)
        .unwrap()
        .output,
      vec![20]
    );
    // Exceeding depth limit under MemoRetained fails closed.
    let err_ret =
      execute_demand_with_max_depth(&hints, "retained_rec", vec![40], &plan, None, 32)
        .unwrap_err();
    assert_eq!(err_ret.message, "demand frame depth limit exceeded");

    // Exceeding depth limit under MemoKeep fails closed.
    let err_keep =
      execute_demand_with_max_depth(&hints, "keep_wrapper", vec![40], &plan, None, 32)
        .unwrap_err();
    assert_eq!(err_keep.message, "demand frame depth limit exceeded");
  }

  #[test]
  fn ixvm_io_read_tag64_intercept_fast_path() {
    let key64_ty = Type::Tuple { items: vec![Type::Field; 65] };
    let prog = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      enums: vec![],
      tables: vec![],
      maps: vec![],
      functions: vec![
        Function {
          name: "IxVMIO::read_tag64".into(),
          params: vec![Type::Field, Type::Tuple { items: vec![Type::Field; 64] }],
          result: Type::Field,
          registers: 66,
          code: vec![
            Instruction::Hint {
              channel: "ixvm.io.tag".into(),
              r#type: Type::Field,
              key_type: key64_ty.clone(),
              key: (0..65).collect(),
              dest: vec![65],
            },
            Instruction::Fail { message: "read_tag64 fallback".into() },
          ],
        },
        Function {
          name: "main".into(),
          params: vec![Type::Field, Type::Tuple { items: vec![Type::Field; 64] }],
          result: Type::Field,
          registers: 66,
          code: vec![
            Instruction::Call {
              function: 0,
              args: (0..65).collect(),
              dest: vec![65],
            },
            Instruction::Ret { value: vec![65] },
          ],
        },
      ],
      entries: vec![Entry {
        name: "main".into(),
        function: 1,
        inputs: vec![
          IoType::Field,
          IoType::Tuple { items: vec![IoType::Field; 64] },
        ],
        output: Some(IoType::Field),
      }],
    }
    .check()
    .unwrap();

    let mut channels = HintChannels::new();
    channels
      .insert("ixvm.io.tag", key64_ty, Type::Field, |key, out| {
        if key.len() != 65 {
          return Err("bad key len".into());
        }
        out[0] = key[0] * 1000 + key[1] + key[64];
        Ok(())
      })
      .unwrap();
    let hints = prog.prepare_hint_channels(&[], &channels).unwrap();
    let plan = DemandPlan::prepare(&prog, &[]);
    assert_eq!(plan.intercept_names(&prog), vec!["IxVMIO::read_tag64"]);

    let mut args = vec![3u64];
    for i in 0..64u64 {
      args.push(i + 1);
    }
    let res = hints.execute_demand("main", args, &plan).unwrap();
    assert_eq!(res.output, vec![3 * 1000 + 1 + 64]);
    assert_eq!(res.stats.intercept_hits, 1);
    assert_eq!(res.stats.intercept_fallbacks, 0);
  }
}

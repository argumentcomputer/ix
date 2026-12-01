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
//! 1. **Native BLAKE3 & byte-stream intercepts**: replaces in-circuit
//!    `Blake3::{hash_blocks, compress_layer, compress, verify_bytes_against,
//!    bytes_to_addr}`, `BytesPrim::blake3_hash_{leaf33, node65, proj38,
//!    proj39, proj}`, and `IxVMIO::read_byte_stream` with exact native Rust
//!    equivalents while preserving bit-identical ROM contents and outputs.
//! 2. **Zero proving metadata**: omits SCC depth tracking, row-reference
//!    recording (`simple_memo` always active), static-map multiplicity arrays,
//!    `AIUR_INDEX_SIZES`, and ROM `slots`/`cells` multiplicity arrays (keeping
//!    ROM loads purely read-only).
//! 3. **Selective & adaptive query-table elision**: preserves exact memoization
//!    and multiplicities for every function in `retain_functions` and every
//!    transitive caller that can reach them (computed by reverse BFS on the
//!    static call graph), while bypassing `QueryTable` storage for pure leaf
//!    primitives and automatically evicting low-hit-rate (`< 3.125%`)
//!    non-reaching tables once they reach [`ADAPTIVE_EVICT_ROWS`] rows.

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
const NO_MEMO_QUERY: usize = usize::MAX;

/// Hard frame-stack depth cap guarding non-memoized calls against malformed
/// cyclic programs.
const MAX_DEMAND_FRAME_DEPTH: usize = 1 << 20;

/// Minimum recorded rows before a non-reaching table is evaluated for
/// low-hit-rate eviction.
const ADAPTIVE_EVICT_ROWS: usize = 2048;

/// Inverse hit-rate threshold (`hits * 32 < rows`, i.e. `< 3.125%` cache hits)
/// below which a non-reaching table is evicted and switched to non-memoized
/// execution.
const ADAPTIVE_EVICT_INV_RATE: u64 = 32;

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
}

#[derive(Clone, Copy, Debug)]
enum DemandIntercept {
  Blake3Compress,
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
  IxvmIoReadByteStream {
    stream_memory_type: usize,
    stream_cons_tag: u64,
    stream_nil_tag: u64,
  },
}

/// Precomputed per-program demand-execution plan (build once per
/// [`CheckedProgram`] and reuse across every shard).
#[derive(Clone, Debug)]
pub struct DemandPlan {
  intercepts: Vec<Option<DemandIntercept>>,
  reaches_retained: Vec<bool>,
  static_no_memo: Vec<bool>,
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

fn detect_intercept<B: FieldBackend>(
  program: &CheckedProgram<B>,
  fn_id: usize,
  field_supports_u8: bool,
  field_supports_u32: bool,
) -> Option<DemandIntercept> {
  let func = &program.program.functions[fn_id];
  let in_w = program.inputs[fn_id].width();
  let out_w = program.outputs[fn_id].width();
  match func.name.as_str() {
    "Blake3::compress" if field_supports_u8 && in_w == 129 && out_w == 32 => {
      Some(DemandIntercept::Blake3Compress)
    },
    "Blake3::hash_blocks"
      if field_supports_u8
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
      if field_supports_u8
        && in_w == 1
        && out_w == 32
        && func.params.len() == 1 =>
    {
      let layer = layer_enum_layout(program, &func.params[0])?;
      Some(DemandIntercept::Blake3CompressLayer {
        layer_push_tag: layer.push_tag,
        layer_nil_tag: layer.nil_tag,
      })
    },
    "Blake3::verify_bytes_against"
      if field_supports_u8
        && in_w == 33
        && out_w == 0
        && func.params.len() == 2 =>
    {
      let stream = stream_enum_layout(program, &func.params[0])?;
      Some(DemandIntercept::Blake3VerifyBytesAgainst {
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    "Blake3::bytes_to_addr"
      if field_supports_u8
        && in_w == 1
        && out_w == 1
        && func.params.len() == 1 =>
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
      if field_supports_u32 && in_w == 8 && out_w == 8 =>
    {
      Some(DemandIntercept::BytesPrimHashLeaf33)
    },
    "BytesPrim::blake3_hash_node65"
      if field_supports_u32 && in_w == 16 && out_w == 8 =>
    {
      Some(DemandIntercept::BytesPrimHashNode65)
    },
    "BytesPrim::blake3_hash_proj38"
      if field_supports_u32 && in_w == 10 && out_w == 8 =>
    {
      Some(DemandIntercept::BytesPrimHashProj38)
    },
    "BytesPrim::blake3_hash_proj39"
      if field_supports_u32 && in_w == 11 && out_w == 8 =>
    {
      Some(DemandIntercept::BytesPrimHashProj39)
    },
    "BytesPrim::blake3_hash_proj"
      if field_supports_u32 && in_w == 12 && out_w == 8 =>
    {
      Some(DemandIntercept::BytesPrimHashProj)
    },
    "IxVMIO::read_byte_stream"
      if field_supports_u32
        && in_w == 3
        && out_w == 1
        && func.params.len() == 3 =>
    {
      let stream = stream_enum_layout(program, &func.result)?;
      let stream_memory_type = stream.memory_type?;
      Some(DemandIntercept::IxvmIoReadByteStream {
        stream_memory_type,
        stream_cons_tag: stream.cons_tag,
        stream_nil_tag: stream.nil_tag,
      })
    },
    _ => None,
  }
}

fn is_static_no_memo_name(name: &str) -> bool {
  name.starts_with("Fields::")
    || name.starts_with("UInt32::")
    || name.starts_with("UInt64::")
    || name.starts_with("Blake3::")
    || name.starts_with("BytesPrim::")
    || name.starts_with("IxCodec::")
    || name.starts_with("KernelPrim::")
    || matches!(
      name,
      "IxVMIO::read_byte_stream"
        | "IxVMIO::read_chunks16"
        | "IxVMIO::read_chunks4"
        | "IxVMIO::read_tail4"
        | "IxVMIO::address_to_stream"
        | "IxVMIO::stream_to_addr32"
    )
}

impl DemandPlan {
  /// Build a demand-execution plan for `program` that preserves exact
  /// memoization and query multiplicities for every function in
  /// `retain_functions` and every transitive caller that can reach them.
  pub fn prepare<B: FieldBackend>(
    program: &CheckedProgram<B>,
    retain_functions: &[usize],
  ) -> Self {
    let n = program.program.functions.len();
    let mut callers: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut io_read_hint_sites = Vec::new();
    for (caller_id, func) in program.program.functions.iter().enumerate() {
      for (pc, op) in func.code.iter().enumerate() {
        match op {
          Instruction::Call { function: callee, .. } if *callee < n => {
            callers[*callee].push(caller_id);
          },
          Instruction::Hint { channel, .. } if channel == "ixvm.io.read" => {
            io_read_hint_sites.push((caller_id, pc));
          },
          _ => {},
        }
      }
    }

    let mut reaches_retained = vec![false; n];
    let mut queue = VecDeque::new();
    for &f in retain_functions {
      if f < n && !reaches_retained[f] {
        reaches_retained[f] = true;
        queue.push_back(f);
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

    let field_supports_u8 =
      program.field.contains(B::Word::from(u64::from(u8::MAX)));
    let field_supports_u32 =
      program.field.contains(B::Word::from(u64::from(u32::MAX)));

    let mut intercepts = vec![None; n];
    let mut static_no_memo = vec![false; n];
    for fn_id in 0..n {
      if reaches_retained[fn_id] {
        continue;
      }
      intercepts[fn_id] = detect_intercept(
        program,
        fn_id,
        field_supports_u8,
        field_supports_u32,
      );
      if is_static_no_memo_name(&program.program.functions[fn_id].name) {
        static_no_memo[fn_id] = true;
      }
    }

    Self { intercepts, reaches_retained, static_no_memo, io_read_hint_sites }
  }

  /// Number of functions bound to native fast-path intercepts.
  pub fn intercept_count(&self) -> usize {
    self.intercepts.iter().filter(|i| i.is_some()).count()
  }

  /// Number of functions statically excluded from `QueryTable` storage.
  pub fn static_no_memo_count(&self) -> usize {
    self.static_no_memo.iter().filter(|&&b| b).count()
  }

  /// Number of functions kept fully memoized because they can reach retained
  /// locator tables.
  pub fn retained_reach_count(&self) -> usize {
    self.reaches_retained.iter().filter(|&&b| b).count()
  }

  fn resolve_io_read_arenas<F>(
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

struct DemandScratch<E> {
  stream_digest_cache: FxHashMap<u64, [u8; 32]>,
  stream_arena_spans: FxHashMap<u64, (usize, usize, usize)>,
  stream_nil_ptr: Option<u64>,
  scratch_bytes: Vec<u8>,
  intercept_out: [E; 32],
}

impl<E: Copy> DemandScratch<E> {
  fn new(zero: E) -> Self {
    Self {
      stream_digest_cache: FxHashMap::default(),
      stream_arena_spans: FxHashMap::default(),
      stream_nil_ptr: None,
      scratch_bytes: Vec::new(),
      intercept_out: [zero; 32],
    }
  }
}

enum InterceptOutcome {
  Handled(usize),
  Fallback,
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
  scratch.scratch_bytes.clear();
  let max_steps = memory.width_len(3);
  let mut cur = stream_ptr;
  let mut steps = 0usize;
  loop {
    let addr = usize::try_from(cur).ok()?;
    let words = memory.cell_words(3, addr)?;
    let tag = field.try_to_u64(words[0]).ok()?;
    if tag == stream_nil_tag {
      if words[1] != field.zero() || words[2] != field.zero() {
        return None;
      }
      break;
    }
    if tag != stream_cons_tag || steps >= max_steps {
      return None;
    }
    let byte = u8::try_from(field.try_to_u64(words[1]).ok()?).ok()?;
    scratch.scratch_bytes.push(byte);
    cur = field.try_to_u64(words[2]).ok()?;
    steps += 1;
  }
  let digest = *blake3::hash(&scratch.scratch_bytes).as_bytes();
  scratch.stream_digest_cache.insert(stream_ptr, digest);
  Some(digest)
}

#[allow(clippy::too_many_arguments)]
fn try_intercept<B: FieldBackend>(
  intercept: DemandIntercept,
  args: &[B::Element],
  memory: &mut Memory<B::Element>,
  field: B,
  arenas: Option<&[ArenaData<'_>]>,
  scratch: &mut DemandScratch<B::Element>,
  program: &CheckedProgram<B>,
  caller_fn: usize,
  caller_pc: usize,
) -> Result<InterceptOutcome, ExecutionError> {
  let map_intern_err = |err: InternBumpError| match err {
    InternBumpError::Storage(crate::budget::StorageError::Resource(e)) => {
      ExecutionError::from(e)
    },
    InternBumpError::Storage(crate::budget::StorageError::Invalid(e)) => {
      site_error(program, caller_fn, caller_pc, e)
    },
    InternBumpError::MultiplicityOverflow => ExecutionError {
      function: "<ROM>".into(),
      instruction: 0,
      resource: None,
      message: "ROM multiplicity overflow".into(),
    },
  };

  match intercept {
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
        .map_err(map_intern_err)?;
      scratch.intercept_out[0] = field.from_u64(push_ptr);
      Ok(InterceptOutcome::Handled(1))
    },
    DemandIntercept::Blake3CompressLayer { layer_push_tag, layer_nil_tag } => {
      let Ok(layer_u64) = field.try_to_u64(args[0]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Ok(layer_addr) = usize::try_from(layer_u64) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Some(layer_words) = memory.cell_words(34, layer_addr) else {
        return Ok(InterceptOutcome::Fallback);
      };
      if layer_words[0] != field.from_u64(layer_push_tag) {
        return Ok(InterceptOutcome::Fallback);
      }
      let Ok(rest_u64) = field.try_to_u64(layer_words[1]) else {
        return Ok(InterceptOutcome::Fallback);
      };
      let Ok(rest_addr) = usize::try_from(rest_u64) else {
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
        // Fall back to bytecode so exact mismatch assertion error & pc fire.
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
        .map_err(map_intern_err)?;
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
    DemandIntercept::IxvmIoReadByteStream {
      stream_memory_type,
      stream_cons_tag,
      stream_nil_tag,
    } => {
      let Some(arenas) = arenas else {
        return Ok(InterceptOutcome::Fallback);
      };
      let (Some(channel), Some(idx), Some(len_u64)) = (
        elem_to_usize(field, args[0]),
        elem_to_usize(field, args[1]),
        field.try_to_u64(args[2]).ok(),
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
      let Some(arena) = arenas.get(channel) else {
        if len == 0 {
          let nil_ptr = match scratch.stream_nil_ptr {
            Some(ptr) => ptr,
            None => {
              let nil_cell =
                [field.from_u64(stream_nil_tag), field.zero(), field.zero()];
              let ptr = memory
                .intern_demand(stream_memory_type, &nil_cell, field.modulus())
                .map_err(map_intern_err)?;
              scratch.stream_nil_ptr = Some(ptr);
              ptr
            },
          };
          scratch.intercept_out[0] = field.from_u64(nil_ptr);
          return Ok(InterceptOutcome::Handled(1));
        }
        return Ok(InterceptOutcome::Fallback);
      };
      let cons_tag_elem = field.from_u64(stream_cons_tag);
      let nil_ptr = match scratch.stream_nil_ptr {
        Some(ptr) => ptr,
        None => {
          let nil_cell =
            [field.from_u64(stream_nil_tag), field.zero(), field.zero()];
          let ptr = memory
            .intern_demand(stream_memory_type, &nil_cell, field.modulus())
            .map_err(map_intern_err)?;
          scratch.stream_nil_ptr = Some(ptr);
          ptr
        },
      };
      let mut cur_ptr = nil_ptr;
      match arena {
        ArenaData::Bytes(bytes) => {
          let Some(slice) = bytes.get(idx..end) else {
            return Ok(InterceptOutcome::Fallback);
          };
          for &b in slice.iter().rev() {
            let cell = [
              cons_tag_elem,
              field.from_u64(u64::from(b)),
              field.from_u64(cur_ptr),
            ];
            cur_ptr = memory
              .intern_demand(stream_memory_type, &cell, field.modulus())
              .map_err(map_intern_err)?;
          }
          scratch.stream_arena_spans.insert(cur_ptr, (channel, idx, len));
        },
        ArenaData::Words(words) => {
          let Some(slice) = words.get(idx..end) else {
            return Ok(InterceptOutcome::Fallback);
          };
          if slice.iter().any(|&w| u8::try_from(w).is_err()) {
            return Ok(InterceptOutcome::Fallback);
          }
          for &w in slice.iter().rev() {
            let cell =
              [cons_tag_elem, field.from_u64(w), field.from_u64(cur_ptr)];
            cur_ptr = memory
              .intern_demand(stream_memory_type, &cell, field.modulus())
              .map_err(map_intern_err)?;
          }
        },
      }
      scratch.intercept_out[0] = field.from_u64(cur_ptr);
      Ok(InterceptOutcome::Handled(1))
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
    function: program
      .callable_name(function)
      .unwrap_or("<unknown>")
      .to_owned(),
    instruction,
    resource: None,
    message: message.into(),
  }
}

struct DemandFrame<'a> {
  function: usize,
  query: usize,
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
  plan: &'a DemandPlan,
  arenas: Option<&'b [ArenaData<'b>]>,
  frames: Vec<DemandFrame<'a>>,
  reg_stack: Vec<B::Element>,
  arguments: Vec<B::Element>,
  output_buffer: Vec<B::Element>,
  no_memo: Vec<bool>,
  hits: Vec<u32>,
  active: Vec<u32>,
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
    ExecutionError { function, instruction, message: message.into(), resource: None }
  }

  fn start_frame_memo(
    &mut self,
    function_id: usize,
    hash: u64,
    destination: FrameDest<'a>,
  ) -> Result<(), ExecutionError> {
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
    self.active[function_id] = self.active[function_id].saturating_add(1);
    let budget = &self.record.queries.budget;
    budget.vector(&mut self.frames, 1)?;
    self.frames.push(DemandFrame {
      function: function_id,
      query,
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
    if self.frames.len() >= MAX_DEMAND_FRAME_DEPTH {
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
    budget.vector(&mut self.frames, 1)?;
    self.frames.push(DemandFrame {
      function: function_id,
      query: NO_MEMO_QUERY,
      reg_base,
      reg_end,
      pc: 0,
      cursor: 0,
      destination,
    });
    Ok(())
  }

  fn finish_return(&mut self) -> Result<(), ExecutionError> {
    let frame = self.frames.last().unwrap();
    if self.program.output_needs_check[frame.function] {
      self.program.outputs[frame.function]
        .validate_registers(&self.arguments, self.program.field)
        .map_err(|e| self.error(e))?;
    }
    let frame = self.frames.pop().unwrap();
    if frame.query != NO_MEMO_QUERY {
      let finished = self.record.queries.tables[frame.function]
        .finish(frame.query, &self.arguments);
      finished.map_err(|e| self.storage_error(&e))?;
      let table = &mut self.record.queries.tables[frame.function];
      self.active[frame.function] -= 1;
      if !self.plan.reaches_retained[frame.function]
        && self.active[frame.function] == 0
        && table.len() >= ADAPTIVE_EVICT_ROWS
        && u64::from(self.hits[frame.function])
          .saturating_mul(ADAPTIVE_EVICT_INV_RATE)
          < table.len() as u64
      {
        self.no_memo[frame.function] = true;
        table.clear_storage();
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
    if let Some(ic) = self.plan.intercepts[root.function]
      && let InterceptOutcome::Handled(len) = try_intercept(
        ic,
        &root.args,
        &mut self.record.memory,
        self.program.field,
        self.arenas,
        &mut self.scratch,
        self.program,
        root.function,
        0,
      )?
    {
      self.record.output.clear();
      self.record.output.extend_from_slice(&self.scratch.intercept_out[..len]);
      return Ok(());
    }
    self.arguments = root.args;
    if self.no_memo[root.function] {
      self.start_frame_no_memo(root.function, FrameDest::Wide(&[]))?;
    } else {
      let (hash, _) =
        self.record.queries.tables[root.function].lookup(&self.arguments);
      self.start_frame_memo(root.function, hash, FrameDest::Wide(&[]))?;
    }

    let program = self.program;
    let field = program.field;
    let dispatch_fns = &self.dispatch.functions;
    let reg_lists = &self.dispatch.reg_lists;
    let tests_arena = &self.dispatch.tests;
    let initial_registers = &program.initial_registers;
    let function_registers = &program.function_registers;
    let output_needs_check = &program.output_needs_check;
    let memory_needs_check = &program.memory_needs_check;
    let intercepts = &self.plan.intercepts;
    let reaches_retained = &self.plan.reaches_retained;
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
        let arguments = &mut self.arguments;
        let record_output = &mut self.record.output;
        let no_memo = &mut self.no_memo;
        let hits = &mut self.hits;
        let active = &mut self.active;
        let scratch = &mut self.scratch;

        let mut frame_idx = frames.len() - 1;
        let mut cur_fn = frames[frame_idx].function;
        let mut cur_reg_base = frames[frame_idx].reg_base;
        let mut cur_reg_end = frames[frame_idx].reg_end;
        let mut cursor = frames[frame_idx].cursor;
        let mut code = dispatch_fns[cur_fn].as_slice();

        loop {
          let step = &code[cursor];
          let Some(next_ins) = instructions.checked_add(step.instructions)
          else {
            return Err(site_error(
              program,
              cur_fn,
              step.pc,
              "instruction counter overflow",
            ));
          };
          *instructions = next_ins;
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
              let slice = &tests_arena
                [*tests_off as usize..*tests_off as usize + *tests_len as usize];
              if slice.iter().all(|&(reg, value)| regs[reg as usize] == value) {
                cursor = step.next;
              } else {
                cursor = *otherwise_cursor as usize;
              }
            },
            dispatch::Action::GuardEq1 { reg, value } => {
              if regs[*reg as usize] != *value {
                let message = match &program.execution_functions[cur_fn].code
                  [step.pc]
                {
                  Instruction::Guard { message, .. } => message.as_str(),
                  _ => "guard failed",
                };
                return Err(site_error(program, cur_fn, step.pc, message));
              }
              cursor = step.next;
            },
            dispatch::Action::GuardEqN { tests_off, tests_len } => {
              let slice = &tests_arena
                [*tests_off as usize..*tests_off as usize + *tests_len as usize];
              if !slice.iter().all(|&(reg, value)| regs[reg as usize] == value) {
                let message = match &program.execution_functions[cur_fn].code
                  [step.pc]
                {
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
                let message = match &program.execution_functions[cur_fn].code
                  [step.pc]
                {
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
                let message = match &program.execution_functions[cur_fn].code
                  [step.pc]
                {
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
              let mut stack_vals = [field.zero(); 8];
              let store_vals: &[B::Element] = if value_len <= 8 {
                let src = &reg_lists[value_off..value_off + value_len];
                for (dst, &r) in stack_vals[..value_len].iter_mut().zip(src) {
                  *dst = regs[r as usize];
                }
                &stack_vals[..value_len]
              } else {
                arguments.clear();
                for &r in &reg_lists[value_off..value_off + value_len] {
                  arguments.push(regs[r as usize]);
                }
                arguments.as_slice()
              };
              if memory_needs_check[memory_type]
                && let Err(e) = program.memory_types[memory_type]
                  .1
                  .validate_registers(store_vals, field)
              {
                return Err(site_error(program, cur_fn, step.pc, e));
              }
              let address = match memory.intern_demand(
                memory_type,
                store_vals,
                field.modulus(),
              ) {
                Ok(address) => address,
                Err(InternBumpError::Storage(
                  crate::budget::StorageError::Resource(e),
                )) => return Err(ExecutionError::from(e)),
                Err(InternBumpError::Storage(
                  crate::budget::StorageError::Invalid(e),
                )) => return Err(site_error(program, cur_fn, step.pc, e)),
                Err(InternBumpError::MultiplicityOverflow) => {
                  return Err(ExecutionError {
                    function: "<ROM>".into(),
                    instruction: 0,
                    resource: None,
                    message: "ROM multiplicity overflow".into(),
                  });
                },
              };
              regs[*dest as usize] = field.from_u64(address);
              cursor = step.next;
            },
            dispatch::Action::DirectMap { function, op } => {
              let map = tables[*function as usize].static_map.as_mut().unwrap();
              if let Err(message) =
                op.eval(field, regs, reg_lists, map.counts_mut())
              {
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
            dispatch::Action::Map { function, call } => {
              let map = tables[*function].static_map.as_mut().unwrap();
              if let Err(message) = call(regs, map.counts_mut()) {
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
              let call_args: &[B::Element] = if args_len <= 8 {
                let src = &reg_lists[args_off..args_off + args_len];
                for (dst, &r) in stack_args[..args_len].iter_mut().zip(src) {
                  *dst = regs[r as usize];
                }
                &stack_args[..args_len]
              } else {
                arguments.clear();
                for &r in &reg_lists[args_off..args_off + args_len] {
                  arguments.push(regs[r as usize]);
                }
                arguments.as_slice()
              };

              if let Some(ic) = intercepts[callee]
                && let InterceptOutcome::Handled(out_len) = try_intercept(
                  ic, call_args, memory, field, arenas, scratch, program,
                  cur_fn, step.pc,
                )?
              {
                write_compact(
                  regs,
                  dest_regs,
                  &scratch.intercept_out[..out_len],
                );
                cursor = step.next;
                continue;
              }

              let query = if no_memo[callee] {
                if frames.len() >= MAX_DEMAND_FRAME_DEPTH {
                  return Err(site_error(
                    program,
                    cur_fn,
                    step.pc,
                    "demand frame depth limit exceeded",
                  ));
                }
                NO_MEMO_QUERY
              } else {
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
                  hits[callee] = hits[callee].saturating_add(1);
                  table.write_output_to_regs(id, dest_regs, regs);
                  cursor = step.next;
                  continue;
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
              };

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
              budget.vector(frames, 1)?;
              frames.push(DemandFrame {
                function: callee,
                query,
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
              let mut stack_rets = [field.zero(); 8];
              let ret_vals: &[B::Element] = if vals_len <= 8 {
                let src = &reg_lists[vals_off..vals_off + vals_len];
                for (dst, &r) in stack_rets[..vals_len].iter_mut().zip(src) {
                  *dst = regs[r as usize];
                }
                &stack_rets[..vals_len]
              } else {
                arguments.clear();
                for &r in &reg_lists[vals_off..vals_off + vals_len] {
                  arguments.push(regs[r as usize]);
                }
                arguments.as_slice()
              };
              if output_needs_check[cur_fn]
                && let Err(e) =
                  program.outputs[cur_fn].validate_registers(ret_vals, field)
              {
                return Err(site_error(program, cur_fn, step.pc, e));
              }
              let frame = frames.pop().unwrap();
              if frame.query != NO_MEMO_QUERY {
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
                active[cur_fn] -= 1;
                if !reaches_retained[cur_fn]
                  && active[cur_fn] == 0
                  && table.len() >= ADAPTIVE_EVICT_ROWS
                  && u64::from(hits[cur_fn])
                    .saturating_mul(ADAPTIVE_EVICT_INV_RATE)
                    < table.len() as u64
                {
                  no_memo[cur_fn] = true;
                  table.clear_storage();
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
                  .map_err(|message| site_error(program, cur_fn, pc, message))?;
                self.frames[frame_idx].pc = pc + 1;
                self.frames[frame_idx].cursor = next;
                continue;
              }
              let regs = &self.reg_stack[reg_base..reg_end];
              self.arguments.clear();
              self.arguments.extend(args.iter().map(|r| regs[*r]));
              if let Some(ic) = intercepts[*function]
                && let InterceptOutcome::Handled(out_len) = try_intercept(
                  ic,
                  &self.arguments,
                  &mut self.record.memory,
                  field,
                  arenas,
                  &mut self.scratch,
                  program,
                  cur_fn,
                  pc,
                )?
              {
                write_wide(
                  &mut self.reg_stack[reg_base..reg_end],
                  dest,
                  &self.scratch.intercept_out[..out_len],
                );
                self.frames[frame_idx].pc = pc + 1;
                self.frames[frame_idx].cursor = next;
                continue;
              }
              if self.no_memo[*function] {
                self.start_frame_no_memo(*function, FrameDest::Wide(dest))?;
              } else {
                let table = &mut self.record.queries.tables[*function];
                let (hash, found) = table.lookup(&self.arguments);
                if let Some(id) = found {
                  if table.count(id) == 0 {
                    return Err(
                      self.error("recursive query is already being evaluated"),
                    );
                  }
                  table.bump(id).ok_or_else(|| ExecutionError {
                    function: "<query>".into(),
                    instruction: 0,
                    resource: None,
                    message: "query multiplicity overflow".into(),
                  })?;
                  self.hits[*function] = self.hits[*function].saturating_add(1);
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
                    FrameDest::Wide(dest),
                  )?;
                }
              }
              self.frames[frame_idx].pc = pc + 1;
              self.frames[frame_idx].cursor = next;
              continue;
            },
            Store { value, dest, .. } => {
              let regs = &self.reg_stack[reg_base..reg_end];
              self.arguments.clear();
              self.arguments.extend(value.iter().map(|r| regs[*r]));
              if memory_needs_check[memory_type] {
                program.memory_types[memory_type]
                  .1
                  .validate_registers(&self.arguments, field)
                  .map_err(|e| self.error(e))?;
              }
              let address = match self.record.memory.intern_demand(
                memory_type,
                &self.arguments,
                field.modulus(),
              ) {
                Ok(address) => address,
                Err(InternBumpError::Storage(
                  crate::budget::StorageError::Resource(e),
                )) => return Err(ExecutionError::from(e)),
                Err(InternBumpError::Storage(
                  crate::budget::StorageError::Invalid(e),
                )) => return Err(self.error(e)),
                Err(InternBumpError::MultiplicityOverflow) => {
                  return Err(ExecutionError {
                    function: "<ROM>".into(),
                    instruction: 0,
                    resource: None,
                    message: "ROM multiplicity overflow".into(),
                  });
                },
              };
              self.reg_stack[reg_base + *dest] = field.from_u64(address);
            },
            Load { pointer, dest, .. } => {
              let address = usize::try_from(
                field
                  .try_to_u64(self.reg_stack[reg_base + *pointer])
                  .map_err(|error| {
                    self.error(format!("ROM address overflow: {error}"))
                  })?,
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

  let num_functions = hints.program.program.functions.len();
  let device_arenas = plan.resolve_io_read_arenas(&hints.bindings.sites);
  let arena_views = device_arenas.as_ref().map(|a| a.arenas());

  let mut machine = DemandMachine {
    program: hints.program,
    hints: &hints.bindings.sites,
    dispatch: &hints.dispatch,
    plan,
    arenas: arena_views.as_deref(),
    frames: Vec::new(),
    reg_stack: Vec::new(),
    arguments: Vec::new(),
    output_buffer: Vec::new(),
    no_memo: plan.static_no_memo.clone(),
    hits: vec![0; num_functions],
    active: vec![0; num_functions],
    scratch: DemandScratch::new(hints.program.field.zero()),
    record: DemandExecution {
      output: Vec::new(),
      queries,
      memory,
      instructions: 0,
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
    // 1-block 33-byte input (flags = CHUNK_START | CHUNK_END | ROOT = 11)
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

    // Step through intermediate stages (1, 2, 3) manually and verify parity.
    let mut v = v0;
    let mut m = m0;
    for stage in 1..=3u64 {
      blake3_round(&mut v, &m);
      m = blake3_permute(&m);
      blake3_round(&mut v, &m);
      m = blake3_permute(&m);
      assert_eq!(blake3_compress_from_stage(stage, v, m).map(u64::from), expected);
    }
  }

  #[test]
  fn bytes_prim_blake3_intercepts_match_official_blake3_and_fallback_on_bad_input()
  {
    let w8 = Type::Tuple { items: vec![Type::Field; 8] };
    let io_w8 = IoType::Tuple { items: vec![IoType::Field; 8] };
    // Bodies deliberately fail if bytecode fallback is hit; valid inputs must
    // take the native intercept, invalid inputs must fall back and hit Fail.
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

    let a_bytes: [u8; 32] = std::array::from_fn(|i| u8::try_from(i + 1).unwrap());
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

    // Unified proj with has_cidx = 0 and has_cidx = 1.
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

    // Invalid has_cidx = 2 must fall back to bytecode (which hits Fail).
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

    // Entry builds IV, zero U64, LayerNode::Nil, reads stream via
    // IxVMIO::read_byte_stream, then calls Blake3::hash_blocks +
    // Blake3::compress_layer.
    let mut main_code = Vec::new();
    // regs: 0=ch, 1=idx, 2=len, 3=stream, 4=zero, 5=cc_ptr, 6..38=iv_bytes,
    // 38=cv_ptr, 39=nil_tag, 40=layer_nil_ptr, 41=layer_out, 42..74=digest
    main_code.push(Instruction::Call {
      function: 0, // IxVMIO::read_byte_stream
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
    // LayerNode::Nil is constructor index 1
    main_code.push(Instruction::Literal { dest: 39, value: 1 });
    let mut nil_vals = vec![39];
    nil_vals.extend(std::iter::repeat_n(4, 33));
    main_code.push(Instruction::Store {
      r#type: layer_enum.clone(),
      value: nil_vals,
      dest: 40,
    });
    main_code.push(Instruction::Call {
      function: 1, // Blake3::hash_blocks
      args: vec![3, 4, 5, 38, 40],
      dest: vec![41],
    });
    main_code.push(Instruction::Call {
      function: 2, // Blake3::compress_layer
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
          // Reference ixvm.io.read + stream Store so memory_types and arena
          // discovery see them; fail if fallback is taken.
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
          params: vec![stream_ptr, Type::Field, u64_ptr, cv_ptr, layer_ptr.clone()],
          result: layer_ptr.clone(),
          registers: 5,
          code: vec![Instruction::Fail { message: "hash_blocks fallback".into() }],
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
    let payload: Vec<u8> =
      (0..2500usize).map(|i| u8::try_from((i * 31 + 7) % 256).unwrap()).collect();
    let mut builder = AdviceBuilder::new(field).unwrap();
    builder.push_bytes(2, &[0], &payload).unwrap();
    let advice: Advice<_> = builder.finish();
    let mut channels = HintChannels::new();
    advice.register_read::<1>("ixvm.io.read", true, &mut channels).unwrap();
    let hints = prog.prepare_hint_channels(&[], &channels).unwrap();
    let plan = DemandPlan::prepare(&prog, &[]);
    assert_eq!(plan.intercept_count(), 3);

    for (off, len) in
      [(0usize, 0usize), (0, 1), (5, 33), (10, 64), (3, 65), (0, 1024), (7, 2049)]
    {
      let res = hints
        .execute_demand("main", vec![2, off as u64, len as u64], &plan)
        .unwrap();
      let expected: Vec<u64> = blake3::hash(&payload[off..off + len])
        .as_bytes()
        .iter()
        .map(|&b| u64::from(b))
        .collect();
      assert_eq!(res.output, expected, "mismatch for slice {off}..{}", off + len);
      // Verify zero QueryTable rows were retained for intercepted functions.
      assert_eq!(res.queries.callable_rows(0), Some(0));
      assert_eq!(res.queries.callable_rows(1), Some(0));
      assert_eq!(res.queries.callable_rows(2), Some(0));
    }
  }

  #[test]
  fn retained_multiplicities_exact_while_non_reaching_low_hit_table_evicts() {
    // Call graph:
    //   main(n) calls:
    //     - retained_caller(i % 4) -> locator_fn(i % 4)   (retained + transitive)
    //     - oneshot_fn(i)                                 (not reaching locator!)
    // For n = 2500:
    //   - locator_fn sees 4 keys with exact multiplicities totaling 2500 (same as
    //     full sound execution!),
    //   - oneshot_fn hits 2048 unique rows with 0 hits and evicts cleanly!
    let prog = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      enums: vec![],
      tables: vec![],
      maps: vec![],
      functions: vec![
        // 0: locator_fn(x) -> x + 1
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
        // 1: oneshot_fn(x) -> x + 7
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
        // 2: main(n, acc) -> recursive countdown calling both locator_fn & oneshot_fn
        Function {
          name: "main".into(),
          params: vec![Type::Field, Type::Field],
          result: Type::Field,
          registers: 10,
          code: vec![
            // pc 0: if n == 0 return acc
            Instruction::Branch { tests: vec![(0, 0)], otherwise: 2 },
            // pc 1: ret acc
            Instruction::Ret { value: vec![1] },
            // pc 2: call oneshot_fn(n)
            Instruction::Call { function: 1, args: vec![0], dest: vec![2] },
            // pc 3: call locator_fn(0)
            Instruction::Literal { dest: 3, value: 0 },
            Instruction::Call { function: 0, args: vec![3], dest: vec![4] },
            // pc 5: next_acc = acc + r_oneshot + r_loc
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
            // pc 7: n - 1
            Instruction::Literal { dest: 7, value: 1 },
            Instruction::Binary {
              dest: 8,
              operator: BinOp::Sub,
              left: 0,
              right: 7,
            },
            // pc 9: recurse main(n - 1, next_acc)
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
    // locator_fn (0) and main (2) reach retained; oneshot_fn (1) does not.
    assert_eq!(plan.retained_reach_count(), 2);

    let full = hints.execute("main", vec![2500, 0]).unwrap();
    let demand = hints.execute_demand("main", vec![2500, 0], &plan).unwrap();

    assert_eq!(demand.output, full.output);
    // Exact retained table parity (args, output, AND multiplicity = 2500).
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
    // Full run retains 2500 rows for oneshot_fn; demand run evicted it to 0!
    assert_eq!(full.queries.callable_rows(1), Some(2500));
    assert_eq!(demand.queries.callable_rows(1), Some(0));

    // Also verify execute_demand_reserved charges live storage cleanly and
    // stays below full execution reservation.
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
}

//! Stage-one population on the GPU (`AIUR_GPU_TRACE=generated` or `compiled`).
//!
//! ### CUDA Build & Runtime Controls
//! - Lake build switches: `IX_CUDA=1` (multi-stark CUDA backend + sppark NTTs),
//!   `IX_CUDA_TRACE_CODEGEN=1` (generated CUDA row writers), and
//!   `IX_FORMAL_COMPILED_TRACE=1` (`crates/formal-generated` CUDA writers for
//!   `AIUR_GPU_TRACE=compiled`). Proof bytes match CPU byte-for-byte.
//! - Key runtime controls: `AIUR_TRACE_SHARD_MAX_CELLS` (default `1.5e9` for
//!   96 GiB VRAM at `log_blowup = 2`; `2.0e9` opt-in on 96 GiB Blackwell;
//!   `600e6..750e6` on 48 GiB GPUs), `AIUR_GPU_TRACE` (`host` / `generated` /
//!   `compiled`), `AIUR_GPU_TRACE_RELEASE=0` (pin device record), and
//!   `IX_TEST_CUDA=1 lake env lean --run Scripts/CheckFormal.lean` (hardware parity gate).
//! - Under tight VRAM pressure, host-fallback downloads in `DeviceTrace::write_rows`
//!   tile at `WRITE_ROWS_TILE_BYTES = 64 MiB`, and `Buffer::new` retries once after
//!   `multi_stark::cuda::release_device_memory()`.
//!
//! Function circuits whose population plans need no host-only state are
//! filled on the device by `cuda/population.cu`, which interprets the same
//! compiled plans as the host writer ([`crate::trace::plan`]) and applies the
//! same placement. They reach multi-stark as generated traces: the host
//! neither builds nor uploads their rows, and graph lookups regenerate tiles
//! on the device. Other circuits (memory, fixed tables, plans with hints
//! that have no device data or maps outside the U8 library) keep host rows.
//! Proof bytes are identical to host population.
//!
//! A hint keyed by two fields with field outputs is read on the device when
//! the record binds its channel to [`DeviceArenas`] (stream advice reads,
//! such as IxVM's input bytes): the arenas are uploaded once per device
//! record, beside the tables, and kept across its shard images. A record
//! whose sites carry no such data, or data from more than one source, keeps
//! those circuits on the host.
//!
//! The device reads the record tables those rows read: query tables, and the
//! ROM cells of each width that stores and loads access, through a hash index
//! of each table's keys. When execution recorded every device circuit
//! member's row references ([`crate::refs`]) and the planner found the whole
//! record does not fit beside a shard's proving, the record is uploaded one
//! shard at a time ([`DeviceRecord::
//! upload_sharded`]): a shard image ([`ShardRows`]) holds only the shard's
//! own rows and the callee rows and ROM cells their references name,
//! gathered on the host while the previous shard proves and uploaded by the
//! shard's first tile, with indexes over just those rows. A lookup that finds
//! its key there finds the row a whole-table lookup would, since keys are
//! unique in a table; one that does not fails loudly. Otherwise (no
//! references, or no layout) the whole record is uploaded once per proof,
//! so the execution record can be dropped before proving.
//!
//! Depth circuits (the depth pass, [`crate::trace::depth`]) are filled on the
//! device too: each plan carries a depth section, and the record upload holds
//! the recorded query heights. Their gap limbs' range-table uses are counted
//! at upload, by a pass over every real row (shard by shard, for a per-shard
//! record), because the fixed range tables are committed before any tile is
//! generated and tiles can be generated more than once.
//!
//! `AIUR_GPU_TRACE_CIRCUITS=a,b` restricts device population to the listed
//! circuits, named by circuit or by member function; the record upload then
//! holds only what those circuits read.
//!
//! Multi-stark asks a generated source to release its device state only
//! under device memory pressure, when admitting a commitment, lookup or
//! quotient phase that is short of memory. The uploaded record is then
//! freed and uploaded again on the next tile: from the execution record
//! itself while a proof lends it ([`DeviceRecord::attach`]), as streamed
//! proofs do, so the host holds no second copy; otherwise from a host copy
//! taken once at the first release. A shard image is only ever uploaded
//! from a lent record. Because admission can reclaim it,
//! device planning does not reserve the record beside the proving peak.
//! `AIUR_GPU_TRACE_RELEASE=0` pins the record instead; device planning then
//! charges it.
//!
//! When `multi-stark` falls back to host row downloads via
//! [`DeviceTrace::write_rows`], rows are populated and downloaded in bounded
//! 64 MiB GPU scratch tiles (`WRITE_ROWS_TILE_BYTES`), halving the tile size
//! and trimming cached CUDA pools on allocation failure so fallback never
//! requires a single multi-GiB temporary device buffer.
use super::{
  planning::HostCause,
  streaming::{BatchLayout, ShardLayout},
  *,
};
use crate::{
  Execution,
  bytecode::Type,
  execute::ShardedMode,
  hints::{ArenaData, DeviceArenas},
  query::{RowChunks, Stored},
  trace::{
    Action,
    depth::{DepthPlan, Kind as DepthKind},
    plan::device::{Constants, Encoded, Source, Target},
  },
};
use multi_stark::{
  cuda::{DeviceMemoryReservation, DeviceTraceView},
  witness::TraceGenerator,
};
use std::{
  ffi::c_void,
  mem::MaybeUninit,
  ptr::NonNull,
  sync::{Arc, Mutex, RwLock, RwLockReadGuard},
};

const POLY_CONST: u32 = 0;
const POLY_VAR: u32 = 1;
const POLY_ADD: u32 = 2;
const POLY_SUB: u32 = 3;
const POLY_MUL: u32 = 4;
/// Must match `POLY_STACK` in `cuda/population.cu`.
const POLY_STACK: usize = 256;

/// The hint kind of a read of a record's advice arenas, after the word
/// hints of [`crate::trace::DEVICE_HINTS`] (`HINT_ARENA_READ` in
/// `cuda/population.cu`).
const HINT_ARENA_READ: u32 = 8;
const _: () =
  assert!(crate::trace::DEVICE_HINTS.len() == HINT_ARENA_READ as usize);

/// The depth column word of a circuit without one.
const NO_COLUMN: u32 = u32::MAX;
/// Depth slot kinds in a plan's depth section.
const DEPTH_EXACT: u32 = 0;
const DEPTH_GAP: u32 = 1;
const DEPTH_EXTERNAL: u32 = 2;

#[repr(C)]
#[derive(Clone, Copy)]
struct AiurFunction {
  code: *const u32,
  constants: *const u64,
  rows: *const u64,
  multiplicities: *const u64,
  /// Each query's recorded height, or null when the table tracks none.
  depths: *const u64,
  count: u64,
  first: u64,
  /// Query `q` is row `q - offset` of `rows`, `multiplicities` and `depths`.
  offset: u64,
  code_len: u32,
  scratch: u32,
  inputs: u32,
  outputs: u32,
  stride: u32,
  pad: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct AiurCallee {
  rows: *const u64,
  index: *const u32,
  multiplicities: *const u64,
  /// Each query's recorded height, or null when the table tracks none.
  depths: *const u64,
  /// Each row's query or ROM address, ascending, or null when the rows are
  /// the whole table.
  ids: *const u64,
  count: u64,
  mask: u32,
  inputs: u32,
  outputs: u32,
  stride: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct AiurCircuit {
  members: *const AiurFunction,
  callees: *const AiurCallee,
  real: u64,
  member_count: u32,
  width: u32,
  scratch: u32,
  lanes: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct AiurPopulationError {
  code: i32,
  op: u32,
  row: u64,
}

/// One advice arena on the device: bytes, or canonical words when `words`
/// is set; both null when empty.
#[repr(C)]
#[derive(Clone, Copy)]
struct AiurArena {
  bytes: *const u8,
  words: *const u64,
  len: u64,
}

unsafe extern "C" {
  fn aiur_gpu_memory_info(
    device: i32,
    free_bytes: *mut usize,
    total_bytes: *mut usize,
  ) -> i32;
  fn cudaSetDevice(device: i32) -> i32;
  fn cudaMemGetInfo(free: *mut usize, total: *mut usize) -> i32;
  fn cudaDeviceGetDefaultMemPool(
    mem_pool: *mut *mut c_void,
    device: i32,
  ) -> i32;
  fn cudaMemPoolSetAttribute(
    mem_pool: *mut c_void,
    attr: i32,
    value: *mut c_void,
  ) -> i32;
  fn cudaMemPoolTrimTo(
    mem_pool: *mut c_void,
    min_bytes_to_keep: usize,
  ) -> i32;
  fn aiur_gpu_population_threads() -> u64;
  fn aiur_gpu_malloc(
    device: i32,
    bytes: usize,
    output: *mut *mut c_void,
  ) -> i32;
  fn aiur_gpu_free(device: i32, pointer: *mut c_void) -> i32;
  fn aiur_gpu_host_alloc(bytes: usize, output: *mut *mut c_void) -> i32;
  fn aiur_gpu_host_free(pointer: *mut c_void) -> i32;
  fn aiur_gpu_upload(
    device: i32,
    destination: *mut c_void,
    source: *const c_void,
    bytes: usize,
  ) -> i32;
  fn aiur_gpu_upload_async(
    device: i32,
    destination: *mut c_void,
    source: *const c_void,
    bytes: usize,
  ) -> i32;
  fn aiur_gpu_stream_synchronize(device: i32) -> i32;
  fn aiur_gpu_event_create(device: i32, output: *mut *mut c_void) -> i32;
  fn aiur_gpu_event_destroy(device: i32, event: *mut c_void) -> i32;
  fn aiur_gpu_event_record(device: i32, event: *mut c_void) -> i32;
  fn aiur_gpu_event_synchronize(device: i32, event: *mut c_void) -> i32;
  fn aiur_gpu_download(
    device: i32,
    destination: *mut c_void,
    source: *const c_void,
    bytes: usize,
  ) -> i32;
  fn aiur_gpu_canonicalize(device: i32, words: *mut u64, count: u64) -> i32;
  fn aiur_gpu_build_index(
    device: i32,
    rows: *const u64,
    count: u64,
    inputs: u32,
    row_stride: u32,
    index: *mut u32,
    mask: u32,
  ) -> i32;
  fn aiur_gpu_populate(
    device: i32,
    circuit: *const AiurCircuit,
    arenas: *const AiurArena,
    arena_count: u64,
    output: *mut u64,
    base: u64,
    first: u64,
    rows: u64,
    height: u64,
    scratch: *mut u64,
    error: *mut AiurPopulationError,
    status: *mut AiurPopulationError,
  ) -> i32;
  fn aiur_gpu_count_ranges(
    device: i32,
    circuit: *const AiurCircuit,
    arenas: *const AiurArena,
    arena_count: u64,
    begin: u64,
    end: u64,
    threads: u64,
    rows: *mut u64,
    scratch: *mut u64,
    ranges: *mut u64,
    error: *mut AiurPopulationError,
    status: *mut AiurPopulationError,
  ) -> i32;
  fn aiur_gpu_error_string(status: i32) -> *const std::ffi::c_char;
}

fn check(status: i32, what: &str) -> Result<(), String> {
  if status == 0 {
    return Ok(());
  }
  // SAFETY: the CUDA runtime returns a static NUL-terminated string.
  let message =
    unsafe { std::ffi::CStr::from_ptr(aiur_gpu_error_string(status)) };
  Err(format!("{what}: CUDA error {status} ({})", message.to_string_lossy()))
}

/// The device bytes a shard may plan to hold: the device's memory minus a
/// safety reserve for CUDA context/driver/mempool headroom (by default
/// [`planning::DEFAULT_CUDA_MEMORY_RESERVE_BYTES`], capped at 1/8 of total
/// VRAM on smaller GPUs, or the explicit byte count in
/// `MULTI_STARK_CUDA_MIN_FREE_BYTES` when set).
pub(super) fn memory_budget(device: i32) -> Result<u64, String> {
  let (mut free, mut total) = (0usize, 0usize);
  // SAFETY: both output pointers refer to initialized, writable values.
  check(
    unsafe { aiur_gpu_memory_info(device, &mut free, &mut total) },
    "GPU memory information",
  )?;
  let total = total as u64;
  let reserve_override = match std::env::var("MULTI_STARK_CUDA_MIN_FREE_BYTES")
  {
    Ok(value) => Some(value.parse::<u64>().map_err(|e| {
      format!(
        "MULTI_STARK_CUDA_MIN_FREE_BYTES must be a byte count, not {value:?}: {e}"
      )
    })?),
    Err(std::env::VarError::NotPresent) => None,
    Err(e) => return Err(format!("MULTI_STARK_CUDA_MIN_FREE_BYTES: {e}")),
  };
  Ok(planning::cuda_memory_budget_from_total(total, reserve_override))
}

/// Free bytes on `device`, or zero if the query fails.
fn device_free(device: i32) -> u64 {
  let (mut free, mut total) = (0usize, 0usize);
  // SAFETY: both output pointers refer to initialized, writable values.
  let status = unsafe { aiur_gpu_memory_info(device, &mut free, &mut total) };
  if status == 0 { free as u64 } else { 0 }
}

/// Total VRAM bytes on `device`, or `None` if the query fails.
pub(super) fn device_total_bytes(device: i32) -> Option<u64> {
  let (mut free, mut total) = (0usize, 0usize);
  // SAFETY: both output pointers refer to initialized, writable values.
  let status = unsafe { aiur_gpu_memory_info(device, &mut free, &mut total) };
  (status == 0 && total > 0).then_some(total as u64)
}

/// Raw driver-free VRAM bytes on `device` from `cudaMemGetInfo`, EXCLUDING
/// idle pages held inside `cudaMallocAsync`'s default mempool. Synchronous
/// `cudaMalloc` allocations (`ResidentLde`, `shifted_coeffs_from_trace`,
/// `quotient`) can only draw from this pool; when it falls below a stage's
/// requirement, trimming the async mempool returns unused pages to the driver.
pub(super) fn device_driver_free_bytes(device: i32) -> Option<u64> {
  let (mut free, mut total) = (0usize, 0usize);
  // SAFETY: `cudaSetDevice` and `cudaMemGetInfo` write valid `usize` outputs.
  let status = unsafe {
    let s = cudaSetDevice(device);
    if s != 0 {
      return None;
    }
    cudaMemGetInfo(&mut free, &mut total)
  };
  (status == 0 && total > 0).then_some(free as u64)
}

/// CUDA `cudaMemPoolAttrReleaseThreshold` attribute tag (`driver_types.h`).
const CUDA_MEM_POOL_ATTR_RELEASE_THRESHOLD: i32 = 0x4;

/// Default upper bound on retained unused pages in the CUDA async mempool
/// (`min(total_vram / 24, 4 GiB)`): keeps a hot 4 GiB pool for `sppark` and
/// `v7_kernels` while guaranteeing `device_memory_info()` never overreports
/// Keep CUDA's default async mempool warm up to 85% of VRAM (overridable via
/// `AIUR_CUDA_MEMPOOL_CAP_MIB`) so `cudaMallocAsync` / `cudaFreeAsync` across
/// `ResidentLde`, `sppark`, and `v7_kernels` recycle scratch pages in
/// microseconds without OS VM teardown/remap churn; synchronous `cudaMalloc`
/// callers (`DeviceRecord`, `cuda_malloc_retry_trim`) trim on OOM retry.
pub(super) fn cap_default_mempool(device: i32) {
  let Some(total) = device_total_bytes(device) else {
    return;
  };
  let cap: u64 = std::env::var("AIUR_CUDA_MEMPOOL_CAP_MIB")
    .ok()
    .and_then(|raw| raw.trim().parse::<u64>().ok())
    .map(|mib| mib.saturating_mul(1 << 20))
    .unwrap_or_else(|| (total / 100).saturating_mul(85));
  // SAFETY: valid CUDA runtime calls with initialized stack pointers.
  unsafe {
    if cudaSetDevice(device) != 0 {
      return;
    }
    let mut pool: *mut c_void = std::ptr::null_mut();
    if cudaDeviceGetDefaultMemPool(&mut pool, device) == 0 && !pool.is_null() {
      let mut threshold = cap;
      let _ = cudaMemPoolSetAttribute(
        pool,
        CUDA_MEM_POOL_ATTR_RELEASE_THRESHOLD,
        (&mut threshold as *mut u64).cast::<c_void>(),
      );
      if device_driver_free_bytes(device).is_some_and(|free| free < total / 10) {
        let keep = usize::try_from(cap).unwrap_or(usize::MAX);
        let _ = cudaMemPoolTrimTo(pool, keep);
      }
    }
  }
}

/// Trims unused cached pages in `device`'s default async mempool down to
/// `keep_bytes`, returning the excess to the CUDA driver for synchronous
/// `cudaMalloc` without touching live allocations.
pub(super) fn trim_default_mempool(device: i32, keep_bytes: usize) {
  // SAFETY: valid CUDA runtime calls with initialized stack pointers.
  unsafe {
    if cudaSetDevice(device) != 0 {
      return;
    }
    let mut pool: *mut c_void = std::ptr::null_mut();
    if cudaDeviceGetDefaultMemPool(&mut pool, device) == 0 && !pool.is_null() {
      let _ = cudaMemPoolTrimTo(pool, keep_bytes);
    }
  }
}

/// CUDA runtime status code for `cudaErrorMemoryAllocation`.
const CUDA_ERROR_MEMORY_ALLOCATION: i32 = 2;

/// Maximum GPU scratch tile size used when downloading host-requested rows in
/// [`DeviceTrace::write_rows`]. Keeping each tile bounded (64 MiB) avoids
/// multi-GiB temporary device allocations when multi-stark falls back to host
/// `write_rows` under tight VRAM pressure.
const WRITE_ROWS_TILE_BYTES: usize = 64 << 20;

/// Target aligned host-cache chunk size (8 MiB) for small host-side
/// [`DeviceTrace::write_rows`] requests (e.g. `multi-stark`'s 512 KiB Rayon
/// pinning tiles). Amortizes GPU launches and stream synchronizations (~16×
/// larger than 512 KiB) while fitting `2×` active chunks per worker thread.
const WRITE_ROWS_CACHE_CHUNK_BYTES: usize = 8 << 20;

/// Baseline upper bound (512 MiB) on cached host chunks retained per
/// [`DeviceTrace`]; scaled up if needed so every Rayon worker has `2×` chunk
/// headroom without FIFO thrashing.
const WRITE_ROWS_CACHE_MAX_BYTES: usize = 512 << 20;

/// Maximum evicted chunk buffers kept page-faulted for immediate reuse by
/// [`HostChunkCache`], avoiding repeated `mmap`/`munmap` TLB shootdowns.
const WRITE_ROWS_CACHE_SPARE_BUFFERS: usize = 4;

/// A device allocation, freed on drop.
struct Buffer {
  device: i32,
  pointer: *mut c_void,
}
// SAFETY: the allocation is plain device memory owned by this value.
unsafe impl Send for Buffer {}
unsafe impl Sync for Buffer {}
impl Buffer {
  fn new(device: i32, bytes: usize) -> Result<Self, String> {
    let mut pointer = std::ptr::null_mut();
    // SAFETY: the out-pointer is valid for writing.
    let mut status =
      unsafe { aiur_gpu_malloc(device, bytes, &raw mut pointer) };
    if status == CUDA_ERROR_MEMORY_ALLOCATION {
      // Return idle default-pool pages retained by other streams/provers to
      // the driver before retrying the allocation once.
      multi_stark::cuda::release_device_memory();
      pointer = std::ptr::null_mut();
      // SAFETY: the out-pointer is valid for writing.
      status = unsafe { aiur_gpu_malloc(device, bytes, &raw mut pointer) };
    }
    check(status, "GPU population allocation")?;
    Ok(Self { device, pointer })
  }
  fn upload<T: Copy>(device: i32, data: &[T]) -> Result<Self, String> {
    let buffer = Self::new(device, size_of_val(data))?;
    buffer.write(0, data)?;
    Ok(buffer)
  }
  /// Copies `data` to byte offset `offset`.
  fn write<T: Copy>(&self, offset: usize, data: &[T]) -> Result<(), String> {
    // SAFETY: callers stay within the allocation; `data` is host memory.
    check(
      unsafe {
        aiur_gpu_upload(
          self.device,
          self.pointer.cast::<u8>().add(offset).cast(),
          data.as_ptr().cast(),
          size_of_val(data),
        )
      },
      "GPU population upload",
    )
  }
  /// Copies the allocation's first `words` words to the host.
  fn read(&self, words: usize) -> Result<Vec<u64>, String> {
    let mut values = vec![0u64; words];
    // SAFETY: callers stay within the allocation; `values` holds `words`.
    check(
      unsafe {
        aiur_gpu_download(
          self.device,
          values.as_mut_ptr().cast(),
          self.pointer,
          words * 8,
        )
      },
      "GPU population download",
    )?;
    Ok(values)
  }
  fn as_ptr<T>(&self) -> *mut T {
    self.pointer.cast()
  }
}
impl Drop for Buffer {
  fn drop(&mut self) {
    // SAFETY: allocated by `aiur_gpu_malloc` on this device, freed once.
    unsafe { aiur_gpu_free(self.device, self.pointer) };
  }
}

/// Allocates `bytes` of page-locked host memory through CUDA and rejects a
/// null return value.
fn host_alloc<T>(bytes: usize, what: &str) -> Result<NonNull<T>, String> {
  let mut pointer = MaybeUninit::<*mut c_void>::uninit();
  // SAFETY: `pointer.as_mut_ptr()` is valid for writing by `aiur_gpu_host_alloc`.
  check(unsafe { aiur_gpu_host_alloc(bytes, pointer.as_mut_ptr()) }, what)?;
  // SAFETY: `aiur_gpu_host_alloc` returned success (`cudaSuccess`), so it
  // initialized `pointer`.
  let pointer = unsafe { pointer.assume_init() };
  NonNull::new(pointer.cast::<T>())
    .ok_or_else(|| format!("{what}: allocator returned null pointer"))
}

/// Words in one page-locked staging buffer.
const STAGING_WORDS: usize = 8 << 20;

/// A page-locked host buffer of [`STAGING_WORDS`] words.
struct Staging(NonNull<u64>);
// SAFETY: the allocation is plain host memory owned by this value.
unsafe impl Send for Staging {}
impl Drop for Staging {
  fn drop(&mut self) {
    // SAFETY: allocated by `aiur_gpu_host_alloc`, freed once.
    unsafe { aiur_gpu_host_free(self.0.as_ptr().cast()) };
  }
}

/// Staging buffers kept between uploads: page-locking memory stalls every
/// other CUDA call in the process while it runs. At most
/// [`STAGING_POOL`] are kept; concurrent uploads beyond that allocate their
/// own and free them afterwards.
static STAGING: Mutex<Vec<Staging>> = Mutex::new(Vec::new());
const STAGING_POOL: usize = 8;

fn take_staging() -> Result<Staging, String> {
  if let Some(staging) =
    STAGING.lock().unwrap_or_else(std::sync::PoisonError::into_inner).pop()
  {
    return Ok(staging);
  }
  Ok(Staging(host_alloc(
    STAGING_WORDS * 8,
    "GPU population staging allocation",
  )?))
}

fn return_staging(staging: Staging) {
  let mut pool =
    STAGING.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
  if pool.len() < STAGING_POOL {
    pool.push(staging);
  }
}

/// A non-timing CUDA event used to fence double-buffered async staging copies
/// on the calling thread's per-thread stream.
struct CudaEvent {
  device: i32,
  handle: *mut c_void,
}

impl CudaEvent {
  fn new(device: i32) -> Result<Self, String> {
    let mut handle = std::ptr::null_mut();
    // SAFETY: `handle` is a valid writable out-pointer.
    check(
      unsafe { aiur_gpu_event_create(device, &raw mut handle) },
      "GPU population upload event creation",
    )?;
    Ok(Self { device, handle })
  }
  fn record(&self) -> Result<(), String> {
    // SAFETY: `self.handle` was created by `aiur_gpu_event_create` on `self.device`.
    check(
      unsafe { aiur_gpu_event_record(self.device, self.handle) },
      "GPU population upload event record",
    )
  }
  fn synchronize(&self) -> Result<(), String> {
    // SAFETY: `self.handle` was created by `aiur_gpu_event_create` on `self.device`.
    check(
      unsafe { aiur_gpu_event_synchronize(self.device, self.handle) },
      "GPU population upload event synchronization",
    )
  }
}

impl Drop for CudaEvent {
  fn drop(&mut self) {
    // SAFETY: created by `aiur_gpu_event_create` on `self.device`, destroyed once.
    unsafe { aiur_gpu_event_destroy(self.device, self.handle) };
  }
}

/// Batched asynchronous H2D uploader sharing at most two page-locked staging
/// buffers from [`STAGING`] across an entire record or arena upload, replacing
/// per-table `cudaStreamSynchronize` barriers with a single stream sync at
/// [`Self::finish`] (or on drop).
///
/// Small tables and descriptor arrays pack consecutively into the active
/// [`STAGING_WORDS`]-word pinned buffer and enqueue `aiur_gpu_upload_async`
/// immediately with zero synchronization; only when the active staging buffer
/// fills does it record an event and flip to the second staging buffer,
/// overlapping host packing with PCIe DMA and subsequent stream kernels.
struct UploadBatch {
  device: i32,
  staging: [Option<Staging>; 2],
  events: Option<[CudaEvent; 2]>,
  in_flight: [bool; 2],
  slot: usize,
  /// Used 8-byte words in `staging[slot]`.
  pos: usize,
  /// Whether [`Self::finish`] has already synchronized the stream.
  finished: bool,
}

impl UploadBatch {
  fn new(device: i32) -> Self {
    Self {
      device,
      staging: [None, None],
      events: None,
      in_flight: [false; 2],
      slot: 0,
      pos: 0,
      finished: false,
    }
  }

  fn ensure_slot(&mut self, slot: usize) -> Result<*mut u64, String> {
    if self.staging[slot].is_none() {
      self.staging[slot] = Some(take_staging()?);
    }
    Ok(
      self.staging[slot]
        .as_ref()
        .expect("staging slot initialized above")
        .0
        .as_ptr(),
    )
  }

  fn flip(&mut self) -> Result<(), String> {
    if self.events.is_none() {
      self.events =
        Some([CudaEvent::new(self.device)?, CudaEvent::new(self.device)?]);
    }
    let Some(events) = &self.events else {
      unreachable!("events initialized above");
    };
    events[self.slot].record()?;
    self.in_flight[self.slot] = true;
    self.slot ^= 1;
    self.pos = 0;
    if self.in_flight[self.slot] {
      events[self.slot].synchronize()?;
      self.in_flight[self.slot] = false;
    }
    let _ = self.ensure_slot(self.slot)?;
    Ok(())
  }

  fn reserve_words(&mut self, words: usize) -> Result<*mut u64, String> {
    debug_assert!(words > 0 && words <= STAGING_WORDS);
    if self.pos + words > STAGING_WORDS {
      self.flip()?;
    }
    let base = self.ensure_slot(self.slot)?;
    // SAFETY: `self.pos + words <= STAGING_WORDS`, and no in-flight DMA reads
    // `staging[self.slot][self.pos..STAGING_WORDS]`.
    Ok(unsafe { base.add(self.pos) })
  }

  /// Copies `data` into `buffer` starting at byte offset zero, chunked through
  /// the pinned staging buffers.
  fn write_slice<T: Copy>(
    &mut self,
    buffer: &Buffer,
    data: &[T],
  ) -> Result<(), String> {
    let total_bytes = size_of_val(data);
    if total_bytes == 0 {
      return Ok(());
    }
    debug_assert_eq!(self.device, buffer.device);
    let src = data.as_ptr().cast::<u8>();
    let max_bytes = STAGING_WORDS * 8;
    let mut done = 0usize;
    while done < total_bytes {
      let avail_words = STAGING_WORDS - self.pos;
      let remaining_bytes = total_bytes - done;
      let chunk_bytes = if remaining_bytes <= avail_words * 8 {
        remaining_bytes
      } else if avail_words >= (1 << 16) {
        // Fill remaining >= 512 KiB before flipping to avoid wasted tail space.
        avail_words * 8
      } else {
        self.flip()?;
        remaining_bytes.min(max_bytes)
      };
      let words = chunk_bytes.div_ceil(8);
      let dst_staging = self.reserve_words(words)?;
      // SAFETY: `dst_staging` holds `words * 8 >= chunk_bytes` writable bytes
      // in our pinned staging buffer, `src + done` holds `chunk_bytes` valid
      // bytes of `data`, and `buffer` holds `total_bytes` bytes.
      unsafe {
        std::ptr::copy_nonoverlapping(
          src.add(done),
          dst_staging.cast::<u8>(),
          chunk_bytes,
        );
        check(
          aiur_gpu_upload_async(
            self.device,
            buffer.pointer.cast::<u8>().add(done).cast(),
            dst_staging.cast(),
            chunk_bytes,
          ),
          "GPU population upload",
        )?;
      }
      self.pos += words;
      done += chunk_bytes;
    }
    Ok(())
  }

  /// Allocates a device buffer sized for `data` and enqueues its pinned H2D
  /// copy on the calling thread's stream.
  fn upload<T: Copy>(&mut self, data: &[T]) -> Result<Buffer, String> {
    let buffer = Buffer::new(self.device, size_of_val(data))?;
    self.write_slice(&buffer, data)?;
    Ok(buffer)
  }

  /// Copies `pieces`, concatenated, into `buffer` from word `offset` on.
  ///
  /// `parallel` packs on scoped OS threads (never Rayon), so callers holding
  /// the device record's state lock cannot deadlock against queued tile jobs.
  fn write_staged<T: Copy + Into<u64> + Sync>(
    &mut self,
    buffer: &Buffer,
    offset: usize,
    pieces: &[&[T]],
    parallel: bool,
  ) -> Result<(), String> {
    let total: usize = pieces.iter().map(|p| p.len()).sum();
    if total == 0 {
      return Ok(());
    }
    debug_assert_eq!(self.device, buffer.device);
    let avail = STAGING_WORDS - self.pos;
    if total > avail && (total <= STAGING_WORDS || avail < (1 << 16)) {
      self.flip()?;
    }
    // Pieces split at batch boundaries and into parallel-sized parts.
    const PART: usize = 1 << 17;
    let mut parts = Vec::new();
    let mut batch_start = offset;
    let mut used = 0usize;
    let flush = |batch: &mut Self,
                 parts: &mut Vec<(usize, &[T])>,
                 used: &mut usize,
                 batch_start: &mut usize|
     -> Result<(), String> {
      let buf_ptr = batch.reserve_words(*used)?;
      let base = buf_ptr as usize;
      let copy = move |&(at, piece): &(usize, &[T])| {
        // SAFETY: each part has its own range within the staging slice.
        let words = unsafe {
          std::slice::from_raw_parts_mut(
            (base as *mut u64).add(at),
            piece.len(),
          )
        };
        for (word, &value) in words.iter_mut().zip(piece) {
          *word = value.into();
        }
      };
      if parallel && *used >= (1 << 18) && parts.len() > 1 {
        let threads = std::thread::available_parallelism()
          .map_or(1, usize::from)
          .min(parts.len());
        let per_thread = parts.len().div_ceil(threads);
        std::thread::scope(|scope| {
          for chunk in parts.chunks(per_thread) {
            scope.spawn(move || {
              for part in chunk {
                copy(part);
              }
            });
          }
        });
      } else {
        for part in &*parts {
          copy(part);
        }
      }
      // SAFETY: the destination range lies within `buffer`, and `buf_ptr` is
      // page-locked and remains unmodified until its event/stream syncs.
      check(
        unsafe {
          aiur_gpu_upload_async(
            batch.device,
            buffer.pointer.cast::<u64>().add(*batch_start).cast(),
            buf_ptr.cast(),
            *used * 8,
          )
        },
        "GPU population upload",
      )?;
      batch.pos += *used;
      *batch_start += *used;
      *used = 0;
      parts.clear();
      Ok(())
    };
    for piece in pieces {
      let mut rest = *piece;
      while !rest.is_empty() {
        if self.pos == STAGING_WORDS {
          self.flip()?;
        }
        let avail = STAGING_WORDS - self.pos;
        let take = rest.len().min(PART).min(avail - used);
        parts.push((used, &rest[..take]));
        used += take;
        rest = &rest[take..];
        if used == avail {
          flush(self, &mut parts, &mut used, &mut batch_start)?;
        }
      }
    }
    if used > 0 {
      flush(self, &mut parts, &mut used, &mut batch_start)?;
    }
    Ok(())
  }

  /// Writes `rows` rows of `stride` words into `buffer` from word zero on,
  /// row `i` filled by `fill(i, row)`, packed into the pinned staging buffers,
  /// on scoped threads when `parallel`. Not on the Rayon pool: callers may
  /// hold the device record's state lock, and a Rayon worker waiting in a
  /// parallel loop can run a queued tile job that waits on that lock.
  fn write_gathered(
    &mut self,
    buffer: &Buffer,
    rows: usize,
    stride: usize,
    parallel: bool,
    fill: impl Fn(usize, &mut [u64]) + Sync,
  ) -> Result<(), String> {
    if rows == 0 || stride == 0 {
      return Ok(());
    }
    if stride > STAGING_WORDS {
      return Err("table row exceeds GPU population staging buffer".into());
    }
    debug_assert_eq!(self.device, buffer.device);
    let avail = STAGING_WORDS - self.pos;
    if rows.checked_mul(stride).map_or(avail < (1 << 16), |w| {
      w > avail && (w <= STAGING_WORDS || avail < (1 << 16))
    }) {
      self.flip()?;
    }
    let mut first = 0usize;
    while first < rows {
      let mut avail_rows = (STAGING_WORDS - self.pos) / stride;
      if avail_rows == 0 {
        self.flip()?;
        avail_rows = STAGING_WORDS / stride;
      }
      let count = avail_rows.min(rows - first);
      let words_needed = count * stride;
      let buf_ptr = self.reserve_words(words_needed)?;
      // SAFETY: `buf_ptr` holds `words_needed` writable words in our pinned
      // staging buffer, disjoint from any in-flight DMA.
      let words =
        unsafe { std::slice::from_raw_parts_mut(buf_ptr, words_needed) };
      if parallel && count > 4096 {
        let threads =
          std::thread::available_parallelism().map_or(1, usize::from);
        let per_thread = count.div_ceil(threads).max(4096) * stride;
        let fill = &fill;
        std::thread::scope(|scope| {
          for (part, words) in words.chunks_mut(per_thread).enumerate() {
            let start = first + part * (per_thread / stride);
            let mut pack = move || {
              for (i, row) in words.chunks_mut(stride).enumerate() {
                fill(start + i, row);
              }
            };
            if threads == 1 {
              pack();
            } else {
              scope.spawn(pack);
            }
          }
        });
      } else {
        for (i, row) in words.chunks_mut(stride).enumerate() {
          fill(first + i, row);
        }
      }
      // SAFETY: the destination range lies within `buffer`.
      check(
        unsafe {
          aiur_gpu_upload_async(
            self.device,
            buffer.pointer.cast::<u64>().add(first * stride).cast(),
            buf_ptr.cast(),
            words_needed * 8,
          )
        },
        "GPU population upload",
      )?;
      self.pos += words_needed;
      first += count;
    }
    Ok(())
  }

  fn release_resources(&mut self) {
    self.events = None;
    for slot in &mut self.staging {
      if let Some(staging) = slot.take() {
        return_staging(staging);
      }
    }
  }

  /// Synchronizes the calling thread's per-thread stream so all stream-ordered
  /// allocations, frees, async H2D uploads, canonicalizations, and index
  /// builds queued on it are globally visible across streams before returning
  /// pinned staging buffers to [`STAGING`].
  fn finish(mut self) -> Result<(), String> {
    self.finished = true;
    // SAFETY: synchronizes the calling thread's per-thread stream.
    let sync = check(
      unsafe { aiur_gpu_stream_synchronize(self.device) },
      "GPU population upload sync",
    );
    self.release_resources();
    sync
  }
}

impl Drop for UploadBatch {
  fn drop(&mut self) {
    if !self.finished {
      // Always drain pending async H2D transfers and stream-ordered frees
      // before returning pinned staging buffers to the global pool (error /
      // unwind path).
      // SAFETY: synchronizes the calling thread's per-thread stream.
      let _ = unsafe { aiur_gpu_stream_synchronize(self.device) };
    }
    self.release_resources();
  }
}

/// Device bytes of one launch workspace for `words` scratch words per
/// thread, as [`Workspace::new`] allocates it.
pub(super) fn workspace_bytes(words: u64) -> u64 {
  // SAFETY: the launch bound has no arguments or side effects.
  let scratch = unsafe { aiur_gpu_population_threads() }
    .saturating_mul(words.max(1))
    .saturating_mul(8);
  let bytes = allocated(u128::from(scratch))
    + allocated(size_of::<AiurPopulationError>() as u128);
  u64::try_from(bytes).unwrap_or(u64::MAX)
}

/// Device memory a `cudaMalloc` of `bytes` takes from the free pool.
/// Measured on an RTX PRO 6000 (CUDA 13, driver 595) with 2000 equal
/// requests each: a request above 1 MiB takes whole 2 MiB pages; smaller
/// ones are packed into shared 2 MiB pages at 1 KiB granularity, with
/// packing loss of up to a third (8 bytes took 1.0 KiB, 16385 took 17.4 KiB,
/// 512 KiB + 1 took 683 KiB of a page shared three ways), which twice the
/// rounded size, at most a page, bounds. A request of zero bytes allocates
/// eight.
fn allocated(bytes: u128) -> u128 {
  const PAGE: u128 = 2 << 20;
  const GRAIN: u128 = 1 << 10;
  let bytes = bytes.max(8);
  if bytes > PAGE / 2 {
    bytes.div_ceil(PAGE) * PAGE
  } else {
    (2 * bytes.div_ceil(GRAIN) * GRAIN).min(PAGE)
  }
}

/// Device bytes [`ArenaBuffers::upload`] allocates for `arenas`.
fn arena_bytes(arenas: &[ArenaData<'_>]) -> u128 {
  allocated(arenas.len().max(1) as u128 * size_of::<AiurArena>() as u128)
    + arenas
      .iter()
      .filter(|a| !a.is_empty())
      .map(|a| allocated(a.bytes() as u128))
      .sum::<u128>()
}

/// Device bytes the workspace pool can hold for concurrent calls needing
/// `workspaces` bytes each (see [`DevicePlans::scratch_bytes`]).
fn pooled_scratch(workspaces: &[u64]) -> u64 {
  let minimal = workspace_bytes(0);
  let limit = multi_stark::cuda::MAX_CONCURRENT_LDES;
  let scratch: Vec<u64> =
    workspaces.iter().copied().filter(|&bytes| bytes > minimal).collect();
  let widest = scratch.iter().copied().max().unwrap_or(0);
  widest
    .saturating_mul(scratch.len().min(limit) as u64)
    .saturating_add(minimal.saturating_mul(workspaces.len().min(limit) as u64))
}

/// A launch's scratch and failure report, reused across tiles.
struct Workspace {
  device: i32,
  scratch: Buffer,
  /// Words `scratch` holds.
  capacity: u64,
  error: Buffer,
  /// Page-locked host copy of `error`, written by each launch.
  status: NonNull<AiurPopulationError>,
  /// Set before an async launch that writes `status` and cleared after the
  /// launch synchronizes. When an error path drops the workspace early,
  /// `Drop` synchronizes the stream before freeing `status`.
  in_flight: bool,
}
// SAFETY: the buffers are owned by this value and used by one launch at a time.
unsafe impl Send for Workspace {}
impl Workspace {
  fn new(device: i32, capacity: u64) -> Result<Self, String> {
    let bytes = usize::try_from(capacity.saturating_mul(8))
      .map_err(|e| format!("population scratch size overflow: {e}"))?;
    let scratch = Buffer::new(device, bytes)?;
    let error = Buffer::new(device, size_of::<AiurPopulationError>())?;
    // Synchronize once so stream-ordered allocations are safe to reuse or drop
    // on any thread even if the first launch returns early (`rows == 0`).
    // SAFETY: synchronizes the calling thread's per-thread stream.
    check(
      unsafe { aiur_gpu_stream_synchronize(device) },
      "GPU population workspace sync",
    )?;
    let status = host_alloc(
      size_of::<AiurPopulationError>(),
      "GPU population status allocation",
    )?;
    Ok(Self { device, scratch, capacity, error, status, in_flight: false })
  }
}
impl Drop for Workspace {
  fn drop(&mut self) {
    if self.in_flight {
      // SAFETY: synchronizes the calling thread's per-thread stream before
      // releasing page-locked `status` and device buffers.
      let _ = unsafe { aiur_gpu_stream_synchronize(self.device) };
    }
    // SAFETY: allocated by `aiur_gpu_host_alloc`, freed once.
    unsafe { aiur_gpu_host_free(self.status.as_ptr().cast()) };
  }
}

/// A function's encoded plan with its placement, ready to upload.
struct Program {
  code: Vec<u32>,
  scratch: u32,
  inputs: u32,
  outputs: u32,
  /// Lookup slots its plan and depth section read.
  slots: Vec<u32>,
}

/// Device encodings of a backend's population plans, built once. Only the
/// members of selected device circuits are encoded; a circuit is filled on
/// the device only when all of its members can be.
pub(super) struct DevicePlans {
  programs: Vec<Option<Program>>,
  constants: Vec<u64>,
  /// Lookup slots in order: callee functions and ROM widths.
  callees: Vec<Source>,
  pub(super) circuits: Vec<bool>,
  /// Per function: why its plan cannot be encoded, with details such as the
  /// hint channel or map name; empty when it can.
  causes: Vec<Vec<(HostCause, String)>>,
  /// Per function circuit: whether `AIUR_GPU_TRACE_CIRCUITS` admits it.
  selected: Vec<bool>,
  /// Compiled writers bound by `AIUR_GPU_TRACE=compiled`.
  compiled: Option<Arc<compiled::Selection>>,
  /// Per function circuit: its members' arena-read sites, as (function,
  /// instruction).
  arena_sites: Vec<Vec<(usize, usize)>>,
}

fn map_kind(name: &str) -> Option<u32> {
  crate::trace::DEVICE_MAPS
    .iter()
    .position(|&m| m == name)
    .and_then(|i| u32::try_from(i).ok())
}

fn hint_kind(channel: &str) -> Option<u32> {
  crate::trace::DEVICE_HINTS
    .iter()
    .position(|&h| h == channel)
    .and_then(|i| u32::try_from(i).ok())
}

/// The device kind of a hint step: a word hint, or an arena read for a
/// channel keyed by two fields with field outputs, which a record can bind
/// to [`DeviceArenas`]. Host-only witness/metadata channels (`ixcc.guess.*`,
/// (`ixvm.params.*`, `stark.io.info`) are excluded.
fn step_hint_kind(action: &Action) -> Option<u32> {
  let Action::Hint { channel, key_type, r#type, .. } = action else {
    return None;
  };
  if channel.starts_with("ixcc.guess.")
    || channel.starts_with("ixvm.params.")
    || matches!(channel.as_str(), "stark.io.info")
  {
    return None;
  }
  hint_kind(channel).or_else(|| {
    let fields = |ty: &Type, n: Option<usize>| match ty {
      Type::Tuple { items } => {
        n.is_none_or(|n| items.len() == n)
          && items.iter().all(|t| *t == Type::Field)
      },
      _ => false,
    };
    (fields(key_type, Some(2))
      && (*r#type == Type::Field || fields(r#type, None)))
    .then_some(HINT_ARENA_READ)
  })
}

/// The instructions of function `f`'s arena-read hint sites.
fn arena_sites<B: WitnessField>(
  backend: &Backend<'_, '_, B>,
  f: usize,
) -> Vec<usize> {
  let mut sites: Vec<usize> = backend.plan.artifact.functions[f]
    .steps
    .iter()
    .filter_map(|step| match &step.action {
      Action::Hint { instruction, .. }
        if step_hint_kind(&step.action) == Some(HINT_ARENA_READ) =>
      {
        Some(*instruction)
      },
      _ => None,
    })
    .collect();
  sites.sort_unstable();
  sites.dedup();
  sites
}

/// Minimum evaluation-stack depth needed for `p` when commutative `Add`/`Mul`
/// children are emitted in Sethi-Ullman order (deeper child first).
fn polynomial_stack_need(p: &Polynomial) -> usize {
  match p {
    Polynomial::Const(_) | Polynomial::Var(_) => 1,
    Polynomial::Add(xs) | Polynomial::Mul(xs) => {
      let a = polynomial_stack_need(&xs[0]);
      let b = polynomial_stack_need(&xs[1]);
      if a == b { a + 1 } else { a.max(b) }
    },
    Polynomial::Sub(xs) => {
      let a = polynomial_stack_need(&xs[0]);
      let b = polynomial_stack_need(&xs[1]);
      a.max(b + 1)
    },
  }
}

/// Postfix tokens of `p`, reading physical column `column(c)` for each of
/// its columns `c`. Returns `None` if `p` would overflow `POLY_STACK` on the
/// device (`cuda/population.cu`), letting the circuit fall back to host
/// population instead of failing at GPU runtime.
fn polynomial(
  p: &Polynomial,
  constants: &mut Constants,
  out: &mut Vec<u32>,
  column: &impl Fn(usize) -> usize,
) -> Option<()> {
  if polynomial_stack_need(p) > POLY_STACK {
    return None;
  }
  polynomial_emit(p, constants, out, column)
}

fn polynomial_emit(
  p: &Polynomial,
  constants: &mut Constants,
  out: &mut Vec<u32>,
  column: &impl Fn(usize) -> usize,
) -> Option<()> {
  match p {
    Polynomial::Const(value) => {
      out.extend([POLY_CONST, constants.word(*value)? & 0x7fff_ffff]);
    },
    Polynomial::Var(c) => {
      out.extend([POLY_VAR, u32::try_from(column(*c)).ok()?]);
    },
    Polynomial::Add(xs) | Polynomial::Mul(xs) => {
      // Sethi-Ullman order for commutative ops: evaluate the deeper child
      // first so right-nested chains (`a + (b + (c + ...))`) stay at depth 2.
      let (first, second) =
        if polynomial_stack_need(&xs[1]) > polynomial_stack_need(&xs[0]) {
          (&xs[1], &xs[0])
        } else {
          (&xs[0], &xs[1])
        };
      polynomial_emit(first, constants, out, column)?;
      polynomial_emit(second, constants, out, column)?;
      out.extend([
        match p {
          Polynomial::Add(_) => POLY_ADD,
          _ => POLY_MUL,
        },
        0,
      ]);
    },
    Polynomial::Sub(xs) => {
      polynomial_emit(&xs[0], constants, out, column)?;
      polynomial_emit(&xs[1], constants, out, column)?;
      out.extend([POLY_SUB, 0]);
    },
  }
  Some(())
}

/// Encodes the plans of the functions `include` admits, with their own
/// constant pool and callee slots.
fn encode<B: WitnessField>(
  backend: &Backend<'_, '_, B>,
  include: impl Fn(usize) -> bool,
) -> (Vec<Option<Program>>, Constants, Vec<Source>) {
  let plan = &*backend.plan;
  let program = plan.program.program();
  let functions = program.functions.len();
  let mut constants = Constants::default();
  let table = std::cell::RefCell::new((Vec::new(), FxHashMap::default()));
  let used = std::cell::RefCell::new(Vec::new());
  let slot = |source: Source| {
    let (callees, slots) = &mut *table.borrow_mut();
    let next = u32::try_from(callees.len()).ok()?;
    let slot = *slots.entry(source).or_insert_with(|| {
      callees.push(source);
      next
    });
    used.borrow_mut().push(slot);
    Some(slot)
  };
  let programs = plan
    .fills
    .iter()
    .enumerate()
    .map(|(f, fill)| {
      if !include(f) {
        return None;
      }
      used.borrow_mut().clear();
      let chip = plan.members[f];
      let placement = &backend.placements[chip];
      let steps = &plan.artifact.functions[f].steps;
      let mut call = |callable: usize| {
        if callable >= functions {
          map_kind(&program.maps.get(callable - functions)?.name)
            .map(Target::Map)
        } else {
          slot(Source::Function(callable)).map(Target::Call)
        }
      };
      let mut hint = |instruction: usize| {
        steps.iter().find_map(|step| match &step.action {
          Action::Hint { instruction: i, .. } if *i == instruction => {
            step_hint_kind(&step.action)
          },
          _ => None,
        })
      };
      let mut rom = |width: usize| slot(Source::Rom(width));
      let column = |c: usize| placement.columns[c];
      let Encoded { mut code, scratch, inputs, outputs } =
        fill.encode(&mut call, &mut hint, &mut rom, &column, &mut constants)?;
      // The selector comes first: depth slot enables read it.
      code.push(u32::try_from(placement.selector).ok()?);
      encode_depth(
        &plan.depth,
        chip,
        &column,
        &mut call,
        &mut constants,
        &mut code,
      )?;
      code.push(u32::try_from(placement.writes.len()).ok()?);
      for write in &placement.writes {
        let mut tokens = vec![];
        polynomial(&write.value, &mut constants, &mut tokens, &|c| c)?;
        code.push(u32::try_from(write.column).ok()?);
        code.push(u32::try_from(tokens.len() / 2).ok()?);
        code.extend(tokens);
      }
      let mut slots = used.borrow().clone();
      slots.sort_unstable();
      slots.dedup();
      Some(Program { code, scratch, inputs, outputs, slots })
    })
    .collect();
  (programs, constants, table.into_inner().0)
}

/// Each depth range table's first word in the flat device count buffer, and
/// the buffer's length in words.
fn range_offsets(depth: &DepthPlan) -> (Vec<usize>, usize) {
  let mut offsets = vec![];
  let mut words = 0usize;
  for table in &depth.tables {
    offsets.push(words);
    words += 1 << table.width;
  }
  (offsets, words)
}

/// Appends circuit `chip`'s depth section, over physical columns `column`:
/// the depth column (or [`NO_COLUMN`]) and the slot count, then per exact,
/// gap or external slot its kind, its new columns as (column, limb width,
/// range-table offset) triples, its callee slots, its enable, and the count
/// and each of its callee query's arguments, each polynomial as a token
/// count and tokens.
fn encode_depth(
  depth: &DepthPlan,
  chip: usize,
  column: &impl Fn(usize) -> usize,
  call: &mut impl FnMut(usize) -> Option<Target>,
  constants: &mut Constants,
  code: &mut Vec<u32>,
) -> Option<()> {
  let (offsets, _) = range_offsets(depth);
  let fill = &depth.fills[chip];
  code.push(match fill.column {
    Some(c) => u32::try_from(column(c)).ok().filter(|&c| c != NO_COLUMN)?,
    None => NO_COLUMN,
  });
  let exact = fill
    .exact
    .iter()
    .map(|e| (DEPTH_EXACT, vec![], &e.enable, &e.args, &e.callees));
  let slots = fill.slots.iter().map(|slot| {
    let (kind, columns) = match slot.kind {
      DepthKind::Gap(first) => (
        DEPTH_GAP,
        depth
          .limbs
          .iter()
          .enumerate()
          .map(|(i, &(width, table))| {
            [column(first + i), width as usize, offsets[table]]
          })
          .collect(),
      ),
      DepthKind::External(c) => (DEPTH_EXTERNAL, vec![[column(c), 0, 0]]),
    };
    (kind, columns, &slot.enable, &slot.args, &slot.callees)
  });
  code.push(u32::try_from(fill.exact.len() + fill.slots.len()).ok()?);
  for (kind, columns, enable, args, callees) in exact.chain(slots) {
    code.push(kind);
    code.push(u32::try_from(columns.len()).ok()?);
    for word in columns.into_iter().flatten() {
      code.push(u32::try_from(word).ok()?);
    }
    code.push(u32::try_from(callees.len()).ok()?);
    for &callee in callees {
      match call(callee)? {
        Target::Call(slot) => code.push(slot),
        Target::Map(_) => return None,
      }
    }
    let mut push = |p: &Polynomial, code: &mut Vec<u32>| {
      let mut tokens = vec![];
      polynomial(p, constants, &mut tokens, column)?;
      code.push(u32::try_from(tokens.len() / 2).ok()?);
      code.extend(tokens);
      Some(())
    };
    push(enable, code)?;
    code.push(u32::try_from(args.len()).ok()?);
    for arg in args {
      push(arg, code)?;
    }
  }
  Some(())
}

/// Whether a member of function circuit `ci` has depth gap slots, whose
/// range-table counts are tallied by the GPU bytecode interpreter.
fn circuit_has_gaps<B: WitnessField>(
  backend: &Backend<'_, '_, B>,
  ci: usize,
) -> bool {
  backend.members[ci].iter().any(|&f| {
    backend.plan.depth.fills[backend.plan.members[f]]
      .slots
      .iter()
      .any(|slot| matches!(slot.kind, DepthKind::Gap(_)))
  })
}

/// Hint channels supported directly by `aiur-tracegen` compiled CUDA writers
/// even though the GPU bytecode interpreter (`cuda/population.cu`) does not
/// implement them.
fn is_compiled_only_hint(channel: &str) -> bool {
  matches!(
    channel,
    "u64.add2" | "u64.add3" | "goldilocks.inverse" | "goldilocks.ext5_inverse"
  )
}

/// Whether a member of function circuit `ci` has a depth column or depth
/// slots.
#[cfg(test)]
pub(super) fn circuit_has_depth<B: WitnessField>(
  backend: &Backend<'_, '_, B>,
  ci: usize,
) -> bool {
  backend.members[ci]
    .iter()
    .any(|&f| !backend.plan.depth.fills[backend.plan.members[f]].is_empty())
}

/// The host-only operations in function `f`'s population steps.
fn host_steps<B: WitnessField>(
  backend: &Backend<'_, '_, B>,
  f: usize,
) -> Vec<(HostCause, String)> {
  let maps = &backend.plan.program.program().maps;
  let mut causes = vec![];
  for step in &backend.plan.artifact.functions[f].steps {
    let cause = match &step.action {
      Action::Hint { channel, .. }
        if step_hint_kind(&step.action).is_none() =>
      {
        (HostCause::UnsupportedHint, format!("hint {channel}"))
      },
      Action::Call { name, .. }
        if map_kind(name).is_none() && maps.iter().any(|m| m.name == *name) =>
      {
        (HostCause::UnsupportedMap, format!("map {name}"))
      },
      _ => continue,
    };
    if !causes.contains(&cause) {
      causes.push(cause);
    }
  }
  causes.sort();
  causes
}

/// The circuits named in `AIUR_GPU_TRACE_CIRCUITS`, if it is set.
fn allowlist() -> Result<Option<Vec<String>>, String> {
  match std::env::var("AIUR_GPU_TRACE_CIRCUITS") {
    Ok(value) => {
      let names: Vec<_> = value
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
        .collect();
      Ok((!names.is_empty()).then_some(names))
    },
    Err(std::env::VarError::NotPresent) => Ok(None),
    Err(error) => Err(format!("AIUR_GPU_TRACE_CIRCUITS: {error}")),
  }
}

impl DevicePlans {
  /// Scratch words per launch thread for device circuit `ci`: its widest
  /// member plan when interpreted, none with a compiled writer. `members`
  /// lists each circuit's functions.
  fn scratch_words(&self, ci: usize, members: &[Vec<usize>]) -> u64 {
    if self.compiled.as_ref().is_some_and(|c| c.covers(ci)) {
      return 0;
    }
    members
      .get(ci)
      .into_iter()
      .flatten()
      .filter_map(|&f| self.programs[f].as_ref())
      .map(|p| u64::from(p.scratch))
      .max()
      .unwrap_or(0)
  }

  /// Device scratch the population launches can hold at once. Multi-stark
  /// fills up to `MAX_CONCURRENT_LDES` generated traces concurrently, at most
  /// one per device circuit, and each call takes a pooled workspace. The pool
  /// gives compiled writers (which need no scratch) only minimal workspaces,
  /// and gives an interpreted call the smallest pooled workspace that holds
  /// its scratch, superseding a smaller one it cannot use
  /// ([`DeviceRecord::workspace`]). So at most one minimal workspace per
  /// concurrent call and one scratch workspace, of at most the widest
  /// interpreted circuit's size, per concurrent interpreted call exist.
  /// Only the `enabled` circuits are counted.
  pub(super) fn scratch_bytes(
    &self,
    members: &[Vec<usize>],
    enabled: &[bool],
  ) -> u64 {
    let workspaces: Vec<u64> = (0..enabled.len())
      .filter(|&ci| enabled[ci])
      .map(|ci| workspace_bytes(self.scratch_words(ci, members)))
      .collect();
    pooled_scratch(&workspaces)
  }

  /// The function circuits the device can populate for `record`: device
  /// circuits whose arena-read sites all bind the record's device arenas.
  pub(super) fn supported<B: WitnessField>(
    &self,
    record: &Execution<B>,
  ) -> Vec<bool> {
    let arenas = self.record_arenas(record);
    (0..self.circuits.len())
      .map(|ci| {
        self.circuits[ci] && self.reads_arenas(record, arenas.as_ref(), ci)
      })
      .collect()
  }

  /// The function circuits the device populates for `record`: the device
  /// circuits its planner admitted.
  pub(super) fn enabled<B: WitnessField>(
    &self,
    record: &Execution<B>,
  ) -> Vec<bool> {
    let arenas = self.record_arenas(record);
    (0..self.circuits.len())
      .map(|ci| {
        self.circuits[ci]
          && record.host_population.admits(ci)
          && self.reads_arenas(record, arenas.as_ref(), ci)
      })
      .collect()
  }

  /// The advice arenas `record` binds to its arena-read sites: those of the
  /// first enabled device circuit site that has any.
  pub(super) fn record_arenas<B: WitnessField>(
    &self,
    record: &Execution<B>,
  ) -> Option<Arc<dyn DeviceArenas>> {
    self
      .arena_sites
      .iter()
      .zip(&self.circuits)
      .filter(|&(_, &on)| on)
      .flat_map(|(sites, _)| sites)
      .find_map(|&(f, i)| {
        record.hints.sites.get(f)?.get(i)?.as_ref()?.arenas.clone()
      })
  }

  /// Whether every arena-read site of circuit `ci` reads `arenas` in
  /// `record` ([`Self::record_arenas`]).
  fn reads_arenas<B: WitnessField>(
    &self,
    record: &Execution<B>,
    arenas: Option<&Arc<dyn DeviceArenas>>,
    ci: usize,
  ) -> bool {
    self.arena_sites.get(ci).is_none_or(|sites| {
      sites.iter().all(|&(f, i)| {
        let site = record.hints.sites.get(f).and_then(|s| s.get(i)?.as_ref());
        match (site.and_then(|s| s.arenas.as_ref()), arenas) {
          (Some(site), Some(arenas)) => site.identity() == arenas.identity(),
          _ => false,
        }
      })
    })
  }

  /// Whether the device can populate circuit `ci` for `record`: it is a
  /// device circuit and `record` binds its arena reads to device data.
  pub(super) fn supports<B: WitnessField>(
    &self,
    record: &Execution<B>,
    ci: usize,
  ) -> bool {
    self.circuits.get(ci).copied().unwrap_or(false)
      && self.reads_arenas(record, self.record_arenas(record).as_ref(), ci)
  }

  /// Whether circuit `ci` reads advice arenas.
  fn uses_arenas(&self, ci: usize) -> bool {
    self.arena_sites.get(ci).is_some_and(|sites| !sites.is_empty())
  }

  /// The advice arenas the `enabled` circuits read, if any do.
  fn arenas_for<B: WitnessField>(
    &self,
    record: &Execution<B>,
    enabled: &[bool],
  ) -> Option<Arc<dyn DeviceArenas>> {
    (0..enabled.len())
      .any(|ci| enabled[ci] && self.uses_arenas(ci))
      .then(|| self.record_arenas(record))
      .flatten()
  }

  /// The lookup slots function circuit `ci` reads: its compiled writer's,
  /// or its members' encoded plans'.
  fn slots_of(&self, ci: usize, members: &[Vec<usize>]) -> Vec<u32> {
    if let Some(slots) = self.compiled.as_ref().and_then(|c| c.slots(ci)) {
      return slots.to_vec();
    }
    members[ci]
      .iter()
      .filter_map(|&f| self.programs[f].as_ref())
      .flat_map(|p| p.slots.iter().copied())
      .collect()
  }

  /// Every table the `enabled` circuits read: their members' queries and
  /// their lookup slots' tables.
  fn sources_read<B: WitnessField>(
    &self,
    backend: &Backend<'_, '_, B>,
    enabled: &[bool],
  ) -> rustc_hash::FxHashSet<Source> {
    let mut read = rustc_hash::FxHashSet::default();
    for ci in (0..enabled.len()).filter(|&ci| enabled[ci]) {
      read.extend(backend.members[ci].iter().map(|&f| Source::Function(f)));
      read.extend(
        self
          .slots_of(ci, &backend.members)
          .into_iter()
          .map(|slot| self.callees[slot as usize]),
      );
    }
    read
  }

  /// The device bytes of `record`'s population as a function of the
  /// admitted circuits, as [`Self::record_bytes`] computes them.
  pub(super) fn record_model<B: WitnessField>(
    &self,
    backend: &Backend<'_, '_, B>,
    record: &Execution<B>,
  ) -> Result<RecordModel, String> {
    let tables = &record.queries.tables;
    let code: u128 =
      self.programs.iter().flatten().map(|p| p.code.len() as u128).sum();
    let fixed = allocated(code * 4)
      + allocated(self.constants.len() as u128 * 8)
      + allocated(8)
      + allocated(self.callees.len() as u128 * size_of::<AiurCallee>() as u128);
    let supported = self.supported(record);
    let mut sources: Vec<Source> = self.callees.clone();
    for (ci, &on) in supported.iter().enumerate() {
      if on {
        sources
          .extend(backend.members[ci].iter().map(|&f| Source::Function(f)));
      }
    }
    sources.sort_unstable_by_key(|&source| match source {
      Source::Function(f) => (0, f),
      Source::Rom(width) => (1, width),
    });
    sources.dedup();
    let index: FxHashMap<Source, usize> =
      sources.iter().enumerate().map(|(i, &s)| (s, i)).collect();
    let mut full = vec![0u128; sources.len()];
    for (i, &source) in sources.iter().enumerate() {
      let (count, stride, depths) = match source {
        Source::Function(f) => {
          let (inputs, outputs) = tables[f].widths();
          (tables[f].len(), inputs + outputs, tables[f].depths_len() != 0)
        },
        Source::Rom(width) => {
          (record.memory.width_cells(width).len(), width, false)
        },
      };
      if count == 0 {
        continue;
      }
      let lookups = self.callees.iter().filter(|&&c| c == source).count();
      full[i] = allocated((count as u128 * stride as u128).max(1) * 8)
        + allocated(count as u128 * 8) * (1 + u128::from(depths))
        + lookups as u128 * allocated(Image::index_slots(count)? as u128 * 4);
    }
    let circuits = (0..self.circuits.len())
      .map(|ci| {
        if !supported[ci] {
          return CircuitModel {
            read: vec![],
            members: 0,
            workspace: 0,
            arenas: false,
          };
        }
        let mut read: Vec<usize> = backend.members[ci]
          .iter()
          .map(|&f| index[&Source::Function(f)])
          .chain(
            self
              .slots_of(ci, &backend.members)
              .into_iter()
              .map(|slot| index[&self.callees[slot as usize]]),
          )
          .collect();
        read.sort_unstable();
        read.dedup();
        CircuitModel {
          read,
          members: allocated(
            (backend.members[ci].len() * size_of::<AiurFunction>()) as u128,
          ),
          workspace: workspace_bytes(self.scratch_words(ci, &backend.members)),
          arenas: self.uses_arenas(ci),
        }
      })
      .collect();
    let arenas = self
      .record_arenas(record)
      .map_or(0, |arenas| arena_bytes(&arenas.arenas()));
    Ok(RecordModel { fixed, full, circuits, shards: None, arenas })
  }

  /// [`Self::record_model`] for proving `record` with `layout`: when its
  /// device record is uploaded one shard image at a time
  /// ([`DeviceRecord::upload_sharded`]), using row references when recorded
  /// and active-circuit sharding otherwise. When `prefetch` is false, at most
  /// one shard image is charged at a time ([`ShardedMode::SingleImage`]).
  pub(super) fn record_model_for<B: WitnessField>(
    &self,
    backend: &Backend<'_, '_, B>,
    record: &Execution<B>,
    layout: &BatchLayout,
    prefetch: bool,
  ) -> Result<RecordModel, String> {
    let mut model = self.record_model(backend, record)?;
    let supported = self.supported(record);
    let image = Image::of(backend, self, record, &supported)?;
    let sharding = Sharding::new(&image, self, backend, record);
    let tables = &record.queries.tables;
    let circuits = image.circuits.len();
    let full_counts: Vec<usize> = image
      .tables
      .iter()
      .map(|t| match t.source {
        Source::Function(f) => tables[f].len(),
        Source::Rom(width) => record.memory.width_cells(width).len(),
      })
      .collect();
    let kind = match sharding {
      Sharding::Refs(ref_sharding) => {
        let count = |shard: &ShardLayout, ci: usize| -> Vec<(usize, usize)> {
          let (Some(circuit), Some(slice)) =
            (&image.circuits[ci], shard.circuits.get(ci))
          else {
            return vec![];
          };
          if slice.rows == 0 {
            return vec![];
          }
          let mut rows: FxHashMap<usize, usize> = FxHashMap::default();
          let lanes = circuit.lanes as usize;
          let slice_lo = slice.first * lanes;
          let slice_hi = (slice.first + slice.rows) * lanes;
          for m in &circuit.members {
            let Source::Function(f) = image.tables[m.table].source else {
              continue;
            };
            let Ok(first) = usize::try_from(m.first) else {
              continue;
            };
            let lo = slice_lo.max(first);
            let hi = slice_hi.min(first + tables[f].len());
            if lo >= hi {
              continue;
            }
            *rows.entry(m.table).or_default() += hi - lo;
            let Some(refs) = tables[f].refs.as_ref() else { continue };
            let (lo, hi) = (lo - first, hi - first);
            let blocks = lo >> crate::refs::BLOCK_SHIFT
              ..((hi - 1) >> crate::refs::BLOCK_SHIFT) + 1;
            ref_sharding.each_ref(refs, f, blocks, |site, _| {
              if let Some(Some(table)) = ref_sharding.targets[f].get(site) {
                *rows.entry(*table).or_default() += 1;
              }
              // Each alias holds at most one row of a key.
              if let Some(Some((_, aliases))) =
                ref_sharding.aliases[f].get(site)
              {
                for &(_, table) in aliases {
                  *rows.entry(table).or_default() += 1;
                }
              }
            });
          }
          let mut rows: Vec<(usize, usize)> = rows.into_iter().collect();
          rows.sort_unstable();
          rows
        };
        let per_shard = |shard: &ShardLayout| -> Vec<Vec<(usize, usize)>> {
          (0..circuits).map(|ci| count(shard, ci)).collect()
        };
        #[cfg(feature = "parallel")]
        let rows = layout.shards.par_iter().map(per_shard).collect();
        #[cfg(not(feature = "parallel"))]
        let rows = layout.shards.iter().map(per_shard).collect();
        let active: Vec<Vec<bool>> = layout
          .shards
          .iter()
          .map(|shard| {
            (0..circuits)
              .map(|ci| {
                image.circuits[ci].is_some()
                  && shard.circuits.get(ci).is_some_and(|sl| sl.rows > 0)
              })
              .collect()
          })
          .collect();
        ShardModelKind::Refs {
          rows,
          active,
          circuit_slots: ref_sharding.circuit_slots,
          full_counts,
        }
      },
      Sharding::Active(active) => {
        let member_slices: Vec<Vec<Vec<(usize, usize, usize)>>> = layout
          .shards
          .iter()
          .map(|shard| {
            (0..circuits)
              .map(|ci| {
                let (Some(circuit), Some(slice)) =
                  (&image.circuits[ci], shard.circuits.get(ci))
                else {
                  return vec![];
                };
                if slice.rows == 0 {
                  return vec![];
                }
                let mut out = vec![];
                let lanes = circuit.lanes as usize;
                let slice_lo = slice.first * lanes;
                let slice_hi = (slice.first + slice.rows) * lanes;
                for m in &circuit.members {
                  let Source::Function(f) = image.tables[m.table].source else {
                    continue;
                  };
                  let Ok(first) = usize::try_from(m.first) else {
                    continue;
                  };
                  let lo = slice_lo.max(first);
                  let hi = slice_hi.min(first + tables[f].len());
                  if lo < hi {
                    out.push((m.table, lo - first, hi - first));
                  }
                }
                out
              })
              .collect()
          })
          .collect();
        ShardModelKind::Active {
          circuit_slots: active.circuit_slots,
          member_slices,
          full_counts: active.full_counts,
        }
      },
    };
    model.shards =
      Some(ShardModel { image, kind, shards: layout.shards.len(), prefetch });
    Ok(model)
  }

  /// Per shard of `layout`, with every device circuit admitted: the image
  /// bound planning charges ([`Self::record_model_for`]), the image the
  /// gather builds, and the gather's seconds; and the whole record's
  /// device bytes.
  pub(super) fn shard_image_sizes<B: WitnessField>(
    &self,
    backend: &Backend<'_, '_, B>,
    record: &Execution<B>,
    layout: &BatchLayout,
  ) -> Result<Option<(Vec<(u64, u64, f64)>, u64)>, String> {
    let model = self.record_model_for(backend, record, layout, true)?;
    let Some(shards) = &model.shards else { return Ok(None) };
    let supported = self.supported(record);
    let image = &shards.image;
    let sharding = Sharding::new(image, self, backend, record);
    let sizes = layout
      .shards
      .iter()
      .enumerate()
      .map(|(s, shard)| {
        let rows = image.shard_rows(&sharding, record, shard, |_| true)?;
        let bound =
          u64::try_from(shards.shard_bytes(s, &supported)).unwrap_or(u64::MAX);
        Ok((bound, rows.bytes, rows.seconds))
      })
      .collect::<Result<_, String>>()?;
    Ok(Some((sizes, image.bytes()?)))
  }

  /// Per-shard device record bytes for proving `record` with `layout`, as
  /// [`Self::record_model_for`] bounds each shard (including prefetched
  /// neighbor residency when `prefetch` is true, advice arenas, and scratch).
  pub(super) fn shard_record_bytes_for<B: WitnessField>(
    &self,
    backend: &Backend<'_, '_, B>,
    record: &Execution<B>,
    layout: &BatchLayout,
    prefetch: bool,
  ) -> Result<Vec<u64>, String> {
    let model = self.record_model_for(backend, record, layout, prefetch)?;
    let enabled = self.enabled(record);
    if let Some(per_shard) = model.shard_bytes_vec(&enabled) {
      return Ok(per_shard);
    }
    let whole = self.record_bytes(backend, record)?;
    Ok(vec![whole; layout.shards.len()])
  }

  /// Device bytes population holds for `record`: the uploaded record and
  /// the launch workspaces of the circuits its planner admitted.
  pub(super) fn record_bytes<B: WitnessField>(
    &self,
    backend: &Backend<'_, '_, B>,
    record: &Execution<B>,
  ) -> Result<u64, String> {
    let enabled = self.enabled(record);
    let scratch = self.scratch_bytes(&backend.members, &enabled);
    let upload = Image::new(backend, self, record)?.bytes()?;
    let arenas = u64::try_from(
      self.arenas_for(record, &enabled).map_or(0, |a| arena_bytes(&a.arenas())),
    )
    .unwrap_or(u64::MAX);
    Ok(upload.saturating_add(scratch).saturating_add(arenas))
  }

  /// Categories and text for why function circuit `ci` stays on the host.
  pub(super) fn host_cause<B: WitnessField>(
    &self,
    backend: &Backend<'_, '_, B>,
    ci: usize,
  ) -> (Vec<HostCause>, String) {
    if self.circuits[ci] {
      return (vec![], "generated on device".to_owned());
    }
    let members = &backend.members[ci];
    let blocked: Vec<_> =
      members.iter().filter(|&&f| !self.causes[f].is_empty()).collect();
    if blocked.is_empty() {
      return if self.selected[ci] && self.compiled.is_some() {
        (
          vec![HostCause::NotCompiled],
          "no writer in the compiled bundle".to_owned(),
        )
      } else if self.selected[ci] {
        (vec![HostCause::EncodingLimit], "no device plan".to_owned())
      } else {
        (
          vec![HostCause::NotSelected],
          "not in AIUR_GPU_TRACE_CIRCUITS".to_owned(),
        )
      };
    }
    let mut causes: Vec<_> = blocked
      .iter()
      .flat_map(|&&f| self.causes[f].iter().map(|(c, _)| *c))
      .collect();
    if blocked.len() < members.len() {
      causes.push(HostCause::IneligibleGroup);
    }
    causes.sort();
    causes.dedup();
    let names: Vec<_> = blocked
      .iter()
      .map(|&&f| {
        let details: Vec<_> =
          self.causes[f].iter().map(|(_, d)| d.as_str()).collect();
        format!(
          "{} ({})",
          backend.plan.artifact.functions[f].name,
          details.join(", ")
        )
      })
      .collect();
    (causes, format!("unsupported population plans: {}", names.join(", ")))
  }

  /// Default `AIUR_GPU_TRACE` mode when the environment variable is unset.
  pub(super) const fn default_mode_when_unset(
    gpu_lookup_only: bool,
    has_gpu: bool,
    compiled_registered: bool,
  ) -> Option<&'static str> {
    if !gpu_lookup_only || !has_gpu {
      None
    } else if compiled_registered {
      Some("compiled-or-cpu")
    } else {
      Some("generated")
    }
  }

  /// The device population `AIUR_GPU_TRACE` selects. Unset, it is
  /// `compiled-or-cpu` when a compiled bundle is registered and a CUDA device
  /// with device lookups is available (compiled CUDA writers run for programs
  /// whose bundle matches, while uncovered circuits and unmatched programs use
  /// fast parallel CPU host population rather than the serialized GPU
  /// interpreter), `generated` when a CUDA device with device lookups is
  /// available without a compiled bundle, and host population otherwise (or
  /// with `AIUR_GPU_TRACE=cpu`). Explicit `AIUR_GPU_TRACE=compiled` stays
  /// strict (erroring on unmatched/stale bundles), while
  /// `AIUR_GPU_TRACE=compiled+generated` keeps the GPU interpreter fallback.
  pub(super) fn from_env<B: WitnessField>(
    backend: &Backend<'_, '_, B>,
  ) -> Result<Option<Self>, String> {
    let mode = match std::env::var("AIUR_GPU_TRACE") {
      Err(std::env::VarError::NotPresent) => {
        match Self::default_mode_when_unset(
          backend.gpu_lookup_only,
          planning::gpu_count() > 0,
          compiled::registered(),
        ) {
          Some(default_mode) => Ok(default_mode.to_owned()),
          None => Err(std::env::VarError::NotPresent),
        }
      },
      mode => mode,
    };
    match mode.as_deref() {
      Ok("generated") => {
        if !backend.gpu_lookup_only {
          return Err(
            "AIUR_GPU_TRACE=generated requires device lookups (unset AIUR_TRACE_ONLY_LOOKUPS=0)"
              .into(),
          );
        }
        Self::select(backend, allowlist()?.as_deref()).map(Some)
      },
      Ok(mode @ ("compiled" | "compiled-or-cpu" | "compiled+generated")) => {
        if !backend.gpu_lookup_only {
          return Err(format!(
            "AIUR_GPU_TRACE={mode} requires device lookups (unset AIUR_TRACE_ONLY_LOOKUPS=0)"
          ));
        }
        let fallback = match mode {
          "compiled" => compiled::Fallback::Strict,
          "compiled-or-cpu" => compiled::Fallback::Cpu,
          "compiled+generated" => compiled::Fallback::Interpreter,
          _ => unreachable!(),
        };
        let mut plans = Self::select(backend, allowlist()?.as_deref())?;
        // Compiled CUDA writers (`aiur-tracegen`) inline word hints such as
        // `u64.add2`/`u64.add3` and `goldilocks.{inverse,ext5_inverse}` and
        // have no interpreter bytecode encoding limits, so allow non-gap
        // circuits whose only interpreter blockers are compiled-only hints or
        // encoding limits to bind against a matching compiled bundle.
        let interp_circuits = plans.circuits.clone();
        let mut compiled_only_candidates = vec![false; plans.circuits.len()];
        for (ci, members) in backend.members.iter().enumerate() {
          if plans.circuits[ci] || !plans.selected[ci] || members.is_empty() {
            continue;
          }
          if circuit_has_gaps(backend, ci) {
            continue;
          }
          let eligible = members.iter().all(|&f| {
            plans.programs[f].is_some()
              || (!plans.causes[f].is_empty()
                && plans.causes[f].iter().all(|(cause, detail)| {
                  *cause == HostCause::EncodingLimit
                    || (*cause == HostCause::UnsupportedHint
                      && detail
                        .strip_prefix("hint ")
                        .is_some_and(is_compiled_only_hint))
                }))
          });
          if eligible {
            plans.circuits[ci] = true;
            compiled_only_candidates[ci] = true;
          }
        }
        let Some(selection) = compiled::select(
          backend,
          &mut plans.circuits,
          &mut plans.callees,
          fallback,
        )?
        else {
          return Ok(None);
        };
        for (ci, &was_candidate) in compiled_only_candidates.iter().enumerate() {
          if !was_candidate {
            continue;
          }
          if selection.covers(ci) {
            plans.arena_sites[ci] = backend.members[ci]
              .iter()
              .flat_map(|&f| {
                arena_sites(backend, f).into_iter().map(move |i| (f, i))
              })
              .collect();
          } else {
            plans.circuits[ci] =
              fallback == compiled::Fallback::Interpreter
                && interp_circuits[ci];
          }
        }
        plans.compiled = Some(Arc::new(selection));
        Ok(Some(plans))
      },
      Ok("cpu" | "") | Err(_) => Ok(None),
      Ok(other) => Err(format!(
        "AIUR_GPU_TRACE must be cpu, generated, compiled, compiled-or-cpu or compiled+generated, not {other:?}"
      )),
    }
  }

  /// Plans for every eligible circuit.
  #[cfg(test)]
  pub(super) fn new<B: WitnessField>(backend: &Backend<'_, '_, B>) -> Self {
    Self::select(backend, None).expect("no allowlist to reject")
  }

  /// Plans for the eligible circuits named in `allowlist` by circuit or
  /// member function name, or for every eligible circuit without one.
  pub(super) fn select<B: WitnessField>(
    backend: &Backend<'_, '_, B>,
    allowlist: Option<&[String]>,
  ) -> Result<Self, String> {
    let functions = &backend.plan.artifact.functions;
    let selected: Vec<bool> = backend
      .members
      .iter()
      .enumerate()
      .map(|(ci, members)| {
        allowlist.is_none_or(|names| {
          names.iter().any(|n| {
            *n == backend.names[ci]
              || members.iter().any(|&f| functions[f].name == *n)
          })
        })
      })
      .collect();
    if let Some(names) = allowlist {
      let unknown: Vec<_> = names
        .iter()
        .filter(|n| {
          !backend.names[..backend.members.len()].contains(n)
            && !functions.iter().any(|f| f.name == **n)
        })
        .map(String::as_str)
        .collect();
      if !unknown.is_empty() {
        return Err(format!(
          "AIUR_GPU_TRACE_CIRCUITS names no circuit or function: {}",
          unknown.join(", ")
        ));
      }
    }
    let (all, _, _) = encode(backend, |_| true);
    let causes: Vec<_> = all
      .iter()
      .enumerate()
      .map(|(f, program)| {
        if program.is_some() {
          return vec![];
        }
        let causes = host_steps(backend, f);
        if causes.is_empty() {
          vec![(HostCause::EncodingLimit, "encoding limit".to_owned())]
        } else {
          causes
        }
      })
      .collect();
    let circuits: Vec<bool> = backend
      .members
      .iter()
      .zip(&selected)
      .map(|(members, &selected)| {
        selected
          && !members.is_empty()
          && members.iter().all(|&f| all[f].is_some())
      })
      .collect();
    let mut include = vec![false; all.len()];
    for (ci, &on) in circuits.iter().enumerate() {
      if on {
        for &f in &backend.members[ci] {
          include[f] = true;
        }
      }
    }
    let (programs, constants, callees) = encode(backend, |f| include[f]);
    let arena_sites = backend
      .members
      .iter()
      .zip(&circuits)
      .map(|(members, &on)| {
        if !on {
          return vec![];
        }
        members
          .iter()
          .flat_map(|&f| {
            arena_sites(backend, f).into_iter().map(move |i| (f, i))
          })
          .collect()
      })
      .collect();
    Ok(Self {
      programs,
      constants: constants.values,
      callees,
      circuits,
      causes,
      selected,
      compiled: None,
      arena_sites,
    })
  }

  pub(super) fn compiled(&self) -> Option<&compiled::Selection> {
    self.compiled.as_deref()
  }

  /// One line naming how many function circuits population fills on the
  /// device, how many of those by compiled writers, and why the others stay
  /// on the host: circuits per combination of causes, most common first.
  pub(super) fn summary<B: WitnessField>(
    &self,
    backend: &Backend<'_, '_, B>,
  ) -> String {
    let device = self.circuits.iter().filter(|&&on| on).count();
    let compiled = self.compiled.as_deref().map_or_else(
      || "no compiled bundle".to_owned(),
      |selection| {
        format!(
          "{} by compiled writers (bundle {})",
          selection.bound(),
          selection.tag()
        )
      },
    );
    let mut reasons: std::collections::BTreeMap<String, usize> =
      std::collections::BTreeMap::new();
    for ci in (0..self.circuits.len()).filter(|&ci| !self.circuits[ci]) {
      let (causes, _) = self.host_cause(backend, ci);
      let causes: Vec<String> =
        causes.iter().map(|c| format!("{c:?}")).collect();
      *reasons.entry(causes.join("+")).or_default() += 1;
    }
    let mut reasons: Vec<_> = reasons.into_iter().collect();
    reasons.sort_by_key(|(_, count)| std::cmp::Reverse(*count));
    let reasons: Vec<String> = reasons
      .iter()
      .map(|(causes, count)| format!("{count} {causes}"))
      .collect();
    format!(
      "{device} of {} function circuits populated on the device, {compiled}; on the host: {}",
      self.circuits.len(),
      if reasons.is_empty() { "none".to_owned() } else { reasons.join("; ") }
    )
  }
}

/// [`DevicePlans::record_model`]: the bytes an upload holds whatever is
/// admitted, and what each table and circuit adds.
pub(super) struct RecordModel {
  fixed: u128,
  /// Per table: its bytes when some admitted circuit reads it.
  full: Vec<u128>,
  circuits: Vec<CircuitModel>,
  /// For a record uploaded one shard image at a time, the images' bounds,
  /// which replace the whole record's tables.
  shards: Option<ShardModel>,
  /// The record's advice arenas, held once whenever an admitted circuit
  /// reads them.
  arenas: u128,
}

enum ShardModelKind {
  /// Row-level sharding from recorded execution references.
  Refs {
    /// Per shard, per device circuit: `(table, row_count)` bounds.
    rows: Vec<Vec<Vec<(usize, usize)>>>,
    /// Per shard, per device circuit: whether the circuit has active rows.
    active: Vec<Vec<bool>>,
    /// Per circuit: callee slot indices used by the circuit.
    circuit_slots: Vec<Vec<usize>>,
    /// Per table: full row count in the execution record.
    full_counts: Vec<usize>,
  },
  /// Circuit-level sharding requiring no execution references.
  Active {
    /// Per circuit: sorted, deduped `(slot, table)` callee pairs.
    circuit_slots: Vec<Vec<(usize, usize)>>,
    /// Per shard, per circuit: `(table, lo, hi)` member row spans.
    member_slices: Vec<Vec<Vec<(usize, usize, usize)>>>,
    /// Per table: full row count in the execution record.
    full_counts: Vec<usize>,
  },
}

/// Bounds on the shard images of one layout ([`ShardRows`]).
struct ShardModel {
  image: Image,
  kind: ShardModelKind,
  shards: usize,
  /// Whether prefetching can hold an adjacent shard image concurrently.
  prefetch: bool,
}

impl ShardModel {
  /// Per-shard device bytes held during each shard when the `admitted`
  /// circuits are populated: either just that shard's image (`!prefetch`) or
  /// that shard's image plus its largest adjacent neighbor (`prefetch`).
  fn per_shard_bytes(&self, admitted: &[bool]) -> Vec<u128> {
    let raw: Vec<u128> =
      (0..self.shards).map(|s| self.shard_bytes(s, admitted)).collect();
    if !self.prefetch || raw.len() <= 1 {
      return raw;
    }
    (0..raw.len())
      .map(|s| {
        let prev = if s > 0 { raw[s - 1] } else { 0 };
        let next = if s + 1 < raw.len() { raw[s + 1] } else { 0 };
        raw[s].saturating_add(prev.max(next))
      })
      .collect()
  }

  /// The bound on shard `shard`'s image when the `admitted` circuits are
  /// populated.
  fn shard_bytes(&self, shard: usize, admitted: &[bool]) -> u128 {
    match &self.kind {
      ShardModelKind::Refs { rows, active, circuit_slots, full_counts } => {
        let mut counts = vec![0usize; self.image.tables.len()];
        let mut indexed = vec![false; self.image.callees.len()];
        for (ci, table_rows) in rows[shard].iter().enumerate() {
          if !admitted.get(ci).copied().unwrap_or(false) || !active[shard][ci] {
            continue;
          }
          for &(table, n) in table_rows {
            counts[table] = counts[table].saturating_add(n);
          }
          for &slot in &circuit_slots[ci] {
            indexed[slot] = true;
          }
        }
        for (c, &full) in counts.iter_mut().zip(full_counts) {
          *c = (*c).min(full);
        }
        u128::from(
          self
            .image
            .bytes_with(&counts, |_| true, Some(&indexed), Some(admitted))
            .unwrap_or(u64::MAX),
        )
      },
      ShardModelKind::Active { circuit_slots, member_slices, full_counts } => {
        let mut indexed = vec![false; self.image.callees.len()];
        let mut callee_table = vec![false; self.image.tables.len()];
        let mut member_range: Vec<Option<(usize, usize)>> =
          vec![None; self.image.tables.len()];
        for (ci, slices) in member_slices[shard].iter().enumerate() {
          if !admitted.get(ci).copied().unwrap_or(false) || slices.is_empty() {
            continue;
          }
          for &(slot, table) in &circuit_slots[ci] {
            indexed[slot] = true;
            callee_table[table] = true;
          }
          for &(table, lo, hi) in slices {
            member_range[table] = Some(match member_range[table] {
              Some((a, b)) => (a.min(lo), b.max(hi)),
              None => (lo, hi),
            });
          }
        }
        let counts: Vec<usize> = (0..self.image.tables.len())
          .map(|t| {
            if callee_table[t] {
              full_counts[t]
            } else {
              member_range[t].map_or(0, |(lo, hi)| hi - lo)
            }
          })
          .collect();
        u128::from(
          self
            .image
            .bytes_with(&counts, |_| false, Some(&indexed), Some(admitted))
            .unwrap_or(u64::MAX),
        )
      },
    }
  }
}

struct CircuitModel {
  /// Indices into [`RecordModel::full`].
  read: Vec<usize>,
  /// Its member descriptors.
  members: u128,
  /// One launch workspace.
  workspace: u64,
  /// Whether it reads the record's advice arenas.
  arenas: bool,
}

enum MarginalKind {
  Whole {
    table_refs: Vec<u32>,
  },
  ShardedRefs {
    table_counts: Vec<Vec<usize>>,
    slot_refs: Vec<Vec<u32>>,
    table_slots: Vec<Vec<usize>>,
    active_shards: Vec<Vec<usize>>,
  },
  ShardedActive {
    callee_refs: Vec<Vec<u32>>,
    slot_refs: Vec<Vec<u32>>,
    member_spans: Vec<Vec<Option<(usize, usize)>>>,
    active_shards: Vec<Vec<usize>>,
  },
}

/// Incremental marginal-byte tracker for [`Backend::fit_device_circuits`]:
/// computes the additional device bytes admitting one more circuit requires
/// given the tables already uploaded for previously admitted circuits.
pub(super) struct MarginalState<'a> {
  model: &'a RecordModel,
  has_arenas: bool,
  kind: MarginalKind,
}

impl MarginalState<'_> {
  /// Additional device bytes (tables, indexes, descriptors, arenas) that
  /// admitting circuit `ci` adds beyond currently committed circuits.
  pub(super) fn delta_bytes(&self, ci: usize) -> u128 {
    let circuit = &self.model.circuits[ci];
    let new_arena =
      if circuit.arenas && !self.has_arenas { self.model.arenas } else { 0 };
    let base = circuit.members + new_arena;
    match &self.kind {
      MarginalKind::Whole { table_refs } => {
        let tables: u128 = circuit
          .read
          .iter()
          .filter(|&&t| table_refs[t] == 0)
          .map(|&t| self.model.full[t])
          .sum();
        base + tables
      },
      MarginalKind::ShardedRefs {
        table_counts,
        slot_refs,
        table_slots,
        active_shards,
      } => {
        let Some(shards) = &self.model.shards else { return base };
        let ShardModelKind::Refs { rows, circuit_slots, full_counts, .. } =
          &shards.kind
        else {
          return base;
        };
        let mut max_shard = 0u128;
        for &s in &active_shards[ci] {
          let mut delta_s = 0u128;
          for &(t, n) in &rows[s][ci] {
            let old_c = table_counts[s][t].min(full_counts[t]);
            let new_c =
              table_counts[s][t].saturating_add(n).min(full_counts[t]);
            delta_s += shards
              .image
              .table_bytes(t, new_c, true)
              .saturating_sub(shards.image.table_bytes(t, old_c, true));
            for &slot in &table_slots[t] {
              if slot_refs[s][slot] > 0 {
                delta_s += Image::index_bytes(new_c)
                  .unwrap_or(0)
                  .saturating_sub(Image::index_bytes(old_c).unwrap_or(0));
              }
            }
          }
          for &slot in &circuit_slots[ci] {
            if slot_refs[s][slot] == 0 {
              let t = shards.image.callees[slot].0;
              let added = rows[s][ci]
                .binary_search_by_key(&t, |&(k, _)| k)
                .ok()
                .map_or(0, |idx| rows[s][ci][idx].1);
              let new_c =
                table_counts[s][t].saturating_add(added).min(full_counts[t]);
              delta_s += Image::index_bytes(new_c).unwrap_or(0);
            }
          }
          max_shard = max_shard.max(delta_s);
        }
        base + max_shard
      },
      MarginalKind::ShardedActive {
        callee_refs,
        slot_refs,
        member_spans,
        active_shards,
      } => {
        let Some(shards) = &self.model.shards else { return base };
        let ShardModelKind::Active {
          circuit_slots,
          member_slices,
          full_counts,
        } = &shards.kind
        else {
          return base;
        };
        let mut max_shard = 0u128;
        for &s in &active_shards[ci] {
          let mut delta_s = 0u128;
          for &(slot, t) in &circuit_slots[ci] {
            let full = full_counts[t];
            if full == 0 {
              continue;
            }
            if callee_refs[s][t] == 0 {
              let old_len = member_spans[s][t].map_or(0, |(lo, hi)| hi - lo);
              delta_s += shards
                .image
                .table_bytes(t, full, false)
                .saturating_sub(shards.image.table_bytes(t, old_len, false));
            }
            if slot_refs[s][slot] == 0 {
              delta_s += Image::index_bytes(full).unwrap_or(0);
            }
          }
          for &(t, lo, hi) in &member_slices[s][ci] {
            if callee_refs[s][t] == 0
              && !circuit_slots[ci].iter().any(|&(_, ct)| ct == t)
            {
              let old_len = member_spans[s][t].map_or(0, |(a, b)| b - a);
              let (a, b) = member_spans[s][t]
                .map_or((lo, hi), |(a, b)| (a.min(lo), b.max(hi)));
              delta_s += shards
                .image
                .table_bytes(t, b - a, false)
                .saturating_sub(shards.image.table_bytes(t, old_len, false));
            }
          }
          max_shard = max_shard.max(delta_s);
        }
        base + max_shard
      },
    }
  }

  /// Records that circuit `ci` has been admitted.
  pub(super) fn commit(&mut self, ci: usize) {
    let circuit = &self.model.circuits[ci];
    if circuit.arenas {
      self.has_arenas = true;
    }
    match &mut self.kind {
      MarginalKind::Whole { table_refs } => {
        for &t in &circuit.read {
          table_refs[t] += 1;
        }
      },
      MarginalKind::ShardedRefs {
        table_counts,
        slot_refs,
        active_shards,
        ..
      } => {
        let Some(shards) = &self.model.shards else { return };
        let ShardModelKind::Refs { rows, circuit_slots, .. } = &shards.kind
        else {
          return;
        };
        for &s in &active_shards[ci] {
          for &(t, n) in &rows[s][ci] {
            table_counts[s][t] = table_counts[s][t].saturating_add(n);
          }
          for &slot in &circuit_slots[ci] {
            slot_refs[s][slot] += 1;
          }
        }
      },
      MarginalKind::ShardedActive {
        callee_refs,
        slot_refs,
        member_spans,
        active_shards,
      } => {
        let Some(shards) = &self.model.shards else { return };
        let ShardModelKind::Active { circuit_slots, member_slices, .. } =
          &shards.kind
        else {
          return;
        };
        for &s in &active_shards[ci] {
          for &(slot, t) in &circuit_slots[ci] {
            callee_refs[s][t] += 1;
            slot_refs[s][slot] += 1;
          }
          for &(t, lo, hi) in &member_slices[s][ci] {
            member_spans[s][t] = Some(match member_spans[s][t] {
              Some((a, b)) => (a.min(lo), b.max(hi)),
              None => (lo, hi),
            });
          }
        }
      },
    }
  }
}

impl RecordModel {
  /// Per-shard device record bytes when `self` models sharded uploads, or
  /// `None` for a whole-record model.
  pub(super) fn shard_bytes_vec(&self, admitted: &[bool]) -> Option<Vec<u64>> {
    let shards = self.shards.as_ref()?;
    let arenas =
      if self.circuits.iter().zip(admitted).any(|(c, on)| *on && c.arenas) {
        self.arenas
      } else {
        0
      };
    let workspaces: Vec<u64> = self
      .circuits
      .iter()
      .zip(admitted)
      .filter(|(_, on)| **on)
      .map(|(c, _)| c.workspace)
      .collect();
    let scratch = pooled_scratch(&workspaces);
    let per_shard = shards
      .per_shard_bytes(admitted)
      .into_iter()
      .map(|bytes| {
        u64::try_from(bytes + arenas)
          .unwrap_or(u64::MAX)
          .saturating_add(scratch)
      })
      .collect();
    Some(per_shard)
  }

  /// [`DevicePlans::record_bytes`] when exactly the `admitted` device
  /// circuits are populated.
  pub(super) fn bytes(&self, admitted: &[bool]) -> u64 {
    if let Some(per_shard) = self.shard_bytes_vec(admitted) {
      return per_shard.into_iter().max().unwrap_or(0);
    }
    let arenas =
      if self.circuits.iter().zip(admitted).any(|(c, on)| *on && c.arenas) {
        self.arenas
      } else {
        0
      };
    let mut read = vec![false; self.full.len()];
    let mut upload = self.fixed + arenas;
    let mut workspaces = vec![];
    for (circuit, _) in
      self.circuits.iter().zip(admitted).filter(|(_, on)| **on)
    {
      for &table in &circuit.read {
        if !std::mem::replace(&mut read[table], true) {
          upload += self.full[table];
        }
      }
      upload += circuit.members;
      workspaces.push(circuit.workspace);
    }
    u64::try_from(upload)
      .unwrap_or(u64::MAX)
      .saturating_add(pooled_scratch(&workspaces))
  }

  /// Creates an incremental marginal-byte tracker starting from zero admitted
  /// circuits.
  pub(super) fn marginal_state(&self) -> MarginalState<'_> {
    let kind = match &self.shards {
      None => MarginalKind::Whole { table_refs: vec![0; self.full.len()] },
      Some(shards) => match &shards.kind {
        ShardModelKind::Refs { active, .. } => {
          let mut table_slots = vec![vec![]; shards.image.tables.len()];
          for (slot, &(t, _, _)) in shards.image.callees.iter().enumerate() {
            table_slots[t].push(slot);
          }
          let mut active_shards = vec![vec![]; self.circuits.len()];
          for (s, shard_active) in active.iter().enumerate() {
            for (ci, &on) in shard_active.iter().enumerate() {
              if on {
                active_shards[ci].push(s);
              }
            }
          }
          MarginalKind::ShardedRefs {
            table_counts: vec![
              vec![0; shards.image.tables.len()];
              shards.shards
            ],
            slot_refs: vec![vec![0; shards.image.callees.len()]; shards.shards],
            table_slots,
            active_shards,
          }
        },
        ShardModelKind::Active { member_slices, .. } => {
          let mut active_shards = vec![vec![]; self.circuits.len()];
          for (s, shard_slices) in member_slices.iter().enumerate() {
            for (ci, slices) in shard_slices.iter().enumerate() {
              if !slices.is_empty() {
                active_shards[ci].push(s);
              }
            }
          }
          MarginalKind::ShardedActive {
            callee_refs: vec![
              vec![0; shards.image.tables.len()];
              shards.shards
            ],
            slot_refs: vec![vec![0; shards.image.callees.len()]; shards.shards],
            member_spans: vec![
              vec![None; shards.image.tables.len()];
              shards.shards
            ],
            active_shards,
          }
        },
      },
    };
    MarginalState { model: self, has_arenas: false, kind }
  }
}

/// A device circuit's member in an [`Image`].
struct MemberImage {
  /// Index into [`Image::tables`].
  table: usize,
  code_offset: usize,
  code_len: u32,
  scratch: u32,
  inputs: u32,
  outputs: u32,
  first: u64,
}

struct CircuitImage {
  members: Vec<MemberImage>,
  real: u64,
  width: u32,
  scratch: u32,
  lanes: u32,
  /// Whether a member has gap slots, whose limbs use the range tables.
  gaps: bool,
}

/// An uploaded lookup table: a function's recorded queries, or the ROM
/// cells of one width in address order.
#[derive(Clone, Copy)]
struct TableImage {
  source: Source,
  count: usize,
  /// Words per row: inputs, then outputs (a ROM cell's words).
  stride: usize,
  /// Whether the table's recorded heights are uploaded with it.
  depths: bool,
}

/// Everything a device record holds except the query table contents, kept
/// on the host to rebuild the record after a release.
struct Image {
  code: Vec<u32>,
  constants: Vec<u64>,
  tables: Vec<TableImage>,
  /// Lookup slots in order: table index, inputs, outputs.
  callees: Vec<(usize, u32, u32)>,
  circuits: Vec<Option<CircuitImage>>,
  heights: Vec<usize>,
}

impl Image {
  fn new<B: WitnessField>(
    backend: &Backend<'_, '_, B>,
    plans: &DevicePlans,
    record: &Execution<B>,
  ) -> Result<Self, String> {
    Self::of(backend, plans, record, &plans.enabled(record))
  }

  /// The image of the `enabled` device circuits.
  fn of<B: WitnessField>(
    backend: &Backend<'_, '_, B>,
    plans: &DevicePlans,
    record: &Execution<B>,
    enabled: &[bool],
  ) -> Result<Self, String> {
    let tables = &record.queries.tables;
    let mut code: Vec<u32> = vec![];
    let mut offsets = vec![0; plans.programs.len()];
    for (f, program) in plans.programs.iter().enumerate() {
      if let Some(program) = program {
        offsets[f] = code.len();
        code.extend(&program.code);
      }
    }
    let read = plans.sources_read(backend, enabled);
    let mut needed: Vec<Source> = plans.callees.clone();
    needed.extend(read.iter().copied());
    needed.sort_unstable_by_key(|&source| match source {
      Source::Function(f) => (0, f),
      Source::Rom(width) => (1, width),
    });
    needed.dedup();
    let table_of: FxHashMap<Source, usize> =
      needed.iter().enumerate().map(|(i, &s)| (s, i)).collect();
    // Slots no enabled circuit reads keep their position with no rows.
    let uploaded = needed
      .iter()
      .map(|&source| match source {
        Source::Function(f) => {
          let (inputs, outputs) = tables[f].widths();
          let count = if read.contains(&source) { tables[f].len() } else { 0 };
          let depths = tables[f].depths_len() != 0;
          if depths && tables[f].depths_len() < count {
            return Err("query record is missing depth heights".to_owned());
          }
          Ok(TableImage { source, count, stride: inputs + outputs, depths })
        },
        Source::Rom(width) => Ok(TableImage {
          source,
          count: if read.contains(&source) {
            record.memory.width_cells(width).len()
          } else {
            0
          },
          stride: width,
          depths: false,
        }),
      })
      .collect::<Result<_, String>>()?;
    let callees = plans
      .callees
      .iter()
      .map(|&source| {
        let (inputs, outputs) = match source {
          Source::Function(f) => tables[f].widths(),
          Source::Rom(width) => (width, 0),
        };
        Ok((
          table_of[&source],
          u32::try_from(inputs)
            .map_err(|e| format!("callee width overflow: {e}"))?,
          u32::try_from(outputs)
            .map_err(|e| format!("callee width overflow: {e}"))?,
        ))
      })
      .collect::<Result<_, String>>()?;
    let count = backend.system.circuits.len();
    let mut circuits: Vec<Option<CircuitImage>> =
      (0..count).map(|_| None).collect();
    let mut heights = vec![0; count];
    for (ci, &on) in enabled.iter().enumerate() {
      if !on {
        continue;
      }
      let mut members = vec![];
      let mut first = 0u64;
      let mut scratch = 0;
      for &f in &backend.members[ci] {
        let (code_offset, code_len, mem_scratch, inputs, outputs) =
          if let Some(program) = plans.programs[f].as_ref() {
            (
              offsets[f],
              u32::try_from(program.code.len())
                .map_err(|e| format!("device plan too long: {e}"))?,
              program.scratch,
              program.inputs,
              program.outputs,
            )
          } else {
            if !plans.compiled.as_ref().is_some_and(|c| c.covers(ci)) {
              return Err(format!(
                "device circuit {ci} member {f} has neither an encoded plan nor a compiled writer"
              ));
            }
            let (inp, out) = tables[f].widths();
            (
              0,
              0,
              0,
              u32::try_from(inp)
                .map_err(|e| format!("member input width overflow: {e}"))?,
              u32::try_from(out)
                .map_err(|e| format!("member output width overflow: {e}"))?,
            )
          };
        members.push(MemberImage {
          table: table_of[&Source::Function(f)],
          code_offset,
          code_len,
          scratch: mem_scratch,
          inputs,
          outputs,
          first,
        });
        first += tables[f].len() as u64;
        scratch = scratch.max(mem_scratch);
      }
      let lanes = backend.circuit_lanes[ci];
      let real = usize::try_from(first)
        .map_err(|e| format!("row count overflow: {e}"))?;
      let phys_rows = real.div_ceil(lanes);
      heights[ci] = if phys_rows == 0 {
        0
      } else {
        phys_rows.checked_next_power_of_two().ok_or("trace height overflow")?
      };
      circuits[ci] = Some(CircuitImage {
        members,
        real: first,
        width: u32::try_from(backend.system.circuits[ci].main_width)
          .map_err(|e| format!("circuit width overflow: {e}"))?,
        scratch,
        lanes: u32::try_from(lanes)
          .map_err(|e| format!("circuit lanes overflow: {e}"))?,
        gaps: backend.members[ci].iter().any(|&f| {
          backend.plan.depth.fills[backend.plan.members[f]]
            .slots
            .iter()
            .any(|slot| matches!(slot.kind, DepthKind::Gap(_)))
        }),
      });
    }
    Ok(Self {
      code,
      constants: plans.constants.clone(),
      tables: uploaded,
      callees,
      circuits,
      heights,
    })
  }

  fn index_slots(count: usize) -> Result<usize, String> {
    count
      .max(1)
      .checked_mul(2)
      .and_then(usize::checked_next_power_of_two)
      .ok_or_else(|| "device index size overflow".into())
  }

  fn table_bytes(&self, table: usize, count: usize, rom_ids: bool) -> u128 {
    if count == 0 {
      return 0;
    }
    let t = self.tables[table];
    let mut bytes = allocated((count as u128 * t.stride as u128).max(1) * 8)
      + allocated(count as u128 * 8);
    if t.depths {
      bytes += allocated(count as u128 * 8);
    }
    if rom_ids && matches!(t.source, Source::Rom(_)) {
      bytes += allocated(count as u128 * 8);
    }
    bytes
  }

  fn index_bytes(count: usize) -> Result<u128, String> {
    if count == 0 {
      return Ok(0);
    }
    Ok(allocated(Self::index_slots(count)? as u128 * 4))
  }

  /// Device bytes [`Self::upload`] allocates.
  fn bytes(&self) -> Result<u64, String> {
    let counts: Vec<usize> = self.tables.iter().map(|t| t.count).collect();
    self.bytes_with(&counts, |_| false, None, None)
  }

  /// Device bytes [`Self::upload_rows_reuse`] allocates for `slices` and
  /// `indexed`.
  fn bytes_for_slices(
    &self,
    slices: &[TableSlice],
    indexed: &[bool],
  ) -> Result<u64, String> {
    let counts: Vec<usize> = slices.iter().map(TableSlice::len).collect();
    self.bytes_with(
      &counts,
      |i| matches!(slices[i], TableSlice::Gathered(_)),
      Some(indexed),
      None,
    )
  }

  /// Device bytes [`Self::upload_rows_reuse`] allocates for tables of `counts`
  /// rows, with per-table ROM `ids`, optional callee index filter, and
  /// optional admitted circuit filter.
  fn bytes_with(
    &self,
    counts: &[usize],
    rom_ids: impl Fn(usize) -> bool,
    indexed: Option<&[bool]>,
    admitted: Option<&[bool]>,
  ) -> Result<u64, String> {
    let mut bytes = allocated(self.code.len() as u128 * 4)
      + allocated(self.constants.len() as u128 * 8)
      + allocated(8);
    for (i, &count) in counts.iter().enumerate() {
      bytes += self.table_bytes(i, count, rom_ids(i));
    }
    for (slot, &(table, _, _)) in self.callees.iter().enumerate() {
      if indexed.is_some_and(|idx| !idx[slot]) {
        continue;
      }
      bytes += Self::index_bytes(counts[table])?;
    }
    bytes +=
      allocated(self.callees.len() as u128 * size_of::<AiurCallee>() as u128);
    for (ci, circuit) in self.circuits.iter().enumerate() {
      if let Some(circuit) = circuit
        && admitted.is_none_or(|a| a.get(ci).copied().unwrap_or(false))
      {
        bytes += allocated(
          (circuit.members.len() * size_of::<AiurFunction>()) as u128,
        );
      }
    }
    u64::try_from(bytes)
      .map_err(|e| format!("device record size overflow: {e}"))
  }

  /// Allocates the record on `device`, filling each query table's rows,
  /// multiplicities and heights with `fill`.
  fn upload(
    &self,
    device: i32,
    mut fill: impl FnMut(
      usize,
      &TableBuffers,
      &mut UploadBatch,
    ) -> Result<(), String>,
  ) -> Result<Resident, String> {
    let slices: Vec<TableSlice> = self
      .tables
      .iter()
      .map(|t| {
        if t.count == 0 {
          TableSlice::Empty
        } else {
          TableSlice::Range { start: 0, len: t.count }
        }
      })
      .collect();
    self.upload_rows_reuse(
      device,
      &slices,
      None,
      None,
      None,
      |i, _, buffers, batch| fill(i, buffers, batch),
    )
  }

  /// Allocates each table `i` according to `slices[i]` on `device`, filled by
  /// `fill`. When `prev` is provided, frees every stale table, index and
  /// descriptor before allocating anything new, and reuses matching contiguous
  /// tables, indexes and immutable code/constant buffers without re-uploading.
  /// Zero-row tables and non-indexed callee slots skip device allocation and
  /// index builds, sharing a single zeroed 8-byte sentinel
  /// (`index[0] == 0 == EMPTY`).
  fn upload_rows_reuse(
    &self,
    device: i32,
    slices: &[TableSlice],
    indexed: Option<&[bool]>,
    offsets: Option<&[Vec<u64>]>,
    prev: Option<Resident>,
    mut fill: impl FnMut(
      usize,
      &TableSlice,
      &TableBuffers,
      &mut UploadBatch,
    ) -> Result<(), String>,
  ) -> Result<Resident, String> {
    let mut batch = UploadBatch::new(device);
    let (code, constants, empty_zero, mut tables, mut indexes) = match prev {
      Some(mut prev) => {
        prev._descriptors.clear();
        let mut prev_tables = prev.tables;
        let mut prev_indexes = prev.indexes;
        for (i, slot_table) in prev_tables.iter_mut().enumerate() {
          let keep = matches!(
            (&*slot_table, &slices[i]),
            (Some(rt), TableSlice::Range { start, len })
              if rt.slice == ResidentSlice::Range { start: *start, len: *len }
          );
          if !keep {
            *slot_table = None;
          }
        }
        for (slot, &(table, _, _)) in self.callees.iter().enumerate() {
          let want_index =
            !slices[table].is_empty() && indexed.is_none_or(|idx| idx[slot]);
          if !want_index || prev_tables[table].is_none() {
            prev_indexes[slot] = None;
          }
        }
        (prev.code, prev.constants, prev.empty_zero, prev_tables, prev_indexes)
      },
      None => (
        batch.upload(&self.code)?,
        batch.upload(&self.constants)?,
        batch.upload(&[0u64])?,
        (0..self.tables.len()).map(|_| None).collect(),
        (0..self.callees.len()).map(|_| None).collect(),
      ),
    };
    for (i, table) in self.tables.iter().enumerate() {
      let count = slices[i].len();
      if count == 0 || tables[i].is_some() {
        continue;
      }
      let words =
        count.checked_mul(table.stride).ok_or("table size overflow")?;
      let buffers = TableBuffers {
        rows: Buffer::new(device, words.max(1) * 8)?,
        multiplicities: Buffer::new(device, count * 8)?,
        depths: table
          .depths
          .then(|| Buffer::new(device, count * 8))
          .transpose()?,
        ids: match (&slices[i], table.source) {
          (TableSlice::Gathered(ids), Source::Rom(_)) => {
            let ids: Vec<u64> = ids.iter().map(|&id| u64::from(id)).collect();
            Some(batch.upload(&ids)?)
          },
          _ => None,
        },
      };
      fill(i, &slices[i], &buffers, &mut batch)?;
      let slice = match &slices[i] {
        TableSlice::Range { start, len } => {
          ResidentSlice::Range { start: *start, len: *len }
        },
        TableSlice::Gathered(_) => ResidentSlice::Gathered,
        TableSlice::Empty => unreachable!("count > 0"),
      };
      tables[i] = Some(ResidentTable { slice, buffers });
    }
    let mut callees = Vec::with_capacity(self.callees.len());
    for (slot, &(table, inputs, outputs)) in self.callees.iter().enumerate() {
      let TableImage { stride, .. } = self.tables[table];
      let stride = u32::try_from(stride)
        .map_err(|e| format!("callee stride overflow: {e}"))?;
      let count = slices[table].len();
      if count == 0 || indexed.is_some_and(|idx| !idx[slot]) {
        callees.push(AiurCallee {
          rows: empty_zero.as_ptr(),
          index: empty_zero.as_ptr(),
          multiplicities: empty_zero.as_ptr(),
          depths: std::ptr::null(),
          ids: std::ptr::null(),
          count: 0,
          mask: 0,
          inputs,
          outputs,
          stride,
        });
        continue;
      }
      let size = Self::index_slots(count)?;
      let mask = u32::try_from(size - 1)
        .map_err(|e| format!("callee index overflow: {e}"))?;
      let buffers =
        &tables[table].as_ref().expect("non-empty table uploaded").buffers;
      if indexes[slot].is_none() {
        let index = Buffer::new(device, size * 4)?;
        // SAFETY: `index` holds `size` words; `rows` holds the table rows.
        check(
          unsafe {
            aiur_gpu_build_index(
              device,
              buffers.rows.as_ptr(),
              count as u64,
              inputs,
              stride,
              index.as_ptr(),
              mask,
            )
          },
          "GPU population callee index",
        )?;
        indexes[slot] = Some(index);
      }
      let index = indexes[slot].as_ref().expect("callee index built");
      callees.push(AiurCallee {
        rows: buffers.rows.as_ptr(),
        index: index.as_ptr(),
        multiplicities: buffers.multiplicities.as_ptr(),
        depths: buffers.depths_ptr(),
        ids: buffers.ids.as_ref().map_or(std::ptr::null(), |b| b.as_ptr()),
        count: count as u64,
        mask,
        inputs,
        outputs,
        stride,
      });
    }
    let callee_buffer = batch.upload(&callees)?;
    let callee_ptr = callee_buffer.as_ptr();
    // Pack every circuit's `AiurFunction` descriptors into one contiguous
    // device buffer so a shard upload performs 1 allocation + 1 H2D copy
    // instead of one per circuit.
    let total_members: usize = self
      .circuits
      .iter()
      .filter_map(Option::as_ref)
      .map(|c| c.members.len())
      .sum();
    let mut members_all = Vec::with_capacity(total_members);
    let mut member_spans = Vec::with_capacity(self.circuits.len());
    for (ci, circuit) in self.circuits.iter().enumerate() {
      let Some(circuit) = circuit else {
        member_spans.push(None);
        continue;
      };
      let start = members_all.len();
      for (member, m) in circuit.members.iter().enumerate() {
        let TableImage { stride, .. } = self.tables[m.table];
        let stride = u32::try_from(stride)
          .map_err(|e| format!("member stride overflow: {e}"))?;
        let count = slices[m.table].len();
        let offset =
          offsets.and_then(|o| o.get(ci)?.get(member).copied()).unwrap_or(0);
        let (rows, multiplicities, depths): (
          *const u64,
          *const u64,
          *const u64,
        ) = match &tables[m.table] {
          Some(entry) => (
            entry.buffers.rows.as_ptr::<u64>(),
            entry.buffers.multiplicities.as_ptr::<u64>(),
            entry.buffers.depths_ptr(),
          ),
          None => (
            empty_zero.as_ptr::<u64>(),
            empty_zero.as_ptr::<u64>(),
            std::ptr::null(),
          ),
        };
        members_all.push(AiurFunction {
          // SAFETY: offsets index the uploaded code.
          code: unsafe { code.as_ptr::<u32>().add(m.code_offset) },
          constants: constants.as_ptr(),
          rows,
          multiplicities,
          depths,
          count: count as u64,
          first: m.first,
          offset,
          code_len: m.code_len,
          scratch: m.scratch,
          inputs: m.inputs,
          outputs: m.outputs,
          stride,
          pad: 0,
        });
      }
      let member_count = u32::try_from(circuit.members.len())
        .map_err(|e| format!("too many circuit members: {e}"))?;
      member_spans.push(Some((start, member_count)));
    }
    let members_buffer = batch.upload(&members_all)?;
    let members_ptr = members_buffer.as_ptr::<AiurFunction>();
    let circuits = self
      .circuits
      .iter()
      .zip(member_spans)
      .map(|(circuit, span)| match (circuit, span) {
        (Some(circuit), Some((start, member_count))) => {
          // SAFETY: `start <= members_all.len()`, within `members_buffer`
          // (or `start == 0` when empty and `member_count == 0`).
          let members = unsafe { members_ptr.add(start) };
          Some(AiurCircuit {
            members,
            callees: callee_ptr,
            real: circuit.real,
            member_count,
            width: circuit.width,
            scratch: circuit.scratch,
            lanes: circuit.lanes,
          })
        },
        _ => None,
      })
      .collect();
    batch.finish()?;
    Ok(Resident {
      circuits,
      code,
      constants,
      empty_zero,
      tables,
      indexes,
      _descriptors: vec![callee_buffer, members_buffer],
    })
  }
}

/// Which rows of one [`Image::tables`] entry a shard image uploads.
#[derive(Clone, PartialEq, Eq)]
enum TableSlice {
  /// Not read by any active admitted circuit in this shard.
  Empty,
  /// Contiguous slice `start..start + len`, streamed directly without an
  /// `ids` indirection buffer.
  Range { start: usize, len: usize },
  /// Sparse gathered row/ROM indices, ascending (from recorded references).
  Gathered(Vec<u32>),
}

impl TableSlice {
  fn len(&self) -> usize {
    match self {
      Self::Empty => 0,
      Self::Range { len, .. } => *len,
      Self::Gathered(ids) => ids.len(),
    }
  }

  fn is_empty(&self) -> bool {
    self.len() == 0
  }
}

/// The rows of each record table that one trace shard's device rows read:
/// either row-gathered from recorded references ([`crate::refs`]) or
/// circuit-active (whole active callee tables plus contiguous member row
/// slices, with zero callee indexes for non-callee member tables).
pub(super) struct ShardRows {
  /// Per [`Image::tables`] entry: which rows to upload.
  tables: Vec<TableSlice>,
  /// Per [`Image::callees`] slot: whether an active admitted circuit in this
  /// shard looks up this slot.
  indexed: Vec<bool>,
  /// Per circuit, per member: the offset from a query to its row among its
  /// table's uploaded rows.
  offsets: Vec<Vec<u64>>,
  /// Device bytes of the image.
  bytes: u64,
  /// Host seconds the gather took.
  pub(super) seconds: f64,
}

/// How shard images are constructed for a per-shard device record.
enum Sharding {
  /// Row-level sharding from recorded execution references.
  Refs(RefSharding),
  /// Active-circuit sharding requiring no execution references.
  Active(ActiveSharding),
}

/// What gathering reference-based shard images needs beyond the [`Image`].
struct RefSharding {
  /// Per function: the [`Image::tables`] entry of each of its reference
  /// targets, if the image holds it.
  targets: Vec<Vec<Option<usize>>>,
  /// Per function: the bits of its references that hold the row.
  row_bits: Vec<u32>,
  /// Per function, per reference target: when it is a function `g` with
  /// aliases ([`crate::refs::FunctionRefs::aliases`]), `g` and each alias
  /// with its table, whose rows with the key of a referenced row of `g` a
  /// depth slot may read instead.
  aliases: Vec<Vec<Option<(usize, Vec<(usize, usize)>)>>>,
  /// Per circuit: callee slot indices looked up by the circuit.
  circuit_slots: Vec<Vec<usize>>,
}

/// What active-circuit sharding needs beyond the [`Image`].
struct ActiveSharding {
  /// Per circuit: sorted, deduped `(slot, table)` callee pairs.
  circuit_slots: Vec<Vec<(usize, usize)>>,
  /// Per [`Image::tables`] entry: full row count in `record`.
  full_counts: Vec<usize>,
}

impl Sharding {
  /// Uses reference-based sharding when every device circuit member recorded
  /// compact row references; otherwise uses active-circuit sharding, which
  /// needs no references and works with both native and interpreted records.
  fn new<B: WitnessField>(
    image: &Image,
    plans: &DevicePlans,
    backend: &Backend<'_, '_, B>,
    record: &Execution<B>,
  ) -> Self {
    match RefSharding::new(image, plans, backend, record) {
      Ok(refs) => Self::Refs(refs),
      Err(_) => {
        Self::Active(ActiveSharding::new(image, plans, backend, record))
      },
    }
  }

  fn label(&self) -> &'static str {
    match self {
      Self::Refs(_) => "refs",
      Self::Active(_) => "active-circuits",
    }
  }
}

impl ActiveSharding {
  fn new<B: WitnessField>(
    image: &Image,
    plans: &DevicePlans,
    backend: &Backend<'_, '_, B>,
    record: &Execution<B>,
  ) -> Self {
    let circuit_slots = (0..image.circuits.len())
      .map(|ci| {
        if image.circuits[ci].is_none() {
          return vec![];
        }
        let mut slots: Vec<(usize, usize)> = plans
          .slots_of(ci, &backend.members)
          .into_iter()
          .map(|slot| {
            let slot = slot as usize;
            (slot, image.callees[slot].0)
          })
          .collect();
        slots.sort_unstable();
        slots.dedup();
        slots
      })
      .collect();
    let full_counts = image
      .tables
      .iter()
      .map(|t| match t.source {
        Source::Function(f) => record.queries.tables[f].len(),
        Source::Rom(width) => record.memory.width_cells(width).len(),
      })
      .collect();
    Self { circuit_slots, full_counts }
  }
}

impl RefSharding {
  /// How `image`'s shard images are gathered from `record`'s references, or
  /// why they cannot be: a device circuit member's references are missing.
  fn new<B: WitnessField>(
    image: &Image,
    plans: &DevicePlans,
    backend: &Backend<'_, '_, B>,
    record: &Execution<B>,
  ) -> Result<Self, String> {
    let plan = backend
      .plan
      .program
      .ref_plan()
      .ok_or("execution recorded no row references")?;
    let tables = &record.queries.tables;
    let name = |f: usize| &backend.plan.artifact.functions[f].name;
    for circuit in image.circuits.iter().flatten() {
      for m in &circuit.members {
        let Source::Function(f) = image.tables[m.table].source else {
          return Err("a device circuit member is not a function".into());
        };
        if plan.functions.get(f).is_none_or(Option::is_none) {
          return Err(format!("{} records no references", name(f)));
        }
        match &tables[f].refs {
          Some(refs) if refs.overflowed() => {
            return Err(format!("{}'s references overflowed", name(f)));
          },
          Some(refs) if refs.is_compact() => {},
          _ => return Err(format!("{} has no compact references", name(f))),
        }
      }
    }
    let table_of: FxHashMap<Source, usize> =
      image.tables.iter().enumerate().map(|(i, t)| (t.source, i)).collect();
    let mut targets = vec![];
    let mut row_bits = vec![];
    let mut aliases = vec![];
    for function in &plan.functions {
      let Some(refs) = function else {
        targets.push(vec![]);
        row_bits.push(0);
        aliases.push(vec![]);
        continue;
      };
      aliases.push(
        refs
          .aliases
          .iter()
          .zip(&refs.targets)
          .map(|(functions, &target)| {
            let crate::refs::Target::Function(g) = target else { return None };
            let tables: Vec<(usize, usize)> = functions
              .iter()
              .filter_map(|&a| Some((a, *table_of.get(&Source::Function(a))?)))
              .collect();
            (!tables.is_empty()).then_some((g, tables))
          })
          .collect(),
      );
      targets.push(
        refs
          .targets
          .iter()
          .map(|&target| {
            let source = match target {
              crate::refs::Target::Function(g) => Source::Function(g),
              crate::refs::Target::Rom(width) => Source::Rom(width),
            };
            table_of.get(&source).copied()
          })
          .collect(),
      );
      row_bits.push(refs.row_bits);
    }
    let circuit_slots = (0..image.circuits.len())
      .map(|ci| {
        if image.circuits[ci].is_none() {
          return vec![];
        }
        let mut slots: Vec<usize> = plans
          .slots_of(ci, &backend.members)
          .into_iter()
          .map(|s| s as usize)
          .collect();
        slots.sort_unstable();
        slots.dedup();
        slots
      })
      .collect();
    Ok(Self { targets, row_bits, aliases, circuit_slots })
  }

  /// Visits each reference, as (target index, row or address), that
  /// function `f`'s rows of blocks `blocks` recorded in `refs`.
  fn each_ref(
    &self,
    refs: &crate::refs::TableRefs,
    f: usize,
    blocks: std::ops::Range<usize>,
    mut visit: impl FnMut(usize, usize),
  ) {
    let bits = self.row_bits[f];
    let mask = u32::try_from((1u64 << bits) - 1).expect("row_bits <= 32");
    let rows = blocks.start << crate::refs::BLOCK_SHIFT
      ..blocks.end << crate::refs::BLOCK_SHIFT;
    for &reference in refs.block_refs(blocks) {
      visit((reference >> bits) as usize, (reference & mask) as usize);
    }
    for (site, value) in refs.wide_refs(rows) {
      visit(site, value);
    }
  }
}

/// A bitmap of a table's rows that threads mark concurrently.
struct Marks(Vec<AtomicU64>);

impl Marks {
  fn new(rows: usize) -> Self {
    Self((0..rows.div_ceil(64)).map(|_| AtomicU64::new(0)).collect())
  }
  #[inline]
  fn set(&self, row: usize) {
    if let Some(word) = self.0.get(row / 64) {
      word.fetch_or(1 << (row % 64), Ordering::Relaxed);
    }
  }
  fn set_range(&self, rows: std::ops::Range<usize>) {
    let mut row = rows.start;
    while row < rows.end {
      let bit = row % 64;
      let take = (64 - bit).min(rows.end - row);
      let mask =
        if take == 64 { u64::MAX } else { ((1u64 << take) - 1) << bit };
      if let Some(word) = self.0.get(row / 64) {
        word.fetch_or(mask, Ordering::Relaxed);
      }
      row += take;
    }
  }
  fn ids(&self) -> Vec<u32> {
    let mut ids = vec![];
    for (w, word) in self.0.iter().enumerate() {
      let mut bits = word.load(Ordering::Relaxed);
      if bits == 0 {
        continue;
      }
      let base = u32::try_from(w * 64).expect("row index exceeds u32");
      while bits != 0 {
        ids.push(base + bits.trailing_zeros());
        bits &= bits - 1;
      }
    }
    ids
  }
}

impl Image {
  /// The shard image of the rows `shard` gives the circuits `include` admits.
  fn shard_rows<B: WitnessField>(
    &self,
    sharding: &Sharding,
    record: &Execution<B>,
    shard: &ShardLayout,
    include: impl Fn(usize) -> bool + Sync,
  ) -> Result<ShardRows, String> {
    match sharding {
      Sharding::Refs(refs) => {
        self.shard_rows_refs(refs, record, shard, include)
      },
      Sharding::Active(active) => {
        self.shard_rows_active(active, record, shard, include)
      },
    }
  }

  fn shard_rows_active<B: WitnessField>(
    &self,
    active: &ActiveSharding,
    record: &Execution<B>,
    shard: &ShardLayout,
    include: impl Fn(usize) -> bool,
  ) -> Result<ShardRows, String> {
    let start = std::time::Instant::now();
    let mut indexed = vec![false; self.callees.len()];
    let mut callee_table = vec![false; self.tables.len()];
    let mut member_range: Vec<Option<(usize, usize)>> =
      vec![None; self.tables.len()];
    for (ci, circuit) in self.circuits.iter().enumerate() {
      let (Some(circuit), Some(slice)) = (circuit, shard.circuits.get(ci))
      else {
        continue;
      };
      if slice.rows == 0 || !include(ci) {
        continue;
      }
      for &(slot, table) in &active.circuit_slots[ci] {
        indexed[slot] = true;
        callee_table[table] = true;
      }
      let lanes = circuit.lanes as usize;
      let slice_lo = slice.first * lanes;
      let slice_hi = (slice.first + slice.rows) * lanes;
      for m in &circuit.members {
        let Source::Function(f) = self.tables[m.table].source else {
          return Err("device circuit member is not a function".into());
        };
        let first = usize::try_from(m.first)
          .map_err(|err| format!("member offset exceeds host range: {err}"))?;
        let end = first + record.queries.tables[f].len();
        let lo = slice_lo.max(first);
        let hi = slice_hi.min(end);
        if lo >= hi {
          continue;
        }
        let (lo, hi) = (lo - first, hi - first);
        member_range[m.table] = Some(match member_range[m.table] {
          Some((prev_lo, prev_hi)) => (prev_lo.min(lo), prev_hi.max(hi)),
          None => (lo, hi),
        });
      }
    }
    let tables: Vec<TableSlice> = (0..self.tables.len())
      .map(|t| {
        if callee_table[t] {
          let len = active.full_counts[t];
          if len == 0 {
            TableSlice::Empty
          } else {
            TableSlice::Range { start: 0, len }
          }
        } else if let Some((lo, hi)) = member_range[t] {
          TableSlice::Range { start: lo, len: hi - lo }
        } else {
          TableSlice::Empty
        }
      })
      .collect();
    let offsets = self
      .circuits
      .iter()
      .map(|circuit| {
        let Some(circuit) = circuit else { return vec![] };
        circuit
          .members
          .iter()
          .map(|m| match &tables[m.table] {
            TableSlice::Range { start, .. } => *start as u64,
            TableSlice::Empty | TableSlice::Gathered(_) => 0,
          })
          .collect()
      })
      .collect();
    let bytes = self.bytes_for_slices(&tables, &indexed)?;
    Ok(ShardRows {
      tables,
      indexed,
      offsets,
      bytes,
      seconds: start.elapsed().as_secs_f64(),
    })
  }

  /// The shard image of the rows `shard` gives the circuits `include`
  /// admits, from `record`'s compacted references.
  fn shard_rows_refs<B: WitnessField>(
    &self,
    sharding: &RefSharding,
    record: &Execution<B>,
    shard: &ShardLayout,
    include: impl Fn(usize) -> bool + Sync,
  ) -> Result<ShardRows, String> {
    let start = std::time::Instant::now();
    let tables = &record.queries.tables;
    let marks: Vec<Marks> = self
      .tables
      .iter()
      .map(|t| match t.source {
        Source::Function(f) => Marks::new(tables[f].len()),
        Source::Rom(width) => {
          Marks::new(record.memory.width_cells(width).len())
        },
      })
      .collect();
    let mut indexed = vec![false; self.callees.len()];
    // Work items: a member's own rows, and runs of blocks of its references.
    const RUN: usize = 64;
    let mut work = vec![];
    for (ci, circuit) in self.circuits.iter().enumerate() {
      let (Some(circuit), Some(slice)) = (circuit, shard.circuits.get(ci))
      else {
        continue;
      };
      if slice.rows == 0 || !include(ci) {
        continue;
      }
      for &slot in &sharding.circuit_slots[ci] {
        indexed[slot] = true;
      }
      let lanes = circuit.lanes as usize;
      let slice_lo = slice.first * lanes;
      let slice_hi = (slice.first + slice.rows) * lanes;
      for m in &circuit.members {
        let Source::Function(f) = self.tables[m.table].source else {
          return Err("device circuit member is not a function".into());
        };
        let first = usize::try_from(m.first)
          .map_err(|err| format!("member offset exceeds host range: {err}"))?;
        let end = first + tables[f].len();
        let lo = slice_lo.max(first);
        let hi = slice_hi.min(end);
        if lo >= hi {
          continue;
        }
        let (lo, hi) = (lo - first, hi - first);
        marks[m.table].set_range(lo..hi);
        let blocks = lo >> crate::refs::BLOCK_SHIFT
          ..((hi - 1) >> crate::refs::BLOCK_SHIFT) + 1;
        let mut b = blocks.start;
        while b < blocks.end {
          work.push((f, b..(b + RUN).min(blocks.end)));
          b += RUN;
        }
      }
    }
    let mark = |(f, blocks): &(usize, std::ops::Range<usize>)| {
      let Some(refs) = tables[*f].refs.as_ref().filter(|r| r.is_compact())
      else {
        return Err(format!("function {f} has no row references"));
      };
      let targets = &sharding.targets[*f];
      let aliases = &sharding.aliases[*f];
      let mut buffer = vec![];
      sharding.each_ref(refs, *f, blocks.clone(), |site, row| {
        if let Some(Some(table)) = targets.get(site) {
          marks[*table].set(row);
        }
        if let Some(Some((g, aliases))) = aliases.get(site) {
          let key = tables[*g].input_in(row, &mut buffer);
          for &(alias, table) in aliases {
            if let Some(found) = tables[alias].lookup(key).1 {
              marks[table].set(found);
            }
          }
        }
      });
      Ok(())
    };
    #[cfg(feature = "parallel")]
    work.par_iter().try_for_each(mark)?;
    #[cfg(not(feature = "parallel"))]
    work.iter().try_for_each(mark)?;
    #[cfg(feature = "parallel")]
    let ids: Vec<Vec<u32>> = marks.par_iter().map(Marks::ids).collect();
    #[cfg(not(feature = "parallel"))]
    let ids: Vec<Vec<u32>> = marks.iter().map(Marks::ids).collect();
    drop(marks);
    let offsets = self
      .circuits
      .iter()
      .enumerate()
      .map(|(ci, circuit)| {
        let (Some(circuit), Some(slice)) = (circuit, shard.circuits.get(ci))
        else {
          return vec![];
        };
        let slice_lo = slice.first * (circuit.lanes as usize);
        circuit
          .members
          .iter()
          .map(|m| {
            let lo = usize::try_from(m.first)
              .map_or(0, |first| slice_lo.saturating_sub(first));
            let position = match u32::try_from(lo) {
              Ok(lo_u32) => ids[m.table].partition_point(|&id| id < lo_u32),
              Err(_) => ids[m.table].len(),
            };
            lo.saturating_sub(position) as u64
          })
          .collect()
      })
      .collect();
    let slices: Vec<TableSlice> = ids
      .into_iter()
      .map(|ids| {
        if ids.is_empty() {
          TableSlice::Empty
        } else {
          TableSlice::Gathered(ids)
        }
      })
      .collect();
    let bytes = self.bytes_for_slices(&slices, &indexed)?;
    Ok(ShardRows {
      tables: slices,
      indexed,
      offsets,
      bytes,
      seconds: start.elapsed().as_secs_f64(),
    })
  }
}

/// Fills a shard image's table `table` from `record` according to `slice`.
fn fill_table_slice<B: WitnessField>(
  device: i32,
  record: &Execution<B>,
  table: TableImage,
  slice: &TableSlice,
  buffers: &TableBuffers,
  batch: &mut UploadBatch,
  parallel: bool,
) -> Result<(), String> {
  match slice {
    TableSlice::Empty => Ok(()),
    TableSlice::Range { start, len } => fill_table_range(
      device, record, table, *start, *len, buffers, batch, parallel,
    ),
    TableSlice::Gathered(ids) => {
      fill_rows(device, record, table, ids, buffers, batch, parallel)
    },
  }
}

/// Fills a shard image's table `table` from `record`: the rows, counts,
/// heights of the queries or ROM cells `ids` lists, staged into `batch`.
fn fill_rows<B: WitnessField>(
  device: i32,
  record: &Execution<B>,
  table: TableImage,
  ids: &[u32],
  buffers: &TableBuffers,
  batch: &mut UploadBatch,
  parallel: bool,
) -> Result<(), String> {
  let stride = table.stride;
  match table.source {
    Source::Function(f) => {
      let table = &record.queries.tables[f];
      if table.static_map.is_some() {
        return Err("GPU population cannot read a map's table".into());
      }
      if ids.iter().any(|&id| id as usize >= table.len()) {
        return Err("missing query row".into());
      }
      if table.widths().0 + table.widths().1 != stride {
        return Err("query table stride changed".into());
      }
      batch.write_gathered(
        &buffers.rows,
        ids.len(),
        stride,
        parallel,
        |i, out| {
          let row = ids[i] as usize;
          match table.stored(row) {
            Stored::Narrow(values) => {
              for (out, &value) in out.iter_mut().zip(values) {
                *out = u64::from(value);
              }
            },
            Stored::Wide(values) => out.copy_from_slice(&B::words(values)),
            Stored::WideU64(values) => out.copy_from_slice(values),
            Stored::Mixed => table.row_words(row, out),
          }
        },
      )?;
      batch.write_gathered(
        &buffers.multiplicities,
        ids.len(),
        1,
        parallel,
        |i, out| {
          out[0] = table.count(ids[i] as usize);
        },
      )?;
      if let Some(depths) = &buffers.depths {
        if table.depths_len() < table.len() {
          return Err("query record is missing depth heights".into());
        }
        batch.write_gathered(depths, ids.len(), 1, parallel, |i, out| {
          out[0] = table.depth(ids[i] as usize);
        })?;
      }
    },
    Source::Rom(width) => {
      let cells = record.memory.width_cells(width);
      if ids.iter().any(|&id| id as usize >= cells.len()) {
        return Err("missing ROM cell".into());
      }
      batch.write_gathered(
        &buffers.rows,
        ids.len(),
        stride,
        parallel,
        |i, out| {
          if let Some(words) = cells.row_words(ids[i] as usize) {
            match words {
              crate::memory::RomRow::Wide(slice) => {
                out.copy_from_slice(&B::words(slice));
              },
              crate::memory::RomRow::Narrow(slice) => {
                for (dst, &w) in out.iter_mut().zip(slice) {
                  *dst = u64::from(w);
                }
              },
            }
          }
        },
      )?;
      batch.write_gathered(
        &buffers.multiplicities,
        ids.len(),
        1,
        parallel,
        |i, out| {
          out[0] = cells.multiplicity(ids[i] as usize).unwrap_or(0);
        },
      )?;
    },
  }
  // SAFETY: the buffer holds `ids.len() * stride` words.
  check(
    unsafe {
      aiur_gpu_canonicalize(
        device,
        buffers.rows.as_ptr(),
        (ids.len() * stride) as u64,
      )
    },
    "GPU population canonicalization",
  )
}

/// One uploaded query table: its rows, multiplicities and, when tracked,
/// recorded heights; in a shard image, a ROM table's addresses too.
struct TableBuffers {
  rows: Buffer,
  multiplicities: Buffer,
  depths: Option<Buffer>,
  ids: Option<Buffer>,
}

impl TableBuffers {
  fn depths_ptr(&self) -> *const u64 {
    self.depths.as_ref().map_or(std::ptr::null(), |d| d.as_ptr())
  }
}

/// A record's advice arenas on the device.
struct ArenaBuffers {
  /// One [`AiurArena`] per arena.
  descriptors: Buffer,
  count: u64,
  _data: Vec<Buffer>,
}

impl ArenaBuffers {
  fn upload(device: i32, arenas: &[ArenaData<'_>]) -> Result<Self, String> {
    let mut batch = UploadBatch::new(device);
    let mut data = vec![];
    let mut descriptors = Vec::with_capacity(arenas.len());
    for arena in arenas {
      let mut descriptor = AiurArena {
        bytes: std::ptr::null(),
        words: std::ptr::null(),
        len: arena.len() as u64,
      };
      match arena {
        _ if arena.is_empty() => {},
        ArenaData::Bytes(bytes) => {
          let buffer = batch.upload(bytes)?;
          descriptor.bytes = buffer.as_ptr::<u8>();
          data.push(buffer);
        },
        ArenaData::Words(words) => {
          let buffer = batch.upload(words.as_ref())?;
          descriptor.words = buffer.as_ptr::<u64>();
          data.push(buffer);
        },
      }
      descriptors.push(descriptor);
    }
    let descriptor_buffer = batch.upload(&descriptors)?;
    batch.finish()?;
    Ok(Self {
      descriptors: descriptor_buffer,
      count: descriptors.len() as u64,
      _data: data,
    })
  }

  /// The arguments of a launch reading `arenas`.
  fn launch(arenas: Option<&Self>) -> (*const AiurArena, u64) {
    arenas.map_or((std::ptr::null(), 0), |a| {
      (a.descriptors.as_ptr::<AiurArena>().cast_const(), a.count)
    })
  }
}

/// Which rows of a table a [`ResidentTable`] holds on the device.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ResidentSlice {
  /// Contiguous range `start..start + len` (no ROM `ids` buffer).
  Range { start: usize, len: usize },
  /// Sparse gathered rows (not reused across shard images).
  Gathered,
}

/// One resident table and the row span it holds.
struct ResidentTable {
  slice: ResidentSlice,
  buffers: TableBuffers,
}

/// A record's device allocations.
struct Resident {
  circuits: Vec<Option<AiurCircuit>>,
  /// Immutable program/constant/sentinel device buffers reused across shard
  /// transitions.
  code: Buffer,
  constants: Buffer,
  empty_zero: Buffer,
  /// Each [`Image::tables`] entry's buffers (`None` when `count == 0`).
  tables: Vec<Option<ResidentTable>>,
  /// Per [`Image::callees`] slot: its hash index buffer (`None` when empty or
  /// not indexed in this image).
  indexes: Vec<Option<Buffer>>,
  /// Per-image descriptor buffers (`callee_buffer` and packed `members`).
  _descriptors: Vec<Buffer>,
}

/// Host copy of an uploaded table's canonical rows, multiplicities and
/// heights (empty when untracked).
struct Spilled {
  rows: Vec<u64>,
  multiplicities: Vec<u64>,
  depths: Vec<u64>,
}

#[derive(Default)]
struct State {
  resident: Option<Resident>,
  /// Host copy of each uploaded table, taken by the first release.
  spilled: Option<Vec<Spilled>>,
  /// The shard image `resident` holds, for a per-shard record.
  shard: Option<Arc<ShardRows>>,
  /// The next shard's image, uploaded while the current one proves
  /// ([`DeviceRecord::prefetch`]).
  next: Option<(Arc<ShardRows>, Resident)>,
  /// The advice arenas, kept across shard images.
  arenas: Option<ArenaBuffers>,
}

/// Reusable device download buffer for host-fallback
/// [`DeviceTrace::write_rows`].
struct DownloadTile {
  buffer: Buffer,
  bytes: usize,
}

/// One proof's device-resident record tables and circuit descriptors.
pub(super) struct DeviceRecord {
  device: i32,
  image: Image,
  state: RwLock<State>,
  /// Address of the execution record this was uploaded from.
  origin: *const (),
  /// That record while an [`Attached`] guard lends it: a release then
  /// keeps no host copy, and the next tile uploads from the record again.
  restore: RwLock<Option<RecordOrigin>>,
  /// Launch workspaces, reused by tiles and freed with the record.
  workspaces: Mutex<Vec<Workspace>>,
  /// Serializes host-fallback [`DeviceTrace::write_rows`] calls and caches the
  /// device download tile across small host evaluation chunks (e.g. rayon
  /// pinning tiles) so parallel callers hold at most one bounded download tile
  /// and one interpreter workspace without per-chunk device allocation churn.
  /// Always acquired outside `state` (never while `state` is held).
  write_rows_tile: Mutex<Option<DownloadTile>>,
  /// Whether multi-stark's release requests free the record.
  releasable: bool,
  /// Device bytes of the uploaded record.
  bytes: u64,
  compiled: Option<Arc<compiled::Selection>>,
  /// Depth range-table uses of every real row of the device circuits,
  /// counted at upload.
  ranges: RangeCounts,
  /// Set when the record is uploaded one shard image at a time.
  sharding: Option<Sharding>,
  /// Whether per-shard uploads prefetch the next shard image concurrently
  /// (`false` in [`ShardedMode::SingleImage`]).
  prefetch_enabled: bool,
  /// Held while a shard image is prefetched ([`Self::prefetch`]).
  prefetching: Mutex<()>,
  /// Active `"aiur-prefetch"` worker handles joined on release, detach, and
  /// drop.
  prefetch_threads: Mutex<Vec<std::thread::JoinHandle<()>>>,
  /// Generation bumped on release, detach, and drop to cancel in-flight
  /// prefetches before they upload or install `state.next`.
  prefetch_epoch: AtomicU64,
  /// Per shard of the layout, for a per-shard record: the bound on its
  /// image's device bytes that planning charges.
  image_bounds: Vec<u64>,
  /// Per shard of the layout: total modelled device record bytes (image +
  /// arenas + pooled scratch) computed once at upload time so callers do not
  /// re-run `record_model_for`.
  shard_record_bytes: Vec<u64>,
  /// Device memory held back from multi-stark's admission for the shard
  /// images [`Self::reserve_next`] announced, oldest first; each
  /// [`Self::prefetch`] takes the oldest and holds it until its upload ends.
  reserved: Mutex<std::collections::VecDeque<DeviceMemoryReservation>>,
  /// The advice arenas the device circuits read, uploaded again after a
  /// release.
  advice: Option<Arc<dyn DeviceArenas>>,
}
// SAFETY: the raw pointers address device memory owned by `state`, and
// launch workspaces are used by one tile at a time.
unsafe impl Send for DeviceRecord {}
unsafe impl Sync for DeviceRecord {}

fn poisoned<T>(_: T) -> String {
  "GPU population state poisoned".into()
}

/// A lent execution record and the [`fill_table`] / [`fill_table_slice`] that
/// read its type.
#[derive(Clone, Copy)]
struct RecordOrigin {
  record: *const (),
  fill: unsafe fn(
    i32,
    *const (),
    TableImage,
    &TableBuffers,
    &mut UploadBatch,
  ) -> Result<(), String>,
  fill_slice: unsafe fn(
    i32,
    *const (),
    TableImage,
    &TableSlice,
    &TableBuffers,
    &mut UploadBatch,
  ) -> Result<(), String>,
}

/// # Safety
/// `record` points to a live `Execution<B>`.
unsafe fn fill_slice_from<B: WitnessField>(
  device: i32,
  record: *const (),
  table: TableImage,
  slice: &TableSlice,
  buffers: &TableBuffers,
  batch: &mut UploadBatch,
) -> Result<(), String> {
  // SAFETY: the caller's contract.
  let record = unsafe { &*record.cast::<Execution<B>>() };
  fill_table_slice(device, record, table, slice, buffers, batch, true)
}

/// # Safety
/// `record` points to a live `Execution<B>`.
unsafe fn fill_from<B: WitnessField>(
  device: i32,
  record: *const (),
  table: TableImage,
  buffers: &TableBuffers,
  batch: &mut UploadBatch,
) -> Result<(), String> {
  // SAFETY: the caller's contract.
  let record = unsafe { &*record.cast::<Execution<B>>() };
  // Packing uses scoped OS threads (never Rayon), so parallel staging is
  // deadlock-free even while `DeviceRecord::resident` holds the state lock.
  fill_table(device, record, table, buffers, batch, true)
}

/// Lends a [`DeviceRecord`] its execution record until dropped
/// ([`DeviceRecord::attach`]).
pub(super) struct Attached<'a> {
  record: &'a DeviceRecord,
}

impl Drop for Attached<'_> {
  fn drop(&mut self) {
    self.record.prefetch_epoch.fetch_add(1, Ordering::AcqRel);
    *self
      .record
      .restore
      .write()
      .unwrap_or_else(std::sync::PoisonError::into_inner) = None;
    self.record.join_prefetch();
  }
}

impl DeviceRecord {
  /// Uploads what the device circuits read from `record`: their member
  /// queries and every callee's queries with an input index, with the
  /// recorded heights of tables that track them. Then counts the device
  /// circuits' depth range-table uses.
  pub(super) fn upload<B: WitnessField>(
    backend: &Backend<'_, '_, B>,
    plans: &DevicePlans,
    record: &Execution<B>,
    device: i32,
  ) -> Result<Self, String> {
    let image = Image::new(backend, plans, record)?;
    let advice = plans.arenas_for(record, &plans.enabled(record));
    let report = std::env::var_os("AIUR_POPULATION_REPORT").is_some();
    let free_before = if report { device_free(device) } else { 0 };
    let resident = image.upload(device, |i, buffers, batch| {
      fill_table(device, record, image.tables[i], buffers, batch, true)
    })?;
    let mut bytes = image.bytes()?;
    let arenas = match &advice {
      Some(advice) => {
        let data = advice.arenas();
        let arena_bytes = arena_bytes(&data);
        if report {
          eprintln!(
            "[aiur/gpu] advice arenas: {arena_bytes} B in {} arenas",
            data.len()
          );
        }
        bytes =
          bytes.saturating_add(u64::try_from(arena_bytes).unwrap_or(u64::MAX));
        Some(ArenaBuffers::upload(device, &data)?)
      },
      None => None,
    };
    if report {
      // Other work on the device can move free memory meanwhile, so this
      // measures the record's footprint only on an otherwise idle device.
      let used = free_before.saturating_sub(device_free(device));
      eprintln!(
        "[aiur/gpu] record upload: {bytes} B modelled, {used} B taken from \
         device free memory ({} tables, {} callee indexes)",
        image.tables.len(),
        image.callees.len()
      );
    }
    let mut record = Self {
      device,
      image,
      state: RwLock::new(State {
        resident: Some(resident),
        spilled: None,
        shard: None,
        next: None,
        arenas,
      }),
      origin: std::ptr::from_ref(record).cast(),
      restore: RwLock::new(None),
      workspaces: Mutex::new(vec![]),
      write_rows_tile: Mutex::new(None),
      releasable: release_enabled(),
      bytes,
      compiled: plans.compiled.clone(),
      ranges: RangeCounts::default(),
      sharding: None,
      prefetch_enabled: false,
      prefetching: Mutex::new(()),
      prefetch_threads: Mutex::new(vec![]),
      prefetch_epoch: AtomicU64::new(0),
      image_bounds: vec![],
      shard_record_bytes: vec![],
      reserved: Mutex::default(),
      advice,
    };
    record.ranges = record.count_ranges(&backend.plan.depth)?;
    Ok(record)
  }

  /// A record uploaded one shard image of `layout` at a time
  /// ([`ShardRows`]): uses row references when recorded, and active-circuit
  /// sharding otherwise (works without `AIUR_RECORD_REFS` and with native
  /// execution). Each shard image is built when the shard's witness is built
  /// and uploaded by prefetch or by its first tile, which needs the execution
  /// record attached ([`Self::attach`]). The depth range uses are counted
  /// here, shard by shard.
  pub(super) fn upload_sharded<B: WitnessField>(
    backend: &Backend<'_, '_, B>,
    plans: &DevicePlans,
    record: &Execution<B>,
    device: i32,
    layout: &BatchLayout,
  ) -> Result<Self, String> {
    let prefetch_enabled =
      record.host_population.sharded_mode() != ShardedMode::SingleImage;
    Self::upload_sharded_with_mode(
      backend,
      plans,
      record,
      device,
      layout,
      prefetch_enabled,
    )
  }

  /// Like [`Self::upload_sharded`], with an explicit `prefetch_enabled` flag so
  /// single-image callers (such as Protocol `v7` streamed proving) compute
  /// single-image per-shard record bytes in one `record_model_for` pass.
  pub(super) fn upload_sharded_with_mode<B: WitnessField>(
    backend: &Backend<'_, '_, B>,
    plans: &DevicePlans,
    record: &Execution<B>,
    device: i32,
    layout: &BatchLayout,
    prefetch_enabled: bool,
  ) -> Result<Self, String> {
    let image = Image::new(backend, plans, record)?;
    let sharding = Sharding::new(&image, plans, backend, record);
    if std::env::var_os("AIUR_POPULATION_REPORT").is_some() {
      eprintln!(
        "[aiur/gpu] per-shard device record ({}, {})",
        sharding.label(),
        if prefetch_enabled { "prefetch" } else { "single-image" }
      );
    }
    let enabled = plans.enabled(record);
    let record_model =
      plans.record_model_for(backend, record, layout, prefetch_enabled)?;
    let shard_record_bytes = record_model
      .shard_bytes_vec(&enabled)
      .unwrap_or_else(|| vec![0; layout.shards.len()]);
    let image_bounds = match &record_model.shards {
      Some(model) => (0..layout.shards.len())
        .map(|s| {
          u64::try_from(model.shard_bytes(s, &enabled)).unwrap_or(u64::MAX)
        })
        .collect(),
      None => vec![],
    };
    let mut record_state = Self {
      device,
      image,
      state: RwLock::new(State::default()),
      origin: std::ptr::from_ref(record).cast(),
      restore: RwLock::new(None),
      workspaces: Mutex::new(vec![]),
      write_rows_tile: Mutex::new(None),
      releasable: release_enabled(),
      bytes: 0,
      compiled: plans.compiled.clone(),
      ranges: RangeCounts::default(),
      sharding: Some(sharding),
      prefetch_enabled,
      prefetching: Mutex::new(()),
      prefetch_threads: Mutex::new(vec![]),
      prefetch_epoch: AtomicU64::new(0),
      image_bounds,
      shard_record_bytes,
      reserved: Mutex::default(),
      advice: plans.arenas_for(record, &enabled),
    };
    record_state.ranges =
      record_state.count_shard_ranges(&backend.plan.depth, record, layout)?;
    Ok(record_state)
  }

  /// Per-shard modelled device record bytes (image + arenas + scratch)
  /// computed during [`Self::upload_sharded_with_mode`].
  pub(super) fn shard_record_bytes(&self) -> &[u64] {
    &self.shard_record_bytes
  }

  /// The image of `shard`'s device rows, for a per-shard record.
  pub(super) fn shard_rows<B: WitnessField>(
    &self,
    record: &Execution<B>,
    shard: &ShardLayout,
  ) -> Result<Option<Arc<ShardRows>>, String> {
    let Some(sharding) = &self.sharding else { return Ok(None) };
    if !std::ptr::eq(std::ptr::from_ref(record).cast(), self.origin) {
      return Err("shard image of another execution".into());
    }
    let rows = self.image.shard_rows(sharding, record, shard, |_| true)?;
    Ok(Some(Arc::new(rows)))
  }

  /// Depth range-table uses of the device circuits with gap slots, counted
  /// shard by shard: each shard's image of those circuits is uploaded (reusing
  /// unchanged tables across shards) and its rows of them are filled once, as
  /// [`Self::count_ranges`] does.
  fn count_shard_ranges<B: WitnessField>(
    &self,
    depth: &DepthPlan,
    record: &Execution<B>,
    layout: &BatchLayout,
  ) -> Result<RangeCounts, String> {
    let (_, words) = range_offsets(depth);
    let gapped = |ci: usize| {
      self.image.circuits[ci].as_ref().is_some_and(|c| c.gaps && c.real > 0)
    };
    let sharding = self.sharding.as_ref().ok_or("not a per-shard record")?;
    if words == 0 || !(0..self.image.circuits.len()).any(gapped) {
      return Ok(RangeCounts::default());
    }
    let ranges = Buffer::upload(self.device, &vec![0u64; words])?;
    let start = std::time::Instant::now();
    let mut uploaded = 0u64;
    self.upload_arenas(&mut *self.state.write().map_err(poisoned)?)?;
    let state = self.state.read().map_err(poisoned)?;
    let mut prev: Option<Resident> = None;
    for shard in &layout.shards {
      let counted: Vec<usize> = (0..self.image.circuits.len())
        .filter(|&ci| {
          gapped(ci) && shard.circuits.get(ci).is_some_and(|s| s.rows > 0)
        })
        .collect();
      if counted.is_empty() {
        continue;
      }
      let rows = self.image.shard_rows(sharding, record, shard, gapped)?;
      uploaded += rows.bytes;
      let resident = self.image.upload_rows_reuse(
        self.device,
        &rows.tables,
        Some(&rows.indexed),
        Some(&rows.offsets),
        prev.take(),
        |i, slice, buffers, batch| {
          fill_table_slice(
            self.device,
            record,
            self.image.tables[i],
            slice,
            buffers,
            batch,
            true,
          )
        },
      )?;
      for &ci in &counted {
        let lanes =
          u64::from(self.image.circuits[ci].as_ref().map_or(1, |c| c.lanes));
        let slice = shard.circuits[ci];
        self.count_circuit(
          &resident,
          state.arenas.as_ref(),
          ci,
          (slice.first as u64) * lanes,
          ((slice.first + slice.rows) as u64) * lanes,
          &ranges,
        )?;
      }
      prev = Some(resident);
    }
    drop(prev);
    drop(state);
    if std::env::var_os("AIUR_POPULATION_REPORT").is_some() {
      eprintln!(
        "[aiur/gpu] depth range counts: {} shard images of gap circuits, {uploaded} B, in {:.2}s",
        layout.shards.len(),
        start.elapsed().as_secs_f64()
      );
    }
    let flat = ranges.read(words)?;
    Ok(RangeCounts::from_flat(depth.tables.iter().map(|t| t.width), &flat))
  }

  /// Lends this record the execution record it was uploaded from, until
  /// the guard drops. A release then frees the device record without
  /// copying it to the host, since a re-upload reads `record` again, so a
  /// proof that holds its execution record anyway holds no second copy.
  ///
  /// # Safety
  /// The guard must be dropped, not leaked, while `record` is still
  /// borrowed: a re-upload after `record` is gone would read freed memory.
  pub(super) unsafe fn attach<'a, B: WitnessField>(
    &'a self,
    record: &'a Execution<B>,
  ) -> Result<Attached<'a>, String> {
    if !std::ptr::eq(std::ptr::from_ref(record).cast(), self.origin) {
      return Err("device record attached to another execution".into());
    }
    *self.restore.write().map_err(poisoned)? = Some(RecordOrigin {
      record: self.origin,
      fill: fill_from::<B>,
      fill_slice: fill_slice_from::<B>,
    });
    Ok(Attached { record: self })
  }

  /// Uses of the depth range tables by every real row of the device
  /// circuits with gap slots: one counting launch per such circuit, which
  /// fills each row into a per-thread buffer and tallies its gap limbs.
  fn count_ranges(&self, depth: &DepthPlan) -> Result<RangeCounts, String> {
    let (_, words) = range_offsets(depth);
    let counted: Vec<usize> = (0..self.image.circuits.len())
      .filter(|&ci| {
        self.image.circuits[ci].as_ref().is_some_and(|c| c.gaps && c.real > 0)
      })
      .collect();
    if counted.is_empty() || words == 0 {
      return Ok(RangeCounts::default());
    }
    let ranges = Buffer::upload(self.device, &vec![0u64; words])?;
    let state = self.resident(None)?;
    let resident = state.resident.as_ref().expect("resident record");
    for ci in counted {
      let real = self.image.circuits[ci].as_ref().map_or(0, |c| c.real);
      self.count_circuit(
        resident,
        state.arenas.as_ref(),
        ci,
        0,
        real,
        &ranges,
      )?;
    }
    drop(state);
    let flat = ranges.read(words)?;
    Ok(RangeCounts::from_flat(depth.tables.iter().map(|t| t.width), &flat))
  }

  /// Adds the depth range-table uses of circuit `ci`'s real rows
  /// `begin..end`, filled from `resident`, to `ranges`.
  fn count_circuit(
    &self,
    resident: &Resident,
    arenas: Option<&ArenaBuffers>,
    ci: usize,
    begin: u64,
    end: u64,
    ranges: &Buffer,
  ) -> Result<(), String> {
    // SAFETY: plain query of the launch configuration.
    let launch = unsafe { aiur_gpu_population_threads() };
    {
      let circuit = resident.circuits[ci].ok_or("not a device circuit")?;
      let width = u64::from(circuit.width).max(1);
      // At most 2^24 words of per-thread rows, in whole blocks.
      let threads = ((1u64 << 24) / width / 128 * 128).clamp(128, launch);
      let rows = Buffer::new(
        self.device,
        usize::try_from(threads * width * 8)
          .map_err(|e| format!("range counting buffer: {e}"))?,
      )?;
      let mut workspace = Workspace::new(
        self.device,
        threads.saturating_mul(u64::from(circuit.scratch).max(1)),
      )?;
      let (arena_descriptors, arena_count) = ArenaBuffers::launch(arenas);
      workspace.in_flight = true;
      // SAFETY: device pointers come from this record's resident buffers,
      // which the read guard keeps alive, and from buffers sized above for
      // `threads` threads.
      check(
        unsafe {
          aiur_gpu_count_ranges(
            self.device,
            &circuit,
            arena_descriptors,
            arena_count,
            begin,
            end,
            threads,
            rows.as_ptr(),
            workspace.scratch.as_ptr(),
            ranges.as_ptr(),
            workspace.error.as_ptr(),
            workspace.status.as_ptr(),
          )
        },
        "GPU depth range counting",
      )?;
      workspace.in_flight = false;
      // SAFETY: the launch completed, so the page-locked copy is current.
      population_status(ci, unsafe { workspace.status.read_volatile() })?;
    }
    Ok(())
  }

  /// Depth range-table uses of every real row of the device circuits.
  pub(super) fn ranges(&self) -> &RangeCounts {
    &self.ranges
  }

  /// Device VRAM bytes occupied by a whole-record upload (0 for per-shard
  /// records whose images are uploaded dynamically per shard).
  pub(super) const fn vram_bytes(&self) -> u64 {
    self.bytes
  }

  /// The padded height of a device circuit, if `ci` is one.
  pub(super) fn height(&self, ci: usize) -> Option<usize> {
    self.image.circuits[ci].as_ref().map(|_| self.image.heights[ci])
  }

  fn width(&self, ci: usize) -> usize {
    self.image.circuits[ci].as_ref().map_or(0, |c| c.width as usize)
  }

  /// Whether `state` holds what a tile of `shard` reads: the whole record,
  /// or for a per-shard record that shard's image.
  fn holds(&self, state: &State, shard: Option<&Arc<ShardRows>>) -> bool {
    state.resident.is_some()
      && (self.advice.is_none() || state.arenas.is_some())
      && (self.sharding.is_none()
        || matches!((&state.shard, shard), (Some(a), Some(b)) if Arc::ptr_eq(a, b)))
  }

  /// Whether `state` already holds the device buffers required to serve `shard`
  /// without allocating new device memory: either `state.resident` holds it
  /// directly ([`Self::holds`]), or a per-shard prefetch in `state.next`
  /// matches `shard` (with required advice arenas already resident) so
  /// promoting `state.next` needs zero fresh allocations.
  fn state_resident_for(
    &self,
    state: &State,
    shard: Option<&Arc<ShardRows>>,
  ) -> bool {
    if self.holds(state, shard) {
      return true;
    }
    self.sharding.is_some()
      && (self.advice.is_none() || state.arenas.is_some())
      && matches!(
        (&state.next, shard),
        (Some((next, _)), Some(rows)) if Arc::ptr_eq(next, rows)
      )
  }

  /// Ensures `shard`'s image (or the whole record when non-sharded) is
  /// resident on the device right now, before `multi-stark` queries
  /// `device_memory_info()` for Stage-1 LDE placement. Eliminates mid-commit
  /// lazy `DeviceRecord` uploads that would otherwise collide with all-resident
  /// `ResidentLde` / `shifted_coeffs_from_trace` allocations.
  pub(super) fn ensure_resident(
    &self,
    shard: Option<&Arc<ShardRows>>,
  ) -> Result<(), String> {
    drop(self.resident(shard)?);
    Ok(())
  }

  /// The record on the device, uploaded again from its host copy if it was
  /// released; for a per-shard record, `shard`'s image, replacing any other
  /// shard's.
  fn resident(
    &self,
    shard: Option<&Arc<ShardRows>>,
  ) -> Result<RwLockReadGuard<'_, State>, String> {
    if self.sharding.is_some() && shard.is_none() {
      return Err("per-shard device record used without a shard image".into());
    }
    loop {
      let state = self.state.read().map_err(poisoned)?;
      if self.holds(&state, shard) {
        return Ok(state);
      }
      drop(state);
      // A shard image being prefetched may be this one: wait for it rather
      // than upload it twice.
      drop(self.prefetching.lock().map_err(poisoned)?);
      let mut state = self.state.write().map_err(poisoned)?;
      self.upload_arenas(&mut state)?;
      if !self.holds(&state, shard) {
        // Held across the upload, so the lent record outlives its reads.
        let restore = self.restore.read().map_err(poisoned)?;
        if let Some(rows) = shard {
          // Move the previous shard image out: on a prefetch hit drop it
          // immediately; otherwise hand it to `upload_shard`, which drops
          // every stale table/index before allocating anything new and reuses
          // matching contiguous tables and indexes without re-uploading.
          let prev = state.resident.take();
          state.shard = None;
          let resident = match state.next.take() {
            Some((next, resident)) if Arc::ptr_eq(&next, rows) => {
              if let Some(prev) = prev {
                drop(prev);
                // Flush queued `cudaFreeAsync` frees of the previous shard
                // image so other streams (multi-stark LDEs and prefetch) can
                // immediately reuse its pool pages.
                // SAFETY: synchronizes the calling thread's per-thread stream.
                let _ = unsafe { aiur_gpu_stream_synchronize(self.device) };
              }
              resident
            },
            stale_next => {
              if stale_next.is_some() {
                drop(stale_next);
                // Flush queued `cudaFreeAsync` frees of the discarded prefetch
                // image before allocating the requested shard's tables.
                // SAFETY: synchronizes the calling thread's per-thread stream.
                let _ = unsafe { aiur_gpu_stream_synchronize(self.device) };
              }
              let origin = (*restore).ok_or(
                "a per-shard device record needs its execution record attached",
              )?;
              // SAFETY: the read guard keeps the attachment.
              match unsafe {
                self.upload_shard(origin, rows, prev, "uploaded by its tile")
              } {
                Ok(resident) => resident,
                Err(_) => {
                  // Release pooled multi-stark pages and retry once from a
                  // clean slate before propagating transient VRAM pressure.
                  // SAFETY: synchronizes the calling thread's per-thread stream.
                  let _ = unsafe { aiur_gpu_stream_synchronize(self.device) };
                  multi_stark::cuda::release_device_memory();
                  // SAFETY: the read guard keeps the attachment.
                  unsafe {
                    self.upload_shard(
                      origin,
                      rows,
                      None,
                      "uploaded after release",
                    )
                  }?
                },
              }
            },
          };
          drop(restore);
          state.resident = Some(resident);
          state.shard = Some(rows.clone());
          continue;
        }
        // Staging packs on scoped OS threads (never Rayon), so re-uploading
        // under the state write lock cannot deadlock against queued tiles.
        let upload_whole = || -> Result<Resident, String> {
          match (&state.spilled, *restore) {
            (Some(spilled), _) => {
              self.image.upload(self.device, |i, buffers, batch| {
                let copy = &spilled[i];
                batch.write_staged(&buffers.rows, 0, &[&copy.rows], true)?;
                batch.write_staged(
                  &buffers.multiplicities,
                  0,
                  &[&copy.multiplicities],
                  true,
                )?;
                match &buffers.depths {
                  Some(depths) => {
                    batch.write_staged(depths, 0, &[&copy.depths], true)
                  },
                  None => Ok(()),
                }
              })
            },
            (None, Some(origin)) => {
              self.image.upload(self.device, |i, buffers, batch| {
                // SAFETY: the read guard keeps the attachment, whose record
                // outlives it.
                unsafe {
                  (origin.fill)(
                    self.device,
                    origin.record,
                    self.image.tables[i],
                    buffers,
                    batch,
                  )
                }
              })
            },
            (None, None) => Err("released record has no host copy".into()),
          }
        };
        let resident = match upload_whole() {
          Ok(resident) => resident,
          Err(_) if state.spilled.is_some() || restore.is_some() => {
            // Release pooled multi-stark pages and retry once before
            // propagating transient VRAM pressure.
            // SAFETY: synchronizes the calling thread's per-thread stream.
            let _ = unsafe { aiur_gpu_stream_synchronize(self.device) };
            multi_stark::cuda::release_device_memory();
            upload_whole()?
          },
          Err(err) => return Err(err),
        };
        drop(restore);
        state.resident = Some(resident);
      }
    }
  }

  /// Uploads the advice arenas into `state` if they are read and missing.
  fn upload_arenas(&self, state: &mut State) -> Result<(), String> {
    if let Some(advice) = &self.advice
      && state.arenas.is_none()
    {
      let start = std::time::Instant::now();
      let arenas = advice.arenas();
      state.arenas = Some(ArenaBuffers::upload(self.device, &arenas)?);
      if std::env::var_os("AIUR_POPULATION_REPORT").is_some() {
        eprintln!(
          "[aiur/gpu] advice arenas: {} B in {} arenas uploaded in {:.3}s",
          arena_bytes(&arenas),
          arenas.len(),
          start.elapsed().as_secs_f64()
        );
      }
    }
    Ok(())
  }

  /// Uploads `rows`' image from the record `origin` lends, optionally reusing
  /// matching contiguous tables and indexes from `prev` (freeing stale tables
  /// and indexes before allocating anything new).
  ///
  /// # Safety
  /// `origin`'s record must outlive the call.
  unsafe fn upload_shard(
    &self,
    origin: RecordOrigin,
    rows: &ShardRows,
    prev: Option<Resident>,
    how: &str,
  ) -> Result<Resident, String> {
    let start = std::time::Instant::now();
    let resident = self.image.upload_rows_reuse(
      self.device,
      &rows.tables,
      Some(&rows.indexed),
      Some(&rows.offsets),
      prev,
      |i, slice, buffers, batch| {
        // SAFETY: the caller's contract.
        unsafe {
          (origin.fill_slice)(
            self.device,
            origin.record,
            self.image.tables[i],
            slice,
            buffers,
            batch,
          )
        }
      },
    )?;
    if std::env::var_os("AIUR_POPULATION_REPORT").is_some() {
      eprintln!(
        "[aiur/gpu] shard image: {} B {how} in {:.3}s, gathered in {:.3}s",
        rows.bytes,
        start.elapsed().as_secs_f64(),
        rows.seconds
      );
    }
    Ok(resident)
  }

  /// Uploads `rows`' image beside the current shard's on another thread,
  /// for a per-shard record with prefetch enabled whose execution record is
  /// attached, so that the shard's first tile need not wait for it and
  /// neither does the witness that called this. Called when the next shard's
  /// witness is built, while the current shard proves. A failed upload (the
  /// device short of memory, say) leaves the tile to upload it.
  ///
  /// The upload runs within the oldest reservation [`Self::reserve_next`]
  /// made, which ends with it, whether it uploads, finds the image already
  /// on the device, or fails.
  pub(super) fn prefetch(self: &Arc<Self>, rows: &Arc<ShardRows>) {
    if self.sharding.is_none() || !self.prefetch_enabled {
      return;
    }
    let finished: Vec<_> = {
      let mut threads = self
        .prefetch_threads
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
      let mut done = Vec::new();
      let mut i = 0;
      while i < threads.len() {
        if threads[i].is_finished() {
          done.push(threads.swap_remove(i));
        } else {
          i += 1;
        }
      }
      done
    };
    for handle in finished {
      let _ = handle.join();
    }
    let reservation = self
      .reserved
      .lock()
      .unwrap_or_else(std::sync::PoisonError::into_inner)
      .pop_front();
    let epoch = self.prefetch_epoch.load(Ordering::Acquire);
    let (record, rows) = (Arc::clone(self), Arc::clone(rows));
    let spawned = std::thread::Builder::new()
      .name("aiur-prefetch".into())
      .spawn(move || record.prefetch_now(&rows, reservation, epoch));
    match spawned {
      Ok(handle) => {
        self
          .prefetch_threads
          .lock()
          .unwrap_or_else(std::sync::PoisonError::into_inner)
          .push(handle);
      },
      Err(error) => {
        eprintln!("[aiur/gpu] shard image not prefetched: {error}");
      },
    }
  }

  /// Joins all tracked `"aiur-prefetch"` threads without holding `self.state`
  /// or `self.prefetch_threads`.
  fn join_prefetch(&self) {
    let handles = {
      let mut threads = self
        .prefetch_threads
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
      std::mem::take(&mut *threads)
    };
    let current = std::thread::current().id();
    for handle in handles {
      if handle.thread().id() != current {
        let _ = handle.join();
      }
    }
  }

  /// Holds `shard`'s image bound back from multi-stark's admission until
  /// the [`Self::prefetch`] that uploads it ends, for a per-shard record with
  /// prefetch enabled.
  /// Called before the shard proving beside that prefetch starts: each
  /// multi-stark phase sizes its device work from the free memory it
  /// measures when it starts, so an image uploaded later must already be
  /// reserved then, or the phase can admit the memory the upload takes and
  /// fail to allocate it.
  pub(super) fn reserve_next(&self, shard: usize) {
    if self.sharding.is_none() || !self.prefetch_enabled {
      return;
    }
    let Some(&bytes) = self.image_bounds.get(shard) else { return };
    let bytes = usize::try_from(bytes).unwrap_or(usize::MAX);
    self
      .reserved
      .lock()
      .unwrap_or_else(std::sync::PoisonError::into_inner)
      .push_back(DeviceMemoryReservation::new(self.device, bytes));
  }

  /// Bytes the reservations [`Self::reserve_next`] made still hold.
  #[cfg(test)]
  pub(super) fn reserved_bytes(&self) -> usize {
    self
      .reserved
      .lock()
      .unwrap_or_else(std::sync::PoisonError::into_inner)
      .iter()
      .map(DeviceMemoryReservation::bytes)
      .sum()
  }

  /// Whether a prefetched next-shard image is currently waiting in `state.next`.
  #[cfg(test)]
  pub(super) fn has_prefetched(&self) -> bool {
    self
      .state
      .read()
      .unwrap_or_else(std::sync::PoisonError::into_inner)
      .next
      .is_some()
  }

  /// Whether `state.next` currently holds `rows`' prefetched image.
  #[cfg(test)]
  pub(super) fn prefetched_shard_matches(&self, rows: &Arc<ShardRows>) -> bool {
    self
      .state
      .read()
      .unwrap_or_else(std::sync::PoisonError::into_inner)
      .next
      .as_ref()
      .is_some_and(|(next, _)| Arc::ptr_eq(next, rows))
  }

  fn prefetch_now(
    &self,
    rows: &Arc<ShardRows>,
    _reservation: Option<DeviceMemoryReservation>,
    epoch: u64,
  ) {
    let Ok(_prefetching) = self.prefetching.lock() else { return };
    if self.prefetch_epoch.load(Ordering::Acquire) != epoch {
      return;
    }
    {
      let Ok(state) = self.state.read() else { return };
      // Never overwrite an unconsumed prefetched image in `state.next`, and
      // never re-upload the shard that is already resident.
      if state.next.is_some() || self.holds(&state, Some(rows)) {
        return;
      }
    }
    let Ok(restore) = self.restore.read() else { return };
    let Some(origin) = *restore else { return };
    if self.prefetch_epoch.load(Ordering::Acquire) != epoch {
      return;
    }
    // SAFETY: the read guard keeps the attachment.
    let Ok(resident) =
      (unsafe { self.upload_shard(origin, rows, None, "prefetched") })
    else {
      return;
    };
    drop(restore);
    let discarded = match self.state.write() {
      Ok(mut state)
        if self.prefetch_epoch.load(Ordering::Acquire) == epoch
          && state.next.is_none()
          && !self.holds(&state, Some(rows)) =>
      {
        state.next = Some((rows.clone(), resident));
        None
      },
      _ => Some(resident),
    };
    if let Some(discarded) = discarded {
      drop(discarded);
      // Flush queued `cudaFreeAsync` frees before this prefetch thread exits.
      // SAFETY: synchronizes the calling thread's per-thread stream.
      let _ = unsafe { aiur_gpu_stream_synchronize(self.device) };
    }
  }

  /// Drops any speculative prefetched next-shard image (`state.next`) without
  /// evicting the currently resident shard, returning `true` if memory was
  /// freed.
  fn shed_prefetched(&self) -> bool {
    if self.sharding.is_none() {
      return false;
    }
    self.prefetch_epoch.fetch_add(1, Ordering::AcqRel);
    self.join_prefetch();
    let freed = {
      let mut state =
        self.state.write().unwrap_or_else(std::sync::PoisonError::into_inner);
      state.next.take().is_some()
    };
    if freed {
      // SAFETY: synchronizes the calling thread's per-thread stream so freed
      // prefetch pages are immediately visible to allocations on other streams.
      let _ = unsafe { aiur_gpu_stream_synchronize(self.device) };
    }
    freed
  }

  /// Frees the record and launch workspaces on `device`, first copying the
  /// tables to the host if no copy exists and no execution record is
  /// attached. Tiles requested later upload the record again. If the copy
  /// fails the record stays resident.
  pub(super) fn release(&self, device: i32) {
    if device != self.device {
      return;
    }
    self.prefetch_epoch.fetch_add(1, Ordering::AcqRel);
    self.join_prefetch();
    let mut freed = {
      let mut state =
        self.state.write().unwrap_or_else(std::sync::PoisonError::into_inner);
      if self.sharding.is_some() {
        // A shard image is gathered again from the attached record; without
        // one it stays.
        if !self.restore.read().is_ok_and(|r| r.is_some()) {
          false
        } else if state.next.take().is_some() {
          // Shed any speculative prefetched next-shard image first while
          // keeping the active shard's resident image and advice arenas intact:
          // callers re-measure free VRAM after each release and stop once
          // headroom is restored, avoiding mid-shard eviction thrashing.
          true
        } else if state.resident.is_none() {
          state.arenas.take().is_some()
        } else {
          state.resident = None;
          state.shard = None;
          state.arenas = None;
          self
            .workspaces
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clear();
          true
        }
      } else if state.resident.is_none() {
        state.arenas.take().is_some()
      } else if let Some(resident) = &state.resident {
        let attached = self
          .restore
          .read()
          .unwrap_or_else(std::sync::PoisonError::into_inner)
          .is_some();
        let mut spilled_ok = true;
        if state.spilled.is_none() && !attached {
          let copy = self
            .image
            .tables
            .iter()
            .zip(&resident.tables)
            .map(|(table, entry)| {
              let Some(entry) = entry else {
                return Ok(Spilled {
                  rows: vec![],
                  multiplicities: vec![],
                  depths: vec![],
                });
              };
              let buffers = &entry.buffers;
              Ok(Spilled {
                rows: buffers.rows.read(table.count * table.stride)?,
                multiplicities: buffers.multiplicities.read(table.count)?,
                depths: match &buffers.depths {
                  Some(depths) => depths.read(table.count)?,
                  None => vec![],
                },
              })
            })
            .collect::<Result<Vec<_>, String>>();
          match copy {
            Ok(copy) => state.spilled = Some(copy),
            Err(error) => {
              eprintln!("[aiur/gpu] keeping device record resident: {error}");
              spilled_ok = false;
            },
          }
        }
        if spilled_ok {
          state.resident = None;
          state.arenas = None;
          self
            .workspaces
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clear();
          true
        } else {
          false
        }
      } else {
        false
      }
    };
    // Clear the cached host-fallback download tile after dropping `state` so
    // lock ordering remains strictly `write_rows_tile` -> `state`.
    freed |= self
      .write_rows_tile
      .lock()
      .unwrap_or_else(std::sync::PoisonError::into_inner)
      .take()
      .is_some();
    if freed {
      // Complete queued `cudaFreeAsync` frees on this thread's stream before
      // callers re-measure free VRAM or allocate on another thread's stream.
      // SAFETY: synchronizes the calling thread's per-thread stream.
      let _ = unsafe { aiur_gpu_stream_synchronize(device) };
    }
  }

  /// A workspace for at least `words` scratch words per launch thread.
  fn workspace(&self, words: u64) -> Result<Workspace, String> {
    // SAFETY: plain query of the launch configuration.
    let minimal = unsafe { aiur_gpu_population_threads() };
    let capacity = minimal.saturating_mul(words.max(1));
    let mut pool = self.workspaces.lock().map_err(poisoned)?;
    // A minimal call never holds a scratch workspace, which would make an
    // interpreted call allocate another: `DevicePlans::scratch_bytes`
    // bounds the pool by that.
    let fitting = pool
      .iter()
      .enumerate()
      .filter(|(_, w)| {
        w.capacity >= capacity && (capacity > minimal || w.capacity == minimal)
      })
      .min_by_key(|(_, w)| w.capacity)
      .map(|(i, _)| i);
    if let Some(i) = fitting {
      return Ok(pool.swap_remove(i));
    }
    if capacity > minimal
      && let Some(i) = pool
        .iter()
        .enumerate()
        .filter(|(_, w)| w.capacity > minimal)
        .max_by_key(|(_, w)| w.capacity)
        .map(|(i, _)| i)
    {
      // Too small for this call, so superseded by the one it allocates.
      drop(pool.swap_remove(i));
    }
    drop(pool);
    match Workspace::new(self.device, capacity) {
      Ok(workspace) => Ok(workspace),
      Err(err) => {
        // Reclaim any remaining idle pooled workspaces and cached mempool
        // pages before failing a workspace allocation under tight VRAM.
        let cleared = {
          let mut pool = self.workspaces.lock().map_err(poisoned)?;
          let had_any = !pool.is_empty();
          pool.clear();
          had_any
        };
        if !cleared {
          return Err(err);
        }
        // SAFETY: synchronizes the calling thread's per-thread stream so
        // dropped workspaces return pages to the pool before retrying.
        let _ = unsafe { aiur_gpu_stream_synchronize(self.device) };
        multi_stark::cuda::release_device_memory();
        Workspace::new(self.device, capacity)
      },
    }
  }

  /// Fills `rows` rows of circuit `ci`'s shard (`base`, `height`) from shard
  /// row `first` into device memory at `output`.
  #[allow(clippy::too_many_arguments)]
  pub(super) fn populate(
    &self,
    ci: usize,
    shard: Option<&Arc<ShardRows>>,
    output: *mut u64,
    base: usize,
    first: usize,
    rows: usize,
    height: usize,
    real_rows: usize,
  ) -> Result<(), String> {
    let state = self.resident(shard)?;
    let resident = state.resident.as_ref().expect("resident record");
    let mut circuit = resident.circuits[ci].ok_or("not a device circuit")?;
    let lanes = u64::from(circuit.lanes.max(1));
    let slice_end =
      (base.checked_add(real_rows).ok_or("device slice overflow")? as u64)
        .checked_mul(lanes)
        .ok_or("device slice overflow")?;
    circuit.real = circuit.real.min(slice_end);
    if let Some(selection) = &self.compiled
      && selection.covers(ci)
    {
      // Compiled writers keep their slots in registers: the smallest
      // pooled workspace serves for its error and status words.
      let mut workspace = self.workspace(0)?;
      let (arenas, arena_count) = ArenaBuffers::launch(state.arenas.as_ref());
      workspace.in_flight = true;
      let launched = selection.populate(
        ci,
        self.device,
        (&raw const circuit).cast(),
        arenas.cast(),
        arena_count,
        output,
        base,
        first,
        rows,
        height,
        workspace.error.as_ptr(),
        workspace.status.as_ptr().cast(),
      );
      // A failed launch may leave work queued on the workspace, so it is
      // synchronized on drop and freed rather than reused.
      launched?;
      workspace.in_flight = false;
      // SAFETY: the launch completed, so the page-locked copy is current.
      let status = unsafe { workspace.status.read_volatile() };
      self.workspaces.lock().map_err(poisoned)?.push(workspace);
      return population_status(ci, status);
    }
    let mut workspace = self.workspace(u64::from(circuit.scratch))?;
    let (arenas, arena_count) = ArenaBuffers::launch(state.arenas.as_ref());
    workspace.in_flight = true;
    // SAFETY: device pointers come from this record's resident buffers,
    // which the read guard keeps alive; the caller owns `rows * width`
    // words at `output` on this device; the workspace is exclusively ours.
    let launched = check(
      unsafe {
        aiur_gpu_populate(
          self.device,
          &circuit,
          arenas,
          arena_count,
          output,
          base as u64,
          first as u64,
          rows as u64,
          height as u64,
          workspace.scratch.as_ptr(),
          workspace.error.as_ptr(),
          workspace.status.as_ptr(),
        )
      },
      "GPU population",
    );
    // A failed launch may leave work queued on the workspace, so it is
    // synchronized on drop and freed rather than reused.
    launched?;
    workspace.in_flight = false;
    // SAFETY: the launch completed, so the page-locked copy is current.
    let status = unsafe { workspace.status.read_volatile() };
    self.workspaces.lock().map_err(poisoned)?.push(workspace);
    population_status(ci, status)
  }

  #[cfg(test)]
  pub(super) fn has_host_copy(&self) -> bool {
    self.state.read().unwrap().spilled.is_some()
  }

  #[cfg(test)]
  pub(super) fn is_resident(&self) -> bool {
    self.state.read().unwrap().resident.is_some()
  }

  #[cfg(test)]
  pub(super) fn pooled_workspaces(&self) -> usize {
    self.workspaces.lock().unwrap().len()
  }

  /// Populates rows into a device tile prefilled with `fill` and returns
  /// the raw words the device wrote.
  #[cfg(test)]
  #[allow(clippy::too_many_arguments)]
  pub(super) fn tile_words(
    &self,
    ci: usize,
    shard: Option<&Arc<ShardRows>>,
    base: usize,
    first: usize,
    rows: usize,
    height: usize,
    real_rows: usize,
    fill: u64,
  ) -> Result<Vec<u64>, String> {
    let words = rows * self.width(ci);
    let tile = Buffer::upload(self.device, &vec![fill; words.max(1)])?;
    self.populate(
      ci,
      shard,
      tile.as_ptr(),
      base,
      first,
      rows,
      height,
      real_rows,
    )?;
    tile.read(words)
  }
}

impl Drop for DeviceRecord {
  fn drop(&mut self) {
    self.prefetch_epoch.fetch_add(1, Ordering::AcqRel);
    self.join_prefetch();
    let mut freed = false;
    let state =
      self.state.get_mut().unwrap_or_else(std::sync::PoisonError::into_inner);
    freed |= state.resident.take().is_some();
    freed |= state.next.take().is_some();
    freed |= state.arenas.take().is_some();
    let workspaces = self
      .workspaces
      .get_mut()
      .unwrap_or_else(std::sync::PoisonError::into_inner);
    freed |= !workspaces.is_empty();
    workspaces.clear();
    let tile = self
      .write_rows_tile
      .get_mut()
      .unwrap_or_else(std::sync::PoisonError::into_inner);
    freed |= tile.take().is_some();
    if freed {
      // Flush queued `cudaFreeAsync` frees so the device's default pool
      // credits them back immediately to other threads and proving phases.
      // SAFETY: synchronizes the calling thread's per-thread stream.
      let _ = unsafe { aiur_gpu_stream_synchronize(self.device) };
    }
  }
}

/// Fills one uploaded table's rows, multiplicities and recorded heights
/// from `record`.
fn fill_table<B: WitnessField>(
  device: i32,
  record: &Execution<B>,
  table: TableImage,
  buffers: &TableBuffers,
  batch: &mut UploadBatch,
  parallel: bool,
) -> Result<(), String> {
  fill_table_range(
    device,
    record,
    table,
    0,
    table.count,
    buffers,
    batch,
    parallel,
  )
}

/// Fills a contiguous row range `start..start + len` of `table` from `record`.
fn fill_table_range<B: WitnessField>(
  device: i32,
  record: &Execution<B>,
  table: TableImage,
  start: usize,
  len: usize,
  buffers: &TableBuffers,
  batch: &mut UploadBatch,
  parallel: bool,
) -> Result<(), String> {
  if len == 0 {
    return Ok(());
  }
  let TableImage { source, stride, .. } = table;
  let function = match source {
    Source::Function(f) => f,
    Source::Rom(width) => {
      if start != 0 {
        return Err("ROM slice must start at address zero".into());
      }
      return upload_rom::<B>(
        device, record, width, len, buffers, batch, parallel,
      );
    },
  };
  let table = &record.queries.tables[function];
  if table.static_map.is_some() {
    return Err("GPU population cannot read a map's table".into());
  }
  let end = start.checked_add(len).ok_or("query range overflow")?;
  if table.len() < end {
    return Err("query table storage ended early".into());
  }
  let (chunks, chunk_stride, per_chunk) = table.row_chunks();
  if chunk_stride != stride {
    return Err("query table stride changed".into());
  }
  // Rows `start..start + len` of `chunks`, chunk by chunk.
  fn take_range<T>(
    chunks: &[Vec<T>],
    start: usize,
    len: usize,
    stride: usize,
    per_chunk: usize,
  ) -> Result<Vec<&[T]>, String> {
    if per_chunk == 0 {
      return Err("query table chunk size is zero".into());
    }
    let mut chunk_idx = start / per_chunk;
    let mut row_in_chunk = start % per_chunk;
    let mut remaining = len;
    let mut pieces = Vec::new();
    while remaining > 0 {
      let chunk =
        chunks.get(chunk_idx).ok_or("query table storage ended early")?;
      let avail = per_chunk - row_in_chunk;
      let take = avail.min(remaining);
      let lo = row_in_chunk * stride;
      let hi = (row_in_chunk + take) * stride;
      if hi > chunk.len() {
        return Err("query table storage ended early".into());
      }
      pieces.push(&chunk[lo..hi]);
      remaining -= take;
      chunk_idx += 1;
      row_in_chunk = 0;
    }
    Ok(pieces)
  }
  if stride > 0 {
    match chunks {
      // Rows of `u32` columns only hold canonical values, widened while staged.
      RowChunks::Narrow(chunks) => {
        let pieces = take_range(chunks, start, len, stride, per_chunk)?;
        batch.write_staged(&buffers.rows, 0, &pieces, parallel)?;
      },
      RowChunks::Wide(chunks) => {
        let words: Vec<_> = take_range(chunks, start, len, stride, per_chunk)?
          .into_iter()
          .map(B::words)
          .collect();
        let pieces: Vec<&[u64]> = words.iter().map(|w| &w[..]).collect();
        batch.write_staged(&buffers.rows, 0, &pieces, parallel)?;
      },
      RowChunks::Dynamic(chunks) => {
        if per_chunk == 0 {
          return Err("query table chunk size is zero".into());
        }
        let first_chunk = start / per_chunk;
        let last_chunk = (end - 1) / per_chunk;
        if last_chunk >= chunks.len() {
          return Err("query table storage ended early".into());
        }
        let has_mixed = chunks[first_chunk..=last_chunk]
          .iter()
          .any(|c| matches!(c, crate::chunks::QueryChunk::Mixed(_)));
        if has_mixed {
          batch.write_gathered(
            &buffers.rows,
            len,
            stride,
            parallel,
            |i, out| {
              table.row_words(start + i, out);
            },
          )?;
        } else {
          let mut chunk_idx = first_chunk;
          let mut row_in_chunk = start % per_chunk;
          let mut remaining = len;
          let mut word_offset = 0usize;
          let mut narrow_pieces: Vec<&[u32]> = Vec::new();
          let mut wide_pieces: Vec<&[u64]> = Vec::new();
          let flush_narrow = |batch: &mut UploadBatch,
                              pieces: &mut Vec<&[u32]>,
                              word_offset: &mut usize|
           -> Result<(), String> {
            if !pieces.is_empty() {
              let words: usize = pieces.iter().map(|p| p.len()).sum();
              batch.write_staged(
                &buffers.rows,
                *word_offset,
                pieces,
                parallel,
              )?;
              *word_offset += words;
              pieces.clear();
            }
            Ok(())
          };
          let flush_wide = |batch: &mut UploadBatch,
                            pieces: &mut Vec<&[u64]>,
                            word_offset: &mut usize|
           -> Result<(), String> {
            if !pieces.is_empty() {
              let words: usize = pieces.iter().map(|p| p.len()).sum();
              batch.write_staged(
                &buffers.rows,
                *word_offset,
                pieces,
                parallel,
              )?;
              *word_offset += words;
              pieces.clear();
            }
            Ok(())
          };
          while remaining > 0 {
            let chunk =
              chunks.get(chunk_idx).ok_or("query table storage ended early")?;
            let avail = per_chunk - row_in_chunk;
            let take = avail.min(remaining);
            let lo = row_in_chunk * stride;
            let hi = (row_in_chunk + take) * stride;
            match chunk {
              crate::chunks::QueryChunk::Narrow(v) => {
                if hi > v.len() {
                  return Err("query table storage ended early".into());
                }
                flush_wide(batch, &mut wide_pieces, &mut word_offset)?;
                narrow_pieces.push(&v[lo..hi]);
              },
              crate::chunks::QueryChunk::Wide(v) => {
                if hi > v.len() {
                  return Err("query table storage ended early".into());
                }
                flush_narrow(batch, &mut narrow_pieces, &mut word_offset)?;
                wide_pieces.push(&v[lo..hi]);
              },
              crate::chunks::QueryChunk::Mixed(_) => unreachable!(),
            }
            remaining -= take;
            chunk_idx += 1;
            row_in_chunk = 0;
          }
          flush_narrow(batch, &mut narrow_pieces, &mut word_offset)?;
          flush_wide(batch, &mut wide_pieces, &mut word_offset)?;
        }
      },
    }
    // SAFETY: the buffer holds `len * stride` words.
    check(
      unsafe {
        aiur_gpu_canonicalize(
          device,
          buffers.rows.as_ptr(),
          (len * stride) as u64,
        )
      },
      "GPU population canonicalization",
    )?;
  }
  // Counts and heights are `u32`s, below the field characteristic.
  batch.write_gathered(
    &buffers.multiplicities,
    len,
    1,
    parallel,
    |i, out| {
      out[0] = table.count(start + i);
    },
  )?;
  if let Some(depths) = &buffers.depths {
    if table.depths_len() < end {
      return Err("query record is missing depth heights".into());
    }
    batch.write_gathered(depths, len, 1, parallel, |i, out| {
      out[0] = table.depth(start + i);
    })?;
  }
  Ok(())
}

/// Uploads the `count` ROM cells of `width` in address order as table rows
/// (`width` words each), with their multiplicities. A cell's row index is
/// its width-local address. Cells are packed directly into double-buffered
/// page-locked staging overlapped with async H2D transfers.
fn upload_rom<B: WitnessField>(
  device: i32,
  record: &Execution<B>,
  width: usize,
  count: usize,
  buffers: &TableBuffers,
  batch: &mut UploadBatch,
  parallel: bool,
) -> Result<(), String> {
  let memory = &record.memory;
  if count == 0 {
    return Ok(());
  }
  let bucket = memory.width_cells(width);
  if bucket.len() != count {
    return Err("ROM cell count changed".into());
  }
  let invalid = std::sync::atomic::AtomicU8::new(0);
  if width > 0 {
    batch.write_gathered(
      &buffers.rows,
      count,
      width,
      parallel,
      |address, out| match bucket.row_words(address) {
        Some(crate::memory::RomRow::Wide(slice)) => {
          out.copy_from_slice(&B::words(slice));
        },
        Some(crate::memory::RomRow::Narrow(slice)) => {
          for (dst, &w) in out.iter_mut().zip(slice) {
            *dst = u64::from(w);
          }
        },
        None => {
          invalid.fetch_or(4, Ordering::Relaxed);
        },
      },
    )?;
  }
  batch.write_gathered(
    &buffers.multiplicities,
    count,
    1,
    parallel,
    |address, out| {
      if let Some(multiplicity) = bucket.multiplicity(address) {
        if multiplicity >= Val::ORDER_U64 {
          invalid.fetch_or(2, Ordering::Relaxed);
        } else {
          out[0] = multiplicity;
        }
      } else {
        invalid.fetch_or(4, Ordering::Relaxed);
      }
    },
  )?;
  let flags = invalid.load(Ordering::Relaxed);
  if flags & 4 != 0 {
    return Err("missing ROM cell".into());
  }
  if flags & 1 != 0 {
    return Err("ROM addresses are not consecutive from zero".into());
  }
  if flags & 2 != 0 {
    return Err("ROM multiplicity reaches field characteristic".into());
  }
  // SAFETY: the buffer holds `count * width` words.
  check(
    unsafe {
      aiur_gpu_canonicalize(
        device,
        buffers.rows.as_ptr(),
        (count * width) as u64,
      )
    },
    "GPU population canonicalization",
  )
}

/// The error a population launch recorded, if any.
fn population_status(
  ci: usize,
  status: AiurPopulationError,
) -> Result<(), String> {
  if status.code == 0 {
    return Ok(());
  }
  Err(format!(
    "GPU population of circuit {ci} failed at row {} (kernel {}): {}",
    status.row,
    status.op,
    match status.code {
      1 => "active zero denominator",
      2 => "no matching trace arm",
      3 => "rejected pattern actually matches",
      4 => "no table entry for map input",
      5 => "missing recorded callee",
      6 => "invalid hint input",
      8 => "device polynomial stack overflow",
      9 => "callee is not below its caller, or its depth gap is too wide",
      10 => "exact depth slot callee is not one below its caller",
      11 => "pending recorded callee",
      12 => "missing recorded callee height",
      13 => "missing recorded store",
      14 => "missing recorded load",
      _ => "invalid device plan encoding",
    }
  ))
}

/// Bounded FIFO cache of aligned host trace chunks owned by one
/// [`DeviceTrace`]. Read hits acquire only `RwLock::read` and clone an
/// `Arc<Vec<Val>>` so parallel host readers copy out without contention;
/// uniquely-owned evicted buffers are recycled via `spare` to avoid `mmap`/
/// `munmap` TLB shootdowns on steady-state sweeps.
#[derive(Default)]
pub(super) struct HostChunkCache {
  chunks: FxHashMap<usize, Arc<Vec<Val>>>,
  order: std::collections::VecDeque<usize>,
  spare: Vec<Vec<Val>>,
}

impl HostChunkCache {
  pub(super) fn get(&self, chunk_idx: usize) -> Option<Arc<Vec<Val>>> {
    self.chunks.get(&chunk_idx).map(Arc::clone)
  }

  pub(super) fn take_spare(&mut self, min_cells: usize) -> Option<Vec<Val>> {
    let pos = self.spare.iter().position(|buf| buf.capacity() >= min_cells)?;
    Some(self.spare.swap_remove(pos))
  }

  pub(super) fn insert(
    &mut self,
    chunk_idx: usize,
    chunk: Arc<Vec<Val>>,
    max_slots: usize,
  ) {
    let limit = max_slots.max(1);
    if self.chunks.contains_key(&chunk_idx) {
      return;
    }
    while self.chunks.len() >= limit {
      let Some(evicted_idx) = self.order.pop_front() else {
        break;
      };
      if let Some(evicted) = self.chunks.remove(&evicted_idx)
        && self.spare.len() < WRITE_ROWS_CACHE_SPARE_BUFFERS
        && let Ok(mut buf) = Arc::try_unwrap(evicted)
      {
        buf.clear();
        self.spare.push(buf);
      }
    }
    self.chunks.insert(chunk_idx, chunk);
    self.order.push_back(chunk_idx);
  }

  pub(super) fn clear(&mut self) {
    self.chunks.clear();
    self.order.clear();
    self.spare.clear();
  }
}

/// Geometry of the aligned chunk covering logical row `row` (`row < height`):
/// returns `(chunk_idx, chunk_start, chunk_len, offset_in_chunk, take)` where
/// `take` is the contiguous row count available in that chunk up to
/// `remaining`.
pub(super) fn write_rows_chunk_window(
  row: usize,
  height: usize,
  chunk_rows: usize,
  remaining: usize,
) -> (usize, usize, usize, usize, usize) {
  let chunk_idx = row / chunk_rows;
  let chunk_start = chunk_idx * chunk_rows;
  let chunk_len = chunk_rows.min(height - chunk_start);
  let offset_in_chunk = row - chunk_start;
  let take = (chunk_len - offset_in_chunk).min(remaining);
  (chunk_idx, chunk_start, chunk_len, offset_in_chunk, take)
}

/// Rows `base..base + height` of a device circuit: one batch shard.
pub(super) struct DeviceTrace {
  pub(super) record: Arc<DeviceRecord>,
  pub(super) circuit: usize,
  pub(super) base: usize,
  pub(super) height: usize,
  pub(super) real_rows: usize,
  /// The shard's image, for a per-shard record.
  pub(super) rows: Option<Arc<ShardRows>>,
  /// Per-shard bounded host chunk cache for small parallel `write_rows` reads.
  /// Lock ordering: always acquired alone (read fast path) or inside
  /// `record.write_rows_tile` (miss double-check and insert), never before
  /// `record.write_rows_tile` or `record.state`.
  host_cache: RwLock<HostChunkCache>,
}

impl DeviceTrace {
  pub(super) fn new(
    record: Arc<DeviceRecord>,
    circuit: usize,
    base: usize,
    height: usize,
    real_rows: usize,
    rows: Option<Arc<ShardRows>>,
  ) -> Self {
    Self {
      record,
      circuit,
      base,
      height,
      real_rows,
      rows,
      host_cache: RwLock::new(HostChunkCache::default()),
    }
  }

  /// Populate and download `output.len() / width` contiguous rows starting at
  /// logical row `first` (wrapping modulo `self.height`) into uninitialized
  /// slice `output`, reusing the locked bounded GPU scratch tile `cached`.
  /// On `Ok(())`, every element of `output` has been overwritten with a
  /// canonical `Val` word from `aiur_gpu_download`.
  fn download_range_uninit_locked(
    &self,
    cached: &mut Option<DownloadTile>,
    first: usize,
    width: usize,
    row_bytes: usize,
    output: &mut [MaybeUninit<Val>],
  ) -> Result<(), String> {
    let rows = output.len() / width;
    if rows == 0 {
      return Ok(());
    }
    let mut tile_rows =
      (WRITE_ROWS_TILE_BYTES / row_bytes.max(1)).max(1).min(rows);
    let needed_bytes = tile_rows * row_bytes;
    // Reuse a cached bounded download tile (<= 64 MiB) when large enough so
    // small host-evaluation chunks avoid per-call async alloc/free churn.
    if cached.as_ref().is_none_or(|tile| tile.bytes < needed_bytes) {
      if cached.take().is_some() {
        // Flush the previous tile's async free before growing so the driver
        // pool can reclaim its pages immediately.
        // SAFETY: synchronizes the calling thread's per-thread stream.
        let _ = unsafe { aiur_gpu_stream_synchronize(self.record.device) };
      }
      let tile = loop {
        let bytes = tile_rows * row_bytes;
        match Buffer::new(self.record.device, bytes) {
          Ok(buffer) => break DownloadTile { buffer, bytes },
          Err(err) => {
            let shed = self.record.shed_prefetched();
            // SAFETY: synchronizes the calling thread's per-thread stream so
            // freed blocks return to the device pool before retrying.
            let _ = unsafe { aiur_gpu_stream_synchronize(self.record.device) };
            multi_stark::cuda::release_device_memory();
            if shed {
              continue;
            }
            if tile_rows > 1 {
              tile_rows = (tile_rows / 2).max(1);
              let _ = err;
              continue;
            }
            return Err(err);
          },
        }
      };
      *cached = Some(tile);
    }
    let tile_ptr: *mut u64 =
      cached.as_ref().expect("cached download tile").buffer.as_ptr();
    let mut done = 0usize;
    while done < rows {
      let take = tile_rows.min(rows - done);
      if let Err(err) = self.record.populate(
        self.circuit,
        self.rows.as_ref(),
        tile_ptr,
        self.base,
        (first + done) % self.height,
        take,
        self.height,
        self.real_rows,
      ) {
        // Discard any freshly allocated tile whose stream allocation may not
        // have synchronized yet before propagating the failure.
        *cached = None;
        // SAFETY: synchronizes the calling thread's per-thread stream.
        let _ = unsafe { aiur_gpu_stream_synchronize(self.record.device) };
        return Err(err);
      }
      let out_slice = &mut output[done * width..(done + take) * width];
      // SAFETY: `Goldilocks` is `#[repr(transparent)]` over `u64`, and
      // `MaybeUninit<Val>` has identical layout; `aiur_gpu_download` writes
      // `out_slice.len() * 8` bytes of canonical field words.
      if let Err(err) = check(
        unsafe {
          aiur_gpu_download(
            self.record.device,
            out_slice.as_mut_ptr().cast(),
            tile_ptr.cast(),
            out_slice.len() * 8,
          )
        },
        "GPU population download",
      ) {
        *cached = None;
        // SAFETY: synchronizes the calling thread's per-thread stream.
        let _ = unsafe { aiur_gpu_stream_synchronize(self.record.device) };
        return Err(err);
      }
      done += take;
    }
    Ok(())
  }

  fn download_range_locked(
    &self,
    cached: &mut Option<DownloadTile>,
    first: usize,
    width: usize,
    row_bytes: usize,
    output: &mut [Val],
  ) -> Result<(), String> {
    // SAFETY: `MaybeUninit<Val>` has identical layout to `Val`, and
    // `download_range_uninit_locked` only writes valid initialized `Val` words.
    let uninit = unsafe {
      std::slice::from_raw_parts_mut(
        output.as_mut_ptr().cast::<MaybeUninit<Val>>(),
        output.len(),
      )
    };
    self.download_range_uninit_locked(cached, first, width, row_bytes, uninit)
  }

  fn get_or_populate_chunk(
    &self,
    chunk_idx: usize,
    chunk_start: usize,
    chunk_len: usize,
    width: usize,
    row_bytes: usize,
    max_slots: usize,
  ) -> Result<Arc<Vec<Val>>, String> {
    if let Some(hit) = self
      .host_cache
      .read()
      .unwrap_or_else(std::sync::PoisonError::into_inner)
      .get(chunk_idx)
    {
      return Ok(hit);
    }
    let mut cached = self.record.write_rows_tile.lock().map_err(poisoned)?;
    if let Some(hit) = self
      .host_cache
      .read()
      .unwrap_or_else(std::sync::PoisonError::into_inner)
      .get(chunk_idx)
    {
      return Ok(hit);
    }
    let cells =
      chunk_len.checked_mul(width).ok_or("generated chunk overflow")?;
    let mut buf = self
      .host_cache
      .write()
      .unwrap_or_else(std::sync::PoisonError::into_inner)
      .take_spare(cells)
      .unwrap_or_else(|| Vec::with_capacity(cells));
    buf.clear();
    self.download_range_uninit_locked(
      &mut cached,
      chunk_start,
      width,
      row_bytes,
      &mut buf.spare_capacity_mut()[..cells],
    )?;
    // SAFETY: `download_range_uninit_locked` returned `Ok(())`, which
    // initialized every element in `0..cells` with canonical `Val` words.
    unsafe {
      buf.set_len(cells);
    }
    let arc = Arc::new(buf);
    self
      .host_cache
      .write()
      .unwrap_or_else(std::sync::PoisonError::into_inner)
      .insert(chunk_idx, Arc::clone(&arc), max_slots);
    Ok(arc)
  }
}

impl TraceGenerator<Val> for DeviceTrace {
  fn height(&self) -> usize {
    self.height
  }
  fn width(&self) -> usize {
    self.record.width(self.circuit)
  }
  fn write_rows(&self, first: usize, output: &mut [Val]) {
    let width = self.width();
    assert_eq!(output.len() % width, 0, "partial generated row");
    let rows = output.len() / width;
    if rows == 0 {
      return;
    }
    let row_bytes = width.checked_mul(8).expect("generated row byte overflow");
    let chunk_rows =
      (WRITE_ROWS_CACHE_CHUNK_BYTES / row_bytes.max(1)).max(1).min(self.height);
    let mut run = || -> Result<(), String> {
      // Requests already at or above one cache chunk stream directly into
      // `output` without allocating duplicate host-cache buffers.
      if rows >= chunk_rows {
        let mut cached =
          self.record.write_rows_tile.lock().map_err(poisoned)?;
        return self.download_range_locked(
          &mut cached,
          first,
          width,
          row_bytes,
          output,
        );
      }
      let chunk_bytes = chunk_rows.saturating_mul(row_bytes).max(1);
      #[cfg(feature = "parallel")]
      let workers = rayon::current_num_threads();
      #[cfg(not(feature = "parallel"))]
      let workers = 1usize;
      let max_slots = (WRITE_ROWS_CACHE_MAX_BYTES / chunk_bytes)
        .max(workers.saturating_mul(2))
        .max(1);
      let mut done = 0usize;
      while done < rows {
        let row = (first + done) % self.height;
        let (chunk_idx, chunk_start, chunk_len, offset_in_chunk, take) =
          write_rows_chunk_window(row, self.height, chunk_rows, rows - done);
        let chunk = self.get_or_populate_chunk(
          chunk_idx,
          chunk_start,
          chunk_len,
          width,
          row_bytes,
          max_slots,
        )?;
        let src_start = offset_in_chunk * width;
        let dst_start = done * width;
        output[dst_start..dst_start + take * width]
          .copy_from_slice(&chunk[src_start..src_start + take * width]);
        done += take;
      }
      Ok(())
    };
    run().unwrap_or_else(|error| panic!("{error}"));
  }
  fn write_device_rows(&self, view: DeviceTraceView<'_>) -> Result<(), String> {
    if view.width() != self.width() || view.device_id() != self.record.device {
      return Err("generated trace tile mismatch".into());
    }
    self.record.populate(
      self.circuit,
      self.rows.as_ref(),
      view.as_mut_ptr(),
      self.base,
      view.first_row() % self.height,
      view.rows(),
      self.height,
      self.real_rows,
    )
  }
  fn device_state_bytes(&self) -> usize {
    if !self.record.releasable {
      return 0;
    }
    let bytes = self.rows.as_ref().map_or(self.record.bytes, |rows| rows.bytes);
    usize::try_from(bytes).unwrap_or(usize::MAX)
  }
  fn device_state_resident(&self) -> bool {
    let state = self
      .record
      .state
      .read()
      .unwrap_or_else(std::sync::PoisonError::into_inner);
    self.record.state_resident_for(&state, self.rows.as_ref())
  }
  fn device_workspace_bytes(&self) -> usize {
    let words = if self
      .record
      .compiled
      .as_ref()
      .is_some_and(|c| c.covers(self.circuit))
    {
      0
    } else {
      self.record.image.circuits[self.circuit]
        .as_ref()
        .map_or(0, |c| u64::from(c.scratch))
    };
    usize::try_from(workspace_bytes(words)).unwrap_or(usize::MAX)
  }
  fn release_device(&self, device_id: i32) {
    self
      .host_cache
      .write()
      .unwrap_or_else(std::sync::PoisonError::into_inner)
      .clear();
    if self.record.releasable {
      self.record.release(device_id);
    }
  }
}

/// Whether a release request frees the device record, to be uploaded again
/// on the next tile. On unless `AIUR_GPU_TRACE_RELEASE=0`: multi-stark asks
/// only when a phase's admission is short of memory, so the record then
/// never pins device memory a later phase needs.
pub(super) fn release_enabled() -> bool {
  std::env::var("AIUR_GPU_TRACE_RELEASE").as_deref() != Ok("0")
}

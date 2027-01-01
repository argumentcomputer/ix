//! Protocol `v7` and `v7-zk` (128-bit Post-Quantum QROM-Q1) CPU STARK backends
//! for Aiur programs.
//!
//! Shares circuit lowering, vectorized ROM, fixed-table setup, and parallel
//! witness generation with [`super::Backend`], targeting:
//! - [`GoldilocksBlake2b512V7Config`] (`Goldilocks^5 = Fp[X]/(X^5 - 3)`,
//!   RFC 7693 `BLAKE2b-512` 64-byte digests & 16-byte `personal` domains,
//!   fixed-state chained-absorb / counter-mode-squeeze Fiat-Shamir transcript,
//!   mandatory `FriBatching::Tensor`, and Stage-1 out-of-domain pinning `z_0`).
//! - [`GoldilocksBlake2b512V7ZkConfig`] (the same PQ-128 protocol plus 2x
//!   odd-coset hiding PCS, 256-bit keyed `BLAKE2b-512` leaf salting, `W_R = 8`
//!   randomizer columns, telescoping half-stride quotient blinding, and
//!   standalone non-segmented ROM).
use super::*;
use multi_stark::{
  batch::{BatchMessage, BatchPreamble, Retention, ShardInput},
  config::{Com, ProofConfig},
  graph::Node,
  p3_adapter::domain_blake2b::Blake2bDomain,
  p3_field::TwoAdicField,
  system::{Circuit, compute_vk_digest_v7},
  traits::Pcs,
  types::{
    ExtVal5, GoldilocksBlake2b512V7Config, GoldilocksBlake2b512V7ZkConfig,
    V7_EP1_COMMIT_PARAMS, V7_EP1_FRI_PARAMS, V7_INNER_COMMIT_PARAMS,
    V7_INNER_FRI_PARAMS, V7_INNER_LB4_COMMIT_PARAMS, V7_INNER_LB4_FRI_PARAMS,
    V7_MAX_BATCH_SHARDS_FP5,
  },
  witness::{PreparedWitness, TraceSource},
};
use std::time::{Duration, Instant};
use stark_key::{
  admission::{
    BATCH_MESSAGES, FIXED_ITEMS, MAX_BATCH_SHARDS, MIN_MESSAGE_LEN,
    SHARD_CLAIMS,
  },
  security::{
    DIGEST_BYTES_BLAKE2B512, EXTENSION_DEGREE_V7, PROTOCOL_VERSION_V7,
    ShapeLimits, check_v7_pq_128, check_v7_shard_linear_tensor_cap,
    v7_linear_tensor_cap, v7_max_log_degree,
  },
};

/// `⌊3 p⁵ / (4 · 2^261)⌋` for the Goldilocks prime `p`: a round of `x` points
/// out of `p⁵` stays within the Protocol `v7` / `v7-zk` 128-bit QROM-Q1 RBR
/// budget `(3/4) / 2^261` iff `x <= V7_ROUND_BUDGET`
/// (`Ix.Cert.Security.Security128PqAudit`).
const V7_ROUND_BUDGET: u128 = 432_345_563_724_251_136;

/// Maximum number of shards permitted in a Protocol `v7` / `v7-zk` batch on
/// `Goldilocks^5` (`EXTENSION_DEGREE_V7 == 5`, `CDHZ25` cap harmonized to
/// `<= 4,096` shards with `+2`-bit union bound: inner `q = 187` / `142`).
const MAX_V7_BATCH_SHARDS: usize = V7_MAX_BATCH_SHARDS_FP5;

/// Worst-case Protocol `v7` / `v7-zk` Johnson list size across INNER (`L = 10`)
/// and Endpoint 1 (`L = 14`), with `C(14, 2) = 91`.
const V7_MAX_LIST_SIZE: u128 = 14;
const V7_MAX_PINNED_PAIRS: u128 = V7_MAX_LIST_SIZE * (V7_MAX_LIST_SIZE - 1) / 2;

pub type V7BatchProof =
  multi_stark::batch::BatchProof<GoldilocksBlake2b512V7Config>;
pub type V7ZkBatchProof =
  multi_stark::batch::BatchProof<GoldilocksBlake2b512V7ZkConfig>;

/// Stage-1 retention policy across the multi-shard challenge barrier for
/// streamed Protocol `v7` proving (`V7Backend`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum V7Retention {
  /// Retain every shard's Stage-1 LDE and Merkle tree across the barrier.
  Retain,
  /// Drop shards `1..N` immediately after Round-1 header commitment and
  /// regenerate them on demand during Stage-1 pinning and Round-2 proving,
  /// keeping only shard `0` (which commits last in Round 1 and proves first in
  /// Round 2) resident across the barrier — identical to Protocol `v6`
  /// [`Retention::Regenerate`].
  Drop,
  /// Drop EVERY shard (including shard `0`) across the challenge barrier so
  /// zero Stage-1 LDEs remain resident in VRAM/RAM during Stage-1 pinning and
  /// only one shard's Stage-1 state ever exists at a time.
  DropAll,
}

impl From<Retention> for V7Retention {
  fn from(retention: Retention) -> Self {
    match retention {
      Retention::Retain => Self::Retain,
      Retention::Regenerate => Self::Drop,
    }
  }
}

/// Output and timing summary of streamed Protocol `v7` multi-shard proving
/// ([`V7Backend::prove_streamed_scheduled`]).
pub struct V7Streamed {
  pub proof: V7BatchProof,
  pub stall: Duration,
  pub pipelined: bool,
  pub pinning_seconds: f64,
  pub phases: PhaseTimings,
}

/// Output and timing summary of incremental Protocol `v7` proving
/// ([`V7Backend::prove_incremental_fed`]).
pub struct V7IncrementalRun {
  pub proof: V7BatchProof,
  pub trace_seconds: f64,
  pub proving_seconds: f64,
  pub pinning_seconds: f64,
  pub verify_seconds: f64,
  pub stall_seconds: f64,
  pub pipelined: bool,
  pub phases: PhaseTimings,
}

#[derive(Clone)]
struct V7MemberSpan {
  function: usize,
  first: usize,
  end: usize,
}

struct V7SliceScratch<F> {
  scratch: Vec<F>,
  buffer: Vec<F>,
  source: Vec<F>,
  ranges: RangeCounts,
}

impl<F> Default for V7SliceScratch<F> {
  fn default() -> Self {
    Self {
      scratch: Vec::new(),
      buffer: Vec::new(),
      source: Vec::new(),
      ranges: RangeCounts::default(),
    }
  }
}

fn v7_padded_height(rows: usize, min_height: usize) -> Result<usize, String> {
  if rows == 0 {
    Ok(0)
  } else {
    let nat = rows
      .checked_next_power_of_two()
      .ok_or_else(|| "v7 trace height overflow".to_owned())?;
    Ok(nat.max(min_height.max(1)))
  }
}

fn v7_supply_order(shards: usize, retained: &[bool]) -> Vec<(usize, usize)> {
  // Round 0: commit shards last-to-first so shard 0 runs last (finalizing
  // deferred depth gap-limb counts before shard 0 populates fixed tables).
  let mut order: Vec<(usize, usize)> =
    (0..shards).rev().map(|shard| (0, shard)).collect();
  // Round 1 (Stage-1 pinning at z_0, mandatory in Protocol v7): supply
  // unretained shards in ascending order for witness-based pinning.
  for (shard, &keep) in retained.iter().enumerate() {
    if !keep {
      order.push((1, shard));
    }
  }
  // Round 2 (shard proving): re-supply unretained shards in ascending order
  // after retained shards have finished proving and freed their Stage-1 state.
  for (shard, &keep) in retained.iter().enumerate() {
    if !keep {
      order.push((2, shard));
    }
  }
  order
}

fn v7_resolve_retained(shards: usize, retention: V7Retention) -> Vec<bool> {
  match retention {
    V7Retention::Retain => vec![true; shards],
    V7Retention::Drop => {
      let mut flags = vec![false; shards];
      if let Some(first) = flags.first_mut() {
        *first = true;
      }
      flags
    },
    V7Retention::DropAll => {
      if shards <= 1 {
        vec![true; shards]
      } else {
        vec![false; shards]
      }
    },
  }
}

/// Default per-shard Stage-1 truncated Merkle tree host-RAM cap (`32 MiB`),
/// matching `DEFAULT_V7_STAGE1_TREE_CAP_BYTES` in `multi-stark`.
const DEFAULT_V7_MULTI_STARK_STAGE1_TREE_CAP_BYTES: usize = 32 << 20;

/// Per-shard Stage-1 Merkle tree host-RAM cap (`512 MiB`, `drop_levels = 2`
/// at `H_lde = 2^24`) for `RecomputeLde` shards, matching
/// `multi_stark::cuda::v7_mmcs::v7_recompute_tree_cap_and_min_drop`.
/// Paired with `RecomputeLde::rows_from_trace`'s `128 << lb` (`1,024`-row)
/// tiled barycentric threshold, `drop_levels = 2..3` keeps every `29–47`-shard
/// `k = 4` quad-join inside host RAM with ZERO Round-2 Merkle evictions and
/// ZERO untracked host allocations.
const DEFAULT_V7_RECOMPUTE_STAGE1_TREE_CAP_BYTES: usize = 512 << 20;

/// Adaptive upper ceiling (`48 GiB`) for Protocol `v7` retained Stage-1
/// truncated Merkle trees on large-RAM (`>= 128 GiB`) hosts so tall `H = 2^22..23`
/// leaves (including `drop_levels = 0` low-`in_open` trees) and `47`-shard
/// `k = 4` quad-joins keep 100% of trees in host RAM.
const DEFAULT_V7_STAGE1_TREE_MAX_CAP_BYTES: usize = 48 << 30;

/// Hard host-RAM safety margin (`16 GiB`) for adaptive Stage-1 retained trees.
const DEFAULT_V7_STAGE1_TREE_HARD_MARGIN_BYTES: u64 = 16 << 30;

/// Exact mirror of `multi_stark::cuda::v7_mmcs::v7_recompute_tree_cap_and_min_drop`
/// for `row_count = tallest_trace_height << log_blowup`, so `V7Stage1TreeBudget`
/// accounts accurately for `H = 2^20` (`b2_round2_m1` quad-joins, `256 MiB` at
/// `drop_levels = 2`), `H = 2^21..2^22` (`512 MiB` at `drop_levels = 2..3`),
/// and Lever 3C `H = 2^23..2^24` (`1–2 GiB` at `drop_levels = 3`).
fn v7_recompute_tree_cap_and_min_drop(row_count: usize) -> (usize, usize) {
  if let Ok(raw) = std::env::var("MULTI_STARK_RECOMPUTE_TREE_BYTES")
    && let Ok(parsed) = raw.trim().parse::<usize>()
  {
    return (parsed, 0);
  }
  if row_count >= (1usize << 27) {
    (2usize << 30, 3)
  } else if row_count >= (1usize << 26) {
    (1usize << 30, 3)
  } else if row_count >= (1usize << 25) {
    (DEFAULT_V7_RECOMPUTE_STAGE1_TREE_CAP_BYTES, 3)
  } else if row_count >= (1usize << 24) {
    (DEFAULT_V7_RECOMPUTE_STAGE1_TREE_CAP_BYTES, 2)
  } else if row_count >= (1usize << 23) {
    (256usize << 20, 2)
  } else if row_count >= (1usize << 20) {
    (128usize << 20, 2)
  } else {
    (DEFAULT_V7_MULTI_STARK_STAGE1_TREE_CAP_BYTES, 0)
  }
}

fn host_available_memory() -> Option<usize> {
  let content = std::fs::read_to_string("/proc/meminfo").ok()?;
  for line in content.lines() {
    if let Some(rest) = line.strip_prefix("MemAvailable:") {
      let kb = rest.split_whitespace().next()?.parse::<u64>().ok()?;
      return usize::try_from(kb.saturating_mul(1024)).ok();
    }
  }
  None
}

fn host_total_memory() -> Option<usize> {
  let content = std::fs::read_to_string("/proc/meminfo").ok()?;
  for line in content.lines() {
    if let Some(rest) = line.strip_prefix("MemTotal:") {
      let kb = rest.split_whitespace().next()?.parse::<u64>().ok()?;
      return usize::try_from(kb.saturating_mul(1024)).ok();
    }
  }
  None
}

fn configured_v7_per_shard_tree_cap_bytes() -> Result<usize, String> {
  match std::env::var("MULTI_STARK_STAGE1_TREE_CAP_BYTES") {
    Ok(raw) => raw.trim().parse::<usize>().map_err(|e| {
      format!(
        "MULTI_STARK_STAGE1_TREE_CAP_BYTES must be a non-negative integer: {e}"
      )
    }),
    Err(std::env::VarError::NotPresent) => {
      Ok(DEFAULT_V7_MULTI_STARK_STAGE1_TREE_CAP_BYTES)
    },
    Err(e) => Err(format!("MULTI_STARK_STAGE1_TREE_CAP_BYTES: {e}")),
  }
}

fn estimated_v7_stage1_tree_bytes_with_min_drop(
  tallest_trace_height: usize,
  log_blowup: usize,
  cap_height: usize,
  per_shard_cap: usize,
  min_drop: usize,
) -> usize {
  if per_shard_cap == 0 || tallest_trace_height == 0 {
    return 0;
  }
  let Ok(shift) = u32::try_from(log_blowup) else {
    return per_shard_cap;
  };
  let Some(row_count) = tallest_trace_height.checked_shl(shift) else {
    return per_shard_cap;
  };
  if !row_count.is_power_of_two() {
    return per_shard_cap;
  }
  let levels = row_count.trailing_zeros() as usize;
  let max_drop = levels.saturating_sub(cap_height);
  let start_drop = min_drop.min(max_drop);
  for drop_levels in start_drop..=max_drop {
    let base = row_count >> drop_levels;
    let bytes = (2 * base - 1).saturating_mul(DIGEST_BYTES_BLAKE2B512);
    if bytes <= per_shard_cap {
      return bytes;
    }
  }
  let base = row_count >> max_drop;
  (2 * base - 1).saturating_mul(DIGEST_BYTES_BLAKE2B512)
}

struct V7Stage1TreeBudget {
  reserved_bytes: usize,
  floor_cap_bytes: usize,
  max_cap_bytes: usize,
  host_limit_bytes: Option<usize>,
  explicit_cap: bool,
  per_shard_cap: usize,
  log_blowup: usize,
  cap_height: usize,
}

impl V7Stage1TreeBudget {
  fn from_env(log_blowup: usize, cap_height: usize) -> Result<Self, String> {
    let per_shard_cap = configured_v7_per_shard_tree_cap_bytes()?;
    match std::env::var("AIUR_STAGE1_TREE_TOTAL_CAP_BYTES") {
      Ok(raw) => {
        let cap = raw.trim().parse::<usize>().map_err(|e| {
          format!(
            "AIUR_STAGE1_TREE_TOTAL_CAP_BYTES must be a non-negative integer: {e}"
          )
        })?;
        Ok(Self {
          reserved_bytes: 0,
          floor_cap_bytes: cap,
          max_cap_bytes: cap,
          host_limit_bytes: None,
          explicit_cap: true,
          per_shard_cap,
          log_blowup,
          cap_height,
        })
      },
      Err(std::env::VarError::NotPresent) => {
        let effective_limit = planning::default_budget();
        let total_ram = host_total_memory()
          .and_then(|b| u64::try_from(b).ok())
          .or(effective_limit);
        let floor_cap =
          batch::default_stage1_tree_floor_cap_bytes(None, total_ram);
        let base_max_cap =
          batch::default_stage1_tree_max_cap_bytes(None, total_ram);
        let large_ram_cap = total_ram.map_or(base_max_cap, |tot| {
          if tot >= (128u64 << 30) {
            usize::try_from((tot / 4).min(DEFAULT_V7_STAGE1_TREE_MAX_CAP_BYTES as u64))
              .unwrap_or(usize::MAX)
          } else {
            base_max_cap
          }
        });
        let max_cap = base_max_cap.max(large_ram_cap);
        let host_limit =
          effective_limit.map(|b| usize::try_from(b).unwrap_or(usize::MAX));
        Ok(Self {
          reserved_bytes: 0,
          floor_cap_bytes: floor_cap,
          max_cap_bytes: max_cap.max(floor_cap),
          host_limit_bytes: host_limit,
          explicit_cap: false,
          per_shard_cap,
          log_blowup,
          cap_height,
        })
      },
      Err(e) => Err(format!("AIUR_STAGE1_TREE_TOTAL_CAP_BYTES: {e}")),
    }
  }

  fn try_reserve(&mut self, tallest_trace_height: usize) -> Option<usize> {
    let row_count = u32::try_from(self.log_blowup)
      .ok()
      .and_then(|s| tallest_trace_height.checked_shl(s))
      .unwrap_or(usize::MAX);
    let (recomp_cap, min_drop) = v7_recompute_tree_cap_and_min_drop(row_count);
    let resident_bytes = estimated_v7_stage1_tree_bytes_with_min_drop(
      tallest_trace_height,
      self.log_blowup,
      self.cap_height,
      self.per_shard_cap,
      0,
    );
    let recompute_bytes = estimated_v7_stage1_tree_bytes_with_min_drop(
      tallest_trace_height,
      self.log_blowup,
      self.cap_height,
      self.per_shard_cap.max(recomp_cap),
      min_drop,
    );
    // Reserve the upper bound of resident vs RecomputeLde extraction; once
    // `extract_stage_1_tree` returns, `reconcile` replaces this estimate with
    // `RetainedStage1Tree::host_bytes()` to the exact byte.
    let bytes = resident_bytes.max(recompute_bytes);
    let next_reserved = self.reserved_bytes.saturating_add(bytes);
    if bytes == 0 || next_reserved > self.max_cap_bytes {
      return None;
    }
    if !self.explicit_cap {
      if let Some(avail) = host_available_memory() {
        let hard_margin = host_total_memory()
          .map_or(
            usize::try_from(DEFAULT_V7_STAGE1_TREE_HARD_MARGIN_BYTES)
              .unwrap_or(usize::MAX),
            |tot| {
              (tot / 8).min(
                usize::try_from(DEFAULT_V7_STAGE1_TREE_HARD_MARGIN_BYTES)
                  .unwrap_or(usize::MAX),
              )
            },
          );
        if avail < bytes.saturating_add(hard_margin) {
          return None;
        }
      } else {
        let rss = planning::resident_memory();
        let live_rss =
          (rss > 0).then(|| usize::try_from(rss).unwrap_or(usize::MAX));
        match (self.host_limit_bytes, live_rss) {
          (Some(limit), Some(rss)) => {
            let soft_ceiling = limit.saturating_sub(limit / 4);
            let hard_margin = (limit / 8).min(
              usize::try_from(DEFAULT_V7_STAGE1_TREE_HARD_MARGIN_BYTES)
                .unwrap_or(usize::MAX),
            );
            let hard_ceiling = limit.saturating_sub(hard_margin);
            let projected_rss = rss.saturating_add(bytes);
            if projected_rss > hard_ceiling {
              return None;
            }
            if projected_rss > soft_ceiling
              && next_reserved > self.floor_cap_bytes
            {
              return None;
            }
          },
          _ => {
            if next_reserved > self.floor_cap_bytes {
              return None;
            }
          },
        }
      }
    }
    self.reserved_bytes = next_reserved;
    Some(bytes)
  }

  fn refund(&mut self, bytes: usize) {
    self.reserved_bytes = self.reserved_bytes.saturating_sub(bytes);
  }

  fn reconcile(&mut self, reserved: usize, actual: usize) {
    self.reserved_bytes =
      self.reserved_bytes.saturating_sub(reserved).saturating_add(actual);
  }
}

/// Zero-copy [`multi_stark::witness::TraceGenerator`] adapter over a shared
/// [`std::sync::Arc<RowMajorMatrix<Val>>`] cached in [`V7HostTraceCache`],
/// allowing Round-1 Stage-1 pinning to read cached host matrices without
/// cloning multi-hundred-MiB ROM buffers.
struct V7SharedHostTrace(std::sync::Arc<RowMajorMatrix<Val>>);

impl multi_stark::witness::TraceGenerator<Val> for V7SharedHostTrace {
  fn height(&self) -> usize {
    self.0.height()
  }

  fn width(&self) -> usize {
    self.0.width()
  }

  fn write_rows(&self, first: usize, output: &mut [Val]) {
    let h = self.0.height();
    let w = self.0.width();
    if h == 0 || w == 0 {
      return;
    }
    let rows = output.len() / w;
    for r in 0..rows {
      let src_row = (first + r) % h;
      let src = &self.0.values[src_row * w..(src_row + 1) * w];
      output[r * w..(r + 1) * w].copy_from_slice(src);
    }
  }

  #[cfg(feature = "cuda")]
  fn write_device_rows(
    &self,
    _output: multi_stark::cuda::DeviceTraceView<'_>,
  ) -> Result<(), String> {
    Err("V7SharedHostTrace uses direct CPU host pinning".into())
  }

  fn as_host_matrix(&self) -> Option<&RowMajorMatrix<Val>> {
    Some(&self.0)
  }
}

struct V7HostTraceCacheInner {
  slots: Vec<Option<Vec<Option<std::sync::Arc<RowMajorMatrix<Val>>>>>>,
  cached_bytes: usize,
}

/// Bounded host-RAM cache of Round-1 host-populated 1× trace matrices for
/// unretained Protocol `v7` shards.
///
/// Populated in Round 0 via zero-copy moves from `Stage1` right before the
/// unretained shard's 8× LDEs are dropped; shared zero-copy via `Arc` in
/// Round 1 (Stage-1 pinning) and unwrapped zero-copy in Round 2 (shard
/// proving) so host-only circuits (ROM, fixed tables, and non-GPU circuits)
/// never re-run CPU row population or clone multi-hundred-MiB matrices.
struct V7HostTraceCache {
  inner: std::sync::Mutex<V7HostTraceCacheInner>,
  budget_bytes: usize,
}

impl V7HostTraceCache {
  fn new(num_shards: usize, budget_bytes: usize) -> Self {
    Self {
      inner: std::sync::Mutex::new(V7HostTraceCacheInner {
        slots: (0..num_shards).map(|_| None).collect(),
        cached_bytes: 0,
      }),
      budget_bytes,
    }
  }

  fn matrix_list_bytes(mats: &[Option<std::sync::Arc<RowMajorMatrix<Val>>>]) -> usize {
    mats
      .iter()
      .flatten()
      .map(|m| m.values.len().saturating_mul(size_of::<Val>()))
      .fold(0usize, usize::saturating_add)
  }

  fn host_mem_available_bytes() -> Option<usize> {
    #[cfg(target_os = "linux")]
    {
      let text = std::fs::read_to_string("/proc/meminfo").ok()?;
      for line in text.lines() {
        if let Some(rest) = line.strip_prefix("MemAvailable:") {
          let kb: usize = rest.split_whitespace().next()?.parse().ok()?;
          return Some(kb.saturating_mul(1024));
        }
      }
      None
    }
    #[cfg(not(target_os = "linux"))]
    {
      None
    }
  }

  fn insert(
    &self,
    shard: usize,
    mats: Vec<Option<RowMajorMatrix<Val>>>,
  ) -> bool {
    if self.budget_bytes == 0 {
      return false;
    }
    let wrapped: Vec<Option<std::sync::Arc<RowMajorMatrix<Val>>>> =
      mats.into_iter().map(|opt| opt.map(std::sync::Arc::new)).collect();
    let bytes = Self::matrix_list_bytes(&wrapped);
    if bytes == 0 {
      return false;
    }
    // Keep at least 64 GiB of OS-available host RAM free so concurrent
    // executors and quad-join records can never OOM when caching host traces.
    const MIN_HOST_MEM_AVAIL_BYTES: usize = 64 << 30;
    if let Some(avail) = Self::host_mem_available_bytes()
      && avail < MIN_HOST_MEM_AVAIL_BYTES.saturating_add(bytes)
    {
      return false;
    }
    let mut guard = self.inner.lock().unwrap_or_else(|e| e.into_inner());
    if shard >= guard.slots.len()
      || guard.cached_bytes.saturating_add(bytes) > self.budget_bytes
    {
      return false;
    }
    if let Some(prev) = guard.slots[shard].take() {
      let prev_bytes = Self::matrix_list_bytes(&prev);
      guard.cached_bytes = guard.cached_bytes.saturating_sub(prev_bytes);
    }
    guard.slots[shard] = Some(wrapped);
    guard.cached_bytes = guard.cached_bytes.saturating_add(bytes);
    true
  }

  fn shared_shard(
    &self,
    shard: usize,
  ) -> Option<Vec<Option<std::sync::Arc<RowMajorMatrix<Val>>>>> {
    if self.budget_bytes == 0 {
      return None;
    }
    let guard = self.inner.lock().unwrap_or_else(|e| e.into_inner());
    guard.slots.get(shard)?.clone()
  }

  fn take(&self, shard: usize) -> Option<Vec<Option<RowMajorMatrix<Val>>>> {
    if self.budget_bytes == 0 {
      return None;
    }
    let mut guard = self.inner.lock().unwrap_or_else(|e| e.into_inner());
    let mats = guard.slots.get_mut(shard)?.take()?;
    let bytes = Self::matrix_list_bytes(&mats);
    guard.cached_bytes = guard.cached_bytes.saturating_sub(bytes);
    drop(guard);
    Some(
      mats
        .into_iter()
        .map(|opt| {
          opt.map(|arc| {
            std::sync::Arc::try_unwrap(arc).unwrap_or_else(|shared| (*shared).clone())
          })
        })
        .collect(),
    )
  }
}

/// Lifecycle hook events fired by [`prove_v7_streamed_generic`] so CUDA
/// callers can release idle [`gpu::DeviceRecord`] buffers right before
/// Stage-1 commitment (when a prior shard left a large record image resident)
/// and right before Stage-2/Quotient/FRI proving (where `DeviceRecord` is no
/// longer needed).
#[cfg_attr(not(feature = "cuda"), allow(dead_code))]
#[derive(Clone, Copy, Debug)]
enum V7ProverEvent {
  BeforeStage1Commit { shard: usize, round: usize },
  BeforePinShard { shard: usize },
  BeforeProveShard { shard: usize, is_last: bool },
}

/// Exact number of FRI commit rounds produced by `multi-stark` for a shard
/// with active `log_degree` bitmask `height_mask` under `(max_log_arity,
/// log_final_poly_len)`.
fn v7_fri_rounds(
  height_mask: u64,
  max_log_arity: usize,
  log_final_poly_len: usize,
) -> usize {
  if height_mask == 0 || max_log_arity == 0 {
    return 0;
  }
  let mut cur = (63 - height_mask.leading_zeros()) as usize;
  let mut rounds = 0usize;
  while cur > log_final_poly_len {
    let below_mask = if cur < 64 {
      height_mask & ((1u64 << cur) - 1)
    } else {
      height_mask
    };
    let next = if below_mask != 0 {
      ((63 - below_mask.leading_zeros()) as usize).max(log_final_poly_len)
    } else {
      log_final_poly_len
    };
    let step = (cur - next).min(max_log_arity).max(1);
    cur -= step;
    rounds += 1;
  }
  rounds
}

/// Core two-round streamed Protocol `v7` prover generic over CPU
/// (`GoldilocksBlake2b512V7Config`) and Blackwell CUDA
/// (`CudaGoldilocksV7Config`), supporting `V7Retention::{Retain,Drop,DropAll}`,
/// truncated Stage-1 `BLAKE2b-512` Merkle tree reuse, host 1× trace caching,
/// optional GPU 1× trace retention, and `ShardFeed` producer pipelining with
/// 100% bit-exact proofs.
#[allow(clippy::too_many_arguments)]
fn prove_v7_streamed_generic<SC>(
  system: &System<SC>,
  key: &ProverKey<SC>,
  admission: &batch::SystemAdmission,
  claim: &[Val],
  memory_intervals: &[(u64, u64, u64)],
  retained_flags: &[bool],
  host_cache: Option<&V7HostTraceCache>,
  total_vram_bytes: Option<u64>,
  mut supply: impl FnMut(usize) -> Result<PreparedWitness<Val>, String>,
  check_witness: impl Fn(&PreparedWitness<Val>) -> Result<(), String>,
  mut on_event: impl FnMut(V7ProverEvent),
) -> Result<
  (multi_stark::batch::BatchProof<SC>, f64, PhaseTimings),
  String,
>
where
  SC: ProofConfig,
  SC::Pcs: Pcs<F = Val>,
  SC::Challenger: Clone,
  Com<SC>: PartialEq,
{
  let shards = retained_flags.len();
  if shards == 0 || shards > MAX_V7_BATCH_SHARDS {
    return Err("invalid v7 streamed shard count".into());
  }
  let mut messages: Vec<BatchMessage<SC>> =
    Vec::with_capacity(memory_intervals.len() * 2);
  for &(width, start, end) in memory_intervals {
    messages.push(BatchMessage::pull(vec![
      Val::from_u64(MEMSEG),
      Val::from_u64(width),
      Val::from_u64(start),
    ]));
    messages.push(BatchMessage::push(vec![
      Val::from_u64(MEMSEG),
      Val::from_u64(width),
      Val::from_u64(end),
    ]));
  }
  let shards_retained = retained_flags.iter().filter(|&&keep| keep).count();
  let shards_regenerated = shards - shards_retained;

  let retain_1x_mode = if shards_regenerated > 0 {
    batch::configured_retain_1x_mode_for_vram(total_vram_bytes)?
  } else {
    batch::Retain1xMode::Off
  };
  let retain_1x_reserve = if retain_1x_mode != batch::Retain1xMode::Off {
    batch::configured_retain_1x_reserve_bytes()?
  } else {
    0
  };
  let (want_all_1x, want_host_1x) = match retain_1x_mode {
    batch::Retain1xMode::Off => (false, false),
    batch::Retain1xMode::Host => (false, true),
    batch::Retain1xMode::Full | batch::Retain1xMode::Auto => (true, true),
  };

  let mut stage1_tree_budget =
    V7Stage1TreeBudget::from_env(system.config.log_blowup(), 0)?;
  let mut headers: Vec<Option<_>> = (0..shards).map(|_| None).collect();
  let mut retained: Vec<Option<_>> = (0..shards).map(|_| None).collect();
  let mut retained_trees: Vec<Option<multi_stark::config::RetainedStage1Tree>> =
    (0..shards).map(|_| None).collect();
  let mut retained_1x: Vec<Option<multi_stark::config::RetainedStage1Traces>> =
    (0..shards).map(|_| None).collect();
  let mut stage1_1x_evicted = 0usize;
  let mut host_cache_shards = 0usize;

  let evict_retained_1x =
    |retained_1x: &mut [Option<multi_stark::config::RetainedStage1Traces>],
     evicted: &mut usize,
     min_free_bytes: usize| {
      if min_free_bytes == 0 {
        return;
      }
      let Some(mut free) = system.device_memory_free_bytes() else {
        return;
      };
      while free < min_free_bytes {
        let Some(victim) = retained_1x.iter().rposition(Option::is_some) else {
          break;
        };
        retained_1x[victim] = None;
        *evicted += 1;
        free = system.device_memory_free_bytes().unwrap_or(usize::MAX);
      }
    };

  let mut s1_commit_r1_seconds = 0.0;
  let round1_start = Instant::now();
  for shard in (0..shards).rev() {
    let witness = supply(shard)?;
    check_witness(&witness)?;
    let tallest_trace = witness
      .traces
      .iter()
      .map(TraceSource::height)
      .max()
      .unwrap_or(0);
    on_event(V7ProverEvent::BeforeStage1Commit { shard, round: 0 });
    if retain_1x_reserve > 0 {
      evict_retained_1x(
        &mut retained_1x,
        &mut stage1_1x_evicted,
        retain_1x_reserve.saturating_add(16 << 30),
      );
    }
    let s1_start = Instant::now();
    let mut stage = if retained_flags[shard] {
      system.prove_stage_1(witness)
    } else if want_all_1x || want_host_1x {
      system.prove_stage_1_header_only_retain_1x(
        witness,
        want_all_1x,
        want_host_1x,
      )
    } else {
      system.prove_stage_1_header_only(witness)
    };
    s1_commit_r1_seconds += s1_start.elapsed().as_secs_f64();
    let claims = if shard == 0 { vec![claim] } else { vec![] };
    headers[shard] = Some(stage.header(&claims));
    if retained_flags[shard] {
      retained[shard] = Some(stage);
    } else {
      if let Some(reserved_tree_bytes) =
        stage1_tree_budget.try_reserve(tallest_trace)
      {
        retained_trees[shard] = system.extract_stage_1_tree(&stage);
        match &retained_trees[shard] {
          Some(tree) if tree.host_bytes() > 0 => {
            stage1_tree_budget.reconcile(reserved_tree_bytes, tree.host_bytes());
          },
          Some(_) => {},
          None => stage1_tree_budget.refund(reserved_tree_bytes),
        }
      }
      if want_all_1x || want_host_1x {
        retained_1x[shard] = system.take_stage_1_device_traces(
          &mut stage,
          want_all_1x,
          want_host_1x,
        );
      }
      if let Some(cache) = host_cache {
        let host_mats = system.take_stage_1_host_traces(&mut stage);
        if !host_mats.is_empty() && cache.insert(shard, host_mats) {
          host_cache_shards += 1;
        }
      }
      drop(stage);
      if retain_1x_reserve > 0 {
        evict_retained_1x(
          &mut retained_1x,
          &mut stage1_1x_evicted,
          retain_1x_reserve.saturating_add(16 << 30),
        );
      }
    }
  }
  let round1_seconds = round1_start.elapsed().as_secs_f64();

  let headers: Vec<_> = headers.into_iter().map(Option::unwrap).collect();
  let preamble = BatchPreamble { headers, messages };
  let linear_cap =
    v7_linear_tensor_cap(system.config.log_blowup()).ok_or_else(|| {
      format!(
        "unsupported Protocol v7 log_blowup {}: expected 3 (inner) or 4 (EP1)",
        system.config.log_blowup()
      )
    })?;
  validate_v7_preamble_with_admission(
    system,
    admission,
    system.config.min_log_degree(),
    &[claim],
    &preamble,
    false,
    linear_cap,
  )?;

  let pin_start = Instant::now();
  let pinning = system.pinning_transcript(&preamble);
  let pins = system.batch_pins(
    key,
    &preamble,
    pinning.point(),
    &retained,
    |shard| {
      let witness = supply(shard)?;
      check_witness(&witness)?;
      on_event(V7ProverEvent::BeforePinShard { shard });
      Ok::<_, String>(witness)
    },
  )?;
  let transcript = pinning.absorb(pins.values());
  let pinning_seconds = pin_start.elapsed().as_secs_f64();

  let mut proofs: Vec<Option<_>> = (0..shards).map(|_| None).collect();
  let mut s1_commit_r2_seconds = 0.0;
  let mut shard_prove_seconds = 0.0;
  let mut stage1_trees_reused = 0usize;
  let mut stage1_1x_reused = 0usize;
  let round2_start = Instant::now();
  let r2_order = (0..shards)
    .filter(|&s| retained_flags[s])
    .chain((0..shards).filter(|&s| !retained_flags[s]));
  for (r2_idx, shard) in r2_order.enumerate() {
    let is_last_r2 = r2_idx + 1 == shards;
    let claims = if shard == 0 { vec![claim] } else { vec![] };
    let stage = if let Some(stage) = retained[shard].take() {
      stage
    } else {
      let witness = supply(shard)?;
      check_witness(&witness)?;
      let retained_tree = retained_trees[shard].take();
      let dev_1x = retained_1x[shard].take();
      if retain_1x_reserve > 0 {
        evict_retained_1x(
          &mut retained_1x,
          &mut stage1_1x_evicted,
          retain_1x_reserve.saturating_add(16 << 30),
        );
      }
      if retained_tree.is_some() {
        stage1_trees_reused += 1;
      }
      if dev_1x.is_some() {
        stage1_1x_reused += 1;
      }
      on_event(V7ProverEvent::BeforeStage1Commit { shard, round: 1 });
      if retain_1x_reserve > 0 {
        evict_retained_1x(
          &mut retained_1x,
          &mut stage1_1x_evicted,
          retain_1x_reserve.saturating_add(24 << 30),
        );
      }
      let s1_start = Instant::now();
      let stage = system.prove_stage_1_with_retained(
        witness,
        retained_tree,
        dev_1x,
      );
      s1_commit_r2_seconds += s1_start.elapsed().as_secs_f64();
      if stage.header(&claims) != preamble.headers[shard] {
        return Err(format!("v7 streamed shard {shard} changed between rounds"));
      }
      stage
    };
    if retain_1x_reserve > 0 {
      evict_retained_1x(
        &mut retained_1x,
        &mut stage1_1x_evicted,
        retain_1x_reserve.saturating_add(36 << 30),
      );
    }
    on_event(V7ProverEvent::BeforeProveShard { shard, is_last: is_last_r2 });
    let prove_start = Instant::now();
    let shard_proof = system
      .prove_batch_shard(key, stage, &claims, &transcript, &pins, shard)
      .map_err(|e| format!("v7 streamed shard {shard} proving failed: {e}"))?;
    shard_prove_seconds += prove_start.elapsed().as_secs_f64();
    proofs[shard] = Some(shard_proof);
  }
  let round2_seconds = round2_start.elapsed().as_secs_f64();

  let proofs: Vec<_> = proofs.into_iter().map(Option::unwrap).collect();
  let proof = multi_stark::batch::BatchProof {
    preamble,
    pinned: pins.into_values(),
    proofs,
  };
  let phases = PhaseTimings {
    round1_seconds,
    round2_seconds,
    s1_commit_r1_seconds,
    s1_commit_r2_seconds,
    shard_prove_seconds,
    verify_seconds: 0.0,
    shards_total: shards,
    shards_retained,
    shards_regenerated,
    stage1_trees_reused,
    stage1_1x_reused,
    stage1_1x_evicted,
    host_cache_shards,
  };
  Ok((proof, pinning_seconds, phases))
}

fn v7_pow2(k: usize) -> u128 {
  u32::try_from(k).ok().and_then(|k| 1u128.checked_shl(k)).unwrap_or(u128::MAX)
}

fn v7_as_u128(x: usize) -> u128 {
  u128::try_from(x).unwrap_or(u128::MAX)
}

fn v7_lookup_groups(lookups: usize, group_size: usize) -> u128 {
  let k = v7_as_u128(group_size.max(1));
  v7_as_u128(lookups).div_ceil(k).max(1)
}

fn v7_max_lookup_len(circuits: &[Circuit<Val>]) -> u128 {
  circuits
    .iter()
    .flat_map(|c| c.graph.lookups.iter().map(|l| v7_as_u128(l.args.len())))
    .max()
    .unwrap_or(0)
}

fn v7_max_node_deg(dcol: u128, dsel: u128, nodes: &[Node<Val>]) -> u128 {
  let mut buf: Vec<u128> = Vec::with_capacity(nodes.len());
  let at = |buf: &[u128], i: usize| buf.get(i).copied().unwrap_or(0);
  for node in nodes {
    let d = match node {
      Node::Const(_) | Node::Public(_) => 0,
      Node::Var(_) => dcol,
      Node::IsFirstRow | Node::IsLastRow => dsel,
      Node::IsTransition => 1,
      Node::Add(a, b) | Node::Sub(a, b) => {
        at(&buf, a.index()).max(at(&buf, b.index()))
      },
      Node::Mul(a, b) => {
        at(&buf, a.index()).saturating_add(at(&buf, b.index()))
      },
      Node::Neg(a) => at(&buf, a.index()),
    };
    buf.push(d);
  }
  buf.into_iter().max().unwrap_or(0)
}

/// Out-of-domain polynomial degree bound at `ζ` for a Protocol `v7` / `v7-zk`
/// circuit at trace height `n = 2^k`, matching `CertiFri.Stark.Admissible.zetaDegree`
/// (`is_zk == false`) and `CertiFri.Stark.AdmissibleZk.zetaDegreeMasked` over
/// `Circuit.hidingView` (`is_zk == true`):
/// - transparent (`is_zk == false`): `dcol = n`, `dmask = 0`, `qd_eff = qd`,
/// - hiding (`is_zk == true`): `dcol = 2 * n`, `dmask = 2 * n` (`n - 1 + dmask = 3 * n - 1`),
///   `qd_eff = 2 * qd_zk`.
fn v7_zeta_degree(c: &Circuit<Val>, n: u128, is_zk: bool) -> u128 {
  let dcol = if is_zk { n.saturating_mul(2) } else { n };
  let dmask = if is_zk { n.saturating_mul(2) } else { 0 };
  let dsel = n.saturating_sub(1);
  let factors = v7_as_u128(c.lookup_group_size.max(1)).saturating_add(1);
  let node = v7_max_node_deg(dcol, dsel, &c.graph.nodes);
  let boundary = dcol.max(dsel.saturating_add(dmask));
  let folded = factors.saturating_mul(node.max(boundary));
  let qd = v7_as_u128(c.quotient_degree_for(is_zk));
  let qd_eff = if is_zk { qd.saturating_mul(2) } else { qd };
  folded.max(n.saturating_mul(qd_eff).saturating_add(dcol))
}

/// Excluded out-of-domain coset point bound for Protocol `v7` / `v7-zk`,
/// matching `CertiFri.Stark.Admissible.cosetBound` (`is_zk == false`) and
/// `CertiFri.Stark.AdmissibleZk.cosetBoundZk` (`is_zk == true`, accounting for
/// the Stage-2 `use_zk_acc_mask` and `is_zk` quotient randomizer matrices):
/// - transparent: `8 * num_circuits * 2^(max_log_degree + log_blowup)`,
/// - hiding: `8 * (num_circuits + 1) * 2^(max_log_degree + 1 + log_blowup)`.
fn v7_coset_bound(
  num_circuits: usize,
  max_log_degree: usize,
  log_blowup: usize,
  is_zk: bool,
) -> u128 {
  let coset_circuits =
    v7_as_u128(num_circuits).saturating_add(u128::from(is_zk));
  8u128.saturating_mul(coset_circuits).saturating_mul(v7_pow2(
    max_log_degree
      .saturating_add(usize::from(is_zk))
      .saturating_add(log_blowup),
  ))
}

/// Sharp effective `max_log_degree` for Protocol `v7` / `v7-zk`, intersecting
/// the underlying config cap with CertiFRI's proved QROM-Q1 cap
/// (`<= 25/24` inner `lb=3`, `<= 23/22` EP1 `lb=4`). Fails closed on any
/// unsupported `log_blowup`.
fn v7_effective_max_log_degree(
  config_max_log_degree: usize,
  log_blowup: usize,
  is_zk: bool,
) -> Result<usize, String> {
  let cap = v7_max_log_degree(log_blowup, is_zk).ok_or_else(|| {
    format!(
      "unsupported Protocol v7 log_blowup {log_blowup}: expected 3 (inner) or 4 (EP1)"
    )
  })?;
  Ok(config_max_log_degree.min(cap))
}

fn v7_plain_prefix_len(nodes: &[Node<Val>]) -> usize {
  nodes
    .iter()
    .position(|n| match n {
      Node::Var(col) => col.source == multi_stark::expr::Source::Stage2,
      Node::Public(_) => true,
      _ => false,
    })
    .unwrap_or(nodes.len())
}

/// Admissible Protocol `v7` / `v7-zk` batch row budgets, enforcing the
/// 128-bit QROM-Q1 `Goldilocks^5` pinning and LogUp round budgets
/// (`V7_ROUND_BUDGET`). Note: the `CDHZ25` `<= 4,096`-shard cap bounds shard
/// count (`MAX_V7_BATCH_SHARDS`), not row count.
fn v7_row_budget(circuits: &[Circuit<Val>]) -> BatchRowBudget {
  let len = MIN_MESSAGE_LEN.max(v7_max_lookup_len(circuits));
  let rows = (V7_ROUND_BUDGET / V7_MAX_PINNED_PAIRS)
    .min(u128::from(MAX_BATCH_ROWS));
  let max_items = (V7_ROUND_BUDGET / 2u128.saturating_mul(len))
    .min(u128::from(Val::ORDER_U64 - 1));
  let lookup_rows = max_items.saturating_sub(FIXED_ITEMS);
  BatchRowBudget { rows, lookup_rows }
}

/// Validate Protocol `v7` / `v7-zk` system-level admission invariants
/// (mirroring `stark_key::admission::admitted_budget` and
/// `Ix.Cert.Security.Security128PqAudit`) and return its [`BatchRowBudget`].
fn check_v7_admission(
  circuits: &[Circuit<Val>],
  preprocessed_indices: &[Option<usize>],
  max_log_degree: usize,
  log_blowup: usize,
  is_zk: bool,
  stage_1_pinning: bool,
) -> Result<BatchRowBudget, String> {
  if !stage_1_pinning {
    return Err("Protocol v7 requires stage_1_pinning = true".into());
  }
  let v7_cap = v7_max_log_degree(log_blowup, is_zk).ok_or_else(|| {
    format!(
      "unsupported Protocol v7 log_blowup {log_blowup}: expected 3 (inner) or 4 (EP1)"
    )
  })?;
  if max_log_degree > v7_cap {
    return Err(format!(
      "Protocol v7{} max_log_degree {max_log_degree} exceeds proved QROM-Q1 cap {v7_cap} for log_blowup {log_blowup}",
      if is_zk { "-zk" } else { "" }
    ));
  }
  if circuits.is_empty() {
    return Err("Protocol v7 system has no circuits".into());
  }
  if preprocessed_indices.len() != circuits.len() {
    return Err("Protocol v7 preprocessed_indices length mismatch".into());
  }
  for (ci, c) in circuits.iter().enumerate() {
    if c.main_width == 0 {
      return Err(format!("Protocol v7 circuit {ci} has zero main_width"));
    }
    let has_prep = preprocessed_indices[ci].is_some();
    if !has_prep && (c.preprocessed_width != 0 || c.preprocessed_height != 0) {
      return Err(format!(
        "Protocol v7 circuit {ci} has preprocessed table missing from commitment"
      ));
    }
    if c.preprocessed_height != 0 {
      if !c.preprocessed_height.is_power_of_two() {
        return Err(format!(
          "Protocol v7 circuit {ci} has non-power-of-two preprocessed_height {}",
          c.preprocessed_height
        ));
      }
      let prep_log = c.preprocessed_height.ilog2() as usize;
      if prep_log > max_log_degree {
        return Err(format!(
          "Protocol v7 circuit {ci} preprocessed log height {prep_log} exceeds max_log_degree {max_log_degree}"
        ));
      }
    }
    let plain = v7_plain_prefix_len(&c.graph.nodes);
    if !c.graph.lookups.iter().all(|l| {
      l.multiplicity.index() < plain && l.args.iter().all(|a| a.index() < plain)
    }) {
      return Err(format!(
        "Protocol v7 circuit {ci} lookup references Stage2 or Public node"
      ));
    }
    if !c.graph.zeros.iter().all(|z| z.index() < plain) {
      return Err(format!(
        "Protocol v7 circuit {ci} constraint zero root lies outside plain prefix {plain} (violates constraintsPlainOk)"
      ));
    }
  }
  let constraint_bound = circuits
    .iter()
    .map(|c| {
      v7_as_u128(c.graph.zeros.len()).saturating_add(
        v7_lookup_groups(c.graph.lookups.len(), c.lookup_group_size)
          .saturating_mul(EXTENSION_DEGREE_V7 as u128),
      )
    })
    .max()
    .unwrap_or(0);
  if V7_MAX_LIST_SIZE.saturating_mul(constraint_bound.saturating_sub(1))
    > V7_ROUND_BUDGET
  {
    return Err("Protocol v7 constraint bound exceeds QROM-Q1 budget".into());
  }
  let n_max = v7_pow2(max_log_degree);
  let zeta_bound =
    circuits.iter().map(|c| v7_zeta_degree(c, n_max, is_zk)).max().unwrap_or(0);
  let coset_bound =
    v7_coset_bound(circuits.len(), max_log_degree, log_blowup, is_zk);
  if V7_MAX_LIST_SIZE.saturating_mul(zeta_bound).saturating_add(coset_bound)
    > V7_ROUND_BUDGET
  {
    return Err(
      "Protocol v7 zeta/coset degree bound exceeds QROM-Q1 budget".into(),
    );
  }
  let len = MIN_MESSAGE_LEN.max(v7_max_lookup_len(circuits));
  let budget = v7_row_budget(circuits);
  let row_items = FIXED_ITEMS.saturating_add(budget.lookup_rows);
  let bounds_max = v7_as_u128(circuits.len())
    .max(v7_as_u128(max_log_degree))
    .max(MAX_BATCH_SHARDS)
    .max(SHARD_CLAIMS)
    .max(BATCH_MESSAGES)
    .max(len);
  if budget.lookup_rows == 0
    || V7_MAX_PINNED_PAIRS.saturating_mul(budget.rows) > V7_ROUND_BUDGET
    || 2u128.saturating_mul(row_items) > V7_ROUND_BUDGET
    || 2u128.saturating_mul(row_items).saturating_mul(len) > V7_ROUND_BUDGET
    || row_items >= u128::from(Val::ORDER_U64)
    || bounds_max >= u128::from(Val::ORDER_U64)
  {
    return Err("Protocol v7 lookup/row budgets exceed QROM-Q1 bounds".into());
  }
  Ok(budget)
}

/// Pre-validate `CircuitInputs` before calling `System::new` so invalid
/// constraint degrees, widths, or preprocessed heights return `Err(...)`
/// instead of panicking inside `multi-stark`.
fn check_v7_inputs_before_system_new(
  inputs: &[CircuitInputs<Val>],
  names: &[String],
  log_blowup: usize,
  is_zk: bool,
  min_zk_height: usize,
) -> Result<(), String> {
  if inputs.is_empty() {
    return Err("multi-stark v7 system has no circuits".into());
  }
  let blowup = 1usize << log_blowup;
  let max_degree = if is_zk { blowup } else { blowup + 1 };
  for (i, (input, name)) in inputs.iter().zip(names).enumerate() {
    if input.main_width == 0 {
      return Err(format!("{name}: circuit {i} has zero main_width"));
    }
    let group_size = input.lookup_group_size.max(1);
    if group_size > multi_stark::lookup::MAX_LOOKUP_GROUP {
      return Err(format!(
        "{name}: lookup_group_size {group_size} exceeds MAX_LOOKUP_GROUP"
      ));
    }
    let user_degree = input.constraints.iter().map(degree).max().unwrap_or(0);
    let lookup_degree = input
      .lookups
      .iter()
      .map(|l| {
        (l.args.iter().map(degree).max().unwrap_or(0) + 1)
          .max(degree(&l.multiplicity))
      })
      .max()
      .unwrap_or(1);
    let actual_degree = user_degree.max(lookup_degree);
    if actual_degree > max_degree {
      return Err(format!(
        "{name}: increase log_blowup for {} constraint degree {actual_degree} (max {max_degree})",
        if is_zk { "v7-zk" } else { "v7" }
      ));
    }
    if is_zk
      && let Some(prep) = &input.preprocessed
      && prep.height() < min_zk_height
    {
      return Err(format!(
        "{name}: preprocessed height {} is below v7-zk minimum height {min_zk_height}",
        prep.height()
      ));
    }
  }
  Ok(())
}

/// Fail-closed Aiur preamble validation for Protocol `v7` and `v7-zk` proofs
/// (mirroring `batch::validate_preamble_with` plus `check_shard_htensor_cap`
/// and Protocol `v7` QROM-Q1 admission checks):
/// - enforces shard count `1..=4,096` (`MAX_V7_BATCH_SHARDS`), and requires
///   `headers.len() == 1` whenever any circuit in `system.circuits` is an
///   unsegmented `<ROM:w>` circuit (preventing cross-shard ROM equivocation at
///   `base_addr = 0`);
/// - verifies `preamble.headers[*].claims` matches expected `claims` exactly;
/// - rejects inactive fixed/preprocessed tables and height mismatches;
/// - enforces `min_log_degree <= log_degree <= v7_effective_max_log_degree`
///   (`<= 25/24` inner `lb=3`, `<= 23/22` EP1 `lb=4`);
/// - enforces weighted `MAX_BATCH_ROWS` (`2^39`), LogUp field-characteristic
///   budget (`< Val::ORDER_U64`), and v7 QROM-Q1 row/lookup-row budgets;
/// - enforces CertiFRI's linear `(kCol + kOpen) * 2^logMaxHeight` QROM-Q1
///   tensor-PCS budget (`<= 2^33` inner `lb=3`, `<= 2^32` EP1 `lb=4`) on every shard;
/// - restricts `preamble.messages` strictly to valid, ordered, non-overlapping
///   `MEMSEG` closure pairs for the system's segmented ROM widths (so systems
///   without segmented ROM reject ANY non-empty `preamble.messages`).
#[cfg(test)]
fn validate_v7_preamble_with<SC, C>(
  system: &System<SC>,
  min_log_degree: usize,
  claims: &[C],
  preamble: &BatchPreamble<SC>,
  allow_normalized_empty: bool,
  max_linear_tensor_cap: u128,
) -> Result<(), String>
where
  SC: ProofConfig,
  SC::Pcs: Pcs<F = Val>,
  C: AsRef<[Val]>,
{
  let admission = batch::analyze_system_admission(&system.circuits);
  validate_v7_preamble_with_admission(
    system,
    &admission,
    min_log_degree,
    claims,
    preamble,
    allow_normalized_empty,
    max_linear_tensor_cap,
  )
}

/// Apply the same preamble checks as the proving backends to a decoded
/// direct v7 batch. The caller must still verify the body against this key.
pub fn validate_v7_decoded_preamble<SC: ProofConfig>(
  system: &System<SC>,
  claims: &[Vec<Val>],
  preamble: &BatchPreamble<SC>,
) -> Result<(), String>
where
  SC::Pcs: Pcs<F = Val>,
{
  let cap = v7_linear_tensor_cap(system.config.log_blowup())
    .ok_or("unsupported Protocol v7 log_blowup")?;
  validate_v7_preamble_with_admission(
    system,
    &batch::analyze_system_admission(&system.circuits),
    system.config.min_log_degree(),
    claims,
    preamble,
    false,
    cap,
  )?;

  // Only the supplied-key checker needs the additional rectangular
  // item bound from PureVerifierV7.v7BatchPreambleOkWith. The production
  // preamble checks above already established activation and height shape.
  let mut lookup_rows = 0u128;
  for header in &preamble.headers {
    let active = system.circuits.iter().zip(&header.active).filter_map(
      |(c, &on)| on.then_some(c.num_lookups),
    );
    for (count, &log) in active.zip(&header.log_degrees) {
      lookup_rows = lookup_rows.saturating_add(
        v7_as_u128(count).saturating_mul(v7_pow2(usize::from(log))),
      );
    }
  }
  let max_len = MIN_MESSAGE_LEN
    .max(v7_max_lookup_len(&system.circuits))
    .max(claims.iter().map(|c| v7_as_u128(c.len())).max().unwrap_or(0));
  check_decoded_rectangular_items(
    preamble.headers.iter().map(|h| h.claims.len()),
    v7_as_u128(preamble.messages.len()).saturating_add(lookup_rows),
    max_len,
  )
}

fn check_decoded_rectangular_items(
  claims_per_shard: impl ExactSizeIterator<Item = usize>,
  other_items: u128,
  max_len: u128,
) -> Result<(), String> {
  let shards = v7_as_u128(claims_per_shard.len());
  let width = v7_as_u128(claims_per_shard.max().unwrap_or(0).max(1));
  let items = shards.saturating_mul(width).saturating_add(other_items);
  if items >= u128::from(Val::ORDER_U64)
    || 2u128.saturating_mul(items).saturating_mul(max_len) > V7_ROUND_BUDGET
  {
    return Err("v7 decoded batch exceeds rectangular item budget".into());
  }
  Ok(())
}

fn validate_v7_preamble_with_admission<SC, C>(
  system: &System<SC>,
  admission: &batch::SystemAdmission,
  min_log_degree: usize,
  claims: &[C],
  preamble: &BatchPreamble<SC>,
  allow_normalized_empty: bool,
  max_linear_tensor_cap: u128,
) -> Result<(), String>
where
  SC: ProofConfig,
  SC::Pcs: Pcs<F = Val>,
  C: AsRef<[Val]>,
{
  let log_blowup = system.config.log_blowup();
  let max_log_degree = v7_effective_max_log_degree(
    system.config.max_log_degree(),
    log_blowup,
    system.config.is_zk(),
  )?;
  let proved_linear_cap = v7_linear_tensor_cap(log_blowup).ok_or_else(|| {
    format!(
      "unsupported Protocol v7 log_blowup {log_blowup}: expected 3 (inner) or 4 (EP1)"
    )
  })?;
  let linear_tensor_cap = max_linear_tensor_cap.min(proved_linear_cap);
  let budget = check_v7_admission(
    &system.circuits,
    &system.preprocessed_indices,
    max_log_degree,
    log_blowup,
    system.config.is_zk(),
    system.config.stage_1_pinning(),
  )?;
  let headers = &preamble.headers;
  if headers.is_empty() || headers.len() > MAX_V7_BATCH_SHARDS {
    return Err("invalid batch shard count".into());
  }
  if admission.has_forbidden_memseg {
    return Err(
      "non-canonical circuit contains forbidden MEMSEG = 16 lookup".into(),
    );
  }
  if admission.has_unsegmented_rom && headers.len() != 1 {
    return Err(
      "unsegmented ROM circuit requires a single-shard batch (headers.len() == 1)"
        .into(),
    );
  }
  if !headers
    .iter()
    .flat_map(|h| h.claims.iter().map(Vec::as_slice))
    .eq(claims.iter().map(C::as_ref))
  {
    return Err("batch public claims mismatch".into());
  }
  let rom_widths = &admission.rom_widths;
  let mut field_lookup_budget = claims
    .len()
    .checked_add(preamble.messages.len())
    .map(|n| n as u128)
    .filter(|&n| n < u128::from(Val::ORDER_U64))
    .ok_or("batch height/lookup budget exceeds field")?;
  let mut weighted_rows = 0u128;
  let mut unweighted_rows = 0u128;
  let mut unweighted_lookup_rows = 0u128;
  for (shard_idx, header) in headers.iter().enumerate() {
    if header.active.len() != system.circuits.len()
      || !header.active.contains(&true)
    {
      return Err("invalid circuit activation".into());
    }
    let mut degrees = header.log_degrees.iter();
    for (ci, (circuit, &on)) in
      system.circuits.iter().zip(&header.active).enumerate()
    {
      if !on {
        if circuit.preprocessed_height != 0 {
          return Err("inactive fixed table".into());
        }
        continue;
      }
      let log = *degrees.next().ok_or("missing trace height")?;
      if usize::from(log) < min_log_degree {
        return Err(format!(
          "shard {shard_idx} circuit {ci} log degree {log} is below minimum {min_log_degree}"
        ));
      }
      if usize::from(log) > max_log_degree {
        return Err(
          "trace height exceeds the configuration's height cap".into(),
        );
      }
      let height = 1u128 << log;
      if circuit.preprocessed_height != 0
        && circuit.preprocessed_height as u128 != height
      {
        return Err("fixed table height mismatch".into());
      }
      let weight = u128::from(admission.row_weights[ci]);
      weighted_rows = height
        .checked_mul(weight)
        .and_then(|w| weighted_rows.checked_add(w))
        .filter(|&r| r <= u128::from(MAX_BATCH_ROWS))
        .ok_or("batch rows exceed the row bound (2^39)")?;
      unweighted_rows = unweighted_rows.saturating_add(height);
      unweighted_lookup_rows = unweighted_lookup_rows
        .saturating_add(height.saturating_mul(circuit.num_lookups as u128));
      field_lookup_budget = field_lookup_budget
        .checked_add(height.saturating_mul(circuit.num_lookups.max(1) as u128))
        .filter(|&n| n < u128::from(Val::ORDER_U64))
        .ok_or("batch height/lookup budget exceeds field")?;
    }
    if degrees.next().is_some() {
      return Err("extra trace heights".into());
    }
    check_v7_shard_linear_tensor_cap(
      system,
      &header.active,
      &header.log_degrees,
      log_blowup,
      linear_tensor_cap,
    )
    .map_err(|e| format!("shard {shard_idx}: {e}"))?;
  }
  let (rows_cap, lookup_rows_cap) = match system.config.batch_row_budget() {
    Some(cfg) => {
      (budget.rows.min(cfg.rows), budget.lookup_rows.min(cfg.lookup_rows))
    },
    None => (budget.rows, budget.lookup_rows),
  };
  if unweighted_rows > rows_cap || unweighted_lookup_rows > lookup_rows_cap {
    return Err(format!(
      "batch exceeds the v7 key's row budget: rows {unweighted_rows} (budget {rows_cap}), \
       lookup rows {unweighted_lookup_rows} (budget {lookup_rows_cap})"
    ));
  }
  let max_len = MIN_MESSAGE_LEN.max(v7_max_lookup_len(&system.circuits)).max(
    claims.iter().map(|c| v7_as_u128(c.as_ref().len())).max().unwrap_or(0),
  );
  let actual_items = v7_as_u128(claims.len())
    .saturating_add(v7_as_u128(preamble.messages.len()))
    .saturating_add(unweighted_lookup_rows);
  if actual_items >= u128::from(Val::ORDER_U64)
    || 2u128.saturating_mul(actual_items).saturating_mul(max_len)
      > V7_ROUND_BUDGET
  {
    return Err("batch lookup items exceed v7 QROM-Q1 round budget".into());
  }
  let messages = &preamble.messages;
  if !messages.len().is_multiple_of(2) {
    return Err("unpaired memory boundaries".into());
  }
  let num_pairs = messages.len() / 2;
  let max_pairs = batch::MAX_CLOSURE_PAIRS
    .min(headers.len().saturating_mul(rom_widths.len()));
  if num_pairs > max_pairs {
    return Err("too many memory boundary messages".into());
  }
  if allow_normalized_empty
    && (headers.len() != 1 || num_pairs != rom_widths.len())
  {
    return Err("invalid normalized memory boundaries".into());
  }
  let mut previous = None;
  for (idx, pair) in messages.as_chunks::<2>().0.iter().enumerate() {
    let (pull, push) = (&pair[0], &pair[1]);
    if pull.multiplicity != -Val::ONE
      || push.multiplicity != Val::ONE
      || pull.args.len() != 3
      || push.args.len() != 3
      || pull.args[0] != Val::from_u64(MEMSEG)
      || push.args[0] != pull.args[0]
      || push.args[1] != pull.args[1]
    {
      return Err("invalid memory boundary message".into());
    }
    let width = pull.args[1].as_canonical_u64();
    if rom_widths.binary_search(&width).is_err() {
      return Err("unknown ROM width in memory boundary message".into());
    }
    let a = pull.args[2].as_canonical_u64();
    let b = push.args[2].as_canonical_u64();
    if allow_normalized_empty {
      if width != rom_widths[idx] || a != 0 || a > b {
        return Err("invalid normalized memory interval".into());
      }
    } else if a >= b {
      return Err("empty or inverted memory interval".into());
    }
    if previous.is_some_and(|(w, end)| width < w || (width == w && a < end)) {
      return Err("overlapping or unordered memory intervals".into());
    }
    previous = Some((width, b));
  }
  Ok(())
}

/// Protocol `v7` / `v7-zk` FRI and commitment parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct V7Parameters {
  pub log_blowup: usize,
  pub num_queries: usize,
  pub commit_proof_of_work_bits: usize,
  pub query_proof_of_work_bits: usize,
  pub max_log_arity: usize,
  pub log_final_poly_len: usize,
}

impl V7Parameters {
  /// Default inner parameters shared with the production verifier.
  pub const INNER_DEFAULT: Self = Self::INNER_ARITY16_DEFAULT;

  /// Retired binary profiles retained for negative admission tests.
  pub const RETIRED_BINARY_LB3: Self = Self {
    max_log_arity: 1,
    log_final_poly_len: 0,
    ..Self::INNER_DEFAULT
  };

  pub const RETIRED_BINARY_LB4: Self = Self {
    max_log_arity: 1,
    log_final_poly_len: 0,
    ..Self::INNER_LB4_DEFAULT
  };

  /// Contractive Protocol `v7` inner-layer 8-ary `CDHZ25` parameters:
  /// `(lb=3, q=187, cpow=0, qpow=28, max_log_arity=3, lfp=8)`.
  /// Clears 128-bit QROM-Q1 under `CDHZ25` for up to `4,096` shards.
  pub const INNER_HIGH_ARITY_DEFAULT: Self = Self {
    log_blowup: V7_INNER_COMMIT_PARAMS.log_blowup,
    num_queries: stark_key::security::V7_INNER_NUM_QUERIES,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: stark_key::security::V7_INNER_QUERY_POW_BITS,
    max_log_arity: 3,
    log_final_poly_len: 8,
  };

  /// Contractive Protocol `v7` inner-layer 16-ary `CDHZ25` parameters:
  /// `(lb=3, q=187, cpow=0, qpow=28, max_log_arity=4, lfp=8)`.
  /// Clears 128-bit QROM-Q1 under `CDHZ25` for up to `4,096` shards.
  pub const INNER_ARITY16_DEFAULT: Self = Self {
    log_blowup: V7_INNER_COMMIT_PARAMS.log_blowup,
    num_queries: V7_INNER_FRI_PARAMS.num_queries,
    commit_proof_of_work_bits: V7_INNER_FRI_PARAMS.commit_proof_of_work_bits,
    query_proof_of_work_bits: V7_INNER_FRI_PARAMS.query_proof_of_work_bits,
    max_log_arity: V7_INNER_FRI_PARAMS.max_log_arity,
    log_final_poly_len: V7_INNER_FRI_PARAMS.log_final_poly_len,
  };

  /// The inner log-blowup-4 profile uses the same folding arity as lb=3.
  pub const INNER_LB4_DEFAULT: Self = Self {
    log_blowup: V7_INNER_LB4_COMMIT_PARAMS.log_blowup,
    num_queries: V7_INNER_LB4_FRI_PARAMS.num_queries,
    commit_proof_of_work_bits: V7_INNER_LB4_FRI_PARAMS.commit_proof_of_work_bits,
    query_proof_of_work_bits: V7_INNER_LB4_FRI_PARAMS.query_proof_of_work_bits,
    max_log_arity: V7_INNER_LB4_FRI_PARAMS.max_log_arity,
    log_final_poly_len: V7_INNER_LB4_FRI_PARAMS.log_final_poly_len,
  };

  /// Canonical Protocol `v7` / `v7-zk` Endpoint 1 parameters:
  /// `(lb=4, q=136, cpow=0, qpow=28, max_log_arity=3, lfp=8)`.
  /// Clears 128-bit QROM-Q1 under `CDHZ25`.
  pub const EP1_DEFAULT: Self = Self {
    log_blowup: V7_EP1_COMMIT_PARAMS.log_blowup,
    num_queries: V7_EP1_FRI_PARAMS.num_queries,
    commit_proof_of_work_bits: V7_EP1_FRI_PARAMS.commit_proof_of_work_bits,
    query_proof_of_work_bits: V7_EP1_FRI_PARAMS.query_proof_of_work_bits,
    max_log_arity: V7_EP1_FRI_PARAMS.max_log_arity,
    log_final_poly_len: V7_EP1_FRI_PARAMS.log_final_poly_len,
  };

  pub const fn commitment(self) -> CommitmentParameters {
    CommitmentParameters { log_blowup: self.log_blowup, cap_height: 0 }
  }

  pub const fn fri(self) -> FriParameters {
    FriParameters {
      log_final_poly_len: self.log_final_poly_len,
      max_log_arity: self.max_log_arity,
      num_queries: self.num_queries,
      commit_proof_of_work_bits: self.commit_proof_of_work_bits,
      query_proof_of_work_bits: self.query_proof_of_work_bits,
    }
  }

  /// Maximum FRI shape admitted by Protocol `v7` / `v7-zk` presets:
  /// folding arity up to 16 (`max_log_arity <= 4`, covering `INNER_DEFAULT`
  /// binary, `INNER_HIGH_ARITY_DEFAULT` / `EP1_DEFAULT` 8-ary, and
  /// `INNER_ARITY16_DEFAULT` 16-ary folding) and a final polynomial of
  /// at most `2^8` coefficients (`log_final_poly_len <= 8`).
  pub const MAX_SHAPE_LIMITS: ShapeLimits =
    ShapeLimits { max_log_arity: 4, max_log_final_poly_len: 8 };

  /// Verify that these parameters clear the 128-bit QROM-Q1 PQ security floor
  /// under explicit [`ShapeLimits`].
  pub fn check_with_shape(self, shape: ShapeLimits) -> Result<(), String> {
    check_v7_pq_128(
      EXTENSION_DEGREE_V7,
      PROTOCOL_VERSION_V7,
      DIGEST_BYTES_BLAKE2B512,
      true,
      &self.commitment(),
      &self.fri(),
      shape,
    )
  }

  /// Verify that these parameters clear the 128-bit QROM-Q1 PQ security floor
  /// under [`Self::MAX_SHAPE_LIMITS`].
  pub fn check(self) -> Result<(), String> {
    self.check_with_shape(Self::MAX_SHAPE_LIMITS)
  }
}

impl Default for V7Parameters {
  fn default() -> Self {
    Self::INNER_ARITY16_DEFAULT
  }
}

fn validate_v7_device(device: Option<i32>) -> Result<(), String> {
  if device.is_some_and(|d| d < 0) {
    return Err("negative CUDA device".into());
  }
  #[cfg(not(feature = "cuda"))]
  if device.is_some() {
    return Err(
      "GPU device requested from a CPU build; build with the cuda feature"
        .into(),
    );
  }
  Ok(())
}

/// Construct the CPU Protocol `v7` `multi-stark` config.
fn build_v7_config(parameters: V7Parameters) -> GoldilocksBlake2b512V7Config {
  GoldilocksBlake2b512V7Config::new(parameters.commitment(), parameters.fri())
}

/// Construct the CUDA Protocol `v7` `multi-stark` config pinned to `device`.
#[cfg(feature = "cuda")]
fn build_v7_cuda_config(
  parameters: V7Parameters,
  device: i32,
) -> multi_stark::cuda::CudaGoldilocksV7Config {
  multi_stark::cuda::CudaGoldilocksV7Config::on_device(
    parameters.commitment(),
    parameters.fri(),
    device,
  )
}

/// Construct the CPU Protocol `v7-zk` `multi-stark` config.
fn build_v7_zk_config(
  parameters: V7Parameters,
) -> GoldilocksBlake2b512V7ZkConfig {
  GoldilocksBlake2b512V7ZkConfig::new(parameters.commitment(), parameters.fri())
}

/// Construct the CUDA Protocol `v7-zk` `multi-stark` config pinned to `device`.
#[cfg(feature = "cuda")]
fn build_v7_zk_cuda_config(
  parameters: V7Parameters,
  device: i32,
) -> multi_stark::cuda::CudaGoldilocksV7ZkConfig {
  multi_stark::cuda::CudaGoldilocksV7ZkConfig::on_device(
    parameters.commitment(),
    parameters.fri(),
    device,
  )
}

/// Protocol `v7` (128-bit QROM-Q1, `Goldilocks^5` + `BLAKE2b-512` +
/// Stage-1 pinning) backend for an Aiur [`TracePlan`].
pub struct V7Backend<'p, 'a, B: WitnessField = PrimeField> {
  plan: Shared<'p, TracePlan<'a, B>>,
  system: System<GoldilocksBlake2b512V7Config>,
  #[cfg(feature = "cuda")]
  cuda: Option<(
    System<multi_stark::cuda::CudaGoldilocksV7Config>,
    ProverKey<multi_stark::cuda::CudaGoldilocksV7Config>,
  )>,
  #[cfg(feature = "cuda")]
  device_plans: Option<gpu::DevicePlans>,
  admission: std::sync::OnceLock<batch::SystemAdmission>,
  key: ProverKey<GoldilocksBlake2b512V7Config>,
  names: Vec<String>,
  tables: Vec<tables::FixedTable>,
  rom: rom::Rom,
  lookup_plans: Vec<witness::LookupPlan>,
  member_lookup_plans: Vec<witness::MemberLookupPlan>,
  circuit_chips: Vec<Vec<usize>>,
  circuit_lanes: Vec<usize>,
  members: Vec<Vec<usize>>,
  placements: Vec<grouping::Placement>,
  parameters: V7Parameters,
  segmented_memory: bool,
  device: Option<i32>,
}

/// Construct a lightweight `< 0.1 ms` shim `Backend` exposing only the 8
/// metadata fields (`plan`, `placements`, `members`, `names`, `circuit_lanes`,
/// `gpu_lookup_only`, `device`, `system.circuits[*].main_width`) read by
/// `gpu::DevicePlans`, `gpu::DeviceRecord`, and `compiled::Selection` —
/// avoiding any duplicate preprocessed commitment while activating all compiled
/// CUDA trace writers (`formal_generated::cuda`) for Protocol `v7`.
#[cfg(feature = "cuda")]
#[allow(clippy::too_many_arguments)]
fn build_v7_gpu_shim_backend<'s, 'a, B: WitnessField>(
  plan: &'s TracePlan<'a, B>,
  v7_circuits: &[Circuit<Val>],
  names: &[String],
  circuit_lanes: &[usize],
  members: &[Vec<usize>],
  placements: &[grouping::Placement],
  segmented_memory: bool,
  device: i32,
) -> Backend<'s, 'a, B> {
  let dummy_params = Parameters::DEFAULT;
  let dummy_cfg = dummy_params.config(None, false);
  let (mut dummy_system, dummy_key) = System::new(
    dummy_cfg,
    vec![CircuitInputs { main_width: 1, ..Default::default() }],
  );
  dummy_system.circuits = v7_circuits
    .iter()
    .map(|c| Circuit {
      preprocessed: None,
      preprocessed_width: c.preprocessed_width,
      preprocessed_height: c.preprocessed_height,
      main_width: c.main_width,
      stage_2_width: c.stage_2_width,
      num_publics: c.num_publics,
      num_lookups: c.num_lookups,
      lookup_group_size: c.lookup_group_size,
      constraint_count: c.constraint_count,
      max_constraint_degree: c.max_constraint_degree,
      graph: multi_stark::graph::ConstraintGraph {
        nodes: Vec::new(),
        degrees: Vec::new(),
        zeros: Vec::new(),
        lookups: Vec::new(),
        lookup_prefix_len: 0,
        max_constraint_degree: 0,
      },
    })
    .collect();
  Backend {
    id: 0,
    plan: Shared::Borrowed(plan),
    preparation_identity: std::sync::Arc::new(()),
    system: dummy_system,
    admission: std::sync::Arc::new(std::sync::OnceLock::new()),
    key: dummy_key,
    names: names.to_vec(),
    tables: Vec::new(),
    rom: rom::Rom::new(plan, RomLayout::Vectorized),
    lookup_plans: Vec::new(),
    member_lookup_plans: Vec::new(),
    circuit_chips: Vec::new(),
    circuit_lanes: circuit_lanes.to_vec(),
    members: members.to_vec(),
    placements: placements.to_vec(),
    parameters: dummy_params,
    fri_parameters: dummy_params.fri(),
    lookup_group_policy: LookupGroupPolicy::default(),
    segmented_memory,
    gpu_lookup_only: true,
    committed: false,
    host_workspace_bytes: None,
    host_ram_limit_bytes: None,
    device,
    device_plans: None,
  }
}

impl<'p, 'a, B: WitnessField> V7Backend<'p, 'a, B> {
  /// Build a standalone (non-segmented ROM) CPU Protocol `v7` backend
  /// enforcing the 128-bit QROM-Q1 floor.
  pub fn new(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, None, true, false)
  }

  /// Build a standalone (non-segmented ROM) Protocol `v7` backend targeting an
  /// optional CUDA device (rejecting GPU requests in CPU-only builds and
  /// negative device indices).
  pub fn new_on_device(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, device, true, false)
  }

  /// Build a batch-capable (segmented `<ROM:w>` with `MEMSEG = 16` boundary
  /// closures) CPU Protocol `v7` backend supporting multi-shard `ShardFeed` /
  /// `V7Retention::Drop` streaming while enforcing the 128-bit QROM-Q1 floor.
  pub fn for_batch(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, None, true, true)
  }

  /// Build a batch-capable (segmented `<ROM:w>`) Protocol `v7` backend
  /// targeting an optional CUDA device (supporting Blackwell GPU-resident
  /// `ShardFeed` + `V7Retention::Drop` streamed multi-shard proving).
  pub fn for_batch_on_device(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, device, true, true)
  }

  /// Build a CPU batch-capable (segmented `<ROM:w>`) Protocol `v7` backend for
  /// verification and key export (ignores GPU placement).
  pub fn for_batch_verification(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, None, true, true)
  }

  /// Build a CPU standalone Protocol `v7` backend for verification (ignores
  /// GPU placement).
  pub fn for_verification(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, None, true, false)
  }

  /// Build a CPU standalone Protocol `v7` backend without enforcing the
  /// 128-bit PQ floor (for unit tests with small query counts / PoW). Never
  /// use in production.
  #[doc(hidden)]
  pub fn new_below_floor(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, None, false, false)
  }

  /// Build a standalone Protocol `v7` backend on an optional CUDA device
  /// without enforcing the 128-bit PQ floor (tests/diagnostics only).
  #[doc(hidden)]
  pub fn new_on_device_below_floor(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, device, false, false)
  }

  /// Build a batch-capable (segmented `<ROM:w>`) CPU Protocol `v7` backend
  /// without enforcing the 128-bit PQ floor (tests/diagnostics only).
  #[doc(hidden)]
  pub fn for_batch_below_floor(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, None, false, true)
  }

  /// Build a batch-capable (segmented `<ROM:w>`) Protocol `v7` backend on an
  /// optional CUDA device without enforcing the 128-bit PQ floor (tests only).
  #[doc(hidden)]
  pub fn for_batch_on_device_below_floor(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, device, false, true)
  }

  /// Build a test-only segmented-ROM Protocol `v7` backend (emitting `MEMSEG`
  /// boundary lookups on `<ROM:w>`) without enforcing the 128-bit PQ floor.
  #[cfg(test)]
  fn new_segmented_below_floor(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, None, false, true)
  }

  fn build(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
    device: Option<i32>,
    floor: bool,
    segmented: bool,
  ) -> Result<Self, String> {
    validate_v7_device(device)?;
    if floor {
      parameters.check()?;
    } else if !stark_key::security::LOG_BLOWUP_RANGE
      .contains(&parameters.log_blowup)
      || parameters.num_queries == 0
      || !(1..=V7Parameters::MAX_SHAPE_LIMITS.max_log_arity)
        .contains(&parameters.max_log_arity)
      || parameters.log_final_poly_len
        > V7Parameters::MAX_SHAPE_LIMITS.max_log_final_poly_len
    {
      return Err(
        "expected log_blowup in 1..=4, positive num_queries, max_log_arity in 1..=4, and log_final_poly_len <= 8"
          .into(),
      );
    }
    let plan: Shared<'p, TracePlan<'a, B>> = plan.into();
    if plan.program.field.modulus() != Val::ORDER_U64 {
      return Err(
        "multi-stark v7 adapter requires the Goldilocks field".into(),
      );
    }

    let max_log_deg = v7_effective_max_log_degree(
      Val::TWO_ADICITY - parameters.log_blowup,
      parameters.log_blowup,
      false,
    )?;
    let min_log_deg = if parameters.log_final_poly_len > 0 {
      parameters.log_final_poly_len + 1
    } else {
      0
    };
    if min_log_deg > max_log_deg {
      return Err(format!(
        "v7 min_log_degree ({min_log_deg}) exceeds max_log_degree ({max_log_deg})"
      ));
    }
    let min_height = 1usize << min_log_deg;

    let rom = rom::Rom::new(&plan, RomLayout::Vectorized);
    let mut inputs = vec![];
    let mut names = vec![];
    let placements = grouping::build(&plan, &rom, &mut inputs, &mut names)?;
    let function_circuits = inputs.len();
    let tables = tables::fixed_tables(
      &plan,
      &mut inputs,
      &mut names,
      parameters.log_blowup,
      true,
      min_height,
      false,
    )?;
    rom.append_circuits(&mut inputs, &mut names, segmented)?;
    check_v7_inputs_before_system_new(
      &inputs,
      &names,
      parameters.log_blowup,
      false,
      0,
    )?;

    let blowup = 1usize << parameters.log_blowup;
    let ext_degree = EXTENSION_DEGREE_V7;
    // Default to `FftDominance` to match `tools/formal-aiur.keys` &
    // `FixedIxvmKeyV7` VK digests bit-for-bit; opt-in `FriAware` (`qdeg <= 8`)
    // is available via `AIUR_V7_LOOKUP_GROUP_POLICY=fri` for non-pinned /
    // fresh-VK workflows.
    let lookup_group_policy = match std::env::var("AIUR_V7_LOOKUP_GROUP_POLICY") {
      Ok(raw) if !raw.trim().is_empty() => LookupGroupPolicy::parse(raw.trim())?,
      Ok(_) | Err(std::env::VarError::NotPresent) => LookupGroupPolicy::FftDominance,
      Err(e) => return Err(format!("AIUR_V7_LOOKUP_GROUP_POLICY: {e}")),
    };
    #[cfg(feature = "cuda")]
    let cuda_inputs = device.is_some().then(|| inputs.clone());
    let config = build_v7_config(parameters);
    let (mut system, key) = System::new(config, inputs);
    for circuit in &mut system.circuits {
      lookup_groups::retune_with_policy(
        circuit,
        blowup,
        ext_degree,
        false,
        parameters.num_queries,
        lookup_group_policy,
      );
    }
    system.vk_digest_64 = compute_vk_digest_v7::<Val, ExtVal5>(
      &system.circuits,
      Blake2bDomain::V7VerifyingKey,
    );
    system.vk_digest.copy_from_slice(&system.vk_digest_64[..32]);
    let effective_max_log_degree = v7_effective_max_log_degree(
      system.config.max_log_degree(),
      system.config.log_blowup(),
      false,
    )?;
    let budget = check_v7_admission(
      &system.circuits,
      &system.preprocessed_indices,
      effective_max_log_degree,
      system.config.log_blowup(),
      false,
      system.config.stage_1_pinning(),
    )?;
    let System {
      config,
      circuits,
      preprocessed_commit,
      preprocessed_indices,
      vk_digest,
      vk_digest_64,
    } = system;
    let system = System {
      config: config.with_batch_row_budget(budget),
      circuits,
      preprocessed_commit,
      preprocessed_indices,
      vk_digest,
      vk_digest_64,
    };
    #[cfg(feature = "cuda")]
    let cuda = match (device, cuda_inputs) {
      (Some(dev), Some(c_inputs)) => {
        let cuda_config = build_v7_cuda_config(parameters, dev);
        let (mut cuda_system, cuda_key) = System::new(cuda_config, c_inputs);
        for circuit in &mut cuda_system.circuits {
          lookup_groups::retune_with_policy(
            circuit,
            blowup,
            ext_degree,
            false,
            parameters.num_queries,
            lookup_group_policy,
          );
        }
        cuda_system.vk_digest_64 = compute_vk_digest_v7::<Val, ExtVal5>(
          &cuda_system.circuits,
          Blake2bDomain::V7VerifyingKey,
        );
        cuda_system.vk_digest.copy_from_slice(&cuda_system.vk_digest_64[..32]);
        if cuda_system.vk_digest_64 != system.vk_digest_64
          || cuda_system.preprocessed_indices != system.preprocessed_indices
        {
          return Err(
            "v7 CUDA system vk_digest_64 or preprocessed_indices mismatch vs CPU"
              .into(),
          );
        }
        let System {
          config: cuda_cfg,
          circuits: cuda_circuits,
          preprocessed_commit: cuda_prep_commit,
          preprocessed_indices: cuda_prep_indices,
          vk_digest: cuda_vk_digest,
          vk_digest_64: cuda_vk_digest_64,
        } = cuda_system;
        let cuda_system = System {
          config: cuda_cfg.with_batch_row_budget(budget),
          circuits: cuda_circuits,
          preprocessed_commit: cuda_prep_commit,
          preprocessed_indices: cuda_prep_indices,
          vk_digest: cuda_vk_digest,
          vk_digest_64: cuda_vk_digest_64,
        };
        Some((cuda_system, cuda_key))
      },
      _ => None,
    };

    let lookup_plans = system
      .circuits
      .iter()
      .map(|circuit| witness::LookupPlan::compile(&circuit.graph))
      .collect::<Result<_, _>>()?;
    let member_lookup_plans =
      witness::compile_member_lookup_plans(&placements, &system.circuits)?;
    let mut circuit_chips = vec![vec![]; function_circuits];
    let mut circuit_lanes = vec![1usize; function_circuits];
    for (chip, placement) in placements.iter().enumerate() {
      circuit_chips[placement.circuit].push(chip);
      circuit_lanes[placement.circuit] = placement.lanes;
    }
    let mut members = vec![vec![]; function_circuits];
    for (function, &chip) in plan.members.iter().enumerate() {
      members[placements[chip].circuit].push(function);
    }

    #[cfg(feature = "cuda")]
    let device_plans = if let Some(dev) = device {
      let shim = build_v7_gpu_shim_backend(
        &plan,
        &system.circuits,
        &names,
        &circuit_lanes,
        &members,
        &placements,
        segmented,
        dev,
      );
      gpu::DevicePlans::from_env(&shim)?
    } else {
      None
    };

    Ok(Self {
      plan,
      system,
      #[cfg(feature = "cuda")]
      cuda,
      #[cfg(feature = "cuda")]
      device_plans,
      admission: std::sync::OnceLock::new(),
      key,
      names,
      tables,
      rom,
      lookup_plans,
      member_lookup_plans,
      circuit_chips,
      circuit_lanes,
      members,
      placements,
      parameters,
      segmented_memory: segmented,
      device,
    })
  }

  /// Total VRAM in bytes on CUDA `device`, or `None` on CPU-only builds or if
  /// the device query fails.
  pub fn device_total_vram_bytes(device: i32) -> Option<u64> {
    #[cfg(feature = "cuda")]
    {
      gpu::device_total_bytes(device)
    }
    #[cfg(not(feature = "cuda"))]
    {
      let _ = device;
      None
    }
  }

  #[cfg(feature = "cuda")]
  fn gpu_shim_backend(&self, dev: i32) -> Backend<'_, 'a, B> {
    build_v7_gpu_shim_backend(
      &self.plan,
      &self.system.circuits,
      &self.names,
      &self.circuit_lanes,
      &self.members,
      &self.placements,
      self.segmented_memory,
      dev,
    )
  }

  pub fn admission(&self) -> &batch::SystemAdmission {
    self
      .admission
      .get_or_init(|| batch::analyze_system_admission(&self.system.circuits))
  }

  fn fixed_circuit(&self, ci: usize) -> bool {
    (self.members.len()..self.members.len() + self.tables.len()).contains(&ci)
  }

  fn min_active_height(&self) -> usize {
    if self.parameters.log_final_poly_len > 0 {
      1usize << (self.parameters.log_final_poly_len + 1)
    } else {
      1
    }
  }

  /// Whether this backend uses segmented `<ROM:w>` circuits (`MEMSEG = 16`),
  /// permitting multi-shard streamed batch proving.
  pub const fn is_segmented(&self) -> bool {
    self.segmented_memory
  }

  /// Configure optional disk-backed LDE spilling on the CUDA Protocol `v7`
  /// PCS (no-op on CPU builds or CPU-placed backends).
  pub fn set_spill_dir(&mut self, dir: Option<std::path::PathBuf>) {
    #[cfg(feature = "cuda")]
    if let Some((cuda_system, _)) = &mut self.cuda {
      cuda_system.config.set_spill_dir(dir);
    }
    #[cfg(not(feature = "cuda"))]
    let _ = dir;
  }

  /// Trim retained idle CUDA device memory pools when switching arenas on GPU.
  pub fn release_device_memory(&self) {
    #[cfg(feature = "cuda")]
    if self.cuda.is_some() {
      multi_stark::cuda::release_device_memory();
    }
  }

  /// Human-readable circuit names aligned with `self.system().circuits`.
  pub fn circuit_names(&self) -> &[String] {
    &self.names
  }

  fn witness_view(&self) -> witness::WitnessView<'_, '_, B> {
    witness::WitnessView {
      plan: &self.plan,
      circuits: &self.system.circuits,
      tables: &self.tables,
      rom: &self.rom,
      lookup_plans: &self.lookup_plans,
      member_lookup_plans: &self.member_lookup_plans,
      circuit_chips: &self.circuit_chips,
      circuit_lanes: &self.circuit_lanes,
      members: &self.members,
      placements: &self.placements,
    }
  }

  pub const fn parameters(&self) -> V7Parameters {
    self.parameters
  }

  pub const fn device(&self) -> Option<i32> {
    self.device
  }

  pub const fn system(&self) -> &System<GoldilocksBlake2b512V7Config> {
    &self.system
  }

  /// Circuit shapes in canonical backend order.
  pub fn statistics(&self) -> Vec<CircuitStatistics> {
    self
      .system
      .circuits
      .iter()
      .zip(&self.names)
      .map(|(c, name)| CircuitStatistics {
        name: name.clone(),
        stage1_width: c.main_width,
        stage2_width: c.stage_2_width,
        preprocessed_width: c.preprocessed_width,
        preprocessed_height: c.preprocessed_height,
        lookups: c.num_lookups,
        lookup_group_size: c.lookup_group_size,
        quotient_degree: c.quotient_degree(),
      })
      .collect()
  }

  /// Raw unpadded heights and memoization counts in canonical circuit order
  /// for Protocol `v7` (`extension_degree = 5`).
  pub fn execution_statistics(
    &self,
    record: &Execution<B>,
  ) -> Result<ExecutionStatistics, String> {
    let rows = self.record_rows(record)?;
    let mut hits = Vec::with_capacity(self.system.circuits.len());
    for members in &self.members {
      hits.push(
        members
          .iter()
          .map(|&f| {
            let table = &record.queries.tables[f];
            (0..table.len())
              .map(|r| table.count(r).saturating_sub(1))
              .sum::<u64>()
          })
          .sum(),
      );
    }
    hits.extend(std::iter::repeat_n(0, self.tables.len()));
    for &width in &self.rom.widths {
      let cells = record.memory.width_cells(width);
      hits.push(
        (0..cells.len())
          .map(|address| {
            cells.multiplicity(address).expect("ROM row").saturating_sub(1)
          })
          .sum(),
      );
    }
    Ok(ExecutionStatistics {
      log_blowup: self.parameters.log_blowup,
      extension_degree: EXTENSION_DEGREE_V7,
      circuits: self
        .statistics()
        .into_iter()
        .zip(rows)
        .zip(hits)
        .map(|((shape, rows), cache_hits)| {
          CircuitMeasurements { shape, rows, cache_hits }
        })
        .collect(),
    })
  }

  /// 64-byte (`BLAKE2b-512`) verifying-key digest bound in every Protocol `v7`
  /// transcript.
  pub const fn vk_digest_64(&self) -> [u8; 64] {
    self.system.vk_digest_64
  }

  /// Configured Protocol `v7` batch row budget enforced by the verifier.
  pub fn row_budget(&self) -> Option<BatchRowBudget> {
    self.system.config.batch_row_budget()
  }

  /// Effective Protocol `v7` QROM-Q1 `max_log_degree` cap (`<= 25` inner,
  /// `<= 23` EP1).
  pub fn max_log_degree(&self) -> usize {
    v7_effective_max_log_degree(
      self.system.config.max_log_degree(),
      self.system.config.log_blowup(),
      false,
    )
    .unwrap_or(0)
  }

  fn check_shape(&self, active: &[bool], degrees: &[u8]) -> Result<(), String> {
    check_shape_for_with_weights(
      &self.system.circuits,
      Some(&self.admission().row_weights),
      self.max_log_degree(),
      self.system.config.min_log_degree(),
      active,
      degrees,
    )
  }

  pub fn claim(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
  ) -> Result<Vec<Val>, String> {
    build_claim(&self.plan, entry, args, output)
  }

  fn precheck_record_shape(
    &self,
    record: &Execution<B>,
    min_active_height: usize,
  ) -> Result<(), String> {
    let rows = self.record_rows(record)?;
    let mut active = Vec::with_capacity(rows.len());
    let mut degrees = Vec::new();
    for (ci, &r) in rows.iter().enumerate() {
      if self.fixed_circuit(ci) {
        active.push(r != 0);
        if r != 0 {
          degrees.push(
            u8::try_from(r.ilog2())
              .map_err(|e| format!("v7 fixed trace height: {e}"))?,
          );
        }
      } else if r == 0 {
        active.push(false);
      } else {
        let h = v7_padded_height(r, min_active_height)?;
        active.push(true);
        degrees.push(
          u8::try_from(h.ilog2())
            .map_err(|e| format!("v7 trace height: {e}"))?,
        );
      }
    }
    self.check_shape(&active, &degrees)
  }

  /// Generate a full witness (main traces + materialized host lookup buffers)
  /// for a single execution record.
  pub fn generate(
    &self,
    record: &Execution<B>,
    entry: &str,
    args: &[B::Element],
  ) -> Result<SystemWitness<Val>, String> {
    let min_height = self.min_active_height();
    self.precheck_record_shape(record, min_height)?;
    let witness = self.witness_view().generate_with_min_active_height::<true>(
      record,
      Some((entry, args)),
      min_height,
    )?;
    let (active, degrees) =
      trace_shape_for(&self.system.circuits, &witness.traces, &[])?;
    self.check_shape(&active, &degrees)?;
    Ok(witness)
  }

  /// Generate only stage-one main traces from `record` without materializing
  /// host `LookupValues` buffers. Pair with [`Self::prove_streaming`] so CUDA
  /// runs `v7_lookup_graph_scan` directly on GPU from retained 1× device traces
  /// and CPU derives lookups lazily per circuit (`stage_2_trace_from_trace`).
  pub fn generate_stage_1(
    &self,
    record: &Execution<B>,
    entry: &str,
    args: &[B::Element],
  ) -> Result<Vec<RowMajorMatrix<Val>>, String> {
    let min_height = self.min_active_height();
    self.precheck_record_shape(record, min_height)?;
    let witness = self.witness_view().generate_with_min_active_height::<false>(
      record,
      Some((entry, args)),
      min_height,
    )?;
    let (active, degrees) =
      trace_shape_for(&self.system.circuits, &witness.traces, &[])?;
    self.check_shape(&active, &degrees)?;
    Ok(witness.traces)
  }

  /// Prove a single-shard Protocol `v7` execution with Stage-1 pinning.
  pub fn prove(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    witness: SystemWitness<Val>,
  ) -> Result<V7BatchProof, String> {
    let claim = self.claim(entry, args, output)?;
    let (active, degrees) =
      trace_shape_for(&self.system.circuits, &witness.traces, &[])?;
    self.check_shape(&active, &degrees)?;
    if witness.lookups.len() != self.system.circuits.len() {
      return Err("wrong lookup witness count".into());
    }
    #[cfg(feature = "cuda")]
    if let Some((cuda_system, cuda_key)) = &self.cuda {
      let stage1 = cuda_system.prove_stage_1(witness);
      let cuda_proof = cuda_system
        .prove_one_shard(cuda_key, &[claim.as_slice()], stage1)
        .map_err(|err| format!("v7 CUDA prove failed: {err:?}"))?;
      return Ok(multi_stark::cuda::v7_pcs::cuda_v7_batch_proof_into_cpu(
        cuda_proof,
      ));
    }
    let stage1 = self.system.prove_stage_1(witness);
    self
      .system
      .prove_one_shard(&self.key, &[claim.as_slice()], stage1)
      .map_err(|err| format!("v7 prove failed: {err:?}"))
  }

  /// Prove a single-shard Protocol `v7` execution directly from stage-one main
  /// traces (`generate_stage_1`), avoiding upfront host lookup buffer
  /// allocation and enabling GPU-resident `v7_lookup_graph_scan` on CUDA.
  /// Produces proofs 100% bit-identical to [`Self::prove`].
  pub fn prove_streaming(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    traces: Vec<RowMajorMatrix<Val>>,
  ) -> Result<V7BatchProof, String> {
    if self.segmented_memory && !self.rom.widths.is_empty() {
      return Err(
        "segmented v7 backend with ROM requires prove_incremental_fed or prove_streamed_scheduled"
          .into(),
      );
    }
    let claim = self.claim(entry, args, output)?;
    let (active, degrees) =
      trace_shape_for(&self.system.circuits, &traces, &[])?;
    self.check_shape(&active, &degrees)?;
    #[cfg(feature = "cuda")]
    if let Some((cuda_system, cuda_key)) = &self.cuda {
      let stage1 = cuda_system.prove_stage_1_streaming(traces);
      let cuda_proof = cuda_system
        .prove_one_shard(cuda_key, &[claim.as_slice()], stage1)
        .map_err(|err| format!("v7 CUDA streaming prove failed: {err:?}"))?;
      return Ok(multi_stark::cuda::v7_pcs::cuda_v7_batch_proof_into_cpu(
        cuda_proof,
      ));
    }
    let stage1 = self.system.prove_stage_1_streaming(traces);
    self
      .system
      .prove_one_shard(&self.key, &[claim.as_slice()], stage1)
      .map_err(|err| format!("v7 streaming prove failed: {err:?}"))
  }

  /// Active row counts per circuit for `record` (in `self.system().circuits`
  /// order), after validating record shape.
  pub fn record_rows(
    &self,
    record: &Execution<B>,
  ) -> Result<Vec<usize>, String> {
    self.plan.validate_record_shape(record)?;
    self.validated_record_rows(record)
  }

  fn validated_record_rows(
    &self,
    record: &Execution<B>,
  ) -> Result<Vec<usize>, String> {
    let mut rows = self
      .members
      .iter()
      .enumerate()
      .map(|(ci, members)| {
        let logical = members.iter().try_fold(0usize, |n, &f| {
          n.checked_add(record.queries.tables[f].len())
            .ok_or_else(|| "v7 circuit row count overflow".to_owned())
        })?;
        Ok(logical.div_ceil(self.circuit_lanes[ci]))
      })
      .collect::<Result<Vec<_>, String>>()?;
    rows.extend(
      self
        .system
        .circuits
        .iter()
        .skip(rows.len())
        .take(self.tables.len())
        .map(|c| c.preprocessed_height),
    );
    rows.extend(self.rom.widths.iter().map(|&width| {
      self
        .rom
        .row_count_for_entries(width, record.memory.width_cells(width).len())
    }));
    Ok(rows)
  }

  /// Segmented ROM boundary intervals `(width, 0, entries)` for `record`.
  /// Empty on non-segmented backends or programs without ROM accesses.
  pub fn memory_intervals(
    &self,
    record: &Execution<B>,
  ) -> Result<Vec<(u64, u64, u64)>, String> {
    if !self.segmented_memory {
      return Ok(Vec::new());
    }
    let mut intervals = Vec::new();
    for &width in &self.rom.widths {
      let len = record.memory.width_cells(width).len();
      if len > 0 {
        let end = u64::try_from(len)
          .map_err(|_| "v7 ROM boundary overflow".to_owned())?;
        if end >= Val::ORDER_U64 {
          return Err("v7 ROM boundary exceeds Goldilocks order".into());
        }
        intervals.push((width as u64, 0u64, end));
      }
    }
    Ok(intervals)
  }

  /// Partition `record` into uniform trace shards of at most `max_rows` rows
  /// per dynamic/ROM circuit (fixed tables remain active in every shard, with
  /// counts carried on shard `0` only). Enforces Protocol `v7` shard caps,
  /// sharp `max_log_degree`, and CertiFRI's linear tensor-PCS cap on every
  /// planned shard.
  pub fn uniform_layout(
    &self,
    record: &Execution<B>,
    max_rows: usize,
  ) -> Result<streaming::BatchLayout, String> {
    if max_rows == 0 || !max_rows.is_power_of_two() {
      return Err("v7 shard max_rows must be a positive power of two".into());
    }
    let max_h = 1usize
      .checked_shl(u32::try_from(self.max_log_degree()).unwrap_or(u32::MAX))
      .unwrap_or(usize::MAX);
    let min_h = self.min_active_height();
    let eff_max = max_rows.min(max_h).max(min_h);
    let rows = self.record_rows(record)?;
    let count = rows
      .iter()
      .enumerate()
      .filter(|&(ci, _)| !self.fixed_circuit(ci))
      .map(|(_, &n)| n.div_ceil(eff_max))
      .max()
      .unwrap_or(1)
      .max(1);
    if count > MAX_V7_BATCH_SHARDS {
      return Err(format!(
        "v7 uniform_layout requires {count} shards (max {MAX_V7_BATCH_SHARDS})"
      ));
    }
    if count > 1 && self.admission().has_unsegmented_rom {
      return Err(
        "unsegmented ROM v7 backend cannot split into multiple shards; construct with V7Backend::for_batch_on_device"
          .into(),
      );
    }
    let mut shards = Vec::with_capacity(count);
    for i in 0..count {
      let first =
        i.checked_mul(eff_max).ok_or("v7 shard row offset overflow")?;
      let mut circuits = Vec::with_capacity(rows.len());
      for (ci, &n) in rows.iter().enumerate() {
        if self.fixed_circuit(ci) {
          circuits.push(streaming::CircuitSlice {
            first: 0,
            rows: n,
            height: n,
          });
        } else {
          let start = first.min(n);
          let take = n.saturating_sub(first).min(eff_max);
          let height = v7_padded_height(take, min_h)?;
          circuits.push(streaming::CircuitSlice {
            first: start,
            rows: take,
            height,
          });
        }
      }
      shards.push(streaming::ShardLayout { circuits, fixed_counts: i == 0 });
    }
    let memory_intervals = self.memory_intervals(record)?;
    let layout =
      streaming::BatchLayout { version: 1, shards, memory_intervals };
    self.validate_v7_layout(&rows, &layout)?;
    Ok(layout)
  }

  /// Build a committed-cell-bounded multi-shard [`streaming::BatchLayout`] for
  /// `record` capping every shard to at most `max_shard_cells` committed base
  /// cells (`main_width + stage_2_width + 5 * quotient_degree` over padded
  /// heights) and at most `max_rows` rows per circuit.
  ///
  /// Heterogeneous traces (such as a `77M`-row narrow `w = 20` circuit
  /// alongside `3M–5M`-row wide `w = 273` circuits in self-recursive
  /// `MultiStark::ix_aggr_v7`) pack wide circuits at smaller heights in early
  /// shards and narrow tall circuits up to `max_rows` in later shards, keeping
  /// every shard 100% GPU-resident while minimizing total shard count and wire
  /// proof size.
  pub fn cell_budget_layout(
    &self,
    record: &Execution<B>,
    max_shard_cells: u64,
    max_rows: usize,
  ) -> Result<streaming::BatchLayout, String> {
    if max_shard_cells == 0 {
      return Err(
        "v7 cell_budget_layout requires positive max_shard_cells".into(),
      );
    }
    if max_rows == 0 || !max_rows.is_power_of_two() {
      return Err(
        "v7 cell_budget_layout requires a positive power-of-two max_rows"
          .into(),
      );
    }
    let max_h = 1usize << self.max_log_degree();
    let eff_max = max_rows.min(max_h);
    let min_h = self.min_active_height();
    if eff_max < min_h {
      return Err(format!(
        "v7 max_rows ({eff_max}) is below minimum active height ({min_h})"
      ));
    }
    /// Maximum per-circuit `trace_h * (2 * main_w + stage_2_w)` cell product
    /// allowed in a single shard so `RecomputeLde`'s per-block device workspace
    /// (`quotient_regenerated_block_bytes <= ~47.7 GiB` at 8 B/elem) always
    /// stays on GPU even at 5.8B+ multi-circuit shard budgets. This keeps
    /// `MmcsV7::b2_round2_m1` (`2*main+s2 ~ 2,853`) at full `2^21` rows (`5.98B`
    /// -> `44.5 GiB`, 8-shard quad-joins) while capping `B2M16::compress_ref`
    /// (`2*main+s2 = 16,596`) at `2^18` rows (`4.35B` -> `32.4 GiB`, preventing
    /// its `2^19` `64.8 GiB` block from spilling to CPU).
    const MAX_SINGLE_CIRCUIT_RECOMP_BLOCK_CELLS: u128 = 6_400_000_000;

    let rows = self.record_rows(record)?;
    let widths: Vec<u128> = self
      .system
      .circuits
      .iter()
      .map(|c| {
        (c.main_width
          + c.stage_2_width
          + EXTENSION_DEGREE_V7 * c.quotient_degree()) as u128
      })
      .collect();
    let circuit_max_h: Vec<usize> = self
      .system
      .circuits
      .iter()
      .map(|c| {
        let recomp_w = (2 * c.main_width + c.stage_2_width) as u128;
        if recomp_w == 0 {
          return eff_max;
        }
        let max_rows_for_recomp = usize::try_from(
          (MAX_SINGLE_CIRCUIT_RECOMP_BLOCK_CELLS / recomp_w)
            .min(eff_max as u128),
        )
        .unwrap_or(eff_max);
        if max_rows_for_recomp <= min_h {
          min_h
        } else {
          (1usize << max_rows_for_recomp.ilog2()).max(min_h).min(eff_max)
        }
      })
      .collect();
    let budget = u128::from(max_shard_cells);
    let fixed_cells: u128 = rows
      .iter()
      .enumerate()
      .filter(|&(ci, _)| self.fixed_circuit(ci))
      .map(|(ci, &n)| (n as u128).saturating_mul(widths[ci]))
      .fold(0u128, u128::saturating_add);
    let memory_intervals = self.memory_intervals(record)?;

    // Fast path: entire record fits in one shard within `max_shard_cells` and `eff_max`.
    let has_unsegmented_rom = self.admission().has_unsegmented_rom;
    let mut single_fits = true;
    let mut single_cells = fixed_cells;
    let mut single_slices = Vec::with_capacity(rows.len());
    for (ci, &n) in rows.iter().enumerate() {
      if self.fixed_circuit(ci) {
        single_slices.push(streaming::CircuitSlice {
          first: 0,
          rows: n,
          height: n,
        });
      } else {
        let cap_ci = if has_unsegmented_rom { eff_max } else { circuit_max_h[ci] };
        if n > cap_ci {
          single_fits = false;
          break;
        }
        let h = v7_padded_height(n, min_h)?;
        single_cells =
          single_cells.saturating_add((h as u128).saturating_mul(widths[ci]));
        if single_cells > budget {
          single_fits = false;
          break;
        }
        single_slices.push(streaming::CircuitSlice {
          first: 0,
          rows: n,
          height: h,
        });
      }
    }
    if single_fits {
      let layout = streaming::BatchLayout {
        version: 1,
        shards: vec![streaming::ShardLayout {
          circuits: single_slices,
          fixed_counts: true,
        }],
        memory_intervals,
      };
      self.validate_v7_layout(&rows, &layout)?;
      return Ok(layout);
    }

    if self.admission().has_unsegmented_rom {
      return Err(
        "unsegmented ROM v7 backend cannot split into multiple shards; construct with V7Backend::for_batch_on_device"
          .into(),
      );
    }

    // Production multi-shard packing path (exact port of `streaming.rs`'s
    // `packed_layout` with `EXTENSION_DEGREE_V7 = 5` and `MAX_V7_BATCH_SHARDS`):
    // dyadic tail splitting eliminates power-of-two padding waste and
    // height-grouped / compact best-fit decreasing bin-packing cuts active
    // circuit-shards ~5x and shard counts ~2x compared to uniform slicing.
    // Degenerate tight budgets where `room < min_h * width` (e.g. unit tests
    // passing `max_shard_cells = 1, max_rows = 1`) fall through to the greedy
    // loop below.
    if eff_max > min_h
      && let Some(room) = budget.checked_sub(fixed_cells)
      && let Some(packed) = self.try_v7_packed_layout(
        &rows,
        &memory_intervals,
        room,
        &circuit_max_h,
        min_h,
      )?
    {
      return Ok(packed);
    }

    let num_circuits = rows.len();
    let mut cursor = vec![0usize; num_circuits];
    let mut rem: Vec<usize> = rows
      .iter()
      .enumerate()
      .map(|(ci, &n)| if self.fixed_circuit(ci) { 0 } else { n })
      .collect();
    let avail = budget.saturating_sub(fixed_cells);
    let mut shards = Vec::new();
    while rem.iter().any(|&r| r > 0) {
      if shards.len() >= MAX_V7_BATCH_SHARDS {
        return Err(format!(
          "v7 cell_budget_layout exceeds MAX_V7_BATCH_SHARDS ({MAX_V7_BATCH_SHARDS})"
        ));
      }
      // Step 1: pick the largest uniform power-of-two cap `h_base` where all
      // remaining active circuits fit inside `avail`.
      let mut h_base = eff_max;
      loop {
        let mut cells = 0u128;
        for (ci, &r) in rem.iter().enumerate() {
          if r == 0 {
            continue;
          }
          let h =
            v7_padded_height(r.min(h_base).min(circuit_max_h[ci]), min_h)?;
          cells = cells.saturating_add((h as u128).saturating_mul(widths[ci]));
        }
        if cells <= avail || h_base <= min_h {
          break;
        }
        h_base >>= 1;
      }
      let mut take = vec![0usize; num_circuits];
      let mut height = vec![0usize; num_circuits];
      let mut used = 0u128;
      for (ci, &r) in rem.iter().enumerate() {
        if r == 0 {
          continue;
        }
        let t = r.min(h_base).min(circuit_max_h[ci]);
        let h = v7_padded_height(t, min_h)?;
        take[ci] = t;
        height[ci] = h;
        used = used.saturating_add((h as u128).saturating_mul(widths[ci]));
      }
      // Step 2: greedily upgrade circuits with remaining rows beyond `h_base`
      // (tallest remaining first) while staying strictly within `avail`.
      let mut candidates: Vec<usize> = (0..num_circuits)
        .filter(|&ci| rem[ci] > take[ci] && height[ci] < circuit_max_h[ci])
        .collect();
      candidates.sort_by(|&a, &b| rem[b].cmp(&rem[a]));
      for ci in candidates {
        let cap_ci = circuit_max_h[ci];
        while rem[ci] > take[ci] && height[ci] < cap_ci {
          let next_h = (height[ci] << 1).min(cap_ci);
          let next_t = rem[ci].min(next_h);
          let next_pad = v7_padded_height(next_t, min_h)?;
          let old_c = (height[ci] as u128).saturating_mul(widths[ci]);
          let new_c = (next_pad as u128).saturating_mul(widths[ci]);
          let next_used = used.saturating_sub(old_c).saturating_add(new_c);
          if next_used > avail {
            break;
          }
          take[ci] = next_t;
          height[ci] = next_pad;
          used = next_used;
        }
      }
      let mut circuits = Vec::with_capacity(num_circuits);
      for ci in 0..num_circuits {
        if self.fixed_circuit(ci) {
          circuits.push(streaming::CircuitSlice {
            first: 0,
            rows: rows[ci],
            height: rows[ci],
          });
        } else {
          let first = cursor[ci];
          let t = take[ci];
          let h = height[ci];
          cursor[ci] += t;
          rem[ci] -= t;
          circuits.push(streaming::CircuitSlice {
            first,
            rows: t,
            height: h,
          });
        }
      }
      shards.push(streaming::ShardLayout {
        circuits,
        fixed_counts: shards.is_empty(),
      });
    }
    let layout =
      streaming::BatchLayout { version: 1, shards, memory_intervals };
    self.validate_v7_layout(&rows, &layout)?;
    Ok(layout)
  }

  /// Height-grouped / compact best-fit decreasing bin-packer for Protocol `v7`
  /// (`EXTENSION_DEGREE_V7 = 5`), mirroring `Backend::packed_layout` in
  /// `streaming.rs`. Returns `Ok(None)` when `room` cannot hold a single
  /// minimum-height piece of some active circuit so callers may fall back to
  /// the degenerate greedy splitter.
  fn try_v7_packed_layout(
    &self,
    rows: &[usize],
    intervals: &[(u64, u64, u64)],
    room: u128,
    circuit_max_h: &[usize],
    min_h: usize,
  ) -> Result<Option<streaming::BatchLayout>, String> {
    const DYADIC_MIN_SAVED_CELLS: u128 = 2_000_000;
    const LEAF_ROW_MAX_COLS: usize = 131_072;
    const SHARD_COL_EQUIV: u128 = 16_000;
    const FRI_ROUND_COL_EQUIV: u128 = 2_500;
    const CIRCUIT_OPENING_COL_EQUIV: u128 = 8;
    const WIDE_CIRCUIT_COLS: u128 = 512;
    const WIDE_DYADIC_MIN_SAVED_ROWS: u128 = 131_072;

    let mla = self.parameters.max_log_arity;
    let lfp = self.parameters.log_final_poly_len;
    let fri_grid_opt = mla >= 3 && lfp > 0;

    #[derive(Clone, Copy)]
    enum PackMode {
      HeightGrouped,
      Compact,
    }
    #[derive(Clone, Copy)]
    enum WideSplitPolicy {
      Standard,
      Protected,
      UnsplitTail,
    }
    struct V7Bin {
      layout: streaming::ShardLayout,
      load: u128,
      max_height: usize,
      active_circuits: usize,
      opened_cols: u128,
      height_mask: u64,
      height_cols: [[usize; 3]; 33],
    }

    let widths: Vec<[usize; 3]> = self
      .system
      .circuits
      .iter()
      .map(|c| {
        [
          c.main_width,
          c.stage_2_width,
          EXTENSION_DEGREE_V7 * c.quotient_degree(),
        ]
      })
      .collect();
    let committed_w =
      |ci: usize| (widths[ci][0] + widths[ci][1] + widths[ci][2]) as u128;

    let mut fixed_cols = [[0usize; 3]; 33];
    let mut fixed_max_height = 0usize;
    let mut fixed_height_mask = 0u64;
    for (ci, &n) in rows.iter().enumerate() {
      if self.fixed_circuit(ci) && n > 0 {
        let log = (n.ilog2() as usize).min(32);
        fixed_cols[log][0] += widths[ci][0];
        fixed_cols[log][1] += widths[ci][1];
        fixed_cols[log][2] += widths[ci][2];
        fixed_height_mask |= 1u64 << log;
        fixed_max_height = fixed_max_height.max(n);
      }
    }

    let mut unpadded_cells = 0u128;
    let mut max_base_chunks = 1usize;
    let mut piece_caps = vec![0usize; rows.len()];
    for (ci, &n) in rows.iter().enumerate() {
      if self.fixed_circuit(ci) || n == 0 {
        continue;
      }
      let w = committed_w(ci);
      let cap_ci = circuit_max_h[ci];
      let fit =
        usize::try_from((room / w).min(cap_ci as u128)).unwrap_or(usize::MAX);
      if fit < min_h {
        return Ok(None);
      }
      let piece_rows = (1usize << fit.ilog2()).max(min_h).min(cap_ci);
      let chunks = n.div_ceil(piece_rows);
      if chunks > MAX_V7_BATCH_SHARDS {
        return Err(format!(
          "v7 cell_budget_layout exceeds MAX_V7_BATCH_SHARDS ({MAX_V7_BATCH_SHARDS})"
        ));
      }
      piece_caps[ci] = piece_rows;
      max_base_chunks = max_base_chunks.max(chunks);
      unpadded_cells = unpadded_cells.saturating_add(n as u128 * w);
    }
    let shard_floor = usize::try_from(unpadded_cells.div_ceil(room.max(1)))
      .unwrap_or(MAX_V7_BATCH_SHARDS)
      .max(max_base_chunks)
      .clamp(2, MAX_V7_BATCH_SHARDS);

    let mut thresholds = Vec::with_capacity(3);
    for divisor in [10u128, 16, 25] {
      let min_saved = DYADIC_MIN_SAVED_CELLS.max(room / divisor);
      if !thresholds.contains(&min_saved) {
        thresholds.push(min_saved);
      }
    }

    let snap_to_fri_grid = |h: usize, w: u128, cap_ci: usize| -> usize {
      if !fri_grid_opt || h == 0 || !h.is_power_of_two() {
        return h;
      }
      let log = h.ilog2() as usize;
      if log <= lfp
        || (log < 64 && ((fixed_height_mask >> log) & 1) != 0)
        || (log - lfp).is_multiple_of(mla)
      {
        return h;
      }
      let next_grid_log = lfp + (log - lfp).div_ceil(mla) * mla;
      if next_grid_log >= usize::BITS as usize {
        return h;
      }
      let snap_h = 1usize << next_grid_log;
      if snap_h > cap_ci {
        return h;
      }
      let extra_cells = (snap_h - h) as u128 * w;
      let max_snap_extra = (room / 128).min(8_000_000);
      if extra_cells <= max_snap_extra && (snap_h as u128) * w <= room / 2 {
        snap_h
      } else {
        h
      }
    };

    let num_circuits = rows.len();
    let pack = |pieces: &[(u128, usize, streaming::CircuitSlice)],
                mode: PackMode|
     -> Result<Vec<V7Bin>, String> {
      let mut bins: Vec<V7Bin> = Vec::new();
      for &(cost, ci, slice) in pieces {
        let h = slice.height;
        let log = (h.ilog2() as usize).min(32);
        let log_bit = 1u64 << log;
        let w = widths[ci];
        let eligible = |&(_, bin): &(usize, &V7Bin)| {
          bin.layout.circuits[ci].height == 0 && bin.load + cost <= room
        };
        let best = match mode {
          PackMode::HeightGrouped => bins
            .iter()
            .enumerate()
            .filter(eligible)
            .min_by_key(|&(i, bin)| {
              let cur = bin.height_cols[log];
              let new_max =
                (cur[0] + w[0]).max(cur[1] + w[1]).max(cur[2] + w[2]);
              let exceeds = new_max > LEAF_ROW_MAX_COLS;
              let height_growth = h.saturating_sub(bin.max_height);
              let delta_fri = if fri_grid_opt {
                v7_fri_rounds(bin.height_mask | log_bit, mla, lfp)
                  .saturating_sub(v7_fri_rounds(bin.height_mask, mla, lfp))
              } else {
                0
              };
              let has_log = (bin.height_mask & log_bit) != 0;
              let max_log = bin.max_height.max(1).ilog2() as usize;
              let gap = max_log.abs_diff(log);
              let rem = room - (bin.load + cost);
              (
                exceeds,
                height_growth,
                delta_fri,
                !has_log,
                gap,
                if exceeds { new_max } else { 0 },
                rem,
                i,
              )
            })
            .map(|(i, _)| i),
          PackMode::Compact => bins
            .iter()
            .enumerate()
            .filter(eligible)
            .min_by_key(|&(i, bin)| {
              let cur = bin.height_cols[log];
              let new_max =
                (cur[0] + w[0]).max(cur[1] + w[1]).max(cur[2] + w[2]);
              let exceeds = new_max > LEAF_ROW_MAX_COLS;
              let delta_fri = if fri_grid_opt {
                v7_fri_rounds(bin.height_mask | log_bit, mla, lfp)
                  .saturating_sub(v7_fri_rounds(bin.height_mask, mla, lfp))
              } else {
                0
              };
              let rem = room - (bin.load + cost);
              let has_log = (bin.height_mask & log_bit) != 0;
              let height_growth = h.saturating_sub(bin.max_height);
              let max_log = bin.max_height.max(1).ilog2() as usize;
              let gap = max_log.abs_diff(log);
              (
                exceeds,
                delta_fri,
                rem,
                !has_log,
                height_growth,
                if exceeds { new_max } else { 0 },
                gap,
                i,
              )
            })
            .map(|(i, _)| i),
        };
        let idx = match best {
          Some(i) => i,
          None => {
            if bins.len() >= MAX_V7_BATCH_SHARDS {
              return Err(format!(
                "v7 cell_budget_layout exceeds MAX_V7_BATCH_SHARDS ({MAX_V7_BATCH_SHARDS})"
              ));
            }
            let is_first = bins.is_empty();
            bins.push(V7Bin {
              layout: streaming::ShardLayout {
                circuits: vec![streaming::CircuitSlice::default(); num_circuits],
                fixed_counts: is_first,
              },
              load: 0,
              max_height: fixed_max_height,
              active_circuits: 0,
              opened_cols: 0,
              height_mask: fixed_height_mask,
              height_cols: fixed_cols,
            });
            bins.len() - 1
          },
        };
        let bin = &mut bins[idx];
        bin.layout.circuits[ci] = slice;
        bin.load += cost;
        bin.max_height = bin.max_height.max(h);
        bin.active_circuits += 1;
        bin.opened_cols += (w[0] + w[1] + w[2]) as u128;
        bin.height_mask |= log_bit;
        bin.height_cols[log][0] += w[0];
        bin.height_cols[log][1] += w[1];
        bin.height_cols[log][2] += w[2];
      }
      Ok(bins)
    };

    let score = |bins: &[V7Bin]| -> (u128, usize, usize, usize, u128, u128) {
      let exceeds_trees: usize = bins
        .iter()
        .map(|b| {
          b.height_cols
            .iter()
            .filter(|c| {
              c[0] > LEAF_ROW_MAX_COLS
                || c[1] > LEAF_ROW_MAX_COLS
                || c[2] > LEAF_ROW_MAX_COLS
            })
            .count()
        })
        .sum();
      let weighted_walks: usize = bins
        .iter()
        .map(|b| {
          b.active_circuits.saturating_mul(b.height_mask.count_ones() as usize)
        })
        .sum();
      let active_openings: u128 =
        bins.iter().map(|b| b.active_circuits as u128).sum();
      let opened_cols: u128 = bins.iter().map(|b| b.opened_cols).sum();
      let sum_max_heights: u128 =
        bins.iter().map(|b| b.max_height as u128).sum();
      let max_load: u128 = bins.iter().map(|b| b.load).max().unwrap_or(0);
      let shards = bins.len();
      let total_fri_rounds: u128 = if fri_grid_opt {
        bins
          .iter()
          .map(|b| v7_fri_rounds(b.height_mask, mla, lfp) as u128)
          .sum()
      } else {
        0
      };
      let effective_cost = (shards as u128)
        .saturating_mul(SHARD_COL_EQUIV)
        .saturating_add(total_fri_rounds.saturating_mul(FRI_ROUND_COL_EQUIV))
        .saturating_add(opened_cols)
        .saturating_add(
          active_openings.saturating_mul(CIRCUIT_OPENING_COL_EQUIV),
        );
      (
        effective_cost,
        exceeds_trees,
        shards,
        weighted_walks,
        sum_max_heights,
        max_load,
      )
    };

    let has_wide = rows.iter().enumerate().any(|(ci, &n)| {
      !self.fixed_circuit(ci) && n > 0 && committed_w(ci) >= WIDE_CIRCUIT_COLS
    });
    let wide_policies: &[WideSplitPolicy] = if has_wide {
      &[
        WideSplitPolicy::Standard,
        WideSplitPolicy::Protected,
        WideSplitPolicy::UnsplitTail,
      ]
    } else {
      &[WideSplitPolicy::Standard]
    };

    let mut chosen: Option<Vec<V7Bin>> = None;
    let mut seen_pieces: Vec<Vec<(u128, usize, streaming::CircuitSlice)>> =
      Vec::new();
    for &wide_policy in wide_policies {
      for &min_saved_cells in &thresholds {
        let mut pieces = Vec::new();
        for (ci, &n) in rows.iter().enumerate() {
          if self.fixed_circuit(ci) || n == 0 {
            continue;
          }
          let w = committed_w(ci);
          let piece_rows = piece_caps[ci];
          let full_chunks = n / piece_rows;
          let mut first = 0usize;
          for _ in 0..full_chunks {
            let slice = streaming::CircuitSlice {
              first,
              rows: piece_rows,
              height: piece_rows,
            };
            pieces.push((piece_rows as u128 * w, ci, slice));
            first += piece_rows;
          }
          let rem = n - first;
          if rem > 0 {
            let max_parts = shard_floor.saturating_sub(full_chunks).max(1);
            let is_wide = w >= WIDE_CIRCUIT_COLS;
            let (c_parts, c_min_saved) = match wide_policy {
              WideSplitPolicy::Protected if is_wide => (
                max_parts,
                min_saved_cells
                  .max(w.saturating_mul(WIDE_DYADIC_MIN_SAVED_ROWS)),
              ),
              WideSplitPolicy::UnsplitTail if is_wide => (1, min_saved_cells),
              _ => (max_parts, min_saved_cells),
            };
            for part in streaming::dyadic_split_with_min_cells(
              rem,
              w,
              c_parts,
              c_min_saved,
            )? {
              let h =
                snap_to_fri_grid(v7_padded_height(part, min_h)?, w, piece_rows);
              let slice =
                streaming::CircuitSlice { first, rows: part, height: h };
              pieces.push((h as u128 * w, ci, slice));
              first += part;
            }
          }
        }
        if seen_pieces.iter().any(|prev| prev == &pieces) {
          continue;
        }
        seen_pieces.push(pieces.clone());

        let mut by_cost = pieces.clone();
        by_cost.sort_by_key(|&(cost, ci, slice)| {
          (
            std::cmp::Reverse(cost),
            std::cmp::Reverse(slice.height),
            ci,
            slice.first,
          )
        });
        let mut by_height = pieces;
        by_height.sort_by_key(|&(cost, ci, slice)| {
          (
            std::cmp::Reverse(slice.height),
            std::cmp::Reverse(cost),
            ci,
            slice.first,
          )
        });
        for candidate in [
          pack(&by_height, PackMode::HeightGrouped),
          pack(&by_cost, PackMode::HeightGrouped),
          pack(&by_cost, PackMode::Compact),
        ] {
          if let Ok(bins) = candidate
            && chosen
              .as_ref()
              .is_none_or(|best| score(&bins) < score(best))
          {
            chosen = Some(bins);
          }
        }
      }
    }
    let Some(chosen) = chosen else {
      return Ok(None);
    };
    let mut shards: Vec<streaming::ShardLayout> =
      chosen.into_iter().map(|b| b.layout).collect();
    if shards.is_empty() {
      shards.push(streaming::ShardLayout {
        circuits: vec![streaming::CircuitSlice::default(); num_circuits],
        fixed_counts: true,
      });
    } else if shards.len() > 1 {
      // Schedule shards containing mega-constraint graphs (`nodes >= 8000`
      // with substantial quotient work) last in Round 2 so background `ptxas`
      // JIT compilation completes before they reach quotient evaluation on
      // cold first-leaf runs, while keeping `shards[0]` largest-first for
      // Stage-1 retention.
      let has_mega_graph = |shard: &streaming::ShardLayout| -> bool {
        shard.circuits.iter().enumerate().any(|(ci, sl)| {
          if sl.height == 0 {
            return false;
          }
          let c = &self.system.circuits[ci];
          c.graph.nodes.len() >= 8_000
            && sl.height.saturating_mul(c.quotient_degree()) >= 524_288
        })
      };
      let stage1_cells = |shard: &streaming::ShardLayout| -> u128 {
        shard
          .circuits
          .iter()
          .enumerate()
          .map(|(ci, sl)| {
            (sl.height as u128)
              .saturating_mul(self.system.circuits[ci].main_width as u128)
          })
          .sum()
      };
      shards.sort_by_key(|s| {
        (has_mega_graph(s), std::cmp::Reverse(stage1_cells(s)))
      });
      for (idx, shard) in shards.iter_mut().enumerate() {
        shard.fixed_counts = idx == 0;
      }
    }
    for shard in &mut shards {
      for (ci, &n) in rows.iter().enumerate() {
        if self.fixed_circuit(ci) {
          shard.circuits[ci] =
            streaming::CircuitSlice { first: 0, rows: n, height: n };
        }
      }
    }
    let layout = streaming::BatchLayout {
      version: 1,
      shards,
      memory_intervals: intervals.to_vec(),
    };
    if self.validate_v7_layout(rows, &layout).is_ok() {
      Ok(Some(layout))
    } else {
      Ok(None)
    }
  }

  fn validate_v7_layout(
    &self,
    rows: &[usize],
    layout: &streaming::BatchLayout,
  ) -> Result<(), String> {
    if layout.shards.is_empty() || layout.shards.len() > MAX_V7_BATCH_SHARDS {
      return Err("invalid v7 layout shard count".into());
    }
    if layout.shards.len() > 1 && self.admission().has_unsegmented_rom {
      return Err(
        "unsegmented ROM circuit requires a single-shard v7 layout".into(),
      );
    }
    let num_circuits = self.system.circuits.len();
    if rows.len() != num_circuits {
      return Err("v7 layout circuit row count mismatch".into());
    }
    let min_h = self.min_active_height();
    let max_log = self.max_log_degree();
    let log_blowup = self.system.config.log_blowup();
    let linear_cap = v7_linear_tensor_cap(log_blowup)
      .ok_or_else(|| format!("unsupported Protocol v7 log_blowup {log_blowup}"))?;
    let mut coverage: Vec<Vec<(usize, usize)>> = vec![Vec::new(); num_circuits];
    for (si, shard) in layout.shards.iter().enumerate() {
      if shard.circuits.len() != num_circuits {
        return Err(format!("v7 layout shard {si} circuit count mismatch"));
      }
      if shard.fixed_counts != (si == 0) {
        return Err(format!(
          "v7 layout shard {si} must set fixed_counts only on shard 0"
        ));
      }
      let mut active = Vec::with_capacity(num_circuits);
      let mut degrees = Vec::new();
      for (ci, (slice, circuit)) in
        shard.circuits.iter().zip(&self.system.circuits).enumerate()
      {
        if self.fixed_circuit(ci) {
          if slice.first != 0
            || slice.rows != circuit.preprocessed_height
            || slice.height != circuit.preprocessed_height
          {
            return Err(format!(
              "v7 layout shard {si} fixed table {ci} height mismatch"
            ));
          }
        } else {
          let end = slice
            .first
            .checked_add(slice.rows)
            .ok_or("v7 layout coverage overflow")?;
          if end > rows[ci]
            || slice.rows > slice.height
            || (slice.height != 0 && !slice.height.is_power_of_two())
            || (slice.height != 0 && slice.height < min_h)
          {
            return Err(format!(
              "v7 layout shard {si} circuit {ci} invalid slice height"
            ));
          }
          if slice.rows > 0 {
            coverage[ci].push((slice.first, end));
          }
        }
        active.push(slice.height != 0);
        if slice.height != 0 {
          let log = u8::try_from(slice.height.ilog2())
            .map_err(|_| "v7 layout log degree overflow".to_owned())?;
          if usize::from(log) > max_log {
            return Err(format!(
              "v7 layout shard {si} circuit {ci} log degree {log} exceeds max_log_degree {max_log}"
            ));
          }
          degrees.push(log);
        }
      }
      self.check_shape(&active, &degrees)?;
      check_v7_shard_linear_tensor_cap(
        &self.system,
        &active,
        &degrees,
        log_blowup,
        linear_cap,
      )
      .map_err(|e| format!("v7 layout shard {si}: {e}"))?;
    }
    for (ci, ranges) in coverage.iter_mut().enumerate() {
      if self.fixed_circuit(ci) {
        continue;
      }
      ranges.sort_unstable();
      let mut next = 0usize;
      for &(start, end) in ranges.iter() {
        if start != next {
          return Err(format!(
            "v7 layout circuit {ci} overlapping or non-contiguous slice"
          ));
        }
        next = end;
      }
      if next != rows[ci] {
        return Err(format!(
          "v7 layout circuit {ci} covered {next} of {} rows",
          rows[ci]
        ));
      }
    }
    Ok(())
  }

  fn check_prepared_shape(
    &self,
    witness: &PreparedWitness<Val>,
  ) -> Result<(), String> {
    if witness.traces.len() != self.system.circuits.len()
      || witness.lookups.len() != witness.traces.len()
    {
      return Err("wrong v7 circuit count".into());
    }
    let mut active = Vec::with_capacity(witness.traces.len());
    let mut degrees = Vec::new();
    for (trace, circuit) in witness.traces.iter().zip(&self.system.circuits) {
      if trace.width() != circuit.main_width || trace.width() == 0 {
        return Err("invalid v7 main trace width".into());
      }
      if let TraceSource::Host(matrix) = trace
        && !matrix.values.len().is_multiple_of(matrix.width)
      {
        return Err("partial v7 main trace row".into());
      }
      let height = trace.height();
      if height != 0 && !height.is_power_of_two() {
        return Err("invalid v7 main trace shape".into());
      }
      active.push(height != 0);
      if height != 0 {
        degrees.push(
          u8::try_from(height.ilog2())
            .map_err(|e| format!("v7 trace height: {e}"))?,
        );
      }
    }
    self.check_shape(&active, &degrees)
  }

  fn validate_stream_intervals(
    &self,
    mut intervals: Vec<(u64, u64, u64)>,
  ) -> Result<Vec<(u64, u64, u64)>, String> {
    intervals.sort_unstable();
    let mut previous = None;
    for &(width, start, end) in &intervals {
      if start >= end
        || end >= Val::ORDER_U64
        || previous.is_some_and(|(w, e)| w == width && start < e)
        || usize::try_from(width)
          .ok()
          .is_none_or(|w| self.rom.widths.binary_search(&w).is_err())
      {
        return Err("invalid v7 streamed memory intervals".into());
      }
      previous = Some((width, end));
    }
    Ok(intervals)
  }

  /// Streamed multi-shard Protocol `v7` proving driven by a fallible
  /// `supply(shard)` callback, supporting `StreamPlan` (`Retention::Retain` /
  /// `Retention::Regenerate`) on both CPU and Blackwell CUDA.
  pub fn prove_streamed(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    plan: StreamPlan,
    mut supply: impl FnMut(usize) -> Result<PreparedWitness<Val>, String>,
  ) -> Result<V7BatchProof, String> {
    let (proof, _, _) = self.prove_streamed_inner(
      entry,
      args,
      output,
      plan.shards,
      plan.memory_intervals,
      V7Retention::from(plan.retention),
      true,
      None,
      |shard| supply(shard),
      &|_| {},
    )?;
    Ok(proof)
  }

  /// Streamed multi-shard Protocol `v7` proving with optional [`ShardFeed`]
  /// producer-thread pipelining (`sync_channel(0)` — at most one finished
  /// shard witness ahead of the GPU/CPU prover). Produces proofs 100%
  /// bit-identical across `Retain`, `Drop`, `DropAll`, serial, pipelined, CPU,
  /// and CUDA.
  pub fn prove_streamed_scheduled(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    plan: StreamPlan,
    feed: Option<&ShardFeed>,
    supply: impl Fn(usize, usize) -> Result<PreparedWitness<Val>, String> + Sync,
  ) -> Result<V7Streamed, String>
  where
    Self: Sync,
  {
    self.prove_streamed_scheduled_with_retention(
      entry,
      args,
      output,
      plan.shards,
      plan.memory_intervals,
      V7Retention::from(plan.retention),
      true,
      feed,
      supply,
    )
  }

  /// Like [`Self::prove_streamed_scheduled`], exposing explicit [`V7Retention`]
  /// (`Retain` / `Drop` / `DropAll`) and inline self-verification control.
  #[allow(clippy::too_many_arguments)]
  pub fn prove_streamed_scheduled_with_retention(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    shards: usize,
    memory_intervals: Vec<(u64, u64, u64)>,
    retention: V7Retention,
    verify: bool,
    feed: Option<&ShardFeed>,
    supply: impl Fn(usize, usize) -> Result<PreparedWitness<Val>, String> + Sync,
  ) -> Result<V7Streamed, String>
  where
    Self: Sync,
  {
    self.prove_streamed_scheduled_with_cache(
      entry,
      args,
      output,
      shards,
      memory_intervals,
      retention,
      verify,
      None,
      feed,
      supply,
      &|_| {},
    )
  }

  #[allow(clippy::too_many_arguments)]
  fn prove_streamed_scheduled_with_cache(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    shards: usize,
    memory_intervals: Vec<(u64, u64, u64)>,
    retention: V7Retention,
    verify: bool,
    host_cache: Option<&V7HostTraceCache>,
    feed: Option<&ShardFeed>,
    supply: impl Fn(usize, usize) -> Result<PreparedWitness<Val>, String> + Sync,
    on_event: &(impl Fn(V7ProverEvent) + Sync),
  ) -> Result<V7Streamed, String>
  where
    Self: Sync,
  {
    if !(1..=MAX_V7_BATCH_SHARDS).contains(&shards) {
      return Err("invalid v7 streamed shard count".into());
    }
    let retained_flags = v7_resolve_retained(shards, retention);
    let order = v7_supply_order(shards, &retained_flags);
    let Some(feed) = feed.filter(|_| order.len() >= 2) else {
      let mut stall = Duration::ZERO;
      let mut order_iter = order.into_iter();
      let (proof, pinning_seconds, phases) = self.prove_streamed_inner(
        entry,
        args,
        output,
        shards,
        memory_intervals,
        retention,
        verify,
        host_cache,
        |shard| {
          let start = Instant::now();
          let (round, expected) = order_iter
            .next()
            .ok_or("v7 streamed prover took an unplanned supply")?;
          if expected != shard {
            return Err(format!(
              "v7 streamed prover took shard {shard}, not {expected}"
            ));
          }
          let witness = supply(round, shard);
          stall += start.elapsed();
          witness
        },
        on_event,
      )?;
      return Ok(V7Streamed {
        proof,
        stall,
        pipelined: false,
        pinning_seconds,
        phases,
      });
    };

    let mut stall = Duration::ZERO;
    let (sender, receiver) = std::sync::mpsc::sync_channel(0);
    let supply = &supply;
    let produce = move || {
      for (round, shard) in order {
        let witness = supply(round, shard);
        let failed = witness.is_err();
        if sender.send((shard, witness)).is_err() || failed {
          break;
        }
      }
    };
    let consume = move || {
      let result = self.prove_streamed_inner(
        entry,
        args,
        output,
        shards,
        memory_intervals,
        retention,
        verify,
        host_cache,
        |shard| {
          let start = Instant::now();
          let (supplied, witness) = receiver
            .recv()
            .map_err(|e| format!("v7 shard population worker stopped: {e}"))?;
          stall += start.elapsed();
          if supplied != shard {
            return Err(format!(
              "v7 population worker supplied shard {supplied} for {shard}"
            ));
          }
          witness
        },
        on_event,
      );
      (result, stall)
    };
    let (result, stall) = std::thread::scope(|scope| {
      let producer = scope.spawn(move || feed.install(produce));
      let consumed = consume();
      producer
        .join()
        .ok()
        .ok_or_else(|| "v7 shard population worker panicked".to_owned())?;
      Ok::<_, String>(consumed)
    })?;
    let (proof, pinning_seconds, phases) = result?;
    Ok(V7Streamed {
      proof,
      stall,
      pipelined: true,
      pinning_seconds,
      phases,
    })
  }

  #[allow(clippy::too_many_arguments)]
  fn prove_streamed_inner(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    shards: usize,
    memory_intervals: Vec<(u64, u64, u64)>,
    retention: V7Retention,
    verify: bool,
    host_cache: Option<&V7HostTraceCache>,
    supply: impl FnMut(usize) -> Result<PreparedWitness<Val>, String>,
    on_event: &(impl Fn(V7ProverEvent) + Sync),
  ) -> Result<(V7BatchProof, f64, PhaseTimings), String> {
    if !(1..=MAX_V7_BATCH_SHARDS).contains(&shards) {
      return Err("invalid v7 streamed shard count".into());
    }
    if shards > 1 && self.admission().has_unsegmented_rom {
      return Err(
        "unsegmented ROM circuit requires a single-shard v7 batch".into(),
      );
    }
    if !self.segmented_memory && !memory_intervals.is_empty() {
      return Err(
        "non-segmented v7 backend cannot emit MEMSEG memory intervals".into(),
      );
    }
    let claim = self.claim(entry, args, output)?;
    let intervals = self.validate_stream_intervals(memory_intervals)?;
    let retained_flags = v7_resolve_retained(shards, retention);
    let check_witness = |w: &PreparedWitness<Val>| self.check_prepared_shape(w);

    #[cfg(feature = "cuda")]
    let (proof, pinning_seconds, mut phases) =
      if let Some((cuda_system, cuda_key)) = &self.cuda {
        let total_vram = self.device.and_then(gpu::device_total_bytes);
        let (cuda_proof, pin_s, phases) = prove_v7_streamed_generic(
          cuda_system,
          cuda_key,
          self.admission(),
          &claim,
          &intervals,
          &retained_flags,
          host_cache,
          total_vram,
          supply,
          check_witness,
          |ev| on_event(ev),
        )?;
        let proof = multi_stark::cuda::v7_pcs::cuda_v7_batch_proof_into_cpu(
          cuda_proof,
        );
        (proof, pin_s, phases)
      } else {
        prove_v7_streamed_generic(
          &self.system,
          &self.key,
          self.admission(),
          &claim,
          &intervals,
          &retained_flags,
          host_cache,
          None,
          supply,
          check_witness,
          |ev| on_event(ev),
        )?
      };
    #[cfg(not(feature = "cuda"))]
    let (proof, pinning_seconds, mut phases) = prove_v7_streamed_generic(
      &self.system,
      &self.key,
      self.admission(),
      &claim,
      &intervals,
      &retained_flags,
      host_cache,
      None,
      supply,
      check_witness,
      |ev| on_event(ev),
    )?;

    if verify {
      let v_start = Instant::now();
      self.verify_batch(&[claim], &proof)?;
      phases.verify_seconds = v_start.elapsed().as_secs_f64();
    }
    Ok((proof, pinning_seconds, phases))
  }

  fn fill_v7_depth_source(
    &self,
    record: &Execution<B>,
    function: usize,
    query: usize,
    (scratch, buffer): (&mut Vec<B::Element>, &mut Vec<B::Element>),
    source: &mut Vec<B::Element>,
    ranges: Option<&mut RangeCounts>,
  ) -> Result<(), String> {
    let table = &record.queries.tables[function];
    let chip = self.plan.members[function];
    let field = self.plan.program.field;
    let activation = self.plan.artifact.chips[chip].activation;
    source.clear();
    source.resize(activation + 1, field.zero());
    source[activation] = field.one();
    self.plan.fills[function].fill(
      record,
      (table, query),
      scratch,
      buffer,
      source,
    )?;
    self.plan.depth.fill(
      chip,
      record,
      table.depth(query),
      source,
      field,
      buffer,
      ranges,
    )
  }

  fn add_v7_range_counts(
    &self,
    table_counts: &mut [Vec<u64>],
    ranges: &RangeCounts,
  ) -> Result<(), String> {
    let functions = self.plan.program.program.functions.len();
    for (table, range) in self.plan.depth.tables.iter().enumerate() {
      let uses = ranges.table(table);
      let counts = &mut table_counts[range.map - functions];
      if uses.len() > counts.len() {
        return Err("v7 depth range counts exceed their table".into());
      }
      for (count, &n) in counts.iter_mut().zip(uses) {
        *count = count
          .checked_add(n)
          .filter(|&c| c < Val::ORDER_U64)
          .ok_or("v7 table count reaches field characteristic")?;
      }
    }
    Ok(())
  }

  #[allow(clippy::too_many_arguments)]
  fn populate_v7_slice(
    &self,
    record: &Execution<B>,
    members_by_circuit: &[Vec<V7MemberSpan>],
    rows_by_circuit: &[usize],
    shard: &streaming::ShardLayout,
    counts: &[Vec<u64>],
    ci: usize,
    slice: streaming::CircuitSlice,
    collect_ranges: bool,
  ) -> Result<(TraceSource<Val>, RangeCounts), String> {
    let circuit = &self.system.circuits[ci];
    let width = circuit.main_width;
    let available = rows_by_circuit[ci];
    if slice.rows > slice.height
      || slice.first.checked_add(slice.rows).is_none_or(|end| end > available)
      || (slice.height != 0 && !slice.height.is_power_of_two())
    {
      return Err(format!("invalid v7 circuit {ci} slice"));
    }
    if self.fixed_circuit(ci) {
      if slice.height != circuit.preprocessed_height
        || slice.first != 0
        || slice.rows != slice.height
      {
        return Err("v7 fixed table slice changed".into());
      }
      if shard.fixed_counts {
        let table = self.tables[ci - self.members.len()].witness(counts);
        return Ok((TraceSource::Host(table), RangeCounts::default()));
      }
      return Ok((
        TraceSource::Host(RowMajorMatrix::new(
          Val::zero_vec(slice.height * width),
          width,
        )),
        RangeCounts::default(),
      ));
    }
    if slice.height == 0 {
      return Ok((
        TraceSource::Host(RowMajorMatrix::new(Vec::new(), width)),
        RangeCounts::default(),
      ));
    }
    let mut values = Val::zero_vec(
      slice.height.checked_mul(width).ok_or("v7 shard matrix size overflow")?,
    );
    let mut ranges = RangeCounts::default();
    if ci < self.members.len() {
      let members = &members_by_circuit[ci];
      let lanes = self.circuit_lanes[ci];
      let real = &mut values[..slice.rows * width];
      if lanes == 1 {
        let slice_end = slice.first + slice.rows;
        let start_member = members.partition_point(|m| m.end <= slice.first);
        let mut covered = slice.first;
        for member in &members[start_member..] {
          if member.first >= slice_end {
            break;
          }
          let span_lo = slice.first.max(member.first);
          if span_lo != covered {
            return Err("v7 slice exceeds prepared member rows".into());
          }
          let span_hi = slice_end.min(member.end);
          let span_rows = span_hi - span_lo;
          covered = span_hi;
          if span_rows == 0 {
            continue;
          }
          let table = &record.queries.tables[member.function];
          let chip = self.plan.members[member.function];
          let placement = &self.placements[chip];
          let name = &self.plan.artifact.functions[member.function].name;
          let has_depth = !self.plan.depth.fills[chip].is_empty();
          let count_gaps =
            collect_ranges && self.plan.gap_fills[member.function].is_some();
          let fill_plan = &self.plan.fills[member.function];
          let query_base = span_lo - member.first;
          let row_offset = span_lo - slice.first;
          let span_cells =
            &mut real[row_offset * width..(row_offset + span_rows) * width];
          let fill_row = |scratch: &mut V7SliceScratch<B::Element>,
                          local_idx: usize,
                          row: &mut [Val]| {
            let query = query_base + local_idx;
            let multiplicity = table.count(query);
            if multiplicity >= Val::ORDER_U64 {
              return Err(
                "v7 function count reaches field characteristic".into(),
              );
            }
            if !has_depth {
              fill_plan
                .fill_into(
                  record,
                  (table, query),
                  &mut scratch.scratch,
                  &mut scratch.buffer,
                  |column, value| {
                    row[placement.columns[column]] = B::into_stark(value);
                  },
                )
                .map_err(|error| format!("{name} query {query}: {error}"))?;
            } else {
              let V7SliceScratch { scratch, buffer, source, ranges } = scratch;
              self
                .fill_v7_depth_source(
                  record,
                  member.function,
                  query,
                  (scratch, buffer),
                  source,
                  count_gaps.then_some(ranges),
                )
                .map_err(|error| format!("{name} query {query}: {error}"))?;
              for (&column, &value) in
                placement.columns.iter().zip(source.iter())
              {
                row[column] = B::into_stark(value);
              }
            }
            placement.finish(row, multiplicity);
            Ok::<_, String>(())
          };
          #[cfg(feature = "parallel")]
          if span_rows >= 256 {
            if count_gaps {
              let span_ranges = span_cells
                .par_chunks_mut(width * 64)
                .enumerate()
                .try_fold(
                  V7SliceScratch::default,
                  |mut scratch, (batch, cells)| {
                    for (i, row) in cells.chunks_mut(width).enumerate() {
                      fill_row(&mut scratch, batch * 64 + i, row)?;
                    }
                    Ok::<_, String>(scratch)
                  },
                )
                .map(|folded| folded.map(|s| s.ranges))
                .try_reduce(RangeCounts::default, |a, b| Ok(a.merge(b)))?;
              ranges = ranges.merge(span_ranges);
            } else {
              span_cells
                .par_chunks_mut(width * 64)
                .enumerate()
                .try_for_each_init(
                  V7SliceScratch::default,
                  |scratch, (batch, cells)| {
                    for (i, row) in cells.chunks_mut(width).enumerate() {
                      fill_row(scratch, batch * 64 + i, row)?;
                    }
                    Ok::<_, String>(())
                  },
                )?;
            }
          } else {
            let mut scratch = V7SliceScratch::default();
            for (i, row) in span_cells.chunks_mut(width).enumerate() {
              fill_row(&mut scratch, i, row)?;
            }
            if count_gaps && !scratch.ranges.0.is_empty() {
              ranges = ranges.merge(scratch.ranges);
            }
          }
          #[cfg(not(feature = "parallel"))]
          {
            let mut scratch = V7SliceScratch::default();
            for (i, row) in span_cells.chunks_mut(width).enumerate() {
              fill_row(&mut scratch, i, row)?;
            }
            if count_gaps && !scratch.ranges.0.is_empty() {
              ranges = ranges.merge(scratch.ranges);
            }
          }
        }
        if covered != slice_end {
          return Err("v7 slice exceeds prepared member rows".into());
        }
      } else {
        let total_logical = members.last().map_or(0, |m| m.end);
        let logical_lo = slice
          .first
          .checked_mul(lanes)
          .ok_or("v7 slice logical offset overflow")?;
        let logical_hi = slice
          .first
          .checked_add(slice.rows)
          .and_then(|end| end.checked_mul(lanes))
          .ok_or("v7 slice logical offset overflow")?
          .min(total_logical);
        if slice.rows > 0 && logical_lo >= total_logical {
          return Err("v7 slice exceeds prepared member rows".into());
        }
        let fill_phys_row = |scratch: &mut V7SliceScratch<B::Element>,
                             phys_local: usize,
                             row: &mut [Val]| {
          let row_logical_lo = (slice.first + phys_local) * lanes;
          let row_logical_hi = (row_logical_lo + lanes).min(logical_hi);
          for lane in 0..(row_logical_hi - row_logical_lo) {
            let logical = row_logical_lo + lane;
            let member =
              &members[members.partition_point(|m| m.end <= logical)];
            let query = logical - member.first;
            let table = &record.queries.tables[member.function];
            let multiplicity = table.count(query);
            if multiplicity >= Val::ORDER_U64 {
              return Err(
                "v7 function count reaches field characteristic".into(),
              );
            }
            let chip = self.plan.members[member.function];
            let placement = &self.placements[chip];
            let lane_width = self.plan.artifact.chips[chip].width;
            let lane_offset = lane * lane_width;
            let name = &self.plan.artifact.functions[member.function].name;
            let has_depth = !self.plan.depth.fills[chip].is_empty();
            let count_gaps =
              collect_ranges && self.plan.gap_fills[member.function].is_some();
            if !has_depth {
              self.plan.fills[member.function]
                .fill_into(
                  record,
                  (table, query),
                  &mut scratch.scratch,
                  &mut scratch.buffer,
                  |column, value| {
                    row[lane_offset + placement.columns[column]] =
                      B::into_stark(value);
                  },
                )
                .map_err(|error| format!("{name} query {query}: {error}"))?;
            } else {
              let V7SliceScratch { scratch, buffer, source, ranges } = scratch;
              self
                .fill_v7_depth_source(
                  record,
                  member.function,
                  query,
                  (scratch, buffer),
                  source,
                  count_gaps.then_some(ranges),
                )
                .map_err(|error| format!("{name} query {query}: {error}"))?;
              for (&column, &value) in
                placement.columns.iter().zip(source.iter())
              {
                row[lane_offset + column] = B::into_stark(value);
              }
            }
            placement.finish_lane(row, lane, lane_width, multiplicity);
          }
          Ok::<_, String>(())
        };
        #[cfg(feature = "parallel")]
        if slice.rows >= 256 {
          let any_gaps = collect_ranges
            && members
              .iter()
              .any(|m| self.plan.gap_fills[m.function].is_some());
          if any_gaps {
            let span_ranges = real
              .par_chunks_mut(width * 64)
              .enumerate()
              .try_fold(
                V7SliceScratch::default,
                |mut scratch, (batch, cells)| {
                  for (i, row) in cells.chunks_mut(width).enumerate() {
                    fill_phys_row(&mut scratch, batch * 64 + i, row)?;
                  }
                  Ok::<_, String>(scratch)
                },
              )
              .map(|folded| folded.map(|s| s.ranges))
              .try_reduce(RangeCounts::default, |a, b| Ok(a.merge(b)))?;
            ranges = ranges.merge(span_ranges);
          } else {
            real.par_chunks_mut(width * 64).enumerate().try_for_each_init(
              V7SliceScratch::default,
              |scratch, (batch, cells)| {
                for (i, row) in cells.chunks_mut(width).enumerate() {
                  fill_phys_row(scratch, batch * 64 + i, row)?;
                }
                Ok::<_, String>(())
              },
            )?;
          }
        } else {
          let mut scratch = V7SliceScratch::default();
          for (i, row) in real.chunks_mut(width).enumerate() {
            fill_phys_row(&mut scratch, i, row)?;
          }
          if collect_ranges && !scratch.ranges.0.is_empty() {
            ranges = ranges.merge(scratch.ranges);
          }
        }
        #[cfg(not(feature = "parallel"))]
        {
          let mut scratch = V7SliceScratch::default();
          for (i, row) in real.chunks_mut(width).enumerate() {
            fill_phys_row(&mut scratch, i, row)?;
          }
          if collect_ranges && !scratch.ranges.0.is_empty() {
            ranges = ranges.merge(scratch.ranges);
          }
        }
      }
    } else {
      let rom_index = ci - self.members.len() - self.tables.len();
      self.rom.populate_rows(
        record,
        rom_index,
        slice.first,
        slice.rows,
        &mut values,
      );
    }
    Ok((TraceSource::Host(RowMajorMatrix::new(values, width)), ranges))
  }

  /// Prove `record` incrementally using `layout`, building one trace shard at
  /// a time on `feed` (with `LookupValues::shape_only` so neither host lookup
  /// buffers nor whole-execution traces are materialized) and dropping Stage-1
  /// state according to `retention`.
  #[allow(clippy::too_many_arguments)]
  pub fn prove_incremental_fed(
    &self,
    record: &Execution<B>,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    layout: &streaming::BatchLayout,
    retention: V7Retention,
    verify: bool,
    feed: Option<&ShardFeed>,
  ) -> Result<V7IncrementalRun, String>
  where
    Self: Sync,
    B: Sync,
    B::Element: Sync,
  {
    let t_prep = Instant::now();
    self.plan.validate_record(record)?;
    self.plan.root(record, entry, args)?;
    let mut members_by_circuit = Vec::with_capacity(self.members.len());
    for group in &self.members {
      let mut first = 0usize;
      let mut spans = Vec::with_capacity(group.len());
      for &function in group {
        let end = first
          .checked_add(record.queries.tables[function].len())
          .ok_or("v7 member offset overflow")?;
        spans.push(V7MemberSpan { function, first, end });
        first = end;
      }
      members_by_circuit.push(spans);
    }
    let rows_by_circuit = self.validated_record_rows(record)?;
    self.validate_v7_layout(&rows_by_circuit, layout)?;
    let expected_intervals = self.memory_intervals(record)?;
    if layout.memory_intervals != expected_intervals {
      return Err("v7 layout memory intervals differ from record".into());
    }
    // Kick off non-blocking background `ptxas` compilation for the heaviest
    // quotient constraint graphs BEFORE `DeviceRecord::upload_sharded` and
    // Stage-1 Round 0 so all hot circuits are JIT-ready by Shard 0 quotient.
    #[cfg(feature = "cuda")]
    if let (Some(dev), Some((cuda_system, _))) = (self.device, &self.cuda) {
      let mut hot: Vec<(u128, usize, usize)> = Vec::new();
      for (ci, circuit) in cuda_system.circuits.iter().enumerate() {
        let nodes = circuit.graph.nodes.len();
        // Skip mega-graphs (`nodes > 25_000`, e.g. 42k-node `B2M16::compress_ref`)
        // whose `ptxas -O1` compile consumes ~18 GiB RAM for >30 min without
        // Multi-stage quotient JIT splits mega-circuits (>16 chunks, e.g.
        // `B2M16::compress_ref` at 41,993 nodes) into <=12-chunk PTX modules
        // compiling in parallel in ~3-5s (or loading from disk cache in <2 ms),
        // so prewarm up to 16 hottest circuits up to 65,536 nodes before
        // Stage-1 Round 0.
        if !(32..=65_536).contains(&nodes) {
          continue;
        }
        let qdeg = circuit.quotient_degree();
        let total_q_rows: usize = layout
          .shards
          .iter()
          .map(|sh| sh.circuits[ci].height.saturating_mul(qdeg))
          .sum();
        let work = (total_q_rows as u128).saturating_mul(nodes as u128);
        if work >= 500_000_000 {
          hot.push((work, ci, total_q_rows));
        }
      }
      hot.sort_unstable_by(|a, b| b.0.cmp(&a.0));
      for &(_, ci, total_q_rows) in hot.iter().take(16) {
        let c = &cuda_system.circuits[ci];
        multi_stark::cuda::prewarm_quotient_jit(
          dev,
          &c.graph,
          c.lookup_group_size,
          EXTENSION_DEGREE_V7,
          total_q_rows,
        );
      }
    }
    #[cfg_attr(not(feature = "cuda"), allow(unused_mut))]
    let mut base_counts =
      auxiliary_counts_for(&self.plan, record, &RangeCounts::default())?;

    // Activate all compiled/generated CUDA trace writers (`gpu::DeviceRecord`)
    // on CUDA backends so dynamic function circuits populate directly on GPU
    // as `TraceSource::Generated` while host-only circuits (ROM, fixed tables,
    // non-GPU circuits) stay on CPU and are cached across rounds via
    // `V7HostTraceCache`.
    #[cfg(feature = "cuda")]
    let (device_record, shard_dev_rec_bytes) =
      match (self.device, self.device_plans.as_ref()) {
        (Some(dev), Some(plans)) if self.cuda.is_some() => {
          let shim = self.gpu_shim_backend(dev);
          let dev_rec = if layout.shards.len() > 1 {
            gpu::DeviceRecord::upload_sharded_with_mode(
              &shim, plans, record, dev, layout, false,
            )?
          } else {
            gpu::DeviceRecord::upload(&shim, plans, record, dev)?
          };
          self.add_v7_range_counts(&mut base_counts, dev_rec.ranges())?;
          let rec_bytes = if layout.shards.len() > 1 {
            dev_rec.shard_record_bytes().to_vec()
          } else {
            vec![dev_rec.vram_bytes()]
          };
          (Some(std::sync::Arc::new(dev_rec)), rec_bytes)
        },
        _ => (None, vec![0u64; layout.shards.len()]),
      };
    // SAFETY: `_attached` is dropped before this function returns and before
    // `record`'s borrow ends.
    #[cfg(feature = "cuda")]
    let _attached = device_record
      .as_deref()
      .map(|dev_rec| unsafe { dev_rec.attach(record) })
      .transpose()?;

    #[cfg(feature = "cuda")]
    if let (Some(dev), Some((cuda_sys, _))) = (self.device, &self.cuda) {
      // Trigger both `multi-stark`'s and `aiur`'s one-time `retain_default_pool`
      // initializers, then cap the async mempool release threshold so idle
      // `cudaMallocAsync` pages never starve synchronous `cudaMalloc` callers
      // (`shifted_coeffs_from_trace`, `ResidentLde`, `quotient`).
      let _ = cuda_sys.device_memory_free_bytes();
      gpu::cap_default_mempool(dev);
    }

    let base_host_cache_bytes = batch::configured_host_trace_cache_bytes(None)?;
    let host_cache_bytes =
      if std::env::var_os("AIUR_HOST_TRACE_CACHE_BYTES").is_none() {
        let ram_cap = planning::default_budget()
          .map_or(0usize, |b| usize::try_from((b / 8).min(16u64 << 30)).unwrap_or(usize::MAX));
        base_host_cache_bytes.max(ram_cap)
      } else {
        base_host_cache_bytes
      };
    let host_cache = V7HostTraceCache::new(layout.shards.len(), host_cache_bytes);
    let log_blowup = self.system.config.log_blowup();
    let shard_vram_needs: Vec<(usize, usize)> = layout
      .shards
      .iter()
      .map(|shard| {
        let mut s1_cells = 0usize;
        let mut s2_q_cells = 0usize;
        let mut max_h = 0usize;
        for (ci, slice) in shard.circuits.iter().enumerate() {
          if slice.height == 0 {
            continue;
          }
          max_h = max_h.max(slice.height);
          let c = &self.system.circuits[ci];
          s1_cells = s1_cells
            .saturating_add(slice.height.saturating_mul(c.main_width));
          let s2_q_w = c
            .stage_2_width
            .saturating_add(EXTENSION_DEGREE_V7 * c.quotient_degree());
          s2_q_cells =
            s2_q_cells.saturating_add(slice.height.saturating_mul(s2_q_w));
        }
        let bpc = 8usize.checked_shl(log_blowup as u32).unwrap_or(usize::MAX);
        let tree_bytes = max_h
          .checked_shl(log_blowup as u32)
          .unwrap_or(usize::MAX)
          .saturating_mul(2 * DIGEST_BYTES_BLAKE2B512);
        let s1_lde = s1_cells.saturating_mul(bpc);
        let s2_q_lde = s2_q_cells.saturating_mul(bpc);
        (s1_lde, s2_q_lde.saturating_add(tree_bytes.saturating_mul(2)))
      })
      .collect();
    let shard_tree_bytes: Vec<usize> = layout
      .shards
      .iter()
      .map(|shard| {
        let max_h = shard.circuits.iter().map(|s| s.height).max().unwrap_or(0);
        let row_count = max_h
          .checked_shl(log_blowup as u32)
          .unwrap_or(usize::MAX);
        let (recomp_cap, min_drop) =
          v7_recompute_tree_cap_and_min_drop(row_count);
        estimated_v7_stage1_tree_bytes_with_min_drop(
          max_h,
          log_blowup,
          0,
          recomp_cap,
          min_drop,
        )
      })
      .collect();
    // Per-shard GPU trace-population admission: account for `multi-stark`'s
    // GPU-1x `RecomputeLde` tier (which keeps Stage-1 resident LDEs <= 32%
    // VRAM in Round 2, partial <= 18%, and moves larger height groups to 1x
    // device traces — or host-backed column-panel streaming on Lever 3C
    // `ld = 22..24` shards), so mega-shards run on compiled CUDA trace writers
    // whenever `DeviceRecord` + `1x` Stage-1 + tree fit VRAM cleanly.
    #[cfg(feature = "cuda")]
    let shard_s1_effective: Vec<usize> = {
      let total_vram = self.device.and_then(gpu::device_total_bytes);
      shard_vram_needs
        .iter()
        .map(|&(s1_lde, _)| match total_vram {
          Some(vram) => {
            let vram_usize = usize::try_from(vram).unwrap_or(usize::MAX);
            let resident_cap = (vram_usize / 100).saturating_mul(32);
            if s1_lde <= resident_cap {
              s1_lde
            } else {
              let target_res = (vram_usize / 100).saturating_mul(18);
              target_res.saturating_add(s1_lde >> log_blowup)
            }
          },
          None => s1_lde,
        })
        .collect()
    };
    #[cfg(feature = "cuda")]
    let shard_s2_q_effective: Vec<usize> = {
      let total_vram = self.device.and_then(gpu::device_total_bytes);
      shard_vram_needs
        .iter()
        .map(|&(_, s2_q)| match total_vram {
          Some(vram) => {
            let vram_usize = usize::try_from(vram).unwrap_or(usize::MAX);
            let s2_resident_cap = (vram_usize / 100).saturating_mul(35);
            if s2_q <= s2_resident_cap {
              s2_q
            } else {
              // `multi-stark` Lever 3C moves oversized Stage-2 height groups
              // into `1x` GPU `RecomputeLde` (8x smaller VRAM).
              s2_q.min((s2_q >> log_blowup).saturating_add(16 << 30))
            }
          },
          None => s2_q,
        })
        .collect()
    };
    #[cfg(feature = "cuda")]
    let shard_has_mega_circuit: Vec<bool> = layout
      .shards
      .iter()
      .map(|shard| {
        shard
          .circuits
          .iter()
          .enumerate()
          .any(|(ci, s)| s.height > 0 && self.system.circuits[ci].graph.nodes.len() > 10_000)
      })
      .collect();
    #[cfg(feature = "cuda")]
    let (shard_use_gpu_pop_r1, shard_use_gpu_pop_pin, shard_use_gpu_pop_r2): (
      Vec<bool>,
      Vec<bool>,
      Vec<bool>,
    ) = {
      // Round 1 (`header_only`) uploads `DeviceRecord` once and keeps it
      // resident across shards without running Stage-2/Quotient/FRI. Match
      // `v7_commit_main_streaming_inner`'s Lever-3C column-panel streaming
      // (`<= 256` columns per panel) plus a `6 GiB` fixed margin (`v7_pcs.rs`
      // caps Stage-1 total footprint at 56% VRAM in Round 1) so `<= 52 GiB`
      // leaves stay on compiled GPU tracegen throughout Round 1.
      // Round 1 pinning (`round == 1`) holds NO Stage-1/Stage-2 LDEs at all
      // under `DropAll`, needing only `DeviceRecord + 8 GiB <= vram`, so BOTH
      // heavy leaves and quad-join shards run batched GPU `interpolate_generated_batch`
      // in ~3-5s instead of 17-32s CPU pinning!
      // Round 2 (`round == 2`) keeps a `24 GiB` headroom so `BeforeProveShard`
      // does not repeatedly evict/re-upload 52+ GiB records across PCIe and
      // Stage-2/Quotient never fall back to CPU.
      const STAGE1_R1_FIXED_MARGIN_BYTES: u128 = 2048 << 20;
      const STAGE1_PIN_HEADROOM_BYTES: u128 = 10 << 30;
      const STAGE1_R2_HEADROOM_BYTES: u128 = 24 << 30;
      let total_vram =
        self.device.and_then(gpu::device_total_bytes).map(u128::from);
      let mut r1 = Vec::with_capacity(layout.shards.len());
      let mut pin = Vec::with_capacity(layout.shards.len());
      let mut r2 = Vec::with_capacity(layout.shards.len());
      for s in 0..layout.shards.len() {
        let Some(vram) = total_vram else {
          r1.push(true);
          pin.push(true);
          r2.push(true);
          continue;
        };
        let rec_b = u128::from(shard_dev_rec_bytes.get(s).copied().unwrap_or(0));
        let s1_1x = (shard_vram_needs.get(s).map_or(0, |&(s1, _)| s1)
          >> log_blowup) as u128;
        let tree = shard_tree_bytes.get(s).copied().unwrap_or(0) as u128;
        let mut by_h = std::collections::BTreeMap::<usize, u128>::new();
        for (ci, slice) in layout.shards[s].circuits.iter().enumerate() {
          if slice.height > 0 {
            let bytes = (slice.height as u128)
              .saturating_mul(self.system.circuits[ci].main_width as u128)
              .saturating_mul(8u128);
            *by_h.entry(slice.height).or_default() += bytes;
          }
        }
        let max_panel_1x = by_h
          .into_iter()
          .map(|(h, group_1x)| {
            let panel_cap =
              (h as u128).saturating_mul(256u128).saturating_mul(8u128);
            group_1x.min(panel_cap)
          })
          .max()
          .unwrap_or(0);
        r1.push(
          rec_b
            .saturating_add(s1_1x)
            .saturating_add(tree)
            .saturating_add(max_panel_1x)
            .saturating_add(STAGE1_R1_FIXED_MARGIN_BYTES)
            <= vram,
        );
        pin.push(rec_b.saturating_add(STAGE1_PIN_HEADROOM_BYTES) <= vram);
        let s2_q = shard_s2_q_effective.get(s).copied().unwrap_or(0);
        let has_mega =
          shard_has_mega_circuit.get(s).copied().unwrap_or(true);
        let vram_usize = usize::try_from(vram).unwrap_or(usize::MAX);
        let prove_need = if has_mega {
          s2_q.saturating_add(24 << 30).max(52 << 30)
        } else {
          s2_q.saturating_add(16 << 30).max(50 << 30)
        }
        .min((vram_usize / 100).saturating_mul(82)) as u128;
        // When `BeforeProveShard` is guaranteed to evict `DeviceRecord` after
        // every shard (`vram - rec_b < prove_need`), using GPU tracegen in
        // Round 2 forces a full PCIe re-upload of `DeviceRecord` on every
        // shard (~51 GiB x 17 shards/leaf). Use overlapped background CPU
        // `ShardFeed` tracegen in Round 2 instead (zero PCIe thrash, full VRAM
        // free for Stage-1/Stage-2/Quotient).
        let r2_will_evict_each_shard =
          layout.shards.len() > 1 && vram.saturating_sub(rec_b) < prove_need;
        r2.push(
          !r2_will_evict_each_shard
            && rec_b
              .saturating_add(s1_1x)
              .saturating_add(tree)
              .saturating_add(STAGE1_R2_HEADROOM_BYTES)
              <= vram,
        );
      }
      (r1, pin, r2)
    };

    #[cfg(feature = "cuda")]
    let shard_rows_cache: Vec<std::sync::OnceLock<Option<std::sync::Arc<gpu::ShardRows>>>> =
      (0..layout.shards.len()).map(|_| std::sync::OnceLock::new()).collect();

    // On multi-shard CUDA proofs where Shard 0's effective Stage-1 footprint
    // (accounting for GPU-1x `RecomputeLde`) is >= 1/3 of VRAM or Shard 0 +
    // its DeviceRecord image is >= 1/2 of VRAM, drop Shard 0 across the
    // Round-1 pinning barrier (`DropAll`). Otherwise keep `V7Retention::Drop`
    // so Shard 0 stays resident across `pin` and enters Round 2 with zero
    // Stage-1 recommit.
    #[cfg(feature = "cuda")]
    let effective_retention = if retention == V7Retention::Drop
      && layout.shards.len() >= 2
      && self.cuda.is_some()
      && let Some(total_vram) = self.device.and_then(gpu::device_total_bytes)
      && let Some(&s1_eff0) = shard_s1_effective.first()
      && ((s1_eff0 as u64) >= total_vram / 3
        || (s1_eff0 as u64).saturating_add(
          shard_dev_rec_bytes.first().copied().unwrap_or(0),
        ) >= total_vram / 2)
    {
      V7Retention::DropAll
    } else {
      retention
    };
    #[cfg(not(feature = "cuda"))]
    let effective_retention = retention;
    #[cfg(not(feature = "cuda"))]
    let _ = (&shard_vram_needs, &shard_tree_bytes);

    let prep_seconds = t_prep.elapsed().as_secs_f64();

    let host_ranges = std::sync::Mutex::new(RangeCounts::default());
    let final_counts: std::sync::Mutex<Option<Vec<Vec<u64>>>> =
      std::sync::Mutex::new(None);
    let pop_seconds = std::sync::Mutex::new(0.0f64);

    #[cfg(feature = "cuda")]
    let on_event = |event: V7ProverEvent| {
      if let Some(dev) = self.device
        && gpu::release_enabled()
        && let Some((cuda_sys, _)) = &self.cuda
      {
        let total_vram = gpu::device_total_bytes(dev)
          .and_then(|v| usize::try_from(v).ok())
          .unwrap_or(usize::MAX);
        match event {
          V7ProverEvent::BeforeStage1Commit { shard, round } => {
            let use_gpu = if round == 0 {
              shard_use_gpu_pop_r1.get(shard).copied().unwrap_or(true)
            } else {
              shard_use_gpu_pop_r2.get(shard).copied().unwrap_or(true)
            };
            if let Some(dev_rec) = device_record.as_deref() {
              if use_gpu {
                // Eagerly materialize this shard's `DeviceRecord` BEFORE
                // `multi-stark` calls `device_memory_info()` so its resident vs
                // `RecomputeLde` planner sees the exact post-upload free VRAM
                // (reusing unchanged tables from the prior shard in 0 ms).
                // Trim CUDA's async mempool ONLY on synchronous-alloc OOM retry!
                let rows = shard_rows_cache
                  .get(shard)
                  .and_then(|c| c.get())
                  .and_then(Option::as_ref);
                if dev_rec.ensure_resident(rows).is_err() {
                  dev_rec.release(dev);
                  gpu::trim_default_mempool(dev, 0);
                  let _ = dev_rec.ensure_resident(rows);
                }
              } else {
                dev_rec.release(dev);
                gpu::trim_default_mempool(dev, 12 << 30);
              }
            }
          },
          V7ProverEvent::BeforePinShard { shard } => {
            if shard == 0 {
              gpu::trim_default_mempool(dev, 0);
            }
            let use_gpu =
              shard_use_gpu_pop_pin.get(shard).copied().unwrap_or(true);
            if let Some(dev_rec) = device_record.as_deref() {
              if use_gpu {
                let rows = shard_rows_cache
                  .get(shard)
                  .and_then(|c| c.get())
                  .and_then(Option::as_ref);
                if dev_rec.ensure_resident(rows).is_err() {
                  dev_rec.release(dev);
                  gpu::trim_default_mempool(dev, 0);
                  let _ = dev_rec.ensure_resident(rows);
                }
              } else {
                dev_rec.release(dev);
              }
            }
          },
          V7ProverEvent::BeforeProveShard { shard, is_last } => {
            let s2_q = shard_s2_q_effective.get(shard).copied().unwrap_or(0);
            let has_mega =
              shard_has_mega_circuit.get(shard).copied().unwrap_or(true);
            // Shards containing mega constraint graphs (`nodes > 10_000`, e.g.
            // `B2M16::compress_ref` at `41,993` nodes) need `>= 52 GiB` free
            // VRAM for global quotient slot memory and `s2`+`q` scratch, while
            // heavy 4.6B-cell non-mega leaf shards need `>= 50 GiB` free VRAM
            // so `accelerated_lookup_commit` never falls back to CPU
            // `host_lookup_traces` or OOMs on Stage-2 resident LDEs. Light
            // 30–42 GiB claims still have `>= 52 GiB` free and keep
            // `DeviceRecord` resident in 0 ms across shards.
            let needed = if has_mega {
              s2_q.saturating_add(24 << 30).max(52 << 30)
            } else {
              s2_q.saturating_add(16 << 30).max(50 << 30)
            }
            .min((total_vram / 100).saturating_mul(82));
            let total_free = cuda_sys.device_memory_free_bytes();
            if let Some(dev_rec) = device_record.as_deref()
              && (is_last || total_free.is_some_and(|free| free < needed))
            {
              dev_rec.release(dev);
            }
          },
        }
      }
    };
    #[cfg(not(feature = "cuda"))]
    let on_event = |_event: V7ProverEvent| {};

    let t_prove = Instant::now();
    let streamed = self.prove_streamed_scheduled_with_cache(
      entry,
      args,
      output,
      layout.shards.len(),
      layout.memory_intervals.clone(),
      effective_retention,
      verify,
      (host_cache_bytes > 0).then_some(&host_cache),
      feed,
      |round, shard_idx| {
        let shard = &layout.shards[shard_idx];
        let t_shard = Instant::now();
        let collect_ranges = round == 0;
        #[cfg(feature = "cuda")]
        let use_gpu_pop = match round {
          0 => shard_use_gpu_pop_r1.get(shard_idx).copied().unwrap_or(true),
          1 => shard_use_gpu_pop_pin.get(shard_idx).copied().unwrap_or(true),
          _ => shard_use_gpu_pop_r2.get(shard_idx).copied().unwrap_or(true),
        };
        // Single-image on-demand upload (no speculative `prefetch` /
        // `reserve_next`): avoids holding two 20–35 GB `DeviceRecord` shard
        // images in VRAM simultaneously or subtracting huge reservations from
        // `v7_commit_main_streaming_inner` admission, while `upload_rows_reuse`
        // keeps identical tables resident across consecutive shards in 0 ms.
        #[cfg(feature = "cuda")]
        let shard_rows = match &device_record {
          Some(dev_rec) if use_gpu_pop => {
            let cell = &shard_rows_cache[shard_idx];
            if let Some(cached) = cell.get() {
              cached.clone()
            } else {
              let computed = dev_rec.shard_rows(record, shard)?;
              let _ = cell.set(computed.clone());
              cell.get().cloned().unwrap_or(computed)
            }
          },
          _ => None,
        };
        enum CachedHostEntry {
          Owned(RowMajorMatrix<Val>),
          Shared(std::sync::Arc<RowMajorMatrix<Val>>),
        }
        let cached_host: Option<Vec<Option<CachedHostEntry>>> = match round {
          1 => host_cache.shared_shard(shard_idx).map(|v| {
            v.into_iter().map(|opt| opt.map(CachedHostEntry::Shared)).collect()
          }),
          2 => host_cache.take(shard_idx).map(|v| {
            v.into_iter().map(|opt| opt.map(CachedHostEntry::Owned)).collect()
          }),
          _ => None,
        };
        let make_lookup = |ci: usize, height: usize| {
          let widths: Vec<usize> = self.system.circuits[ci]
            .graph
            .lookups
            .iter()
            .map(|l| l.args.len())
            .collect();
          multi_stark::lookup::LookupValues::shape_only(height, &widths)
        };
        let populate_one = |ci: usize,
                            slice: streaming::CircuitSlice,
                            counts: &[Vec<u64>],
                            collect: bool,
                            cached_mat: Option<CachedHostEntry>|
         -> Result<
          (TraceSource<Val>, RangeCounts),
          String,
        > {
          #[cfg(feature = "cuda")]
          let dev_counted_ranges = device_record
            .as_ref()
            .is_some_and(|dev_rec| dev_rec.height(ci).is_some());
          #[cfg(not(feature = "cuda"))]
          let dev_counted_ranges = false;
          #[cfg(feature = "cuda")]
          if use_gpu_pop
            && slice.height != 0
            && let Some(dev_rec) = &device_record
            && dev_rec.height(ci).is_some()
          {
            return Ok((
              TraceSource::Generated(std::sync::Arc::new(
                gpu::DeviceTrace::new(
                  std::sync::Arc::clone(dev_rec),
                  ci,
                  slice.first,
                  slice.height,
                  slice.rows,
                  shard_rows.clone(),
                ),
              )),
              RangeCounts::default(),
            ));
          }
          if let Some(entry) = cached_mat
            && !collect
            && slice.height != 0
          {
            match entry {
              CachedHostEntry::Owned(mat)
                if mat.height() == slice.height
                  && mat.width == self.system.circuits[ci].main_width =>
              {
                return Ok((TraceSource::Host(mat), RangeCounts::default()));
              },
              CachedHostEntry::Shared(arc)
                if arc.height() == slice.height
                  && arc.width == self.system.circuits[ci].main_width =>
              {
                return Ok((
                  TraceSource::Generated(std::sync::Arc::new(
                    V7SharedHostTrace(arc),
                  )),
                  RangeCounts::default(),
                ));
              },
              _ => {},
            }
          }
          self.populate_v7_slice(
            record,
            &members_by_circuit,
            &rows_by_circuit,
            shard,
            counts,
            ci,
            slice,
            collect && !dev_counted_ranges,
          )
        };
        let (traces, lookups) = if shard.fixed_counts && collect_ranges {
          // Shard 0 commits last in Round 0: populate non-fixed circuits
          // first so all deferred depth gap-limb counts are merged before
          // finalizing fixed-table multiplicities.
          let mut non_fixed = Vec::new();
          let mut fixed = Vec::new();
          for (ci, &slice) in shard.circuits.iter().enumerate() {
            if self.fixed_circuit(ci) {
              fixed.push((ci, slice));
            } else {
              non_fixed.push((ci, slice));
            }
          }
          #[cfg(feature = "parallel")]
          let nf_done = non_fixed
            .par_iter()
            .copied()
            .map(|(ci, slice)| {
              let (trace, ranges) =
                populate_one(ci, slice, &base_counts, true, None)?;
              let lk = make_lookup(ci, trace.height());
              Ok::<_, String>((ci, trace, lk, ranges))
            })
            .collect::<Result<Vec<_>, _>>()?;
          #[cfg(not(feature = "parallel"))]
          let nf_done = non_fixed
            .iter()
            .copied()
            .map(|(ci, slice)| {
              let (trace, ranges) =
                populate_one(ci, slice, &base_counts, true, None)?;
              let lk = make_lookup(ci, trace.height());
              Ok::<_, String>((ci, trace, lk, ranges))
            })
            .collect::<Result<Vec<_>, _>>()?;
          let mut combined = {
            let mut g = host_ranges.lock().unwrap_or_else(|e| e.into_inner());
            std::mem::take(&mut *g)
          };
          let mut slots: Vec<
            Option<(TraceSource<Val>, multi_stark::lookup::LookupValues<Val>)>,
          > = (0..shard.circuits.len()).map(|_| None).collect();
          for (ci, trace, lk, ranges) in nf_done {
            if !ranges.0.is_empty() {
              combined = combined.merge(ranges);
            }
            slots[ci] = Some((trace, lk));
          }
          let mut merged = base_counts.clone();
          self.add_v7_range_counts(&mut merged, &combined)?;
          *final_counts.lock().unwrap_or_else(|e| e.into_inner()) =
            Some(merged.clone());
          for (ci, slice) in fixed {
            let (trace, _) = populate_one(ci, slice, &merged, false, None)?;
            let lk = make_lookup(ci, trace.height());
            slots[ci] = Some((trace, lk));
          }
          let mut traces = Vec::with_capacity(slots.len());
          let mut lookups = Vec::with_capacity(slots.len());
          for slot in slots {
            let (t, l) = slot.expect("every v7 circuit slice populated");
            traces.push(t);
            lookups.push(l);
          }
          (traces, lookups)
        } else {
          let cached = if shard.fixed_counts {
            final_counts.lock().unwrap_or_else(|e| e.into_inner()).clone()
          } else {
            None
          };
          let counts_ref = cached.as_deref().unwrap_or(&base_counts);
          let mut cached_slots: Vec<Option<CachedHostEntry>> =
            match cached_host {
              Some(v) if v.len() == shard.circuits.len() => v,
              _ => (0..shard.circuits.len()).map(|_| None).collect(),
            };
          let work: Vec<(usize, streaming::CircuitSlice, Option<CachedHostEntry>)> =
            shard
              .circuits
              .iter()
              .copied()
              .zip(cached_slots.drain(..))
              .enumerate()
              .map(|(ci, (slice, mat))| (ci, slice, mat))
              .collect();
          #[cfg(feature = "parallel")]
          let populated = work
            .into_par_iter()
            .map(|(ci, slice, mat)| {
              let (trace, ranges) =
                populate_one(ci, slice, counts_ref, collect_ranges, mat)?;
              let lk = make_lookup(ci, trace.height());
              Ok::<_, String>((trace, lk, ranges))
            })
            .collect::<Result<Vec<_>, _>>()?;
          #[cfg(not(feature = "parallel"))]
          let populated = work
            .into_iter()
            .map(|(ci, slice, mat)| {
              let (trace, ranges) =
                populate_one(ci, slice, counts_ref, collect_ranges, mat)?;
              let lk = make_lookup(ci, trace.height());
              Ok::<_, String>((trace, lk, ranges))
            })
            .collect::<Result<Vec<_>, _>>()?;
          let mut shard_ranges = RangeCounts::default();
          let mut traces = Vec::with_capacity(populated.len());
          let mut lookups = Vec::with_capacity(populated.len());
          for (t, l, ranges) in populated {
            if collect_ranges && !ranges.0.is_empty() {
              shard_ranges = shard_ranges.merge(ranges);
            }
            traces.push(t);
            lookups.push(l);
          }
          if collect_ranges && !shard_ranges.0.is_empty() {
            let mut g = host_ranges.lock().unwrap_or_else(|e| e.into_inner());
            let prev = std::mem::take(&mut *g);
            *g = prev.merge(shard_ranges);
          }
          (traces, lookups)
        };
        *pop_seconds.lock().unwrap_or_else(|e| e.into_inner()) +=
          t_shard.elapsed().as_secs_f64();
        Ok(PreparedWitness { traces, lookups })
      },
      &on_event,
    )?;
    let wall = t_prove.elapsed();
    let total_pop = *pop_seconds.lock().unwrap_or_else(|e| e.into_inner());
    let stall_seconds = streamed.stall.as_secs_f64();
    if std::env::var_os("MULTI_STARK_PHASE_TIMERS").is_some() {
      eprintln!(
        "[v7/diag] prep={:.3}s pop={:.3}s wall={:.3}s stall={:.3}s r1={:.3}s(s1={:.3}s) pins={:.3}s r2={:.3}s(s1={:.3}s prove={:.3}s) trees={} dev1x={} evict={} hcache={}",
        prep_seconds,
        total_pop,
        wall.as_secs_f64(),
        stall_seconds,
        streamed.phases.round1_seconds,
        streamed.phases.s1_commit_r1_seconds,
        streamed.pinning_seconds,
        streamed.phases.round2_seconds,
        streamed.phases.s1_commit_r2_seconds,
        streamed.phases.shard_prove_seconds,
        streamed.phases.stage1_trees_reused,
        streamed.phases.stage1_1x_reused,
        streamed.phases.stage1_1x_evicted,
        streamed.phases.host_cache_shards,
      );
    }
    Ok(V7IncrementalRun {
      proof: streamed.proof,
      trace_seconds: prep_seconds + total_pop,
      proving_seconds: wall.saturating_sub(streamed.stall).as_secs_f64(),
      pinning_seconds: streamed.pinning_seconds,
      verify_seconds: streamed.phases.verify_seconds,
      stall_seconds,
      pipelined: streamed.pipelined,
      phases: streamed.phases,
    })
  }

  /// Convenience wrapper over [`Self::prove_incremental_fed`] creating a
  /// [`ShardFeed`] matching the current pool when `pipeline` is `true`.
  #[allow(clippy::too_many_arguments)]
  pub fn prove_incremental(
    &self,
    record: &Execution<B>,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    layout: &streaming::BatchLayout,
    retention: V7Retention,
    pipeline: bool,
  ) -> Result<V7IncrementalRun, String>
  where
    Self: Sync,
    B: Sync,
    B::Element: Sync,
  {
    let feed = pipeline.then(ShardFeed::matching_current).transpose()?;
    self.prove_incremental_fed(
      record,
      entry,
      args,
      output,
      layout,
      retention,
      true,
      feed.as_ref(),
    )
  }

  /// Verify a single-shard Protocol `v7` pinned proof, enforcing Aiur
  /// preamble, row/lookup-budget, fixed-table, sharp `max_log_degree`, and
  /// CertiFRI's linear `(kCol + kOpen) * 2^H` QROM-Q1 tensor-PCS invariants.
  pub fn verify(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    proof: &V7BatchProof,
  ) -> Result<(), String> {
    let linear_cap =
      v7_linear_tensor_cap(self.system.config.log_blowup()).ok_or_else(|| {
        format!(
          "unsupported Protocol v7 log_blowup {}: expected 3 (inner) or 4 (EP1)",
          self.system.config.log_blowup()
        )
      })?;
    self.verify_with_htensor_cap(entry, args, output, proof, linear_cap)
  }

  /// Verify a single-shard Protocol `v7` pinned proof with an explicit
  /// linear tensor-PCS cap (always intersected with CertiFRI's proved QROM-Q1
  /// budget `2^33` inner / `2^32` EP1).
  pub fn verify_with_htensor_cap(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    proof: &V7BatchProof,
    max_linear_tensor_cap: u128,
  ) -> Result<(), String> {
    if proof.preamble.headers.len() != 1
      || proof.proofs.len() != 1
      || !proof.preamble.messages.is_empty()
      || proof.pinned.len() != 1
    {
      return Err(
        "v7 single-shard proof must have 1 shard, 1 pin table, and no messages"
          .into(),
      );
    }
    let claim = self.claim(entry, args, output)?;
    validate_v7_preamble_with_admission(
      &self.system,
      self.admission(),
      self.system.config.min_log_degree(),
      &[claim.as_slice()],
      &proof.preamble,
      false,
      max_linear_tensor_cap,
    )?;
    self
      .system
      .verify_one_shard(&[claim.as_slice()], proof)
      .map_err(|err| format!("v7 verify failed: {err:?}"))
  }

  /// Prove a multi-shard Protocol `v7` pinned batch (`shards`: `(claims, witness)`).
  pub fn prove_batch(
    &self,
    shards: Vec<(Vec<Vec<Val>>, SystemWitness<Val>)>,
  ) -> V7BatchProof {
    #[cfg(feature = "cuda")]
    if let Some((cuda_system, cuda_key)) = &self.cuda {
      let inputs: Vec<ShardInput<multi_stark::cuda::CudaGoldilocksV7Config>> =
        shards
          .into_iter()
          .map(|(claims, witness)| ShardInput { claims, witness })
          .collect();
      let cuda_proof = cuda_system.prove_batch(cuda_key, inputs, vec![]);
      return multi_stark::cuda::v7_pcs::cuda_v7_batch_proof_into_cpu(
        cuda_proof,
      );
    }
    let inputs: Vec<ShardInput<GoldilocksBlake2b512V7Config>> = shards
      .into_iter()
      .map(|(claims, witness)| ShardInput { claims, witness })
      .collect();
    self.system.prove_batch(&self.key, inputs, vec![])
  }

  /// Verify a multi-shard Protocol `v7` pinned batch proof against the
  /// expected public `claims`, enforcing Aiur preamble invariants (exact
  /// claim match, strict `MEMSEG` boundary pairs, active fixed tables,
  /// sharp `max_log_degree`, weighted `MAX_BATCH_ROWS`, LogUp field-characteristic
  /// budget, v7 QROM-Q1 row budgets, and CertiFRI's linear `(kCol + kOpen) * 2^H`
  /// tensor-PCS budget).
  pub fn verify_batch(
    &self,
    claims: &[Vec<Val>],
    proof: &V7BatchProof,
  ) -> Result<(), String> {
    let linear_cap =
      v7_linear_tensor_cap(self.system.config.log_blowup()).ok_or_else(|| {
        format!(
          "unsupported Protocol v7 log_blowup {}: expected 3 (inner) or 4 (EP1)",
          self.system.config.log_blowup()
        )
      })?;
    self.verify_batch_with_htensor_cap(claims, proof, linear_cap)
  }

  /// Verify a multi-shard Protocol `v7` pinned batch proof with an explicit
  /// linear tensor-PCS cap (always intersected with CertiFRI's proved QROM-Q1
  /// budget `2^33` inner / `2^32` EP1).
  pub fn verify_batch_with_htensor_cap(
    &self,
    claims: &[Vec<Val>],
    proof: &V7BatchProof,
    max_linear_tensor_cap: u128,
  ) -> Result<(), String> {
    if proof.preamble.headers.len() != proof.proofs.len()
      || proof.pinned.len() != proof.preamble.headers.len()
    {
      return Err("invalid batch shard count".into());
    }
    validate_v7_preamble_with_admission(
      &self.system,
      self.admission(),
      self.system.config.min_log_degree(),
      claims,
      &proof.preamble,
      false,
      max_linear_tensor_cap,
    )?;
    let claim_slices: Vec<&[Val]> = claims.iter().map(Vec::as_slice).collect();
    self
      .system
      .verify_batch_statement(&claim_slices, &proof.preamble.messages, proof)
      .map_err(|err| format!("v7 batch verify failed: {err:?}"))
  }
}

/// Protocol `v7-zk` (zero-knowledge 128-bit QROM-Q1, `Goldilocks^5` +
/// `64 B` keyed `BLAKE2b-512` leaf salts + `W_R = 8` randomizer + Stage-1
/// pinning) backend for an Aiur [`TracePlan`].
pub struct V7ZkBackend<'p, 'a, B: WitnessField = PrimeField> {
  plan: Shared<'p, TracePlan<'a, B>>,
  system: System<GoldilocksBlake2b512V7ZkConfig>,
  #[cfg(feature = "cuda")]
  cuda: Option<(
    System<multi_stark::cuda::CudaGoldilocksV7ZkConfig>,
    ProverKey<multi_stark::cuda::CudaGoldilocksV7ZkConfig>,
  )>,
  admission: std::sync::OnceLock<batch::SystemAdmission>,
  key: ProverKey<GoldilocksBlake2b512V7ZkConfig>,
  tables: Vec<tables::FixedTable>,
  rom: rom::Rom,
  lookup_plans: Vec<witness::LookupPlan>,
  member_lookup_plans: Vec<witness::MemberLookupPlan>,
  circuit_chips: Vec<Vec<usize>>,
  circuit_lanes: Vec<usize>,
  members: Vec<Vec<usize>>,
  placements: Vec<grouping::Placement>,
  parameters: V7Parameters,
  device: Option<i32>,
}

// Match the hiding quotient domain used by multi-stark. A degree-three
// constraint needs four extension chunks here, versus two in transparent mode.
fn v7_zk_lde_cells(c: &Circuit<Val>, height: usize, blowup: u128) -> u128 {
  let quotient = v7_as_u128(EXTENSION_DEGREE_V7)
    .saturating_mul(v7_as_u128(c.quotient_degree_for(true)));
  let cols = v7_as_u128(c.main_width)
    .saturating_add(v7_as_u128(c.stage_2_width))
    .saturating_add(quotient);
  v7_as_u128(height)
    .saturating_mul(2)
    .saturating_mul(blowup)
    .saturating_mul(cols)
}

impl<'p, 'a, B: WitnessField> V7ZkBackend<'p, 'a, B> {
  /// Build a CPU Protocol `v7-zk` backend enforcing the 128-bit QROM-Q1 floor.
  pub fn new(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, None, true)
  }

  /// Build a Protocol `v7-zk` backend targeting an optional CUDA device
  /// (rejecting GPU requests in CPU-only builds and negative device indices).
  pub fn new_on_device(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, device, true)
  }

  /// Build a CPU Protocol `v7-zk` backend for verification (ignores GPU
  /// placement).
  pub fn for_verification(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, None, true)
  }

  /// Build a CPU Protocol `v7-zk` backend without enforcing the 128-bit PQ floor
  /// (for unit tests with small query counts / PoW). Never use in production.
  #[doc(hidden)]
  pub fn new_below_floor(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, None, false)
  }

  /// Build a Protocol `v7-zk` backend targeting an optional CUDA device
  /// without enforcing the 128-bit PQ floor (tests/diagnostics only).
  #[doc(hidden)]
  pub fn new_on_device_below_floor(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, device, false)
  }

  fn build(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
    device: Option<i32>,
    floor: bool,
  ) -> Result<Self, String> {
    validate_v7_device(device)?;
    if floor {
      parameters.check()?;
    } else if !stark_key::security::LOG_BLOWUP_RANGE
      .contains(&parameters.log_blowup)
      || parameters.num_queries == 0
      || !(1..=V7Parameters::MAX_SHAPE_LIMITS.max_log_arity)
        .contains(&parameters.max_log_arity)
      || parameters.log_final_poly_len
        > V7Parameters::MAX_SHAPE_LIMITS.max_log_final_poly_len
    {
      return Err(
        "expected log_blowup in 1..=4, positive num_queries, max_log_arity in 1..=4, and log_final_poly_len <= 8"
          .into(),
      );
    }
    let plan: Shared<'p, TracePlan<'a, B>> = plan.into();
    if plan.program.field.modulus() != Val::ORDER_U64 {
      return Err(
        "multi-stark v7-zk adapter requires the Goldilocks field".into(),
      );
    }
    let ext_degree = EXTENSION_DEGREE_V7;
    let max_log_deg = v7_effective_max_log_degree(
      Val::TWO_ADICITY - parameters.log_blowup - 1,
      parameters.log_blowup,
      true,
    )?;
    let _ = parameters
      .num_queries
      .checked_shl(u32::try_from(parameters.max_log_arity).unwrap_or(u32::MAX))
      .and_then(|q| q.checked_add(2 * ext_degree))
      .and_then(usize::checked_next_power_of_two)
      .ok_or("v7-zk num_queries overflows minimum trace height")?;
    let min_zk_log_deg = stark_key::security::min_zk_log_degree_for_arity(
      parameters.num_queries,
      ext_degree,
      parameters.max_log_arity,
    );
    let min_log_deg =
      min_zk_log_deg.max(if parameters.log_final_poly_len > 0 {
        parameters.log_final_poly_len + 1
      } else {
        0
      });
    if min_log_deg > max_log_deg {
      return Err(format!(
        "v7-zk min_log_degree ({min_log_deg}) exceeds max_log_degree ({max_log_deg})"
      ));
    }
    let min_height = 1usize << min_log_deg;
    let min_zk_height = 1usize << min_zk_log_deg;

    let rom = rom::Rom::new(&plan, RomLayout::Vectorized);
    let mut inputs = vec![];
    let mut names = vec![];
    let placements = grouping::build(&plan, &rom, &mut inputs, &mut names)?;
    let function_circuits = inputs.len();
    let tables = tables::fixed_tables(
      &plan,
      &mut inputs,
      &mut names,
      parameters.log_blowup,
      true,
      min_height,
      true,
    )?;
    rom.append_circuits(&mut inputs, &mut names, false)?;
    check_v7_inputs_before_system_new(
      &inputs,
      &names,
      parameters.log_blowup,
      true,
      min_zk_height,
    )?;

    let blowup = 1usize << parameters.log_blowup;
    #[cfg(feature = "cuda")]
    let cuda_inputs = device.is_some().then(|| inputs.clone());
    let config = build_v7_zk_config(parameters);
    let (mut system, key) = System::new(config, inputs);
    for circuit in &mut system.circuits {
      lookup_groups::retune_with_zk(circuit, blowup, ext_degree, true);
    }
    system.vk_digest_64 = compute_vk_digest_v7::<Val, ExtVal5>(
      &system.circuits,
      Blake2bDomain::V7ZkVerifyingKey,
    );
    system.vk_digest.copy_from_slice(&system.vk_digest_64[..32]);
    let effective_max_log_degree = v7_effective_max_log_degree(
      system.config.max_log_degree(),
      system.config.log_blowup(),
      true,
    )?;
    let budget = check_v7_admission(
      &system.circuits,
      &system.preprocessed_indices,
      effective_max_log_degree,
      system.config.log_blowup(),
      true,
      system.config.stage_1_pinning(),
    )?;
    let System {
      config,
      circuits,
      preprocessed_commit,
      preprocessed_indices,
      vk_digest,
      vk_digest_64,
    } = system;
    let system = System {
      config: config.with_batch_row_budget(budget),
      circuits,
      preprocessed_commit,
      preprocessed_indices,
      vk_digest,
      vk_digest_64,
    };
    #[cfg(feature = "cuda")]
    let cuda = match (device, cuda_inputs) {
      (Some(dev), Some(c_inputs)) => {
        let cuda_config = build_v7_zk_cuda_config(parameters, dev);
        let (mut cuda_system, cuda_key) = System::new(cuda_config, c_inputs);
        for circuit in &mut cuda_system.circuits {
          lookup_groups::retune_with_zk(circuit, blowup, ext_degree, true);
        }
        cuda_system.vk_digest_64 = compute_vk_digest_v7::<Val, ExtVal5>(
          &cuda_system.circuits,
          Blake2bDomain::V7ZkVerifyingKey,
        );
        cuda_system.vk_digest.copy_from_slice(&cuda_system.vk_digest_64[..32]);
        if cuda_system.vk_digest_64 != system.vk_digest_64
          || cuda_system.preprocessed_indices != system.preprocessed_indices
        {
          return Err(
            "v7-zk CUDA system vk_digest_64 or preprocessed_indices mismatch vs CPU"
              .into(),
          );
        }
        let System {
          config: cuda_cfg,
          circuits: cuda_circuits,
          preprocessed_commit: cuda_prep_commit,
          preprocessed_indices: cuda_prep_indices,
          vk_digest: cuda_vk_digest,
          vk_digest_64: cuda_vk_digest_64,
        } = cuda_system;
        let cuda_system = System {
          config: cuda_cfg.with_batch_row_budget(budget),
          circuits: cuda_circuits,
          preprocessed_commit: cuda_prep_commit,
          preprocessed_indices: cuda_prep_indices,
          vk_digest: cuda_vk_digest,
          vk_digest_64: cuda_vk_digest_64,
        };
        Some((cuda_system, cuda_key))
      },
      _ => None,
    };

    let lookup_plans = system
      .circuits
      .iter()
      .map(|circuit| witness::LookupPlan::compile(&circuit.graph))
      .collect::<Result<_, _>>()?;
    let member_lookup_plans =
      witness::compile_member_lookup_plans(&placements, &system.circuits)?;
    let mut circuit_chips = vec![vec![]; function_circuits];
    let mut circuit_lanes = vec![1usize; function_circuits];
    for (chip, placement) in placements.iter().enumerate() {
      circuit_chips[placement.circuit].push(chip);
      circuit_lanes[placement.circuit] = placement.lanes;
    }
    let mut members = vec![vec![]; function_circuits];
    for (function, &chip) in plan.members.iter().enumerate() {
      members[placements[chip].circuit].push(function);
    }

    Ok(Self {
      plan,
      system,
      #[cfg(feature = "cuda")]
      cuda,
      admission: std::sync::OnceLock::new(),
      key,
      tables,
      rom,
      lookup_plans,
      member_lookup_plans,
      circuit_chips,
      circuit_lanes,
      members,
      placements,
      parameters,
      device,
    })
  }

  fn admission(&self) -> &batch::SystemAdmission {
    self
      .admission
      .get_or_init(|| batch::analyze_system_admission(&self.system.circuits))
  }

  fn witness_view(&self) -> witness::WitnessView<'_, '_, B> {
    witness::WitnessView {
      plan: &self.plan,
      circuits: &self.system.circuits,
      tables: &self.tables,
      rom: &self.rom,
      lookup_plans: &self.lookup_plans,
      member_lookup_plans: &self.member_lookup_plans,
      circuit_chips: &self.circuit_chips,
      circuit_lanes: &self.circuit_lanes,
      members: &self.members,
      placements: &self.placements,
    }
  }

  pub const fn parameters(&self) -> V7Parameters {
    self.parameters
  }

  pub const fn device(&self) -> Option<i32> {
    self.device
  }

  pub const fn system(&self) -> &System<GoldilocksBlake2b512V7ZkConfig> {
    &self.system
  }

  pub const fn vk_digest_64(&self) -> [u8; 64] {
    self.system.vk_digest_64
  }

  /// Configured Protocol `v7-zk` batch row budget enforced by the verifier.
  pub fn row_budget(&self) -> Option<BatchRowBudget> {
    self.system.config.batch_row_budget()
  }

  pub fn min_log_degree(&self) -> usize {
    self.system.config.min_log_degree()
  }

  /// Effective Protocol `v7-zk` QROM-Q1 `max_log_degree` cap (`<= 24` inner,
  /// `<= 22` EP1).
  pub fn max_log_degree(&self) -> usize {
    v7_effective_max_log_degree(
      self.system.config.max_log_degree(),
      self.system.config.log_blowup(),
      true,
    )
    .unwrap_or(0)
  }

  fn check_shape(&self, active: &[bool], degrees: &[u8]) -> Result<(), String> {
    check_shape_for_with_weights(
      &self.system.circuits,
      Some(&self.admission().row_weights),
      self.max_log_degree(),
      self.min_log_degree(),
      active,
      degrees,
    )
  }

  pub fn claim(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
  ) -> Result<Vec<Val>, String> {
    build_claim(&self.plan, entry, args, output)
  }

  fn fixed_circuit(&self, ci: usize) -> bool {
    (self.members.len()..self.members.len() + self.tables.len()).contains(&ci)
  }

  /// Active row counts per circuit for `record` (in `self.system().circuits`
  /// order), after validating record shape.
  pub fn record_rows(
    &self,
    record: &Execution<B>,
  ) -> Result<Vec<usize>, String> {
    self.plan.validate_record_shape(record)?;
    let mut rows = self
      .members
      .iter()
      .enumerate()
      .map(|(ci, members)| {
        let logical = members.iter().try_fold(0usize, |n, &f| {
          n.checked_add(record.queries.tables[f].len())
            .ok_or_else(|| "v7-zk circuit row count overflow".to_owned())
        })?;
        Ok(logical.div_ceil(self.circuit_lanes[ci]))
      })
      .collect::<Result<Vec<_>, String>>()?;
    rows.extend(
      self
        .system
        .circuits
        .iter()
        .skip(rows.len())
        .take(self.tables.len())
        .map(|c| c.preprocessed_height),
    );
    rows.extend(self.rom.widths.iter().map(|&width| {
      self
        .rom
        .row_count_for_entries(width, record.memory.width_cells(width).len())
    }));
    Ok(rows)
  }

  fn precheck_record_shape(
    &self,
    record: &Execution<B>,
    min_active_height: usize,
  ) -> Result<(), String> {
    let rows = self.record_rows(record)?;
    let mut active = Vec::with_capacity(rows.len());
    let mut degrees = Vec::new();
    for (ci, &r) in rows.iter().enumerate() {
      if self.fixed_circuit(ci) {
        active.push(r != 0);
        if r != 0 {
          degrees.push(
            u8::try_from(r.ilog2())
              .map_err(|e| format!("v7-zk fixed trace height: {e}"))?,
          );
        }
      } else if r == 0 {
        active.push(false);
      } else {
        let h = v7_padded_height(r, min_active_height)?;
        active.push(true);
        degrees.push(
          u8::try_from(h.ilog2())
            .map_err(|e| format!("v7-zk trace height: {e}"))?,
        );
      }
    }
    self.check_shape(&active, &degrees)?;
    // Unsegmented `v7-zk` materializes doubled-height (`2 * H`) LDEs across
    // all active circuits simultaneously (Stage 1 + Stage 2 + Quotient). Reject
    // records whose combined LDE footprint exceeds both GPU VRAM and host RAM
    // cleanly before witness generation instead of triggering the OS OOM killer.
    let blowup = 1u128 << self.parameters.log_blowup;
    let mut total_zk_lde_bytes: u128 = 0;
    for (ci, &r) in rows.iter().enumerate() {
      if r == 0 {
        continue;
      }
      let h = if self.fixed_circuit(ci) {
        r
      } else {
        v7_padded_height(r, min_active_height)?
      };
      let c = &self.system.circuits[ci];
      let lde_cells = v7_zk_lde_cells(c, h, blowup);
      total_zk_lde_bytes =
        total_zk_lde_bytes.saturating_add(lde_cells.saturating_mul(8));
    }
    let gpu_vram: u128 = {
      #[cfg(feature = "cuda")]
      {
        self
          .device
          .and_then(V7Backend::<B>::device_total_vram_bytes)
          .map_or(0, u128::from)
      }
      #[cfg(not(feature = "cuda"))]
      {
        0
      }
    };
    if let Some(host_budget) = planning::default_budget() {
      let limit = u128::from(host_budget).max(gpu_vram);
      if total_zk_lde_bytes > limit {
        return Err(format!(
          "v7-zk unsegmented LDE footprint ({:.1} GiB) exceeds available memory ({:.1} GiB)",
          total_zk_lde_bytes as f64 / (1024.0 * 1024.0 * 1024.0),
          limit as f64 / (1024.0 * 1024.0 * 1024.0),
        ));
      }
    }
    Ok(())
  }

  pub fn generate(
    &self,
    record: &Execution<B>,
    entry: &str,
    args: &[B::Element],
  ) -> Result<SystemWitness<Val>, String> {
    let min_log_deg =
      self.min_log_degree().max(if self.parameters.log_final_poly_len > 0 {
        self.parameters.log_final_poly_len + 1
      } else {
        0
      });
    let min_height = 1usize << min_log_deg;
    self.precheck_record_shape(record, min_height)?;
    let witness = self.witness_view().generate_with_min_active_height::<true>(
      record,
      Some((entry, args)),
      min_height,
    )?;
    let (active, degrees) =
      trace_shape_for(&self.system.circuits, &witness.traces, &[])?;
    self.check_shape(&active, &degrees)?;
    Ok(witness)
  }

  /// Configure optional disk-backed LDE spilling on the CUDA Protocol `v7-zk`
  /// PCS (no-op on CPU builds or CPU-placed backends).
  pub fn set_spill_dir(&mut self, dir: Option<std::path::PathBuf>) {
    #[cfg(feature = "cuda")]
    if let Some((cuda_system, _)) = &mut self.cuda {
      cuda_system.config.set_spill_dir(dir);
    }
    #[cfg(not(feature = "cuda"))]
    let _ = dir;
  }

  /// Trim retained idle CUDA device memory pools when switching arenas on GPU.
  pub fn release_device_memory(&self) {
    #[cfg(feature = "cuda")]
    if self.cuda.is_some() {
      multi_stark::cuda::release_device_memory();
    }
  }

  /// Populate only stage-one main traces from `record` (skipping upfront host
  /// `LookupValues` materialization), padding every active dynamic circuit to
  /// at least `2^min_log_degree`. Pair with [`Self::prove_streaming`] or
  /// [`Self::prove_streaming_with_seed`].
  pub fn generate_stage_1(
    &self,
    record: &Execution<B>,
    entry: &str,
    args: &[B::Element],
  ) -> Result<Vec<RowMajorMatrix<Val>>, String> {
    let min_log_deg =
      self.min_log_degree().max(if self.parameters.log_final_poly_len > 0 {
        self.parameters.log_final_poly_len + 1
      } else {
        0
      });
    let min_height = 1usize << min_log_deg;
    self.precheck_record_shape(record, min_height)?;
    let witness = self.witness_view().generate_with_min_active_height::<false>(
      record,
      Some((entry, args)),
      min_height,
    )?;
    let (active, degrees) =
      trace_shape_for(&self.system.circuits, &witness.traces, &[])?;
    self.check_shape(&active, &degrees)?;
    Ok(witness.traces)
  }

  pub fn prove(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    witness: SystemWitness<Val>,
  ) -> Result<V7ZkBatchProof, String> {
    let claim = self.claim(entry, args, output)?;
    let (active, degrees) =
      trace_shape_for(&self.system.circuits, &witness.traces, &[])?;
    self.check_shape(&active, &degrees)?;
    if witness.lookups.len() != self.system.circuits.len() {
      return Err("wrong lookup witness count".into());
    }
    #[cfg(feature = "cuda")]
    if let Some((cuda_system, cuda_key)) = &self.cuda {
      let stage1 = cuda_system.prove_stage_1(witness);
      let cuda_proof = cuda_system
        .prove_one_shard(cuda_key, &[claim.as_slice()], stage1)
        .map_err(|err| format!("v7-zk CUDA prove failed: {err:?}"))?;
      let bytes = cuda_proof
        .to_bytes()
        .map_err(|err| format!("v7-zk CUDA proof encode: {err}"))?;
      return decode_v7_zk_batch_proof(&bytes)
        .map_err(|err| format!("v7-zk CUDA proof decode: {err}"));
    }
    let stage1 = self.system.prove_stage_1(witness);
    self
      .system
      .prove_one_shard(&self.key, &[claim.as_slice()], stage1)
      .map_err(|err| format!("v7-zk prove failed: {err:?}"))
  }

  /// Prove a Protocol `v7-zk` execution directly from stage-one main traces
  /// (`generate_stage_1`), avoiding upfront host lookup buffer allocation and
  /// enabling GPU-resident `v7_lookup_graph_scan` on CUDA.
  pub fn prove_streaming(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    traces: Vec<RowMajorMatrix<Val>>,
  ) -> Result<V7ZkBatchProof, String> {
    let claim = self.claim(entry, args, output)?;
    let (active, degrees) =
      trace_shape_for(&self.system.circuits, &traces, &[])?;
    self.check_shape(&active, &degrees)?;
    #[cfg(feature = "cuda")]
    if let Some((cuda_system, cuda_key)) = &self.cuda {
      let stage1 = cuda_system.prove_stage_1_streaming(traces);
      let cuda_proof = cuda_system
        .prove_one_shard(cuda_key, &[claim.as_slice()], stage1)
        .map_err(|err| format!("v7-zk CUDA streaming prove failed: {err:?}"))?;
      let bytes = cuda_proof
        .to_bytes()
        .map_err(|err| format!("v7-zk CUDA proof encode: {err}"))?;
      return decode_v7_zk_batch_proof(&bytes)
        .map_err(|err| format!("v7-zk CUDA proof decode: {err}"));
    }
    let witness = SystemWitness::from_stage_1(traces, &self.system);
    let stage1 = self.system.prove_stage_1(witness);
    self
      .system
      .prove_one_shard(&self.key, &[claim.as_slice()], stage1)
      .map_err(|err| format!("v7-zk streaming prove failed: {err:?}"))
  }

  /// Like [`Self::prove_streaming`], enforcing the 256-bit caller-supplied
  /// `zk_seed.len() >= 32` floor before proving.
  pub fn prove_streaming_with_seed(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    traces: Vec<RowMajorMatrix<Val>>,
    zk_seed: &[u8],
  ) -> Result<V7ZkBatchProof, String> {
    stark_key::security::check_v7_zk_seed(zk_seed)?;
    self.prove_streaming(entry, args, output, traces)
  }

  /// Prove a Protocol `v7-zk` execution after enforcing the 256-bit
  /// caller-provided `zk_seed.len() >= 32` entropy floor
  /// ([`stark_key::security::check_v7_zk_seed`]). Per-commitment `64 B` keyed
  /// `BLAKE2b-512` leaf salts and randomizer polynomials are drawn inside
  /// `multi-stark` from fresh OS CSPRNG seeds.
  pub fn prove_with_seed(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    witness: SystemWitness<Val>,
    zk_seed: &[u8],
  ) -> Result<V7ZkBatchProof, String> {
    stark_key::security::check_v7_zk_seed(zk_seed)?;
    self.prove(entry, args, output, witness)
  }

  /// Verify a single-shard Protocol `v7-zk` pinned proof, enforcing Aiur
  /// preamble, row/lookup-budget, fixed-table, sharp `max_log_degree`, and
  /// CertiFRI's linear `(kCol + kOpen) * 2^H` QROM-Q1 tensor-PCS invariants.
  pub fn verify(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    proof: &V7ZkBatchProof,
  ) -> Result<(), String> {
    let linear_cap =
      v7_linear_tensor_cap(self.system.config.log_blowup()).ok_or_else(|| {
        format!(
          "unsupported Protocol v7-zk log_blowup {}: expected 3 (inner) or 4 (EP1)",
          self.system.config.log_blowup()
        )
      })?;
    self.verify_with_htensor_cap(entry, args, output, proof, linear_cap)
  }

  /// Verify a single-shard Protocol `v7-zk` pinned proof with an explicit
  /// linear tensor-PCS cap (always intersected with CertiFRI's proved QROM-Q1
  /// budget `2^33` inner / `2^32` EP1).
  pub fn verify_with_htensor_cap(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    proof: &V7ZkBatchProof,
    max_linear_tensor_cap: u128,
  ) -> Result<(), String> {
    if proof.preamble.headers.len() != 1
      || proof.proofs.len() != 1
      || !proof.preamble.messages.is_empty()
      || proof.pinned.len() != 1
    {
      return Err(
        "v7-zk single-shard proof must have 1 shard, 1 pin table, and no messages"
          .into(),
      );
    }
    let claim = self.claim(entry, args, output)?;
    validate_v7_preamble_with_admission(
      &self.system,
      self.admission(),
      self.min_log_degree(),
      &[claim.as_slice()],
      &proof.preamble,
      false,
      max_linear_tensor_cap,
    )?;
    self
      .system
      .verify_one_shard(&[claim.as_slice()], proof)
      .map_err(|err| format!("v7-zk verify failed: {err:?}"))
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::trace::TracePlan;
  use crate::trace::stark::tests::fixture;
  use stark_key::security::{
    V7_EP1_LINEAR_TENSOR_CAP, V7_INNER_LINEAR_TENSOR_CAP,
  };

  #[test]
  fn v7_decoded_rectangular_items_charge_maximum_per_shard() {
    let len = 34;
    let limit = V7_ROUND_BUDGET / (2 * len);
    let check = |counts: [usize; 2], others| {
      check_decoded_rectangular_items(counts.into_iter(), others, len)
    };
    assert!(check([3, 1], limit - 6).is_ok());
    assert!(check([3, 1], limit - 5).is_err());
    assert!(check([1, 3], limit - 5).is_err());
    assert!(check([0, 0], limit - 2).is_ok());
    assert!(check([0, 0], limit - 1).is_err());
    assert!(check([1, 1], u128::MAX).is_err());
  }

  #[test]
  fn v7_fri_rounds_matches_multi_arity_schedule() {
    // 16-ary grid {20, 16, 12, 8}: exact 3 rounds (20->16->12->8).
    assert_eq!(v7_fri_rounds((1u64 << 20) | (1u64 << 16), 4, 8), 3);
    // With min_h = 2^9 (fixed table): 20->16->12->9->8 = 4 rounds.
    assert_eq!(
      v7_fri_rounds((1u64 << 20) | (1u64 << 16) | (1u64 << 9), 4, 8),
      4
    );
    // Adding an off-grid 2^19 breaks 20->16 into 20->19->16 = 5 rounds.
    assert_eq!(
      v7_fri_rounds(
        (1u64 << 20) | (1u64 << 19) | (1u64 << 16) | (1u64 << 9),
        4,
        8
      ),
      5
    );
    // Fixed-VK tables {20, 18, 17, 16, 12, 11, 9}: 7 rounds.
    let fixed_mask = (1u64 << 20)
      | (1u64 << 18)
      | (1u64 << 17)
      | (1u64 << 16)
      | (1u64 << 12)
      | (1u64 << 11)
      | (1u64 << 9);
    assert_eq!(v7_fri_rounds(fixed_mask, 4, 8), 7);
    // Binary mla=1, lfp=0 on 2^20: 20 rounds.
    assert_eq!(v7_fri_rounds(1u64 << 20, 1, 0), 20);
  }

  #[test]
  fn v7_default_parameters_clear_128bit_pq_floor() {
    // Retired non-contractive binary mla=1, lfp=0 presets are rejected fail-closed.
    assert!(V7Parameters::RETIRED_BINARY_LB3.check().is_err());
    assert!(V7Parameters::RETIRED_BINARY_LB4.check().is_err());
    assert_eq!(V7Parameters::INNER_DEFAULT, V7Parameters::default());
    V7Parameters::INNER_DEFAULT.check().unwrap();
    V7Parameters::INNER_LB4_DEFAULT.check().unwrap();
    V7Parameters::default().check().unwrap();
    V7Parameters::INNER_HIGH_ARITY_DEFAULT.check().unwrap();
    V7Parameters::INNER_ARITY16_DEFAULT.check().unwrap();
    V7Parameters::EP1_DEFAULT.check().unwrap();
    let weak = V7Parameters {
      log_blowup: 2,
      num_queries: 128,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 20,
      max_log_arity: 1,
      log_final_poly_len: 0,
    };
    assert!(weak.check().is_err());
    // Out-of-bounds FRI shapes must be rejected rather than accepted vacuously.
    let bad_arity =
      V7Parameters { max_log_arity: 4, ..V7Parameters::EP1_DEFAULT };
    assert!(bad_arity.check().is_err());
    let zero_arity =
      V7Parameters { max_log_arity: 0, ..V7Parameters::INNER_ARITY16_DEFAULT };
    assert!(zero_arity.check().is_err());
    let bad_final_poly =
      V7Parameters { log_final_poly_len: 9, ..V7Parameters::EP1_DEFAULT };
    assert!(bad_final_poly.check().is_err());
    // Binary shape limit rejects 8-ary EP1 parameters.
    assert!(
      V7Parameters::EP1_DEFAULT.check_with_shape(ShapeLimits::BINARY).is_err()
    );
    // Strict P1-2.3 parity: `cpow == 0` on all presets and exact `q == 136` on EP-1.
    assert!(
      V7Parameters {
        commit_proof_of_work_bits: 1,
        ..V7Parameters::INNER_ARITY16_DEFAULT
      }
      .check()
      .is_err()
    );
    assert!(
      V7Parameters {
        commit_proof_of_work_bits: 16,
        ..V7Parameters::INNER_ARITY16_DEFAULT
      }
      .check()
      .is_err()
    );
    let inner_lb4 = V7Parameters {
      log_blowup: 4,
      num_queries: stark_key::security::V7_INNER_LB4_NUM_QUERIES,
      ..V7Parameters::INNER_ARITY16_DEFAULT
    };
    inner_lb4.check().unwrap();
    assert!(
      V7Parameters { commit_proof_of_work_bits: 1, ..inner_lb4 }
        .check()
        .is_err()
    );
    assert!(
      V7Parameters { num_queries: 137, ..V7Parameters::EP1_DEFAULT }
        .check()
        .is_err()
    );
    assert!(
      V7Parameters {
        commit_proof_of_work_bits: 1,
        ..V7Parameters::EP1_DEFAULT
      }
      .check()
      .is_err()
    );
  }

  #[test]
  fn v7_and_v7_zk_prove_and_verify_aiur_program_on_cpu() {
    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let record = program.execute("root", vec![3]).expect("execute");

    // 1. Protocol v7 (binary inner style, Stage-1 pinned)
    let params = V7Parameters {
      log_blowup: 3,
      num_queries: 16,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 8,
      max_log_arity: 1,
      log_final_poly_len: 0,
    };
    let backend =
      V7Backend::new_below_floor(&plan, params).expect("v7 backend");
    assert_ne!(backend.vk_digest_64(), [0u8; 64]);
    assert_eq!(backend.system().vk_digest, backend.vk_digest_64()[..32]);
    let v7_budget = backend.row_budget().expect("v7 row budget configured");
    assert!(v7_budget.rows <= u128::from(MAX_BATCH_ROWS));
    assert!(v7_budget.lookup_rows > 0);
    let w = backend.generate(&record, "root", &[3]).expect("witness");
    let proof = backend.prove("root", &[3], &[9], w).expect("v7 prove");
    backend.verify("root", &[3], &[9], &proof).expect("v7 verify");
    // Wrong output claim must fail verification.
    assert!(backend.verify("root", &[3], &[8], &proof).is_err());
    // Overly tight htensor cap must fail verification.
    assert!(
      backend.verify_with_htensor_cap("root", &[3], &[9], &proof, 1).is_err()
    );

    // 2. Protocol v7-zk (8-ary EP1 style, 256-bit salted BLAKE2b-512, W_R = 8)
    let params_zk = V7Parameters {
      log_blowup: 4,
      num_queries: 16,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 8,
      max_log_arity: 3,
      log_final_poly_len: 2,
    };
    let zk =
      V7ZkBackend::new_below_floor(&plan, params_zk).expect("v7-zk backend");
    assert_ne!(zk.vk_digest_64(), [0u8; 64]);
    assert_eq!(zk.system().vk_digest, zk.vk_digest_64()[..32]);
    assert_ne!(zk.vk_digest_64(), backend.vk_digest_64());
    let zk_budget = zk.row_budget().expect("v7-zk row budget configured");
    assert!(zk_budget.rows <= u128::from(MAX_BATCH_ROWS));
    assert!(zk_budget.lookup_rows > 0);
    let w_zk = zk.generate(&record, "root", &[3]).expect("zk witness");
    let proof_zk = zk.prove("root", &[3], &[9], w_zk).expect("v7-zk prove");
    zk.verify("root", &[3], &[9], &proof_zk).expect("v7-zk verify");
    assert!(zk.verify("root", &[3], &[8], &proof_zk).is_err());
    assert!(
      zk.verify_with_htensor_cap("root", &[3], &[9], &proof_zk, 1).is_err()
    );
  }

  fn fast_v7_params() -> V7Parameters {
    V7Parameters {
      log_blowup: 3,
      num_queries: 4,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 1,
      log_final_poly_len: 0,
    }
  }

  fn zero_residual_witness(
    system: &System<GoldilocksBlake2b512V7Config>,
    include_fixed_tables: bool,
  ) -> SystemWitness<Val> {
    let mut traces = Vec::with_capacity(system.circuits.len());
    let mut lookups = Vec::with_capacity(system.circuits.len());
    for (ci, circuit) in system.circuits.iter().enumerate() {
      let height = if ci == 0 {
        1
      } else if include_fixed_tables && circuit.preprocessed_height != 0 {
        circuit.preprocessed_height
      } else {
        0
      };
      traces.push(RowMajorMatrix::new(
        vec![Val::ZERO; height * circuit.main_width],
        circuit.main_width,
      ));
      let widths: Vec<usize> =
        circuit.graph.lookups.iter().map(|l| l.args.len()).collect();
      lookups
        .push(multi_stark::lookup::LookupValues::shape_only(height, &widths));
    }
    SystemWitness { traces, lookups }
  }

  /// ROM-free Aiur fixture (`leaf(x) = square(x)` with a fixed table and zero
  /// `<ROM:w>` circuits), safe for multi-shard batches with `messages = []`.
  fn rom_free_fixture()
  -> (crate::bytecode::CheckedProgram, crate::trace::TraceArtifact) {
    use serde_json::json;
    let f = || json!({"kind":"field"});
    let v = |i: usize| json!({"var":i});
    let k = |x: u64| json!({"const":x});
    let program: crate::Program = serde_json::from_value(json!({
      "version": 1,
      "modulus": Val::ORDER_U64,
      "enums": [],
      "functions": [
        {
          "name": "leaf",
          "params": [f()],
          "result": f(),
          "registers": 2,
          "code": [
            {"op": "call", "function": 1, "args": [0], "dest": [1]},
            {"op": "ret", "value": [1]}
          ]
        }
      ],
      "maps": [
        {"name": "square", "params": [f()], "result": f(), "input": 0, "output": 1}
      ],
      "tables": [
        {"name": "xs", "type": {"kind": "tuple", "items": [f()]}, "rows": [[2], [3], [4]]},
        {"name": "ys", "type": f(), "rows": [[4], [9], [16]]}
      ],
      "entries": [
        {"name": "leaf", "function": 0, "inputs": [f()], "output": f()}
      ]
    }))
    .unwrap();
    let artifact = crate::trace::tests::raw_artifact(json!({
      "version": 1,
      "modulus": Val::ORDER_U64,
      "functions": [
        {
          "name": "leaf",
          "chip": "leaf",
          "witnesses": 2,
          "inputs": [0],
          "output": [1],
          "steps": [
            {
              "guard": k(1),
              "action": {"op": "call", "name": "square", "args": [v(0)], "dest": [1]}
            }
          ],
          "writes": [
            {"column": 0, "source": 0, "guard": k(1)},
            {"column": 1, "source": 1, "guard": k(1)}
          ]
        }
      ],
      "chips": [
        {
          "name": "leaf",
          "width": 2,
          "inputs": [0],
          "output": [v(1)],
          "constraints": [],
          "memory": [],
          "sends": [
            {"channel": "square", "args": [v(0)], "result": [1], "enable": k(1)}
          ]
        }
      ]
    }));
    (program.check().unwrap(), artifact)
  }

  #[test]
  fn v7_verify_batch_roundtrip_and_rejects_wrong_claims() {
    // 1. ROM-free program: multi-shard batch verification is sound and enforces
    // exact claims, ordering, shard count, and htensor cap.
    let (program, artifact) = rom_free_fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let backend =
      V7Backend::new_below_floor(&plan, fast_v7_params()).expect("v7 backend");
    assert!(
      !batch::has_unsegmented_rom(&backend.system().circuits),
      "rom_free_fixture must have no unsegmented ROM circuits"
    );

    let rec1 = program.execute("leaf", vec![3]).expect("execute leaf(3)");
    let rec2 = program.execute("leaf", vec![2]).expect("execute leaf(2)");
    let w1 = backend.generate(&rec1, "leaf", &[3]).expect("witness 1");
    let w2 = backend.generate(&rec2, "leaf", &[2]).expect("witness 2");
    let c1 = backend.claim("leaf", &[3], &[9]).expect("claim 1");
    let c2 = backend.claim("leaf", &[2], &[4]).expect("claim 2");
    let wrong = backend.claim("leaf", &[3], &[8]).expect("wrong claim");

    let proof =
      backend.prove_batch(vec![(vec![c1.clone()], w1), (vec![c2.clone()], w2)]);

    // Positive: matching expected claims pass.
    backend
      .verify_batch(&[c1.clone(), c2.clone()], &proof)
      .expect("valid 2-shard v7 batch on ROM-free program");

    // Negative: wrong claim value, wrong order, or wrong count must fail.
    let err = backend
      .verify_batch(&[wrong, c2.clone()], &proof)
      .expect_err("wrong claim must be rejected");
    assert!(err.contains("claims mismatch"), "unexpected err: {err}");
    assert!(backend.verify_batch(&[c2.clone(), c1.clone()], &proof).is_err());
    assert!(backend.verify_batch(std::slice::from_ref(&c1), &proof).is_err());
    assert!(backend.verify_batch(&[], &proof).is_err());
    assert!(
      backend.verify_batch_with_htensor_cap(&[c1, c2], &proof, 1).is_err()
    );

    // 2. Program with unsegmented `<ROM:1>` (`fixture()`): single-shard batch
    // passes, while any multi-shard batch (even with honest witnesses) fails
    // closed.
    let (rom_program, rom_artifact) = fixture();
    let rom_plan =
      TracePlan::new(&rom_program, crate::trace::tests::activate(rom_artifact))
        .expect("rom trace plan");
    let rom_backend = V7Backend::new_below_floor(&rom_plan, fast_v7_params())
      .expect("rom v7 backend");
    assert!(batch::has_unsegmented_rom(&rom_backend.system().circuits));
    let r1 = rom_program.execute("root", vec![3]).expect("execute root(3)");
    let r2 = rom_program.execute("root", vec![2]).expect("execute root(2)");
    let rw1 = rom_backend.generate(&r1, "root", &[3]).expect("rom witness 1");
    let rw2 = rom_backend.generate(&r2, "root", &[2]).expect("rom witness 2");
    let rc1 = rom_backend.claim("root", &[3], &[9]).expect("rom claim 1");
    let rc2 = rom_backend.claim("root", &[2], &[4]).expect("rom claim 2");

    let single_proof =
      rom_backend.prove_batch(vec![(vec![rc1.clone()], rw1.clone())]);
    rom_backend
      .verify_batch(std::slice::from_ref(&rc1), &single_proof)
      .expect("1-shard v7 batch on unsegmented ROM must pass");

    let two_shard_proof = rom_backend
      .prove_batch(vec![(vec![rc1.clone()], rw1), (vec![rc2.clone()], rw2)]);
    let err = rom_backend
      .verify_batch(&[rc1, rc2], &two_shard_proof)
      .expect_err("2-shard v7 batch on unsegmented ROM must fail closed");
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "unexpected err: {err}"
    );
  }

  #[test]
  fn v7_verify_batch_rejects_two_shard_rom_equivocation_forgery() {
    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let backend =
      V7Backend::new_below_floor(&plan, fast_v7_params()).expect("v7 backend");
    assert!(
      batch::has_unsegmented_rom(&backend.system().circuits),
      "fixture V7Backend must contain an unsegmented <ROM:1> circuit"
    );
    let rom_ci = backend
      .system()
      .circuits
      .iter()
      .position(|c| {
        batch::circuit_rom_width(c).is_some()
          && batch::circuit_memseg_width(c).is_none()
      })
      .expect("unsegmented <ROM:1> circuit");

    // Honest execution: `root(3) = 9`.
    let rec = program.execute("root", vec![3]).expect("execute root(3)");
    assert_eq!(rec.output, vec![9]);
    let honest_witness =
      backend.generate(&rec, "root", &[3]).expect("honest witness");

    // Reconstruct redteam-beta's exact 2-shard ROM-equivocation forgery for
    // the false claim `root(3) = 999`:
    // - Shard 0 (`claims = [root(3) = 999]`): `root` row has `r3 = 999`,
    //   pushing `[ROM, 1, 0, 9]` and `[ROM, 1, 0, 999]`; `leaf` + `square`
    //   handle `(3, 9)`; `<ROM:1>` row 0 (`base_addr = 0`, `count_0 = 1`,
    //   `payload_0 = 9`) pulls `[ROM, 1, 0, 9]`. Residual = `+[ROM, 1, 0, 999]`.
    // - Shard 1 (`claims = []`): `root`/`leaf` inactive; `square` active with
    //   all counts = 0; `<ROM:1>` row 0 (`base_addr = 0`, `count_0 = 1`,
    //   `payload_0 = 999`) pulls `[ROM, 1, 0, 999]`. Residual = `-[ROM, 1, 0, 999]`.
    let forged_claim =
      backend.claim("root", &[3], &[999]).expect("forged claim");
    let mut shard0_traces = honest_witness.traces;
    assert_eq!(shard0_traces[0].values[3], Val::from_u64(9));
    shard0_traces[0].values[3] = Val::from_u64(999);
    assert_eq!(shard0_traces[rom_ci].values[0], Val::ZERO);
    assert_eq!(shard0_traces[rom_ci].values[1], Val::from_u64(2));
    assert_eq!(shard0_traces[rom_ci].values[2], Val::ONE);
    assert_eq!(shard0_traces[rom_ci].values[3], Val::from_u64(9));
    shard0_traces[rom_ci].values[1] = Val::ONE;
    let shard0_witness =
      SystemWitness::from_stage_1(shard0_traces, backend.system());

    let mut shard1_traces = Vec::with_capacity(backend.system().circuits.len());
    for (ci, circuit) in backend.system().circuits.iter().enumerate() {
      if ci == rom_ci {
        let mut row = Val::zero_vec(circuit.main_width);
        row[0] = Val::ZERO; // base_addr = 0
        row[1] = Val::ONE; // count_0 = 1
        row[2] = Val::ONE; // active_0 = 1
        row[3] = Val::from_u64(999); // forged payload_0 = 999
        shard1_traces.push(RowMajorMatrix::new(row, circuit.main_width));
      } else if circuit.preprocessed_height != 0 {
        shard1_traces.push(RowMajorMatrix::new(
          Val::zero_vec(circuit.preprocessed_height * circuit.main_width),
          circuit.main_width,
        ));
      } else {
        shard1_traces.push(RowMajorMatrix::new(vec![], circuit.main_width));
      }
    }
    let shard1_witness =
      SystemWitness::from_stage_1(shard1_traces, backend.system());

    let forged_proof = backend.system.prove_batch(
      &backend.key,
      vec![
        ShardInput {
          claims: vec![forged_claim.clone()],
          witness: shard0_witness,
        },
        ShardInput { claims: vec![], witness: shard1_witness },
      ],
      vec![],
    );

    // Confirm the forgery is cryptographically valid at the raw multi-stark
    // layer (passes AIR, FRI, Stage-1 pinning, and global LogUp balance).
    backend
      .system
      .verify_batch(&forged_proof)
      .expect("raw multi-stark accepts 2-shard ROM-equivocation forgery");

    // `V7Backend::verify_batch` MUST reject it fail-closed.
    let err = backend
      .verify_batch(&[forged_claim], &forged_proof)
      .expect_err("2-shard ROM-equivocation forgery must be rejected");
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "unexpected err: {err}"
    );
  }

  /// Regression test for Alpha-8 on Protocol v7: a `WideStage`-style
  /// preprocessed (`preprocessed_height > 0`) unsegmented `<ROM:1>` circuit
  /// with pull multiplicity `Node::Sub(Const(0), Var(0))` (`0 - mult`) and no
  /// `MEMSEG = 16` passes `validate_v7_preamble_with` on 1 shard and is
  /// rejected fail-closed on 2 shards.
  #[test]
  fn v7_preamble_rejects_multi_shard_on_wide_stage_preprocessed_sub_zero_rom() {
    use multi_stark::{expr::Expr, graph::Node, lookup::Lookup};

    let prep = RowMajorMatrix::new(
      vec![Val::ZERO, Val::ONE, Val::from_u64(2), Val::from_u64(3)],
      1,
    );
    let wide_rom = CircuitInputs {
      main_width: 2,
      preprocessed: Some(prep),
      constraints: vec![],
      lookups: vec![Lookup::push(
        Expr::constant(Val::ZERO) - Expr::main(0),
        vec![
          Expr::constant(Val::from_u64(ROM)),
          Expr::constant(Val::ONE),
          Expr::preprocessed(0),
          Expr::main(1),
        ],
      )],
      ..Default::default()
    };
    let params = fast_v7_params();
    let config =
      GoldilocksBlake2b512V7Config::new(params.commitment(), params.fri());
    let (mut system, key) = System::new(config, vec![wide_rom]);
    let rom_circuit = &system.circuits[0];
    assert_eq!(rom_circuit.preprocessed_height, 4);
    assert_eq!(batch::circuit_rom_width(rom_circuit), None);
    assert_eq!(batch::circuit_memseg_width(rom_circuit), None);
    assert!(batch::circuit_has_unsegmented_rom_pull(rom_circuit));
    assert!(batch::has_unsegmented_rom(&system.circuits));

    let w = SystemWitness::from_stage_1(
      vec![RowMajorMatrix::new(Val::zero_vec(4 * 2), 2)],
      &system,
    );
    let empty_claims: Vec<Vec<Val>> = vec![];

    // 1-shard proof passes `validate_v7_preamble_with`.
    let one_shard = system.prove_batch(
      &key,
      vec![ShardInput { claims: vec![], witness: w.clone() }],
      vec![],
    );
    validate_v7_preamble_with(
      &system,
      0,
      &empty_claims,
      &one_shard.preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect("1-shard WideStage unsegmented ROM must pass v7 preamble check");

    // 2-shard proof passes raw `system.verify_batch` but MUST fail closed in
    // `validate_v7_preamble_with`.
    let two_shard = system.prove_batch(
      &key,
      vec![
        ShardInput { claims: vec![], witness: w.clone() },
        ShardInput { claims: vec![], witness: w },
      ],
      vec![],
    );
    system
      .verify_batch(&two_shard)
      .expect("raw multi-stark accepts 2-shard WideStage ROM");
    let err = validate_v7_preamble_with(
      &system,
      0,
      &empty_claims,
      &two_shard.preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("2-shard WideStage unsegmented ROM must fail closed in v7");
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "unexpected err: {err}"
    );

    // Also test an explicit unfolded `Node::Sub(Const(0), Var(0))` graph node
    // (as in a deserialized key where `0 - mult` was not folded to `Neg`).
    {
      use multi_stark::graph::NodeId;
      let g = &mut system.circuits[0].graph;
      let var_id = match g.nodes[g.lookups[0].multiplicity.0 as usize] {
        Node::Neg(inner) => inner,
        other => panic!("expected Neg(var) from 0 - main(0), got {other:?}"),
      };
      let zero_id = NodeId(u32::try_from(g.nodes.len()).unwrap());
      g.nodes.push(Node::Const(Val::ZERO));
      let sub_id = NodeId(u32::try_from(g.nodes.len()).unwrap());
      g.nodes.push(Node::Sub(zero_id, var_id));
      g.lookups[0].multiplicity = sub_id;
    }
    assert!(matches!(
      system.circuits[0].graph.nodes
        [system.circuits[0].graph.lookups[0].multiplicity.0 as usize],
      Node::Sub(z, _) if matches!(system.circuits[0].graph.nodes[z.0 as usize], Node::Const(c) if c == Val::ZERO)
    ));
    assert_eq!(batch::circuit_rom_width(&system.circuits[0]), None);
    assert!(batch::circuit_has_unsegmented_rom_pull(&system.circuits[0]));
    validate_v7_preamble_with(
      &system,
      0,
      &empty_claims,
      &one_shard.preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect("1-shard unfolded Sub(0, mult) WideStage ROM must pass in v7");
    let err = validate_v7_preamble_with(
      &system,
      0,
      &empty_claims,
      &two_shard.preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("2-shard unfolded Sub(0, mult) WideStage ROM must fail in v7");
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "unexpected err: {err}"
    );
  }

  /// Regression test for Finding 17B in Protocol v7: `Periodic.Compact.circuit`
  /// and `SingleCircuit.pack` preprocessed circuits with `Main`-dependent
  /// lookup args are accepted on 1 shard and rejected on 2 shards, while a
  /// read-only fixed map table remains accepted on 2 shards.
  #[test]
  fn v7_periodic_compact_and_single_circuit_reject_multi_shard_while_fixed_map_passes()
   {
    use multi_stark::{
      batch::ShardInput,
      expr::Expr,
      lookup::Lookup,
      p3_field::PrimeCharacteristicRing,
      p3_matrix::dense::RowMajorMatrix,
      system::{CircuitInputs, System, SystemWitness},
    };

    let params = fast_v7_params();
    let empty_claims: Vec<Vec<Val>> = vec![];

    // 1. Periodic.Compact-style circuit (height = 8, Main arg in lookup).
    let mut compact_prep = Val::zero_vec(8 * 4);
    for row in 0..8usize {
      compact_prep[row * 4] = Val::ONE;
      compact_prep[row * 4 + 2] = Val::from_u64(ROM);
      compact_prep[row * 4 + 3] = Val::from_usize(row);
    }
    let compact_circuit = CircuitInputs {
      main_width: 2,
      preprocessed: Some(RowMajorMatrix::new(compact_prep, 4)),
      constraints: vec![],
      lookups: vec![Lookup::push(
        Expr::constant(Val::ZERO) - Expr::preprocessed(0) * Expr::main(0),
        vec![Expr::preprocessed(2), Expr::preprocessed(3), Expr::main(1)],
      )],
      ..Default::default()
    };
    let (compact_sys, compact_pk) = System::new(
      GoldilocksBlake2b512V7Config::new(params.commitment(), params.fri()),
      vec![compact_circuit],
    );
    assert!(batch::has_unsegmented_rom(&compact_sys.circuits));
    let cw = SystemWitness::from_stage_1(
      vec![RowMajorMatrix::new(Val::zero_vec(8 * 2), 2)],
      &compact_sys,
    );
    let compact_1 = compact_sys.prove_batch(
      &compact_pk,
      vec![ShardInput { claims: vec![], witness: cw.clone() }],
      vec![],
    );
    validate_v7_preamble_with(
      &compact_sys,
      0,
      &empty_claims,
      &compact_1.preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect("1-shard Periodic.Compact circuit must pass in v7");
    let compact_2 = compact_sys.prove_batch(
      &compact_pk,
      vec![
        ShardInput { claims: vec![], witness: cw.clone() },
        ShardInput { claims: vec![], witness: cw },
      ],
      vec![],
    );
    let err = validate_v7_preamble_with(
      &compact_sys,
      0,
      &empty_claims,
      &compact_2.preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("2-shard Periodic.Compact circuit must fail in v7");
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "unexpected err: {err}"
    );

    // 2. Read-only fixed map table (height = 256, args purely Const/Preprocessed)
    //    must still pass 2-shard v7 preamble validation.
    let mut table_prep = Vec::with_capacity(256 * 2);
    for row in 0..256usize {
      table_prep.push(Val::from_usize(row));
      table_prep.push(Val::from_usize((row * row) & 0xff));
    }
    let fixed_map = CircuitInputs {
      main_width: 1,
      preprocessed: Some(RowMajorMatrix::new(table_prep, 2)),
      constraints: vec![],
      lookups: vec![Lookup::pull(
        Expr::main(0),
        vec![
          Expr::constant(Val::from_u64(3)),
          Expr::preprocessed(0),
          Expr::preprocessed(1),
        ],
      )],
      ..Default::default()
    };
    let (table_sys, table_pk) = System::new(
      GoldilocksBlake2b512V7Config::new(params.commitment(), params.fri()),
      vec![fixed_map],
    );
    assert!(!batch::has_unsegmented_rom(&table_sys.circuits));
    let tw = SystemWitness::from_stage_1(
      vec![RowMajorMatrix::new(Val::zero_vec(256), 1)],
      &table_sys,
    );
    let table_2 = table_sys.prove_batch(
      &table_pk,
      vec![
        ShardInput { claims: vec![], witness: tw.clone() },
        ShardInput { claims: vec![], witness: tw },
      ],
      vec![],
    );
    validate_v7_preamble_with(
      &table_sys,
      0,
      &empty_claims,
      &table_2.preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect("2-shard read-only fixed map table must pass in v7");
  }

  #[test]
  fn v7_verify_batch_rejects_forged_messages_and_arbitrary_claims() {
    use multi_stark::batch::BatchMessage;

    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let backend =
      V7Backend::new_below_floor(&plan, fast_v7_params()).expect("v7 backend");

    // Construct a REAL cryptographically valid proof forging an arbitrary
    // false claim `root(3) = 999` by cancelling it with `messages = [(c, -1)]`
    // against a trivial 0-residual shard (Finding 6A PoC).
    let forged_claim =
      backend.claim("root", &[3], &[999]).expect("forged claim");
    let zero_witness = zero_residual_witness(backend.system(), true);
    let forged_proof = backend.system.prove_batch(
      &backend.key,
      vec![ShardInput {
        claims: vec![forged_claim.clone()],
        witness: zero_witness,
      }],
      vec![BatchMessage {
        args: forged_claim.clone(),
        multiplicity: -Val::ONE,
      }],
    );

    // Raw multi-stark accepts this forged proof because it leaves preamble
    // claims and messages to the caller.
    backend
      .system
      .verify_batch(&forged_proof)
      .expect("raw multi-stark accepts self-cancelling forged batch");

    // V7Backend::verify_batch MUST reject it even when expected claims match
    // `headers[0].claims`.
    let err = backend
      .verify_batch(std::slice::from_ref(&forged_claim), &forged_proof)
      .expect_err("forged messages = [(c, -1)] must be rejected");
    assert!(
      err.contains("unpaired memory boundaries")
        || err.contains("too many memory boundary messages")
        || err.contains("invalid memory boundary message"),
      "unexpected err: {err}"
    );

    // Paired forged messages `[(c, -1), (c, +1)]` must also be rejected.
    let zero_witness_2 = zero_residual_witness(backend.system(), true);
    let paired_forged = backend.system.prove_batch(
      &backend.key,
      vec![ShardInput { claims: vec![], witness: zero_witness_2 }],
      vec![
        BatchMessage { args: forged_claim.clone(), multiplicity: -Val::ONE },
        BatchMessage { args: forged_claim, multiplicity: Val::ONE },
      ],
    );
    backend
      .system
      .verify_batch(&paired_forged)
      .expect("raw multi-stark accepts paired cancelling messages");
    let err = backend
      .verify_batch(&[], &paired_forged)
      .expect_err("paired non-MEMSEG messages must be rejected");
    assert!(
      err.contains("too many memory boundary messages")
        || err.contains("invalid memory boundary message"),
      "unexpected err: {err}"
    );

    // Paired MEMSEG-shaped messages on a non-segmented v7 system (rom_widths
    // empty) must also be rejected.
    let mut memseg_preamble = forged_proof.preamble.clone();
    memseg_preamble.headers[0].claims.clear();
    memseg_preamble.messages = vec![
      BatchMessage {
        args: vec![Val::from_u64(MEMSEG), Val::from_u64(1), Val::ZERO],
        multiplicity: -Val::ONE,
      },
      BatchMessage {
        args: vec![Val::from_u64(MEMSEG), Val::from_u64(1), Val::ONE],
        multiplicity: Val::ONE,
      },
    ];
    let err = validate_v7_preamble_with(
      backend.system(),
      0,
      &Vec::<Vec<Val>>::new(),
      &memseg_preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("MEMSEG messages on non-segmented system must be rejected");
    assert!(
      err.contains("too many memory boundary messages"),
      "unexpected err: {err}"
    );
  }

  #[test]
  fn v7_preamble_rejects_invalid_memseg_intervals_on_segmented_system() {
    use multi_stark::{batch::BatchMessage, expr::Expr, lookup::Lookup};

    // Build a minimal v7 system containing a canonical scalar segmented
    // `<ROM:1>` circuit (`main_width = 4`, 1 ROM pull + 1 MEMSEG push +
    // 1 MEMSEG pull, matching `rom.rs:145-193`) to exercise strict MEMSEG
    // pair rules.
    let one_e = || Expr::constant(Val::ONE);
    let rom_input = CircuitInputs {
      main_width: 4, // [count, active, addr, payload_0]
      constraints: vec![
        Expr::main(1) * (Expr::main(1) - one_e()),
        Expr::main(0) * (one_e() - Expr::main(1)),
        Expr::IsTransition * Expr::main_next(1) * (Expr::main(1) - one_e()),
        Expr::IsTransition
          * Expr::main_next(1)
          * (Expr::main_next(2) - Expr::main(2) - one_e()),
      ],
      lookups: vec![
        Lookup::pull(
          Expr::main(0),
          vec![
            Expr::constant(Val::from_u64(ROM)),
            Expr::constant(Val::from_u64(1)),
            Expr::main(2),
            Expr::main(3),
          ],
        ),
        Lookup::push(
          Expr::main(1),
          vec![
            Expr::constant(Val::from_u64(MEMSEG)),
            Expr::constant(Val::from_u64(1)),
            Expr::main(2),
          ],
        ),
        Lookup::pull(
          Expr::main(1),
          vec![
            Expr::constant(Val::from_u64(MEMSEG)),
            Expr::constant(Val::from_u64(1)),
            Expr::main(2) + Expr::constant(Val::ONE),
          ],
        ),
      ],
      ..Default::default()
    };
    let params = fast_v7_params();
    let config =
      GoldilocksBlake2b512V7Config::new(params.commitment(), params.fri());
    let (system, key) = System::new(config, vec![rom_input]);
    let w = SystemWitness {
      traces: vec![RowMajorMatrix::new(vec![Val::ZERO; 4], 4)],
      lookups: vec![multi_stark::lookup::LookupValues::shape_only(
        1,
        &[4, 3, 3],
      )],
    };
    let base_proof = system.prove_batch(
      &key,
      vec![
        ShardInput { claims: vec![], witness: w.clone() },
        ShardInput { claims: vec![], witness: w },
      ],
      vec![],
    );
    let empty_claims: Vec<Vec<Val>> = vec![];

    let mk_pair = |width: u64, a: u64, b: u64| {
      [
        BatchMessage {
          args: vec![
            Val::from_u64(MEMSEG),
            Val::from_u64(width),
            Val::from_u64(a),
          ],
          multiplicity: -Val::ONE,
        },
        BatchMessage {
          args: vec![
            Val::from_u64(MEMSEG),
            Val::from_u64(width),
            Val::from_u64(b),
          ],
          multiplicity: Val::ONE,
        },
      ]
    };

    // Valid ordered, non-overlapping MEMSEG pairs pass preamble validation.
    let mut good = base_proof.preamble.clone();
    good.messages.extend(mk_pair(1, 0, 5));
    good.messages.extend(mk_pair(1, 5, 9));
    validate_v7_preamble_with(
      &system,
      0,
      &empty_claims,
      &good,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect("valid ordered non-overlapping MEMSEG pairs");

    // Overlapping intervals `[0, 5)` and `[4, 9)` rejected.
    let mut overlap = base_proof.preamble.clone();
    overlap.messages.extend(mk_pair(1, 0, 5));
    overlap.messages.extend(mk_pair(1, 4, 9));
    let err = validate_v7_preamble_with(
      &system,
      0,
      &empty_claims,
      &overlap,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("overlapping intervals must be rejected");
    assert!(err.contains("overlapping or unordered"), "unexpected err: {err}");

    // Empty / inverted interval `[5, 5)` rejected.
    let mut inverted = base_proof.preamble.clone();
    inverted.messages.extend(mk_pair(1, 5, 5));
    let err = validate_v7_preamble_with(
      &system,
      0,
      &empty_claims,
      &inverted,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("empty interval must be rejected");
    assert!(err.contains("empty or inverted"), "unexpected err: {err}");

    // Unknown ROM width `2` rejected.
    let mut bad_width = base_proof.preamble.clone();
    bad_width.messages.extend(mk_pair(2, 0, 5));
    let err = validate_v7_preamble_with(
      &system,
      0,
      &empty_claims,
      &bad_width,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("unknown ROM width must be rejected");
    assert!(err.contains("unknown ROM width"), "unexpected err: {err}");

    // Arbitrary non-MEMSEG message pair rejected.
    let mut forged = base_proof.preamble.clone();
    forged.messages.push(BatchMessage {
      args: vec![Val::from_u64(CALL), Val::from_u64(0), Val::from_u64(1)],
      multiplicity: -Val::ONE,
    });
    forged.messages.push(BatchMessage {
      args: vec![Val::from_u64(CALL), Val::from_u64(0), Val::from_u64(2)],
      multiplicity: Val::ONE,
    });
    let err = validate_v7_preamble_with(
      &system,
      0,
      &empty_claims,
      &forged,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("non-MEMSEG pair must be rejected");
    assert!(
      err.contains("invalid memory boundary message"),
      "unexpected err: {err}"
    );
  }

  #[test]
  fn v7_verify_batch_rejects_excessive_rows_shards_and_lookup_budget() {
    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let backend =
      V7Backend::new_below_floor(&plan, fast_v7_params()).expect("v7 backend");
    let record = program.execute("root", vec![3]).expect("execute");
    let w = backend.generate(&record, "root", &[3]).expect("witness");
    let claim = backend.claim("root", &[3], &[9]).expect("claim");
    let proof = backend.prove("root", &[3], &[9], w).expect("prove");

    // Build a segmented-ROM v7 backend for multi-shard row-bound checks so
    // `validate_v7_preamble_with` admits multi-shard preambles and exercises
    // the 2^39 unweighted and weighted row caps.
    let seg_backend =
      V7Backend::new_segmented_below_floor(&plan, fast_v7_params())
        .expect("segmented v7 backend");
    assert!(!batch::has_unsegmented_rom(&seg_backend.system().circuits));

    // 1. Under CDHZ25 (`MAX_V7_BATCH_SHARDS = 1_000`), 16385 shards are rejected
    // immediately by the shard cap before reaching `MAX_BATCH_ROWS` (2^39).
    let mut big_header = proof.preamble.headers[0].clone();
    big_header.claims.clear();
    // Set circuit 0 (function circuit, not fixed table) to max_log_degree = 25.
    assert_eq!(seg_backend.system().circuits[0].preprocessed_height, 0);
    assert!(big_header.active[0]);
    big_header.log_degrees[0] = 25;
    let over_rows_preamble = BatchPreamble {
      headers: vec![big_header.clone(); 16385],
      messages: vec![],
    };
    let empty_claims: Vec<Vec<Val>> = vec![];
    let err = validate_v7_preamble_with(
      seg_backend.system(),
      0,
      &empty_claims,
      &over_rows_preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("16385 shards must be rejected by CDHZ25 shard cap");
    assert!(
      err.contains("invalid batch shard count"),
      "unexpected err: {err}"
    );

    // 2. Exceeding CDHZ25 Fp^5 shard count (4097 > 4096) must be rejected.
    let mut small_header = proof.preamble.headers[0].clone();
    small_header.claims.clear();
    let over_shards_preamble = BatchPreamble {
      headers: vec![small_header; MAX_V7_BATCH_SHARDS + 1],
      messages: vec![],
    };
    let err = validate_v7_preamble_with(
      backend.system(),
      0,
      &empty_claims,
      &over_shards_preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("shard count 4097 > 4096 must be rejected on Fp^5");
    assert!(err.contains("invalid batch shard count"), "unexpected err: {err}");

    // 3. Zero shards must be rejected.
    let zero_shards_preamble =
      BatchPreamble { headers: vec![], messages: vec![] };
    let err = validate_v7_preamble_with(
      backend.system(),
      0,
      &empty_claims,
      &zero_shards_preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("0 shards must be rejected");
    assert!(err.contains("invalid batch shard count"), "unexpected err: {err}");

    // 4. Exceeding sharp v7 inner max_log_degree (26 > 25) must be rejected.
    let mut over_height_proof = proof.clone();
    over_height_proof.preamble.headers[0].log_degrees[0] = 26;
    let err = backend
      .verify_batch(std::slice::from_ref(&claim), &over_height_proof)
      .expect_err("log_degree > max_log_degree (25) must be rejected");
    assert!(err.contains("height cap"), "unexpected err: {err}");

    // 5. Also verify single-shard `V7Backend::verify` rejects exceeding row
    // cap / height cap.
    let err = backend
      .verify("root", &[3], &[9], &over_height_proof)
      .expect_err("single-shard verify must reject height > max_log_degree");
    assert!(err.contains("height cap"), "unexpected err: {err}");

    // 6. Weighted MAX_BATCH_ROWS (2^39): on fixture()'s segmented vectorized
    // `<ROM:1>` circuit (weight K = rom_lanes(1) > 1), a shard count whose
    // unweighted rows stay strictly below 2^39 while weighted rows exceed 2^39
    // must still be rejected.
    let rom_ci = seg_backend
      .system()
      .circuits
      .iter()
      .position(|c| batch::circuit_row_weight(c) > 1)
      .expect("fixture has a vectorized ROM circuit with weight > 1");
    let rom_weight =
      batch::circuit_row_weight(&seg_backend.system().circuits[rom_ci]);
    let rom_active_pos = proof.preamble.headers[0].active[..rom_ci]
      .iter()
      .filter(|&&on| on)
      .count();
    assert!(proof.preamble.headers[0].active[rom_ci]);
    let mut rom_header = proof.preamble.headers[0].clone();
    rom_header.claims.clear();
    rom_header.log_degrees[rom_active_pos] = 25;
    let shards_over_weighted = usize::try_from(
      (MAX_BATCH_ROWS / (u64::from(1u32 << 25) * rom_weight)) + 1,
    )
    .unwrap();
    // Unweighted rows are strictly below 2^39, but weighted rows exceed 2^39.
    assert!(
      (shards_over_weighted as u128) * (1u128 << 25)
        < u128::from(MAX_BATCH_ROWS)
    );
    let over_weighted_preamble = BatchPreamble {
      headers: vec![rom_header; shards_over_weighted],
      messages: vec![],
    };
    let err = validate_v7_preamble_with(
      seg_backend.system(),
      0,
      &empty_claims,
      &over_weighted_preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("weighted rows > MAX_BATCH_ROWS must be rejected");
    assert!(
      err.contains("batch rows exceed the row bound (2^39)"),
      "unexpected err: {err}"
    );

    // 7. LogUp field-characteristic lookup budget (>= Val::ORDER_U64) and v7
    // QROM-Q1 lookup-row budget must both be enforced within MAX_V7_BATCH_SHARDS (4,096).
    let params = fast_v7_params();
    let base_input = CircuitInputs {
      main_width: 2,
      constraints: vec![Expr::main(0) - Expr::main(0)],
      ..Default::default()
    };
    let (mut sys_field_cap, key_cap) = System::new(
      GoldilocksBlake2b512V7Config::new(params.commitment(), params.fri()),
      vec![base_input],
    );
    let w_cap = SystemWitness {
      traces: vec![RowMajorMatrix::new(vec![Val::ZERO; 2], 2)],
      lookups: vec![multi_stark::lookup::LookupValues::shape_only(1, &[])],
    };
    let cap_proof = sys_field_cap.prove_batch(
      &key_cap,
      vec![ShardInput { claims: vec![], witness: w_cap }],
      vec![],
    );
    let mut cap_header = cap_proof.preamble.headers[0].clone();
    cap_header.log_degrees[0] = 25; // 1000 * 2^25 ≈ 3.35e10 <= 2^39
    let cap_preamble =
      BatchPreamble { headers: vec![cap_header; MAX_V7_BATCH_SHARDS], messages: vec![] };
    // 7a. Exceeding LogUp field characteristic: 1000 * 2^25 * 2^30 ≈ 3.6e19 >= p.
    sys_field_cap.circuits[0].num_lookups = 1usize << 30;
    let err = validate_v7_preamble_with(
      &sys_field_cap,
      0,
      &empty_claims,
      &cap_preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("lookup budget >= Val::ORDER_U64 must be rejected");
    assert!(
      err.contains("lookup budget exceeds field"),
      "unexpected err: {err}"
    );
    // 7b. Below field characteristic, yet exceeding v7 QROM-Q1 lookup_rows
    // budget (`V7_ROUND_BUDGET / 6 - FIXED_ITEMS ≈ 7.2e16`):
    // 1000 * 2^25 * 2^24 ≈ 5.6e17 > 7.2e16, while 5.6e17 < p ≈ 1.84e19.
    sys_field_cap.circuits[0].num_lookups = 1usize << 24;
    let err = validate_v7_preamble_with(
      &sys_field_cap,
      0,
      &empty_claims,
      &cap_preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("lookup rows > v7 QROM-Q1 budget must be rejected");
    assert!(
      err.contains("exceeds the v7 key's row budget"),
      "unexpected err: {err}"
    );
  }

  #[test]
  fn v7_and_v7_zk_reject_inactive_fixed_table_and_height_mismatch() {
    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let backend =
      V7Backend::new_below_floor(&plan, fast_v7_params()).expect("v7 backend");

    // Locate the fixed table (`square`, preprocessed_height != 0).
    let fixed_ci = backend
      .system()
      .circuits
      .iter()
      .position(|c| c.preprocessed_height != 0)
      .expect("fixture has a preprocessed fixed table");

    // 1. Construct a REAL cryptographically valid V7BatchProof omitting the
    // fixed table (`active[fixed_ci] = false`).
    let no_fixed_witness = zero_residual_witness(backend.system(), false);
    let no_fixed_proof = backend.system.prove_batch(
      &backend.key,
      vec![ShardInput { claims: vec![], witness: no_fixed_witness }],
      vec![],
    );
    assert!(!no_fixed_proof.preamble.headers[0].active[fixed_ci]);
    // Raw multi-stark skips inactive fixed tables and accepts the proof.
    backend
      .system
      .verify_batch(&no_fixed_proof)
      .expect("raw multi-stark skips inactive fixed table");
    // V7Backend::verify_batch MUST reject it!
    let err = backend
      .verify_batch(&[], &no_fixed_proof)
      .expect_err("inactive fixed table must be rejected in verify_batch");
    assert!(err.contains("inactive fixed table"), "unexpected err: {err}");

    // 2. Single-shard V7Backend::verify must also reject an inactive fixed
    // table and a fixed-table height mismatch.
    let record = program.execute("root", vec![3]).expect("execute");
    let w = backend.generate(&record, "root", &[3]).expect("witness");
    let proof = backend.prove("root", &[3], &[9], w).expect("v7 prove");
    let fixed_active_pos = proof.preamble.headers[0].active[..fixed_ci]
      .iter()
      .filter(|&&on| on)
      .count();

    let mut inactive_proof = proof.clone();
    inactive_proof.preamble.headers[0].active[fixed_ci] = false;
    inactive_proof.preamble.headers[0].log_degrees.remove(fixed_active_pos);
    let err = backend
      .verify("root", &[3], &[9], &inactive_proof)
      .expect_err("inactive fixed table must be rejected in v7 verify");
    assert!(err.contains("inactive fixed table"), "unexpected err: {err}");

    let mut mismatch_proof = proof;
    mismatch_proof.preamble.headers[0].log_degrees[fixed_active_pos] += 1;
    let err = backend
      .verify("root", &[3], &[9], &mismatch_proof)
      .expect_err("fixed table height mismatch must be rejected in v7 verify");
    assert!(
      err.contains("fixed table height mismatch"),
      "unexpected err: {err}"
    );

    // 3. V7ZkBackend::verify must likewise reject inactive fixed tables and
    // fixed-table height mismatches, as well as log_degree < min_log_degree.
    let params_zk = V7Parameters {
      log_blowup: 4,
      num_queries: 4,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 3,
      log_final_poly_len: 2,
    };
    let zk =
      V7ZkBackend::new_below_floor(&plan, params_zk).expect("v7-zk backend");
    let zk_fixed_ci = zk
      .system()
      .circuits
      .iter()
      .position(|c| c.preprocessed_height != 0)
      .expect("fixture has a preprocessed fixed table");
    let w_zk = zk.generate(&record, "root", &[3]).expect("zk witness");
    let proof_zk = zk.prove("root", &[3], &[9], w_zk).expect("v7-zk prove");
    let zk_fixed_pos = proof_zk.preamble.headers[0].active[..zk_fixed_ci]
      .iter()
      .filter(|&&on| on)
      .count();

    let mut zk_inactive = proof_zk.clone();
    zk_inactive.preamble.headers[0].active[zk_fixed_ci] = false;
    zk_inactive.preamble.headers[0].log_degrees.remove(zk_fixed_pos);
    let err = zk
      .verify("root", &[3], &[9], &zk_inactive)
      .expect_err("inactive fixed table must be rejected in v7-zk verify");
    assert!(err.contains("inactive fixed table"), "unexpected err: {err}");

    let mut zk_mismatch = proof_zk.clone();
    zk_mismatch.preamble.headers[0].log_degrees[zk_fixed_pos] += 1;
    let err = zk
      .verify("root", &[3], &[9], &zk_mismatch)
      .expect_err("fixed table height mismatch must be rejected in v7-zk");
    assert!(
      err.contains("fixed table height mismatch"),
      "unexpected err: {err}"
    );

    let mut zk_too_small = proof_zk;
    assert!(zk.min_log_degree() > 0);
    zk_too_small.preamble.headers[0].log_degrees[0] = 0;
    let err = zk
      .verify("root", &[3], &[9], &zk_too_small)
      .expect_err("log_degree < min_log_degree must be rejected in v7-zk");
    assert!(err.contains("below minimum"), "unexpected err: {err}");
  }

  #[test]
  fn v7_build_rejects_invalid_degrees_and_bad_inputs_without_panicking() {
    use multi_stark::expr::Expr;

    // Degree 4 exceeds transparent v7 blowup=2 (max degree 3) and v7-zk (max 2).
    let x = Expr::main(0);
    let deg4 = x.clone() * x.clone() * x.clone() * x.clone();
    let deg3 = x.clone() * x.clone() * x;
    let high_deg_input = CircuitInputs {
      main_width: 1,
      constraints: vec![deg4],
      ..Default::default()
    };
    let names = vec!["high_deg".to_string()];
    let err =
      check_v7_inputs_before_system_new(&[high_deg_input], &names, 1, false, 0)
        .expect_err("degree 4 at log_blowup=1 must error cleanly");
    assert!(err.contains("constraint degree 4"), "unexpected err: {err}");

    // Degree 3 is accepted by transparent v7 at log_blowup=1, rejected by v7-zk.
    let deg3_input = CircuitInputs {
      main_width: 1,
      constraints: vec![deg3],
      ..Default::default()
    };
    check_v7_inputs_before_system_new(
      std::slice::from_ref(&deg3_input),
      &names,
      1,
      false,
      0,
    )
    .expect("degree 3 fits transparent log_blowup=1");
    let err =
      check_v7_inputs_before_system_new(&[deg3_input], &names, 1, true, 0)
        .expect_err("degree 3 exceeds v7-zk log_blowup=1 (max degree 2)");
    assert!(err.contains("v7-zk constraint degree 3"), "unexpected err: {err}");

    // Zero main_width rejected cleanly.
    let zero_w = CircuitInputs { main_width: 0, ..Default::default() };
    let err = check_v7_inputs_before_system_new(&[zero_w], &names, 3, false, 0)
      .expect_err("zero main_width must error cleanly");
    assert!(err.contains("zero main_width"), "unexpected err: {err}");

    // Bad below-floor parameters rejected cleanly without panicking.
    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    assert!(
      V7Backend::new_below_floor(
        &plan,
        V7Parameters { max_log_arity: 0, ..fast_v7_params() },
      )
      .is_err()
    );
    assert!(
      V7ZkBackend::new_below_floor(
        &plan,
        V7Parameters { num_queries: 1 << 28, ..fast_v7_params() },
      )
      .is_err()
    );
  }

  /// Regression test for Finding 15A: `v7_zeta_degree` and `check_v7_admission`
  /// match `CertiFri.Stark.AdmissibleZk` verbatim (`dcol = 2*N`, `dmask = 2*N`,
  /// `2 * qd_zk`, and `coset_bound = 8 * (circuits.len() + 1) * 2^(ld + 1 + lb)`),
  /// rejecting adversarial ZK circuits that passed the old undercounted formula.
  #[test]
  fn v7_zk_admission_matches_admissible_zk_and_rejects_undercounted_circuits() {
    use multi_stark::{
      expr::{ColRef, RowOffset, Source},
      graph::{ConstraintGraph, NodeId},
    };

    let make_circuit =
      |nodes: Vec<Node<Val>>,
       lookup_group_size: usize,
       max_constraint_degree: usize| Circuit {
        preprocessed: None,
        preprocessed_width: 0,
        preprocessed_height: 0,
        main_width: 1,
        stage_2_width: EXTENSION_DEGREE_V7,
        num_publics: 0,
        num_lookups: 0,
        lookup_group_size,
        constraint_count: 0,
        max_constraint_degree,
        graph: ConstraintGraph {
          degrees: vec![0; nodes.len()],
          nodes,
          zeros: vec![],
          lookups: vec![],
          lookup_prefix_len: 0,
          max_constraint_degree: u32::try_from(max_constraint_degree)
            .unwrap_or(u32::MAX),
        },
      };

    // Helper implementing the old (undercounted) ZK formula for contrast.
    let old_zk_bound =
      |circuits: &[Circuit<Val>], ld: usize, lb: usize| -> u128 {
        let n = v7_pow2(ld);
        let z = circuits
          .iter()
          .map(|c| {
            let factors = v7_as_u128(c.lookup_group_size.max(1)) + 1;
            let node = v7_max_node_deg(n, n - 1, &c.graph.nodes);
            let folded = factors * node.max(n.max(n - 1));
            let qd = v7_as_u128(c.quotient_degree_for(true));
            folded.max(n * qd + n)
          })
          .max()
          .unwrap_or(0);
        let coset = 8u128 * v7_as_u128(circuits.len()) * v7_pow2(ld + 1 + lb);
        V7_MAX_LIST_SIZE * z + coset
      };

    // 1. Exact numeric parity with `AdmissibleZk.lean:37-55`:
    //    - `dmask = 2*n` -> `n - 1 + dmask = 3*n - 1`
    //    - `2 * qd_zk` + `dcol = 2*n`
    //    - `coset_bound` uses `circuits.len() + 1`
    let trivial = make_circuit(vec![Node::Const(Val::ZERO)], 1, 1);
    assert_eq!(v7_zeta_degree(&trivial, 16, false), 32);
    // ZK: factors=2, dcol=32, dmask=32, dsel=15 -> boundary=47, folded=94;
    // q_term = 16 * (2 * 1) + 32 = 64 -> max(94, 64) = 94.
    assert_eq!(v7_zeta_degree(&trivial, 16, true), 94);
    let q8 = make_circuit(vec![Node::Const(Val::ZERO)], 1, 8);
    // ZK: q_term = 16 * (2 * 8) + 32 = 288 > folded = 94.
    assert_eq!(v7_zeta_degree(&q8, 16, true), 288);
    assert_eq!(v7_coset_bound(1, 22, 4, false), 8 * (1u128 << 26));
    assert_eq!(v7_coset_bound(1, 22, 4, true), 8 * 2 * (1u128 << 27));

    // 2. Adversarial ZK circuit via `dcol = 2*N` (31 repeated squarings of a
    //    column variable at `max_log_degree = 22, log_blowup = 4`):
    //    old formula: 14 * (2 * 2^31 * 2^22) + 2^30 = 2.522e17 <= V7_ROUND_BUDGET (PASSED!)
    //    new formula: 14 * (2 * 2^31 * 2^23) + 2^31 = 5.044e17 >  V7_ROUND_BUDGET (REJECTED!)
    let mut sq_nodes = vec![Node::Var(ColRef {
      source: Source::Main,
      index: 0,
      offset: RowOffset::Current,
    })];
    for k in 0..31u32 {
      sq_nodes.push(Node::Mul(NodeId(k), NodeId(k)));
    }
    let adv_dcol = make_circuit(sq_nodes, 1, 1);
    assert!(
      old_zk_bound(std::slice::from_ref(&adv_dcol), 22, 4) <= V7_ROUND_BUDGET,
      "old undercounted formula would have admitted adv_dcol"
    );
    let err = check_v7_admission(&[adv_dcol], &[None], 22, 4, true, true)
      .expect_err("adversarial ZK dcol circuit must be rejected");
    assert!(err.contains("zeta/coset degree bound"), "unexpected err: {err}");

    // 3. Adversarial ZK circuit driven purely by the lookup-boundary-mask
    //    `dmask = 2*N` (`3*N - 1` vs `N`):
    let adv_dmask =
      make_circuit(vec![Node::Const(Val::ZERO)], 2_500_000_000, 1);
    assert!(
      old_zk_bound(std::slice::from_ref(&adv_dmask), 22, 4) <= V7_ROUND_BUDGET,
      "old undercounted formula would have admitted adv_dmask"
    );
    let err = check_v7_admission(&[adv_dmask], &[None], 22, 4, true, true)
      .expect_err("adversarial ZK dmask circuit must be rejected");
    assert!(err.contains("zeta/coset degree bound"), "unexpected err: {err}");

    // 4. Adversarial ZK circuit driven purely by the `2 * qd_zk` quotient-slice
    //    multiplier (`qd_zk = 2^32` at `N = 2^22`):
    let adv_qd = make_circuit(vec![Node::Const(Val::ZERO)], 1, 1usize << 32);
    assert!(
      old_zk_bound(std::slice::from_ref(&adv_qd), 22, 4) <= V7_ROUND_BUDGET,
      "old undercounted formula would have admitted adv_qd"
    );
    let err = check_v7_admission(&[adv_qd], &[None], 22, 4, true, true)
      .expect_err("adversarial ZK 2*qd_zk circuit must be rejected");
    assert!(err.contains("zeta/coset degree bound"), "unexpected err: {err}");
  }

  /// Regression test for Finding 15B: sharp QROM-Q1 `max_log_degree` caps
  /// (`<= 25/24` inner `lb=3`, `<= 23/22` EP1 `lb=4`) and CertiFRI's linear
  /// `(kCol + kOpen) * 2^H` tensor-PCS budget (`<= 2^33` inner / `<= 2^32` EP1)
  /// are enforced across `check_v7_admission`, `V7Backend`, and `V7ZkBackend`.
  #[test]
  fn v7_rejects_over_cap_log_degree_and_linear_tensor_budget() {
    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let record = program.execute("root", vec![3]).expect("execute");

    // 1. Inner (lb=3): transparent cap 25, ZK cap 24.
    let inner_params = fast_v7_params();
    let inner_v7 =
      V7Backend::new_below_floor(&plan, inner_params).expect("inner v7");
    assert_eq!(inner_v7.max_log_degree(), 25);
    let inner_w = inner_v7.generate(&record, "root", &[3]).expect("witness");
    let inner_claim = inner_v7.claim("root", &[3], &[9]).expect("claim");
    let inner_proof =
      inner_v7.prove("root", &[3], &[9], inner_w).expect("prove");
    inner_v7.verify("root", &[3], &[9], &inner_proof).expect("honest inner v7");

    // `ld = 26` (`H = 29`) must be rejected even if caller passes `u128::MAX`.
    let mut inner_ld26 = inner_proof.clone();
    inner_ld26.preamble.headers[0].log_degrees[0] = 26;
    let err = inner_v7
      .verify_with_htensor_cap("root", &[3], &[9], &inner_ld26, u128::MAX)
      .expect_err("inner v7 ld=26 (H=29) must be rejected");
    assert!(err.contains("height cap"), "unexpected err: {err}");
    let err = inner_v7
      .verify_batch_with_htensor_cap(
        std::slice::from_ref(&inner_claim),
        &inner_ld26,
        u128::MAX,
      )
      .expect_err("inner v7 batch ld=26 must be rejected");
    assert!(err.contains("height cap"), "unexpected err: {err}");
    assert!(
      check_v7_admission(
        &inner_v7.system().circuits,
        &inner_v7.system().preprocessed_indices,
        26,
        3,
        false,
        true,
      )
      .is_err()
    );
    check_v7_admission(
      &inner_v7.system().circuits,
      &inner_v7.system().preprocessed_indices,
      25,
      3,
      false,
      true,
    )
    .expect("inner v7 max_log_degree=25 is admitted");

    // 2. EP1 (lb=4): transparent cap 23, ZK cap 22.
    let ep1_params = V7Parameters {
      log_blowup: 4,
      num_queries: 4,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 3,
      log_final_poly_len: 2,
    };
    let ep1_v7 = V7Backend::new_below_floor(&plan, ep1_params).expect("ep1 v7");
    assert_eq!(ep1_v7.max_log_degree(), 23);
    let ep1_w = ep1_v7.generate(&record, "root", &[3]).expect("ep1 witness");
    let ep1_proof = ep1_v7.prove("root", &[3], &[9], ep1_w).expect("ep1 prove");
    ep1_v7.verify("root", &[3], &[9], &ep1_proof).expect("honest ep1 v7");
    let mut ep1_ld24 = ep1_proof;
    ep1_ld24.preamble.headers[0].log_degrees[0] = 24;
    let err = ep1_v7
      .verify("root", &[3], &[9], &ep1_ld24)
      .expect_err("EP1 v7 ld=24 (H=28) must be rejected");
    assert!(err.contains("height cap"), "unexpected err: {err}");
    assert!(
      check_v7_admission(
        &ep1_v7.system().circuits,
        &ep1_v7.system().preprocessed_indices,
        24,
        4,
        false,
        true,
      )
      .is_err()
    );
    check_v7_admission(
      &ep1_v7.system().circuits,
      &ep1_v7.system().preprocessed_indices,
      23,
      4,
      false,
      true,
    )
    .expect("EP1 v7 max_log_degree=23 is admitted");

    // 3. ZK EP1 (lb=4, cap 22) & ZK inner (lb=3, cap 24).
    let ep1_zk =
      V7ZkBackend::new_below_floor(&plan, ep1_params).expect("ep1 v7-zk");
    assert_eq!(ep1_zk.max_log_degree(), 22);
    let ep1_zk_w = ep1_zk.generate(&record, "root", &[3]).expect("zk witness");
    let ep1_zk_proof =
      ep1_zk.prove("root", &[3], &[9], ep1_zk_w).expect("zk prove");
    ep1_zk.verify("root", &[3], &[9], &ep1_zk_proof).expect("honest ep1 v7-zk");
    let mut ep1_zk_ld23 = ep1_zk_proof;
    ep1_zk_ld23.preamble.headers[0].log_degrees[0] = 23;
    let err = ep1_zk
      .verify("root", &[3], &[9], &ep1_zk_ld23)
      .expect_err("EP1 v7-zk ld=23 (H=28) must be rejected");
    assert!(err.contains("height cap"), "unexpected err: {err}");
    assert!(
      check_v7_admission(
        &ep1_zk.system().circuits,
        &ep1_zk.system().preprocessed_indices,
        23,
        4,
        true,
        true,
      )
      .is_err()
    );

    let inner_zk =
      V7ZkBackend::new_below_floor(&plan, inner_params).expect("inner v7-zk");
    assert_eq!(inner_zk.max_log_degree(), 24);
    assert!(
      check_v7_admission(
        &inner_zk.system().circuits,
        &inner_zk.system().preprocessed_indices,
        25,
        3,
        true,
        true,
      )
      .is_err()
    );

    // 4. Direct linear tensor-PCS budget check `(kCol + kOpen) * 2^H > cap` on
    //    real v7 systems at `H = 29` (inner, cap `2^33`) and `H = 28` (EP1, cap `2^32`).
    let wide_input = CircuitInputs {
      main_width: 1 << 14, // k_col >= 14, plus k_open >= 3 -> K >= 17
      constraints: vec![Expr::main(0) - Expr::main(0)],
      ..Default::default()
    };
    let (wide_inner_sys, _) = System::new(
      GoldilocksBlake2b512V7Config::new(
        inner_params.commitment(),
        inner_params.fri(),
      ),
      vec![wide_input.clone()],
    );
    let err = check_v7_shard_linear_tensor_cap(
      &wide_inner_sys,
      &[true],
      &[26],
      3,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("inner K>=17 at H=29 exceeds 2^33 linear tensor-PCS budget");
    assert!(err.contains("v7 linear tensor-PCS cap"), "unexpected err: {err}");
    check_v7_shard_linear_tensor_cap(
      &wide_inner_sys,
      &[true],
      &[25],
      3,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect("inner K<=32 at H=28 fits 2^33 linear tensor-PCS budget");

    let (wide_ep1_sys, _) = System::new(
      GoldilocksBlake2b512V7Config::new(
        ep1_params.commitment(),
        ep1_params.fri(),
      ),
      vec![wide_input],
    );
    let err = check_v7_shard_linear_tensor_cap(
      &wide_ep1_sys,
      &[true],
      &[24],
      4,
      V7_EP1_LINEAR_TENSOR_CAP,
    )
    .expect_err("EP1 K>=17 at H=28 exceeds 2^32 linear tensor-PCS budget");
    assert!(err.contains("v7 linear tensor-PCS cap"), "unexpected err: {err}");
    check_v7_shard_linear_tensor_cap(
      &wide_ep1_sys,
      &[true],
      &[23],
      4,
      V7_EP1_LINEAR_TENSOR_CAP,
    )
    .expect("EP1 K<=32 at H=27 fits 2^32 linear tensor-PCS budget");
  }

  /// Regression test for Findings 30 & 31 on Protocol `v7`:
  /// - `check_v7_admission` enforces exact `constraintsPlainOk` (rejecting
  ///   both `Public(_)` inside `zeros` and unused `Public(_)`/`Stage2` before
  ///   a plain zero root);
  /// - `validate_v7_preamble_with` rejects a 2-shard unsegmented ROM spoofed
  ///   with an inert `Lookup { mult = Const(0), args = [Const(16), Const(1), Const(0)] }`.
  #[test]
  fn v7_enforces_constraints_plain_ok_and_rejects_memseg_spoof() {
    use multi_stark::{
      expr::{ColRef, Expr, RowOffset, Source},
      graph::{ConstraintGraph, NodeId},
      lookup::Lookup,
    };

    let make_circ =
      |nodes: Vec<Node<Val>>, degrees: Vec<u32>, zeros: Vec<NodeId>| {
        let user_max =
          zeros.iter().map(|z| degrees[z.index()]).max().unwrap_or(0);
        Circuit {
          graph: ConstraintGraph {
            nodes,
            degrees,
            zeros: zeros.clone(),
            lookups: vec![],
            lookup_prefix_len: 0,
            max_constraint_degree: user_max,
          },
          main_width: 1,
          preprocessed: None,
          preprocessed_width: 0,
          preprocessed_height: 0,
          num_lookups: 0,
          stage_2_width: 5,
          num_publics: 20,
          lookup_group_size: 1,
          constraint_count: zeros.len() + 5,
          max_constraint_degree: usize::try_from(user_max).unwrap().max(1),
        }
      };
    let main0 = Node::Var(ColRef {
      source: Source::Main,
      offset: RowOffset::Current,
      index: 0,
    });
    let stage2_0 = Node::Var(ColRef {
      source: Source::Stage2,
      offset: RowOffset::Current,
      index: 0,
    });

    // Public(0) directly in zeros -> rejected.
    let err = check_v7_admission(
      &[make_circ(vec![Node::Public(0)], vec![0], vec![NodeId(0)])],
      &[None],
      25,
      3,
      false,
      true,
    )
    .expect_err("v7 must reject Public(0) in zeros");
    assert!(err.contains("constraintsPlainOk"), "{err}");

    // Unused Public(0) before plain zero root -> rejected.
    let err = check_v7_admission(
      &[make_circ(vec![Node::Public(0), main0], vec![0, 1], vec![NodeId(1)])],
      &[None],
      25,
      3,
      false,
      true,
    )
    .expect_err("v7 must reject unused Public(0) before zeros");
    assert!(err.contains("constraintsPlainOk"), "{err}");

    // Unused Stage2(0) before plain zero root -> rejected.
    let err = check_v7_admission(
      &[make_circ(vec![stage2_0, main0], vec![1, 1], vec![NodeId(1)])],
      &[None],
      25,
      3,
      false,
      true,
    )
    .expect_err("v7 must reject unused Stage2(0) before zeros");
    assert!(err.contains("constraintsPlainOk"), "{err}");

    // Positive control: plain zero root before trailing Public(0) -> accepted.
    check_v7_admission(
      &[make_circ(vec![main0, Node::Public(0)], vec![1, 0], vec![NodeId(0)])],
      &[None],
      25,
      3,
      false,
      true,
    )
    .expect("v7 must accept plain zero before trailing Public(0)");

    // Finding 31 spoof on v7: unsegmented `<ROM:1>` + inert `MEMSEG = 16`
    // lookup MUST be rejected on 2 shards.
    let spoof_rom = CircuitInputs {
      main_width: 4,
      constraints: vec![],
      lookups: vec![
        Lookup::pull(
          Expr::main(0),
          vec![
            Expr::constant(Val::from_u64(ROM)),
            Expr::constant(Val::ONE),
            Expr::main(2),
            Expr::main(3),
          ],
        ),
        Lookup::push(
          Expr::constant(Val::ZERO),
          vec![
            Expr::constant(Val::from_u64(MEMSEG)),
            Expr::constant(Val::ONE),
            Expr::constant(Val::ZERO),
          ],
        ),
      ],
      ..Default::default()
    };
    let params = fast_v7_params();
    let config =
      GoldilocksBlake2b512V7Config::new(params.commitment(), params.fri());
    let (sys, key) = System::new(config, vec![spoof_rom]);
    assert!(batch::has_unsegmented_rom(&sys.circuits));
    let w = SystemWitness {
      traces: vec![RowMajorMatrix::new(vec![Val::ZERO; 4], 4)],
      lookups: vec![multi_stark::lookup::LookupValues::shape_only(1, &[4, 3])],
    };
    let two_shard = sys.prove_batch(
      &key,
      vec![
        ShardInput { claims: vec![], witness: w.clone() },
        ShardInput { claims: vec![], witness: w },
      ],
      vec![],
    );
    let empty_claims: Vec<Vec<Val>> = vec![];
    let err = validate_v7_preamble_with(
      &sys,
      0,
      &empty_claims,
      &two_shard.preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err(
      "v7 must reject 2-shard unsegmented ROM spoofed with inert MEMSEG",
    );
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "{err}"
    );
  }

  #[test]
  fn v7_device_guards_and_zk_seed_floor_and_canonical_decode() {
    assert!(V7Parameters::RETIRED_BINARY_LB4.check().is_err());
    V7Parameters::INNER_LB4_DEFAULT.check().unwrap();
    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let record = program.execute("root", vec![3]).expect("execute");

    // Negative CUDA device rejected on both V7 and V7Zk.
    assert!(
      V7Backend::new_on_device(
        &plan,
        V7Parameters::INNER_ARITY16_DEFAULT,
        Some(-1),
      )
      .is_err()
    );
    assert!(
      V7ZkBackend::new_on_device(
        &plan,
        V7Parameters::INNER_ARITY16_DEFAULT,
        Some(-1),
      )
      .is_err()
    );
    #[cfg(not(feature = "cuda"))]
    {
      assert!(
        V7Backend::new_on_device(
          &plan,
          V7Parameters::INNER_ARITY16_DEFAULT,
          Some(0),
        )
        .is_err()
      );
      assert!(
        V7ZkBackend::new_on_device(
          &plan,
          V7Parameters::INNER_ARITY16_DEFAULT,
          Some(0),
        )
        .is_err()
      );
    }

    // Verification constructors default to CPU (`device() == None`).
    let v7_ver =
      V7Backend::for_verification(&plan, V7Parameters::INNER_ARITY16_DEFAULT)
        .expect("v7 for_verification");
    assert_eq!(v7_ver.device(), None);
    let v7zk_ver =
      V7ZkBackend::for_verification(&plan, V7Parameters::INNER_ARITY16_DEFAULT)
        .expect("v7-zk for_verification");
    assert_eq!(v7zk_ver.device(), None);

    // `prove_with_seed` rejects `< 32`-byte seeds and accepts `>= 32`-byte
    // seeds, roundtripping cleanly through `decode_v7_zk_batch_proof`.
    let params = fast_v7_params();
    let v7 = V7Backend::new_below_floor(&plan, params).expect("v7");
    let w7 = v7.generate(&record, "root", &[3]).expect("w7");
    let p7 = v7.prove("root", &[3], &[9], w7).expect("p7");
    let b7 = p7.to_bytes().expect("p7 bytes");
    let d7 = decode_v7_batch_proof(&b7).expect("decode v7");
    assert_eq!(d7.to_bytes().expect("re-encode v7"), b7);
    v7.verify("root", &[3], &[9], &d7).expect("verify decoded v7");

    let v7zk = V7ZkBackend::new_below_floor(&plan, params).expect("v7zk");
    let w_short = v7zk.generate(&record, "root", &[3]).expect("w_short");
    let err = v7zk
      .prove_with_seed("root", &[3], &[9], w_short, &[0x11u8; 31])
      .err()
      .expect("31-byte zk_seed must be rejected");
    assert!(err.contains("seed too short"), "{err}");

    let w_zero = v7zk.generate(&record, "root", &[3]).expect("w_zero");
    assert!(
      v7zk
        .prove_with_seed("root", &[3], &[9], w_zero, &[0u8; 32])
        .is_err(),
      "all-zero zk_seed must be rejected"
    );

    let w_ok = v7zk.generate(&record, "root", &[3]).expect("w_ok");
    let test_seed: [u8; 32] =
      core::array::from_fn(|i| u8::try_from((i * 29 + 0xAB) & 0xFF).unwrap());
    let p7zk = v7zk
      .prove_with_seed("root", &[3], &[9], w_ok, &test_seed)
      .expect("32-byte non-degenerate zk_seed accepted");
    let b7zk = p7zk.to_bytes().expect("p7zk bytes");
    let d7zk = decode_v7_zk_batch_proof(&b7zk).expect("decode v7-zk");
    assert_eq!(d7zk.to_bytes().expect("re-encode v7-zk"), b7zk);
    v7zk.verify("root", &[3], &[9], &d7zk).expect("verify decoded v7-zk");
  }

  #[test]
  fn v7_streaming_bit_exact_across_retention_modes_and_shard_feed() {
    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let record = program.execute("root", vec![3]).expect("execute");
    let params = fast_v7_params();

    // 1. Standalone v7: generate_stage_1 + prove_streaming is bit-exact vs generate + prove.
    let v7_std = V7Backend::new_below_floor(&plan, params).expect("v7 std");
    let full_w = v7_std.generate(&record, "root", &[3]).expect("full witness");
    let full_p = v7_std.prove("root", &[3], &[9], full_w).expect("full prove");
    let s1_traces =
      v7_std.generate_stage_1(&record, "root", &[3]).expect("s1 traces");
    let stream_p = v7_std
      .prove_streaming("root", &[3], &[9], s1_traces)
      .expect("streaming prove");
    assert_eq!(
      stream_p.to_bytes().unwrap(),
      full_p.to_bytes().unwrap(),
      "v7 prove_streaming must be bit-identical to prove"
    );
    v7_std.verify("root", &[3], &[9], &stream_p).expect("verify streamed v7");

    // 2. Standalone v7-zk: generate_stage_1 + prove_streaming_with_seed passes & rejects short seed.
    let v7zk = V7ZkBackend::new_below_floor(&plan, params).expect("v7zk");
    let zk_traces =
      v7zk.generate_stage_1(&record, "root", &[3]).expect("zk s1 traces");
    assert!(
      v7zk
        .prove_streaming_with_seed(
          "root",
          &[3],
          &[9],
          zk_traces.clone(),
          &[0x22u8; 31]
        )
        .is_err()
    );
    let stream_seed: [u8; 32] =
      core::array::from_fn(|i| u8::try_from((i * 19 + 0x22) & 0xFF).unwrap());
    let zk_p = v7zk
      .prove_streaming_with_seed("root", &[3], &[9], zk_traces, &stream_seed)
      .expect("zk streaming prove");
    v7zk.verify("root", &[3], &[9], &zk_p).expect("verify streamed v7-zk");

    // 3. Segmented batch v7: multi-shard uniform_layout (max_rows = 1 -> multiple shards)
    //    must be 100% bit-exact across Retain, Drop, DropAll, serial, and ShardFeed pipelined!
    let v7_batch =
      V7Backend::for_batch_below_floor(&plan, params).expect("v7 batch");
    assert!(v7_batch.is_segmented());
    let layout =
      v7_batch.uniform_layout(&record, 1).expect("uniform_layout max_rows=1");
    assert!(
      !layout.memory_intervals.is_empty(),
      "fixture segmented ROM must emit MEMSEG intervals"
    );
    // Force a multi-shard layout by duplicating an active dynamic circuit across 2 shards
    // if fixture has <= 1 rows, or using `max_rows = 1` directly when > 1 rows.
    let run_retain = v7_batch
      .prove_incremental(
        &record,
        "root",
        &[3],
        &[9],
        &layout,
        V7Retention::Retain,
        false,
      )
      .expect("prove Retain serial");
    let run_drop = v7_batch
      .prove_incremental(
        &record,
        "root",
        &[3],
        &[9],
        &layout,
        V7Retention::Drop,
        true,
      )
      .expect("prove Drop pipelined");
    let run_drop_all = v7_batch
      .prove_incremental(
        &record,
        "root",
        &[3],
        &[9],
        &layout,
        V7Retention::DropAll,
        true,
      )
      .expect("prove DropAll pipelined");
    let b_retain = run_retain.proof.to_bytes().unwrap();
    assert_eq!(run_drop.proof.to_bytes().unwrap(), b_retain);
    assert_eq!(run_drop_all.proof.to_bytes().unwrap(), b_retain);

    // 3b. Cell-budgeted layout: tight budget splits cleanly and proves & verifies
    //     bit-identically across Retain, Drop, and DropAll!
    assert!(v7_batch.cell_budget_layout(&record, 0, 16).is_err());
    assert!(v7_batch.cell_budget_layout(&record, 10_000, 3).is_err());
    let cell_layout = v7_batch
      .cell_budget_layout(&record, 1_000_000, 16)
      .expect("cell_budget_layout single shard");
    let run_cell = v7_batch
      .prove_incremental(
        &record,
        "root",
        &[3],
        &[9],
        &cell_layout,
        V7Retention::Drop,
        true,
      )
      .expect("prove cell_budget_layout");
    assert_eq!(run_cell.proof.proofs.len(), 1);
    let tight_cell_layout = v7_batch
      .cell_budget_layout(&record, 1, 1)
      .expect("tight cell_budget_layout");
    let run_tight = v7_batch
      .prove_incremental(
        &record,
        "root",
        &[3],
        &[9],
        &tight_cell_layout,
        V7Retention::DropAll,
        true,
      )
      .expect("prove tight cell_budget_layout");
    assert_eq!(
      run_tight.proof.to_bytes().unwrap(),
      b_retain,
      "tight cell_budget_layout at max_rows=1 must match uniform max_rows=1 bit-for-bit"
    );

    // Explicitly test a genuine 2-shard batch via `prove_streamed_scheduled_with_retention`
    // using ShardFeed across Retain, Drop, and DropAll.
    let claim = v7_batch.claim("root", &[3], &[9]).expect("claim");
    let (rom_free_prog, rom_free_art) = rom_free_fixture();
    let rom_free_plan = TracePlan::new(
      &rom_free_prog,
      crate::trace::tests::activate(rom_free_art),
    )
    .expect("rom_free plan");
    let rf_batch = V7Backend::for_batch_below_floor(&rom_free_plan, params)
      .expect("rf batch");
    let rf_rec = rom_free_prog.execute("leaf", vec![3]).expect("exec leaf");
    let rf_s1 =
      rf_batch.generate_stage_1(&rf_rec, "leaf", &[3]).expect("rf s1");
    // Build a 2-shard supply where shard 0 carries the real trace and shard 1 carries
    // an empty dynamic circuit + zero-count fixed table (valid 2-shard balance!).
    let rf_shard0_traces = rf_s1;
    let rf_shard1_traces: Vec<RowMajorMatrix<Val>> = rf_batch
      .system()
      .circuits
      .iter()
      .map(|c| {
        if c.preprocessed_height != 0 {
          RowMajorMatrix::new(
            Val::zero_vec(c.preprocessed_height * c.main_width),
            c.main_width,
          )
        } else {
          RowMajorMatrix::new(Vec::new(), c.main_width)
        }
      })
      .collect();
    let mk_witness = |shard: usize| -> Result<PreparedWitness<Val>, String> {
      let traces = if shard == 0 {
        rf_shard0_traces.clone()
      } else {
        rf_shard1_traces.clone()
      };
      let lookups = traces
        .iter()
        .zip(&rf_batch.system().circuits)
        .map(|(t, c)| {
          let widths: Vec<usize> =
            c.graph.lookups.iter().map(|l| l.args.len()).collect();
          multi_stark::lookup::LookupValues::shape_only(t.height(), &widths)
        })
        .collect();
      Ok(PreparedWitness {
        traces: traces.into_iter().map(TraceSource::Host).collect(),
        lookups,
      })
    };
    let feed = ShardFeed::new(2).expect("feed");
    let s_retain = rf_batch
      .prove_streamed_scheduled_with_retention(
        "leaf",
        &[3],
        &[9],
        2,
        vec![],
        V7Retention::Retain,
        true,
        None,
        |_round, shard| mk_witness(shard),
      )
      .expect("2-shard Retain serial");
    let s_drop = rf_batch
      .prove_streamed_scheduled_with_retention(
        "leaf",
        &[3],
        &[9],
        2,
        vec![],
        V7Retention::Drop,
        true,
        Some(&feed),
        |_round, shard| mk_witness(shard),
      )
      .expect("2-shard Drop pipelined");
    let s_drop_all = rf_batch
      .prove_streamed_scheduled_with_retention(
        "leaf",
        &[3],
        &[9],
        2,
        vec![],
        V7Retention::DropAll,
        true,
        Some(&feed),
        |_round, shard| mk_witness(shard),
      )
      .expect("2-shard DropAll pipelined");
    assert!(s_drop.pipelined);
    assert!(s_drop_all.pipelined);
    assert_eq!(s_drop.phases.shards_total, 2);
    assert_eq!(s_drop.phases.shards_retained, 1);
    assert_eq!(s_drop.phases.shards_regenerated, 1);
    assert_eq!(s_drop_all.phases.shards_retained, 0);
    assert_eq!(s_drop_all.phases.shards_regenerated, 2);
    let b2 = s_retain.proof.to_bytes().unwrap();
    assert_eq!(s_drop.proof.to_bytes().unwrap(), b2);
    assert_eq!(s_drop_all.proof.to_bytes().unwrap(), b2);
    v7_batch.verify_batch(&[claim], &run_retain.proof).expect("verify batch");
  }

  #[cfg(feature = "cuda")]
  #[test]
  fn v7_and_v7_zk_cuda_gpu_parity_and_streamed_shard_feed() {
    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let record = program.execute("root", vec![3]).expect("execute");
    let params = fast_v7_params();

    // 1. Standalone v7 GPU == CPU bit-exact parity.
    let cpu_v7 = V7Backend::new_below_floor(&plan, params).expect("cpu v7");
    let gpu_v7 = V7Backend::new_on_device_below_floor(&plan, params, Some(0))
      .expect("gpu v7");
    assert_eq!(cpu_v7.vk_digest_64(), gpu_v7.vk_digest_64());
    let cpu_p = cpu_v7
      .prove_streaming(
        "root",
        &[3],
        &[9],
        cpu_v7.generate_stage_1(&record, "root", &[3]).unwrap(),
      )
      .expect("cpu v7 prove");
    let gpu_p = gpu_v7
      .prove_streaming(
        "root",
        &[3],
        &[9],
        gpu_v7.generate_stage_1(&record, "root", &[3]).unwrap(),
      )
      .expect("gpu v7 prove");
    assert_eq!(
      gpu_p.to_bytes().unwrap(),
      cpu_p.to_bytes().unwrap(),
      "Blackwell GPU v7 proof must be 100% bit-identical to CPU"
    );
    cpu_v7.verify("root", &[3], &[9], &gpu_p).expect("cpu verify gpu v7");

    // 2. Standalone v7-zk GPU proof verified by CPU verifier.
    let cpu_zk =
      V7ZkBackend::new_below_floor(&plan, params).expect("cpu v7-zk");
    let gpu_zk =
      V7ZkBackend::new_on_device_below_floor(&plan, params, Some(0))
        .expect("gpu v7-zk");
    assert_eq!(cpu_zk.vk_digest_64(), gpu_zk.vk_digest_64());
    let gpu_zk_p = gpu_zk
      .prove_streaming_with_seed(
        "root",
        &[3],
        &[9],
        gpu_zk.generate_stage_1(&record, "root", &[3]).unwrap(),
        &[0x77u8; 32],
      )
      .expect("gpu v7-zk prove");
    cpu_zk
      .verify("root", &[3], &[9], &gpu_zk_p)
      .expect("cpu verify gpu v7-zk");

    // 3. Multi-shard segmented v7 GPU + ShardFeed + V7Retention::Drop & DropAll == CPU bit-exact!
    let (rf_prog, rf_art) = rom_free_fixture();
    let rf_plan =
      TracePlan::new(&rf_prog, crate::trace::tests::activate(rf_art))
        .expect("rf plan");
    let rf_cpu =
      V7Backend::for_batch_below_floor(&rf_plan, params).expect("rf cpu");
    let rf_gpu =
      V7Backend::for_batch_on_device_below_floor(&rf_plan, params, Some(0))
        .expect("rf gpu");
    let rf_rec = rf_prog.execute("leaf", vec![3]).expect("exec leaf");
    let s0 = rf_cpu.generate_stage_1(&rf_rec, "leaf", &[3]).unwrap();
    let s1: Vec<RowMajorMatrix<Val>> = rf_cpu
      .system()
      .circuits
      .iter()
      .map(|c| {
        if c.preprocessed_height != 0 {
          RowMajorMatrix::new(
            Val::zero_vec(c.preprocessed_height * c.main_width),
            c.main_width,
          )
        } else {
          RowMajorMatrix::new(Vec::new(), c.main_width)
        }
      })
      .collect();
    let mk_w = |shard: usize| -> Result<PreparedWitness<Val>, String> {
      let traces = if shard == 0 { s0.clone() } else { s1.clone() };
      let lookups = traces
        .iter()
        .zip(&rf_cpu.system().circuits)
        .map(|(t, c)| {
          let widths: Vec<usize> =
            c.graph.lookups.iter().map(|l| l.args.len()).collect();
          multi_stark::lookup::LookupValues::shape_only(t.height(), &widths)
        })
        .collect();
      Ok(PreparedWitness {
        traces: traces.into_iter().map(TraceSource::Host).collect(),
        lookups,
      })
    };
    let feed = ShardFeed::new(2).expect("feed");
    let cpu_2 = rf_cpu
      .prove_streamed_scheduled_with_retention(
        "leaf",
        &[3],
        &[9],
        2,
        vec![],
        V7Retention::Drop,
        true,
        Some(&feed),
        |_r, s| mk_w(s),
      )
      .expect("cpu 2-shard Drop");
    let gpu_2_drop = rf_gpu
      .prove_streamed_scheduled_with_retention(
        "leaf",
        &[3],
        &[9],
        2,
        vec![],
        V7Retention::Drop,
        true,
        Some(&feed),
        |_r, s| mk_w(s),
      )
      .expect("gpu 2-shard Drop");
    let gpu_2_drop_all = rf_gpu
      .prove_streamed_scheduled_with_retention(
        "leaf",
        &[3],
        &[9],
        2,
        vec![],
        V7Retention::DropAll,
        true,
        Some(&feed),
        |_r, s| mk_w(s),
      )
      .expect("gpu 2-shard DropAll");
    assert_eq!(
      gpu_2_drop.proof.to_bytes().unwrap(),
      cpu_2.proof.to_bytes().unwrap(),
      "Blackwell GPU 2-shard v7 Drop proof must be 100% bit-identical to CPU"
    );
    assert_eq!(
      gpu_2_drop_all.proof.to_bytes().unwrap(),
      cpu_2.proof.to_bytes().unwrap(),
      "Blackwell GPU 2-shard v7 DropAll proof must be 100% bit-identical to CPU"
    );
    assert!(
      gpu_2_drop.phases.stage1_trees_reused >= 1,
      "GPU v7 Drop must reuse Round-1 truncated Merkle tree in Round 2"
    );
    assert!(
      gpu_2_drop_all.phases.stage1_trees_reused >= 2,
      "GPU v7 DropAll must reuse Round-1 truncated Merkle trees across both shards"
    );

    // 4. Incremental segmented v7 on CUDA exercises `gpu::DeviceRecord` +
    //    `V7HostTraceCache` + truncated tree reuse bit-identically vs CPU!
    let batch_cpu =
      V7Backend::for_batch_below_floor(&plan, params).expect("batch cpu");
    let batch_gpu = V7Backend::for_batch_on_device_below_floor(
      &plan,
      params,
      Some(0),
    )
    .expect("batch gpu");
    let layout = batch_cpu
      .uniform_layout(&record, 1)
      .expect("uniform_layout max_rows=1");
    let inc_cpu = batch_cpu
      .prove_incremental(
        &record,
        "root",
        &[3],
        &[9],
        &layout,
        V7Retention::Drop,
        true,
      )
      .expect("cpu incremental");
    let inc_gpu_drop = batch_gpu
      .prove_incremental(
        &record,
        "root",
        &[3],
        &[9],
        &layout,
        V7Retention::Drop,
        true,
      )
      .expect("gpu incremental Drop");
    let inc_gpu_drop_all = batch_gpu
      .prove_incremental(
        &record,
        "root",
        &[3],
        &[9],
        &layout,
        V7Retention::DropAll,
        true,
      )
      .expect("gpu incremental DropAll");
    let inc_cpu_bytes = inc_cpu.proof.to_bytes().unwrap();
    assert_eq!(
      inc_gpu_drop.proof.to_bytes().unwrap(),
      inc_cpu_bytes,
      "GPU incremental v7 Drop (with DeviceRecord + HostTraceCache + truncated trees) must match CPU bit-for-bit"
    );
    assert_eq!(
      inc_gpu_drop_all.proof.to_bytes().unwrap(),
      inc_cpu_bytes,
      "GPU incremental v7 DropAll must match CPU bit-for-bit"
    );

    gpu_v7.release_device_memory();
    gpu_zk.release_device_memory();
    batch_gpu.release_device_memory();
  }

  #[test]
  fn v7_zk_lde_budget_uses_hiding_quotient_width() {
    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let mut zk = V7ZkBackend::new_below_floor(&plan, fast_v7_params())
      .expect("v7-zk");
    let c = &mut zk.system.circuits[0];
    let widths = v7_as_u128(c.main_width) + v7_as_u128(c.stage_2_width);
    for (degree, chunks) in [(2, 2u128), (3, 4), (4, 4), (5, 8)] {
      c.max_constraint_degree = degree;
      assert_eq!(v7_zk_lde_cells(c, 4096, 8), 4096 * 2 * 8 * (widths + chunks * 5));
    }
    assert_eq!(v7_zk_lde_cells(c, 0, 8), 0);
    assert_eq!(v7_zk_lde_cells(c, usize::MAX, u128::MAX), u128::MAX);
  }

  #[test]
  fn v7_zk_record_rows_and_precheck_match_generated_heights() {
    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let record = program.execute("root", vec![3]).expect("execute");
    let params = fast_v7_params();

    let v7 = V7Backend::new_below_floor(&plan, params).expect("v7");
    let rows_v7 = v7.record_rows(&record).expect("v7 record_rows");
    v7.precheck_record_shape(&record, v7.min_active_height())
      .expect("v7 precheck passes");

    let zk = V7ZkBackend::new_below_floor(&plan, params).expect("v7-zk");
    let rows_zk = zk.record_rows(&record).expect("v7-zk record_rows");
    assert_eq!(rows_zk.len(), zk.system().circuits.len());
    assert_eq!(rows_v7.len(), rows_zk.len());
    let min_zk_h = 1usize << zk.min_log_degree();
    zk.precheck_record_shape(&record, min_zk_h)
      .expect("v7-zk precheck passes");
    // Passing a bogus `min_active_height` above `2^max_log_degree` must fail fast
    // in `precheck_record_shape` without allocating any RowMajorMatrix!
    let over_cap_h = 1usize << (zk.max_log_degree() + 1);
    let err = zk
      .precheck_record_shape(&record, over_cap_h)
      .expect_err("over-cap height must fail fast in precheck_record_shape");
    assert!(
      err.contains("height cap") || err.contains("exceeds"),
      "unexpected err: {err}"
    );
  }

  #[test]
  fn v7_stage1_tree_budget_accounts_quad_join_h20_and_reconciles_exact_bytes() {
    let mib = 1usize << 20;
    let gib = 1usize << 30;
    // Mirror of Cryptix `v7_recompute_tree_cap_and_min_drop`:
    // H_trace=2^20 @ lb=3 -> row_count=2^23 -> (256 MiB, drop=2) -> ~256 MiB/sh
    // H_trace=2^21 @ lb=3 -> row_count=2^24 -> (512 MiB, drop=2) -> ~512 MiB/sh
    // H_trace=2^22 @ lb=3 -> row_count=2^25 -> (512 MiB, drop=3) -> ~512 MiB/sh
    // H_trace=2^23 @ lb=3 -> row_count=2^26 -> (1 GiB, drop=3)   -> ~1 GiB/sh
    assert_eq!(v7_recompute_tree_cap_and_min_drop(1 << 23), (256 * mib, 2));
    assert_eq!(v7_recompute_tree_cap_and_min_drop(1 << 24), (512 * mib, 2));
    assert_eq!(v7_recompute_tree_cap_and_min_drop(1 << 25), (512 * mib, 3));
    assert_eq!(v7_recompute_tree_cap_and_min_drop(1 << 26), (gib, 3));

    // A 47-shard `k=4` quad-join (`b2_round2_m1` at H=2^20) fits ALL 47 shards
    // inside a 24 GiB cap (~11.75 GiB total) with ZERO Round-2 Merkle evictions
    // and ZERO untracked host RAM leaks.
    let mut budget = V7Stage1TreeBudget {
      reserved_bytes: 0,
      floor_cap_bytes: 4 * gib,
      max_cap_bytes: 24 * gib,
      host_limit_bytes: None,
      explicit_cap: true,
      per_shard_cap: DEFAULT_V7_MULTI_STARK_STAGE1_TREE_CAP_BYTES,
      log_blowup: 3,
      cap_height: 0,
    };
    let mut admitted = 0usize;
    for _ in 0..47 {
      let reserved = budget
        .try_reserve(1 << 20)
        .expect("every H=2^20 quad-join shard must fit inside 24 GiB cap");
      assert!(
        reserved >= 255 * mib && reserved <= 256 * mib,
        "H=2^20 must account ~256 MiB (not stale 32 MiB), got {reserved}"
      );
      admitted += 1;
    }
    assert_eq!(admitted, 47);
    assert!(budget.reserved_bytes <= 12 * gib);

    // `reconcile` refunds the unused margin when a resident shard extracts <= 32 MiB.
    let before = budget.reserved_bytes;
    let res = budget.try_reserve(1 << 21).unwrap();
    assert!(res >= 511 * mib && res <= 512 * mib);
    budget.reconcile(res, 32 * mib);
    assert_eq!(budget.reserved_bytes, before + 32 * mib);
  }
}

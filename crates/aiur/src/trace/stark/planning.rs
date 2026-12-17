//! Shared resource planning for IxVM and recursive proofs. The model follows
//! multi-stark's allocation phases; it is an estimate, not an allocator limit.
use super::*;
use multi_stark::batch::Retention;
use serde::{Deserialize, Serialize};

#[derive(
  Clone, Copy, Debug, Default, Deserialize, Serialize, PartialEq, Eq,
)]
#[serde(rename_all = "lowercase")]
pub enum RetentionPolicy {
  Retain,
  Regenerate,
  #[default]
  Auto,
}

/// Committed cells (stage-one, stage-two and quotient columns over padded
/// rows) per trace shard that a CUDA prover plans to on 90–140 GiB GPUs
/// unless told otherwise via `AIUR_TRACE_SHARD_MAX_CELLS`.
pub const DEFAULT_DEVICE_CELLS: u64 = 2_000_000_000;

/// Committed-cell cap per trace shard used on GPUs with less than
/// [`MEDIUM_VRAM_THRESHOLD_BYTES`] total VRAM (e.g. 80 GiB H100 / A100 or
/// 48 GiB cards), keeping every shard resident without exhausting VRAM.
pub const COMPACT_VRAM_DEVICE_CELLS: u64 = 1_000_000_000;

/// Minimum total device VRAM (90 GiB) required to use [`DEFAULT_DEVICE_CELLS`]
/// instead of [`COMPACT_VRAM_DEVICE_CELLS`].
pub const MEDIUM_VRAM_THRESHOLD_BYTES: u64 = 90 << 30;

/// Committed-cell cap per trace shard used on GPUs with at least
/// [`LARGE_VRAM_THRESHOLD_BYTES`] total VRAM (e.g. H200 / B200).
pub const LARGE_VRAM_DEVICE_CELLS: u64 = 2_000_000_000;

/// Minimum total device VRAM (140 GiB) required to raise the default shard
/// cell budget from [`DEFAULT_DEVICE_CELLS`] to [`LARGE_VRAM_DEVICE_CELLS`].
pub const LARGE_VRAM_THRESHOLD_BYTES: u64 = 140 << 30;

/// Minimum total device VRAM (64 GiB) required to default `multi-stark` CUDA
/// LDE storage to `Stored` when `MULTI_STARK_LDE_STORAGE` is unset.
pub const STORED_LDE_MIN_VRAM_BYTES: u64 = 64 << 30;

/// Minimum total host RAM (128 GiB) required to default `multi-stark` CUDA
/// LDE storage to `Stored` when `MULTI_STARK_LDE_STORAGE` is unset.
pub const STORED_LDE_MIN_HOST_RAM_BYTES: u64 = 128 << 30;

/// Default committed-cell cap for a CUDA device with `total_vram_bytes` of
/// memory:
/// - `>= 140 GiB`: [`LARGE_VRAM_DEVICE_CELLS`] (2.0e9)
/// - `90..140 GiB` (or unknown): [`DEFAULT_DEVICE_CELLS`] (2.0e9)
/// - `< 90 GiB`: [`COMPACT_VRAM_DEVICE_CELLS`] (1.0e9)
pub const fn default_device_cells_for_vram(
  total_vram_bytes: Option<u64>,
) -> u64 {
  match total_vram_bytes {
    Some(bytes) if bytes >= LARGE_VRAM_THRESHOLD_BYTES => {
      LARGE_VRAM_DEVICE_CELLS
    },
    Some(bytes) if bytes < MEDIUM_VRAM_THRESHOLD_BYTES => {
      COMPACT_VRAM_DEVICE_CELLS
    },
    _ => DEFAULT_DEVICE_CELLS,
  }
}

/// Default committed-cell cap per shard used by `LdeStorage::Recompute`
/// discharge/wrap proofs when total device VRAM is unknown.
pub const DEFAULT_RECOMPUTE_DEVICE_CELLS: u64 = 4_000_000_000;

/// Minimum committed-cell cap per shard for VRAM-scaled recompute proofs.
pub const MIN_RECOMPUTE_DEVICE_CELLS: u64 = 2_000_000_000;

/// Maximum committed-cell cap per shard for VRAM-scaled recompute proofs.
pub const MAX_RECOMPUTE_DEVICE_CELLS: u64 = 20_000_000_000;

/// Committed cells per GiB of total VRAM for recompute-mode discharge/wrap
/// proofs (`~0.11e9` cells/GiB).
pub const RECOMPUTE_CELLS_PER_GIB: u64 = 110_000_000;

/// Default committed-cell cap per shard for recompute-mode CUDA proofs
/// (`Discharge` and root `Wrap`) scaled from `total_vram_bytes` at
/// [`RECOMPUTE_CELLS_PER_GIB`] and clamped to
/// `[MIN_RECOMPUTE_DEVICE_CELLS, MAX_RECOMPUTE_DEVICE_CELLS]`.
#[allow(clippy::cast_possible_truncation)]
pub const fn default_recompute_cells_for_vram(
  total_vram_bytes: Option<u64>,
) -> u64 {
  match total_vram_bytes {
    Some(bytes) => {
      let scaled = (bytes as u128 * RECOMPUTE_CELLS_PER_GIB as u128) >> 30;
      if scaled < MIN_RECOMPUTE_DEVICE_CELLS as u128 {
        MIN_RECOMPUTE_DEVICE_CELLS
      } else if scaled > MAX_RECOMPUTE_DEVICE_CELLS as u128 {
        MAX_RECOMPUTE_DEVICE_CELLS
      } else {
        scaled as u64
      }
    },
    None => DEFAULT_RECOMPUTE_DEVICE_CELLS,
  }
}

/// Whether a cell-bounded CUDA prover with `total_vram_bytes` on a host with
/// `total_host_ram_bytes` should default to `LdeStorage::Stored` when
/// `MULTI_STARK_LDE_STORAGE` is unset and disk spilling is disabled.
///
/// Under `LdeStorage::Auto`, `multi-stark` falls back to CPU trace
/// materialization and LDE recomputation whenever `!keep_traces` coincides
/// with `lde_bytes > available_host_ram / 4`. When concurrent execution lanes
/// hold 60–80% of host RAM, that check fires falsely even though
/// `construct_bounded` keeps every LDE resident in GPU VRAM with zero host
/// spills; defaulting to `Stored` on large-VRAM, large-RAM hosts avoids that
/// recompute cliff while preserving explicit `MULTI_STARK_LDE_STORAGE`
/// overrides.
pub const fn should_default_stored_lde_storage(
  total_vram_bytes: Option<u64>,
  total_host_ram_bytes: Option<u64>,
) -> bool {
  matches!(
    (total_vram_bytes, total_host_ram_bytes),
    (Some(vram), Some(ram))
      if vram >= STORED_LDE_MIN_VRAM_BYTES
        && ram >= STORED_LDE_MIN_HOST_RAM_BYTES
  )
}

/// Rows per circuit per trace shard that a cell-bounded plan stays within
/// unless `max_rows` says otherwise. Of two layouts with the same committed
/// cells, the taller one proves slower: on an RTX PRO 6000, Init claim shards
/// of 1.5e9 cells took 30–32 s at 2^23 rows and 34.5–36 s at 2^24.
pub const DEFAULT_DEVICE_ROWS: usize = 1 << 23;

/// Default VRAM reserve (8 GiB, capped at 1/8 of total VRAM on smaller GPUs)
/// deducted from total device memory by `gpu::memory_budget` when
/// `MULTI_STARK_CUDA_MIN_FREE_BYTES` is unset. Covers CUDA driver/context
/// overhead, stream memory-pool warmup, and allocation page rounding so plans
/// never target 100% of physical VRAM.
#[cfg_attr(not(feature = "cuda"), allow(dead_code))]
pub(super) const DEFAULT_CUDA_MEMORY_RESERVE_BYTES: u64 = 8 << 30;

/// Computes the plannable VRAM budget from `total` device bytes and an
/// optional explicit reserve (`MULTI_STARK_CUDA_MIN_FREE_BYTES`).
#[cfg_attr(not(feature = "cuda"), allow(dead_code))]
pub(super) fn cuda_memory_budget_from_total(
  total: u64,
  reserve_override: Option<u64>,
) -> u64 {
  let reserve = reserve_override
    .unwrap_or_else(|| DEFAULT_CUDA_MEMORY_RESERVE_BYTES.min(total / 8));
  total.saturating_sub(reserve)
}

/// Maximum concurrent compiled-writer `DeviceTrace::write_rows` GPU tiles.
///
/// Compiled CUDA trace writers keep slots in GPU registers (needing only a
/// tiny status workspace plus up to one 64 MiB download tile per thread).
/// Bounding concurrency to 4 saturates GPU/PCIe during `batch_pins` while
/// capping live temporary tiles to `<= 256 MiB` and scaling down to 1 under
/// tight free VRAM.
#[cfg(test)]
pub(super) const COMPILED_WRITE_ROWS_MAX_CONCURRENCY: usize = 4;

/// Compute the concurrent compiled-writer `DeviceTrace::write_rows` permit
/// count for a given free-VRAM reading and download tile size.
///
/// Reserves `4 * tile_bytes` (`256 MiB` for `64 MiB` tiles) per permit and
/// clamps to `1..=COMPILED_WRITE_ROWS_MAX_CONCURRENCY`.
#[cfg(test)]
pub(super) fn compiled_write_rows_permits(
  free_vram_bytes: Option<u64>,
  tile_bytes: usize,
) -> usize {
  let per_permit =
    u64::try_from(tile_bytes).unwrap_or(u64::MAX).saturating_mul(4).max(1);
  match free_vram_bytes {
    Some(free) => usize::try_from(free / per_permit)
      .unwrap_or(usize::MAX)
      .clamp(1, COMPILED_WRITE_ROWS_MAX_CONCURRENCY),
    None => COMPILED_WRITE_ROWS_MAX_CONCURRENCY,
  }
}

#[cfg(test)]
struct WriteRowsGateState {
  active: usize,
  exclusive: bool,
  exclusive_waiting: usize,
}

/// Dynamic-cap counting semaphore bounding host-fallback
/// `DeviceTrace::write_rows` concurrency: GPU-interpreter circuits (and
/// tight-VRAM fallbacks) acquire `limit = 1` (strictly exclusive), while
/// compiled writers acquire up to 4 concurrent permits scaled by free VRAM.
#[cfg(test)]
pub(super) struct WriteRowsGate {
  state: std::sync::Mutex<WriteRowsGateState>,
  cvar: std::sync::Condvar,
}

#[cfg(test)]
pub(super) struct WriteRowsPermit<'a> {
  gate: &'a WriteRowsGate,
  exclusive: bool,
}

#[cfg(test)]
impl WriteRowsGate {
  pub(super) const fn new() -> Self {
    Self {
      state: std::sync::Mutex::new(WriteRowsGateState {
        active: 0,
        exclusive: false,
        exclusive_waiting: 0,
      }),
      cvar: std::sync::Condvar::new(),
    }
  }

  /// Acquire a permit once concurrency is within `limit.max(1)`. A `limit` of
  /// `1` acquires an exclusive permit that waits for all active permits to
  /// drain and blocks concurrent shared permits until released.
  pub(super) fn acquire(&self, limit: usize) -> WriteRowsPermit<'_> {
    let limit = limit.max(1);
    let mut state =
      self.state.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    if limit == 1 {
      state.exclusive_waiting += 1;
      while state.exclusive || state.active > 0 {
        state = self
          .cvar
          .wait(state)
          .unwrap_or_else(std::sync::PoisonError::into_inner);
      }
      state.exclusive_waiting -= 1;
      state.active = 1;
      state.exclusive = true;
      WriteRowsPermit { gate: self, exclusive: true }
    } else {
      while state.exclusive
        || state.exclusive_waiting > 0
        || state.active >= limit
      {
        state = self
          .cvar
          .wait(state)
          .unwrap_or_else(std::sync::PoisonError::into_inner);
      }
      state.active += 1;
      WriteRowsPermit { gate: self, exclusive: false }
    }
  }
}

#[cfg(test)]
impl Drop for WriteRowsPermit<'_> {
  fn drop(&mut self) {
    let mut state =
      self.gate.state.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    state.active = state.active.saturating_sub(1);
    if self.exclusive {
      state.exclusive = false;
    }
    self.gate.cvar.notify_all();
  }
}

/// Minimum spare VRAM headroom required to prefer `ShardedMode::Prefetch`
/// (which holds two adjacent shard images concurrently) over
/// `ShardedMode::SingleImage`. Without generous headroom, concurrent shard
/// images starve multi-stark's resident LDEs and trigger mid-shard spills.
#[cfg(feature = "cuda")]
pub(super) fn prefetch_peak_has_headroom(
  device_peak_bytes: u64,
  device_budget_bytes: Option<u64>,
) -> bool {
  let Some(budget) = device_budget_bytes else { return true };
  // Require at least 20% of the device budget (and at least 16 GiB on GPUs
  // whose budget exceeds 32 GiB) of spare headroom above the prefetched peak.
  let min_headroom =
    if budget > (32 << 30) { (budget / 5).max(16 << 30) } else { budget / 5 };
  device_peak_bytes.saturating_add(min_headroom) <= budget
}

#[cfg(feature = "cuda")]
fn prefetch_has_headroom(plan: &BatchPlan) -> bool {
  prefetch_peak_has_headroom(plan.device_peak_bytes, plan.device_budget_bytes)
}

/// What [`Backend::fit_device_circuits`] found, for its report.
#[cfg(feature = "cuda")]
#[derive(Default)]
struct DeviceSearch {
  admission: crate::execute::Admission,
  device_circuits: usize,
  whole_bytes: u64,
  /// Shard cells, rows and shards of the host layout.
  host_layout: (u64, usize, usize),
  trials: usize,
}

#[cfg(feature = "cuda")]
impl DeviceSearch {
  fn report(&self, plan: &BatchPlan) {
    let count = self.admission.circuits.iter().filter(|&&on| on).count();
    let (cells, rows, shards) = self.host_layout;
    eprintln!(
      "[aiur/gpu] device record of {} circuits ({} B) does not fit at the \
       host layout of {shards} shards ({cells} cells, {rows} rows); \
       populating {count} of them on the device ({:?}, {} B, {} candidates, {} \
       host stage-one cells); host peak {} of {} B, device peak {} of {:?} B",
      self.device_circuits,
      self.whole_bytes,
      self.admission.sharded,
      plan.device_record_bytes,
      self.trials,
      plan.host_stage1_cells,
      plan.proving_peak_bytes,
      plan.budget_bytes,
      plan.device_peak_bytes,
      plan.device_budget_bytes,
    );
  }
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct Options {
  pub max_rows: Option<usize>,
  pub max_ram_bytes: Option<u64>,
  pub retention: RetentionPolicy,
  pub device: Option<i32>,
  /// Device-residency bound in committed cells per shard. CUDA builds
  /// default to `AIUR_TRACE_SHARD_MAX_CELLS`, then [`DEFAULT_DEVICE_CELLS`];
  /// CPU builds apply it only when given.
  pub max_cells: Option<u64>,
  /// False keeps the common-row layout while using incremental population.
  pub packing: Option<bool>,
  pub max_device_bytes: Option<u64>,
  /// Build the next shard's witness while the current one is committed or
  /// proven, when that extra shard fits the RAM budget (the default), or
  /// never (`false`). Either schedule produces the same proof bytes.
  pub pipeline: Option<bool>,
  /// Prove with this layout instead of planning one. A planned layout is
  /// the one host population gets, whatever the population placement; a
  /// forced one is proven with the configured placement as given.
  pub layout: Option<streaming::BatchLayout>,
  /// A JSON file holding a [`super::streaming::BatchLayout`], or a proof
  /// report whose `plan.layout` holds one; [`Options::read`] loads it into
  /// `layout`.
  pub layout_file: Option<String>,
  /// Prove as one trace shard with every circuit active at these log2
  /// heights, in system circuit order; fixed tables keep their own heights.
  /// Every record that fits proves in the same shape, which is what a
  /// verifier circuit fixed in advance needs.
  pub fixed_log_heights: Option<Vec<u8>>,
  /// Plan exactly one trace shard. The committed-cell bound and the device
  /// budget do not apply: multi-stark admits device memory per phase and
  /// spills LDEs to the host when a phase does not fit, so a shard above
  /// the device model costs time, not correctness. The RAM budget still
  /// applies, and a record that cannot be one shard within it is refused.
  pub single_shard: bool,
}
impl Options {
  pub fn read(
    path: Option<&String>,
    rows: Option<&String>,
    retention: Option<&String>,
  ) -> Result<Self, String> {
    let mut result = if let Some(path) = path {
      serde_json::from_slice(&std::fs::read(path).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())?
    } else {
      Self::default()
    };
    if path.is_none() {
      result.max_rows = rows
        .map(|s| s.parse::<usize>().map_err(|e| e.to_string()))
        .transpose()?
        .filter(|&n| n != 0);
      result.retention = match retention.map_or("auto", String::as_str) {
        "auto" => RetentionPolicy::Auto,
        "retain" => RetentionPolicy::Retain,
        "regenerate" => RetentionPolicy::Regenerate,
        _ => return Err("retention must be auto, retain or regenerate".into()),
      };
    }
    if let Some(path) = result.layout_file.take() {
      result.layout = Some(read_layout(&path)?);
    }
    result.max_ram_bytes = Some(
      result
        .max_ram_bytes
        .unwrap_or_else(|| default_budget().unwrap_or(8 << 30)),
    );
    result.validate()?;
    Ok(result)
  }
  pub fn validate(&self) -> Result<(), String> {
    if self.max_rows.is_some_and(|n| n == 0 || !n.is_power_of_two()) {
      return Err("shard rows must be a positive power of two".into());
    }
    if self.max_ram_bytes == Some(0) {
      return Err("RAM budget must be positive".into());
    }
    if self.device.is_some_and(|d| d < 0) {
      return Err("negative CUDA device".into());
    }
    if self.max_cells == Some(0) {
      return Err("device cell budget must be positive".into());
    }
    if self.max_device_bytes == Some(0) {
      return Err("device RAM budget must be positive".into());
    }
    #[cfg(not(feature = "cuda"))]
    if self.device.is_some() {
      return Err("CUDA device requested from a CPU build".into());
    }
    if self.layout.is_some() && self.layout_file.is_some() {
      return Err("give either a layout or a layout file".into());
    }
    if self.fixed_log_heights.is_some()
      && (self.layout.is_some() || self.layout_file.is_some())
    {
      return Err("give either a layout or fixed log-heights".into());
    }
    if self.single_shard
      && (self.layout.is_some()
        || self.layout_file.is_some()
        || self.fixed_log_heights.is_some())
    {
      return Err("a single-shard plan cannot also take a fixed layout".into());
    }
    Ok(())
  }

  /// The layout to prove with, if the caller fixed one.
  pub fn forced_layout(
    &self,
  ) -> Result<Option<streaming::BatchLayout>, String> {
    match (&self.layout, &self.layout_file) {
      (Some(layout), _) => Ok(Some(layout.clone())),
      (None, Some(path)) => read_layout(path).map(Some),
      (None, None) => Ok(None),
    }
  }

  /// The committed-cell bound each shard is planned to, if any. A CUDA
  /// prover always runs on a device, so it is bounded even without an
  /// explicit device index; CPU proving is bounded only on request. Single-shard
  /// and fixed-layout (`fixed_log_heights`) plans are not bounded by cells.
  pub fn device_cells(&self) -> Result<Option<u64>, String> {
    if self.single_shard || self.fixed_log_heights.is_some() {
      return Ok(None);
    }
    if self.max_cells.is_some() || !cfg!(feature = "cuda") {
      return Ok(self.max_cells);
    }
    configured_cells_for_device(self.device).map(Some)
  }

  /// The row cap each shard is planned to: `max_rows` when given, otherwise
  /// [`DEFAULT_DEVICE_ROWS`] for a cell-bounded plan, and none otherwise.
  pub fn height_limit(&self) -> Result<Option<usize>, String> {
    if self.max_rows.is_some() {
      return Ok(self.max_rows);
    }
    Ok(self.device_cells()?.map(|_| DEFAULT_DEVICE_ROWS))
  }
}

/// Read a layout file: a bare [`super::streaming::BatchLayout`], or a JSON
/// object holding one at `layout` or `plan.layout` (a proof report).
pub fn read_layout(path: &str) -> Result<streaming::BatchLayout, String> {
  let value: serde_json::Value = serde_json::from_slice(
    &std::fs::read(path).map_err(|e| format!("{path}: {e}"))?,
  )
  .map_err(|e| format!("{path}: {e}"))?;
  let layout = if value.get("shards").is_some() {
    value
  } else if let Some(layout) = value.get("layout") {
    layout.clone()
  } else if let Some(layout) = value.get("plan").and_then(|p| p.get("layout")) {
    layout.clone()
  } else {
    return Err(format!("{path}: no batch layout"));
  };
  serde_json::from_value(layout).map_err(|e| format!("{path}: {e}"))
}

/// Committed-cell limit per shard for `device`: `AIUR_TRACE_SHARD_MAX_CELLS`
/// when set, otherwise scaled from `device`'s total VRAM via
/// [`default_device_cells_for_vram`].
pub fn configured_cells_for_device(device: Option<i32>) -> Result<u64, String> {
  match std::env::var("AIUR_TRACE_SHARD_MAX_CELLS") {
    Ok(value) => {
      value.parse::<u64>().ok().filter(|&n| n > 0).ok_or_else(|| {
        "AIUR_TRACE_SHARD_MAX_CELLS must be a positive integer".into()
      })
    },
    Err(std::env::VarError::NotPresent) => {
      #[cfg(feature = "cuda")]
      let total_vram = if gpu_count() > 0 {
        gpu::device_total_bytes(device.unwrap_or(0))
      } else {
        None
      };
      #[cfg(not(feature = "cuda"))]
      let total_vram = {
        let _ = device;
        None
      };
      Ok(default_device_cells_for_vram(total_vram))
    },
    Err(error) => Err(format!("AIUR_TRACE_SHARD_MAX_CELLS: {error}")),
  }
}

/// Default committed-cell cap per shard for recompute-mode proofs on `device`,
/// scaled from its total VRAM via [`default_recompute_cells_for_vram`].
pub fn default_recompute_cells_for_device(device: Option<i32>) -> u64 {
  #[cfg(feature = "cuda")]
  let total_vram = if gpu_count() > 0 {
    gpu::device_total_bytes(device.unwrap_or(0))
  } else {
    None
  };
  #[cfg(not(feature = "cuda"))]
  let total_vram = {
    let _ = device;
    None
  };
  default_recompute_cells_for_vram(total_vram)
}

/// The committed-cell limit per shard a controller sizes its workspace for:
/// `AIUR_TRACE_SHARD_MAX_CELLS`, otherwise scaled from device 0's total VRAM.
pub fn configured_cells() -> Result<u64, String> {
  configured_cells_for_device(None)
}

/// The default host budget, `MemTotal` less the one host reservation
/// ([`record_pool::host::default_budget`]), in bytes.
pub fn default_budget() -> Option<u64> {
  record_pool::host::default_budget().and_then(|n| u64::try_from(n).ok())
}

/// GPUs this process can prove on, counted without initializing CUDA: the
/// NVIDIA driver's device entries, narrowed by `CUDA_VISIBLE_DEVICES`. Zero
/// in a build without CUDA.
pub fn gpu_count() -> usize {
  if !cfg!(feature = "cuda") {
    return 0;
  }
  let present = std::fs::read_dir("/proc/driver/nvidia/gpus")
    .map_or(0, |entries| entries.filter_map(Result::ok).count());
  match std::env::var("CUDA_VISIBLE_DEVICES") {
    Ok(visible) => visible_devices(&visible, present),
    Err(_) => present,
  }
}

/// The devices a `CUDA_VISIBLE_DEVICES` value selects out of `present`. As
/// in the CUDA runtime, the list ends at its first invalid entry.
pub(crate) fn visible_devices(visible: &str, present: usize) -> usize {
  visible
    .split(',')
    .map(str::trim)
    .take_while(|entry| {
      entry.parse::<usize>().is_ok_and(|index| index < present)
        || entry.starts_with("GPU-")
        || entry.starts_with("MIG-")
    })
    .count()
    .min(present)
}

/// The process's peak resident set (`VmHWM`), in bytes.
pub fn peak_resident_memory() -> u64 {
  status_bytes("VmHWM:")
}

pub fn resident_memory() -> u64 {
  status_bytes("VmRSS:")
}

fn status_bytes(field: &str) -> u64 {
  std::fs::read_to_string("/proc/self/status")
    .ok()
    .and_then(|s| {
      s.lines().find_map(|l| {
        l.strip_prefix(field)
          .and_then(|v| v.split_whitespace().next()?.parse::<u64>().ok())
      })
    })
    .unwrap_or(0)
    .saturating_mul(1024)
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BatchPlan {
  pub max_rows: usize,
  pub shards: usize,
  pub retention: RetentionPolicy,
  pub budget_bytes: u64,
  pub stage1_cells: u64,
  pub generation_peak_bytes: u64,
  pub proving_peak_bytes: u64,
  pub fits: bool,
  pub suggested_parts: usize,
  /// Committed cells of the largest shard, and the device bound it was
  /// planned against.
  #[serde(default)]
  pub shard_cells: u64,
  #[serde(default)]
  pub device_cells: Option<u64>,
  #[serde(default)]
  pub host_stage1_cells: u64,
  #[serde(default)]
  pub device_record_bytes: u64,
  #[serde(default)]
  pub device_peak_bytes: u64,
  #[serde(default)]
  pub device_budget_bytes: Option<u64>,
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub layout: Option<streaming::BatchLayout>,
  #[serde(default, skip_serializing_if = "Vec::is_empty")]
  pub population: Vec<PopulationStatistics>,
  #[serde(default, skip_serializing_if = "Vec::is_empty")]
  pub candidates: Vec<PlanCandidate>,
  #[serde(default)]
  pub retained_bytes: u64,
  /// Peak without retaining earlier shards, independent of the selected policy.
  #[serde(default)]
  pub regenerated_peak_bytes: Option<u64>,
  /// Workspace outside the current retained commitment; CUDA keeps its
  /// conservative host workspace because commitments may spill from device.
  #[serde(default)]
  pub retained_workspace_peak_bytes: Option<u64>,
  /// Whether proving builds one shard's witness ahead of the prover;
  /// `proving_peak_bytes` then includes that witness.
  #[serde(default)]
  pub pipelined: bool,
  /// Host bytes of the largest shard witness, which pipelining holds in
  /// addition to the shard being committed or proven.
  #[serde(default)]
  pub lookahead_bytes: u64,
  /// The layout came from the caller rather than the planner.
  #[serde(default)]
  pub forced_layout: bool,
}

/// Who writes a circuit's stage-one rows.
#[derive(
  Clone, Copy, Debug, Default, Deserialize, Serialize, PartialEq, Eq,
)]
#[serde(rename_all = "snake_case")]
pub enum PopulationProvider {
  /// Host population from the execution record.
  #[default]
  Cpu,
  /// `AIUR_GPU_TRACE=generated`: the CUDA plan interpreter.
  GpuInterpreter,
  /// `AIUR_GPU_TRACE=compiled`: a writer from a registered compiled bundle.
  GpuCodegen,
}

/// Why a circuit's rows are populated on the host.
#[derive(
  Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq, PartialOrd, Ord,
)]
#[serde(rename_all = "snake_case")]
pub enum HostCause {
  /// Device population is not enabled (or not built).
  DeviceDisabled,
  /// Device population is enabled, but `AIUR_GPU_TRACE_CIRCUITS` excludes
  /// this circuit.
  NotSelected,
  /// `AIUR_GPU_TRACE=compiled` selects only compiled writers, and the
  /// registered bundle has none for this circuit.
  NotCompiled,
  /// A member's plan reads a hint channel the device does not implement.
  UnsupportedHint,
  /// A member's plan calls a map the device does not implement.
  UnsupportedMap,
  /// A member's plan exceeds a limit of the device encoding.
  EncodingLimit,
  /// Some members could be filled on the device, but not all of them.
  IneligibleGroup,
  /// The record's device population does not fit at the layout host
  /// population gets, so the whole record stays on the host.
  DeviceLayout,
  Rom,
  FixedTable,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PopulationStatistics {
  pub circuit: String,
  pub real_rows: usize,
  pub padded_rows: usize,
  pub stage1_cells: u64,
  pub generated: bool,
  #[serde(default)]
  pub provider: PopulationProvider,
  /// Empty when the circuit is generated on the device.
  #[serde(default, skip_serializing_if = "Vec::is_empty")]
  pub host_causes: Vec<HostCause>,
  pub reason: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PlanCandidate {
  pub rows: usize,
  pub shards: usize,
  pub shard_cells: u64,
  pub generation_peak_bytes: u64,
  pub proving_peak_bytes: u64,
  pub device_peak_bytes: u64,
  pub fits: bool,
}

impl From<&BatchPlan> for PlanCandidate {
  fn from(plan: &BatchPlan) -> Self {
    Self {
      rows: plan.max_rows,
      shards: plan.shards,
      shard_cells: plan.shard_cells,
      generation_peak_bytes: plan.generation_peak_bytes,
      proving_peak_bytes: plan.proving_peak_bytes,
      device_peak_bytes: plan.device_peak_bytes,
      fits: plan.fits,
    }
  }
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct RecordShape {
  pub heights: Vec<usize>,
  pub memory_intervals: Vec<(u64, u64, u64)>,
}

impl BatchPlan {
  pub fn retention(&self) -> Retention {
    match self.retention {
      RetentionPolicy::Retain => Retention::Retain,
      _ => Retention::Regenerate,
    }
  }
}

fn padded(n: usize) -> Result<usize, String> {
  if n == 0 {
    Ok(0)
  } else {
    n.checked_next_power_of_two().ok_or_else(|| "trace height overflow".into())
  }
}
fn bounded(n: u128) -> u64 {
  u64::try_from(n).unwrap_or(u64::MAX)
}

impl<B: WitnessField> Backend<'_, '_, B> {
  /// The fixed-table floor plus the caller's artifact/setup residency. An
  /// environment split cannot shrink these allocations.
  pub fn plan_fixed(
    &self,
    options: &Options,
    resident: u64,
  ) -> Result<BatchPlan, String> {
    let heights: Vec<_> =
      self.system.circuits.iter().map(|c| c.preprocessed_height).collect();
    self.plan_heights(&heights, options, resident)
  }

  /// Plan from the record before allocating the stage-one matrices. The RSS
  /// term includes the caller's advice/program residency and execution record.
  pub fn plan_batch(
    &self,
    record: &Execution<B>,
    options: &Options,
  ) -> Result<BatchPlan, String> {
    self.plan_record(record, options, resident_memory())
  }

  /// Resident controllers charge shared artifacts and execution records to
  /// their pool; the workspace plan receives only residency not charged there.
  pub fn plan_record(
    &self,
    record: &Execution<B>,
    options: &Options,
    resident: u64,
  ) -> Result<BatchPlan, String> {
    options.validate()?;
    let mut batch = self.plan_population(record, options, resident)?;
    let rows = self.record_rows(record)?;
    batch.population = rows
      .iter()
      .zip(&self.system.circuits)
      .enumerate()
      .map(|(ci, (&real, circuit))| {
        let generated = self.generated_circuit(record, ci);
        let (causes, reason) = self.population_cause(record, ci);
        let padded_rows = padded(real)?;
        Ok(PopulationStatistics {
          circuit: self.names[ci].clone(),
          real_rows: real,
          padded_rows,
          stage1_cells: bounded(
            padded_rows as u128 * circuit.main_width as u128,
          ),
          generated,
          provider: self.population_provider(record, ci),
          host_causes: causes,
          reason,
        })
      })
      .collect::<Result<_, String>>()?;
    Ok(batch)
  }

  /// Plans the layout host population would get, and populates on the
  /// device at that layout, pipelined whenever the host plan is, when the
  /// whole device record fits there. Otherwise it admits the device
  /// circuits that fit ([`Self::fit_device_circuits`]) at that layout, or,
  /// on request, at a smaller one whose fuller admission is predicted to
  /// prove faster; the layout, and so the proof, then depends on device
  /// memory, as the cell and device budgets already make it. A record whose
  /// device plan fits no layout keeps host population. A record host population cannot prove
  /// at any layout is planned with device population, which needs less host
  /// memory. A layout the caller forces is planned as given.
  fn plan_population(
    &self,
    record: &Execution<B>,
    options: &Options,
    resident: u64,
  ) -> Result<BatchPlan, String> {
    record.host_population.set(false);
    record.host_population.set_circuits(None);
    record.host_population.set_sharded_mode(crate::execute::ShardedMode::Off);
    #[cfg(feature = "cuda")]
    if self.device_plans_for(record).is_some()
      && options.forced_layout()?.is_none()
      && options.fixed_log_heights.is_none()
    {
      use crate::execute::ShardedMode;
      record.host_population.set(true);
      let host = self.plan_record_inner(record, options, resident)?;
      record.host_population.set(false);
      let Some(layout) = host.layout.clone().filter(|_| host.fits) else {
        return self.plan_record_inner(record, options, resident);
      };
      let keeps =
        |plan: &BatchPlan| plan.fits && (plan.pipelined || !host.pipelined);
      let mut device =
        self.plan_forced(record, layout.clone(), options, resident)?;
      if !keeps(&device) && layout.shards.len() > 1 {
        // The whole record does not fit: allow per-shard prefetch only when
        // two concurrent shard images still leave generous headroom for
        // multi-stark's resident LDEs.
        record.host_population.set_sharded_mode(ShardedMode::Prefetch);
        let candidate =
          self.plan_forced(record, layout.clone(), options, resident)?;
        if keeps(&candidate) && prefetch_has_headroom(&candidate) {
          device = candidate;
        } else {
          record.host_population.set_sharded_mode(ShardedMode::Off);
        }
      }
      if !keeps(&device) && layout.shards.len() > 1 {
        // Prefer single-image per-shard residency (at most one shard image
        // resident at a time, reusing unchanged tables across shards) whenever
        // prefetch would starve multi-stark VRAM.
        record.host_population.set_sharded_mode(ShardedMode::SingleImage);
        device = self.plan_forced(record, layout.clone(), options, resident)?;
      }
      if !keeps(&device) {
        // The executor and the prover plan a record under the same lane
        // options, so the prover reuses the executor's search.
        let key = format!(
          "{}|{resident}|{:?}",
          serde_json::to_string(options).map_err(|e| e.to_string())?,
          self.device_budget(options)?
        );
        let previous = record.host_population.admitted(&key);
        let mut search = true;
        if let Some(previous) = previous {
          // An earlier search that admitted nothing is not repeated.
          search = false;
          if previous.circuits.iter().any(|&on| on) {
            if let Some(reused) = self.plan_admission(
              record, &layout, &previous, options, resident, &keeps,
            )? {
              device = reused;
            } else {
              search = true;
            }
          }
        }
        if search {
          let found = self.fit_device_circuits(
            record, &layout, &host, options, resident, &keeps,
          )?;
          let plan = if found.admission.circuits.iter().any(|&on| on) {
            self.plan_admission(
              record,
              &layout,
              &found.admission,
              options,
              resident,
              &keeps,
            )?
          } else {
            None
          };
          if let Some(plan) = &plan
            && std::env::var_os("AIUR_POPULATION_REPORT").is_some()
          {
            found.report(plan);
          }
          record.host_population.set_admitted(
            key,
            if plan.is_some() {
              found.admission
            } else {
              crate::execute::Admission {
                circuits: vec![false; self.members.len()],
                sharded: ShardedMode::Off,
              }
            },
          );
          if let Some(plan) = plan {
            device = plan;
          }
        }
      }
      if keeps(&device) {
        if std::env::var_os("AIUR_POPULATION_REPORT").is_some()
          && record.host_population.circuits().is_none()
          && record.host_population.sharded()
        {
          eprintln!(
            "[aiur/gpu] all device circuits fit via per-shard device record \
             ({:?}, {} shards, max shard record {} B, device peak {} of {:?} B)",
            record.host_population.sharded_mode(),
            layout.shards.len(),
            device.device_record_bytes,
            device.device_peak_bytes,
            device.device_budget_bytes,
          );
        }
        device.forced_layout = false;
        device.candidates = host.candidates;
        return Ok(device);
      }
      record.host_population.set_circuits(None);
      record.host_population.set_sharded_mode(ShardedMode::Off);
      record.host_population.set(true);
      return Ok(host);
    }
    self.plan_record_inner(record, options, resident)
  }

  /// The plan of `admission` for `record`, whose host layout is `layout`,
  /// if `keeps` accepts it. Sets the record's population override to the
  /// admitted circuits and sharding mode, or clears them when `None`.
  #[cfg(feature = "cuda")]
  pub(super) fn plan_admission(
    &self,
    record: &Execution<B>,
    layout: &streaming::BatchLayout,
    admission: &crate::execute::Admission,
    options: &Options,
    resident: u64,
    keeps: &impl Fn(&BatchPlan) -> bool,
  ) -> Result<Option<BatchPlan>, String> {
    let chosen = layout.clone();
    record.host_population.set_sharded_mode(admission.sharded);
    record.host_population.set_circuits(Some(admission.circuits.clone()));
    let plan = self.plan_forced(record, chosen, options, resident)?;
    if keeps(&plan) {
      return Ok(Some(plan));
    }
    record.host_population.set_circuits(None);
    record.host_population.set_sharded_mode(crate::execute::ShardedMode::Off);
    Ok(None)
  }

  /// When all device circuits do not fit beside the host layout's shards,
  /// searches for the admitted subset that minimizes remaining host stage-one
  /// cells while satisfying `keeps`, comparing:
  /// 1. Descending stage-one padded cells (heaviest circuits first, run-split
  ///    so oversized circuits do not block smaller ones behind them), and
  /// 2. Dynamic marginal cells-per-byte using incremental table refcounts
  ///    (amortizing shared ROM/callee tables across callers and admitting
  ///    zero-marginal-table circuits immediately).
  ///
  /// For multi-shard layouts, searches in [`ShardedMode::SingleImage`] and
  /// upgrades the winning subset to [`ShardedMode::Off`] or
  /// [`ShardedMode::Prefetch`] if `keeps` still accepts it. The host layout,
  /// and so the proof host population would make, is kept unchanged.
  #[cfg(feature = "cuda")]
  fn fit_device_circuits(
    &self,
    record: &Execution<B>,
    layout: &streaming::BatchLayout,
    host: &BatchPlan,
    options: &Options,
    resident: u64,
    keeps: &impl Fn(&BatchPlan) -> bool,
  ) -> Result<DeviceSearch, String> {
    use crate::execute::ShardedMode;
    let mut found = DeviceSearch {
      admission: crate::execute::Admission {
        circuits: vec![false; self.members.len()],
        sharded: ShardedMode::Off,
      },
      ..DeviceSearch::default()
    };
    let Some(plans) = self.device_plans.as_ref() else { return Ok(found) };
    let rows = self.record_rows(record)?;
    let multi_shard = layout.shards.len() > 1;
    let search_mode =
      if multi_shard { ShardedMode::SingleImage } else { ShardedMode::Off };
    let model = if multi_shard {
      plans.record_model_for(self, record, layout, false)?
    } else {
      plans.record_model(self, record)?
    };
    let eligible: Vec<(usize, u128)> = (0..plans.circuits.len())
      .filter(|&ci| plans.supports(record, ci) && rows[ci] != 0)
      .map(|ci| {
        let cells = padded(rows[ci])? as u128
          * self.system.circuits[ci].main_width as u128;
        Ok((ci, cells))
      })
      .collect::<Result<_, String>>()?;
    if eligible.is_empty() {
      found.host_layout = (host.shard_cells, host.max_rows, host.shards);
      return Ok(found);
    }
    let mut whole = vec![false; plans.circuits.len()];
    for &(ci, _) in &eligible {
      whole[ci] = true;
    }
    let generated = |admitted: &[bool]| -> Vec<bool> {
      (0..self.system.circuits.len())
        .map(|ci| admitted.get(ci).copied().unwrap_or(false))
        .collect()
    };
    let terms = self.layout_terms(layout);
    let eval_plan = |m: &gpu::RecordModel, admitted: &[bool]| {
      let shard_bytes = m.shard_bytes_vec(admitted);
      let max_bytes = match &shard_bytes {
        Some(per_shard) => per_shard.iter().copied().max().unwrap_or(0),
        None => m.bytes(admitted),
      };
      self.plan_forced_terms(
        &terms,
        &generated(admitted),
        max_bytes,
        shard_bytes.as_deref(),
        options,
        resident,
      )
    };
    let mut trials = 1;
    let admitted = if keeps(&eval_plan(&model, &whole)?) {
      whole.clone()
    } else {
      // Strategy A: descending stage-one cells first, split-run greedy so
      // shared-table heavy circuits are never starved by tiny leaves.
      let mut by_cells = eligible.clone();
      by_cells.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
      let mut admitted_cells = vec![false; plans.circuits.len()];
      let mut runs = Vec::with_capacity(1);
      runs.push(0..by_cells.len());
      while let Some(run) = runs.pop() {
        if run.is_empty() {
          continue;
        }
        trials += 1;
        let mut trial = admitted_cells.clone();
        for &(ci, _) in &by_cells[run.clone()] {
          trial[ci] = true;
        }
        if keeps(&eval_plan(&model, &trial)?) {
          admitted_cells = trial;
        } else if run.len() > 1 {
          let middle = run.start + run.len() / 2;
          runs.push(middle..run.end);
          runs.push(run.start..middle);
        }
      }
      let plan_cells = eval_plan(&model, &admitted_cells)?;

      // Strategy B: dynamic marginal cells-per-byte, recomputing each
      // candidate's exact incremental byte cost as shared tables are pulled in.
      let mut admitted_marginal = vec![false; plans.circuits.len()];
      let mut state = model.marginal_state();
      let mut remaining = eligible.clone();
      while !remaining.is_empty() {
        let best_pos = remaining
          .iter()
          .enumerate()
          .max_by(|&(_, &(ci_a, cells_a)), &(_, &(ci_b, cells_b))| {
            let da = state.delta_bytes(ci_a).max(1);
            let db = state.delta_bytes(ci_b).max(1);
            cells_a
              .saturating_mul(db)
              .cmp(&cells_b.saturating_mul(da))
              .then(cells_a.cmp(&cells_b))
              .then(ci_b.cmp(&ci_a))
          })
          .map(|(idx, _)| idx)
          .expect("remaining is non-empty");
        let (ci, _) = remaining.swap_remove(best_pos);
        admitted_marginal[ci] = true;
        trials += 1;
        if keeps(&eval_plan(&model, &admitted_marginal)?) {
          state.commit(ci);
        } else {
          admitted_marginal[ci] = false;
        }
      }
      let plan_marginal = eval_plan(&model, &admitted_marginal)?;

      let ok_cells = admitted_cells.iter().any(|&on| on) && keeps(&plan_cells);
      let ok_marginal =
        admitted_marginal.iter().any(|&on| on) && keeps(&plan_marginal);
      match (ok_cells, ok_marginal) {
        (true, true) => {
          let key = |plan: &BatchPlan, adm: &[bool]| {
            (
              plan.host_stage1_cells,
              plan.device_record_bytes,
              std::cmp::Reverse(adm.iter().filter(|&&on| on).count()),
            )
          };
          if key(&plan_marginal, &admitted_marginal)
            < key(&plan_cells, &admitted_cells)
          {
            admitted_marginal
          } else {
            admitted_cells
          }
        },
        (true, false) => admitted_cells,
        (false, true) => admitted_marginal,
        (false, false) => vec![false; plans.circuits.len()],
      }
    };
    let mut chosen_mode = search_mode;
    if multi_shard && admitted.iter().any(|&on| on) {
      let whole_model = plans.record_model(self, record)?;
      trials += 1;
      if keeps(&eval_plan(&whole_model, &admitted)?) {
        chosen_mode = ShardedMode::Off;
      } else {
        let prefetch_model =
          plans.record_model_for(self, record, layout, true)?;
        trials += 1;
        let prefetch_plan = eval_plan(&prefetch_model, &admitted)?;
        if keeps(&prefetch_plan) && prefetch_has_headroom(&prefetch_plan) {
          chosen_mode = ShardedMode::Prefetch;
        }
      }
    }
    found.admission =
      crate::execute::Admission { circuits: admitted, sharded: chosen_mode };
    found.device_circuits = eligible.len();
    found.whole_bytes = model.bytes(&whole);
    found.host_layout = (host.shard_cells, host.max_rows, host.shards);
    found.trials = trials;
    Ok(found)
  }

  fn plan_record_inner(
    &self,
    record: &Execution<B>,
    options: &Options,
    resident: u64,
  ) -> Result<BatchPlan, String> {
    let mut batch = self.plan_incremental(record, options, resident)?;
    if options.single_shard && batch.shards != 1 {
      batch.fits = false;
    }
    Ok(batch)
  }

  #[cfg(feature = "cuda")]
  pub(super) fn device_plans_for(
    &self,
    record: &Execution<B>,
  ) -> Option<&gpu::DevicePlans> {
    self
      .device_plans
      .as_ref()
      .filter(|plans| plans.circuits.iter().any(|&on| on))
      .filter(|_| !record.host_population.get())
  }

  /// Who populates circuit `ci`.
  pub(super) fn population_provider(
    &self,
    record: &Execution<B>,
    ci: usize,
  ) -> PopulationProvider {
    if !self.generated_circuit(record, ci) {
      return PopulationProvider::Cpu;
    }
    #[cfg(feature = "cuda")]
    if self
      .device_plans
      .as_ref()
      .and_then(gpu::DevicePlans::compiled)
      .is_some_and(|compiled| compiled.covers(ci))
    {
      return PopulationProvider::GpuCodegen;
    }
    PopulationProvider::GpuInterpreter
  }

  /// Why circuit `ci` is populated where it is, as categories and text.
  fn population_cause(
    &self,
    record: &Execution<B>,
    ci: usize,
  ) -> (Vec<HostCause>, String) {
    if self.generated_circuit(record, ci) {
      #[cfg(feature = "cuda")]
      if let Some(provider) = self
        .device_plans
        .as_ref()
        .and_then(|plans| plans.compiled()?.provider(ci))
      {
        return (vec![], provider);
      }
      (vec![], "generated on device".to_owned())
    } else if ci >= self.members.len() + self.tables.len() {
      (vec![HostCause::Rom], "ROM circuit".to_owned())
    } else if ci >= self.members.len() {
      (vec![HostCause::FixedTable], "fixed table".to_owned())
    } else {
      #[cfg(feature = "cuda")]
      if let Some(plans) = &self.device_plans {
        if plans.circuits[ci] && !plans.supports(record, ci) {
          return (
            vec![HostCause::UnsupportedHint],
            "the record binds no device data to its arena reads".to_owned(),
          );
        }
        if (record.host_population.get() || !record.host_population.admits(ci))
          && plans.circuits[ci]
        {
          return (
            vec![HostCause::DeviceLayout],
            "the device record does not fit at the host layout".to_owned(),
          );
        }
        return plans.host_cause(self, ci);
      }
      (vec![HostCause::DeviceDisabled], "host population selected".to_owned())
    }
  }

  pub(super) fn generated_circuit(
    &self,
    record: &Execution<B>,
    ci: usize,
  ) -> bool {
    #[cfg(feature = "cuda")]
    {
      self.device_plans_for(record).is_some_and(|plans| {
        plans.supports(record, ci) && record.host_population.admits(ci)
      })
    }
    #[cfg(not(feature = "cuda"))]
    {
      let _ = (record, ci);
      false
    }
  }

  pub fn record_shape(
    &self,
    record: &Execution<B>,
  ) -> Result<RecordShape, String> {
    self.plan.validate_record_shape(record)?;
    let mut heights = Vec::new();
    for (ci, members) in self.members.iter().enumerate() {
      let logical: usize =
        members.iter().map(|&i| record.queries.tables[i].len()).sum();
      heights.push(padded(logical.div_ceil(self.circuit_lanes[ci]))?);
    }
    heights.extend(
      self
        .system
        .circuits
        .iter()
        .skip(heights.len())
        .take(self.tables.len())
        .map(|c| c.preprocessed_height),
    );
    let mut memory_intervals = Vec::new();
    for &width in &self.rom.widths {
      let cells = record.memory.width_cells(width);
      if cells.len() > 0 {
        let start = 0u64;
        let end = start
          .checked_add(cells.len() as u64)
          .ok_or("ROM boundary overflow")?;
        memory_intervals.push((width as u64, start, end));
      }
      heights.push(padded(self.rom.row_count_for_entries(width, cells.len()))?);
    }
    Ok(RecordShape { heights, memory_intervals })
  }

  pub fn plan_heights(
    &self,
    heights: &[usize],
    options: &Options,
    resident: u64,
  ) -> Result<BatchPlan, String> {
    self.plan_placed_heights(heights, options, resident, &[], 0)
  }

  fn plan_placed_heights(
    &self,
    heights: &[usize],
    options: &Options,
    resident: u64,
    generated: &[bool],
    device_record_bytes: u64,
  ) -> Result<BatchPlan, String> {
    options.validate()?;
    if heights.len() != self.system.circuits.len()
      || heights.iter().any(|&h| h != 0 && !h.is_power_of_two())
    {
      return Err("invalid planning heights".into());
    }
    let budget =
      options.max_ram_bytes.or_else(default_budget).unwrap_or(8 << 30).max(1);
    if heights
      .iter()
      .zip(&self.system.circuits)
      .any(|(&h, c)| c.preprocessed_height != 0 && h != c.preprocessed_height)
    {
      return Err("planning changed a fixed table's height".into());
    }
    let tallest = heights
      .iter()
      .zip(&self.system.circuits)
      .filter(|(_, c)| c.preprocessed_height == 0)
      .map(|(&h, _)| h)
      .max()
      .unwrap_or(1)
      .max(1);
    let cells: u128 = heights
      .iter()
      .zip(&self.system.circuits)
      .map(|(&h, c)| h as u128 * c.main_width as u128)
      .sum();
    let host_cells: u128 = heights
      .iter()
      .zip(&self.system.circuits)
      .enumerate()
      .filter(|(ci, _)| !generated.get(*ci).copied().unwrap_or(false))
      .map(|(_, (&h, c))| h as u128 * c.main_width as u128)
      .sum();
    let descriptors: u128 = heights
      .iter()
      .enumerate()
      .filter(|(ci, _)| !generated.get(*ci).copied().unwrap_or(false))
      .map(|(_, &h)| h as u128 * 32)
      .sum();
    let upload = if generated.iter().any(|&on| on) { 256 << 20 } else { 0 };
    let generation =
      u128::from(resident) + host_cells * 8 + descriptors + upload;
    let device_cells = options.device_cells()?;
    let device_budget = self.device_budget(options)?;
    let mut rows = options.height_limit()?.unwrap_or(tallest).min(tallest);
    let mut candidates = Vec::new();
    loop {
      let shards = tallest.div_ceil(rows);
      let shard_cells = self.shard_committed_cells(heights, rows);
      let device_peak = self.device_peak(
        shard_cells,
        self.shard_stage1_cells(heights, rows),
        self.shard_population_cells(heights, rows),
        device_record_bytes,
        rows,
        false,
      );
      let (mut single, retained, prep) = self.prove_allocation(heights, rows);
      if cfg!(feature = "cuda") {
        single = self.placed_device_host_allocation(
          heights,
          rows,
          shards,
          options.retention == RetentionPolicy::Regenerate,
          generated,
        );
      }
      // Keep the observed RSS in this estimate even though the caller drops
      // its record. This conservatively covers artifact/advice residency and
      // allocator pages that are not returned to the operating system.
      let base = u128::from(resident) + host_cells * 8 + prep;
      let regenerated_peak = base + single;
      let retained_peak =
        base + single + retained * shards.saturating_sub(1) as u128;
      let retention = match options.retention {
        _ if self.requires_regeneration(shards) => RetentionPolicy::Regenerate,
        RetentionPolicy::Auto if retained_peak <= u128::from(budget) => {
          RetentionPolicy::Retain
        },
        RetentionPolicy::Auto => RetentionPolicy::Regenerate,
        x => x,
      };
      let peak = if retention == RetentionPolicy::Retain {
        retained_peak
      } else {
        regenerated_peak
      };
      // Halving rows also bounds what one shard keeps on the device. It never
      // lowers the row sums of the batch, so a plan over the key's row
      // budgets stops here.
      let within = self.plan_within_budget(heights, rows, shards);
      let fits = generation.max(peak) <= u128::from(budget)
        && within
        && device_budget.is_none_or(|budget| device_peak <= u128::from(budget))
        && device_cells.is_none_or(|limit| shard_cells <= u128::from(limit));
      candidates.push(PlanCandidate {
        rows,
        shards,
        shard_cells: bounded(shard_cells),
        generation_peak_bytes: bounded(generation),
        proving_peak_bytes: bounded(peak),
        device_peak_bytes: bounded(device_peak),
        fits,
      });
      if fits
        || rows == 1
        || !within
        || shards >= Self::MAX_SHARDS
        || generation > u128::from(budget)
        || device_budget.is_some_and(|budget| {
          self.device_peak(0, 0, 0, device_record_bytes, 0, false)
            > u128::from(budget)
        })
      {
        return Ok(BatchPlan {
          max_rows: rows,
          shards,
          retention,
          budget_bytes: budget,
          stage1_cells: bounded(cells),
          generation_peak_bytes: bounded(generation),
          proving_peak_bytes: bounded(peak),
          fits,
          suggested_parts: usize::try_from(
            generation.max(peak).div_ceil(u128::from(budget)),
          )
          .unwrap_or(usize::MAX)
          .max(1),
          shard_cells: bounded(shard_cells),
          device_cells,
          host_stage1_cells: bounded(host_cells),
          device_record_bytes,
          device_peak_bytes: bounded(device_peak),
          device_budget_bytes: device_budget,
          layout: None,
          population: Vec::new(),
          candidates,
          retained_bytes: bounded(retained * shards as u128),
          regenerated_peak_bytes: Some(bounded(
            generation.max(regenerated_peak),
          )),
          retained_workspace_peak_bytes: None,
          pipelined: false,
          lookahead_bytes: 0,
          forced_layout: false,
        });
      }
      rows /= 2;
    }
  }

  #[cfg_attr(not(feature = "cuda"), allow(clippy::unnecessary_wraps))]
  pub(super) fn device_budget(
    &self,
    options: &Options,
  ) -> Result<Option<u64>, String> {
    if options.single_shard || options.fixed_log_heights.is_some() {
      return Ok(None);
    }
    if let Some(bytes) = options.max_device_bytes {
      return Ok(Some(bytes));
    }
    #[cfg(feature = "cuda")]
    return gpu::memory_budget(self.device).map(Some);
    #[cfg(not(feature = "cuda"))]
    Ok(None)
  }

  /// Device peak of a shard committing `cells` cells (`stage1_cells` of them
  /// stage-one main trace cells and `population_cells` of them stage-one plus
  /// stage-two cells), with `tallest` rows and a device record of `record`
  /// bytes (zero without device population).
  ///
  /// Models three residency phases separately:
  /// - Stage-1 population needs the device record, its launch workspaces,
  ///   preprocessed tables, Merkle hashing buffers, and stage-1 traces/LDEs.
  /// - Stage-2 lookup commitment needs stage-1 and stage-2 traces/LDEs plus
  ///   Merkle buffers; a releasable per-shard record (`sharded_record`) is
  ///   already finished after stage 1 and is reclaimed before stage-2
  ///   allocations when VRAM is tight.
  /// - Quotient and FRI opening need all committed LDEs plus FRI opening and
  ///   Merkle buffers, without a releasable per-shard record.
  ///
  /// Whole-record residency (`!sharded_record`) keeps `record` charged across
  /// stage 2 and opening so the planner only chooses non-sharded residency
  /// when the full record survives every shard without mid-batch eviction.
  #[allow(clippy::too_many_arguments)]
  pub(super) fn device_peak(
    &self,
    cells: u128,
    stage1_cells: u128,
    population_cells: u128,
    record: u64,
    tallest: usize,
    sharded_record: bool,
  ) -> u128 {
    #[cfg(feature = "cuda")]
    {
      // `record` includes the population launch workspaces; a shard
      // without device population has neither.
      let population = u128::from(record);
      let blowup = 1u128 << self.parameters.log_blowup;
      let fixed: u128 = self
        .system
        .circuits
        .iter()
        .map(|c| {
          c.preprocessed_height as u128
            * (8 * (1 + blowup) * c.preprocessed_width as u128 + 64 * blowup)
        })
        .sum();
      let height = tallest.max(
        self
          .system
          .circuits
          .iter()
          .map(|c| c.preprocessed_height)
          .max()
          .unwrap_or(0),
      );
      // Merkle commitment buffers are needed during stage 1 and stage 2; FRI
      // opening buffers (`192 + 160` bytes per tallest LDE row) only coexist
      // with committed LDEs during quotient and opening.
      let merkle = height as u128 * blowup * 88;
      let opening = height as u128 * blowup * (192 + 160) + merkle;
      // During stage-one/two generation, 1× traces coexist with `blowup`×
      // LDEs. By quotient and FRI opening, 1× traces have been released after
      // lookup evaluation and quotient chunks are written directly into their
      // LDE buffers, so resident committed storage is `blowup` words per cell.
      let generation_lde = |cells: u128| cells * 8 * (blowup + 1);
      let proving_lde = |cells: u128| cells * 8 * blowup;
      let stage1 =
        population + fixed + merkle + generation_lde(stage1_cells);
      let pinned =
        if sharded_record && gpu::release_enabled() { 0 } else { population };
      let stage2 =
        pinned + fixed + merkle + generation_lde(population_cells);
      let proving = pinned + fixed + opening + proving_lde(cells);
      stage1.max(stage2).max(proving)
    }
    #[cfg(not(feature = "cuda"))]
    {
      let _ = (
        cells,
        stage1_cells,
        population_cells,
        record,
        tallest,
        sharded_record,
      );
      0
    }
  }

  /// Committed cells of the first (largest) shard: every function or memory
  /// circuit contributes at most `rows` padded rows, fixed tables their full
  /// domain. Counts stage-one, stage-two and quotient (extension) columns.
  fn shard_committed_cells(&self, heights: &[usize], rows: usize) -> u128 {
    self.shard_cells_of(heights, rows, true)
  }

  /// [`Self::shard_committed_cells`] without the quotient columns.
  fn shard_population_cells(&self, heights: &[usize], rows: usize) -> u128 {
    self.shard_cells_of(heights, rows, false)
  }

  /// Stage-one main trace cells of the first (largest) shard.
  fn shard_stage1_cells(&self, heights: &[usize], rows: usize) -> u128 {
    heights
      .iter()
      .zip(&self.system.circuits)
      .map(|(&height, c)| {
        let n =
          if c.preprocessed_height == 0 { height.min(rows) } else { height };
        n as u128 * c.main_width as u128
      })
      .sum()
  }

  fn shard_cells_of(
    &self,
    heights: &[usize],
    rows: usize,
    quotient: bool,
  ) -> u128 {
    heights
      .iter()
      .zip(&self.system.circuits)
      .map(|(&height, c)| {
        let n =
          if c.preprocessed_height == 0 { height.min(rows) } else { height };
        let quotient = if quotient { 3 * c.quotient_degree() } else { 0 };
        n as u128 * (c.main_width + c.stage_2_width + quotient) as u128
      })
      .sum()
  }

  pub(super) fn prove_allocation(
    &self,
    heights: &[usize],
    rows: usize,
  ) -> (u128, u128, u128) {
    let b = 1u128 << self.parameters.log_blowup;
    let (
      mut witness,
      mut lde,
      mut lookups,
      mut messages,
      mut stage2,
      mut committed,
      mut prep,
      mut tallest,
    ) = (0u128, 0, 0, 0, 0, 0, 0, 0);
    for (&height, c) in heights.iter().zip(&self.system.circuits) {
      let n = if c.preprocessed_height == 0 { height.min(rows) } else { height }
        as u128;
      if n == 0 {
        continue;
      }
      tallest = tallest.max(n);
      let count = c.num_lookups as u128;
      let args: u128 =
        c.graph.lookups.iter().map(|l| l.args.len() as u128).sum();
      let main = c.main_width as u128;
      witness += 8 * n * (main + count + args)
        + n * size_of::<multi_stark::lookup::LookupRowMut<'_, Val>>() as u128;
      lde += 8 * b * n * main;
      lookups += 8 * n * (count + args);
      messages += 32 * n * count;
      stage2 += 8 * n * c.stage_2_width as u128;
      committed += 8
        * b
        * n
        * (main + c.stage_2_width as u128 + 3 * c.quotient_degree() as u128);
      prep += 8
        * (1 + b)
        * c.preprocessed_width as u128
        * c.preprocessed_height as u128
        + 64 * b * c.preprocessed_height as u128;
    }
    let h = b * tallest;
    let retained = lde + 64 * h + lookups;
    let phase2 = retained + messages + stage2;
    let open = committed + 192 * h + 160 * h + 88 * h;
    (witness.max(phase2).max(open), retained, prep)
  }

  /// Host workspace when the CUDA prover commits, builds stage two and opens
  /// on the device; the CPU phases of [`Self::prove_allocation`] would
  /// overstate it several times. The host holds witnesses: shard traces and,
  /// unless the device derives them, their lookup buffers. A retained single
  /// shard takes its trace from the source matrices the caller already
  /// counts; otherwise the supplier copies it. With several shards, at most
  /// the shard being committed or proven and the next one are held, and
  /// shards after the first contain only the rows of taller circuits beyond
  /// the earlier shards. Upload staging is a constant. Retained multi-shard
  /// commitments keep the CPU model, since device pressure can spill them to
  /// the host. The large recursive verifier measured 25.0 GiB (host lookups)
  /// and 10.5 GiB (device lookups) peak RSS for one shard.
  #[cfg(all(test, feature = "cuda"))]
  pub(super) fn device_host_allocation(
    &self,
    heights: &[usize],
    rows: usize,
    shards: usize,
    regenerate: bool,
  ) -> u128 {
    self.placed_device_host_allocation(heights, rows, shards, regenerate, &[])
  }

  fn placed_device_host_allocation(
    &self,
    heights: &[usize],
    rows: usize,
    shards: usize,
    regenerate: bool,
    generated: &[bool],
  ) -> u128 {
    // Witness bytes of the first two shards: (trace, lookups) for each.
    let mut witness = [(0u128, 0u128); 2];
    for (ci, (&height, c)) in
      heights.iter().zip(&self.system.circuits).enumerate()
    {
      let args: u128 =
        c.graph.lookups.iter().map(|l| l.args.len() as u128).sum();
      let lookup_row = if self.gpu_lookup_only {
        0
      } else {
        8 * (c.num_lookups as u128 + args)
          + size_of::<multi_stark::lookup::LookupRowMut<'_, Val>>() as u128
      };
      for (shard, (trace, lookups)) in witness.iter_mut().enumerate() {
        let n = if c.preprocessed_height == 0 {
          height.saturating_sub(shard * rows).min(rows)
        } else {
          height
        } as u128;
        if !generated.get(ci).copied().unwrap_or(false) {
          *trace += 8 * n * c.main_width as u128;
        }
        *lookups += n * lookup_row;
      }
    }
    let staging = 256 << 20;
    let [(trace, lookups), (next_trace, next_lookups)] = witness;
    match (shards, regenerate) {
      (1, false) => lookups + staging,
      (1, true) => trace + lookups + staging,
      _ => trace + lookups + next_trace + next_lookups + staging,
    }
  }
}

#[cfg(test)]
mod tests {
  use super::{
    COMPACT_VRAM_DEVICE_CELLS, DEFAULT_DEVICE_CELLS,
    DEFAULT_RECOMPUTE_DEVICE_CELLS, LARGE_VRAM_DEVICE_CELLS,
    LARGE_VRAM_THRESHOLD_BYTES, MAX_RECOMPUTE_DEVICE_CELLS,
    MEDIUM_VRAM_THRESHOLD_BYTES, MIN_RECOMPUTE_DEVICE_CELLS,
    STORED_LDE_MIN_HOST_RAM_BYTES, STORED_LDE_MIN_VRAM_BYTES,
    default_device_cells_for_vram, default_recompute_cells_for_vram,
    should_default_stored_lde_storage,
  };

  #[test]
  fn default_device_cells_scales_by_vram_tier() {
    assert_eq!(default_device_cells_for_vram(None), DEFAULT_DEVICE_CELLS);
    assert_eq!(
      default_device_cells_for_vram(Some(48 << 30)),
      COMPACT_VRAM_DEVICE_CELLS
    );
    assert_eq!(
      default_device_cells_for_vram(Some(80 << 30)),
      COMPACT_VRAM_DEVICE_CELLS
    );
    assert_eq!(
      default_device_cells_for_vram(Some(MEDIUM_VRAM_THRESHOLD_BYTES - 1)),
      COMPACT_VRAM_DEVICE_CELLS
    );
    assert_eq!(
      default_device_cells_for_vram(Some(MEDIUM_VRAM_THRESHOLD_BYTES)),
      DEFAULT_DEVICE_CELLS
    );
    assert_eq!(
      default_device_cells_for_vram(Some(96 << 30)),
      DEFAULT_DEVICE_CELLS
    );
    assert_eq!(
      default_device_cells_for_vram(Some(128 << 30)),
      DEFAULT_DEVICE_CELLS
    );
    assert_eq!(
      default_device_cells_for_vram(Some(LARGE_VRAM_THRESHOLD_BYTES - 1)),
      DEFAULT_DEVICE_CELLS
    );
    assert_eq!(
      default_device_cells_for_vram(Some(LARGE_VRAM_THRESHOLD_BYTES)),
      LARGE_VRAM_DEVICE_CELLS
    );
    assert_eq!(
      default_device_cells_for_vram(Some(192 << 30)),
      LARGE_VRAM_DEVICE_CELLS
    );
    assert_eq!(DEFAULT_DEVICE_CELLS, 2_000_000_000);
  }

  #[test]
  fn default_recompute_cells_scales_and_clamps_by_vram() {
    assert_eq!(
      default_recompute_cells_for_vram(None),
      DEFAULT_RECOMPUTE_DEVICE_CELLS
    );
    assert_eq!(
      default_recompute_cells_for_vram(Some(16 << 30)),
      MIN_RECOMPUTE_DEVICE_CELLS
    );
    assert_eq!(
      default_recompute_cells_for_vram(Some(48 << 30)),
      5_280_000_000
    );
    assert_eq!(
      default_recompute_cells_for_vram(Some(80 << 30)),
      8_800_000_000
    );
    assert_eq!(
      default_recompute_cells_for_vram(Some(98 << 30)),
      10_780_000_000
    );
    assert_eq!(
      default_recompute_cells_for_vram(Some(141 << 30)),
      15_510_000_000
    );
    assert_eq!(
      default_recompute_cells_for_vram(Some(256 << 30)),
      MAX_RECOMPUTE_DEVICE_CELLS
    );
  }

  #[test]
  fn stored_lde_storage_default_requires_large_vram_and_host_ram() {
    assert!(!should_default_stored_lde_storage(None, Some(256 << 30)));
    assert!(!should_default_stored_lde_storage(Some(96 << 30), None));
    assert!(!should_default_stored_lde_storage(
      Some(STORED_LDE_MIN_VRAM_BYTES - 1),
      Some(256 << 30),
    ));
    assert!(!should_default_stored_lde_storage(
      Some(96 << 30),
      Some(STORED_LDE_MIN_HOST_RAM_BYTES - 1),
    ));
    assert!(should_default_stored_lde_storage(
      Some(STORED_LDE_MIN_VRAM_BYTES),
      Some(STORED_LDE_MIN_HOST_RAM_BYTES)
    ));
    assert!(should_default_stored_lde_storage(Some(80 << 30), Some(235 << 30)));
    assert!(should_default_stored_lde_storage(Some(96 << 30), Some(249 << 30)));
  }
}

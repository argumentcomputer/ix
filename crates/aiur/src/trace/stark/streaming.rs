//! Explicit circuit ranges and bounded population from an immutable record.
use super::*;
use multi_stark::{
  batch::Retention,
  witness::{PreparedWitness, TraceSource},
};
use serde::{Deserialize, Serialize};
use std::time::{Duration, Instant};

const MAX_SHARDS: usize = 65_536;

/// One population thread's reusable buffers.
struct Scratch<F> {
  scratch: Vec<F>,
  buffer: Vec<F>,
  /// A depth circuit's own row, before placement.
  source: Vec<F>,
  /// Gap limb counts of rows whose counts were already taken.
  ranges: RangeCounts,
}

impl<F> Default for Scratch<F> {
  fn default() -> Self {
    Self {
      scratch: Vec::new(),
      buffer: Vec::new(),
      source: Vec::new(),
      ranges: RangeCounts::default(),
    }
  }
}
/// Circuits listed by name in a [`PopulationReport`].
const TOP_CIRCUITS: usize = 15;

#[derive(
  Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize,
)]
pub struct CircuitSlice {
  pub first: usize,
  pub rows: usize,
  pub height: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ShardLayout {
  pub circuits: Vec<CircuitSlice>,
  pub fixed_counts: bool,
}

/// What planning a layout needs that does not depend on which circuits the
/// device populates ([`Backend::layout_terms`]).
pub(super) struct LayoutTerms {
  metadata: u128,
  shards: Vec<ShardTerms>,
}

struct ShardTerms {
  /// Main-trace cells of each circuit with rows in the shard.
  main: Vec<(usize, u128)>,
  committed: u128,
  population: u128,
  tallest: usize,
  max_rows: usize,
  cpu: u128,
  saved: u128,
  prep: u128,
  lookup: u128,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BatchLayout {
  pub version: u32,
  pub shards: Vec<ShardLayout>,
  pub memory_intervals: Vec<(u64, u64, u64)>,
}

/// Host population time of one circuit of one shard, in thread-seconds of
/// its own work. Allocation requests a zeroed matrix; large ones come from
/// fresh zero pages, so most of their zeroing is paid on first touch: by
/// filling for real rows, and by the prover for padding rows that nothing
/// writes.
#[derive(Clone, Copy, Debug, Default)]
struct CircuitTime {
  allocation: Duration,
  fill: Duration,
}

/// Population time of one shard witness.
#[derive(Clone, Debug, Default)]
struct ShardTime {
  circuits: Vec<CircuitTime>,
  lookups: Duration,
  wall: Duration,
}

/// Where host population time went in an incremental proof. Shard and
/// round `wall_seconds` are elapsed time; allocation and fill seconds are
/// thread-seconds summed over circuits that populate concurrently.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct PopulationReport {
  /// Whether witnesses were built one shard ahead of the prover.
  pub pipelined: bool,
  pub preparation_seconds: f64,
  /// Wall time of every shard witness build.
  pub population_seconds: f64,
  /// Time the prover waited for a witness: all of population when serial,
  /// the part proving did not hide when pipelined.
  pub stall_seconds: f64,
  pub rounds: Vec<PopulationTotals>,
  pub shards: Vec<PopulationTotals>,
  /// The slowest circuits, summed over shards and rounds.
  pub top_circuits: Vec<CircuitPopulation>,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct PopulationTotals {
  pub round: usize,
  /// Absent from round totals.
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub shard: Option<usize>,
  pub wall_seconds: f64,
  pub allocation_seconds: f64,
  pub fill_seconds: f64,
  pub lookup_seconds: f64,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct CircuitPopulation {
  pub circuit: String,
  pub seconds: f64,
  pub allocation_seconds: f64,
  pub fill_seconds: f64,
  /// Seconds in the first and, when regenerated, second proving round.
  pub round_seconds: Vec<f64>,
  /// Shards holding rows of this circuit.
  pub shards: usize,
  pub real_rows: u64,
  pub padded_cells: u64,
}

pub use super::batch::PhaseTimings;

/// A proof from [`Backend::prove_incremental_timed`] and its timing.
pub struct IncrementalRun {
  pub proof: BatchProof,
  /// Preparation plus every witness build.
  pub trace_seconds: f64,
  /// Proving wall time, less the time it waited for witnesses.
  pub proving_seconds: f64,
  /// Inline batch self-verification time (zero for `prove_prepared_unverified`).
  pub verify_seconds: f64,
  /// Per-phase streamed proving timings.
  pub phases: PhaseTimings,
  pub population: PopulationReport,
}

#[derive(Clone)]
struct Member {
  function: usize,
  first: usize,
  end: usize,
}

/// Named phase times, for the `AIUR_POPULATION_REPORT` preparation line.
struct Phases {
  clock: Instant,
  done: Vec<(&'static str, f64)>,
}

impl Default for Phases {
  fn default() -> Self {
    Self { clock: Instant::now(), done: Vec::new() }
  }
}

impl Phases {
  fn lap(&mut self, name: &'static str) {
    self.done.push((name, self.clock.elapsed().as_secs_f64()));
    self.clock = Instant::now();
  }
}

/// What preparing a record needs from the host alone. Counts and spans
/// only: its size depends on the trace plan's tables, not the record's rows.
struct HostParts {
  /// The trace plan these parts were prepared on.
  plan: usize,
  /// The circuits the device was to populate, whose depth range uses
  /// `counts` leaves out.
  generated: Vec<bool>,
  /// Whether host depth gap-limb counts were deferred to round-one shard
  /// population instead of running a separate `depth_ranges` pre-pass.
  deferred_ranges: bool,
  counts: Vec<Vec<u64>>,
  members: Vec<Vec<Member>>,
  rows: Vec<usize>,
  phases: Vec<(&'static str, f64)>,
}

impl HostParts {
  fn retained_bytes(&self) -> usize {
    size_of::<Self>()
      + self.generated.len()
      + self
        .counts
        .iter()
        .map(|c| size_of::<Vec<u64>>() + size_of::<u64>() * c.len())
        .sum::<usize>()
      + self
        .members
        .iter()
        .map(|m| size_of::<Vec<Member>>() + size_of::<Member>() * m.len())
        .sum::<usize>()
      + size_of::<usize>() * self.rows.len()
      + size_of::<(&str, f64)>() * self.phases.len()
  }
}

/// A record and the host-only part of its preparation for one root call,
/// from [`Backend::prepare_host`].
pub struct HostPrepared<B: WitnessField> {
  record: Execution<B>,
  entry: String,
  args: Vec<B::Element>,
  parts: HostParts,
  cached_plan: Option<Box<(planning::Options, planning::BatchPlan)>>,
}

impl<B: WitnessField> HostPrepared<B> {
  pub fn record(&self) -> &Execution<B> {
    &self.record
  }

  pub fn into_record(self) -> Execution<B> {
    self.record
  }

  pub fn entry(&self) -> &str {
    &self.entry
  }

  pub fn args(&self) -> &[B::Element] {
    &self.args
  }

  /// Attaches a [`planning::BatchPlan`] computed for `options` so proving can
  /// reuse it when the prover's options match.
  pub fn set_cached_plan(
    &mut self,
    options: planning::Options,
    plan: planning::BatchPlan,
  ) {
    self.cached_plan = Some(Box::new((options, plan)));
  }

  /// Returns the cached [`planning::BatchPlan`] when it was computed for
  /// `options`.
  pub fn cached_plan(
    &self,
    options: &planning::Options,
  ) -> Option<&planning::BatchPlan> {
    self
      .cached_plan
      .as_deref()
      .and_then(|(opts, plan)| (opts == options).then_some(plan))
  }

  /// Host bytes held beside the record.
  pub fn retained_bytes(&self) -> usize {
    self.parts.retained_bytes()
      + self.entry.len()
      + size_of_val(self.args.as_slice())
  }
}

/// An execution validated once for one backend; every shard supply reuses it
/// without revalidating the record.
pub struct PreparedRecord<'r, B: WitnessField> {
  record: &'r Execution<B>,
  backend_identity: std::sync::Arc<()>,
  counts: Vec<Vec<u64>>,
  deferred_host_ranges: bool,
  members: Vec<Vec<Member>>,
  rows: Vec<usize>,
  #[cfg(feature = "cuda")]
  device: Option<std::sync::Arc<gpu::DeviceRecord>>,
}

fn ram_budget(options: &planning::Options) -> u64 {
  options
    .max_ram_bytes
    .or_else(planning::default_budget)
    .unwrap_or(8 << 30)
    .max(1)
}

fn padded(rows: usize) -> Result<usize, String> {
  if rows == 0 {
    Ok(0)
  } else {
    rows
      .checked_next_power_of_two()
      .ok_or_else(|| "trace height overflow".into())
  }
}

/// Greedily selects shards to retain across the challenge barrier (always
/// including shard zero, which round one commits last) and returns
/// `(retained_mask, round2_order)` ordered by ascending `extra_peak` to
/// minimize peak residency `max_i (extra_peak[r_i] + sum_{j >= i} s1[r_j])`.
#[cfg(test)]
pub(super) fn select_retained_shards(
  s1_vram: &[u128],
  extra_peak: &[u128],
  vram_limit: u128,
) -> (Vec<bool>, Vec<usize>) {
  let shards = s1_vram.len();
  if shards == 0 {
    return (Vec::new(), Vec::new());
  }
  let mut selected = vec![0usize];
  let fits = |candidate: &[usize]| -> bool {
    let mut order = candidate.to_vec();
    order.sort_by_key(|&s| (extra_peak[s], s));
    let mut held: u128 = order.iter().map(|&s| s1_vram[s]).sum();
    for s in order {
      if held.saturating_add(extra_peak[s]) > vram_limit {
        return false;
      }
      held = held.saturating_sub(s1_vram[s]);
    }
    true
  };
  let mut candidates: Vec<usize> = (1..shards).collect();
  candidates.sort_by_key(|&s| (s1_vram[s], extra_peak[s], s));
  for s in candidates {
    let mut trial = selected.clone();
    trial.push(s);
    if fits(&trial) {
      selected = trial;
    }
  }
  selected.sort_by_key(|&s| (extra_peak[s], s));
  let mut mask = vec![false; shards];
  for &s in &selected {
    mask[s] = true;
  }
  (mask, selected)
}

/// Working VRAM headroom reserved for `multi-stark`'s `batch_pins` workspaces
/// (`CudaFriWorkspace` coset/barycentric caches plus the 64 MiB evaluation chunk
/// buffer) when checking Stage-1 retention co-residency across `batch_pins`.
pub(super) const STAGE1_PINNING_WORKSPACE_OVERHEAD_BYTES: u128 = 2u128 << 30;

/// Computes the VRAM budget available for co-resident Stage-1 shards in
/// [`select_retained_shards_with_r1`]: 74% of the plannable `device_budget`,
/// minus preprocessed `fixed_vram` tables and any pinned non-sharded
/// `DeviceRecord` (`pinned_device_record_bytes`).
#[cfg_attr(not(feature = "cuda"), allow(dead_code))]
pub(super) fn stage1_retention_vram_limit(
  device_budget: u64,
  fixed_vram: u128,
  pinned_device_record_bytes: u128,
) -> u128 {
  (u128::from(device_budget) * 74 / 100)
    .saturating_sub(fixed_vram)
    .saturating_sub(pinned_device_record_bytes)
}

/// Computes `(extra_pin_limit, solo_pin_limit)` for co-residency between
/// retained Stage-1 commitments and unretained shards' `DeviceRecord` images
/// during `batch_pins` (stage-1 pinning):
/// - `extra_pin_limit`: 74% of `device_budget` minus `fixed_vram`, governing
///   multi-shard Stage-1 retention alongside `batch_pins`.
/// - `solo_pin_limit`: 78% of `device_budget` minus `fixed_vram`, governing
///   whether even shard 0's solo `Stage1` can stay resident across `batch_pins`.
#[cfg_attr(not(feature = "cuda"), allow(dead_code))]
pub(super) fn stage1_pinning_vram_limits(
  device_budget: u64,
  fixed_vram: u128,
) -> (u128, u128) {
  let extra = (u128::from(device_budget) * 74 / 100).saturating_sub(fixed_vram);
  let solo = (u128::from(device_budget) * 78 / 100).saturating_sub(fixed_vram);
  (extra, solo)
}

/// Greedily selects shards to retain across the challenge barrier while
/// checking both Round-1 commit peaks (shards `shards-1..=0` while higher
/// retained shards stay resident) and Round-2 co-resident peaks, without
/// falsely rejecting small tail shards when the final solo shard runs alone.
#[cfg_attr(not(test), allow(dead_code))]
pub(super) fn select_retained_shards_with_r1(
  s1_vram: &[u128],
  s1_commit: &[u128],
  extra_peak: &[u128],
  vram_limit: u128,
) -> (Vec<bool>, Vec<usize>) {
  select_retained_shards_with_pinning(
    s1_vram,
    s1_commit,
    extra_peak,
    &[],
    vram_limit,
    None,
  )
}

/// Like [`select_retained_shards_with_r1`], additionally checking `batch_pins`
/// co-residency when `pin_limits = Some((extra_limit, solo_limit))` and
/// unretained shards load a GPU `DeviceRecord` (`pin_record_bytes`).
///
/// Under stage-1 pinning, all retained shards stay resident on the GPU while
/// `batch_pins` evaluates unretained shards' traces from the `DeviceRecord`.
/// If keeping even shard 0 alone resident would exceed `solo_limit` alongside
/// the largest unretained shard's `DeviceRecord` (and retaining every shard
/// does not fit), shard 0 is not retained across the barrier so `batch_pins`
/// runs with zero Stage-1 LDEs pinned in VRAM and shard 0 recommits in Round 2
/// reusing its host-cached Merkle tree.
pub(super) fn select_retained_shards_with_pinning(
  s1_vram: &[u128],
  s1_commit: &[u128],
  extra_peak: &[u128],
  pin_record_bytes: &[u128],
  vram_limit: u128,
  pin_limits: Option<(u128, u128)>,
) -> (Vec<bool>, Vec<usize>) {
  let shards = s1_vram.len();
  if shards == 0 {
    return (Vec::new(), Vec::new());
  }
  if shards == 1 {
    return (vec![true], vec![0]);
  }
  let pin_peak = |is_ret: &[bool]| -> u128 {
    let max_unret_rec = (0..shards)
      .filter(|&u| !is_ret[u])
      .map(|u| pin_record_bytes.get(u).copied().unwrap_or(0))
      .max()
      .unwrap_or(0);
    if max_unret_rec == 0 {
      return 0;
    }
    let held: u128 =
      (0..shards).filter(|&r| is_ret[r]).map(|r| s1_vram[r]).sum();
    if held == 0 {
      return 0;
    }
    held
      .saturating_add(max_unret_rec)
      .saturating_add(STAGE1_PINNING_WORKSPACE_OVERHEAD_BYTES)
  };
  let fits = |candidate: &[usize]| -> bool {
    let mut is_ret = vec![false; shards];
    for &s in candidate {
      is_ret[s] = true;
    }
    // Round 1 commits `shards-1..=0`: when committing shard `k`, all retained
    // shards `r > k` sit in VRAM simultaneously.
    let mut r1_held = 0u128;
    for k in (0..shards).rev() {
      if r1_held > 0 && r1_held.saturating_add(s1_commit[k]) > vram_limit {
        return false;
      }
      if is_ret[k] {
        r1_held = r1_held.saturating_add(s1_vram[k]);
      }
    }
    // Stage-1 pinning runs between Round 1 and Round 2 while all retained
    // Stage-1 LDEs remain resident and unretained shards upload `DeviceRecord`.
    if let Some((extra_pin_limit, solo_pin_limit)) = pin_limits
      && candidate.len() < shards
    {
      let limit =
        if candidate.len() <= 1 { solo_pin_limit } else { extra_pin_limit };
      if pin_peak(&is_ret) > limit {
        return false;
      }
    }
    // Round 2 proves retained shards in ascending `extra_peak` order: check
    // peak whenever at least one other retained shard remains co-resident.
    let mut order = candidate.to_vec();
    order.sort_by_key(|&s| (extra_peak[s], s));
    let mut held: u128 = order.iter().map(|&s| s1_vram[s]).sum();
    for (pos, s) in order.iter().copied().enumerate() {
      if pos + 1 < order.len()
        && held.saturating_add(extra_peak[s]) > vram_limit
      {
        return false;
      }
      held = held.saturating_sub(s1_vram[s]);
    }
    true
  };
  // If even keeping shard 0 alone resident overflows `solo_pin_limit` during
  // `batch_pins` (and retaining every shard does not fit), retain zero shards.
  if !fits(&[0]) {
    let all_shards: Vec<usize> = (0..shards).collect();
    if fits(&all_shards) {
      let mut order = all_shards;
      order.sort_by_key(|&s| (extra_peak[s], s));
      return (vec![true; shards], order);
    }
    return (vec![false; shards], Vec::new());
  }
  let mut selected = vec![0usize];
  let mut candidates: Vec<usize> = (1..shards).collect();
  candidates.sort_by_key(|&s| (s1_vram[s], extra_peak[s], s));
  for s in candidates {
    let mut trial = selected.clone();
    trial.push(s);
    if fits(&trial) {
      selected = trial;
    }
  }
  selected.sort_by_key(|&s| (extra_peak[s], s));
  let mut mask = vec![false; shards];
  for &s in &selected {
    mask[s] = true;
  }
  (mask, selected)
}

impl<B: WitnessField> Backend<'_, '_, B> {
  fn fixed_circuit(&self, ci: usize) -> bool {
    (self.members.len()..self.members.len() + self.tables.len()).contains(&ci)
  }

  /// Whether circuit `ci` is a fixed table, whose height never changes.
  pub fn is_fixed_table(&self, ci: usize) -> bool {
    self.fixed_circuit(ci)
  }

  pub fn record_rows(
    &self,
    record: &Execution<B>,
  ) -> Result<Vec<usize>, String> {
    self.plan.validate_record_shape(record)?;
    self.validated_record_rows(record)
  }

  /// [`Self::record_rows`] of a record whose shape is already validated.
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
            .ok_or("circuit row count overflow")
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

  /// Preserve every padded slice of the common-row-cap producer.
  pub fn uniform_layout(
    &self,
    record: &Execution<B>,
    max_rows: usize,
  ) -> Result<BatchLayout, String> {
    if max_rows == 0 || !max_rows.is_power_of_two() {
      return Err("shard rows must be a positive power of two".into());
    }
    let rows = self.record_rows(record)?;
    let heights =
      rows.iter().map(|&n| padded(n)).collect::<Result<Vec<_>, _>>()?;
    let count = heights
      .iter()
      .enumerate()
      .filter(|(ci, _)| !self.fixed_circuit(*ci))
      .map(|(_, &h)| h.div_ceil(max_rows))
      .max()
      .unwrap_or(1)
      .max(1);
    if count > MAX_SHARDS {
      return Err("too many trace shards".into());
    }
    let mut shards = Vec::new();
    for i in 0..count {
      let first = i.checked_mul(max_rows).ok_or("shard offset overflow")?;
      let circuits = rows
        .iter()
        .zip(&heights)
        .enumerate()
        .map(|(ci, (&n, &h))| {
          if self.fixed_circuit(ci) {
            CircuitSlice { first: 0, rows: n, height: h }
          } else {
            CircuitSlice {
              first: first.min(n),
              rows: n.saturating_sub(first).min(max_rows),
              height: h.saturating_sub(first).min(max_rows),
            }
          }
        })
        .collect();
      shards.push(ShardLayout { circuits, fixed_counts: i == 0 });
    }
    let layout = BatchLayout {
      version: 1,
      shards,
      memory_intervals: self.record_shape(record)?.memory_intervals,
    };
    self.validate_layout(&rows, &layout)?;
    Ok(layout)
  }

  /// One trace shard with every circuit active at the log2 heights `logs`,
  /// in system circuit order. Fixed tables must keep their own heights.
  pub fn fixed_layout(
    &self,
    record: &Execution<B>,
    logs: &[u8],
  ) -> Result<BatchLayout, String> {
    let rows = self.record_rows(record)?;
    if logs.len() != rows.len() {
      return Err("fixed layouts need one log-height per circuit".into());
    }
    let circuits = rows
      .iter()
      .zip(logs)
      .enumerate()
      .map(|(ci, (&n, &log))| {
        let height = (log < 32)
          .then(|| 1usize << log)
          .ok_or("fixed log-height exceeds the Goldilocks domain")?;
        if self.fixed_circuit(ci) && height != n {
          return Err(format!(
            "circuit {ci} is a fixed table of {n} rows, not {height}"
          ));
        }
        if n > height {
          return Err(format!(
            "circuit {ci} needs {n} rows; the fixed layout allows {height}"
          ));
        }
        Ok(CircuitSlice { first: 0, rows: n, height })
      })
      .collect::<Result<Vec<_>, String>>()?;
    let layout = BatchLayout {
      version: 1,
      shards: vec![ShardLayout { circuits, fixed_counts: true }],
      memory_intervals: self.record_shape(record)?.memory_intervals,
    };
    self.validate_layout(&rows, &layout)?;
    Ok(layout)
  }

  fn committed_width(&self, ci: usize) -> u128 {
    let c = &self.system.circuits[ci];
    c.main_width as u128
      + c.stage_2_width as u128
      + 3 * c.quotient_degree() as u128
  }
}

/// Minimum saved rows required per dyadic split so wide circuits never
/// fragment into tiny trailing slices whose downstream verifier opening cost
/// (`O(width)`) outweighs the saved prover work (`saved_rows * width`).
const DYADIC_MIN_SAVED_ROWS: usize = 16_384;

/// Minimum saved committed cells required to split a trailing circuit slice
/// into dyadic power-of-two pieces: eliminates power-of-two rounding waste on
/// large circuits without inflating active-circuit counts on tiny ones.
const DYADIC_MIN_SAVED_CELLS: u128 = 2_000_000;

/// Maximum MMCS leaf-row width in Goldilocks words (`131_072 * 8 = 1 MiB`)
/// kept on the GPU direct-read BLAKE3 fast path by multi-stark's commitment
/// kernel.
const LEAF_ROW_MAX_COLS: usize = 131_072;

/// Split a trailing slice of `len` rows (already `<= piece_rows`) into at most
/// `max_parts` (1..=3) dyadic pieces whenever doing so eliminates significant
/// power-of-two padding waste (`>= DYADIC_MIN_SAVED_ROWS` rows and
/// `> DYADIC_MIN_SAVED_CELLS` committed cells).
#[cfg(test)]
pub(super) fn dyadic_split(
  len: usize,
  width: u128,
  max_parts: usize,
) -> Result<Vec<usize>, String> {
  dyadic_split_with_min_cells(len, width, max_parts, DYADIC_MIN_SAVED_CELLS)
}

/// Split a trailing slice of `len` rows into at most `max_parts` (1..=3)
/// dyadic pieces whenever doing so saves both at least `DYADIC_MIN_SAVED_ROWS`
/// rows and more than `min_saved_cells` committed cells.
pub(super) fn dyadic_split_with_min_cells(
  len: usize,
  width: u128,
  max_parts: usize,
  min_saved_cells: u128,
) -> Result<Vec<usize>, String> {
  if max_parts <= 1 || len == 0 || len.is_power_of_two() {
    return Ok(vec![len]);
  }
  let cap = max_parts.min(3);
  let mut parts = Vec::with_capacity(cap);
  let mut rem = len;
  while parts.len() + 1 < cap && rem > 0 && !rem.is_power_of_two() {
    let h = padded(rem)?;
    let p = 1usize << rem.ilog2();
    let tail = rem - p;
    let h2 = p + padded(tail)?;
    let saved_rows_2 = h.saturating_sub(h2);
    let saved_2 = saved_rows_2 as u128 * width;
    if saved_rows_2 >= DYADIC_MIN_SAVED_ROWS
      && saved_2 > min_saved_cells
      && (rem as u128) * 100 < 72 * (h as u128)
    {
      parts.push(p);
      rem = tail;
      continue;
    }
    // Lookahead 3-way split (e.g. `2^20 + 2^19 + small_tail`): a single split
    // saves zero rows because `padded(tail) == p`, while peeling off both `p`
    // and `p2` recovers nearly `p2 * width` cells.
    if parts.len() + 2 < cap && !tail.is_power_of_two() {
      let p2 = 1usize << tail.ilog2();
      let tail2 = tail - p2;
      let h3 = p + p2 + padded(tail2)?;
      let saved_rows_3 = h.saturating_sub(h3);
      let saved_3 = saved_rows_3 as u128 * width;
      if saved_rows_3 >= 2 * DYADIC_MIN_SAVED_ROWS
        && saved_3 > 2 * min_saved_cells
        && (rem as u128) * 100 < 82 * (h as u128)
      {
        parts.push(p);
        parts.push(p2);
        rem = tail2;
      }
    }
    break;
  }
  parts.push(rem);
  Ok(parts)
}

struct ShardBin {
  layout: ShardLayout,
  load: u128,
  max_height: usize,
  /// Number of dynamic circuits active in this shard.
  active_circuits: usize,
  /// Summed opened committed columns (`main + stage2 + 3 * quotient_degree`)
  /// across dynamic circuits active in this shard, used to price downstream
  /// aggregation cost accurately when evaluating split candidates.
  opened_cols: u128,
  /// Bitmask of distinct `log2(height)` values active in this shard
  /// (including fixed tables).
  height_mask: u64,
  /// Summed `[main_width, stage_2_width, 3 * quotient_degree]` per
  /// `log2(height)` to keep MMCS leaf rows within [`LEAF_ROW_MAX_COLS`].
  height_cols: [[usize; 3]; 33],
}

#[derive(Clone, Copy)]
enum PackMode {
  HeightGrouped,
  Compact,
}

struct PackContext<'a> {
  num_circuits: usize,
  widths: &'a [[usize; 3]],
  room: u128,
  fixed_max_height: usize,
  fixed_height_mask: u64,
  fixed_cols: &'a [[usize; 3]; 33],
}

fn pack_pieces(
  pieces: &[(u128, usize, CircuitSlice)],
  ctx: &PackContext<'_>,
  mode: PackMode,
) -> Result<Vec<ShardBin>, String> {
  let mut bins: Vec<ShardBin> = Vec::new();
  for &(cost, ci, slice) in pieces {
    let h = slice.height;
    let log = (h.ilog2() as usize).min(32);
    let log_bit = 1u64 << log;
    let w = ctx.widths[ci];
    let eligible = |&(_, bin): &(usize, &ShardBin)| {
      bin.layout.circuits[ci].height == 0 && bin.load + cost <= ctx.room
    };
    let best = match mode {
      PackMode::HeightGrouped => bins
        .iter()
        .enumerate()
        .filter(eligible)
        .min_by_key(|&(i, bin)| {
          let cur = bin.height_cols[log];
          let new_max_col =
            (cur[0] + w[0]).max(cur[1] + w[1]).max(cur[2] + w[2]);
          let exceeds_leaf_row = new_max_col > LEAF_ROW_MAX_COLS;
          let height_growth = h.saturating_sub(bin.max_height);
          let already_has_log = (bin.height_mask & log_bit) != 0;
          let max_log = bin.max_height.max(1).ilog2() as usize;
          let height_gap = max_log.abs_diff(log);
          let remaining = ctx.room - (bin.load + cost);
          (
            exceeds_leaf_row,
            height_growth,
            !already_has_log,
            height_gap,
            if exceeds_leaf_row { new_max_col } else { 0 },
            remaining,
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
          let new_max_col =
            (cur[0] + w[0]).max(cur[1] + w[1]).max(cur[2] + w[2]);
          let exceeds_leaf_row = new_max_col > LEAF_ROW_MAX_COLS;
          let remaining = ctx.room - (bin.load + cost);
          let already_has_log = (bin.height_mask & log_bit) != 0;
          let height_growth = h.saturating_sub(bin.max_height);
          let max_log = bin.max_height.max(1).ilog2() as usize;
          let height_gap = max_log.abs_diff(log);
          (
            exceeds_leaf_row,
            remaining,
            !already_has_log,
            height_growth,
            if exceeds_leaf_row { new_max_col } else { 0 },
            height_gap,
            i,
          )
        })
        .map(|(i, _)| i),
    };
    let index = match best {
      Some(index) => index,
      None => {
        if bins.len() == MAX_SHARDS {
          return Err("too many trace shards".into());
        }
        let is_first = bins.is_empty();
        bins.push(ShardBin {
          layout: ShardLayout {
            circuits: vec![CircuitSlice::default(); ctx.num_circuits],
            fixed_counts: is_first,
          },
          load: 0,
          max_height: ctx.fixed_max_height,
          active_circuits: 0,
          opened_cols: 0,
          height_mask: ctx.fixed_height_mask,
          height_cols: *ctx.fixed_cols,
        });
        bins.len() - 1
      },
    };
    let bin = &mut bins[index];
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
}

/// Trade-off weights for `layout_score`, calibrated from the in-circuit
/// aggregator's per-opening cost model (`Q3-aiur-layout.md`):
/// - One opened base column costs `~0.10–0.15 ms` in level-1 aggregation
///   (`~0.22 ms` after the `1.85×` tree multiplier).
/// - Fixed per-active-circuit opening overhead (`select_rows`, `open_batch`,
///   `ood_loop`) equals `~4–10` opened columns (`CIRCUIT_OPENING_COL_EQUIV = 8`).
/// - One whole trace shard costs `~4.1 s` total (`~18,600` column-equivalents;
///   rounded conservatively to `16,000` so splitting a `3,093`-column circuit
///   like `Blake3::compress` is priced at `~3,101` column-equivalents per extra
///   piece instead of `1` flat opening, while narrow circuits can split freely
///   whenever doing so saves a trace shard).
const SHARD_COL_EQUIV: u128 = 16_000;
const CIRCUIT_OPENING_COL_EQUIV: u128 = 8;

/// Circuits at least this many committed columns wide (e.g. `Blake3::compress`
/// at `3,093` columns) are also evaluated under width-protected dyadic split
/// policies so trailing pieces are not split into extra openings unless the
/// shard-count reduction genuinely outweighs re-opening all columns in
/// aggregation.
const WIDE_CIRCUIT_COLS: u128 = 512;
const WIDE_DYADIC_MIN_SAVED_ROWS: u128 = 131_072;

#[derive(Clone, Copy)]
enum WideSplitPolicy {
  Standard,
  Protected,
  UnsplitTail,
}

fn layout_score(bins: &[ShardBin]) -> (u128, usize, usize, usize, u128, u128) {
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
  // In-circuit `Pcs::select_rows` walks all active circuits `M` once per
  // distinct height `D` in the shard, so height-heterogeneity cost scales
  // with `M * D`.
  let weighted_height_walks: usize = bins
    .iter()
    .map(|b| {
      b.active_circuits.saturating_mul(b.height_mask.count_ones() as usize)
    })
    .sum();
  let active_openings: u128 =
    bins.iter().map(|b| b.active_circuits as u128).sum();
  let opened_cols: u128 = bins.iter().map(|b| b.opened_cols).sum();
  let sum_max_heights: u128 = bins.iter().map(|b| b.max_height as u128).sum();
  let max_load: u128 = bins.iter().map(|b| b.load).max().unwrap_or(0);
  let shards = bins.len();
  let effective_cost = (shards as u128)
    .saturating_mul(SHARD_COL_EQUIV)
    .saturating_add(opened_cols)
    .saturating_add(active_openings.saturating_mul(CIRCUIT_OPENING_COL_EQUIV));
  (
    effective_cost,
    exceeds_trees,
    shards,
    weighted_height_walks,
    sum_max_heights,
    max_load,
  )
}

impl<B: WitnessField> Backend<'_, '_, B> {
  pub(super) fn packed_layout(
    &self,
    rows: &[usize],
    intervals: &[(u64, u64, u64)],
    cells: u128,
    max_rows: Option<usize>,
  ) -> Result<BatchLayout, String> {
    let fixed: u128 = rows
      .iter()
      .enumerate()
      .filter(|(ci, _)| self.fixed_circuit(*ci))
      .map(|(ci, &n)| n as u128 * self.committed_width(ci))
      .sum();
    let room =
      cells.checked_sub(fixed).ok_or("fixed tables exceed the cell budget")?;
    let domain_log = 32usize
      .checked_sub(self.parameters.log_blowup)
      .ok_or("invalid commitment blowup")?;
    let domain_rows = u32::try_from(domain_log)
      .ok()
      .and_then(|log| 1usize.checked_shl(log))
      .ok_or("trace domain overflow")?;
    let max_cap = max_rows.unwrap_or(domain_rows).min(domain_rows);

    let mut fixed_cols = [[0usize; 3]; 33];
    let mut fixed_max_height = 0usize;
    let mut fixed_height_mask = 0u64;
    let widths: Vec<[usize; 3]> = self
      .system
      .circuits
      .iter()
      .map(|c| [c.main_width, c.stage_2_width, 3 * c.quotient_degree()])
      .collect();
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

    // Preserve a single-shard layout when every circuit fits unsplit in one
    // shard; otherwise establish a lower bound on total shards so dyadic
    // splitting never forces extra shards.
    let mut unsplit_total = 0u128;
    let mut single_shard_unsplit = true;
    let mut unpadded_cells = 0u128;
    let mut max_base_chunks = 1usize;
    let mut piece_caps = vec![0usize; rows.len()];
    for (ci, &n) in rows.iter().enumerate() {
      if self.fixed_circuit(ci) || n == 0 {
        continue;
      }
      let width = self.committed_width(ci);
      let h_full = padded(n)?;
      if h_full > max_cap {
        single_shard_unsplit = false;
      } else {
        unsplit_total = unsplit_total.saturating_add(h_full as u128 * width);
        if unsplit_total > room {
          single_shard_unsplit = false;
        }
      }
      let fit = usize::try_from((room / width).min(max_cap as u128))
        .unwrap_or(usize::MAX);
      if fit == 0 {
        return Err("one circuit row exceeds the cell budget".into());
      }
      let piece_rows = 1usize << fit.ilog2();
      let chunks = n.div_ceil(piece_rows);
      if chunks > MAX_SHARDS {
        return Err("too many trace shards".into());
      }
      piece_caps[ci] = piece_rows;
      max_base_chunks = max_base_chunks.max(chunks);
      unpadded_cells = unpadded_cells.saturating_add(n as u128 * width);
    }
    let shard_floor = if single_shard_unsplit {
      1
    } else {
      usize::try_from(unpadded_cells.div_ceil(room.max(1)))
        .unwrap_or(MAX_SHARDS)
        .max(max_base_chunks)
        .clamp(2, MAX_SHARDS)
    };

    // Evaluate dyadic cell-saving floors from coarsest (10% of `room`, minimal
    // downstream openings) down to balanced (4% of `room`, recovering leaf
    // shards from large circuits). `layout_score` only accepts a finer split
    // when the shard reduction outweighs its extra openings in `ix_aggr`.
    let mut thresholds = Vec::with_capacity(3);
    if single_shard_unsplit {
      thresholds.push(DYADIC_MIN_SAVED_CELLS.max(room / 10));
    } else {
      for divisor in [10u128, 16, 25] {
        let min_saved = DYADIC_MIN_SAVED_CELLS.max(room / divisor);
        if !thresholds.contains(&min_saved) {
          thresholds.push(min_saved);
        }
      }
    }

    let ctx = PackContext {
      num_circuits: rows.len(),
      widths: &widths,
      room,
      fixed_max_height,
      fixed_height_mask,
      fixed_cols: &fixed_cols,
    };
    let mut chosen: Option<Vec<ShardBin>> = None;
    let mut first_err: Option<String> = None;
    let mut seen_pieces: Vec<Vec<(u128, usize, CircuitSlice)>> = Vec::new();
    let has_wide = rows.iter().enumerate().any(|(ci, &n)| {
      !self.fixed_circuit(ci)
        && n > 0
        && self.committed_width(ci) >= WIDE_CIRCUIT_COLS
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
    for &wide_policy in wide_policies {
      for &min_saved_cells in &thresholds {
        let mut pieces = Vec::new();
        for (ci, &n) in rows.iter().enumerate() {
          if self.fixed_circuit(ci) || n == 0 {
            continue;
          }
          let width = self.committed_width(ci);
          let piece_rows = piece_caps[ci];
          let full_chunks = n / piece_rows;
          let mut first = 0;
          for _ in 0..full_chunks {
            let slice =
              CircuitSlice { first, rows: piece_rows, height: piece_rows };
            pieces.push((piece_rows as u128 * width, ci, slice));
            first += piece_rows;
          }
          let rem = n - first;
          if rem > 0 {
            let max_parts = shard_floor.saturating_sub(full_chunks).max(1);
            let is_wide = width >= WIDE_CIRCUIT_COLS;
            let (circuit_max_parts, circuit_min_saved) = match wide_policy {
              WideSplitPolicy::Protected if is_wide => (
                max_parts,
                min_saved_cells
                  .max(width.saturating_mul(WIDE_DYADIC_MIN_SAVED_ROWS)),
              ),
              WideSplitPolicy::UnsplitTail if is_wide => (1, min_saved_cells),
              WideSplitPolicy::Standard
              | WideSplitPolicy::Protected
              | WideSplitPolicy::UnsplitTail => (max_parts, min_saved_cells),
            };
            for part in dyadic_split_with_min_cells(
              rem,
              width,
              circuit_max_parts,
              circuit_min_saved,
            )? {
              let height = padded(part)?;
              let slice = CircuitSlice { first, rows: part, height };
              pieces.push((height as u128 * width, ci, slice));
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
        let candidates = [
          pack_pieces(&by_height, &ctx, PackMode::HeightGrouped),
          pack_pieces(&by_cost, &ctx, PackMode::HeightGrouped),
          pack_pieces(&by_cost, &ctx, PackMode::Compact),
        ];
        for candidate in candidates {
          match candidate {
            Ok(bins) => {
              if chosen
                .as_ref()
                .is_none_or(|best| layout_score(&bins) < layout_score(best))
              {
                chosen = Some(bins);
              }
            },
            Err(err) => {
              first_err.get_or_insert(err);
            },
          }
        }
      }
    }
    let chosen = chosen.ok_or_else(|| {
      first_err.unwrap_or_else(|| "too many trace shards".into())
    })?;
    let mut shards: Vec<ShardLayout> =
      chosen.into_iter().map(|b| b.layout).collect();
    if shards.is_empty() {
      shards.push(ShardLayout {
        circuits: vec![CircuitSlice::default(); rows.len()],
        fixed_counts: true,
      });
    }
    for shard in &mut shards {
      for (ci, &n) in rows.iter().enumerate() {
        if self.fixed_circuit(ci) {
          shard.circuits[ci] = CircuitSlice { first: 0, rows: n, height: n };
        }
      }
    }
    let layout =
      BatchLayout { version: 1, shards, memory_intervals: intervals.to_vec() };
    self.validate_layout(rows, &layout)?;
    Ok(layout)
  }

  pub fn validate_layout(
    &self,
    rows: &[usize],
    layout: &BatchLayout,
  ) -> Result<(), String> {
    if layout.version != 1
      || rows.len() != self.system.circuits.len()
      || !(1..=MAX_SHARDS).contains(&layout.shards.len())
      || !layout.shards[0].fixed_counts
      || layout.shards.iter().filter(|s| s.fixed_counts).count() != 1
    {
      return Err("invalid batch layout".into());
    }
    let mut coverage = vec![Vec::new(); rows.len()];
    let mut lookup_budget = 1u128;
    let mut shapes = Vec::with_capacity(layout.shards.len());
    for shard in &layout.shards {
      if shard.circuits.len() != rows.len() {
        return Err("wrong layout circuit count".into());
      }
      let mut active = Vec::new();
      let mut degrees = Vec::new();
      for (ci, (&slice, &n)) in shard.circuits.iter().zip(rows).enumerate() {
        let end =
          slice.first.checked_add(slice.rows).ok_or("slice end overflow")?;
        if end > n
          || slice.rows > slice.height
          || (slice.height != 0 && !slice.height.is_power_of_two())
        {
          return Err("invalid circuit slice".into());
        }
        if self.fixed_circuit(ci) {
          if slice != (CircuitSlice { first: 0, rows: n, height: n }) {
            return Err("fixed table slice changed".into());
          }
        } else if slice.rows != 0 {
          coverage[ci].push((slice.first, end));
        }
        active.push(slice.height != 0);
        if slice.height != 0 {
          degrees.push(
            u8::try_from(slice.height.ilog2())
              .map_err(|e| format!("trace height: {e}"))?,
          );
        }
        lookup_budget += slice.height as u128
          * self.system.circuits[ci].num_lookups.max(1) as u128;
      }
      self.check_shape(&active, &degrees)?;
      shapes.push((active, degrees));
    }
    if lookup_budget >= u128::from(Val::ORDER_U64) {
      return Err("batch height/lookup budget exceeds field".into());
    }
    self.unpinned_shards(layout.shards.len())?;
    self.shapes_within_budget(
      shapes.iter().map(|(a, d)| (a.as_slice(), d.as_slice())),
    )?;
    for (ci, ranges) in coverage.iter_mut().enumerate() {
      if self.fixed_circuit(ci) {
        continue;
      }
      ranges.sort_unstable();
      let mut next = 0;
      for &(start, end) in ranges.iter() {
        if start != next {
          return Err("overlapping or missing circuit rows".into());
        }
        next = end;
      }
      if next != rows[ci] {
        return Err("missing circuit rows".into());
      }
    }
    Ok(())
  }

  /// Fill function `function`'s query `query` into its depth circuit's own
  /// row `source`, depth columns included, optionally counting its gap limbs in
  /// `ranges`. Depth columns are computed from the circuit's own columns,
  /// so the row is built here and placed by the caller.
  pub(super) fn fill_depth_source(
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

  /// Count only the gap limbs of function `function`'s query `query` using
  /// its pruned gap-only fill plan.
  fn count_depth_gaps(
    &self,
    record: &Execution<B>,
    function: usize,
    query: usize,
    (scratch, buffer): (&mut Vec<B::Element>, &mut Vec<B::Element>),
    source: &mut Vec<B::Element>,
    ranges: &mut RangeCounts,
  ) -> Result<(), String> {
    let Some(gap_fill) = &self.plan.gap_fills[function] else {
      return Ok(());
    };
    let table = &record.queries.tables[function];
    let chip = self.plan.members[function];
    let field = self.plan.program.field;
    let activation = self.plan.artifact.chips[chip].activation;
    source.clear();
    source.resize(activation + 1, field.zero());
    source[activation] = field.one();
    gap_fill.fill(record, (table, query), scratch, buffer, source)?;
    self.plan.depth.count_gaps(
      chip,
      record,
      table.depth(query),
      source,
      field,
      buffer,
      ranges,
    )
  }

  /// The depth range tables' uses over the whole record: the gap limbs of
  /// every row of a circuit with gap slots. Used by standalone
  /// [`Self::prepare_incremental`], where shards may be populated in any
  /// order. Circuits for which `skip(ci)` holds are left out: the device
  /// counts their rows at upload.
  fn depth_ranges(
    &self,
    record: &Execution<B>,
    skip: impl Fn(usize) -> bool,
  ) -> Result<RangeCounts, String> {
    let gapped: Vec<usize> = (0..self.plan.artifact.functions.len())
      .filter(|&f| {
        let chip = self.plan.members[f];
        !skip(self.placements[chip].circuit) && self.plan.gap_fills[f].is_some()
      })
      .collect();
    // Counts are sums, so rows are counted in chunks across threads rather
    // than one function per thread: the largest gap circuit holds tens of
    // millions of rows and would otherwise bound the pass on its own.
    const CHUNK: usize = 1 << 14;
    let chunks: Vec<(usize, usize)> = gapped
      .iter()
      .flat_map(|&function| {
        let rows = record.queries.tables[function].len();
        (0..rows).step_by(CHUNK).map(move |first| (function, first))
      })
      .collect();
    let count =
      |(mut ranges, mut scratch): (RangeCounts, Scratch<B::Element>),
       &(function, first): &(usize, usize)| {
        let rows = record.queries.tables[function].len();
        let name = &self.plan.artifact.functions[function].name;
        for query in first..rows.min(first + CHUNK) {
          self
            .count_depth_gaps(
              record,
              function,
              query,
              (&mut scratch.scratch, &mut scratch.buffer),
              &mut scratch.source,
              &mut ranges,
            )
            .map_err(|error| format!("{name} query {query}: {error}"))?;
        }
        Ok::<_, String>((ranges, scratch))
      };
    #[cfg(feature = "parallel")]
    let ranges = chunks
      .par_iter()
      .try_fold(|| (RangeCounts::default(), Scratch::default()), count)
      .map(|folded| folded.map(|(ranges, _)| ranges))
      .try_reduce(RangeCounts::default, |a, b| Ok(a.merge(b)))?;
    #[cfg(not(feature = "parallel"))]
    let ranges = chunks
      .iter()
      .try_fold((RangeCounts::default(), Scratch::default()), count)?
      .0;
    Ok(ranges)
  }

  /// The host-only part of preparing `record`: validation, the root check,
  /// member spans, circuit rows and fixed-table counts. When
  /// `defer_depth_ranges` is true (streaming proves where round 0 populates
  /// shards `N-1..=1` before shard 0's fixed tables), host depth gap limbs
  /// are counted during shard population itself instead of running a separate
  /// pre-pass over every gap row.
  fn prepare_host_parts(
    &self,
    record: &Execution<B>,
    root: Option<(&str, &[B::Element])>,
    defer_depth_ranges: bool,
  ) -> Result<HostParts, String> {
    let mut phases = Phases::default();
    self.plan.validate_record(record)?;
    phases.lap("validate");
    if let Some((entry, args)) = root {
      self.plan.root(record, entry, args)?;
    }
    phases.lap("root");
    let mut members = Vec::new();
    for group in &self.members {
      let mut first = 0usize;
      let mut spans = Vec::new();
      for &function in group {
        let end = first
          .checked_add(record.queries.tables[function].len())
          .ok_or("member offset overflow")?;
        spans.push(Member { function, first, end });
        first = end;
      }
      members.push(spans);
    }
    let rows = self.validated_record_rows(record)?;
    phases.lap("rows");
    let generated: Vec<bool> = (0..self.system.circuits.len())
      .map(|ci| self.generated_circuit(record, ci))
      .collect();
    let ranges = if defer_depth_ranges {
      RangeCounts::default()
    } else {
      self.depth_ranges(record, |ci| generated[ci])?
    };
    phases.lap("depth ranges");
    let counts = self.auxiliary_counts(record, &ranges)?;
    phases.lap("auxiliary counts");
    Ok(HostParts {
      plan: self.plan_identity(),
      generated,
      deferred_ranges: defer_depth_ranges,
      counts,
      members,
      rows,
      phases: phases.done,
    })
  }

  /// Completes `host`, prepared from `record` by [`Self::prepare_host_parts`]
  /// on this backend's plan: uploads the device circuits' record and adds
  /// their depth range uses, counted at upload, to the host's counts.
  /// With `layout`, the device record is uploaded one shard image at a time
  /// when the record's references allow it (`gpu::DeviceRecord::
  /// upload_sharded`).
  fn prepare_device_parts<'r>(
    &self,
    record: &'r Execution<B>,
    host: &HostParts,
    #[cfg_attr(not(feature = "cuda"), allow(unused_variables))] layout: Option<
      &BatchLayout,
    >,
  ) -> Result<PreparedRecord<'r, B>, String> {
    if host.plan != self.plan_identity()
      || host.members.len() != self.members.len()
      || host.members.iter().zip(&self.members).any(|(spans, group)| {
        !spans.iter().map(|m| m.function).eq(group.iter().copied())
      })
    {
      return Err("record prepared for another trace plan".into());
    }
    let mut phases = Phases::default();
    #[cfg(feature = "cuda")]
    let device = self
      .device_plans_for(record)
      .map(|plans| {
        match layout {
          Some(layout) => gpu::DeviceRecord::upload_sharded(
            self,
            plans,
            record,
            self.device,
            layout,
          ),
          None => gpu::DeviceRecord::upload(self, plans, record, self.device),
        }
        .map(std::sync::Arc::new)
      })
      .transpose()?;
    phases.lap("upload");
    #[cfg(feature = "cuda")]
    let generated: Vec<bool> = (0..self.system.circuits.len())
      .map(|ci| device.as_ref().is_some_and(|d| d.height(ci).is_some()))
      .collect();
    #[cfg(not(feature = "cuda"))]
    let generated = vec![false; self.system.circuits.len()];
    #[cfg_attr(not(feature = "cuda"), allow(unused_mut))]
    let mut counts = if host.deferred_ranges || generated == host.generated {
      host.counts.clone()
    } else {
      // The device populates other circuits than the host assumed (the
      // device record did not fit, say): count every circuit it leaves.
      let ranges = self.depth_ranges(record, |ci| generated[ci])?;
      phases.lap("host depth ranges again");
      self.auxiliary_counts(record, &ranges)?
    };
    #[cfg(feature = "cuda")]
    if let Some(device) = &device {
      self.add_range_counts(&mut counts, device.ranges())?;
    }
    phases.lap("merge");
    if std::env::var_os("AIUR_POPULATION_REPORT").is_some() {
      let list = |phases: &[(&str, f64)]| {
        phases
          .iter()
          .map(|(name, secs)| format!("{name} {secs:.2}s"))
          .collect::<Vec<_>>()
          .join(", ")
      };
      eprintln!(
        "[aiur] preparation: host {}; device {}",
        list(&host.phases),
        list(&phases.done)
      );
    }
    Ok(PreparedRecord {
      record,
      backend_identity: std::sync::Arc::clone(&self.preparation_identity),
      counts,
      deferred_host_ranges: host.deferred_ranges,
      members: host.members.clone(),
      rows: host.rows.clone(),
      #[cfg(feature = "cuda")]
      device,
    })
  }

  fn plan_identity(&self) -> usize {
    (&*self.plan as *const TracePlan<'_, B>).cast::<()>() as usize
  }

  pub fn prepare_incremental<'r>(
    &self,
    record: &'r Execution<B>,
    root: Option<(&str, &[B::Element])>,
  ) -> Result<PreparedRecord<'r, B>, String> {
    let host = self.prepare_host_parts(record, root, false)?;
    self.prepare_device_parts(record, &host, None)
  }

  /// Per shard of `layout`: the device image bound planning charges and the
  /// image the gather builds when every device circuit is populated from
  /// per-shard images, in bytes, with the gather's seconds, beside the
  /// whole device record's bytes; `null` without device plans. Gathered bytes
  /// never exceed the bound.
  #[cfg(feature = "cuda")]
  pub fn shard_image_report(
    &self,
    record: &Execution<B>,
    layout: &BatchLayout,
  ) -> Result<serde_json::Value, String> {
    let Some(plans) = self.device_plans.as_ref() else {
      return Ok(serde_json::Value::Null);
    };
    let Some((shards, whole)) =
      plans.shard_image_sizes(self, record, layout)?
    else {
      return Ok(serde_json::Value::Null);
    };
    let shards: Vec<_> = shards
      .iter()
      .map(|&(bound, gathered, seconds)| {
        serde_json::json!({"bound_bytes": bound, "gathered_bytes": gathered,
          "gather_seconds": seconds})
      })
      .collect();
    Ok(serde_json::json!({"whole_record_bytes": whole, "shards": shards}))
  }

  /// Takes `record` with the host-only part of its preparation for proving
  /// `entry(args)`, which needs neither the device nor the lane: run it
  /// where the record was executed, and [`Self::prove_prepared`] on the
  /// lane, with a backend over the same trace plan.
  pub fn prepare_host(
    &self,
    mut record: Execution<B>,
    entry: &str,
    args: &[B::Element],
  ) -> Result<HostPrepared<B>, String> {
    let parts = self.prepare_host_parts(&record, Some((entry, args)), true)?;
    let num_functions = self.plan.artifact.functions.len();
    let mut keep_tables = vec![false; num_functions];
    let mut keep_rom_widths = rustc_hash::FxHashSet::default();
    for ci in 0..self.members.len() {
      if !parts.generated[ci] && parts.rows[ci] > 0 {
        for &f in &self.members[ci] {
          self.plan.fills[f].host_lookup_requirements(
            num_functions,
            &mut keep_tables,
            &mut keep_rom_widths,
          );
          self.plan.depth.fills[self.plan.members[f]]
            .host_lookup_tables(&mut keep_tables);
        }
      }
    }
    if record.queries.tables.iter().any(|t| t.refs.is_some())
      && let Some(ref_plan) = self.plan.program.ref_plan()
    {
      for frefs in ref_plan.functions.iter().flatten() {
        for aliases in &frefs.aliases {
          for &alias in aliases {
            if let Some(flag) = keep_tables.get_mut(alias) {
              *flag = true;
            }
          }
        }
      }
    }
    let _freed_queries = record.queries.drop_indexes(&keep_tables);
    let _freed_memory = record
      .memory
      .compact_for_proving(self.plan.program.field, &keep_rom_widths);
    Ok(HostPrepared {
      record,
      entry: entry.to_owned(),
      args: args.to_vec(),
      parts,
      cached_plan: None,
    })
  }

  /// [`Self::prove_incremental_fed`] of a record whose host part
  /// [`Self::prepare_host`] already prepared.
  pub fn prove_prepared(
    &self,
    prepared: &HostPrepared<B>,
    output: &[B::Element],
    layout: &BatchLayout,
    retention: Retention,
    feed: Option<&ShardFeed>,
  ) -> Result<IncrementalRun, String> {
    let preparation = Instant::now();
    self.prove_from_parts(
      &prepared.record,
      &prepared.parts,
      (&prepared.entry, &prepared.args, output),
      layout,
      retention,
      feed,
      preparation,
      true,
    )
  }

  /// [`Self::prove_prepared`] without the trailing inline
  /// [`Self::verify_batch`] check, allowing callers to offload verification
  /// onto a background CPU worker off the GPU proving lane thread.
  pub fn prove_prepared_unverified(
    &self,
    prepared: &HostPrepared<B>,
    output: &[B::Element],
    layout: &BatchLayout,
    retention: Retention,
    feed: Option<&ShardFeed>,
  ) -> Result<IncrementalRun, String> {
    let preparation = Instant::now();
    self.prove_from_parts(
      &prepared.record,
      &prepared.parts,
      (&prepared.entry, &prepared.args, output),
      layout,
      retention,
      feed,
      preparation,
      false,
    )
  }

  pub fn incremental_witness(
    &self,
    prepared: &PreparedRecord<'_, B>,
    shard: &ShardLayout,
  ) -> Result<PreparedWitness<Val>, String> {
    self
      .timed_witness_inner(prepared, shard, 0, None, None)
      .map(|(witness, _)| witness)
  }

  #[allow(clippy::type_complexity)]
  fn timed_witness_inner(
    &self,
    prepared: &PreparedRecord<'_, B>,
    shard: &ShardLayout,
    round: usize,
    deferred: Option<(
      &std::sync::Mutex<RangeCounts>,
      &std::sync::Mutex<Option<Vec<Vec<u64>>>>,
    )>,
    cached_host: Option<Vec<Option<RowMajorMatrix<Val>>>>,
  ) -> Result<(PreparedWitness<Val>, ShardTime), String> {
    let start = Instant::now();
    if !std::sync::Arc::ptr_eq(
      &prepared.backend_identity,
      &self.preparation_identity,
    ) {
      return Err("prepared record belongs to another prover backend".into());
    }
    if shard.circuits.len() != self.system.circuits.len() {
      return Err("wrong shard circuit count".into());
    }
    #[cfg(feature = "cuda")]
    let rows = match &prepared.device {
      Some(device) => {
        let rows = device.shard_rows(prepared.record, shard)?;
        if let Some(rows) = &rows {
          device.prefetch(rows);
        }
        rows
      },
      None => None,
    };
    #[cfg(not(feature = "cuda"))]
    let rows = None::<()>;
    let lookup_ns = AtomicU64::new(0);
    let collect_ranges = round == 0 && deferred.is_some();

    let populate_one =
      |ci: usize,
       slice: CircuitSlice,
       counts: &[Vec<u64>],
       collect: bool,
       cached_mat: Option<RowMajorMatrix<Val>>| {
        let mut time = CircuitTime::default();
        let (trace, ranges) = if let Some(mat) = cached_mat
          && !collect
          && slice.height != 0
          && mat.height() == slice.height
          && mat.width == self.system.circuits[ci].main_width
        {
          (TraceSource::Host(mat), RangeCounts::default())
        } else {
          self.populate_slice(
            prepared,
            shard,
            rows.as_ref(),
            counts,
            ci,
            slice,
            collect,
            &mut time,
          )?
        };
        let (trace, lookup) = if self.gpu_lookup_only {
          let circuit = &self.system.circuits[ci];
          let widths: Vec<_> =
            circuit.graph.lookups.iter().map(|l| l.args.len()).collect();
          let lookup = multi_stark::lookup::LookupValues::shape_only(
            trace.height(),
            &widths,
          );
          (trace, lookup)
        } else {
          let matrix = trace.materialize();
          let active = if self.lookup_plans[ci].zero_row_empty {
            slice.rows.min(matrix.height())
          } else {
            matrix.height()
          };
          let lookup_start = Instant::now();
          let lookup = self.auxiliary_lookups_rows(ci, &matrix, active);
          lookup_ns.fetch_add(
            u64::try_from(lookup_start.elapsed().as_nanos())
              .unwrap_or(u64::MAX),
            Ordering::Relaxed,
          );
          (TraceSource::Host(matrix), lookup)
        };
        Ok::<_, String>((ci, trace, lookup, time, ranges))
      };

    let (traces, lookups, circuits) = if shard.fixed_counts
      && let Some((host_ranges, final_counts)) = deferred
      && collect_ranges
    {
      // Shard 0 runs last in round 0 (after shards `N-1..=1`). Populate all
      // non-fixed circuits first so 100% of host depth gap limbs are counted,
      // finalize the fixed-table counts, then populate the fixed tables.
      let mut non_fixed = Vec::with_capacity(shard.circuits.len());
      let mut fixed = Vec::new();
      for (ci, &slice) in shard.circuits.iter().enumerate() {
        if self.fixed_circuit(ci) {
          fixed.push((ci, slice));
        } else {
          non_fixed.push((ci, slice));
        }
      }
      #[cfg(feature = "parallel")]
      let non_fixed_done = non_fixed
        .par_iter()
        .copied()
        .map(|(ci, slice)| {
          populate_one(ci, slice, &prepared.counts, true, None)
        })
        .collect::<Result<Vec<_>, _>>()?;
      #[cfg(not(feature = "parallel"))]
      let non_fixed_done = non_fixed
        .iter()
        .copied()
        .map(|(ci, slice)| {
          populate_one(ci, slice, &prepared.counts, true, None)
        })
        .collect::<Result<Vec<_>, _>>()?;

      let mut combined = {
        let mut guard = host_ranges.lock().unwrap_or_else(|e| e.into_inner());
        std::mem::take(&mut *guard)
      };
      let mut slots: Vec<Option<(TraceSource<Val>, _, CircuitTime)>> =
        (0..shard.circuits.len()).map(|_| None).collect();
      for (ci, trace, lookup, time, ranges) in non_fixed_done {
        if !ranges.0.is_empty() {
          combined = combined.merge(ranges);
        }
        slots[ci] = Some((trace, lookup, time));
      }
      let mut merged_counts = prepared.counts.clone();
      self.add_range_counts(&mut merged_counts, &combined)?;
      *final_counts.lock().unwrap_or_else(|e| e.into_inner()) =
        Some(merged_counts.clone());

      #[cfg(feature = "parallel")]
      let fixed_done = fixed
        .par_iter()
        .copied()
        .map(|(ci, slice)| populate_one(ci, slice, &merged_counts, false, None))
        .collect::<Result<Vec<_>, _>>()?;
      #[cfg(not(feature = "parallel"))]
      let fixed_done = fixed
        .iter()
        .copied()
        .map(|(ci, slice)| populate_one(ci, slice, &merged_counts, false, None))
        .collect::<Result<Vec<_>, _>>()?;
      for (ci, trace, lookup, time, _) in fixed_done {
        slots[ci] = Some((trace, lookup, time));
      }
      let mut traces = Vec::with_capacity(slots.len());
      let mut lookups = Vec::with_capacity(slots.len());
      let mut circuits = Vec::with_capacity(slots.len());
      for slot in slots {
        let (trace, lookup, time) =
          slot.expect("every circuit slice populated");
        traces.push(trace);
        lookups.push(lookup);
        circuits.push(time);
      }
      (traces, lookups, circuits)
    } else {
      let cached_counts = if shard.fixed_counts
        && let Some((_, final_counts)) = deferred
      {
        final_counts.lock().unwrap_or_else(|e| e.into_inner()).clone()
      } else {
        None
      };
      let counts = cached_counts.as_deref().unwrap_or(&prepared.counts);
      let cached_slots: Vec<Option<RowMajorMatrix<Val>>> = cached_host
        .filter(|v| v.len() == shard.circuits.len())
        .unwrap_or_else(|| (0..shard.circuits.len()).map(|_| None).collect());
      let work: Vec<(usize, CircuitSlice, Option<RowMajorMatrix<Val>>)> = shard
        .circuits
        .iter()
        .copied()
        .zip(cached_slots)
        .enumerate()
        .map(|(ci, (slice, mat))| (ci, slice, mat))
        .collect();
      #[cfg(feature = "parallel")]
      let populated = work
        .into_par_iter()
        .map(|(ci, slice, mat)| {
          populate_one(ci, slice, counts, collect_ranges, mat)
        })
        .collect::<Result<Vec<_>, _>>()?;
      #[cfg(not(feature = "parallel"))]
      let populated = work
        .into_iter()
        .map(|(ci, slice, mat)| {
          populate_one(ci, slice, counts, collect_ranges, mat)
        })
        .collect::<Result<Vec<_>, _>>()?;
      let mut shard_ranges = RangeCounts::default();
      let mut traces = Vec::with_capacity(populated.len());
      let mut lookups = Vec::with_capacity(populated.len());
      let mut circuits = Vec::with_capacity(populated.len());
      for (_, trace, lookup, time, ranges) in populated {
        if collect_ranges && !ranges.0.is_empty() {
          shard_ranges = shard_ranges.merge(ranges);
        }
        traces.push(trace);
        lookups.push(lookup);
        circuits.push(time);
      }
      if collect_ranges
        && !shard_ranges.0.is_empty()
        && let Some((host_ranges, _)) = deferred
      {
        let mut guard = host_ranges.lock().unwrap_or_else(|e| e.into_inner());
        let prev = std::mem::take(&mut *guard);
        *guard = prev.merge(shard_ranges);
      }
      (traces, lookups, circuits)
    };
    let witness = PreparedWitness { traces, lookups };
    let time = ShardTime {
      circuits,
      lookups: Duration::from_nanos(lookup_ns.into_inner()),
      wall: start.elapsed(),
    };
    Ok((witness, time))
  }

  #[allow(clippy::too_many_arguments)]
  fn populate_slice(
    &self,
    prepared: &PreparedRecord<'_, B>,
    shard: &ShardLayout,
    #[cfg(feature = "cuda")] rows: Option<&std::sync::Arc<gpu::ShardRows>>,
    #[cfg(not(feature = "cuda"))] _rows: Option<&()>,
    counts: &[Vec<u64>],
    ci: usize,
    slice: CircuitSlice,
    collect_ranges: bool,
    time: &mut CircuitTime,
  ) -> Result<(TraceSource<Val>, RangeCounts), String> {
    let circuit = &self.system.circuits[ci];
    let width = circuit.main_width;
    let available =
      *prepared.rows.get(ci).ok_or("prepared record circuit count mismatch")?;
    if slice.rows > slice.height
      || slice.first.checked_add(slice.rows).is_none_or(|end| end > available)
      || (slice.height != 0 && !slice.height.is_power_of_two())
    {
      return Err("invalid circuit slice".into());
    }
    #[cfg(feature = "cuda")]
    if slice.height != 0
      && let Some(device) = &prepared.device
      && device.height(ci).is_some()
    {
      return Ok((
        TraceSource::Generated(std::sync::Arc::new(gpu::DeviceTrace::new(
          device.clone(),
          ci,
          slice.first,
          slice.height,
          slice.rows,
          rows.cloned(),
        ))),
        RangeCounts::default(),
      ));
    }
    if self.fixed_circuit(ci) {
      if slice.height != circuit.preprocessed_height
        || slice.first != 0
        || slice.rows != slice.height
      {
        return Err("fixed table slice changed".into());
      }
      if shard.fixed_counts {
        let fill = Instant::now();
        let table = self.tables[ci - self.members.len()].witness(counts);
        time.fill = fill.elapsed();
        return Ok((TraceSource::Host(table), RangeCounts::default()));
      }
    }
    if slice.height == 0 {
      return Ok((
        TraceSource::Host(RowMajorMatrix::new(vec![], width)),
        RangeCounts::default(),
      ));
    }
    let allocation = Instant::now();
    let mut values = Val::zero_vec(
      slice.height.checked_mul(width).ok_or("shard matrix size overflow")?,
    );
    time.allocation = allocation.elapsed();
    let filling = Instant::now();
    let mut ranges = RangeCounts::default();
    if ci < self.members.len() {
      let members =
        prepared.members.get(ci).ok_or("prepared record grouping mismatch")?;
      let lanes = self.circuit_lanes[ci];
      let real = &mut values[..slice.rows * width];
      #[cfg(feature = "parallel")]
      let detailed_timing =
        std::env::var_os("AIUR_POPULATION_REPORT").is_some();
      #[cfg(feature = "parallel")]
      let mut fill_ns = 0u64;
      let mut scratch = Scratch::default();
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
            return Err("slice exceeds prepared member rows".into());
          }
          let span_hi = slice_end.min(member.end);
          let span_rows = span_hi - span_lo;
          covered = span_hi;
          if span_rows == 0 {
            continue;
          }
          let table = &prepared.record.queries.tables[member.function];
          let chip = self.plan.members[member.function];
          let placement = &self.placements[chip];
          let name = &self.plan.artifact.functions[member.function].name;
          let has_depth = !self.plan.depth.fills[chip].is_empty();
          let count_member_gaps =
            collect_ranges && self.plan.gap_fills[member.function].is_some();
          let fill_plan = &self.plan.fills[member.function];
          let query_base = span_lo - member.first;
          let row_offset = span_lo - slice.first;
          let span_cells =
            &mut real[row_offset * width..(row_offset + span_rows) * width];
          let fill_row = |scratch: &mut Scratch<B::Element>,
                          local_idx: usize,
                          row: &mut [Val]| {
            let query = query_base + local_idx;
            let multiplicity = table.count(query);
            if multiplicity >= Val::ORDER_U64 {
              return Err("function count reaches field characteristic".into());
            }
            if !has_depth {
              fill_plan
                .fill_into(
                  prepared.record,
                  (table, query),
                  &mut scratch.scratch,
                  &mut scratch.buffer,
                  |column, value| {
                    row[placement.columns[column]] = B::into_stark(value)
                  },
                )
                .map_err(|error| format!("{name} query {query}: {error}"))?;
            } else {
              let Scratch { scratch, buffer, source, ranges } = scratch;
              self
                .fill_depth_source(
                  prepared.record,
                  member.function,
                  query,
                  (scratch, buffer),
                  source,
                  count_member_gaps.then_some(ranges),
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
            if detailed_timing {
              if count_member_gaps {
                let (span_ranges, span_ns) = span_cells
                  .par_chunks_mut(width * 64)
                  .enumerate()
                  .try_fold(
                    || (Scratch::default(), 0u64),
                    |(mut scratch, mut ns), (batch, cells)| {
                      let start = Instant::now();
                      for (i, row) in cells.chunks_mut(width).enumerate() {
                        fill_row(&mut scratch, batch * 64 + i, row)?;
                      }
                      ns = ns.saturating_add(
                        u64::try_from(start.elapsed().as_nanos())
                          .unwrap_or(u64::MAX),
                      );
                      Ok::<_, String>((scratch, ns))
                    },
                  )
                  .map(|folded| folded.map(|(s, ns)| (s.ranges, ns)))
                  .try_reduce(
                    || (RangeCounts::default(), 0u64),
                    |(a, a_ns), (b, b_ns)| {
                      Ok((a.merge(b), a_ns.saturating_add(b_ns)))
                    },
                  )?;
                ranges = ranges.merge(span_ranges);
                fill_ns = fill_ns.saturating_add(span_ns);
              } else {
                let span_ns = span_cells
                  .par_chunks_mut(width * 64)
                  .enumerate()
                  .try_fold(
                    || (Scratch::default(), 0u64),
                    |(mut scratch, mut ns), (batch, cells)| {
                      let start = Instant::now();
                      for (i, row) in cells.chunks_mut(width).enumerate() {
                        fill_row(&mut scratch, batch * 64 + i, row)?;
                      }
                      ns = ns.saturating_add(
                        u64::try_from(start.elapsed().as_nanos())
                          .unwrap_or(u64::MAX),
                      );
                      Ok::<_, String>((scratch, ns))
                    },
                  )
                  .map(|folded| folded.map(|(_, ns)| ns))
                  .try_reduce(|| 0u64, |a, b| Ok(a.saturating_add(b)))?;
                fill_ns = fill_ns.saturating_add(span_ns);
              }
            } else if count_member_gaps {
              let span_ranges = span_cells
                .par_chunks_mut(width * 64)
                .enumerate()
                .try_fold(Scratch::default, |mut scratch, (batch, cells)| {
                  for (i, row) in cells.chunks_mut(width).enumerate() {
                    fill_row(&mut scratch, batch * 64 + i, row)?;
                  }
                  Ok::<_, String>(scratch)
                })
                .map(|folded| folded.map(|s| s.ranges))
                .try_reduce(RangeCounts::default, |a, b| Ok(a.merge(b)))?;
              ranges = ranges.merge(span_ranges);
            } else {
              span_cells
                .par_chunks_mut(width * 64)
                .enumerate()
                .try_for_each_init(
                  Scratch::default,
                  |scratch, (batch, cells)| {
                    for (i, row) in cells.chunks_mut(width).enumerate() {
                      fill_row(scratch, batch * 64 + i, row)?;
                    }
                    Ok::<_, String>(())
                  },
                )?;
            }
          } else {
            let start = detailed_timing.then(Instant::now);
            for (i, row) in span_cells.chunks_mut(width).enumerate() {
              fill_row(&mut scratch, i, row)?;
            }
            if let Some(start) = start {
              fill_ns = fill_ns.saturating_add(
                u64::try_from(start.elapsed().as_nanos()).unwrap_or(u64::MAX),
              );
            }
          }
          #[cfg(not(feature = "parallel"))]
          for (i, row) in span_cells.chunks_mut(width).enumerate() {
            fill_row(&mut scratch, i, row)?;
          }
        }
        if covered != slice_end {
          return Err("slice exceeds prepared member rows".into());
        }
      } else {
        let mut expected = 0usize;
        for member in members {
          if member.first != expected || member.end < member.first {
            return Err("slice exceeds prepared member rows".into());
          }
          expected = member.end;
        }
        let total_logical = expected;
        let logical_lo = slice
          .first
          .checked_mul(lanes)
          .ok_or("slice logical offset overflow")?;
        let logical_hi = slice
          .first
          .checked_add(slice.rows)
          .and_then(|end| end.checked_mul(lanes))
          .ok_or("slice logical offset overflow")?
          .min(total_logical);
        if slice.rows > 0 && logical_lo >= total_logical {
          return Err("slice exceeds prepared member rows".into());
        }
        let fill_phys_row = |scratch: &mut Scratch<B::Element>,
                             phys_local: usize,
                             row: &mut [Val]| {
          let row_logical_lo = (slice.first + phys_local) * lanes;
          let row_logical_hi = (row_logical_lo + lanes).min(logical_hi);
          for lane in 0..(row_logical_hi - row_logical_lo) {
            let logical = row_logical_lo + lane;
            let member =
              &members[members.partition_point(|m| m.end <= logical)];
            let query = logical - member.first;
            let table = &prepared.record.queries.tables[member.function];
            let multiplicity = table.count(query);
            if multiplicity >= Val::ORDER_U64 {
              return Err("function count reaches field characteristic".into());
            }
            let chip = self.plan.members[member.function];
            let placement = &self.placements[chip];
            let lane_width = self.plan.artifact.chips[chip].width;
            let lane_offset = lane * lane_width;
            let name = &self.plan.artifact.functions[member.function].name;
            let has_depth = !self.plan.depth.fills[chip].is_empty();
            let count_member_gaps =
              collect_ranges && self.plan.gap_fills[member.function].is_some();
            if !has_depth {
              self.plan.fills[member.function]
                .fill_into(
                  prepared.record,
                  (table, query),
                  &mut scratch.scratch,
                  &mut scratch.buffer,
                  |column, value| {
                    row[lane_offset + placement.columns[column]] =
                      B::into_stark(value)
                  },
                )
                .map_err(|error| format!("{name} query {query}: {error}"))?;
            } else {
              let Scratch { scratch, buffer, source, ranges } = scratch;
              self
                .fill_depth_source(
                  prepared.record,
                  member.function,
                  query,
                  (scratch, buffer),
                  source,
                  count_member_gaps.then_some(ranges),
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
          let any_member_gaps = collect_ranges
            && members
              .iter()
              .any(|m| self.plan.gap_fills[m.function].is_some());
          if detailed_timing {
            if any_member_gaps {
              let (span_ranges, span_ns) = real
                .par_chunks_mut(width * 64)
                .enumerate()
                .try_fold(
                  || (Scratch::default(), 0u64),
                  |(mut scratch, mut ns), (batch, cells)| {
                    let start = Instant::now();
                    for (i, row) in cells.chunks_mut(width).enumerate() {
                      fill_phys_row(&mut scratch, batch * 64 + i, row)?;
                    }
                    ns = ns.saturating_add(
                      u64::try_from(start.elapsed().as_nanos())
                        .unwrap_or(u64::MAX),
                    );
                    Ok::<_, String>((scratch, ns))
                  },
                )
                .map(|folded| folded.map(|(s, ns)| (s.ranges, ns)))
                .try_reduce(
                  || (RangeCounts::default(), 0u64),
                  |(a, a_ns), (b, b_ns)| {
                    Ok((a.merge(b), a_ns.saturating_add(b_ns)))
                  },
                )?;
              ranges = ranges.merge(span_ranges);
              fill_ns = fill_ns.saturating_add(span_ns);
            } else {
              let span_ns = real
                .par_chunks_mut(width * 64)
                .enumerate()
                .try_fold(
                  || (Scratch::default(), 0u64),
                  |(mut scratch, mut ns), (batch, cells)| {
                    let start = Instant::now();
                    for (i, row) in cells.chunks_mut(width).enumerate() {
                      fill_phys_row(&mut scratch, batch * 64 + i, row)?;
                    }
                    ns = ns.saturating_add(
                      u64::try_from(start.elapsed().as_nanos())
                        .unwrap_or(u64::MAX),
                    );
                    Ok::<_, String>((scratch, ns))
                  },
                )
                .map(|folded| folded.map(|(_, ns)| ns))
                .try_reduce(|| 0u64, |a, b| Ok(a.saturating_add(b)))?;
              fill_ns = fill_ns.saturating_add(span_ns);
            }
          } else if any_member_gaps {
            let span_ranges = real
              .par_chunks_mut(width * 64)
              .enumerate()
              .try_fold(Scratch::default, |mut scratch, (batch, cells)| {
                for (i, row) in cells.chunks_mut(width).enumerate() {
                  fill_phys_row(&mut scratch, batch * 64 + i, row)?;
                }
                Ok::<_, String>(scratch)
              })
              .map(|folded| folded.map(|s| s.ranges))
              .try_reduce(RangeCounts::default, |a, b| Ok(a.merge(b)))?;
            ranges = ranges.merge(span_ranges);
          } else {
            real.par_chunks_mut(width * 64).enumerate().try_for_each_init(
              Scratch::default,
              |scratch, (batch, cells)| {
                for (i, row) in cells.chunks_mut(width).enumerate() {
                  fill_phys_row(scratch, batch * 64 + i, row)?;
                }
                Ok::<_, String>(())
              },
            )?;
          }
        } else {
          let start = detailed_timing.then(Instant::now);
          for (i, row) in real.chunks_mut(width).enumerate() {
            fill_phys_row(&mut scratch, i, row)?;
          }
          if let Some(start) = start {
            fill_ns = fill_ns.saturating_add(
              u64::try_from(start.elapsed().as_nanos()).unwrap_or(u64::MAX),
            );
          }
        }
        #[cfg(not(feature = "parallel"))]
        for (i, row) in real.chunks_mut(width).enumerate() {
          fill_phys_row(&mut scratch, i, row)?;
        }
      }
      if collect_ranges && !scratch.ranges.0.is_empty() {
        ranges = ranges.merge(scratch.ranges);
      }
      #[cfg(feature = "parallel")]
      if detailed_timing {
        time.fill = Duration::from_nanos(fill_ns);
        return Ok((
          TraceSource::Host(RowMajorMatrix::new(values, width)),
          ranges,
        ));
      }
    } else if !self.fixed_circuit(ci) {
      let rom_index = ci - self.members.len() - self.tables.len();
      self.rom.populate_rows(
        prepared.record,
        rom_index,
        slice.first,
        slice.rows,
        &mut values,
      );
    }
    time.fill = filling.elapsed();
    Ok((TraceSource::Host(RowMajorMatrix::new(values, width)), ranges))
  }

  pub fn prove_incremental(
    &self,
    record: &Execution<B>,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    layout: &BatchLayout,
    retention: Retention,
  ) -> Result<BatchProof, String> {
    self
      .prove_incremental_timed(
        record, entry, args, output, layout, retention, false,
      )
      .map(|run| run.proof)
  }

  /// Prove with `layout`, building each shard's witness one shard ahead of
  /// the prover, on a feed as wide as the current pool, when `pipeline`
  /// holds. The schedule changes no proof byte.
  #[allow(clippy::too_many_arguments)]
  pub fn prove_incremental_timed(
    &self,
    record: &Execution<B>,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    layout: &BatchLayout,
    retention: Retention,
    pipeline: bool,
  ) -> Result<IncrementalRun, String> {
    let feed = pipeline.then(ShardFeed::matching_current).transpose()?;
    self.prove_incremental_fed(
      record,
      entry,
      args,
      output,
      layout,
      retention,
      feed.as_ref(),
    )
  }

  /// Prove with `layout`, building each shard's witness one shard ahead of
  /// the prover on `feed`, or serially without one. The schedule changes no
  /// proof byte.
  #[allow(clippy::too_many_arguments)]
  pub fn prove_incremental_fed(
    &self,
    record: &Execution<B>,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    layout: &BatchLayout,
    retention: Retention,
    feed: Option<&ShardFeed>,
  ) -> Result<IncrementalRun, String> {
    let preparation = Instant::now();
    let host = self.prepare_host_parts(record, Some((entry, args)), true)?;
    self.prove_from_parts(
      record,
      &host,
      (entry, args, output),
      layout,
      retention,
      feed,
      preparation,
      true,
    )
  }

  /// Plans bounded multi-shard stage-1 retention and per-shard dynamic VRAM
  /// profiles for `layout` so small/tail shards (or whole small multi-shard
  /// proofs) stay resident across the challenge barrier without exceeding VRAM
  /// headroom. Returns `(retained_mask, round2_order, shard_vram)`.
  ///
  /// Setting `AIUR_STAGE1_RETAIN_VRAM_BYTES=0` disables extra full-Stage1
  /// retention (only shard zero is retained as full `Stage1`).
  pub(super) fn plan_stage1_retention(
    &self,
    record: &Execution<B>,
    layout: &BatchLayout,
    retention: Retention,
    pinned_device_record_bytes: u64,
  ) -> Result<(Vec<bool>, Vec<usize>, Vec<batch::ShardVramProfile>), String> {
    let shards = layout.shards.len();
    let base = self.resolve_retained_flags(shards, retention, None)?;
    let terms = self.layout_terms(layout);
    let generated: Vec<bool> = (0..self.system.circuits.len())
      .map(|ci| self.generated_circuit(record, ci))
      .collect();
    #[cfg(feature = "cuda")]
    let shard_record_bytes = match self.device_plans_for(record) {
      Some(p) if record.host_population.sharded() => {
        let prefetch = record.host_population.sharded_mode()
          != crate::execute::ShardedMode::SingleImage;
        Some(p.shard_record_bytes_for(self, record, layout, prefetch)?)
      },
      Some(p) => Some(vec![p.record_bytes(self, record)?; shards]),
      None => None,
    };
    #[cfg(not(feature = "cuda"))]
    let shard_record_bytes: Option<Vec<u64>> = {
      let _ = record;
      None
    };
    let sharded_record = record.host_population.sharded();
    // When `sharded_record == false`, the whole `DeviceRecord` stays resident
    // across Round 1 and must be deducted from the total VRAM budget used by
    // `select_retained_shards_with_r1` so Stage-1 retention never over-commits
    // VRAM on top of a pinned `DeviceRecord`.
    let pinned_rec: u128 = if sharded_record {
      0
    } else {
      let modelled = shard_record_bytes
        .as_ref()
        .and_then(|v| v.first().copied())
        .unwrap_or(0);
      u128::from(pinned_device_record_bytes.max(modelled))
    };
    let blowup = 1u128 << self.parameters.log_blowup;
    let shard_vram: Vec<batch::ShardVramProfile> = terms
      .shards
      .iter()
      .enumerate()
      .map(|(s, shard)| {
        let rec = shard_record_bytes
          .as_ref()
          .and_then(|v| v.get(s).copied())
          .unwrap_or(0);
        // Non-sharded `DeviceRecord` allocations are already resident before
        // Round 1 queries `idle_free` (and deducted via `pinned_rec` from
        // `stage1_retention_vram_limit`), while sharded records are uploaded
        // per shard and released before quotient/FRI proving.
        let dynamic_rec = if sharded_record { u128::from(rec) } else { 0 };
        let main_cells: u128 = shard.main.iter().map(|&(_, c)| c).sum();
        let lookup_main_cells: u128 = shard
          .main
          .iter()
          .filter(|&&(ci, _)| self.system.circuits[ci].num_lookups > 0)
          .map(|&(_, c)| c)
          .sum();
        let host_1x_bytes: u128 = shard
          .main
          .iter()
          .filter(|&&(ci, _)| !generated[ci])
          .map(|&(_, c)| c * 8)
          .sum();
        let full_1x_bytes = main_cells * 8;
        let tallest_lde = shard.tallest as u128 * blowup;
        let s1_resident_bytes =
          main_cells * 8 * blowup + lookup_main_cells * 8 + tallest_lde * 64;
        let s1_commit_bytes = main_cells * 8 * (blowup + 1)
          + tallest_lde * 96
          + dynamic_rec
          + (2u128 << 30);
        let stage2_peak = shard.population * 8 * blowup
          + lookup_main_cells * 8
          + tallest_lde * 160;
        let quotient_fri_peak =
          shard.committed * 8 * blowup + tallest_lde * 440 + (2u128 << 30);
        let prove_total = stage2_peak.max(quotient_fri_peak);
        let prove_extra_bytes = prove_total.saturating_sub(s1_resident_bytes);
        batch::ShardVramProfile {
          s1_resident_bytes,
          s1_commit_bytes,
          prove_extra_bytes,
          host_1x_bytes,
          full_1x_bytes,
          pin_record_bytes: u128::from(rec),
        }
      })
      .collect();
    if shards <= 1 || !self.requires_regeneration(shards) {
      let order: Vec<usize> = (0..shards).collect();
      return Ok((base, order, shard_vram));
    }
    let env_budget = match std::env::var("AIUR_STAGE1_RETAIN_VRAM_BYTES") {
      Ok(value) => {
        let bytes = value.parse::<u64>().map_err(|error| {
          format!("AIUR_STAGE1_RETAIN_VRAM_BYTES must be a non-negative integer: {error}")
        })?;
        Some(bytes)
      },
      Err(std::env::VarError::NotPresent) => None,
      Err(error) => {
        return Err(format!("AIUR_STAGE1_RETAIN_VRAM_BYTES: {error}"));
      },
    };
    let fixed_vram: u128 = self
      .system
      .circuits
      .iter()
      .map(|c| {
        c.preprocessed_height as u128
          * (8 * (1 + blowup) * c.preprocessed_width as u128 + 64 * blowup)
      })
      .sum();
    #[cfg(feature = "cuda")]
    let device_budget = gpu::memory_budget(self.device)?;
    #[cfg(feature = "cuda")]
    let pin_limits = self
      .system
      .config
      .stage_1_pinning()
      .then(|| stage1_pinning_vram_limits(device_budget, fixed_vram));
    #[cfg(not(feature = "cuda"))]
    let pin_limits: Option<(u128, u128)> = None;
    let vram_limit = match env_budget {
      Some(bytes) => u128::from(bytes),
      None => {
        #[cfg(feature = "cuda")]
        {
          // Keep full 4× Stage-1 co-residency strictly conservative (74% of
          // device budget minus fixed tables and any pinned whole-record
          // `DeviceRecord`) so extra retained full shards never over-commit
          // VRAM on top of a pinned record or inflate peak VRAM on 2.0B proofs.
          stage1_retention_vram_limit(device_budget, fixed_vram, pinned_rec)
        }
        #[cfg(not(feature = "cuda"))]
        {
          let _ = (fixed_vram, pinned_rec);
          return Ok((base, vec![0], shard_vram));
        }
      },
    };
    let s1_vram: Vec<u128> =
      shard_vram.iter().map(|v| v.s1_resident_bytes).collect();
    let s1_commit: Vec<u128> =
      shard_vram.iter().map(|v| v.s1_commit_bytes).collect();
    let extra_peak: Vec<u128> =
      shard_vram.iter().map(|v| v.prove_extra_bytes).collect();
    let pin_record: Vec<u128> =
      shard_vram.iter().map(|v| v.pin_record_bytes).collect();
    let (mask, order) = select_retained_shards_with_pinning(
      &s1_vram,
      &s1_commit,
      &extra_peak,
      &pin_record,
      vram_limit,
      pin_limits,
    );
    Ok((mask, order, shard_vram))
  }

  #[allow(clippy::too_many_arguments)]
  fn prove_from_parts(
    &self,
    record: &Execution<B>,
    host: &HostParts,
    (entry, args, output): (&str, &[B::Element], &[B::Element]),
    layout: &BatchLayout,
    retention: Retention,
    feed: Option<&ShardFeed>,
    preparation: Instant,
    verify: bool,
  ) -> Result<IncrementalRun, String> {
    self.validate_layout(&host.rows, layout)?;
    if layout.memory_intervals != self.record_shape(record)?.memory_intervals {
      return Err("layout memory intervals differ from record".into());
    }
    let prepared = self.prepare_device_parts(
      record,
      host,
      record.host_population.sharded().then_some(layout),
    )?;
    // SAFETY: the guard is a local of this call, dropped before `record`'s
    // borrow ends.
    #[cfg(feature = "cuda")]
    let _attached = prepared
      .device
      .as_deref()
      .map(|device| unsafe { device.attach(record) })
      .transpose()?;
    let preparation_seconds = preparation.elapsed().as_secs_f64();
    let times = std::sync::Mutex::new(Vec::new());
    let host_ranges = std::sync::Mutex::new(RangeCounts::default());
    let final_counts = std::sync::Mutex::new(None);
    #[cfg(feature = "cuda")]
    let pinned_device_record_bytes =
      prepared.device.as_ref().map_or(0, |device| device.vram_bytes());
    #[cfg(not(feature = "cuda"))]
    let pinned_device_record_bytes = 0u64;
    let (retained_mask, round2_order, shard_vram) = self
      .plan_stage1_retention(
        record,
        layout,
        retention,
        pinned_device_record_bytes,
      )?;
    let host_cache_bytes =
      batch::configured_host_trace_cache_bytes(self.host_workspace_bytes)?;
    let host_cache =
      batch::HostTraceCache::new(layout.shards.len(), host_cache_bytes);
    // A pipelined supply of one shard overlaps the proving of the previous
    // one, and its witness prefetches its device image: reserve that image
    // before the previous witness is handed over.
    #[cfg(feature = "cuda")]
    let order = Self::supply_order_with_retained(
      layout.shards.len(),
      &retained_mask,
      self.system.config.stage_1_pinning(),
    );
    #[cfg(feature = "cuda")]
    let pipelined = Self::pipelines(&order, feed);
    let proving = Instant::now();
    let schedule = batch::StreamSchedule {
      retained: Some(&retained_mask),
      round2_order: Some(&round2_order),
      verify,
      allow_1x_retention: true,
      shard_vram: Some(&shard_vram),
      host_cache: (host_cache_bytes > 0).then_some(&host_cache),
    };
    let streamed = self.prove_streamed_scheduled_with(
      entry,
      args,
      output,
      StreamPlan {
        shards: layout.shards.len(),
        memory_intervals: layout.memory_intervals.clone(),
        retention,
      },
      schedule,
      feed,
      |round, shard| {
        let deferred = prepared
          .deferred_host_ranges
          .then_some((&host_ranges, &final_counts));
        let prove_round =
          if self.system.config.stage_1_pinning() { 2 } else { 1 };
        let cached_host =
          (round == prove_round).then(|| host_cache.take(shard)).flatten();
        let (witness, time) = self.timed_witness_inner(
          &prepared,
          &layout.shards[shard],
          round,
          deferred,
          cached_host,
        )?;
        #[cfg(feature = "cuda")]
        if pipelined
          && let Some(device) = &prepared.device
          && let Some(at) = order.iter().position(|&s| s == (round, shard))
          && let Some(&(_, next)) = order.get(at + 1)
        {
          device.reserve_next(next);
        }
        times
          .lock()
          .unwrap_or_else(|e| e.into_inner())
          .push((round, shard, time));
        Ok(witness)
      },
    )?;
    let wall = proving.elapsed();
    let times = times.into_inner().unwrap_or_else(|e| e.into_inner());
    let mut population = self.population_report(layout, &times);
    population.pipelined = streamed.pipelined;
    population.preparation_seconds = preparation_seconds;
    population.stall_seconds = streamed.stall.as_secs_f64();
    Ok(IncrementalRun {
      proof: streamed.proof,
      trace_seconds: preparation_seconds + population.population_seconds,
      proving_seconds: wall.saturating_sub(streamed.stall).as_secs_f64(),
      verify_seconds: streamed.phases.verify_seconds,
      phases: streamed.phases,
      population,
    })
  }

  fn population_report(
    &self,
    layout: &BatchLayout,
    times: &[(usize, usize, ShardTime)],
  ) -> PopulationReport {
    let seconds = |d: Duration| d.as_secs_f64();
    let totals =
      |round: usize, shard: Option<usize>, t: &ShardTime| PopulationTotals {
        round,
        shard,
        wall_seconds: seconds(t.wall),
        allocation_seconds: t
          .circuits
          .iter()
          .map(|c| seconds(c.allocation))
          .sum(),
        fill_seconds: t.circuits.iter().map(|c| seconds(c.fill)).sum(),
        lookup_seconds: seconds(t.lookups),
      };
    let mut report = PopulationReport::default();
    let mut circuits: Vec<CircuitPopulation> = self
      .names
      .iter()
      .enumerate()
      .map(|(ci, name)| {
        let slices = layout.shards.iter().map(|s| s.circuits[ci]);
        CircuitPopulation {
          circuit: name.clone(),
          round_seconds: vec![0.0; 2],
          shards: slices.clone().filter(|s| s.height != 0).count(),
          real_rows: slices.clone().map(|s| s.rows as u64).sum(),
          padded_cells: slices
            .map(|s| (s.height * self.system.circuits[ci].main_width) as u64)
            .sum(),
          ..Default::default()
        }
      })
      .collect();
    for &(round, shard, ref time) in times {
      let shard_totals = totals(round, Some(shard), time);
      report.population_seconds += shard_totals.wall_seconds;
      if report.rounds.len() <= round {
        report.rounds.resize_with(round + 1, Default::default);
      }
      let sum = &mut report.rounds[round];
      sum.round = round;
      sum.wall_seconds += shard_totals.wall_seconds;
      sum.allocation_seconds += shard_totals.allocation_seconds;
      sum.fill_seconds += shard_totals.fill_seconds;
      sum.lookup_seconds += shard_totals.lookup_seconds;
      report.shards.push(shard_totals);
      for (circuit, t) in circuits.iter_mut().zip(&time.circuits) {
        circuit.allocation_seconds += seconds(t.allocation);
        circuit.fill_seconds += seconds(t.fill);
        circuit.round_seconds[round.min(1)] += seconds(t.allocation + t.fill);
      }
    }
    for circuit in &mut circuits {
      circuit.seconds = circuit.allocation_seconds + circuit.fill_seconds;
    }
    circuits.sort_by(|a, b| b.seconds.total_cmp(&a.seconds));
    circuits.truncate(TOP_CIRCUITS);
    report.top_circuits = circuits;
    report
  }

  pub fn plan_incremental(
    &self,
    record: &Execution<B>,
    options: &planning::Options,
    resident: u64,
  ) -> Result<planning::BatchPlan, String> {
    options.validate()?;
    if let Some(layout) = options.forced_layout()? {
      return self.plan_forced(record, layout, options, resident);
    }
    if let Some(logs) = &options.fixed_log_heights {
      let layout = self.fixed_layout(record, logs)?;
      return self.plan_forced(record, layout, options, resident);
    }
    if options.packing == Some(false) {
      return self.plan_uniform_incremental(record, options, resident);
    }
    let rows = self.record_rows(record)?;
    let intervals = self.record_shape(record)?.memory_intervals;
    let budget = ram_budget(options);
    let device_cells = options.device_cells()?;
    if let Some(rejected) =
      self.incremental_floor(record, &rows, options, budget, resident)?
    {
      return Ok(rejected);
    }
    let whole_cells = rows
      .iter()
      .enumerate()
      .map(|(ci, &n)| Ok(padded(n)? as u128 * self.committed_width(ci)))
      .collect::<Result<Vec<_>, String>>()?
      .into_iter()
      .sum::<u128>()
      .max(1);
    let mut limit =
      u128::from(device_cells.unwrap_or(u64::MAX)).min(whole_cells);
    let mut height_limit = options.height_limit()?;
    let mut previous = None;
    let mut candidates = Vec::new();
    loop {
      let layout =
        match self.packed_layout(&rows, &intervals, limit, height_limit) {
          Ok(layout) => layout,
          Err(error) => return previous.ok_or(error),
        };
      let mut batch = self.plan_layout(
        record,
        &layout,
        budget,
        resident,
        options.retention,
        options.pipeline,
      )?;
      batch.device_cells = device_cells;
      batch.device_budget_bytes = self.device_budget(options)?;
      batch.fits &=
        batch.device_budget_bytes.is_none_or(|n| batch.device_peak_bytes <= n);
      candidates.push(planning::PlanCandidate::from(&batch));
      batch.candidates = candidates.clone();
      batch.layout = Some(layout);
      if batch.fits
        || limit <= 1
        || batch.device_budget_bytes.is_some_and(|n| {
          self.device_peak(0, 0, batch.device_record_bytes, 0) > u128::from(n)
        })
      {
        return Ok(batch);
      }
      let next_limit = if batch
        .device_budget_bytes
        .is_some_and(|n| {
          batch.device_peak_bytes > n
            && u128::from(batch.device_peak_bytes) * 4 <= u128::from(n) * 5
        })
      {
        (limit * 7 / 8).min(limit.saturating_sub(1)).max(1)
      } else {
        (limit * 3 / 4).min(limit.saturating_sub(1)).max(1)
      };
      let can_halve_height = batch.max_rows > 1
        && batch.device_budget_bytes.is_some_and(|n| {
          batch.device_peak_bytes > n
            && self.device_peak(
              u128::from(batch.shard_cells),
              u128::from(batch.shard_cells),
              batch.device_record_bytes,
              0,
            ) <= u128::from(n)
        });
      // Only halve `height_limit` when doing so does not explode shard count
      // relative to trimming `limit` (e.g. a single 2^29-row outlier circuit
      // would quadruple shards if `max_rows` halved from 2^23 -> 2^21, whereas
      // a 2^21-tall normal shard can drop opening overhead without extra shards).
      let prefer_height_halve = can_halve_height && {
        let half_shards = self
          .packed_layout(&rows, &intervals, limit, Some(batch.max_rows / 2))
          .map(|l| l.shards.len())
          .unwrap_or(usize::MAX);
        let trim_shards = self
          .packed_layout(&rows, &intervals, next_limit, height_limit)
          .map(|l| l.shards.len())
          .unwrap_or(usize::MAX);
        half_shards <= trim_shards
      };
      if prefer_height_halve {
        height_limit = Some(batch.max_rows / 2);
      } else {
        limit = next_limit;
      }
      previous = Some(batch);
    }
  }

  /// Charge a caller's layout instead of searching for one.
  pub(super) fn plan_forced(
    &self,
    record: &Execution<B>,
    layout: BatchLayout,
    options: &planning::Options,
    resident: u64,
  ) -> Result<planning::BatchPlan, String> {
    let rows = self.record_rows(record)?;
    self.validate_layout(&rows, &layout)?;
    if layout.memory_intervals != self.record_shape(record)?.memory_intervals {
      return Err("layout memory intervals differ from record".into());
    }
    let mut batch = self.plan_layout(
      record,
      &layout,
      ram_budget(options),
      resident,
      options.retention,
      options.pipeline,
    )?;
    self.bound_forced(&mut batch, options)?;
    batch.candidates = vec![planning::PlanCandidate::from(&batch)];
    batch.layout = Some(layout);
    batch.forced_layout = true;
    Ok(batch)
  }

  /// Applies `options`' device bounds to a plan of a forced layout.
  fn bound_forced(
    &self,
    batch: &mut planning::BatchPlan,
    options: &planning::Options,
  ) -> Result<(), String> {
    batch.device_cells = options.device_cells()?;
    batch.device_budget_bytes = self.device_budget(options)?;
    batch.fits &= batch.device_cells.is_none_or(|n| batch.shard_cells <= n)
      && batch.device_budget_bytes.is_none_or(|n| batch.device_peak_bytes <= n);
    Ok(())
  }

  /// [`Self::plan_forced`] of a validated layout with `terms`, when the
  /// device populates the `generated` circuits from a record of `bytes`
  /// (or per-shard `shard_bytes` for a per-shard record; see
  /// [`Self::plan_terms`]), without reading the record.
  #[cfg_attr(not(feature = "cuda"), allow(dead_code))]
  #[allow(clippy::too_many_arguments)]
  pub(super) fn plan_forced_terms(
    &self,
    terms: &LayoutTerms,
    generated: &[bool],
    bytes: u64,
    shard_bytes: Option<&[u64]>,
    options: &planning::Options,
    resident: u64,
  ) -> Result<planning::BatchPlan, String> {
    let mut batch = self.plan_terms(
      terms,
      generated,
      bytes,
      shard_bytes,
      ram_budget(options),
      resident,
      options.retention,
      options.pipeline,
    );
    self.bound_forced(&mut batch, options)?;
    Ok(batch)
  }

  fn plan_uniform_incremental(
    &self,
    record: &Execution<B>,
    options: &planning::Options,
    resident: u64,
  ) -> Result<planning::BatchPlan, String> {
    let rows = self.record_rows(record)?;
    let tallest = rows
      .iter()
      .enumerate()
      .filter(|(ci, _)| !self.fixed_circuit(*ci))
      .map(|(_, &n)| padded(n))
      .collect::<Result<Vec<_>, _>>()?
      .into_iter()
      .max()
      .unwrap_or(1)
      .max(1);
    let budget = ram_budget(options);
    let cell_budget = options.device_cells()?;
    if let Some(rejected) =
      self.incremental_floor(record, &rows, options, budget, resident)?
    {
      return Ok(rejected);
    }
    let device_budget = self.device_budget(options)?;
    let mut cap = options.max_rows.unwrap_or(tallest).min(tallest);
    let mut candidates = Vec::new();
    let mut previous = None;
    loop {
      let layout = match self.uniform_layout(record, cap) {
        Ok(layout) => layout,
        Err(error) => return previous.ok_or(error),
      };
      let mut plan = self.plan_layout(
        record,
        &layout,
        budget,
        resident,
        options.retention,
        options.pipeline,
      )?;
      plan.max_rows = cap;
      plan.device_cells = cell_budget;
      plan.device_budget_bytes = device_budget;
      plan.fits &= cell_budget.is_none_or(|n| plan.shard_cells <= n)
        && device_budget.is_none_or(|n| plan.device_peak_bytes <= n);
      candidates.push(planning::PlanCandidate::from(&plan));
      plan.candidates = candidates.clone();
      plan.layout = Some(layout);
      if plan.fits
        || cap == 1
        || device_budget.is_some_and(|n| {
          self.device_peak(0, 0, plan.device_record_bytes, 0) > u128::from(n)
        })
      {
        return Ok(plan);
      }
      previous = Some(plan);
      cap /= 2;
    }
  }

  fn incremental_floor(
    &self,
    record: &Execution<B>,
    rows: &[usize],
    options: &planning::Options,
    budget: u64,
    resident: u64,
  ) -> Result<Option<planning::BatchPlan>, String> {
    // Every shard needs the fixed tables, setup and prepared-record metadata.
    // This lower bound avoids constructing a large packing that cannot fit.
    let circuits = rows
      .iter()
      .enumerate()
      .map(|(ci, &n)| {
        if self.fixed_circuit(ci) {
          CircuitSlice { first: 0, rows: n, height: n }
        } else {
          CircuitSlice::default()
        }
      })
      .collect();
    let floor = BatchLayout {
      version: 1,
      shards: vec![ShardLayout { circuits, fixed_counts: true }],
      memory_intervals: vec![],
    };
    let mut batch = self.plan_layout(
      record,
      &floor,
      budget,
      resident,
      planning::RetentionPolicy::Regenerate,
      Some(false),
    )?;
    let largest_row = rows
      .iter()
      .enumerate()
      .filter(|(ci, n)| !self.fixed_circuit(*ci) && **n != 0)
      .map(|(ci, _)| self.committed_width(ci))
      .max()
      .unwrap_or(0);
    let minimum_cells = u128::from(batch.shard_cells) + largest_row;
    batch.device_cells = options.device_cells()?;
    batch.device_budget_bytes = self.device_budget(options)?;
    batch.fits &= batch
      .device_cells
      .is_none_or(|n| minimum_cells <= u128::from(n))
      && batch.device_budget_bytes.is_none_or(|n| batch.device_peak_bytes <= n);
    if batch.fits {
      return Ok(None);
    }
    batch.shard_cells = u64::try_from(minimum_cells).unwrap_or(u64::MAX);
    batch.candidates.push(planning::PlanCandidate::from(&batch));
    Ok(Some(batch))
  }

  #[cfg_attr(not(feature = "cuda"), allow(clippy::unnecessary_wraps))]
  fn plan_layout(
    &self,
    record: &Execution<B>,
    layout: &BatchLayout,
    budget: u64,
    resident: u64,
    policy: planning::RetentionPolicy,
    pipeline: Option<bool>,
  ) -> Result<planning::BatchPlan, String> {
    let generated: Vec<_> = (0..self.system.circuits.len())
      .map(|ci| self.generated_circuit(record, ci))
      .collect();
    #[cfg(feature = "cuda")]
    let (bytes, shard_bytes) = match self.device_plans_for(record) {
      Some(p) if record.host_population.sharded() => {
        let prefetch = record.host_population.sharded_mode()
          != crate::execute::ShardedMode::SingleImage;
        let per_shard =
          p.shard_record_bytes_for(self, record, layout, prefetch)?;
        let max = per_shard.iter().copied().max().unwrap_or(0);
        (max, Some(per_shard))
      },
      Some(p) => (p.record_bytes(self, record)?, None),
      None => (0, None),
    };
    #[cfg(not(feature = "cuda"))]
    let (bytes, shard_bytes) = (0u64, None::<Vec<u64>>);
    Ok(self.plan_terms(
      &self.layout_terms(layout),
      &generated,
      bytes,
      shard_bytes.as_deref(),
      budget,
      resident,
      policy,
      pipeline,
    ))
  }

  /// What planning `layout` needs that does not depend on which circuits
  /// the device populates.
  pub(super) fn layout_terms(&self, layout: &BatchLayout) -> LayoutTerms {
    let metadata = (layout.shards.len()
      * self.system.circuits.len()
      * size_of::<CircuitSlice>()) as u128
      + self.members.iter().map(|m| m.len() as u128 * 32).sum::<u128>()
      + self
        .plan
        .program
        .program
        .maps
        .iter()
        .map(|m| {
          self.plan.program.program.tables[m.input].rows.len() as u128 * 8
        })
        .sum::<u128>();
    let shards = layout
      .shards
      .iter()
      .map(|shard| {
        let heights: Vec<_> =
          shard.circuits.iter().map(|slice| slice.height).collect();
        let main: Vec<(usize, u128)> = heights
          .iter()
          .zip(&self.system.circuits)
          .enumerate()
          .filter(|(_, (h, _))| **h != 0)
          .map(|(ci, (&h, c))| (ci, h as u128 * c.main_width as u128))
          .collect();
        let committed: u128 = heights
          .iter()
          .enumerate()
          .map(|(ci, &h)| h as u128 * self.committed_width(ci))
          .sum();
        let population: u128 = heights
          .iter()
          .zip(&self.system.circuits)
          .map(|(&h, c)| h as u128 * (c.main_width + c.stage_2_width) as u128)
          .sum();
        let tallest = heights.iter().copied().max().unwrap_or(1).max(1);
        let max_rows = heights
          .iter()
          .enumerate()
          .filter(|(ci, _)| !self.fixed_circuit(*ci))
          .map(|(_, &h)| h)
          .max()
          .unwrap_or(1)
          .max(1);
        let (cpu, saved, prep) = self.prove_allocation(&heights, tallest);
        let lookup: u128 = if self.gpu_lookup_only {
          0
        } else {
          heights
            .iter()
            .zip(&self.system.circuits)
            .map(|(&h, c)| {
              let args: usize =
                c.graph.lookups.iter().map(|l| l.args.len()).sum();
              h as u128
                * ((c.num_lookups + args) as u128 * 8
                  + size_of::<multi_stark::lookup::LookupRowMut<'_, Val>>()
                    as u128)
            })
            .sum()
        };
        ShardTerms {
          main,
          committed,
          population,
          tallest,
          max_rows,
          cpu,
          saved,
          prep,
          lookup,
        }
      })
      .collect();
    LayoutTerms { metadata, shards }
  }

  /// The plan of a layout with `terms` when the device populates the
  /// `generated` circuits from a record of `device_record_bytes`.
  ///
  /// Device population costs the host nothing beyond the record it already
  /// holds: a proof lends the device record its execution record
  /// (`gpu::DeviceRecord::attach`), so a release under device pressure
  /// keeps no host copy and re-uploads from the record.
  #[allow(clippy::too_many_arguments)]
  pub(super) fn plan_terms(
    &self,
    terms: &LayoutTerms,
    generated: &[bool],
    device_record_bytes: u64,
    shard_record_bytes: Option<&[u64]>,
    budget: u64,
    resident: u64,
    policy: planning::RetentionPolicy,
    pipeline: Option<bool>,
  ) -> planning::BatchPlan {
    use planning::RetentionPolicy;
    let bounded = |n: u128| u64::try_from(n).unwrap_or(u64::MAX);
    let metadata = terms.metadata;
    let mut device_peak = 0;
    let mut generation = 0;
    let mut proving = 0;
    let mut retained = 0;
    let mut retained_workspace = 0;
    let mut shard_cells = 0;
    let mut lookahead = 0;
    let mut stage1_cells = 0;
    let mut host_cells = 0;
    let mut max_rows = 0;
    for (s, shard) in terms.shards.iter().enumerate() {
      let main: u128 = shard
        .main
        .iter()
        .filter(|(ci, _)| !generated.get(*ci).copied().unwrap_or(false))
        .map(|(_, cells)| cells)
        .sum();
      let cells: u128 = shard.main.iter().map(|(_, cells)| cells).sum();
      let ShardTerms {
        committed,
        population,
        tallest,
        cpu,
        saved,
        prep,
        lookup,
        ..
      } = *shard;
      let record_bytes = shard_record_bytes
        .and_then(|per_shard| per_shard.get(s).copied())
        .unwrap_or(device_record_bytes);
      shard_cells = shard_cells.max(committed);
      stage1_cells += cells;
      host_cells += main;
      device_peak = device_peak.max(self.device_peak(
        committed,
        population,
        record_bytes,
        tallest,
      ));
      max_rows = max_rows.max(shard.max_rows);
      retained += saved;
      lookahead = lookahead.max(main * 8 + lookup);
      let workspace = if cfg!(feature = "cuda") {
        main * 8 + lookup + (256 << 20)
      } else {
        cpu
      };
      generation = generation.max(main * 8 + prep);
      proving = proving.max(workspace + prep);
      let overlap = if cfg!(feature = "cuda") { 0 } else { saved };
      retained_workspace = retained_workspace
        .max((workspace.max(main * 8) + prep).saturating_sub(overlap));
    }
    let base = u128::from(resident) + metadata;
    let regenerated_peak = base + generation.max(proving);
    let retained_peak = if terms.shards.len() == 1 {
      regenerated_peak
    } else {
      base + retained_workspace + retained
    };
    let retention = match policy {
      _ if self.requires_regeneration(terms.shards.len()) => {
        RetentionPolicy::Regenerate
      },
      RetentionPolicy::Auto if retained_peak <= u128::from(budget) => {
        RetentionPolicy::Retain
      },
      RetentionPolicy::Auto => RetentionPolicy::Regenerate,
      policy => policy,
    };
    let peak = if retention == RetentionPolicy::Retain {
      retained_peak
    } else {
      regenerated_peak
    };
    // A lookahead holds the next shard's host witness beside the shard
    // being committed or proven; without room for it, supply serially.
    let supplies = self
      .supply_order(
        terms.shards.len(),
        if retention == RetentionPolicy::Retain {
          Retention::Retain
        } else {
          Retention::Regenerate
        },
      )
      .len();
    let pipelined_peak = peak + lookahead;
    let pipelined = pipeline != Some(false)
      && supplies >= 2
      && pipelined_peak <= u128::from(budget);
    let peak = if pipelined { pipelined_peak } else { peak };
    planning::BatchPlan {
      max_rows,
      shards: terms.shards.len(),
      retention,
      budget_bytes: budget,
      stage1_cells: bounded(stage1_cells),
      generation_peak_bytes: bounded(base + generation),
      proving_peak_bytes: bounded(peak),
      fits: peak <= u128::from(budget),
      suggested_parts: usize::try_from(peak.div_ceil(u128::from(budget)))
        .unwrap_or(usize::MAX)
        .max(1),
      shard_cells: bounded(shard_cells),
      device_cells: None,
      host_stage1_cells: bounded(host_cells),
      device_record_bytes,
      device_peak_bytes: bounded(device_peak),
      device_budget_bytes: None,
      layout: None,
      population: Vec::new(),
      candidates: Vec::new(),
      retained_bytes: bounded(retained),
      regenerated_peak_bytes: Some(bounded(regenerated_peak)),
      retained_workspace_peak_bytes: Some(bounded(base + retained_workspace)),
      pipelined,
      lookahead_bytes: bounded(lookahead),
      forced_layout: false,
    }
  }

  /// Simulate CUDA `plan_incremental` on any CPU host against a simulated
  /// device VRAM size (`total_vram_bytes`), host lane workspace budget
  /// (`host_budget_bytes`), optional cell/row caps, and optional device-populated
  /// circuit mask (`generated`) + device record size (`device_record_bytes`).
  ///
  /// Uses the exact CUDA host-workspace (`main * 8 + 256 MiB`, `gpu_lookup_only`)
  /// and `cuda_device_peak_bytes` formulas so non-GPU hosts and CI tests can
  /// verify Blackwell (`96 GiB`) trace-shard counts, device peaks, and host peaks.
  #[allow(clippy::too_many_arguments)]
  pub fn simulate_cuda_plan(
    &self,
    record: &Execution<B>,
    host_budget_bytes: u64,
    total_vram_bytes: u64,
    max_cells_override: Option<u64>,
    max_rows_override: Option<usize>,
    generated: &[bool],
    device_record_bytes: u64,
  ) -> Result<planning::BatchPlan, String> {
    use planning::RetentionPolicy;
    let rows = self.record_rows(record)?;
    let intervals = self.record_shape(record)?.memory_intervals;
    let budget = host_budget_bytes.max(1);
    let device_budget =
      planning::cuda_memory_budget_from_total(total_vram_bytes, None);
    let device_cells = max_cells_override
      .unwrap_or_else(|| planning::default_device_cells_for_vram(Some(total_vram_bytes)));
    let whole_cells = rows
      .iter()
      .enumerate()
      .map(|(ci, &n)| Ok(padded(n)? as u128 * self.committed_width(ci)))
      .collect::<Result<Vec<_>, String>>()?
      .into_iter()
      .sum::<u128>()
      .max(1);
    let mut limit = u128::from(device_cells).min(whole_cells);
    let mut height_limit = Some(max_rows_override.unwrap_or(planning::DEFAULT_DEVICE_ROWS));
    let mut previous = None;
    let mut candidates = Vec::new();
    let bounded = |n: u128| u64::try_from(n).unwrap_or(u64::MAX);
    loop {
      let layout =
        match self.packed_layout(&rows, &intervals, limit, height_limit) {
          Ok(layout) => layout,
          Err(error) => return previous.ok_or(error),
        };
      let terms = self.layout_terms(&layout);
      let metadata = terms.metadata;
      let mut device_peak = 0u128;
      let mut generation = 0u128;
      let mut proving = 0u128;
      let mut retained = 0u128;
      let mut retained_workspace = 0u128;
      let mut shard_cells = 0u128;
      let mut lookahead = 0u128;
      let mut stage1_cells = 0u128;
      let mut host_cells = 0u128;
      let mut max_rows = 0usize;
      for shard in &terms.shards {
        let main: u128 = shard
          .main
          .iter()
          .filter(|(ci, _)| !generated.get(*ci).copied().unwrap_or(false))
          .map(|(_, cells)| cells)
          .sum();
        let cells: u128 = shard.main.iter().map(|(_, cells)| cells).sum();
        let ShardTerms { committed, population, tallest, saved, prep, .. } = *shard;
        shard_cells = shard_cells.max(committed);
        stage1_cells += cells;
        host_cells += main;
        device_peak = device_peak.max(self.cuda_device_peak_bytes(
          committed,
          population,
          device_record_bytes,
          tallest,
          true,
        ));
        max_rows = max_rows.max(shard.max_rows);
        retained += saved;
        // CUDA uses `gpu_lookup_only = true` (`lookup = 0`).
        lookahead = lookahead.max(main * 8);
        let workspace = main * 8 + (256 << 20);
        generation = generation.max(main * 8 + prep);
        proving = proving.max(workspace + prep);
        retained_workspace = retained_workspace.max(workspace.max(main * 8) + prep);
      }
      let base = metadata;
      let regenerated_peak = base + generation.max(proving);
      let retained_peak = if terms.shards.len() == 1 {
        regenerated_peak
      } else {
        base + retained_workspace + retained
      };
      let retention = if terms.shards.len() > 1 {
        RetentionPolicy::Regenerate
      } else if retained_peak <= u128::from(budget) {
        RetentionPolicy::Retain
      } else {
        RetentionPolicy::Regenerate
      };
      let peak = if retention == RetentionPolicy::Retain {
        retained_peak
      } else {
        regenerated_peak
      };
      let supplies = if terms.shards.len() <= 1 {
        1
      } else if self.system.config.stage_1_pinning() {
        terms.shards.len() * 3
      } else {
        terms.shards.len() * 2 - 1
      };
      let pipelined_peak = peak + lookahead;
      let pipelined = supplies >= 2 && pipelined_peak <= u128::from(budget);
      let peak = if pipelined { pipelined_peak } else { peak };
      let mut batch = planning::BatchPlan {
        max_rows,
        shards: terms.shards.len(),
        retention,
        budget_bytes: budget,
        stage1_cells: bounded(stage1_cells),
        generation_peak_bytes: bounded(base + generation),
        proving_peak_bytes: bounded(peak),
        fits: peak <= u128::from(budget) && device_peak <= u128::from(device_budget),
        suggested_parts: usize::try_from(peak.div_ceil(u128::from(budget)))
          .unwrap_or(usize::MAX)
          .max(1),
        shard_cells: bounded(shard_cells),
        device_cells: Some(device_cells),
        host_stage1_cells: bounded(host_cells),
        device_record_bytes,
        device_peak_bytes: bounded(device_peak),
        device_budget_bytes: Some(device_budget),
        layout: Some(layout),
        population: Vec::new(),
        candidates: Vec::new(),
        retained_bytes: bounded(retained),
        regenerated_peak_bytes: Some(bounded(regenerated_peak)),
        retained_workspace_peak_bytes: Some(bounded(base + retained_workspace)),
        pipelined,
        lookahead_bytes: bounded(lookahead),
        forced_layout: false,
      };
      candidates.push(planning::PlanCandidate::from(&batch));
      batch.candidates = candidates.clone();
      if batch.fits
        || limit <= 1
        || self.cuda_device_peak_bytes(0, 0, device_record_bytes, 0, true)
          > u128::from(device_budget)
      {
        return Ok(batch);
      }
      let next_limit = if batch.device_peak_bytes > device_budget
        && u128::from(batch.device_peak_bytes) * 4
          <= u128::from(device_budget) * 5
      {
        (limit * 7 / 8).min(limit.saturating_sub(1)).max(1)
      } else {
        (limit * 3 / 4).min(limit.saturating_sub(1)).max(1)
      };
      let can_halve_height = batch.max_rows > 1
        && batch.device_peak_bytes > device_budget
        && self.cuda_device_peak_bytes(
          u128::from(batch.shard_cells),
          u128::from(batch.shard_cells),
          device_record_bytes,
          0,
          true,
        ) <= u128::from(device_budget);
      let prefer_height_halve = can_halve_height && {
        let half_shards = self
          .packed_layout(&rows, &intervals, limit, Some(batch.max_rows / 2))
          .map(|l| l.shards.len())
          .unwrap_or(usize::MAX);
        let trim_shards = self
          .packed_layout(&rows, &intervals, next_limit, height_limit)
          .map(|l| l.shards.len())
          .unwrap_or(usize::MAX);
        half_shards <= trim_shards
      };
      if prefer_height_halve {
        height_limit = Some(batch.max_rows / 2);
      } else {
        limit = next_limit;
      }
      previous = Some(batch);
    }
  }
}

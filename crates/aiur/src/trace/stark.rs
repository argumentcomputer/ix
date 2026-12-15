//! Experimental multi-stark adapter for the circuits exported by the verified
//! Aiur compiler.
//!
//! The verifier's program, artifact and fixed tables must come from the trusted
//! compilation, not from the proof supplier. This Rust adapter and multi-stark
//! are outside the Lean proof. The lookup argument alone accepts cyclic memo
//! tables; the exported circuits carry the depth pass (Track A, H1), whose
//! acyclicity argument also needs every verifier to bound a batch's rows by
//! [`MAX_BATCH_ROWS`].
use super::{Polynomial, RangeCounts, Trace, TracePlan};
use crate::shared::Shared;
use crate::{
  Execution,
  field::{FieldBackend, NativeField, PrimeField},
};
use multi_stark::{
  config::{BatchRowBudget, ProofConfig},
  expr::Expr,
  lookup::Lookup,
  p3_adapter::fri_batching::FriBatching,
  p3_field::{PrimeCharacteristicRing, PrimeField64},
  p3_matrix::{Matrix, dense::RowMajorMatrix},
  system::{
    CircuitInputs, ProverKey, System, SystemWitness, compute_vk_digest,
  },
  types::{
    CommitmentParameters, ExtVal3, FriParameters, GoldilocksBlake3V6Config, Val,
  },
};
#[cfg(feature = "parallel")]
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use serde::Serialize;
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_BACKEND_ID: AtomicU64 = AtomicU64::new(1);

pub mod batch;
#[cfg(feature = "cuda")]
pub mod compiled;
#[cfg(feature = "cuda")]
mod gpu;
mod grouping;
mod lookup_groups;
pub mod planning;
#[cfg(feature = "trace-profile")]
mod profile;
mod rom;
mod statistics;
pub mod streaming;
mod tables;
#[cfg(test)]
mod tests;
pub mod v7;
pub mod wide;
mod witness;
pub mod zk;
#[cfg(test)]
pub use batch::StageOne;
pub use batch::{
  ShardFeed, StreamPlan, Streamed, VerifyingKey, fri_parameter_bytes,
};
pub use lookup_groups::{
  DEFAULT_FRI_OP_WEIGHT, LookupGroupPolicy, fri_opening_bytes,
};
pub use rom::{RomLayout, rom_lanes};
pub use stark_key::{CircuitWireStats, batch::decode_batch_proof};
pub use statistics::{CircuitMeasurements, ExecutionStatistics};
pub use v7::{
  V7Backend, V7BatchProof, V7Parameters, V7ZkBackend, V7ZkBatchProof,
};
pub use witness::ValidatedRecord;
pub use zk::{ZkBackend, ZkProof};

/// Conversion at this concrete proving adapter only. The native configuration
/// writes its existing field values directly into multi-stark's matrices.
pub trait WitnessField: FieldBackend<Word = u64> {
  fn into_stark(value: Self::Element) -> Val;
  /// The elements as Goldilocks words, not necessarily canonical; borrowed
  /// when the representation already is one.
  fn words(values: &[Self::Element]) -> std::borrow::Cow<'_, [u64]> {
    values.iter().map(|&v| Self::into_stark(v).as_canonical_u64()).collect()
  }
}
impl WitnessField for PrimeField {
  fn into_stark(value: u64) -> Val {
    Val::from_u64(value)
  }
  fn words(values: &[u64]) -> std::borrow::Cow<'_, [u64]> {
    std::borrow::Cow::Borrowed(values)
  }
}
impl WitnessField for NativeField<Val> {
  #[inline]
  fn into_stark(value: Val) -> Val {
    value
  }
  fn words(values: &[Val]) -> std::borrow::Cow<'_, [u64]> {
    // SAFETY: `Goldilocks` is `#[repr(transparent)]` over `u64`.
    std::borrow::Cow::Borrowed(unsafe {
      std::slice::from_raw_parts(values.as_ptr().cast::<u64>(), values.len())
    })
  }
}

pub type Proof = multi_stark::prover::Proof<GoldilocksBlake3V6Config>;
pub type BatchProof = multi_stark::batch::BatchProof<GoldilocksBlake3V6Config>;

/// The most weighted logical rows one LogUp batch or single proof may hold,
/// over every shard and active circuit (padded heights, weighting `K`-lane
/// vectorized ROM and function circuits by `K`, which only over-counts). The
/// depth pass's acyclicity argument needs `MAX_BATCH_ROWS · 2^24 < p`: a memo
/// cycle among `L` rows lowers depth words by `1 + gap ∈ [1, 2^24]` per row
/// and must sum to a multiple of `p`, so it needs `L · 2^24 ≥ p`
/// (`Depth.checkMemo_sound`, `Depth.goldilocks_characteristic`). Both batch
/// and single-proof shape checks enforce this weighted bound, as do the
/// in-circuit verifiers.
pub const MAX_BATCH_ROWS: u64 = 1 << 39;

// Separate message namespaces; callable/type IDs fix the shape within each.
const CALL: u64 = 1;
const ROM: u64 = 2;
pub const MEMSEG: u64 = 16;

/// The FRI parameters that vary. This adapter and the recursive verifier fix
/// the rest: binary folding, a constant final polynomial and root Merkle caps
/// (which also cover height-one circuits). Every field is written into the
/// verifying key and seeds the transcript, so a proof made under other
/// parameters does not verify against a key built with these. Building a
/// backend rejects parameters below the security floor
/// ([`stark_key::security`]); `docs/stark-parameters.md` gives the levels.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Parameters {
  pub log_blowup: usize,
  pub num_queries: usize,
  /// Proof of work before each FRI folding challenge.
  pub commit_proof_of_work_bits: usize,
  /// Proof of work before the FRI query indices are sampled.
  pub query_proof_of_work_bits: usize,
}
impl Parameters {
  /// Protocol v6 (Fp^3) default parameters: blowup 4, 128 queries and 20
  /// query proof-of-work bits (FRI query-phase terms: 142.24 bits finite-m
  /// Johnson, 106.78 bits provable UD, 276 bits conjectured; query-phase terms
  /// only, not overall soundness levels — 32-byte BLAKE3 caps collision
  /// resistance around ~128 bits classical / ~85 bits quantum). The Lean mirror
  /// is `Aiur.defaultCommitmentParameters` and `Aiur.defaultFriParameters` in
  /// `Ix/Aiur/Parameters.lean`, checked by the test `lean_mirror_matches`.
  pub const DEFAULT: Self = Self {
    log_blowup: 2,
    num_queries: 128,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 20,
  };

  pub const fn commitment(self) -> CommitmentParameters {
    CommitmentParameters { log_blowup: self.log_blowup, cap_height: 0 }
  }
  pub const fn fri(self) -> FriParameters {
    FriParameters {
      log_final_poly_len: 0,
      max_log_arity: 1,
      num_queries: self.num_queries,
      commit_proof_of_work_bits: self.commit_proof_of_work_bits,
      query_proof_of_work_bits: self.query_proof_of_work_bits,
    }
  }
  /// `log_blowup · num_queries + query_proof_of_work_bits`.
  pub const fn conjectured_bits(self) -> usize {
    stark_key::security::conjectured_bits(&self.commitment(), &self.fri())
  }
  /// The security floor ([`stark_key::security::check`]).
  pub fn check(self) -> Result<(), String> {
    stark_key::security::check(&self.commitment(), &self.fri())
  }
  /// The multi-stark configuration of an Aiur system under these parameters,
  /// on an optional CUDA device, with tensor FRI batching; `pinned` turns on
  /// stage-1 pinning.
  ///
  /// A batch backend's system is proved in batches of many circuits and
  /// shards. Beyond the unique-decoding radius, lookup balance across shards
  /// needs the stage-1 columns pinned at an out-of-domain point before the
  /// lookup challenges ([`stark_key::security::check_unpinned_batch`]); the
  /// flag enters the verifying key and the challenger seed. A standalone
  /// system is proved in one shard and stays unpinned, except on the explicit
  /// pinned standalone backend ([`Backend::new_pinned_on_device`]).
  pub fn config(
    self,
    device: Option<i32>,
    pinned: bool,
  ) -> GoldilocksBlake3V6Config {
    let config = GoldilocksBlake3V6Config::with_device(
      self.commitment(),
      self.fri(),
      FriBatching::Tensor,
      device,
    )
    .with_stage_1_pinning(pinned);
    apply_default_cuda_lde_storage(config, device)
  }
}

/// Applies the default CUDA `LdeStorage` policy when `MULTI_STARK_LDE_STORAGE`
/// is unset and disk spilling is disabled:
/// - For high-blowup systems (`log_blowup >= 4`), selects
///   `LdeStorage::Recompute` so 16x wide LDEs are regenerated on GPU from 1x
///   traces instead of exhausting host RAM.
/// - For lower-blowup systems (`log_blowup < 4`) on large-VRAM, large-RAM
///   hosts, selects `LdeStorage::Stored` so `construct_bounded` keeps planned
///   trace shards GPU-resident instead of falling back to CPU recomputation
///   under concurrent host execution load.
pub(super) fn apply_default_cuda_lde_storage(
  config: GoldilocksBlake3V6Config,
  device: Option<i32>,
) -> GoldilocksBlake3V6Config {
  #[cfg(feature = "cuda")]
  if config.spill_dir().is_none()
    && std::env::var_os("MULTI_STARK_LDE_STORAGE").is_none()
  {
    if config.log_blowup() >= 4 {
      return config.with_lde_storage(multi_stark::cuda::LdeStorage::Recompute);
    }
    let total_vram = if planning::gpu_count() > 0 {
      gpu::device_total_bytes(device.unwrap_or(0))
    } else {
      None
    };
    let total_ram =
      record_pool::host::total_memory().and_then(|n| u64::try_from(n).ok());
    if planning::should_default_stored_lde_storage(total_vram, total_ram) {
      return config.with_lde_storage(multi_stark::cuda::LdeStorage::Stored);
    }
  }
  #[cfg(not(feature = "cuda"))]
  let _ = device;
  config
}

pub(super) fn apply_default_cuda_lde_storage_zk(
  config: multi_stark::types::GoldilocksBlake3V6ZkConfig,
  device: Option<i32>,
) -> multi_stark::types::GoldilocksBlake3V6ZkConfig {
  #[cfg(feature = "cuda")]
  if device.is_some()
    && config.spill_dir().is_none()
    && std::env::var_os("MULTI_STARK_LDE_STORAGE").is_none()
  {
    if config.log_blowup() >= 4 {
      return config.with_lde_storage(multi_stark::cuda::LdeStorage::Recompute);
    }
    let total_vram = if planning::gpu_count() > 0 {
      gpu::device_total_bytes(device.unwrap_or(0))
    } else {
      None
    };
    let total_ram =
      record_pool::host::total_memory().and_then(|n| u64::try_from(n).ok());
    if planning::should_default_stored_lde_storage(total_vram, total_ram) {
      return config.with_lde_storage(multi_stark::cuda::LdeStorage::Stored);
    }
  }
  #[cfg(not(feature = "cuda"))]
  let _ = device;
  config
}

/// `system` with its row budgets ([`stark_key::admission::row_budget_for_params`])
/// in its configuration when it is pinned, so that its own batch verifier
/// rejects a batch over them, as a verifier of its decoded key does.
fn with_row_budget(
  system: System<GoldilocksBlake3V6Config>,
) -> System<GoldilocksBlake3V6Config> {
  let budget = system.config.stage_1_pinning().then(|| {
    let commitment = CommitmentParameters {
      log_blowup: system.config.log_blowup(),
      cap_height: system.config.cap_height(),
    };
    stark_key::admission::row_budget_for_params(
      &system.circuits,
      commitment,
      system.config.fri_parameters(),
    )
  });
  map_config(system, |config| config.with_batch_row_budget(budget))
}

/// `system` with its configuration replaced by `f` of it.
fn map_config(
  system: System<GoldilocksBlake3V6Config>,
  f: impl FnOnce(GoldilocksBlake3V6Config) -> GoldilocksBlake3V6Config,
) -> System<GoldilocksBlake3V6Config> {
  let System {
    config,
    circuits,
    preprocessed_commit,
    preprocessed_indices,
    vk_digest,
    vk_digest_64,
  } = system;
  System {
    config: f(config),
    circuits,
    preprocessed_commit,
    preprocessed_indices,
    vk_digest,
    vk_digest_64,
  }
}

impl Default for Parameters {
  fn default() -> Self {
    Self::DEFAULT
  }
}

#[derive(Clone, Debug, Serialize)]
pub struct CircuitStatistics {
  pub name: String,
  pub stage1_width: usize,
  pub stage2_width: usize,
  pub preprocessed_width: usize,
  pub preprocessed_height: usize,
  pub lookups: usize,
  pub lookup_group_size: usize,
  pub quotient_degree: usize,
}

/// Set up once, then prove many records. Only this adapter selects Goldilocks;
/// the compiler, circuit export and ordinary execution remain field generic.
pub struct Backend<'p, 'a, B: WitnessField = PrimeField> {
  id: u64,
  plan: Shared<'p, TracePlan<'a, B>>,
  /// Identifies the records prepared by this backend, whose placements and
  /// device allocations are valid only here.
  preparation_identity: std::sync::Arc<()>,
  system: System<GoldilocksBlake3V6Config>,
  /// Cached static admission metrics (`row_weights`, `rom_widths`,
  /// `has_forbidden_memseg`, `has_unsegmented_rom`) computed at most once from
  /// `self.system.circuits` (which is immutable after construction).
  admission: std::sync::Arc<std::sync::OnceLock<batch::SystemAdmission>>,
  key: ProverKey<GoldilocksBlake3V6Config>,
  names: Vec<String>,
  tables: Vec<tables::FixedTable>,
  rom: rom::Rom,
  lookup_plans: Vec<witness::LookupPlan>,
  member_lookup_plans: Vec<witness::MemberLookupPlan>,
  circuit_chips: Vec<Vec<usize>>,
  circuit_lanes: Vec<usize>,
  members: Vec<Vec<usize>>,
  placements: Vec<grouping::Placement>,
  parameters: Parameters,
  fri_parameters: FriParameters,
  lookup_group_policy: LookupGroupPolicy,
  segmented_memory: bool,
  gpu_lookup_only: bool,
  committed: bool,
  /// Optional host workspace budget (bytes) configured by the caller (e.g.
  /// `HostBudget.workspace` under `--max-ram`) to bound prover-side host
  /// caches (`HostTraceCache`, batch-wide Stage-1 `retained_trees`).
  host_workspace_bytes: Option<u64>,
  /// Optional process-wide host RAM limit (`--max-ram`) used by adaptive
  /// prover caches to scale with live OS `VmRSS` headroom and throttle cleanly
  /// under memory pressure.
  host_ram_limit_bytes: Option<u64>,
  /// The device a CUDA backend proves on, and its device population plans
  /// when `AIUR_GPU_TRACE=generated`.
  #[cfg(feature = "cuda")]
  device: i32,
  #[cfg(feature = "cuda")]
  device_plans: Option<gpu::DevicePlans>,
}

/// Whether lookup witnesses are shape-only, leaving the prover to derive
/// every lookup message from the committed trace instead of materializing
/// host lookup buffers during trace generation. Enabled by default on both
/// CUDA and CPU (supported via `multi-stark`'s `stage_2_trace_from_trace`,
/// cutting CPU tracegen ~40% and avoiding lookup buffer RAM without changing
/// any proof byte). Set `AIUR_TRACE_ONLY_LOOKUPS=0` to materialize host
/// lookup buffers explicitly.
fn device_lookups() -> Result<bool, String> {
  match std::env::var("AIUR_TRACE_ONLY_LOOKUPS") {
    Ok(value) if value == "1" => Ok(true),
    Ok(value) if value == "0" => Ok(false),
    Ok(value) if value.is_empty() => Ok(true),
    Ok(value) => {
      Err(format!("AIUR_TRACE_ONLY_LOOKUPS must be 0 or 1, not {value:?}"))
    },
    Err(_) => Ok(true),
  }
}

fn constant(x: u64) -> Expr<Val> {
  Expr::constant(Val::from_u64(x))
}
fn main_var(i: usize) -> Expr<Val> {
  Expr::main(u32::try_from(i).expect("checked column width"))
}

fn lower_shifted(p: &Polynomial, offset: usize) -> Expr<Val> {
  match p {
    Polynomial::Const(x) => constant(*x),
    Polynomial::Var(i) => main_var(offset + *i),
    Polynomial::Add(p) => {
      lower_shifted(&p[0], offset) + lower_shifted(&p[1], offset)
    },
    Polynomial::Sub(p) => {
      lower_shifted(&p[0], offset) - lower_shifted(&p[1], offset)
    },
    Polynomial::Mul(p) => {
      lower_shifted(&p[0], offset) * lower_shifted(&p[1], offset)
    },
  }
}

fn lower(p: &Polynomial) -> Expr<Val> {
  lower_shifted(p, 0)
}

fn degree(e: &Expr<Val>) -> usize {
  match e {
    Expr::Const(_) | Expr::Public(_) | Expr::IsTransition => 0,
    Expr::Var(_) | Expr::IsFirstRow | Expr::IsLastRow => 1,
    Expr::Add(a, b) | Expr::Sub(a, b) => degree(a).max(degree(b)),
    Expr::Mul(a, b) => degree(a) + degree(b),
    Expr::Neg(a) => degree(a),
  }
}

/// Match fixed domains, bound total unit lookup consumers below the
/// characteristic and total rows by [`MAX_BATCH_ROWS`]. Root caps cover
/// every active matrix, including height 1.
fn check_system_shape(
  system: &System<GoldilocksBlake3V6Config>,
  active: &[bool],
  degrees: &[u8],
) -> Result<(), String> {
  check_system_shape_with_weights(system, None, active, degrees)
}

fn check_system_shape_with_weights(
  system: &System<GoldilocksBlake3V6Config>,
  row_weights: Option<&[u64]>,
  active: &[bool],
  degrees: &[u8],
) -> Result<(), String> {
  if active.len() != system.circuits.len() || !active.contains(&true) {
    return Err("invalid circuit activation".into());
  }
  let mut degrees = degrees.iter();
  let mut budget = 1u64; // one public root
  let mut rows = 0u64;
  for (ci, (circuit, &on)) in system.circuits.iter().zip(active).enumerate() {
    if !on {
      if circuit.preprocessed_height != 0 {
        return Err("inactive fixed table".into());
      }
      continue;
    }
    let log = *degrees.next().ok_or("missing trace height")?;
    // The configuration caps trace heights: `32 - log_blowup` with stage-1
    // pinning, `31 - log_blowup` without (`v6_max_log_degree`).
    if usize::from(log) > system.config.max_log_degree() {
      return Err("trace domain exceeds the configuration's height cap".into());
    }
    let height = 1u64 << log;
    if circuit.preprocessed_height != 0
      && circuit.preprocessed_height as u64 != height
    {
      return Err("fixed table height mismatch".into());
    }
    let weight = match row_weights {
      Some(weights) => weights[ci],
      None => batch::circuit_row_weight(circuit),
    };
    rows = height
      .checked_mul(weight)
      .and_then(|w| rows.checked_add(w))
      .filter(|&r| r <= MAX_BATCH_ROWS)
      .ok_or("trace rows exceed the batch row bound (2^39)")?;
    budget = height
      .checked_mul(circuit.num_lookups.max(1) as u64)
      .and_then(|n| budget.checked_add(n))
      .filter(|&n| n < Val::ORDER_U64)
      .ok_or("lookup count reaches field characteristic")?;
  }
  if degrees.next().is_some() {
    return Err("extra trace heights".into());
  }
  Ok(())
}

/// Reject constraint degrees the blowup cannot hold (before `System::new`'s
/// assertion), build the system, then group lookup messages wherever the
/// circuit's quotient degree already suffices. Grouping reduces stage 2
/// without making its FFTs or the quotient FFT larger, and is decided on the
/// compiled (constant-folded) degrees.
fn build_system(
  inputs: Vec<CircuitInputs<Val>>,
  names: &[String],
  parameters: Parameters,
  device: Option<i32>,
  stage_1_pinning: bool,
) -> Result<
  (System<GoldilocksBlake3V6Config>, ProverKey<GoldilocksBlake3V6Config>),
  String,
> {
  build_system_with_fri(
    inputs,
    names,
    parameters.commitment(),
    parameters.fri(),
    device,
    LookupGroupPolicy::FftDominance,
    stage_1_pinning,
  )
}

fn build_system_with_fri(
  inputs: Vec<CircuitInputs<Val>>,
  names: &[String],
  commitment: CommitmentParameters,
  fri: FriParameters,
  device: Option<i32>,
  lookup_group_policy: LookupGroupPolicy,
  stage_1_pinning: bool,
) -> Result<
  (System<GoldilocksBlake3V6Config>, ProverKey<GoldilocksBlake3V6Config>),
  String,
> {
  let max_degree = (1 << commitment.log_blowup) + 1;
  for (input, name) in inputs.iter().zip(names) {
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
    if user_degree.max(lookup_degree) > max_degree {
      return Err(format!(
        "{name}: increase log_blowup for constraint degree {}",
        user_degree.max(lookup_degree)
      ));
    }
  }
  let config = GoldilocksBlake3V6Config::with_device(
    commitment,
    fri,
    FriBatching::Tensor,
    device,
  )
  .with_stage_1_pinning(stage_1_pinning);
  let config = apply_default_cuda_lde_storage(config, device);
  let (mut system, key) = System::new(config, inputs);
  // Tune lookup group sizes against the configured cost policy within the
  // blowup budget before exposing the system, compiling lookup plans, or
  // exporting keys.
  let blowup = 1usize << commitment.log_blowup;
  let ext_degree =
    multi_stark::system::extension_params::<GoldilocksBlake3V6Config>().degree;
  for circuit in &mut system.circuits {
    lookup_groups::retune_with_policy(
      circuit,
      blowup,
      ext_degree,
      false,
      fri.num_queries,
      lookup_group_policy,
    );
  }
  // Retuning lookup_group_size updates stage_2_width/constraint_count/max_constraint_degree
  // on circuits, so recompute vk_digest to match the finalized circuits.
  system.vk_digest = compute_vk_digest::<Val, ExtVal3>(&system.circuits);
  Ok((with_row_budget(system), key))
}

impl<'p, 'a, B: WitnessField> Backend<'p, 'a, B> {
  pub fn new(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
  ) -> Result<Self, String> {
    Self::new_with_rom_layout(plan, parameters, RomLayout::Vectorized)
  }

  /// Standalone (non-segmented) backend placed on an optional CUDA device.
  pub fn new_on_device(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, false, RomLayout::Vectorized, device, true)
  }

  /// Standalone (non-segmented ROM, zero `MEMSEG` boundary messages) backend
  /// with mandatory Stage-1 pinning (`stage_1_pinning = 1`) for 1-shard pinned
  /// Protocol `v6` proofs (e.g. transparent Endpoint 1 `IXSTARK6` v1).
  pub fn new_pinned_on_device(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    let gpu_lookup_only = device_lookups()?;
    #[allow(unused_mut)]
    let mut backend = Self::assemble_with_fri_and_pinning(
      plan,
      parameters.commitment(),
      parameters.fri(),
      false,
      true,
      RomLayout::Vectorized,
      device,
      gpu_lookup_only,
      Some(stark_key::security::ShapeLimits::BINARY),
      true,
      LookupGroupPolicy::FftDominance,
    )?;
    #[cfg(feature = "cuda")]
    {
      backend.device_plans = gpu::DevicePlans::from_env(&backend)?;
      if let Some(plans) = &backend.device_plans {
        eprintln!("[aiur/gpu] {}", plans.summary(&backend));
      }
    }
    Ok(backend)
  }

  pub fn new_with_rom_layout(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    rom_layout: RomLayout,
  ) -> Result<Self, String> {
    Self::with_memory_policy(plan, parameters, false, rom_layout)
  }

  /// Batch proofs close contiguous memory ranges through authenticated
  /// boundary messages. A standalone proof uses the original first-row rule.
  pub fn for_batch(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
  ) -> Result<Self, String> {
    Self::for_batch_with_rom_layout(plan, parameters, RomLayout::Vectorized)
  }

  /// Like [`Self::for_batch`], with an explicit [`LookupGroupPolicy`].
  /// Changing the policy changes circuit lookup grouping and thus verifying keys.
  pub fn for_batch_with_lookup_group_policy(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    lookup_group_policy: LookupGroupPolicy,
  ) -> Result<Self, String> {
    Self::build_with_policy(
      plan,
      parameters,
      true,
      RomLayout::Vectorized,
      None,
      true,
      lookup_group_policy,
    )
  }

  pub fn for_batch_with_rom_layout(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    rom_layout: RomLayout,
  ) -> Result<Self, String> {
    Self::with_memory_policy(plan, parameters, true, rom_layout)
  }

  /// Reconstruct the trusted batch system for verification or key export.
  /// Prover-only lookup settings must not affect these operations. Use the CPU
  /// host binary when verification must not initialize the CUDA backend.
  pub fn for_batch_verification(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
  ) -> Result<Self, String> {
    Self::for_batch_verification_with_rom_layout(
      plan,
      parameters,
      RomLayout::Vectorized,
    )
  }

  /// Like [`Self::for_batch_verification`], with an explicit
  /// [`LookupGroupPolicy`]. Changing the policy changes circuit lookup grouping
  /// and thus verifying keys.
  pub fn for_batch_verification_with_lookup_group_policy(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    lookup_group_policy: LookupGroupPolicy,
  ) -> Result<Self, String> {
    Self::assemble_with_policy(
      plan,
      parameters,
      true,
      RomLayout::Vectorized,
      None,
      false,
      true,
      true,
      lookup_group_policy,
    )
  }

  pub fn for_batch_verification_with_rom_layout(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    rom_layout: RomLayout,
  ) -> Result<Self, String> {
    Self::assemble(plan, parameters, true, rom_layout, None, false, true, true)
  }

  /// Build a CPU batch verification/key-export backend with explicit FRI shape
  /// parameters (e.g. compact 8-ary normalized roots), enforcing
  /// [`stark_key::security::check_with_shape`].
  pub fn for_batch_verification_with_fri(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    commitment: CommitmentParameters,
    fri: FriParameters,
    shape: stark_key::security::ShapeLimits,
  ) -> Result<Self, String> {
    Self::for_batch_verification_with_fri_and_policy(
      plan,
      commitment,
      fri,
      shape,
      LookupGroupPolicy::FftDominance,
    )
  }

  /// Like [`Self::for_batch_verification_with_fri`], with an explicit
  /// [`LookupGroupPolicy`].
  pub fn for_batch_verification_with_fri_and_policy(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    commitment: CommitmentParameters,
    fri: FriParameters,
    shape: stark_key::security::ShapeLimits,
    lookup_group_policy: LookupGroupPolicy,
  ) -> Result<Self, String> {
    Self::assemble_with_fri(
      plan,
      commitment,
      fri,
      true,
      RomLayout::Vectorized,
      None,
      false,
      Some(shape),
      true,
      lookup_group_policy,
    )
  }

  /// Build circuit shapes, widths and lookup groupings without committing
  /// preprocessed fixed tables, for execution statistics and shape inspection.
  /// Prover-only lookup settings are ignored; proving, verification, witness
  /// generation and key export fail closed on the returned backend.
  pub fn for_statistics(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
  ) -> Result<Self, String> {
    Self::for_statistics_with_lookup_group_policy(
      plan,
      parameters,
      LookupGroupPolicy::FftDominance,
    )
  }

  /// Like [`Self::for_statistics`], with an explicit [`LookupGroupPolicy`].
  pub fn for_statistics_with_lookup_group_policy(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    lookup_group_policy: LookupGroupPolicy,
  ) -> Result<Self, String> {
    Self::assemble_with_policy(
      plan,
      parameters,
      true,
      RomLayout::Vectorized,
      None,
      false,
      true,
      false,
      lookup_group_policy,
    )
  }

  /// Like [`Self::for_statistics`], but honors prover lookup and device
  /// placement policy so resource planning matches [`Self::for_batch_on_device`]
  /// without committing preprocessed fixed tables.
  pub fn for_planning(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    Self::for_planning_with_lookup_group_policy(
      plan,
      parameters,
      device,
      LookupGroupPolicy::FftDominance,
    )
  }

  /// Like [`Self::for_planning`], with an explicit [`LookupGroupPolicy`].
  pub fn for_planning_with_lookup_group_policy(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    device: Option<i32>,
    lookup_group_policy: LookupGroupPolicy,
  ) -> Result<Self, String> {
    let gpu_lookup_only = device_lookups()?;
    Self::assemble_with_policy(
      plan,
      parameters,
      true,
      RomLayout::Vectorized,
      device,
      gpu_lookup_only,
      true,
      false,
      lookup_group_policy,
    )
  }

  /// Explicit CUDA placement. CPU builds reject a requested device instead of
  /// silently running a different backend. Device placement does not change keys.
  pub fn for_batch_on_device(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    Self::for_batch_on_device_with_rom_layout(
      plan,
      parameters,
      RomLayout::Vectorized,
      device,
    )
  }

  /// Build the pinned batch backend for a one-shard CompressWrap hop.
  pub fn for_one_shard_batch_on_device(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    Self::for_batch_on_device(plan, parameters, device)
  }

  /// Like [`Self::for_batch_on_device`], with an explicit [`LookupGroupPolicy`].
  /// Changing the policy changes circuit lookup grouping and thus verifying keys.
  pub fn for_batch_on_device_with_lookup_group_policy(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    device: Option<i32>,
    lookup_group_policy: LookupGroupPolicy,
  ) -> Result<Self, String> {
    Self::build_with_policy(
      plan,
      parameters,
      true,
      RomLayout::Vectorized,
      device,
      true,
      lookup_group_policy,
    )
  }

  /// [`Self::for_batch_on_device`] with an explicit ROM row layout (e.g.
  /// [`RomLayout::Scalar`] for Lean-exported wide stages whose `romCircuit`
  /// stores one entry per row).
  pub fn for_batch_on_device_with_rom_layout(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    rom_layout: RomLayout,
    device: Option<i32>,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, true, rom_layout, device, true)
  }

  /// Derive a proving backend on `device` from an already-committed backend
  /// (such as [`Self::for_batch_verification`]), reusing its compiled and
  /// retuned constraint graphs, lookup plans, placements, and metadata while
  /// only committing preprocessed fixed tables and initializing device plans
  /// on `device`. Verifying keys are bit-exact.
  pub fn to_prover_on_device(
    &self,
    device: Option<i32>,
  ) -> Result<Self, String> {
    self.derive_prover_on_device(self.fri_parameters, device)
  }

  /// Like [`Self::to_prover_on_device`], overriding only the FRI parameters
  /// while preserving `self.parameters.commitment()` (`log_blowup` and
  /// `cap_height`), compiled circuits, retuned lookup grouping
  /// (`self.lookup_group_policy()`), `vk_digest`, and preprocessed table
  /// commitments. Overrides must match a proved preset. A supplied shape limit
  /// also bounds the folding arity and final polynomial.
  pub fn to_prover_on_device_with_fri(
    &self,
    fri: FriParameters,
    shape: Option<stark_key::security::ShapeLimits>,
    device: Option<i32>,
  ) -> Result<Self, String> {
    let commitment = self.parameters.commitment();
    let pinned = self.system.config.stage_1_pinning();
    if let Some(shape) = shape {
      stark_key::security::check_with_shape_for_pinning(
        &commitment,
        &fri,
        shape,
        pinned,
      )?;
    } else {
      stark_key::security::check_proved_preset_for_pinning(
        &commitment,
        &fri,
        pinned,
      )?;
    }
    self.derive_prover_on_device(fri, device)
  }

  fn derive_prover_on_device(
    &self,
    fri: FriParameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    use multi_stark::{config::ProofConfig, system::Circuit, traits::Pcs};

    self.require_committed()?;
    let commitment = self.parameters.commitment();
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
    let gpu_lookup_only = device_lookups()?;
    let pinned = self.system.config.stage_1_pinning();
    let budget = pinned.then(|| {
      stark_key::admission::row_budget_for_params(
        &self.system.circuits,
        commitment,
        fri,
      )
    });
    let config = GoldilocksBlake3V6Config::with_device(
      commitment,
      fri,
      FriBatching::Tensor,
      device,
    )
    .with_stage_1_pinning(pinned)
    .with_batch_row_budget(budget);
    let config = apply_default_cuda_lde_storage(config, device);
    let mut circuits = Vec::with_capacity(self.system.circuits.len());
    for (i, circuit) in self.system.circuits.iter().enumerate() {
      if circuit.preprocessed_height > 0 && circuit.preprocessed.is_none() {
        return Err(format!(
          "circuit {i}: source backend does not retain preprocessed matrix"
        ));
      }
      circuits.push(Circuit {
        graph: circuit.graph.clone(),
        main_width: circuit.main_width,
        preprocessed: circuit.preprocessed.clone(),
        preprocessed_width: circuit.preprocessed_width,
        preprocessed_height: circuit.preprocessed_height,
        num_lookups: circuit.num_lookups,
        stage_2_width: circuit.stage_2_width,
        num_publics: circuit.num_publics,
        lookup_group_size: circuit.lookup_group_size,
        constraint_count: circuit.constraint_count,
        max_constraint_degree: circuit.max_constraint_degree,
      });
    }
    let (preprocessed_commit, preprocessed_data) = {
      let pcs = config.pcs();
      let mut prep_iter = self.system.circuits.iter().filter_map(|circuit| {
        circuit.preprocessed.as_deref().map(|preprocessed| {
          let domain = pcs.natural_domain_for_degree(preprocessed.height());
          (domain, preprocessed.clone(), false)
        })
      });
      match config.commit_preprocessed(&mut prep_iter) {
        Some((commit, data)) => (Some(commit), Some(data)),
        None => (None, None),
      }
    };
    if preprocessed_commit.as_ref().map(|c| c.roots())
      != self.system.preprocessed_commit.as_ref().map(|c| c.roots())
    {
      return Err(
        "re-committed preprocessed digest differs from source backend".into(),
      );
    }
    let system = System {
      config,
      circuits,
      preprocessed_commit,
      preprocessed_indices: self.system.preprocessed_indices.clone(),
      vk_digest: self.system.vk_digest,
      vk_digest_64: self.system.vk_digest_64,
    };
    let key = ProverKey { preprocessed_data };
    let parameters = Parameters {
      log_blowup: commitment.log_blowup,
      num_queries: fri.num_queries,
      commit_proof_of_work_bits: fri.commit_proof_of_work_bits,
      query_proof_of_work_bits: fri.query_proof_of_work_bits,
    };
    #[allow(unused_mut)]
    let mut backend = Self {
      id: NEXT_BACKEND_ID.fetch_add(1, Ordering::Relaxed),
      plan: self.plan.clone(),
      preparation_identity: std::sync::Arc::new(()),
      system,
      admission: std::sync::Arc::clone(&self.admission),
      key,
      names: self.names.clone(),
      tables: self.tables.clone(),
      rom: self.rom.clone(),
      lookup_plans: self.lookup_plans.clone(),
      member_lookup_plans: self.member_lookup_plans.clone(),
      circuit_chips: self.circuit_chips.clone(),
      circuit_lanes: self.circuit_lanes.clone(),
      members: self.members.clone(),
      placements: self.placements.clone(),
      parameters,
      fri_parameters: fri,
      lookup_group_policy: self.lookup_group_policy,
      segmented_memory: self.segmented_memory,
      gpu_lookup_only,
      committed: true,
      host_workspace_bytes: self.host_workspace_bytes,
      host_ram_limit_bytes: self.host_ram_limit_bytes,
      #[cfg(feature = "cuda")]
      device: device.unwrap_or_else(|| {
        std::env::var("MULTI_STARK_CUDA_DEVICE")
          .ok()
          .and_then(|v| v.parse().ok())
          .unwrap_or(0)
      }),
      #[cfg(feature = "cuda")]
      device_plans: None,
    };
    #[cfg(feature = "cuda")]
    {
      backend.device_plans = gpu::DevicePlans::from_env(&backend)?;
      if let Some(plans) = &backend.device_plans {
        eprintln!("[aiur/gpu] {}", plans.summary(&backend));
      }
    }
    Ok(backend)
  }

  /// [`Self::for_batch_on_device`] with explicit FRI shape parameters (e.g.
  /// compact 8-ary normalized roots with `max_log_arity = 3` and
  /// `log_final_poly_len = min(8, min_log - 1)`), enforcing
  /// [`stark_key::security::check_with_shape`].
  pub fn for_batch_on_device_with_fri(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    commitment: CommitmentParameters,
    fri: FriParameters,
    shape: stark_key::security::ShapeLimits,
    device: Option<i32>,
  ) -> Result<Self, String> {
    Self::for_batch_on_device_with_fri_and_policy(
      plan,
      commitment,
      fri,
      shape,
      device,
      LookupGroupPolicy::FftDominance,
    )
  }

  /// Like [`Self::for_batch_on_device_with_fri`], with an explicit
  /// [`LookupGroupPolicy`].
  pub fn for_batch_on_device_with_fri_and_policy(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    commitment: CommitmentParameters,
    fri: FriParameters,
    shape: stark_key::security::ShapeLimits,
    device: Option<i32>,
    lookup_group_policy: LookupGroupPolicy,
  ) -> Result<Self, String> {
    Self::build_with_fri(
      plan,
      commitment,
      fri,
      true,
      RomLayout::Vectorized,
      device,
      Some(shape),
      lookup_group_policy,
    )
  }

  /// Single-shard pinned prover with unsegmented ROM (`segmented_memory = false`,
  /// `stage_1_pinning = true`) so normalized single-shard proofs emit zero
  /// `MEMSEG` boundary messages.
  pub fn new_pinned_on_device_with_fri_and_policy(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    commitment: CommitmentParameters,
    fri: FriParameters,
    shape: stark_key::security::ShapeLimits,
    device: Option<i32>,
    lookup_group_policy: LookupGroupPolicy,
  ) -> Result<Self, String> {
    let gpu_lookup_only = device_lookups()?;
    #[allow(unused_mut)]
    let mut backend = Self::assemble_with_fri_and_pinning(
      plan,
      commitment,
      fri,
      false,
      true,
      RomLayout::Vectorized,
      device,
      gpu_lookup_only,
      Some(shape),
      true,
      lookup_group_policy,
    )?;
    #[cfg(feature = "cuda")]
    {
      backend.device_plans = gpu::DevicePlans::from_env(&backend)?;
      if let Some(plans) = &backend.device_plans {
        eprintln!("[aiur/gpu] {}", plans.summary(&backend));
      }
    }
    Ok(backend)
  }

  pub fn segmented_memory(&self) -> bool {
    self.segmented_memory
  }

  /// [`Self::new`] without the security floor, for tests whose toy parameters
  /// keep proving fast. A verifier must never trust a proof from such a
  /// backend.
  #[doc(hidden)]
  pub fn new_below_floor(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
  ) -> Result<Self, String> {
    Self::new_below_floor_with_rom_layout(
      plan,
      parameters,
      RomLayout::Vectorized,
    )
  }

  /// [`Self::new_with_rom_layout`] without the security floor, for tests.
  #[doc(hidden)]
  pub fn new_below_floor_with_rom_layout(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    rom_layout: RomLayout,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, false, rom_layout, None, false)
  }

  /// [`Self::for_batch`] without the security floor, for tests whose toy
  /// parameters keep recursive verifier circuits small. A verifier must never
  /// trust a key or proof from such a backend.
  #[doc(hidden)]
  pub fn for_batch_below_floor(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
  ) -> Result<Self, String> {
    Self::for_batch_below_floor_with_rom_layout(
      plan,
      parameters,
      RomLayout::Vectorized,
    )
  }

  #[doc(hidden)]
  pub fn for_batch_below_floor_with_rom_layout(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    rom_layout: RomLayout,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, true, rom_layout, None, false)
  }

  /// Per-circuit Protocol v6 verifying-key wire-format sizes (works on
  /// [`Self::for_statistics`] as well as committed proving backends).
  pub fn vk_wire_stats(&self) -> Vec<CircuitWireStats> {
    stark_key::circuit_wire_stats(&self.system, Some(&self.names))
  }

  /// Verify that every circuit fits within the Protocol v6 verifying-key wire
  /// format (`u16`/`u8` fields), returning exact per-circuit overflow details
  /// if any circuit exceeds `65535`.
  pub fn check_vk_wire_limits(&self) -> Result<(), String> {
    stark_key::check_wire_limits(&self.system, Some(&self.names))
  }

  /// Horizontal vectorization lane count for circuit `ci` (`1` for scalar
  /// chips, function groups, fixed tables, and ROM circuits; `K >= 2` for
  /// `K`-lane horizontally vectorized function chips).
  pub fn circuit_lanes(&self, ci: usize) -> usize {
    self.circuit_lanes.get(ci).copied().unwrap_or(1)
  }

  fn with_memory_policy(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    segmented_memory: bool,
    rom_layout: RomLayout,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, segmented_memory, rom_layout, None, true)
  }

  fn build(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    segmented_memory: bool,
    rom_layout: RomLayout,
    device: Option<i32>,
    floor: bool,
  ) -> Result<Self, String> {
    Self::build_with_policy(
      plan,
      parameters,
      segmented_memory,
      rom_layout,
      device,
      floor,
      LookupGroupPolicy::FftDominance,
    )
  }

  fn build_with_policy(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    segmented_memory: bool,
    rom_layout: RomLayout,
    device: Option<i32>,
    floor: bool,
    lookup_group_policy: LookupGroupPolicy,
  ) -> Result<Self, String> {
    Self::build_with_fri(
      plan,
      parameters.commitment(),
      parameters.fri(),
      segmented_memory,
      rom_layout,
      device,
      floor.then_some(stark_key::security::ShapeLimits::BINARY),
      lookup_group_policy,
    )
  }

  fn build_with_fri(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    commitment: CommitmentParameters,
    fri: FriParameters,
    segmented_memory: bool,
    rom_layout: RomLayout,
    device: Option<i32>,
    floor: Option<stark_key::security::ShapeLimits>,
    lookup_group_policy: LookupGroupPolicy,
  ) -> Result<Self, String> {
    let gpu_lookup_only = device_lookups()?;
    #[allow(unused_mut)]
    let mut backend = Self::assemble_with_fri(
      plan,
      commitment,
      fri,
      segmented_memory,
      rom_layout,
      device,
      gpu_lookup_only,
      floor,
      true,
      lookup_group_policy,
    )?;
    // Only proving backends populate traces; verification ignores this.
    #[cfg(feature = "cuda")]
    {
      backend.device_plans = gpu::DevicePlans::from_env(&backend)?;
      if let Some(plans) = &backend.device_plans {
        eprintln!("[aiur/gpu] {}", plans.summary(&backend));
      }
    }
    Ok(backend)
  }

  #[cfg(all(test, feature = "cuda"))]
  fn build_with_lookup_policy(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    segmented_memory: bool,
    device: Option<i32>,
    gpu_lookup_only: bool,
  ) -> Result<Self, String> {
    Self::assemble(
      plan,
      parameters,
      segmented_memory,
      RomLayout::Vectorized,
      device,
      gpu_lookup_only,
      true,
      true,
    )
  }

  fn assemble(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    segmented_memory: bool,
    rom_layout: RomLayout,
    device: Option<i32>,
    gpu_lookup_only: bool,
    floor: bool,
    commit: bool,
  ) -> Result<Self, String> {
    Self::assemble_with_policy(
      plan,
      parameters,
      segmented_memory,
      rom_layout,
      device,
      gpu_lookup_only,
      floor,
      commit,
      LookupGroupPolicy::FftDominance,
    )
  }

  fn assemble_with_policy(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: Parameters,
    segmented_memory: bool,
    rom_layout: RomLayout,
    device: Option<i32>,
    gpu_lookup_only: bool,
    floor: bool,
    commit: bool,
    lookup_group_policy: LookupGroupPolicy,
  ) -> Result<Self, String> {
    Self::assemble_with_fri(
      plan,
      parameters.commitment(),
      parameters.fri(),
      segmented_memory,
      rom_layout,
      device,
      gpu_lookup_only,
      floor.then_some(stark_key::security::ShapeLimits::BINARY),
      commit,
      lookup_group_policy,
    )
  }

  #[allow(clippy::too_many_arguments)]
  fn assemble_with_fri(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    commitment: CommitmentParameters,
    fri: FriParameters,
    segmented_memory: bool,
    rom_layout: RomLayout,
    device: Option<i32>,
    gpu_lookup_only: bool,
    floor: Option<stark_key::security::ShapeLimits>,
    commit: bool,
    lookup_group_policy: LookupGroupPolicy,
  ) -> Result<Self, String> {
    Self::assemble_with_fri_and_pinning(
      plan,
      commitment,
      fri,
      segmented_memory,
      segmented_memory,
      rom_layout,
      device,
      gpu_lookup_only,
      floor,
      commit,
      lookup_group_policy,
    )
  }

  #[allow(clippy::too_many_arguments)]
  fn assemble_with_fri_and_pinning(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    commitment: CommitmentParameters,
    fri: FriParameters,
    segmented_memory: bool,
    stage_1_pinning: bool,
    rom_layout: RomLayout,
    device: Option<i32>,
    gpu_lookup_only: bool,
    floor: Option<stark_key::security::ShapeLimits>,
    commit: bool,
    lookup_group_policy: LookupGroupPolicy,
  ) -> Result<Self, String> {
    if let Some(shape) = floor {
      stark_key::security::check_with_shape_for_pinning(
        &commitment,
        &fri,
        shape,
        stage_1_pinning,
      )?;
    } else if commitment.cap_height != 0
      || !stark_key::security::LOG_BLOWUP_RANGE.contains(&commitment.log_blowup)
      || fri.num_queries == 0
    {
      return Err(
        "expected cap_height 0, log_blowup in 1..=4 and positive num_queries"
          .into(),
      );
    }
    let parameters = Parameters {
      log_blowup: commitment.log_blowup,
      num_queries: fri.num_queries,
      commit_proof_of_work_bits: fri.commit_proof_of_work_bits,
      query_proof_of_work_bits: fri.query_proof_of_work_bits,
    };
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
    let plan: Shared<'p, TracePlan<'a, B>> = plan.into();
    if plan.program.field.modulus() != Val::ORDER_U64 {
      return Err("multi-stark adapter requires the Goldilocks field".into());
    }
    let rom = rom::Rom::new(&plan, rom_layout);
    let mut inputs = vec![];
    let mut names = vec![];
    let placements = grouping::build(&plan, &rom, &mut inputs, &mut names)?;
    let function_circuits = inputs.len();
    let min_table_height = if fri.log_final_poly_len > 0 {
      1usize << (fri.log_final_poly_len + 1)
    } else {
      0
    };
    let tables = tables::fixed_tables(
      &plan,
      &mut inputs,
      &mut names,
      parameters.log_blowup,
      commit,
      min_table_height,
      false,
    )?;
    rom.append_circuits(&mut inputs, &mut names, segmented_memory)?;
    let (system, key) = if commit {
      build_system_with_fri(
        inputs,
        &names,
        commitment,
        fri,
        device,
        lookup_group_policy,
        stage_1_pinning,
      )?
    } else {
      let config = GoldilocksBlake3V6Config::with_device(
        commitment,
        fri,
        FriBatching::Tensor,
        device,
      )
      .with_stage_1_pinning(stage_1_pinning);
      let config = apply_default_cuda_lde_storage(config, device);
      let (mut system, key) = Self::compile_system_without_commit(
        config,
        inputs,
        function_circuits..function_circuits + tables.len(),
        &tables,
      )?;
      let blowup = 1usize << parameters.log_blowup;
      let ext_degree =
        multi_stark::system::extension_params::<GoldilocksBlake3V6Config>()
          .degree;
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
      system.vk_digest = compute_vk_digest::<Val, ExtVal3>(&system.circuits);
      (with_row_budget(system), key)
    };
    let lookup_plans = if commit {
      system
        .circuits
        .iter()
        .map(|circuit| witness::LookupPlan::compile(&circuit.graph))
        .collect::<Result<_, _>>()?
    } else {
      vec![]
    };
    let member_lookup_plans = if commit {
      witness::compile_member_lookup_plans(&placements, &system.circuits)?
    } else {
      vec![]
    };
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
    let backend = Self {
      id: NEXT_BACKEND_ID.fetch_add(1, Ordering::Relaxed),
      plan,
      preparation_identity: std::sync::Arc::new(()),
      system,
      admission: std::sync::Arc::new(std::sync::OnceLock::new()),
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
      fri_parameters: fri,
      lookup_group_policy,
      segmented_memory,
      gpu_lookup_only,
      committed: commit,
      host_workspace_bytes: None,
      host_ram_limit_bytes: None,
      #[cfg(feature = "cuda")]
      device: device.unwrap_or_else(|| {
        std::env::var("MULTI_STARK_CUDA_DEVICE")
          .ok()
          .and_then(|v| v.parse().ok())
          .unwrap_or(0)
      }),
      #[cfg(feature = "cuda")]
      device_plans: None,
    };
    Ok(backend)
  }

  /// Compile constraint graphs and derive circuit metadata identically to
  /// [`System::new`], skipping preprocessed fixed-table PCS commitment.
  fn compile_system_without_commit(
    config: GoldilocksBlake3V6Config,
    inputs: Vec<CircuitInputs<Val>>,
    table_range: std::ops::Range<usize>,
    tables: &[tables::FixedTable],
  ) -> Result<
    (System<GoldilocksBlake3V6Config>, ProverKey<GoldilocksBlake3V6Config>),
    String,
  > {
    use multi_stark::{
      config::ProofConfig,
      lookup::{
        MAX_LOOKUP_GROUP, logup_constraint_count, logup_max_degree,
        num_publics, stage2_width,
      },
      system::{Circuit, extension_params},
    };
    let params = extension_params::<GoldilocksBlake3V6Config>();
    let d = params.degree;
    let mut circuits = Vec::with_capacity(inputs.len());
    let mut preprocessed_indices = Vec::with_capacity(inputs.len());
    for (i, mut input) in inputs.into_iter().enumerate() {
      let num_lookups = input.lookups.len();
      let group_size = input.lookup_group_size.max(1);
      if group_size > MAX_LOOKUP_GROUP {
        return Err(format!(
          "circuit {i}: lookup_group_size {group_size} exceeds MAX_LOOKUP_GROUP"
        ));
      }
      input.lookup_group_size = group_size;
      let (preprocessed_width, preprocessed_height) =
        if table_range.contains(&i) {
          let table = &tables[i - table_range.start];
          (table.preprocessed_width, table.height)
        } else {
          (
            input.preprocessed.as_ref().map_or(0, Matrix::width),
            input.preprocessed.as_ref().map_or(0, Matrix::height),
          )
        };
      let s2_width = stage2_width(num_lookups, group_size, d);
      let n_publics = num_publics(d);
      let graph = input.compile_graph(&params).map_err(|e| {
        format!("circuit {i}: constraint compilation failed: {e:?}")
      })?;
      let constraint_count =
        graph.zeros.len() + logup_constraint_count(num_lookups, group_size, d);
      let max_constraint_degree =
        (graph.max_constraint_degree.max(logup_max_degree(&graph, group_size)))
          as usize;
      let circuit = Circuit {
        graph,
        main_width: input.main_width,
        preprocessed: None,
        preprocessed_width,
        preprocessed_height,
        num_lookups,
        stage_2_width: s2_width,
        num_publics: n_publics,
        lookup_group_size: group_size,
        constraint_count,
        max_constraint_degree,
      };
      if circuit.quotient_degree() > config.max_quotient_degree() {
        return Err(format!(
          "circuit {i}: constraint degree {} needs quotient degree {}, but PCS supports {}",
          circuit.max_constraint_degree(),
          circuit.quotient_degree(),
          config.max_quotient_degree(),
        ));
      }
      preprocessed_indices.push(None);
      circuits.push(circuit);
    }
    let vk_digest = compute_vk_digest::<Val, ExtVal3>(&circuits);
    let system = System {
      config,
      circuits,
      preprocessed_commit: None,
      preprocessed_indices,
      vk_digest,
      vk_digest_64: [0u8; 64],
    };
    Ok((system, ProverKey { preprocessed_data: None }))
  }

  /// The most shards a batch may have
  /// ([`stark_key::admission::MAX_BATCH_SHARDS`]).
  pub const MAX_SHARDS: usize = 1 << 16;

  /// The row budgets of a pinned system ([`stark_key::admission::row_budget`]):
  /// the largest sums of trace heights, and of trace heights times lookups,
  /// over the pairs (shard, active circuit) of a batch at which the rounds of
  /// the pinned verifier stay within the per-query budget. Every verifier
  /// rejects a batch over them, so the prover never plans one. `None` for an
  /// unpinned system, whose batches have one shard.
  pub fn row_budget(&self) -> Option<BatchRowBudget> {
    self.system.config.batch_row_budget()
  }

  /// The row sums `(Σ 2^k, Σ 2^k · lookups)` of a batch of `shards` shards
  /// that slices every circuit of height `heights[ci]` into pieces of at most
  /// `rows` rows, each padded to a power of two, and repeats every fixed
  /// table in every shard. Exact for power-of-two heights and `rows`, an
  /// upper bound otherwise.
  pub(super) fn planned_row_sums(
    &self,
    heights: &[usize],
    rows: usize,
    shards: usize,
  ) -> (u128, u128) {
    let rows = rows.max(1);
    heights.iter().zip(&self.system.circuits).fold(
      (0u128, 0u128),
      |(total, lookups), (&height, circuit)| {
        let sum = if circuit.preprocessed_height != 0 {
          circuit.preprocessed_height as u128 * shards as u128
        } else if height == 0 {
          0
        } else {
          height.min(rows).next_power_of_two() as u128
            * height.div_ceil(rows) as u128
        };
        (
          total.saturating_add(sum),
          lookups.saturating_add(
            sum.saturating_mul(circuit.graph.lookups.len() as u128),
          ),
        )
      },
    )
  }

  /// Whether a planned batch ([`Self::planned_row_sums`]) has at most
  /// [`Self::MAX_SHARDS`] shards and is within the system's row budgets
  /// ([`Self::row_budget`]).
  pub(super) fn plan_within_budget(
    &self,
    heights: &[usize],
    rows: usize,
    shards: usize,
  ) -> bool {
    shards <= Self::MAX_SHARDS
      && self.unpinned_shards(shards).is_ok()
      && self.row_budget().is_none_or(|budget| {
        let (total, lookups) = self.planned_row_sums(heights, rows, shards);
        total <= budget.rows && lookups <= budget.lookup_rows
      })
  }

  /// The rule for `shards` shards of an unpinned system
  /// ([`stark_key::security::check_unpinned_batch`]); any number for a
  /// pinned one.
  pub(super) fn unpinned_shards(&self, shards: usize) -> Result<(), String> {
    if self.system.config.stage_1_pinning() {
      return Ok(());
    }
    stark_key::security::check_unpinned_batch(
      &self.system.circuits,
      &self.parameters.commitment(),
      &self.fri_parameters,
      shards,
    )
  }

  /// Whether batches of shards with these `(active, log_degrees)` shapes are
  /// within the system's row budgets ([`Self::row_budget`]).
  pub(super) fn shapes_within_budget<'h>(
    &self,
    shapes: impl IntoIterator<Item = (&'h [bool], &'h [u8])>,
  ) -> Result<(), String> {
    let Some(budget) = self.row_budget() else {
      return Ok(());
    };
    let (total, lookups) =
      stark_key::admission::row_sums(&self.system.circuits, shapes);
    if total > budget.rows || lookups > budget.lookup_rows {
      return Err(format!(
        "batch exceeds the key's row budget: rows {total} (budget {}), \
         lookup rows {lookups} (budget {})",
        budget.rows, budget.lookup_rows
      ));
    }
    Ok(())
  }

  fn require_committed(&self) -> Result<(), String> {
    if !self.committed {
      return Err(
        "statistics/planning backend has no preprocessed commitment".into(),
      );
    }
    Ok(())
  }

  pub const fn parameters(&self) -> Parameters {
    self.parameters
  }

  pub const fn system(&self) -> &System<GoldilocksBlake3V6Config> {
    &self.system
  }

  /// Enable or disable disk-backed LDE spilling on this backend's `multi-stark`
  /// PCS configuration. Proofs produced with spilling enabled are byte-identical
  /// to in-memory proofs and temporary files are unlinked on creation on Unix.
  pub fn set_spill_dir(&mut self, dir: Option<std::path::PathBuf>) {
    let config = std::mem::replace(
      &mut self.system.config,
      self.parameters.config(None, false),
    );
    self.system.config = match dir {
      Some(dir) => config.with_disk_spill(dir),
      None => config.without_disk_spill(),
    };
  }

  pub fn spill_dir(&self) -> Option<&std::path::Path> {
    self.system.config.spill_dir()
  }

  /// Bound prover-side host caches (`HostTraceCache`, batch-wide Stage-1
  /// retained Merkle trees) against the caller's host workspace budget
  /// (e.g. `HostBudget.workspace` respecting `--max-ram`).
  pub fn set_host_workspace_bytes(&mut self, bytes: Option<u64>) {
    self.host_workspace_bytes = bytes;
  }

  pub const fn host_workspace_bytes(&self) -> Option<u64> {
    self.host_workspace_bytes
  }

  /// Record the process-wide host RAM limit (`--max-ram`) so adaptive prover
  /// caches (such as Stage-1 retained Merkle trees) expand when live OS
  /// `VmRSS` has headroom and throttle cleanly under memory pressure.
  pub fn set_host_ram_limit_bytes(&mut self, bytes: Option<u64>) {
    self.host_ram_limit_bytes = bytes;
  }

  pub const fn host_ram_limit_bytes(&self) -> Option<u64> {
    self.host_ram_limit_bytes
  }

  pub const fn rom_layout(&self) -> RomLayout {
    self.rom.layout
  }

  pub const fn lookup_group_policy(&self) -> LookupGroupPolicy {
    self.lookup_group_policy
  }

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

  /// The public claim `[CALL, entry, args…, output…]`. A recursive entry's
  /// claim also carries a depth word, which `args` must end with
  /// ([`TracePlan::public_args`] gives the recorded one); the depth pass's
  /// soundness holds for every value.
  pub fn claim(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
  ) -> Result<Vec<Val>, String> {
    let id = self.plan.program.entry(entry)?.function;
    let chip = &self.plan.artifact.chips[self.plan.members[id]];
    let (inputs, depth) = self.plan.entry_args(id, args);
    self.plan.program.inputs[id].validate(inputs, self.plan.program.field)?;
    self.plan.program.outputs[id].validate(output, self.plan.program.field)?;
    if chip.depth.column.is_some() && depth.is_none() {
      return Err(format!(
        "{entry} is recursive: its public claim needs a depth word after its arguments"
      ));
    }
    Ok(
      [CALL, self.plan.callables[&chip.name] as u64]
        .into_iter()
        .map(Val::from_u64)
        .chain(inputs.iter().copied().map(B::into_stark))
        .chain(depth.map(B::into_stark))
        .chain(output.iter().copied().map(B::into_stark))
        .collect(),
    )
  }

  /// Convert populated function rows, copy fixed-table/ROM counts from the
  /// execution record, then evaluate the lookup prefix. Zero padding emits
  /// no demands, so the recorded counts need no adjustment.
  /// This validates shapes and recorded counts. Use TracePlan::check
  /// for row diagnostics; the proof enforces equations and lookup balance.
  pub fn witness(
    &self,
    record: &Execution<B>,
    trace: &Trace<B::Element>,
  ) -> Result<SystemWitness<Val>, String> {
    self.require_committed()?;
    self.plan.validate_record(record)?;
    if trace.matrices.len() != self.plan.artifact.chips.len() {
      return Err("trace matrix count mismatch".into());
    }
    let table_counts = self.auxiliary_counts(record, &trace.ranges)?;
    let traces = self.convert_traces(record, trace, &table_counts)?;
    let (active, degrees) = self.trace_shape(&traces)?;
    self.check_shape(&active, &degrees)?;
    Ok(self.witness_from_main(traces))
  }

  #[cfg(test)]
  /// Build a stage-one witness with empty lookup buffers when only the
  /// stage-one commitment header is needed (for example, round one of a
  /// regenerated batch where `Stage1` is dropped immediately after hashing its
  /// header).
  fn header_only_witness_from_main(
    &self,
    traces: Vec<RowMajorMatrix<Val>>,
  ) -> SystemWitness<Val> {
    let lookups = (0..traces.len())
      .map(|_| multi_stark::lookup::LookupValues::builder(0, &[]).finish())
      .collect();
    SystemWitness { traces, lookups }
  }

  /// With `gpu_lookup_only` (`AIUR_TRACE_ONLY_LOOKUPS=1`), emit shape-only
  /// lookup witnesses and let multi-stark derive lookup messages from the
  /// committed stage-one trace (supported on both CUDA and CPU). Otherwise
  /// build materialized host lookup buffers via the compiled lookup plans.
  fn witness_from_main(
    &self,
    traces: Vec<RowMajorMatrix<Val>>,
  ) -> SystemWitness<Val> {
    #[cfg(feature = "trace-profile")]
    let _profile = profile::Span::new(
      "shard_lookups",
      traces.iter().map(|t| t.values.len()).sum(),
    );
    if self.gpu_lookup_only {
      let lookups = traces
        .iter()
        .zip(&self.system.circuits)
        .map(|(trace, circuit)| {
          let widths: Vec<_> =
            circuit.graph.lookups.iter().map(|l| l.args.len()).collect();
          multi_stark::lookup::LookupValues::shape_only(trace.height(), &widths)
        })
        .collect();
      SystemWitness { traces, lookups }
    } else {
      // This adapter, which the Lean proofs do not cover, accepts only
      // row-local lookup expressions.
      // Reuse its compiled writer after slicing, just as in fused generation,
      // instead of serially interpreting the full graph for every padded row.
      #[cfg(feature = "parallel")]
      let lookups = traces
        .par_iter()
        .enumerate()
        .map(|(ci, trace)| self.auxiliary_lookups(ci, trace))
        .collect();
      #[cfg(not(feature = "parallel"))]
      let lookups = traces
        .iter()
        .enumerate()
        .map(|(ci, trace)| self.auxiliary_lookups(ci, trace))
        .collect();
      SystemWitness { traces, lookups }
    }
  }

  /// Fixed-table counts: execution's uses of each map, plus population's
  /// uses of the depth range tables (`ranges`), which execution never calls.
  fn auxiliary_counts(
    &self,
    record: &Execution<B>,
    ranges: &RangeCounts,
  ) -> Result<Vec<Vec<u64>>, String> {
    let program = &self.plan.program.program;
    let counts = |mi: usize| {
      let map = record.queries.tables[program.functions.len() + mi]
        .static_map
        .as_ref()
        .ok_or("missing fixed-table record")?;
      if map.counts.iter().any(|&count| count >= Val::ORDER_U64) {
        return Err("table count reaches field characteristic".into());
      }
      Ok::<_, String>(map.counts.to_vec())
    };
    #[cfg(feature = "parallel")]
    let table_counts = (0..program.maps.len())
      .into_par_iter()
      .map(counts)
      .collect::<Result<_, _>>()?;
    #[cfg(not(feature = "parallel"))]
    let table_counts =
      (0..program.maps.len()).map(counts).collect::<Result<_, _>>()?;
    let mut table_counts: Vec<Vec<u64>> = table_counts;
    self.add_range_counts(&mut table_counts, ranges)?;
    if record.memory.iter().any(|entry| entry.multiplicity >= Val::ORDER_U64) {
      return Err("ROM count reaches field characteristic".into());
    }
    Ok(table_counts)
  }

  /// Adds the depth range tables' uses `ranges` to fixed-table counts
  /// `table_counts`, as [`Self::auxiliary_counts`] lays them out.
  fn add_range_counts(
    &self,
    table_counts: &mut [Vec<u64>],
    ranges: &RangeCounts,
  ) -> Result<(), String> {
    let functions = self.plan.program.program.functions.len();
    for (table, range) in self.plan.depth.tables.iter().enumerate() {
      let uses = ranges.table(table);
      let counts = &mut table_counts[range.map - functions];
      if uses.len() > counts.len() {
        return Err("depth range counts exceed their table".into());
      }
      for (count, &n) in counts.iter_mut().zip(uses) {
        *count = count
          .checked_add(n)
          .filter(|&c| c < Val::ORDER_U64)
          .ok_or("table count reaches field characteristic")?;
      }
    }
    Ok(())
  }

  fn convert_traces(
    &self,
    record: &Execution<B>,
    trace: &Trace<B::Element>,
    table_counts: &[Vec<u64>],
  ) -> Result<Vec<RowMajorMatrix<Val>>, String> {
    let mut heights = vec![0usize; self.members.len()];
    for (ci, matrix) in trace.matrices.iter().enumerate() {
      let placement = &self.placements[ci];
      let n = &mut heights[placement.circuit];
      let height = if placement.grouped || placement.lanes > 1 {
        matrix.unpadded_height.div_ceil(placement.lanes)
      } else {
        matrix.height
      };
      *n = n.checked_add(height).ok_or("group height overflow")?;
    }
    let mut traces = heights
      .iter()
      .enumerate()
      .map(|(ci, &height)| {
        let padded = if height == 0 {
          0
        } else {
          height.checked_next_power_of_two().ok_or("group height overflow")?
        };
        let width = self.system.circuits[ci].main_width;
        Ok(RowMajorMatrix::new(
          Val::zero_vec(
            padded.checked_mul(width).ok_or("group trace size overflow")?,
          ),
          width,
        ))
      })
      .collect::<Result<Vec<_>, String>>()?;
    let mut cursors = vec![0usize; self.members.len()];
    for (ci, (chip, matrix)) in
      self.plan.artifact.chips.iter().zip(&trace.matrices).enumerate()
    {
      if matrix.chip != chip.name
        || matrix.width != chip.width
        || matrix.unpadded_height > matrix.height
        || matrix.height.checked_mul(matrix.width) != Some(matrix.values.len())
        || matrix.multiplicities.len() != matrix.height
        || (matrix.height != 0 && !matrix.height.is_power_of_two())
        || matrix.values.iter().any(|&x| !self.plan.program.field.valid(x))
        || matrix.multiplicities.iter().any(|&x| x >= Val::ORDER_U64)
      {
        return Err(format!("{}: malformed STARK trace", chip.name));
      }
      let placement = &self.placements[ci];
      let output = &mut traces[placement.circuit];
      let width = output.width;
      for r in 0..matrix.height {
        let row = matrix.row(r);
        let active = row[chip.activation];
        if active != self.plan.program.field.zero()
          && active != self.plan.program.field.one()
        {
          return Err("non-boolean row activation".into());
        }
        if active == self.plan.program.field.zero()
          && matrix.multiplicities[r] != 0
        {
          return Err("inactive row provides a claim".into());
        }
        if r >= matrix.unpadded_height {
          if row.iter().any(|&x| x != self.plan.program.field.zero())
            || matrix.multiplicities[r] != 0
          {
            return Err("nonzero trace padding".into());
          }
          continue;
        }
        if active != self.plan.program.field.one() {
          return Err("inactive real row".into());
        }
        let cursor = &mut cursors[placement.circuit];
        if placement.lanes == 1 {
          let dest = &mut output.values[*cursor * width..(*cursor + 1) * width];
          for (&column, &value) in placement.columns.iter().zip(row) {
            dest[column] = B::into_stark(value);
          }
          placement.finish(dest, matrix.multiplicities[r]);
        } else {
          let lanes = placement.lanes;
          let lane_width = chip.width;
          let phys = *cursor / lanes;
          let lane = *cursor % lanes;
          let dest = &mut output.values[phys * width..(phys + 1) * width];
          let lane_offset = lane * lane_width;
          for (&column, &value) in placement.columns.iter().zip(row) {
            dest[lane_offset + column] = B::into_stark(value);
          }
          placement.finish_lane(
            dest,
            lane,
            lane_width,
            matrix.multiplicities[r],
          );
        }
        *cursor += 1;
      }
    }
    for table in &self.tables {
      traces.push(table.witness(table_counts));
    }
    for i in 0..self.rom.circuit_count() {
      traces.push(self.rom.witness(record, i, None)?);
    }
    Ok(traces)
  }

  fn trace_shape(
    &self,
    traces: &[RowMajorMatrix<Val>],
  ) -> Result<(Vec<bool>, Vec<u8>), String> {
    self.trace_shape_with(traces, &[])
  }

  /// `device` gives the heights of circuits populated on the GPU, whose host
  /// matrices are empty placeholders.
  fn trace_shape_with(
    &self,
    traces: &[RowMajorMatrix<Val>],
    device: &[Option<usize>],
  ) -> Result<(Vec<bool>, Vec<u8>), String> {
    if traces.len() != self.system.circuits.len() {
      return Err("wrong circuit count".into());
    }
    let mut active = vec![];
    let mut degrees = vec![];
    for (ci, (trace, circuit)) in
      traces.iter().zip(&self.system.circuits).enumerate()
    {
      let height =
        device.get(ci).copied().flatten().unwrap_or_else(|| trace.height());
      if trace.width != circuit.main_width
        || !trace.values.len().is_multiple_of(trace.width)
        || (height != 0 && !height.is_power_of_two())
      {
        return Err("invalid main trace shape".into());
      }
      active.push(height != 0);
      if height != 0 {
        degrees.push(
          u8::try_from(height.ilog2())
            .ok()
            .ok_or("trace height log overflow")?,
        );
      }
    }
    Ok((active, degrees))
  }

  /// Precomputed static admission metrics for this backend's immutable
  /// `self.system.circuits` (computed at most once).
  pub fn admission(&self) -> &batch::SystemAdmission {
    self
      .admission
      .get_or_init(|| batch::analyze_system_admission(&self.system.circuits))
  }

  /// [`check_system_shape`] of this backend's system.
  fn check_shape(&self, active: &[bool], degrees: &[u8]) -> Result<(), String> {
    check_system_shape_with_weights(
      &self.system,
      Some(&self.admission().row_weights),
      active,
      degrees,
    )
  }

  /// Prove an already prepared witness. A malformed witness may produce an
  /// invalid proof; verification, not the witness generator, is authoritative.
  pub fn prove(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    witness: SystemWitness<Val>,
  ) -> Result<Proof, String> {
    self.require_committed()?;
    if self.segmented_memory {
      return Err("segmented memory requires a batch proof".into());
    }
    if self.system.config.stage_1_pinning() {
      return Err("a system with stage-1 pinning is proved in batches".into());
    }
    let claim = self.claim(entry, args, output)?;
    let (active, degrees) = self.trace_shape(&witness.traces)?;
    self.check_shape(&active, &degrees)?;
    if witness.lookups.len() != self.system.circuits.len() {
      return Err("wrong lookup witness count".into());
    }
    Ok(self.system.prove(&self.key, &claim, witness))
  }

  /// Prove directly from stage-one main traces, evaluating lookup messages
  /// lazily per circuit instead of materializing all host lookup buffers upfront.
  pub fn prove_streaming(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    traces: Vec<RowMajorMatrix<Val>>,
  ) -> Result<Proof, String> {
    self.require_committed()?;
    if self.segmented_memory {
      return Err("segmented memory requires a batch proof".into());
    }
    if self.system.config.stage_1_pinning() {
      return Err("a system with stage-1 pinning is proved in batches".into());
    }
    let claim = self.claim(entry, args, output)?;
    let (active, degrees) = self.trace_shape(&traces)?;
    self.check_shape(&active, &degrees)?;
    Ok(self.system.prove_streaming(&self.key, &claim, traces))
  }

  /// Verify using trusted compilation and the public call alone, enforcing
  /// the default proved `htensor` cap. No execution record, hints, witness
  /// matrices or prover-supplied table data are read.
  pub fn verify(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    proof: &Proof,
  ) -> Result<(), String> {
    self.verify_with_htensor_cap(
      entry,
      args,
      output,
      proof,
      stark_key::security::DEFAULT_HTENSOR_CAP,
    )
  }

  /// Verify a single-shard proof with an explicit `htensor` volume cap
  /// (`2^(kCol + kOpen) * 2^logMaxHeight <= max_htensor_volume`).
  pub fn verify_with_htensor_cap(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    proof: &Proof,
    max_htensor_volume: u128,
  ) -> Result<(), String> {
    self.require_committed()?;
    if self.segmented_memory {
      return Err("segmented memory requires a batch proof".into());
    }
    let claim = self.claim(entry, args, output)?;
    self.check_shape(&proof.active, &proof.log_degrees)?;
    stark_key::security::check_shard_htensor_cap(
      &self.system,
      &proof.active,
      &proof.log_degrees,
      self.parameters.log_blowup,
      max_htensor_volume,
    )?;
    self
      .system
      .verify(&claim, proof)
      .map_err(|e| format!("STARK verification failed: {e:?}"))
  }

  /// Export the canonical `stark-key` bytes for any committed Stage-1 pinned
  /// backend (both segmented batch backends and standalone pinned backends such
  /// as [`Self::new_pinned_on_device`]).
  pub fn pinned_verifying_key_bytes(&self) -> Result<Vec<u8>, String> {
    self.require_committed()?;
    if !self.system.config.stage_1_pinning() {
      return Err(
        "backend does not have stage_1_pinning enabled; cannot export production v6 key"
          .into(),
      );
    }
    stark_key::try_to_bytes_named(
      &self.system,
      self.parameters.commitment(),
      self.fri_parameters,
      Some(&self.names),
    )
  }

  /// Prove a 1-shard Stage-1 pinned `BatchProof` (zero `MEMSEG` boundary
  /// messages) directly from stage-one main traces on a standalone pinned
  /// backend ([`Self::new_pinned_on_device`]).
  pub fn prove_one_shard_pinned_streaming(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    traces: Vec<RowMajorMatrix<Val>>,
  ) -> Result<BatchProof, String> {
    self.require_committed()?;
    if self.segmented_memory {
      return Err("segmented memory requires a multi-shard batch proof".into());
    }
    if !self.system.config.stage_1_pinning() {
      return Err(
        "prove_one_shard_pinned_streaming requires stage_1_pinning".into(),
      );
    }
    let claim = self.claim(entry, args, output)?;
    let (active, degrees) = self.trace_shape(&traces)?;
    self.check_shape(&active, &degrees)?;
    let claims = [claim.as_slice()];
    let stage1 = self.system.prove_stage_1_streaming(traces);
    let header = stage1.header(&claims);
    let preamble = multi_stark::batch::BatchPreamble {
      headers: vec![header],
      messages: Vec::new(),
    };
    let pinning = self.system.pinning_transcript(&preamble);
    let retained = [Some(stage1)];
    let pins = self
      .system
      .batch_pins(
        &self.key,
        &preamble,
        pinning.point(),
        &retained,
        |_| -> Result<multi_stark::witness::PreparedWitness<Val>, String> {
          unreachable!("shard 0 is retained")
        },
      )
      .map_err(|e| format!("v6 pinned batch_pins failed: {e}"))?;
    let transcript = pinning.absorb(pins.values());
    let [Some(stage1)] = retained else { unreachable!("shard 0 is retained") };
    let proof = self
      .system
      .prove_batch_shard(&self.key, stage1, &claims, &transcript, &pins, 0)
      .map_err(|e| format!("v6 pinned prove_batch_shard failed: {e:?}"))?;
    Ok(BatchProof { preamble, proofs: vec![proof], pinned: pins.into_values() })
  }

  /// Verify a 1-shard Stage-1 pinned `BatchProof` (zero `MEMSEG` boundary
  /// messages) on a standalone pinned backend ([`Self::new_pinned_on_device`]),
  /// enforcing `check_shape` and `DEFAULT_HTENSOR_CAP`.
  pub fn verify_one_shard_pinned(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    batch: &BatchProof,
  ) -> Result<(), String> {
    self.require_committed()?;
    if self.segmented_memory {
      return Err("segmented memory requires verify_batch".into());
    }
    if !self.system.config.stage_1_pinning() {
      return Err("verify_one_shard_pinned requires stage_1_pinning".into());
    }
    if batch.proofs.len() != 1
      || batch.preamble.headers.len() != 1
      || !batch.preamble.messages.is_empty()
      || batch.pinned.len() != 1
    {
      return Err(
        "v6 pinned standalone proof must have 1 shard, 1 pin table, and no messages"
          .into(),
      );
    }
    let proof = &batch.proofs[0];
    let claim = self.claim(entry, args, output)?;
    self.check_shape(&proof.active, &proof.log_degrees)?;
    stark_key::security::check_shard_htensor_cap(
      &self.system,
      &proof.active,
      &proof.log_degrees,
      self.parameters.log_blowup,
      stark_key::security::DEFAULT_HTENSOR_CAP,
    )?;
    self
      .system
      .verify_one_shard(&[claim.as_slice()], batch)
      .map_err(|e| format!("v6 pinned STARK verification failed: {e:?}"))
  }
}

fn build_claim<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
) -> Result<Vec<Val>, String> {
  let id = plan.program.entry(entry)?.function;
  let chip = &plan.artifact.chips[plan.members[id]];
  let (inputs, depth) = plan.entry_args(id, args);
  plan.program.inputs[id].validate(inputs, plan.program.field)?;
  plan.program.outputs[id].validate(output, plan.program.field)?;
  if chip.depth.column.is_some() && depth.is_none() {
    return Err(format!(
      "{entry} is recursive: its public claim needs a depth word after its arguments"
    ));
  }
  Ok(
    [CALL, plan.callables[&chip.name] as u64]
      .into_iter()
      .map(Val::from_u64)
      .chain(inputs.iter().copied().map(B::into_stark))
      .chain(depth.map(B::into_stark))
      .chain(output.iter().copied().map(B::into_stark))
      .collect(),
  )
}

fn auxiliary_counts_for<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  record: &Execution<B>,
  ranges: &RangeCounts,
) -> Result<Vec<Vec<u64>>, String> {
  let program = &plan.program.program;
  let counts = |mi: usize| {
    let map = record.queries.tables[program.functions.len() + mi]
      .static_map
      .as_ref()
      .ok_or("missing fixed-table record")?;
    if map.counts.iter().any(|&count| count >= Val::ORDER_U64) {
      return Err("table count reaches field characteristic".into());
    }
    Ok::<_, String>(map.counts.to_vec())
  };
  #[cfg(feature = "parallel")]
  let table_counts = (0..program.maps.len())
    .into_par_iter()
    .map(counts)
    .collect::<Result<_, _>>()?;
  #[cfg(not(feature = "parallel"))]
  let table_counts =
    (0..program.maps.len()).map(counts).collect::<Result<_, _>>()?;
  let mut table_counts: Vec<Vec<u64>> = table_counts;
  for (table, range) in plan.depth.tables.iter().enumerate() {
    let uses = ranges.table(table);
    let counts = &mut table_counts[range.map - program.functions.len()];
    if uses.len() > counts.len() {
      return Err("depth range counts exceed their table".into());
    }
    for (count, &n) in counts.iter_mut().zip(uses) {
      *count = count
        .checked_add(n)
        .filter(|&c| c < Val::ORDER_U64)
        .ok_or("table count reaches field characteristic")?;
    }
  }
  if record.memory.iter().any(|entry| entry.multiplicity >= Val::ORDER_U64) {
    return Err("ROM count reaches field characteristic".into());
  }
  Ok(table_counts)
}

fn trace_shape_for(
  circuits: &[multi_stark::system::Circuit<Val>],
  traces: &[RowMajorMatrix<Val>],
  device: &[Option<usize>],
) -> Result<(Vec<bool>, Vec<u8>), String> {
  if traces.len() != circuits.len() {
    return Err("wrong circuit count".into());
  }
  let mut active = vec![];
  let mut degrees = vec![];
  for (ci, (trace, circuit)) in traces.iter().zip(circuits).enumerate() {
    let height =
      device.get(ci).copied().flatten().unwrap_or_else(|| trace.height());
    if trace.width != circuit.main_width
      || !trace.values.len().is_multiple_of(trace.width)
      || (height != 0 && !height.is_power_of_two())
    {
      return Err("invalid main trace shape".into());
    }
    active.push(height != 0);
    if height != 0 {
      degrees.push(
        u8::try_from(height.ilog2()).ok().ok_or("trace height log overflow")?,
      );
    }
  }
  Ok((active, degrees))
}

fn check_shape_for_with_weights(
  circuits: &[multi_stark::system::Circuit<Val>],
  row_weights: Option<&[u64]>,
  max_log_degree: usize,
  min_log_degree: usize,
  active: &[bool],
  degrees: &[u8],
) -> Result<(), String> {
  if active.len() != circuits.len() || !active.contains(&true) {
    return Err("invalid circuit activation".into());
  }
  let mut degrees = degrees.iter();
  let mut budget = 1u64; // one public root
  let mut rows = 0u64;
  for (ci, (circuit, &on)) in circuits.iter().zip(active).enumerate() {
    if !on {
      if circuit.preprocessed_height != 0 {
        return Err("inactive fixed table".into());
      }
      continue;
    }
    let log = *degrees.next().ok_or("missing trace height")?;
    if usize::from(log) < min_log_degree {
      return Err(format!(
        "circuit {ci} log degree {log} is below minimum {min_log_degree}"
      ));
    }
    if usize::from(log) > max_log_degree {
      return Err(format!(
        "circuit {ci} log degree {log} exceeds the height cap {max_log_degree}"
      ));
    }
    let height = 1u64 << log;
    if circuit.preprocessed_height != 0
      && circuit.preprocessed_height as u64 != height
    {
      return Err("fixed table height mismatch".into());
    }
    let weight = match row_weights {
      Some(weights) => weights[ci],
      None => batch::circuit_row_weight(circuit),
    };
    rows = height
      .checked_mul(weight)
      .and_then(|w| rows.checked_add(w))
      .filter(|&r| r <= MAX_BATCH_ROWS)
      .ok_or("trace rows exceed the batch row bound (2^39)")?;
    budget = height
      .checked_mul(circuit.num_lookups.max(1) as u64)
      .and_then(|n| budget.checked_add(n))
      .filter(|&n| n < Val::ORDER_U64)
      .ok_or("lookup count reaches field characteristic")?;
  }
  if degrees.next().is_some() {
    return Err("extra trace heights".into());
  }
  Ok(())
}

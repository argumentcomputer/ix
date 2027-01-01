//! Pure Protocol `v7` (`F9 00`: `Goldilocks^5`, `BLAKE2b-512`, mandatory
//! `stage_1_pinning = true`, `FriBatching::Tensor`) CPU + CUDA prover and
//! verifier backend for `ix-tiling-v2-layout-1` (`Hop 2.5` narrow-tiling
//! shrinker).
//!
//! Reuses [`Tiling2Layout`], [`Tiling2FixedMatrices`], [`Tiling2ClaimShape`],
//! and Rayon-parallel witness packing ([`pack_tiling2_witness_parallel`]) from
//! [`crate::tiling2_backend`] verbatim, swapping only the PCS / commitment /
//! transcript layer to `multi-stark`'s `GoldilocksBlake2b512V7Config` (CPU)
//! and `#[cfg(feature = "cuda")]` `CudaGoldilocksV7Config` (GPU).
//!
//! Emits canonical:
//! - dense layout-8 verifying keys (`stark_verifier::v7::v7_vk_to_bytes`) whose
//!   64-byte `BLAKE2b-512` digest (`Blake2bDomain::V7VerifyingKey`) matches
//!   `V7System::vk_digest_64()`, `MultiStark.V7.PureVerifierV7`, and
//!   `whir_prover::decode_v7_key_bytes` bit-for-bit;
//! - 1-shard bincode `PinnedBatchProof` bytes (`BatchProof::to_bytes()`),
//!   canonical bincode `Vec<Vec<Val>>` claims bytes, and 141-byte `F9 00 00 06`
//!   framed envelopes verifiable directly by:
//!   - `multi-stark` (`System::verify_batch`),
//!   - `whir_prover::verify_v7_batch_ref` (`Hop 3` `CoreChipAir` v2 parity),
//!   - Pure-Lean `stark-export verify-v7` (`PureVerifierV7`).

use crate::{
  tiling2_backend::{
    ArcMatrixGenerator, BuiltTiling2Inputs, DEFAULT_TILING2_LOOKUP_GROUP_SIZE,
    Tiling2ClaimShape, Tiling2FixedMatrices, Tiling2Layout,
    build_tiling2_circuit_inputs, check_all_preprocessed_active,
    compute_tiling2_target_heights, pack_tiling2_witness_parallel,
    release_fixed_witness_tables,
  },
  v7::{
    V7_HEADER_LEN, V7_INNER_LB4_PARAMS, V7EnvelopeHeader, check_cdhz25_params,
  },
};
use aiur::{
  Execution,
  field::NativeField,
  trace::{
    Trace, TracePlan,
    stark::{V7BatchProof, V7Parameters, decode_v7_batch_proof},
  },
};
use multi_stark::{
  batch::{BatchPreamble, BatchProof},
  config::{BatchRowBudget, ProofConfig, ProtocolVersion},
  graph::Node,
  lookup::{logup_max_degree, stage2_width},
  p3_adapter::domain_blake2b::Blake2bDomain,
  p3_field::{PrimeCharacteristicRing, PrimeField64, TwoAdicField},
  p3_matrix::dense::RowMajorMatrix,
  pinning::BatchPins,
  system::{
    Circuit, ProverKey, SharedCircuitInputs, System, compute_vk_digest_v7,
    extension_params,
  },
  traits::Pcs,
  types::{ExtVal5, GoldilocksBlake2b512V7Config, Val},
  witness::{PreparedWitness, TraceSource},
};
use stark_key::{
  admission::{FIXED_ITEMS, MIN_MESSAGE_LEN},
  security::{
    EXTENSION_DEGREE_V7, ShardTensorMetrics, check_v7_linear_tensor_cap,
    check_v7_shard_linear_tensor_cap, tensor_num_challenges,
    v7_linear_tensor_cap, v7_max_log_degree,
  },
};
use stark_verifier::v7::{v7_vk_from_bytes_unchecked, v7_vk_to_bytes};
use std::{collections::BTreeMap, path::PathBuf, sync::Arc};
use whir_prover::{
  decode_v7_key_bytes, decode_v7_pinned_batch_proof,
  field_ext5::{Val as WhirVal, bytes_to_digest64, digest64_to_bytes},
  v7_wire::v7_fold_schedule,
  verify_v7_batch_ref,
};

/// Canonical Pure Protocol `v7` `Hop 2.5` parameters:
/// `(lb=4, q=142, mla=4, lfp=8, qpow=28, cpow=0)`, `stage_1_pinning = true`.
pub const TILING2_V7_DEFAULT_PARAMS: V7Parameters = V7_INNER_LB4_PARAMS;

/// `⌊3 p⁵ / (4 · 2^261)⌋` for Goldilocks (`Ix.Cert.Security.Security128PqAudit`).
const V7_ROUND_BUDGET: u128 = 432_345_563_724_251_136;

/// Worst-case Protocol `v7` Johnson list pair count `C(14, 2) = 91`.
const V7_MAX_PINNED_PAIRS: u128 = 14 * 13 / 2;

/// Goldilocks batch row bound (`2^39`).
const MAX_BATCH_ROWS: u64 = 1u64 << 39;

/// Production `Hop3RamLayout::new(true)` limits in `whir-prover`'s
/// `CoreChipAir` v2 (`hop3_v7_aggr_air.rs:358-360`).
pub const HOP3_MAX_CIRC: usize = 32;
pub const HOP3_MAX_NODES: usize = 4_096;
pub const HOP3_MAX_CONSTS: usize = 512;
pub const HOP3_MAX_ZEROS: usize = 1_024;
pub const HOP3_MAX_LOOKUPS: usize = 512;
pub const HOP3_MAX_LKP_ARGS: usize = 2_048;
pub const HOP3_MAX_CLAIMS: usize = 128;
pub const HOP3_MAX_CLAIM_VALS: usize = 512;
pub const HOP3_MAX_PINNED: usize = 2_048;
pub const HOP3_MAX_MATS: usize = 96;
pub const HOP3_MAX_CLAIMED: usize = 4_096;
pub const HOP3_MAX_WIDTH: usize = 512;
pub const HOP3_MAX_OPEN: usize = 256;
pub const HOP3_MAX_FINAL_POLY: usize = 256;
pub const HOP3_MAX_QUERIES: usize = 200;
pub const HOP3_MAX_FRI_ROUNDS: usize = 12;
pub const HOP3_MAX_LEAF_VALS: usize = 1_024;
/// Dynamic per-proof pruned Merkle DAG node cap (`unique_leaves + merges <= 4,096`)
/// enforced inside `Hop 3` `CoreChipAir` v2 (`hop3_v7_aggr_air.rs:360,4947-4995`).
pub const HOP3_MAX_DAG_NODES: usize = 4_096;

// ════════════════════════════════════════════════════════════════════════════
// Canonical Protocol v7 claims codec & digest helpers
// ════════════════════════════════════════════════════════════════════════════

/// Encode narrow claim rows as canonical bincode fixed-int LE `Vec<Vec<Val>>`
/// (`stark_verifier::claims_bytes` / `PureVerifierV7.decodeClaims`).
pub fn encode_v7_claims_bytes(claims: &[Vec<Val>]) -> Vec<u8> {
  stark_verifier::claims_bytes(claims)
}

/// Strictly decode canonical bincode fixed-int LE `Vec<Vec<Val>>` claims,
/// enforcing canonical Goldilocks values (`< Val::ORDER_U64`), non-empty claim
/// count, and exact EOF.
pub fn decode_v7_claims_bytes(bytes: &[u8]) -> Result<Vec<Vec<Val>>, String> {
  let mut pos = 0usize;
  let read_u64 = |pos: &mut usize| -> Result<u64, String> {
    let end = pos.checked_add(8).ok_or("v7 claims offset overflow")?;
    let slice = bytes
      .get(*pos..end)
      .ok_or_else(|| format!("v7 claims truncated at byte offset {}", *pos))?;
    *pos = end;
    Ok(u64::from_le_bytes(slice.try_into().expect("8 bytes")))
  };
  let n_claims = usize::try_from(read_u64(&mut pos)?)
    .map_err(|e| format!("v7 claims count overflow: {e}"))?;
  if n_claims == 0 {
    return Err("v7 claims must contain at least one claim row".into());
  }
  if n_claims > 65_536 {
    return Err(format!("v7 claims count {n_claims} exceeds cap 65536"));
  }
  let mut out = Vec::with_capacity(n_claims);
  for ri in 0..n_claims {
    let row_len = usize::try_from(read_u64(&mut pos)?)
      .map_err(|e| format!("v7 claims[{ri}] length overflow: {e}"))?;
    if row_len > 65_536 {
      return Err(format!(
        "v7 claims[{ri}] length {row_len} exceeds cap 65536"
      ));
    }
    let mut row = Vec::with_capacity(row_len);
    for ci in 0..row_len {
      let raw = read_u64(&mut pos)?;
      if raw >= Val::ORDER_U64 {
        return Err(format!(
          "v7 claims[{ri}][{ci}] = {raw} reaches Goldilocks modulus"
        ));
      }
      row.push(Val::from_u64(raw));
    }
    out.push(row);
  }
  if pos != bytes.len() {
    return Err(format!(
      "v7 claims has {} trailing byte(s)",
      bytes.len() - pos
    ));
  }
  Ok(out)
}

/// Compute canonical framed 64-byte `v7ClaimDigest64` (`Blake2bDomain::V7Claim`,
/// `"ix/v7/claim/dig\0"`, over `u64le(claims.len()) || concat_row (u64le(row.len()) ||
/// concat_v u64le(v))`), matching `MultiStark.V7.PureVerifierV7.v7ClaimDigest64`
/// and `whir_prover::v7_claim_digest_64_from_claims` bit-for-bit.
pub fn v7_claim_digest_64(claims: &[Vec<Val>]) -> [u8; 64] {
  stark_verifier::v7::v7_claim_digest_64(claims)
}

// ════════════════════════════════════════════════════════════════════════════
// Configuration, VK statistics (`Hop3RamLayout`), and witness input enum
// ════════════════════════════════════════════════════════════════════════════

/// Configuration for preparing a [`Tiling2V7Prover`] (CPU or CUDA).
#[derive(Clone, Debug)]
pub struct Tiling2V7Config {
  pub params: V7Parameters,
  /// LogUp lookup grouping factor (default `3`, matching
  /// [`DEFAULT_TILING2_LOOKUP_GROUP_SIZE`], stepped down automatically only if
  /// a circuit would exceed the `2^log_blowup + 1` constraint degree bound).
  pub lookup_group_size: usize,
  /// Optional CUDA device index (`None` selects CPU; `Some(dev)` selects CUDA
  /// device `dev` when built with `--features cuda` and fails closed on CPU
  /// builds).
  pub device: Option<i32>,
  /// Optional NVMe spill directory for CUDA LDE spilling (`set_spill_dir`).
  pub spill_dir: Option<PathBuf>,
  /// Retain the [`ProverKey`] for proving (`false` for verifier-only / VK-only
  /// inspection).
  pub keep_prover_key: bool,
  /// Enforce the contractive 128-bit PQ `CDHZ25` parameter floor
  /// ([`check_cdhz25_params`]). Always `true` in production; may be set `false`
  /// only in fast below-floor unit tests.
  pub enforce_cdhz25_floor: bool,
  /// Align constituent circuit heights to `max_log - k * max_log_arity`.
  /// Disabled by default to avoid unnecessary padding. Both raw and
  /// aligned layouts must fit the selected transparent profile.
  pub align_fri_heights: bool,
}

impl Tiling2V7Config {
  /// Production Pure Protocol `v7` config enforcing `CDHZ25` on CPU.
  pub fn new(params: V7Parameters) -> Self {
    Self {
      params,
      lookup_group_size: DEFAULT_TILING2_LOOKUP_GROUP_SIZE,
      device: None,
      spill_dir: None,
      keep_prover_key: true,
      enforce_cdhz25_floor: true,
      align_fri_heights: false,
    }
  }

  /// Production `Hop 2.5` default (`lb=4, q=142, mla=4, lfp=8, qpow=28`,
  /// `lookup_group_size = 8` for minimal `claimed <= 4096` and 2.5x smaller
  /// Stage-2 LDEs under `lb=4` degree cap `17`) on optional CUDA `device`.
  pub fn hop25_default(device: Option<i32>) -> Self {
    Self {
      device,
      lookup_group_size: multi_stark::lookup::MAX_LOOKUP_GROUP,
      ..Self::new(TILING2_V7_DEFAULT_PARAMS)
    }
  }
}

/// Static verifying-key and 1-shard opening dimension summary checked against
/// `whir-prover`'s `Hop3RamLayout::new(true)` (`CoreChipAir` v2) caps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tiling2V7VkStats {
  pub n_circ: usize,
  pub total_nodes: usize,
  pub total_consts: usize,
  pub total_zeros: usize,
  pub total_lookups: usize,
  pub total_lookup_args: usize,
  pub max_width: usize,
  pub mats: usize,
  pub pinned: usize,
  pub claimed: usize,
  pub max_open: usize,
  /// Maximum opened base-field values at any single LDE height within one MMCS
  /// batch (checked directly against `Hop3RamLayout::max_leaf_vals = 1,024`).
  pub max_leaf_vals: usize,
  /// Sum of opened base-field columns across all 4 batches per query (for
  /// macro-row / proof-size budgeting).
  pub total_opened_cols_per_query: usize,
  pub num_claims: usize,
  pub total_claim_vals: usize,
  pub final_poly_len: usize,
  pub num_queries: usize,
  pub fri_rounds: usize,
  pub circuit_log_heights: Vec<usize>,
  pub circuit_names: Vec<String>,
  pub vk_bytes_len: usize,
}

impl Tiling2V7VkStats {
  /// Check every static VK/opening dimension against `whir-prover`'s production
  /// `Hop3RamLayout::new(true)` caps, returning `Ok(())` iff this VK fits 100%
  /// inside existing `CoreChipAir` v2 with zero RAM/ROM changes.
  ///
  /// Note: dynamic per-proof pruned Merkle DAG slot usage
  /// (`unique_leaves + merges <= HOP3_MAX_DAG_NODES = 4,096`) depends on actual
  /// Fiat-Shamir query indices (~3.47k expected for `q = 142, H_lde = 30`) and
  /// is checked per proof by `whir_prover::hop3_v7_aggr_air::encode_hop3_witness_tapes`
  /// (and verified on real `A1d` proofs via [`Tiling2V7Prover::check_hop3_proof_limits`]).
  /// 1-shard proofs enforce empty `messages` (`0 <= max_msgs`).
  pub fn check_hop3_ram_layout(&self) -> Result<(), String> {
    let mut violations = Vec::new();
    let mut check = |name: &str, got: usize, cap: usize| {
      if got > cap {
        violations.push(format!("{name}={got} > cap {cap}"));
      }
    };
    check("n_circ", self.n_circ, HOP3_MAX_CIRC);
    check("total_nodes", self.total_nodes, HOP3_MAX_NODES);
    check("total_consts", self.total_consts, HOP3_MAX_CONSTS);
    check("total_zeros", self.total_zeros, HOP3_MAX_ZEROS);
    check("total_lookups", self.total_lookups, HOP3_MAX_LOOKUPS);
    check("total_lookup_args", self.total_lookup_args, HOP3_MAX_LKP_ARGS);
    check("max_width", self.max_width, HOP3_MAX_WIDTH);
    check("mats", self.mats, HOP3_MAX_MATS);
    check("pinned", self.pinned, HOP3_MAX_PINNED);
    check("claimed", self.claimed, HOP3_MAX_CLAIMED);
    check("max_open", self.max_open, HOP3_MAX_OPEN);
    check("max_leaf_vals", self.max_leaf_vals, HOP3_MAX_LEAF_VALS);
    check("num_claims", self.num_claims, HOP3_MAX_CLAIMS);
    check("total_claim_vals", self.total_claim_vals, HOP3_MAX_CLAIM_VALS);
    check("final_poly_len", self.final_poly_len, HOP3_MAX_FINAL_POLY);
    check("num_queries", self.num_queries, HOP3_MAX_QUERIES);
    check("fri_rounds", self.fri_rounds, HOP3_MAX_FRI_ROUNDS);
    if violations.is_empty() {
      Ok(())
    } else {
      Err(format!(
        "tiling2 v7 VK exceeds Hop3RamLayout::new(true) caps: {}",
        violations.join(", ")
      ))
    }
  }

  /// Convenience boolean predicate for [`Self::check_hop3_ram_layout`].
  pub fn fits_hop3_ram_layout(&self) -> bool {
    self.check_hop3_ram_layout().is_ok()
  }
}

/// Execution witness input to [`Tiling2V7Prover::prove_v7_pinned`].
pub enum Tiling2V7Witness<'a> {
  /// Full Aiur execution trace: packed in parallel via Rayon
  /// ([`pack_tiling2_witness_parallel`]) and dropped immediately BEFORE Stage-1
  /// LDE commitment starts so wide intermediate traces never overlap with LDE
  /// allocations.
  AiurExecution {
    plan: &'a TracePlan<'a, NativeField<Val>>,
    record: &'a Execution<NativeField<Val>>,
    trace: Trace<Val>,
  },
  /// Pre-packed per-circuit Stage-1 main traces (in canonical prover circuit
  /// order), allowing callers to drop `plan`, `record`, and `trace` completely
  /// before proving begins.
  PrePacked { traces: Vec<RowMajorMatrix<Val>> },
}

// ════════════════════════════════════════════════════════════════════════════
// Internal helpers: device validation, row budget, metadata clone, 1x pinning
// ════════════════════════════════════════════════════════════════════════════

fn validate_v7_device(device: Option<i32>) -> Result<(), String> {
  if device.is_some_and(|d| d < 0) {
    return Err("negative CUDA device index".into());
  }
  #[cfg(not(feature = "cuda"))]
  if device.is_some() {
    return Err(
      "GPU device requested for tiling2 v7 proving from a CPU-only build; build with --features cuda"
        .into(),
    );
  }
  Ok(())
}

fn validate_v7_params(
  params: V7Parameters,
  enforce_cdhz25_floor: bool,
) -> Result<(), String> {
  if enforce_cdhz25_floor {
    check_cdhz25_params(&params)
  } else {
    if !(1..=4).contains(&params.log_blowup) {
      return Err(format!(
        "tiling2 v7 log_blowup {} must be in 1..=4",
        params.log_blowup
      ));
    }
    if params.num_queries == 0 {
      return Err("tiling2 v7 num_queries must be positive".into());
    }
    if !(1..=4).contains(&params.max_log_arity) {
      return Err(format!(
        "tiling2 v7 max_log_arity {} must be in 1..=4",
        params.max_log_arity
      ));
    }
    if params.log_final_poly_len > 8 {
      return Err(format!(
        "tiling2 v7 log_final_poly_len {} exceeds 8",
        params.log_final_poly_len
      ));
    }
    Ok(())
  }
}

/// The preflight and actual shard checks share the transparent profile.
/// A caller disabling the floor may use a small test profile, but a profile
/// that can emit F9 00 always gets the production limits.
#[derive(Clone, Copy)]
struct TransparentLimits {
  log_blowup: usize,
  max_log: usize,
  linear_cap: u128,
}

impl TransparentLimits {
  fn for_params(params: V7Parameters) -> Result<Option<Self>, String> {
    if check_cdhz25_params(&params).is_err() {
      return Ok(None);
    }
    let lb = params.log_blowup;
    let max_log = v7_max_log_degree(lb, false)
      .ok_or_else(|| format!("no transparent v7 degree limit for lb={lb}"))?;
    let linear_cap = v7_linear_tensor_cap(lb)
      .ok_or_else(|| format!("no transparent v7 tensor limit for lb={lb}"))?;
    Ok(Some(Self { log_blowup: lb, max_log, linear_cap }))
  }

  /// PureVerifierV7 installs max_log in the system. Stark.shapeOk checks
  /// both the trace and the unsplit quotient against that same limit.
  fn check_degree(self, ci: usize, k: usize, qd: usize) -> Result<(), String> {
    if k > self.max_log {
      return Err(format!(
        "tiling2 v7 circuit {ci}: log degree {k} exceeds cap {}",
        self.max_log
      ));
    }
    if !qd.is_power_of_two() || qd > 1usize << self.log_blowup {
      return Err(format!(
        "tiling2 v7 circuit {ci}: quotient degree {qd} exceeds PCS blowup"
      ));
    }
    let quotient_log = k + qd.ilog2() as usize;
    if quotient_log > self.max_log {
      return Err(format!(
        "tiling2 v7 circuit {ci}: quotient log degree {quotient_log} (trace {k}, multiplier {qd}) exceeds cap {}",
        self.max_log
      ));
    }
    Ok(())
  }

  /// All tiling circuits have fixed columns and share one pinned shard.
  /// Count openings at their padded heights using the same 3/2/1/3
  /// multiplicities as vk_stats and PureVerifierV7.v7ShardLinearTensorCapOk.
  fn check_layout(
    self,
    layout: &Tiling2Layout,
    heights: &[usize],
    group: usize,
  ) -> Result<(), String> {
    let ext = extension_params::<GoldilocksBlake2b512V7Config>();
    let mut openings = BTreeMap::<usize, usize>::new();
    let mut max_width = 0;
    for (ci, input) in
      layout.v7_shape_inputs(group, self.log_blowup).enumerate()
    {
      let h = *heights.get(ci).ok_or("missing tiling2 target height")?;
      let k = h.ilog2() as usize;
      let graph = input.compile_graph(&ext).map_err(|e| {
        format!("tiling2 v7 circuit {ci}: graph compilation failed: {e:?}")
      })?;
      let degree = graph
        .max_constraint_degree
        .max(logup_max_degree(&graph, input.lookup_group_size))
        as usize;
      let qd = (degree.max(2) - 1)
        .checked_next_power_of_two()
        .ok_or("tiling2 v7 quotient degree overflow")?;
      self.check_degree(ci, k, qd)?;
      let fixed = input.preprocessed.as_ref().map_or(0, |m| m.width);
      max_width = max_width
        .max(input.main_width)
        .max(fixed)
        .max(stage2_width(
          input.lookups.len(),
          input.lookup_group_size,
          ext.degree,
        ))
        .max(qd * ext.degree);
      *openings.entry(k + self.log_blowup).or_default() += 3 + 2 + 1 + 3;
    }
    let max_openings_per_height = openings
      .values()
      .copied()
      .max()
      .ok_or("tiling2 v7 layout has no circuits")?;
    let log_max_height =
      *openings.keys().next_back().ok_or("missing tiling2 height")?;
    let k_col = tensor_num_challenges(max_width);
    let k_open = tensor_num_challenges(max_openings_per_height);
    let metrics = ShardTensorMetrics {
      max_width,
      max_openings_per_height,
      log_max_height,
      k_col,
      k_open,
      log_volume: k_col + k_open + log_max_height,
    };
    check_v7_linear_tensor_cap(&metrics, self.linear_cap)
  }

  /// Recheck the actual header, including standalone verification where the
  /// producer's layout and packing plan are unavailable.
  fn check_shard(
    self,
    system: &System<GoldilocksBlake2b512V7Config>,
    active: &[bool],
    degrees: &[u8],
  ) -> Result<(), String> {
    check_all_preprocessed_active(system, active)?;
    let mut logs = degrees.iter();
    for (ci, (c, &on)) in system.circuits.iter().zip(active).enumerate() {
      if !on {
        continue;
      }
      let k =
        usize::from(*logs.next().ok_or("missing tiling2 v7 trace height")?);
      self.check_degree(ci, k, c.quotient_degree())?;
      if c.preprocessed_height != 0 && c.preprocessed_height != 1usize << k {
        return Err(format!("tiling2 v7 circuit {ci}: fixed height mismatch"));
      }
    }
    check_v7_shard_linear_tensor_cap(
      system,
      active,
      degrees,
      self.log_blowup,
      self.linear_cap,
    )?;
    Ok(())
  }
}

struct LayoutPlan {
  min_log: usize,
  max_log: usize,
  heights: Vec<usize>,
  limits: Option<TransparentLimits>,
}

impl Tiling2V7Config {
  /// Validate transparent layout metadata before loading fixed matrices,
  /// executing the wide program, packing a witness or committing any LDE.
  pub fn check_layout(&self, layout: &Tiling2Layout) -> Result<(), String> {
    self.plan_layout(layout).map(drop)
  }

  fn plan_layout(&self, layout: &Tiling2Layout) -> Result<LayoutPlan, String> {
    validate_v7_params(self.params, self.enforce_cdhz25_floor)?;
    layout.claim_shape()?.validate()?;
    let limits = TransparentLimits::for_params(self.params)?;
    let lb = self.params.log_blowup;
    let min_log = self.params.log_final_poly_len + 1;
    let max_log = limits.map_or(Val::TWO_ADICITY - lb, |l| l.max_log);
    if min_log > max_log {
      return Err(format!(
        "tiling2 v7 min_log {min_log} exceeds cap {max_log}"
      ));
    }
    let heights = compute_tiling2_target_heights(
      layout,
      lb,
      self.params.max_log_arity,
      min_log,
      max_log,
      true,
      self.align_fri_heights,
    )?;
    if let Some(profile) = limits {
      profile.check_layout(layout, &heights, self.lookup_group_size)?;
    }
    Ok(LayoutPlan { min_log, max_log, heights, limits })
  }
}

fn compute_v7_row_budget(circuits: &[Circuit<Val>]) -> BatchRowBudget {
  let max_lookup_len: u128 = circuits
    .iter()
    .flat_map(|c| c.graph.lookups.iter().map(|l| l.args.len() as u128))
    .max()
    .unwrap_or(0);
  let len = MIN_MESSAGE_LEN.max(max_lookup_len);
  let rows =
    (V7_ROUND_BUDGET / V7_MAX_PINNED_PAIRS).min(u128::from(MAX_BATCH_ROWS));
  let max_items = (V7_ROUND_BUDGET / 2u128.saturating_mul(len))
    .min(u128::from(Val::ORDER_U64 - 1));
  let lookup_rows = max_items.saturating_sub(FIXED_ITEMS);
  BatchRowBudget { rows, lookup_rows }
}

fn build_cpu_v7_config(
  params: V7Parameters,
  budget: Option<BatchRowBudget>,
) -> GoldilocksBlake2b512V7Config {
  let cfg = GoldilocksBlake2b512V7Config::new(params.commitment(), params.fri())
    .with_stage_1_pinning(true);
  match budget {
    Some(b) => cfg.with_batch_row_budget(b),
    None => cfg,
  }
}

#[cfg(feature = "cuda")]
fn build_cuda_v7_config(
  params: V7Parameters,
  device: i32,
  spill_dir: Option<&std::path::Path>,
  budget: Option<BatchRowBudget>,
) -> multi_stark::cuda::CudaGoldilocksV7Config {
  let mut cfg = multi_stark::cuda::CudaGoldilocksV7Config::on_device(
    params.commitment(),
    params.fri(),
    device,
  )
  .with_stage_1_pinning(true);
  if let Some(dir) = spill_dir {
    cfg.set_spill_dir(Some(dir.to_path_buf()));
  }
  match budget {
    Some(b) => cfg.with_batch_row_budget(b),
    None => cfg,
  }
}

/// Clone circuit structural metadata WITHOUT retaining any `Arc` handle to the
/// preprocessed trace matrix (used to keep a lightweight `< 1 MiB` CPU verifier
/// `System` shell alongside a CUDA prover key).
fn clone_circuit_metadata(c: &Circuit<Val>) -> Circuit<Val> {
  Circuit {
    graph: c.graph.clone(),
    main_width: c.main_width,
    preprocessed: None,
    preprocessed_width: c.preprocessed_width,
    preprocessed_height: c.preprocessed_height,
    num_lookups: c.num_lookups,
    stage_2_width: c.stage_2_width,
    num_publics: c.num_publics,
    lookup_group_size: c.lookup_group_size,
    constraint_count: c.constraint_count,
    max_constraint_degree: c.max_constraint_degree,
  }
}

fn build_verifier_shell<SC>(
  source: &System<SC>,
  params: V7Parameters,
  budget: BatchRowBudget,
) -> Result<System<GoldilocksBlake2b512V7Config>, String>
where
  SC: ProofConfig<Challenge = ExtVal5>,
  SC::Pcs: Pcs<
      F = Val,
      Commitment = multi_stark::p3_adapter::domain_blake2b::Commitment64,
    >,
{
  let circuits: Vec<Circuit<Val>> =
    source.circuits.iter().map(clone_circuit_metadata).collect();
  let expected_vk64 = compute_vk_digest_v7::<Val, ExtVal5>(
    &circuits,
    Blake2bDomain::V7VerifyingKey,
  );
  if source.vk_digest_64 != expected_vk64 {
    return Err(
      "tiling2 v7 system vk_digest_64 disagrees with Blake2bDomain::V7VerifyingKey"
        .into(),
    );
  }
  let mut vk_digest = [0u8; 32];
  vk_digest.copy_from_slice(&expected_vk64[..32]);
  let sys = System {
    config: build_cpu_v7_config(params, Some(budget)),
    circuits,
    preprocessed_commit: source.preprocessed_commit.clone(),
    preprocessed_indices: source.preprocessed_indices.clone(),
    vk_digest,
    vk_digest_64: expected_vk64,
  };
  sys
    .check_well_formed()
    .map_err(|e| format!("tiling2 v7 verifier system ill-formed: {e}"))?;
  Ok(sys)
}

/// Exact parallel barycentric evaluation in `ExtVal5` over 1x host matrices for
/// Stage-1 pinning without invoking `get_evaluations_on_domain` on 16x LDEs.
mod pinned_eval_v7 {
  use multi_stark::{
    config::ProofConfig,
    p3_matrix::{Matrix, dense::RowMajorMatrix},
    system::{ProverKey, System},
    traits::{
      Algebra, EvaluationDomain, Field, Pcs, TwoAdicField, batch_inverse,
    },
    types::{ExtVal5, Val},
  };
  use rayon::prelude::*;
  use std::{collections::HashMap, sync::Arc};

  const WEIGHT_BLOCK_ROWS: usize = 1 << 10;

  fn row_weights(
    generator: Val,
    shift: Val,
    z: ExtVal5,
    first: usize,
    len: usize,
  ) -> Vec<ExtVal5> {
    let start = shift * generator.exp_u64(first as u64);
    let points: Vec<Val> =
      generator.powers().take(len).map(|power| start * power).collect();
    let differences: Vec<ExtVal5> =
      points.iter().map(|&x| z - ExtVal5::from(x)).collect();
    batch_inverse(&differences)
      .into_iter()
      .zip(points)
      .map(|(inverse, x)| inverse * x)
      .collect()
  }

  /// Evaluate every column of `evals` (over `shift * <g>` in natural order)
  /// at `z` in `Goldilocks^5` via exact parallel barycentric interpolation.
  pub(super) fn evaluate_columns(
    evals: &RowMajorMatrix<Val>,
    shift: Val,
    z: ExtVal5,
  ) -> Vec<ExtVal5> {
    let height = evals.height();
    let width = evals.width();
    let zero = <ExtVal5 as Algebra<ExtVal5>>::ZERO;
    if height == 0 {
      return vec![zero; width];
    }
    assert!(height.is_power_of_two(), "trace height must be a power of two");
    let log_n = height.trailing_zeros() as usize;
    let generator = Val::two_adic_generator(log_n);
    let block_rows = WEIGHT_BLOCK_ROWS.clamp(1, height);
    let sums = (0..height.div_ceil(block_rows))
      .into_par_iter()
      .fold(
        || vec![zero; width],
        |mut acc, block| {
          let first = block * block_rows;
          let len = block_rows.min(height - first);
          let weights = row_weights(generator, shift, z, first, len);
          for (row, &weight) in weights.iter().enumerate() {
            let start = (first + row) * width;
            let values = &evals.values[start..start + width];
            for (sum, &value) in acc.iter_mut().zip(values) {
              *sum += weight * value;
            }
          }
          acc
        },
      )
      .reduce(
        || vec![zero; width],
        |mut left, right| {
          for (l, r) in left.iter_mut().zip(right) {
            *l += r;
          }
          left
        },
      );
    let shift_pow_n = shift.exp_power_of_2(log_n);
    let factor = (z.exp_power_of_2(log_n) - ExtVal5::from(shift_pow_n))
      * ExtVal5::from((Val::from_usize(height) * shift_pow_n).inverse());
    sums.into_iter().map(|sum| sum * factor).collect()
  }

  /// Evaluate fixed-column values at `point` for active preprocessed circuits,
  /// reading from the 1x host `circuit.preprocessed` matrix whenever retained
  /// (and deduplicating shared `Arc` matrices such as `A1d`'s `2xW20` narrow
  /// fixed table) instead of materializing 16x LDEs via
  /// `get_evaluations_on_domain`.
  pub(super) fn fixed_values_from_system<SC>(
    system: &System<SC>,
    key: &ProverKey<SC>,
    active: &[bool],
    point: ExtVal5,
  ) -> Vec<Option<Vec<ExtVal5>>>
  where
    SC: ProofConfig<Challenge = ExtVal5>,
    SC::Pcs: Pcs<F = Val>,
  {
    let pcs = system.config.pcs();
    let mut cached_by_ptr: HashMap<usize, Vec<ExtVal5>> = HashMap::new();
    active
      .iter()
      .enumerate()
      .map(|(ci, &is_active)| {
        if !is_active || system.preprocessed_indices[ci].is_none() {
          return None;
        }
        if let Some(prep) = system.circuits[ci].preprocessed.as_ref() {
          let ptr_key = Arc::as_ptr(prep) as usize;
          if let Some(prev) = cached_by_ptr.get(&ptr_key) {
            return Some(prev.clone());
          }
          let vals = if prep.height() == 0 {
            let zero = <ExtVal5 as Algebra<ExtVal5>>::ZERO;
            vec![zero; prep.width()]
          } else {
            let shift =
              pcs.natural_domain_for_degree(prep.height()).first_point();
            evaluate_columns(prep, shift, point)
          };
          cached_by_ptr.insert(ptr_key, vals.clone());
          Some(vals)
        } else {
          Some(system.fixed_values_at(key, ci, point))
        }
      })
      .collect()
  }
}

/// Core 1-shard Pure Protocol `v7` prover generic over CPU
/// (`GoldilocksBlake2b512V7Config`) and CUDA (`CudaGoldilocksV7Config`).
///
/// Streams 1x host traces via [`ArcMatrixGenerator`], evaluates Stage-1 `z_0`
/// pins directly from 1x host matrices (never invoking `get_evaluations_on_domain`
/// on 16x LDEs), and drops all 1x host main traces BEFORE `prove_batch_shard`
/// allocates Stage-2 / Quotient / FRI buffers.
fn prove_v7_one_shard_generic<SC>(
  system: &System<SC>,
  key: &ProverKey<SC>,
  traces: Vec<RowMajorMatrix<Val>>,
  narrow_claims: &[Vec<Val>],
) -> Result<BatchProof<SC>, String>
where
  SC: ProofConfig<Challenge = ExtVal5>,
  SC::Pcs: Pcs<F = Val>,
  SC::Challenger: Clone,
{
  if !system.config.stage_1_pinning() {
    return Err("tiling2 v7 prover requires stage_1_pinning = true".into());
  }
  if traces.len() != system.circuits.len() {
    return Err(format!(
      "tiling2 v7 trace count {} != circuit count {}",
      traces.len(),
      system.circuits.len()
    ));
  }
  // PrePacked callers supply their own storage. Verify it matches the
  // prepared, fixed circuit dimensions before the streaming commitment.
  for (ci, (trace, c)) in traces.iter().zip(&system.circuits).enumerate() {
    if trace.width != c.main_width
      || c.preprocessed_height.checked_mul(c.main_width)
        != Some(trace.values.len())
    {
      return Err(format!(
        "tiling2 v7 circuit {ci}: packed trace shape mismatch"
      ));
    }
  }
  let claim_refs: Vec<&[Val]> = narrow_claims.iter().map(Vec::as_slice).collect();
  let arc_traces: Vec<Arc<RowMajorMatrix<Val>>> =
    traces.into_iter().map(Arc::new).collect();
  let stage1 = system.prove_stage_1_streaming(arc_traces.iter().map(|t| {
    TraceSource::<Val>::Generated(Arc::new(ArcMatrixGenerator(Arc::clone(t))))
  }));
  check_all_preprocessed_active(system, &stage1.active)?;
  let preamble = BatchPreamble {
    headers: vec![stage1.header(&claim_refs)],
    messages: Vec::new(),
  };
  let pinning = system.pinning_transcript(&preamble);
  let point = pinning.point();
  if !system.pinning_point_ok(point, stage1.log_degrees.iter().copied()) {
    return Err(
      "tiling2 v7 Stage-1 pinning point z0 lies on trace or LDE domain".into(),
    );
  }
  let fixed =
    pinned_eval_v7::fixed_values_from_system(system, key, &stage1.active, point);
  let pin_traces = arc_traces
    .into_iter()
    .map(|arc| TraceSource::<Val>::Generated(Arc::new(ArcMatrixGenerator(arc))))
    .collect();
  let shard_pins = system.witness_pins(
    PreparedWitness { traces: pin_traces, lookups: Vec::new() },
    &fixed,
    point,
  );
  // All 1x host main traces (`arc_traces`) are now dropped before Round 2!
  // `BatchPins::new` intentionally leaves `from_commitment = false` so
  // `open_with_known` cross-checks our 1x host pins against the committed LDEs
  // (failing closed with `PinMismatch` on any discrepancy; on CUDA `RecomputeLde`
  // uses batched 1x GPU OOD interpolation with minimal latency/RAM overhead).
  let pins = BatchPins::new(vec![shard_pins]);
  let transcript = pinning.absorb(pins.values());
  let proof = system
    .prove_batch_shard(key, stage1, &claim_refs, &transcript, &pins, 0)
    .map_err(|e| format!("tiling2 v7 prove_batch_shard failed: {e}"))?;
  Ok(BatchProof {
    preamble,
    proofs: vec![proof],
    pinned: pins.into_values(),
  })
}

fn check_pow_witnesses_canonical(
  params: V7Parameters,
  proof: &V7BatchProof,
) -> Result<(), String> {
  for (si, p) in proof.proofs.iter().enumerate() {
    if params.commit_proof_of_work_bits == 0
      && p.opening_proof.commit_pow_witnesses.iter().any(|&w| w != Val::ZERO)
    {
      return Err(format!(
        "v7 shard {si} has nonzero commit_pow_witness when commit_pow_bits == 0"
      ));
    }
    if params.query_proof_of_work_bits == 0
      && p.opening_proof.query_pow_witness != Val::ZERO
    {
      return Err(format!(
        "v7 shard {si} has nonzero query_pow_witness when query_pow_bits == 0"
      ));
    }
  }
  Ok(())
}

fn verify_v7_batch_against_system_and_vk(
  verifier_system: &System<GoldilocksBlake2b512V7Config>,
  vk_bytes: &[u8],
  params: V7Parameters,
  enforce_cdhz25_floor: bool,
  claims_bytes: &[u8],
  pinned_batch_proof_bytes: &[u8],
) -> Result<(), String> {
  let expected_claims = decode_v7_claims_bytes(claims_bytes)?;
  let proof = decode_v7_batch_proof(pinned_batch_proof_bytes)
    .map_err(|e| format!("v7 PinnedBatchProof decode failed: {e}"))?;
  let reencoded =
    proof.to_bytes().map_err(|e| format!("v7 proof re-encode failed: {e}"))?;
  if reencoded != pinned_batch_proof_bytes {
    return Err("noncanonical or trailing v7 PinnedBatchProof bytes".into());
  }
  if proof.preamble.headers.len() != 1
    || proof.proofs.len() != 1
    || proof.pinned.len() != 1
  {
    return Err(format!(
      "tiling2 v7 requires 1-shard PinnedBatchProof (got headers={}, proofs={}, pinned={})",
      proof.preamble.headers.len(),
      proof.proofs.len(),
      proof.pinned.len()
    ));
  }
  if !proof.preamble.messages.is_empty() {
    return Err(format!(
      "tiling2 v7 1-shard proof must have empty batch messages (got {})",
      proof.preamble.messages.len()
    ));
  }
  if proof.preamble.headers[0].claims != expected_claims {
    return Err("v7 PinnedBatchProof claims mismatch expected claims".into());
  }
  let header = &proof.preamble.headers[0];
  if let Some(limits) = TransparentLimits::for_params(params)? {
    limits.check_shard(verifier_system, &header.active, &header.log_degrees)?;
  } else {
    check_all_preprocessed_active(verifier_system, &header.active)?;
  }
  check_pow_witnesses_canonical(params, &proof)?;

  // 1. Verify via `multi-stark` Rust verifier.
  verifier_system
    .verify_batch(&proof)
    .map_err(|e| format!("multi-stark v7 verify_batch failed: {e:?}"))?;

  // 2. Verify via `whir_prover::verify_v7_batch_ref` (`Hop 3` + `PureVerifierV7` parity).
  let decoded_sys = decode_v7_key_bytes(vk_bytes, enforce_cdhz25_floor)
    .map_err(|e| format!("whir_prover decode_v7_key_bytes failed: {e:?}"))?;
  if digest64_to_bytes(&decoded_sys.vk_digest_64) != verifier_system.vk_digest_64
  {
    return Err("whir_prover decoded vk_digest_64 mismatch".into());
  }
  let decoded_pb = decode_v7_pinned_batch_proof(pinned_batch_proof_bytes)
    .map_err(|e| {
      format!("whir_prover decode_v7_pinned_batch_proof failed: {e:?}")
    })?;
  let expected_whir_claims: Vec<Vec<WhirVal>> = expected_claims
    .iter()
    .map(|row| {
      row.iter().map(|v| WhirVal::from_u64(v.as_canonical_u64())).collect()
    })
    .collect();
  if decoded_pb.flattened_claims() != expected_whir_claims {
    return Err("whir_prover decoded batch claims mismatch".into());
  }
  let expected_claim_digest = v7_claim_digest_64(&expected_claims);
  if digest64_to_bytes(&decoded_pb.claim_digest_64()) != expected_claim_digest {
    return Err("whir_prover decoded claim_digest_64 mismatch".into());
  }
  verify_v7_batch_ref(&decoded_sys, &decoded_pb)
    .map_err(|e| format!("whir_prover verify_v7_batch_ref failed: {e:?}"))?;
  Ok(())
}

/// Standalone zero-LDE verification of a 1-shard Pure Protocol `v7`
/// `PinnedBatchProof` directly from canonical dense layout-8 `vk_bytes` and
/// bincode `claims_bytes`, cross-checking both `multi-stark` and
/// `whir_prover::verify_v7_batch_ref`.
pub fn verify_v7_pinned_from_vk_bytes(
  vk_bytes: &[u8],
  claims_bytes: &[u8],
  pinned_batch_proof_bytes: &[u8],
  enforce_cdhz25_floor: bool,
) -> Result<(), String> {
  let (mut sys, params) = v7_vk_from_bytes_unchecked(vk_bytes)?;
  validate_v7_params(params, enforce_cdhz25_floor)?;
  let budget = compute_v7_row_budget(&sys.circuits);
  sys.config = build_cpu_v7_config(params, Some(budget));
  verify_v7_batch_against_system_and_vk(
    &sys,
    vk_bytes,
    params,
    enforce_cdhz25_floor,
    claims_bytes,
    pinned_batch_proof_bytes,
  )
}

/// Standalone zero-LDE verification of a full 141-byte `F9 00 00 06` Protocol
/// `v7` envelope against canonical dense layout-8 `vk_bytes` and bincode
/// `claims_bytes` (strictly enforcing `CDHZ25` floor, header VK/claim digest
/// bindings, `multi-stark`, and `whir_prover::verify_v7_batch_ref`).
pub fn verify_v7_f900_envelope_from_vk_bytes(
  vk_bytes: &[u8],
  claims_bytes: &[u8],
  f900_envelope_bytes: &[u8],
) -> Result<V7EnvelopeHeader, String> {
  let header = V7EnvelopeHeader::from_bytes(f900_envelope_bytes)?;
  if header.zk {
    return Err("expected F9 00 transparent v7 envelope, got F9 02 v7-zk".into());
  }
  let (mut sys, params) = v7_vk_from_bytes_unchecked(vk_bytes)?;
  validate_v7_params(params, true)?;
  if header.params != params {
    return Err(
      "F9 00 envelope FRI parameters disagree with layout-8 verifying key"
        .into(),
    );
  }
  if header.shrinker_vk_digest_64 != sys.vk_digest_64 {
    return Err("F9 00 envelope shrinker_vk_digest_64 mismatch".into());
  }
  let expected_claims = decode_v7_claims_bytes(claims_bytes)?;
  let expected_claim_digest = v7_claim_digest_64(&expected_claims);
  if header.claim_digest_64 != expected_claim_digest {
    return Err("F9 00 envelope claim_digest_64 mismatch".into());
  }
  let budget = compute_v7_row_budget(&sys.circuits);
  sys.config = build_cpu_v7_config(params, Some(budget));
  verify_v7_batch_against_system_and_vk(
    &sys,
    vk_bytes,
    params,
    true,
    claims_bytes,
    &f900_envelope_bytes[V7_HEADER_LEN..],
  )?;
  Ok(header)
}

// ════════════════════════════════════════════════════════════════════════════
// `Tiling2V7Prover`: CPU (`GoldilocksBlake2b512V7Config`) + CUDA (`CudaGoldilocksV7Config`)
// ════════════════════════════════════════════════════════════════════════════

enum Tiling2V7ProverBackend {
  Cpu {
    system: System<GoldilocksBlake2b512V7Config>,
    key: Option<ProverKey<GoldilocksBlake2b512V7Config>>,
  },
  #[cfg(feature = "cuda")]
  Cuda {
    device: i32,
    system: System<multi_stark::cuda::CudaGoldilocksV7Config>,
    key: Option<ProverKey<multi_stark::cuda::CudaGoldilocksV7Config>>,
  },
}

/// Pure Protocol `v7` (`F9 00`, `Goldilocks^5`, `BLAKE2b-512`, `stage_1_pinning = true`)
/// prover & verifier for `ix-tiling-v2-layout-1` (`Option B` Mixed-Compact and
/// `Option C` `SingleCircuit`).
pub struct Tiling2V7Prover {
  layout: Tiling2Layout,
  fixed: Tiling2FixedMatrices,
  fixed_tables_released: bool,
  target_heights: Vec<usize>,
  names: Vec<String>,
  config: Tiling2V7Config,
  budget: BatchRowBudget,
  /// Lightweight CPU verifier `System` (no duplicate preprocessed trace copies
  /// when running on CUDA; shares the CPU `System` metadata directly).
  verifier_system: System<GoldilocksBlake2b512V7Config>,
  backend: Tiling2V7ProverBackend,
  vk_bytes: Vec<u8>,
}

impl Tiling2V7Prover {
  /// Prepare a Pure Protocol `v7` prover/verifier on CPU enforcing the
  /// contractive 128-bit PQ `CDHZ25` floor (`stage_1_pinning = true`).
  pub fn prepare(
    layout: Tiling2Layout,
    fixed_bin: &[u8],
    tables_bin: Option<&[u8]>,
    params: V7Parameters,
  ) -> Result<Self, String> {
    Self::prepare_on_device(layout, fixed_bin, tables_bin, params, None)
  }

  /// Prepare a Pure Protocol `v7` prover/verifier targeting an optional CUDA
  /// device (`None` = CPU, `Some(dev)` = CUDA `dev`) enforcing `CDHZ25`.
  pub fn prepare_on_device(
    layout: Tiling2Layout,
    fixed_bin: &[u8],
    tables_bin: Option<&[u8]>,
    params: V7Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    let cfg = Tiling2V7Config { device, ..Tiling2V7Config::new(params) };
    Self::prepare_from_layout(layout, fixed_bin, tables_bin, cfg)
  }

  /// Parse raw `LAYOUT.json`, `FIXED.bin`, and optional `TABLES.bin` and
  /// prepare a [`Tiling2V7Prover`] according to `config`.
  pub fn prepare_from_bytes(
    layout_json: &[u8],
    fixed_bin: &[u8],
    tables_bin: Option<&[u8]>,
    config: Tiling2V7Config,
  ) -> Result<Self, String> {
    let layout = Tiling2Layout::parse(layout_json)?;
    Self::prepare_from_layout(layout, fixed_bin, tables_bin, config)
  }

  fn prepare_from_layout(
    layout: Tiling2Layout,
    fixed_bin: &[u8],
    tables_bin: Option<&[u8]>,
    config: Tiling2V7Config,
  ) -> Result<Self, String> {
    validate_v7_device(config.device)?;
    let plan = config.plan_layout(&layout)?;
    let fixed = Tiling2FixedMatrices::load(&layout, fixed_bin, tables_bin)?;
    Self::prepare_checked(layout, fixed, config, plan)
  }

  /// Full constructor taking a parsed [`Tiling2Layout`], loaded
  /// [`Tiling2FixedMatrices`], and explicit [`Tiling2V7Config`].
  pub fn prepare_with_config(
    layout: Tiling2Layout,
    fixed: Tiling2FixedMatrices,
    config: Tiling2V7Config,
  ) -> Result<Self, String> {
    validate_v7_device(config.device)?;
    let plan = config.plan_layout(&layout)?;
    Self::prepare_checked(layout, fixed, config, plan)
  }

  fn prepare_checked(
    layout: Tiling2Layout,
    mut fixed: Tiling2FixedMatrices,
    config: Tiling2V7Config,
    plan: LayoutPlan,
  ) -> Result<Self, String> {
    let BuiltTiling2Inputs {
      inputs,
      shard_prep_shared,
      shard_inputs,
      target_heights,
      names,
    } = build_tiling2_circuit_inputs(
      &layout,
      &mut fixed,
      config.params.log_blowup,
      config.params.max_log_arity,
      plan.min_log,
      plan.max_log,
      config.lookup_group_size,
      false,
      true,
      config.align_fri_heights,
    )?;

    if target_heights != plan.heights {
      return Err(
        "tiling2 v7 prepared heights differ from the layout plan".into(),
      );
    }

    // `build_tiling2_circuit_inputs` already moved `shard_fixed.values` into
    // `shard_prep_shared` via `std::mem::replace`, leaving `fixed` holding only
    // compact lookup tables for witness packing.

    let shared_inputs = inputs.into_iter().enumerate().map(move |(i, input)| {
      let preprocessed =
        shard_prep_shared.clone().filter(|_| shard_inputs.contains(&i));
      SharedCircuitInputs { inputs: input, preprocessed }
    });

    let (verifier_system, backend, budget) = match config.device {
      #[cfg(feature = "cuda")]
      Some(dev) => {
        let cuda_cfg = build_cuda_v7_config(
          config.params,
          dev,
          config.spill_dir.as_deref(),
          None,
        );
        let (mut cuda_sys, cuda_pk) = System::new_shared(cuda_cfg, shared_inputs);
        let budget = compute_v7_row_budget(&cuda_sys.circuits);
        cuda_sys.config = cuda_sys.config.with_batch_row_budget(budget);
        let verifier_sys = build_verifier_shell(&cuda_sys, config.params, budget)?;
        let key = if config.keep_prover_key {
          Some(cuda_pk)
        } else {
          drop(cuda_pk);
          multi_stark::cuda::release_device_memory();
          None
        };
        (
          verifier_sys,
          Tiling2V7ProverBackend::Cuda {
            device: dev,
            system: cuda_sys,
            key,
          },
          budget,
        )
      },
      #[cfg(not(feature = "cuda"))]
      Some(_) => unreachable!("validated by validate_v7_device"),
      None => {
        let cpu_cfg = build_cpu_v7_config(config.params, None);
        let (mut cpu_sys, key) = if config.keep_prover_key {
          let (s, k) = System::new_shared(cpu_cfg, shared_inputs);
          (s, Some(k))
        } else {
          (System::new_vk_only_shared(cpu_cfg, shared_inputs), None)
        };
        let budget = compute_v7_row_budget(&cpu_sys.circuits);
        cpu_sys.config = cpu_sys.config.with_batch_row_budget(budget);
        let verifier_sys = build_verifier_shell(&cpu_sys, config.params, budget)?;
        (
          verifier_sys,
          Tiling2V7ProverBackend::Cpu { system: cpu_sys, key },
          budget,
        )
      },
    };

    if verifier_system.config.protocol_version() != ProtocolVersion::V7
      || !verifier_system.config.stage_1_pinning()
    {
      return Err("internal error: tiling2 v7 verifier not in pinned V7 mode".into());
    }

    if let Some(limits) = plan.limits {
      let degrees = target_heights
        .iter()
        .map(|h| u8::try_from(h.ilog2()).map_err(|_| "tiling2 degree overflow"))
        .collect::<Result<Vec<_>, _>>()?;
      limits.check_shard(
        &verifier_system,
        &vec![true; degrees.len()],
        &degrees,
      )?;
    }

    let vk_bytes = v7_vk_to_bytes(&verifier_system, config.params)?;
    // Fail-closed parity check against `whir_prover::decode_v7_key_bytes` at prepare time.
    let decoded_whir =
      decode_v7_key_bytes(&vk_bytes, config.enforce_cdhz25_floor).map_err(
        |e| format!("tiling2 v7 VK failed whir_prover decode check: {e:?}"),
      )?;
    if decoded_whir.vk_digest_64 != bytes_to_digest64(&verifier_system.vk_digest_64)
    {
      return Err(
        "tiling2 v7 VK digest disagrees with whir_prover::decode_v7_key_bytes"
          .into(),
      );
    }

    Ok(Self {
      layout,
      fixed,
      fixed_tables_released: false,
      target_heights,
      names,
      config,
      budget,
      verifier_system,
      backend,
      vk_bytes,
    })
  }

  /// Dense layout-8 Protocol `v7` verifying-key bytes (matches
  /// `MultiStark.V7.SystemDeserializeV7`, `PureVerifierV7.decodeV7Key`, and
  /// `whir_prover::decode_v7_key_bytes` bit-for-bit).
  pub fn vk_bytes(&self) -> &[u8] {
    &self.vk_bytes
  }

  /// 64-byte `BLAKE2b-512` (`Blake2bDomain::V7VerifyingKey`) verifying-key
  /// digest matching `V7System::vk_digest_64()`.
  pub const fn vk_digest_64(&self) -> [u8; 64] {
    self.verifier_system.vk_digest_64
  }

  /// Compute exact VK and 1-shard opening dimension statistics against
  /// `whir-prover`'s `Hop3RamLayout::new(true)` (`CoreChipAir` v2), surfacing
  /// any malformed claim shape error fail-closed.
  pub fn vk_stats(&self) -> Result<Tiling2V7VkStats, String> {
    let circuits = &self.verifier_system.circuits;
    let prep_indices = &self.verifier_system.preprocessed_indices;
    let lb = self.config.params.log_blowup;
    let lfp = self.config.params.log_final_poly_len;
    let mla = self.config.params.max_log_arity;

    let n_circ = circuits.len();
    let total_nodes: usize = circuits.iter().map(|c| c.graph.nodes.len()).sum();
    let total_consts: usize = circuits
      .iter()
      .map(|c| {
        c.graph.nodes.iter().filter(|n| matches!(n, Node::Const(_))).count()
      })
      .sum();
    let total_zeros: usize = circuits.iter().map(|c| c.graph.zeros.len()).sum();
    let total_lookups: usize =
      circuits.iter().map(|c| c.graph.lookups.len()).sum();
    let total_lookup_args: usize = circuits
      .iter()
      .flat_map(|c| c.graph.lookups.iter().map(|l| l.args.len()))
      .sum();
    let max_width: usize = circuits
      .iter()
      .map(|c| {
        c.main_width
          .max(c.preprocessed_width)
          .max(c.stage_2_width)
          .max(EXTENSION_DEGREE_V7 * c.quotient_degree())
      })
      .max()
      .unwrap_or(0);

    let num_prep = prep_indices.iter().flatten().count();
    let mats = 3 * n_circ + num_prep;
    let pinned: usize = circuits
      .iter()
      .zip(prep_indices)
      .map(|(c, pi)| {
        c.main_width + if pi.is_some() { c.preprocessed_width } else { 0 }
      })
      .sum();
    let claimed: usize = circuits
      .iter()
      .zip(prep_indices)
      .map(|(c, pi)| {
        let prep_w = if pi.is_some() { c.preprocessed_width } else { 0 };
        3 * c.main_width
          + 2 * c.stage_2_width
          + EXTENSION_DEGREE_V7 * c.quotient_degree()
          + 3 * prep_w
      })
      .sum();

    // Per-height opening histogram and per-(batch, height) leaf width totals.
    let mut open_by_lh: BTreeMap<usize, usize> = BTreeMap::new();
    let mut batch_leaf_vals: [BTreeMap<usize, usize>; 4] =
      Default::default();
    let mut total_opened_cols_per_query = 0usize;
    let mut circuit_log_heights = Vec::with_capacity(n_circ);
    for (ci, (c, &h)) in circuits.iter().zip(&self.target_heights).enumerate() {
      let log_h = h.ilog2() as usize;
      circuit_log_heights.push(log_h);
      let lh = log_h + lb;
      let has_prep = prep_indices[ci].is_some();
      let q_w = EXTENSION_DEGREE_V7 * c.quotient_degree();
      // Batch 0: stage1 (3 pts), Batch 1: stage2 (2 pts), Batch 2: quotient (1 pt), Batch 3: prep (3 pts).
      *open_by_lh.entry(lh).or_default() += 3 + 2 + 1 + if has_prep { 3 } else { 0 };
      *batch_leaf_vals[0].entry(lh).or_default() += c.main_width;
      *batch_leaf_vals[1].entry(lh).or_default() += c.stage_2_width;
      *batch_leaf_vals[2].entry(lh).or_default() += q_w;
      if has_prep {
        *batch_leaf_vals[3].entry(lh).or_default() += c.preprocessed_width;
      }
      total_opened_cols_per_query += c.main_width
        + c.stage_2_width
        + q_w
        + if has_prep { c.preprocessed_width } else { 0 };
    }
    let max_open = open_by_lh.values().copied().max().unwrap_or(0);
    let max_leaf_vals = batch_leaf_vals
      .iter()
      .flat_map(|m| m.values().copied())
      .max()
      .unwrap_or(0);

    let mut distinct_lh: Vec<usize> = open_by_lh.keys().copied().collect();
    distinct_lh.sort_by(|a, b| b.cmp(a));
    let fri_rounds = v7_fold_schedule(&distinct_lh, lfp + lb, mla).len();

    let shape = self.layout.claim_shape()?;
    shape.validate()?;
    let num_claims = shape.request_template.len();
    let total_claim_vals =
      shape.request_template.iter().map(Vec::len).sum();

    Ok(Tiling2V7VkStats {
      n_circ,
      total_nodes,
      total_consts,
      total_zeros,
      total_lookups,
      total_lookup_args,
      max_width,
      mats,
      pinned,
      claimed,
      max_open,
      max_leaf_vals,
      total_opened_cols_per_query,
      num_claims,
      total_claim_vals,
      final_poly_len: 1usize << lfp,
      num_queries: self.config.params.num_queries,
      fri_rounds,
      circuit_log_heights,
      circuit_names: self.names.clone(),
      vk_bytes_len: self.vk_bytes.len(),
    })
  }

  /// Validate [`Self::vk_stats`] against `Hop3RamLayout::new(true)` caps and
  /// return the stats on success.
  pub fn check_hop3_ram_layout(&self) -> Result<Tiling2V7VkStats, String> {
    let stats = self.vk_stats()?;
    stats.check_hop3_ram_layout()?;
    Ok(stats)
  }

  /// Verify dynamic per-proof `Hop 3` `CoreChipAir` v2 limits (including
  /// `max_dag_nodes <= HOP3_MAX_DAG_NODES = 4,096` across all pruned Merkle
  /// openings) by encoding real `Hop 3` Micro-VM witness tapes against this
  /// prover's verifying key.
  pub fn check_hop3_proof_limits(
    &self,
    pinned_batch_proof_bytes: &[u8],
  ) -> Result<(usize, usize), String> {
    let decoded_sys =
      decode_v7_key_bytes(&self.vk_bytes, self.config.enforce_cdhz25_floor)
        .map_err(|e| format!("hop3 dynamic check VK decode failed: {e:?}"))?;
    let decoded_pb = decode_v7_pinned_batch_proof(pinned_batch_proof_bytes)
      .map_err(|e| format!("hop3 dynamic check proof decode failed: {e:?}"))?;
    let (wit_s, wit_e) =
      whir_prover::hop3_v7_aggr_air::encode_hop3_witness_tapes(
        &decoded_sys,
        &decoded_pb,
        self.config.enforce_cdhz25_floor,
      )
      .map_err(|e| format!("hop3 dynamic limit check failed: {e:?}"))?;
    Ok((wit_s.len(), wit_e.len()))
  }

  pub fn layout(&self) -> &Tiling2Layout {
    &self.layout
  }

  pub fn config(&self) -> &Tiling2V7Config {
    &self.config
  }

  pub const fn params(&self) -> V7Parameters {
    self.config.params
  }

  pub fn target_heights(&self) -> &[usize] {
    &self.target_heights
  }

  pub fn circuit_names(&self) -> &[String] {
    &self.names
  }

  pub fn claim_shape(&self) -> Result<Tiling2ClaimShape, String> {
    self.layout.claim_shape()
  }

  pub fn verifier_system(&self) -> &System<GoldilocksBlake2b512V7Config> {
    &self.verifier_system
  }

  /// Configured Protocol `v7` QROM-Q1 batch row budget enforced during verify.
  pub const fn batch_row_budget(&self) -> BatchRowBudget {
    self.budget
  }

  /// Compute exact per-circuit target heights and pack Aiur execution traces
  /// in parallel BEFORE constructing [`Tiling2V7Prover`] (so callers can drop
  /// `trace`, `record`, `plan`, and `program` BEFORE `prepare_with_config`
  /// commits the preprocessed fixed matrices, cutting peak Host RSS by ~100 GiB
  /// on Full-`Mathlib` `Hop 2.5` runs!).
  pub fn pack_witness_before_prepare(
    layout: &Tiling2Layout,
    fixed: &Tiling2FixedMatrices,
    config: &Tiling2V7Config,
    plan: &TracePlan<'_, NativeField<Val>>,
    record: &Execution<NativeField<Val>>,
    trace: &Trace<Val>,
    wide_claim: &[Val],
  ) -> Result<(Vec<RowMajorMatrix<Val>>, Vec<Vec<Val>>), String> {
    let target_heights = config.plan_layout(layout)?.heights;
    pack_tiling2_witness_parallel(
      layout,
      fixed,
      &target_heights,
      plan,
      record,
      trace,
      wide_claim,
    )
  }

  /// Pack Aiur execution traces in parallel using Rayon without launching the
  /// STARK prover, allowing callers to drop `plan`, `record`, and `trace`
  /// before proving starts for tight host-RAM discipline (`A1d` `~123 GiB`).
  pub fn pack_witness(
    &self,
    plan: &TracePlan<'_, NativeField<Val>>,
    record: &Execution<NativeField<Val>>,
    trace: &Trace<Val>,
    wide_claim: &[Val],
  ) -> Result<(Vec<RowMajorMatrix<Val>>, Vec<Vec<Val>>), String> {
    if self.fixed_tables_released {
      return Err(
        "tiling2 v7 fixed witness tables were released by prove_v7_pinned_dropping_key"
          .into(),
      );
    }
    pack_tiling2_witness_parallel(
      &self.layout,
      &self.fixed,
      &self.target_heights,
      plan,
      record,
      trace,
      wide_claim,
    )
  }

  #[cfg(feature = "cuda")]
  fn existing_preprocessed_arcs(&self) -> Vec<Option<Arc<RowMajorMatrix<Val>>>> {
    match &self.backend {
      Tiling2V7ProverBackend::Cpu { system, .. } => {
        system.circuits.iter().map(|c| c.preprocessed.clone()).collect()
      },
      Tiling2V7ProverBackend::Cuda { system, .. } => {
        system.circuits.iter().map(|c| c.preprocessed.clone()).collect()
      },
    }
  }

  #[cfg(feature = "cuda")]
  fn prove_v7_transient_on_device(
    &self,
    traces: Vec<RowMajorMatrix<Val>>,
    narrow_claims: &[Vec<Val>],
    device: Option<i32>,
  ) -> Result<V7BatchProof, String> {
    let lookup_sizes: Vec<usize> = self
      .verifier_system
      .circuits
      .iter()
      .map(|c| c.lookup_group_size)
      .collect();
    let preps = self.existing_preprocessed_arcs();
    let shared =
      self.layout.shared_circuit_inputs_with_preps(&lookup_sizes, &preps)?;
    match device {
      Some(req_dev) => {
        let cuda_cfg = build_cuda_v7_config(
          self.config.params,
          req_dev,
          self.config.spill_dir.as_deref(),
          Some(self.budget),
        );
        let (cuda_sys, cuda_pk) = System::new_shared(cuda_cfg, shared);
        if cuda_sys.vk_digest_64 != self.verifier_system.vk_digest_64
          || cuda_sys.preprocessed_commit
            != self.verifier_system.preprocessed_commit
        {
          return Err(
            "transient CUDA v7 system VK or preprocessed_commit mismatch".into(),
          );
        }
        let cuda_proof =
          prove_v7_one_shard_generic(&cuda_sys, &cuda_pk, traces, narrow_claims)?;
        drop(cuda_pk);
        drop(cuda_sys);
        multi_stark::cuda::release_device_memory();
        Ok(multi_stark::cuda::v7_pcs::cuda_v7_batch_proof_into_cpu(cuda_proof))
      },
      None => {
        let cpu_cfg = build_cpu_v7_config(self.config.params, Some(self.budget));
        let (cpu_sys, cpu_pk) = System::new_shared(cpu_cfg, shared);
        if cpu_sys.vk_digest_64 != self.verifier_system.vk_digest_64
          || cpu_sys.preprocessed_commit
            != self.verifier_system.preprocessed_commit
        {
          return Err(
            "transient CPU v7 system VK or preprocessed_commit mismatch".into(),
          );
        }
        prove_v7_one_shard_generic(&cpu_sys, &cpu_pk, traces, narrow_claims)
      },
    }
  }

  /// Serialize `(pinned_batch_proof_bytes, claims_bytes, f900_envelope_bytes)`
  /// and self-verify against BOTH `multi-stark` and `whir_prover::verify_v7_batch_ref`.
  ///
  /// When `self.config.enforce_cdhz25_floor` is `true` (all production runs),
  /// `f900_envelope_bytes` is guaranteed to be a full `141 B + payload` `F9 00`
  /// envelope (failing closed if `check_cdhz25_params` ever fails). Only in
  /// below-floor unit tests (`enforce_cdhz25_floor = false` with sub-floor
  /// params) is `f900_envelope_bytes` intentionally empty so sub-floor tests
  /// can never mint an invalid `F9 00` envelope.
  fn finish_proof_outputs(
    &self,
    proof: &V7BatchProof,
    narrow_claims: &[Vec<Val>],
  ) -> Result<(Vec<u8>, Vec<u8>, Vec<u8>), String> {
    let pinned_batch_proof_bytes =
      proof.to_bytes().map_err(|e| format!("v7 proof encode failed: {e}"))?;
    let claims_bytes = encode_v7_claims_bytes(narrow_claims);
    let f900_envelope_bytes =
      match check_cdhz25_params(&self.config.params) {
        Ok(()) => {
          let header = V7EnvelopeHeader {
            zk: false,
            ext_degree: u8::try_from(EXTENSION_DEGREE_V7).unwrap(),
            params: self.config.params,
            fixed_outer_shape: true,
            salt_bytes: 0,
            shrinker_vk_digest_64: self.vk_digest_64(),
            claim_digest_64: v7_claim_digest_64(narrow_claims),
          };
          let hdr_bytes = header.to_bytes()?;
          let mut env =
            Vec::with_capacity(V7_HEADER_LEN + pinned_batch_proof_bytes.len());
          env.extend_from_slice(&hdr_bytes);
          env.extend_from_slice(&pinned_batch_proof_bytes);
          env
        },
        Err(err) if self.config.enforce_cdhz25_floor => {
          return Err(format!(
            "cannot mint F9 00 envelope under CDHZ25 floor: {err}"
          ));
        },
        Err(_) => Vec::new(),
      };
    self.verify_v7_pinned(&claims_bytes, &pinned_batch_proof_bytes)?;
    Ok((pinned_batch_proof_bytes, claims_bytes, f900_envelope_bytes))
  }

  fn resolve_witness(
    &self,
    execution_witness: Tiling2V7Witness<'_>,
    public_claim_vals: &[Val],
  ) -> Result<(Vec<RowMajorMatrix<Val>>, Vec<Vec<Val>>), String> {
    match execution_witness {
      Tiling2V7Witness::AiurExecution { plan, record, trace } => {
        let res = self.pack_witness(plan, record, &trace, public_claim_vals)?;
        // Drop wide intermediate execution trace BEFORE Stage-1 LDE/proving!
        drop(trace);
        Ok(res)
      },
      Tiling2V7Witness::PrePacked { traces } => {
        let narrow_claims =
          self.layout.claim_shape()?.encode_claims(public_claim_vals)?;
        Ok((traces, narrow_claims))
      },
    }
  }

  /// Prove a 1-shard Pure Protocol `v7` `PinnedBatchProof` (`stage_1_pinning = true`)
  /// on CPU (`device = None`) or CUDA (`device = Some(dev)`), returning
  /// `(pinned_batch_proof_bytes, claims_bytes, f900_envelope_bytes)`.
  ///
  /// `f900_envelope_bytes` is a full `141 B + payload` `F9 00` envelope whenever
  /// `self.config.params` meets the `CDHZ25` floor, and empty only for below-floor
  /// tests (`enforce_cdhz25_floor = false`). When `execution_witness` is
  /// [`Tiling2V7Witness::AiurExecution`], the wide intermediate `Trace` is packed
  /// via Rayon and dropped immediately before Stage-1 LDE commitment starts.
  pub fn prove_v7_pinned(
    &self,
    execution_witness: Tiling2V7Witness<'_>,
    public_claim_vals: &[Val],
    device: Option<i32>,
  ) -> Result<(Vec<u8>, Vec<u8>, Vec<u8>), String> {
    validate_v7_device(device)?;
    let (traces, narrow_claims) =
      self.resolve_witness(execution_witness, public_claim_vals)?;
    self.prove_v7_pinned_with_claims(traces, &narrow_claims, device)
  }

  /// Prove pre-packed Stage-1 main traces against explicit narrow claim rows on
  /// CPU (`device = None`) or CUDA (`device = Some(dev)`), returning
  /// `(pinned_batch_proof_bytes, claims_bytes, f900_envelope_bytes)`
  /// (`f900_envelope_bytes` is empty only when `enforce_cdhz25_floor = false`
  /// with sub-floor params).
  pub fn prove_v7_pinned_with_claims(
    &self,
    traces: Vec<RowMajorMatrix<Val>>,
    narrow_claims: &[Vec<Val>],
    device: Option<i32>,
  ) -> Result<(Vec<u8>, Vec<u8>, Vec<u8>), String> {
    validate_v7_device(device)?;
    let proof = match (&self.backend, device) {
      (Tiling2V7ProverBackend::Cpu { system, key }, None) => {
        let k = key
          .as_ref()
          .ok_or("verifier-only Tiling2V7Prover cannot prove")?;
        prove_v7_one_shard_generic(system, k, traces, narrow_claims)?
      },
      #[cfg(feature = "cuda")]
      (Tiling2V7ProverBackend::Cuda { device: prepared_dev, system, key }, Some(req_dev))
        if *prepared_dev == req_dev =>
      {
        let k = key
          .as_ref()
          .ok_or("verifier-only Tiling2V7Prover cannot prove")?;
        let cuda_proof =
          prove_v7_one_shard_generic(system, k, traces, narrow_claims)?;
        multi_stark::cuda::v7_pcs::cuda_v7_batch_proof_into_cpu(cuda_proof)
      },
      #[cfg(feature = "cuda")]
      (_, target_device) => {
        if !self.config.keep_prover_key {
          return Err("verifier-only Tiling2V7Prover cannot prove".into());
        }
        self.prove_v7_transient_on_device(traces, narrow_claims, target_device)?
      },
      #[cfg(not(feature = "cuda"))]
      (_, Some(_)) => unreachable!("validated by validate_v7_device"),
    };
    self.finish_proof_outputs(&proof, narrow_claims)
  }

  /// One-shot memory-bounded proving for preflighted layouts.
  /// Packs and drops the wide witness trace, releases fixed witness
  /// lookup tables BEFORE Stage-1 LDE commitment, proves, and unconditionally
  /// drops the [`ProverKey`] (plus CUDA device pools) and clears
  /// `keep_prover_key = false` across ALL arms before returning.
  /// (`f900_envelope_bytes` is empty only when `enforce_cdhz25_floor = false`
  /// with sub-floor params.)
  pub fn prove_v7_pinned_dropping_key(
    &mut self,
    execution_witness: Tiling2V7Witness<'_>,
    public_claim_vals: &[Val],
    device: Option<i32>,
  ) -> Result<(Vec<u8>, Vec<u8>, Vec<u8>), String> {
    validate_v7_device(device)?;
    let (traces, narrow_claims) =
      self.resolve_witness(execution_witness, public_claim_vals)?;
    release_fixed_witness_tables(&mut self.fixed);
    self.fixed_tables_released = true;
    self.config.keep_prover_key = false;
    let proof = match (&mut self.backend, device) {
      (Tiling2V7ProverBackend::Cpu { system, key }, None) => {
        let k = key
          .take()
          .ok_or("verifier-only or already-dropped Tiling2V7Prover cannot prove")?;
        let p = prove_v7_one_shard_generic(system, &k, traces, &narrow_claims)?;
        drop(k);
        p
      },
      #[cfg(feature = "cuda")]
      (Tiling2V7ProverBackend::Cuda { device: prepared_dev, system, key }, Some(req_dev))
        if *prepared_dev == req_dev =>
      {
        let k = key
          .take()
          .ok_or("verifier-only or already-dropped Tiling2V7Prover cannot prove")?;
        let cuda_proof =
          prove_v7_one_shard_generic(system, &k, traces, &narrow_claims)?;
        drop(k);
        multi_stark::cuda::release_device_memory();
        multi_stark::cuda::v7_pcs::cuda_v7_batch_proof_into_cpu(cuda_proof)
      },
      #[cfg(feature = "cuda")]
      (backend, target_device) => {
        // Take and drop the existing ProverKey BEFORE building any transient
        // target-device key so peak RAM/VRAM never overlaps (~2x avoidance on A1d).
        match backend {
          Tiling2V7ProverBackend::Cpu { key, .. } => {
            let k = key.take().ok_or(
              "verifier-only or already-dropped Tiling2V7Prover cannot prove",
            )?;
            drop(k);
          },
          Tiling2V7ProverBackend::Cuda { key, .. } => {
            let k = key.take().ok_or(
              "verifier-only or already-dropped Tiling2V7Prover cannot prove",
            )?;
            drop(k);
            multi_stark::cuda::release_device_memory();
          },
        }
        self.prove_v7_transient_on_device(traces, &narrow_claims, target_device)?
      },
      #[cfg(not(feature = "cuda"))]
      (_, Some(_)) => unreachable!("validated by validate_v7_device"),
    };
    self.finish_proof_outputs(&proof, &narrow_claims)
  }

  /// Verify a 1-shard Pure Protocol `v7` `PinnedBatchProof` against bincode
  /// `claims_bytes` using BOTH `multi-stark` (`System::verify_batch`) AND
  /// `whir_prover::verify_v7_batch_ref` (`Hop 3` / `PureVerifierV7` parity).
  pub fn verify_v7_pinned(
    &self,
    claims_bytes: &[u8],
    pinned_batch_proof_bytes: &[u8],
  ) -> Result<(), String> {
    verify_v7_batch_against_system_and_vk(
      &self.verifier_system,
      &self.vk_bytes,
      self.config.params,
      self.config.enforce_cdhz25_floor,
      claims_bytes,
      pinned_batch_proof_bytes,
    )
  }

  /// Verify a full 141-byte `F9 00 00 06` Protocol `v7` envelope against
  /// `claims_bytes` and this prover's verifying key.
  pub fn verify_v7_f900_envelope(
    &self,
    claims_bytes: &[u8],
    f900_envelope_bytes: &[u8],
  ) -> Result<V7EnvelopeHeader, String> {
    let header = V7EnvelopeHeader::from_bytes(f900_envelope_bytes)?;
    if header.zk {
      return Err("expected F9 00 transparent v7 envelope, got F9 02 v7-zk".into());
    }
    if header.params != self.config.params {
      return Err(
        "F9 00 envelope FRI parameters disagree with Tiling2V7Prover params"
          .into(),
      );
    }
    if header.shrinker_vk_digest_64 != self.vk_digest_64() {
      return Err("F9 00 envelope shrinker_vk_digest_64 mismatch".into());
    }
    let expected_claims = decode_v7_claims_bytes(claims_bytes)?;
    if header.claim_digest_64 != v7_claim_digest_64(&expected_claims) {
      return Err("F9 00 envelope claim_digest_64 mismatch".into());
    }
    self.verify_v7_pinned(claims_bytes, &f900_envelope_bytes[V7_HEADER_LEN..])?;
    Ok(header)
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use multi_stark::p3_field::BasedVectorSpace;

  #[test]
  fn pinned_eval_v7_matches_horner_in_ext5() {
    fn horner(coeffs: &[u64], x: ExtVal5) -> ExtVal5 {
      coeffs
        .iter()
        .rev()
        .fold(ExtVal5::ZERO, |acc, &c| acc * x + ExtVal5::from_u64(c))
    }

    let columns = [[1u64, 2, 3, 4], [5, 0, 7, 9], [13, 17, 19, 23]];
    let z = ExtVal5::from_basis_coefficients_slice(&[
      Val::from_u64(11),
      Val::from_u64(24),
      Val::from_u64(37),
      Val::from_u64(53),
      Val::from_u64(71),
    ])
    .expect("ext5 basis");
    let expected: Vec<ExtVal5> = columns.iter().map(|c| horner(c, z)).collect();
    let g = Val::two_adic_generator(2);
    for shift in [Val::ONE, Val::from_u64(7)] {
      let mut values = Vec::new();
      let mut x = shift;
      for _ in 0..4 {
        for c in &columns {
          let y = c
            .iter()
            .rev()
            .fold(Val::ZERO, |acc, &k| acc * x + Val::from_u64(k));
          values.push(y);
        }
        x *= g;
      }
      let mat = RowMajorMatrix::new(values, 3);
      assert_eq!(pinned_eval_v7::evaluate_columns(&mat, shift, z), expected);
    }
  }

  #[test]
  fn v7_claims_codec_roundtrip_and_rejects_malformed() {
    let claims = vec![
      vec![Val::from_u64(30), Val::from_u64(7), Val::from_u64(50), Val::ZERO],
      vec![Val::from_u64(31), Val::from_u64(1), Val::from_u64(2), Val::ZERO],
    ];
    let encoded = encode_v7_claims_bytes(&claims);
    let decoded = decode_v7_claims_bytes(&encoded).unwrap();
    assert_eq!(decoded, claims);

    // Digest matches `whir_prover::v7_wire::v7_claim_digest_64_from_claims`.
    let whir_claims: Vec<Vec<WhirVal>> = claims
      .iter()
      .map(|row| {
        row.iter().map(|v| WhirVal::from_u64(v.as_canonical_u64())).collect()
      })
      .collect();
    assert_eq!(
      v7_claim_digest_64(&claims),
      digest64_to_bytes(&whir_prover::v7_wire::v7_claim_digest_64_from_claims(
        &whir_claims
      ))
    );
    assert_eq!(
      v7_claim_digest_64(&claims),
      Blake2bDomain::V7Claim.hash_bytes(&encoded)
    );
    assert_ne!(
      v7_claim_digest_64(&claims),
      Blake2bDomain::V7VerifyingKey.hash_bytes(&encoded)
    );

    // Exact KATs + splice/empty distinctness + single-row parity with `whir_prover`.
    let to_hex = |bs: &[u8; 64]| -> String {
      const HEX: &[u8; 16] = b"0123456789abcdef";
      let mut out = String::with_capacity(128);
      for &b in bs {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
      }
      out
    };
    let c_12_3 = vec![
      vec![Val::from_u64(1), Val::from_u64(2)],
      vec![Val::from_u64(3)],
    ];
    let c_1_23 = vec![
      vec![Val::from_u64(1)],
      vec![Val::from_u64(2), Val::from_u64(3)],
    ];
    let c_123 = vec![vec![Val::from_u64(1), Val::from_u64(2), Val::from_u64(3)]];
    assert_eq!(
      to_hex(&v7_claim_digest_64(&c_12_3)),
      "9c27d5570463fa99eb3090525c72b09fb5d706d57d2adc6ee8965cebaa47cd4d\
       8abc4ca019b44b899c491e3efcba33bc5a19863a369376b9d4f7822aef4ab275"
    );
    assert_eq!(
      to_hex(&v7_claim_digest_64(&c_1_23)),
      "acba5c4b33242babc1015f7f212dc17a7c3cd5285d8bb3cbda85d26e319c75cf\
       39e56d548d663e466b9135e3db50b2997fa211d33a9acde8072763f003c4c211"
    );
    assert_ne!(v7_claim_digest_64(&c_12_3), v7_claim_digest_64(&c_1_23));
    assert_ne!(v7_claim_digest_64(&c_12_3), v7_claim_digest_64(&c_123));
    assert_ne!(v7_claim_digest_64(&c_1_23), v7_claim_digest_64(&c_123));
    assert_ne!(v7_claim_digest_64(&[]), v7_claim_digest_64(&[vec![]]));
    assert_eq!(
      v7_claim_digest_64(&c_123),
      digest64_to_bytes(&whir_prover::v7_claim_digest_64_from_row(&[
        WhirVal::from_u64(1),
        WhirVal::from_u64(2),
        WhirVal::from_u64(3),
      ]))
    );

    // Reject empty, truncated, trailing, and non-canonical Goldilocks modulus.
    assert!(decode_v7_claims_bytes(&0u64.to_le_bytes()).is_err());
    assert!(decode_v7_claims_bytes(&encoded[..encoded.len() - 1]).is_err());
    let mut with_trailing = encoded.clone();
    with_trailing.push(0);
    assert!(decode_v7_claims_bytes(&with_trailing).is_err());

    let mut non_canon = encoded;
    let last_word = non_canon.len() - 8;
    non_canon[last_word..].copy_from_slice(&Val::ORDER_U64.to_le_bytes());
    assert!(
      decode_v7_claims_bytes(&non_canon)
        .unwrap_err()
        .contains("Goldilocks modulus")
    );
  }

  #[test]
  fn tiling2_v7_default_params_pass_cdhz25_and_cpu_guard_rejects_gpu() {
    check_cdhz25_params(&TILING2_V7_DEFAULT_PARAMS).unwrap();
    assert_eq!(TILING2_V7_DEFAULT_PARAMS.log_blowup, 4);
    assert_eq!(TILING2_V7_DEFAULT_PARAMS.num_queries, 142);
    assert_eq!(TILING2_V7_DEFAULT_PARAMS.max_log_arity, 4);
    assert_eq!(TILING2_V7_DEFAULT_PARAMS.log_final_poly_len, 8);
    assert_eq!(TILING2_V7_DEFAULT_PARAMS.query_proof_of_work_bits, 28);
    assert_eq!(TILING2_V7_DEFAULT_PARAMS.commit_proof_of_work_bits, 0);

    assert!(validate_v7_device(Some(-1)).is_err());
    if !cfg!(feature = "cuda") {
      let err = validate_v7_device(Some(0)).unwrap_err();
      assert!(err.contains("CPU-only"), "unexpected error: {err}");
    }
  }
}

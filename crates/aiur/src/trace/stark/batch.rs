//! Bounded trace shards and verifier-only keys. Function rows may be partitioned
//! freely; memory rows remain consecutive and are closed by the batch preamble.
use super::*;
use multi_stark::{
  batch::{BatchMessage, Retention},
  pinning::BatchPins,
  system::Circuit,
  witness::{PreparedWitness, TraceGenerator, TraceSource},
};
use std::sync::Arc;

/// A streamed batch authenticates one public claim across independently
/// executed records. Memory intervals are half-open and width-separated.
pub struct StreamPlan {
  pub shards: usize,
  pub memory_intervals: Vec<(u64, u64, u64)>,
  pub retention: Retention,
}

/// Per-phase wall-clock breakdown of a streamed batch proof, in seconds.
///
/// Emitted on stderr when `AIUR_PHASE_TIMERS` or `AIUR_POPULATION_REPORT` is
/// set, and returned on [`Streamed`] / [`super::streaming::IncrementalRun`] so
/// callers can attribute time across round-one commitment, round-two
/// regeneration, shard proving, and batch self-verification.
#[derive(Clone, Copy, Debug, Default, serde::Deserialize, Serialize)]
pub struct PhaseTimings {
  pub round1_seconds: f64,
  pub round2_seconds: f64,
  pub s1_commit_r1_seconds: f64,
  pub s1_commit_r2_seconds: f64,
  pub shard_prove_seconds: f64,
  pub verify_seconds: f64,
  pub shards_total: usize,
  pub shards_retained: usize,
  pub shards_regenerated: usize,
  pub stage1_trees_reused: usize,
  #[serde(default)]
  pub stage1_1x_reused: usize,
  #[serde(default)]
  pub stage1_1x_evicted: usize,
  #[serde(default)]
  pub host_cache_shards: usize,
}

/// A streamed proof, the time its prover waited for witnesses, whether
/// they were built ahead of it, and per-phase prover timings.
pub struct Streamed {
  pub proof: BatchProof,
  pub stall: std::time::Duration,
  pub pipelined: bool,
  pub phases: PhaseTimings,
}

/// The threads that build a lane's next trace-shard witness while its
/// prover commits or proves the current one. Population runs on its own
/// operating-system thread inside this pool, never on the prover's threads,
/// so it always starts and cannot wait behind a caller blocked in a join.
pub struct ShardFeed {
  #[cfg(feature = "parallel")]
  pool: rayon::ThreadPool,
}

impl ShardFeed {
  /// A feed of `threads` population threads.
  pub fn new(threads: usize) -> Result<Self, String> {
    #[cfg(feature = "parallel")]
    {
      let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads.max(1))
        .thread_name(|i| format!("aiur-population-{i}"))
        .build()
        .map_err(|e| e.to_string())?;
      Ok(Self { pool })
    }
    #[cfg(not(feature = "parallel"))]
    {
      let _ = threads;
      Ok(Self {})
    }
  }

  /// A feed as wide as the calling thread's pool.
  pub fn matching_current() -> Result<Self, String> {
    #[cfg(feature = "parallel")]
    let threads = rayon::current_num_threads();
    #[cfg(not(feature = "parallel"))]
    let threads = 1;
    Self::new(threads)
  }

  pub(super) fn install<R: Send>(&self, work: impl FnOnce() -> R + Send) -> R {
    #[cfg(feature = "parallel")]
    {
      self.pool.install(work)
    }
    #[cfg(not(feature = "parallel"))]
    {
      work()
    }
  }
}

/// Copy a run of rows. One shard of a large trace is gigabytes, so a serial
/// `to_vec` cost more than committing the shard on a GPU.
#[cfg(test)]
fn copy_rows(values: &[Val]) -> Vec<Val> {
  #[cfg(feature = "parallel")]
  {
    const CHUNK: usize = 1 << 16;
    if values.len() > 4 * CHUNK {
      let mut copy = Val::zero_vec(values.len());
      copy
        .par_chunks_mut(CHUNK)
        .zip(values.par_chunks(CHUNK))
        .for_each(|(to, from)| to.copy_from_slice(from));
      return copy;
    }
  }
  values.to_vec()
}

/// The batch FRI parameters as five `u64` little-endian words:
/// `log_final_poly_len`, `max_log_arity`, `num_queries`,
/// `commit_proof_of_work_bits`, `query_proof_of_work_bits`. The verifying
/// key does not bind them, so caches of proofs key on these bytes.
pub fn fri_parameter_bytes(p: Parameters) -> Vec<u8> {
  let fri = p.fri();
  [
    fri.log_final_poly_len,
    fri.max_log_arity,
    fri.num_queries,
    fri.commit_proof_of_work_bits,
    fri.query_proof_of_work_bits,
  ]
  .iter()
  .flat_map(|&word| (word as u64).to_le_bytes())
  .collect()
}

/// Stage-one traces ready for batch proving: host rows, plus the device
/// record of the function circuits the GPU fills
/// (`AIUR_GPU_TRACE=generated`), whose host matrices are empty placeholders.
#[cfg(test)]
pub struct StageOne {
  pub traces: Vec<RowMajorMatrix<Val>>,
  #[cfg(feature = "cuda")]
  device: Option<Arc<gpu::DeviceRecord>>,
}

#[cfg(test)]
impl StageOne {
  pub fn host(traces: Vec<RowMajorMatrix<Val>>) -> Self {
    Self {
      traces,
      #[cfg(feature = "cuda")]
      device: None,
    }
  }

  /// Heights of device-populated circuits, by circuit; empty without any.
  fn device_heights(&self) -> Vec<Option<usize>> {
    #[cfg(feature = "cuda")]
    if let Some(device) = &self.device {
      return (0..self.traces.len()).map(|ci| device.height(ci)).collect();
    }
    vec![]
  }

  fn height(&self, ci: usize, device: &[Option<usize>]) -> usize {
    device
      .get(ci)
      .copied()
      .flatten()
      .unwrap_or_else(|| self.traces[ci].height())
  }

  /// Stage-one cells, on the host and the device, for resource plans.
  pub fn cells(&self) -> u64 {
    let device = self.device_heights();
    (0..self.traces.len())
      .map(|ci| (self.height(ci, &device) * self.traces[ci].width) as u64)
      .sum()
  }
}

/// Arguments for a memory-segment boundary message (`[MEMSEG, width, ptr]`).
pub fn memseg_args(width: usize, ptr: Val) -> [Val; 3] {
  [Val::from_u64(MEMSEG), Val::from_usize(width), ptr]
}

/// Decode only trusted compiler output (or compare its digest with a trusted
/// key). A key is a statement, not evidence that its program is the intended one.
pub struct VerifyingKey {
  system: System<GoldilocksBlake3V6Config>,
  cp: CommitmentParameters,
  fp: FriParameters,
  admission: Arc<std::sync::OnceLock<SystemAdmission>>,
}
impl Clone for VerifyingKey {
  fn clone(&self) -> Self {
    // Already accepted, possibly through the test-only waiver or multi-arity
    // compact-root shape limits.
    let bounds = stark_key::security::ShapeLimits {
      max_log_arity: self.fp.max_log_arity,
      max_log_final_poly_len: self.fp.log_final_poly_len,
    };
    Self::decode_with_bounds(&self.to_bytes(), None, bounds)
      .expect("valid VerifyingKey")
  }
}
impl std::fmt::Debug for VerifyingKey {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("VerifyingKey")
      .field("num_circuits", &self.num_circuits())
      .finish()
  }
}
impl VerifyingKey {
  /// Decode a key, rejecting parameters this adapter does not produce or
  /// that are below the security floor ([`stark_key::security`]).
  pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
    Self::decode_with_bounds(
      bytes,
      Some(stark_key::security::ShapeLimits::BINARY),
      stark_key::security::ShapeLimits::BINARY,
    )
  }
  /// Decode a key under an explicit FRI shape limit (e.g. compact 8-ary
  /// normalized roots with `max_log_arity <= 3` and `log_final_poly_len <= 8`),
  /// enforcing the Protocol v6 128-bit security floor
  /// ([`stark_key::security::check_with_shape`]).
  pub fn from_bytes_with_shape(
    bytes: &[u8],
    shape: stark_key::security::ShapeLimits,
  ) -> Result<Self, String> {
    Self::decode_with_bounds(bytes, Some(shape), shape)
  }
  /// [`Self::from_bytes`] without the security floor, for tests whose toy
  /// keys keep recursive verifier circuits small. A verifier must never trust
  /// a key decoded this way.
  #[doc(hidden)]
  pub fn from_bytes_below_floor(bytes: &[u8]) -> Result<Self, String> {
    Self::decode_with_bounds(
      bytes,
      None,
      stark_key::security::ShapeLimits::BINARY,
    )
  }
  #[cfg(test)]
  pub(super) fn from_bytes_below_floor_with_shape(
    bytes: &[u8],
    bounds: stark_key::security::ShapeLimits,
  ) -> Result<Self, String> {
    Self::decode_with_bounds(bytes, None, bounds)
  }
  fn decode_with_bounds(
    bytes: &[u8],
    floor: Option<stark_key::security::ShapeLimits>,
    bounds: stark_key::security::ShapeLimits,
  ) -> Result<Self, String> {
    let (system, cp, fp) = match floor {
      Some(shape) => stark_key::from_bytes_with_shape(bytes, shape)?,
      None => stark_key::from_bytes_below_floor(bytes)?,
    };
    if cp.cap_height != 0
      || !stark_key::security::LOG_BLOWUP_RANGE.contains(&cp.log_blowup)
      || fp.log_final_poly_len > bounds.max_log_final_poly_len
      || fp.max_log_arity == 0
      || fp.max_log_arity > bounds.max_log_arity
      || fp.num_queries == 0
    {
      return Err("unsupported Aiur proving parameters".into());
    }
    Ok(Self { system, cp, fp, admission: Arc::new(std::sync::OnceLock::new()) })
  }
  pub fn to_bytes(&self) -> Vec<u8> {
    stark_key::to_bytes(&self.system, self.cp, self.fp)
  }
  pub const fn commitment_parameters(&self) -> CommitmentParameters {
    self.cp
  }
  pub const fn fri_parameters(&self) -> FriParameters {
    self.fp
  }
  pub const fn system(&self) -> &System<GoldilocksBlake3V6Config> {
    &self.system
  }
  pub fn num_circuits(&self) -> usize {
    self.system.circuits.len()
  }
  pub fn admission(&self) -> &SystemAdmission {
    self
      .admission
      .get_or_init(|| analyze_system_admission(&self.system.circuits))
  }
  pub fn validate_preamble(
    &self,
    claim: &[Val],
    preamble: &multi_stark::batch::BatchPreamble<GoldilocksBlake3V6Config>,
  ) -> Result<(), String> {
    validate_preamble_with_admission(
      &self.system,
      self.admission(),
      self.cp.log_blowup,
      &[claim],
      preamble,
      false,
    )
  }
  /// Validate a single-shard normalized root preamble (`FixedRoot`), where
  /// each ROM width in `system` has exactly one `[0, end)` closure pair
  /// (permitting `0..0` when a ROM width has zero active entries).
  pub fn validate_normalized_preamble(
    &self,
    claim: &[Val],
    preamble: &multi_stark::batch::BatchPreamble<GoldilocksBlake3V6Config>,
  ) -> Result<(), String> {
    validate_preamble_with_admission(
      &self.system,
      self.admission(),
      self.cp.log_blowup,
      &[claim],
      preamble,
      true,
    )
  }
  pub fn verify(
    &self,
    claims: &[Vec<Val>],
    proof: &BatchProof,
  ) -> Result<(), String> {
    verify_with_admission_and_htensor_cap(
      &self.system,
      Some(self.admission()),
      self.cp.log_blowup,
      claims,
      proof,
      false,
      stark_key::security::DEFAULT_HTENSOR_CAP,
    )
  }
  /// Verify a batch proof while enforcing that every active circuit's trace
  /// `log_degree` in every shard header and shard proof is `<= max_log_degree`.
  pub fn verify_with_log_degree_cap(
    &self,
    claims: &[Vec<Val>],
    proof: &BatchProof,
    max_log_degree: usize,
  ) -> Result<(), String> {
    check_batch_max_log_degree(proof, max_log_degree)?;
    self.verify(claims, proof)
  }
  /// Opt-in 64.0-bit post-quantum QROM batch verifier enforcing active trace
  /// `log_degree <= QROM64_INNER_MAX_LOG_DEGREE` (`23`) across all shards.
  pub fn verify_qrom64(
    &self,
    claims: &[Vec<Val>],
    proof: &BatchProof,
  ) -> Result<(), String> {
    self.verify_with_log_degree_cap(claims, proof, QROM64_INNER_MAX_LOG_DEGREE)
  }
  /// Verify a single-shard normalized root proof (`FixedRoot` /
  /// `Backend::prove_normalized`).
  pub fn verify_normalized(
    &self,
    claims: &[Vec<Val>],
    proof: &BatchProof,
  ) -> Result<(), String> {
    verify_with_admission_and_htensor_cap(
      &self.system,
      Some(self.admission()),
      self.cp.log_blowup,
      claims,
      proof,
      true,
      stark_key::security::DEFAULT_HTENSOR_CAP,
    )
  }
}

/// Maximum active trace log-degree enforced for 64.0-bit post-quantum QROM
/// soundness on inner Protocol `v6` pinned batches (`BatchLogDegLE 23` in
/// `Ix.Cert.MultiStark.BatchLogDeg23`).
pub const QROM64_INNER_MAX_LOG_DEGREE: usize = 23;

/// Fail-closed check that every active circuit's `log_degree` across every
/// shard header and shard proof in `proof` is `<= max_log_degree`.
///
/// Returns the maximum active `log_degree` seen on success, or an explicit
/// error if the batch has no shards, mismatched header/proof counts, an empty
/// `log_degrees` vector, or any active `log_degree > max_log_degree`.
pub fn check_batch_max_log_degree(
  proof: &BatchProof,
  max_log_degree: usize,
) -> Result<usize, String> {
  if proof.preamble.headers.is_empty()
    || proof.preamble.headers.len() != proof.proofs.len()
  {
    return Err(
      "batch log_degree cap: empty or mismatched shard headers/proofs".into(),
    );
  }
  let mut max_seen = 0usize;
  for (si, (hdr, shard_proof)) in
    proof.preamble.headers.iter().zip(&proof.proofs).enumerate()
  {
    if hdr.log_degrees.is_empty() {
      return Err(format!(
        "batch log_degree cap: shard {si} header has no active circuits"
      ));
    }
    if shard_proof.log_degrees.is_empty() {
      return Err(format!(
        "batch log_degree cap: shard {si} proof has no active circuits"
      ));
    }
    for (pos, &ld) in hdr.log_degrees.iter().enumerate() {
      let ld_usize = usize::from(ld);
      if ld_usize > max_log_degree {
        return Err(format!(
          "batch log_degree cap: shard {si} header active circuit #{pos} \
           log_degree {ld_usize} exceeds max_log_degree cap {max_log_degree}"
        ));
      }
      if ld_usize > max_seen {
        max_seen = ld_usize;
      }
    }
    for (pos, &ld) in shard_proof.log_degrees.iter().enumerate() {
      let ld_usize = usize::from(ld);
      if ld_usize > max_log_degree {
        return Err(format!(
          "batch log_degree cap: shard {si} proof active circuit #{pos} \
           log_degree {ld_usize} exceeds max_log_degree cap {max_log_degree}"
        ));
      }
      if ld_usize > max_seen {
        max_seen = ld_usize;
      }
    }
  }
  Ok(max_seen)
}

/// Maximum number of `MEMSEG` closure pairs permitted in a batch preamble
/// (`2 * MAX_CLOSURE_PAIRS` messages), matching `StarkVerifier.lean` and
/// `Ix.Cert.MultiStark.Preamble`.
pub const MAX_CLOSURE_PAIRS: usize = 65536;

/// Canonical Goldilocks prime `p = 2^64 - 2^32 + 1`.
const GOLDILOCKS_P: u64 = Val::ORDER_U64;
const GOLDILOCKS_P_MINUS_1: u64 = GOLDILOCKS_P - 1;

#[inline]
fn gf_add(a: u64, b: u64) -> u64 {
  (Val::from_u64(a) + Val::from_u64(b)).as_canonical_u64()
}

#[inline]
fn gf_mul(a: u64, b: u64) -> u64 {
  (Val::from_u64(a) * Val::from_u64(b)).as_canonical_u64()
}

#[inline]
fn gf_neg(a: u64) -> u64 {
  if a == 0 { 0 } else { GOLDILOCKS_P - a }
}

/// Canonical affine linear form `c + Σ coeff * var(key)` over `Main` variables,
/// where `key = col * 2 + (offset == Next)`. Sorted by `key` with nonzero
/// canonical coefficients `< p`. Exact mirror of
/// `Ix.Cert.MultiStark.AdmissionSpec.Affine`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
struct Affine {
  c: u64,
  terms: Vec<(u64, u64)>,
}

impl Affine {
  fn constant(c: u64) -> Self {
    Self { c: c % GOLDILOCKS_P, terms: Vec::new() }
  }

  fn main_cur(col: u32) -> Self {
    Self { c: 0, terms: vec![(u64::from(col) * 2, 1)] }
  }

  fn main_next(col: u32) -> Self {
    Self { c: 0, terms: vec![(u64::from(col) * 2 + 1, 1)] }
  }

  fn neg(&self) -> Self {
    Self {
      c: gf_neg(self.c),
      terms: self.terms.iter().map(|&(k, v)| (k, gf_neg(v))).collect(),
    }
  }

  fn scale(&self, s: u64) -> Self {
    if s == 0 {
      return Self::constant(0);
    }
    if s == 1 {
      return self.clone();
    }
    Self {
      c: gf_mul(self.c, s),
      terms: self.terms.iter().map(|&(k, v)| (k, gf_mul(v, s))).collect(),
    }
  }

  fn add(&self, other: &Self) -> Self {
    let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < self.terms.len() && j < other.terms.len() {
      let (ka, va) = self.terms[i];
      let (kb, vb) = other.terms[j];
      if ka < kb {
        terms.push((ka, va));
        i += 1;
      } else if kb < ka {
        terms.push((kb, vb));
        j += 1;
      } else {
        let s = gf_add(va, vb);
        if s != 0 {
          terms.push((ka, s));
        }
        i += 1;
        j += 1;
      }
    }
    terms.extend_from_slice(&self.terms[i..]);
    terms.extend_from_slice(&other.terms[j..]);
    Self { c: gf_add(self.c, other.c), terms }
  }

  fn sub(&self, other: &Self) -> Self {
    let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < self.terms.len() && j < other.terms.len() {
      let (ka, va) = self.terms[i];
      let (kb, vb) = other.terms[j];
      if ka < kb {
        terms.push((ka, va));
        i += 1;
      } else if kb < ka {
        terms.push((kb, gf_neg(vb)));
        j += 1;
      } else {
        let s = gf_add(va, gf_neg(vb));
        if s != 0 {
          terms.push((ka, s));
        }
        i += 1;
        j += 1;
      }
    }
    terms.extend_from_slice(&self.terms[i..]);
    for &(kb, vb) in &other.terms[j..] {
      terms.push((kb, gf_neg(vb)));
    }
    Self { c: gf_add(self.c, gf_neg(other.c)), terms }
  }

  #[inline]
  fn as_const(&self) -> Option<u64> {
    if self.terms.is_empty() { Some(self.c) } else { None }
  }

  #[inline]
  fn is_cur_only(&self) -> bool {
    self.terms.iter().all(|&(k, _)| k % 2 == 0)
  }

  /// Check `self == target` or `self == -target`.
  fn eq_up_to_sign(&self, target: &Self) -> bool {
    self == target || *self == target.neg()
  }
}

/// Extract `col.index` if `nodes[idx]` is `Node::Neg(Node::Var(Main, Current, col))`.
fn neg_main_cur_col(
  nodes: &[multi_stark::graph::Node<Val>],
  idx: usize,
) -> Option<u32> {
  use multi_stark::{
    expr::{RowOffset, Source as Column},
    graph::Node,
  };
  match nodes.get(idx) {
    Some(Node::Neg(inner)) => match nodes.get(inner.0 as usize) {
      Some(Node::Var(col))
        if col.source == Column::Main && col.offset == RowOffset::Current =>
      {
        Some(col.index)
      },
      _ => None,
    },
    _ => None,
  }
}

/// Compute `Option<Affine>` for every node in topological order.
/// When `allow_next == false`, only `Var(Main, Current, _)` is affine;
/// when `allow_next == true`, `Var(Main, Next, _)` is also affine.
fn compute_affines(
  nodes: &[multi_stark::graph::Node<Val>],
  allow_next: bool,
) -> Vec<Option<Affine>> {
  use multi_stark::{
    expr::{RowOffset, Source as Column},
    graph::Node,
  };
  let mut out: Vec<Option<Affine>> = Vec::with_capacity(nodes.len());
  for (i, node) in nodes.iter().enumerate() {
    let a = match *node {
      Node::Const(c) => Some(Affine::constant(c.as_canonical_u64())),
      Node::Var(col) if col.source == Column::Main => match col.offset {
        RowOffset::Current => Some(Affine::main_cur(col.index)),
        RowOffset::Next if allow_next => Some(Affine::main_next(col.index)),
        _ => None,
      },
      Node::Neg(x) if (x.0 as usize) < i => {
        out[x.0 as usize].as_ref().map(Affine::neg)
      },
      Node::Add(x, y) if (x.0 as usize) < i && (y.0 as usize) < i => out
        [x.0 as usize]
        .as_ref()
        .zip(out[y.0 as usize].as_ref())
        .map(|(l, r)| l.add(r)),
      Node::Sub(x, y) if (x.0 as usize) < i && (y.0 as usize) < i => out
        [x.0 as usize]
        .as_ref()
        .zip(out[y.0 as usize].as_ref())
        .map(|(l, r)| l.sub(r)),
      Node::Mul(x, y) if (x.0 as usize) < i && (y.0 as usize) < i => {
        match (out[x.0 as usize].as_ref(), out[y.0 as usize].as_ref()) {
          (Some(l), Some(r)) => {
            if let Some(c) = l.as_const() {
              Some(r.scale(c))
            } else {
              r.as_const().map(|c| l.scale(c))
            }
          },
          _ => None,
        }
      },
      _ => None,
    };
    out.push(a);
  }
  out
}

/// Decompose `nodes[id]` along `Node::Mul` into `(is_transition_count, affine_factors)`.
/// Returns `false` if any leaf factor is neither `Node::IsTransition` nor affine.
fn collect_mul_factors_ext(
  nodes: &[multi_stark::graph::Node<Val>],
  id: usize,
  affs: &[Option<Affine>],
  trans_count: &mut usize,
  factors: &mut Vec<Affine>,
) -> bool {
  use multi_stark::graph::Node;
  if let Some(Some(a)) = affs.get(id) {
    factors.push(a.clone());
    return true;
  }
  match nodes.get(id) {
    Some(Node::IsTransition) => {
      *trans_count += 1;
      true
    },
    Some(Node::Mul(x, y)) => {
      let (xi, yi) = (x.0 as usize, y.0 as usize);
      if xi >= id || yi >= id {
        return false;
      }
      collect_mul_factors_ext(nodes, xi, affs, trans_count, factors)
        && collect_mul_factors_ext(nodes, yi, affs, trans_count, factors)
    },
    Some(Node::Neg(x)) => {
      let xi = x.0 as usize;
      if xi >= id {
        return false;
      }
      collect_mul_factors_ext(nodes, xi, affs, trans_count, factors)
    },
    _ => false,
  }
}

/// Check whether `zero_factors` contains an equation matching
/// `(req_trans, [±req_a, ±req_b])`.
fn has_zero_eq(
  zero_factors: &[(usize, Vec<Affine>)],
  req_trans: usize,
  req_a: &Affine,
  req_b: &Affine,
) -> bool {
  zero_factors.iter().any(|(tc, fs)| {
    *tc == req_trans
      && fs.len() == 2
      && ((fs[0].eq_up_to_sign(req_a) && fs[1].eq_up_to_sign(req_b))
        || (fs[0].eq_up_to_sign(req_b) && fs[1].eq_up_to_sign(req_a)))
  })
}

/// Extract the ROM payload width from a **strictly canonical segmented `<ROM:w>`**
/// circuit matching `crates/aiur/src/trace/stark/rom.rs:143-290` AND
/// `Ix.Cert.MultiStark.AdmissionSpec.circuitMemsegWidth?` EXACTLY:
/// - `preprocessed_height == 0` and `preprocessed_width == 0`,
/// - `lanes ∈ {1, rom_lanes(w)}`, `main_width == 1 + lanes * (w + 2)` (`3 + w`
///   for scalar `lanes == 1`), `lookups.len() == lanes + 2`,
/// - exact `lanes` `ROM = 2` pulls (`mult = -count_l`,
///   `args = [2, w, addr + l, payload_l...]`),
/// - exact paired `MEMSEG = 16` push (`mult = active_0`, `args = [16, w, addr]`)
///   and pull (`mult = -active_0`, `args = [16, w, addr + 1]` for scalar or
///   `[16, w, base_addr + Σ active_l]` for vectorized — rejecting self-cancelling
///   `addr` vs `addr`!),
/// - exact AIR `zeros`:
///   - `active_l * (active_l - 1) = 0` for every lane `l`,
///   - `count_l * (1 - active_l) = 0` for every lane `l`,
///   - intra-row prefix `active_{l+1} * (1 - active_l) = 0` for `l < lanes - 1`,
///   - inter-row prefix `IsTransition * active_0' * (active_{lanes-1} - 1) = 0`,
///   - inter-row address step `IsTransition * active_0' * (addr' - addr - lanes) = 0`.
pub fn circuit_memseg_width(circuit: &Circuit<Val>) -> Option<u64> {
  if circuit.preprocessed_height != 0
    || circuit.preprocessed_width != 0
    || circuit.graph.lookups.len() < 3
  {
    return None;
  }
  let nodes = &circuit.graph.nodes;
  let affs = compute_affines(nodes, true);

  // Find candidate payload width `w` from a `MEMSEG = 16` lookup.
  let mut candidate_w: Option<u64> = None;
  for lk in &circuit.graph.lookups {
    if lk.args.len() == 3 {
      let ch = affs
        .get(lk.args[0].0 as usize)
        .and_then(|o| o.as_ref())
        .and_then(Affine::as_const);
      let w = affs
        .get(lk.args[1].0 as usize)
        .and_then(|o| o.as_ref())
        .and_then(Affine::as_const);
      if ch == Some(MEMSEG)
        && let Some(wv) = w
      {
        candidate_w = Some(wv);
        break;
      }
    }
  }
  let w_val = candidate_w?;
  let w_usize = usize::try_from(w_val).ok()?;
  let num_lookups = circuit.graph.lookups.len();
  let lanes = num_lookups.checked_sub(2)?;
  if lanes != 1 && lanes != rom_lanes(w_usize) {
    return None;
  }
  let stride = w_usize.checked_add(2)?;
  let expected_main_width =
    lanes.checked_mul(stride).and_then(|n| n.checked_add(1))?;
  if circuit.main_width != expected_main_width {
    return None;
  }

  let one = Affine::constant(1);
  let rom_ch = Affine::constant(ROM);
  let memseg_ch = Affine::constant(MEMSEG);
  let w_aff = Affine::constant(w_val);

  // Helper to check a lookup's (mult, args) against expected affines.
  let lookup_matches = |lk: &Lookup<multi_stark::graph::NodeId>,
                        exp_mult: &Affine,
                        exp_args: &[Affine]|
   -> bool {
    if lk.args.len() != exp_args.len() {
      return false;
    }
    if affs.get(lk.multiplicity.0 as usize).and_then(|o| o.as_ref())
      != Some(exp_mult)
    {
      return false;
    }
    lk.args.iter().zip(exp_args).all(|(id, exp)| {
      affs.get(id.0 as usize).and_then(|o| o.as_ref()) == Some(exp)
    })
  };

  // Decompose `zeros` once for AIR constraint matching.
  let mut zero_factors: Vec<(usize, Vec<Affine>)> =
    Vec::with_capacity(circuit.graph.zeros.len());
  for z in &circuit.graph.zeros {
    let mut tc = 0usize;
    let mut fs = Vec::new();
    if collect_mul_factors_ext(nodes, z.0 as usize, &affs, &mut tc, &mut fs) {
      zero_factors.push((tc, fs));
    }
  }

  let mut matched_lookups = vec![false; num_lookups];
  let mut match_one = |exp_mult: &Affine, exp_args: &[Affine]| -> bool {
    for (i, lk) in circuit.graph.lookups.iter().enumerate() {
      if !matched_lookups[i] && lookup_matches(lk, exp_mult, exp_args) {
        matched_lookups[i] = true;
        return true;
      }
    }
    false
  };

  if lanes == 1 {
    // Scalar layout: col 0 = count, col 1 = active, col 2 = addr, cols 3..3+w = payload.
    let count = Affine::main_cur(0);
    let active = Affine::main_cur(1);
    let addr = Affine::main_cur(2);
    let active_next = Affine::main_next(1);
    let addr_next = Affine::main_next(2);

    // 1. ROM pull
    let mut rom_args = Vec::with_capacity(3 + w_usize);
    rom_args.push(rom_ch);
    rom_args.push(w_aff.clone());
    rom_args.push(addr.clone());
    for j in 0..w_usize {
      rom_args.push(Affine::main_cur(u32::try_from(3 + j).ok()?));
    }
    if !match_one(&count.neg(), &rom_args) {
      return None;
    }
    // 2. MEMSEG push (+active, [16, w, addr]) & pull (-active, [16, w, addr + 1])
    if !match_one(&active, &[memseg_ch.clone(), w_aff.clone(), addr.clone()]) {
      return None;
    }
    if !match_one(&active.neg(), &[memseg_ch, w_aff, addr.add(&one)]) {
      return None;
    }
    // 3. Exact 4 scalar AIR constraints (`rom.rs:159-164`)
    if !has_zero_eq(&zero_factors, 0, &active, &active.sub(&one)) {
      return None;
    }
    if !has_zero_eq(&zero_factors, 0, &count, &one.sub(&active)) {
      return None;
    }
    if !has_zero_eq(&zero_factors, 1, &active_next, &active.sub(&one)) {
      return None;
    }
    let addr_step = addr_next.sub(&addr).sub(&one);
    if !has_zero_eq(&zero_factors, 1, &active_next, &addr_step) {
      return None;
    }
    return Some(w_val);
  }

  // Vectorized K-lane layout (`rom.rs:198-277`):
  // col 0 = base_addr, lane l has count = 1 + l*stride, active = 1 + l*stride + 1,
  // payload = 1 + l*stride + 2 .. + w.
  let base_addr = Affine::main_cur(0);
  let base_addr_next = Affine::main_next(0);
  let count_col = |l: usize| u32::try_from(1 + l * stride).ok();
  let active_col = |l: usize| u32::try_from(1 + l * stride + 1).ok();

  // 1. K ROM pulls
  for l in 0..lanes {
    let c_col = count_col(l)?;
    let lane_addr = if l == 0 {
      base_addr.clone()
    } else {
      base_addr.add(&Affine::constant(l as u64))
    };
    let mut rom_args = Vec::with_capacity(3 + w_usize);
    rom_args.push(rom_ch.clone());
    rom_args.push(w_aff.clone());
    rom_args.push(lane_addr);
    for j in 0..w_usize {
      let p_col = u32::try_from(1 + l * stride + 2 + j).ok()?;
      rom_args.push(Affine::main_cur(p_col));
    }
    if !match_one(&Affine::main_cur(c_col).neg(), &rom_args) {
      return None;
    }
  }

  // 2. MEMSEG push (+active_0, [16, w, base_addr]) &
  //    MEMSEG pull (-active_0, [16, w, base_addr + Σ active_l])
  let active_0_col = active_col(0)?;
  let active_0 = Affine::main_cur(active_0_col);
  let active_0_next = Affine::main_next(active_0_col);
  let mut end_addr = base_addr.clone();
  for l in 0..lanes {
    end_addr = end_addr.add(&Affine::main_cur(active_col(l)?));
  }
  if !match_one(
    &active_0,
    &[memseg_ch.clone(), w_aff.clone(), base_addr.clone()],
  ) {
    return None;
  }
  if !match_one(&active_0.neg(), &[memseg_ch, w_aff, end_addr]) {
    return None;
  }

  // 3. Exact 3*K + 1 vectorized AIR constraints (`rom.rs:215-238`)
  for l in 0..lanes {
    let c_aff = Affine::main_cur(count_col(l)?);
    let a_aff = Affine::main_cur(active_col(l)?);
    if !has_zero_eq(&zero_factors, 0, &a_aff, &a_aff.sub(&one)) {
      return None;
    }
    if !has_zero_eq(&zero_factors, 0, &c_aff, &one.sub(&a_aff)) {
      return None;
    }
  }
  for l in 0..(lanes - 1) {
    let cur = Affine::main_cur(active_col(l)?);
    let nxt = Affine::main_cur(active_col(l + 1)?);
    if !has_zero_eq(&zero_factors, 0, &nxt, &one.sub(&cur)) {
      return None;
    }
  }
  let last_active = Affine::main_cur(active_col(lanes - 1)?);
  if !has_zero_eq(&zero_factors, 1, &active_0_next, &last_active.sub(&one)) {
    return None;
  }
  let base_step =
    base_addr_next.sub(&base_addr).sub(&Affine::constant(lanes as u64));
  if !has_zero_eq(&zero_factors, 1, &active_0_next, &base_step) {
    return None;
  }
  Some(w_val)
}

/// Fast interned boolean/non-negative affine prover over a circuit's `zeros`
/// (exact mirror of `Ix.Cert.MultiStark.AdmissionSpec.BoolAnalysis`).
///
/// Every expression proven by `is_proven_bool_aff` is mathematically guaranteed
/// to evaluate in `{0, 1}` on every row satisfying `circuit.graph.zeros`;
/// every expression proven by `is_proven_nonneg_send` is guaranteed to evaluate
/// in `[0, M]` for `M <= nodes.len() + main_width << p` (never negative / never
/// `p - count`).
struct BoolAnalysis {
  intern_map: FxHashMap<Affine, usize>,
  affs: Vec<Affine>,
  is_bool: Vec<bool>,
  multi_bool_ids: Vec<usize>,
  zero_vars: rustc_hash::FxHashSet<u32>,
  var_bool: rustc_hash::FxHashSet<u32>,
  var_le: FxHashMap<u32, rustc_hash::FxHashSet<u32>>,
  zwo_cols: FxHashMap<u32, rustc_hash::FxHashSet<u32>>,
  var_anc: FxHashMap<u32, Vec<usize>>,
  le_edges: FxHashMap<usize, Vec<usize>>,
  var_pos_sums: FxHashMap<u32, Vec<usize>>,
  disj_adj: Vec<Vec<usize>>,
  prod_set: rustc_hash::FxHashSet<(usize, usize)>,
  gate_vars: Vec<u32>,
  gated_cache: std::cell::RefCell<FxHashMap<u32, BoolAnalysis>>,
  nonneg_bound_cache: std::cell::RefCell<FxHashMap<usize, Option<u64>>>,
}

impl BoolAnalysis {
  fn build(
    nodes: &[multi_stark::graph::Node<Val>],
    zeros: &[multi_stark::graph::NodeId],
    node_affs: &[Option<Affine>],
  ) -> Self {
    Self::build_inner(nodes, zeros, node_affs, None)
  }

  fn build_inner(
    nodes: &[multi_stark::graph::Node<Val>],
    zeros: &[multi_stark::graph::NodeId],
    node_affs: &[Option<Affine>],
    assumed_one: Option<u32>,
  ) -> Self {
    use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
    use std::collections::VecDeque;

    let mut intern_map: HashMap<Affine, usize> = HashMap::default();
    let mut affs: Vec<Affine> = Vec::new();
    let mut is_bool: Vec<bool> = Vec::new();
    let intern = |a: Affine,
                  map: &mut HashMap<Affine, usize>,
                  vec: &mut Vec<Affine>,
                  ib: &mut Vec<bool>|
     -> usize {
      if let Some(&id) = map.get(&a) {
        return id;
      }
      let id = vec.len();
      map.insert(a.clone(), id);
      vec.push(a);
      ib.push(false);
      id
    };

    let zero_id =
      intern(Affine::constant(0), &mut intern_map, &mut affs, &mut is_bool);
    let one = Affine::constant(1);
    let one_id = intern(one.clone(), &mut intern_map, &mut affs, &mut is_bool);
    is_bool[zero_id] = true;
    is_bool[one_id] = true;

    let is_single_var = |a: &Affine| -> Option<u32> {
      if a.c == 0
        && a.terms.len() == 1
        && a.terms[0].0.is_multiple_of(2)
        && (a.terms[0].1 == 1 || a.terms[0].1 == GOLDILOCKS_P_MINUS_1)
      {
        u32::try_from(a.terms[0].0 / 2).ok()
      } else {
        None
      }
    };
    let is_one_minus_var = |a: &Affine| -> Option<u32> {
      if a.terms.len() == 1
        && a.terms[0].0.is_multiple_of(2)
        && ((a.c == 1 && a.terms[0].1 == GOLDILOCKS_P_MINUS_1)
          || (a.c == GOLDILOCKS_P_MINUS_1 && a.terms[0].1 == 1))
      {
        u32::try_from(a.terms[0].0 / 2).ok()
      } else {
        None
      }
    };

    let mut zero_vars: HashSet<u32> = HashSet::default();
    let mut prod_pairs: Vec<(usize, usize)> = Vec::new();
    let mut prod_set: HashSet<(usize, usize)> = HashSet::default();
    let mut triple_zeros: Vec<(usize, usize, usize)> = Vec::new();
    let mut linear_zeros: Vec<Affine> = Vec::new();

    let record_pair = |a: &Affine,
                       b: &Affine,
                       intern_map: &mut HashMap<Affine, usize>,
                       affs: &mut Vec<Affine>,
                       is_bool: &mut Vec<bool>,
                       zero_vars: &mut HashSet<u32>,
                       prod_pairs: &mut Vec<(usize, usize)>,
                       prod_set: &mut HashSet<(usize, usize)>|
     -> bool {
      let mut added = false;
      if (a == b || *a == b.neg())
        && let Some(v) = is_single_var(a)
      {
        added |= zero_vars.insert(v);
      }
      // Check boolean patterns `a * (a - 1) = 0`, `a * (1 - a) = 0`, etc.
      let mut mark_bool = |x: Affine| {
        let id = intern(x, intern_map, affs, is_bool);
        if !is_bool[id] {
          is_bool[id] = true;
          added = true;
        }
      };
      if *b == a.sub(&one) {
        mark_bool(a.clone());
        mark_bool(one.sub(a));
      } else if *a == b.sub(&one) {
        mark_bool(b.clone());
        mark_bool(one.sub(b));
      } else if a.add(b) == one {
        mark_bool(a.clone());
        mark_bool(b.clone());
      } else if *b == a.add(&one) {
        let na = a.neg();
        mark_bool(na.clone());
        mark_bool(one.sub(&na));
      } else if *a == b.add(&one) {
        let nb = b.neg();
        mark_bool(nb.clone());
        mark_bool(one.sub(&nb));
      } else if a.add(b) == one.neg() {
        mark_bool(a.neg());
        mark_bool(b.neg());
      }
      let aid = intern(a.clone(), intern_map, affs, is_bool);
      let bid = intern(b.clone(), intern_map, affs, is_bool);
      if prod_set.insert((aid, bid)) {
        prod_pairs.push((aid, bid));
        added = true;
      }
      if prod_set.insert((bid, aid)) {
        prod_pairs.push((bid, aid));
        added = true;
      }
      added
    };

    for z in zeros {
      let mut tc = 0usize;
      let mut fs = Vec::new();
      if collect_mul_factors_ext(
        nodes,
        z.0 as usize,
        node_affs,
        &mut tc,
        &mut fs,
      ) && tc == 0
        && fs.iter().all(Affine::is_cur_only)
      {
        if fs.len() == 1 {
          if let Some(v) = is_single_var(&fs[0]) {
            zero_vars.insert(v);
          } else if !fs[0].terms.is_empty() {
            linear_zeros.push(fs[0].clone());
          }
        } else if fs.len() == 2 {
          record_pair(
            &fs[0],
            &fs[1],
            &mut intern_map,
            &mut affs,
            &mut is_bool,
            &mut zero_vars,
            &mut prod_pairs,
            &mut prod_set,
          );
        } else if fs.len() == 3 {
          let mut lifted = false;
          if let Some(s) = assumed_one {
            for (sf, af, bf) in [
              (&fs[0], &fs[1], &fs[2]),
              (&fs[1], &fs[0], &fs[2]),
              (&fs[2], &fs[0], &fs[1]),
            ] {
              if is_single_var(sf) == Some(s) {
                record_pair(
                  af,
                  bf,
                  &mut intern_map,
                  &mut affs,
                  &mut is_bool,
                  &mut zero_vars,
                  &mut prod_pairs,
                  &mut prod_set,
                );
                lifted = true;
                break;
              }
            }
          }
          if !lifted {
            let i0 =
              intern(fs[0].clone(), &mut intern_map, &mut affs, &mut is_bool);
            let i1 =
              intern(fs[1].clone(), &mut intern_map, &mut affs, &mut is_bool);
            let i2 =
              intern(fs[2].clone(), &mut intern_map, &mut affs, &mut is_bool);
            triple_zeros.push((i0, i1, i2));
          }
        }
      }
    }

    // Track `le_edges`: `u -> {v}` meaning `u = 1 => v = 1` (for boolean `u, v`).
    let mut le_edges: HashMap<usize, HashSet<usize>> = HashMap::default();
    let mut zwo_cols: HashMap<u32, HashSet<u32>> = HashMap::default();

    prod_pairs
      .sort_by_key(|&(pi, qi)| affs[pi].terms.len() + affs[qi].terms.len());

    let drop_zero_vars_cow =
      |a: &Affine, zvars: &HashSet<u32>| -> Option<Affine> {
        if zvars.is_empty()
          || !a.terms.iter().any(|&(k, _)| {
            k % 2 == 0
              && u32::try_from(k / 2).is_ok_and(|col| zvars.contains(&col))
          })
        {
          return None;
        }
        Some(Affine {
          c: a.c,
          terms: a
            .terms
            .iter()
            .copied()
            .filter(|&(k, _)| {
              !(k % 2 == 0
                && u32::try_from(k / 2).is_ok_and(|col| zvars.contains(&col)))
            })
            .collect(),
        })
      };
    let extract_zero_vars = |d: &Affine,
                             intern_map: &HashMap<Affine, usize>,
                             is_bool: &[bool],
                             zero_vars: &mut HashSet<u32>|
     -> bool {
      if d.c != 0
        || d.terms.is_empty()
        || (d.terms.len() as u64) >= GOLDILOCKS_P
      {
        return false;
      }
      if let Some(v) = is_single_var(d) {
        return zero_vars.insert(v);
      }
      let c0 = d.terms[0].1;
      if c0 != 1 && c0 != GOLDILOCKS_P_MINUS_1 {
        return false;
      }
      let mut cols = Vec::with_capacity(d.terms.len());
      for &(k, coeff) in &d.terms {
        if k % 2 != 0 || coeff != c0 {
          return false;
        }
        let Ok(col) = u32::try_from(k / 2) else {
          return false;
        };
        if !intern_map
          .get(&Affine::main_cur(col))
          .is_some_and(|&id| is_bool[id])
        {
          return false;
        }
        cols.push(col);
      }
      let mut added = false;
      for col in cols {
        added |= zero_vars.insert(col);
      }
      added
    };

    let base_prod_len = prod_pairs.len();
    let base_aff_len = affs.len();
    let mut prev_zero_len = 0usize;
    let mut prev_bool_count = 0usize;
    let mut changed = true;
    let mut iters = 0usize;
    while changed && iters < 128 {
      changed = false;
      iters += 1;

      // 0. Discover zero-forced variables from self-annihilating boolean sums
      //    `±(x_1 + ... + x_m) * (x_1 + ... + x_m) = 0` and uniform-sign boolean
      //    linear zeros `±(x_1 + ... + x_m) = 0` (top-level analysis only; under
      //    `assumed_one = Some(s)` inactive sibling selectors already vanish via
      //    `zwo_cols` without re-projecting the whole group's `prod_pairs`).
      let cur_bool_count = is_bool.iter().filter(|&&b| b).count();
      if assumed_one.is_none()
        && (iters == 1
          || cur_bool_count > prev_bool_count
          || zero_vars.len() > prev_zero_len)
      {
        prev_bool_count = cur_bool_count;
        let mut z_changed = true;
        while z_changed {
          z_changed = false;
          for &(pi, qi) in &prod_pairs[..base_prod_len] {
            if pi > qi {
              continue;
            }
            let da_opt = drop_zero_vars_cow(&affs[pi], &zero_vars);
            let db_opt = drop_zero_vars_cow(&affs[qi], &zero_vars);
            let da = da_opt.as_ref().unwrap_or(&affs[pi]);
            let db = db_opt.as_ref().unwrap_or(&affs[qi]);
            if da.eq_up_to_sign(db)
              && extract_zero_vars(da, &intern_map, &is_bool, &mut zero_vars)
            {
              z_changed = true;
              changed = true;
            }
          }
          for lz in &linear_zeros {
            let dlz_opt = drop_zero_vars_cow(lz, &zero_vars);
            let dlz = dlz_opt.as_ref().unwrap_or(lz);
            if extract_zero_vars(dlz, &intern_map, &is_bool, &mut zero_vars) {
              z_changed = true;
              changed = true;
            }
          }
        }
      }

      // 0b. Project original `prod_pairs` and `is_bool` through newly discovered
      //     `zero_vars` (top-level only, when `zero_vars` actually grew).
      if assumed_one.is_none() && zero_vars.len() > prev_zero_len {
        prev_zero_len = zero_vars.len();
        let mut dropped_pairs: Vec<(Affine, Affine)> = Vec::new();
        for &(pi, qi) in &prod_pairs[..base_prod_len] {
          if pi > qi {
            continue;
          }
          let da_opt = drop_zero_vars_cow(&affs[pi], &zero_vars);
          let db_opt = drop_zero_vars_cow(&affs[qi], &zero_vars);
          if da_opt.is_none() && db_opt.is_none() {
            continue;
          }
          let da = da_opt.as_ref().unwrap_or(&affs[pi]);
          let db = db_opt.as_ref().unwrap_or(&affs[qi]);
          if da.terms.is_empty() || db.terms.is_empty() {
            continue;
          }
          let already = intern_map
            .get(da)
            .zip(intern_map.get(db))
            .is_some_and(|(&aid, &bid)| prod_set.contains(&(aid, bid)));
          if !already {
            dropped_pairs.push((da.clone(), db.clone()));
          }
        }
        if !dropped_pairs.is_empty() {
          for (a, b) in dropped_pairs {
            changed |= record_pair(
              &a,
              &b,
              &mut intern_map,
              &mut affs,
              &mut is_bool,
              &mut zero_vars,
              &mut prod_pairs,
              &mut prod_set,
            );
          }
        }
        let mut dropped_bools: Vec<Affine> = Vec::new();
        for id in 0..base_aff_len {
          if !is_bool[id] {
            continue;
          }
          if let Some(da) = drop_zero_vars_cow(&affs[id], &zero_vars)
            && !intern_map.get(&da).is_some_and(|&did| is_bool[did])
          {
            dropped_bools.push(da);
          }
        }
        for da in dropped_bools {
          let did = intern(da, &mut intern_map, &mut affs, &mut is_bool);
          if !is_bool[did] {
            is_bool[did] = true;
            changed = true;
          }
        }
      }

      for &(pi, qi) in &prod_pairs {
        if let (Some(s), Some(c)) =
          (is_one_minus_var(&affs[pi]), is_single_var(&affs[qi]))
        {
          zwo_cols.entry(s).or_default().insert(c);
        }
      }
      // Transitive closure of `zwo_cols`: `(1 - s) * p = 0` and `(1 - p) * c = 0`
      // imply `s = 0 => p = 0 => c = 0`, so `c` also vanishes at `s = 0`.
      let zwo_snap: Vec<(u32, Vec<u32>)> = zwo_cols
        .iter()
        .map(|(&s, cs)| (s, cs.iter().copied().collect()))
        .collect();
      for (s, ps) in &zwo_snap {
        for &p in ps {
          if let Some(grandchildren) = zwo_cols.get(&p).cloned() {
            let entry = zwo_cols.entry(*s).or_default();
            for gc in grandchildren {
              if entry.insert(gc) {
                changed = true;
              }
            }
          }
        }
      }

      // 1. Lift gated 3-factor zeros `s * a * b = 0` when `a` or `b` vanishes at `s = 0`.
      let mut new_pairs: Vec<(Affine, Affine)> = Vec::new();
      for &(i0, i1, i2) in &triple_zeros {
        for (si, ai, bi) in [(i0, i1, i2), (i1, i0, i2), (i2, i0, i1)] {
          if let Some(s) = is_single_var(&affs[si]) {
            let s_id_ok = intern_map
              .get(&Affine::main_cur(s))
              .is_some_and(|&sid| is_bool[sid]);
            if s_id_ok && !prod_set.contains(&(ai, bi)) {
              let zset = zwo_cols.get(&s);
              let zwo = |e: &Affine| -> bool {
                e.c == 0
                  && e.terms.iter().all(|&(k, _)| {
                    k % 2 == 0
                      && u32::try_from(k / 2).is_ok_and(|col| {
                        col == s
                          || zero_vars.contains(&col)
                          || zset.is_some_and(|zs| zs.contains(&col))
                      })
                  })
              };
              if zwo(&affs[ai]) || zwo(&affs[bi]) {
                new_pairs.push((affs[ai].clone(), affs[bi].clone()));
              }
            }
          }
        }
      }

      // 1b. Lift linear branch-sum equalities `L = 0` (`fs.len() == 1`):
      //     - `1 - Σ b_i = 0` (all `b_i ∈ bools`) => `Σ b_i = 1 ∈ bools` (pairwise disjoint).
      //     - `s - Σ b_i = 0` (`s ∈ bools`, all `b_i ∈ bools`) => `Σ b_i = s ∈ bools`
      //       (all `b_i` pairwise disjoint AND `b_i ≤ s`).
      for lz in &linear_zeros {
        let dlz_opt = drop_zero_vars_cow(lz, &zero_vars);
        let dlz = dlz_opt.as_ref().unwrap_or(lz);
        for cand in [dlz.clone(), dlz.neg()] {
          if cand.c == 1
            && cand.terms.len() >= 2
            && cand.terms.iter().all(|&(k, coeff)| {
              k % 2 == 0
                && coeff == GOLDILOCKS_P_MINUS_1
                && u32::try_from(k / 2).is_ok_and(|col| {
                  intern_map
                    .get(&Affine::main_cur(col))
                    .is_some_and(|&id| is_bool[id])
                })
            })
          {
            let b = one.sub(&cand);
            let bid = intern(b, &mut intern_map, &mut affs, &mut is_bool);
            if !is_bool[bid] {
              is_bool[bid] = true;
              changed = true;
            }
          } else if cand.c == 0 && cand.terms.len() >= 2 {
            let mut pos_single: Option<u32> = None;
            let mut neg_cols: Vec<u32> = Vec::new();
            let mut ok = true;
            for &(k, coeff) in &cand.terms {
              if k % 2 != 0 {
                ok = false;
                break;
              }
              let Ok(col) = u32::try_from(k / 2) else {
                ok = false;
                break;
              };
              if coeff == 1 {
                if pos_single.is_some() {
                  ok = false;
                  break;
                }
                pos_single = Some(col);
              } else if coeff == GOLDILOCKS_P_MINUS_1 {
                neg_cols.push(col);
              } else {
                ok = false;
                break;
              }
            }
            if ok
              && !neg_cols.is_empty()
              && let Some(s) = pos_single
            {
              let sid_opt = intern_map
                .get(&Affine::main_cur(s))
                .copied()
                .filter(|&id| is_bool[id]);
              let all_neg_bool = neg_cols.iter().all(|&c| {
                intern_map
                  .get(&Affine::main_cur(c))
                  .is_some_and(|&id| is_bool[id])
              });
              if let (Some(sid), true) = (sid_opt, all_neg_bool) {
                let b = Affine::main_cur(s).sub(&cand);
                let bid = intern(b, &mut intern_map, &mut affs, &mut is_bool);
                if !is_bool[bid] {
                  is_bool[bid] = true;
                  changed = true;
                }
                if le_edges.entry(bid).or_default().insert(sid) {
                  changed = true;
                }
                for &c in &neg_cols {
                  if let Some(&cid) = intern_map.get(&Affine::main_cur(c))
                    && le_edges.entry(cid).or_default().insert(sid)
                  {
                    changed = true;
                  }
                }
              }
            }
          }
        }
      }

      // 2. Boolean self-cancellation: `a * (±(1 - a) ± r) = 0 => a * r = 0`
      //    when `a` has `c == 0`, `a ∈ bools`, and `r` strictly shrinks `q`.
      for &(pi, qi) in &prod_pairs {
        let qc = affs[qi].c;
        if qc != 1 && qc != GOLDILOCKS_P_MINUS_1 {
          continue;
        }
        let p_aff = &affs[pi];
        if p_aff.c != 0 || p_aff.terms.is_empty() {
          continue;
        }
        let p_pos = if is_bool[pi] {
          Some(p_aff.clone())
        } else {
          let np = p_aff.neg();
          if intern_map.get(&np).is_some_and(|&id| is_bool[id]) {
            Some(np)
          } else {
            None
          }
        };
        if let Some(pa) = p_pos {
          let q_aff = &affs[qi];
          let r = if qc == 1 {
            one.sub(&pa).sub(q_aff)
          } else {
            one.sub(&pa).add(q_aff)
          };
          if r.c == 0
            && !r.terms.is_empty()
            && r.terms.len() < q_aff.terms.len()
          {
            let already = intern_map
              .get(&pa)
              .zip(intern_map.get(&r))
              .is_some_and(|(&a_id, &r_id)| prod_set.contains(&(a_id, r_id)));
            if !already {
              new_pairs.push((pa, r));
            }
          }
        }
      }

      // 2b. Product-zero term cancellation: if `p * q = 0` and `p * x_k = 0`
      //     for one or more single-variable terms `x_k` of `q`, drop those
      //     terms from `q` to obtain `p * q_red = 0`.
      let mut zero_with_vars: HashMap<usize, HashSet<u32>> = HashMap::default();
      for &(pi, qi) in &prod_pairs {
        if let Some(col) = is_single_var(&affs[qi]) {
          zero_with_vars.entry(pi).or_default().insert(col);
        }
      }
      for &(pi, qi) in &prod_pairs {
        if let Some(zcols) = zero_with_vars.get(&pi) {
          let q_aff = &affs[qi];
          let has_drop = q_aff.terms.iter().any(|&(k, _)| {
            k % 2 == 0 && u32::try_from(k / 2).is_ok_and(|c| zcols.contains(&c))
          });
          if has_drop {
            let terms: Vec<(u64, u64)> = q_aff
              .terms
              .iter()
              .copied()
              .filter(|&(k, _)| {
                !(k % 2 == 0
                  && u32::try_from(k / 2).is_ok_and(|c| zcols.contains(&c)))
              })
              .collect();
            if !terms.is_empty() {
              let q_red = Affine { c: q_aff.c, terms };
              let already = intern_map
                .get(&q_red)
                .is_some_and(|&rid| prod_set.contains(&(pi, rid)));
              if !already {
                new_pairs.push((affs[pi].clone(), q_red));
              }
            }
          }
        }
      }

      // 2c. Exhaustive boolean sum rule: if `B = x_1 + ... + x_m` (`m >= 2`,
      //     every `x_j` boolean) and `x_j * (B - 1) = 0` for every `x_j ∈ B`,
      //     then `B ∈ {0, 1}` (if all `x_j = 0`, `B = 0`; if some `x_j = 1`,
      //     `B - 1 = 0 => B = 1`).
      let mut cand_sums: HashSet<usize> = HashSet::default();
      for &(pi, qi) in &prod_pairs {
        if is_single_var(&affs[pi]).is_some()
          && (affs[qi].c == 1 || affs[qi].c == GOLDILOCKS_P_MINUS_1)
          && affs[qi].terms.len() >= 2
        {
          cand_sums.insert(qi);
        }
      }
      for qi in cand_sums {
        let q_aff = &affs[qi];
        let b_aff = if q_aff.c == GOLDILOCKS_P_MINUS_1 {
          one.add(q_aff)
        } else {
          one.sub(q_aff)
        };
        if b_aff.c != 0
          || b_aff.terms.len() < 2
          || !b_aff.terms.iter().all(|&(k, coeff)| k % 2 == 0 && coeff == 1)
        {
          continue;
        }
        let already_bool =
          intern_map.get(&b_aff).is_some_and(|&bid| is_bool[bid]);
        if already_bool {
          continue;
        }
        let all_ok = b_aff.terms.iter().all(|&(k, _)| {
          u32::try_from(k / 2).is_ok_and(|col| {
            let v_aff = Affine::main_cur(col);
            let neg_v_aff = v_aff.neg();
            let v_bool =
              intern_map.get(&v_aff).is_some_and(|&vid| is_bool[vid]);
            let hits_q = intern_map
              .get(&v_aff)
              .is_some_and(|&vid| prod_set.contains(&(vid, qi)))
              || intern_map
                .get(&neg_v_aff)
                .is_some_and(|&vid| prod_set.contains(&(vid, qi)));
            v_bool && hits_q
          })
        });
        if all_ok {
          let bid =
            intern(b_aff.clone(), &mut intern_map, &mut affs, &mut is_bool);
          if !is_bool[bid] {
            is_bool[bid] = true;
            changed = true;
          }
          for &(k, _) in &b_aff.terms {
            if let Ok(col) = u32::try_from(k / 2)
              && let Some(&vid) = intern_map.get(&Affine::main_cur(col))
              && le_edges.entry(vid).or_default().insert(bid)
            {
              changed = true;
            }
          }
        }
      }

      if !new_pairs.is_empty() {
        for (a, b) in new_pairs {
          changed |= record_pair(
            &a,
            &b,
            &mut intern_map,
            &mut affs,
            &mut is_bool,
            &mut zero_vars,
            &mut prod_pairs,
            &mut prod_set,
          );
        }
        prod_pairs
          .sort_by_key(|&(pi, qi)| affs[pi].terms.len() + affs[qi].terms.len());
      }

      // 3. Disjoint boolean sums (`a*b = 0 => a+b ∈ bools, a ≤ a+b, b ≤ a+b`)
      //    and activated complements (`(1 - a)*q = 0`).
      let snap_len = prod_pairs.len();
      for idx in 0..snap_len {
        let (pi, qi) = prod_pairs[idx];
        let (pc, qc) = (affs[pi].c, affs[qi].c);
        if pc == 0
          && qc == 0
          && !affs[pi].terms.is_empty()
          && !affs[qi].terms.is_empty()
        {
          let pa_id = if is_bool[pi] {
            Some(pi)
          } else {
            let np = affs[pi].neg();
            intern_map.get(&np).copied().filter(|&id| is_bool[id])
          };
          let qa_id = if is_bool[qi] {
            Some(qi)
          } else {
            let nq = affs[qi].neg();
            intern_map.get(&nq).copied().filter(|&id| is_bool[id])
          };
          if let (Some(pai), Some(qai)) = (pa_id, qa_id) {
            let s = affs[pai].add(&affs[qai]);
            if s.c == 0 && !s.terms.is_empty() {
              let sid = intern(s, &mut intern_map, &mut affs, &mut is_bool);
              if !is_bool[sid] {
                is_bool[sid] = true;
                changed = true;
              }
              if le_edges.entry(pai).or_default().insert(sid) {
                changed = true;
              }
              if le_edges.entry(qai).or_default().insert(sid) {
                changed = true;
              }
            }
          }
          // Inverse split (`A * B = 0` and `A + B ∈ bools` => `A, B ∈ bools`,
          // `A ≤ A+B`, `B ≤ A+B`, since over a field either `A = 0` or `B = 0`).
          let sum_ab = affs[pi].add(&affs[qi]);
          if sum_ab.c == 0
            && !sum_ab.terms.is_empty()
            && let Some(&sid) = intern_map.get(&sum_ab)
            && is_bool[sid]
          {
            if !is_bool[pi] {
              is_bool[pi] = true;
              changed = true;
            }
            if !is_bool[qi] {
              is_bool[qi] = true;
              changed = true;
            }
            if le_edges.entry(pi).or_default().insert(sid) {
              changed = true;
            }
            if le_edges.entry(qi).or_default().insert(sid) {
              changed = true;
            }
          }
          let diff_ab = affs[pi].sub(&affs[qi]);
          if diff_ab.c == 0
            && !diff_ab.terms.is_empty()
            && let Some(&sid) = intern_map.get(&diff_ab)
            && is_bool[sid]
          {
            let nq = affs[qi].neg();
            let nqid = intern(nq, &mut intern_map, &mut affs, &mut is_bool);
            if !is_bool[pi] {
              is_bool[pi] = true;
              changed = true;
            }
            if !is_bool[nqid] {
              is_bool[nqid] = true;
              changed = true;
            }
            if le_edges.entry(pi).or_default().insert(sid) {
              changed = true;
            }
            if le_edges.entry(nqid).or_default().insert(sid) {
              changed = true;
            }
          }
        }
        if (pc == 1 || pc == GOLDILOCKS_P_MINUS_1)
          && qc == 0
          && !affs[qi].terms.is_empty()
        {
          let a = if pc == 1 { one.sub(&affs[pi]) } else { one.add(&affs[pi]) };
          if a.c == 0
            && !a.terms.is_empty()
            && let Some(&aid) = intern_map.get(&a)
            && is_bool[aid]
          {
            let q_orig = affs[qi].clone();
            let q_neg = q_orig.neg();
            for q_cand in [q_orig, q_neg] {
              let all_neg =
                q_cand.terms.iter().all(|&(_, c)| c == GOLDILOCKS_P_MINUS_1);
              if all_neg {
                continue;
              }
              let b = a.sub(&q_cand);
              if b.c == 0
                && let Some(&bid) = intern_map.get(&b)
                && is_bool[bid]
              {
                let qid = intern(
                  q_cand.clone(),
                  &mut intern_map,
                  &mut affs,
                  &mut is_bool,
                );
                if !is_bool[qid] {
                  is_bool[qid] = true;
                  changed = true;
                }
                if le_edges.entry(qid).or_default().insert(aid) {
                  changed = true;
                }
                if le_edges.entry(bid).or_default().insert(aid) {
                  changed = true;
                }
                if !affs[bid].terms.is_empty() {
                  if prod_set.insert((qid, bid)) {
                    prod_pairs.push((qid, bid));
                    changed = true;
                  }
                  if prod_set.insert((bid, qid)) {
                    prod_pairs.push((bid, qid));
                    changed = true;
                  }
                }
              }
              if let Some(&qid) = intern_map.get(&q_cand)
                && is_bool[qid]
              {
                let d = a.sub(&q_cand);
                if d.c == 0 && !d.terms.is_empty() {
                  let did = intern(d, &mut intern_map, &mut affs, &mut is_bool);
                  if !is_bool[did] {
                    is_bool[did] = true;
                    changed = true;
                  }
                  if le_edges.entry(qid).or_default().insert(aid) {
                    changed = true;
                  }
                  if le_edges.entry(did).or_default().insert(aid) {
                    changed = true;
                  }
                  if prod_set.insert((qid, did)) {
                    prod_pairs.push((qid, did));
                    changed = true;
                  }
                  if prod_set.insert((did, qid)) {
                    prod_pairs.push((did, qid));
                    changed = true;
                  }
                }
              }
            }
          }
        }
      }
      // 3b. Lift `zwo_cols` (`(1 - s) * v = 0`) to any proven boolean `B` whose
      //     terms are all silenced at `s = 0`: `(1 - s) * B = 0 => B ≤ s` and
      //     `s - B ∈ bools` with `B * (s - B) = 0`.
      let cur_len = affs.len();
      let mut zwo_bools: Vec<(usize, usize)> = Vec::new();
      for (&s, zset) in &zwo_cols {
        let Some(&sid) = intern_map.get(&Affine::main_cur(s)) else {
          continue;
        };
        if !is_bool[sid] {
          continue;
        }
        for bid in 0..cur_len {
          if !is_bool[bid] || bid == sid {
            continue;
          }
          let b_aff = &affs[bid];
          if b_aff.c != 0 || b_aff.terms.len() < 2 {
            continue;
          }
          let all_zwo = b_aff.terms.iter().all(|&(k, _)| {
            k % 2 == 0
              && u32::try_from(k / 2)
                .is_ok_and(|col| col == s || zset.contains(&col))
          });
          if all_zwo {
            zwo_bools.push((sid, bid));
          }
        }
      }
      for (sid, bid) in zwo_bools {
        let d = affs[sid].sub(&affs[bid]);
        if d.c == 0 && !d.terms.is_empty() {
          let did = intern(d, &mut intern_map, &mut affs, &mut is_bool);
          if !is_bool[did] {
            is_bool[did] = true;
            changed = true;
          }
          if le_edges.entry(bid).or_default().insert(sid) {
            changed = true;
          }
          if le_edges.entry(did).or_default().insert(sid) {
            changed = true;
          }
          if prod_set.insert((bid, did)) {
            prod_pairs.push((bid, did));
            changed = true;
          }
          if prod_set.insert((did, bid)) {
            prod_pairs.push((did, bid));
            changed = true;
          }
        }
      }
    }

    // Build integer-indexed disjointness adjacency list among `is_bool` IDs.
    let mut disj_adj: Vec<Vec<usize>> = vec![Vec::new(); affs.len()];
    for &(pi, qi) in &prod_pairs {
      if affs[pi].c == 0
        && affs[qi].c == 0
        && !affs[pi].terms.is_empty()
        && !affs[qi].terms.is_empty()
      {
        let pa_id = if is_bool[pi] {
          Some(pi)
        } else {
          let np = affs[pi].neg();
          intern_map.get(&np).copied().filter(|&id| is_bool[id])
        };
        let qa_id = if is_bool[qi] {
          Some(qi)
        } else {
          let nq = affs[qi].neg();
          intern_map.get(&nq).copied().filter(|&id| is_bool[id])
        };
        if let (Some(pai), Some(qai)) = (pa_id, qa_id) {
          disj_adj[pai].push(qai);
          disj_adj[qai].push(pai);
        }
      }
    }
    // Positive-sum zero rule (`exclusive_zero`): if `p * (b_1 + ... + b_m) = 0`
    // (up to sign, `m < p`) where `p ∈ is_bool` and every `b_j ∈ is_bool` (single
    // boolean variable with uniform sign `+1` or `-1`), then `p = 1 => Σ b_j = 0 =>
    // ∀ j, b_j = 0`, so `p * b_j = 0` for every `j` in one direct O(m) pass!
    for &(pi, qi) in &prod_pairs {
      if affs[pi].c != 0 || affs[qi].c != 0 || affs[qi].terms.len() < 2 {
        continue;
      }
      let pa_id = if is_bool[pi] {
        Some(pi)
      } else {
        let np = affs[pi].neg();
        intern_map.get(&np).copied().filter(|&id| is_bool[id])
      };
      let Some(pai) = pa_id else {
        continue;
      };
      let q = &affs[qi];
      let first_c = q.terms[0].1;
      if first_c != 1 && first_c != GOLDILOCKS_P_MINUS_1 {
        continue;
      }
      let mut term_ids: Vec<usize> = Vec::with_capacity(q.terms.len());
      let mut all_bool_vars = true;
      for &(k, coeff) in &q.terms {
        if k % 2 != 0 || coeff != first_c {
          all_bool_vars = false;
          break;
        }
        let Ok(col) = u32::try_from(k / 2) else {
          all_bool_vars = false;
          break;
        };
        if let Some(&bid) = intern_map.get(&Affine::main_cur(col))
          && is_bool[bid]
        {
          term_ids.push(bid);
          continue;
        }
        all_bool_vars = false;
        break;
      }
      if all_bool_vars {
        for bid in term_ids {
          if bid != pai {
            disj_adj[pai].push(bid);
            disj_adj[bid].push(pai);
          }
        }
      }
    }
    // Match-tag disjointness rule: if `p * (x_k - v_1) = 0` and
    // `q * (x_k - v_2) = 0` with `v_1 ≠ v_2 (mod p)`, then `p ≠ 0 ∧ q ≠ 0`
    // implies `v_1 = x_k = v_2` (contradiction in `F_p`), so `p * q = 0`.
    let mut tag_eqs: HashMap<u64, Vec<(usize, u64)>> = HashMap::default();
    for &(pi, qi) in &prod_pairs {
      if affs[pi].c != 0 || affs[pi].terms.is_empty() {
        continue;
      }
      let q = &affs[qi];
      if q.terms.len() != 1 {
        continue;
      }
      let (k, coeff) = q.terms[0];
      let val = if coeff == 1 {
        if q.c == 0 { 0 } else { GOLDILOCKS_P - q.c }
      } else if coeff == GOLDILOCKS_P_MINUS_1 {
        q.c
      } else {
        continue;
      };
      let pa_id = if is_bool[pi] {
        Some(pi)
      } else {
        let np = affs[pi].neg();
        intern_map.get(&np).copied().filter(|&id| is_bool[id])
      };
      if let Some(pai) = pa_id {
        tag_eqs.entry(k).or_default().push((pai, val));
      }
    }
    for entries in tag_eqs.values_mut() {
      entries.sort_unstable();
      entries.dedup();
      if entries.len() > 512 {
        continue;
      }
      for i in 0..entries.len() {
        let (id1, v1) = entries[i];
        for &(id2, v2) in &entries[(i + 1)..] {
          if id1 != id2 && v1 != v2 {
            disj_adj[id1].push(id2);
            disj_adj[id2].push(id1);
          }
        }
      }
    }
    for adj in &mut disj_adj {
      adj.sort_unstable();
      adj.dedup();
    }

    let mut var_bool: HashSet<u32> = HashSet::default();
    let mut multi_bool_ids: Vec<usize> = Vec::new();
    for (id, a) in affs.iter().enumerate() {
      if !is_bool[id] {
        continue;
      }
      if a.c == 0
        && a.terms.len() == 1
        && a.terms[0].0.is_multiple_of(2)
        && a.terms[0].1 == 1
        && let Ok(col) = u32::try_from(a.terms[0].0 / 2)
      {
        var_bool.insert(col);
      }
      if a.c == 0
        && a.terms.len() >= 2
        && a.terms.iter().all(|&(k, _)| k % 2 == 0)
      {
        multi_bool_ids.push(id);
      }
    }
    multi_bool_ids
      .sort_by(|&a, &b| affs[b].terms.len().cmp(&affs[a].terms.len()));

    let mut gate_set: HashSet<u32> = HashSet::default();
    if assumed_one.is_none() {
      for &(i0, i1, i2) in &triple_zeros {
        for idx in [i0, i1, i2] {
          if let Some(s) = is_single_var(&affs[idx])
            && var_bool.contains(&s)
          {
            gate_set.insert(s);
          }
        }
      }
    }
    let mut gate_vars: Vec<u32> = gate_set.into_iter().collect();
    gate_vars.sort_unstable();

    let mut var_le: HashMap<u32, HashSet<u32>> = HashMap::default();
    for (&s, cols) in &zwo_cols {
      if var_bool.contains(&s) {
        for &c in cols {
          if var_bool.contains(&c) {
            var_le.entry(c).or_default().insert(s);
          }
        }
      }
    }

    // Include 1-variable `zwo_cols` (`(1 - s) * c = 0` for boolean `s, c`,
    // i.e. `c ≤ s`) in `le_edges` BEFORE BFS so `var_anc` and `var_le` capture
    // full transitive dominance `u ≤ p ≤ s_m` across nested branch hierarchies.
    for (&s, cols) in &zwo_cols {
      let Some(&sid) = intern_map.get(&Affine::main_cur(s)) else {
        continue;
      };
      if !is_bool[sid] {
        continue;
      }
      for &c in cols {
        if c == s {
          continue;
        }
        if let Some(&cid) = intern_map.get(&Affine::main_cur(c))
          && is_bool[cid]
        {
          le_edges.entry(cid).or_default().insert(sid);
        }
      }
    }

    let mut var_anc: HashMap<u32, Vec<usize>> = HashMap::default();
    for &v in &var_bool {
      let Some(&vid) = intern_map.get(&Affine::main_cur(v)) else {
        continue;
      };
      let mut visited: HashSet<usize> = HashSet::default();
      let mut queue: VecDeque<usize> = VecDeque::new();
      visited.insert(vid);
      queue.push_back(vid);
      while let Some(cur) = queue.pop_front() {
        if let Some(nexts) = le_edges.get(&cur) {
          for &nxt in nexts {
            if visited.insert(nxt) {
              queue.push_back(nxt);
            }
          }
        }
      }
      let mut anc_vec: Vec<usize> = visited.into_iter().collect();
      anc_vec.sort_unstable();
      for &aid in &anc_vec {
        let a = &affs[aid];
        if a.c == 0
          && a.terms.len() == 1
          && a.terms[0].0.is_multiple_of(2)
          && a.terms[0].1 == 1
          && let Ok(col) = u32::try_from(a.terms[0].0 / 2)
          && col != v
        {
          var_le.entry(v).or_default().insert(col);
        }
      }
      var_anc.insert(v, anc_vec);
    }

    // Build `var_pos_sums`: for every proven boolean sum `B = x_1 + ... + x_m`
    // (`m >= 2`, `m < p`, all `x_j ∈ var_bool`), every pair `(x_i, x_j)` in `B`
    // is mathematically guaranteed to be disjoint (`x_i * x_j = 0`).
    let mut var_pos_sums: HashMap<u32, Vec<usize>> = HashMap::default();
    for (id, a) in affs.iter().enumerate() {
      if !is_bool[id] || a.c != 0 || a.terms.len() < 2 {
        continue;
      }
      let all_pos_bool = a.terms.iter().all(|&(k, coeff)| {
        k % 2 == 0
          && coeff == 1
          && u32::try_from(k / 2).is_ok_and(|col| var_bool.contains(&col))
      });
      if all_pos_bool {
        for &(k, _) in &a.terms {
          if let Ok(col) = u32::try_from(k / 2) {
            var_pos_sums.entry(col).or_default().push(id);
          }
        }
      }
    }
    for ids in var_pos_sums.values_mut() {
      ids.sort_unstable();
    }

    let le_edges_vec: HashMap<usize, Vec<usize>> = le_edges
      .into_iter()
      .map(|(k, vs)| {
        let mut v: Vec<usize> = vs.into_iter().collect();
        v.sort_unstable();
        (k, v)
      })
      .collect();

    Self {
      intern_map,
      affs,
      is_bool,
      multi_bool_ids,
      zero_vars,
      var_bool,
      var_le,
      zwo_cols,
      var_anc,
      le_edges: le_edges_vec,
      var_pos_sums,
      disj_adj,
      prod_set,
      gate_vars,
      gated_cache: std::cell::RefCell::new(HashMap::default()),
      nonneg_bound_cache: std::cell::RefCell::new(HashMap::default()),
    }
  }

  fn drop_zero_vars(&self, a: &Affine) -> Affine {
    if self.zero_vars.is_empty() {
      return a.clone();
    }
    Affine {
      c: a.c,
      terms: a
        .terms
        .iter()
        .copied()
        .filter(|&(k, _)| {
          !(k % 2 == 0
            && u32::try_from(k / 2)
              .is_ok_and(|col| self.zero_vars.contains(&col)))
        })
        .collect(),
    }
  }

  fn contains_bool(&self, a: &Affine) -> bool {
    self.intern_map.get(a).is_some_and(|&id| self.is_bool[id])
  }

  fn contains_prod_up_to_sign(&self, p: &Affine, q: &Affine) -> bool {
    let p_ids =
      [self.intern_map.get(p).copied(), self.intern_map.get(&p.neg()).copied()];
    let q_ids =
      [self.intern_map.get(q).copied(), self.intern_map.get(&q.neg()).copied()];
    for pi in p_ids.into_iter().flatten() {
      for qi in q_ids.into_iter().flatten() {
        if self.prod_set.contains(&(pi, qi)) {
          return true;
        }
      }
    }
    false
  }

  fn vars_disjoint(&self, u: u32, v: u32) -> bool {
    if u == v {
      return false;
    }
    if let (Some(su), Some(sv)) =
      (self.var_pos_sums.get(&u), self.var_pos_sums.get(&v))
    {
      let (mut i, mut j) = (0usize, 0usize);
      while i < su.len() && j < sv.len() {
        if su[i] == sv[j] {
          return true;
        } else if su[i] < sv[j] {
          i += 1;
        } else {
          j += 1;
        }
      }
    }
    // Ancestor disjointness through `var_pos_sums`: if `u ≤ a`, `v ≤ b`, and
    // `a ≠ b` appear together in a proven boolean sum `S = ... + a + ... + b + ... ∈ {0, 1}`,
    // then `a * b = 0 => u * v ≤ a * b = 0`.
    let u_ups = self.var_le.get(&u);
    let v_ups = self.var_le.get(&v);
    let u_iter = std::iter::once(&u).chain(u_ups.into_iter().flatten());
    for &a in u_iter {
      let Some(sa) = self.var_pos_sums.get(&a) else {
        continue;
      };
      let v_iter = std::iter::once(&v).chain(v_ups.into_iter().flatten());
      for &b in v_iter {
        if a == b {
          continue;
        }
        let Some(sb) = self.var_pos_sums.get(&b) else {
          continue;
        };
        let (mut i, mut j) = (0usize, 0usize);
        while i < sa.len() && j < sb.len() {
          if sa[i] == sb[j] {
            return true;
          } else if sa[i] < sb[j] {
            i += 1;
          } else {
            j += 1;
          }
        }
      }
    }
    let (Some(au), Some(av)) = (self.var_anc.get(&u), self.var_anc.get(&v))
    else {
      return false;
    };
    for &s in au {
      let adj = &self.disj_adj[s];
      if adj.is_empty() {
        continue;
      }
      for &t in av {
        if adj.binary_search(&t).is_ok() {
          return true;
        }
      }
    }
    false
  }

  /// True iff `a` is mathematically proven to evaluate in `{0, 1}` on every
  /// row satisfying `circuit.graph.zeros`.
  fn is_proven_bool_aff(&self, raw: &Affine) -> bool {
    let a = self.drop_zero_vars(raw);
    if self.contains_bool(&a) {
      return true;
    }
    let one = Affine::constant(1);
    if a.c == 0 {
      let mut pos = Vec::new();
      let mut neg = Vec::new();
      for &(k, coeff) in &a.terms {
        if k % 2 != 0 {
          return false;
        }
        let Ok(col) = u32::try_from(k / 2) else {
          return false;
        };
        if coeff == 1 {
          pos.push(col);
        } else if coeff == GOLDILOCKS_P_MINUS_1 {
          neg.push(col);
        } else {
          return false;
        }
      }
      if pos.len() == 1 && !neg.is_empty() {
        let s = pos[0];
        if !self.var_bool.contains(&s)
          || !neg.iter().all(|u| self.var_bool.contains(u))
        {
          return false;
        }
        let one_minus_s = one.sub(&Affine::main_cur(s));
        let silent = self.contains_prod_up_to_sign(&one_minus_s, &a)
          || self.contains_prod_up_to_sign(&one_minus_s, raw)
          || neg.iter().all(|&u| {
            u == s || self.var_le.get(&u).is_some_and(|ls| ls.contains(&s))
          });
        if !silent {
          return false;
        }
        return (0..neg.len()).all(|i| {
          ((i + 1)..neg.len()).all(|j| self.vars_disjoint(neg[i], neg[j]))
        });
      }
      if neg.is_empty() && !pos.is_empty() {
        if !pos.iter().all(|u| self.var_bool.contains(u)) {
          return false;
        }
        return (0..pos.len()).all(|i| {
          ((i + 1)..pos.len()).all(|j| self.vars_disjoint(pos[i], pos[j]))
        });
      }
    }
    if a.c == 1
      && !a.terms.is_empty()
      && a
        .terms
        .iter()
        .all(|&(k, coeff)| k % 2 == 0 && coeff == GOLDILOCKS_P_MINUS_1)
    {
      let Ok(neg): Result<Vec<u32>, _> =
        a.terms.iter().map(|&(k, _)| u32::try_from(k / 2)).collect()
      else {
        return false;
      };
      if !neg.iter().all(|u| self.var_bool.contains(u)) {
        return false;
      }
      return (0..neg.len()).all(|i| {
        ((i + 1)..neg.len()).all(|j| self.vars_disjoint(neg[i], neg[j]))
      });
    }
    false
  }

  /// Upper bound ceiling for `proven_nonneg_upper_bound`: `2^24`, matching
  /// `MAX_ROW_SEND_SUM = 2^24` so single-lookup `m1 * m2 <= 2^48 < p` (`#437`)
  /// AND global sum across all shards/rows (`<= 2^39`) and lookups per row
  /// (`<= 2^24`) is `<= 2^63 < Goldilocks p` (Beta-31 Vector 2).
  const MAX_NONNEG_SEND_BOUND: u64 = 1u64 << 24;
  const MAX_ROW_SEND_SUM: u64 = 1u64 << 24;

  /// Core unpeeled check returning a proven integer upper bound `M <= MAX_NONNEG_SEND_BOUND`
  /// on `a` (guaranteed `a ∈ [0, M]` on every row satisfying `zeros`).
  fn nonneg_bool_aff_bound_unpeeled(&self, a: &Affine) -> Option<u64> {
    if self.is_proven_bool_aff(a) {
      return Some(1);
    }
    if a.c > 64 {
      return None;
    }
    let mut pos: Vec<u32> = Vec::new();
    let mut neg: Vec<u32> = Vec::new();
    let mut pos_cols: Vec<(u32, u64)> = Vec::new();
    let mut pos_coeff_sum: u64 = 0;
    let mut max_pos_coeff: u64 = 0;
    for &(k, coeff) in &a.terms {
      if k % 2 != 0 {
        return None;
      }
      let col = u32::try_from(k / 2).ok()?;
      if !self.var_bool.contains(&col) {
        return None;
      }
      if (1..=64).contains(&coeff) {
        pos_coeff_sum = pos_coeff_sum.checked_add(coeff)?;
        pos_cols.push((col, coeff));
        if coeff > max_pos_coeff {
          max_pos_coeff = coeff;
        }
        if coeff == 1 {
          pos.push(col);
        } else {
          for _ in 0..coeff {
            pos.push(col);
          }
        }
      } else if coeff >= GOLDILOCKS_P_MINUS_1 - 63 {
        let d = (GOLDILOCKS_P_MINUS_1 - coeff) + 1;
        for _ in 0..d {
          neg.push(col);
        }
      } else {
        return None;
      }
    }
    let pairwise_disj_pos = pos_cols.len() >= 2
      && (0..pos_cols.len()).all(|i| {
        ((i + 1)..pos_cols.len())
          .all(|j| self.vars_disjoint(pos_cols[i].0, pos_cols[j].0))
      });
    let term_ub = if pairwise_disj_pos { max_pos_coeff } else { pos_coeff_sum };
    let upper = a.c.checked_add(term_ub)?;
    if upper > Self::MAX_NONNEG_SEND_BOUND {
      return None;
    }
    if neg.is_empty() {
      return Some(upper);
    }
    if a.c >= 1
      && ((neg.len() as u64) <= a.c
        || (0..neg.len()).all(|i| {
          ((i + 1)..neg.len()).all(|j| self.vars_disjoint(neg[i], neg[j]))
        }))
    {
      return Some(upper);
    }
    let mut buckets: Vec<Vec<u32>> = vec![Vec::new(); pos.len()];
    let mut all_placed = true;
    for &n in &neg {
      let mut placed = false;
      for (pi, &p) in pos.iter().enumerate() {
        let dom =
          n == p || self.var_le.get(&n).is_some_and(|ls| ls.contains(&p));
        if dom && buckets[pi].iter().all(|&m| self.vars_disjoint(n, m)) {
          buckets[pi].push(n);
          placed = true;
          break;
        }
      }
      if !placed {
        all_placed = false;
        break;
      }
    }
    if all_placed {
      return Some(upper);
    }
    if a.c == 0 && pos.len() == 1 {
      let one_minus_s = Affine::constant(1).sub(&Affine::main_cur(pos[0]));
      if self.contains_prod_up_to_sign(&one_minus_s, a)
        && (0..neg.len()).all(|i| {
          ((i + 1)..neg.len()).all(|j| self.vars_disjoint(neg[i], neg[j]))
        })
      {
        return Some(1);
      }
    }
    // Multi-bucket sum-ancestor dominance: partition `neg` into pairwise-disjoint
    // cliques `B_1, ..., B_r`, and verify each clique `B_k` is dominated by a
    // disjoint subset `P_k ⊆ pos` (`∀ n ∈ B_k, ∃ S ∈ var_anc[n]` with all terms
    // in `P_k ∪ {s : n * s = 0}`). Then `∑_{p ∈ P_k} p - ∑_{n ∈ B_k} n >= 0`
    // for every `k`, so the total sum lies in `[0, pos.len()]`.
    if a.c == 0 && !pos.is_empty() {
      let mut cliques: Vec<Vec<u32>> = Vec::new();
      for &n in &neg {
        let mut added = false;
        for cl in &mut cliques {
          if cl.iter().all(|&m| self.vars_disjoint(n, m)) {
            cl.push(n);
            added = true;
            break;
          }
        }
        if !added {
          cliques.push(vec![n]);
        }
      }
      let mut avail_pos: rustc_hash::FxHashSet<u32> =
        pos.iter().copied().collect();
      let mut all_cliques_ok = true;
      for cl in &cliques {
        let mut used_in_cl: rustc_hash::FxHashSet<u32> =
          rustc_hash::FxHashSet::default();
        for &n in cl {
          let found = self.var_anc.get(&n).and_then(|ancs| {
            ancs.iter().find(|&&aid| {
              let s_aff = &self.affs[aid];
              s_aff.c == 0
                && !s_aff.terms.is_empty()
                && s_aff.terms.iter().all(|&(k, coeff)| {
                  k % 2 == 0
                    && coeff == 1
                    && u32::try_from(k / 2).is_ok_and(|col| {
                      avail_pos.contains(&col) || self.vars_disjoint(n, col)
                    })
                })
            })
          });
          if let Some(&aid) = found {
            for &(k, _) in &self.affs[aid].terms {
              if let Ok(col) = u32::try_from(k / 2)
                && avail_pos.contains(&col)
                && !self.vars_disjoint(n, col)
              {
                used_in_cl.insert(col);
              }
            }
          } else {
            all_cliques_ok = false;
            break;
          }
        }
        if !all_cliques_ok {
          break;
        }
        for col in used_in_cl {
          avail_pos.remove(&col);
        }
      }
      if all_cliques_ok {
        return Some(upper);
      }
    }
    None
  }

  /// Return `Some(M)` with `M <= MAX_NONNEG_SEND_BOUND << p` when affine
  /// expression `raw` is mathematically proven to evaluate in `[0, M]` on every
  /// row satisfying `circuit.graph.zeros`, never wrapping to `p - count`.
  fn id_ancestors(&self, start: usize) -> Vec<usize> {
    use rustc_hash::FxHashSet as HashSet;
    use std::collections::VecDeque;
    let mut visited: HashSet<usize> = HashSet::default();
    let mut queue: VecDeque<usize> = VecDeque::new();
    visited.insert(start);
    queue.push_back(start);
    while let Some(cur) = queue.pop_front() {
      if let Some(nexts) = self.le_edges.get(&cur) {
        for &nxt in nexts {
          if visited.insert(nxt) {
            queue.push_back(nxt);
          }
        }
      }
    }
    let mut out: Vec<usize> = visited.into_iter().collect();
    out.sort_unstable();
    out
  }

  fn ids_disjoint(&self, id1: usize, id2: usize) -> bool {
    if id1 == id2 {
      return false;
    }
    let a1 = self.id_ancestors(id1);
    let a2 = self.id_ancestors(id2);
    for &s in &a1 {
      let adj = &self.disj_adj[s];
      if adj.is_empty() {
        continue;
      }
      for &t in &a2 {
        if adj.binary_search(&t).is_ok() {
          return true;
        }
      }
    }
    false
  }

  /// Check if `a` equals `s - (b_1 + b_2)` where `s ∈ var_bool`, all terms of
  /// `r = s - a` vanish at `s = 0` (`(1 - s) * r = 0`), and `r = b_1 + ... + b_k`
  /// is a sum of pairwise-disjoint proven booleans (`b_i ∈ is_bool`,
  /// `ids_disjoint(b_i, b_j)`), proving `r ∈ {0, 1}` and hence `a = s - r ∈ {0, 1}`.
  fn is_complement_of_disjoint_bools(&self, a: &Affine) -> bool {
    if a.c != 0 {
      return false;
    }
    let mut pos_single: Option<u32> = None;
    for &(k, coeff) in &a.terms {
      if k % 2 != 0 {
        return false;
      }
      if coeff == 1 {
        if pos_single.is_some() {
          return false;
        }
        pos_single = u32::try_from(k / 2).ok();
      }
    }
    let Some(s) = pos_single else {
      return false;
    };
    if !self.var_bool.contains(&s) {
      return false;
    }
    let r = Affine::main_cur(s).sub(a);
    if r.c != 0 || r.terms.is_empty() {
      return false;
    }
    let one_minus_s = Affine::constant(1).sub(&Affine::main_cur(s));
    let zset = self.zwo_cols.get(&s);
    let vanishes = self.contains_prod_up_to_sign(&one_minus_s, &r)
      || self.contains_prod_up_to_sign(&one_minus_s, a)
      || r.terms.iter().all(|&(k, _)| {
        k % 2 == 0
          && u32::try_from(k / 2).is_ok_and(|col| {
            col == s
              || zset.is_some_and(|zs| zs.contains(&col))
              || self.var_le.get(&col).is_some_and(|ls| ls.contains(&s))
          })
      });
    if !vanishes {
      return false;
    }
    // Try decomposing `r` into pairwise-disjoint `is_bool` IDs (`multi_bool_ids`
    // + single `var_bool`s).
    let mut rem = r;
    let mut parts: Vec<usize> = Vec::new();
    for _ in 0..8 {
      if rem.terms.is_empty() {
        return (0..parts.len()).all(|i| {
          ((i + 1)..parts.len()).all(|j| self.ids_disjoint(parts[i], parts[j]))
        });
      }
      if let Some(&rid) = self.intern_map.get(&rem)
        && self.is_bool[rid]
      {
        parts.push(rid);
        return (0..parts.len()).all(|i| {
          ((i + 1)..parts.len()).all(|j| self.ids_disjoint(parts[i], parts[j]))
        });
      }
      // Peel the largest `multi_bool_ids` whose terms all match `rem`.
      let mut found_id: Option<usize> = None;
      for &bid in &self.multi_bool_ids {
        let b = &self.affs[bid];
        if b.terms.len() <= rem.terms.len()
          && b.terms.iter().all(|&(k, coeff)| {
            rem
              .terms
              .binary_search_by_key(&k, |&(ak, _)| ak)
              .is_ok_and(|idx| rem.terms[idx].1 == coeff)
          })
        {
          found_id = Some(bid);
          break;
        }
      }
      if let Some(bid) = found_id {
        rem = rem.sub(&self.affs[bid]);
        parts.push(bid);
      } else {
        // Check if all remaining terms are single `+1` `var_bool`s.
        let mut ok = true;
        for &(k, coeff) in &rem.terms {
          if k % 2 != 0 || coeff != 1 {
            ok = false;
            break;
          }
          let Ok(col) = u32::try_from(k / 2) else {
            ok = false;
            break;
          };
          let Some(&vid) = self.intern_map.get(&Affine::main_cur(col)) else {
            ok = false;
            break;
          };
          if !self.is_bool[vid] {
            ok = false;
            break;
          }
          parts.push(vid);
        }
        if !ok {
          return false;
        }
        return (0..parts.len()).all(|i| {
          ((i + 1)..parts.len()).all(|j| self.ids_disjoint(parts[i], parts[j]))
        });
      }
    }
    false
  }

  /// Compute a mathematically sound tight upper bound on an affine expression
  /// `a` ALREADY proven non-negative (`a >= 0`): partition positive boolean
  /// terms into pairwise-disjoint cliques `C_1, ..., C_r` (`u * v = 0` within
  /// each clique) so `a ≤ a.c + Σ_j max_{(x, c) ∈ C_j} c` (dropping negative
  /// boolean terms `-d * y ≤ 0`).
  fn tight_clique_upper_bound(&self, a: &Affine) -> Option<u64> {
    if a.c > Self::MAX_NONNEG_SEND_BOUND {
      return None;
    }
    let mut pos_terms: Vec<(u32, u64)> = Vec::new();
    for &(k, coeff) in &a.terms {
      if k % 2 != 0 {
        return None;
      }
      let col = u32::try_from(k / 2).ok()?;
      if !self.var_bool.contains(&col) {
        return None;
      }
      if (1..=64).contains(&coeff) {
        pos_terms.push((col, coeff));
      } else if coeff >= GOLDILOCKS_P_MINUS_1 - 63 {
        // Negative boolean term `-d * col <= 0` can only decrease `a`.
      } else {
        return None;
      }
    }
    // Sort by descending coefficient so largest terms seed cliques first.
    pos_terms.sort_by(|x, y| y.1.cmp(&x.1).then_with(|| x.0.cmp(&y.0)));
    let mut cliques: Vec<(Vec<u32>, u64)> = Vec::new();
    for (col, coeff) in pos_terms {
      let mut placed = false;
      for (cols, max_c) in &mut cliques {
        if cols.iter().all(|&m| self.vars_disjoint(col, m)) {
          cols.push(col);
          if coeff > *max_c {
            *max_c = coeff;
          }
          placed = true;
          break;
        }
      }
      if !placed {
        cliques.push((vec![col], coeff));
      }
    }
    let mut sum = a.c;
    for (_, max_c) in cliques {
      sum = sum.checked_add(max_c)?;
      if sum > Self::MAX_NONNEG_SEND_BOUND {
        return None;
      }
    }
    Some(sum)
  }

  fn nonneg_bool_aff_bound(&self, raw: &Affine) -> Option<u64> {
    let base = self.drop_zero_vars(raw);
    let ub = self.nonneg_bool_aff_bound_core(&base)?;
    let tight = self.tight_clique_upper_bound(&base).unwrap_or(ub);
    Some(ub.min(tight))
  }

  fn nonneg_bool_aff_bound_core(&self, base: &Affine) -> Option<u64> {
    if let Some(m) = self.nonneg_bool_aff_bound_unpeeled(base) {
      return Some(m);
    }
    if self.is_complement_of_disjoint_bools(base) {
      return Some(1);
    }
    if base.c > 64 || self.multi_bool_ids.is_empty() {
      return None;
    }
    // Fallback: greedily peel proven multi-term boolean expressions `nb ∈ {0, 1}`
    // (e.g. `a + b - c ∈ {0, 1}`, `x98 - x99 + 2*x101 ∈ {0, 1}`, or
    // `x56 - (x49+...+x53) ∈ {0, 1}`), selecting at each step the matching `nb`
    // that cancels the most unexplained terms (`col ∉ var_bool` or coeff outside
    // `1..=64`).
    // Soundness: `a = nb + (a - nb)` is an unconditional algebraic identity; if
    // `nb ∈ {0, 1}` and `a - nb ∈ [0, m']`, then `a ∈ [0, 1 + m']`.
    let mut a = base.clone();
    let mut peeled_count = 0u64;
    for _step in 0..32 {
      let mut best: Option<(usize, usize, usize, usize)> = None; // (neg_hits, unexplained_hits, exact_hits, nb_id)
      for &nb_id in &self.multi_bool_ids {
        let nb = &self.affs[nb_id];
        let mut neg_hits = 0usize;
        let mut unexplained_hits = 0usize;
        let mut exact_hits = 0usize;
        let mut ok = true;
        for &(k, coeff) in &nb.terms {
          let found = a
            .terms
            .binary_search_by_key(&k, |&(ak, _)| ak)
            .ok()
            .map(|idx| a.terms[idx].1);
          let is_unexplained_in_a = |ac: u64| -> bool {
            !(1..=64).contains(&ac)
              || !u32::try_from(k / 2)
                .is_ok_and(|col| self.var_bool.contains(&col))
          };
          match found {
            Some(ac) if ac == coeff => {
              exact_hits += 1;
              if ac == GOLDILOCKS_P_MINUS_1 {
                neg_hits += 1;
              }
              if is_unexplained_in_a(ac) {
                unexplained_hits += 1;
              }
            },
            Some(ac)
              if (1..=64).contains(&coeff) && ac >= coeff && ac <= 128 =>
            {
              if is_unexplained_in_a(ac) {
                unexplained_hits += 1;
              }
            },
            Some(ac) if coeff == GOLDILOCKS_P_MINUS_1 && ac <= 63 => {
              if !u32::try_from(k / 2)
                .is_ok_and(|col| self.var_bool.contains(&col))
              {
                ok = false;
                break;
              }
            },
            None if coeff == GOLDILOCKS_P_MINUS_1 => {
              if !u32::try_from(k / 2)
                .is_ok_and(|col| self.var_bool.contains(&col))
              {
                ok = false;
                break;
              }
            },
            _ => {
              ok = false;
              break;
            },
          }
        }
        if ok && unexplained_hits > 0 {
          let key = (neg_hits, unexplained_hits, exact_hits, nb_id);
          if best.is_none_or(|b| (key.0, key.1, key.2) > (b.0, b.1, b.2)) {
            best = Some(key);
          }
        }
      }
      let Some((_, _, _, nb_id)) = best else {
        break;
      };
      a = a.sub(&self.affs[nb_id]);
      peeled_count = peeled_count.checked_add(1)?;
      if let Some(rem) = self.nonneg_bool_aff_bound_unpeeled(&a) {
        let tight_rem =
          self.tight_clique_upper_bound(&a).unwrap_or(rem).min(rem);
        return peeled_count
          .checked_add(tight_rem)
          .filter(|&m| m <= Self::MAX_NONNEG_SEND_BOUND);
      }
    }
    None
  }

  /// Check `a` under gated specialization `s = 1` when `(1 - s) * a = 0` holds
  /// in `zeros` (sound: at `s = 0` we have `a = 0`; at `s = 1` every `s * f * g = 0`
  /// constraint reduces to `f * g = 0`).
  fn nonneg_under_gate_bound(
    &self,
    nodes: &[multi_stark::graph::Node<Val>],
    zeros: &[multi_stark::graph::NodeId],
    node_affs: &[Option<Affine>],
    a: &Affine,
  ) -> Option<u64> {
    if self.gate_vars.is_empty() {
      return None;
    }
    let one = Affine::constant(1);
    let base = self.drop_zero_vars(a);
    for &s in &self.gate_vars {
      let one_minus_s = one.sub(&Affine::main_cur(s));
      let zset = self.zwo_cols.get(&s);
      let vanishes_at_zero = self.contains_prod_up_to_sign(&one_minus_s, &base)
        || self.contains_prod_up_to_sign(&one_minus_s, a)
        || (base.c == 0
          && base.terms.iter().all(|&(k, _)| {
            k % 2 == 0
              && u32::try_from(k / 2).is_ok_and(|col| {
                col == s
                  || zset.is_some_and(|zs| zs.contains(&col))
                  || self.var_le.get(&col).is_some_and(|ls| ls.contains(&s))
              })
          }));
      if !vanishes_at_zero {
        continue;
      }
      let mut cache = self.gated_cache.borrow_mut();
      let sub = cache
        .entry(s)
        .or_insert_with(|| Self::build_inner(nodes, zeros, node_affs, Some(s)));
      if let Some(m) = sub.nonneg_bool_aff_bound(a) {
        return Some(m);
      }
    }
    None
  }

  /// Return `Some(M)` with `M <= MAX_NONNEG_SEND_BOUND << p` iff `nodes[id]` is
  /// statically proven to evaluate in `[0, M]` on every row satisfying `zeros`,
  /// tracking an explicit integer upper bound through `Add`/`Mul` so Goldilocks
  /// wraparound to `p - count` is mathematically impossible.
  ///
  /// Uses a memoized DAG traversal (`O(nodes.len())`), avoiding both stack
  /// blowup on deep right-associated `Add` chains (70+ grouped members) and
  /// exponential re-traversal of shared DAG subexpressions.
  fn proven_nonneg_upper_bound(
    &self,
    nodes: &[multi_stark::graph::Node<Val>],
    zeros: &[multi_stark::graph::NodeId],
    root: usize,
    node_affs: &[Option<Affine>],
  ) -> Option<u64> {
    use multi_stark::graph::Node;
    let is_pos_main_cur = |a: &Affine| -> Option<u32> {
      if a.c == 0
        && a.terms.len() == 1
        && a.terms[0].0.is_multiple_of(2)
        && a.terms[0].1 == 1
      {
        u32::try_from(a.terms[0].0 / 2).ok()
      } else {
        None
      }
    };
    if root >= nodes.len() {
      return None;
    }
    if let Some(&cached) = self.nonneg_bound_cache.borrow().get(&root) {
      return cached;
    }
    let mut memo: Vec<Option<Option<u64>>> = vec![None; root + 1];
    let mut stack: Vec<(usize, bool)> = vec![(root, false)];
    while let Some((id, expanded)) = stack.pop() {
      if memo[id].is_some() {
        continue;
      }
      if !expanded {
        if let Some(Some(a)) = node_affs.get(id) {
          if let Some(m) = self.nonneg_bool_aff_bound(a) {
            memo[id] = Some(Some(m));
            continue;
          }
          if let Some(m) =
            self.nonneg_under_gate_bound(nodes, zeros, node_affs, a)
          {
            memo[id] = Some(Some(m));
            continue;
          }
        }
        // Gated-factor specialization for `sel * aff` (or `aff * sel`) when
        // `node_affs[id]` is `None`: if one operand is `1 * MainCur(s)` with
        // `s ∈ gate_vars ∩ var_bool` and the other is affine `a`, then `s = 0`
        // gives `0 ∈ [0, m]` and `s = 1` gives `a ∈ [0, m]` via `build_inner(..., Some(s))`.
        if node_affs.get(id).is_none_or(Option::is_none)
          && !self.gate_vars.is_empty()
          && let Some(Node::Mul(x, y)) = nodes.get(id)
        {
          let (xi, yi) = (x.0 as usize, y.0 as usize);
          if xi < id && yi < id {
            let mut gated_bound: Option<u64> = None;
            for (sel_i, aff_i) in [(xi, yi), (yi, xi)] {
              if let (Some(Some(sa)), Some(Some(a))) =
                (node_affs.get(sel_i), node_affs.get(aff_i))
                && let Some(s) = is_pos_main_cur(sa)
                && self.gate_vars.binary_search(&s).is_ok()
                && self.var_bool.contains(&s)
              {
                let mut cache = self.gated_cache.borrow_mut();
                let sub = cache.entry(s).or_insert_with(|| {
                  Self::build_inner(nodes, zeros, node_affs, Some(s))
                });
                if let Some(m) = sub.nonneg_bool_aff_bound(a) {
                  gated_bound = Some(m);
                  break;
                }
              }
            }
            if let Some(m) = gated_bound {
              memo[id] = Some(Some(m));
              continue;
            }
          }
        }
        match nodes.get(id) {
          Some(Node::Add(x, y) | Node::Mul(x, y)) => {
            let (xi, yi) = (x.0 as usize, y.0 as usize);
            if xi < id && yi < id {
              stack.push((id, true));
              if memo[yi].is_none() {
                stack.push((yi, false));
              }
              if memo[xi].is_none() {
                stack.push((xi, false));
              }
            } else {
              memo[id] = Some(None);
            }
          },
          _ => {
            memo[id] = Some(None);
          },
        }
      } else {
        let res = match nodes.get(id) {
          Some(Node::Add(x, y)) => {
            let mx = memo[x.0 as usize].flatten();
            let my = memo[y.0 as usize].flatten();
            mx.zip(my).and_then(|(a, b)| {
              a.checked_add(b).filter(|&m| m <= Self::MAX_NONNEG_SEND_BOUND)
            })
          },
          Some(Node::Mul(x, y)) => {
            let mx = memo[x.0 as usize].flatten();
            let my = memo[y.0 as usize].flatten();
            mx.zip(my).and_then(|(a, b)| {
              a.checked_mul(b).filter(|&m| m <= Self::MAX_NONNEG_SEND_BOUND)
            })
          },
          _ => None,
        };
        memo[id] = Some(res);
      }
    }
    let result = memo[root].flatten();
    self.nonneg_bound_cache.borrow_mut().insert(root, result);
    result
  }

  fn is_proven_nonneg_send(
    &self,
    nodes: &[multi_stark::graph::Node<Val>],
    zeros: &[multi_stark::graph::NodeId],
    id: usize,
    node_affs: &[Option<Affine>],
  ) -> bool {
    self.proven_nonneg_upper_bound(nodes, zeros, id, node_affs).is_some()
  }
}

fn circuit_rom_width_with(
  circuit: &Circuit<Val>,
  memseg_width: Option<u64>,
  affs: &[Option<Affine>],
  ba: &mut Option<BoolAnalysis>,
) -> Option<u64> {
  if let Some(w) = memseg_width {
    return Some(w);
  }
  if circuit.preprocessed_height != 0 || circuit.graph.lookups.is_empty() {
    return None;
  }
  let mut rom_width: Option<u64> = None;
  for lookup in &circuit.graph.lookups {
    if lookup.args.len() < 3 {
      return None;
    }
    let ch = affs
      .get(lookup.args[0].0 as usize)
      .and_then(|o| o.as_ref())
      .and_then(Affine::as_const);
    let w = affs
      .get(lookup.args[1].0 as usize)
      .and_then(|o| o.as_ref())
      .and_then(Affine::as_const);
    if ch != Some(ROM) {
      return None;
    }
    let w_val = w?;
    if usize::try_from(w_val).ok().and_then(|n| n.checked_add(3))
      != Some(lookup.args.len())
    {
      return None;
    }
    let m_id = lookup.multiplicity.0 as usize;
    let m_const =
      affs.get(m_id).and_then(|o| o.as_ref()).and_then(Affine::as_const);
    if m_const == Some(0) || m_const == Some(1) {
      return None;
    }
    let is_direct_neg = neg_main_cur_col(&circuit.graph.nodes, m_id).is_some();
    if !is_direct_neg {
      let analysis = ba.get_or_insert_with(|| {
        BoolAnalysis::build(&circuit.graph.nodes, &circuit.graph.zeros, affs)
      });
      if analysis.is_proven_nonneg_send(
        &circuit.graph.nodes,
        &circuit.graph.zeros,
        m_id,
        affs,
      ) {
        return None;
      }
    }
    match rom_width {
      None => rom_width = Some(w_val),
      Some(prev) if prev != w_val => return None,
      Some(_) => {},
    }
  }
  rom_width
}

/// Extract the ROM payload width from a `<ROM:w>` circuit, either canonical
/// segmented (via [`circuit_memseg_width`]) or unsegmented (no preprocessed
/// table, non-empty lookups, and every lookup is a `ROM = 2` receive pull
/// with `3 + w` arguments for the same width `w` — fail-closed against any
/// non-zero multiplicity that is not a statically proven non-negative send).
pub fn circuit_rom_width(circuit: &Circuit<Val>) -> Option<u64> {
  if let Some(w) = circuit_memseg_width(circuit) {
    return Some(w);
  }
  if circuit.preprocessed_height != 0 || circuit.graph.lookups.is_empty() {
    return None;
  }
  let affs = compute_affines(&circuit.graph.nodes, false);
  let mut ba: Option<BoolAnalysis> = None;
  circuit_rom_width_with(circuit, None, &affs, &mut ba)
}

/// Return `true` iff any node reachable from `roots` in the circuit expression
/// DAG `nodes` is `Node::Var(col)` with `col.source == Source::Main`.
fn any_node_references_main(
  nodes: &[multi_stark::graph::Node<Val>],
  roots: impl IntoIterator<Item = usize>,
) -> bool {
  use multi_stark::{expr::Source as Column, graph::Node};
  let mut visited = vec![false; nodes.len()];
  let mut stack = Vec::new();
  for root in roots {
    if root < nodes.len() && !visited[root] {
      visited[root] = true;
      stack.push(root);
    }
  }
  while let Some(idx) = stack.pop() {
    match &nodes[idx] {
      Node::Var(col) => {
        if col.source == Column::Main {
          return true;
        }
      },
      Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => {
        for child in [a.0 as usize, b.0 as usize] {
          if child < nodes.len() && !visited[child] {
            visited[child] = true;
            stack.push(child);
          }
        }
      },
      Node::Neg(a) => {
        let child = a.0 as usize;
        if child < nodes.len() && !visited[child] {
          visited[child] = true;
          stack.push(child);
        }
      },
      Node::Const(_)
      | Node::Public(_)
      | Node::IsFirstRow
      | Node::IsLastRow
      | Node::IsTransition => {},
    }
  }
  false
}

/// Return `true` iff `nodes[idx]` transitively references a `Column::Main`
/// variable in the expression DAG `nodes`.
#[cfg(test)]
fn node_references_main(
  nodes: &[multi_stark::graph::Node<Val>],
  idx: usize,
) -> bool {
  any_node_references_main(nodes, [idx])
}

/// Return `true` iff `circuit` has `preprocessed_height > 0` and at least one
/// lookup whose `args` transitively reference a `Column::Main` variable.
fn circuit_has_prep_main_arg_lookup(circuit: &Circuit<Val>) -> bool {
  if circuit.preprocessed_height == 0 || circuit.graph.lookups.is_empty() {
    return false;
  }
  let arg_roots = circuit
    .graph
    .lookups
    .iter()
    .flat_map(|lookup| lookup.args.iter().map(|id| id.0 as usize));
  any_node_references_main(&circuit.graph.nodes, arg_roots)
}

/// Return `true` iff `circuit` carries an unsegmented ROM / witness-valued
/// preprocessed lookup that cannot be safely split across multiple shards
/// (exact mirror of `Ix.Cert.MultiStark.AdmissionSpec.circuitHasUnsegmentedRomPull`):
/// not a canonical segmented `<ROM:w>` circuit ([`circuit_memseg_width`]), and
/// EITHER:
///
/// 1. `circuit.preprocessed_height > 0` and at least one lookup in
///    `circuit.graph.lookups` has an `arg` whose expression DAG transitively
///    references a `Column::Main` variable (`WideStage.romCircuit`,
///    `VectorRom`, `Periodic.Compact`, `Periodic.narrowCircuit`,
///    `SingleCircuit.pack`); OR
/// 2. At least one lookup whose multiplicity is NOT statically proven to be a
///    non-negative bounded send (`Const(0)`, `Const(1)`, or a `zeros`-proven
///    boolean / non-negative boolean sum) AND whose channel tag `args[0]` is
///    NOT statically proven `!= ROM` (i.e., `args[0]` is `Const(ROM)` OR is a
///    non-constant expression not proven to lie in `{0, 1}` by `zeros`).
///
/// This blocks all Finding 31 / Finding 34 / Finding 40 bypass vectors:
/// zero-multiplicity `MEMSEG = 16`, self-cancelling `MEMSEG = 16`, missing AIR
/// `zeros`, dynamic channel tags (`Add(Const(2), Var(z))`, `Var(ch)`),
/// algebraic negations (`Sub(Var(z), count)`, `Mul(p-1, count)`,
/// `1 - (1 + count)`), and unconstrained positive-syntax `Var(Main, 0)`
/// witnessed as `p - count`, while having zero false positives on honest
/// `ixvm`, `ixvm-c`, `aggregation`, `verifier`, `shrinker`, grouped, and
/// fixed-table circuits.
/// Return `true` iff a non-canonical-`<ROM:w>` circuit (`circuit_memseg_width == None`)
/// emits any non-zero-multiplicity lookup with explicit `args[0] = MEMSEG (16)`
/// or empty `args` (unconditionally forbidden on EVERY system, 1-shard or multi-shard).
fn circuit_has_explicit_forbidden_memseg_with(
  circuit: &Circuit<Val>,
  memseg_width: Option<u64>,
  affs: &[Option<Affine>],
) -> bool {
  if memseg_width.is_some() || circuit.graph.lookups.is_empty() {
    return false;
  }
  for lookup in &circuit.graph.lookups {
    let m_id = lookup.multiplicity.0 as usize;
    let m_const =
      affs.get(m_id).and_then(|o| o.as_ref()).and_then(Affine::as_const);
    if m_const == Some(0) {
      continue;
    }
    if lookup.args.is_empty() {
      return true;
    }
    let ch_id = lookup.args[0].0 as usize;
    let ch_const =
      affs.get(ch_id).and_then(|o| o.as_ref()).and_then(Affine::as_const);
    if ch_const == Some(MEMSEG) {
      return true;
    }
  }
  false
}

pub fn circuit_has_explicit_forbidden_memseg(circuit: &Circuit<Val>) -> bool {
  if circuit_memseg_width(circuit).is_some() || circuit.graph.lookups.is_empty()
  {
    return false;
  }
  let affs = compute_affines(&circuit.graph.nodes, false);
  circuit_has_explicit_forbidden_memseg_with(circuit, None, &affs)
}

fn circuit_has_forbidden_memseg_with(
  circuit: &Circuit<Val>,
  memseg_width: Option<u64>,
  affs: &[Option<Affine>],
  ba: &mut Option<BoolAnalysis>,
) -> bool {
  if memseg_width.is_some() || circuit.graph.lookups.is_empty() {
    return false;
  }
  for lookup in &circuit.graph.lookups {
    let m_id = lookup.multiplicity.0 as usize;
    let m_const =
      affs.get(m_id).and_then(|o| o.as_ref()).and_then(Affine::as_const);
    if m_const == Some(0) {
      continue;
    }
    if lookup.args.is_empty() {
      return true;
    }
    let ch_id = lookup.args[0].0 as usize;
    let ch_aff = affs.get(ch_id).and_then(|o| o.as_ref());
    if let Some(ch_val) = ch_aff.and_then(Affine::as_const) {
      if ch_val == MEMSEG {
        return true;
      }
      continue;
    }
    let analysis = ba.get_or_insert_with(|| {
      BoolAnalysis::build(&circuit.graph.nodes, &circuit.graph.zeros, affs)
    });
    if ch_aff.is_some_and(|a| analysis.is_proven_bool_aff(a)) {
      continue;
    }
    match analysis.proven_nonneg_upper_bound(
      &circuit.graph.nodes,
      &circuit.graph.zeros,
      ch_id,
      affs,
    ) {
      Some(ub) if ub < MEMSEG => {},
      _ => return true,
    }
  }
  false
}

/// Return `true` iff a non-canonical-`<ROM:w>` circuit (`circuit_memseg_width == None`)
/// emits any non-zero-multiplicity lookup that can hit `MEMSEG = 16` (explicit
/// `Const(16)`, empty `args`, or a dynamic `args[0]` not statically proven `< 16`).
/// Exact mirror of `Ix.Cert.MultiStark.AdmissionSpec.circuitHasForbiddenMemseg`.
pub fn circuit_has_forbidden_memseg(circuit: &Circuit<Val>) -> bool {
  if circuit_memseg_width(circuit).is_some() || circuit.graph.lookups.is_empty()
  {
    return false;
  }
  let affs = compute_affines(&circuit.graph.nodes, false);
  let mut ba: Option<BoolAnalysis> = None;
  circuit_has_forbidden_memseg_with(circuit, None, &affs, &mut ba)
}

/// Return `true` iff `circuits` contains a forbidden non-canonical `MEMSEG = 16`
/// lookup: either ANY non-canonical circuit emits an explicit `Const(16)` lookup,
/// OR the system contains a canonical `<ROM:w>` circuit AND any non-canonical
/// circuit emits a non-zero-mult lookup whose dynamic `args[0]` is not statically
/// proven `< 16` (Beta-31 Vector 1, unconditional even on 1-shard batches).
pub fn has_forbidden_memseg(circuits: &[Circuit<Val>]) -> bool {
  let has_canon_rom =
    circuits.iter().any(|c| circuit_memseg_width(c).is_some());
  if has_canon_rom {
    circuits.iter().any(circuit_has_forbidden_memseg)
  } else {
    circuits.iter().any(circuit_has_explicit_forbidden_memseg)
  }
}

fn circuit_has_unsegmented_rom_pull_with(
  circuit: &Circuit<Val>,
  memseg_width: Option<u64>,
  forbidden_memseg: bool,
  affs: &[Option<Affine>],
  ba: &mut Option<BoolAnalysis>,
) -> bool {
  if memseg_width.is_some() {
    return false;
  }
  if circuit_has_prep_main_arg_lookup(circuit) {
    return true;
  }
  if forbidden_memseg {
    return true;
  }
  if circuit.graph.lookups.is_empty() {
    return false;
  }
  let mut rom_row_send_sum: u64 = 0;
  for lookup in &circuit.graph.lookups {
    if lookup.args.is_empty() {
      return true;
    }
    let m_id = lookup.multiplicity.0 as usize;
    let m_const =
      affs.get(m_id).and_then(|o| o.as_ref()).and_then(Affine::as_const);
    if m_const == Some(0) {
      continue;
    }
    let ch_id = lookup.args[0].0 as usize;
    let ch_aff = affs.get(ch_id).and_then(|o| o.as_ref());
    let ch_const = ch_aff.and_then(Affine::as_const);
    if let Some(ch_val) = ch_const
      && ch_val != ROM
    {
      continue;
    }
    if m_const == Some(1) {
      rom_row_send_sum = rom_row_send_sum.saturating_add(1);
      if rom_row_send_sum > BoolAnalysis::MAX_ROW_SEND_SUM {
        return true;
      }
      continue;
    }
    let analysis = ba.get_or_insert_with(|| {
      BoolAnalysis::build(&circuit.graph.nodes, &circuit.graph.zeros, affs)
    });
    // Honest function-group receive lookups have `args[0] = Σ sel_i ∈ {0, 1}`,
    // which can never equal `ROM = 2`.
    if ch_const.is_none()
      && ch_aff.is_some_and(|a| analysis.is_proven_bool_aff(a))
    {
      continue;
    }
    match analysis.proven_nonneg_upper_bound(
      &circuit.graph.nodes,
      &circuit.graph.zeros,
      m_id,
      affs,
    ) {
      Some(ub) => {
        rom_row_send_sum = rom_row_send_sum.saturating_add(ub);
        if rom_row_send_sum > BoolAnalysis::MAX_ROW_SEND_SUM {
          return true;
        }
      },
      None => return true,
    }
  }
  false
}

/// Return `true` iff `circuit` carries an unsegmented ROM / witness-valued
/// preprocessed lookup, a forbidden non-canonical `MEMSEG = 16` lookup, or
/// per-row `ROM` send multiplicities whose proven upper bounds sum past
/// `MAX_ROW_SEND_SUM = 2^24` (exact 1-for-1 mirror of
/// `Ix.Cert.MultiStark.AdmissionSpec.circuitHasUnsegmentedRomPull`).
pub fn circuit_has_unsegmented_rom_pull(circuit: &Circuit<Val>) -> bool {
  if circuit_memseg_width(circuit).is_some() {
    return false;
  }
  if circuit_has_prep_main_arg_lookup(circuit) {
    return true;
  }
  if circuit.graph.lookups.is_empty() {
    return false;
  }
  let affs = compute_affines(&circuit.graph.nodes, false);
  let mut ba: Option<BoolAnalysis> = None;
  let forbidden_memseg =
    circuit_has_forbidden_memseg_with(circuit, None, &affs, &mut ba);
  circuit_has_unsegmented_rom_pull_with(
    circuit,
    None,
    forbidden_memseg,
    &affs,
    &mut ba,
  )
}

/// Return `true` iff any circuit in `circuits` is an unsegmented `<ROM:w>` or
/// witness-valued preprocessed circuit.
pub fn has_unsegmented_rom(circuits: &[Circuit<Val>]) -> bool {
  circuits.iter().any(circuit_has_unsegmented_rom_pull)
}

/// Finding 61 Vector 1 defense-in-depth for external `--dynamic-vk` admission
/// (exact 1-for-1 mirror of `AdmissionSpec.circuitHasDynamicVkUnsafeWeight`):
/// returns `true` iff `circuit` carries any `CALL`/`ROM`/dynamic lookup shape
/// Finding 61 Vector 1 & Finding 62 defense-in-depth for external `--dynamic-vk`
/// admission (exact 1-for-1 mirror of `AdmissionSpec.circuitHasDynamicVkUnsafeWeight`).
pub fn circuit_has_dynamic_vk_unsafe_weight(circuit: &Circuit<Val>) -> bool {
  let lit_const = |id: usize| -> Option<u64> {
    match circuit.graph.nodes.get(id) {
      Some(multi_stark::graph::Node::Const(v)) => Some(v.as_canonical_u64()),
      _ => None,
    }
  };
  let is_canon_rom = circuit_memseg_width(circuit).is_some();
  if is_canon_rom {
    for lookup in &circuit.graph.lookups {
      if lookup.args.first().and_then(|id| lit_const(id.0 as usize)).is_none()
        || lookup.args.get(1).and_then(|id| lit_const(id.0 as usize)).is_none()
      {
        return true;
      }
    }
  }
  if circuit.preprocessed_height > 0 {
    let wt = circuit_row_weight(circuit);
    if circuit_has_prep_main_arg_lookup(circuit) && wt > 1 {
      return true;
    }
    if wt > 16 || (circuit.preprocessed_height > 65_536 && wt > 1) {
      return true;
    }
  }
  let affs = compute_affines(&circuit.graph.nodes, false);
  let mut ba: Option<BoolAnalysis> = None;
  let mut row_send_sum = 0u64;
  let mut neg_pulls = 0u64;
  let mut dyn_bool_neg_pulls = 0u64;
  let wt = circuit_row_weight(circuit);
  for lookup in &circuit.graph.lookups {
    if !is_canon_rom
      && lookup.args.len() == 3
      && lookup.args.first().and_then(|id| lit_const(id.0 as usize))
        == Some(MEMSEG)
    {
      return true;
    }
    let m_id = lookup.multiplicity.0 as usize;
    let m_const =
      affs.get(m_id).and_then(|o| o.as_ref()).and_then(Affine::as_const);
    if m_const == Some(0) {
      continue;
    }
    let ch_const = lookup
      .args
      .first()
      .and_then(|id| affs.get(id.0 as usize))
      .and_then(|o| o.as_ref())
      .and_then(Affine::as_const);
    if let Some(tag) = ch_const
      && tag != CALL
      && tag != ROM
    {
      continue;
    }
    if m_const == Some(1) {
      row_send_sum = row_send_sum.saturating_add(1);
      if row_send_sum > BoolAnalysis::MAX_ROW_SEND_SUM {
        return true;
      }
      continue;
    }
    if neg_main_cur_col(&circuit.graph.nodes, m_id).is_some() {
      match lookup.args.first().and_then(|id| lit_const(id.0 as usize)) {
        Some(tag) if tag == CALL || tag == ROM => {
          neg_pulls = neg_pulls.saturating_add(1);
          if !is_canon_rom && neg_pulls > 16 {
            return true;
          }
          continue;
        },
        _ => {
          // Honest grouped chips use a single boolean `sel` (`ch_const = None`) receive pull
          // with `wt == 1`, matching legacy in-circuit `wt == 1` with zero undercount.
          if ch_const.is_none() && dyn_bool_neg_pulls == 0 && wt == 1 {
            dyn_bool_neg_pulls = 1;
            continue;
          }
          return true;
        },
      }
    }
    let analysis = ba.get_or_insert_with(|| {
      BoolAnalysis::build(&circuit.graph.nodes, &circuit.graph.zeros, &affs)
    });
    match analysis.proven_nonneg_upper_bound(
      &circuit.graph.nodes,
      &circuit.graph.zeros,
      m_id,
      &affs,
    ) {
      Some(ub) => {
        row_send_sum = row_send_sum.saturating_add(ub);
        if row_send_sum > BoolAnalysis::MAX_ROW_SEND_SUM {
          return true;
        }
      },
      None => return true,
    }
  }
  false
}

/// Return `true` iff any circuit in `circuits` has an unsafe external dynamic
/// VK weight shape (Finding 61 Vector 1).
pub fn has_dynamic_vk_unsafe_weight(circuits: &[Circuit<Val>]) -> bool {
  circuits.iter().any(circuit_has_dynamic_vk_unsafe_weight)
}

fn circuit_row_weight_with(
  circuit: &Circuit<Val>,
  memseg_width: Option<u64>,
  affs: &[Option<Affine>],
  ba: &mut Option<BoolAnalysis>,
) -> u64 {
  let mut lane_pulls = 0u64;
  let mut row_send_sum = 0u64;
  for lookup in &circuit.graph.lookups {
    let m_id = lookup.multiplicity.0 as usize;
    let m_const =
      affs.get(m_id).and_then(|o| o.as_ref()).and_then(Affine::as_const);
    if m_const == Some(0) {
      continue;
    }
    let ch_const = lookup
      .args
      .first()
      .and_then(|id| affs.get(id.0 as usize))
      .and_then(|o| o.as_ref())
      .and_then(Affine::as_const);
    if let Some(tag) = ch_const
      && tag != CALL
      && tag != ROM
    {
      continue;
    }
    if m_const == Some(1) {
      row_send_sum = row_send_sum.saturating_add(1);
      continue;
    }
    let is_direct_neg = neg_main_cur_col(&circuit.graph.nodes, m_id).is_some();
    if is_direct_neg {
      lane_pulls += 1;
    } else {
      let analysis = ba.get_or_insert_with(|| {
        BoolAnalysis::build(&circuit.graph.nodes, &circuit.graph.zeros, affs)
      });
      match analysis.proven_nonneg_upper_bound(
        &circuit.graph.nodes,
        &circuit.graph.zeros,
        m_id,
        affs,
      ) {
        Some(ub) => {
          row_send_sum = row_send_sum.saturating_add(ub);
        },
        None => {
          lane_pulls += 1;
        },
      }
    }
  }
  let overflow_weight = if row_send_sum > BoolAnalysis::MAX_ROW_SEND_SUM {
    row_send_sum.div_ceil(BoolAnalysis::MAX_ROW_SEND_SUM)
  } else {
    0
  };
  let w_fn = lane_pulls.saturating_add(overflow_weight).max(1);
  if let Some(w) = circuit_rom_width_with(circuit, memseg_width, affs, ba) {
    let Ok(w_usize) = usize::try_from(w) else {
      return w_fn;
    };
    let k = rom_lanes(w_usize);
    let expected_lookups = if memseg_width.is_some() { k + 2 } else { k };
    if k > 1
      && circuit.graph.lookups.len() == expected_lookups
      && w_usize
        .checked_add(2)
        .and_then(|s| s.checked_mul(k))
        .and_then(|n| n.checked_add(1))
        == Some(circuit.main_width)
    {
      return (k as u64).max(w_fn);
    }
  }
  w_fn
}

/// Logical entry weight per row of a circuit for `MAX_BATCH_ROWS` / `row_cap`
/// accounting (single canonical Rust implementation, exact mirror of
/// `Ix.Cert.MultiStark.AdmissionSpec.circuitRowWeight`):
/// - conservatively counts every lookup whose multiplicity is NOT `Const(0)`
///   and NOT a statically proven non-negative send within the per-row
///   `MAX_ROW_SEND_SUM = 2^24` budget, and whose channel `args[0]` is NOT a
///   constant outside `{CALL, ROM}` (covering `CALL = 1`, `ROM = 2`, and any
///   dynamic channel tag — including preprocessed multi-lane `CALL` circuits);
/// - `>= K = rom_lanes(w)` for vectorized `<ROM:w>` circuits (both canonical
///   segmented and unsegmented).
pub fn circuit_row_weight(circuit: &Circuit<Val>) -> u64 {
  if circuit.graph.lookups.is_empty() {
    return 1;
  }
  let memseg_width = circuit_memseg_width(circuit);
  let affs = compute_affines(&circuit.graph.nodes, false);
  let mut ba: Option<BoolAnalysis> = None;
  circuit_row_weight_with(circuit, memseg_width, &affs, &mut ba)
}

#[derive(Clone, Copy, Debug)]
struct CircuitAdmission {
  row_weight: u64,
  memseg_width: Option<u64>,
  explicit_forbidden_memseg: bool,
  forbidden_memseg: bool,
  unsegmented_rom_pull: bool,
}

fn analyze_circuit_admission(circuit: &Circuit<Val>) -> CircuitAdmission {
  if circuit.graph.lookups.is_empty() {
    return CircuitAdmission {
      row_weight: 1,
      memseg_width: None,
      explicit_forbidden_memseg: false,
      forbidden_memseg: false,
      unsegmented_rom_pull: false,
    };
  }
  let memseg_width = circuit_memseg_width(circuit);
  let affs = compute_affines(&circuit.graph.nodes, false);
  let mut ba: Option<BoolAnalysis> = None;
  let explicit_forbidden_memseg =
    circuit_has_explicit_forbidden_memseg_with(circuit, memseg_width, &affs);
  let forbidden_memseg =
    circuit_has_forbidden_memseg_with(circuit, memseg_width, &affs, &mut ba);
  let unsegmented_rom_pull = circuit_has_unsegmented_rom_pull_with(
    circuit,
    memseg_width,
    forbidden_memseg,
    &affs,
    &mut ba,
  );
  let row_weight =
    circuit_row_weight_with(circuit, memseg_width, &affs, &mut ba);
  CircuitAdmission {
    row_weight,
    memseg_width,
    explicit_forbidden_memseg,
    forbidden_memseg,
    unsegmented_rom_pull,
  }
}

/// Precomputed static admission metrics for a [`System`]'s circuits.
///
/// Pure deterministic function of `system.circuits`, matching
/// [`circuit_row_weight`], [`has_forbidden_memseg`], [`has_unsegmented_rom`],
/// and [`circuit_memseg_width`] bit-for-bit. Computed once per [`System`]
/// (in parallel when the `parallel` feature is enabled) sharing a single
/// per-circuit [`Affine`] and [`BoolAnalysis`] pass, never keyed in a global
/// cache by an unverified digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SystemAdmission {
  pub row_weights: Vec<u64>,
  pub rom_widths: Vec<u64>,
  pub has_forbidden_memseg: bool,
  pub has_unsegmented_rom: bool,
}

impl SystemAdmission {
  pub fn compute(circuits: &[Circuit<Val>]) -> Self {
    #[cfg(feature = "parallel")]
    let per_circuit: Vec<CircuitAdmission> =
      circuits.par_iter().map(analyze_circuit_admission).collect();
    #[cfg(not(feature = "parallel"))]
    let per_circuit: Vec<CircuitAdmission> =
      circuits.iter().map(analyze_circuit_admission).collect();

    let mut row_weights = Vec::with_capacity(per_circuit.len());
    let mut rom_widths = Vec::new();
    let mut has_canon_rom = false;
    let mut any_forbidden_memseg = false;
    let mut any_explicit_forbidden_memseg = false;
    let mut has_unsegmented_rom = false;
    for item in per_circuit {
      row_weights.push(item.row_weight);
      if let Some(w) = item.memseg_width {
        has_canon_rom = true;
        rom_widths.push(w);
      }
      any_forbidden_memseg |= item.forbidden_memseg;
      any_explicit_forbidden_memseg |= item.explicit_forbidden_memseg;
      has_unsegmented_rom |= item.unsegmented_rom_pull;
    }
    rom_widths.sort_unstable();
    rom_widths.dedup();
    let has_forbidden_memseg = if has_canon_rom {
      any_forbidden_memseg
    } else {
      any_explicit_forbidden_memseg
    };
    Self { row_weights, rom_widths, has_forbidden_memseg, has_unsegmented_rom }
  }
}

/// Compute [`SystemAdmission`] for `circuits` in one parallel pass.
pub fn analyze_system_admission(circuits: &[Circuit<Val>]) -> SystemAdmission {
  SystemAdmission::compute(circuits)
}

#[cfg(test)]
fn validate_preamble<C: AsRef<[Val]>>(
  system: &System<GoldilocksBlake3V6Config>,
  log_blowup: usize,
  claims: &[C],
  preamble: &multi_stark::batch::BatchPreamble<GoldilocksBlake3V6Config>,
) -> Result<(), String> {
  validate_preamble_with(system, log_blowup, claims, preamble, false)
}

fn validate_preamble_with<C: AsRef<[Val]>>(
  system: &System<GoldilocksBlake3V6Config>,
  log_blowup: usize,
  claims: &[C],
  preamble: &multi_stark::batch::BatchPreamble<GoldilocksBlake3V6Config>,
  allow_normalized_empty: bool,
) -> Result<(), String> {
  let headers = &preamble.headers;
  if headers.is_empty() || headers.len() > 65536 {
    return Err("invalid batch shard count".into());
  }
  let admission = analyze_system_admission(&system.circuits);
  validate_preamble_with_admission(
    system,
    &admission,
    log_blowup,
    claims,
    preamble,
    allow_normalized_empty,
  )
}

fn validate_preamble_with_admission<C: AsRef<[Val]>>(
  system: &System<GoldilocksBlake3V6Config>,
  admission: &SystemAdmission,
  _log_blowup: usize,
  claims: &[C],
  preamble: &multi_stark::batch::BatchPreamble<GoldilocksBlake3V6Config>,
  allow_normalized_empty: bool,
) -> Result<(), String> {
  let headers = &preamble.headers;
  if headers.is_empty() || headers.len() > 65536 {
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
  let mut budget = claims.len() as u128;
  let mut rows = 0u128;
  for header in headers {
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
      // The configuration caps trace heights: `32 - log_blowup` with stage-1
      // pinning, `31 - log_blowup` without (`v6_max_log_degree`).
      if usize::from(log) > system.config.max_log_degree() {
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
      // The depth pass's row bound, over every shard ([`MAX_BATCH_ROWS`]),
      // weighting vectorized `<ROM:w>` circuits by their lane count `K`
      // so `rom.entries.length <= 2^39` holds unconditionally.
      let weight = u128::from(admission.row_weights[ci]);
      rows += height * weight;
      if rows > u128::from(MAX_BATCH_ROWS) {
        return Err("batch rows exceed the row bound (2^39)".into());
      }
      budget = budget
        .checked_add(height * circuit.num_lookups.max(1) as u128)
        .filter(|&n| n < u128::from(Val::ORDER_U64))
        .ok_or("batch height/lookup budget exceeds field")?;
    }
    if degrees.next().is_some() {
      return Err("extra trace heights".into());
    }
  }
  // A pinned key's acceptance and row budgets, an unpinned key's one-shard
  // rule ([`stark_key::admission::check_batch`]).
  stark_key::admission::check_batch(
    system,
    headers.iter().map(|h| (h.active.as_slice(), h.log_degrees.as_slice())),
  )?;
  let messages = &preamble.messages;
  if !messages.len().is_multiple_of(2) {
    return Err("unpaired memory boundaries".into());
  }
  let num_pairs = messages.len() / 2;
  let max_pairs =
    MAX_CLOSURE_PAIRS.min(headers.len().saturating_mul(rom_widths.len()));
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

pub(super) fn verify(
  system: &System<GoldilocksBlake3V6Config>,
  log_blowup: usize,
  claims: &[Vec<Val>],
  proof: &BatchProof,
) -> Result<(), String> {
  verify_with_admission_and_htensor_cap(
    system,
    None,
    log_blowup,
    claims,
    proof,
    false,
    stark_key::security::DEFAULT_HTENSOR_CAP,
  )
}

fn verify_with_admission_and_htensor_cap(
  system: &System<GoldilocksBlake3V6Config>,
  admission: Option<&SystemAdmission>,
  log_blowup: usize,
  claims: &[Vec<Val>],
  proof: &BatchProof,
  allow_normalized_empty: bool,
  max_htensor_volume: u128,
) -> Result<(), String> {
  if proof.preamble.headers.len() != proof.proofs.len() {
    return Err("invalid batch shard count".into());
  }
  match admission {
    Some(adm) => validate_preamble_with_admission(
      system,
      adm,
      log_blowup,
      claims,
      &proof.preamble,
      allow_normalized_empty,
    )?,
    None => validate_preamble_with(
      system,
      log_blowup,
      claims,
      &proof.preamble,
      allow_normalized_empty,
    )?,
  }
  for (shard_idx, header) in proof.preamble.headers.iter().enumerate() {
    stark_key::security::check_shard_htensor_cap(
      system,
      &header.active,
      &header.log_degrees,
      log_blowup,
      max_htensor_volume,
    )
    .map_err(|e| format!("shard {shard_idx}: {e}"))?;
  }
  // The batch messages are the `MEMSEG` closure pairs of the memory segments
  // the execution used: no caller can compute their boundaries, so the
  // statement takes the proof's own messages once `validate_preamble_with`
  // has admitted them, and the batch is balanced against exactly those.
  let claims: Vec<&[Val]> = claims.iter().map(Vec::as_slice).collect();
  system
    .verify_batch_statement(&claims, &proof.preamble.messages, proof)
    .map_err(|e| format!("STARK batch verification failed: {e:?}"))
}

/// Default ceiling (24 GiB) used by [`default_host_trace_cache_bytes`].
const DEFAULT_HOST_TRACE_CACHE_CAP_BYTES: u64 = 24 << 30;

/// Tighter runtime default ceiling (6 GiB) applied by
/// [`configured_host_trace_cache_bytes`] when `AIUR_HOST_TRACE_CACHE_BYTES` is
/// unset, preventing host trace caching from retaining up to 24 GiB alongside
/// concurrent execution records.
const RUNTIME_HOST_TRACE_CACHE_CAP_BYTES: u64 = 6 << 30;

/// Pressure-floor host-RAM cap (4 GiB) across all shards of a streamed batch
/// for Stage-1 truncated Merkle trees retained across the challenge barrier
/// when live host RSS is within the soft pressure margin (or when OS RSS is
/// unavailable). Scaled down on smaller workspaces/budgets and still subject
/// to the hard RSS safety margin below `host_limit`.
const DEFAULT_STAGE1_TREE_FLOOR_CAP_BYTES: u64 = 4 << 30;

/// Adaptive upper ceiling (24 GiB) used by
/// [`default_stage1_tree_max_cap_bytes`].
const DEFAULT_STAGE1_TREE_MAX_CAP_BYTES: u64 = 24 << 30;

/// Tighter runtime adaptive ceiling (8 GiB) applied by
/// [`configured_stage1_tree_budget`] when `AIUR_STAGE1_TREE_TOTAL_CAP_BYTES`
/// is unset, bounding combined host trace + Stage-1 tree caches well below the
/// 48 GiB process RSS target (override via `AIUR_STAGE1_TREE_TOTAL_CAP_BYTES`).
const RUNTIME_STAGE1_TREE_MAX_CAP_BYTES: u64 = 8 << 30;

/// Hard safety reserve below `host_limit` (`min(16 GiB, limit / 8)`) that
/// adaptive Stage-1 tree retention will never cross, even for the 4 GiB floor.
const DEFAULT_STAGE1_TREE_HARD_MARGIN_BYTES: u64 = 16 << 30;

/// Default per-shard Stage-1 truncated Merkle tree cap in `multi-stark`
/// (`512 MiB`), overridden by `MULTI_STARK_STAGE1_TREE_CAP_BYTES`.
const DEFAULT_MULTI_STARK_STAGE1_TREE_CAP_BYTES: usize = 512 << 20;

/// Default VRAM safety cushion (4 GiB) preserved above each shard's estimated
/// Stage-1 commit and Round-2 proving peak when retaining evictable 1× device
/// traces across the barrier. Override with
/// `MULTI_STARK_STAGE1_RETAIN_1X_RESERVE_BYTES`.
const DEFAULT_RETAIN_1X_RESERVE_BYTES: usize = 4 << 30;

/// One-time CUDA/sppark stream memory-pool warmup overhead (8 GiB) deducted
/// from initial `idle_free` during upfront 1× knapsack planning so planned
/// retention matches live post-Stage-1 free memory without R2 churn.
const CUDA_POOL_OVERHEAD_BYTES: usize = 8 << 30;

/// Strategy for retaining Round-1 1× device traces across the challenge barrier
/// for unretained shards (`MULTI_STARK_STAGE1_RETAIN_1X_MODE`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Retain1xMode {
  /// Host-1× first across unretained shards (highest speedup per GiB), then
  /// upgrade earliest Round-2 shards to full-1× using remaining headroom.
  Auto,
  /// Attempt full-1× retention (host + generated) with dynamic live eviction.
  Full,
  /// Retain host-populated 1× device traces only.
  Host,
  /// Disable 1× device trace retention.
  Off,
}

/// Default Stage-1 1× device-trace retention mode for a GPU with
/// `total_vram_bytes` of memory. GPUs with at least
/// [`planning::LARGE_VRAM_THRESHOLD_BYTES`] (`140 GiB`, e.g. H200 / B200)
/// default to [`Retain1xMode::Auto`] so unretained shards keep host-1× and
/// earliest full-1× traces in HBM across Round 1→2; smaller GPUs (`<= 128 GiB`,
/// e.g. 96 GiB Blackwell) default to [`Retain1xMode::Off`] to preserve peak
/// VRAM headroom alongside `HostTraceCache`.
pub(super) const fn default_retain_1x_mode_for_vram(
  total_vram_bytes: Option<u64>,
) -> Retain1xMode {
  match total_vram_bytes {
    Some(bytes) if bytes >= planning::LARGE_VRAM_THRESHOLD_BYTES => {
      Retain1xMode::Auto
    },
    _ => Retain1xMode::Off,
  }
}

pub(super) fn configured_retain_1x_mode_for_vram(
  total_vram_bytes: Option<u64>,
) -> Result<Retain1xMode, String> {
  match std::env::var("MULTI_STARK_STAGE1_RETAIN_1X_MODE") {
    Ok(raw) => match raw.trim().to_ascii_lowercase().as_str() {
      "" | "off" | "0" | "false" | "none" => Ok(Retain1xMode::Off),
      "auto" => Ok(Retain1xMode::Auto),
      "full" | "all" => Ok(Retain1xMode::Full),
      "host" => Ok(Retain1xMode::Host),
      other => Err(format!(
        "MULTI_STARK_STAGE1_RETAIN_1X_MODE must be auto|full|host|off, got {other:?}"
      )),
    },
    Err(std::env::VarError::NotPresent) => {
      Ok(default_retain_1x_mode_for_vram(total_vram_bytes))
    },
    Err(e) => Err(format!("MULTI_STARK_STAGE1_RETAIN_1X_MODE: {e}")),
  }
}

pub(super) fn configured_retain_1x_reserve_bytes() -> Result<usize, String> {
  match std::env::var("MULTI_STARK_STAGE1_RETAIN_1X_RESERVE_BYTES") {
    Ok(raw) => raw.trim().parse::<usize>().map_err(|e| {
      format!(
        "MULTI_STARK_STAGE1_RETAIN_1X_RESERVE_BYTES must be a non-negative integer: {e}"
      )
    }),
    Err(std::env::VarError::NotPresent) => Ok(DEFAULT_RETAIN_1X_RESERVE_BYTES),
    Err(e) => Err(format!("MULTI_STARK_STAGE1_RETAIN_1X_RESERVE_BYTES: {e}")),
  }
}

pub(super) fn default_host_trace_cache_bytes(
  host_workspace_bytes: Option<u64>,
) -> usize {
  let basis = host_workspace_bytes.or_else(planning::default_budget);
  let cap = basis.map_or(DEFAULT_HOST_TRACE_CACHE_CAP_BYTES, |b| {
    (b / 4).min(DEFAULT_HOST_TRACE_CACHE_CAP_BYTES)
  });
  usize::try_from(cap).unwrap_or(usize::MAX)
}

fn runtime_host_trace_cache_bytes(
  host_workspace_bytes: Option<u64>,
  default_budget_bytes: Option<u64>,
) -> usize {
  let raw = default_host_trace_cache_bytes(host_workspace_bytes);
  let mut cap = RUNTIME_HOST_TRACE_CACHE_CAP_BYTES;
  if let Some(ws) = host_workspace_bytes {
    cap = cap.min(ws / 4);
  }
  if let Some(budget) = default_budget_bytes {
    cap = cap.min(budget / 8);
  }
  raw.min(usize::try_from(cap).unwrap_or(usize::MAX))
}

pub(super) fn configured_host_trace_cache_bytes(
  host_workspace_bytes: Option<u64>,
) -> Result<usize, String> {
  match std::env::var("AIUR_HOST_TRACE_CACHE_BYTES") {
    Ok(raw) => raw.trim().parse::<usize>().map_err(|e| {
      format!("AIUR_HOST_TRACE_CACHE_BYTES must be a non-negative integer: {e}")
    }),
    Err(std::env::VarError::NotPresent) => Ok(runtime_host_trace_cache_bytes(
      host_workspace_bytes,
      planning::default_budget(),
    )),
    Err(e) => Err(format!("AIUR_HOST_TRACE_CACHE_BYTES: {e}")),
  }
}

/// Pressure-floor Stage-1 retained-tree budget (bytes) applied when live RSS
/// is within the soft pressure margin (or when OS RSS is unavailable).
pub(super) fn default_stage1_tree_floor_cap_bytes(
  host_workspace_bytes: Option<u64>,
  host_ram_limit_bytes: Option<u64>,
) -> usize {
  let mut cap = DEFAULT_STAGE1_TREE_FLOOR_CAP_BYTES;
  if let Some(ws) = host_workspace_bytes {
    cap = cap.min(ws / 4);
  }
  if let Some(limit) = host_ram_limit_bytes.or_else(planning::default_budget) {
    cap = cap.min(limit / 16);
  }
  usize::try_from(cap).unwrap_or(usize::MAX)
}

/// Adaptive ceiling for Stage-1 retained trees when live RSS has headroom
/// below `host_ram_limit_bytes` (`min(24 GiB, host_limit / 4)`), never less
/// than the pressure floor.
pub(super) fn default_stage1_tree_max_cap_bytes(
  host_workspace_bytes: Option<u64>,
  host_ram_limit_bytes: Option<u64>,
) -> usize {
  let floor = default_stage1_tree_floor_cap_bytes(
    host_workspace_bytes,
    host_ram_limit_bytes,
  );
  let ceiling = match host_ram_limit_bytes.or_else(planning::default_budget) {
    Some(limit) => (limit / 4).min(DEFAULT_STAGE1_TREE_MAX_CAP_BYTES),
    None => host_workspace_bytes
      .map_or(DEFAULT_STAGE1_TREE_FLOOR_CAP_BYTES, |ws| {
        ws.min(DEFAULT_STAGE1_TREE_MAX_CAP_BYTES)
      }),
  };
  usize::try_from(ceiling).unwrap_or(usize::MAX).max(floor)
}

fn runtime_stage1_tree_caps(
  host_workspace_bytes: Option<u64>,
  effective_limit: Option<u64>,
) -> (usize, usize) {
  let raw_floor = default_stage1_tree_floor_cap_bytes(
    host_workspace_bytes,
    effective_limit,
  );
  let raw_max = default_stage1_tree_max_cap_bytes(
    host_workspace_bytes,
    effective_limit,
  );
  let limit_cap = effective_limit.map_or(RUNTIME_STAGE1_TREE_MAX_CAP_BYTES, |l| {
    (l / 6).min(RUNTIME_STAGE1_TREE_MAX_CAP_BYTES)
  });
  let max_cap = raw_max
    .min(usize::try_from(limit_cap).unwrap_or(usize::MAX));
  let floor_cap = raw_floor.min(max_cap);
  (floor_cap, max_cap)
}

fn configured_stage1_tree_budget(
  host_workspace_bytes: Option<u64>,
  host_ram_limit_bytes: Option<u64>,
  per_shard_cap: usize,
  log_blowup: usize,
  cap_height: usize,
) -> Result<Stage1TreeBudget, String> {
  match std::env::var("AIUR_STAGE1_TREE_TOTAL_CAP_BYTES") {
    Ok(raw) => {
      let cap = raw.trim().parse::<usize>().map_err(|e| {
        format!(
          "AIUR_STAGE1_TREE_TOTAL_CAP_BYTES must be a non-negative integer: {e}"
        )
      })?;
      Ok(Stage1TreeBudget::fixed(cap, per_shard_cap, log_blowup, cap_height))
    },
    Err(std::env::VarError::NotPresent) => {
      let effective_limit =
        host_ram_limit_bytes.or_else(planning::default_budget);
      let (floor_cap, max_cap) =
        runtime_stage1_tree_caps(host_workspace_bytes, effective_limit);
      let host_limit =
        effective_limit.map(|b| usize::try_from(b).unwrap_or(usize::MAX));
      Ok(Stage1TreeBudget::adaptive(
        floor_cap,
        max_cap,
        host_limit,
        per_shard_cap,
        log_blowup,
        cap_height,
      ))
    },
    Err(e) => Err(format!("AIUR_STAGE1_TREE_TOTAL_CAP_BYTES: {e}")),
  }
}

fn record_storage_bytes(s: &crate::execute::RecordStorage) -> usize {
  s.query_vector_capacity_bytes
    .saturating_add(s.query_index_estimate_bytes)
    .saturating_add(s.query_refs_bytes)
    .saturating_add(s.rom_vector_capacity_bytes)
    .saturating_add(s.rom_index_estimate_bytes)
}

/// Compact a completed [`Execution`] record prior to Protocol `v7` streamed
/// proving by releasing prefetched arena chunks and dropping query hash
/// indexes not probed by any active function's host fill or depth pass.
///
/// Preserves ROM `Memory` type slots so `V7Backend::prove_incremental_fed`'s
/// `validate_record` check succeeds while still releasing unused query-index
/// and prefetch memory directly back to the record's reservation budget. Any
/// subsequent query lookup on a dropped table rebuilds lazily, keeping
/// compaction lossless. Returns `(freed_bytes, remaining_storage_bytes)`.
pub fn compact_v7_record_for_proving<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  record: &mut Execution<B>,
) -> (usize, usize) {
  let pre_bytes = record_storage_bytes(&record.storage_usage());
  record.queries.drop_prefetched();
  record.memory.drop_prefetched();

  let num_functions = plan.artifact.functions.len();
  let mut keep_tables = vec![false; num_functions];
  let mut keep_rom_widths = rustc_hash::FxHashSet::default();
  for (f, table) in record.queries.tables.iter().enumerate() {
    if table.len() > 0 && f < plan.fills.len() {
      plan.fills[f].host_lookup_requirements(
        num_functions,
        &mut keep_tables,
        &mut keep_rom_widths,
      );
      if let Some(&chip) = plan.members.get(f)
        && let Some(depth_fill) = plan.depth.fills.get(chip)
      {
        depth_fill.host_lookup_tables(&mut keep_tables);
      }
    }
  }
  if record.queries.tables.iter().any(|t| t.refs.is_some())
    && let Some(ref_plan) = plan.program.ref_plan()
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
  let freed_indexes = record.queries.drop_indexes(&keep_tables);
  let post_bytes = record_storage_bytes(&record.storage_usage());
  let freed = pre_bytes.saturating_sub(post_bytes).max(freed_indexes);
  (freed, post_bytes)
}

fn live_rss_bytes() -> Option<usize> {
  let rss = planning::resident_memory();
  (rss > 0).then(|| usize::try_from(rss).unwrap_or(usize::MAX))
}

fn configured_multi_stark_stage1_tree_cap_bytes() -> Result<usize, String> {
  match std::env::var("MULTI_STARK_STAGE1_TREE_CAP_BYTES") {
    Ok(raw) => raw.trim().parse::<usize>().map_err(|e| {
      format!(
        "MULTI_STARK_STAGE1_TREE_CAP_BYTES must be a non-negative integer: {e}"
      )
    }),
    Err(std::env::VarError::NotPresent) => {
      Ok(DEFAULT_MULTI_STARK_STAGE1_TREE_CAP_BYTES)
    },
    Err(e) => Err(format!("MULTI_STARK_STAGE1_TREE_CAP_BYTES: {e}")),
  }
}

/// Host-RAM bytes `multi-stark`'s `TruncatedMerkleTree` allocates for a shard
/// whose tallest active trace has `tallest_trace_height` rows (mirroring
/// `TruncatedMerkleTree::choose_drop_levels`).
pub(super) fn estimated_stage1_tree_bytes(
  tallest_trace_height: usize,
  log_blowup: usize,
  cap_height: usize,
  per_shard_cap: usize,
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
  for drop_levels in 0..=max_drop {
    let base = row_count >> drop_levels;
    let bytes = (2 * base - 1).saturating_mul(32);
    if bytes <= per_shard_cap {
      return bytes;
    }
  }
  let base = row_count >> max_drop;
  (2 * base - 1).saturating_mul(32)
}

/// Batch-wide adaptive host-RAM budget bounding the sum of retained Stage-1
/// truncated Merkle trees across all unretained shards of a streamed proof.
///
/// In adaptive mode (no explicit `AIUR_STAGE1_TREE_TOTAL_CAP_BYTES`), expands
/// up to `max_cap_bytes` while live OS `VmRSS` stays below the soft ceiling
/// (`host_limit - host_limit / 4`), throttles down to `floor_cap_bytes` under
/// memory pressure, and stops completely above the hard ceiling
/// (`host_limit - min(16 GiB, host_limit / 8)`).
pub(super) struct Stage1TreeBudget {
  reserved_bytes: usize,
  floor_cap_bytes: usize,
  max_cap_bytes: usize,
  host_limit_bytes: Option<usize>,
  explicit_cap: bool,
  per_shard_cap: usize,
  log_blowup: usize,
  cap_height: usize,
}

impl Stage1TreeBudget {
  pub(super) fn fixed(
    total_cap_bytes: usize,
    per_shard_cap: usize,
    log_blowup: usize,
    cap_height: usize,
  ) -> Self {
    Self {
      reserved_bytes: 0,
      floor_cap_bytes: total_cap_bytes,
      max_cap_bytes: total_cap_bytes,
      host_limit_bytes: None,
      explicit_cap: true,
      per_shard_cap,
      log_blowup,
      cap_height,
    }
  }

  pub(super) fn adaptive(
    floor_cap_bytes: usize,
    max_cap_bytes: usize,
    host_limit_bytes: Option<usize>,
    per_shard_cap: usize,
    log_blowup: usize,
    cap_height: usize,
  ) -> Self {
    Self {
      reserved_bytes: 0,
      floor_cap_bytes,
      max_cap_bytes: max_cap_bytes.max(floor_cap_bytes),
      host_limit_bytes,
      explicit_cap: false,
      per_shard_cap,
      log_blowup,
      cap_height,
    }
  }

  pub(super) fn try_reserve(
    &mut self,
    tallest_trace_height: usize,
    live_rss: Option<usize>,
  ) -> Option<usize> {
    let bytes = estimated_stage1_tree_bytes(
      tallest_trace_height,
      self.log_blowup,
      self.cap_height,
      self.per_shard_cap,
    );
    let next_reserved = self.reserved_bytes.saturating_add(bytes);
    if bytes == 0 || next_reserved > self.max_cap_bytes {
      return None;
    }
    if !self.explicit_cap {
      match (self.host_limit_bytes, live_rss) {
        (Some(limit), Some(rss)) => {
          let soft_margin = limit / 4;
          let hard_margin = (limit / 8).min(
            usize::try_from(DEFAULT_STAGE1_TREE_HARD_MARGIN_BYTES)
              .unwrap_or(usize::MAX),
          );
          let soft_ceiling = limit.saturating_sub(soft_margin);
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
    self.reserved_bytes = next_reserved;
    Some(bytes)
  }

  pub(super) fn refund(&mut self, bytes: usize) {
    self.reserved_bytes = self.reserved_bytes.saturating_sub(bytes);
  }

  #[cfg(test)]
  pub(super) const fn reserved_bytes(&self) -> usize {
    self.reserved_bytes
  }
}

struct HostTraceCacheInner {
  slots: Vec<Option<Vec<Option<RowMajorMatrix<Val>>>>>,
  cached_bytes: usize,
}

/// Bounded host-RAM cache of Round-1 host-populated 1× trace matrices,
/// indexed by shard (`0..shards`) and system circuit (`0..circuits`).
///
/// Populated in Round 1 via zero-copy moves from `Stage1` right before the
/// unretained shard's 4× LDEs are dropped, and moved back into Round-2 witness
/// supply so host circuits skip allocation and CPU row re-population.
pub(super) struct HostTraceCache {
  inner: std::sync::Mutex<HostTraceCacheInner>,
  budget_bytes: usize,
}

impl HostTraceCache {
  pub(super) fn new(num_shards: usize, budget_bytes: usize) -> Self {
    Self {
      inner: std::sync::Mutex::new(HostTraceCacheInner {
        slots: (0..num_shards).map(|_| None).collect(),
        cached_bytes: 0,
      }),
      budget_bytes,
    }
  }

  fn matrix_list_bytes(mats: &[Option<RowMajorMatrix<Val>>]) -> usize {
    mats
      .iter()
      .flatten()
      .map(|m| m.values.len().saturating_mul(size_of::<Val>()))
      .fold(0usize, usize::saturating_add)
  }

  pub(super) fn insert(
    &self,
    shard: usize,
    mats: Vec<Option<RowMajorMatrix<Val>>>,
  ) -> bool {
    if self.budget_bytes == 0 {
      return false;
    }
    let bytes = Self::matrix_list_bytes(&mats);
    if bytes == 0 {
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
    guard.slots[shard] = Some(mats);
    guard.cached_bytes = guard.cached_bytes.saturating_add(bytes);
    true
  }

  pub(super) fn take(
    &self,
    shard: usize,
  ) -> Option<Vec<Option<RowMajorMatrix<Val>>>> {
    if self.budget_bytes == 0 {
      return None;
    }
    let mut guard = self.inner.lock().unwrap_or_else(|e| e.into_inner());
    let mats = guard.slots.get_mut(shard)?.take()?;
    let bytes = Self::matrix_list_bytes(&mats);
    guard.cached_bytes = guard.cached_bytes.saturating_sub(bytes);
    Some(mats)
  }
}

/// Per-shard dynamic VRAM estimates (above idle context/fixed tables) used for
/// upfront 1× retention knapsack planning and live dynamic pre-eviction.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct ShardVramProfile {
  /// Stage-1 4× LDE + retained lookup 1× + Merkle resident size.
  pub s1_resident_bytes: u128,
  /// Peak VRAM needed during Round-1 Stage-1 commitment.
  pub s1_commit_bytes: u128,
  /// Peak additional VRAM allocated by `prove_batch_shard` above
  /// `s1_resident_bytes`.
  pub prove_extra_bytes: u128,
  /// Estimated 1× bytes of host-populated circuits in this shard.
  pub host_1x_bytes: u128,
  /// Estimated 1× bytes of all active circuits (host + generated).
  pub full_1x_bytes: u128,
  /// Device record bytes required to evaluate this shard during `batch_pins`
  /// when unretained (per-shard image bound or whole device record size).
  pub pin_record_bytes: u128,
}

/// Plans per-shard `(keep_all_1x, keep_host_1x)` retention targets across the
/// batch execution timeline.
///
/// Under [`Retain1xMode::Auto`], prioritizes host-populated 1× traces first
/// across unretained shards (highest speedup per GiB of VRAM), then upgrades
/// earliest Round-2 shards to full 1× (host + generated) while remaining
/// timeline headroom permits.
#[allow(clippy::too_many_arguments)]
pub(super) fn plan_1x_retention_targets(
  shards: usize,
  retained_flags: &[bool],
  r2_retained: &[usize],
  r2_unretained: &[usize],
  shard_vram: Option<&[ShardVramProfile]>,
  mode: Retain1xMode,
  idle_free_bytes: u128,
  reserve_bytes: u128,
) -> Vec<(bool, bool)> {
  let mut targets = vec![(false, false); shards];
  match mode {
    Retain1xMode::Off => return targets,
    Retain1xMode::Full => {
      for &s in r2_unretained {
        targets[s] = (true, true);
      }
      return targets;
    },
    Retain1xMode::Host => {
      for &s in r2_unretained {
        targets[s] = (false, true);
      }
      return targets;
    },
    Retain1xMode::Auto => {},
  }
  let Some(vram) = shard_vram.filter(|v| v.len() == shards) else {
    for &s in r2_unretained {
      targets[s] = (false, true);
    }
    return targets;
  };

  // Remaining headroom at each Round-1 step `k` (`0..shards`), each retained
  // Round-2 step, and each unretained Round-2 step.
  let mut r1_avail = vec![0u128; shards];
  for (k, slot) in r1_avail.iter_mut().enumerate() {
    let held_above: u128 = retained_flags
      .iter()
      .enumerate()
      .skip(k + 1)
      .filter(|&(_, &keep)| keep)
      .map(|(r, _)| vram[r].s1_resident_bytes)
      .sum();
    let used = held_above
      .saturating_add(vram[k].s1_commit_bytes)
      .saturating_add(reserve_bytes);
    *slot = idle_free_bytes.saturating_sub(used);
  }
  let held_ret_total: u128 =
    r2_retained.iter().map(|&r| vram[r].s1_resident_bytes).sum();
  let mut r2_ret_avail = vec![0u128; r2_retained.len()];
  let mut held_ret: u128 = held_ret_total;
  for (i, &r) in r2_retained.iter().enumerate() {
    let used = held_ret
      .saturating_add(vram[r].prove_extra_bytes)
      .saturating_add(reserve_bytes);
    r2_ret_avail[i] = idle_free_bytes.saturating_sub(used);
    held_ret = held_ret.saturating_sub(vram[r].s1_resident_bytes);
  }
  let max_unret_pin_rec: u128 =
    r2_unretained.iter().map(|&u| vram[u].pin_record_bytes).max().unwrap_or(0);
  let mut pin_avail: Option<u128> = (max_unret_pin_rec > 0).then(|| {
    let used = held_ret_total
      .saturating_add(max_unret_pin_rec)
      .saturating_add(streaming::STAGE1_PINNING_WORKSPACE_OVERHEAD_BYTES)
      .saturating_add(reserve_bytes);
    idle_free_bytes.saturating_sub(used)
  });
  let mut r2_unret_avail = vec![0u128; r2_unretained.len()];
  for (pos, &s) in r2_unretained.iter().enumerate() {
    let used = vram[s]
      .s1_resident_bytes
      .saturating_add(vram[s].prove_extra_bytes)
      .saturating_add(reserve_bytes);
    r2_unret_avail[pos] = idle_free_bytes.saturating_sub(used);
  }

  let mut try_alloc = |shard: usize, pos: usize, bytes: u128| -> bool {
    if bytes == 0 {
      return false;
    }
    let fits = r1_avail[..shard].iter().all(|&a| a >= bytes)
      && pin_avail.is_none_or(|a| a >= bytes)
      && r2_ret_avail.iter().all(|&a| a >= bytes)
      && r2_unret_avail[..pos].iter().all(|&a| a >= bytes);
    if !fits {
      return false;
    }
    for a in &mut r1_avail[..shard] {
      *a -= bytes;
    }
    if let Some(a) = &mut pin_avail {
      *a -= bytes;
    }
    for a in &mut r2_ret_avail {
      *a -= bytes;
    }
    for a in &mut r2_unret_avail[..pos] {
      *a -= bytes;
    }
    true
  };

  // Pass 1: reserve host-populated 1× traces first across unretained shards.
  for (pos, &s) in r2_unretained.iter().enumerate() {
    if try_alloc(s, pos, vram[s].host_1x_bytes) {
      targets[s].1 = true;
    }
  }
  // Pass 2: upgrade earliest Round-2 shards to full 1× (host + generated).
  for (pos, &s) in r2_unretained.iter().enumerate() {
    let full = vram[s].full_1x_bytes;
    if full == 0 {
      continue;
    }
    let already = if targets[s].1 { vram[s].host_1x_bytes } else { 0 };
    let extra = full.saturating_sub(already);
    if extra == 0 || try_alloc(s, pos, extra) {
      targets[s] = (true, true);
    }
  }
  targets
}

/// Host-RAM threshold (256 MiB) above which retaining a GPU shard's Stage-1
/// commitment across a Protocol `v6` stage-1 pinning barrier would trigger a
/// multi-GiB GPU→host 4× LDE download inside `multi_stark::stage_1_pins`
/// (since Protocol `v6` CUDA accelerates `witness_pins` on-device while
/// `stage_1_pins` falls back to host `get_evaluations_on_domain`).
const CUDA_PINNING_RETAINED_HOST_SPILL_THRESHOLD_BYTES: u128 = 256 << 20;

/// Clears Stage-1 retention flags for multi-shard GPU batches under Protocol
/// `v6` stage-1 pinning whenever a retained shard's 4× LDE meets or exceeds
/// [`CUDA_PINNING_RETAINED_HOST_SPILL_THRESHOLD_BYTES`], steering `batch_pins`
/// through GPU-accelerated `witness_pins` (`0` host LDE download) instead of
/// host `stage_1_pins` (`+25–36 GiB` transient host THP spike).
fn clear_cuda_pinning_host_spill_retained(
  shards: usize,
  stage_1_pinning: bool,
  is_gpu: bool,
  allow_retained_override: bool,
  shard_vram: Option<&[ShardVramProfile]>,
  flags: &mut [bool],
) {
  if shards <= 1 || !stage_1_pinning || !is_gpu || allow_retained_override {
    return;
  }
  let Some(vram) = shard_vram.filter(|v| v.len() == shards) else {
    return;
  };
  for (keep, profile) in flags.iter_mut().zip(vram) {
    if *keep
      && profile.s1_resident_bytes
        >= CUDA_PINNING_RETAINED_HOST_SPILL_THRESHOLD_BYTES
    {
      *keep = false;
    }
  }
}

/// Internal retention and verification controls for streamed batch proving.
#[derive(Clone, Copy, Default)]
pub(super) struct StreamSchedule<'a> {
  /// Per-shard flag indicating whether round one keeps that shard's `Stage1`
  /// across the barrier. When `None`, falls back to the legacy policy
  /// (`Retention::Retain` unless [`Backend::requires_regeneration`] holds, in
  /// which case only shard zero is retained).
  pub retained: Option<&'a [bool]>,
  /// Preferred order in which round two proves retained shards (sorted by
  /// ascending post-stage-1 extra peak so VRAM drops as early as possible).
  pub round2_order: Option<&'a [usize]>,
  /// Whether to run [`Backend::verify_batch`] inline before returning.
  pub verify: bool,
  /// Enables evictable Round-1 1× device trace retention across the barrier
  /// (only when Round-2 witnesses come from the same immutable record).
  pub allow_1x_retention: bool,
  /// Optional per-shard VRAM profile for 1× knapsack sizing and live
  /// pre-eviction guards.
  pub shard_vram: Option<&'a [ShardVramProfile]>,
  /// Optional bounded host-RAM cache of Round-1 host-populated 1× matrices.
  pub host_cache: Option<&'a HostTraceCache>,
}

impl<'p, 'a, B: WitnessField> Backend<'p, 'a, B> {
  /// Multiple GPU shards still regenerate to bound device residency. A single
  /// shard needs the same committed state in round two either way: discarding
  /// it only repeats the upload, LDE and Merkle commitment, without saving peak
  /// memory. Lookup storage and commitment retention are independent choices.
  pub(super) fn requires_regeneration(&self, shards: usize) -> bool {
    self.gpu_lookup_only && shards > 1
  }

  /// Resolves which shards round one retains across the barrier. By default,
  /// shard zero is retained since it commits last in round one and proves
  /// first in round two; an explicit `override_mask` for multi-shard batches
  /// may clear shard zero when stage-1 pinning needs full VRAM headroom for
  /// unretained shards' device records.
  pub(super) fn resolve_retained_flags(
    &self,
    shards: usize,
    retention: Retention,
    override_mask: Option<&[bool]>,
  ) -> Result<Vec<bool>, String> {
    if let Some(mask) = override_mask {
      if mask.len() != shards {
        return Err("retained shard mask length mismatch".into());
      }
      let mut flags = mask.to_vec();
      if shards == 1 {
        flags[0] = true;
      }
      return Ok(flags);
    }
    let retain_all = !self.requires_regeneration(shards)
      && matches!(retention, Retention::Retain);
    let mut flags = vec![retain_all; shards];
    if let Some(first) = flags.first_mut() {
      *first = true;
    }
    Ok(flags)
  }

  /// The `(round, shard)` supplies of a streamed proof for an explicit
  /// per-shard retention mask. Round one always commits shards last to first
  /// (ending on shard zero so deferred host depth-range counts complete before
  /// shard zero's fixed tables); under stage-1 pinning, unretained shards are
  /// then supplied once in ascending shard order to evaluate their pinned
  /// columns at `z₀` (round 1), and finally re-supplied in ascending shard
  /// order to prove (round 2, or round 1 without pinning).
  pub(super) fn supply_order_with_retained(
    shards: usize,
    retained: &[bool],
    stage_1_pinning: bool,
  ) -> Vec<(usize, usize)> {
    let mut order: Vec<_> = (0..shards).rev().map(|shard| (0, shard)).collect();
    if stage_1_pinning {
      for (shard, &keep) in retained.iter().enumerate() {
        if !keep {
          order.push((1, shard));
        }
      }
    }
    let prove_round = if stage_1_pinning { 2 } else { 1 };
    for (shard, &keep) in retained.iter().enumerate() {
      if !keep {
        order.push((prove_round, shard));
      }
    }
    order
  }

  /// The `(round, shard)` supplies of a streamed proof, in the order the
  /// prover takes them. Round one commits the shards last to first, so it
  /// ends on shard zero, which round two proves first: that commitment is
  /// kept across the barrier instead of being regenerated, at no cost in
  /// peak memory, and only the other shards are supplied again (twice when
  /// stage-1 pinning is enabled: once for pinning and once to prove).
  /// Commitment order does not enter the transcript, which sees the headers
  /// by shard.
  pub(super) fn supply_order(
    &self,
    shards: usize,
    retention: Retention,
  ) -> Vec<(usize, usize)> {
    let retain = !self.requires_regeneration(shards)
      && matches!(retention, Retention::Retain);
    let mut retained = vec![retain; shards];
    if let Some(first) = retained.first_mut() {
      *first = true;
    }
    Self::supply_order_with_retained(
      shards,
      &retained,
      self.system.config.stage_1_pinning(),
    )
  }

  /// Fallible two-round streaming. The supplier may replay a record and keep
  /// only its current trace matrices; no whole-environment trace is retained.
  #[cfg(test)]
  pub fn prove_streamed_stage_1(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    plan: StreamPlan,
    mut supply: impl FnMut(usize) -> Result<Vec<RowMajorMatrix<Val>>, String>,
  ) -> Result<BatchProof, String> {
    self.prove_streamed(entry, args, output, plan, |shard| {
      Ok(self.witness_from_main(supply(shard)?).into())
    })
  }

  /// Each supplied witness owns only one shard; `supply` is called in
  /// [`Self::supply_order`]. Regenerated commitments must match the headers
  /// that fixed the batch transcript.
  pub fn prove_streamed(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    plan: StreamPlan,
    supply: impl FnMut(usize) -> Result<PreparedWitness<Val>, String>,
  ) -> Result<BatchProof, String> {
    let schedule = StreamSchedule { verify: true, ..Default::default() };
    self
      .prove_streamed_inner(entry, args, output, plan, schedule, supply)
      .map(|(proof, _)| proof)
  }

  /// [`Self::prove_streamed`] without the trailing inline
  /// [`Self::verify_batch`] check, allowing callers to offload verification
  /// onto a background CPU worker off the GPU proving lane thread.
  pub fn prove_streamed_unverified(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    plan: StreamPlan,
    supply: impl FnMut(usize) -> Result<PreparedWitness<Val>, String>,
  ) -> Result<BatchProof, String> {
    let schedule = StreamSchedule { verify: false, ..Default::default() };
    self
      .prove_streamed_inner(entry, args, output, plan, schedule, supply)
      .map(|(proof, _)| proof)
  }

  fn prove_streamed_inner(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    mut plan: StreamPlan,
    schedule: StreamSchedule<'_>,
    mut supply: impl FnMut(usize) -> Result<PreparedWitness<Val>, String>,
  ) -> Result<(BatchProof, PhaseTimings), String> {
    self.require_committed()?;
    if !self.segmented_memory || !(1..=Self::MAX_SHARDS).contains(&plan.shards)
    {
      return Err("invalid streamed batch".into());
    }
    self.unpinned_shards(plan.shards)?;
    let claim = self.claim(entry, args, output)?;
    plan.memory_intervals.sort_unstable();
    let mut previous = None;
    let mut messages = Vec::new();
    for (width, start, end) in plan.memory_intervals {
      if start >= end
        || end >= Val::ORDER_U64
        || previous.is_some_and(|(w, e)| w == width && start < e)
        || usize::try_from(width)
          .ok()
          .is_none_or(|w| self.rom.widths.binary_search(&w).is_err())
      {
        return Err("invalid streamed memory intervals".into());
      }
      previous = Some((width, end));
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
    let mut retained_flags = self.resolve_retained_flags(
      plan.shards,
      plan.retention,
      schedule.retained,
    )?;
    clear_cuda_pinning_host_spill_retained(
      plan.shards,
      self.system.config.stage_1_pinning(),
      self.system.device_memory_free_bytes().is_some(),
      std::env::var_os("AIUR_CUDA_PIN_ALLOW_RETAINED").is_some(),
      schedule.shard_vram,
      &mut retained_flags,
    );
    let shards_retained = retained_flags.iter().filter(|&&keep| keep).count();
    let shards_regenerated = plan.shards - shards_retained;

    // Resolve Round-2 shard order up front so Round-1 1× retention planning
    // knows the exact execution timeline across the challenge barrier.
    let mut r2_retained = Vec::with_capacity(shards_retained);
    let mut seen = vec![false; plan.shards];
    if let Some(order_hint) = schedule.round2_order {
      for &shard in order_hint {
        if shard < plan.shards && retained_flags[shard] && !seen[shard] {
          seen[shard] = true;
          r2_retained.push(shard);
        }
      }
    }
    for (shard, &keep) in retained_flags.iter().enumerate() {
      if keep && !seen[shard] {
        seen[shard] = true;
        r2_retained.push(shard);
      }
    }
    let r2_unretained: Vec<usize> = retained_flags
      .iter()
      .enumerate()
      .filter_map(|(shard, &keep)| (!keep).then_some(shard))
      .collect();

    let retain_1x_mode =
      if schedule.allow_1x_retention && shards_regenerated > 0 {
        #[cfg(feature = "cuda")]
        let total_vram = gpu::device_total_bytes(self.device);
        #[cfg(not(feature = "cuda"))]
        let total_vram = None;
        configured_retain_1x_mode_for_vram(total_vram)?
      } else {
        Retain1xMode::Off
      };
    let retain_1x_reserve = if retain_1x_mode != Retain1xMode::Off {
      configured_retain_1x_reserve_bytes()?
    } else {
      0
    };
    let idle_free = (retain_1x_mode != Retain1xMode::Off)
      .then(|| self.system.device_memory_free_bytes())
      .flatten();
    let retain_1x_targets = if let Some(free) = idle_free {
      plan_1x_retention_targets(
        plan.shards,
        &retained_flags,
        &r2_retained,
        &r2_unretained,
        schedule.shard_vram,
        retain_1x_mode,
        free.saturating_sub(CUDA_POOL_OVERHEAD_BYTES) as u128,
        retain_1x_reserve as u128,
      )
    } else {
      vec![(false, false); plan.shards]
    };

    let mut headers: Vec<_> = (0..plan.shards).map(|_| None).collect();
    let mut retained: Vec<_> = (0..plan.shards).map(|_| None).collect();
    let mut retained_trees: Vec<
      Option<multi_stark::config::RetainedStage1Tree>,
    > = (0..plan.shards).map(|_| None).collect();
    let mut stage1_tree_budget = configured_stage1_tree_budget(
      self.host_workspace_bytes,
      self.host_ram_limit_bytes,
      configured_multi_stark_stage1_tree_cap_bytes()?,
      self.parameters.log_blowup,
      self.parameters.commitment().cap_height,
    )?;
    let mut retained_1x: Vec<
      Option<multi_stark::config::RetainedStage1Traces>,
    > = (0..plan.shards).map(|_| None).collect();
    let mut stage1_1x_evicted = 0usize;
    let mut host_cache_shards = 0usize;

    let evict_retained_1x_for =
      |retained_1x: &mut [Option<
        multi_stark::config::RetainedStage1Traces,
      >],
       evicted: &mut usize,
       min_free_bytes: usize| {
        if min_free_bytes == 0 {
          return;
        }
        let Some(mut free) = self.system.device_memory_free_bytes() else {
          return;
        };
        while free < min_free_bytes {
          let Some(victim) = retained_1x.iter().rposition(Option::is_some)
          else {
            break;
          };
          retained_1x[victim] = None;
          *evicted += 1;
          free = self.system.device_memory_free_bytes().unwrap_or(usize::MAX);
        }
      };

    let mut lookup_budget = 1u128;
    let mut s1_commit_r1_seconds = 0.0;
    let round1_start = std::time::Instant::now();
    for shard in (0..plan.shards).rev() {
      let witness = supply(shard)?;
      self.check_prepared_shape(&witness)?;
      let mut tallest_trace = 0usize;
      for (trace, circuit) in witness.traces.iter().zip(&self.system.circuits) {
        tallest_trace = tallest_trace.max(trace.height());
        lookup_budget +=
          trace.height() as u128 * circuit.num_lookups.max(1) as u128;
      }
      if lookup_budget >= u128::from(Val::ORDER_U64) {
        return Err("batch height/lookup budget exceeds field".into());
      }
      if idle_free.is_some()
        && let Some(vram) = schedule.shard_vram.and_then(|v| v.get(shard))
      {
        let needed = usize::try_from(
          vram.s1_commit_bytes.saturating_add(retain_1x_reserve as u128),
        )
        .unwrap_or(usize::MAX);
        evict_retained_1x_for(&mut retained_1x, &mut stage1_1x_evicted, needed);
      }
      let (want_all_1x, want_host_1x) = retain_1x_targets[shard];
      let s1_start = std::time::Instant::now();
      let mut stage = if retained_flags[shard] {
        self.system.prove_stage_1(witness)
      } else if want_all_1x || want_host_1x {
        self.system.prove_stage_1_header_only_retain_1x(
          witness,
          want_all_1x,
          want_host_1x,
        )
      } else {
        self.system.prove_stage_1_header_only(witness)
      };
      s1_commit_r1_seconds += s1_start.elapsed().as_secs_f64();
      let claims = if shard == 0 { vec![claim.as_slice()] } else { vec![] };
      headers[shard] = Some(stage.header(&claims));
      if retained_flags[shard] {
        retained[shard] = Some(stage);
      } else {
        if let Some(reserved_tree_bytes) =
          stage1_tree_budget.try_reserve(tallest_trace, live_rss_bytes())
        {
          retained_trees[shard] = self.system.extract_stage_1_tree(&stage);
          if retained_trees[shard].is_none() {
            stage1_tree_budget.refund(reserved_tree_bytes);
          }
        }
        if want_all_1x || want_host_1x {
          retained_1x[shard] = self.system.take_stage_1_device_traces(
            &mut stage,
            want_all_1x,
            want_host_1x,
          );
        }
        if let Some(cache) = schedule.host_cache {
          let host_mats = self.system.take_stage_1_host_traces(&mut stage);
          if !host_mats.is_empty() && cache.insert(shard, host_mats) {
            host_cache_shards += 1;
          }
        }
        drop(stage);
      }
    }
    let round1_seconds = round1_start.elapsed().as_secs_f64();
    let headers: Vec<_> = headers.into_iter().map(Option::unwrap).collect();
    self.shapes_within_budget(
      headers.iter().map(|h| (h.active.as_slice(), h.log_degrees.as_slice())),
    )?;
    let preamble = multi_stark::batch::BatchPreamble { headers, messages };
    let (transcript, pins) = if self.system.config.stage_1_pinning() {
      if idle_free.is_some()
        && let Some(vram) = schedule.shard_vram
      {
        let max_pin_rec = retained_flags
          .iter()
          .enumerate()
          .filter(|&(_, &keep)| !keep)
          .filter_map(|(s, _)| vram.get(s).map(|v| v.pin_record_bytes))
          .max()
          .unwrap_or(0);
        if max_pin_rec > 0 {
          let pin_needed = usize::try_from(
            max_pin_rec
              .saturating_add(
                streaming::STAGE1_PINNING_WORKSPACE_OVERHEAD_BYTES,
              )
              .saturating_add(retain_1x_reserve as u128),
          )
          .unwrap_or(usize::MAX);
          evict_retained_1x_for(
            &mut retained_1x,
            &mut stage1_1x_evicted,
            pin_needed,
          );
        }
      }
      let pinning = self.system.pinning_transcript(&preamble);
      let pins = self.system.batch_pins(
        &self.key,
        &preamble,
        pinning.point(),
        &retained,
        |shard| {
          let witness = supply(shard)?;
          self.check_prepared_shape(&witness)?;
          Ok::<_, String>(witness)
        },
      )?;
      (pinning.absorb(pins.values()), pins)
    } else {
      (self.system.batch_transcript(&preamble), BatchPins::default())
    };

    let mut proofs: Vec<_> = (0..plan.shards).map(|_| None).collect();
    let mut s1_commit_r2_seconds = 0.0;
    let mut shard_prove_seconds = 0.0;
    let mut stage1_trees_reused = 0usize;
    let mut stage1_1x_reused = 0usize;
    let round2_start = std::time::Instant::now();
    for shard in r2_retained.into_iter().chain(r2_unretained) {
      let claims = if shard == 0 { vec![claim.as_slice()] } else { vec![] };
      let stage = if let Some(stage) = retained[shard].take() {
        stage
      } else {
        let witness = supply(shard)?;
        self.check_prepared_shape(&witness)?;
        let retained_tree = retained_trees[shard].take();
        let dev_1x = retained_1x[shard].take();
        if idle_free.is_some()
          && let Some(vram) = schedule.shard_vram.and_then(|v| v.get(shard))
        {
          let already_1x =
            dev_1x.as_ref().map_or(0u128, |t| t.device_bytes() as u128);
          let recommit_needed = usize::try_from(
            vram
              .s1_resident_bytes
              .saturating_sub(already_1x)
              .saturating_add(2u128 << 30)
              .saturating_add(retain_1x_reserve as u128),
          )
          .unwrap_or(usize::MAX);
          evict_retained_1x_for(
            &mut retained_1x,
            &mut stage1_1x_evicted,
            recommit_needed,
          );
        }
        if retained_tree.is_some() {
          stage1_trees_reused += 1;
        }
        if dev_1x.is_some() {
          stage1_1x_reused += 1;
        }
        let s1_start = std::time::Instant::now();
        let stage = self.system.prove_stage_1_with_retained(
          witness,
          retained_tree,
          dev_1x,
        );
        s1_commit_r2_seconds += s1_start.elapsed().as_secs_f64();
        if stage.header(&claims) != preamble.headers[shard] {
          return Err(format!("streamed shard {shard} changed between rounds"));
        }
        stage
      };
      if idle_free.is_some()
        && let Some(vram) = schedule.shard_vram.and_then(|v| v.get(shard))
      {
        let prove_needed = usize::try_from(
          vram.prove_extra_bytes.saturating_add(retain_1x_reserve as u128),
        )
        .unwrap_or(usize::MAX);
        evict_retained_1x_for(
          &mut retained_1x,
          &mut stage1_1x_evicted,
          prove_needed,
        );
      }
      let prove_start = std::time::Instant::now();
      let shard_proof = self
        .system
        .prove_batch_shard(&self.key, stage, &claims, &transcript, &pins, shard)
        .map_err(|e| format!("streamed shard {shard} proving failed: {e}"))?;
      shard_prove_seconds += prove_start.elapsed().as_secs_f64();
      proofs[shard] = Some(shard_proof);
    }
    let round2_seconds = round2_start.elapsed().as_secs_f64();
    let proofs = proofs.into_iter().map(Option::unwrap).collect();
    let proof = BatchProof { preamble, pinned: pins.into_values(), proofs };
    let verify_seconds = if schedule.verify {
      let verify_start = std::time::Instant::now();
      self.verify_batch(entry, args, output, &proof)?;
      verify_start.elapsed().as_secs_f64()
    } else {
      0.0
    };
    let phases = PhaseTimings {
      round1_seconds,
      round2_seconds,
      s1_commit_r1_seconds,
      s1_commit_r2_seconds,
      shard_prove_seconds,
      verify_seconds,
      shards_total: plan.shards,
      shards_retained,
      shards_regenerated,
      stage1_trees_reused,
      stage1_1x_reused,
      stage1_1x_evicted,
      host_cache_shards,
    };
    if std::env::var_os("AIUR_PHASE_TIMERS").is_some()
      || std::env::var_os("AIUR_POPULATION_REPORT").is_some()
    {
      eprintln!(
        "[aiur/stark] phases: shards={} retained={} regen={} trees_reused={} \
         1x_reused={} 1x_evicted={} host_cached={} \
         round1={:.3}s (s1_commit={:.3}s) round2={:.3}s (s1_recommit={:.3}s, \
         prove={:.3}s) verify={:.3}s",
        phases.shards_total,
        phases.shards_retained,
        phases.shards_regenerated,
        phases.stage1_trees_reused,
        phases.stage1_1x_reused,
        phases.stage1_1x_evicted,
        phases.host_cache_shards,
        phases.round1_seconds,
        phases.s1_commit_r1_seconds,
        phases.round2_seconds,
        phases.s1_commit_r2_seconds,
        phases.shard_prove_seconds,
        phases.verify_seconds,
      );
    }
    Ok((proof, phases))
  }

  /// Whether [`Self::prove_streamed_scheduled`] builds the witnesses of
  /// `order` on a producer thread while earlier shards prove.
  pub(super) fn pipelines(
    order: &[(usize, usize)],
    feed: Option<&ShardFeed>,
  ) -> bool {
    feed.is_some() && order.len() >= 2
  }

  /// [`Self::prove_streamed`] with `supply(round, shard)`. With a `feed`,
  /// a producer thread on the feed's pool builds the next witness while the
  /// calling thread commits or proves the current one; a rendezvous channel
  /// keeps at most one finished witness ahead, and the producer stops at
  /// its first error. Supplies follow [`Self::supply_order`] either way, so
  /// the proof bytes are the same.
  ///
  /// Generated traces are descriptors that the prover fills on the calling
  /// thread during commitment, and they exist only with device lookups, so
  /// the producer never materializes one to build host lookups. It does
  /// reach the device in one place: building a witness of a per-shard device
  /// record starts uploading that shard's image on a prefetch thread
  /// (`gpu::DeviceRecord::prefetch`), which overlaps the shard the calling
  /// thread proves, so the supplier reserves that upload's device memory
  /// before handing over the previous witness
  /// (`gpu::DeviceRecord::reserve_next`). Every CUDA entry point selects
  /// its device and synchronizes its per-thread stream before returning, so
  /// a handed-over witness carries no pending device work of its own.
  pub fn prove_streamed_scheduled(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    plan: StreamPlan,
    feed: Option<&ShardFeed>,
    supply: impl Fn(usize, usize) -> Result<PreparedWitness<Val>, String> + Sync,
  ) -> Result<Streamed, String>
  where
    Self: Sync,
  {
    let schedule = StreamSchedule { verify: true, ..Default::default() };
    self.prove_streamed_scheduled_with(
      entry, args, output, plan, schedule, feed, supply,
    )
  }

  #[allow(clippy::too_many_arguments)]
  pub(super) fn prove_streamed_scheduled_with(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    plan: StreamPlan,
    schedule: StreamSchedule<'_>,
    feed: Option<&ShardFeed>,
    supply: impl Fn(usize, usize) -> Result<PreparedWitness<Val>, String> + Sync,
  ) -> Result<Streamed, String>
  where
    Self: Sync,
  {
    let mut retained_flags = self.resolve_retained_flags(
      plan.shards,
      plan.retention,
      schedule.retained,
    )?;
    clear_cuda_pinning_host_spill_retained(
      plan.shards,
      self.system.config.stage_1_pinning(),
      self.system.device_memory_free_bytes().is_some(),
      std::env::var_os("AIUR_CUDA_PIN_ALLOW_RETAINED").is_some(),
      schedule.shard_vram,
      &mut retained_flags,
    );
    let order = Self::supply_order_with_retained(
      plan.shards,
      &retained_flags,
      self.system.config.stage_1_pinning(),
    );
    let schedule =
      StreamSchedule { retained: Some(&retained_flags), ..schedule };
    let Some(feed) = feed.filter(|_| Self::pipelines(&order, feed)) else {
      return self
        .supply_serially(entry, args, output, plan, schedule, order, &supply);
    };
    let mut stall = std::time::Duration::ZERO;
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
        plan,
        schedule,
        |shard| {
          let start = std::time::Instant::now();
          let (supplied, witness) = receiver
            .recv()
            .map_err(|e| format!("shard population worker stopped: {e}"))?;
          stall += start.elapsed();
          if supplied != shard {
            return Err(format!(
              "population worker supplied shard {supplied} for {shard}"
            ));
          }
          witness
        },
      );
      (result, stall)
    };
    let (result, stall) = std::thread::scope(|scope| {
      let producer = scope.spawn(move || feed.install(produce));
      // Returning drops the receiver, which stops the producer at its next
      // send.
      let consumed = consume();
      producer
        .join()
        .ok()
        .ok_or_else(|| "shard population worker panicked".to_owned())?;
      Ok::<_, String>(consumed)
    })?;
    let (proof, phases) = result?;
    Ok(Streamed { proof, stall, pipelined: true, phases })
  }

  #[allow(clippy::too_many_arguments)]
  fn supply_serially(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    plan: StreamPlan,
    schedule: StreamSchedule<'_>,
    order: Vec<(usize, usize)>,
    supply: &(impl Fn(usize, usize) -> Result<PreparedWitness<Val>, String> + Sync),
  ) -> Result<Streamed, String> {
    let mut stall = std::time::Duration::ZERO;
    let mut order = order.into_iter();
    let (proof, phases) = self.prove_streamed_inner(
      entry,
      args,
      output,
      plan,
      schedule,
      |shard| {
        let start = std::time::Instant::now();
        let (round, expected) =
          order.next().ok_or("streamed prover took an unplanned supply")?;
        if expected != shard {
          return Err(format!(
            "streamed prover took shard {shard}, not {expected}"
          ));
        }
        let witness = supply(round, shard);
        stall += start.elapsed();
        witness
      },
    )?;
    Ok(Streamed { proof, stall, pipelined: false, phases })
  }

  fn check_prepared_shape(
    &self,
    witness: &PreparedWitness<Val>,
  ) -> Result<(), String> {
    if witness.traces.len() != self.system.circuits.len()
      || witness.lookups.len() != witness.traces.len()
    {
      return Err("wrong circuit count".into());
    }
    let mut active = Vec::new();
    let mut degrees = Vec::new();
    for (trace, circuit) in witness.traces.iter().zip(&self.system.circuits) {
      if trace.width() != circuit.main_width || trace.width() == 0 {
        return Err("invalid main trace width".into());
      }
      if let TraceSource::Host(matrix) = trace
        && !matrix.values.len().is_multiple_of(matrix.width)
      {
        return Err("partial main trace row".into());
      }
      let height = trace.height();
      if height != 0 && !height.is_power_of_two() {
        return Err("invalid main trace shape".into());
      }
      active.push(height != 0);
      if height != 0 {
        degrees.push(
          u8::try_from(height.ilog2())
            .map_err(|e| format!("trace height: {e}"))?,
        );
      }
    }
    self.check_shape(&active, &degrees)
  }

  #[cfg(test)]
  pub fn slice_stage_1(
    &self,
    traces: &[RowMajorMatrix<Val>],
    shard: usize,
    max_rows: usize,
  ) -> Result<Vec<RowMajorMatrix<Val>>, String> {
    if max_rows == 0
      || !max_rows.is_power_of_two()
      || traces.len() != self.system.circuits.len()
    {
      return Err("invalid stage-one slice".into());
    }
    let begin = shard.checked_mul(max_rows).ok_or("shard offset overflow")?;
    let slice = |(trace, circuit): (&RowMajorMatrix<Val>, &Circuit<Val>)| {
      Self::slice_matrix(trace, circuit, shard, begin, max_rows)
    };
    #[cfg(feature = "parallel")]
    let sliced =
      traces.par_iter().zip(&self.system.circuits).map(slice).collect();
    #[cfg(not(feature = "parallel"))]
    let sliced = traces.iter().zip(&self.system.circuits).map(slice).collect();
    Ok(sliced)
  }

  #[cfg(test)]
  fn slice_matrix(
    trace: &RowMajorMatrix<Val>,
    circuit: &Circuit<Val>,
    shard: usize,
    begin: usize,
    max_rows: usize,
  ) -> RowMajorMatrix<Val> {
    if circuit.preprocessed_height != 0 {
      return if shard == 0 {
        RowMajorMatrix::new(copy_rows(&trace.values), trace.width)
      } else {
        RowMajorMatrix::new(Val::zero_vec(trace.values.len()), trace.width)
      };
    }
    let begin = begin.min(trace.height());
    let end = begin.saturating_add(max_rows).min(trace.height());
    RowMajorMatrix::new(
      copy_rows(&trace.values[begin * trace.width..end * trace.width]),
      trace.width,
    )
  }

  /// The supplier's slice for `shard`. On the shard's last supply, a matrix
  /// that no other shard reads (shard zero's fixed tables and every circuit
  /// no taller than one shard) moves out of the source instead of being
  /// copied; later shards only need its dimensions. With one retained shard
  /// this moves the whole witness.
  #[cfg(test)]
  fn take_stage_1(
    &self,
    source: &mut [RowMajorMatrix<Val>],
    fixed_cells: &[usize],
    shard: usize,
    max_rows: usize,
    last: bool,
  ) -> Vec<RowMajorMatrix<Val>> {
    let begin = shard * max_rows;
    let mut taken: Vec<_> = (0..source.len()).map(|_| None).collect();
    if last && shard == 0 {
      for ((trace, circuit), slot) in
        source.iter_mut().zip(&self.system.circuits).zip(&mut taken)
      {
        if circuit.preprocessed_height != 0 || trace.height() <= max_rows {
          let width = trace.width;
          *slot = Some(std::mem::replace(
            trace,
            RowMajorMatrix::new(Vec::new(), width),
          ));
        }
      }
    }
    let sliced = {
      let source = &*source;
      let slice = |(i, taken): (usize, Option<RowMajorMatrix<Val>>)| {
        taken.unwrap_or_else(|| {
          let (trace, circuit) = (&source[i], &self.system.circuits[i]);
          if circuit.preprocessed_height != 0 && shard != 0 {
            RowMajorMatrix::new(Val::zero_vec(fixed_cells[i]), trace.width)
          } else {
            Self::slice_matrix(trace, circuit, shard, begin, max_rows)
          }
        })
      };
      #[cfg(feature = "parallel")]
      let sliced = taken.into_par_iter().enumerate().map(slice).collect();
      #[cfg(not(feature = "parallel"))]
      let sliced = taken.into_iter().enumerate().map(slice).collect();
      sliced
    };
    if last {
      let end = begin.saturating_add(max_rows);
      for (trace, circuit) in source.iter_mut().zip(&self.system.circuits) {
        if circuit.preprocessed_height == 0 && end >= trace.height() {
          trace.values = Vec::new();
        }
      }
    }
    sliced
  }

  pub fn verifying_key_bytes(&self) -> Result<Vec<u8>, String> {
    self.require_committed()?;
    if !self.segmented_memory {
      return Err("export a batch backend key for recursion".into());
    }
    stark_key::try_to_bytes_named(
      &self.system,
      self.parameters.commitment(),
      self.fri_parameters,
      Some(&self.names),
    )
  }

  /// Re-encode this committed batch backend's verifying key under alternate
  /// FRI parameters `fri` while keeping `self.parameters.commitment()`
  /// unchanged, enforcing [`stark_key::security::check_with_shape_for_pinning`].
  pub fn verifying_key_bytes_with_fri(
    &self,
    fri: FriParameters,
    shape: stark_key::security::ShapeLimits,
  ) -> Result<Vec<u8>, String> {
    self.require_committed()?;
    if !self.segmented_memory {
      return Err("export a batch backend key for recursion".into());
    }
    let commitment = self.parameters.commitment();
    stark_key::security::check_with_shape_for_pinning(
      &commitment,
      &fri,
      shape,
      self.system.config.stage_1_pinning(),
    )?;
    stark_key::try_to_bytes_named(
      &self.system,
      commitment,
      fri,
      Some(&self.names),
    )
  }

  /// Partition stage-one matrices into at most `max_rows` rows per function
  /// or memory chip. Fixed tables retain their exact domain in every shard.
  /// Regenerate keeps only headers at the barrier, bounding committed state
  /// by one shard. The execution record and source stage-one matrices remain.
  #[cfg(test)]
  pub fn prove_batch(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    witness: SystemWitness<Val>,
    max_rows: usize,
    retention: Retention,
  ) -> Result<BatchProof, String> {
    let SystemWitness { traces, lookups } = witness;
    // Whole-trace lookup rows are invalid at the new shard boundaries and
    // would otherwise remain resident through both proving rounds.
    drop(lookups);
    self.prove_batch_stage_1(entry, args, output, traces, max_rows, retention)
  }

  /// Prove directly from stage-one matrices, computing lookup buffers only
  /// for the shard currently being committed. Pair with `generate_stage_1`.
  #[cfg(test)]
  pub fn prove_batch_stage_1(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    traces: Vec<RowMajorMatrix<Val>>,
    max_rows: usize,
    retention: Retention,
  ) -> Result<BatchProof, String> {
    self.prove_stage_one(
      entry,
      args,
      output,
      StageOne::host(traces),
      max_rows,
      retention,
    )
  }

  /// Stage one for [`Self::prove_stage_one`]: like
  /// [`Self::generate_stage_1`], except that with `AIUR_GPU_TRACE=generated`
  /// the function circuits the GPU can fill are left to the device, which
  /// receives the record tables they read. The record can then be dropped.
  #[cfg(test)]
  pub fn prepare_stage_1(
    &self,
    record: &Execution<B>,
    entry: &str,
    args: &[B::Element],
  ) -> Result<StageOne, String> {
    self.require_committed()?;
    #[cfg(feature = "cuda")]
    if let Some(plans) = self.device_plans_for(record) {
      self.plan.validate_record(record)?;
      let device = gpu::DeviceRecord::upload(self, plans, record, self.device)?;
      let heights: Vec<_> =
        (0..self.system.circuits.len()).map(|ci| device.height(ci)).collect();
      let traces = self
        .generate_with_validated::<false>(
          record,
          Some((entry, args)),
          &heights,
          device.ranges(),
          None,
        )?
        .traces;
      return Ok(StageOne { traces, device: Some(Arc::new(device)) });
    }
    Ok(StageOne::host(self.generate_stage_1(record, entry, args)?))
  }

  #[cfg(test)]
  pub fn prove_stage_one(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    stage: StageOne,
    max_rows: usize,
    retention: Retention,
  ) -> Result<BatchProof, String> {
    self.require_committed()?;
    if !self.segmented_memory {
      return Err("batch proving requires Backend::for_batch".into());
    }
    if max_rows == 0 || !max_rows.is_power_of_two() {
      return Err("shard rows must be a positive power of two".into());
    }
    let claim = self.claim(entry, args, output)?;
    let device_heights = stage.device_heights();
    let (active, degrees) =
      self.trace_shape_with(&stage.traces, &device_heights)?;
    self.check_shape(&active, &degrees)?;
    let shards = (0..stage.traces.len())
      .filter(|&ci| self.system.circuits[ci].preprocessed_height == 0)
      .map(|ci| stage.height(ci, &device_heights).div_ceil(max_rows))
      .max()
      .unwrap_or(1)
      .max(1);
    let heights: Vec<_> = (0..stage.traces.len())
      .map(|ci| stage.height(ci, &device_heights))
      .collect();
    if !self.plan_within_budget(&heights, max_rows, shards) {
      return Err(
        "too many trace shards or rows for the key's row budget".into(),
      );
    }
    #[cfg(feature = "cuda")]
    let StageOne { traces, device } = stage;
    #[cfg(not(feature = "cuda"))]
    let StageOne { traces } = stage;
    let memory_start = self.members.len() + self.tables.len();
    let mut messages = Vec::new();
    for (i, trace) in traces[memory_start..].iter().enumerate() {
      let total = self.rom.active_entries(i, trace);
      if total != 0 {
        let width = Val::from_usize(self.rom.widths[i]);
        messages.push(BatchMessage::pull(vec![
          Val::from_u64(MEMSEG),
          width,
          Val::ZERO,
        ]));
        messages.push(BatchMessage::push(vec![
          Val::from_u64(MEMSEG),
          width,
          Val::from_usize(total),
        ]));
      }
    }
    let mut claims = vec![vec![]; shards];
    claims[0].push(claim);
    // Build lookup buffers from the sliced rows. LookupPlan::compile rejects
    // nonlocal lookup expressions; boundary selectors belong to constraints.
    let retention = if self.requires_regeneration(shards) {
      Retention::Regenerate
    } else {
      retention
    };
    // Shards are supplied in order, once per round: twice when regenerated
    // without pinning, three times when regenerated with stage-1 pinning
    // (commit, pin evaluation, prove). The source matrices remain resident
    // until their last supply.
    let supplies = if matches!(retention, Retention::Retain) {
      1
    } else if self.system.config.stage_1_pinning() {
      3
    } else {
      2
    };
    let mut supplied = vec![0u8; shards];
    let fixed_cells: Vec<_> = traces.iter().map(|t| t.values.len()).collect();
    let mut traces = traces;
    let proof = self
      .system
      .prove_batch_with(&self.key, &claims, messages, retention, |shard| {
        #[cfg(feature = "trace-profile")]
        let profile = super::profile::Span::new("shard_copy", 0);
        supplied[shard] += 1;
        let last = supplied[shard] == supplies;
        let sliced =
          self.take_stage_1(&mut traces, &fixed_cells, shard, max_rows, last);
        #[cfg(feature = "trace-profile")]
        drop(profile);
        #[cfg(feature = "cuda")]
        if let Some(device) = &device {
          return self.device_witness(sliced, device, shard, max_rows);
        }
        // Round one of a regenerated batch only hashes the stage-1 commitment
        // header and immediately drops `Stage1`, so skip lookup materialization.
        if !last {
          return PreparedWitness::from(
            self.header_only_witness_from_main(sliced),
          );
        }
        PreparedWitness::from(self.witness_from_main(sliced))
      })
      .map_err(|e| format!("batch proving failed: {e:?}"))?;
    self.verify_batch(entry, args, output, &proof)?;
    Ok(proof)
  }

  /// A shard's witness with the device circuits as generated traces over
  /// their rows of this shard and every lookup derived on the device.
  #[cfg(feature = "cuda")]
  #[cfg(test)]
  fn device_witness(
    &self,
    sliced: Vec<RowMajorMatrix<Val>>,
    device: &Arc<gpu::DeviceRecord>,
    shard: usize,
    max_rows: usize,
  ) -> PreparedWitness<Val> {
    let begin = shard * max_rows;
    let traces: Vec<_> = sliced
      .into_iter()
      .enumerate()
      .map(|(ci, matrix)| match device.height(ci) {
        Some(height) if begin < height => {
          let rows = max_rows.min(height - begin);
          TraceSource::Generated(Arc::new(gpu::DeviceTrace::new(
            Arc::clone(device),
            ci,
            begin,
            rows,
            rows,
            None,
          )))
        },
        _ => TraceSource::Host(matrix),
      })
      .collect();
    let lookups = traces
      .iter()
      .zip(&self.system.circuits)
      .map(|(trace, circuit)| {
        let widths: Vec<_> =
          circuit.graph.lookups.iter().map(|l| l.args.len()).collect();
        multi_stark::lookup::LookupValues::shape_only(trace.height(), &widths)
      })
      .collect();
    PreparedWitness { traces, lookups }
  }

  pub fn verify_batch(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    proof: &BatchProof,
  ) -> Result<(), String> {
    self.require_committed()?;
    if !self.segmented_memory {
      return Err("batch verification requires Backend::for_batch".into());
    }
    verify_with_admission_and_htensor_cap(
      &self.system,
      Some(self.admission()),
      self.parameters.log_blowup,
      &[self.claim(entry, args, output)?],
      proof,
      false,
      stark_key::security::DEFAULT_HTENSOR_CAP,
    )
  }

  /// Verify a batch proof while enforcing that every active circuit's trace
  /// `log_degree` in every shard header and shard proof is `<= max_log_degree`.
  pub fn verify_batch_with_log_degree_cap(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    proof: &BatchProof,
    max_log_degree: usize,
  ) -> Result<(), String> {
    check_batch_max_log_degree(proof, max_log_degree)?;
    self.verify_batch(entry, args, output, proof)
  }

  /// Opt-in 64.0-bit post-quantum QROM batch verifier enforcing active trace
  /// `log_degree <= QROM64_INNER_MAX_LOG_DEGREE` (`23`) across all shards.
  pub fn verify_batch_qrom64(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    proof: &BatchProof,
  ) -> Result<(), String> {
    self.verify_batch_with_log_degree_cap(
      entry,
      args,
      output,
      proof,
      QROM64_INNER_MAX_LOG_DEGREE,
    )
  }

  /// Verify a single-shard normalized root proof (`prove_normalized`).
  pub fn verify_normalized(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    proof: &BatchProof,
  ) -> Result<(), String> {
    self.require_committed()?;
    if !self.segmented_memory {
      return Err("batch verification requires Backend::for_batch".into());
    }
    verify_with_admission_and_htensor_cap(
      &self.system,
      Some(self.admission()),
      self.parameters.log_blowup,
      &[self.claim(entry, args, output)?],
      proof,
      true,
      stark_key::security::DEFAULT_HTENSOR_CAP,
    )
  }

  /// Unpadded row count for every circuit in `self.system.circuits` order:
  /// function circuits (`0 .. self.members.len()`), fixed tables
  /// (`self.members.len() .. self.members.len() + self.tables.len()`), and
  /// ROM circuits (`self.members.len() + self.tables.len() ..`).
  pub fn execution_rows(&self, record: &Execution<B>) -> Vec<usize> {
    let mut rows = Vec::with_capacity(self.system.circuits.len());
    for (ci, members) in self.members.iter().enumerate() {
      let logical: usize =
        members.iter().map(|&f| record.queries.tables[f].len()).sum();
      rows.push(logical.div_ceil(self.circuit_lanes[ci]));
    }
    for ci in self.members.len()..self.members.len() + self.tables.len() {
      rows.push(self.system.circuits[ci].preprocessed_height);
    }
    for &width in &self.rom.widths {
      rows.push(
        self
          .rom
          .row_count_for_entries(width, record.memory.width_cells(width).len()),
      );
    }
    rows
  }

  /// Target power-of-two log heights for a fixed-shape root proof.
  pub fn normalized_log_heights(
    &self,
    rows: &[usize],
    headroom: u8,
  ) -> Result<Vec<u8>, String> {
    if rows.len() != self.system.circuits.len() {
      return Err(format!(
        "expected {} circuit row counts, got {}",
        self.system.circuits.len(),
        rows.len()
      ));
    }
    rows
      .iter()
      .zip(&self.system.circuits)
      .enumerate()
      .map(|(index, (&count, circuit))| {
        if circuit.preprocessed_height != 0 {
          if count != circuit.preprocessed_height {
            return Err(format!(
              "fixed circuit {index} has {count} rows, expected {}",
              circuit.preprocessed_height
            ));
          }
          return u8::try_from(circuit.preprocessed_height.ilog2())
            .map_err(|e| format!("fixed circuit {index} log height: {e}"));
        }
        let min_rows = if self.fri_parameters.log_final_poly_len > 0 {
          1usize << (self.fri_parameters.log_final_poly_len + 1)
        } else {
          2
        };
        let base = count
          .max(min_rows)
          .checked_next_power_of_two()
          .ok_or_else(|| {
            format!("circuit {index} row count {count} overflows power of two")
          })?
          .ilog2();
        let log = base
          .checked_add(u32::from(headroom))
          .and_then(|log| u8::try_from(log).ok())
          .filter(|&log| log <= 26)
          .ok_or_else(|| {
            format!(
              "circuit {index} normalized log height exceeds the 2^26 trace height limit (rows={count}, headroom={headroom})"
            )
          })?;
        Ok(log)
      })
      .collect()
  }

  /// `(payload_width, circuit_index)` for every ROM circuit in ascending width
  /// order.
  pub fn memory_circuits(&self) -> Vec<(usize, usize)> {
    let base = self.members.len() + self.tables.len();
    self
      .rom
      .widths
      .iter()
      .enumerate()
      .map(|(i, &width)| (width, base + i))
      .collect()
  }

  /// Prove a single-shard root execution padded to `log_heights`, emitting
  /// `[0, unpadded)` `MEMSEG` boundary messages for every ROM circuit (including
  /// empty `0..0` intervals) to match the fixed-shape outer verifier.
  pub fn prove_normalized(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    record: Execution<B>,
    log_heights: &[u8],
  ) -> Result<(Vec<Val>, BatchProof), String> {
    self.require_committed()?;
    if !self.segmented_memory {
      return Err("normalized proving requires Backend::for_batch".into());
    }
    if log_heights.len() != self.system.circuits.len() {
      return Err(format!(
        "expected {} normalized circuit log heights, got {}",
        self.system.circuits.len(),
        log_heights.len()
      ));
    }
    for (index, (&log, circuit)) in
      log_heights.iter().zip(&self.system.circuits).enumerate()
    {
      if !(1..=26).contains(&log) {
        return Err(format!(
          "circuit {index} normalized log height {log} must be in 1..=26"
        ));
      }
      if circuit.preprocessed_height != 0
        && circuit.preprocessed_height != (1usize << log)
      {
        return Err(format!(
          "fixed circuit {index} requires height {}, got 2^{log}",
          circuit.preprocessed_height
        ));
      }
    }
    let unpadded_rows = self.execution_rows(&record);
    let rom_entries: Vec<usize> = self
      .rom
      .widths
      .iter()
      .map(|&width| record.memory.width_cells(width).len())
      .collect();
    for (index, (&rows, &log)) in
      unpadded_rows.iter().zip(log_heights).enumerate()
    {
      let capacity = 1usize << log;
      if rows > capacity {
        return Err(format!(
          "circuit {index} has {rows} unpadded rows, exceeding normalized height 2^{log} ({capacity})"
        ));
      }
    }
    let active = vec![true; log_heights.len()];
    self.check_shape(&active, log_heights)?;
    let claim = self.claim(entry, args, output)?;
    let target_heights: Vec<usize> =
      log_heights.iter().map(|&log| 1usize << log).collect();
    let traces = self.generate_stage_1_with_heights(
      &record,
      entry,
      args,
      &target_heights,
    )?;
    drop(record);
    let mut messages = Vec::with_capacity(self.rom.widths.len() * 2);
    for (i, &width) in self.rom.widths.iter().enumerate() {
      let entries = rom_entries[i];
      messages.push(BatchMessage::pull(memseg_args(width, Val::ZERO).to_vec()));
      messages.push(BatchMessage::push(
        memseg_args(width, Val::from_usize(entries)).to_vec(),
      ));
    }
    let claim_slices = [claim.as_slice()];
    // Evaluate `z0` pins directly from the 1x host preprocessed and main
    // traces (and drop 1x main traces before round 2) instead of calling
    // `batch_pins(..., &retained, ...)`, which invokes
    // `get_evaluations_on_domain` on 4x/16x VRAM LDEs and materializes tens of
    // GiB into host RAM.
    let arc_traces: Vec<Arc<RowMajorMatrix<Val>>> =
      traces.into_iter().map(Arc::new).collect();
    let stage1 =
      self.system.prove_stage_1_streaming(arc_traces.iter().map(|t| {
        TraceSource::<Val>::Generated(Arc::new(ArcMatrixGenerator(Arc::clone(
          t,
        ))))
      }));
    let preamble = multi_stark::batch::BatchPreamble {
      headers: vec![stage1.header(&claim_slices)],
      messages,
    };
    let pinning = self.system.pinning_transcript(&preamble);
    let point = pinning.point();
    let fixed = pinned_eval::fixed_values_from_system(
      &self.system,
      &self.key,
      &stage1.active,
      point,
    );
    let pin_traces = arc_traces
      .into_iter()
      .map(|arc| match Arc::try_unwrap(arc) {
        Ok(matrix) => TraceSource::<Val>::Host(matrix),
        Err(arc) => {
          TraceSource::<Val>::Generated(Arc::new(ArcMatrixGenerator(arc)))
        },
      })
      .collect();
    let shard_pins = self.system.witness_pins(
      PreparedWitness { traces: pin_traces, lookups: Vec::new() },
      &fixed,
      point,
    );
    let pins = BatchPins::new(vec![shard_pins]);
    let transcript = pinning.absorb(pins.values());
    let shard_proof = self
      .system
      .prove_batch_shard(
        &self.key,
        stage1,
        &claim_slices,
        &transcript,
        &pins,
        0,
      )
      .map_err(|e| format!("prove_normalized shard failed: {e}"))?;
    let proof = BatchProof {
      preamble,
      proofs: vec![shard_proof],
      pinned: pins.into_values(),
    };
    self.verify_normalized(entry, args, output, &proof)?;
    Ok((claim, proof))
  }
}

/// Streaming `TraceGenerator` backed by a shared 1x host trace matrix.
///
/// Serves row tiles to both host and GPU streaming commits so the caller
/// retains the 1x host matrix for `witness_pins` without cloning it.
struct ArcMatrixGenerator(Arc<RowMajorMatrix<Val>>);

impl TraceGenerator<Val> for ArcMatrixGenerator {
  fn height(&self) -> usize {
    self.0.height()
  }

  fn width(&self) -> usize {
    self.0.width()
  }

  fn write_rows(&self, first: usize, output: &mut [Val]) {
    let width = self.0.width();
    let height = self.0.height();
    if width == 0 || output.is_empty() {
      return;
    }
    assert_eq!(output.len() % width, 0, "partial generated row");
    assert!(height > 0, "write_rows on empty matrix");
    let rows = output.len() / width;
    let mut done = 0usize;
    while done < rows {
      let src_row = (first + done) % height;
      let take = (rows - done).min(height - src_row);
      let src_start = src_row * width;
      let dst_start = done * width;
      let cells = take * width;
      output[dst_start..dst_start + cells]
        .copy_from_slice(&self.0.values[src_start..src_start + cells]);
      done += take;
    }
  }

  #[cfg(feature = "cuda")]
  fn write_device_rows(
    &self,
    output: multi_stark::cuda::DeviceTraceView<'_>,
  ) -> Result<(), String> {
    let width = self.0.width();
    let height = self.0.height();
    if output.width() != width {
      return Err(format!(
        "ArcMatrixGenerator width mismatch: tile {} != matrix {}",
        output.width(),
        width
      ));
    }
    let rows = output.rows();
    if width == 0 || rows == 0 {
      return Ok(());
    }
    if height == 0 {
      return Err(
        "ArcMatrixGenerator write_device_rows on empty matrix".into(),
      );
    }
    let first = output.first_row();
    let mut done = 0usize;
    while done < rows {
      let src_row = (first + done) % height;
      let take = (rows - done).min(height - src_row);
      let src_start = src_row * width;
      let dst_start = done * width;
      let cells = take * width;
      output.copy_from_host_slice(
        dst_start,
        &self.0.values[src_start..src_start + cells],
      )?;
      done += take;
    }
    Ok(())
  }
}

/// Exact barycentric evaluation over 1x host matrices for stage-1 pinning
/// without reading blown-up LDEs from `ProverData`.
mod pinned_eval {
  use multi_stark::{
    config::ProofConfig,
    p3_matrix::{Matrix, dense::RowMajorMatrix},
    system::{ProverKey, System},
    traits::{
      Algebra, EvaluationDomain, Field, Pcs, TwoAdicField, batch_inverse,
    },
    types::{ExtVal3, GoldilocksBlake3V6Config, Val},
  };
  #[cfg(feature = "parallel")]
  use rayon::prelude::*;
  use std::{collections::HashMap, sync::Arc};

  const WEIGHT_BLOCK_ROWS: usize = 1 << 10;

  fn row_weights(
    generator: Val,
    shift: Val,
    z: ExtVal3,
    first: usize,
    len: usize,
  ) -> Vec<ExtVal3> {
    let start = shift * generator.exp_u64(first as u64);
    let points: Vec<Val> =
      generator.powers().take(len).map(|power| start * power).collect();
    let differences: Vec<ExtVal3> =
      points.iter().map(|&x| z - ExtVal3::from(x)).collect();
    batch_inverse(&differences)
      .into_iter()
      .zip(points)
      .map(|(inverse, x)| inverse * x)
      .collect()
  }

  /// Evaluate every column of `evals` (over `shift * <g>` in natural order)
  /// at `z` via exact barycentric interpolation.
  pub(super) fn evaluate_columns(
    evals: &RowMajorMatrix<Val>,
    shift: Val,
    z: ExtVal3,
  ) -> Vec<ExtVal3> {
    let height = evals.height();
    let width = evals.width();
    let zero = <ExtVal3 as Algebra<ExtVal3>>::ZERO;
    if height == 0 {
      return vec![zero; width];
    }
    assert!(height.is_power_of_two(), "trace height must be a power of two");
    let log_n = height.trailing_zeros() as usize;
    let generator = Val::two_adic_generator(log_n);
    let block_rows = WEIGHT_BLOCK_ROWS.clamp(1, height);
    let eval_block = |acc: &mut [ExtVal3], block: usize| {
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
    };
    let blocks = height.div_ceil(block_rows);
    #[cfg(feature = "parallel")]
    let sums = (0..blocks)
      .into_par_iter()
      .fold(
        || vec![zero; width],
        |mut acc, block| {
          eval_block(&mut acc, block);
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
    #[cfg(not(feature = "parallel"))]
    let sums = {
      let mut acc = vec![zero; width];
      for block in 0..blocks {
        eval_block(&mut acc, block);
      }
      acc
    };
    let shift_pow_n = shift.exp_power_of_2(log_n);
    let factor = (z.exp_power_of_2(log_n) - ExtVal3::from(shift_pow_n))
      * ExtVal3::from((Val::from_usize(height) * shift_pow_n).inverse());
    sums.into_iter().map(|sum| sum * factor).collect()
  }

  /// Evaluate fixed-column values at `point` for active preprocessed circuits,
  /// reading from the 1x host `circuit.preprocessed` matrix whenever retained
  /// instead of touching `ProverData` via `get_evaluations_on_domain`.
  pub(super) fn fixed_values_from_system(
    system: &System<GoldilocksBlake3V6Config>,
    key: &ProverKey<GoldilocksBlake3V6Config>,
    active: &[bool],
    point: ExtVal3,
  ) -> Vec<Option<Vec<ExtVal3>>> {
    let pcs = system.config.pcs();
    let mut cached_by_ptr: HashMap<usize, Vec<ExtVal3>> = HashMap::new();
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
            let zero = <ExtVal3 as Algebra<ExtVal3>>::ZERO;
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

#[cfg(test)]
mod tests {
  use super::*;

  /// A feed starts its producer even when every thread of the caller's
  /// pool is a caller waiting for its own producer.
  #[cfg(feature = "parallel")]
  #[test]
  fn feeds_start_when_every_pool_thread_waits() {
    let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
    let (done, finished) = std::sync::mpsc::channel();
    pool.spawn_broadcast(move |_| {
      let feed = ShardFeed::new(1).unwrap();
      let (sender, receiver) = std::sync::mpsc::sync_channel::<()>(0);
      let received = std::thread::scope(|scope| {
        scope.spawn(|| feed.install(move || sender.send(()).is_ok()));
        receiver.recv().is_ok()
      });
      done.send(received).unwrap();
    });
    for _ in 0..2 {
      let received = finished
        .recv_timeout(std::time::Duration::from_secs(10))
        .expect("a caller deadlocked waiting for its producer");
      assert!(received);
    }
  }

  #[cfg(feature = "parallel")]
  #[test]
  fn feeds_run_population_on_their_own_pool() {
    let feed = ShardFeed::new(3).unwrap();
    assert_eq!(feed.install(rayon::current_num_threads), 3);
  }

  #[test]
  fn copy_rows_matches_a_serial_copy() {
    for len in [0_u64, 1, 4 << 16, (4 << 16) + 1, (9 << 16) + 12345] {
      let values: Vec<Val> = (0..len).map(Val::from_u64).collect();
      assert_eq!(copy_rows(&values), values);
    }
  }

  #[test]
  fn check_batch_max_log_degree_qrom64_boundaries() {
    use multi_stark::{
      batch::{BatchPreamble, ShardInput},
      expr::Expr,
      lookup::Lookup,
      p3_adapter::fri_batching::FriBatching,
      p3_field::PrimeCharacteristicRing,
      p3_matrix::dense::RowMajorMatrix,
      system::{CircuitInputs, System, SystemWitness},
      types::{CommitmentParameters, FriParameters},
    };

    assert_eq!(QROM64_INNER_MAX_LOG_DEGREE, 23);

    let cp = CommitmentParameters { log_blowup: 2, cap_height: 0 };
    let fp = FriParameters {
      num_queries: 8,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 1,
      log_final_poly_len: 0,
    };
    let x = Expr::main(0);
    let y = Expr::main(1);
    let circuit = CircuitInputs {
      main_width: 3,
      constraints: vec![x.clone() * x.clone() - y.clone()],
      lookups: vec![Lookup::pull(
        Expr::main(2),
        vec![Expr::constant(Val::ONE), Expr::constant(Val::ZERO), x, y],
      )],
      ..Default::default()
    };
    let (sys, pk) = System::new_without_preprocessed(
      GoldilocksBlake3V6Config::with_device(cp, fp, FriBatching::Tensor, None)
        .with_stage_1_pinning(true),
      [circuit],
    );
    let mut rows = Val::zero_vec(3 * 8);
    rows[0] = Val::from_u64(5);
    rows[1] = Val::from_u64(25);
    rows[2] = Val::ONE;
    let claim = vec![Val::ONE, Val::ZERO, Val::from_u64(5), Val::from_u64(25)];
    let witness =
      SystemWitness::from_stage_1(vec![RowMajorMatrix::new(rows, 3)], &sys);
    let base = sys.prove_batch(
      &pk,
      vec![ShardInput { claims: vec![claim], witness }],
      vec![],
    );

    // Real small proof passes QROM64 cap.
    assert_eq!(
      check_batch_max_log_degree(&base, QROM64_INNER_MAX_LOG_DEGREE).unwrap(),
      3
    );

    // Exact boundary: ld = 23 passes the QROM64 inner cap.
    let mut ok_23 = base.clone();
    ok_23.preamble.headers[0].log_degrees = vec![16, 23];
    ok_23.proofs[0].log_degrees = vec![16, 23];
    assert_eq!(
      check_batch_max_log_degree(&ok_23, QROM64_INNER_MAX_LOG_DEGREE).unwrap(),
      23
    );

    // ld = 24 in shard header is rejected fail-closed.
    let mut bad_hdr_24 = ok_23.clone();
    bad_hdr_24.preamble.headers[0].log_degrees = vec![16, 24];
    let err =
      check_batch_max_log_degree(&bad_hdr_24, QROM64_INNER_MAX_LOG_DEGREE)
        .unwrap_err();
    assert!(
      err.contains(
        "header active circuit #1 log_degree 24 exceeds max_log_degree cap 23"
      ),
      "unexpected header error: {err}"
    );

    // ld = 24 in shard proof (even if header says 23) is rejected fail-closed.
    let mut bad_proof_24 = ok_23.clone();
    bad_proof_24.proofs[0].log_degrees = vec![16, 24];
    let err =
      check_batch_max_log_degree(&bad_proof_24, QROM64_INNER_MAX_LOG_DEGREE)
        .unwrap_err();
    assert!(
      err.contains(
        "proof active circuit #1 log_degree 24 exceeds max_log_degree cap 23"
      ),
      "unexpected proof error: {err}"
    );

    // Empty headers / empty log_degrees / mismatched counts fail closed.
    let empty_batch = BatchProof {
      preamble: BatchPreamble { headers: vec![], messages: vec![] },
      proofs: vec![],
      pinned: vec![],
    };
    assert!(
      check_batch_max_log_degree(&empty_batch, QROM64_INNER_MAX_LOG_DEGREE)
        .is_err()
    );
    let mut empty_lds = base;
    empty_lds.preamble.headers[0].log_degrees.clear();
    assert!(
      check_batch_max_log_degree(&empty_lds, QROM64_INNER_MAX_LOG_DEGREE)
        .is_err()
    );
  }

  #[test]
  fn unsegmented_rom_pinned_key_rejects_multi_shard_and_rom_equivocation() {
    use multi_stark::{
      batch::{BatchMessage, ShardInput},
      p3_field::PrimeCharacteristicRing,
      p3_matrix::dense::RowMajorMatrix,
      system::SystemWitness,
    };

    let (program, artifact) = crate::trace::stark::tests::fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    // Export a standalone pinned Protocol v6 key (segmented_memory = false,
    // stage_1_pinning = true) at full production Parameters::DEFAULT.
    let backend =
      Backend::new_pinned_on_device(&plan, Parameters::DEFAULT, None)
        .expect("pinned standalone backend");
    let vk_bytes =
      backend.pinned_verifying_key_bytes().expect("export pinned v6 vk");
    let vk = VerifyingKey::from_bytes(&vk_bytes).expect("decode pinned v6 vk");
    assert!(
      has_unsegmented_rom(&vk.system().circuits),
      "fixture pinned key must contain an unsegmented <ROM:1> circuit"
    );

    let rom_ci = vk
      .system()
      .circuits
      .iter()
      .position(|c| {
        circuit_rom_width(c).is_some() && circuit_memseg_width(c).is_none()
      })
      .expect("unsegmented <ROM:1> circuit");

    // 1. Honest single-shard proof passes `VerifyingKey::verify`.
    let rec3 = program.execute("root", vec![3]).expect("execute root(3)");
    assert_eq!(rec3.output, vec![9]);
    let honest_claim = backend.claim("root", &[3], &[9]).expect("honest claim");
    let honest_witness =
      backend.generate(&rec3, "root", &[3]).expect("honest witness");
    let honest_proof = backend
      .prove_one_shard_pinned_streaming(
        "root",
        &[3],
        &[9],
        honest_witness.traces.clone(),
      )
      .expect("1-shard pinned prove");
    vk.verify(std::slice::from_ref(&honest_claim), &honest_proof)
      .expect("honest 1-shard proof must pass VerifyingKey::verify");

    // 2. Single-shard preamble with non-empty `messages` on unsegmented ROM is
    // rejected by the existing MEMSEG closure check (`rom_widths` is empty).
    let mut non_empty_msgs = honest_proof.preamble.clone();
    non_empty_msgs.messages = vec![
      BatchMessage::pull(memseg_args(1, Val::ZERO).to_vec()),
      BatchMessage::push(memseg_args(1, Val::ONE).to_vec()),
    ];
    let err = vk
      .validate_preamble(&honest_claim, &non_empty_msgs)
      .expect_err("non-empty messages on unsegmented ROM must be rejected");
    assert!(
      err.contains("too many memory boundary messages"),
      "unexpected err: {err}"
    );

    // 3. Adversarial 2-shard ROM-equivocation forgery claiming false
    // `root(3) = 999` (both shards run `<ROM:1>` from `base_addr = 0` with
    // conflicting payloads `9` and `999`).
    let forged_claim =
      backend.claim("root", &[3], &[999]).expect("forged claim");
    let mut shard0_traces = honest_witness.traces.clone();
    // Mutate `root` row 0 `r3` (col 3) from 9 -> 999 so `root` pulls
    // `[CALL, root, 3, 999]` and pushes `[ROM, 1, 0, 9]` and `[ROM, 1, 0, 999]`.
    assert_eq!(shard0_traces[0].values[3], Val::from_u64(9));
    shard0_traces[0].values[3] = Val::from_u64(999);
    // Mutate `<ROM:1>` lane 0 `count_0` (col 1) from 2 -> 1 (payload 9 stays).
    assert_eq!(shard0_traces[rom_ci].values[0], Val::ZERO);
    assert_eq!(shard0_traces[rom_ci].values[1], Val::from_u64(2));
    assert_eq!(shard0_traces[rom_ci].values[2], Val::ONE);
    assert_eq!(shard0_traces[rom_ci].values[3], Val::from_u64(9));
    shard0_traces[rom_ci].values[1] = Val::ONE;
    let shard0_witness =
      SystemWitness::from_stage_1(shard0_traces, &backend.system);

    // Shard 1: `root`/`leaf` inactive, fixed table `square` active with all
    // counts = 0, `<ROM:1>` row 0 at `base_addr = 0` pulling `[ROM, 1, 0, 999]`.
    let mut shard1_traces = Vec::with_capacity(backend.system.circuits.len());
    for (ci, circuit) in backend.system.circuits.iter().enumerate() {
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
      SystemWitness::from_stage_1(shard1_traces, &backend.system);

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
    // Raw multi-stark accepts this forged 2-shard proof (all AIR, FRI, Stage-1
    // pinning, and global LogUp checks pass!).
    vk.system()
      .verify_batch(&forged_proof)
      .expect("raw multi-stark accepts 2-shard ROM-equivocation forgery");

    // `VerifyingKey::verify` and `validate_preamble` MUST reject it fail-closed.
    let err = vk
      .verify(std::slice::from_ref(&forged_claim), &forged_proof)
      .expect_err("2-shard ROM-equivocation forgery must be rejected");
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "unexpected err: {err}"
    );
    let err = vk
      .validate_preamble(&forged_claim, &forged_proof.preamble)
      .expect_err("2-shard preamble on unsegmented ROM must be rejected");
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "unexpected err: {err}"
    );

    // 4. Even a 2-shard batch of two honest single-shard executions (`root(3)=9`
    // and `root(2)=4`) must be rejected on an unsegmented-ROM key.
    let rec2 = program.execute("root", vec![2]).expect("execute root(2)");
    let c2 = backend.claim("root", &[2], &[4]).expect("claim root(2)=4");
    let w2 = backend.generate(&rec2, "root", &[2]).expect("witness root(2)");
    let two_honest_proof = backend.system.prove_batch(
      &backend.key,
      vec![
        ShardInput {
          claims: vec![honest_claim.clone()],
          witness: honest_witness,
        },
        ShardInput { claims: vec![c2.clone()], witness: w2 },
      ],
      vec![],
    );
    let err = vk
      .verify(&[honest_claim, c2], &two_honest_proof)
      .expect_err("2-shard batch on unsegmented ROM must be rejected");
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "unexpected err: {err}"
    );
  }

  /// Regression test for Alpha-8 (`WideStage.romCircuit` / `VectorRom` bypass):
  /// a preprocessed (`preprocessed_height > 0`) unsegmented `<ROM:1>` circuit
  /// whose pull multiplicity is `Node::Sub(Const(0), Var(0))` (`0 - mult`, no
  /// `MEMSEG = 16`) is accepted on 1-shard proofs and rejected fail-closed on
  /// 2-shard batches (including a live ROM-equivocation proof at `addr = 0`).
  #[test]
  fn wide_stage_preprocessed_sub_zero_unsegmented_rom_rejects_multi_shard() {
    use multi_stark::{
      batch::ShardInput,
      expr::Expr,
      graph::Node,
      lookup::Lookup,
      p3_adapter::fri_batching::FriBatching,
      p3_field::PrimeCharacteristicRing,
      p3_matrix::dense::RowMajorMatrix,
      system::{CircuitInputs, System, SystemWitness},
      types::{CommitmentParameters, FriParameters},
    };

    let cp = CommitmentParameters { log_blowup: 2, cap_height: 0 };
    let fp = FriParameters {
      num_queries: 8,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 1,
      log_final_poly_len: 0,
    };

    // Circuit 0: minimal caller chip pushing `[ROM, 1, 0, val_a]` and
    // `[ROM, 1, 0, val_b]` with multiplicity `active` (col 2), pulling
    // `[CALL, 0, val_a, val_b]` with multiplicity `active`.
    let caller = CircuitInputs {
      main_width: 3,
      constraints: vec![],
      lookups: vec![
        Lookup::pull(
          Expr::main(2),
          vec![
            Expr::constant(Val::from_u64(CALL)),
            Expr::constant(Val::ZERO),
            Expr::main(0),
            Expr::main(1),
          ],
        ),
        Lookup::push(
          Expr::main(2),
          vec![
            Expr::constant(Val::from_u64(ROM)),
            Expr::constant(Val::ONE),
            Expr::constant(Val::ZERO),
            Expr::main(0),
          ],
        ),
        Lookup::push(
          Expr::main(2),
          vec![
            Expr::constant(Val::from_u64(ROM)),
            Expr::constant(Val::ONE),
            Expr::constant(Val::ZERO),
            Expr::main(1),
          ],
        ),
      ],
      ..Default::default()
    };

    // Circuit 1: `WideStage.romCircuit 1` shape — `preprocessed_height = 4`
    // holding `addr = 0..3`, zero constraints, zero `MEMSEG = 16`, and pull
    // multiplicity `0 - main(0)` (`Node::Sub(Const(0), Var(0))`).
    let prep = RowMajorMatrix::new(
      vec![Val::ZERO, Val::ONE, Val::from_u64(2), Val::from_u64(3)],
      1,
    );
    let wide_rom = CircuitInputs {
      main_width: 2, // [mult, payload]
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

    let (mut sys, pk) = System::new(
      GoldilocksBlake3V6Config::with_device(cp, fp, FriBatching::Tensor, None)
        .with_stage_1_pinning(true),
      vec![caller, wide_rom],
    );
    let rom_circuit = &sys.circuits[1];
    assert_eq!(rom_circuit.preprocessed_height, 4);
    // `circuit_rom_width` alone returns `None` on preprocessed WideStage ROMs;
    // our dedicated `circuit_has_unsegmented_rom_pull` catches it.
    assert_eq!(circuit_rom_width(rom_circuit), None);
    assert_eq!(circuit_memseg_width(rom_circuit), None);
    assert!(circuit_has_unsegmented_rom_pull(rom_circuit));
    assert!(has_unsegmented_rom(&sys.circuits));

    let vk_bytes = stark_key::to_bytes(&sys, cp, fp);
    let vk = VerifyingKey::from_bytes_below_floor(&vk_bytes)
      .expect("decode WideStage-style pinned v6 key");

    // 1. Honest 1-shard proof (`val_a = 9, val_b = 9` at `addr = 0`) passes.
    let honest_claim =
      vec![Val::from_u64(CALL), Val::ZERO, Val::from_u64(9), Val::from_u64(9)];
    let honest_caller = RowMajorMatrix::new(
      vec![Val::from_u64(9), Val::from_u64(9), Val::ONE],
      3,
    );
    let mut honest_rom_vals = Val::zero_vec(4 * 2);
    honest_rom_vals[0] = Val::from_u64(2); // mult = 2
    honest_rom_vals[1] = Val::from_u64(9); // payload = 9
    let honest_witness = SystemWitness::from_stage_1(
      vec![honest_caller, RowMajorMatrix::new(honest_rom_vals, 2)],
      &sys,
    );
    let one_shard_proof = sys.prove_batch(
      &pk,
      vec![ShardInput {
        claims: vec![honest_claim.clone()],
        witness: honest_witness,
      }],
      vec![],
    );
    vk.verify(std::slice::from_ref(&honest_claim), &one_shard_proof)
      .expect("1-shard proof on WideStage unsegmented ROM must pass");

    // 2. Adversarial 2-shard ROM-equivocation proof (`val_a = 9, val_b = 999`
    // both at `addr = 0`): passes raw `sys.verify_batch`, MUST be rejected by
    // `VerifyingKey::verify` and `validate_preamble`.
    let forged_claim = vec![
      Val::from_u64(CALL),
      Val::ZERO,
      Val::from_u64(9),
      Val::from_u64(999),
    ];
    let forged_caller = RowMajorMatrix::new(
      vec![Val::from_u64(9), Val::from_u64(999), Val::ONE],
      3,
    );
    let mut s0_rom = Val::zero_vec(4 * 2);
    s0_rom[0] = Val::ONE;
    s0_rom[1] = Val::from_u64(9);
    let s0_witness = SystemWitness::from_stage_1(
      vec![forged_caller, RowMajorMatrix::new(s0_rom, 2)],
      &sys,
    );
    let mut s1_rom = Val::zero_vec(4 * 2);
    s1_rom[0] = Val::ONE;
    s1_rom[1] = Val::from_u64(999);
    let s1_witness = SystemWitness::from_stage_1(
      vec![RowMajorMatrix::new(vec![], 3), RowMajorMatrix::new(s1_rom, 2)],
      &sys,
    );
    let forged_proof = sys.prove_batch(
      &pk,
      vec![
        ShardInput { claims: vec![forged_claim.clone()], witness: s0_witness },
        ShardInput { claims: vec![], witness: s1_witness },
      ],
      vec![],
    );
    sys
      .verify_batch(&forged_proof)
      .expect("raw multi-stark accepts 2-shard WideStage ROM-equivocation");

    let err = vk
      .verify(std::slice::from_ref(&forged_claim), &forged_proof)
      .expect_err("2-shard WideStage unsegmented ROM must be rejected");
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "unexpected err: {err}"
    );
    let err = vk
      .validate_preamble(&forged_claim, &forged_proof.preamble)
      .expect_err("2-shard WideStage preamble must be rejected");
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "unexpected err: {err}"
    );

    // 3. Explicit unfolded `Node::Sub(Const(0), Var(0))` graph node (as in a
    // deserialized `stark-key` where `0 - mult` was not folded to `Node::Neg`)
    // is likewise detected by `circuit_has_unsegmented_rom_pull`, accepted on
    // 1 shard, and rejected fail-closed on 2 shards.
    {
      use multi_stark::graph::NodeId;
      let g = &mut sys.circuits[1].graph;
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
      sys.circuits[1].graph.nodes
        [sys.circuits[1].graph.lookups[0].multiplicity.0 as usize],
      Node::Sub(z, _) if matches!(sys.circuits[1].graph.nodes[z.0 as usize], Node::Const(c) if c == Val::ZERO)
    ));
    assert_eq!(circuit_rom_width(&sys.circuits[1]), None);
    assert!(circuit_has_unsegmented_rom_pull(&sys.circuits[1]));
    validate_preamble(
      &sys,
      cp.log_blowup,
      &[honest_claim.as_slice()],
      &one_shard_proof.preamble,
    )
    .expect("1-shard unfolded Sub(0, mult) WideStage ROM must pass");
    let err = validate_preamble(
      &sys,
      cp.log_blowup,
      &[forged_claim.as_slice()],
      &forged_proof.preamble,
    )
    .expect_err("2-shard unfolded Sub(0, mult) WideStage ROM must fail closed");
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "unexpected err: {err}"
    );
  }

  /// Regression test for Finding 17B (`LeanTiling2V1` `Periodic.Compact.circuit`
  /// and `SingleCircuit.pack` host blind spot + read-only fixed-map table
  /// non-regression):
  /// - `Periodic.Compact.circuit`-style (`preprocessed_height = 8`, dynamic
  ///   preprocessed bus code & addr, `Var(Main, 1)` payload arg, `Sub(0,
  ///   Mul(Var(Preprocessed, 0), Var(Main, 0)))` multiplicity, zero `MEMSEG`):
  ///   flagged by `circuit_has_unsegmented_rom_pull`, ACCEPTED on 1 shard,
  ///   REJECTED on 2 shards.
  /// - `SingleCircuit.pack`-style (`preprocessed_height = 8`, `args` containing
  ///   compound `Add(Const(1), Var(Main, 2))`): flagged by
  ///   `circuit_has_unsegmented_rom_pull`, ACCEPTED on 1 shard, REJECTED on 2
  ///   shards.
  /// - Read-only fixed map table (`preprocessed_height = 256`,
  ///   `mult = Neg(Var(Main, 0))`, `args = [Const(3), Var(Preprocessed, 0),
  ///   Var(Preprocessed, 1)]`): NOT flagged (`false`) and ACCEPTED on 2 shards.
  #[test]
  fn periodic_compact_and_single_circuit_flagged_while_fixed_map_allows_multi_shard()
   {
    use multi_stark::{
      batch::ShardInput,
      expr::Expr,
      graph::Node,
      lookup::Lookup,
      p3_adapter::fri_batching::FriBatching,
      p3_field::PrimeCharacteristicRing,
      p3_matrix::dense::RowMajorMatrix,
      system::{CircuitInputs, System, SystemWitness},
      types::{CommitmentParameters, FriParameters},
    };

    let cp = CommitmentParameters { log_blowup: 2, cap_height: 0 };
    let fp = FriParameters {
      num_queries: 8,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 1,
      log_final_poly_len: 0,
    };

    // 1. `Periodic.Compact.circuit`-style circuit:
    //    preprocessed columns = [selL, selW, bus_code, addr] (height = 8),
    //    args = [Var(Preprocessed, 2), Var(Preprocessed, 3), Var(Main, 1)],
    //    mult = Sub(Const(0), Mul(Var(Preprocessed, 0), Var(Main, 0))),
    //    zero MEMSEG.
    let mut compact_prep = Val::zero_vec(8 * 4);
    for row in 0..8usize {
      compact_prep[row * 4] = Val::ONE; // selL
      compact_prep[row * 4 + 1] = Val::ZERO; // selW
      compact_prep[row * 4 + 2] = Val::from_u64(ROM); // dynamic bus_code
      compact_prep[row * 4 + 3] = Val::from_usize(row); // fixed addr
    }
    let compact_circuit = CircuitInputs {
      main_width: 2, // [count, val_0]
      preprocessed: Some(RowMajorMatrix::new(compact_prep, 4)),
      constraints: vec![],
      lookups: vec![Lookup::push(
        Expr::constant(Val::ZERO) - Expr::preprocessed(0) * Expr::main(0),
        vec![Expr::preprocessed(2), Expr::preprocessed(3), Expr::main(1)],
      )],
      ..Default::default()
    };
    let (compact_sys, compact_pk) = System::new(
      GoldilocksBlake3V6Config::with_device(cp, fp, FriBatching::Tensor, None)
        .with_stage_1_pinning(true),
      vec![compact_circuit],
    );
    assert_eq!(compact_sys.circuits[0].preprocessed_height, 8);
    assert_eq!(circuit_memseg_width(&compact_sys.circuits[0]), None);
    assert_eq!(circuit_rom_width(&compact_sys.circuits[0]), None);
    assert!(circuit_has_unsegmented_rom_pull(&compact_sys.circuits[0]));
    assert!(has_unsegmented_rom(&compact_sys.circuits));
    // Verify `node_references_main` distinguishes preprocessed vs main args.
    let compact_nodes = &compact_sys.circuits[0].graph.nodes;
    let compact_args = &compact_sys.circuits[0].graph.lookups[0].args;
    assert!(!node_references_main(compact_nodes, compact_args[0].0 as usize));
    assert!(!node_references_main(compact_nodes, compact_args[1].0 as usize));
    assert!(node_references_main(compact_nodes, compact_args[2].0 as usize));

    let compact_vk = VerifyingKey::from_bytes_below_floor(
      &stark_key::to_bytes(&compact_sys, cp, fp),
    )
    .expect("decode Periodic.Compact-style key");
    let compact_w = SystemWitness::from_stage_1(
      vec![RowMajorMatrix::new(Val::zero_vec(8 * 2), 2)],
      &compact_sys,
    );
    let empty_claims: Vec<Vec<Val>> = vec![];
    let compact_1 = compact_sys.prove_batch(
      &compact_pk,
      vec![ShardInput { claims: vec![], witness: compact_w.clone() }],
      vec![],
    );
    compact_vk
      .verify(&empty_claims, &compact_1)
      .expect("Periodic.Compact-style circuit must be accepted on 1 shard");
    let compact_2 = compact_sys.prove_batch(
      &compact_pk,
      vec![
        ShardInput { claims: vec![], witness: compact_w.clone() },
        ShardInput { claims: vec![], witness: compact_w },
      ],
      vec![],
    );
    compact_sys
      .verify_batch(&compact_2)
      .expect("raw multi-stark accepts 2-shard Periodic.Compact proof");
    let err = compact_vk.verify(&empty_claims, &compact_2).expect_err(
      "Periodic.Compact-style circuit must be rejected on 2 shards",
    );
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "unexpected err: {err}"
    );

    // 2. `SingleCircuit.pack`-style circuit:
    //    `preprocessed_height = 8`, `args` containing compound
    //    `Add(Const(1), Var(Main, 2))` (transitively referencing Main).
    let single_prep = RowMajorMatrix::new(vec![Val::ONE; 8], 1);
    let single_circuit = CircuitInputs {
      main_width: 3,
      preprocessed: Some(single_prep),
      constraints: vec![],
      lookups: vec![Lookup::push(
        Expr::preprocessed(0) * Expr::main(0),
        vec![Expr::preprocessed(0), Expr::constant(Val::ONE) + Expr::main(2)],
      )],
      ..Default::default()
    };
    let (single_sys, single_pk) = System::new(
      GoldilocksBlake3V6Config::with_device(cp, fp, FriBatching::Tensor, None)
        .with_stage_1_pinning(true),
      vec![single_circuit],
    );
    assert_eq!(single_sys.circuits[0].preprocessed_height, 8);
    let single_nodes = &single_sys.circuits[0].graph.nodes;
    let single_args = &single_sys.circuits[0].graph.lookups[0].args;
    assert!(matches!(single_nodes[single_args[1].0 as usize], Node::Add(_, _)));
    assert!(!node_references_main(single_nodes, single_args[0].0 as usize));
    assert!(node_references_main(single_nodes, single_args[1].0 as usize));
    assert!(circuit_has_unsegmented_rom_pull(&single_sys.circuits[0]));
    assert!(has_unsegmented_rom(&single_sys.circuits));

    let single_vk = VerifyingKey::from_bytes_below_floor(&stark_key::to_bytes(
      &single_sys,
      cp,
      fp,
    ))
    .expect("decode SingleCircuit.pack-style key");
    let single_w = SystemWitness::from_stage_1(
      vec![RowMajorMatrix::new(Val::zero_vec(8 * 3), 3)],
      &single_sys,
    );
    let single_1 = single_sys.prove_batch(
      &single_pk,
      vec![ShardInput { claims: vec![], witness: single_w.clone() }],
      vec![],
    );
    single_vk
      .verify(&empty_claims, &single_1)
      .expect("SingleCircuit.pack-style circuit must be accepted on 1 shard");
    let single_2 = single_sys.prove_batch(
      &single_pk,
      vec![
        ShardInput { claims: vec![], witness: single_w.clone() },
        ShardInput { claims: vec![], witness: single_w },
      ],
      vec![],
    );
    let err = single_vk.verify(&empty_claims, &single_2).expect_err(
      "SingleCircuit.pack-style circuit must be rejected on 2 shards",
    );
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "unexpected err: {err}"
    );

    // 3. Read-only fixed map table (`UInt8` / `FixedIxvmKey` shape):
    //    `preprocessed_height = 256`, `mult = Neg(Var(Main, 0))`,
    //    `args = [Const(3), Var(Preprocessed, 0), Var(Preprocessed, 1)]`.
    //    `Var(Main, 0)` appears ONLY in multiplicity, NEVER in args, so it
    //    MUST NOT be flagged and MUST remain accepted on 2 shards!
    let mut table_prep = Vec::with_capacity(256 * 2);
    for row in 0..256usize {
      table_prep.push(Val::from_usize(row));
      table_prep.push(Val::from_usize((row * row) & 0xff));
    }
    let fixed_map_circuit = CircuitInputs {
      main_width: 1, // [mult]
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
      GoldilocksBlake3V6Config::with_device(cp, fp, FriBatching::Tensor, None)
        .with_stage_1_pinning(true),
      vec![fixed_map_circuit],
    );
    assert_eq!(table_sys.circuits[0].preprocessed_height, 256);
    assert!(!circuit_has_unsegmented_rom_pull(&table_sys.circuits[0]));
    assert!(!has_unsegmented_rom(&table_sys.circuits));
    let table_vk = VerifyingKey::from_bytes_below_floor(&stark_key::to_bytes(
      &table_sys, cp, fp,
    ))
    .expect("decode read-only fixed map table key");
    let table_w = SystemWitness::from_stage_1(
      vec![RowMajorMatrix::new(Val::zero_vec(256), 1)],
      &table_sys,
    );
    let table_2 = table_sys.prove_batch(
      &table_pk,
      vec![
        ShardInput { claims: vec![], witness: table_w.clone() },
        ShardInput { claims: vec![], witness: table_w },
      ],
      vec![],
    );
    table_vk
      .verify(&empty_claims, &table_2)
      .expect("read-only fixed map table must still be accepted on 2 shards");
  }

  /// Regression test for Finding 31:
  /// 1. Inert `Lookup { mult = Const(0), args = [Const(16), Const(1), Const(0)] }`
  ///    spoof appended to unsegmented `<ROM:1>`, `Periodic.Compact`, or
  ///    `SingleCircuit.pack` MUST fail `circuit_memseg_width` (`None`), remain
  ///    flagged by `circuit_has_unsegmented_rom_pull` (`true`), and be REJECTED
  ///    on 2-shard batches.
  /// 2. Appending that inert `MEMSEG = 16` lookup to a `K`-lane `CALL`-pull
  ///    chip MUST keep `circuit_row_weight == K` (never dropping to `1`).
  /// 3. Algebraic negations (`Mul(Const(p-1), count)`, `Add(Neg(count), Const(0))`,
  ///    `Sub(Neg(count), Const(0))`, `Mul(Sub(Const(1), Const(2)), count)`) on
  ///    `ROM = 2` pulls MUST be detected as unsegmented ROM, while legitimate
  ///    function-chip `ROM = 2` pushes (`Var`, `Const(1)`, `1 - cond`,
  ///    `active * (1 - cond)`, `1 + (p-1)*cond`) MUST NOT false-positive.
  /// 4. Unfolded `Node::Sub(Const(0), Var)` `K`-lane unsegmented `<ROM:1>`
  ///    MUST get `circuit_rom_width == Some(1)` and `circuit_row_weight == K`.
  /// 5. Canonical scalar & vectorized segmented `<ROM:w>` circuits pass
  ///    `circuit_memseg_width` with exact weights and zero false positives,
  ///    while any tampering of canonical structure flips back to `None`.
  #[test]
  #[allow(clippy::cast_possible_truncation)]
  fn finding_31_memseg_spoof_algebraic_rom_pull_and_row_weight_controls() {
    use multi_stark::{
      batch::ShardInput,
      expr::Expr,
      graph::{Node, NodeId},
      lookup::Lookup,
      p3_adapter::fri_batching::FriBatching,
      p3_field::PrimeCharacteristicRing,
      p3_matrix::dense::RowMajorMatrix,
      system::{CircuitInputs, System, SystemWitness},
      types::{CommitmentParameters, FriParameters},
    };

    let cp = CommitmentParameters { log_blowup: 2, cap_height: 0 };
    let fp = FriParameters {
      num_queries: 8,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 1,
      log_final_poly_len: 0,
    };
    let build_sys = |circuits: Vec<CircuitInputs<Val>>| {
      System::new(
        GoldilocksBlake3V6Config::with_device(
          cp,
          fp,
          FriBatching::Tensor,
          None,
        )
        .with_stage_1_pinning(true),
        circuits,
      )
    };
    let inert_memseg = || {
      Lookup::push(
        Expr::constant(Val::ZERO),
        vec![
          Expr::constant(Val::from_u64(MEMSEG)),
          Expr::constant(Val::ONE),
          Expr::constant(Val::ZERO),
        ],
      )
    };

    // 1a. Unsegmented `<ROM:1>` + inert `MEMSEG = 16` spoof -> still unsegmented,
    //     rejected on 2-shard batch.
    let (unseg_spoof_sys, unseg_spoof_pk) = build_sys(vec![CircuitInputs {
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
        inert_memseg(),
      ],
      ..Default::default()
    }]);
    assert_eq!(circuit_memseg_width(&unseg_spoof_sys.circuits[0]), None);
    assert!(circuit_has_unsegmented_rom_pull(&unseg_spoof_sys.circuits[0]));
    assert!(has_unsegmented_rom(&unseg_spoof_sys.circuits));
    let w4 = SystemWitness::from_stage_1(
      vec![RowMajorMatrix::new(Val::zero_vec(4), 4)],
      &unseg_spoof_sys,
    );
    let spoof_2 = unseg_spoof_sys.prove_batch(
      &unseg_spoof_pk,
      vec![
        ShardInput { claims: vec![], witness: w4.clone() },
        ShardInput { claims: vec![], witness: w4 },
      ],
      vec![],
    );
    let empty_claims: Vec<Vec<Val>> = vec![];
    let err = validate_preamble(
      &unseg_spoof_sys,
      cp.log_blowup,
      &empty_claims,
      &spoof_2.preamble,
    )
    .expect_err("inert MEMSEG spoof on unsegmented ROM must fail on 2 shards");
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "unexpected err: {err}"
    );

    // 1b. `Periodic.Compact` + inert `MEMSEG = 16` spoof -> still unsegmented.
    let mut compact_prep = Val::zero_vec(8 * 4);
    for row in 0..8usize {
      compact_prep[row * 4] = Val::ONE;
      compact_prep[row * 4 + 2] = Val::from_u64(ROM);
      compact_prep[row * 4 + 3] = Val::from_usize(row);
    }
    let (compact_spoof_sys, _) = build_sys(vec![CircuitInputs {
      main_width: 2,
      preprocessed: Some(RowMajorMatrix::new(compact_prep, 4)),
      constraints: vec![],
      lookups: vec![
        Lookup::push(
          Expr::constant(Val::ZERO) - Expr::preprocessed(0) * Expr::main(0),
          vec![Expr::preprocessed(2), Expr::preprocessed(3), Expr::main(1)],
        ),
        inert_memseg(),
      ],
      ..Default::default()
    }]);
    assert_eq!(circuit_memseg_width(&compact_spoof_sys.circuits[0]), None);
    assert!(circuit_has_unsegmented_rom_pull(&compact_spoof_sys.circuits[0]));

    // 1c. `SingleCircuit.pack` + inert `MEMSEG = 16` spoof -> still unsegmented.
    let (single_spoof_sys, _) = build_sys(vec![CircuitInputs {
      main_width: 3,
      preprocessed: Some(RowMajorMatrix::new(vec![Val::ONE; 8], 1)),
      constraints: vec![],
      lookups: vec![
        Lookup::push(
          Expr::preprocessed(0) * Expr::main(0),
          vec![Expr::preprocessed(0), Expr::constant(Val::ONE) + Expr::main(2)],
        ),
        inert_memseg(),
      ],
      ..Default::default()
    }]);
    assert_eq!(circuit_memseg_width(&single_spoof_sys.circuits[0]), None);
    assert!(circuit_has_unsegmented_rom_pull(&single_spoof_sys.circuits[0]));

    // 2. `K`-lane `CALL`-pull chip + inert `MEMSEG = 16` lookup MUST keep
    //    `circuit_row_weight == K` (never dropping to `1`).
    for k in [4usize, 8] {
      let mut lookups: Vec<_> = (0..k)
        .map(|lane| {
          Lookup::pull(
            Expr::main(lane as u32),
            vec![
              Expr::constant(Val::from_u64(CALL)),
              Expr::constant(Val::ZERO),
              Expr::main((k + lane) as u32),
            ],
          )
        })
        .collect();
      lookups.push(inert_memseg());
      let (call_sys, _) = build_sys(vec![CircuitInputs {
        main_width: 2 * k,
        constraints: vec![],
        lookups,
        ..Default::default()
      }]);
      assert_eq!(circuit_memseg_width(&call_sys.circuits[0]), None);
      assert_eq!(circuit_row_weight(&call_sys.circuits[0]), k as u64);
    }

    // 3. Algebraic negations on `ROM = 2` pulls MUST all be detected as
    //    unsegmented ROM (including raw unfolded DAGs), while legitimate
    //    function-chip `ROM = 2` pushes MUST NOT false-positive.
    let neg_one = Val::ZERO - Val::ONE; // p - 1
    let (mut alg_sys, _) = build_sys(vec![CircuitInputs {
      main_width: 4,
      constraints: vec![],
      lookups: vec![Lookup::push(
        Expr::constant(neg_one) * Expr::main(0),
        vec![
          Expr::constant(Val::from_u64(ROM)),
          Expr::constant(Val::ONE),
          Expr::main(2),
          Expr::main(3),
        ],
      )],
      ..Default::default()
    }]);
    assert!(
      circuit_has_unsegmented_rom_pull(&alg_sys.circuits[0]),
      "Mul(Const(p-1), count) ROM pull must be detected"
    );

    // Raw unfolded `Add(Neg(Var(0)), Const(0))`, `Sub(Neg(Var(0)), Const(0))`,
    // and `Mul(Sub(Const(1), Const(2)), Var(0))`.
    let (var0, neg0, zero, add_neg_zero, sub_neg_zero, mul_neg1) = {
      let g = &mut alg_sys.circuits[0].graph;
      let var0 = NodeId(g.nodes.len() as u32);
      g.nodes.push(Node::Var(multi_stark::expr::ColRef {
        source: multi_stark::expr::Source::Main,
        offset: multi_stark::expr::RowOffset::Current,
        index: 0,
      }));
      let neg0 = NodeId(g.nodes.len() as u32);
      g.nodes.push(Node::Neg(var0));
      let zero = NodeId(g.nodes.len() as u32);
      g.nodes.push(Node::Const(Val::ZERO));
      let add_neg_zero = NodeId(g.nodes.len() as u32);
      g.nodes.push(Node::Add(neg0, zero));
      let sub_neg_zero = NodeId(g.nodes.len() as u32);
      g.nodes.push(Node::Sub(neg0, zero));
      let c1 = NodeId(g.nodes.len() as u32);
      g.nodes.push(Node::Const(Val::ONE));
      let c2 = NodeId(g.nodes.len() as u32);
      g.nodes.push(Node::Const(Val::from_u64(2)));
      let sub12 = NodeId(g.nodes.len() as u32);
      g.nodes.push(Node::Sub(c1, c2));
      let mul_neg1 = NodeId(g.nodes.len() as u32);
      g.nodes.push(Node::Mul(sub12, var0));
      (var0, neg0, zero, add_neg_zero, sub_neg_zero, mul_neg1)
    };
    let _ = (var0, neg0, zero);
    alg_sys.circuits[0].graph.lookups[0].multiplicity = add_neg_zero;
    assert!(
      circuit_has_unsegmented_rom_pull(&alg_sys.circuits[0]),
      "Add(Neg(count), Const(0)) ROM pull must be detected"
    );
    alg_sys.circuits[0].graph.lookups[0].multiplicity = sub_neg_zero;
    assert!(
      circuit_has_unsegmented_rom_pull(&alg_sys.circuits[0]),
      "Sub(Neg(count), Const(0)) ROM pull must be detected"
    );
    alg_sys.circuits[0].graph.lookups[0].multiplicity = mul_neg1;
    assert!(
      circuit_has_unsegmented_rom_pull(&alg_sys.circuits[0]),
      "Mul(Sub(Const(1), Const(2)), count) ROM pull must be detected"
    );

    // Positive controls: legitimate function-chip `ROM = 2` pushes (with
    // boolean-constrained selectors `x0, x1`) MUST NOT be flagged as unsegmented ROM.
    let (fn_chip_sys, _) = build_sys(vec![CircuitInputs {
      main_width: 4,
      constraints: vec![
        Expr::main(0) * (Expr::main(0) - Expr::constant(Val::ONE)),
        Expr::main(1) * (Expr::main(1) - Expr::constant(Val::ONE)),
      ],
      lookups: vec![
        Lookup::pull(
          Expr::main(0),
          vec![
            Expr::constant(Val::from_u64(CALL)),
            Expr::constant(Val::ZERO),
            Expr::main(1),
          ],
        ),
        Lookup::push(
          Expr::main(1),
          vec![
            Expr::constant(Val::from_u64(ROM)),
            Expr::constant(Val::ONE),
            Expr::main(2),
            Expr::main(3),
          ],
        ),
        Lookup::push(
          Expr::constant(Val::ONE),
          vec![
            Expr::constant(Val::from_u64(ROM)),
            Expr::constant(Val::ONE),
            Expr::main(2),
            Expr::main(3),
          ],
        ),
        Lookup::push(
          Expr::main(0) * (Expr::constant(Val::ONE) - Expr::main(1)),
          vec![
            Expr::constant(Val::from_u64(ROM)),
            Expr::constant(Val::ONE),
            Expr::main(2),
            Expr::main(3),
          ],
        ),
        Lookup::push(
          Expr::constant(Val::ONE) + Expr::constant(neg_one) * Expr::main(1),
          vec![
            Expr::constant(Val::from_u64(ROM)),
            Expr::constant(Val::ONE),
            Expr::main(2),
            Expr::main(3),
          ],
        ),
      ],
      ..Default::default()
    }]);
    assert!(
      !circuit_has_unsegmented_rom_pull(&fn_chip_sys.circuits[0]),
      "legitimate function-chip ROM=2 pushes must not false-positive"
    );
    assert_eq!(circuit_row_weight(&fn_chip_sys.circuits[0]), 1);

    // 4. Unfolded `Node::Sub(Const(0), Var)` `K`-lane unsegmented `<ROM:1>`
    //    (`K = 8`, `main_width = 1 + 8 * 3 = 25`) MUST get
    //    `circuit_rom_width == Some(1)` and `circuit_row_weight == 8`.
    let k = rom_lanes(1);
    assert_eq!(k, 8);
    let stride = 1 + 2;
    let rom_lookups: Vec<_> = (0..k)
      .map(|lane| {
        let count = Expr::main((1 + lane * stride) as u32);
        let payload = Expr::main((1 + lane * stride + 2) as u32);
        let addr = Expr::main(0) + Expr::constant(Val::from_usize(lane));
        Lookup::pull(
          count,
          vec![
            Expr::constant(Val::from_u64(ROM)),
            Expr::constant(Val::ONE),
            addr,
            payload,
          ],
        )
      })
      .collect();
    let (mut unseg_k_sys, _) = build_sys(vec![CircuitInputs {
      main_width: 1 + k * stride,
      constraints: vec![],
      lookups: rom_lookups,
      ..Default::default()
    }]);
    // Replace every `Neg(Var)` multiplicity with unfolded `Sub(Const(0), Var)`.
    {
      let g = &mut unseg_k_sys.circuits[0].graph;
      let zero = NodeId(g.nodes.len() as u32);
      g.nodes.push(Node::Const(Val::ZERO));
      for lk in &mut g.lookups {
        let inner = match g.nodes[lk.multiplicity.0 as usize] {
          Node::Neg(a) => a,
          other => panic!("expected Neg, got {other:?}"),
        };
        let sub_id = NodeId(g.nodes.len() as u32);
        g.nodes.push(Node::Sub(zero, inner));
        lk.multiplicity = sub_id;
      }
    }
    assert_eq!(circuit_memseg_width(&unseg_k_sys.circuits[0]), None);
    assert_eq!(circuit_rom_width(&unseg_k_sys.circuits[0]), Some(1));
    assert!(circuit_has_unsegmented_rom_pull(&unseg_k_sys.circuits[0]));
    assert_eq!(circuit_row_weight(&unseg_k_sys.circuits[0]), k as u64);

    // 5. Canonical scalar segmented `<ROM:1>` positive (with exact 4 `rom.rs`
    //    AIR `zeros`) & tamper controls.
    let one_e = || Expr::constant(Val::ONE);
    let canon_scalar_zeros = || {
      vec![
        Expr::main(1) * (Expr::main(1) - one_e()),
        Expr::main(0) * (one_e() - Expr::main(1)),
        Expr::IsTransition * Expr::main_next(1) * (Expr::main(1) - one_e()),
        Expr::IsTransition
          * Expr::main_next(1)
          * (Expr::main_next(2) - Expr::main(2) - one_e()),
      ]
    };
    let (canon_scalar_sys, _) = build_sys(vec![CircuitInputs {
      main_width: 4, // 1 + 1 * (1 + 2)
      constraints: canon_scalar_zeros(),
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
          Expr::main(1),
          vec![
            Expr::constant(Val::from_u64(MEMSEG)),
            Expr::constant(Val::ONE),
            Expr::main(2),
          ],
        ),
        Lookup::pull(
          Expr::main(1),
          vec![
            Expr::constant(Val::from_u64(MEMSEG)),
            Expr::constant(Val::ONE),
            Expr::main(2) + Expr::constant(Val::ONE),
          ],
        ),
      ],
      ..Default::default()
    }]);
    assert_eq!(circuit_memseg_width(&canon_scalar_sys.circuits[0]), Some(1));
    assert!(!circuit_has_unsegmented_rom_pull(&canon_scalar_sys.circuits[0]));
    assert_eq!(circuit_row_weight(&canon_scalar_sys.circuits[0]), 1);

    // Tamper: canonical lookups WITHOUT AIR `zeros` (Finding 34 Vector 1) -> rejected!
    let (no_zeros_sys, _) = build_sys(vec![CircuitInputs {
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
          Expr::main(1),
          vec![
            Expr::constant(Val::from_u64(MEMSEG)),
            Expr::constant(Val::ONE),
            Expr::main(2),
          ],
        ),
        Lookup::pull(
          Expr::main(1),
          vec![
            Expr::constant(Val::from_u64(MEMSEG)),
            Expr::constant(Val::ONE),
            Expr::main(2) + Expr::constant(Val::ONE),
          ],
        ),
      ],
      ..Default::default()
    }]);
    assert_eq!(circuit_memseg_width(&no_zeros_sys.circuits[0]), None);
    assert!(circuit_has_unsegmented_rom_pull(&no_zeros_sys.circuits[0]));

    // Tamper: MEMSEG push `args[2] = Const(0)` (instead of Main) -> rejected!
    let (bad_ptr_sys, _) = build_sys(vec![CircuitInputs {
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
          Expr::main(1),
          vec![
            Expr::constant(Val::from_u64(MEMSEG)),
            Expr::constant(Val::ONE),
            Expr::constant(Val::ZERO),
          ],
        ),
        Lookup::pull(
          Expr::main(1),
          vec![
            Expr::constant(Val::from_u64(MEMSEG)),
            Expr::constant(Val::ONE),
            Expr::main(2) + Expr::constant(Val::ONE),
          ],
        ),
      ],
      ..Default::default()
    }]);
    assert_eq!(circuit_memseg_width(&bad_ptr_sys.circuits[0]), None);
    assert!(circuit_has_unsegmented_rom_pull(&bad_ptr_sys.circuits[0]));

    // Tamper: MEMSEG push & pull on different active columns -> rejected!
    let (bad_col_sys, _) = build_sys(vec![CircuitInputs {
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
          Expr::main(1),
          vec![
            Expr::constant(Val::from_u64(MEMSEG)),
            Expr::constant(Val::ONE),
            Expr::main(2),
          ],
        ),
        Lookup::pull(
          Expr::main(0),
          vec![
            Expr::constant(Val::from_u64(MEMSEG)),
            Expr::constant(Val::ONE),
            Expr::main(2) + Expr::constant(Val::ONE),
          ],
        ),
      ],
      ..Default::default()
    }]);
    assert_eq!(circuit_memseg_width(&bad_col_sys.circuits[0]), None);
    assert!(circuit_has_unsegmented_rom_pull(&bad_col_sys.circuits[0]));
  }

  /// Move 2 Rust↔Lean Differential Parity Suite (exact mirror of the Lean
  /// `move2AdmissionParityVectors` suite in `Tests/Ix/PureVerifyCli.lean`):
  /// tests ALL Finding 31 / Finding 34 / Finding 40 / `#437` adversarial
  /// bypass vectors AND honest canonical scalar/vectorized `rom.rs` segmented
  /// ROMs + grouped circuit + read-only fixed table.
  #[test]
  #[allow(clippy::cast_possible_truncation)]
  fn move2_admission_differential_parity_vectors() {
    use multi_stark::{
      expr::{ColRef, Expr, RowOffset, Source},
      graph::{Node, NodeId},
      lookup::Lookup,
      p3_adapter::fri_batching::FriBatching,
      p3_field::PrimeCharacteristicRing,
      p3_matrix::dense::RowMajorMatrix,
      system::{CircuitInputs, System},
      types::{CommitmentParameters, FriParameters},
    };

    let cp = CommitmentParameters { log_blowup: 2, cap_height: 0 };
    let fp = FriParameters {
      num_queries: 8,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 1,
      log_final_poly_len: 0,
    };
    let build_one = |ci: CircuitInputs<Val>| {
      let (sys, _) = System::new(
        GoldilocksBlake3V6Config::with_device(
          cp,
          fp,
          FriBatching::Tensor,
          None,
        )
        .with_stage_1_pinning(true),
        vec![ci],
      );
      sys.circuits.into_iter().next().unwrap()
    };
    let one_e = || Expr::constant(Val::ONE);

    // Helper: canonical scalar `<ROM:1>` lookups & 4 AIR zeros (`rom.rs:143-170`).
    let scalar_rom1_lookups = || {
      vec![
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
          Expr::main(1),
          vec![
            Expr::constant(Val::from_u64(MEMSEG)),
            Expr::constant(Val::ONE),
            Expr::main(2),
          ],
        ),
        Lookup::pull(
          Expr::main(1),
          vec![
            Expr::constant(Val::from_u64(MEMSEG)),
            Expr::constant(Val::ONE),
            Expr::main(2) + one_e(),
          ],
        ),
      ]
    };
    let scalar_rom1_zeros = || {
      vec![
        Expr::main(1) * (Expr::main(1) - one_e()),
        Expr::main(0) * (one_e() - Expr::main(1)),
        Expr::IsTransition * Expr::main_next(1) * (Expr::main(1) - one_e()),
        Expr::IsTransition
          * Expr::main_next(1)
          * (Expr::main_next(2) - Expr::main(2) - one_e()),
      ]
    };

    // V1 (Positive): Honest canonical scalar segmented `<ROM:1>` -> ACCEPT.
    let v1 = build_one(CircuitInputs {
      main_width: 4,
      constraints: scalar_rom1_zeros(),
      lookups: scalar_rom1_lookups(),
      ..Default::default()
    });
    assert_eq!(circuit_memseg_width(&v1), Some(1));
    assert_eq!(circuit_rom_width(&v1), Some(1));
    assert!(!circuit_has_unsegmented_rom_pull(&v1));
    assert_eq!(circuit_row_weight(&v1), 1);

    // V2 (Negative, F34 V1): Self-cancelling `MEMSEG` (`addr` vs `addr`, not `addr+1`) -> REJECT.
    let v2 = build_one(CircuitInputs {
      main_width: 4,
      constraints: scalar_rom1_zeros(),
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
          Expr::main(1),
          vec![
            Expr::constant(Val::from_u64(MEMSEG)),
            Expr::constant(Val::ONE),
            Expr::main(2),
          ],
        ),
        Lookup::pull(
          Expr::main(1),
          vec![
            Expr::constant(Val::from_u64(MEMSEG)),
            Expr::constant(Val::ONE),
            Expr::main(2),
          ],
        ),
      ],
      ..Default::default()
    });
    assert_eq!(circuit_memseg_width(&v2), None);
    assert!(circuit_has_unsegmented_rom_pull(&v2));

    // V3a..V3d (Negative, F34 V1): Dropping ANY single canonical `rom.rs` zero -> REJECT.
    for drop_idx in 0..4usize {
      let mut zs = scalar_rom1_zeros();
      zs.remove(drop_idx);
      let c = build_one(CircuitInputs {
        main_width: 4,
        constraints: zs,
        lookups: scalar_rom1_lookups(),
        ..Default::default()
      });
      assert_eq!(
        circuit_memseg_width(&c),
        None,
        "dropping scalar ROM zero #{drop_idx} must reject canonical MEMSEG"
      );
      assert!(circuit_has_unsegmented_rom_pull(&c));
    }

    // V4 (Positive): Honest canonical vectorized segmented `<ROM:1>` (`K=8`, 25 zeros) -> ACCEPT.
    let k = rom_lanes(1);
    assert_eq!(k, 8);
    let stride = 3usize;
    let mut vec_lookups = Vec::with_capacity(k + 2);
    let mut end_addr = Expr::main(0);
    for l in 0..k {
      let c_col = (1 + l * stride) as u32;
      let a_col = (1 + l * stride + 1) as u32;
      let p_col = (1 + l * stride + 2) as u32;
      vec_lookups.push(Lookup::pull(
        Expr::main(c_col),
        vec![
          Expr::constant(Val::from_u64(ROM)),
          Expr::constant(Val::ONE),
          Expr::main(0) + Expr::constant(Val::from_usize(l)),
          Expr::main(p_col),
        ],
      ));
      end_addr = end_addr + Expr::main(a_col);
    }
    vec_lookups.push(Lookup::push(
      Expr::main(2),
      vec![
        Expr::constant(Val::from_u64(MEMSEG)),
        Expr::constant(Val::ONE),
        Expr::main(0),
      ],
    ));
    vec_lookups.push(Lookup::pull(
      Expr::main(2),
      vec![
        Expr::constant(Val::from_u64(MEMSEG)),
        Expr::constant(Val::ONE),
        end_addr,
      ],
    ));
    let mut vec_zeros = Vec::new();
    for l in 0..k {
      let c_col = (1 + l * stride) as u32;
      let a_col = (1 + l * stride + 1) as u32;
      vec_zeros.push(Expr::main(a_col) * (Expr::main(a_col) - one_e()));
      vec_zeros.push(Expr::main(c_col) * (one_e() - Expr::main(a_col)));
    }
    for l in 0..(k - 1) {
      let cur_a = (1 + l * stride + 1) as u32;
      let nxt_a = (1 + (l + 1) * stride + 1) as u32;
      vec_zeros.push(Expr::main(nxt_a) * (one_e() - Expr::main(cur_a)));
    }
    let last_a = (1 + (k - 1) * stride + 1) as u32;
    vec_zeros.push(
      Expr::IsTransition * Expr::main_next(2) * (Expr::main(last_a) - one_e()),
    );
    vec_zeros.push(
      Expr::IsTransition
        * Expr::main_next(2)
        * (Expr::main_next(0)
          - Expr::main(0)
          - Expr::constant(Val::from_usize(k))),
    );
    let v4 = build_one(CircuitInputs {
      main_width: 1 + k * stride,
      constraints: vec_zeros.clone(),
      lookups: vec_lookups.clone(),
      ..Default::default()
    });
    assert_eq!(circuit_memseg_width(&v4), Some(1));
    assert_eq!(circuit_rom_width(&v4), Some(1));
    assert!(!circuit_has_unsegmented_rom_pull(&v4));
    assert_eq!(circuit_row_weight(&v4), 8);

    // V4b (Negative): Vectorized `<ROM:1>` missing prefix-contiguity zero -> REJECT.
    let mut vec_zeros_bad = vec_zeros;
    vec_zeros_bad.remove(2 * k); // remove `active_1 * (1 - active_0)`
    let v4b = build_one(CircuitInputs {
      main_width: 1 + k * stride,
      constraints: vec_zeros_bad,
      lookups: vec_lookups,
      ..Default::default()
    });
    assert_eq!(circuit_memseg_width(&v4b), None);
    assert!(circuit_has_unsegmented_rom_pull(&v4b));
    assert_eq!(circuit_row_weight(&v4b), 8);

    // V5 (Negative, F34 V2): Dynamic channel tag `Add(Const(2), Var(z))` -> REJECT + counted in weight!
    let v5 = build_one(CircuitInputs {
      main_width: 4,
      constraints: vec![],
      lookups: vec![Lookup::pull(
        Expr::main(0),
        vec![
          Expr::constant(Val::from_u64(ROM)) + Expr::main(1),
          Expr::constant(Val::ONE),
          Expr::main(2),
          Expr::main(3),
        ],
      )],
      ..Default::default()
    });
    assert!(circuit_has_unsegmented_rom_pull(&v5));
    assert_eq!(circuit_row_weight(&v5), 1);

    // V5b (Negative, F34 V2 + F40): 4-lane dynamic-tag pulls -> weight MUST be 4!
    let v5b = build_one(CircuitInputs {
      main_width: 8,
      constraints: vec![],
      lookups: (0..4u32)
        .map(|l| {
          Lookup::pull(
            Expr::main(l),
            vec![
              Expr::constant(Val::from_u64(CALL)) + Expr::main(4 + l),
              Expr::constant(Val::ZERO),
            ],
          )
        })
        .collect(),
      ..Default::default()
    });
    assert!(circuit_has_unsegmented_rom_pull(&v5b));
    assert_eq!(circuit_row_weight(&v5b), 4);

    // V6 (Negative, F34 V3a): `Sub(Var(z), Var(count))` on `ROM = 2` -> REJECT.
    let v6 = build_one(CircuitInputs {
      main_width: 4,
      constraints: vec![],
      lookups: vec![Lookup::push(
        Expr::main(1) - Expr::main(0),
        vec![
          Expr::constant(Val::from_u64(ROM)),
          Expr::constant(Val::ONE),
          Expr::main(2),
          Expr::main(3),
        ],
      )],
      ..Default::default()
    });
    assert!(circuit_has_unsegmented_rom_pull(&v6));

    // V7 (Negative, F34 V3a): `1 - (1 + count)` on `ROM = 2` -> REJECT.
    let v7 = build_one(CircuitInputs {
      main_width: 4,
      constraints: vec![],
      lookups: vec![Lookup::push(
        one_e() - (one_e() + Expr::main(0)),
        vec![
          Expr::constant(Val::from_u64(ROM)),
          Expr::constant(Val::ONE),
          Expr::main(2),
          Expr::main(3),
        ],
      )],
      ..Default::default()
    });
    assert!(circuit_has_unsegmented_rom_pull(&v7));

    // V8 (Negative, F34 V3b): Positive-syntax unconstrained `Var(Main, 0)` on
    // `ROM = 2` (witnessable as `p - count`) -> REJECT!
    let v8 = build_one(CircuitInputs {
      main_width: 4,
      constraints: vec![],
      lookups: vec![Lookup::push(
        Expr::main(0),
        vec![
          Expr::constant(Val::from_u64(ROM)),
          Expr::constant(Val::ONE),
          Expr::main(2),
          Expr::main(3),
        ],
      )],
      ..Default::default()
    });
    assert!(circuit_has_unsegmented_rom_pull(&v8));

    // V9 (Negative, #437 Exploit A): `Mul`-squaring `Const(1)` to `2^64 - 2^32 = p - 1`,
    // then `Mul(neg_one, b)` with boolean `b` -> MUST REJECT (`M > 2^30`)!
    let mut v9 = build_one(CircuitInputs {
      main_width: 4,
      constraints: vec![Expr::main(0) * (Expr::main(0) - one_e())],
      lookups: vec![Lookup::push(
        Expr::main(0),
        vec![
          Expr::constant(Val::from_u64(ROM)),
          Expr::constant(Val::ONE),
          Expr::main(2),
          Expr::main(3),
        ],
      )],
      ..Default::default()
    });
    {
      let g = &mut v9.graph;
      let mut push_n = |n: Node<Val>| -> NodeId {
        let id = NodeId(g.nodes.len() as u32);
        g.nodes.push(n);
        id
      };
      let p0 = push_n(Node::Const(Val::ONE));
      let p1 = push_n(Node::Add(p0, p0)); // 2
      let p2 = push_n(Node::Mul(p1, p1)); // 4
      let p4 = push_n(Node::Mul(p2, p2)); // 16
      let p8 = push_n(Node::Mul(p4, p4)); // 256
      let p16 = push_n(Node::Mul(p8, p8)); // 65536
      let p32 = push_n(Node::Mul(p16, p16)); // 2^32
      let a1 = push_n(Node::Add(p1, p0)); // 3
      let a2 = push_n(Node::Add(p2, p0)); // 5
      let a4 = push_n(Node::Add(p4, p0)); // 17
      let a8 = push_n(Node::Add(p8, p0)); // 257
      let a16 = push_n(Node::Add(p16, p0)); // 65537
      let m1 = push_n(Node::Mul(a1, a2));
      let m2 = push_n(Node::Mul(m1, a4));
      let m3 = push_n(Node::Mul(m2, a8));
      let m4 = push_n(Node::Mul(m3, a16)); // 2^32 - 1
      let neg_one_node = push_n(Node::Mul(m4, p32)); // 2^64 - 2^32 = p - 1
      let b_var = push_n(Node::Var(ColRef {
        source: Source::Main,
        offset: RowOffset::Current,
        index: 0,
      }));
      let mult = push_n(Node::Mul(neg_one_node, b_var));
      g.lookups[0].multiplicity = mult;
    }
    assert!(
      circuit_has_unsegmented_rom_pull(&v9),
      "#437 Exploit A (Mul-squaring to p-1) must be rejected"
    );

    // V10 (Negative, #437 Exploit B): Pure `Node::Add` doubling chain of boolean
    // `b` to `2^31 * b` (exceeding `MAX_NONNEG_SEND_BOUND = 2^30`) -> MUST REJECT!
    let mut v10 = build_one(CircuitInputs {
      main_width: 4,
      constraints: vec![Expr::main(0) * (Expr::main(0) - one_e())],
      lookups: vec![Lookup::push(
        Expr::main(0),
        vec![
          Expr::constant(Val::from_u64(ROM)),
          Expr::constant(Val::ONE),
          Expr::main(2),
          Expr::main(3),
        ],
      )],
      ..Default::default()
    });
    {
      let g = &mut v10.graph;
      let mut cur = NodeId(g.nodes.len() as u32);
      g.nodes.push(Node::Var(ColRef {
        source: Source::Main,
        offset: RowOffset::Current,
        index: 0,
      }));
      for _ in 0..31 {
        let nxt = NodeId(g.nodes.len() as u32);
        g.nodes.push(Node::Add(cur, cur));
        cur = nxt;
      }
      g.lookups[0].multiplicity = cur;
    }
    assert!(
      circuit_has_unsegmented_rom_pull(&v10),
      "#437 Exploit B (Add doubling chain past 2^30) must be rejected"
    );

    // V11 (Negative, F40 Part C): Preprocessed witness-valued 4-lane `VectorRom`
    // (`preprocessed_height > 0` AND `Main` in lookup `args`) -> `unseg=true`, `weight=4`!
    let v11 = build_one(CircuitInputs {
      main_width: 8,
      preprocessed: Some(RowMajorMatrix::new(vec![Val::ONE; 8], 1)),
      constraints: vec![],
      lookups: (0..4u32)
        .map(|l| {
          Lookup::pull(
            Expr::main(l),
            vec![
              Expr::constant(Val::from_u64(ROM)),
              Expr::constant(Val::ONE),
              Expr::preprocessed(0),
              Expr::main(4 + l),
            ],
          )
        })
        .collect(),
      ..Default::default()
    });
    assert!(circuit_has_unsegmented_rom_pull(&v11));
    assert_eq!(circuit_row_weight(&v11), 4);

    // V12 (Positive): Read-only preprocessed fixed table (`preprocessed_height > 0`,
    // `args` only `Const`/`Preprocessed`, no `Main` in `args`) -> `unseg=false`, `weight=1`.
    let v12 = build_one(CircuitInputs {
      main_width: 1,
      preprocessed: Some(RowMajorMatrix::new(vec![Val::ONE; 16], 2)),
      constraints: vec![],
      lookups: vec![Lookup::pull(
        Expr::main(0),
        vec![
          Expr::constant(Val::from_u64(3)), // fixed table channel
          Expr::preprocessed(0),
          Expr::preprocessed(1),
        ],
      )],
      ..Default::default()
    });
    assert!(!circuit_has_unsegmented_rom_pull(&v12));
    assert_eq!(circuit_row_weight(&v12), 1);

    // V13 (Positive): Honest grouped function circuit with dynamic receive tag
    // `args[0] = sel_1 + sel_2` (`sel_1, sel_2` disjoint bools) and boolean-constrained
    // `ROM = 2` push -> `unseg=false`, `weight=1`.
    let v13 = build_one(CircuitInputs {
      main_width: 5,
      constraints: vec![
        Expr::main(1) * (Expr::main(1) - one_e()),
        Expr::main(2) * (Expr::main(2) - one_e()),
        Expr::main(1) * Expr::main(2),
      ],
      lookups: vec![
        Lookup::pull(
          Expr::main(0),
          vec![Expr::main(1) + Expr::main(2), Expr::main(3)],
        ),
        Lookup::push(
          Expr::main(1) + Expr::main(2),
          vec![
            Expr::constant(Val::from_u64(ROM)),
            Expr::constant(Val::ONE),
            Expr::main(3),
            Expr::main(4),
          ],
        ),
      ],
      ..Default::default()
    });
    assert!(!circuit_has_unsegmented_rom_pull(&v13));
    assert_eq!(circuit_row_weight(&v13), 1);

    // V14 (Negative, Beta-31 Vector 1): Non-canonical circuit emitting `MEMSEG = 16`
    // lookups -> `circuit_has_forbidden_memseg = true` AND `circuit_has_unsegmented_rom_pull = true`,
    // rejected UNCONDITIONALLY even on 1-shard batches!
    let v14 = build_one(CircuitInputs {
      main_width: 3,
      constraints: vec![],
      lookups: vec![
        Lookup::pull(
          Expr::main(0),
          vec![
            Expr::constant(Val::from_u64(MEMSEG)),
            Expr::constant(Val::ONE),
            Expr::main(1),
          ],
        ),
        Lookup::push(
          Expr::main(0),
          vec![
            Expr::constant(Val::from_u64(MEMSEG)),
            Expr::constant(Val::ONE),
            Expr::main(2),
          ],
        ),
      ],
      ..Default::default()
    });
    assert!(
      circuit_has_forbidden_memseg(&v14),
      "Beta-31 Vector 1: non-canonical MEMSEG = 16 circuit must be unconditionally forbidden"
    );
    assert!(circuit_has_explicit_forbidden_memseg(&v14));
    assert!(circuit_has_unsegmented_rom_pull(&v14));

    // V14b (Negative, Beta-31 Vector 1 / #457): `mConst = 1` on `MEMSEG = 16` MUST also be rejected!
    let v14b = build_one(CircuitInputs {
      main_width: 2,
      constraints: vec![],
      lookups: vec![Lookup::push(
        one_e(),
        vec![
          Expr::constant(Val::from_u64(MEMSEG)),
          Expr::constant(Val::ONE),
          Expr::main(0),
        ],
      )],
      ..Default::default()
    });
    assert!(circuit_has_explicit_forbidden_memseg(&v14b));
    assert!(circuit_has_forbidden_memseg(&v14b));
    assert!(circuit_has_unsegmented_rom_pull(&v14b));

    // V15a (Negative, Beta-31 Vector 2): Single lookup `2^30 * b` (> `2^24`) -> REJECT!
    // V15b (Negative, Beta-31 Vector 2): Two lookups `2^24 * b` + `Const(1)` (sum `2^24 + 1 > 2^24`) -> REJECT!
    let mut v15a = build_one(CircuitInputs {
      main_width: 4,
      constraints: vec![Expr::main(0) * (Expr::main(0) - one_e())],
      lookups: vec![Lookup::push(
        Expr::main(0),
        vec![
          Expr::constant(Val::from_u64(ROM)),
          Expr::constant(Val::ONE),
          Expr::main(2),
          Expr::main(3),
        ],
      )],
      ..Default::default()
    });
    {
      let g = &mut v15a.graph;
      let mut cur = NodeId(g.nodes.len() as u32);
      g.nodes.push(Node::Var(ColRef {
        source: Source::Main,
        offset: RowOffset::Current,
        index: 0,
      }));
      for _ in 0..30 {
        let nxt = NodeId(g.nodes.len() as u32);
        g.nodes.push(Node::Add(cur, cur));
        cur = nxt;
      }
      g.lookups[0].multiplicity = cur;
    }
    assert!(
      circuit_has_unsegmented_rom_pull(&v15a),
      "Beta-31 Vector 2: 2^30 * b exceeds MAX_ROW_SEND_SUM = 2^24"
    );
    let mut v15b = build_one(CircuitInputs {
      main_width: 4,
      constraints: vec![Expr::main(0) * (Expr::main(0) - one_e())],
      lookups: vec![
        Lookup::push(
          Expr::main(0),
          vec![
            Expr::constant(Val::from_u64(ROM)),
            Expr::constant(Val::ONE),
            Expr::main(2),
            Expr::main(3),
          ],
        ),
        Lookup::push(
          one_e(),
          vec![
            Expr::constant(Val::from_u64(ROM)),
            Expr::constant(Val::ONE),
            Expr::main(2),
            Expr::main(3),
          ],
        ),
      ],
      ..Default::default()
    });
    {
      let g = &mut v15b.graph;
      let mut cur = NodeId(g.nodes.len() as u32);
      g.nodes.push(Node::Var(ColRef {
        source: Source::Main,
        offset: RowOffset::Current,
        index: 0,
      }));
      for _ in 0..24 {
        let nxt = NodeId(g.nodes.len() as u32);
        g.nodes.push(Node::Add(cur, cur));
        cur = nxt;
      }
      g.lookups[0].multiplicity = cur;
    }
    assert!(
      circuit_has_unsegmented_rom_pull(&v15b),
      "Beta-31 Vector 2: per-row sum 2^24 + 1 must exceed MAX_ROW_SEND_SUM = 2^24"
    );

    // V16 (Positive, Beta-31 Vector 3): Canonical scalar `<ROM:1>` with `Neg(...)` wrapped
    // transition zero -> exact Rust↔Lean parity (`circuit_memseg_width == Some(1)`).
    let mut v16_zeros = scalar_rom1_zeros();
    v16_zeros[3] = -v16_zeros[3].clone();
    let v16 = build_one(CircuitInputs {
      main_width: 4,
      constraints: v16_zeros,
      lookups: scalar_rom1_lookups(),
      ..Default::default()
    });
    assert_eq!(circuit_memseg_width(&v16), Some(1));
    assert!(!circuit_has_forbidden_memseg(&v16));
    assert!(!circuit_has_unsegmented_rom_pull(&v16));

    // V17 (Negative, Beta-32 #1): Two `CALL = 1` lookups each with `2^24 * b`
    // (`row_send_sum = 2^25 > 2^24`) MUST receive `circuit_row_weight >= 2`
    // (blocking `CALL = 1` wraparound at weight 1)!
    let mut v17 = build_one(CircuitInputs {
      main_width: 2,
      constraints: vec![Expr::main(0) * (Expr::main(0) - one_e())],
      lookups: vec![
        Lookup::push(
          Expr::main(0),
          vec![Expr::constant(Val::from_u64(CALL)), Expr::constant(Val::ZERO)],
        ),
        Lookup::push(
          Expr::main(0),
          vec![Expr::constant(Val::from_u64(CALL)), Expr::constant(Val::ZERO)],
        ),
      ],
      ..Default::default()
    });
    {
      let g = &mut v17.graph;
      let mut cur = NodeId(g.nodes.len() as u32);
      g.nodes.push(Node::Var(ColRef {
        source: Source::Main,
        offset: RowOffset::Current,
        index: 0,
      }));
      for _ in 0..24 {
        let nxt = NodeId(g.nodes.len() as u32);
        g.nodes.push(Node::Add(cur, cur));
        cur = nxt;
      }
      g.lookups[0].multiplicity = cur;
      g.lookups[1].multiplicity = cur;
    }
    assert!(
      circuit_row_weight(&v17) >= 2,
      "Beta-32 #1: 2 * (2^24 * b) on CALL=1 must weight >= 2 (got {})",
      circuit_row_weight(&v17)
    );

    // V18 (Negative, Beta-32 #2): Preprocessed circuit with 4 `CALL = 1` pulls
    // (zero `Main` in `args`) MUST receive `circuit_row_weight == 4` (not 1)!
    let v18 = build_one(CircuitInputs {
      main_width: 2,
      preprocessed: Some(RowMajorMatrix::new(vec![Val::ONE; 8], 2)),
      constraints: vec![],
      lookups: (0..4)
        .map(|_| {
          Lookup::pull(
            Expr::main(1),
            vec![
              Expr::constant(Val::from_u64(CALL)),
              Expr::constant(Val::ZERO),
              Expr::preprocessed(0),
              Expr::preprocessed(1),
            ],
          )
        })
        .collect(),
      ..Default::default()
    });
    assert_eq!(
      circuit_row_weight(&v18),
      4,
      "Beta-32 #2: 4-lane CALL-pull preprocessed circuit must weight 4"
    );

    // V19 (Negative, Finding 61 Vector 1): External `--dynamic-vk` defense-in-depth
    // rejects V17 (row_send_sum > 2^24), V18 (preprocessed weight > 1), AND
    // obfuscated `Sub(0, Var)` pull on `CALL = 1`, while accepting honest V1/V4!
    assert!(
      circuit_has_dynamic_vk_unsafe_weight(&v17),
      "Finding 61 V1: 2 * 2^24 * b on CALL=1 must be rejected for --dynamic-vk"
    );
    // Finding 62: honest read-only fixed table (ph=4 <= 65536, wt=4 <= 16, zero Main args)
    // is ADMITTED for --dynamic-vk, whereas a 17-lane preprocessed CALL table is REJECTED!
    assert!(
      !circuit_has_dynamic_vk_unsafe_weight(&v18),
      "Finding 62: honest read-only 4-lane fixed table (ph=4, wt=4<=16) must pass --dynamic-vk"
    );
    let v18_over16 = build_one(CircuitInputs {
      main_width: 2,
      preprocessed: Some(RowMajorMatrix::new(vec![Val::ONE; 8], 2)),
      constraints: vec![],
      lookups: (0..17)
        .map(|_| {
          Lookup::pull(
            Expr::main(1),
            vec![
              Expr::constant(Val::from_u64(CALL)),
              Expr::constant(Val::ZERO),
              Expr::preprocessed(0),
              Expr::preprocessed(1),
            ],
          )
        })
        .collect(),
      ..Default::default()
    });
    assert!(
      circuit_has_dynamic_vk_unsafe_weight(&v18_over16),
      "Finding 62: 17-lane preprocessed CALL table (> 16) must be rejected for --dynamic-vk"
    );
    let mut v19 = build_one(CircuitInputs {
      main_width: 2,
      constraints: vec![],
      lookups: vec![Lookup::push(
        Expr::main(0),
        vec![Expr::constant(Val::from_u64(CALL)), Expr::constant(Val::ZERO)],
      )],
      ..Default::default()
    });
    {
      let g = &mut v19.graph;
      let z_id = NodeId(g.nodes.len() as u32);
      g.nodes.push(Node::Const(Val::ZERO));
      let v_id = NodeId(g.nodes.len() as u32);
      g.nodes.push(Node::Var(ColRef {
        source: Source::Main,
        offset: RowOffset::Current,
        index: 0,
      }));
      let sub_id = NodeId(g.nodes.len() as u32);
      g.nodes.push(Node::Sub(z_id, v_id));
      g.lookups[0].multiplicity = sub_id;
    }
    assert!(
      circuit_has_dynamic_vk_unsafe_weight(&v19),
      "Finding 61 V1: Sub(0, Var) on CALL=1 must be rejected for --dynamic-vk"
    );
    assert!(
      !circuit_has_dynamic_vk_unsafe_weight(&v1),
      "Honest canonical scalar ROM must pass --dynamic-vk weight check"
    );
    assert!(
      !circuit_has_dynamic_vk_unsafe_weight(&v4),
      "Honest canonical vectorized ROM must pass --dynamic-vk weight check"
    );

    // SystemAdmission bit-for-bit parity against direct per-circuit/system
    // checks across every honest & adversarial vector, both with and without
    // canonical segmented `<ROM:w>` circuits (exercising both branches of
    // `has_forbidden_memseg`).
    let assert_admission_parity = |label: &str, circuits: &[Circuit<Val>]| {
      let cached = SystemAdmission::compute(circuits);
      let direct_weights: Vec<u64> =
        circuits.iter().map(circuit_row_weight).collect();
      let mut direct_rom_widths: Vec<u64> =
        circuits.iter().filter_map(circuit_memseg_width).collect();
      direct_rom_widths.sort_unstable();
      direct_rom_widths.dedup();
      assert_eq!(
        cached.row_weights, direct_weights,
        "{label}: row_weights mismatch"
      );
      assert_eq!(
        cached.rom_widths, direct_rom_widths,
        "{label}: rom_widths mismatch"
      );
      assert_eq!(
        cached.has_forbidden_memseg,
        has_forbidden_memseg(circuits),
        "{label}: has_forbidden_memseg mismatch"
      );
      assert_eq!(
        cached.has_unsegmented_rom,
        has_unsegmented_rom(circuits),
        "{label}: has_unsegmented_rom mismatch"
      );
    };

    let empty_lookups = build_one(CircuitInputs {
      main_width: 2,
      constraints: vec![],
      lookups: vec![],
      ..Default::default()
    });
    let all_vectors = vec![
      empty_lookups,
      v1,
      v2,
      v4,
      v4b,
      v5,
      v5b,
      v6,
      v7,
      v8,
      v9,
      v10,
      v11,
      v12,
      v13,
      v14,
      v14b,
      v15a,
      v15b,
      v16,
      v17,
      v18,
      v18_over16,
      v19,
    ];
    let clone_circuit = |c: &Circuit<Val>| Circuit {
      graph: c.graph.clone(),
      main_width: c.main_width,
      preprocessed: c.preprocessed.clone(),
      preprocessed_width: c.preprocessed_width,
      preprocessed_height: c.preprocessed_height,
      num_lookups: c.num_lookups,
      stage_2_width: c.stage_2_width,
      num_publics: c.num_publics,
      lookup_group_size: c.lookup_group_size,
      constraint_count: c.constraint_count,
      max_constraint_degree: c.max_constraint_degree,
    };
    assert_admission_parity("all_vectors", &all_vectors);
    for (idx, c) in all_vectors.iter().enumerate() {
      assert_admission_parity(
        &format!("singleton_{idx}"),
        std::slice::from_ref(c),
      );
    }
    // Non-canonical subset (no canonical ROM circuit -> explicit MEMSEG branch)
    // paired with a dynamic-channel circuit (`v14b`) vs canonical ROM + `v14b`.
    assert_admission_parity(
      "no_canon_rom_with_v14b",
      &[clone_circuit(&all_vectors[0]), clone_circuit(&all_vectors[16])],
    );
    assert_admission_parity(
      "with_canon_rom_and_v14b",
      &[clone_circuit(&all_vectors[1]), clone_circuit(&all_vectors[16])],
    );
    assert_admission_parity(
      "honest_mixed",
      &[
        clone_circuit(&all_vectors[0]),
        clone_circuit(&all_vectors[1]),
        clone_circuit(&all_vectors[3]),
        clone_circuit(&all_vectors[13]),
        clone_circuit(&all_vectors[14]),
        clone_circuit(&all_vectors[19]),
      ],
    );
  }

  #[test]
  fn default_retain_1x_mode_scales_with_vram_threshold() {
    use super::{Retain1xMode, default_retain_1x_mode_for_vram};
    assert_eq!(default_retain_1x_mode_for_vram(None), Retain1xMode::Off);
    assert_eq!(
      default_retain_1x_mode_for_vram(Some(96 << 30)),
      Retain1xMode::Off
    );
    assert_eq!(
      default_retain_1x_mode_for_vram(Some(128 << 30)),
      Retain1xMode::Off
    );
    assert_eq!(
      default_retain_1x_mode_for_vram(Some(
        planning::LARGE_VRAM_THRESHOLD_BYTES - 1
      )),
      Retain1xMode::Off
    );
    assert_eq!(
      default_retain_1x_mode_for_vram(Some(
        planning::LARGE_VRAM_THRESHOLD_BYTES
      )),
      Retain1xMode::Auto
    );
    assert_eq!(
      default_retain_1x_mode_for_vram(Some(141 << 30)),
      Retain1xMode::Auto
    );
  }

  #[test]
  fn proven_nonneg_upper_bound_gated_mul_factor() {
    use multi_stark::{
      expr::Expr,
      lookup::Lookup,
      p3_adapter::fri_batching::FriBatching,
      p3_field::PrimeCharacteristicRing,
      system::{CircuitInputs, System},
      types::{CommitmentParameters, FriParameters},
    };

    let cp = CommitmentParameters { log_blowup: 2, cap_height: 0 };
    let fp = FriParameters {
      num_queries: 8,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 1,
      log_final_poly_len: 0,
    };
    let build_one = |ci: CircuitInputs<Val>| {
      let (sys, _) = System::new(
        GoldilocksBlake3V6Config::with_device(
          cp,
          fp,
          FriBatching::Tensor,
          None,
        )
        .with_stage_1_pinning(true),
        vec![ci],
      );
      sys.circuits.into_iter().next().unwrap()
    };
    let one = || Expr::constant(Val::ONE);
    // Columns: 0 = sel_0, 1 = sel_1, 2 = v_0, 3 = v_1, 4 = unconstrained_x, 5 = recv_mult.
    // v_0 and v_1 are ONLY gated-boolean under sel_0 and sel_1 respectively.
    let base_constraints = || {
      vec![
        Expr::main(0) * (Expr::main(0) - one()),
        Expr::main(1) * (Expr::main(1) - one()),
        Expr::main(0) * Expr::main(1),
        Expr::main(0) * Expr::main(2) * (Expr::main(2) - one()),
        Expr::main(1) * Expr::main(3) * (Expr::main(3) - one()),
      ]
    };

    // Grouped lookup enable `sel_0 * v_0 + sel_1 * v_1` on ROM channel + 1 receive pull on CALL.
    let grouped_ok = build_one(CircuitInputs {
      main_width: 6,
      constraints: base_constraints(),
      lookups: vec![
        Lookup::pull(
          Expr::main(5),
          vec![Expr::constant(Val::from_u64(CALL)), Expr::main(0)],
        ),
        Lookup::push(
          Expr::main(0) * Expr::main(2) + Expr::main(1) * Expr::main(3),
          vec![
            Expr::constant(Val::from_u64(ROM)),
            Expr::constant(Val::ONE),
            Expr::main(2),
            Expr::main(3),
          ],
        ),
      ],
      ..Default::default()
    });
    let affs = compute_affines(&grouped_ok.graph.nodes, false);
    let ba = BoolAnalysis::build(
      &grouped_ok.graph.nodes,
      &grouped_ok.graph.zeros,
      &affs,
    );
    let enable_id = grouped_ok.graph.lookups[1].multiplicity.0 as usize;
    assert_eq!(
      ba.proven_nonneg_upper_bound(
        &grouped_ok.graph.nodes,
        &grouped_ok.graph.zeros,
        enable_id,
        &affs,
      ),
      Some(2),
      "sel_0 * v_0 + sel_1 * v_1 with gated-boolean v_i must get exact bound Some(2)"
    );
    assert!(
      !circuit_has_unsegmented_rom_pull(&grouped_ok),
      "grouped gated-boolean ROM push must pass circuit_has_unsegmented_rom_pull"
    );
    assert_eq!(
      circuit_row_weight(&grouped_ok),
      1,
      "grouped gated-boolean circuit must keep lane pull weight = 1"
    );
    assert!(
      !circuit_has_dynamic_vk_unsafe_weight(&grouped_ok),
      "grouped gated-boolean circuit must pass circuit_has_dynamic_vk_unsafe_weight"
    );

    // Commuted operand order `v_0 * sel_0 + (1 - v_1) * sel_1` also gets exact bound Some(2).
    let commuted_ok = build_one(CircuitInputs {
      main_width: 6,
      constraints: base_constraints(),
      lookups: vec![
        Lookup::pull(
          Expr::main(5),
          vec![Expr::constant(Val::from_u64(CALL)), Expr::main(0)],
        ),
        Lookup::push(
          Expr::main(2) * Expr::main(0)
            + (one() - Expr::main(3)) * Expr::main(1),
          vec![
            Expr::constant(Val::from_u64(ROM)),
            Expr::constant(Val::ONE),
            Expr::main(2),
            Expr::main(3),
          ],
        ),
      ],
      ..Default::default()
    });
    let affs_c = compute_affines(&commuted_ok.graph.nodes, false);
    let ba_c = BoolAnalysis::build(
      &commuted_ok.graph.nodes,
      &commuted_ok.graph.zeros,
      &affs_c,
    );
    let enable_c = commuted_ok.graph.lookups[1].multiplicity.0 as usize;
    assert_eq!(
      ba_c.proven_nonneg_upper_bound(
        &commuted_ok.graph.nodes,
        &commuted_ok.graph.zeros,
        enable_c,
        &affs_c,
      ),
      Some(2),
    );

    // Negative control 1: `sel_0 * unconstrained_x` must still return `None` and be rejected.
    let ungated_bad = build_one(CircuitInputs {
      main_width: 6,
      constraints: base_constraints(),
      lookups: vec![Lookup::push(
        Expr::main(0) * Expr::main(4),
        vec![
          Expr::constant(Val::from_u64(ROM)),
          Expr::constant(Val::ONE),
          Expr::main(2),
          Expr::main(3),
        ],
      )],
      ..Default::default()
    });
    let affs_u = compute_affines(&ungated_bad.graph.nodes, false);
    let ba_u = BoolAnalysis::build(
      &ungated_bad.graph.nodes,
      &ungated_bad.graph.zeros,
      &affs_u,
    );
    let enable_u = ungated_bad.graph.lookups[0].multiplicity.0 as usize;
    assert_eq!(
      ba_u.proven_nonneg_upper_bound(
        &ungated_bad.graph.nodes,
        &ungated_bad.graph.zeros,
        enable_u,
        &affs_u,
      ),
      None,
      "sel_0 * unconstrained_x must return None"
    );
    assert!(circuit_has_unsegmented_rom_pull(&ungated_bad));
    assert!(circuit_has_dynamic_vk_unsafe_weight(&ungated_bad));

    // Negative control 2: negated gate selector `(-sel_0) * v_0` must NOT be accepted.
    let neg_sel_bad = build_one(CircuitInputs {
      main_width: 6,
      constraints: base_constraints(),
      lookups: vec![Lookup::push(
        (Expr::constant(Val::ZERO) - Expr::main(0)) * Expr::main(2),
        vec![
          Expr::constant(Val::from_u64(ROM)),
          Expr::constant(Val::ONE),
          Expr::main(2),
          Expr::main(3),
        ],
      )],
      ..Default::default()
    });
    let affs_n = compute_affines(&neg_sel_bad.graph.nodes, false);
    let ba_n = BoolAnalysis::build(
      &neg_sel_bad.graph.nodes,
      &neg_sel_bad.graph.zeros,
      &affs_n,
    );
    let enable_n = neg_sel_bad.graph.lookups[0].multiplicity.0 as usize;
    assert_eq!(
      ba_n.proven_nonneg_upper_bound(
        &neg_sel_bad.graph.nodes,
        &neg_sel_bad.graph.zeros,
        enable_n,
        &affs_n,
      ),
      None,
      "(-sel_0) * v_0 must return None"
    );
  }

  #[test]
  fn self_annihilating_boolean_sums_cascade_zero_vars_and_preserve_gate() {
    use multi_stark::{
      expr::Expr,
      lookup::Lookup,
      p3_adapter::fri_batching::FriBatching,
      p3_field::PrimeCharacteristicRing,
      system::{CircuitInputs, System},
      types::{CommitmentParameters, FriParameters},
    };

    let cp = CommitmentParameters { log_blowup: 2, cap_height: 0 };
    let fp = FriParameters {
      num_queries: 8,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 1,
      log_final_poly_len: 0,
    };
    let build_one = |ci: CircuitInputs<Val>| {
      let (sys, _) = System::new(
        GoldilocksBlake3V6Config::with_device(
          cp,
          fp,
          FriBatching::Tensor,
          None,
        )
        .with_stage_1_pinning(true),
        vec![ci],
      );
      sys.circuits.into_iter().next().unwrap()
    };
    let one = || Expr::constant(Val::ONE);
    let zero = || Expr::constant(Val::ZERO);

    // Columns:
    //  0 = s (gate bool)
    //  1 = u, 2 = v (disjoint bools, no direct `(1 - s) * u` or `(1 - s) * v`)
    //  3 = x1, 4 = x2 (bools forced zero by `-(x1 + x2) * (x1 + x2) = 0`)
    //  5 = y1, 6 = y2 (bools forced zero by cascade `-(y1 + y2 + x1 + x2) * (y1 + y2) = 0`)
    //  7 = z1, 8 = z2 (bools forced zero by linear zero `z1 + z2 + y1 = 0`)
    //  9 = recv_mult (CALL pull)
    // Lookup multiplicity: `raw = s - u - v - y1 - y2 - z1`, silenced only by
    // `(1 - s) * raw = 0` (so `drop_zero_vars(raw) = s - u - v` must still see
    // `(1 - s) * (s - u - v) = 0`).
    let raw_expr = || {
      Expr::main(0)
        - Expr::main(1)
        - Expr::main(2)
        - Expr::main(5)
        - Expr::main(6)
        - Expr::main(7)
    };
    let sum_x = || Expr::main(3) + Expr::main(4);
    let sum_y = || Expr::main(5) + Expr::main(6);
    let pos_circuit = build_one(CircuitInputs {
      main_width: 10,
      constraints: vec![
        // Booleanity of cols 0..=8
        Expr::main(0) * (Expr::main(0) - one()),
        Expr::main(1) * (Expr::main(1) - one()),
        Expr::main(2) * (Expr::main(2) - one()),
        Expr::main(3) * (Expr::main(3) - one()),
        Expr::main(4) * (Expr::main(4) - one()),
        Expr::main(5) * (Expr::main(5) - one()),
        Expr::main(6) * (Expr::main(6) - one()),
        Expr::main(7) * (Expr::main(7) - one()),
        Expr::main(8) * (Expr::main(8) - one()),
        // Disjointness of u and v
        Expr::main(1) * Expr::main(2),
        // Multi-term self-annihilating boolean sum: -(x1 + x2) * (x1 + x2) = 0
        (zero() - sum_x()) * sum_x(),
        // Cascading self-annihilating boolean sum once x1, x2 are zero-forced
        (zero() - (sum_y() + sum_x())) * sum_y(),
        // Linear zero uniform-sign boolean sum once y1 is zero-forced
        Expr::main(7) + Expr::main(8) + Expr::main(5),
        // Gate silencing on the un-dropped expression `(1 - s) * raw = 0`
        (one() - Expr::main(0)) * raw_expr(),
      ],
      lookups: vec![
        Lookup::pull(
          Expr::main(9),
          vec![Expr::constant(Val::from_u64(CALL)), Expr::main(0)],
        ),
        Lookup::push(
          raw_expr(),
          vec![
            Expr::constant(Val::from_u64(ROM)),
            Expr::constant(Val::ONE),
            Expr::main(1),
            Expr::main(2),
          ],
        ),
      ],
      ..Default::default()
    });
    let affs = compute_affines(&pos_circuit.graph.nodes, false);
    let ba = BoolAnalysis::build(
      &pos_circuit.graph.nodes,
      &pos_circuit.graph.zeros,
      &affs,
    );
    for col in [3u32, 4, 5, 6, 7, 8] {
      assert!(
        ba.zero_vars.contains(&col),
        "column {col} must be discovered in zero_vars"
      );
    }
    for col in [0u32, 1, 2] {
      assert!(
        !ba.zero_vars.contains(&col),
        "live column {col} must NOT be in zero_vars"
      );
    }
    let mult_id = pos_circuit.graph.lookups[1].multiplicity.0 as usize;
    let raw_aff = affs[mult_id].as_ref().expect("raw multiplicity is affine");
    assert!(
      ba.is_proven_bool_aff(raw_aff),
      "raw = s - u - v - y1 - y2 - z1 must be proven boolean after zero-var drop"
    );
    assert_eq!(
      ba.proven_nonneg_upper_bound(
        &pos_circuit.graph.nodes,
        &pos_circuit.graph.zeros,
        mult_id,
        &affs,
      ),
      Some(1),
      "raw multiplicity must have exact nonneg bound Some(1)"
    );
    assert!(
      !circuit_has_unsegmented_rom_pull(&pos_circuit),
      "circuit with cascading zero-forced boolean sums must pass unsegmented-ROM check"
    );

    // Negative control 1: mixed signs `(a - b) * (a - b) = 0` and linear `a - b = 0`
    // over booleans `a, b` must NOT force `a = b = 0` (since `a = b = 1` satisfies both).
    let mixed_sign_circuit = build_one(CircuitInputs {
      main_width: 3,
      constraints: vec![
        Expr::main(0) * (Expr::main(0) - one()),
        Expr::main(1) * (Expr::main(1) - one()),
        (Expr::main(0) - Expr::main(1)) * (Expr::main(0) - Expr::main(1)),
        Expr::main(0) - Expr::main(1),
      ],
      lookups: vec![Lookup::push(
        Expr::main(0) - Expr::main(1) - Expr::main(0),
        vec![
          Expr::constant(Val::from_u64(ROM)),
          Expr::constant(Val::ONE),
          Expr::main(2),
          Expr::main(2),
        ],
      )],
      ..Default::default()
    });
    let affs_m = compute_affines(&mixed_sign_circuit.graph.nodes, false);
    let ba_m = BoolAnalysis::build(
      &mixed_sign_circuit.graph.nodes,
      &mixed_sign_circuit.graph.zeros,
      &affs_m,
    );
    assert!(
      !ba_m.zero_vars.contains(&0) && !ba_m.zero_vars.contains(&1),
      "mixed-sign (a - b) * (a - b) = 0 must NOT force a or b into zero_vars"
    );
    assert!(
      circuit_has_unsegmented_rom_pull(&mixed_sign_circuit),
      "negative multiplicity -b must still be rejected as unsegmented ROM pull"
    );

    // Negative control 2: non-boolean sum `(u + v) * (u + v) = 0` must NOT force
    // `u` or `v` into `zero_vars` (since `u = 1, v = p - 1` satisfies it).
    let nonbool_sum_circuit = build_one(CircuitInputs {
      main_width: 2,
      constraints: vec![
        (Expr::main(0) + Expr::main(1)) * (Expr::main(0) + Expr::main(1)),
      ],
      lookups: vec![Lookup::push(
        Expr::main(0),
        vec![
          Expr::constant(Val::from_u64(ROM)),
          Expr::constant(Val::ONE),
          Expr::main(0),
          Expr::main(1),
        ],
      )],
      ..Default::default()
    });
    let affs_nb = compute_affines(&nonbool_sum_circuit.graph.nodes, false);
    let ba_nb = BoolAnalysis::build(
      &nonbool_sum_circuit.graph.nodes,
      &nonbool_sum_circuit.graph.zeros,
      &affs_nb,
    );
    assert!(
      ba_nb.zero_vars.is_empty(),
      "non-boolean (u + v)^2 = 0 must NOT force u or v into zero_vars"
    );
    assert!(
      circuit_has_unsegmented_rom_pull(&nonbool_sum_circuit),
      "unconstrained u as ROM multiplicity must still be rejected"
    );
  }

  #[test]
  fn arc_matrix_generator_writes_and_wraps_rows() {
    let values: Vec<Val> = (1..=12u64).map(Val::from_u64).collect();
    let mat = Arc::new(RowMajorMatrix::new(values.clone(), 3));
    let generator = ArcMatrixGenerator(Arc::clone(&mat));
    assert_eq!(generator.height(), 4);
    assert_eq!(generator.width(), 3);

    let mut full = vec![Val::ZERO; 12];
    generator.write_rows(0, &mut full);
    assert_eq!(full, values);

    let mut wrapped = vec![Val::ZERO; 15];
    generator.write_rows(3, &mut wrapped);
    let expected: Vec<Val> =
      [10, 11, 12, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
        .into_iter()
        .map(Val::from_u64)
        .collect();
    assert_eq!(wrapped, expected);

    let mut empty = Vec::new();
    generator.write_rows(0, &mut empty);
  }

  #[test]
  fn pinned_eval_matches_horner_polynomials() {
    use multi_stark::p3_field::TwoAdicField;

    fn horner(coeffs: &[u64], x: ExtVal3) -> ExtVal3 {
      coeffs
        .iter()
        .rev()
        .fold(ExtVal3::ZERO, |acc, &c| acc * x + ExtVal3::from_u64(c))
    }

    let columns = [[1u64, 2, 3, 4], [5, 0, 0, 9]];
    let z =
      ExtVal3::new([Val::from_u64(11), Val::from_u64(24), Val::from_u64(37)]);
    let expected: Vec<ExtVal3> = columns.iter().map(|c| horner(c, z)).collect();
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
      let mat = RowMajorMatrix::new(values, 2);
      assert_eq!(pinned_eval::evaluate_columns(&mat, shift, z), expected);
    }
  }

  #[test]
  fn runtime_host_caches_stay_bounded_well_below_48_gib() {
    let gib = 1u64 << 30;
    // Even with a large 200 GiB budget and no workspace cap, combined default
    // runtime host trace + Stage-1 tree caches stay <= 14 GiB (down from 48 GiB).
    let ht_large = runtime_host_trace_cache_bytes(None, Some(200 * gib));
    let (s1_floor_large, s1_max_large) =
      runtime_stage1_tree_caps(None, Some(200 * gib));
    assert_eq!(ht_large, (6 * gib) as usize);
    assert_eq!(s1_max_large, (8 * gib) as usize);
    assert_eq!(s1_floor_large, (4 * gib) as usize);

    // At 48 GiB budget + 12 GiB GPU lane workspace: HostTraceCache <= 3 GiB,
    // Stage1TreeCache max <= 8 GiB (floor <= 3 GiB).
    let ht_48 = runtime_host_trace_cache_bytes(Some(12 * gib), Some(48 * gib));
    let (s1_floor_48, s1_max_48) =
      runtime_stage1_tree_caps(Some(12 * gib), Some(48 * gib));
    assert_eq!(ht_48, (3 * gib) as usize);
    assert_eq!(s1_max_48, (8 * gib) as usize);
    assert_eq!(s1_floor_48, (3 * gib) as usize);
    assert!(ht_48 + s1_max_48 <= (11 * gib) as usize);
  }

  #[test]
  fn cuda_pinning_retention_guard_avoids_large_gpu_host_lde_download() {
    let mk = |s1_resident_bytes| ShardVramProfile {
      s1_resident_bytes,
      s1_commit_bytes: 0,
      prove_extra_bytes: 0,
      host_1x_bytes: 0,
      full_1x_bytes: 0,
      pin_record_bytes: 0,
    };
    let large = [mk(27u128 << 30), mk(25u128 << 30)];
    let mut flags = vec![true, false];
    clear_cuda_pinning_host_spill_retained(
      2,
      true,
      true,
      false,
      Some(&large),
      &mut flags,
    );
    assert_eq!(flags, vec![false, false]);

    // Small fixture shards (< 256 MiB) and CPU / override / single-shard paths
    // remain untouched.
    let small = [mk(64u128 << 20), mk(64u128 << 20)];
    let mut small_flags = vec![true, false];
    clear_cuda_pinning_host_spill_retained(
      2,
      true,
      true,
      false,
      Some(&small),
      &mut small_flags,
    );
    assert_eq!(small_flags, vec![true, false]);

    let mut cpu_flags = vec![true, false];
    clear_cuda_pinning_host_spill_retained(
      2,
      true,
      false,
      false,
      Some(&large),
      &mut cpu_flags,
    );
    assert_eq!(cpu_flags, vec![true, false]);

    let mut single_flags = vec![true];
    clear_cuda_pinning_host_spill_retained(
      1,
      true,
      true,
      false,
      Some(&large[..1]),
      &mut single_flags,
    );
    assert_eq!(single_flags, vec![true]);

    let mut override_flags = vec![true, false];
    clear_cuda_pinning_host_spill_retained(
      2,
      true,
      true,
      true,
      Some(&large),
      &mut override_flags,
    );
    assert_eq!(override_flags, vec![true, false]);
  }
}

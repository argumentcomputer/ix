//! Bounded trace shards and verifier-only keys. Function rows may be partitioned
//! freely; memory rows remain consecutive and are closed by the batch preamble.
use super::*;
use multi_stark::{
  batch::{BatchMessage, Retention},
  system::Circuit,
  witness::{PreparedWitness, TraceSource},
};
#[cfg(all(feature = "cuda", test))]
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

  fn install<R: Send>(&self, work: impl FnOnce() -> R + Send) -> R {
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
    Ok(Self { system, cp, fp })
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
  pub fn validate_preamble(
    &self,
    claim: &[Val],
    preamble: &multi_stark::batch::BatchPreamble<GoldilocksBlake3V6Config>,
  ) -> Result<(), String> {
    validate_preamble(&self.system, self.cp.log_blowup, &[claim], preamble)
  }
  /// Validate a single-shard normalized root preamble (`FixedRoot`), where
  /// each ROM width in `system` has exactly one `[0, end)` closure pair
  /// (permitting `0..0` when a ROM width has zero active entries).
  pub fn validate_normalized_preamble(
    &self,
    claim: &[Val],
    preamble: &multi_stark::batch::BatchPreamble<GoldilocksBlake3V6Config>,
  ) -> Result<(), String> {
    validate_preamble_with(
      &self.system,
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
    verify(&self.system, self.cp.log_blowup, claims, proof)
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
    verify_with(&self.system, self.cp.log_blowup, claims, proof, true)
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

/// Extract the ROM payload width from a segmented `<ROM:w>` circuit's
/// `MEMSEG = 16` lookup (`args = [Const(16), Const(w), ...]`).
pub fn circuit_memseg_width(circuit: &Circuit<Val>) -> Option<u64> {
  use multi_stark::graph::Node;
  for lookup in &circuit.graph.lookups {
    if lookup.args.len() == 3 {
      let ch = circuit.graph.nodes.get(lookup.args[0].0 as usize);
      let w = circuit.graph.nodes.get(lookup.args[1].0 as usize);
      if let (Some(Node::Const(c)), Some(Node::Const(width))) = (ch, w)
        && *c == Val::from_u64(MEMSEG)
      {
        return Some(width.as_canonical_u64());
      }
    }
  }
  None
}

/// Extract the ROM payload width from a `<ROM:w>` circuit, either segmented
/// (via its `MEMSEG = 16` lookup) or unsegmented (no preprocessed table,
/// non-empty lookups, and every lookup is a `ROM = 2` pull with `3 + w`
/// arguments for the same width `w`).
pub(crate) fn circuit_rom_width(circuit: &Circuit<Val>) -> Option<u64> {
  if let Some(w) = circuit_memseg_width(circuit) {
    return Some(w);
  }
  use multi_stark::graph::Node;
  if circuit.preprocessed_height != 0 || circuit.graph.lookups.is_empty() {
    return None;
  }
  let mut rom_width: Option<u64> = None;
  for lookup in &circuit.graph.lookups {
    let Some(Node::Neg(_)) =
      circuit.graph.nodes.get(lookup.multiplicity.0 as usize)
    else {
      return None;
    };
    if lookup.args.len() < 3 {
      return None;
    }
    let ch = circuit.graph.nodes.get(lookup.args[0].0 as usize);
    let w = circuit.graph.nodes.get(lookup.args[1].0 as usize);
    let (Some(Node::Const(c)), Some(Node::Const(width))) = (ch, w) else {
      return None;
    };
    if *c != Val::from_u64(ROM) {
      return None;
    }
    let w_val = width.as_canonical_u64();
    if usize::try_from(w_val).ok().and_then(|n| n.checked_add(3))
      != Some(lookup.args.len())
    {
      return None;
    }
    match rom_width {
      None => rom_width = Some(w_val),
      Some(prev) if prev != w_val => return None,
      Some(_) => {},
    }
  }
  rom_width
}

/// Return `true` iff any node reachable from `roots` in the circuit expression
/// DAG `nodes` is `Node::Var(col)` with `col.source == Source::Main`.
///
/// Iterative with a shared `visited` bitset over `nodes`, so it runs in
/// `O(nodes.len() + roots.len())` time without recursion or stack-overflow risk.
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

/// Return `true` iff `circuit` carries an unsegmented ROM / witness-valued
/// preprocessed lookup that cannot be safely split across multiple shards:
/// no `MEMSEG = 16` boundary lookup, and EITHER:
///
/// 1. At least one lookup whose multiplicity is `Node::Neg(_)` or
///    `Node::Sub(Const(0), _)` with `args = [Const(ROM), Const(w), ...]` and
///    `args.len() == w + 3` (standalone `<ROM:w>`, `WideStage.romCircuit`,
///    `VectorRom.vectorRomCircuit`); OR
/// 2. `circuit.preprocessed_height > 0` and at least one lookup in
///    `circuit.graph.lookups` has an `arg` whose expression DAG transitively
///    references a `Column::Main` variable (`WideStage.romCircuit`,
///    `VectorRom`, `Periodic.Compact.circuit`, `Periodic.narrowCircuit`,
///    `SingleCircuit.pack`).
///
/// Read-only fixed map tables (`UInt8`, `FixedIxvmKey`, etc.) only reference
/// `Column::Main` in `lookup.multiplicity` — never in `lookup.args` — so rule
/// (2) has zero false positives on multi-shard `IxVM` / `Aggregation` keys.
pub fn circuit_has_unsegmented_rom_pull(circuit: &Circuit<Val>) -> bool {
  if circuit_memseg_width(circuit).is_some() {
    return false;
  }
  use multi_stark::graph::Node;
  for lookup in &circuit.graph.lookups {
    let is_pull = match circuit.graph.nodes.get(lookup.multiplicity.0 as usize)
    {
      Some(Node::Neg(_)) => true,
      Some(Node::Sub(z, _)) => matches!(
        circuit.graph.nodes.get(z.0 as usize),
        Some(Node::Const(c)) if *c == Val::ZERO
      ),
      _ => false,
    };
    if !is_pull || lookup.args.len() < 3 {
      continue;
    }
    let ch = circuit.graph.nodes.get(lookup.args[0].0 as usize);
    let w = circuit.graph.nodes.get(lookup.args[1].0 as usize);
    let (Some(Node::Const(c)), Some(Node::Const(width))) = (ch, w) else {
      continue;
    };
    if *c != Val::from_u64(ROM) {
      continue;
    }
    let w_val = width.as_canonical_u64();
    if usize::try_from(w_val).ok().and_then(|n| n.checked_add(3))
      == Some(lookup.args.len())
    {
      return true;
    }
  }
  if circuit.preprocessed_height > 0 && !circuit.graph.lookups.is_empty() {
    let arg_roots = circuit
      .graph
      .lookups
      .iter()
      .flat_map(|lookup| lookup.args.iter().map(|id| id.0 as usize));
    if any_node_references_main(&circuit.graph.nodes, arg_roots) {
      return true;
    }
  }
  false
}

/// Return `true` iff any circuit in `circuits` is an unsegmented `<ROM:w>` or
/// witness-valued preprocessed circuit (`WideStage`/`VectorRom`/
/// `Periodic.Compact`/`Periodic.narrowCircuit`/`SingleCircuit`).
pub fn has_unsegmented_rom(circuits: &[Circuit<Val>]) -> bool {
  circuits.iter().any(circuit_has_unsegmented_rom_pull)
}

/// Logical entry weight per row of a circuit for `MAX_BATCH_ROWS` accounting:
/// - `1` for preprocessed fixed-table circuits;
/// - `K = rom_lanes(w)` for vectorized `<ROM:w>` circuits (both segmented
///   and unsegmented, where `main_width == 1 + K * (w + 2)`);
/// - the count of `CALL`-channel receive pulls (`>= 1`) for non-preprocessed,
///   non-ROM function circuits (`1` for scalar chips and function groups, `K`
///   for `K`-lane horizontally vectorized chips).
pub(super) fn circuit_row_weight(circuit: &Circuit<Val>) -> u64 {
  if circuit.preprocessed_height != 0 {
    return 1;
  }
  if let Some(w) = circuit_rom_width(circuit) {
    let Ok(w_usize) = usize::try_from(w) else {
      return 1;
    };
    let k = rom_lanes(w_usize);
    let expected_lookups =
      if circuit_memseg_width(circuit).is_some() { k + 2 } else { k };
    return if k > 1
      && circuit.graph.lookups.len() == expected_lookups
      && w_usize
        .checked_add(2)
        .and_then(|s| s.checked_mul(k))
        .and_then(|n| n.checked_add(1))
        == Some(circuit.main_width)
    {
      k as u64
    } else {
      1
    };
  }
  use multi_stark::{
    expr::{RowOffset, Source as Column},
    graph::Node,
  };
  let call_pulls = circuit
    .graph
    .lookups
    .iter()
    .filter(|lookup| {
      matches!(
        circuit.graph.nodes.get(lookup.multiplicity.0 as usize),
        Some(Node::Neg(inner))
          if matches!(
            circuit.graph.nodes.get(inner.0 as usize),
            Some(Node::Var(col))
              if col.source == Column::Main && col.offset == RowOffset::Current
          )
      ) && matches!(
        lookup.args.first().and_then(|id| circuit.graph.nodes.get(id.0 as usize)),
        Some(Node::Const(tag)) if *tag == Val::from_u64(CALL)
      )
    })
    .count();
  (call_pulls as u64).max(1)
}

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
  _log_blowup: usize,
  claims: &[C],
  preamble: &multi_stark::batch::BatchPreamble<GoldilocksBlake3V6Config>,
  allow_normalized_empty: bool,
) -> Result<(), String> {
  let headers = &preamble.headers;
  if headers.is_empty() || headers.len() > 65536 {
    return Err("invalid batch shard count".into());
  }
  if has_unsegmented_rom(&system.circuits) && headers.len() != 1 {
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
  let mut rom_widths: Vec<u64> =
    system.circuits.iter().filter_map(circuit_memseg_width).collect();
  rom_widths.sort_unstable();
  rom_widths.dedup();
  let mut budget = claims.len() as u128;
  let mut rows = 0u128;
  for header in headers {
    if header.active.len() != system.circuits.len()
      || !header.active.contains(&true)
    {
      return Err("invalid circuit activation".into());
    }
    let mut degrees = header.log_degrees.iter();
    for (circuit, &on) in system.circuits.iter().zip(&header.active) {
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
      let weight = u128::from(circuit_row_weight(circuit));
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
  verify_with(system, log_blowup, claims, proof, false)
}

fn verify_with(
  system: &System<GoldilocksBlake3V6Config>,
  log_blowup: usize,
  claims: &[Vec<Val>],
  proof: &BatchProof,
  allow_normalized_empty: bool,
) -> Result<(), String> {
  verify_with_htensor_cap(
    system,
    log_blowup,
    claims,
    proof,
    allow_normalized_empty,
    stark_key::security::DEFAULT_HTENSOR_CAP,
  )
}

pub(super) fn verify_with_htensor_cap(
  system: &System<GoldilocksBlake3V6Config>,
  log_blowup: usize,
  claims: &[Vec<Val>],
  proof: &BatchProof,
  allow_normalized_empty: bool,
  max_htensor_volume: u128,
) -> Result<(), String> {
  if proof.preamble.headers.len() != proof.proofs.len() {
    return Err("invalid batch shard count".into());
  }
  validate_preamble_with(
    system,
    log_blowup,
    claims,
    &proof.preamble,
    allow_normalized_empty,
  )?;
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

/// Default cap (24 GiB) on host RAM used to cache Round-1 host-populated 1×
/// trace matrices across the challenge barrier (also capped to 25% of the
/// caller's host workspace budget when set, or 25% of the process's default
/// host RAM budget). Override with `AIUR_HOST_TRACE_CACHE_BYTES` (`0`
/// disables).
const DEFAULT_HOST_TRACE_CACHE_CAP_BYTES: u64 = 24 << 30;

/// Pressure-floor host-RAM cap (4 GiB) across all shards of a streamed batch
/// for Stage-1 truncated Merkle trees retained across the challenge barrier
/// when live host RSS is within the soft pressure margin (or when OS RSS is
/// unavailable). Scaled down on smaller workspaces/budgets and still subject
/// to the hard RSS safety margin below `host_limit`.
const DEFAULT_STAGE1_TREE_FLOOR_CAP_BYTES: u64 = 4 << 30;

/// Adaptive upper ceiling (24 GiB) across all shards of a streamed batch for
/// Stage-1 truncated Merkle trees when live host RSS has headroom below the
/// process host-RAM limit (`--max-ram` or default system budget). Holds up to
/// ~48 × 512 MiB trees (all unretained shards of typical 30–40 shard claims)
/// while preventing 121-shard claims from ballooning to 60.5 GiB.
/// Override with `AIUR_STAGE1_TREE_TOTAL_CAP_BYTES` (`0` disables).
const DEFAULT_STAGE1_TREE_MAX_CAP_BYTES: u64 = 24 << 30;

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

pub(super) fn configured_retain_1x_mode() -> Result<Retain1xMode, String> {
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
    // Default `Off` on 96 GiB GPUs at 2.0B cells: `HostTraceCache` already
    // delivers ~21 GB/s R2 host uploads with 0 VRAM overhead, preserving full
    // headroom (84.4 GiB Init+Std / 87.3 GiB Mathlib). Opt in with
    // `MULTI_STARK_STAGE1_RETAIN_1X_MODE=auto|host|full` on larger-VRAM GPUs.
    Err(std::env::VarError::NotPresent) => Ok(Retain1xMode::Off),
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

pub(super) fn configured_host_trace_cache_bytes(
  host_workspace_bytes: Option<u64>,
) -> Result<usize, String> {
  match std::env::var("AIUR_HOST_TRACE_CACHE_BYTES") {
    Ok(raw) => raw.trim().parse::<usize>().map_err(|e| {
      format!("AIUR_HOST_TRACE_CACHE_BYTES must be a non-negative integer: {e}")
    }),
    Err(std::env::VarError::NotPresent) => {
      Ok(default_host_trace_cache_bytes(host_workspace_bytes))
    },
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
      let floor_cap = default_stage1_tree_floor_cap_bytes(
        host_workspace_bytes,
        effective_limit,
      );
      let max_cap = default_stage1_tree_max_cap_bytes(
        host_workspace_bytes,
        effective_limit,
      );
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
  let mut r2_ret_avail = vec![0u128; r2_retained.len()];
  let mut held_ret: u128 =
    r2_retained.iter().map(|&r| vram[r].s1_resident_bytes).sum();
  for (i, &r) in r2_retained.iter().enumerate() {
    let used = held_ret
      .saturating_add(vram[r].prove_extra_bytes)
      .saturating_add(reserve_bytes);
    r2_ret_avail[i] = idle_free_bytes.saturating_sub(used);
    held_ret = held_ret.saturating_sub(vram[r].s1_resident_bytes);
  }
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
      && r2_ret_avail.iter().all(|&a| a >= bytes)
      && r2_unret_avail[..pos].iter().all(|&a| a >= bytes);
    if !fits {
      return false;
    }
    for a in &mut r1_avail[..shard] {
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

  /// Resolves which shards round one retains across the barrier. Shard zero
  /// is always committed last in round one, so retaining it never increases
  /// peak memory.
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
      if let Some(first) = flags.first_mut() {
        *first = true;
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
    let retained_flags = self.resolve_retained_flags(
      plan.shards,
      plan.retention,
      schedule.retained,
    )?;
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
        configured_retain_1x_mode()?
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
      (
        self.system.batch_transcript(&preamble),
        multi_stark::pinning::BatchPins::default(),
      )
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
    let retained_flags = self.resolve_retained_flags(
      plan.shards,
      plan.retention,
      schedule.retained,
    )?;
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
  /// unchanged, enforcing [`stark_key::security::check_with_shape`].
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
    stark_key::security::check_with_shape(&commitment, &fri, shape)?;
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
          TraceSource::Generated(Arc::new(gpu::DeviceTrace {
            record: Arc::clone(device),
            circuit: ci,
            base: begin,
            height: max_rows.min(height - begin),
            real_rows: max_rows.min(height - begin),
            rows: None,
          }))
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
    verify(
      &self.system,
      self.parameters.log_blowup,
      &[self.claim(entry, args, output)?],
      proof,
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
    verify_with(
      &self.system,
      self.parameters.log_blowup,
      &[self.claim(entry, args, output)?],
      proof,
      true,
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
              "circuit {index} normalized log height exceeds the 2^26 KZG limit (rows={count}, headroom={headroom})"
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
    let stage1 = self.system.prove_stage_1_streaming(traces);
    let preamble = multi_stark::batch::BatchPreamble {
      headers: vec![stage1.header(&claim_slices)],
      messages,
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
        |_| -> Result<PreparedWitness<Val>, String> {
          unreachable!("shard 0 is retained")
        },
      )
      .map_err(|e| format!("prove_normalized batch_pins failed: {e}"))?;
    let transcript = pinning.absorb(pins.values());
    let [Some(stage1)] = retained else {
      unreachable!("shard 0 is retained");
    };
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
}

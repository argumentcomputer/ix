//! The formal provers behind the aggregate controller: `IxVM::verify_claim`
//! for environment claims and `MultiStark::ix_aggr` for joins and root
//! wraps. The controller decides what runs when; this adapter
//! executes, proves, verifies and encodes one unit of work.
//!
//! A claim's witness is rebuilt from the environment and must reproduce the
//! controller's statement, so every leaf also checks the Rust fold against
//! `ixon`. Aggregation advice comes from [`aggregate_controller::streams`].
use std::{
  collections::HashMap,
  hash::Hash,
  path::{Path, PathBuf},
  sync::{
    Arc, Mutex, OnceLock, PoisonError,
    atomic::{AtomicUsize, Ordering},
  },
  thread::{self, JoinHandle},
  time::Instant,
};

use aggregate_controller::{
  Backend, BackendSlot, ChildProof, ExtraNode, Identity, PrepareFailure,
  ProvenAggregate, ProvenClaim, Run, catalog,
  discharge::BindingSource,
  lanes::{self, cell_workspace},
  plan::PlanOp,
  protocol::{
    ChildKind, WordIdentity, allowed_blob, packed_digest, serialize_claims,
  },
  store::{load_cached, persist_cached},
  streams::{self, Child, IxvmVkMode, Keys, Streams, Transport},
};
use aiur::{
  Execution,
  artifact::Digest,
  field::FieldBackend,
  hints::HintChannels,
  library::advice::AdviceBuilder,
  trace::stark::{
    BatchProof, ShardFeed, fri_parameter_bytes, planning,
    streaming::HostPrepared,
  },
};
use ix_common::address::Address;
use ixon::witness::WitnessRequest;
use multi_stark::p3_field::PrimeField64;
use record_pool::{BudgetError, RecordReservation};
use rustc_hash::FxHashSet;

use crate::{
  Field, PrepFailure,
  protocol::{Kind, Options},
  request::{
    IXVM_ENTRY, LazyAssumedCache, LeafAdvice, bind_advice, leaf_advice,
  },
  system::{ProtocolParameters, Prover, System},
};

pub const AGGR_ENTRY: &str = "MultiStark::ix_aggr";
/// The call namespace of formal entry claims.
const FORMAL_CALL_CHANNEL: u64 = 1;
pub const IXVM_MAGIC: &[u8] = b"IXAIUR2\0";
pub const AGGR_MAGIC: &[u8] = b"IXAGGR2\0";
/// Magic prefix for dynamically linked `ixcc-aiur` batch proofs.
pub const DYNAMIC_MAGIC: &[u8] = b"IXAIURD\0";
/// Default LRU capacity for dynamically registered `ixcc-aiur` circuits per
/// prover backend and per lane.
pub const DEFAULT_DYNAMIC_CACHE_CAPACITY: usize = 16;

type Element = <Field as FieldBackend>::Element;

/// Generalized prover target extending [`ChildKind`] (`Ixvm` / `Aggr`) with
/// dynamically registered `ixcc-aiur` circuits identified by package BLAKE3
/// digest and entrypoint name.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ProverChildKind {
  Ixvm,
  Aggr,
  Dynamic { pkg_digest: Digest, entry: String },
}

impl ProverChildKind {
  pub fn dynamic(pkg_digest: Digest, entry: impl Into<String>) -> Self {
    Self::Dynamic { pkg_digest, entry: entry.into() }
  }

  pub fn magic(&self) -> &'static [u8] {
    match self {
      Self::Ixvm => IXVM_MAGIC,
      Self::Aggr => AGGR_MAGIC,
      Self::Dynamic { .. } => DYNAMIC_MAGIC,
    }
  }

  pub fn label(&self) -> &'static str {
    match self {
      Self::Ixvm => "claim",
      Self::Aggr => "aggregate",
      Self::Dynamic { .. } => "dynamic",
    }
  }
}

impl From<ChildKind> for ProverChildKind {
  fn from(kind: ChildKind) -> Self {
    match kind {
      ChildKind::Ixvm => Self::Ixvm,
      ChildKind::Aggr => Self::Aggr,
    }
  }
}

/// A dynamically proved `ixcc-aiur` batch proof together with its canonical
/// public claim words (`[1, entry_idx, args..., output...]`) and outputs.
#[derive(Clone, Debug)]
pub struct DynamicProof {
  pub kind: ProverChildKind,
  pub raw: Arc<[u8]>,
  pub shards: usize,
  pub claim: Vec<u64>,
  pub output: Vec<u64>,
}

impl DynamicProof {
  fn new(
    pkg_digest: Digest,
    entry: impl Into<String>,
    proof: &BatchProof,
    claim: Vec<u64>,
    output: Vec<u64>,
  ) -> Result<Self, String> {
    let raw = proof.to_bytes().map_err(|e| e.to_string())?;
    Ok(Self {
      kind: ProverChildKind::dynamic(pkg_digest, entry),
      raw: raw.into(),
      shards: proof.proofs.len(),
      claim,
      output,
    })
  }

  /// Encode with [`DYNAMIC_MAGIC`] prefix followed by canonical `BatchProof` bytes.
  pub fn encode(&self) -> Vec<u8> {
    let mut out = Vec::with_capacity(DYNAMIC_MAGIC.len() + self.raw.len());
    out.extend_from_slice(DYNAMIC_MAGIC);
    out.extend_from_slice(&self.raw);
    out
  }

  /// Decode an encoded [`DYNAMIC_MAGIC`] proof payload, enforcing canonical
  /// `BatchProof` serialization.
  pub fn decode(
    pkg_digest: Digest,
    entry: impl Into<String>,
    claim: Vec<u64>,
    output: Vec<u64>,
    bytes: &[u8],
  ) -> Result<Self, String> {
    let raw = bytes
      .strip_prefix(DYNAMIC_MAGIC)
      .ok_or("not a dynamically linked Aiur proof")?;
    let batch = BatchProof::from_bytes(raw).map_err(|e| e.to_string())?;
    if batch.to_bytes().map_err(|e| e.to_string())? != raw {
      return Err("noncanonical or trailing dynamic proof bytes".into());
    }
    Ok(Self {
      kind: ProverChildKind::dynamic(pkg_digest, entry),
      raw: raw.into(),
      shards: batch.proofs.len(),
      claim,
      output,
    })
  }
}

/// Host-prepared execution of a dynamically linked `ixcc-aiur` circuit, ready
/// to prove on a lane sharing the host `RecordPool` and GPU resources.
pub struct DynamicPrepared {
  pub pkg_digest: Digest,
  pub entry: String,
  pub output: Vec<Element>,
  prepared: HostPrepared<Field>,
}

impl DynamicPrepared {
  pub fn record(&self) -> &Execution<Field> {
    self.prepared.record()
  }

  pub fn args(&self) -> &[Element] {
    self.prepared.args()
  }

  pub fn retained_bytes(&self) -> usize {
    self.prepared.retained_bytes()
  }
}

/// Bounded least-recently-used map with O(1) lookup and deterministic eviction
/// of the least recently accessed key when inserting past `capacity`.
#[derive(Debug)]
struct LruCache<K, V> {
  capacity: usize,
  tick: u64,
  entries: HashMap<K, (u64, V)>,
}

impl<K: Eq + Hash + Clone, V> LruCache<K, V> {
  fn new(capacity: usize) -> Result<Self, String> {
    if capacity == 0 {
      return Err("dynamic circuit cache capacity must be positive".into());
    }
    Ok(Self { capacity, tick: 0, entries: HashMap::with_capacity(capacity) })
  }

  fn capacity(&self) -> usize {
    self.capacity
  }

  fn len(&self) -> usize {
    self.entries.len()
  }

  fn is_empty(&self) -> bool {
    self.entries.is_empty()
  }

  fn contains_key(&self, key: &K) -> bool {
    self.entries.contains_key(key)
  }

  fn next_tick(&mut self) -> u64 {
    self.tick = self.tick.wrapping_add(1);
    self.tick
  }

  fn get(&mut self, key: &K) -> Option<&V> {
    if !self.entries.contains_key(key) {
      return None;
    }
    let stamp = self.next_tick();
    let entry = self.entries.get_mut(key)?;
    entry.0 = stamp;
    Some(&entry.1)
  }

  fn insert(&mut self, key: K, value: V) -> Option<(K, V)> {
    let stamp = self.next_tick();
    if let Some(slot) = self.entries.get_mut(&key) {
      slot.0 = stamp;
      slot.1 = value;
      return None;
    }
    let evicted = if self.entries.len() >= self.capacity {
      let oldest = self
        .entries
        .iter()
        .min_by_key(|(_, (t, _))| *t)
        .map(|(k, _)| k.clone());
      oldest.and_then(|k| self.entries.remove(&k).map(|(_, v)| (k, v)))
    } else {
      None
    };
    self.entries.insert(key, (stamp, value));
    evicted
  }

  fn remove(&mut self, key: &K) -> Option<V> {
    self.entries.remove(key).map(|(_, v)| v)
  }
}

/// LRU-bounded registry of dynamically linked `ixcc-aiur` [`System`]s,
/// validating that every registered circuit shares the backend's Protocol v6
/// STARK parameters.
pub struct DynamicCircuitRegistry {
  parameters: ProtocolParameters,
  systems: Mutex<LruCache<Digest, System>>,
}

impl DynamicCircuitRegistry {
  pub fn new(
    parameters: ProtocolParameters,
    capacity: usize,
  ) -> Result<Self, String> {
    Ok(Self { parameters, systems: Mutex::new(LruCache::new(capacity)?) })
  }

  pub fn parameters(&self) -> ProtocolParameters {
    self.parameters
  }

  pub fn capacity(&self) -> usize {
    self.systems.lock().map_or(0, |guard| guard.capacity())
  }

  pub fn len(&self) -> usize {
    self.systems.lock().map_or(0, |guard| guard.len())
  }

  pub fn is_empty(&self) -> bool {
    self.systems.lock().map_or(true, |guard| guard.is_empty())
  }

  pub fn contains(&self, pkg_digest: Digest) -> Result<bool, String> {
    let guard = self
      .systems
      .lock()
      .map_err(|e| format!("dynamic circuit registry lock poisoned: {e}"))?;
    Ok(guard.contains_key(&pkg_digest))
  }

  /// Register a prepared `ixcc-aiur` [`System`] under its package BLAKE3
  /// digest, rejecting systems with mismatched STARK parameters.
  pub fn register(&self, system: System) -> Result<Digest, String> {
    if system.parameters() != self.parameters {
      return Err(
        "dynamic circuit uses different STARK parameters than the prover backend"
          .into(),
      );
    }
    let digest = Digest(*system.program().identity());
    let evicted = {
      let mut guard = self
        .systems
        .lock()
        .map_err(|e| format!("dynamic circuit registry lock poisoned: {e}"))?;
      guard.insert(digest, system)
    };
    drop(evicted);
    Ok(digest)
  }

  /// Fetch a registered dynamic [`System`] by package digest, refreshing its
  /// LRU recency.
  pub fn get(&self, pkg_digest: Digest) -> Result<System, String> {
    let mut guard = self
      .systems
      .lock()
      .map_err(|e| format!("dynamic circuit registry lock poisoned: {e}"))?;
    guard
      .get(&pkg_digest)
      .cloned()
      .ok_or_else(|| format!("dynamic circuit {pkg_digest} is not registered"))
  }

  /// Remove a registered dynamic [`System`], returning whether it was present.
  pub fn remove(&self, pkg_digest: Digest) -> Result<bool, String> {
    let removed = {
      let mut guard = self
        .systems
        .lock()
        .map_err(|e| format!("dynamic circuit registry lock poisoned: {e}"))?;
      guard.remove(&pkg_digest)
    };
    Ok(removed.is_some())
  }

  /// Verify a [`DynamicProof`] against the registered system's verifying
  /// backend and public claim words `[1, entry_idx, args..., output...]`.
  pub fn verify(
    &self,
    pkg_digest: Digest,
    entry: &str,
    args: &[u64],
    output: &[u64],
    proof: &DynamicProof,
  ) -> Result<(), String> {
    let expected_kind = ProverChildKind::dynamic(pkg_digest, entry);
    if proof.kind != expected_kind {
      return Err("dynamic proof target mismatch".into());
    }
    let system = self.get(pkg_digest)?;
    let field = system.program().checked().field();
    let decoded_args = field.decode(args)?;
    let decoded_output = field.decode(output)?;
    let expected_claim: Vec<u64> = system
      .verifier()
      .claim(entry, &decoded_args, &decoded_output)?
      .iter()
      .map(PrimeField64::as_canonical_u64)
      .collect();
    if proof.claim != expected_claim {
      return Err("dynamic proof public claim words mismatch".into());
    }
    if proof.output != output {
      return Err("dynamic proof output words mismatch".into());
    }
    let batch =
      BatchProof::from_bytes(&proof.raw).map_err(|e| e.to_string())?;
    if batch.to_bytes().map_err(|e| e.to_string())? != *proof.raw {
      return Err("noncanonical or trailing dynamic proof bytes".into());
    }
    system.verifier().verify_batch(
      entry,
      &decoded_args,
      &decoded_output,
      &batch,
    )
  }
}

/// Per-lane LRU-bounded cache of device-placed dynamic [`Prover`] backends,
/// lazily instantiated on the lane's device and sharing its thread pool and
/// shard feed.
pub struct DynamicProverCache {
  device: Option<i32>,
  provers: Mutex<LruCache<Digest, Arc<Prover>>>,
}

impl DynamicProverCache {
  pub fn new(device: Option<i32>, capacity: usize) -> Result<Self, String> {
    Ok(Self { device, provers: Mutex::new(LruCache::new(capacity)?) })
  }

  pub fn capacity(&self) -> usize {
    self.provers.lock().map_or(0, |guard| guard.capacity())
  }

  pub fn len(&self) -> usize {
    self.provers.lock().map_or(0, |guard| guard.len())
  }

  pub fn is_empty(&self) -> bool {
    self.provers.lock().map_or(true, |guard| guard.is_empty())
  }

  pub fn contains(&self, pkg_digest: Digest) -> Result<bool, String> {
    let guard = self
      .provers
      .lock()
      .map_err(|e| format!("dynamic prover cache lock poisoned: {e}"))?;
    Ok(guard.contains_key(&pkg_digest))
  }

  /// Return the cached [`Prover`] for `system` on this lane's device, building
  /// it outside the lock on a cache miss and evicting the least recently used
  /// prover if full.
  pub(crate) fn prover_for(
    &self,
    system: &System,
  ) -> Result<Arc<Prover>, String> {
    let digest = Digest(*system.program().identity());
    {
      let mut guard = self
        .provers
        .lock()
        .map_err(|e| format!("dynamic prover cache lock poisoned: {e}"))?;
      if let Some(prover) = guard.get(&digest) {
        return Ok(Arc::clone(prover));
      }
    }
    let built = Arc::new(system.prover(self.device)?);
    let (selected, evicted) = {
      let mut guard = self
        .provers
        .lock()
        .map_err(|e| format!("dynamic prover cache lock poisoned: {e}"))?;
      if let Some(existing) = guard.get(&digest) {
        (Arc::clone(existing), None)
      } else {
        let evicted = guard.insert(digest, Arc::clone(&built));
        (built, evicted)
      }
    };
    drop(evicted);
    Ok(selected)
  }

  pub fn remove(&self, pkg_digest: Digest) -> Result<bool, String> {
    let removed = {
      let mut guard = self
        .provers
        .lock()
        .map_err(|e| format!("dynamic prover cache lock poisoned: {e}"))?;
      guard.remove(&pkg_digest)
    };
    Ok(removed.is_some())
  }
}

/// Register the default `ixcc-aiur` hint providers (`u32`, `u64`,
/// `ixcc.divmod`, `ixcc.divmod64`) on `field`.
pub fn default_ixcc_hints(
  field: Field,
) -> Result<HintChannels<Element>, String> {
  let mut channels = HintChannels::new();
  aiur::library::u32::register(&mut channels, field)?;
  aiur::library::u64::register(&mut channels, field)?;
  aiur::library::ixcc::register(&mut channels, field)?;
  Ok(channels)
}

fn dynamic_cache_capacity() -> Result<usize, String> {
  match std::env::var("IX_PROVER_DYNAMIC_CACHE_SIZE") {
    Ok(value) => {
      value.parse::<usize>().ok().filter(|&n| n > 0).ok_or_else(|| {
        "IX_PROVER_DYNAMIC_CACHE_SIZE must be a positive integer".to_owned()
      })
    },
    Err(std::env::VarError::NotPresent) => Ok(DEFAULT_DYNAMIC_CACHE_CAPACITY),
    Err(error) => Err(format!("IX_PROVER_DYNAMIC_CACHE_SIZE: {error}")),
  }
}

/// A formal proof as the controller holds it: raw `BatchProof` bytes, the
/// system that proves it, and its trace-shard count.
#[derive(Clone)]
pub struct FormalProof {
  pub kind: ChildKind,
  pub raw: Arc<[u8]>,
  pub shards: usize,
}

impl FormalProof {
  fn new(kind: ChildKind, proof: &BatchProof) -> Result<Self, String> {
    let raw = proof.to_bytes().map_err(|e| e.to_string())?;
    Ok(Self { kind, raw: raw.into(), shards: proof.proofs.len() })
  }
}

fn magic(kind: ChildKind) -> &'static [u8] {
  match kind {
    ChildKind::Ixvm => IXVM_MAGIC,
    ChildKind::Aggr => AGGR_MAGIC,
  }
}

fn index(kind: ChildKind) -> usize {
  match kind {
    ChildKind::Ixvm => 0,
    ChildKind::Aggr => 1,
  }
}

/// The run as `ix prove --lanes` configures it.
pub struct LaneConfig {
  pub manifest: PathBuf,
  pub lanes: usize,
  /// The first lane's CUDA device; `None` proves on the CPU.
  pub device: Option<i32>,
  /// Zero detects the host's allowance.
  pub max_ram_bytes: usize,
  /// A cap on executions per lane; zero leaves memory admission to decide,
  /// on the cores divided among the lanes.
  pub exec_jobs: usize,
  pub structural_above: usize,
  pub use_cache: bool,
  pub use_index: bool,
  pub fresh: bool,
  pub out_manifest: Option<PathBuf>,
  /// Prove the claims only, without joins or a root.
  pub claims_only: bool,
  /// With `claims_only`, the shard ids to prove; every claim otherwise.
  pub select: Option<Vec<u32>>,
  /// Claims assume their role binding meets the specifications instead of
  /// validating it.
  pub assume_binding: bool,
  /// The store address of a proof of the environment's `Binding` claim:
  /// the claims assume their binding and the root discharges it.
  pub binding_proof: Option<Address>,
  /// Planner options of every proof; the device and RAM budget are the
  /// lane's.
  pub options: Options,
}

/// What a lane run proved: the verified root and the trace shards of the claim
/// proofs the run made (claims reused from the index or cache count none), or
/// with `claims_only` each proven claim's shard id and proof address.
pub enum LaneResult {
  Root(Address, usize),
  Claims(Vec<(u32, Address)>),
}

enum ProverInitState {
  Idle,
  Spawning(JoinHandle<Result<Prover, String>>),
  Taken,
}

/// A lane-owned proving backend initialized either lazily on first use or
/// asynchronously on a background thread so GPU setup overlaps with CPU
/// execution.
struct DeferredProver {
  lane: usize,
  kind: ChildKind,
  system: System,
  device: Option<i32>,
  cell: OnceLock<Result<Prover, String>>,
  init: Mutex<ProverInitState>,
}

impl DeferredProver {
  fn build_for(
    lane: usize,
    system: &System,
    device: Option<i32>,
  ) -> Result<Prover, String> {
    system.prover(device).map_err(|e| format!("lane {lane}: {e}"))
  }

  fn spawn_thread(
    lane: usize,
    kind: ChildKind,
    system: System,
    device: Option<i32>,
  ) -> Result<JoinHandle<Result<Prover, String>>, String> {
    let tag = match kind {
      ChildKind::Ixvm => "ixvm",
      ChildKind::Aggr => "aggr",
    };
    thread::Builder::new()
      .name(format!("prover-init-{tag}-{lane}"))
      .spawn(move || Self::build_for(lane, &system, device))
      .map_err(|e| {
        format!("lane {lane}: failed to spawn {tag} prover init thread: {e}")
      })
  }

  fn spawn_background(
    lane: usize,
    kind: ChildKind,
    system: System,
    device: Option<i32>,
  ) -> Result<Self, String> {
    let handle = Self::spawn_thread(lane, kind, system.clone(), device)?;
    Ok(Self {
      lane,
      kind,
      system,
      device,
      cell: OnceLock::new(),
      init: Mutex::new(ProverInitState::Spawning(handle)),
    })
  }

  fn lazy(
    lane: usize,
    kind: ChildKind,
    system: System,
    device: Option<i32>,
  ) -> Self {
    Self {
      lane,
      kind,
      system,
      device,
      cell: OnceLock::new(),
      init: Mutex::new(ProverInitState::Idle),
    }
  }

  /// Start background initialization if this prover is still idle.
  fn warm(&self) {
    if self.cell.get().is_some() {
      return;
    }
    let mut guard = self.init.lock().unwrap_or_else(PoisonError::into_inner);
    if !matches!(*guard, ProverInitState::Idle) || self.cell.get().is_some() {
      return;
    }
    if let Ok(handle) =
      Self::spawn_thread(self.lane, self.kind, self.system.clone(), self.device)
    {
      *guard = ProverInitState::Spawning(handle);
    }
  }

  fn get(&self) -> Result<&Prover, String> {
    let result = self.cell.get_or_init(|| {
      let t_wait = Instant::now();
      let state = {
        let mut guard =
          self.init.lock().unwrap_or_else(PoisonError::into_inner);
        std::mem::replace(&mut *guard, ProverInitState::Taken)
      };
      let (mode, res) = match state {
        ProverInitState::Spawning(handle) => {
          let res = match handle.join() {
            Ok(res) => res,
            Err(_panic) => Err(format!(
              "lane {}: {} prover initialization thread panicked",
              self.lane,
              ProverChildKind::from(self.kind).label(),
            )),
          };
          ("overlapped", res)
        },
        ProverInitState::Idle | ProverInitState::Taken => {
          ("on-demand", Self::build_for(self.lane, &self.system, self.device))
        },
      };
      if res.is_ok() {
        eprintln!(
          "[lanes] lane {} {} prover ready ({mode}, wait {:.1}ms)",
          self.lane,
          ProverChildKind::from(self.kind).label(),
          t_wait.elapsed().as_secs_f64() * 1_000.0,
        );
      }
      res
    });
    result.as_ref().map_err(Clone::clone)
  }
}

impl Drop for DeferredProver {
  fn drop(&mut self) {
    let state = {
      let mut guard = self.init.lock().unwrap_or_else(PoisonError::into_inner);
      std::mem::replace(&mut *guard, ProverInitState::Taken)
    };
    if let ProverInitState::Spawning(handle) = state {
      let _ = handle.join();
    }
  }
}

fn validate_lane_device(
  lane: usize,
  device: Option<i32>,
) -> Result<(), String> {
  if device.is_some_and(|d| d < 0) {
    return Err(format!("lane {lane}: negative CUDA device"));
  }
  #[cfg(not(feature = "cuda"))]
  if device.is_some() {
    return Err(format!(
      "lane {lane}: GPU device requested from a CPU build; build with the cuda feature"
    ));
  }
  Ok(())
}

/// One resident prover per fixed system (`Ixvm`, `Aggr`) on one device, an
/// LRU-bounded cache of dynamically linked `ixcc-aiur` provers sharing that
/// same device, the threads it proves on, and as many that build its next
/// trace shard meanwhile.
pub struct Lane {
  provers: [DeferredProver; 2],
  dynamic_provers: DynamicProverCache,
  pool: rayon::ThreadPool,
  feed: ShardFeed,
  device: Option<i32>,
}

impl Lane {
  fn prover(&self, kind: ChildKind) -> Result<&Prover, String> {
    self.provers[index(kind)].get()
  }

  fn warm_prover(&self, kind: ChildKind) {
    self.provers[index(kind)].warm();
  }

  /// Wait for `Ixvm` prover readiness, then start background `Aggr`
  /// initialization so it overlaps with leaf proving instead of stalling the
  /// first join on this lane.
  fn ensure_ixvm_and_warm_aggr(&self) -> Result<&Prover, String> {
    let prover = self.prover(ChildKind::Ixvm)?;
    self.warm_prover(ChildKind::Aggr);
    Ok(prover)
  }

  /// The lane's per-device LRU cache of dynamic `ixcc-aiur` provers.
  pub fn dynamic_prover_cache(&self) -> &DynamicProverCache {
    &self.dynamic_provers
  }

  /// Number of dynamic provers currently resident in this lane's LRU cache.
  pub fn dynamic_prover_count(&self) -> usize {
    self.dynamic_provers.len()
  }

  /// CUDA device bound to this lane, or `None` for CPU proving.
  pub fn device(&self) -> Option<i32> {
    self.device
  }
}

/// Select the `kind = 0` (`IxVM`) verifying-key advice mode for an aggregation
/// system, failing closed if a fixed-`IxVM`-VK aggregation artifact was compiled
/// for a different `IxVM` verifying key than `ixvm_key`.
pub(crate) fn select_ixvm_vk_mode(
  ixvm_key: &[u8],
  fixed_ixvm_key: Option<&crate::fixed_ixvm_key::FixedIxvmKeyInfo>,
) -> Result<IxvmVkMode, String> {
  if let Some(fixed) = fixed_ixvm_key {
    fixed.verify_against_vk(ixvm_key)?;
    Ok(IxvmVkMode::FixedInCircuit)
  } else {
    Ok(IxvmVkMode::Dynamic)
  }
}

/// The formal backend over the IxVM and aggregation systems the command
/// selected, together with an LRU-bounded dynamic circuit registry for
/// `ixcc-aiur` accelerator packages. Verification and keys come from the
/// shared systems; each lane builds its own proving backends on its device.
pub struct Formal {
  systems: [System; 2],
  ixvm_vk_mode: IxvmVkMode,
  eager_prover: ChildKind,
  dynamic: DynamicCircuitRegistry,
  identity: WordIdentity,
  options: Options,
  device: Option<i32>,
  shared_devices: bool,
  threads_per_prover: usize,
  workspace: usize,
  /// Optional claim-digest-keyed Channel-8 lazy-assumed allowlist cache
  /// loaded from `IX_LAZY_ASSUMED_CACHE` (0 TCB; circuit fails closed).
  lazy_assumed_cache: Option<Arc<LazyAssumedCache>>,
  /// Trace shards of every claim proof this backend made.
  claim_trace_shards: AtomicUsize,
}

impl Formal {
  pub fn new(
    ixvm: &System,
    aggr: &System,
    lanes: usize,
    device: Option<i32>,
    options: Options,
  ) -> Result<Self, String> {
    options.validate()?;
    if ixvm.parameters() != aggr.parameters() {
      return Err(
        "the IxVM and aggregation systems use different STARK parameters"
          .into(),
      );
    }
    let ixvm_vk_mode = select_ixvm_vk_mode(ixvm.key(), aggr.fixed_ixvm_key())?;
    if let Some(fixed) = aggr.fixed_ixvm_key() {
      eprintln!(
        "[lanes] fixed kind=0 IxVM VK aggregation enabled (vk_digest={}, circuits={}, nodes={}, lookups={})",
        fixed.vk_digest_hex(),
        fixed.circuit_count,
        fixed.node_count,
        fixed.lookup_count,
      );
    }
    let function_index = |system: &System, entry, arity| {
      let identity = system.identity(entry, arity)?;
      if identity.call_channel != FORMAL_CALL_CHANNEL {
        return Err("claim lacks its call namespace".to_owned());
      }
      Ok(identity.function_index)
    };
    let ixvm_index = function_index(ixvm, IXVM_ENTRY, 8)?;
    let aggr_index = function_index(aggr, AGGR_ENTRY, 16)?;
    let identity = WordIdentity::new(
      FORMAL_CALL_CHANNEL,
      ixvm.key(),
      ixvm_index,
      aggr.key(),
      aggr_index,
      fri_parameter_bytes(ixvm.parameters().into()),
    );
    let workspace = match std::env::var("AIUR_HOST_WORKSPACE_BYTES") {
      Ok(value) => value
        .parse::<usize>()
        .ok()
        .filter(|&n| n > 0)
        .ok_or("AIUR_HOST_WORKSPACE_BYTES must be a positive integer")?,
      Err(std::env::VarError::NotPresent) => {
        let cells = usize::try_from(planning::configured_cells()?)
          .map_err(|e| e.to_string())?;
        cell_workspace(cells).ok_or("prover workspace budget overflow")?
      },
      Err(error) => return Err(format!("AIUR_HOST_WORKSPACE_BYTES: {error}")),
    };
    let cores = thread::available_parallelism().map_or(1, usize::from);
    let dynamic_capacity = dynamic_cache_capacity()?;
    let dynamic =
      DynamicCircuitRegistry::new(ixvm.parameters(), dynamic_capacity)?;
    let lazy_assumed_cache = match std::env::var("IX_LAZY_ASSUMED_CACHE") {
      Ok(path) if !path.is_empty() => {
        let cache = LazyAssumedCache::load(Path::new(&path))?;
        eprintln!(
          "[lanes] loaded Channel-8 lazy-assumed cache from {path} ({} claim(s); 0 TCB)",
          cache.len()
        );
        Some(Arc::new(cache))
      },
      Ok(_) | Err(std::env::VarError::NotPresent) => None,
      Err(error) => return Err(format!("IX_LAZY_ASSUMED_CACHE: {error}")),
    };
    ixvm::register_compiled_trace();
    Ok(Self {
      systems: [ixvm.clone(), aggr.clone()],
      ixvm_vk_mode,
      eager_prover: ChildKind::Ixvm,
      dynamic,
      identity,
      options,
      device,
      shared_devices: std::env::var("IX_PROVER_SHARED_DEVICES").as_deref()
        == Ok("1"),
      threads_per_prover: (cores / lanes.max(1)).max(1),
      workspace,
      lazy_assumed_cache,
      claim_trace_shards: AtomicUsize::new(0),
    })
  }

  /// How `kind = 0` (`IxVM`) verifying keys are supplied to `ix_aggr`
  /// ([`IxvmVkMode::FixedInCircuit`] when the aggregation artifact bakes the
  /// `IxVM` VK into `FixedIxvmKey` tables, [`IxvmVkMode::Dynamic`] otherwise).
  pub fn ixvm_vk_mode(&self) -> IxvmVkMode {
    self.ixvm_vk_mode
  }

  /// Select which fixed system (`Ixvm` or `Aggr`) is warmed on a background
  /// thread when lanes are created; the other system stays lazy until first
  /// needed (e.g. `Aggr` stays lazy during claim-only runs and warms in the
  /// background when aggregation begins).
  pub fn with_eager_prover(mut self, kind: ChildKind) -> Self {
    self.eager_prover = kind;
    self
  }

  /// Configure the LRU capacity for both the backend's dynamic [`System`]
  /// registry and each lane's dynamic [`Prover`] cache.
  pub fn with_dynamic_capacity(
    mut self,
    capacity: usize,
  ) -> Result<Self, String> {
    self.dynamic =
      DynamicCircuitRegistry::new(self.systems[0].parameters(), capacity)?;
    Ok(self)
  }

  /// Access the LRU-bounded dynamic `ixcc-aiur` circuit registry.
  pub fn dynamic_registry(&self) -> &DynamicCircuitRegistry {
    &self.dynamic
  }

  /// Register a prepared `ixcc-aiur` [`System`] under its package BLAKE3
  /// digest, enforcing matching Protocol v6 STARK parameters.
  pub fn register_dynamic_system(
    &self,
    system: System,
  ) -> Result<Digest, String> {
    self.dynamic.register(system)
  }

  /// Look up a registered dynamic [`System`] by package BLAKE3 digest.
  pub fn dynamic_system(&self, pkg_digest: Digest) -> Result<System, String> {
    self.dynamic.get(pkg_digest)
  }

  /// Remove a dynamic [`System`] from the registry.
  pub fn unregister_dynamic_system(
    &self,
    pkg_digest: Digest,
  ) -> Result<bool, String> {
    self.dynamic.remove(pkg_digest)
  }

  /// Execute and host-prepare a dynamically registered `ixcc-aiur` circuit,
  /// charging its execution record and host-preparation metadata to the shared
  /// `RecordPool` reservation.
  pub fn execute_dynamic(
    &self,
    lane: &Lane,
    pkg_digest: Digest,
    entry: &str,
    args: &[u64],
    channels: &HintChannels<Element>,
    reservation: &RecordReservation,
  ) -> Result<DynamicPrepared, PrepareFailure> {
    let options = self.lane_options(lane, false, self.workspace);
    self.dynamic.execute_prepared(
      &lane.dynamic_provers,
      pkg_digest,
      entry,
      args,
      channels,
      &options,
      reservation,
    )
  }

  /// Prove a host-prepared dynamic `ixcc-aiur` execution on `lane`, sharing
  /// `lane`'s device, thread pool, shard feed, and host workspace budget.
  pub fn prove_dynamic_prepared(
    &self,
    lane: &Lane,
    prepared: &DynamicPrepared,
  ) -> Result<DynamicProof, String> {
    let options = self.lane_options(lane, false, self.workspace);
    self.dynamic.prove_prepared(
      &lane.dynamic_provers,
      &lane.pool,
      &lane.feed,
      prepared,
      &options,
      false,
      self.workspace,
    )
  }

  /// Execute, host-prepare, and batch-prove a dynamically registered
  /// `ixcc-aiur` circuit on `lane`, sharing `reservation` (`RecordPool`) and
  /// `lane`'s device / thread-pool resources.
  pub fn prove_dynamic(
    &self,
    lane: &Lane,
    pkg_digest: Digest,
    entry: &str,
    args: &[u64],
    channels: &HintChannels<Element>,
    reservation: &RecordReservation,
  ) -> Result<DynamicProof, String> {
    let options = self.lane_options(lane, false, self.workspace);
    self.dynamic.prove(
      &lane.dynamic_provers,
      &lane.pool,
      &lane.feed,
      pkg_digest,
      entry,
      args,
      channels,
      &options,
      self.workspace,
      reservation,
    )
  }

  /// Verify a dynamically proved `ixcc-aiur` batch proof against the
  /// registered [`System`] for `pkg_digest`.
  pub fn verify_dynamic(
    &self,
    pkg_digest: Digest,
    entry: &str,
    args: &[u64],
    output: &[u64],
    proof: &DynamicProof,
  ) -> Result<(), String> {
    self.dynamic.verify(pkg_digest, entry, args, output, proof)
  }

  fn keys(&self) -> Keys<'_> {
    Keys {
      allowed: &self.identity.allowed,
      ixvm: self.systems[0].key(),
      aggr: self.systems[1].key(),
    }
  }

  /// `Aggr.pubInput`: the packed digests of the identity blob and of the
  /// output statement.
  fn public_input(&self, statement: &[u8]) -> Vec<u64> {
    let mut args = packed_digest(&self.identity.allowed);
    args.extend(packed_digest(statement));
    args
  }

  /// Executes `ix_aggr` over `streams`, charged to `reservation`.
  fn execute_streams(
    &self,
    streams: &Streams<'_>,
    args: &[u64],
    reservation: &RecordReservation,
  ) -> Result<(Vec<Element>, Execution<Field>), PrepareFailure> {
    execute_aggr_streams(&self.systems[1], streams, args, reservation)
  }

  fn execute_bound(
    &self,
    artifact: usize,
    bound: crate::request::Bound<'_>,
    reservation: &RecordReservation,
  ) -> Result<(Vec<Element>, Execution<Field>), PrepareFailure> {
    execute_bound_on(&self.systems[artifact], bound, reservation)
  }

  /// Planner options of a proof on `lane` within a `workspace`-byte host
  /// budget, as one trace shard when `single_shard`.
  fn lane_options(
    &self,
    lane: &Lane,
    single_shard: bool,
    workspace: usize,
  ) -> Options {
    let mut options = self.options.clone();
    options.device = lane.device;
    options.single_shard = single_shard;
    let budget = workspace as u64;
    options.max_ram_bytes =
      Some(options.max_ram_bytes.unwrap_or(budget).min(budget));
    options
  }

  /// The host-only preparation of `record` for proving `entry(args)` with
  /// `lane`'s `kind` prover under `options`, charged to `reservation` when
  /// given. Needs no device, so an executor runs it before the record waits
  /// for a lane.
  ///
  /// Host depth range counts leave out the circuits the device populates,
  /// which planning decides: a device record that does not fit at the host
  /// layout falls back to host population. Planning here as the prover
  /// will makes that decision before the counts, and since it depends only
  /// on the record, the options and the device's total memory, the prover's
  /// own planning repeats it; if it ever differs, the prover recounts.
  #[allow(clippy::too_many_arguments)]
  fn prepare_host(
    &self,
    lane: &Lane,
    kind: ChildKind,
    record: Execution<Field>,
    entry: &str,
    args: &[Element],
    options: &Options,
    reservation: Option<&RecordReservation>,
  ) -> Result<HostPrepared<Field>, PrepareFailure> {
    let prover = lane.prover(kind).map_err(PrepareFailure::Other)?;
    prepare_host_with(prover, record, entry, args, options, reservation)
  }

  /// Prepares `record` on `lane` and proves it there, for records executed
  /// on the lane's own thread.
  #[allow(clippy::too_many_arguments)]
  fn prove_record(
    &self,
    lane: &Lane,
    kind: ChildKind,
    record: Execution<Field>,
    entry: &str,
    args: &[Element],
    single_shard: bool,
    workspace: usize,
  ) -> Result<FormalProof, String> {
    let options = self.lane_options(lane, single_shard, workspace);
    let prepared = lane.pool.install(|| {
      self.prepare_host(lane, kind, record, entry, args, &options, None)
    })?;
    self.prove_within(lane, kind, &prepared, single_shard, workspace)
  }

  /// Plans `prepared` within the lane workspace and proves it on `lane`.
  fn prove(
    &self,
    lane: &Lane,
    kind: ChildKind,
    prepared: &HostPrepared<Field>,
  ) -> Result<FormalProof, String> {
    self.prove_within_mode(lane, kind, prepared, false, self.workspace, true)
  }

  /// [`Self::prove`] without trailing inline `verify_batch`, so callers can
  /// offload CPU verification onto a background worker off the GPU lane.
  fn prove_unverified(
    &self,
    lane: &Lane,
    kind: ChildKind,
    prepared: &HostPrepared<Field>,
  ) -> Result<FormalProof, String> {
    self.prove_within_mode(lane, kind, prepared, false, self.workspace, false)
  }

  /// [`Self::prove`] within a `workspace`-byte host budget, as one trace
  /// shard when `single_shard` (see `planning::Options::single_shard`).
  fn prove_within(
    &self,
    lane: &Lane,
    kind: ChildKind,
    prepared: &HostPrepared<Field>,
    single_shard: bool,
    workspace: usize,
  ) -> Result<FormalProof, String> {
    self.prove_within_mode(lane, kind, prepared, single_shard, workspace, true)
  }

  fn prove_within_mode(
    &self,
    lane: &Lane,
    kind: ChildKind,
    prepared: &HostPrepared<Field>,
    single_shard: bool,
    workspace: usize,
    verify: bool,
  ) -> Result<FormalProof, String> {
    let prover = lane.prover(kind)?;
    let options = self.lane_options(lane, single_shard, workspace);
    let proof = prove_prepared_with_verify(
      prover,
      &lane.pool,
      &lane.feed,
      ProverChildKind::from(kind).label(),
      prepared,
      &[],
      &options,
      single_shard,
      workspace,
      verify,
    )?;
    if matches!(kind, ChildKind::Ixvm) {
      self.claim_trace_shards.fetch_add(proof.proofs.len(), Ordering::Relaxed);
    }
    FormalProof::new(kind, &proof)
  }
}

fn execute_bound_on(
  system: &System,
  bound: crate::request::Bound<'_>,
  reservation: &RecordReservation,
) -> Result<(Vec<Element>, Execution<Field>), PrepareFailure> {
  let (record, _) = system.program().executor().execute(
    &bound.hints,
    &bound.entry,
    bound.args.clone(),
    reservation,
  );
  let record = record.map_err(|error| match error.resource {
    Some(budget) => resource(budget),
    None => PrepareFailure::Other(format!("execution failed: {error}")),
  })?;
  if !record.output.is_empty() {
    return Err("verifier returned a value".into());
  }
  let args = bound.args.clone();
  let charged = bound.charged;
  drop(bound);
  reservation.release(charged);
  Ok((args, record))
}

fn execute_aggr_streams(
  aggr: &System,
  streams: &Streams<'_>,
  args: &[u64],
  reservation: &RecordReservation,
) -> Result<(Vec<Element>, Execution<Field>), PrepareFailure> {
  let program = aggr.program().checked();
  let mut builder = AdviceBuilder::new(program.field())?;
  for (channel, key, payload) in streams.entries() {
    builder.push_bytes(*channel, key, payload)?;
  }
  let advice = builder.finish();
  reservation.reserve(advice.retained_bytes().total()).map_err(resource)?;
  let bound = bind_advice(
    program,
    aggr.program().prepared_advice(),
    None,
    Kind::Recursion,
    AGGR_ENTRY.to_owned(),
    args,
    &advice,
    reservation,
    serde_json::Map::new(),
  )
  .map_err(prep_failure)?;
  drop(advice);
  execute_bound_on(aggr, bound, reservation)
}

fn prepare_host_with(
  prover: &Prover,
  record: Execution<Field>,
  entry: &str,
  args: &[Element],
  options: &Options,
  reservation: Option<&RecordReservation>,
) -> Result<HostPrepared<Field>, PrepareFailure> {
  let t0 = Instant::now();
  // A planning error surfaces when the prover plans the record again.
  let _ = prover.plan_record(&record, options, 0);
  let prepared = prover.prepare_host(record, entry, args)?;
  if let Some(reservation) = reservation {
    reservation.reserve(prepared.retained_bytes()).map_err(resource)?;
  }
  eprintln!(
    "[lanes] prepare_host {entry}: {:.1}ms (retained {} B)",
    t0.elapsed().as_secs_f64() * 1_000.0,
    prepared.retained_bytes(),
  );
  Ok(prepared)
}

#[allow(clippy::too_many_arguments)]
fn prove_prepared_with(
  prover: &Prover,
  pool: &rayon::ThreadPool,
  feed: &ShardFeed,
  label: &str,
  prepared: &HostPrepared<Field>,
  output: &[Element],
  options: &Options,
  single_shard: bool,
  workspace: usize,
) -> Result<BatchProof, String> {
  prove_prepared_with_verify(
    prover,
    pool,
    feed,
    label,
    prepared,
    output,
    options,
    single_shard,
    workspace,
    true,
  )
}

#[allow(clippy::too_many_arguments)]
fn prove_prepared_with_verify(
  prover: &Prover,
  pool: &rayon::ThreadPool,
  feed: &ShardFeed,
  label: &str,
  prepared: &HostPrepared<Field>,
  output: &[Element],
  options: &Options,
  single_shard: bool,
  workspace: usize,
  verify: bool,
) -> Result<BatchProof, String> {
  let record = prepared.record();
  let budget = workspace as u64;
  let batch = prover.plan_record(record, options, 0)?;
  if single_shard {
    eprintln!(
      "[lanes] final root wrap: one trace shard of {} cells, predicted \
       device peak {} B, host peak {} of {budget} B",
      batch.shard_cells, batch.device_peak_bytes, batch.proving_peak_bytes
    );
  }
  if !batch.fits {
    return Err(format!(
      "no trace-shard plan fits the {budget}-byte lane workspace \
       (generation peak {}, proving peak {}); raise --max-ram or \
       AIUR_HOST_WORKSPACE_BYTES",
      batch.generation_peak_bytes, batch.proving_peak_bytes
    ));
  }
  let layout = batch
    .layout
    .as_ref()
    .ok_or("the proving plan has no incremental layout")?;
  let run = pool.install(|| {
    if verify {
      prover.prove_prepared(
        prepared,
        output,
        layout,
        batch.retention(),
        batch.pipelined.then_some(feed),
      )
    } else {
      prover.prove_prepared_unverified(
        prepared,
        output,
        layout,
        batch.retention(),
        batch.pipelined.then_some(feed),
      )
    }
  })?;
  let circuits = prover.statistics();
  let mut total_cells = 0u64;
  let mut active_circuits = 0usize;
  for shard in &layout.shards {
    for (slice, circuit) in shard.circuits.iter().zip(&circuits) {
      if slice.height > 0 {
        active_circuits += 1;
        let width = circuit.stage1_width
          + circuit.stage2_width
          + 3 * circuit.quotient_degree;
        let h = u64::try_from(slice.height).unwrap_or(u64::MAX);
        let w = u64::try_from(width).unwrap_or(u64::MAX);
        total_cells = total_cells.saturating_add(h.saturating_mul(w));
      }
    }
  }
  let verify_note = if verify {
    format!("batch_verify_s {:.3}s", run.verify_seconds)
  } else {
    "verify offloaded".to_string()
  };
  eprintln!(
    "[lanes] {label} proof: {} trace shards, trace {:.1}s, proving {:.1}s, population stall {:.1}s{}, {verify_note}, total_cells {total_cells}, active_circuits {active_circuits}, planned {} cells and {} rows/shard, device peak {} B",
    run.proof.proofs.len(),
    run.trace_seconds,
    run.proving_seconds,
    run.population.stall_seconds,
    if run.population.pipelined { ", pipelined" } else { "" },
    batch.shard_cells,
    batch.max_rows,
    batch.device_peak_bytes,
  );
  if std::env::var_os("AIUR_POPULATION_REPORT").is_some() {
    let population = &run.population;
    let rounds: Vec<String> = population
      .rounds
      .iter()
      .map(|r| {
        format!(
          "round {}: wall {:.1}s, allocation {:.1}s, fill {:.1}s, lookups {:.1}s",
          r.round,
          r.wall_seconds,
          r.allocation_seconds,
          r.fill_seconds,
          r.lookup_seconds
        )
      })
      .collect();
    eprintln!(
      "[lanes]   population: preparation {:.1}s; {}",
      population.preparation_seconds,
      rounds.join("; ")
    );
    for circuit in population.top_circuits.iter().take(8) {
      eprintln!(
        "[lanes]   {}: {:.1}s (allocation {:.1}s, fill {:.1}s), {} real rows, {} padded cells",
        circuit.circuit,
        circuit.seconds,
        circuit.allocation_seconds,
        circuit.fill_seconds,
        circuit.real_rows,
        circuit.padded_cells
      );
    }
  }
  Ok(run.proof)
}

impl DynamicCircuitRegistry {
  /// Execute and host-prepare a dynamically registered `ixcc-aiur` circuit,
  /// charging both execution and host-prep memory to `reservation`.
  #[allow(clippy::too_many_arguments)]
  pub fn execute_prepared(
    &self,
    cache: &DynamicProverCache,
    pkg_digest: Digest,
    entry: &str,
    args: &[u64],
    channels: &HintChannels<Element>,
    options: &Options,
    reservation: &RecordReservation,
  ) -> Result<DynamicPrepared, PrepareFailure> {
    let system = self.get(pkg_digest)?;
    let checked = system.program().checked();
    let decoded_args = checked.field().decode(args)?;
    let hints = checked.prepare_hint_channels(&[], channels)?;
    let (record, _) = system.program().executor().execute(
      &hints,
      entry,
      decoded_args.clone(),
      reservation,
    );
    let record = record.map_err(|error| match error.resource {
      Some(budget) => resource(budget),
      None => PrepareFailure::Other(format!("execution failed: {error}")),
    })?;
    let plan = system.program().plan()?;
    let public_args = plan.public_args(&record, entry, &decoded_args)?;
    let output = record.output.clone();
    let prover = cache.prover_for(&system)?;
    let prepared = prepare_host_with(
      &prover,
      record,
      entry,
      &public_args,
      options,
      Some(reservation),
    )?;
    Ok(DynamicPrepared {
      pkg_digest,
      entry: entry.to_owned(),
      output,
      prepared,
    })
  }

  /// Prove a host-prepared dynamic execution using `cache`'s LRU-cached
  /// device prover, sharing `pool` and `feed`.
  #[allow(clippy::too_many_arguments)]
  pub fn prove_prepared(
    &self,
    cache: &DynamicProverCache,
    pool: &rayon::ThreadPool,
    feed: &ShardFeed,
    prepared: &DynamicPrepared,
    options: &Options,
    single_shard: bool,
    workspace: usize,
  ) -> Result<DynamicProof, String> {
    let system = self.get(prepared.pkg_digest)?;
    let prover = cache.prover_for(&system)?;
    let proof = prove_prepared_with(
      &prover,
      pool,
      feed,
      "dynamic",
      &prepared.prepared,
      &prepared.output,
      options,
      single_shard,
      workspace,
    )?;
    let claim: Vec<u64> = prover
      .claim(&prepared.entry, prepared.args(), &prepared.output)?
      .iter()
      .map(PrimeField64::as_canonical_u64)
      .collect();
    let output: Vec<u64> =
      prepared.output.iter().map(PrimeField64::as_canonical_u64).collect();
    DynamicProof::new(
      prepared.pkg_digest,
      &prepared.entry,
      &proof,
      claim,
      output,
    )
  }

  /// Execute, host-prepare, and batch-prove a dynamically registered
  /// `ixcc-aiur` circuit end-to-end under `reservation`.
  #[allow(clippy::too_many_arguments)]
  pub fn prove(
    &self,
    cache: &DynamicProverCache,
    pool: &rayon::ThreadPool,
    feed: &ShardFeed,
    pkg_digest: Digest,
    entry: &str,
    args: &[u64],
    channels: &HintChannels<Element>,
    options: &Options,
    workspace: usize,
    reservation: &RecordReservation,
  ) -> Result<DynamicProof, String> {
    let prepared = pool
      .install(|| {
        self.execute_prepared(
          cache,
          pkg_digest,
          entry,
          args,
          channels,
          options,
          reservation,
        )
      })
      .map_err(String::from)?;
    self.prove_prepared(cache, pool, feed, &prepared, options, false, workspace)
  }
}

fn resource(error: BudgetError) -> PrepareFailure {
  match error {
    BudgetError::Exceeded { bytes, cap } => {
      PrepareFailure::OverRecordCap { bytes, cap }
    },
    BudgetError::Cancelled => PrepareFailure::MemoryContention,
    BudgetError::Shutdown => {
      PrepareFailure::Other("record pool shut down".into())
    },
  }
}

fn prep_failure(failure: PrepFailure) -> PrepareFailure {
  match failure {
    PrepFailure::Resource(error) => resource(error),
    PrepFailure::Other(error) => PrepareFailure::Other(error),
  }
}

fn child<'s>(slot: &'s BackendSlot<Formal>) -> Child<'s> {
  Child {
    kind: slot.kind,
    statement: &slot.statement,
    proof: &slot.proof.raw,
    claims: &slot.claims_bytes,
  }
}

fn transport(c: ChildProof<'_, FormalProof>) -> Transport<'_> {
  Transport { kind: c.kind, proof: &c.proof.raw, claims: c.claims_bytes }
}

impl Identity for Formal {
  type Claim = Vec<u64>;

  fn outer_claim(&self, kind: ChildKind, claim_bytes: &[u8]) -> Vec<u64> {
    self.identity.outer_claim(kind, claim_bytes)
  }

  fn claims_bytes(&self, outer: &Vec<u64>) -> Vec<u8> {
    self.identity.claims_bytes(outer)
  }

  fn cache_key(&self, outer: &Vec<u64>) -> Address {
    self.identity.cache_key(outer)
  }
}

pub struct ClaimRecord {
  claim: ixon::Claim,
  claim_bytes: Vec<u8>,
  prepared: HostPrepared<Field>,
}

pub enum Staged {
  Cached(FormalProof, Address),
  Executed(Box<HostPrepared<Field>>),
}

impl Backend for Formal {
  type Lane = Lane;
  type Proof = FormalProof;
  type ClaimRecord = ClaimRecord;
  type Staged = Staged;
  type Binding = ();

  fn lanes(&self, count: usize) -> Result<Vec<Lane>, String> {
    (0..count)
      .map(|lane| {
        let offset = if self.shared_devices { 0 } else { lane };
        let device = self
          .device
          .map(|first| {
            i32::try_from(offset)
              .ok()
              .and_then(|offset| first.checked_add(offset))
              .ok_or("CUDA device index overflow")
          })
          .transpose()?;
        validate_lane_device(lane, device)?;
        let make_deferred =
          |kind: ChildKind| -> Result<DeferredProver, String> {
            let system = self.systems[index(kind)].clone();
            if kind == self.eager_prover {
              DeferredProver::spawn_background(lane, kind, system, device)
            } else {
              Ok(DeferredProver::lazy(lane, kind, system, device))
            }
          };
        let provers =
          [make_deferred(ChildKind::Ixvm)?, make_deferred(ChildKind::Aggr)?];
        let dynamic_provers =
          DynamicProverCache::new(device, self.dynamic.capacity())?;
        let pool = rayon::ThreadPoolBuilder::new()
          .num_threads(self.threads_per_prover)
          .build()
          .map_err(|e| e.to_string())?;
        let feed = ShardFeed::new(self.threads_per_prover)?;
        Ok(Lane { provers, dynamic_provers, pool, feed, device })
      })
      .collect()
  }

  fn resident_bytes(&self) -> usize {
    usize::try_from(planning::resident_memory()).unwrap_or(usize::MAX)
  }

  fn lane_workspace_bytes(&self, _cells: usize) -> Option<usize> {
    Some(self.workspace)
  }

  fn bind(&self, _reservation: &RecordReservation) {}

  fn execute_claim(
    &self,
    lane: &Lane,
    env: &ixon::Env,
    inert: &FxHashSet<Address>,
    owned: &[Address],
    expected: &ixon::Claim,
    _budget: Option<usize>,
    reservation: &RecordReservation,
  ) -> Result<ClaimRecord, PrepareFailure> {
    let program = self.systems[0].program().checked();
    let mut report = serde_json::Map::new();
    let assume_binding = expected.context().is_some_and(|c| c.binding_assumed);
    let LeafAdvice { args, advice, scope_constants } = leaf_advice(
      env,
      WitnessRequest::ShardCheckEnv { owned, inert, assume_binding },
      expected,
      program.field(),
      reservation,
      &mut report,
    )
    .map_err(prep_failure)?;
    let mut claim_bytes = Vec::new();
    expected.put(&mut claim_bytes);
    let cached_assumed = self
      .lazy_assumed_cache
      .as_ref()
      .and_then(|cache| cache.get(Address::hash(&claim_bytes).as_bytes()));
    let (args, record) = if cached_assumed.is_some()
      || !crate::lazy_assumed::auto_lazy_assumed_enabled()
      || self.systems[0].program().final_trie_locator().is_none()
    {
      let bound = bind_advice(
        program,
        self.systems[0].program().prepared_advice(),
        cached_assumed,
        Kind::Ixvm,
        IXVM_ENTRY.to_owned(),
        &args,
        &advice,
        reservation,
        report,
      )
      .map_err(prep_failure)?;
      drop(advice);
      self.execute_bound(0, bound, reservation)?
    } else {
      let locator =
        self.systems[0].program().final_trie_locator().expect("checked");
      let advice_bytes = advice.retained_bytes().total();
      let bound_eager = bind_advice(
        program,
        self.systems[0].program().prepared_advice(),
        None,
        Kind::Ixvm,
        IXVM_ENTRY.to_owned(),
        &args,
        &advice,
        reservation,
        report.clone(),
      )
      .map_err(prep_failure)?;
      let use_fast_demand = crate::lazy_assumed::fast_demand_for_claim(
        self.systems[0].program().executor().is_native(),
        owned.len(),
        scope_constants,
      );
      if use_fast_demand {
        let pre_demand_bytes = reservation.bytes();
        let t_demand = Instant::now();
        let (demand_res, demand_exec_name) =
          self.systems[0].program().executor().execute_demand(
            &bound_eager.hints,
            &bound_eager.entry,
            bound_eager.args.clone(),
            locator.demand_plan(),
            reservation,
          );
        let demand_exec_ms = t_demand.elapsed().as_secs_f64() * 1_000.0;
        let demand_record = match demand_res {
          Ok(rec) => rec,
          Err(error) => {
            let demand_exec_bytes =
              reservation.bytes().saturating_sub(pre_demand_bytes);
            let charged = bound_eager.charged;
            drop(bound_eager);
            drop(advice);
            reservation.release(demand_exec_bytes.saturating_add(charged));
            return Err(match error.resource {
              Some(budget) => resource(budget),
              None => {
                PrepareFailure::Other(format!("execution failed: {error}"))
              },
            });
          },
        };
        if !demand_record.output.is_empty() {
          let demand_exec_bytes =
            reservation.bytes().saturating_sub(pre_demand_bytes);
          let charged = bound_eager.charged;
          drop(demand_record);
          drop(bound_eager);
          drop(advice);
          reservation.release(demand_exec_bytes.saturating_add(charged));
          return Err("verifier returned a value".into());
        }
        let roles = crate::lazy_assumed::RoleMaps::extract(env);
        let extracted = locator.extract_needed_assumed_demand(
          program.field(),
          env,
          &roles,
          owned,
          &demand_record,
        );
        let demand_stats = (
          demand_record.stats.intercept_hits,
          demand_record.stats.intercept_fallbacks,
          demand_record.stats.evicted_tables,
        );
        drop(demand_record);
        let demand_exec_bytes =
          reservation.bytes().saturating_sub(pre_demand_bytes);
        reservation.release(demand_exec_bytes);
        if crate::lazy_assumed::demand_stats_enabled() {
          eprintln!(
            "[lanes] demand stats ({demand_exec_name}): intercept_hits={}, intercept_fallbacks={}, evicted_tables={}, demand_bytes={demand_exec_bytes}",
            demand_stats.0, demand_stats.1, demand_stats.2,
          );
        }

        if crate::lazy_assumed::verify_fast_demand_enabled() {
          let pre_verify_bytes = reservation.bytes();
          let (eager_res, _) = self.systems[0].program().executor().execute(
            &bound_eager.hints,
            &bound_eager.entry,
            bound_eager.args.clone(),
            reservation,
          );
          let eager_record = match eager_res {
            Ok(rec) => rec,
            Err(error) => {
              let verify_bytes =
                reservation.bytes().saturating_sub(pre_verify_bytes);
              let charged = bound_eager.charged;
              drop(bound_eager);
              drop(advice);
              reservation.release(verify_bytes.saturating_add(charged));
              return Err(match error.resource {
                Some(budget) => resource(budget),
                None => PrepareFailure::Other(format!(
                  "IX_VERIFY_FAST_DEMAND eager pass failed: {error}"
                )),
              });
            },
          };
          let eager_extracted = locator.extract_needed_assumed(
            program.field(),
            env,
            &roles,
            owned,
            &eager_record,
          );
          drop(eager_record);
          let verify_bytes =
            reservation.bytes().saturating_sub(pre_verify_bytes);
          reservation.release(verify_bytes);
          if let Err(err) = crate::lazy_assumed::verify_demand_parity(
            &extracted,
            &eager_extracted,
          ) {
            let charged = bound_eager.charged;
            drop(bound_eager);
            drop(advice);
            reservation.release(charged);
            return Err(PrepareFailure::Other(err));
          }
        }

        let demanded_raw = extracted.demanded_raw;
        let installed_count = extracted.installed_count;
        let closed_count = extracted.needed.len();
        let use_lazy = installed_count > 0
          && closed_count.saturating_mul(100)
            < installed_count.saturating_mul(95);
        let eager_meta = bound_eager.charged.saturating_sub(advice_bytes);
        drop(bound_eager);
        reservation.release(eager_meta);

        // Pass 2 ALWAYS runs full sound execution (never reusing the untrusted
        // Pass-1 DemandExecution for proving).
        let bound_lean = bind_advice(
          program,
          self.systems[0].program().prepared_advice(),
          use_lazy.then(|| Arc::new(extracted.needed)),
          Kind::Ixvm,
          IXVM_ENTRY.to_owned(),
          &args,
          &advice,
          reservation,
          report.clone(),
        )
        .map_err(prep_failure)?;
        let advice = use_lazy.then_some(advice);
        let pre_lean_bytes = reservation.bytes();
        let t_lean = Instant::now();
        let (lean_res, lean_exec_name) =
          self.systems[0].program().executor().execute(
            &bound_lean.hints,
            &bound_lean.entry,
            bound_lean.args.clone(),
            reservation,
          );
        let lean_exec_ms = t_lean.elapsed().as_secs_f64() * 1_000.0;
        let total_exec_ms = demand_exec_ms + lean_exec_ms;
        match lean_res {
          Ok(lean_rec) if lean_rec.output.is_empty() => {
            let mode =
              if use_lazy { "fast-demand" } else { "fast-demand->eager" };
            eprintln!(
              "[lanes] self-contained ch8 ({mode}): demanded {demanded_raw}/{installed_count} installed -> {closed_count} closed (pass1={demand_exec_ms:.1}ms/{demand_exec_name}/{demand_exec_bytes}B, pass2={lean_exec_ms:.1}ms/{lean_exec_name}, total={total_exec_ms:.1}ms)"
            );
            let lean_args = bound_lean.args.clone();
            let charged = bound_lean.charged;
            drop(bound_lean);
            drop(advice);
            reservation.release(charged);
            (lean_args, lean_rec)
          },
          Err(error) if error.resource.is_some() => {
            let budget = error.resource.expect("checked");
            let charged = bound_lean.charged;
            drop(bound_lean);
            drop(advice);
            reservation.release(charged);
            return Err(resource(budget));
          },
          other => {
            let msg = match other {
              Ok(rec) => {
                drop(rec);
                "verifier returned a value".to_owned()
              },
              Err(e) => e.to_string(),
            };
            if use_lazy {
              let lean_exec_bytes =
                reservation.bytes().saturating_sub(pre_lean_bytes);
              let lean_meta = bound_lean.charged.saturating_sub(advice_bytes);
              drop(bound_lean);
              reservation.release(lean_exec_bytes.saturating_add(lean_meta));
              eprintln!(
                "[lanes] self-contained ch8 lean retry -> eager (demanded {demanded_raw}/{installed_count} -> {closed_count} closed, pass1={demand_exec_ms:.1}ms, pass2={lean_exec_ms:.1}ms): {msg}"
              );
              let advice = advice.expect("kept for lazy retry");
              let bound_retry = bind_advice(
                program,
                self.systems[0].program().prepared_advice(),
                None,
                Kind::Ixvm,
                IXVM_ENTRY.to_owned(),
                &args,
                &advice,
                reservation,
                report,
              )
              .map_err(prep_failure)?;
              drop(advice);
              self.execute_bound(0, bound_retry, reservation)?
            } else {
              let charged = bound_lean.charged;
              drop(bound_lean);
              drop(advice);
              reservation.release(charged);
              return Err(PrepareFailure::Other(format!(
                "self-contained ch8 lean re-exec failed (demand={demand_exec_ms:.1}ms, lean={lean_exec_ms:.1}ms, total={total_exec_ms:.1}ms): {msg}"
              )));
            }
          },
        }
      } else {
        let pre_eager_bytes = reservation.bytes();
        let t_demand = Instant::now();
        let (eager_res, _) = self.systems[0].program().executor().execute(
          &bound_eager.hints,
          &bound_eager.entry,
          bound_eager.args.clone(),
          reservation,
        );
        let demand_exec_ms = t_demand.elapsed().as_secs_f64() * 1_000.0;
        let eager_record = match eager_res {
          Ok(rec) => rec,
          Err(error) => {
            let charged = bound_eager.charged;
            drop(bound_eager);
            drop(advice);
            reservation.release(charged);
            return Err(match error.resource {
              Some(budget) => resource(budget),
              None => {
                PrepareFailure::Other(format!("execution failed: {error}"))
              },
            });
          },
        };
        if !eager_record.output.is_empty() {
          let charged = bound_eager.charged;
          drop(eager_record);
          drop(bound_eager);
          drop(advice);
          reservation.release(charged);
          return Err("verifier returned a value".into());
        }
        let roles = crate::lazy_assumed::RoleMaps::extract(env);
        let extracted = locator.extract_needed_assumed(
          program.field(),
          env,
          &roles,
          owned,
          &eager_record,
        );
        // Avoid full re-execution on coarse claims pruning <15%, keeping full
        // lazy-assumed pruning on fine/Mathlib shards.
        if extracted.installed_count > 0
          && extracted.needed.len().saturating_mul(100)
            < extracted.installed_count.saturating_mul(85)
        {
          let demanded_raw = extracted.demanded_raw;
          let installed_count = extracted.installed_count;
          let closed_count = extracted.needed.len();
          drop(eager_record);
          let eager_exec_bytes =
            reservation.bytes().saturating_sub(pre_eager_bytes);
          let eager_meta = bound_eager.charged.saturating_sub(advice_bytes);
          drop(bound_eager);
          reservation.release(eager_exec_bytes.saturating_add(eager_meta));
          let bound_lean = bind_advice(
            program,
            self.systems[0].program().prepared_advice(),
            Some(Arc::new(extracted.needed)),
            Kind::Ixvm,
            IXVM_ENTRY.to_owned(),
            &args,
            &advice,
            reservation,
            report.clone(),
          )
          .map_err(prep_failure)?;
          let pre_lean_bytes = reservation.bytes();
          let t_lean = Instant::now();
          let (lean_res, _) = self.systems[0].program().executor().execute(
            &bound_lean.hints,
            &bound_lean.entry,
            bound_lean.args.clone(),
            reservation,
          );
          let lean_exec_ms = t_lean.elapsed().as_secs_f64() * 1_000.0;
          let total_exec_ms = demand_exec_ms + lean_exec_ms;
          match lean_res {
            Ok(lean_rec) if lean_rec.output.is_empty() => {
              eprintln!(
                "[lanes] self-contained ch8: demanded {demanded_raw}/{installed_count} installed -> {closed_count} closed (demand={demand_exec_ms:.1}ms, lean={lean_exec_ms:.1}ms, total={total_exec_ms:.1}ms)"
              );
              let lean_args = bound_lean.args.clone();
              let charged = bound_lean.charged;
              drop(bound_lean);
              drop(advice);
              reservation.release(charged);
              (lean_args, lean_rec)
            },
            Err(error) if error.resource.is_some() => {
              let budget = error.resource.expect("checked");
              let charged = bound_lean.charged;
              drop(bound_lean);
              drop(advice);
              reservation.release(charged);
              return Err(resource(budget));
            },
            other => {
              let msg = match other {
                Ok(rec) => {
                  drop(rec);
                  "verifier returned a value".to_owned()
                },
                Err(e) => e.to_string(),
              };
              let lean_exec_bytes =
                reservation.bytes().saturating_sub(pre_lean_bytes);
              let lean_meta = bound_lean.charged.saturating_sub(advice_bytes);
              drop(bound_lean);
              reservation.release(lean_exec_bytes.saturating_add(lean_meta));
              eprintln!(
                "[lanes] self-contained ch8 lean retry -> eager (demanded {demanded_raw}/{installed_count} -> {closed_count} closed, demand={demand_exec_ms:.1}ms, lean={lean_exec_ms:.1}ms): {msg}"
              );
              let bound_retry = bind_advice(
                program,
                self.systems[0].program().prepared_advice(),
                None,
                Kind::Ixvm,
                IXVM_ENTRY.to_owned(),
                &args,
                &advice,
                reservation,
                report,
              )
              .map_err(prep_failure)?;
              drop(advice);
              self.execute_bound(0, bound_retry, reservation)?
            },
          }
        } else {
          let owned_pct = owned
            .len()
            .saturating_mul(100)
            .checked_div(scope_constants)
            .unwrap_or(100);
          eprintln!(
            "[lanes] self-contained ch8: demanded {}/{} installed -> {} closed (kept eager, owned={}/{scope_constants}={owned_pct}%, demand={demand_exec_ms:.1}ms, total={demand_exec_ms:.1}ms)",
            extracted.demanded_raw,
            extracted.installed_count,
            extracted.needed.len(),
            owned.len(),
          );
          let eager_args = bound_eager.args.clone();
          let charged = bound_eager.charged;
          drop(bound_eager);
          drop(advice);
          reservation.release(charged);
          (eager_args, eager_record)
        }
      }
    };
    let prepared = self.prepare_host(
      lane,
      ChildKind::Ixvm,
      record,
      IXVM_ENTRY,
      &args,
      &self.lane_options(lane, false, self.workspace),
      Some(reservation),
    )?;
    Ok(ClaimRecord { claim: expected.clone(), claim_bytes, prepared })
  }

  fn execute_aggregate(
    &self,
    lane: &Lane,
    run: Run<'_, Vec<u64>>,
    slot: usize,
    children: &[Arc<BackendSlot<Self>>],
    reservation: &RecordReservation,
  ) -> Result<Staged, PrepareFailure> {
    let spec = run.specs.get(slot).ok_or("missing aggregate slot spec")?;
    if run.reuse_cache
      && run.reprove_slot != Some(slot)
      && let Some((proof, address)) = load_cached(
        run.store_dir,
        run.cache_dir,
        slot,
        spec,
        |bytes| self.decode_proof(bytes),
        |outer, proof| self.verify(ChildKind::Aggr, outer, proof),
      )
    {
      return Ok(Staged::Cached(proof, address));
    }
    // Warm the lazy aggregate prover in the background while streams are
    // assembled and executed on CPU.
    lane.warm_prover(ChildKind::Aggr);
    let shape = spec.shape.ok_or("aggregate proof slot has no shape")?;
    let keys = self.keys();
    let streams = match (spec.op, children) {
      (PlanOp::Join(..), [left, right]) => streams::pair_with_mode(
        keys,
        self.ixvm_vk_mode,
        shape,
        child(left),
        child(right),
        &spec.statement,
        spec.structural,
        run.owner_by_address,
      )?,
      _ => {
        return Err(
          "the formal backend proves joins of two children; wrap-first leaves are not scheduled"
            .into(),
        );
      },
    };
    let args = self.public_input(&spec.statement.claim_bytes);
    let (args, record) = self.execute_streams(&streams, &args, reservation)?;
    drop(streams);
    let prepared = self.prepare_host(
      lane,
      ChildKind::Aggr,
      record,
      AGGR_ENTRY,
      &args,
      &self.lane_options(lane, false, self.workspace),
      Some(reservation),
    )?;
    Ok(Staged::Executed(Box::new(prepared)))
  }

  fn prove_claim(
    &self,
    lane: &Lane,
    record: ClaimRecord,
  ) -> Result<ProvenClaim<FormalProof>, String> {
    let ClaimRecord { claim, claim_bytes, prepared } = record;
    let _ = lane.ensure_ixvm_and_warm_aggr()?;
    let proof = self.prove(lane, ChildKind::Ixvm, &prepared)?;
    drop(prepared);
    Ok(ProvenClaim { claim, claim_bytes, proof })
  }

  fn prove_claim_unverified(
    &self,
    lane: &Lane,
    record: ClaimRecord,
  ) -> Result<ProvenClaim<FormalProof>, String> {
    let ClaimRecord { claim, claim_bytes, prepared } = record;
    let _ = lane.ensure_ixvm_and_warm_aggr()?;
    let proof = self.prove_unverified(lane, ChildKind::Ixvm, &prepared)?;
    drop(prepared);
    Ok(ProvenClaim { claim, claim_bytes, proof })
  }

  fn prove_aggregate(
    &self,
    lane: &Lane,
    run: Run<'_, Vec<u64>>,
    slot: usize,
    staged: Staged,
  ) -> Result<Arc<BackendSlot<Self>>, String> {
    let spec = run.specs.get(slot).ok_or("missing aggregate slot spec")?;
    let (proof, proof_address) = match staged {
      Staged::Cached(proof, address) => (proof, Some(address)),
      Staged::Executed(prepared) => {
        let proof = self.prove(lane, ChildKind::Aggr, &prepared)?;
        let args = prepared.args().to_vec();
        drop(prepared);
        let outer: Vec<u64> = lane
          .prover(ChildKind::Aggr)?
          .claim(AGGR_ENTRY, &args, &[])?
          .iter()
          .map(PrimeField64::as_canonical_u64)
          .collect();
        if outer != spec.outer_claim {
          return Err(
            "aggregate prover returned an unexpected outer claim".into(),
          );
        }
        let address = persist_cached(
          run.store_dir,
          run.cache_dir,
          run.write_outputs,
          slot,
          spec,
          || self.encode_proof(&proof),
        )?;
        (proof, address)
      },
    };
    Ok(Arc::new(BackendSlot::<Self> {
      kind: ChildKind::Aggr,
      statement: spec.statement.clone(),
      outer_claim: spec.outer_claim.clone(),
      proof,
      proof_address,
      claims_bytes: self.identity.claims_bytes(&spec.outer_claim),
    }))
  }

  fn prove_aggregate_unverified(
    &self,
    lane: &Lane,
    run: Run<'_, Vec<u64>>,
    slot: usize,
    staged: Staged,
  ) -> Result<ProvenAggregate<FormalProof>, String> {
    let spec = run.specs.get(slot).ok_or("missing aggregate slot spec")?;
    match staged {
      Staged::Cached(proof, address) => {
        Ok(ProvenAggregate::Cached { proof, address })
      },
      Staged::Executed(prepared) => {
        let proof = self.prove_unverified(lane, ChildKind::Aggr, &prepared)?;
        let args = prepared.args().to_vec();
        drop(prepared);
        let outer: Vec<u64> = lane
          .prover(ChildKind::Aggr)?
          .claim(AGGR_ENTRY, &args, &[])?
          .iter()
          .map(PrimeField64::as_canonical_u64)
          .collect();
        if outer != spec.outer_claim {
          return Err(
            "aggregate prover returned an unexpected outer claim".into(),
          );
        }
        Ok(ProvenAggregate::Unverified(proof))
      },
    }
  }

  fn wrap_root(
    &self,
    lane: &Lane,
    _run: Run<'_, Vec<u64>>,
    root: &BackendSlot<Self>,
    proof: &FormalProof,
    reservation: &RecordReservation,
  ) -> Result<FormalProof, String> {
    let streams = streams::wrap_with_mode(
      self.keys(),
      self.ixvm_vk_mode,
      aggregate_controller::protocol::shape_code(ChildKind::Aggr, None),
      Transport {
        kind: ChildKind::Aggr,
        proof: &proof.raw,
        claims: &root.claims_bytes,
      },
    );
    let args = self.public_input(&root.statement.claim_bytes);
    let (args, record) = self
      .execute_streams(&streams, &args, reservation)
      .map_err(String::from)?;
    self.prove_record(
      lane,
      ChildKind::Aggr,
      record,
      AGGR_ENTRY,
      &args,
      false,
      self.workspace,
    )
  }

  fn wrap_root_single(
    &self,
    lane: &Lane,
    _run: Run<'_, Vec<u64>>,
    root: &BackendSlot<Self>,
    proof: &FormalProof,
    reservation: &RecordReservation,
  ) -> Result<Option<FormalProof>, String> {
    let streams = streams::wrap_with_mode(
      self.keys(),
      self.ixvm_vk_mode,
      aggregate_controller::protocol::shape_code(ChildKind::Aggr, None),
      Transport {
        kind: ChildKind::Aggr,
        proof: &proof.raw,
        claims: &root.claims_bytes,
      },
    );
    let args = self.public_input(&root.statement.claim_bytes);
    let (args, record) = self
      .execute_streams(&streams, &args, reservation)
      .map_err(String::from)?;
    // The last wrap runs alone, after every other record is released, so it
    // may use twice the lane workspace for its one shard.
    self
      .prove_record(
        lane,
        ChildKind::Aggr,
        record,
        AGGR_ENTRY,
        &args,
        true,
        self.workspace.saturating_mul(2),
      )
      .map(Some)
  }

  fn prove_extra(
    &self,
    lane: &Lane,
    node: ExtraNode<'_, FormalProof>,
    reservation: &RecordReservation,
  ) -> Result<FormalProof, String> {
    let keys = self.keys();
    let output = node.output();
    let streams = match node {
      ExtraNode::Discharge { child, binding, output } => {
        streams::discharge_with_mode(
          keys,
          self.ixvm_vk_mode,
          transport(child),
          child.claim_bytes,
          transport(binding),
          binding.claim_bytes,
          output,
        )?
      },
      ExtraNode::Catalog { shape, children, output, preimages, trees } => {
        if children.iter().any(|c| c.kind != ChildKind::Aggr) {
          return Err("a catalog join folds aggregate proofs".into());
        }
        streams::catalog(
          keys,
          shape,
          children.map(transport),
          output,
          preimages,
          trees,
        )
      },
    };
    let args = self.public_input(output);
    let (args, record) = self
      .execute_streams(&streams, &args, reservation)
      .map_err(String::from)?;
    drop(streams);
    let proof = self.prove_record(
      lane,
      ChildKind::Aggr,
      record,
      AGGR_ENTRY,
      &args,
      false,
      self.workspace,
    )?;
    let outer: Vec<u64> = lane
      .prover(ChildKind::Aggr)?
      .claim(AGGR_ENTRY, &args, &[])?
      .iter()
      .map(PrimeField64::as_canonical_u64)
      .collect();
    if outer != self.identity.outer_claim(ChildKind::Aggr, output) {
      return Err("aggregate prover returned an unexpected outer claim".into());
    }
    Ok(proof)
  }

  fn verify(
    &self,
    kind: ChildKind,
    outer: &Vec<u64>,
    proof: &FormalProof,
  ) -> Result<(), String> {
    if proof.kind != kind {
      return Err("proof belongs to the other recursion kind".into());
    }
    let (entry, arity) = match kind {
      ChildKind::Ixvm => (IXVM_ENTRY, 8),
      ChildKind::Aggr => (AGGR_ENTRY, 16),
    };
    let args = outer
      .get(2..)
      .filter(|args| args.len() == arity)
      .ok_or("outer claim has the wrong arity")?;
    let system = &self.systems[index(kind)];
    let verifier = system.verifier();
    let args = system.program().checked().field().decode(args)?;
    let batch =
      BatchProof::from_bytes(&proof.raw).map_err(|e| e.to_string())?;
    let t_verify = Instant::now();
    verifier.verify_batch(entry, &args, &[], &batch)?;
    let batch_verify_s = t_verify.elapsed().as_secs_f64();
    if batch_verify_s >= 0.05 {
      eprintln!(
        "[lanes] verify {} ({} trace shards): batch_verify_s {batch_verify_s:.3}s",
        ProverChildKind::from(kind).label(),
        batch.proofs.len(),
      );
    }
    Ok(())
  }

  fn verify_on(
    &self,
    _lane: &Lane,
    kind: ChildKind,
    outer: &Vec<u64>,
    proof: &FormalProof,
  ) -> Result<(), String> {
    self.verify(kind, outer, proof)
  }

  fn trace_shards(&self, proof: &FormalProof) -> usize {
    proof.shards
  }

  fn encode_proof(&self, proof: &FormalProof) -> Result<Vec<u8>, String> {
    let mut bytes = magic(proof.kind).to_vec();
    bytes.extend_from_slice(&proof.raw);
    Ok(bytes)
  }

  fn decode_proof(&self, bytes: &[u8]) -> Result<FormalProof, String> {
    let (kind, raw) = if let Some(raw) = bytes.strip_prefix(IXVM_MAGIC) {
      (ChildKind::Ixvm, raw)
    } else if let Some(raw) = bytes.strip_prefix(AGGR_MAGIC) {
      (ChildKind::Aggr, raw)
    } else {
      return Err("not a formal Aiur proof".into());
    };
    let batch = BatchProof::from_bytes(raw).map_err(|e| e.to_string())?;
    if batch.to_bytes().map_err(|e| e.to_string())? != raw {
      return Err("noncanonical or trailing proof bytes".into());
    }
    Ok(FormalProof { kind, raw: raw.into(), shards: batch.proofs.len() })
  }
}

/// `ix aggregate` as configured: the supplied claim proofs, with any
/// supplied or cached aggregates above them, folded on the slot scheduler
/// with the lane controller's fold.
pub struct AggregateConfig {
  pub manifest: PathBuf,
  /// Store addresses of claim proofs and of aggregate proofs of plan slots.
  pub proofs: Vec<Address>,
  pub lanes: usize,
  pub device: Option<i32>,
  pub exec_ahead: usize,
  pub structural_above: usize,
  pub reprove_slot: Option<usize>,
  pub subtree: Option<usize>,
  pub plan_only: bool,
  pub use_cache: bool,
  pub write_outputs: bool,
  pub wrap_root: bool,
  /// The supplied claims assume their role binding.
  pub assume_binding: bool,
  /// The store address of a proof of the environment's `Binding` claim:
  /// the supplied claims assume their binding and the root discharges it.
  pub binding_proof: Option<Address>,
  pub options: Options,
}

fn store_address(hex: &str) -> Result<Address, String> {
  Address::from_hex(hex)
    .ok_or_else(|| format!("expected a 64-character hex address, got {hex}"))
}

/// `ix aggregate` for the formal provers over `env`, the environment Lean
/// checks: the proof it produced, or nothing with `plan_only`.
pub fn aggregate(
  config: &AggregateConfig,
  env: &ixon::Env,
  ixvm: &System,
  aggr: &System,
  binding_proof_bytes: Option<Vec<u8>>,
) -> Result<Option<aggregate_controller::aggregate::Output>, String> {
  let backend = Formal::new(
    ixvm,
    aggr,
    config.lanes,
    config.device,
    config.options.clone(),
  )?
  .with_eager_prover(ChildKind::Aggr);
  let controller = aggregate_controller::aggregate::Config {
    lanes: config.lanes,
    exec_ahead: config.exec_ahead,
    structural_above: config.structural_above,
    reprove_slot: config.reprove_slot,
    subtree: config.subtree,
    plan_only: config.plan_only,
    use_cache: config.use_cache,
    write_outputs: config.write_outputs,
    wrap_root: config.wrap_root,
    assume_binding: config.assume_binding,
    binding_proof: match (&config.binding_proof, binding_proof_bytes) {
      (Some(_), Some(_)) => {
        return Err(
          "a binding proof is either stored or supplied as bytes".into(),
        );
      },
      (Some(address), None) => Some(BindingSource::Stored(address.clone())),
      (None, Some(bytes)) => Some(BindingSource::Bytes(bytes)),
      (None, None) => None,
    },
    store_dir: None,
    cache_dir: None,
  };
  aggregate_controller::aggregate::run(
    &controller,
    &backend,
    env,
    &config.manifest,
    &config.proofs.iter().map(Address::hex).collect::<Vec<_>>().join("\n"),
  )
}

/// `ix prove --lanes` for the formal provers over `env`, the environment
/// Lean checks: the whole run, returning the verified root's store address,
/// or with `claims_only` one `id address` line per proven claim.
pub fn prove_lanes(
  config: &LaneConfig,
  env: &ixon::Env,
  ixvm: &System,
  aggr: &System,
) -> Result<LaneResult, String> {
  let backend = Formal::new(
    ixvm,
    aggr,
    config.lanes,
    config.device,
    config.options.clone(),
  )?;
  let mut controller = lanes::Config::new(
    config.lanes,
    config.max_ram_bytes,
    config.exec_jobs,
    config.structural_above,
  );
  controller.use_cache = config.use_cache;
  controller.use_index = config.use_index;
  controller.fresh = config.fresh;
  controller.out_manifest = config.out_manifest.clone();
  controller.claims_only = config.claims_only;
  controller.select = config.select.clone();
  controller.assume_binding = config.assume_binding;
  controller.binding_proof = config.binding_proof.clone();
  let text = lanes::run(&controller, &backend, env, &config.manifest)?;
  if !config.claims_only {
    return Ok(LaneResult::Root(
      store_address(text.trim())?,
      backend.claim_trace_shards.load(Ordering::Relaxed),
    ));
  }
  text
    .lines()
    .filter(|line| !line.is_empty())
    .map(|line| {
      let (id, address) = line
        .split_once(' ')
        .ok_or_else(|| format!("malformed claim line {line}"))?;
      let id = id.parse::<u32>().map_err(|e| format!("claim id {id}: {e}"))?;
      Ok((id, store_address(address)?))
    })
    .collect::<Result<_, String>>()
    .map(LaneResult::Claims)
}

/// `ix aggregate --ixc` as configured: the catalog's members, in manifest
/// order, and the store addresses of their aggregate roots.
pub struct CatalogConfig {
  pub members: Vec<catalog::Member>,
  pub proofs: Vec<Address>,
  /// The root claim (`Ix.Claim.ser`) the caller's plan reaches.
  pub expected_root: Vec<u8>,
  pub device: Option<i32>,
  pub use_cache: bool,
  pub write_outputs: bool,
  pub options: Options,
}

/// `ix aggregate --ixc` for the formal provers: every join of the catalog's
/// plan, from its members' roots, returning the root proof's store address.
pub fn aggregate_catalog(
  config: &CatalogConfig,
  ixvm: &System,
  aggr: &System,
) -> Result<Address, String> {
  let backend =
    Formal::new(ixvm, aggr, 1, config.device, config.options.clone())?
      .with_eager_prover(ChildKind::Aggr);
  let controller = catalog::Config {
    use_cache: config.use_cache,
    write_outputs: config.write_outputs,
    store_dir: None,
    cache_dir: None,
  };
  let proofs: Vec<String> = config.proofs.iter().map(Address::hex).collect();
  let root = catalog::run(
    &controller,
    &backend,
    &config.members,
    &proofs,
    Some(&config.expected_root),
  )?;
  store_address(root.trim())
}

/// Environment variable enabling compact 8-ary root normalization.
pub const COMPACT_ROOT_ENV: &str = "IX_COMPACT_ROOT";

/// Environment variable overriding the compact 8-ary normalized-root blowup
/// profile (`"2"`, `"3"`, or `"4"`; default `"2"` so single-shard
/// normalization fits cleanly in 96 GiB HBM with zero NVMe spilling).
pub const COMPACT_ROOT_LB_ENV: &str = "IX_COMPACT_ROOT_LB";

/// FRI shape limits admitted for real compact 8-ary normalized aggregate roots
/// (`max_log_arity <= 3`, `log_final_poly_len <= 8`, `cap_height == 0`).
pub const COMPACT_ROOT_SHAPE_LIMITS: stark_key::security::ShapeLimits =
  stark_key::security::ShapeLimits {
    max_log_arity: 3,
    max_log_final_poly_len: 8,
  };

/// Admitted compact 8-ary normalized-root FRI parameter profiles (all
/// `cap_height = 0`, `max_log_arity = 3`, `log_final_poly_len = min(8, min_log - 1)`,
/// and verified against [`stark_key::security::check_with_shape`] for >= 128b
/// finite-`m` Johnson and >= 80b CertiFRI unique-decoding security).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum CompactRootProfile {
  /// `lb=2, q=108, qpow=28, mla=3` (131.14b Johnson, 101.22b UD, 244b conj).
  /// Matches `aggr`'s default `lb=2` commitment parameters so single-shard
  /// normalization fits inside 96 GiB HBM (~71.6 GiB peak VRAM, zero NVMe
  /// spilling) and reuses `aggr`'s compiled circuits in < 5 ms.
  #[default]
  Lb2,
  /// `lb=3, q=70, qpow=28, mla=3` (129.85b Johnson, 86.10b UD, 238b conj).
  Lb3,
  /// `lb=4, q=58, qpow=28, mla=3` (141.39b Johnson, 80.90b UD, 260b conj;
  /// legacy W3-15 profile).
  Lb4,
}

impl CompactRootProfile {
  /// All verifier-admitted compact-root profiles in preference order (`Lb2`
  /// first because its `lb=2` verifying key derives in < 1 ms from `aggr`).
  pub const ALL: [Self; 3] = [Self::Lb2, Self::Lb3, Self::Lb4];

  pub const fn log_blowup(self) -> usize {
    match self {
      Self::Lb2 => 2,
      Self::Lb3 => 3,
      Self::Lb4 => 4,
    }
  }

  pub const fn num_queries(self) -> usize {
    match self {
      Self::Lb2 => 108,
      Self::Lb3 => 70,
      Self::Lb4 => 58,
    }
  }

  pub const fn query_proof_of_work_bits(self) -> usize {
    28
  }

  pub const fn label(self) -> &'static str {
    match self {
      Self::Lb2 => "lb2",
      Self::Lb3 => "lb3",
      Self::Lb4 => "lb4",
    }
  }

  pub fn parse(raw: &str) -> Result<Self, String> {
    match raw.trim() {
      "" | "2" | "lb2" => Ok(Self::Lb2),
      "3" | "lb3" => Ok(Self::Lb3),
      "4" | "lb4" => Ok(Self::Lb4),
      other => Err(format!(
        "invalid {COMPACT_ROOT_LB_ENV}={other:?}: expected 2, 3, or 4"
      )),
    }
  }

  pub fn from_env() -> Result<Self, String> {
    match std::env::var(COMPACT_ROOT_LB_ENV) {
      Ok(raw) => Self::parse(&raw),
      Err(std::env::VarError::NotPresent) => Ok(Self::default()),
      Err(err) => Err(format!("{COMPACT_ROOT_LB_ENV}: {err}")),
    }
  }
}

/// Compact 8-ary normalized root parameters for `profile` (`cap_height = 0`,
/// `max_log_arity = 3`, `lfp = min(8, min_log - 1)`), verified against
/// [`stark_key::security::check_with_shape`].
pub fn compact_root_parameters_for_profile(
  log_heights: &[u8],
  profile: CompactRootProfile,
) -> Result<
  (multi_stark::types::CommitmentParameters, multi_stark::types::FriParameters),
  String,
> {
  let min_log =
    log_heights.iter().copied().min().ok_or("empty fixed root log_heights")?;
  if min_log == 0 {
    return Err("fixed root log_heights must be positive".into());
  }
  let log_final_poly_len = COMPACT_ROOT_SHAPE_LIMITS
    .max_log_final_poly_len
    .min(usize::from(min_log).saturating_sub(1));
  let cp = multi_stark::types::CommitmentParameters {
    log_blowup: profile.log_blowup(),
    cap_height: 0,
  };
  let fp = multi_stark::types::FriParameters {
    log_final_poly_len,
    max_log_arity: COMPACT_ROOT_SHAPE_LIMITS.max_log_arity,
    num_queries: profile.num_queries(),
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: profile.query_proof_of_work_bits(),
  };
  stark_key::security::check_with_shape(&cp, &fp, COMPACT_ROOT_SHAPE_LIMITS)?;
  Ok((cp, fp))
}

/// Compact 8-ary normalized root parameters for the active
/// [`CompactRootProfile`] (`IX_COMPACT_ROOT_LB`, default `Lb2`:
/// `lb=2, q=108, qpow=28, mla=3, lfp=min(8, min_log - 1)`).
pub fn compact_root_parameters(
  log_heights: &[u8],
) -> Result<
  (multi_stark::types::CommitmentParameters, multi_stark::types::FriParameters),
  String,
> {
  compact_root_parameters_for_profile(
    log_heights,
    CompactRootProfile::from_env()?,
  )
}

/// Derive the trusted compact 8-ary normalized-root verifying key bytes for
/// `aggr` and `profile` on CPU without any proof or CUDA context.
///
/// When `profile`'s commitment parameters match `aggr`'s (e.g., default
/// [`CompactRootProfile::Lb2`] with `aggr` at `lb=2`), re-encodes `aggr`'s
/// already-compiled system directly in < 1 ms instead of rebuilding all 60
/// aggregation circuits.
pub fn compact_root_verifying_key_for_profile(
  aggr: &System,
  log_heights: &[u8],
  profile: CompactRootProfile,
) -> Result<Vec<u8>, String> {
  let (cp, fp) = compact_root_parameters_for_profile(log_heights, profile)?;
  if cp.log_blowup == aggr.parameters().log_blowup && cp.cap_height == 0 {
    return aggr
      .verifier()
      .verifying_key_bytes_with_fri(fp, COMPACT_ROOT_SHAPE_LIMITS);
  }
  let plan = aggr.program().plan()?;
  let verifier = aiur::trace::stark::Backend::for_batch_verification_with_fri(
    plan,
    cp,
    fp,
    COMPACT_ROOT_SHAPE_LIMITS,
  )?;
  verifier.verifying_key_bytes()
}

/// Derive the trusted compact 8-ary normalized-root verifying key bytes for
/// `aggr` under the active [`CompactRootProfile`] (`IX_COMPACT_ROOT_LB`,
/// default `Lb2`) on CPU without any proof or CUDA context.
pub fn compact_root_verifying_key(
  aggr: &System,
  log_heights: &[u8],
) -> Result<Vec<u8>, String> {
  compact_root_verifying_key_for_profile(
    aggr,
    log_heights,
    CompactRootProfile::from_env()?,
  )
}

/// Output of [`normalize_root_compact`] / [`normalize_root_compact_with_allowed`]:
/// the compact 8-ary verifying key bytes and the raw single-shard normalized
/// `BatchProof` bytes verified under that key.
pub struct NormalizedCompactRoot {
  pub verifying_key: Vec<u8>,
  pub proof: Vec<u8>,
}

/// `ix compress` normalization of a formal aggregate root, as configured.
pub struct NormalizeConfig {
  /// The CUDA device to prove on; `None` proves on the CPU.
  pub device: Option<i32>,
  /// Planner options; the layout comes from the normalization's heights.
  pub options: Options,
}

fn validate_allowed_for_aggr(
  aggr: &System,
  aggr_index: u64,
  allowed: &[u8],
) -> Result<(), String> {
  if allowed.len() != 80 {
    return Err(format!(
      "allowed identity blob must be 80 bytes (got {})",
      allowed.len()
    ));
  }
  let expected_aggr_digest = *blake3::hash(aggr.key()).as_bytes();
  if allowed[40..72] != expected_aggr_digest {
    return Err(
      "allowed identity blob aggregation verifying-key digest mismatch".into(),
    );
  }
  let allowed_aggr_index = u64::from_le_bytes(
    allowed[72..80].try_into().expect("allowed slice length checked to be 80"),
  );
  if allowed_aggr_index != aggr_index {
    return Err(format!(
      "allowed identity blob aggregation entry index {allowed_aggr_index} \
       does not match system entry index {aggr_index}"
    ));
  }
  if let Some(fixed) = aggr.fixed_ixvm_key()
    && allowed[0..32] != fixed.vk_digest
  {
    return Err(
      "allowed identity blob IxVM verifying-key digest does not match \
       fixed-IxVM-VK aggregation artifact"
        .into(),
    );
  }
  Ok(())
}

fn allowed_for_systems(
  ixvm: &System,
  aggr: &System,
) -> Result<Vec<u8>, String> {
  if ixvm.parameters() != aggr.parameters() {
    return Err(
      "the IxVM and aggregation systems use different STARK parameters".into(),
    );
  }
  let _ = select_ixvm_vk_mode(ixvm.key(), aggr.fixed_ixvm_key())?;
  let ixvm_id = ixvm.identity(IXVM_ENTRY, 8)?;
  if ixvm_id.call_channel != FORMAL_CALL_CHANNEL {
    return Err("claim lacks its call namespace".into());
  }
  let aggr_id = aggr.identity(AGGR_ENTRY, 16)?;
  if aggr_id.call_channel != FORMAL_CALL_CHANNEL {
    return Err("claim lacks its call namespace".into());
  }
  Ok(allowed_blob(
    ixvm.key(),
    ixvm_id.function_index,
    aggr.key(),
    aggr_id.function_index,
  ))
}

fn decode_aggr_proof(bytes: &[u8]) -> Result<(&[u8], BatchProof), String> {
  if bytes.starts_with(IXVM_MAGIC) {
    return Err("normalization wraps an aggregate proof".into());
  }
  let Some(raw) = bytes.strip_prefix(AGGR_MAGIC) else {
    return Err("not a formal Aiur proof".into());
  };
  let batch = BatchProof::from_bytes(raw).map_err(|e| e.to_string())?;
  if batch.to_bytes().map_err(|e| e.to_string())? != raw {
    return Err("noncanonical or trailing proof bytes".into());
  }
  Ok((raw, batch))
}

fn normalize_workspace(config: &NormalizeConfig) -> Result<usize, String> {
  if let Some(bytes) = config.options.max_ram_bytes {
    let n = usize::try_from(bytes)
      .map_err(|e| format!("max_ram_bytes exceeds host address space: {e}"))?;
    if n == 0 {
      return Err("max_ram_bytes must be positive".into());
    }
    return Ok(n);
  }
  match std::env::var("AIUR_HOST_WORKSPACE_BYTES") {
    Ok(value) => {
      value.parse::<usize>().ok().filter(|&n| n > 0).ok_or_else(|| {
        "AIUR_HOST_WORKSPACE_BYTES must be a positive integer".to_owned()
      })
    },
    Err(std::env::VarError::NotPresent) => {
      let cells = usize::try_from(planning::configured_cells()?)
        .map_err(|e| e.to_string())?;
      cell_workspace(cells)
        .ok_or_else(|| "prover workspace budget overflow".to_owned())
    },
    Err(error) => Err(format!("AIUR_HOST_WORKSPACE_BYTES: {error}")),
  }
}

fn execute_root_wrap_with_allowed(
  aggr: &System,
  allowed: &[u8],
  claim: &[u8],
  proof: &[u8],
) -> Result<(Vec<u64>, Vec<Element>, Execution<Field>), String> {
  let identity = aggr.identity(AGGR_ENTRY, 16)?;
  if identity.call_channel != FORMAL_CALL_CHANNEL {
    return Err("claim lacks its call namespace".into());
  }
  validate_allowed_for_aggr(aggr, identity.function_index, allowed)?;
  let (raw, batch) = decode_aggr_proof(proof)?;
  let mut public_args = packed_digest(allowed);
  public_args.extend(packed_digest(claim));
  let mut outer = Vec::with_capacity(2 + public_args.len());
  outer.push(FORMAL_CALL_CHANNEL);
  outer.push(identity.function_index);
  outer.extend_from_slice(&public_args);
  let field_args = aggr.program().checked().field().decode(&public_args)?;
  let t_verify = Instant::now();
  aggr
    .verifier()
    .verify_batch(AGGR_ENTRY, &field_args, &[], &batch)
    .map_err(|e| format!("aggregate root: {e}"))?;
  eprintln!(
    "[lanes] verify root input ({} trace shards): batch_verify_s {:.3}s",
    batch.proofs.len(),
    t_verify.elapsed().as_secs_f64(),
  );
  let claims = serialize_claims(&[&outer]);
  let ixvm_vk_mode = if aggr.fixed_ixvm_key().is_some() {
    IxvmVkMode::FixedInCircuit
  } else {
    IxvmVkMode::Dynamic
  };
  let keys = Keys { allowed, ixvm: &[], aggr: aggr.key() };
  let streams = streams::wrap_with_mode(
    keys,
    ixvm_vk_mode,
    aggregate_controller::protocol::shape_code(ChildKind::Aggr, None),
    Transport { kind: ChildKind::Aggr, proof: raw, claims: &claims },
  );
  let pool = record_pool::RecordPool::new(usize::MAX / 2, 16 << 20);
  let reservation = pool
    .try_admit()
    .map_err(|e| format!("record admission: {e:?}"))?
    .ok_or("record pool refused admission")?;
  let (args, record) =
    execute_aggr_streams(aggr, &streams, &public_args, &reservation)
      .map_err(String::from)?;
  drop(streams);
  Ok((outer, args, record))
}

/// Like [`normalize_root`], taking the 80-byte `allowed` identity blob directly
/// without loading or preparing the `IxVM` system.
///
/// Shape-1 (`ChildKind::Aggr`) root wrapping never verifies a `kind = 0`
/// (`IxVM`) child; `allowed` is validated against `aggr`'s verifying key, entry
/// index, and optional baked-in `FixedIxvmKey` digest before execution.
pub fn normalize_root_with_allowed(
  config: &NormalizeConfig,
  aggr: &System,
  allowed: &[u8],
  log_heights: &[u8],
  claim: &[u8],
  proof: &[u8],
) -> Result<Vec<u8>, String> {
  let mut prove_options = config.options.clone();
  prove_options.fixed_log_heights = Some(log_heights.to_vec());
  prove_options.validate()?;
  validate_lane_device(0, config.device)?;
  let aggr_id = aggr.identity(AGGR_ENTRY, 16)?;
  if aggr_id.call_channel != FORMAL_CALL_CHANNEL {
    return Err("claim lacks its call namespace".into());
  }
  validate_allowed_for_aggr(aggr, aggr_id.function_index, allowed)?;
  let workspace = normalize_workspace(config)?;
  let threads = thread::available_parallelism().map_or(1, usize::from).max(1);

  // Overlap Aggr prover setup on the target device with CPU stream execution.
  let (prover_res, wrap_res) = thread::scope(|scope| {
    let prover_handle = scope.spawn(|| aggr.prover(config.device));
    let wrap_res = execute_root_wrap_with_allowed(aggr, allowed, claim, proof);
    let prover_res = prover_handle.join().unwrap_or_else(|_panic| {
      Err("aggr prover initialization thread panicked".into())
    });
    (prover_res, wrap_res)
  });
  let (outer, args, record) = wrap_res?;
  let prover = prover_res?;
  let prover_claim: Vec<u64> = prover
    .claim(AGGR_ENTRY, &args, &[])?
    .iter()
    .map(PrimeField64::as_canonical_u64)
    .collect();
  if prover_claim != outer {
    return Err("normalized root prover outer claim mismatch".into());
  }

  let thread_pool = rayon::ThreadPoolBuilder::new()
    .num_threads(threads)
    .build()
    .map_err(|e| e.to_string())?;
  let feed = ShardFeed::new(threads)?;
  prove_options.device = config.device;
  prove_options.single_shard = false;
  prove_options.max_ram_bytes = Some(workspace as u64);
  let prepared = thread_pool
    .install(|| {
      prepare_host_with(
        &prover,
        record,
        AGGR_ENTRY,
        &args,
        &prove_options,
        None,
      )
    })
    .map_err(String::from)?;
  let normalized = prove_prepared_with(
    &prover,
    &thread_pool,
    &feed,
    "aggregate",
    &prepared,
    &[],
    &prove_options,
    false,
    workspace,
  )?;
  let t_verify = Instant::now();
  aggr
    .verifier()
    .verify_batch(AGGR_ENTRY, &args, &[], &normalized)
    .map_err(|e| format!("normalized root: {e}"))?;
  eprintln!(
    "[lanes] verify normalized root ({} trace shards): batch_verify_s {:.3}s",
    normalized.proofs.len(),
    t_verify.elapsed().as_secs_f64(),
  );
  if normalized.proofs.len() != 1 {
    return Err(format!(
      "the normalized root has {} trace shards, not one",
      normalized.proofs.len()
    ));
  }
  normalized.to_bytes().map_err(|e| e.to_string())
}

/// Wrap the aggregate root `proof` (an encoded `IXAGGR2` proof) of `claim`
/// once more with `ix_aggr` and prove the wrap as one trace shard with every
/// circuit active at the log2 heights `log_heights`, in system circuit
/// order. Every root that fits those heights then has a proof of one shape,
/// which a verifier circuit fixed in advance checks. The root is verified
/// before it is wrapped and the wrap after it is proved; returns the raw
/// proof of the wrap, whose outer claim is the root's.
pub fn normalize_root(
  config: &NormalizeConfig,
  ixvm: &System,
  aggr: &System,
  log_heights: &[u8],
  claim: &[u8],
  proof: &[u8],
) -> Result<Vec<u8>, String> {
  let allowed = allowed_for_systems(ixvm, aggr)?;
  normalize_root_with_allowed(config, aggr, &allowed, log_heights, claim, proof)
}

/// Like [`normalize_root_with_allowed`], proving the single-shard all-active
/// wrap under compact 8-ary FRI for `profile` (`cap_height = 0, mla = 3,
/// lfp = min(8, min_log - 1)`), without loading or preparing the `IxVM` system.
///
/// When `profile`'s commitment parameters match `aggr`'s (default
/// [`CompactRootProfile::Lb2`]), reuses `aggr`'s compiled circuits directly via
/// [`System::prover_with_fri`] (< 5 ms prover init, ~71.6 GiB peak VRAM, zero
/// NVMe spill on 96 GiB GPUs).
pub fn normalize_root_compact_with_profile_and_allowed(
  config: &NormalizeConfig,
  aggr: &System,
  allowed: &[u8],
  log_heights: &[u8],
  claim: &[u8],
  proof: &[u8],
  profile: CompactRootProfile,
) -> Result<NormalizedCompactRoot, String> {
  let (cp, fp) = compact_root_parameters_for_profile(log_heights, profile)?;
  let mut prove_options = config.options.clone();
  prove_options.fixed_log_heights = Some(log_heights.to_vec());
  prove_options.validate()?;
  validate_lane_device(0, config.device)?;
  let aggr_id = aggr.identity(AGGR_ENTRY, 16)?;
  if aggr_id.call_channel != FORMAL_CALL_CHANNEL {
    return Err("claim lacks its call namespace".into());
  }
  validate_allowed_for_aggr(aggr, aggr_id.function_index, allowed)?;
  let workspace = normalize_workspace(config)?;
  let threads = thread::available_parallelism().map_or(1, usize::from).max(1);
  let reuse_aggr_circuits =
    cp.log_blowup == aggr.parameters().log_blowup && cp.cap_height == 0;

  // Overlap compact prover setup on the target device with CPU stream execution.
  let (prover_res, wrap_res) = thread::scope(|scope| {
    let prover_handle = scope.spawn(|| -> Result<Prover, String> {
      if reuse_aggr_circuits {
        aggr.prover_with_fri(fp, COMPACT_ROOT_SHAPE_LIMITS, config.device)
      } else {
        let plan = aggr.program().plan()?;
        aiur::trace::stark::Backend::for_batch_on_device_with_fri(
          plan,
          cp,
          fp,
          COMPACT_ROOT_SHAPE_LIMITS,
          config.device,
        )
      }
    });
    let wrap_res = execute_root_wrap_with_allowed(aggr, allowed, claim, proof);
    let prover_res = prover_handle.join().unwrap_or_else(|_panic| {
      Err("compact root prover initialization thread panicked".into())
    });
    (prover_res, wrap_res)
  });
  let (outer, args, record) = wrap_res?;
  let compact_prover = prover_res?;
  let verifying_key = compact_prover.verifying_key_bytes()?;
  let compact_claim: Vec<u64> = compact_prover
    .claim(AGGR_ENTRY, &args, &[])?
    .iter()
    .map(PrimeField64::as_canonical_u64)
    .collect();
  if compact_claim != outer {
    return Err("compact root prover outer claim mismatch".into());
  }

  let thread_pool = rayon::ThreadPoolBuilder::new()
    .num_threads(threads)
    .build()
    .map_err(|e| e.to_string())?;
  let feed = ShardFeed::new(threads)?;
  prove_options.device = config.device;
  prove_options.single_shard = false;
  prove_options.max_ram_bytes = Some(workspace as u64);
  let prepared = thread_pool
    .install(|| {
      prepare_host_with(
        &compact_prover,
        record,
        AGGR_ENTRY,
        &args,
        &prove_options,
        None,
      )
    })
    .map_err(String::from)?;
  let normalized = prove_prepared_with(
    &compact_prover,
    &thread_pool,
    &feed,
    "compact-root",
    &prepared,
    &[],
    &prove_options,
    false,
    workspace,
  )?;
  compact_prover
    .verify_normalized(AGGR_ENTRY, &args, &[], &normalized)
    .map_err(|e| format!("compact normalized root: {e}"))?;
  if normalized.proofs.len() != 1 {
    return Err(format!(
      "the compact normalized root has {} trace shards, not one",
      normalized.proofs.len()
    ));
  }
  let raw = normalized.to_bytes().map_err(|e| e.to_string())?;
  eprintln!(
    "[normalize] compact 8-ary root ({}): lb={} q={} qpow={} mla={} lfp={} ({} bytes)",
    profile.label(),
    cp.log_blowup,
    fp.num_queries,
    fp.query_proof_of_work_bits,
    fp.max_log_arity,
    fp.log_final_poly_len,
    raw.len(),
  );
  Ok(NormalizedCompactRoot { verifying_key, proof: raw })
}

/// Like [`normalize_root_compact_with_profile_and_allowed`], selecting the
/// compact-root profile from `IX_COMPACT_ROOT_LB` (default
/// [`CompactRootProfile::Lb2`]).
pub fn normalize_root_compact_with_allowed(
  config: &NormalizeConfig,
  aggr: &System,
  allowed: &[u8],
  log_heights: &[u8],
  claim: &[u8],
  proof: &[u8],
) -> Result<NormalizedCompactRoot, String> {
  let profile = CompactRootProfile::from_env()?;
  normalize_root_compact_with_profile_and_allowed(
    config,
    aggr,
    allowed,
    log_heights,
    claim,
    proof,
    profile,
  )
}

/// Like [`normalize_root`], proving the single-shard all-active wrap under the
/// active compact 8-ary FRI profile (`IX_COMPACT_ROOT_LB`, default
/// [`CompactRootProfile::Lb2`]: `lb=2, q=108, qpow=28, mla=3,
/// lfp=min(8, min_log - 1)`).
pub fn normalize_root_compact(
  config: &NormalizeConfig,
  ixvm: &System,
  aggr: &System,
  log_heights: &[u8],
  claim: &[u8],
  proof: &[u8],
) -> Result<NormalizedCompactRoot, String> {
  let allowed = allowed_for_systems(ixvm, aggr)?;
  normalize_root_compact_with_allowed(
    config,
    aggr,
    &allowed,
    log_heights,
    claim,
    proof,
  )
}

#[cfg(test)]
mod tests {
  use super::*;
  use std::path::Path;

  const GROUPING_FIXTURE: &str =
    concat!(env!("CARGO_MANIFEST_DIR"), "/../aiur/tests/fixtures/grouping.ixa");
  const MEMORY_FIXTURE: &str =
    concat!(env!("CARGO_MANIFEST_DIR"), "/../aiur/tests/fixtures/memory.ixa");

  fn load_system(path: &str, params: ProtocolParameters) -> System {
    let program = crate::load_program(Path::new(path)).unwrap();
    System::prepare(&program, params).unwrap()
  }

  #[test]
  fn cache_fri_bytes_follow_the_key_layout() {
    let parameters = aiur::trace::stark::Parameters::default();
    let bytes = fri_parameter_bytes(parameters);
    assert_eq!(bytes.len(), 40);
    assert_eq!(&bytes[8..16], &1u64.to_le_bytes());
    assert_eq!(&bytes[16..24], &(parameters.num_queries as u64).to_le_bytes());
  }

  #[test]
  fn magic_prefixes_select_the_kind() {
    assert_eq!(magic(ChildKind::Ixvm), b"IXAIUR2\0");
    assert_eq!(magic(ChildKind::Aggr), b"IXAGGR2\0");
    assert_eq!(ProverChildKind::from(ChildKind::Ixvm).magic(), IXVM_MAGIC);
    assert_eq!(ProverChildKind::from(ChildKind::Aggr).magic(), AGGR_MAGIC);
    let dyn_kind = ProverChildKind::dynamic(Digest([0xAB; 32]), "Prog::main0");
    assert_eq!(dyn_kind.magic(), DYNAMIC_MAGIC);
    assert_eq!(dyn_kind.label(), "dynamic");
  }

  #[test]
  fn lru_cache_evicts_least_recently_used_and_refreshes_on_hit() {
    assert!(LruCache::<u32, u32>::new(0).is_err());
    let mut cache = LruCache::new(2).unwrap();
    assert!(cache.is_empty());
    assert_eq!(cache.capacity(), 2);

    assert_eq!(cache.insert(1, 10), None);
    assert_eq!(cache.insert(2, 20), None);
    assert_eq!(cache.len(), 2);

    // Refresh key 1 so key 2 becomes least recently used.
    assert_eq!(cache.get(&1), Some(&10));
    assert_eq!(cache.insert(3, 30), Some((2, 20)));
    assert!(cache.contains_key(&1));
    assert!(!cache.contains_key(&2));
    assert!(cache.contains_key(&3));

    // Updating an existing key refreshes it without evicting.
    assert_eq!(cache.insert(1, 11), None);
    assert_eq!(cache.insert(4, 40), Some((3, 30)));
    assert_eq!(cache.get(&1), Some(&11));
    assert_eq!(cache.remove(&1), Some(11));
    assert_eq!(cache.len(), 1);
  }

  #[test]
  fn dynamic_registry_rejects_mismatched_parameters_and_enforces_lru() {
    let default_params = ProtocolParameters::default();
    let other_params = ProtocolParameters {
      num_queries: default_params.num_queries + 1,
      ..default_params
    };
    let grouping = load_system(GROUPING_FIXTURE, default_params);
    let memory = load_system(MEMORY_FIXTURE, default_params);
    let mismatched = load_system(GROUPING_FIXTURE, other_params);

    let registry = DynamicCircuitRegistry::new(default_params, 1).unwrap();
    assert!(registry.register(mismatched).is_err());
    assert!(registry.is_empty());

    let d_group = registry.register(grouping).unwrap();
    assert_eq!(registry.len(), 1);
    assert!(registry.contains(d_group).unwrap());
    assert!(registry.get(d_group).is_ok());

    // Capacity is 1: registering `memory` evicts `grouping`.
    let d_mem = registry.register(memory).unwrap();
    assert_ne!(d_group, d_mem);
    assert_eq!(registry.len(), 1);
    assert!(!registry.contains(d_group).unwrap());
    assert!(registry.contains(d_mem).unwrap());
    assert!(registry.get(d_group).is_err());
    assert!(registry.remove(d_mem).unwrap());
    assert!(registry.is_empty());
  }

  #[test]
  fn dynamic_registry_proves_verifies_and_evicts_cached_provers() {
    let params = ProtocolParameters::default();
    let grouping = load_system(GROUPING_FIXTURE, params);
    let memory = load_system(MEMORY_FIXTURE, params);

    let registry = DynamicCircuitRegistry::new(params, 2).unwrap();
    let d_group = registry.register(grouping.clone()).unwrap();
    let d_mem = registry.register(memory.clone()).unwrap();

    // Per-lane prover cache bounded to capacity 1 so switching circuits tests
    // lazy instantiation + LRU eviction while sharing RecordPool / ThreadPool / ShardFeed.
    let cache = DynamicProverCache::new(None, 1).unwrap();
    let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
    let feed = ShardFeed::new(1).unwrap();
    let record_pool = record_pool::RecordPool::new(usize::MAX / 2, 16 << 20);
    let options =
      Options { max_ram_bytes: Some(2 << 30), ..Options::default() };
    let workspace = 2 << 30;

    // 1. Prove & verify `Grouped::run([3]) = [140]` via dynamic registry.
    let group_hints =
      default_ixcc_hints(grouping.program().checked().field()).unwrap();
    let res1 = record_pool.try_admit().unwrap().unwrap();
    let group_proof = registry
      .prove(
        &cache,
        &pool,
        &feed,
        d_group,
        "Grouped::run",
        &[3],
        &group_hints,
        &options,
        workspace,
        &res1,
      )
      .unwrap();
    drop(res1);
    assert_eq!(group_proof.output, vec![140]);
    assert_eq!(group_proof.shards, 1);
    assert_eq!(group_proof.claim[0], FORMAL_CALL_CHANNEL);
    assert_eq!(cache.len(), 1);
    assert!(cache.contains(d_group).unwrap());

    // Round-trip encode/decode and verify honest + reject tampered claims.
    let encoded = group_proof.encode();
    let decoded = DynamicProof::decode(
      d_group,
      "Grouped::run",
      group_proof.claim.clone(),
      group_proof.output.clone(),
      &encoded,
    )
    .unwrap();
    registry.verify(d_group, "Grouped::run", &[3], &[140], &decoded).unwrap();
    assert!(
      registry.verify(d_group, "Grouped::run", &[3], &[141], &decoded).is_err()
    );
    assert!(
      registry.verify(d_group, "Grouped::run", &[4], &[140], &decoded).is_err()
    );
    assert!(
      registry.verify(d_mem, "Grouped::run", &[3], &[140], &decoded).is_err()
    );

    // 2. Prove & verify `root([3, 0, 7]) = [7]` on `memory.ixa` (with active ROM
    //    `MEMSEG = 16` boundary closures), evicting `grouping`'s prover from `cache`.
    let mem_hints =
      default_ixcc_hints(memory.program().checked().field()).unwrap();
    let res2 = record_pool.try_admit().unwrap().unwrap();
    let mem_proof = registry
      .prove(
        &cache,
        &pool,
        &feed,
        d_mem,
        "root",
        &[3, 0, 7],
        &mem_hints,
        &options,
        workspace,
        &res2,
      )
      .unwrap();
    drop(res2);
    assert_eq!(mem_proof.output, vec![7]);
    assert_eq!(mem_proof.shards, 1);
    assert_eq!(cache.len(), 1);
    assert!(!cache.contains(d_group).unwrap());
    assert!(cache.contains(d_mem).unwrap());

    registry.verify(d_mem, "root", &[3, 0, 7], &[7], &mem_proof).unwrap();
    assert!(
      registry.verify(d_mem, "root", &[3, 0, 7], &[8], &mem_proof).is_err()
    );
    // Previously proved `grouping` proof still verifies via `DynamicCircuitRegistry`
    // even after its prover was evicted from the lane cache.
    registry
      .verify(d_group, "Grouped::run", &[3], &[140], &group_proof)
      .unwrap();
  }

  #[test]
  fn deferred_prover_overlaps_and_lazy_inits_once() {
    let params = ProtocolParameters::default();
    let system = load_system(GROUPING_FIXTURE, params);

    // Lazy prover builds nothing until warmed or requested.
    let lazy =
      Arc::new(DeferredProver::lazy(0, ChildKind::Aggr, system.clone(), None));
    assert!(lazy.cell.get().is_none());

    // Warming starts background init; concurrent callers share one Prover.
    lazy.warm();
    lazy.warm();
    let results: Vec<Vec<u8>> = thread::scope(|scope| {
      let handles: Vec<_> = (0..4)
        .map(|_| {
          let lazy = Arc::clone(&lazy);
          scope
            .spawn(move || lazy.get().unwrap().verifying_key_bytes().unwrap())
        })
        .collect();
      handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    for key in &results {
      assert_eq!(key.as_slice(), system.key());
    }

    // Background-spawned prover resolves with identical VK bytes.
    let eager = DeferredProver::spawn_background(
      0,
      ChildKind::Ixvm,
      system.clone(),
      None,
    )
    .unwrap();
    assert_eq!(
      eager.get().unwrap().verifying_key_bytes().unwrap().as_slice(),
      system.key()
    );

    // Dropping an un-awaited background prover joins cleanly.
    let dropped =
      DeferredProver::spawn_background(1, ChildKind::Ixvm, system, None)
        .unwrap();
    drop(dropped);
  }

  #[test]
  fn aggr_prover_warms_in_background_after_ixvm_ready() {
    let params = ProtocolParameters::default();
    let system = load_system(GROUPING_FIXTURE, params);
    let provers = [
      DeferredProver::spawn_background(
        0,
        ChildKind::Ixvm,
        system.clone(),
        None,
      )
      .unwrap(),
      DeferredProver::lazy(0, ChildKind::Aggr, system.clone(), None),
    ];
    let lane = Lane {
      provers,
      dynamic_provers: DynamicProverCache::new(None, 1).unwrap(),
      pool: rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap(),
      feed: ShardFeed::new(1).unwrap(),
      device: None,
    };

    // Before the first claim proves, `Aggr` stays idle (zero startup contention).
    assert!(lane.provers[index(ChildKind::Aggr)].cell.get().is_none());
    assert!(matches!(
      *lane.provers[index(ChildKind::Aggr)].init.lock().unwrap(),
      ProverInitState::Idle
    ));

    // Once `Ixvm` is ready on the first claim, `Aggr` begins warming in the background.
    let ixvm = lane.ensure_ixvm_and_warm_aggr().unwrap();
    assert_eq!(ixvm.verifying_key_bytes().unwrap().as_slice(), system.key());
    assert!(!matches!(
      *lane.provers[index(ChildKind::Aggr)].init.lock().unwrap(),
      ProverInitState::Idle
    ));

    // The warmed `Aggr` prover resolves cleanly with matching VK bytes and
    // repeated warm calls remain idempotent.
    let aggr = lane.prover(ChildKind::Aggr).unwrap();
    assert_eq!(aggr.verifying_key_bytes().unwrap().as_slice(), system.key());
    assert_eq!(
      lane
        .ensure_ixvm_and_warm_aggr()
        .unwrap()
        .verifying_key_bytes()
        .unwrap()
        .as_slice(),
      system.key()
    );
  }

  #[test]
  fn compact_root_parameters_and_8ary_normalized_proof_roundtrip() {
    assert_eq!(CompactRootProfile::default(), CompactRootProfile::Lb2);
    assert_eq!(CompactRootProfile::parse("").unwrap(), CompactRootProfile::Lb2);
    assert_eq!(
      CompactRootProfile::parse("2").unwrap(),
      CompactRootProfile::Lb2
    );
    assert_eq!(
      CompactRootProfile::parse("lb2").unwrap(),
      CompactRootProfile::Lb2
    );
    assert_eq!(
      CompactRootProfile::parse("3").unwrap(),
      CompactRootProfile::Lb3
    );
    assert_eq!(
      CompactRootProfile::parse("lb3").unwrap(),
      CompactRootProfile::Lb3
    );
    assert_eq!(
      CompactRootProfile::parse("4").unwrap(),
      CompactRootProfile::Lb4
    );
    assert_eq!(
      CompactRootProfile::parse("lb4").unwrap(),
      CompactRootProfile::Lb4
    );
    assert!(CompactRootProfile::parse("1").is_err());
    assert!(CompactRootProfile::parse("5").is_err());
    assert!(CompactRootProfile::parse("bogus").is_err());

    assert!(
      compact_root_parameters_for_profile(&[], CompactRootProfile::Lb2)
        .is_err()
    );
    assert!(
      compact_root_parameters_for_profile(&[0, 5], CompactRootProfile::Lb2)
        .is_err()
    );
    for (profile, expected_lb, expected_q) in [
      (CompactRootProfile::Lb2, 2usize, 108usize),
      (CompactRootProfile::Lb3, 3, 70),
      (CompactRootProfile::Lb4, 4, 58),
    ] {
      for (logs, expected_lfp) in [
        (&[1u8][..], 0usize),
        (&[2, 5][..], 1),
        (&[5, 10][..], 4),
        (&[9, 16][..], 8),
        (&[12, 20][..], 8),
      ] {
        let (cp, fp) =
          compact_root_parameters_for_profile(logs, profile).unwrap();
        assert_eq!(cp.log_blowup, expected_lb);
        assert_eq!(cp.cap_height, 0);
        assert_eq!(fp.num_queries, expected_q);
        assert_eq!(fp.commit_proof_of_work_bits, 0);
        assert_eq!(fp.query_proof_of_work_bits, 28);
        assert_eq!(fp.max_log_arity, 3);
        assert_eq!(fp.log_final_poly_len, expected_lfp);
      }
    }

    let grouping = load_system(GROUPING_FIXTURE, ProtocolParameters::default());
    let std_vk =
      aiur::trace::stark::VerifyingKey::from_bytes(grouping.key()).unwrap();
    let logs: Vec<u8> = std_vk
      .system()
      .circuits
      .iter()
      .map(|c| {
        if c.preprocessed_height != 0 {
          u8::try_from(c.preprocessed_height.ilog2()).unwrap()
        } else {
          5
        }
      })
      .collect();

    // Every profile derives a valid compact-root VK rejected by the binary decoder.
    for profile in CompactRootProfile::ALL {
      let (cp, fp) =
        compact_root_parameters_for_profile(&logs, profile).unwrap();
      let derived_vk =
        compact_root_verifying_key_for_profile(&grouping, &logs, profile)
          .unwrap();
      assert!(
        aiur::trace::stark::VerifyingKey::from_bytes(&derived_vk).is_err()
      );
      let parsed_vk = aiur::trace::stark::VerifyingKey::from_bytes_with_shape(
        &derived_vk,
        COMPACT_ROOT_SHAPE_LIMITS,
      )
      .unwrap();
      assert_eq!(parsed_vk.commitment_parameters().log_blowup, cp.log_blowup);
      assert_eq!(parsed_vk.commitment_parameters().cap_height, cp.cap_height);
      let parsed_fp = parsed_vk.fri_parameters();
      assert_eq!(parsed_fp.log_final_poly_len, fp.log_final_poly_len);
      assert_eq!(parsed_fp.max_log_arity, fp.max_log_arity);
      assert_eq!(parsed_fp.num_queries, fp.num_queries);
      assert_eq!(
        parsed_fp.commit_proof_of_work_bits,
        fp.commit_proof_of_work_bits
      );
      assert_eq!(
        parsed_fp.query_proof_of_work_bits,
        fp.query_proof_of_work_bits
      );
      assert_eq!(parsed_vk.clone().to_bytes(), derived_vk);
    }

    // Fast-path Lb2 VK must be byte-for-byte identical to full circuit rebuild.
    let (cp_lb2, fp_lb2) =
      compact_root_parameters_for_profile(&logs, CompactRootProfile::Lb2)
        .unwrap();
    let fast_lb2_vk = compact_root_verifying_key_for_profile(
      &grouping,
      &logs,
      CompactRootProfile::Lb2,
    )
    .unwrap();
    let plan = grouping.program().plan().unwrap();
    let rebuilt_lb2_vk =
      aiur::trace::stark::Backend::for_batch_verification_with_fri(
        plan,
        cp_lb2,
        fp_lb2,
        COMPACT_ROOT_SHAPE_LIMITS,
      )
      .unwrap()
      .verifying_key_bytes()
      .unwrap();
    assert_eq!(fast_lb2_vk, rebuilt_lb2_vk);

    // Prove a real single-shard all-active 8-ary Lb2 compact root using the
    // fast `System::prover_with_fri` circuit-reuse path and verify it through
    // both the prover and the independently decoded VerifyingKey.
    let parsed_lb2_vk =
      aiur::trace::stark::VerifyingKey::from_bytes_with_shape(
        &fast_lb2_vk,
        COMPACT_ROOT_SHAPE_LIMITS,
      )
      .unwrap();
    let compact_prover = grouping
      .prover_with_fri(fp_lb2, COMPACT_ROOT_SHAPE_LIMITS, None)
      .unwrap();
    assert_eq!(compact_prover.verifying_key_bytes().unwrap(), fast_lb2_vk);

    let checked = grouping.program().checked();
    let decoded_args = checked.field().decode(&[3]).unwrap();
    let channels = default_ixcc_hints(checked.field()).unwrap();
    let hints = checked.prepare_hint_channels(&[], &channels).unwrap();
    let record_pool = record_pool::RecordPool::new(usize::MAX / 2, 16 << 20);
    let res = record_pool.try_admit().unwrap().unwrap();
    let (record, _) = grouping.program().executor().execute(
      &hints,
      "Grouped::run",
      decoded_args.clone(),
      &res,
    );
    let record = record.unwrap();
    let output = record.output.clone();
    let public_args = grouping
      .program()
      .plan()
      .unwrap()
      .public_args(&record, "Grouped::run", &decoded_args)
      .unwrap();
    let prove_options = Options {
      fixed_log_heights: Some(logs.clone()),
      max_ram_bytes: Some(2 << 30),
      ..Options::default()
    };
    let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
    let feed = ShardFeed::new(2).unwrap();
    let prepared = pool
      .install(|| {
        prepare_host_with(
          &compact_prover,
          record,
          "Grouped::run",
          &public_args,
          &prove_options,
          None,
        )
      })
      .unwrap();
    let proof = prove_prepared_with(
      &compact_prover,
      &pool,
      &feed,
      "compact-root-test",
      &prepared,
      &output,
      &prove_options,
      false,
      2 << 30,
    )
    .unwrap();
    assert_eq!(proof.proofs.len(), 1);
    assert_eq!(proof.preamble.headers[0].log_degrees, logs);
    compact_prover
      .verify_normalized("Grouped::run", &public_args, &output, &proof)
      .unwrap();
    let claim =
      compact_prover.claim("Grouped::run", &public_args, &output).unwrap();
    parsed_lb2_vk.verify_normalized(&[claim], &proof).unwrap();
  }

  #[test]
  fn validate_allowed_for_aggr_enforces_binding() {
    let grouping = load_system(GROUPING_FIXTURE, ProtocolParameters::default());
    let aggr_index = 42u64;
    let valid = allowed_blob(b"ixvm-key", 7, grouping.key(), aggr_index);
    validate_allowed_for_aggr(&grouping, aggr_index, &valid).unwrap();

    // Wrong length rejected.
    assert!(
      validate_allowed_for_aggr(&grouping, aggr_index, &valid[..79]).is_err()
    );
    let mut too_long = valid.clone();
    too_long.push(0);
    assert!(
      validate_allowed_for_aggr(&grouping, aggr_index, &too_long).is_err()
    );

    // Tampered aggr VK digest rejected.
    let mut bad_vk = valid.clone();
    bad_vk[40] ^= 1;
    assert!(validate_allowed_for_aggr(&grouping, aggr_index, &bad_vk).is_err());

    // Wrong aggr entry index rejected.
    assert!(
      validate_allowed_for_aggr(&grouping, aggr_index + 1, &valid).is_err()
    );
  }

  #[test]
  fn select_ixvm_vk_mode_enforces_fixed_key_binding() {
    let params = ProtocolParameters::default();
    let grouping = load_system(GROUPING_FIXTURE, params);
    let memory = load_system(MEMORY_FIXTURE, params);

    // Dynamic-VK aggregation (`fixed_ixvm_key == None`) selects `Dynamic`.
    assert_eq!(
      select_ixvm_vk_mode(grouping.key(), None).unwrap(),
      IxvmVkMode::Dynamic
    );

    // Construct exact `FixedIxvmKeyInfo` from `grouping.key()`.
    let (sys, cp, fp) = stark_key::from_bytes(grouping.key()).unwrap();
    let mut nodes = 0usize;
    let mut ids = 0usize;
    let mut lookups = 0usize;
    for c in &sys.circuits {
      nodes += c.graph.nodes.len();
      ids += c.graph.zeros.len();
      lookups += c.graph.lookups.len();
      for lk in &c.graph.lookups {
        ids += lk.args.len();
      }
    }
    let fixed = crate::fixed_ixvm_key::FixedIxvmKeyInfo {
      vk_digest: *blake3::hash(grouping.key()).as_bytes(),
      system_vk_digest: sys.vk_digest,
      params: [
        u16::try_from(cp.log_blowup).unwrap(),
        u16::try_from(cp.cap_height).unwrap(),
        u16::try_from(fp.log_final_poly_len).unwrap(),
        u16::try_from(fp.max_log_arity).unwrap(),
        u16::try_from(fp.num_queries).unwrap(),
        u16::try_from(fp.commit_proof_of_work_bits).unwrap(),
        u16::try_from(fp.query_proof_of_work_bits).unwrap(),
      ],
      circuit_count: sys.circuits.len(),
      node_count: nodes,
      id_count: ids,
      lookup_count: lookups,
      tlimb_count: 18 + 7 * sys.circuits.len(),
      preprocessed_commit: sys
        .preprocessed_commit
        .as_ref()
        .map(|c| c.roots()[0]),
    };

    // Matching kind=0 IxVM VK selects `FixedInCircuit`.
    assert_eq!(
      select_ixvm_vk_mode(grouping.key(), Some(&fixed)).unwrap(),
      IxvmVkMode::FixedInCircuit
    );

    // Wrong kind=0 IxVM VK (`memory.key()`) must fail closed.
    let err = select_ixvm_vk_mode(memory.key(), Some(&fixed)).unwrap_err();
    assert!(err.contains("pins IxVM VK digest"), "{err}");

    // Tampered kind=0 VK bytes must fail closed.
    let mut tampered = grouping.key().to_vec();
    tampered[0] ^= 1;
    assert!(select_ixvm_vk_mode(&tampered, Some(&fixed)).is_err());
  }

  #[test]
  fn prove_prepared_unverified_and_background_verify_fail_closed() {
    let grouping = load_system(GROUPING_FIXTURE, ProtocolParameters::default());
    let prover = grouping.prover(None).unwrap();
    let checked = grouping.program().checked();
    let decoded_args = checked.field().decode(&[3]).unwrap();
    let channels = default_ixcc_hints(checked.field()).unwrap();
    let hints = checked.prepare_hint_channels(&[], &channels).unwrap();
    let record_pool = record_pool::RecordPool::new(usize::MAX / 2, 16 << 20);
    let res = record_pool.try_admit().unwrap().unwrap();
    let (record, _) = grouping.program().executor().execute(
      &hints,
      "Grouped::run",
      decoded_args.clone(),
      &res,
    );
    let record = record.unwrap();
    let output = record.output.clone();
    let public_args = grouping
      .program()
      .plan()
      .unwrap()
      .public_args(&record, "Grouped::run", &decoded_args)
      .unwrap();
    let prove_options =
      Options { max_ram_bytes: Some(2 << 30), ..Options::default() };
    let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
    let feed = ShardFeed::new(2).unwrap();
    let prepared = pool
      .install(|| {
        prepare_host_with(
          &prover,
          record,
          "Grouped::run",
          &public_args,
          &prove_options,
          None,
        )
      })
      .unwrap();
    let proof = prove_prepared_with_verify(
      &prover,
      &pool,
      &feed,
      "unverified-test",
      &prepared,
      &output,
      &prove_options,
      false,
      2 << 30,
      false,
    )
    .unwrap();
    // Valid proof passes offloaded CPU batch verification before and after
    // `FormalProof` serialization round-trip.
    let formal = FormalProof::new(ChildKind::Ixvm, &proof).unwrap();
    let decoded = BatchProof::from_bytes(&formal.raw).unwrap();
    grouping
      .verifier()
      .verify_batch("Grouped::run", &public_args, &output, &decoded)
      .unwrap();

    // Tampering serialized proof bytes must fail closed.
    let mut tampered_raw = formal.raw.to_vec();
    let mid = tampered_raw.len() / 2;
    tampered_raw[mid] ^= 0xff;
    let tampered_res = BatchProof::from_bytes(&tampered_raw)
      .map_err(|e| e.to_string())
      .and_then(|batch| {
        grouping.verifier().verify_batch(
          "Grouped::run",
          &public_args,
          &output,
          &batch,
        )
      });
    assert!(tampered_res.is_err());

    // Valid proof against mismatched public args must fail closed in
    // `verify_batch`.
    let mut wrong_args = public_args.clone();
    wrong_args[0] = checked.field().decode(&[999]).unwrap()[0];
    assert!(
      grouping
        .verifier()
        .verify_batch("Grouped::run", &wrong_args, &output, &decoded)
        .is_err()
    );
  }
}

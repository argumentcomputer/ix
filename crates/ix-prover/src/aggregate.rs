//! The formal provers behind the aggregate controller: `IxVM::verify_claim`
//! for environment claims and `MultiStark::ix_aggr` for joins and root
//! wraps. The controller decides what runs when; this adapter
//! executes, proves, verifies and encodes one unit of work using streamed
//! shard proving (`ShardFeed` + `prove_stage_1_streaming`).
//!
//! On CUDA lanes, each [`Lane`] serializes GPU prover initialization against
//! active proving via `Lane::gpu_use`, skips background warming of the idle
//! prover to avoid concurrent default-pool VRAM fragmentation, and trims
//! retained CUDA device memory pools (`release_device_memory`) cleanly on
//! `Ixvm` ↔ `Aggr` arena switches.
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
    atomic::{AtomicU64, AtomicUsize, Ordering},
    mpsc,
  },
  thread::{self, JoinHandle},
  time::Instant,
};

use aggregate_controller::{
  Backend, BackendSlot, ChildProof, ExtraNode, Identity, PrepareFailure,
  ProvenAggregate, ProvenClaim, Run, catalog,
  discharge::BindingSource,
  lanes::{self, cell_workspace},
  plan::{PlanOp, QuadJoinMode},
  protocol::{ChildKind, WordIdentity, packed_digest},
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
  protocol::{Kind, Options, ProtocolMode},
  request::{
    LazyAssumedCache, LeafAdvice, bind_advice, bind_advice_with_blobs,
    leaf_advice,
  },
  system::{Program, ProtocolParameters, Prover, System},
  v7::{
    DEFAULT_E2E_V7_PARAMETERS, DEFAULT_V7_SHARD_MAX_ROWS, V7System, V7ZkSystem,
    configured_v7_kind_max_cells, configured_v7_lever3c_mode,
    configured_v7_params, configured_v7_retention,
    configured_v7_shard_max_cells_for_device,
    configured_v7_shard_max_rows_for_device, v7_params_label,
  },
  whir::{
    WHIR_DEFAULT_QUERY_POW_BITS, WhirConfig, WhirDevice, WhirHop4Proof,
    WhirMode, WhirPreset, prove_bound_root_d2,
  },
};

pub const AGGR_ENTRY: &str = "MultiStark::ix_aggr";
/// The call namespace of formal entry claims.
const FORMAL_CALL_CHANNEL: u64 = 1;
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

  /// Magic prefix for Pure Protocol `v7` (`IXV7LF0\0` / `IXV7AG0\0`) or
  /// dynamic (`IXAIURD\0`) proofs. Never used by retired Protocol `v6`
  /// [`Formal`] (which fails closed).
  pub fn magic(&self) -> &'static [u8] {
    match self {
      Self::Ixvm => IXVM_V7_MAGIC,
      Self::Aggr => AGGR_V7_MAGIC,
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
    let batch =
      aiur::trace::stark::decode_batch_proof(raw).map_err(|e| e.to_string())?;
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
    let batch = aiur::trace::stark::decode_batch_proof(&proof.raw)
      .map_err(|e| e.to_string())?;
    if batch.to_bytes().map_err(|e| e.to_string())? != *proof.raw {
      return Err("noncanonical or trailing dynamic proof bytes".into());
    }
    system.check_proof_row_cap(&batch)?;
    system.verifier().verify_batch(
      entry,
      &decoded_args,
      &decoded_output,
      &batch,
    )
  }
}

/// Environment variable selecting a directory for disk-backed LDE spilling
/// (`multi-stark`'s `with_disk_spill`) on formal prover lanes. Set to `"0"`,
/// `"off"`, or `"none"` to disable spilling; when unset, CUDA provers with an
/// explicit `--max-ram` budget auto-enable a temporary spill directory so LDE
/// evictions never spill unboundedly into host RAM.
pub const PROVER_SPILL_DIR_ENV: &str = "IX_PROVER_SPILL_DIR";

/// Parsed [`PROVER_SPILL_DIR_ENV`] setting.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ProverSpillDirEnv {
  Unset,
  Disabled,
  Path(PathBuf),
}

/// Parse an optional [`PROVER_SPILL_DIR_ENV`] value.
pub(crate) fn parse_prover_spill_dir_env(
  raw: Option<&str>,
) -> ProverSpillDirEnv {
  let Some(value) = raw.map(str::trim) else {
    return ProverSpillDirEnv::Unset;
  };
  if value.is_empty()
    || value == "0"
    || value.eq_ignore_ascii_case("off")
    || value.eq_ignore_ascii_case("none")
  {
    ProverSpillDirEnv::Disabled
  } else {
    ProverSpillDirEnv::Path(PathBuf::from(value))
  }
}

#[cfg(any(target_os = "linux", test))]
fn unescape_mountinfo_path(raw: &str) -> String {
  let bytes = raw.as_bytes();
  let mut out = Vec::with_capacity(bytes.len());
  let mut i = 0;
  while i < bytes.len() {
    if bytes[i] == b'\\'
      && i + 3 < bytes.len()
      && (b'0'..=b'3').contains(&bytes[i + 1])
      && (b'0'..=b'7').contains(&bytes[i + 2])
      && (b'0'..=b'7').contains(&bytes[i + 3])
    {
      let val = ((bytes[i + 1] - b'0') << 6)
        | ((bytes[i + 2] - b'0') << 3)
        | (bytes[i + 3] - b'0');
      out.push(val);
      i += 4;
    } else {
      out.push(bytes[i]);
      i += 1;
    }
  }
  String::from_utf8_lossy(&out).into_owned()
}

#[cfg(any(target_os = "linux", test))]
fn fs_type_from_mountinfo(
  mountinfo: &str,
  canonical_path: &Path,
) -> Option<String> {
  let mut best_len = 0usize;
  let mut best_fs: Option<&str> = None;
  for line in mountinfo.lines() {
    let fields: Vec<&str> = line.split(' ').collect();
    if fields.len() < 9 {
      continue;
    }
    let mount_point_str = unescape_mountinfo_path(fields[4]);
    let mount_point = Path::new(&mount_point_str);
    if !canonical_path.starts_with(mount_point) {
      continue;
    }
    let Some(sep) = fields.iter().skip(6).position(|&f| f == "-") else {
      continue;
    };
    let Some(&fs_type) = fields.get(6 + sep + 1) else {
      continue;
    };
    let len = mount_point_str.len();
    // Prefer the longest matching mount point; on equal length prefer the
    // later line because stacked mounts shadow earlier ones at the same path.
    if len >= best_len {
      best_len = len;
      best_fs = Some(fs_type);
    }
  }
  best_fs.map(str::to_owned)
}

#[cfg(any(target_os = "linux", test))]
fn is_ram_backed_fs_type(fs_type: &str) -> bool {
  matches!(fs_type, "tmpfs" | "ramfs" | "devtmpfs")
}

#[cfg(target_os = "linux")]
fn canonical_existing_ancestor(path: &Path) -> Option<PathBuf> {
  let abs = if path.is_absolute() {
    path.to_path_buf()
  } else {
    std::env::current_dir().ok()?.join(path)
  };
  let mut cur = abs.as_path();
  loop {
    if cur.exists() {
      return std::fs::canonicalize(cur).ok();
    }
    cur = cur.parent()?;
  }
}

#[cfg(target_os = "linux")]
fn ram_backed_fs_type(path: &Path) -> Option<String> {
  let canonical = canonical_existing_ancestor(path)?;
  let mountinfo = std::fs::read_to_string("/proc/self/mountinfo").ok()?;
  let fs_type = fs_type_from_mountinfo(&mountinfo, &canonical)?;
  is_ram_backed_fs_type(&fs_type).then_some(fs_type)
}

#[cfg(not(target_os = "linux"))]
fn ram_backed_fs_type(_path: &Path) -> Option<String> {
  None
}

fn resolve_prover_spill_dir_with<F>(
  raw_env: Option<&str>,
  ram_backed: F,
) -> Result<Option<PathBuf>, String>
where
  F: Fn(&Path) -> Option<String>,
{
  match parse_prover_spill_dir_env(raw_env) {
    ProverSpillDirEnv::Path(dir) => {
      if let Some(fs_type) = ram_backed(&dir) {
        return Err(format!(
          "{PROVER_SPILL_DIR_ENV}={} resides on RAM-backed filesystem {fs_type}; set {PROVER_SPILL_DIR_ENV} to a disk-backed directory or {PROVER_SPILL_DIR_ENV}=0 to disable spilling",
          dir.display()
        ));
      }
      Ok(Some(dir))
    },
    ProverSpillDirEnv::Disabled | ProverSpillDirEnv::Unset => Ok(None),
  }
}

/// Resolve the optional prover LDE spill directory from
/// [`PROVER_SPILL_DIR_ENV`].
///
/// Disk spilling is strictly opt-in (`Ok(None)` when unset or disabled via
/// `0`/`off`/`none`) so proving never incurs unexpected EBS/disk I/O thrash
/// when host RAM is available. When explicitly configured, fails closed if the
/// target directory resides on a RAM-backed filesystem (`tmpfs`/`ramfs`).
///
/// Concurrent `ix` processes safely share an explicit spill directory because
/// `multi-stark`'s `SpillFile::create` allocates unique per-process files
/// (`multi-stark-spill-{pid}-{seq}.bin`) with `O_EXCL` (`create_new(true)`)
/// and unlinks each entry immediately on Unix (or removes it on drop on
/// non-Unix), leaving no stale files even on panic or `SIGKILL`.
pub(crate) fn resolve_prover_spill_dir() -> Result<Option<PathBuf>, String> {
  let raw = match std::env::var(PROVER_SPILL_DIR_ENV) {
    Ok(v) => Some(v),
    Err(std::env::VarError::NotPresent) => None,
    Err(err) => return Err(format!("{PROVER_SPILL_DIR_ENV}: {err}")),
  };
  let chosen =
    resolve_prover_spill_dir_with(raw.as_deref(), ram_backed_fs_type)?;
  if let Some(dir) = &chosen {
    std::fs::create_dir_all(dir).map_err(|err| {
      format!("create prover spill directory {}: {err}", dir.display())
    })?;
  }
  Ok(chosen)
}

#[derive(Clone, Default)]
struct ProverHostConfig {
  workspace_bytes: Option<u64>,
  ram_limit_bytes: Option<u64>,
  spill_dir: Option<PathBuf>,
}

impl ProverHostConfig {
  fn apply(&self, prover: &mut Prover) {
    prover.set_host_workspace_bytes(self.workspace_bytes);
    prover.set_host_ram_limit_bytes(self.ram_limit_bytes);
    if let Some(dir) = &self.spill_dir {
      prover.set_spill_dir(Some(dir.clone()));
    }
  }
}

/// Per-lane LRU-bounded cache of device-placed dynamic [`Prover`] backends,
/// lazily instantiated on the lane's device and sharing its thread pool and
/// shard feed.
pub struct DynamicProverCache {
  device: Option<i32>,
  host_config: ProverHostConfig,
  provers: Mutex<LruCache<Digest, Arc<Prover>>>,
}

impl DynamicProverCache {
  pub fn new(device: Option<i32>, capacity: usize) -> Result<Self, String> {
    Ok(Self {
      device,
      host_config: ProverHostConfig::default(),
      provers: Mutex::new(LruCache::new(capacity)?),
    })
  }

  fn with_host_config(mut self, host_config: ProverHostConfig) -> Self {
    self.host_config = host_config;
    self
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
    let mut prover = system.prover(self.device)?;
    self.host_config.apply(&mut prover);
    let built = Arc::new(prover);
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

/// A formal proof as the controller holds it: lazily-serialized canonical
/// `BatchProof` bytes (serialized off the GPU proving lane on first demand and
/// dropping the parsed tree immediately afterward), the system that proves it,
/// and its trace-shard count.
#[derive(Clone)]
pub struct FormalProof {
  pub kind: ChildKind,
  pub shards: usize,
  raw: Arc<OnceLock<Arc<[u8]>>>,
  parsed: Arc<Mutex<Option<Arc<BatchProof>>>>,
}

impl FormalProof {
  #[cfg(test)]
  fn new(kind: ChildKind, proof: &BatchProof) -> Result<Self, String> {
    let raw: Arc<[u8]> = proof.to_bytes().map_err(|e| e.to_string())?.into();
    Ok(Self::from_raw(kind, raw, proof.proofs.len()))
  }

  /// Wrap a freshly proven [`BatchProof`] without blocking the GPU proving
  /// lane on `to_bytes()` serialization; `verify()` checks the in-memory
  /// `BatchProof` directly without a redundant decode, and `raw_bytes()`
  /// serializes once off-lane before releasing the parsed tree.
  fn from_batch(kind: ChildKind, proof: BatchProof) -> Self {
    let shards = proof.proofs.len();
    Self {
      kind,
      shards,
      raw: Arc::new(OnceLock::new()),
      parsed: Arc::new(Mutex::new(Some(Arc::new(proof)))),
    }
  }

  #[cfg(test)]
  fn from_raw(kind: ChildKind, raw: Arc<[u8]>, shards: usize) -> Self {
    let cell = OnceLock::new();
    let _ = cell.set(raw);
    Self {
      kind,
      shards,
      raw: Arc::new(cell),
      parsed: Arc::new(Mutex::new(None)),
    }
  }

  fn parsed_batch(&self) -> Option<Arc<BatchProof>> {
    self.parsed.lock().unwrap_or_else(PoisonError::into_inner).clone()
  }

  /// Borrow canonical serialized `BatchProof` bytes, encoding lazily off the
  /// GPU lane on first access and dropping the in-memory `BatchProof` tree
  /// immediately once materialized.
  pub(crate) fn raw_bytes(&self) -> Result<&[u8], String> {
    if let Some(raw) = self.raw.get() {
      return Ok(raw.as_ref());
    }
    let mut guard =
      self.parsed.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some(raw) = self.raw.get() {
      *guard = None;
      return Ok(raw.as_ref());
    }
    let batch = guard.as_ref().ok_or_else(|| {
      "formal proof has neither serialized bytes nor in-memory batch".to_owned()
    })?;
    let encoded: Arc<[u8]> =
      batch.to_bytes().map_err(|e| e.to_string())?.into();
    let _ = self.raw.set(encoded);
    *guard = None;
    Ok(self.raw.get().expect("formal proof raw initialized").as_ref())
  }
}

fn index(kind: ChildKind) -> usize {
  match kind {
    ChildKind::Ixvm => 0,
    ChildKind::Aggr => 1,
  }
}

/// Environment variable selecting quad-arity aggregation scheduling
/// (`off` | `hybrid` | `full`). When unset, defaults to automatic `hybrid` on
/// artifacts exporting Shapes `19`/`20` (clean fallback to `off` otherwise).
pub const QUAD_JOINS_ENV: &str = "IX_QUAD_JOINS";

/// Parse an optional [`QUAD_JOINS_ENV`] value.
pub fn parse_quad_joins_env(
  raw: Option<&str>,
) -> Result<Option<QuadJoinMode>, String> {
  match raw.map(str::trim).filter(|s| !s.is_empty()) {
    None => Ok(None),
    Some(value) => QuadJoinMode::parse(value).map(Some),
  }
}

/// Read optional [`QUAD_JOINS_ENV`] override.
pub fn configured_quad_joins() -> Result<Option<QuadJoinMode>, String> {
  match std::env::var(QUAD_JOINS_ENV) {
    Ok(value) => parse_quad_joins_env(Some(&value)),
    Err(std::env::VarError::NotPresent) => Ok(None),
    Err(error) => Err(format!("{QUAD_JOINS_ENV}: {error}")),
  }
}

fn effective_quad_joins(
  explicit: Option<QuadJoinMode>,
) -> Result<Option<QuadJoinMode>, String> {
  match explicit {
    Some(mode) => Ok(Some(mode)),
    None => configured_quad_joins(),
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
  /// Optional quad-join scheduling mode (`None` reads `IX_QUAD_JOINS` or
  /// defaults to auto `Hybrid` when the loaded `.ixa` exports Shapes `19`/`20`;
  /// `Some(mode)` overrides explicitly and fails closed if unsupported).
  pub quad_joins: Option<QuadJoinMode>,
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
  /// Optional override for the content-addressed store directory.
  pub store_dir: Option<PathBuf>,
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
  host_config: ProverHostConfig,
  gpu_use: Arc<Mutex<()>>,
  cell: OnceLock<Result<Prover, String>>,
  init: Mutex<ProverInitState>,
}

impl DeferredProver {
  fn build_for(
    lane: usize,
    system: &System,
    device: Option<i32>,
    host_config: &ProverHostConfig,
    gpu_use: &Mutex<()>,
  ) -> Result<Prover, String> {
    let _gpu_guard = device.map(|_| {
      let guard = gpu_use.lock().unwrap_or_else(PoisonError::into_inner);
      #[cfg(feature = "cuda")]
      multi_stark::cuda::release_device_memory();
      guard
    });
    let mut prover =
      system.prover(device).map_err(|e| format!("lane {lane}: {e}"))?;
    host_config.apply(&mut prover);
    Ok(prover)
  }

  fn spawn_thread(
    lane: usize,
    kind: ChildKind,
    system: System,
    device: Option<i32>,
    host_config: ProverHostConfig,
    gpu_use: Arc<Mutex<()>>,
  ) -> Result<JoinHandle<Result<Prover, String>>, String> {
    let tag = match kind {
      ChildKind::Ixvm => "ixvm",
      ChildKind::Aggr => "aggr",
    };
    thread::Builder::new()
      .name(format!("prover-init-{tag}-{lane}"))
      .spawn(move || {
        Self::build_for(lane, &system, device, &host_config, &gpu_use)
      })
      .map_err(|e| {
        format!("lane {lane}: failed to spawn {tag} prover init thread: {e}")
      })
  }

  #[cfg(test)]
  fn spawn_background(
    lane: usize,
    kind: ChildKind,
    system: System,
    device: Option<i32>,
    gpu_use: Arc<Mutex<()>>,
  ) -> Result<Self, String> {
    Self::spawn_background_with(
      lane,
      kind,
      system,
      device,
      ProverHostConfig::default(),
      gpu_use,
    )
  }

  fn spawn_background_with(
    lane: usize,
    kind: ChildKind,
    system: System,
    device: Option<i32>,
    host_config: ProverHostConfig,
    gpu_use: Arc<Mutex<()>>,
  ) -> Result<Self, String> {
    let handle = Self::spawn_thread(
      lane,
      kind,
      system.clone(),
      device,
      host_config.clone(),
      Arc::clone(&gpu_use),
    )?;
    Ok(Self {
      lane,
      kind,
      system,
      device,
      host_config,
      gpu_use,
      cell: OnceLock::new(),
      init: Mutex::new(ProverInitState::Spawning(handle)),
    })
  }

  #[cfg(test)]
  fn lazy(
    lane: usize,
    kind: ChildKind,
    system: System,
    device: Option<i32>,
    gpu_use: Arc<Mutex<()>>,
  ) -> Self {
    Self::lazy_with(
      lane,
      kind,
      system,
      device,
      ProverHostConfig::default(),
      gpu_use,
    )
  }

  fn lazy_with(
    lane: usize,
    kind: ChildKind,
    system: System,
    device: Option<i32>,
    host_config: ProverHostConfig,
    gpu_use: Arc<Mutex<()>>,
  ) -> Self {
    Self {
      lane,
      kind,
      system,
      device,
      host_config,
      gpu_use,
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
    if let Ok(handle) = Self::spawn_thread(
      self.lane,
      self.kind,
      self.system.clone(),
      self.device,
      self.host_config.clone(),
      Arc::clone(&self.gpu_use),
    ) {
      *guard = ProverInitState::Spawning(handle);
    }
  }

  /// Returns the prover if it is already initialized (or its background thread
  /// has finished), without triggering lazy initialization or blocking on an
  /// active background build.
  fn try_get(&self) -> Option<&Prover> {
    if let Some(result) = self.cell.get() {
      return result.as_ref().ok();
    }
    let finished = {
      let guard = self.init.lock().unwrap_or_else(PoisonError::into_inner);
      matches!(&*guard, ProverInitState::Spawning(h) if h.is_finished())
    };
    if finished { self.get().ok() } else { None }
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
        ProverInitState::Idle | ProverInitState::Taken => (
          "on-demand",
          Self::build_for(
            self.lane,
            &self.system,
            self.device,
            &self.host_config,
            &self.gpu_use,
          ),
        ),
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
/// trace shard meanwhile. GPU prover setup and proving are serialized by
/// `gpu_use`, and `last_prover` tracks `Ixvm` ↔ `Aggr` switches so retained
/// CUDA memory pools are released before changing arenas.
pub struct Lane {
  provers: [DeferredProver; 2],
  dynamic_provers: DynamicProverCache,
  pool: rayon::ThreadPool,
  feed: ShardFeed,
  device: Option<i32>,
  /// Serializes GPU prover initialization against active GPU proving on this
  /// lane's device so lazy `Aggr` setup never collides with an in-flight `Ixvm`
  /// proof.
  gpu_use: Arc<Mutex<()>>,
  /// Last fixed prover kind that executed on this lane's device, used to trim
  /// cached CUDA memory pools cleanly on `Ixvm` ↔ `Aggr` switches.
  last_prover: Mutex<Option<ChildKind>>,
}

impl Lane {
  fn prover(&self, kind: ChildKind) -> Result<&Prover, String> {
    self.provers[index(kind)].get()
  }

  fn prover_if_ready(&self, kind: ChildKind) -> Option<&Prover> {
    self.provers[index(kind)].try_get()
  }

  fn warm_prover(&self, kind: ChildKind) {
    // On a CUDA device, skip speculative warming of a second prover while
    // leaf claims are still running: keep VRAM dedicated to `Ixvm` until joins
    // actually begin (`warm_aggr_for_joins`).
    if self.device.is_some() {
      return;
    }
    self.provers[index(kind)].warm();
  }

  /// Start background `Aggr` prover initialization once join execution begins,
  /// including on GPU lanes (`DeferredProver::build_for` acquires `gpu_use`,
  /// serializing CUDA setup cleanly against any in-flight proof while
  /// overlapping CPU join execution so subsequent joins get off-lane
  /// `prepare_host_with` planning and query-index compaction).
  fn warm_aggr_for_joins(&self) {
    self.provers[index(ChildKind::Aggr)].warm();
  }

  /// Wait for `Ixvm` prover readiness, then start background `Aggr`
  /// initialization on CPU lanes (on GPU lanes `Aggr` warms asynchronously
  /// via [`Self::warm_aggr_for_joins`] when join execution starts).
  fn ensure_ixvm_and_warm_aggr(&self) -> Result<&Prover, String> {
    let prover = self.prover(ChildKind::Ixvm)?;
    self.warm_prover(ChildKind::Aggr);
    Ok(prover)
  }

  /// Trim retained CUDA device memory pools cleanly only on `Ixvm` ↔ `Aggr`
  /// arena switches (matching `V7Lane::prepare_for_prover`), avoiding
  /// redundant pool flushes between consecutive claims or consecutive joins on
  /// the same arena. Returns `true` when a CUDA arena trim was issued.
  fn prepare_for_prover(&self, kind: ChildKind) -> bool {
    let mut last =
      self.last_prover.lock().unwrap_or_else(PoisonError::into_inner);
    let switched_arena = last.is_some_and(|prev| prev != kind);
    *last = Some(kind);
    drop(last);
    if switched_arena && self.device.is_some() {
      #[cfg(feature = "cuda")]
      multi_stark::cuda::release_device_memory();
      return true;
    }
    false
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

/// Whether `program` is the hand-written `IxVM-A` backend rather than a
/// compiled `IxVM-C` (`ixvm.params.*`) artifact.
///
/// Certified `IxVM-C` artifacts also export [`ixvm::IXVM_ENTRY`]
/// (`"IxVM::verify_claim"`), so entry name alone cannot distinguish `IxVM-A`
/// from `IxVM-C`; compiled `IxVM-C` is uniquely identified by querying
/// `ixvm.params.*` hint channels (or exporting [`ixvm::PARAMS_ENTRY`]).
pub(crate) fn is_ixvm_a_program<B: FieldBackend>(
  program: &aiur::bytecode::CheckedProgram<B>,
) -> bool {
  !ixvm::uses_params_channels(program)
    && ixvm::resolve_entry(program).ok() == Some(ixvm::IXVM_ENTRY)
}

/// Maximum default per-lane host workspace (24 GiB) on CUDA devices when
/// `AIUR_HOST_WORKSPACE_BYTES` is unset. Scaling up to `min((budget / 3) /
/// lanes, 24 GiB)` gives 16 GiB on 48 GiB budgets (enabling `ShardFeed`
/// lookahead pipelining on `Mathlib` leaves while keeping `~26+ GiB` for
/// records under 48 GiB RSS) and 24 GiB on 80–256 GiB hosts (enabling full
/// pipelining on 2.0e9-cell leaves and joins while leaving 50+ GiB for
/// concurrent execution records).
const DEFAULT_GPU_HOST_WORKSPACE_CAP_BYTES: usize = 24 << 30;

/// Minimum bytes freed during off-lane `prepare_host` compaction before
/// triggering a global mimalloc purge (`ix_common::release_host_memory`),
/// avoiding global allocator lock contention on small reductions.
const PREPARE_HOST_RELEASE_MIN_FREED_BYTES: usize = 64 << 20;

/// Compute per-lane Rayon thread count for `lane.pool` and `lane.feed`.
///
/// On CPU lanes, preserves `(cores / lanes).max(1)`. On CUDA lanes, caps
/// host-side helper threads to `(cores / (2 * lanes)).clamp(2, 16)` (unless
/// overridden by `IX_GPU_PROVER_THREADS`) so GPU host trace population gets
/// enough bandwidth to keep `ShardFeed` lookahead ahead of fast GPUs without
/// oversubscribing the remaining half of CPU cores used by concurrent `exec`
/// and `post_prove` workers.
fn prover_threads_per_lane(
  cores: usize,
  lanes: usize,
  device: Option<i32>,
) -> Result<usize, String> {
  let lanes = lanes.max(1);
  if device.is_none() {
    return Ok((cores / lanes).max(1));
  }
  match std::env::var("IX_GPU_PROVER_THREADS") {
    Ok(value) => value
      .parse::<usize>()
      .ok()
      .filter(|&n| n > 0)
      .ok_or_else(|| "IX_GPU_PROVER_THREADS must be a positive integer".into()),
    Err(std::env::VarError::NotPresent) => {
      let half = cores / (lanes.saturating_mul(2));
      Ok(half.clamp(2, 16).min(cores.max(1)))
    },
    Err(error) => Err(format!("IX_GPU_PROVER_THREADS: {error}")),
  }
}

/// Compute the default per-lane host workspace, scaling GPU lanes up to
/// [`DEFAULT_GPU_HOST_WORKSPACE_CAP_BYTES`] (24 GiB) while strictly respecting
/// `(budget / 3) / lanes` on every host `--max-ram` budget (16/32/48/80/256+ GiB).
fn default_lane_host_workspace(
  device: Option<i32>,
  lanes: usize,
  budget_opt: Option<usize>,
) -> Result<usize, String> {
  match std::env::var("AIUR_HOST_WORKSPACE_BYTES") {
    Ok(value) => value
      .parse::<usize>()
      .ok()
      .filter(|&n| n > 0)
      .ok_or("AIUR_HOST_WORKSPACE_BYTES must be a positive integer".into()),
    Err(std::env::VarError::NotPresent) => {
      let cells =
        usize::try_from(planning::configured_cells_for_device(device)?)
          .map_err(|e| e.to_string())?;
      let mut ws =
        cell_workspace(cells).ok_or("prover workspace budget overflow")?;
      let min_ws = cell_workspace(1).unwrap_or(1);
      if device.is_some()
        && std::env::var_os("AIUR_TRACE_SHARD_MAX_CELLS").is_none()
        && ws > DEFAULT_GPU_HOST_WORKSPACE_CAP_BYTES
      {
        ws = DEFAULT_GPU_HOST_WORKSPACE_CAP_BYTES.max(min_ws);
      }
      if std::env::var_os("AIUR_TRACE_SHARD_MAX_CELLS").is_none()
        && let Some(budget) = budget_opt
      {
        let cap = if device.is_some() {
          (budget / 3) / lanes.max(1)
        } else {
          (budget / 2) / lanes.max(1)
        };
        if cap >= min_ws && ws > cap {
          ws = cap;
        }
      }
      Ok(ws)
    },
    Err(error) => Err(format!("AIUR_HOST_WORKSPACE_BYTES: {error}")),
  }
}

/// Dedicated bounded background thread (`sync_channel(2)`) for dropping large
/// execution records (10–50 GiB) off the GPU proving worker thread.
///
/// Using a bounded 2-slot channel eliminates GPU-lane backpressure stalls when
/// fast 1–2 shard proofs finish back-to-back while strictly capping deferred
/// drops in flight. Each wake drains any immediately-ready queued records and
/// coalesces into a single `ix_common::release_host_memory()` purge.
struct BackgroundDropper<T: Send + 'static> {
  tx: Mutex<Option<mpsc::SyncSender<T>>>,
  handle: Mutex<Option<JoinHandle<()>>>,
  stall_us: AtomicU64,
}

impl<T: Send + 'static> BackgroundDropper<T> {
  fn new() -> Self {
    let (tx, rx) = mpsc::sync_channel::<T>(2);
    let handle = thread::Builder::new()
      .name("ix-record-dropper".into())
      .spawn(move || {
        while let Ok(prepared) = rx.recv() {
          drop(prepared);
          while let Ok(more) = rx.try_recv() {
            drop(more);
          }
          ix_common::release_host_memory();
        }
      })
      .ok();
    let tx = handle.as_ref().map(|_| tx);
    Self {
      tx: Mutex::new(tx),
      handle: Mutex::new(handle),
      stall_us: AtomicU64::new(0),
    }
  }

  fn defer(&self, prepared: T) {
    let t0 = Instant::now();
    let guard = self.tx.lock().unwrap_or_else(PoisonError::into_inner);
    match guard.as_ref() {
      Some(tx) => {
        if let Err(err) = tx.send(prepared) {
          drop(err.0);
        }
      },
      None => drop(prepared),
    }
    let elapsed_us = u64::try_from(t0.elapsed().as_micros()).unwrap_or(u64::MAX);
    if elapsed_us >= 1_000 {
      self.stall_us.fetch_add(elapsed_us, Ordering::Relaxed);
    }
  }

  #[allow(dead_code)]
  fn stall_ms(&self) -> f64 {
    self.stall_us.load(Ordering::Relaxed) as f64 / 1_000.0
  }
}

/// Lightweight per-run proving-pipeline telemetry for [`Formal`], measuring
/// lane utilization (`busy / span`), off-lane plan cache hit rate, CUDA arena
/// trims, and offloaded verify/encode time.
struct PipelineMetrics {
  epoch: Instant,
  first_prove_start_ns: AtomicU64,
  last_prove_end_ns: AtomicU64,
  claim_count: AtomicUsize,
  aggr_count: AtomicUsize,
  claim_prove_us: AtomicU64,
  aggr_prove_us: AtomicU64,
  plan_cache_hits: AtomicUsize,
  plan_cache_misses: AtomicUsize,
  plan_on_lane_us: AtomicU64,
  arena_trims: AtomicUsize,
  off_lane_verify_us: AtomicU64,
  #[allow(dead_code)]
  off_lane_encode_us: AtomicU64,
}

impl PipelineMetrics {
  fn new() -> Self {
    Self {
      epoch: Instant::now(),
      first_prove_start_ns: AtomicU64::new(0),
      last_prove_end_ns: AtomicU64::new(0),
      claim_count: AtomicUsize::new(0),
      aggr_count: AtomicUsize::new(0),
      claim_prove_us: AtomicU64::new(0),
      aggr_prove_us: AtomicU64::new(0),
      plan_cache_hits: AtomicUsize::new(0),
      plan_cache_misses: AtomicUsize::new(0),
      plan_on_lane_us: AtomicU64::new(0),
      arena_trims: AtomicUsize::new(0),
      off_lane_verify_us: AtomicU64::new(0),
      off_lane_encode_us: AtomicU64::new(0),
    }
  }

  fn record_prove(&self, kind: ChildKind, start_ns: u64, end_ns: u64, us: u64) {
    let _ = self.first_prove_start_ns.compare_exchange(
      0,
      start_ns.max(1),
      Ordering::Relaxed,
      Ordering::Relaxed,
    );
    self.last_prove_end_ns.fetch_max(end_ns.max(1), Ordering::Relaxed);
    match kind {
      ChildKind::Ixvm => {
        self.claim_count.fetch_add(1, Ordering::Relaxed);
        self.claim_prove_us.fetch_add(us, Ordering::Relaxed);
      },
      ChildKind::Aggr => {
        self.aggr_count.fetch_add(1, Ordering::Relaxed);
        self.aggr_prove_us.fetch_add(us, Ordering::Relaxed);
      },
    }
  }

  #[allow(dead_code)]
  fn summary(&self, drop_stall_ms: f64) -> String {
    let claims = self.claim_count.load(Ordering::Relaxed);
    let aggrs = self.aggr_count.load(Ordering::Relaxed);
    let claim_s = self.claim_prove_us.load(Ordering::Relaxed) as f64 / 1e6;
    let aggr_s = self.aggr_prove_us.load(Ordering::Relaxed) as f64 / 1e6;
    let busy_s = claim_s + aggr_s;
    let first = self.first_prove_start_ns.load(Ordering::Relaxed);
    let last = self.last_prove_end_ns.load(Ordering::Relaxed);
    let span_s = if first > 0 && last > first {
      (last - first) as f64 / 1e9
    } else {
      busy_s
    };
    let busy_pct =
      if span_s > 0.0 { (busy_s / span_s * 100.0).min(100.0) } else { 0.0 };
    let hits = self.plan_cache_hits.load(Ordering::Relaxed);
    let misses = self.plan_cache_misses.load(Ordering::Relaxed);
    let plan_ms = self.plan_on_lane_us.load(Ordering::Relaxed) as f64 / 1e3;
    let trims = self.arena_trims.load(Ordering::Relaxed);
    let verify_s = self.off_lane_verify_us.load(Ordering::Relaxed) as f64 / 1e6;
    let encode_s = self.off_lane_encode_us.load(Ordering::Relaxed) as f64 / 1e6;
    format!(
      "claims={claims} ({claim_s:.2}s), aggrs={aggrs} ({aggr_s:.2}s), \
       lane_busy={busy_pct:.1}% ({busy_s:.2}s/{span_s:.2}s), \
       plan_cache={hits}/{} (on_lane_plan={plan_ms:.1}ms), \
       drop_stall={drop_stall_ms:.1}ms, arena_trims={trims}, \
       off_lane_verify={verify_s:.2}s, off_lane_encode={encode_s:.2}s",
      hits + misses,
    )
  }
}

impl<T: Send + 'static> Drop for BackgroundDropper<T> {
  fn drop(&mut self) {
    let _ = self.tx.lock().unwrap_or_else(PoisonError::into_inner).take();
    if let Some(handle) =
      self.handle.lock().unwrap_or_else(PoisonError::into_inner).take()
    {
      let _ = handle.join();
    }
  }
}

/// The formal backend over the IxVM and aggregation systems the command
/// selected, together with an LRU-bounded dynamic circuit registry for
/// `ixcc-aiur` accelerator packages. Verification and keys come from the
/// shared systems; each lane builds its own proving backends on its device.
pub struct Formal {
  systems: [System; 2],
  ixvm_entry: &'static str,
  is_ixvm_a: bool,
  ixvm_vk_mode: IxvmVkMode,
  ixvm_weights: Vec<u64>,
  ixvm_row_cap: Option<u64>,
  eager_prover: ChildKind,
  dynamic: DynamicCircuitRegistry,
  identity: WordIdentity,
  options: Options,
  device: Option<i32>,
  shared_devices: bool,
  lanes_count: usize,
  threads_per_prover: usize,
  workspace: usize,
  host_ram_limit_bytes: Option<u64>,
  spill_dir: Option<PathBuf>,
  /// Optional claim-digest-keyed Channel-8 lazy-assumed allowlist cache
  /// loaded from `IX_LAZY_ASSUMED_CACHE` (0 TCB; circuit fails closed).
  lazy_assumed_cache: Option<Arc<LazyAssumedCache>>,
  /// Cached decoded [`crate::lazy_assumed::RoleMaps`] keyed by
  /// `env.role_binding` address so leaf claims do not re-decode the role
  /// table per shard.
  role_maps_cache:
    Mutex<Option<(Option<Address>, Arc<crate::lazy_assumed::RoleMaps>)>>,
  /// Trace shards of every claim proof this backend made.
  claim_trace_shards: AtomicUsize,
  /// Refuse an `IxVM` proof of more than one trace shard (see
  /// [`Self::with_single_trace_shard_ixvm`]).
  single_trace_shard_ixvm: bool,
  /// Background dropper keeping 10–50 GiB record deallocation off the GPU
  /// proving worker thread with bounded 2-slot backpressure.
  dropper: BackgroundDropper<HostPrepared<Field>>,
  /// Proving-pipeline utilization, plan-cache, and off-lane verify/encode
  /// telemetry.
  metrics: PipelineMetrics,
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
    let ixvm_entry = ixvm::resolve_entry(ixvm.program().checked())?;
    let is_ixvm_a = is_ixvm_a_program(ixvm.program().checked());
    let ixvm_index = function_index(ixvm, ixvm_entry, ixvm::CLAIM_WORDS)?;
    let aggr_index = function_index(aggr, AGGR_ENTRY, 16)?;
    let ixvm_weights = ixvm.row_weights().to_vec();
    let ixvm_row_cap = ixvm.program().row_cap();
    if let Some(cap) = ixvm_row_cap
      && (cap == 0 || cap > ixvm::pin::GOLDILOCKS_MAX_ROW_CAP)
    {
      return Err(format!(
        "S8-04 row_cap {cap} out of valid Goldilocks range 1..={}",
        ixvm::pin::GOLDILOCKS_MAX_ROW_CAP
      ));
    }
    let identity = WordIdentity::new(
      FORMAL_CALL_CHANNEL,
      ixvm.key(),
      ixvm_index,
      aggr.key(),
      aggr_index,
      fri_parameter_bytes(ixvm.parameters().into()),
    );
    let workspace = default_lane_host_workspace(
      device,
      lanes,
      record_pool::host::default_budget_for_lanes(lanes),
    )?;
    let cores = thread::available_parallelism().map_or(1, usize::from);
    let threads_per_prover = prover_threads_per_lane(cores, lanes, device)?;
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
    let spill_dir = resolve_prover_spill_dir()?;
    let host_ram_limit_bytes = options.max_ram_bytes;
    crate::register_compiled_traces();
    #[cfg(feature = "compiled-trace")]
    for bundle in formal_generated::cuda::optional_bundles() {
      aiur::trace::stark::compiled::register(bundle);
    }
    eprintln!(
      "[lanes] active executors: ixvm={}, aggr={}",
      ixvm.program().executor().name(),
      aggr.program().executor().name(),
    );
    Ok(Self {
      systems: [ixvm.clone(), aggr.clone()],
      ixvm_entry,
      is_ixvm_a,
      ixvm_vk_mode,
      ixvm_weights,
      ixvm_row_cap,
      eager_prover: ChildKind::Ixvm,
      dynamic,
      identity,
      options,
      device,
      shared_devices: std::env::var("IX_PROVER_SHARED_DEVICES").as_deref()
        == Ok("1"),
      lanes_count: lanes.max(1),
      threads_per_prover,
      workspace,
      host_ram_limit_bytes,
      spill_dir,
      lazy_assumed_cache,
      role_maps_cache: Mutex::new(None),
      claim_trace_shards: AtomicUsize::new(0),
      single_trace_shard_ixvm: false,
      dropper: BackgroundDropper::new(),
      metrics: PipelineMetrics::new(),
    })
  }

  /// Require every `IxVM` proof this backend proves, or loads to be joined,
  /// to be one trace shard (needed only when the `IxVM` verifying key itself
  /// carries an unsegmented ROM circuit that `StarkVerifier` restricts to one
  /// shard). Refusing at planning and load time stops the run before the claim
  /// is proven, instead of at the first join.
  pub fn with_single_trace_shard_ixvm(mut self, on: bool) -> Self {
    self.single_trace_shard_ixvm = on;
    self
  }

  /// With [`Self::with_single_trace_shard_ixvm`], an `IxVM` proof `what` of
  /// `shards` trace shards cannot be joined.
  fn check_ixvm_trace_shards(
    &self,
    what: &str,
    shards: usize,
  ) -> Result<(), String> {
    if !self.single_trace_shard_ixvm || shards <= 1 {
      return Ok(());
    }
    Err(format!(
      "{what} needs {shards} trace shards, but IxVM-A aggregation joins \
       only single-trace-shard IxVM proofs: its in-circuit admission check \
       treats the IxVM-A key as carrying an unsegmented ROM. Re-shard into \
       smaller claims (`ix shard --ixvm-a --shards N` with a larger N) so \
       each fits one trace shard (a binding proof must fit one too, or pass \
       --no-assume-binding), prove the claims without --aggregate, or use \
       the default IxVM-C route"
    ))
  }

  /// Apply an explicit process-wide `--max-ram` budget (bytes; `0` means
  /// default host RAM) so per-lane workspace and prover host caches respect
  /// `--max-ram` both when scaling down (e.g. 16/32 GiB) and when scaling up
  /// (e.g. 80/256 GiB up to [`DEFAULT_GPU_HOST_WORKSPACE_CAP_BYTES`]).
  pub fn with_max_ram_bytes(
    mut self,
    max_ram_bytes: usize,
  ) -> Result<Self, String> {
    if max_ram_bytes > 0 {
      self.host_ram_limit_bytes = Some(max_ram_bytes as u64);
      self.workspace = default_lane_host_workspace(
        self.device,
        self.lanes_count,
        Some(max_ram_bytes),
      )?;
    }
    Ok(self)
  }

  fn role_maps(&self, env: &ixon::Env) -> Arc<crate::lazy_assumed::RoleMaps> {
    let key = env.role_binding.as_ref().map(|b| b.address.clone());
    {
      let cache =
        self.role_maps_cache.lock().unwrap_or_else(PoisonError::into_inner);
      if let Some((cached_key, maps)) = &*cache
        && *cached_key == key
      {
        return Arc::clone(maps);
      }
    }
    let maps = Arc::new(crate::lazy_assumed::RoleMaps::extract(env));
    let mut cache =
      self.role_maps_cache.lock().unwrap_or_else(PoisonError::into_inner);
    *cache = Some((key, Arc::clone(&maps)));
    maps
  }

  /// How `kind = 0` (`IxVM`) verifying keys are supplied to `ix_aggr`
  /// ([`IxvmVkMode::FixedInCircuit`] when the aggregation artifact bakes the
  /// `IxVM` VK into `FixedIxvmKey` tables, [`IxvmVkMode::Dynamic`] otherwise).
  pub fn ixvm_vk_mode(&self) -> IxvmVkMode {
    self.ixvm_vk_mode
  }

  /// Configure the `S8-04` `C6`-weighted trace-row cap enforced on `IxVM` leaf
  /// proofs produced or verified by this backend (`None` enforces `2^39`).
  pub fn with_ixvm_row_cap(
    mut self,
    row_cap: Option<u64>,
  ) -> Result<Self, String> {
    if let Some(cap) = row_cap
      && (cap == 0 || cap > ixvm::pin::GOLDILOCKS_MAX_ROW_CAP)
    {
      return Err(format!(
        "S8-04 row_cap {cap} out of valid Goldilocks range 1..={}",
        ixvm::pin::GOLDILOCKS_MAX_ROW_CAP
      ));
    }
    self.ixvm_row_cap = row_cap;
    Ok(self)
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
    // Keep lazy GPU provers (notably `Aggr` while `Ixvm` leaf proofs are still
    // running) off the device during off-lane host preparation; use the
    // host-only verifying backend and defer GPU planning until the lane starts
    // proving that phase.
    if lane.device.is_some() && lane.prover_if_ready(kind).is_none() {
      let verifier = self.systems[index(kind)].verifier();
      return prepare_host_deferred(verifier, record, entry, args, reservation);
    }
    let prover = lane.prover(kind).map_err(PrepareFailure::Other)?;
    prepare_host_with(prover, record, entry, args, options, reservation)
  }

  /// Prepares `record` on `lane` and proves it there, for records executed
  /// on the lane's own thread, allowing callers that verify the proof
  /// separately (or off-thread before publishing) to omit inline
  /// self-verification.
  #[allow(clippy::too_many_arguments)]
  fn prove_record_mode(
    &self,
    lane: &Lane,
    kind: ChildKind,
    record: Execution<Field>,
    entry: &str,
    args: &[Element],
    single_shard: bool,
    workspace: usize,
    verify: bool,
  ) -> Result<FormalProof, String> {
    let options = self.lane_options(lane, single_shard, workspace);
    let prepared = lane.pool.install(|| {
      self.prepare_host(lane, kind, record, entry, args, &options, None)
    })?;
    self.prove_within_mode(
      lane,
      kind,
      &prepared,
      single_shard,
      workspace,
      verify,
    )
  }

  fn prove_extra_mode(
    &self,
    lane: &Lane,
    node: &ExtraNode<'_, FormalProof>,
    reservation: &RecordReservation,
    verify: bool,
  ) -> Result<FormalProof, String> {
    let keys = self.keys();
    let output = node.output();
    let streams = match *node {
      ExtraNode::Discharge { child, binding, output } => {
        streams::discharge_with_mode(
          keys,
          self.ixvm_vk_mode,
          transport(child)?,
          child.claim_bytes,
          transport(binding)?,
          binding.claim_bytes,
          output,
        )?
      },
      ExtraNode::Catalog { shape, children, output, preimages, trees } => {
        if children.iter().any(|c| c.kind != ChildKind::Aggr) {
          return Err("a catalog join folds aggregate proofs".into());
        }
        let [c0, c1] = children;
        streams::catalog(
          keys,
          shape,
          [transport(c0)?, transport(c1)?],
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
    let proof = self.prove_record_mode(
      lane,
      ChildKind::Aggr,
      record,
      AGGR_ENTRY,
      &args,
      false,
      self.workspace,
      verify,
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
  /// shard when `single_shard` (see `planning::Options::single_shard`),
  /// optionally skipping trailing inline verification when the caller verifies
  /// the proof separately.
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
    let _gpu_guard = lane
      .device
      .map(|_| lane.gpu_use.lock().unwrap_or_else(PoisonError::into_inner));
    if lane.prepare_for_prover(kind) {
      self.metrics.arena_trims.fetch_add(1, Ordering::Relaxed);
    }
    let options = self.lane_options(lane, single_shard, workspace);
    let plan_cached = prepared.cached_plan(&options).is_some();
    if plan_cached {
      self.metrics.plan_cache_hits.fetch_add(1, Ordering::Relaxed);
    } else {
      self.metrics.plan_cache_misses.fetch_add(1, Ordering::Relaxed);
    }
    if matches!(kind, ChildKind::Ixvm) && self.single_trace_shard_ixvm {
      let shards = match prepared.cached_plan(&options) {
        Some(plan) => plan.shards,
        None => {
          let t_plan = Instant::now();
          let s = prover.plan_record(prepared.record(), &options, 0)?.shards;
          self.metrics.plan_on_lane_us.fetch_add(
            u64::try_from(t_plan.elapsed().as_micros()).unwrap_or(u64::MAX),
            Ordering::Relaxed,
          );
          s
        },
      };
      self.check_ixvm_trace_shards("the claim", shards)?;
    }
    let start_ns =
      u64::try_from(self.metrics.epoch.elapsed().as_nanos()).unwrap_or(u64::MAX);
    let t_prove = Instant::now();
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
      Some(&self.metrics),
    )?;
    let prove_us =
      u64::try_from(t_prove.elapsed().as_micros()).unwrap_or(u64::MAX);
    let end_ns =
      u64::try_from(self.metrics.epoch.elapsed().as_nanos()).unwrap_or(u64::MAX);
    self.metrics.record_prove(kind, start_ns, end_ns, prove_us);
    if matches!(kind, ChildKind::Ixvm) {
      ixvm::pin::check_proof_row_cap_weighted(
        &self.ixvm_weights,
        &proof,
        self.ixvm_row_cap,
      )?;
      self.claim_trace_shards.fetch_add(proof.proofs.len(), Ordering::Relaxed);
    }
    Ok(FormalProof::from_batch(kind, proof))
  }
}

fn execute_bound_on_program(
  ixvm_prog: &Program,
  bound: crate::request::Bound<'_>,
  reservation: &RecordReservation,
) -> Result<(Vec<Element>, Execution<Field>), PrepareFailure> {
  let (record, _) = ixvm_prog.executor().execute(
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

fn execute_bound_on(
  system: &System,
  bound: crate::request::Bound<'_>,
  reservation: &RecordReservation,
) -> Result<(Vec<Element>, Execution<Field>), PrepareFailure> {
  execute_bound_on_program(system.program(), bound, reservation)
}

fn role_maps_cached(
  cache: &Mutex<Option<(Option<Address>, Arc<crate::lazy_assumed::RoleMaps>)>>,
  env: &ixon::Env,
) -> Arc<crate::lazy_assumed::RoleMaps> {
  let key = env.role_binding.as_ref().map(|b| b.address.clone());
  {
    let guard = cache.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some((cached_key, maps)) = &*guard
      && *cached_key == key
    {
      return Arc::clone(maps);
    }
  }
  let maps = Arc::new(crate::lazy_assumed::RoleMaps::extract(env));
  let mut guard = cache.lock().unwrap_or_else(PoisonError::into_inner);
  *guard = Some((key, Arc::clone(&maps)));
  maps
}

#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
pub(crate) fn execute_ixvm_claim_record(
  ixvm_prog: &Program,
  ixvm_entry: &str,
  lazy_assumed_cache: Option<&LazyAssumedCache>,
  role_maps_cache: &Mutex<
    Option<(Option<Address>, Arc<crate::lazy_assumed::RoleMaps>)>,
  >,
  env: &ixon::Env,
  inert: &FxHashSet<Address>,
  owned: &[Address],
  expected: &ixon::Claim,
  reservation: &RecordReservation,
) -> Result<(Vec<u8>, Vec<Element>, Execution<Field>), PrepareFailure> {
  let program = ixvm_prog.checked();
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
  let uses_params = ixvm::uses_params_channels(program);
  let cached_assumed = lazy_assumed_cache
    .and_then(|cache| cache.get(Address::hash(&claim_bytes).as_bytes()));
  let (args, record) = if cached_assumed.is_some()
    || !crate::lazy_assumed::auto_lazy_assumed_enabled()
    || ixvm_prog.final_trie_locator().is_none()
  {
    let used_shard_scope = cached_assumed.is_none()
      && uses_params
      && crate::lazy_assumed::auto_lazy_assumed_enabled();
    let advice_bytes = advice.retained_bytes().total();
    let (consts, blobs) = if let Some(needed) = cached_assumed {
      if uses_params {
        let roles = role_maps_cached(role_maps_cache, env);
        let (c, b) = crate::lazy_assumed::expand_params_filter_with_roles(
          env,
          &roles,
          (*needed).clone(),
        );
        (Some(Arc::new(c)), Some(b))
      } else {
        (Some(needed), None)
      }
    } else if used_shard_scope {
      let roles = role_maps_cached(role_maps_cache, env);
      let (c, b) = crate::lazy_assumed::pure_verify_shard_static_scope(
        env, &roles, owned,
      );
      (Some(Arc::new(c)), Some(b))
    } else {
      (None, None)
    };
    let bound = bind_advice_with_blobs(
      program,
      ixvm_prog.prepared_advice(),
      consts,
      blobs.as_ref(),
      Kind::Ixvm,
      ixvm_entry.to_owned(),
      &args,
      &advice,
      reservation,
      report.clone(),
    )
    .map_err(prep_failure)?;
    if used_shard_scope {
      let pre_exec_bytes = reservation.bytes();
      let bound_meta = bound.charged.saturating_sub(advice_bytes);
      match execute_bound_on_program(ixvm_prog, bound, reservation) {
        Ok(res) => {
          drop(advice);
          res
        },
        Err(
          err @ (PrepareFailure::OverRecordCap { .. }
          | PrepareFailure::MemoryContention),
        ) => {
          drop(advice);
          return Err(err);
        },
        Err(PrepareFailure::Other(reason)) => {
          let exec_bytes = reservation.bytes().saturating_sub(pre_exec_bytes);
          reservation.release(exec_bytes.saturating_add(bound_meta));
          eprintln!(
            "[lanes] shard static scope rejected (owned={}): {reason}; retrying with full static scope",
            owned.len(),
          );
          let roles = role_maps_cached(role_maps_cache, env);
          let (full_c, full_b) =
            crate::lazy_assumed::pure_verify_static_scope(env, &roles, owned);
          let bound_full = bind_advice_with_blobs(
            program,
            ixvm_prog.prepared_advice(),
            Some(Arc::new(full_c)),
            Some(&full_b),
            Kind::Ixvm,
            ixvm_entry.to_owned(),
            &args,
            &advice,
            reservation,
            report,
          )
          .map_err(prep_failure)?;
          drop(advice);
          execute_bound_on_program(ixvm_prog, bound_full, reservation)?
        },
      }
    } else {
      drop(advice);
      execute_bound_on_program(ixvm_prog, bound, reservation)?
    }
  } else {
    let locator = ixvm_prog.final_trie_locator().expect("checked");
    let advice_bytes = advice.retained_bytes().total();
    let mut static_scope = if uses_params {
      let roles = role_maps_cached(role_maps_cache, env);
      let (sc, sb) = crate::lazy_assumed::pure_verify_shard_static_scope(
        env, &roles, owned,
      );
      Some((Arc::new(sc), sb))
    } else {
      None
    };
    let (eager_consts, eager_blobs) = match &static_scope {
      Some((c, b)) => (Some(Arc::clone(c)), Some(b)),
      None => (None, None),
    };
    let bound_eager = bind_advice_with_blobs(
      program,
      ixvm_prog.prepared_advice(),
      eager_consts,
      eager_blobs,
      Kind::Ixvm,
      ixvm_entry.to_owned(),
      &args,
      &advice,
      reservation,
      report.clone(),
    )
    .map_err(prep_failure)?;
    let mut effective_scope = static_scope
      .as_ref()
      .map_or(scope_constants, |(c, _)| scope_constants.min(c.len()));
    let use_fast_demand = crate::lazy_assumed::fast_demand_for_claim(
      ixvm_prog.executor().is_native(),
      owned.len(),
      effective_scope,
    );
    if use_fast_demand {
      let mut bound_eager = bound_eager;
      let pre_demand_bytes = reservation.bytes();
      let t_demand = Instant::now();
      let (demand_res, demand_exec_name) = ixvm_prog.executor().execute_demand(
        &bound_eager.hints,
        &bound_eager.entry,
        bound_eager.args.clone(),
        locator.demand_plan(),
        reservation,
      );
      let demand_exec_ms = t_demand.elapsed().as_secs_f64() * 1_000.0;
      let needs_full_retry = match &demand_res {
        Ok(rec) => !rec.output.is_empty(),
        Err(error) => error.resource.is_none(),
      };
      let (demand_record, demand_exec_name, demand_exec_ms, pre_demand_bytes) =
        if needs_full_retry && uses_params {
          let reason = match &demand_res {
            Ok(_) => "verifier returned a value".to_owned(),
            Err(error) => error.to_string(),
          };
          drop(demand_res);
          let demand_exec_bytes =
            reservation.bytes().saturating_sub(pre_demand_bytes);
          let eager_meta = bound_eager.charged.saturating_sub(advice_bytes);
          drop(bound_eager);
          reservation.release(demand_exec_bytes.saturating_add(eager_meta));
          eprintln!(
            "[lanes] shard static scope rejected in fast-demand (owned={}, scope={effective_scope}): {reason}; retrying with full static scope",
            owned.len(),
          );
          let roles = role_maps_cached(role_maps_cache, env);
          let (full_c, full_b) =
            crate::lazy_assumed::pure_verify_static_scope(env, &roles, owned);
          let full_c = Arc::new(full_c);
          effective_scope = scope_constants.min(full_c.len());
          bound_eager = bind_advice_with_blobs(
            program,
            ixvm_prog.prepared_advice(),
            Some(Arc::clone(&full_c)),
            Some(&full_b),
            Kind::Ixvm,
            ixvm_entry.to_owned(),
            &args,
            &advice,
            reservation,
            report.clone(),
          )
          .map_err(prep_failure)?;
          static_scope = Some((full_c, full_b));
          let pre_full_bytes = reservation.bytes();
          let t_full = Instant::now();
          let (full_res, full_exec_name) = ixvm_prog.executor().execute_demand(
            &bound_eager.hints,
            &bound_eager.entry,
            bound_eager.args.clone(),
            locator.demand_plan(),
            reservation,
          );
          let full_exec_ms = t_full.elapsed().as_secs_f64() * 1_000.0;
          let full_rec = match full_res {
            Ok(rec) => rec,
            Err(error) => {
              let exec_bytes =
                reservation.bytes().saturating_sub(pre_full_bytes);
              let charged = bound_eager.charged;
              drop(bound_eager);
              drop(advice);
              reservation.release(exec_bytes.saturating_add(charged));
              return Err(match error.resource {
                Some(budget) => resource(budget),
                None => {
                  PrepareFailure::Other(format!("execution failed: {error}"))
                },
              });
            },
          };
          if !full_rec.output.is_empty() {
            let exec_bytes =
              reservation.bytes().saturating_sub(pre_full_bytes);
            let charged = bound_eager.charged;
            drop(full_rec);
            drop(bound_eager);
            drop(advice);
            reservation.release(exec_bytes.saturating_add(charged));
            return Err("verifier returned a value".into());
          }
          (
            full_rec,
            full_exec_name,
            demand_exec_ms + full_exec_ms,
            pre_full_bytes,
          )
        } else {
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
          (demand_record, demand_exec_name, demand_exec_ms, pre_demand_bytes)
        };
      let roles = role_maps_cached(role_maps_cache, env);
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
      if demand_exec_bytes > 0 {
        ix_common::release_host_memory();
      }
      if crate::lazy_assumed::demand_stats_enabled() {
        eprintln!(
          "[lanes] demand stats ({demand_exec_name}): intercept_hits={}, intercept_fallbacks={}, evicted_tables={}, demand_bytes={demand_exec_bytes}",
          demand_stats.0, demand_stats.1, demand_stats.2,
        );
      }
      if crate::lazy_assumed::verify_fast_demand_enabled() {
        let pre_verify_bytes = reservation.bytes();
        let (eager_res, _) = ixvm_prog.executor().execute(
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
        if let Err(err) =
          crate::lazy_assumed::verify_demand_parity(&extracted, &eager_extracted)
        {
          let charged = bound_eager.charged;
          drop(bound_eager);
          drop(advice);
          reservation.release(charged);
          return Err(PrepareFailure::Other(err));
        }
      }
      let demanded_raw = extracted.demanded_raw;
      let installed_count = extracted.installed_count;
      let (lean_consts, lean_blobs) = if uses_params {
        let (c, b) = crate::lazy_assumed::expand_params_filter_with_roles(
          env,
          &roles,
          extracted.needed,
        );
        (c, Some(b))
      } else {
        (extracted.needed, None)
      };
      let closed_count = lean_consts.len();
      let prune_base = if uses_params {
        effective_scope.max(installed_count)
      } else {
        installed_count
      };
      let use_lazy = prune_base > 0
        && closed_count.saturating_mul(100) < prune_base.saturating_mul(95);
      let eager_meta = bound_eager.charged.saturating_sub(advice_bytes);
      drop(bound_eager);
      reservation.release(eager_meta);

      let (pass2_consts, pass2_blobs) = if use_lazy {
        (Some(Arc::new(lean_consts)), lean_blobs.as_ref())
      } else {
        match &static_scope {
          Some((c, b)) => (Some(Arc::clone(c)), Some(b)),
          None => (None, None),
        }
      };
      let bound_lean = bind_advice_with_blobs(
        program,
        ixvm_prog.prepared_advice(),
        pass2_consts,
        pass2_blobs,
        Kind::Ixvm,
        ixvm_entry.to_owned(),
        &args,
        &advice,
        reservation,
        report.clone(),
      )
      .map_err(prep_failure)?;
      let advice = use_lazy.then_some(advice);
      let pre_lean_bytes = reservation.bytes();
      let t_lean = Instant::now();
      let (lean_res, lean_exec_name) = ixvm_prog.executor().execute(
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
              ixvm_prog.prepared_advice(),
              None,
              Kind::Ixvm,
              ixvm_entry.to_owned(),
              &args,
              &advice,
              reservation,
              report,
            )
            .map_err(prep_failure)?;
            drop(advice);
            execute_bound_on_program(ixvm_prog, bound_retry, reservation)?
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
      let (eager_res, eager_exec_name) = ixvm_prog.executor().execute(
        &bound_eager.hints,
        &bound_eager.entry,
        bound_eager.args.clone(),
        reservation,
      );
      let demand_exec_ms = t_demand.elapsed().as_secs_f64() * 1_000.0;
      let needs_full_retry = match &eager_res {
        Ok(rec) => !rec.output.is_empty(),
        Err(error) => error.resource.is_none(),
      };
      let (
        bound_eager,
        eager_record,
        eager_exec_name,
        demand_exec_ms,
        effective_scope,
        pre_eager_bytes,
      ) = if needs_full_retry && uses_params {
        let reason = match &eager_res {
          Ok(_) => "verifier returned a value".to_owned(),
          Err(error) => error.to_string(),
        };
        drop(eager_res);
        eprintln!(
          "[lanes] shard static scope rejected (owned={}, scope={effective_scope}): {reason}; retrying with full static scope",
          owned.len(),
        );
        let eager_exec_bytes =
          reservation.bytes().saturating_sub(pre_eager_bytes);
        let eager_meta = bound_eager.charged.saturating_sub(advice_bytes);
        drop(bound_eager);
        reservation.release(eager_exec_bytes.saturating_add(eager_meta));
        let roles = role_maps_cached(role_maps_cache, env);
        let (full_c, full_b) =
          crate::lazy_assumed::pure_verify_static_scope(env, &roles, owned);
        let full_scope = scope_constants.min(full_c.len());
        let bound_full = bind_advice_with_blobs(
          program,
          ixvm_prog.prepared_advice(),
          Some(Arc::new(full_c)),
          Some(&full_b),
          Kind::Ixvm,
          ixvm_entry.to_owned(),
          &args,
          &advice,
          reservation,
          report.clone(),
        )
        .map_err(prep_failure)?;
        let pre_full_bytes = reservation.bytes();
        let t_full = Instant::now();
        let (full_res, full_exec_name) = ixvm_prog.executor().execute(
          &bound_full.hints,
          &bound_full.entry,
          bound_full.args.clone(),
          reservation,
        );
        let full_exec_ms = t_full.elapsed().as_secs_f64() * 1_000.0;
        let full_rec = match full_res {
          Ok(rec) => rec,
          Err(error) => {
            let exec_bytes =
              reservation.bytes().saturating_sub(pre_full_bytes);
            let charged = bound_full.charged;
            drop(bound_full);
            drop(advice);
            reservation.release(exec_bytes.saturating_add(charged));
            return Err(match error.resource {
              Some(budget) => resource(budget),
              None => {
                PrepareFailure::Other(format!("execution failed: {error}"))
              },
            });
          },
        };
        if !full_rec.output.is_empty() {
          let exec_bytes = reservation.bytes().saturating_sub(pre_full_bytes);
          let charged = bound_full.charged;
          drop(full_rec);
          drop(bound_full);
          drop(advice);
          reservation.release(exec_bytes.saturating_add(charged));
          return Err("verifier returned a value".into());
        }
        (
          bound_full,
          full_rec,
          full_exec_name,
          demand_exec_ms + full_exec_ms,
          full_scope,
          pre_full_bytes,
        )
      } else {
        let eager_record = match eager_res {
          Ok(rec) => rec,
          Err(error) => {
            let exec_bytes =
              reservation.bytes().saturating_sub(pre_eager_bytes);
            let charged = bound_eager.charged;
            drop(bound_eager);
            drop(advice);
            reservation.release(exec_bytes.saturating_add(charged));
            return Err(match error.resource {
              Some(budget) => resource(budget),
              None => {
                PrepareFailure::Other(format!("execution failed: {error}"))
              },
            });
          },
        };
        if !eager_record.output.is_empty() {
          let exec_bytes = reservation.bytes().saturating_sub(pre_eager_bytes);
          let charged = bound_eager.charged;
          drop(eager_record);
          drop(bound_eager);
          drop(advice);
          reservation.release(exec_bytes.saturating_add(charged));
          return Err("verifier returned a value".into());
        }
        (
          bound_eager,
          eager_record,
          eager_exec_name,
          demand_exec_ms,
          effective_scope,
          pre_eager_bytes,
        )
      };
      let skip_extract = effective_scope > 0
        && owned.len().saturating_mul(100)
          >= effective_scope
            .saturating_mul(crate::lazy_assumed::EAGER_REEXEC_MAX_CLOSED_PCT)
        && {
          let unique_owned: FxHashSet<&[u8; 64]> =
            owned.iter().map(Address::as_bytes).collect();
          unique_owned.len().saturating_mul(100)
            >= effective_scope.saturating_mul(
              crate::lazy_assumed::EAGER_REEXEC_MAX_CLOSED_PCT,
            )
        };
      if skip_extract {
        let owned_pct = owned
          .len()
          .saturating_mul(100)
          .checked_div(effective_scope)
          .unwrap_or(100);
        eprintln!(
          "[lanes] self-contained ch8: kept eager (skipped extract, owned={}/{effective_scope}={owned_pct}%, demand={demand_exec_ms:.1}ms/{eager_exec_name}, total={demand_exec_ms:.1}ms)",
          owned.len(),
        );
        let eager_args = bound_eager.args.clone();
        let charged = bound_eager.charged;
        drop(bound_eager);
        drop(advice);
        reservation.release(charged);
        (eager_args, eager_record)
      } else {
        let roles = role_maps_cached(role_maps_cache, env);
        match locator.extract_needed_assumed_if_prunable(
          program.field(),
          env,
          &roles,
          owned,
          &eager_record,
          crate::lazy_assumed::EAGER_REEXEC_MAX_CLOSED_PCT,
        ) {
          crate::lazy_assumed::EagerExtractOutcome::KeepEager {
            demanded_raw,
            installed_count,
            lower_bound_closed,
          } => {
            let owned_pct = owned
              .len()
              .saturating_mul(100)
              .checked_div(effective_scope)
              .unwrap_or(100);
            eprintln!(
              "[lanes] self-contained ch8: demanded {demanded_raw}/{installed_count} installed -> >={lower_bound_closed} closed (kept eager fast-exit, owned={}/{effective_scope}={owned_pct}%, demand={demand_exec_ms:.1}ms/{eager_exec_name}, total={demand_exec_ms:.1}ms)",
              owned.len(),
            );
            let eager_args = bound_eager.args.clone();
            let charged = bound_eager.charged;
            drop(bound_eager);
            drop(advice);
            reservation.release(charged);
            (eager_args, eager_record)
          },
          crate::lazy_assumed::EagerExtractOutcome::Prunable(extracted) => {
            let (lean_consts, lean_blobs) = if uses_params {
              let (c, b) =
                crate::lazy_assumed::expand_params_filter_with_roles(
                  env,
                  &roles,
                  extracted.needed,
                );
              (c, Some(b))
            } else {
              (extracted.needed, None)
            };
            let closed_count = lean_consts.len();
            let prune_base = extracted.installed_count;
            if prune_base > 0
              && closed_count.saturating_mul(100)
                < prune_base.saturating_mul(
                  crate::lazy_assumed::EAGER_REEXEC_MAX_CLOSED_PCT,
                )
            {
              let demanded_raw = extracted.demanded_raw;
              let installed_count = extracted.installed_count;
              drop(eager_record);
              let eager_exec_bytes =
                reservation.bytes().saturating_sub(pre_eager_bytes);
              let eager_meta =
                bound_eager.charged.saturating_sub(advice_bytes);
              drop(bound_eager);
              reservation.release(eager_exec_bytes.saturating_add(eager_meta));
              let bound_lean = bind_advice_with_blobs(
                program,
                ixvm_prog.prepared_advice(),
                Some(Arc::new(lean_consts)),
                lean_blobs.as_ref(),
                Kind::Ixvm,
                ixvm_entry.to_owned(),
                &args,
                &advice,
                reservation,
                report.clone(),
              )
              .map_err(prep_failure)?;
              let pre_lean_bytes = reservation.bytes();
              let t_lean = Instant::now();
              let (lean_res, lean_exec_name) = ixvm_prog.executor().execute(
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
                    "[lanes] self-contained ch8: demanded {demanded_raw}/{installed_count} installed -> {closed_count} closed (demand={demand_exec_ms:.1}ms/{eager_exec_name}, lean={lean_exec_ms:.1}ms/{lean_exec_name}, total={total_exec_ms:.1}ms)"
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
                  let lean_meta =
                    bound_lean.charged.saturating_sub(advice_bytes);
                  drop(bound_lean);
                  reservation
                    .release(lean_exec_bytes.saturating_add(lean_meta));
                  eprintln!(
                    "[lanes] self-contained ch8 lean retry -> eager (demanded {demanded_raw}/{installed_count} -> {closed_count} closed, demand={demand_exec_ms:.1}ms/{eager_exec_name}, lean={lean_exec_ms:.1}ms/{lean_exec_name}): {msg}"
                  );
                  let bound_retry = bind_advice(
                    program,
                    ixvm_prog.prepared_advice(),
                    None,
                    Kind::Ixvm,
                    ixvm_entry.to_owned(),
                    &args,
                    &advice,
                    reservation,
                    report,
                  )
                  .map_err(prep_failure)?;
                  drop(advice);
                  execute_bound_on_program(ixvm_prog, bound_retry, reservation)?
                },
              }
            } else {
              let owned_pct = owned
                .len()
                .saturating_mul(100)
                .checked_div(scope_constants)
                .unwrap_or(100);
              eprintln!(
                "[lanes] self-contained ch8: demanded {}/{} installed -> {} closed (kept eager, owned={}/{scope_constants}={owned_pct}%, demand={demand_exec_ms:.1}ms/{eager_exec_name}, total={demand_exec_ms:.1}ms)",
                extracted.demanded_raw,
                extracted.installed_count,
                closed_count,
                owned.len(),
              );
              let eager_args = bound_eager.args.clone();
              let charged = bound_eager.charged;
              drop(bound_eager);
              drop(advice);
              reservation.release(charged);
              (eager_args, eager_record)
            }
          },
        }
      }
    }
  };
  Ok((claim_bytes, args, record))
}

pub(crate) fn execute_aggr_streams(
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

fn prepare_host_deferred(
  verifier: &Prover,
  record: Execution<Field>,
  entry: &str,
  args: &[Element],
  reservation: Option<&RecordReservation>,
) -> Result<HostPrepared<Field>, PrepareFailure> {
  let t0 = Instant::now();
  let pre_bytes = reservation.map(RecordReservation::bytes);
  let prepared = verifier.prepare_host(record, entry, args)?;
  if let Some(reservation) = reservation {
    reservation.reserve(prepared.retained_bytes()).map_err(resource)?;
  }
  let post_bytes = reservation.map(RecordReservation::bytes);
  if pre_bytes.zip(post_bytes).is_some_and(|(pre, post)| {
    pre.saturating_sub(post) >= PREPARE_HOST_RELEASE_MIN_FREED_BYTES
  }) {
    ix_common::release_host_memory();
  }
  eprintln!(
    "[lanes] prepare_host {entry} (deferred plan): {:.1}ms (retained {} B, record {} -> {} B)",
    t0.elapsed().as_secs_f64() * 1_000.0,
    prepared.retained_bytes(),
    pre_bytes.unwrap_or(0),
    post_bytes.unwrap_or(0),
  );
  Ok(prepared)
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
  let pre_bytes = reservation.map(RecordReservation::bytes);
  // A planning error surfaces when the prover plans the record again.
  let cached_plan = prover.plan_record(&record, options, 0).ok();
  let mut prepared = prover.prepare_host(record, entry, args)?;
  if let Some(plan) = cached_plan {
    prepared.set_cached_plan(options.clone(), plan);
  }
  if let Some(reservation) = reservation {
    reservation.reserve(prepared.retained_bytes()).map_err(resource)?;
  }
  let post_bytes = reservation.map(RecordReservation::bytes);
  if pre_bytes.zip(post_bytes).is_some_and(|(pre, post)| {
    pre.saturating_sub(post) >= PREPARE_HOST_RELEASE_MIN_FREED_BYTES
  }) {
    ix_common::release_host_memory();
  }
  eprintln!(
    "[lanes] prepare_host {entry}: {:.1}ms (retained {} B, record {} -> {} B)",
    t0.elapsed().as_secs_f64() * 1_000.0,
    prepared.retained_bytes(),
    pre_bytes.unwrap_or(0),
    post_bytes.unwrap_or(0),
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
    None,
  )
}

fn texray_enabled() -> bool {
  std::env::var_os("IX_TEXRAY").is_some_and(|v| v == "1")
    || std::env::var_os("IX_TEXRAY_JSON").is_some_and(|v| !v.is_empty())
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
  metrics: Option<&PipelineMetrics>,
) -> Result<BatchProof, String> {
  let record = prepared.record();
  let budget = workspace as u64;
  let owned_batch;
  let batch = if let Some(cached) = prepared.cached_plan(options) {
    cached
  } else {
    let t_plan = Instant::now();
    owned_batch = prover.plan_record(record, options, 0)?;
    if let Some(m) = metrics {
      m.plan_on_lane_us.fetch_add(
        u64::try_from(t_plan.elapsed().as_micros()).unwrap_or(u64::MAX),
        Ordering::Relaxed,
      );
    }
    &owned_batch
  };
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
    let prove = || {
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
    };
    if texray_enabled() {
      tracing_texray::examine(tracing::info_span!("aiur/prove", label))
        .in_scope(prove)
    } else {
      prove()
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
    system.check_proof_row_cap(&proof)?;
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

fn child<'s>(slot: &'s BackendSlot<Formal>) -> Result<Child<'s>, String> {
  Ok(Child {
    kind: slot.kind,
    statement: &slot.statement,
    proof: slot.proof.raw_bytes()?,
    claims: &slot.claims_bytes,
  })
}

fn transport(
  c: ChildProof<'_, FormalProof>,
) -> Result<Transport<'_>, String> {
  Ok(Transport {
    kind: c.kind,
    proof: c.proof.raw_bytes()?,
    claims: c.claims_bytes,
  })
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
        let gpu_use = Arc::new(Mutex::new(()));
        let host_config = ProverHostConfig {
          workspace_bytes: Some(self.workspace as u64),
          ram_limit_bytes: self.host_ram_limit_bytes,
          spill_dir: self.spill_dir.clone(),
        };
        let make_deferred =
          |kind: ChildKind| -> Result<DeferredProver, String> {
            let system = self.systems[index(kind)].clone();
            if kind == self.eager_prover {
              DeferredProver::spawn_background_with(
                lane,
                kind,
                system,
                device,
                host_config.clone(),
                Arc::clone(&gpu_use),
              )
            } else {
              Ok(DeferredProver::lazy_with(
                lane,
                kind,
                system,
                device,
                host_config.clone(),
                Arc::clone(&gpu_use),
              ))
            }
          };
        let provers =
          [make_deferred(ChildKind::Ixvm)?, make_deferred(ChildKind::Aggr)?];
        let dynamic_provers =
          DynamicProverCache::new(device, self.dynamic.capacity())?
            .with_host_config(host_config);
        let pool = rayon::ThreadPoolBuilder::new()
          .num_threads(self.threads_per_prover)
          .build()
          .map_err(|e| e.to_string())?;
        let feed = ShardFeed::new(self.threads_per_prover)?;
        Ok(Lane {
          provers,
          dynamic_provers,
          pool,
          feed,
          device,
          gpu_use,
          last_prover: Mutex::new(None),
        })
      })
      .collect()
  }

  fn resident_bytes(&self) -> usize {
    usize::try_from(planning::resident_memory()).unwrap_or(usize::MAX)
  }

  fn default_trace_cells(&self) -> Result<usize, String> {
    let cells = planning::configured_cells_for_device(self.device)?;
    usize::try_from(cells)
      .map_err(|e| format!("trace cell limit overflow: {e}"))
  }

  fn lane_workspace_bytes(&self, _cells: usize) -> Option<usize> {
    Some(self.workspace)
  }

  fn record_storage_factor(&self) -> f64 {
    ixon::shard::record_storage_factor(self.is_ixvm_a)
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
    let uses_params = ixvm::uses_params_channels(program);
    let cached_assumed = self
      .lazy_assumed_cache
      .as_ref()
      .and_then(|cache| cache.get(Address::hash(&claim_bytes).as_bytes()));
    let (args, record) = if cached_assumed.is_some()
      || !crate::lazy_assumed::auto_lazy_assumed_enabled()
      || self.systems[0].program().final_trie_locator().is_none()
    {
      let used_shard_scope = cached_assumed.is_none()
        && uses_params
        && crate::lazy_assumed::auto_lazy_assumed_enabled();
      let advice_bytes = advice.retained_bytes().total();
      let (consts, blobs) = if let Some(needed) = cached_assumed {
        if uses_params {
          let roles = self.role_maps(env);
          let (c, b) = crate::lazy_assumed::expand_params_filter_with_roles(
            env,
            &roles,
            (*needed).clone(),
          );
          (Some(Arc::new(c)), Some(b))
        } else {
          (Some(needed), None)
        }
      } else if used_shard_scope {
        let roles = self.role_maps(env);
        let (c, b) = crate::lazy_assumed::pure_verify_shard_static_scope(
          env, &roles, owned,
        );
        (Some(Arc::new(c)), Some(b))
      } else {
        (None, None)
      };
      let bound = bind_advice_with_blobs(
        program,
        self.systems[0].program().prepared_advice(),
        consts,
        blobs.as_ref(),
        Kind::Ixvm,
        self.ixvm_entry.to_owned(),
        &args,
        &advice,
        reservation,
        report.clone(),
      )
      .map_err(prep_failure)?;
      if used_shard_scope {
        let pre_exec_bytes = reservation.bytes();
        let bound_meta = bound.charged.saturating_sub(advice_bytes);
        match self.execute_bound(0, bound, reservation) {
          Ok(res) => {
            drop(advice);
            res
          },
          Err(
            err @ (PrepareFailure::OverRecordCap { .. }
            | PrepareFailure::MemoryContention),
          ) => {
            drop(advice);
            return Err(err);
          },
          Err(PrepareFailure::Other(reason)) => {
            // Fail-safe fallback if shard-scoped `VerifyParams` ever omitted a
            // constant needed by `PureVerify`: retry once with full static scope.
            let exec_bytes = reservation.bytes().saturating_sub(pre_exec_bytes);
            reservation.release(exec_bytes.saturating_add(bound_meta));
            eprintln!(
              "[lanes] shard static scope rejected (owned={}): {reason}; retrying with full static scope",
              owned.len(),
            );
            let roles = self.role_maps(env);
            let (full_c, full_b) =
              crate::lazy_assumed::pure_verify_static_scope(env, &roles, owned);
            let bound_full = bind_advice_with_blobs(
              program,
              self.systems[0].program().prepared_advice(),
              Some(Arc::new(full_c)),
              Some(&full_b),
              Kind::Ixvm,
              self.ixvm_entry.to_owned(),
              &args,
              &advice,
              reservation,
              report,
            )
            .map_err(prep_failure)?;
            drop(advice);
            self.execute_bound(0, bound_full, reservation)?
          },
        }
      } else {
        drop(advice);
        self.execute_bound(0, bound, reservation)?
      }
    } else {
      let locator =
        self.systems[0].program().final_trie_locator().expect("checked");
      let advice_bytes = advice.retained_bytes().total();
      let mut static_scope = if uses_params {
        let roles = self.role_maps(env);
        let (sc, sb) = crate::lazy_assumed::pure_verify_shard_static_scope(
          env, &roles, owned,
        );
        Some((Arc::new(sc), sb))
      } else {
        None
      };
      let (eager_consts, eager_blobs) = match &static_scope {
        Some((c, b)) => (Some(Arc::clone(c)), Some(b)),
        None => (None, None),
      };
      let bound_eager = bind_advice_with_blobs(
        program,
        self.systems[0].program().prepared_advice(),
        eager_consts,
        eager_blobs,
        Kind::Ixvm,
        self.ixvm_entry.to_owned(),
        &args,
        &advice,
        reservation,
        report.clone(),
      )
      .map_err(prep_failure)?;
      let mut effective_scope = static_scope
        .as_ref()
        .map_or(scope_constants, |(c, _)| scope_constants.min(c.len()));
      let use_fast_demand = crate::lazy_assumed::fast_demand_for_claim(
        self.systems[0].program().executor().is_native(),
        owned.len(),
        effective_scope,
      );
      if use_fast_demand {
        let mut bound_eager = bound_eager;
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
        let needs_full_retry = match &demand_res {
          Ok(rec) => !rec.output.is_empty(),
          Err(error) => error.resource.is_none(),
        };
        let (demand_record, demand_exec_name, demand_exec_ms, pre_demand_bytes) =
          if needs_full_retry && uses_params {
            let reason = match &demand_res {
              Ok(_) => "verifier returned a value".to_owned(),
              Err(error) => error.to_string(),
            };
            drop(demand_res);
            let demand_exec_bytes =
              reservation.bytes().saturating_sub(pre_demand_bytes);
            let eager_meta = bound_eager.charged.saturating_sub(advice_bytes);
            drop(bound_eager);
            reservation.release(demand_exec_bytes.saturating_add(eager_meta));
            eprintln!(
              "[lanes] shard static scope rejected in fast-demand (owned={}, scope={effective_scope}): {reason}; retrying with full static scope",
              owned.len(),
            );
            let roles = self.role_maps(env);
            let (full_c, full_b) =
              crate::lazy_assumed::pure_verify_static_scope(env, &roles, owned);
            let full_c = Arc::new(full_c);
            effective_scope = scope_constants.min(full_c.len());
            bound_eager = bind_advice_with_blobs(
              program,
              self.systems[0].program().prepared_advice(),
              Some(Arc::clone(&full_c)),
              Some(&full_b),
              Kind::Ixvm,
              self.ixvm_entry.to_owned(),
              &args,
              &advice,
              reservation,
              report.clone(),
            )
            .map_err(prep_failure)?;
            static_scope = Some((full_c, full_b));
            let pre_full_bytes = reservation.bytes();
            let t_full = Instant::now();
            let (full_res, full_exec_name) =
              self.systems[0].program().executor().execute_demand(
                &bound_eager.hints,
                &bound_eager.entry,
                bound_eager.args.clone(),
                locator.demand_plan(),
                reservation,
              );
            let full_exec_ms = t_full.elapsed().as_secs_f64() * 1_000.0;
            let full_rec = match full_res {
              Ok(rec) => rec,
              Err(error) => {
                let exec_bytes =
                  reservation.bytes().saturating_sub(pre_full_bytes);
                let charged = bound_eager.charged;
                drop(bound_eager);
                drop(advice);
                reservation.release(exec_bytes.saturating_add(charged));
                return Err(match error.resource {
                  Some(budget) => resource(budget),
                  None => {
                    PrepareFailure::Other(format!("execution failed: {error}"))
                  },
                });
              },
            };
            if !full_rec.output.is_empty() {
              let exec_bytes =
                reservation.bytes().saturating_sub(pre_full_bytes);
              let charged = bound_eager.charged;
              drop(full_rec);
              drop(bound_eager);
              drop(advice);
              reservation.release(exec_bytes.saturating_add(charged));
              return Err("verifier returned a value".into());
            }
            (
              full_rec,
              full_exec_name,
              demand_exec_ms + full_exec_ms,
              pre_full_bytes,
            )
          } else {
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
            (demand_record, demand_exec_name, demand_exec_ms, pre_demand_bytes)
          };
        let roles = self.role_maps(env);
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
        if demand_exec_bytes > 0 {
          ix_common::release_host_memory();
        }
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
        let (lean_consts, lean_blobs) = if uses_params {
          let (c, b) = crate::lazy_assumed::expand_params_filter_with_roles(
            env,
            &roles,
            extracted.needed,
          );
          (c, Some(b))
        } else {
          (extracted.needed, None)
        };
        let closed_count = lean_consts.len();
        let prune_base = if uses_params {
          effective_scope.max(installed_count)
        } else {
          installed_count
        };
        let use_lazy = prune_base > 0
          && closed_count.saturating_mul(100) < prune_base.saturating_mul(95);
        let eager_meta = bound_eager.charged.saturating_sub(advice_bytes);
        drop(bound_eager);
        reservation.release(eager_meta);

        // Pass 2 ALWAYS runs full sound execution (never reusing the untrusted
        // Pass-1 DemandExecution for proving).
        let (pass2_consts, pass2_blobs) = if use_lazy {
          (Some(Arc::new(lean_consts)), lean_blobs.as_ref())
        } else {
          match &static_scope {
            Some((c, b)) => (Some(Arc::clone(c)), Some(b)),
            None => (None, None),
          }
        };
        let bound_lean = bind_advice_with_blobs(
          program,
          self.systems[0].program().prepared_advice(),
          pass2_consts,
          pass2_blobs,
          Kind::Ixvm,
          self.ixvm_entry.to_owned(),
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
                self.ixvm_entry.to_owned(),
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
        let (eager_res, eager_exec_name) =
          self.systems[0].program().executor().execute(
            &bound_eager.hints,
            &bound_eager.entry,
            bound_eager.args.clone(),
            reservation,
          );
        let demand_exec_ms = t_demand.elapsed().as_secs_f64() * 1_000.0;
        let needs_full_retry = match &eager_res {
          Ok(rec) => !rec.output.is_empty(),
          Err(error) => error.resource.is_none(),
        };
        let (
          bound_eager,
          eager_record,
          eager_exec_name,
          demand_exec_ms,
          effective_scope,
          pre_eager_bytes,
        ) = if needs_full_retry && uses_params {
          // Fail-safe fallback if the shard-scoped `VerifyParams` filter ever
          // omitted a constant needed by `PureVerify` (either via non-empty
          // output or an `IxVM::verify_claim` assertion `Err`): retry once with
          // the full transitive `pure_verify_static_scope`.
          let reason = match &eager_res {
            Ok(_) => "verifier returned a value".to_owned(),
            Err(error) => error.to_string(),
          };
          drop(eager_res);
          eprintln!(
            "[lanes] shard static scope rejected (owned={}, scope={effective_scope}): {reason}; retrying with full static scope",
            owned.len(),
          );
          let eager_exec_bytes =
            reservation.bytes().saturating_sub(pre_eager_bytes);
          let eager_meta = bound_eager.charged.saturating_sub(advice_bytes);
          drop(bound_eager);
          reservation.release(eager_exec_bytes.saturating_add(eager_meta));
          let roles = self.role_maps(env);
          let (full_c, full_b) =
            crate::lazy_assumed::pure_verify_static_scope(env, &roles, owned);
          let full_scope = scope_constants.min(full_c.len());
          let bound_full = bind_advice_with_blobs(
            program,
            self.systems[0].program().prepared_advice(),
            Some(Arc::new(full_c)),
            Some(&full_b),
            Kind::Ixvm,
            self.ixvm_entry.to_owned(),
            &args,
            &advice,
            reservation,
            report.clone(),
          )
          .map_err(prep_failure)?;
          let pre_full_bytes = reservation.bytes();
          let t_full = Instant::now();
          let (full_res, full_exec_name) =
            self.systems[0].program().executor().execute(
              &bound_full.hints,
              &bound_full.entry,
              bound_full.args.clone(),
              reservation,
            );
          let full_exec_ms = t_full.elapsed().as_secs_f64() * 1_000.0;
          let full_rec = match full_res {
            Ok(rec) => rec,
            Err(error) => {
              let exec_bytes =
                reservation.bytes().saturating_sub(pre_full_bytes);
              let charged = bound_full.charged;
              drop(bound_full);
              drop(advice);
              reservation.release(exec_bytes.saturating_add(charged));
              return Err(match error.resource {
                Some(budget) => resource(budget),
                None => {
                  PrepareFailure::Other(format!("execution failed: {error}"))
                },
              });
            },
          };
          if !full_rec.output.is_empty() {
            let exec_bytes = reservation.bytes().saturating_sub(pre_full_bytes);
            let charged = bound_full.charged;
            drop(full_rec);
            drop(bound_full);
            drop(advice);
            reservation.release(exec_bytes.saturating_add(charged));
            return Err("verifier returned a value".into());
          }
          (
            bound_full,
            full_rec,
            full_exec_name,
            demand_exec_ms + full_exec_ms,
            full_scope,
            pre_full_bytes,
          )
        } else {
          let eager_record = match eager_res {
            Ok(rec) => rec,
            Err(error) => {
              let exec_bytes =
                reservation.bytes().saturating_sub(pre_eager_bytes);
              let charged = bound_eager.charged;
              drop(bound_eager);
              drop(advice);
              reservation.release(exec_bytes.saturating_add(charged));
              return Err(match error.resource {
                Some(budget) => resource(budget),
                None => {
                  PrepareFailure::Other(format!("execution failed: {error}"))
                },
              });
            },
          };
          if !eager_record.output.is_empty() {
            let exec_bytes =
              reservation.bytes().saturating_sub(pre_eager_bytes);
            let charged = bound_eager.charged;
            drop(eager_record);
            drop(bound_eager);
            drop(advice);
            reservation.release(exec_bytes.saturating_add(charged));
            return Err("verifier returned a value".into());
          }
          (
            bound_eager,
            eager_record,
            eager_exec_name,
            demand_exec_ms,
            effective_scope,
            pre_eager_bytes,
          )
        };
        // Since `closed_count >= unique(owned).len()` and
        // `installed_count <= effective_scope`, re-execution (`closed < 50%
        // installed`) is mathematically impossible once unique owned constants
        // already cover >= 50% of `effective_scope`. Skip the post-exec
        // query-table scan and closure completely in that case.
        let skip_extract = effective_scope > 0
          && owned.len().saturating_mul(100)
            >= effective_scope
              .saturating_mul(crate::lazy_assumed::EAGER_REEXEC_MAX_CLOSED_PCT)
          && {
            let unique_owned: FxHashSet<&[u8; 64]> =
              owned.iter().map(Address::as_bytes).collect();
            unique_owned.len().saturating_mul(100)
              >= effective_scope.saturating_mul(
                crate::lazy_assumed::EAGER_REEXEC_MAX_CLOSED_PCT,
              )
          };
        if skip_extract {
          let owned_pct = owned
            .len()
            .saturating_mul(100)
            .checked_div(effective_scope)
            .unwrap_or(100);
          eprintln!(
            "[lanes] self-contained ch8: kept eager (skipped extract, owned={}/{effective_scope}={owned_pct}%, demand={demand_exec_ms:.1}ms/{eager_exec_name}, total={demand_exec_ms:.1}ms)",
            owned.len(),
          );
          let eager_args = bound_eager.args.clone();
          let charged = bound_eager.charged;
          drop(bound_eager);
          drop(advice);
          reservation.release(charged);
          (eager_args, eager_record)
        } else {
          let roles = self.role_maps(env);
          match locator.extract_needed_assumed_if_prunable(
            program.field(),
            env,
            &roles,
            owned,
            &eager_record,
            crate::lazy_assumed::EAGER_REEXEC_MAX_CLOSED_PCT,
          ) {
            crate::lazy_assumed::EagerExtractOutcome::KeepEager {
              demanded_raw,
              installed_count,
              lower_bound_closed,
            } => {
              let owned_pct = owned
                .len()
                .saturating_mul(100)
                .checked_div(effective_scope)
                .unwrap_or(100);
              eprintln!(
                "[lanes] self-contained ch8: demanded {demanded_raw}/{installed_count} installed -> >={lower_bound_closed} closed (kept eager fast-exit, owned={}/{effective_scope}={owned_pct}%, demand={demand_exec_ms:.1}ms/{eager_exec_name}, total={demand_exec_ms:.1}ms)",
                owned.len(),
              );
              let eager_args = bound_eager.args.clone();
              let charged = bound_eager.charged;
              drop(bound_eager);
              drop(advice);
              reservation.release(charged);
              (eager_args, eager_record)
            },
            crate::lazy_assumed::EagerExtractOutcome::Prunable(extracted) => {
              // Only discard a completed sound eager execution and pay a second full
              // native pass when Channel-8 pruning removes more than half of
              // installed constants.
              let (lean_consts, lean_blobs) = if uses_params {
                let (c, b) =
                  crate::lazy_assumed::expand_params_filter_with_roles(
                    env,
                    &roles,
                    extracted.needed,
                  );
                (c, Some(b))
              } else {
                (extracted.needed, None)
              };
              let closed_count = lean_consts.len();
              let prune_base = extracted.installed_count;
              if prune_base > 0
                && closed_count.saturating_mul(100)
                  < prune_base.saturating_mul(
                    crate::lazy_assumed::EAGER_REEXEC_MAX_CLOSED_PCT,
                  )
              {
                let demanded_raw = extracted.demanded_raw;
                let installed_count = extracted.installed_count;
                drop(eager_record);
                let eager_exec_bytes =
                  reservation.bytes().saturating_sub(pre_eager_bytes);
                let eager_meta =
                  bound_eager.charged.saturating_sub(advice_bytes);
                drop(bound_eager);
                reservation
                  .release(eager_exec_bytes.saturating_add(eager_meta));
                let bound_lean = bind_advice_with_blobs(
                  program,
                  self.systems[0].program().prepared_advice(),
                  Some(Arc::new(lean_consts)),
                  lean_blobs.as_ref(),
                  Kind::Ixvm,
                  self.ixvm_entry.to_owned(),
                  &args,
                  &advice,
                  reservation,
                  report.clone(),
                )
                .map_err(prep_failure)?;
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
                    eprintln!(
                      "[lanes] self-contained ch8: demanded {demanded_raw}/{installed_count} installed -> {closed_count} closed (demand={demand_exec_ms:.1}ms/{eager_exec_name}, lean={lean_exec_ms:.1}ms/{lean_exec_name}, total={total_exec_ms:.1}ms)"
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
                    let lean_meta =
                      bound_lean.charged.saturating_sub(advice_bytes);
                    drop(bound_lean);
                    reservation
                      .release(lean_exec_bytes.saturating_add(lean_meta));
                    eprintln!(
                      "[lanes] self-contained ch8 lean retry -> eager (demanded {demanded_raw}/{installed_count} -> {closed_count} closed, demand={demand_exec_ms:.1}ms/{eager_exec_name}, lean={lean_exec_ms:.1}ms/{lean_exec_name}): {msg}"
                    );
                    let bound_retry = bind_advice(
                      program,
                      self.systems[0].program().prepared_advice(),
                      None,
                      Kind::Ixvm,
                      self.ixvm_entry.to_owned(),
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
                  "[lanes] self-contained ch8: demanded {}/{} installed -> {} closed (kept eager, owned={}/{scope_constants}={owned_pct}%, demand={demand_exec_ms:.1}ms/{eager_exec_name}, total={demand_exec_ms:.1}ms)",
                  extracted.demanded_raw,
                  extracted.installed_count,
                  closed_count,
                  owned.len(),
                );
                let eager_args = bound_eager.args.clone();
                let charged = bound_eager.charged;
                drop(bound_eager);
                drop(advice);
                reservation.release(charged);
                (eager_args, eager_record)
              }
            },
          }
        }
      }
    };
    let options = self.lane_options(lane, false, self.workspace);
    let prepared = self.prepare_host(
      lane,
      ChildKind::Ixvm,
      record,
      self.ixvm_entry,
      &args,
      &options,
      Some(reservation),
    )?;
    if let Some(plan) = prepared.cached_plan(&options) {
      self
        .check_ixvm_trace_shards("the claim", plan.shards)
        .map_err(PrepareFailure::Other)?;
    }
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
    // assembled and executed on CPU (including on GPU lanes, serialized safely
    // by `gpu_use` so Joins #2+ get off-lane `prepare_host_with`).
    lane.warm_aggr_for_joins();
    let shape = spec.shape.ok_or("aggregate proof slot has no shape")?;
    let keys = self.keys();
    let streams = match (spec.op, children) {
      (PlanOp::Join(..), [left, right]) => streams::pair_with_mode(
        keys,
        self.ixvm_vk_mode,
        shape,
        child(left)?,
        child(right)?,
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
    self.dropper.defer(prepared);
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
    self.dropper.defer(prepared);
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
        self.dropper.defer(*prepared);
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
        self.dropper.defer(*prepared);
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
        proof: proof.raw_bytes()?,
        claims: &root.claims_bytes,
      },
    );
    let args = self.public_input(&root.statement.claim_bytes);
    let (args, record) = self
      .execute_streams(&streams, &args, reservation)
      .map_err(String::from)?;
    // Intermediate wraps are never persisted and are verified by the next wrap
    // hop; the final wrapped root proof is always natively verified by the
    // controller before persisting or returning it.
    self.prove_record_mode(
      lane,
      ChildKind::Aggr,
      record,
      AGGR_ENTRY,
      &args,
      false,
      self.workspace,
      false,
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
        proof: proof.raw_bytes()?,
        claims: &root.claims_bytes,
      },
    );
    let args = self.public_input(&root.statement.claim_bytes);
    let (args, record) = self
      .execute_streams(&streams, &args, reservation)
      .map_err(String::from)?;
    // The last wrap runs alone, after every other record is released, so it
    // may use twice the lane workspace for its one shard. The controller
    // natively verifies the final root proof immediately after the wrap loop,
    // so skip duplicate inline verification here.
    self
      .prove_record_mode(
        lane,
        ChildKind::Aggr,
        record,
        AGGR_ENTRY,
        &args,
        true,
        self.workspace.saturating_mul(2),
        false,
      )
      .map(Some)
  }

  fn prove_extra(
    &self,
    lane: &Lane,
    node: ExtraNode<'_, FormalProof>,
    reservation: &RecordReservation,
  ) -> Result<FormalProof, String> {
    self.prove_extra_mode(lane, &node, reservation, true)
  }

  fn prove_extra_unverified(
    &self,
    lane: &Lane,
    node: ExtraNode<'_, FormalProof>,
    reservation: &RecordReservation,
  ) -> Result<FormalProof, String> {
    self.prove_extra_mode(lane, &node, reservation, false)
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
      ChildKind::Ixvm => (self.ixvm_entry, ixvm::CLAIM_WORDS),
      ChildKind::Aggr => (AGGR_ENTRY, 16),
    };
    let args = outer
      .get(2..)
      .filter(|args| args.len() == arity)
      .ok_or("outer claim has the wrong arity")?;
    let system = &self.systems[index(kind)];
    let verifier = system.verifier();
    let args = system.program().checked().field().decode(args)?;
    let t_verify = Instant::now();
    // Freshly proven GPU proofs still carry their in-memory `BatchProof`,
    // avoiding a redundant `decode_batch_proof` pass on `post_prove_loop`.
    // Any cached, loaded, or serialized proof has `parsed == None` and is
    // strictly decoded from raw bytes fail-closed.
    let owned_batch;
    let parsed_batch = proof.parsed_batch();
    let batch: &BatchProof = match parsed_batch.as_deref() {
      Some(b) => b,
      None => {
        let raw = proof.raw_bytes()?;
        owned_batch = aiur::trace::stark::decode_batch_proof(raw)
          .map_err(|e| e.to_string())?;
        &owned_batch
      },
    };
    if kind == ChildKind::Ixvm {
      ixvm::pin::check_proof_row_cap_weighted(
        &self.ixvm_weights,
        batch,
        self.ixvm_row_cap,
      )?;
      self.check_ixvm_trace_shards("an IxVM proof", batch.proofs.len())?;
    }
    verifier.verify_batch(entry, &args, &[], batch)?;
    let verify_us =
      u64::try_from(t_verify.elapsed().as_micros()).unwrap_or(u64::MAX);
    self.metrics.off_lane_verify_us.fetch_add(verify_us, Ordering::Relaxed);
    let batch_verify_s = verify_us as f64 / 1e6;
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

  fn release_device_memory(&self, lane: &Lane) {
    {
      let mut last =
        lane.last_prover.lock().unwrap_or_else(PoisonError::into_inner);
      *last = None;
    }
    if lane.device.is_some() {
      let _gpu_guard =
        lane.gpu_use.lock().unwrap_or_else(PoisonError::into_inner);
      #[cfg(feature = "cuda")]
      multi_stark::cuda::release_device_memory();
    }
  }

  fn trace_shards(&self, proof: &FormalProof) -> usize {
    proof.shards
  }

  fn encode_proof(&self, _proof: &FormalProof) -> Result<Vec<u8>, String> {
    Err(crate::output::retired_v6_proof_error())
  }

  fn decode_proof(&self, bytes: &[u8]) -> Result<FormalProof, String> {
    if bytes.starts_with(b"IXAIUR2\0")
      || bytes.starts_with(b"IXAGGR2\0")
      || bytes.starts_with(b"IXSTARK6\0")
      || bytes.starts_with(&[0xF8, 0x00, 0x00, 0x06])
    {
      return Err(crate::output::retired_v6_proof_error());
    }
    if bytes.starts_with(IXVM_V7_MAGIC)
      || bytes.starts_with(AGGR_V7_MAGIC)
      || bytes.starts_with(b"IXV7VM0\0")
      || bytes.starts_with(&[0xF9, 0x00, 0x00, 0x06])
      || bytes.starts_with(&[0xF9, 0x02, 0x00, 0x06])
      || bytes.starts_with(&[0xF9, 0x04, 0x00, 0x06])
      || bytes.starts_with(&[0xF9, 0x05, 0x00, 0x06])
    {
      return Err(
        "legacy Protocol v6 Formal::decode_proof was retired in Ix 0.6.0 and does not accept Pure Protocol v7 prefixes; use FormalV7"
          .into(),
      );
    }
    Err(crate::output::retired_v6_proof_error())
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
  /// Optional quad-join scheduling mode (`None` reads `IX_QUAD_JOINS` or
  /// defaults to auto `Hybrid` when the loaded `.ixa` exports Shapes `19`/`20`;
  /// `Some(mode)` overrides explicitly and fails closed if unsupported).
  pub quad_joins: Option<QuadJoinMode>,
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
  /// Optional override for the content-addressed store directory.
  pub store_dir: Option<PathBuf>,
}

fn store_address(hex: &str) -> Result<Address, String> {
  Address::from_hex(hex)
    .ok_or_else(|| format!("expected a 64-character hex address, got {hex}"))
}

/// Retired Protocol `v6` `ix aggregate` entrypoint; fails closed in Ix 0.6.0.
/// Use [`aggregate_v7`] for Pure Protocol `v7` (`F9 00` / `F9 02`).
pub fn aggregate(
  _config: &AggregateConfig,
  _env: &ixon::Env,
  _ixvm: &System,
  _aggr: &System,
  _binding_proof_bytes: Option<Vec<u8>>,
) -> Result<Option<aggregate_controller::aggregate::Output>, String> {
  Err(crate::output::retired_v6_proof_error())
}

/// Retired Protocol `v6` `ix prove --lanes` entrypoint; fails closed in Ix 0.6.0.
/// Use [`prove_lanes_v7`] / [`prove_lanes_v7_lane_result`] for Pure Protocol `v7`.
pub fn prove_lanes(
  _config: &LaneConfig,
  _env: &ixon::Env,
  _ixvm: &System,
  _aggr: &System,
) -> Result<LaneResult, String> {
  Err(crate::output::retired_v6_proof_error())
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
  /// Optional override for the content-addressed store directory.
  pub store_dir: Option<PathBuf>,
}

/// Retired Protocol `v6` `ix aggregate --ixc` entrypoint; fails closed in Ix 0.6.0.
/// Use [`aggregate_catalog_v7`] for Pure Protocol `v7` (`F9 00` / `F9 02`).
pub fn aggregate_catalog(
  _config: &CatalogConfig,
  _ixvm: &System,
  _aggr: &System,
) -> Result<Address, String> {
  Err(crate::output::retired_v6_proof_error())
}

// ════════════════════════════════════════════════════════════════════════════
// Protocol `v7` (`F9 00`) / `v7-zk` (`F9 02`) + `< 500 KiB` `CertiWHIR`
// (`F9 04` / `F9 05`) Formal Aggregation Controller Backend (`FormalV7`)
// ════════════════════════════════════════════════════════════════════════════

/// Magic prefix for Protocol `v7` (`F9 00`) leaf (`IxVM`) proofs stored by
/// [`FormalV7`], strictly disjoint from retired Protocol `v6` (`IXAIUR2\0`).
pub const IXVM_V7_MAGIC: &[u8] = b"IXV7LF0\0";
/// Magic prefix for Protocol `v7` (`F9 00`) recursive aggregate
/// (`MultiStark::ix_aggr_v7`) proofs stored by [`FormalV7`], strictly disjoint
/// from retired Protocol `v6` (`IXAGGR2\0`).
pub const AGGR_V7_MAGIC: &[u8] = b"IXV7AG0\0";

/// Parse `IX_PROVER_PROTOCOL` (`v7` | `v7-zk`; defaults to `V7`).
/// Legacy `v6` (`Fp^3` + BLAKE3) was retired in `Ix 0.6.0` and fails closed.
pub fn configured_protocol_mode() -> Result<ProtocolMode, String> {
  match std::env::var("IX_PROVER_PROTOCOL") {
    Ok(raw) if !raw.trim().is_empty() => parse_protocol_mode(raw.trim()),
    Ok(_) | Err(std::env::VarError::NotPresent) => Ok(ProtocolMode::V7),
    Err(e) => Err(format!("IX_PROVER_PROTOCOL: {e}")),
  }
}

pub fn parse_protocol_mode(raw: &str) -> Result<ProtocolMode, String> {
  match raw.trim().to_ascii_lowercase().as_str() {
    "v6" | "v6-zk" | "v6zk" | "ixstark6" => Err(
      "Protocol v6 (Fp^3 + BLAKE3) was retired in Ix 0.6.0; use v7 (F9 00) or v7-zk (F9 02)"
        .into(),
    ),
    "v7" | "f900" | "v7-128" => Ok(ProtocolMode::V7),
    "v7-zk" | "v7zk" | "f902" | "v7-128-zk" => Ok(ProtocolMode::V7Zk),
    other => Err(format!(
      "unknown IX_PROVER_PROTOCOL {other:?} (expected v7 or v7-zk; Protocol v6 was retired in Ix 0.6.0)"
    )),
  }
}

/// Parse optional terminal `< 500 KiB` `CertiWHIR` configuration from
/// `IX_PROVER_WHIR_TERMINAL` (`off|none|0`, `transparent|f904`, `zk|f905`),
/// `IX_PROVER_WHIR_PRESET` (`v7-j` | `cdhz25`, default `cdhz25`), and
/// `IX_PROVER_WHIR_QPOW` (default `28`).
pub fn configured_terminal_whir(
  device: Option<i32>,
) -> Result<Option<WhirConfig>, String> {
  let mode_raw = match std::env::var("IX_PROVER_WHIR_TERMINAL") {
    Ok(v) => Some(v),
    Err(std::env::VarError::NotPresent) => None,
    Err(e) => return Err(format!("IX_PROVER_WHIR_TERMINAL: {e}")),
  };
  let preset_raw = match std::env::var("IX_PROVER_WHIR_PRESET") {
    Ok(v) if !v.trim().is_empty() => Some(v),
    Ok(_) | Err(std::env::VarError::NotPresent) => None,
    Err(e) => return Err(format!("IX_PROVER_WHIR_PRESET: {e}")),
  };
  let qpow_raw = match std::env::var("IX_PROVER_WHIR_QPOW") {
    Ok(v) if !v.trim().is_empty() => Some(v),
    Ok(_) | Err(std::env::VarError::NotPresent) => None,
    Err(e) => return Err(format!("IX_PROVER_WHIR_QPOW: {e}")),
  };
  parse_terminal_whir(
    mode_raw.as_deref(),
    preset_raw.as_deref(),
    qpow_raw.as_deref(),
    device,
  )
}

fn parse_terminal_whir(
  mode_raw: Option<&str>,
  preset_raw: Option<&str>,
  qpow_raw: Option<&str>,
  device: Option<i32>,
) -> Result<Option<WhirConfig>, String> {
  let Some(raw) = mode_raw.map(str::trim).filter(|s| !s.is_empty()) else {
    return Ok(None);
  };
  if raw == "0"
    || raw.eq_ignore_ascii_case("off")
    || raw.eq_ignore_ascii_case("none")
  {
    return Ok(None);
  }
  let mode = WhirMode::parse(raw)?;
  let preset = match preset_raw {
    Some(p) => WhirPreset::parse(p)?,
    None => WhirPreset::Cdhz25,
  };
  let qpow = match qpow_raw {
    Some(q) => q
      .parse::<usize>()
      .map_err(|e| format!("invalid IX_PROVER_WHIR_QPOW {q:?}: {e}"))?,
    None => WHIR_DEFAULT_QUERY_POW_BITS,
  };
  let cfg = WhirConfig::from_preset(preset, mode, qpow)
    .with_device(WhirDevice::from_option(device));
  cfg.validate()?;
  Ok(Some(cfg))
}

/// Configuration for [`FormalV7`], [`prove_lanes_v7`], and [`aggregate_v7`].
#[derive(Clone, Debug)]
pub struct FormalV7Config {
  /// Protocol `v7` FRI / commitment parameters (default
  /// [`DEFAULT_E2E_V7_PARAMETERS`] = `INNER_ARITY16_DEFAULT`, `mla=4, lfp=8`).
  pub params: aiur::trace::stark::V7Parameters,
  /// `ProtocolMode::V7` (`F9 00` root) or `ProtocolMode::V7Zk` (`F9 02` hiding
  /// root wrap over the `F9 00` recursive tree).
  pub mode: ProtocolMode,
  /// Optional `< 500 KiB` `CertiWHIR` (`F9 04`/`F9 05`) terminal root wrap.
  pub terminal_whir: Option<WhirConfig>,
  /// Optional explicit committed base-cell cap per trace shard (`None` auto-sizes
  /// from `IX_V7_SHARD_MAX_CELLS`, `IX_V7_LEVER3C`, device VRAM, `log_blowup`,
  /// and `--max-ram`).
  pub shard_max_cells: Option<u64>,
  /// Optional leaf-only (`IxVM`) committed base-cell cap override (for
  /// asymmetric Lever 3C tuning via `IX_V7_LEAF_MAX_CELLS` /
  /// `--v7-leaf-max-cells`); falls back to `shard_max_cells`.
  pub shard_max_cells_leaf: Option<u64>,
  /// Optional aggregation-only (`ix_aggr_v7`) committed base-cell cap override
  /// (`IX_V7_AGGR_MAX_CELLS` / `--v7-aggr-max-cells`); falls back to
  /// `shard_max_cells`.
  pub shard_max_cells_aggr: Option<u64>,
  /// Maximum rows per streamed trace shard (`ShardFeed` + `retention`).
  pub shard_max_rows: usize,
  /// Optional leaf-only (`IxVM`) maximum rows per streamed trace shard override
  /// (`IX_V7_LEAF_MAX_ROWS` / `--v7-leaf-max-rows`); falls back to `shard_max_rows`.
  pub shard_max_rows_leaf: Option<usize>,
  /// Optional aggregation-only (`ix_aggr_v7`) maximum rows per streamed trace
  /// shard override (`IX_V7_AGGR_MAX_ROWS` / `--v7-aggr-max-rows`); falls back
  /// to `shard_max_rows`.
  pub shard_max_rows_aggr: Option<usize>,
  /// Stage-1 retention policy across the multi-shard challenge barrier.
  pub retention: aiur::trace::stark::V7Retention,
  /// Optional `>= 32`-byte caller entropy seed for `v7-zk` / `CertiWHIR` ZK.
  pub zk_seed: Option<Vec<u8>>,
}

impl Default for FormalV7Config {
  fn default() -> Self {
    Self {
      params: DEFAULT_E2E_V7_PARAMETERS,
      mode: ProtocolMode::V7,
      terminal_whir: None,
      shard_max_cells: None,
      shard_max_cells_leaf: None,
      shard_max_cells_aggr: None,
      shard_max_rows: DEFAULT_V7_SHARD_MAX_ROWS,
      shard_max_rows_leaf: None,
      shard_max_rows_aggr: None,
      retention: aiur::trace::stark::V7Retention::Drop,
      zk_seed: None,
    }
  }
}

impl FormalV7Config {
  /// Build a [`FormalV7Config`] honoring `IX_PROVER_PROTOCOL`,
  /// `IX_V7_PARAMS`/`IX_V7_ARITY`, `IX_PROVER_WHIR_TERMINAL`,
  /// `IX_V7_LEVER3C`, `IX_V7_LEAF_MAX_CELLS`, `IX_V7_AGGR_MAX_CELLS`,
  /// `IX_V7_SHARD_MAX_ROWS`, `IX_V7_LEAF_MAX_ROWS`, `IX_V7_AGGR_MAX_ROWS`,
  /// and `IX_V7_RETENTION`.
  pub fn from_env(device: Option<i32>) -> Result<Self, String> {
    let mode = configured_protocol_mode()?;
    let params = configured_v7_params()?;
    let terminal_whir = configured_terminal_whir(device)?;
    let lever3c = configured_v7_lever3c_mode()?;
    let shard_max_rows = configured_v7_shard_max_rows_for_device(device)?;
    let shard_max_cells_leaf =
      configured_v7_kind_max_cells("IX_V7_LEAF_MAX_CELLS")?;
    let shard_max_cells_aggr =
      configured_v7_kind_max_cells("IX_V7_AGGR_MAX_CELLS")?;
    let shard_max_rows_leaf =
      configured_v7_kind_max_cells("IX_V7_LEAF_MAX_ROWS")?
        .map(|n| usize::try_from(n).map_err(|_| "IX_V7_LEAF_MAX_ROWS overflow".to_owned()))
        .transpose()?;
    let shard_max_rows_aggr =
      configured_v7_kind_max_cells("IX_V7_AGGR_MAX_ROWS")?
        .map(|n| usize::try_from(n).map_err(|_| "IX_V7_AGGR_MAX_ROWS overflow".to_owned()))
        .transpose()?;
    let retention = configured_v7_retention()?;
    let cfg = Self {
      params,
      mode,
      terminal_whir,
      shard_max_cells: lever3c.default_max_cells(),
      shard_max_cells_leaf,
      shard_max_cells_aggr,
      shard_max_rows,
      shard_max_rows_leaf,
      shard_max_rows_aggr,
      retention,
      zk_seed: None,
    };
    cfg.validate()?;
    Ok(cfg)
  }

  pub fn validate(&self) -> Result<(), String> {
    if let Some(0) = self.shard_max_cells {
      return Err("FormalV7Config shard_max_cells must be positive".into());
    }
    if let Some(0) = self.shard_max_cells_leaf {
      return Err(
        "FormalV7Config shard_max_cells_leaf must be positive".into(),
      );
    }
    if let Some(0) = self.shard_max_cells_aggr {
      return Err(
        "FormalV7Config shard_max_cells_aggr must be positive".into(),
      );
    }
    if self.shard_max_rows == 0 || !self.shard_max_rows.is_power_of_two() {
      return Err(format!(
        "FormalV7Config shard_max_rows must be a positive power of two, got {}",
        self.shard_max_rows
      ));
    }
    if let Some(r) = self.shard_max_rows_leaf
      && (r == 0 || !r.is_power_of_two())
    {
      return Err(format!(
        "FormalV7Config shard_max_rows_leaf must be a positive power of two, got {r}"
      ));
    }
    if let Some(r) = self.shard_max_rows_aggr
      && (r == 0 || !r.is_power_of_two())
    {
      return Err(format!(
        "FormalV7Config shard_max_rows_aggr must be a positive power of two, got {r}"
      ));
    }
    if let Some(seed) = &self.zk_seed {
      stark_key::security::check_v7_zk_seed(seed)?;
    }
    if let Some(whir) = &self.terminal_whir {
      whir.validate()?;
    }
    Ok(())
  }
}

/// A Protocol `v7` (`F9 00`) proof carried through `aggregate-controller`:
/// lazily-serialized canonical `V7BatchProof` bytes (serialized off the GPU
/// proving lane on first demand and dropping the parsed tree immediately
/// afterward), matching Protocol `v6`'s [`FormalProof`] off-lane pipeline.
#[derive(Clone)]
pub struct V7FormalProof {
  pub kind: ChildKind,
  pub shards: usize,
  raw: Arc<OnceLock<Arc<[u8]>>>,
  parsed: Arc<Mutex<Option<Arc<aiur::trace::stark::V7BatchProof>>>>,
}

impl std::fmt::Debug for V7FormalProof {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("V7FormalProof")
      .field("kind", &self.kind)
      .field("shards", &self.shards)
      .field("has_raw", &self.raw.get().is_some())
      .field(
        "has_parsed",
        &self.parsed.lock().unwrap_or_else(PoisonError::into_inner).is_some(),
      )
      .finish()
  }
}

impl V7FormalProof {
  /// Wrap a freshly proven [`aiur::trace::stark::V7BatchProof`] without
  /// blocking the GPU proving lane on `to_bytes()` serialization; `verify()`
  /// checks the in-memory `V7BatchProof` directly without a redundant decode,
  /// and `raw_bytes()` serializes once off-lane before releasing `parsed`.
  fn from_batch(
    kind: ChildKind,
    proof: aiur::trace::stark::V7BatchProof,
  ) -> Self {
    let shards = proof.proofs.len();
    Self {
      kind,
      shards,
      raw: Arc::new(OnceLock::new()),
      parsed: Arc::new(Mutex::new(Some(Arc::new(proof)))),
    }
  }

  pub fn from_raw(kind: ChildKind, raw: Arc<[u8]>, shards: usize) -> Self {
    let cell = OnceLock::new();
    let _ = cell.set(raw);
    Self {
      kind,
      shards,
      raw: Arc::new(cell),
      parsed: Arc::new(Mutex::new(None)),
    }
  }

  /// Return the canonical bytes and the batch from the same bounded decode.
  /// Root builders consume the batch immediately. Cached proofs retain only bytes.
  fn decode_with_batch(
    bytes: &[u8],
  ) -> Result<(Self, aiur::trace::stark::V7BatchProof), String> {
    let (kind, raw) = if let Some(raw) = bytes.strip_prefix(IXVM_V7_MAGIC) {
      (ChildKind::Ixvm, raw)
    } else if let Some(raw) = bytes.strip_prefix(AGGR_V7_MAGIC) {
      (ChildKind::Aggr, raw)
    } else {
      return Err("not a formal Protocol v7 Aiur proof".into());
    };
    let batch = aiur::trace::stark::decode_v7_batch_proof(raw)
      .map_err(|e| format!("v7 proof decode: {e}"))?;
    if batch.to_bytes().map_err(|e| e.to_string())? != raw {
      return Err("noncanonical or trailing v7 proof bytes".into());
    }
    let proof = Self::from_raw(kind, raw.into(), batch.proofs.len());
    Ok((proof, batch))
  }

  fn parsed_batch(&self) -> Option<Arc<aiur::trace::stark::V7BatchProof>> {
    self.parsed.lock().unwrap_or_else(PoisonError::into_inner).clone()
  }

  /// Borrow canonical serialized `V7BatchProof` bytes, encoding lazily off the
  /// GPU lane on first access and dropping the in-memory `V7BatchProof` tree
  /// immediately once materialized.
  pub fn raw_bytes(&self) -> Result<&[u8], String> {
    if let Some(raw) = self.raw.get() {
      return Ok(raw.as_ref());
    }
    let mut guard =
      self.parsed.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some(raw) = self.raw.get() {
      *guard = None;
      return Ok(raw.as_ref());
    }
    let batch = guard.as_ref().ok_or_else(|| {
      "v7 formal proof has neither serialized bytes nor in-memory batch"
        .to_owned()
    })?;
    let encoded: Arc<[u8]> =
      batch.to_bytes().map_err(|e| format!("v7 proof encode: {e}"))?.into();
    let _ = self.raw.set(encoded);
    *guard = None;
    Ok(self.raw.get().expect("v7 formal proof raw initialized").as_ref())
  }
}

fn v7_magic(kind: ChildKind) -> &'static [u8] {
  match kind {
    ChildKind::Ixvm => IXVM_V7_MAGIC,
    ChildKind::Aggr => AGGR_V7_MAGIC,
  }
}

/// Per-join contraction and timing record captured during [`FormalV7`] proving.
#[derive(Clone, Debug, serde::Serialize)]
pub struct V7JoinTelemetry {
  pub slot: usize,
  pub depth: usize,
  pub shape: u8,
  pub arity: usize,
  pub left_kind: &'static str,
  pub right_kind: &'static str,
  pub left_shards: usize,
  pub right_shards: usize,
  pub child_kinds: Vec<&'static str>,
  pub child_shards: Vec<usize>,
  pub out_shards: usize,
  pub exec_ms: f64,
  pub prove_wall_s: f64,
  pub trace_s: f64,
  pub proving_s: f64,
}

fn spec_tree_depth<C>(
  specs: &[aggregate_controller::plan::SlotSpec<C>],
  slot: usize,
) -> usize {
  match specs.get(slot).map(|s| s.op) {
    Some(op) if op.is_join() => {
      1 + op
        .children()
        .iter()
        .map(|&child| spec_tree_depth(specs, child))
        .max()
        .unwrap_or(0)
    },
    _ => 0,
  }
}

/// Per-phase telemetry collected during a [`FormalV7`] proving run.
#[derive(Clone, Copy, Debug, Default, serde::Serialize)]
pub struct FormalV7RunStats {
  pub claim_count: usize,
  pub aggr_count: usize,
  pub claim_trace_shards: usize,
  pub aggr_trace_shards: usize,
  pub claim_exec_ms: f64,
  pub claim_prove_ms: f64,
  pub aggr_exec_ms: f64,
  pub aggr_prove_ms: f64,
  pub wrap_zk_ms: f64,
  pub wrap_whir_ms: f64,
}

/// Output of a Protocol `v7` / `v7-zk` + optional `< 500 KiB` `CertiWHIR`
/// controller run.
#[derive(Clone, Debug)]
pub struct V7RootBundle {
  pub root_address: Address,
  pub root_claim_bytes: Vec<u8>,
  pub root_outer_claims_bytes: Vec<u8>,
  pub ixvm_vk: Vec<u8>,
  pub aggr_vk: Vec<u8>,
  pub aggr_zk_vk: Option<Vec<u8>>,
  pub root_v7_proof_bytes: Vec<u8>,
  pub root_v7_envelope: Option<Vec<u8>>,
  pub root_v7_zk_envelope: Option<Vec<u8>>,
  pub terminal_whir_proof: Option<WhirHop4Proof>,
  pub claim_trace_shards: usize,
  pub fixed_ixvm_vk: bool,
  pub quad_joins_mode: &'static str,
  pub quad_join_count: usize,
  pub binary_join_count: usize,
  pub effective_shard_max_cells: u64,
  pub stats: FormalV7RunStats,
  pub joins: Vec<V7JoinTelemetry>,
}

enum V7ProverInitState {
  Idle,
  Spawning(JoinHandle<Result<V7System, String>>),
  Taken,
}

/// Lazily initialized or pre-seeded [`V7System`] supporting asynchronous
/// background pre-warming serialized against active GPU proving via `gpu_use`.
struct DeferredV7Prover {
  lane: usize,
  kind: ChildKind,
  prog: Program,
  params: aiur::trace::stark::V7Parameters,
  enforce_floor: bool,
  device: Option<i32>,
  gpu_use: Arc<Mutex<()>>,
  cell: OnceLock<Result<V7System, String>>,
  init: Mutex<V7ProverInitState>,
}

impl DeferredV7Prover {
  fn ready(
    lane: usize,
    kind: ChildKind,
    sys: V7System,
    params: aiur::trace::stark::V7Parameters,
    enforce_floor: bool,
    device: Option<i32>,
    gpu_use: Arc<Mutex<()>>,
  ) -> Self {
    let prog = sys.program().clone();
    let cell = OnceLock::new();
    let _ = cell.set(Ok(sys));
    Self {
      lane,
      kind,
      prog,
      params,
      enforce_floor,
      device,
      gpu_use,
      cell,
      init: Mutex::new(V7ProverInitState::Taken),
    }
  }

  fn lazy(
    lane: usize,
    kind: ChildKind,
    prog: Program,
    params: aiur::trace::stark::V7Parameters,
    enforce_floor: bool,
    device: Option<i32>,
    gpu_use: Arc<Mutex<()>>,
  ) -> Self {
    Self {
      lane,
      kind,
      prog,
      params,
      enforce_floor,
      device,
      gpu_use,
      cell: OnceLock::new(),
      init: Mutex::new(V7ProverInitState::Idle),
    }
  }

  fn build_for(
    prog: &Program,
    params: aiur::trace::stark::V7Parameters,
    enforce_floor: bool,
    device: Option<i32>,
    gpu_use: &Arc<Mutex<()>>,
  ) -> Result<V7System, String> {
    let _guard = gpu_use.lock().unwrap_or_else(PoisonError::into_inner);
    if enforce_floor {
      V7System::prepare_batch_on_device(prog, params, device)
    } else {
      V7System::prepare_batch_on_device_below_floor(prog, params, device)
    }
  }

  /// Spawn background initialization if this prover is still idle.
  /// Acquires `gpu_use` inside the background thread so GPU initialization
  /// overlaps CPU join execution cleanly without colliding with an active
  /// leaf proof on the same device.
  fn warm(&self) {
    if self.cell.get().is_some() {
      return;
    }
    let mut guard = self.init.lock().unwrap_or_else(PoisonError::into_inner);
    if !matches!(*guard, V7ProverInitState::Idle) || self.cell.get().is_some() {
      return;
    }
    let prog = self.prog.clone();
    let params = self.params;
    let enforce_floor = self.enforce_floor;
    let device = self.device;
    let gpu_use = Arc::clone(&self.gpu_use);
    if let Ok(handle) = thread::Builder::new()
      .name(format!(
        "ix-v7-lane{}-{}-init",
        self.lane,
        ProverChildKind::from(self.kind).label()
      ))
      .spawn(move || {
        Self::build_for(&prog, params, enforce_floor, device, &gpu_use)
      })
    {
      *guard = V7ProverInitState::Spawning(handle);
    }
  }

  fn get(&self) -> Result<&V7System, String> {
    let result = self.cell.get_or_init(|| {
      let t_wait = Instant::now();
      let state = {
        let mut guard =
          self.init.lock().unwrap_or_else(PoisonError::into_inner);
        std::mem::replace(&mut *guard, V7ProverInitState::Taken)
      };
      let (mode, res) = match state {
        V7ProverInitState::Spawning(handle) => {
          let res = match handle.join() {
            Ok(res) => res,
            Err(_panic) => Err(format!(
              "v7 lane {}: {} prover initialization thread panicked",
              self.lane,
              ProverChildKind::from(self.kind).label(),
            )),
          };
          ("overlapped", res)
        },
        V7ProverInitState::Idle | V7ProverInitState::Taken => (
          "on-demand",
          Self::build_for(
            &self.prog,
            self.params,
            self.enforce_floor,
            self.device,
            &self.gpu_use,
          ),
        ),
      };
      if res.is_ok() {
        eprintln!(
          "[lanes-v7] lane {} {} prover ready ({mode}, wait {:.1}ms)",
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

impl Drop for DeferredV7Prover {
  fn drop(&mut self) {
    let state = {
      let mut guard = self.init.lock().unwrap_or_else(PoisonError::into_inner);
      std::mem::replace(&mut *guard, V7ProverInitState::Taken)
    };
    if let V7ProverInitState::Spawning(handle) = state {
      let _ = handle.join();
    }
  }
}

/// One GPU or CPU proving lane for [`FormalV7`], holding deduplicated /
/// lazily pre-warmed device-placed `V7System` (`Ixvm`, `Aggr`) + shared
/// `V7ZkSystem` handles, a dedicated Rayon pool, and a [`ShardFeed`] for
/// pipelined shard generation.
pub struct V7Lane {
  ixvm: Arc<DeferredV7Prover>,
  aggr: Arc<DeferredV7Prover>,
  aggr_zk: Arc<OnceLock<V7ZkSystem>>,
  aggr_prog: Program,
  params: aiur::trace::stark::V7Parameters,
  enforce_floor: bool,
  pool: rayon::ThreadPool,
  feed: ShardFeed,
  device: Option<i32>,
  gpu_use: Arc<Mutex<()>>,
  last_prover: Mutex<Option<ChildKind>>,
}

impl V7Lane {
  pub fn device(&self) -> Option<i32> {
    self.device
  }

  /// Start asynchronous background pre-warming of the `Aggr` prover so it
  /// initializes while final leaf proofs drain or join CPU execution runs.
  fn warm_aggr(&self) {
    self.aggr.warm();
  }

  /// Trim retained CUDA device memory pools cleanly only on `Ixvm` ↔ `Aggr`
  /// arena switches (avoiding redundant pool flushes between consecutive
  /// claims or consecutive joins on the same prover arena).
  fn prepare_for_prover(&self, kind: ChildKind) {
    let mut last =
      self.last_prover.lock().unwrap_or_else(PoisonError::into_inner);
    let switched_arena = last.is_some_and(|prev| prev != kind);
    *last = Some(kind);
    drop(last);
    if switched_arena && self.device.is_some() {
      #[cfg(feature = "cuda")]
      multi_stark::cuda::release_device_memory();
    }
  }

  fn prover(&self, kind: ChildKind) -> Result<&V7System, String> {
    match kind {
      ChildKind::Ixvm => self.ixvm.get(),
      ChildKind::Aggr => self.aggr.get(),
    }
  }

  fn zk_prover(&self) -> Result<&V7ZkSystem, String> {
    if let Some(sys) = self.aggr_zk.get() {
      return Ok(sys);
    }
    let _guard = self.gpu_use.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some(sys) = self.aggr_zk.get() {
      return Ok(sys);
    }
    let built = if self.enforce_floor {
      V7ZkSystem::prepare_on_device(&self.aggr_prog, self.params, self.device)?
    } else {
      V7ZkSystem::prepare_on_device_below_floor(
        &self.aggr_prog,
        self.params,
        self.device,
      )?
    };
    let _ = self.aggr_zk.set(built);
    Ok(self.aggr_zk.get().expect("v7-zk lane prover initialized"))
  }
}

/// Compact a completed Protocol `v7` [`Execution`] record (`prepare_host`
/// equivalent): releases unused query hash indexes and prefetched arena chunks
/// directly back to the record's reservation budget while keeping `Memory` type
/// slots intact for `V7Backend`'s record validation.
fn compact_v7_host_record(
  program: &Program,
  entry: &str,
  record: &mut Execution<Field>,
  reservation: Option<&RecordReservation>,
) -> Result<(), PrepareFailure> {
  let t0 = Instant::now();
  let pre_bytes = reservation.map(RecordReservation::bytes);
  let plan = program.plan().map_err(PrepareFailure::Other)?;
  let (freed, remaining) =
    aiur::trace::stark::batch::compact_v7_record_for_proving(&plan, record);
  let post_bytes = reservation.map(RecordReservation::bytes);
  if freed >= PREPARE_HOST_RELEASE_MIN_FREED_BYTES
    || pre_bytes.zip(post_bytes).is_some_and(|(pre, post)| {
      pre.saturating_sub(post) >= PREPARE_HOST_RELEASE_MIN_FREED_BYTES
    })
  {
    ix_common::release_host_memory();
  }
  eprintln!(
    "[lanes-v7] prepare_host {entry}: {:.1}ms (freed {freed} B, storage {remaining} B, record {} -> {} B)",
    t0.elapsed().as_secs_f64() * 1_000.0,
    pre_bytes.unwrap_or(0),
    post_bytes.unwrap_or(0),
  );
  Ok(())
}

/// Executed Protocol `v7` claim waiting for a [`V7Lane`].
pub struct V7ClaimRecord {
  claim: ixon::Claim,
  claim_bytes: Vec<u8>,
  args: Vec<Element>,
  record: Execution<Field>,
}

/// Executed or cached Protocol `v7` aggregate slot waiting for a [`V7Lane`].
pub enum V7Staged {
  Cached(V7FormalProof, Address),
  Executed {
    args: Vec<Element>,
    record: Box<Execution<Field>>,
    depth: usize,
    shape: u8,
    child_kinds: Vec<&'static str>,
    child_shards: Vec<usize>,
    exec_ms: f64,
  },
}

/// Protocol `v7` (`F9 00`) / `v7-zk` (`F9 02`) + `< 500 KiB` `CertiWHIR`
/// (`F9 04`/`F9 05`) formal aggregation backend implementing
/// [`aggregate_controller::Backend`] for full GPU-streamed recursive folding.
pub struct FormalV7 {
  ixvm: V7System,
  aggr: V7System,
  /// Shared lazy `V7ZkSystem` slot for `self.device` (built at most once
  /// across `FormalV7` and lane 0, avoiding duplicate `System::new`).
  aggr_zk_slot: Arc<OnceLock<V7ZkSystem>>,
  ixvm_entry: &'static str,
  aggr_entry: &'static str,
  is_ixvm_a: bool,
  ixvm_vk_mode: IxvmVkMode,
  ixvm_vk: Vec<u8>,
  aggr_vk: Vec<u8>,
  identity: WordIdentity,
  config: FormalV7Config,
  enforce_floor: bool,
  device: Option<i32>,
  shared_devices: bool,
  lanes_count: usize,
  threads_per_prover: usize,
  workspace: usize,
  max_ram_bytes: Option<u64>,
  lazy_assumed_cache: Option<Arc<LazyAssumedCache>>,
  role_maps_cache:
    Mutex<Option<(Option<Address>, Arc<crate::lazy_assumed::RoleMaps>)>>,
  /// Bounded background dropper keeping large `Execution<Field>` deallocations
  /// off the GPU proving worker thread without unbounded RSS accumulation.
  dropper: BackgroundDropper<Execution<Field>>,
  claim_count: AtomicUsize,
  aggr_count: AtomicUsize,
  claim_trace_shards: AtomicUsize,
  aggr_trace_shards: AtomicUsize,
  claim_exec_us: AtomicU64,
  claim_prove_us: AtomicU64,
  aggr_exec_us: AtomicU64,
  aggr_prove_us: AtomicU64,
  joins: Mutex<Vec<V7JoinTelemetry>>,
}

impl FormalV7 {
  /// Construct a production Protocol `v7` / `v7-zk` + optional `CertiWHIR`
  /// formal backend over `ixvm_prog` (`IxVM`) and `aggr_prog`
  /// (`MultiStark::ix_aggr_v7`), enforcing the 128-bit PQ `CDHZ25` floor.
  pub fn new(
    ixvm_prog: &Program,
    aggr_prog: &Program,
    lanes: usize,
    device: Option<i32>,
    config: FormalV7Config,
  ) -> Result<Self, String> {
    Self::build(
      ixvm_prog,
      aggr_prog,
      ixvm::resolve_entry(ixvm_prog.checked())?,
      stark_verifier::v7::V7_AGGR_ENTRY,
      lanes,
      device,
      config,
      true,
    )
  }

  /// Construct a `FormalV7` backend with custom entry names and optional
  /// below-floor parameter support (for unit tests and diagnostics only).
  #[doc(hidden)]
  #[allow(clippy::too_many_arguments)]
  pub fn new_with_entries(
    ixvm_prog: &Program,
    aggr_prog: &Program,
    ixvm_entry: &'static str,
    aggr_entry: &'static str,
    lanes: usize,
    device: Option<i32>,
    config: FormalV7Config,
    enforce_floor: bool,
  ) -> Result<Self, String> {
    Self::build(
      ixvm_prog,
      aggr_prog,
      ixvm_entry,
      aggr_entry,
      lanes,
      device,
      config,
      enforce_floor,
    )
  }

  #[allow(clippy::too_many_arguments)]
  fn build(
    ixvm_prog: &Program,
    aggr_prog: &Program,
    ixvm_entry: &'static str,
    aggr_entry: &'static str,
    lanes: usize,
    device: Option<i32>,
    config: FormalV7Config,
    enforce_floor: bool,
  ) -> Result<Self, String> {
    config.validate()?;
    // Deduplicate `System::new`: build `ixvm` ONCE directly on `device` (so
    // lane 0 / CPU / shared-device lanes reuse `self.ixvm.clone()` without
    // rebuilding a second CPU + CUDA `System`), keep `aggr` CPU-only until
    // pre-warmed for joins (reused directly on CPU lanes), and construct
    // `aggr_zk` lazily at most once in `aggr_zk_slot` when `V7Zk` wraps root.
    let (ixvm, aggr) = thread::scope(|s| -> Result<(V7System, V7System), String> {
      let aggr_h = s.spawn(|| {
        if enforce_floor {
          V7System::prepare_batch(aggr_prog, config.params)
        } else {
          V7System::prepare_batch_on_device_below_floor(
            aggr_prog,
            config.params,
            None,
          )
        }
      });
      let ixvm = if enforce_floor {
        V7System::prepare_batch_on_device(ixvm_prog, config.params, device)?
      } else {
        V7System::prepare_batch_on_device_below_floor(
          ixvm_prog,
          config.params,
          device,
        )?
      };
      let aggr = aggr_h
        .join()
        .map_err(|_| "aggr V7System init thread panicked".to_string())??;
      Ok((ixvm, aggr))
    })?;
    let aggr_zk_slot = Arc::new(OnceLock::new());
    let is_ixvm_a = is_ixvm_a_program(ixvm_prog.checked());
    let ixvm_vk = ixvm.vk_bytes()?;
    let aggr_vk = aggr.vk_bytes()?;
    let ixvm_vk_mode =
      select_ixvm_vk_mode(&ixvm_vk, aggr_prog.fixed_ixvm_key())?;
    if let Some(fixed) = aggr_prog.fixed_ixvm_key() {
      eprintln!(
        "[lanes-v7] fixed kind=0 IxVM VK v7 aggregation enabled (vk_digest={}, circuits={}, nodes={}, lookups={})",
        fixed.vk_digest_hex(),
        fixed.circuit_count,
        fixed.node_count,
        fixed.lookup_count,
      );
    }
    let ixvm_index = ixvm.entry_index(ixvm_entry, ixvm::CLAIM_WORDS)?;
    let aggr_index =
      aggr.entry_index(aggr_entry, stark_verifier::v7::V7_AGGR_WORDS)?;
    let p = config.params;
    let fri_bytes = aggregate_controller::protocol::v7_fri_parameter_bytes(
      p.log_blowup,
      0,
      p.log_final_poly_len,
      p.max_log_arity,
      p.num_queries,
      p.commit_proof_of_work_bits,
      p.query_proof_of_work_bits,
    );
    let identity = WordIdentity::new(
      FORMAL_CALL_CHANNEL,
      &ixvm_vk,
      ixvm_index,
      &aggr_vk,
      aggr_index,
      fri_bytes,
    );
    let cores = thread::available_parallelism().map_or(1, usize::from);
    let lanes_count = lanes.max(1);
    let threads_per_prover =
      prover_threads_per_lane(cores, lanes_count, device)?;
    let workspace = default_lane_host_workspace(
      device,
      lanes_count,
      record_pool::host::default_budget_for_lanes(lanes_count),
    )?;
    let lazy_assumed_cache = match std::env::var("IX_LAZY_ASSUMED_CACHE") {
      Ok(path) if !path.is_empty() => {
        let cache = LazyAssumedCache::load(Path::new(&path))?;
        eprintln!(
          "[lanes-v7] loaded Channel-8 lazy-assumed cache from {path} ({} claim(s); 0 TCB)",
          cache.len()
        );
        Some(Arc::new(cache))
      },
      Ok(_) | Err(std::env::VarError::NotPresent) => None,
      Err(error) => return Err(format!("IX_LAZY_ASSUMED_CACHE: {error}")),
    };
    crate::register_compiled_traces();
    #[cfg(feature = "compiled-trace")]
    for bundle in formal_generated::cuda::optional_bundles() {
      aiur::trace::stark::compiled::register(bundle);
    }
    let effective_cells = match config.shard_max_cells {
      Some(c) => c,
      None => configured_v7_shard_max_cells_for_device(
        device,
        config.params.log_blowup,
        None,
      )?,
    };
    eprintln!(
      "[lanes-v7] active executors: ixvm={}, aggr={}, mode={:?}, params={}, ixvm_vk_mode={:?}, quad_shapes={}, device={device:?}, shard_max_cells={}, shard_max_rows={}, workspace={:.1}GiB",
      ixvm.program().executor().name(),
      aggr.program().executor().name(),
      config.mode,
      v7_params_label(config.params),
      ixvm_vk_mode,
      aggr_prog.supports_quad_joins(),
      effective_cells,
      config.shard_max_rows,
      workspace as f64 / (1u64 << 30) as f64,
    );
    Ok(Self {
      ixvm,
      aggr,
      aggr_zk_slot,
      ixvm_entry,
      aggr_entry,
      is_ixvm_a,
      ixvm_vk_mode,
      ixvm_vk,
      aggr_vk,
      identity,
      config,
      enforce_floor,
      device,
      shared_devices: std::env::var("IX_PROVER_SHARED_DEVICES").as_deref()
        == Ok("1"),
      lanes_count,
      threads_per_prover,
      workspace,
      max_ram_bytes: None,
      lazy_assumed_cache,
      role_maps_cache: Mutex::new(None),
      dropper: BackgroundDropper::new(),
      claim_count: AtomicUsize::new(0),
      aggr_count: AtomicUsize::new(0),
      claim_trace_shards: AtomicUsize::new(0),
      aggr_trace_shards: AtomicUsize::new(0),
      claim_exec_us: AtomicU64::new(0),
      claim_prove_us: AtomicU64::new(0),
      aggr_exec_us: AtomicU64::new(0),
      aggr_prove_us: AtomicU64::new(0),
      joins: Mutex::new(Vec::new()),
    })
  }

  pub fn with_max_ram_bytes(mut self, max_ram_bytes: usize) -> Self {
    if max_ram_bytes > 0 {
      self.max_ram_bytes = u64::try_from(max_ram_bytes).ok();
      if let Ok(ws) = default_lane_host_workspace(
        self.device,
        self.lanes_count,
        Some(max_ram_bytes),
      ) {
        self.workspace = ws;
      }
    }
    self
  }

  pub fn effective_shard_max_cells(&self) -> Result<u64, String> {
    match self.config.shard_max_cells {
      Some(c) => Ok(c),
      None => configured_v7_shard_max_cells_for_device(
        self.device,
        self.config.params.log_blowup,
        self.max_ram_bytes,
      ),
    }
  }

  pub fn join_telemetry(&self) -> Vec<V7JoinTelemetry> {
    let mut rows =
      self.joins.lock().unwrap_or_else(PoisonError::into_inner).clone();
    rows.sort_by_key(|r| (r.depth, r.slot));
    rows
  }

  pub fn run_stats(&self) -> FormalV7RunStats {
    FormalV7RunStats {
      claim_count: self.claim_count.load(Ordering::Relaxed),
      aggr_count: self.aggr_count.load(Ordering::Relaxed),
      claim_trace_shards: self.claim_trace_shards.load(Ordering::Relaxed),
      aggr_trace_shards: self.aggr_trace_shards.load(Ordering::Relaxed),
      claim_exec_ms: self.claim_exec_us.load(Ordering::Relaxed) as f64 / 1000.0,
      claim_prove_ms: self.claim_prove_us.load(Ordering::Relaxed) as f64
        / 1000.0,
      aggr_exec_ms: self.aggr_exec_us.load(Ordering::Relaxed) as f64 / 1000.0,
      aggr_prove_ms: self.aggr_prove_us.load(Ordering::Relaxed) as f64 / 1000.0,
      wrap_zk_ms: 0.0,
      wrap_whir_ms: 0.0,
    }
  }

  pub fn config(&self) -> &FormalV7Config {
    &self.config
  }

  pub fn ixvm_vk(&self) -> &[u8] {
    &self.ixvm_vk
  }

  /// How `kind = 0` (`IxVM`) verifying keys are supplied to `ix_aggr_v7`.
  pub fn ixvm_vk_mode(&self) -> IxvmVkMode {
    self.ixvm_vk_mode
  }

  pub fn aggr_vk(&self) -> &[u8] {
    &self.aggr_vk
  }

  pub fn aggr_vk_digest_64(&self) -> [u8; 64] {
    self.aggr.vk_digest_64()
  }

  pub fn aggr_zk(&self) -> Option<&V7ZkSystem> {
    if self.config.mode != ProtocolMode::V7Zk {
      return None;
    }
    if let Some(sys) = self.aggr_zk_slot.get() {
      return Some(sys);
    }
    let built = if self.enforce_floor {
      V7ZkSystem::prepare_on_device(
        self.aggr.program(),
        self.config.params,
        self.device,
      )
    } else {
      V7ZkSystem::prepare_on_device_below_floor(
        self.aggr.program(),
        self.config.params,
        self.device,
      )
    }
    .ok()?;
    let _ = self.aggr_zk_slot.set(built);
    self.aggr_zk_slot.get()
  }

  pub fn lanes_count(&self) -> usize {
    self.lanes_count
  }

  pub fn allowed_blob(&self) -> &[u8] {
    &self.identity.allowed
  }

  fn keys(&self) -> Keys<'_> {
    Keys {
      allowed: &self.identity.allowed,
      ixvm: &self.ixvm_vk,
      aggr: &self.aggr_vk,
    }
  }

  fn public_input(&self, claim_bytes: &[u8]) -> Vec<u64> {
    stark_verifier::v7::v7_aggr_args(&self.identity.allowed, claim_bytes)
  }

  fn execute_v7_streams(
    &self,
    streams: &Streams<'_>,
    claim_bytes: &[u8],
    reservation: &RecordReservation,
  ) -> Result<(Vec<Element>, Execution<Field>), PrepareFailure> {
    let program = self.aggr.program().checked();
    let mut builder = AdviceBuilder::new(program.field())?;
    for (channel, key, payload) in streams.entries() {
      builder.push_bytes(*channel, key, payload)?;
    }
    let advice = builder.finish();
    reservation.reserve(advice.retained_bytes().total()).map_err(resource)?;
    let arg_words = self.public_input(claim_bytes);
    let args = program.field().decode(&arg_words)?;
    let hints = stark_verifier::prepare_advice(program, &advice)
      .map_err(PrepareFailure::Other)?;
    drop(advice);
    let (record, _) = self.aggr.program().executor().execute(
      &hints,
      self.aggr_entry,
      args.clone(),
      reservation,
    );
    let record = record.map_err(|error| match error.resource {
      Some(budget) => resource(budget),
      None => PrepareFailure::Other(format!("v7 aggr execution failed: {error}")),
    })?;
    if !record.output.is_empty() {
      return Err("v7 aggregator returned a value".into());
    }
    Ok((args, record))
  }

  fn prove_v7_on_lane_timed(
    &self,
    lane: &V7Lane,
    kind: ChildKind,
    record: &Execution<Field>,
    entry: &str,
    args: &[Element],
    verify: bool,
  ) -> Result<(V7FormalProof, f64, f64, f64), String> {
    let t0 = Instant::now();
    let prover = lane.prover(kind)?;
    let _gpu_guard =
      lane.gpu_use.lock().unwrap_or_else(PoisonError::into_inner);
    lane.prepare_for_prover(kind);
    let kind_max_cells = match kind {
      ChildKind::Ixvm => {
        self.config.shard_max_cells_leaf.or(self.config.shard_max_cells)
      },
      ChildKind::Aggr => {
        self.config.shard_max_cells_aggr.or(self.config.shard_max_cells)
      },
    };
    let kind_max_rows = match kind {
      ChildKind::Ixvm => {
        self.config.shard_max_rows_leaf.unwrap_or(self.config.shard_max_rows)
      },
      ChildKind::Aggr => {
        self.config.shard_max_rows_aggr.unwrap_or(self.config.shard_max_rows)
      },
    };
    let run = lane.pool.install(|| {
      prover.prove_record_streamed_batch(
        record,
        entry,
        args,
        &record.output,
        kind_max_cells,
        self.max_ram_bytes,
        kind_max_rows,
        self.config.retention,
        Some(&lane.feed),
        verify,
      )
    })?;
    let wall_us = u64::try_from(t0.elapsed().as_micros()).unwrap_or(u64::MAX);
    let wall_s = wall_us as f64 / 1e6;
    let trace_s = run.trace_seconds;
    let proving_s = run.proving_seconds;
    let n_shards = run.proof.proofs.len();
    let label = match kind {
      ChildKind::Ixvm => {
        self.claim_count.fetch_add(1, Ordering::Relaxed);
        self.claim_trace_shards.fetch_add(n_shards, Ordering::Relaxed);
        self.claim_prove_us.fetch_add(wall_us, Ordering::Relaxed);
        "claim"
      },
      ChildKind::Aggr => {
        self.aggr_count.fetch_add(1, Ordering::Relaxed);
        self.aggr_trace_shards.fetch_add(n_shards, Ordering::Relaxed);
        self.aggr_prove_us.fetch_add(wall_us, Ordering::Relaxed);
        "aggr"
      },
    };
    eprintln!(
      "[lanes-v7] {label} proof: {n_shards} trace shard(s), wall {wall_s:.2}s (trace {trace_s:.2}s, prove {proving_s:.2}s, r1={:.2}s, pin={:.2}s, r2={:.2}s, shard_prove={:.2}s, stall={:.2}s, verify {:.2}s)",
      run.phases.round1_seconds,
      run.pinning_seconds,
      run.phases.round2_seconds,
      run.phases.shard_prove_seconds,
      run.stall_seconds,
      run.verify_seconds,
    );
    // Keep the in-memory `V7BatchProof` off-lane: verify checks it directly
    // without a redundant decode, and `raw_bytes()` serializes lazily once off
    // the GPU proving thread.
    Ok((V7FormalProof::from_batch(kind, run.proof), wall_s, trace_s, proving_s))
  }

  fn prove_v7_on_lane(
    &self,
    lane: &V7Lane,
    kind: ChildKind,
    record: &Execution<Field>,
    entry: &str,
    args: &[Element],
    verify: bool,
  ) -> Result<V7FormalProof, String> {
    self
      .prove_v7_on_lane_timed(lane, kind, record, entry, args, verify)
      .map(|(proof, _, _, _)| proof)
  }

  fn prove_extra_v7_mode(
    &self,
    lane: &V7Lane,
    node: &ExtraNode<'_, V7FormalProof>,
    reservation: &RecordReservation,
    verify: bool,
  ) -> Result<V7FormalProof, String> {
    lane.warm_aggr();
    let streams = match node {
      ExtraNode::Discharge { child, binding, output } => {
        streams::discharge_with_mode(
          self.keys(),
          self.ixvm_vk_mode,
          v7_transport(*child)?,
          child.claim_bytes,
          v7_transport(*binding)?,
          binding.claim_bytes,
          output,
        )?
      },
      ExtraNode::Catalog { shape, children, output, preimages, trees } => {
        streams::catalog(
          self.keys(),
          *shape,
          [v7_transport(children[0])?, v7_transport(children[1])?],
          output,
          preimages,
          trees,
        )
      },
    };
    let (args, mut record) = self
      .execute_v7_streams(&streams, node.output(), reservation)
      .map_err(String::from)?;
    drop(streams);
    compact_v7_host_record(
      self.aggr.program(),
      self.aggr_entry,
      &mut record,
      Some(reservation),
    )
    .map_err(String::from)?;
    let proof = self.prove_v7_on_lane(
      lane,
      ChildKind::Aggr,
      &record,
      self.aggr_entry,
      &args,
      verify,
    )?;
    self.dropper.defer(record);
    Ok(proof)
  }

  /// Encode a canonical `F9 00` Protocol `v7` envelope for a verified
  /// `ChildKind::Aggr` root proof (returns `Ok(None)` if parameters fall below
  /// the CDHZ25 security floor).
  pub fn encode_root_v7_envelope(
    &self,
    root_claim_bytes: &[u8],
    proof: &V7FormalProof,
  ) -> Result<Option<Vec<u8>>, String> {
    if proof.kind != ChildKind::Aggr {
      return Err(
        "encode_root_v7_envelope requires an aggregate (ChildKind::Aggr) proof"
          .into(),
      );
    }
    let raw = proof.raw_bytes()?;
    let batch = aiur::trace::stark::decode_v7_batch_proof(raw)
      .map_err(|e| format!("v7 root envelope decode: {e}"))?;
    let args = self
      .aggr
      .program()
      .checked()
      .field()
      .decode(&self.public_input(root_claim_bytes))?;
    let claim_vals =
      self.aggr.backend().claim(self.aggr_entry, &args, &[])?;
    if matches!(self.config.mode, ProtocolMode::V7Zk) {
      return Err(
        "encode_root_v7_envelope requires transparent Protocol v7 root proof (got v7-zk)"
          .into(),
      );
    }
    let header = stark_shrinker::v7::V7EnvelopeHeader {
      zk: false,
      ext_degree: u8::try_from(stark_key::security::EXTENSION_DEGREE_V7)
        .unwrap(),
      params: self.config.params,
      fixed_outer_shape: true,
      salt_bytes: 0,
      shrinker_vk_digest_64: self.aggr.vk_digest_64(),
      claim_digest_64: stark_shrinker::v7::hash_publics_v7(&claim_vals),
    };
    if stark_shrinker::v7::check_cdhz25_params(&self.config.params).is_err() {
      return Ok(None);
    }
    let env = stark_shrinker::v7::encode_v7_envelope(&header, &batch)
      .map_err(|e| format!("v7 root envelope encode: {e}"))?;
    Ok(Some(env))
  }

  /// Iteratively shrink a multi-shard root proof down to a single trace shard
  /// (`18 -> 4 -> 1`) via up to [`MAX_ROOT_SHRINK_HOPS`] unary `aggregation-v7`
  /// wrap hops, preserving the exact `root_claim_bytes` and `aggr_vk`.
  ///
  /// Fails closed if `root_proof.shards == 0`, if any `Aggr -> Aggr` hop fails
  /// to strictly reduce shard count (`next_shards >= cur_shards`), if the outer
  /// claim mismatches, or if the final shard count still exceeds
  /// [`MAX_WHIR_HOP3_SHARDS`] (`8`) after the hop budget.
  pub fn shrink_root_to_single_shard(
    &self,
    lane: &V7Lane,
    root_claim_bytes: &[u8],
    root_proof: &V7FormalProof,
    root_claims_bytes: &[u8],
  ) -> Result<RootShrinkOutcome, String> {
    if root_proof.shards == 0 {
      return Err("cannot shrink a 0-shard v7 root proof".into());
    }
    let expected_aggr_outer =
      self.outer_claim(ChildKind::Aggr, root_claim_bytes);
    let expected_aggr_claims_bytes = self.claims_bytes(&expected_aggr_outer);
    if root_proof.kind == ChildKind::Aggr && root_proof.shards == 1 {
      return Ok(RootShrinkOutcome {
        proof: root_proof.clone(),
        claims_bytes: expected_aggr_claims_bytes,
        envelope_bytes: self
          .encode_root_v7_envelope(root_claim_bytes, root_proof)?,
        hop_shards: vec![1],
        wall_s: 0.0,
      });
    }

    let t_total = Instant::now();
    lane.warm_aggr();
    let pool = root_shrink_record_pool(self.device, self.max_ram_bytes);
    let mut cur_proof = root_proof.clone();
    let mut cur_claims_bytes = root_claims_bytes.to_vec();
    let mut hop_shards = vec![cur_proof.shards];
    let mut hops_used = 0usize;

    for hop in 1..=MAX_ROOT_SHRINK_HOPS {
      if cur_proof.kind == ChildKind::Aggr && cur_proof.shards <= 1 {
        break;
      }
      let prev_kind = cur_proof.kind;
      let prev_shards = cur_proof.shards;
      let reservation = pool
        .try_admit()
        .map_err(|e| format!("root shrink hop {hop} pool admission: {e:?}"))?
        .ok_or_else(|| {
          format!("root shrink hop {hop} failed to acquire record reservation")
        })?;
      let streams = streams::wrap_with_mode(
        self.keys(),
        self.ixvm_vk_mode,
        aggregate_controller::protocol::shape_code(prev_kind, None),
        Transport {
          kind: prev_kind,
          proof: cur_proof.raw_bytes()?,
          claims: &cur_claims_bytes,
        },
      );
      let t_exec = Instant::now();
      let (args, mut record) = self
        .execute_v7_streams(&streams, root_claim_bytes, &reservation)
        .map_err(String::from)?;
      drop(streams);
      compact_v7_host_record(
        self.aggr.program(),
        self.aggr_entry,
        &mut record,
        Some(&reservation),
      )
      .map_err(String::from)?;
      let exec_ms = t_exec.elapsed().as_secs_f64() * 1000.0;
      let (wrapped, prove_wall_s, _, _) = self.prove_v7_on_lane_timed(
        lane,
        ChildKind::Aggr,
        &record,
        self.aggr_entry,
        &args,
        true,
      )?;
      drop(record);
      drop(reservation);
      ix_common::release_host_memory();

      let outer: Vec<u64> = self
        .aggr
        .backend()
        .claim(self.aggr_entry, &args, &[])?
        .iter()
        .map(PrimeField64::as_canonical_u64)
        .collect();
      if outer != expected_aggr_outer {
        return Err(format!(
          "unary root shrink hop {hop} produced mismatched outer claim"
        ));
      }
      let next_shards = wrapped.shards;
      validate_root_shrink_progress(
        hop,
        prev_kind == ChildKind::Aggr,
        prev_shards,
        next_shards,
      )?;
      eprintln!(
        "[lanes-v7] root shrink hop {hop}: {prev_shards} -> {next_shards} shard(s), exec={exec_ms:.1}ms, prove_wall={prove_wall_s:.2}s",
      );
      hop_shards.push(next_shards);
      cur_proof = wrapped;
      cur_claims_bytes = expected_aggr_claims_bytes.clone();
      hops_used = hop;
      if next_shards <= 1 {
        break;
      }
    }

    validate_root_shrink_final(hops_used, cur_proof.shards)?;
    let envelope_bytes =
      self.encode_root_v7_envelope(root_claim_bytes, &cur_proof)?;
    Ok(RootShrinkOutcome {
      proof: cur_proof,
      claims_bytes: cur_claims_bytes,
      envelope_bytes,
      hop_shards,
      wall_s: t_total.elapsed().as_secs_f64(),
    })
  }

  /// Wrap a verified Protocol `v7` (`F9 00`) root proof into:
  /// 1. an optional hiding Protocol `v7-zk` (`F9 02`) outer wrap (when
  ///    `config.mode == ProtocolMode::V7Zk`), and
  /// 2. an optional cryptographically bound Option D2 (`WHIR-in-WHIR`,
  ///    `WhirEnvelopeHeaderV2`, `F9 04` `< 512,000 B` / `F9 05` `< 560,000 B`)
  ///    terminal root proof (when `config.terminal_whir.is_some()`), shrinking
  ///    multi-shard roots down to a single shard (`Shard1`, `m=24 -> m=23`)
  ///    fail-closed before entering `CertiWHIR`.
  pub fn wrap_root_terminal(
    &self,
    lane: &V7Lane,
    root_claim_bytes: &[u8],
    root_proof: &V7FormalProof,
    root_claims_bytes: &[u8],
  ) -> Result<(Option<Vec<u8>>, Option<WhirHop4Proof>), String> {
    let mut zk_envelope = None;
    let raw_root_bytes = root_proof.raw_bytes()?;

    if self.config.mode == ProtocolMode::V7Zk {
      self.release_device_memory(lane);
      let zk_sys = lane.zk_prover()?;
      let streams = streams::wrap_with_mode(
        self.keys(),
        self.ixvm_vk_mode,
        aggregate_controller::protocol::shape_code(ChildKind::Aggr, None),
        Transport {
          kind: ChildKind::Aggr,
          proof: raw_root_bytes,
          claims: root_claims_bytes,
        },
      );
      let _gpu_guard =
        lane.gpu_use.lock().unwrap_or_else(PoisonError::into_inner);
      let proven = zk_sys.prove_aggr_v7(
        &streams,
        &self.identity.allowed,
        root_claim_bytes,
        self.config.zk_seed.as_deref(),
      )?;
      zk_envelope = proven.envelope_bytes;
    }

    let whir_proof = if let Some(whir_cfg) = &self.config.terminal_whir {
      let shrunk_opt = if root_proof.shards > 1 || root_proof.kind != ChildKind::Aggr {
        Some(self.shrink_root_to_single_shard(
          lane,
          root_claim_bytes,
          root_proof,
          root_claims_bytes,
        )?)
      } else {
        None
      };
      let (whir_raw_bytes, whir_claims_bytes, whir_shards) = match &shrunk_opt {
        Some(shrunk) => (
          shrunk.proof.raw_bytes()?,
          shrunk.claims_bytes.as_slice(),
          shrunk.proof.shards,
        ),
        None => (raw_root_bytes, root_claims_bytes, root_proof.shards),
      };
      self.release_device_memory(lane);
      let mut cfg = whir_cfg.clone();
      if matches!(cfg.device, WhirDevice::Cuda(_)) {
        cfg.device = WhirDevice::from_option(lane.device);
      }
      let _gpu_guard =
        lane.gpu_use.lock().unwrap_or_else(PoisonError::into_inner);
      Some(prove_bound_root_d2(
        &cfg,
        self.aggr_vk(),
        whir_claims_bytes,
        whir_raw_bytes,
        whir_shards,
        self.config.zk_seed.as_deref(),
        false,
      )?)
    } else {
      None
    };
    Ok((zk_envelope, whir_proof))
  }
}

/// Maximum unary `aggregation-v7` shrink hops allowed to reduce a multi-shard
/// root proof down to a single trace shard (`18 -> 4 -> 1`) prior to Option D2
/// `CertiWHIR`.
pub const MAX_ROOT_SHRINK_HOPS: usize = 4;
/// Maximum trace shard count supported by `Hop3Tier::select_for_shards`.
pub const MAX_WHIR_HOP3_SHARDS: usize = 8;

// CPU shrink must honor the host budget even below the GPU record floor.
fn root_shrink_record_pool(
  device: Option<i32>,
  max_ram_bytes: Option<u64>,
) -> record_pool::RecordPool {
  const GPU_FLOOR: usize = 64 << 30;
  let budget = max_ram_bytes
    .and_then(|n| usize::try_from(n).ok())
    .filter(|&n| n > 0)
    .or_else(|| record_pool::host::default_budget_for_lanes(1))
    .unwrap_or(GPU_FLOOR);
  let limit =
    if device.is_some() { budget.max(GPU_FLOOR) } else { budget.max(1) };
  record_pool::RecordPool::new(limit, limit.min(16 << 20))
}

/// Outcome of [`FormalV7::shrink_root_to_single_shard`].
#[derive(Clone, Debug)]
pub struct RootShrinkOutcome {
  pub proof: V7FormalProof,
  pub claims_bytes: Vec<u8>,
  pub envelope_bytes: Option<Vec<u8>>,
  pub hop_shards: Vec<usize>,
  pub wall_s: f64,
}

/// Fail-closed progress check for one unary root shrink hop.
pub fn validate_root_shrink_progress(
  hop: usize,
  prev_is_aggr: bool,
  prev_shards: usize,
  next_shards: usize,
) -> Result<(), String> {
  if next_shards == 0 {
    return Err(format!("unary root shrink hop {hop} returned 0 trace shards"));
  }
  if prev_is_aggr && next_shards >= prev_shards {
    return Err(format!(
      "unary root shrink hop {hop} failed to reduce trace shards ({prev_shards} -> {next_shards})"
    ));
  }
  Ok(())
}

/// Fail-closed post-loop bound check after unary root shrinking.
pub fn validate_root_shrink_final(
  hops_used: usize,
  final_shards: usize,
) -> Result<(), String> {
  if final_shards == 0 || final_shards > MAX_WHIR_HOP3_SHARDS {
    return Err(format!(
      "unary root shrink failed to reach <= {MAX_WHIR_HOP3_SHARDS} trace shards within {MAX_ROOT_SHRINK_HOPS} hops (hops={hops_used}, remaining={final_shards})"
    ));
  }
  Ok(())
}

impl Identity for FormalV7 {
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

fn v7_child<'s>(slot: &'s BackendSlot<FormalV7>) -> Result<Child<'s>, String> {
  Ok(Child {
    kind: slot.kind,
    statement: &slot.statement,
    proof: slot.proof.raw_bytes()?,
    claims: &slot.claims_bytes,
  })
}

fn v7_transport(
  c: ChildProof<'_, V7FormalProof>,
) -> Result<Transport<'_>, String> {
  Ok(Transport {
    kind: c.kind,
    proof: c.proof.raw_bytes()?,
    claims: c.claims_bytes,
  })
}

impl Backend for FormalV7 {
  type Lane = V7Lane;
  type Proof = V7FormalProof;
  type ClaimRecord = V7ClaimRecord;
  type Staged = V7Staged;
  type Binding = ();

  fn supports_quad_joins(&self) -> bool {
    self.aggr.program().supports_quad_joins()
  }

  fn lanes(&self, count: usize) -> Result<Vec<V7Lane>, String> {
    let shared_gpu_use = self.shared_devices.then(|| Arc::new(Mutex::new(())));
    let shared_aggr = self.shared_devices.then(|| {
      let gpu_use = Arc::clone(shared_gpu_use.as_ref().unwrap());
      if self.device.is_none() {
        Arc::new(DeferredV7Prover::ready(
          0,
          ChildKind::Aggr,
          self.aggr.clone(),
          self.config.params,
          self.enforce_floor,
          None,
          gpu_use,
        ))
      } else {
        Arc::new(DeferredV7Prover::lazy(
          0,
          ChildKind::Aggr,
          self.aggr.program().clone(),
          self.config.params,
          self.enforce_floor,
          self.device,
          gpu_use,
        ))
      }
    });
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
        let pool = rayon::ThreadPoolBuilder::new()
          .num_threads(self.threads_per_prover)
          .build()
          .map_err(|e| e.to_string())?;
        let feed = ShardFeed::new(self.threads_per_prover)?;
        let gpu_use = shared_gpu_use
          .as_ref()
          .map_or_else(|| Arc::new(Mutex::new(())), Arc::clone);
        // Deduplicate `System::new`: whenever `device == self.device` (always
        // true for lane 0, all CPU lanes, and all shared-device lanes), reuse
        // `self.ixvm` directly without constructing a second `V7System`.
        let ixvm = if device == self.device {
          Arc::new(DeferredV7Prover::ready(
            lane,
            ChildKind::Ixvm,
            self.ixvm.clone(),
            self.config.params,
            self.enforce_floor,
            device,
            Arc::clone(&gpu_use),
          ))
        } else {
          Arc::new(DeferredV7Prover::lazy(
            lane,
            ChildKind::Ixvm,
            self.ixvm.program().clone(),
            self.config.params,
            self.enforce_floor,
            device,
            Arc::clone(&gpu_use),
          ))
        };
        // On CPU lanes reuse `self.aggr` directly (0 extra `System::new`); on
        // GPU lanes pre-warm lazily via `DeferredV7Prover`.
        let aggr = if let Some(shared) = &shared_aggr {
          Arc::clone(shared)
        } else if device.is_none() {
          Arc::new(DeferredV7Prover::ready(
            lane,
            ChildKind::Aggr,
            self.aggr.clone(),
            self.config.params,
            self.enforce_floor,
            None,
            Arc::clone(&gpu_use),
          ))
        } else {
          Arc::new(DeferredV7Prover::lazy(
            lane,
            ChildKind::Aggr,
            self.aggr.program().clone(),
            self.config.params,
            self.enforce_floor,
            device,
            Arc::clone(&gpu_use),
          ))
        };
        let aggr_zk = if device == self.device {
          Arc::clone(&self.aggr_zk_slot)
        } else {
          Arc::new(OnceLock::new())
        };
        Ok(V7Lane {
          ixvm,
          aggr,
          aggr_zk,
          aggr_prog: self.aggr.program().clone(),
          params: self.config.params,
          enforce_floor: self.enforce_floor,
          pool,
          feed,
          device,
          gpu_use,
          last_prover: Mutex::new(None),
        })
      })
      .collect()
  }

  fn resident_bytes(&self) -> usize {
    usize::try_from(planning::resident_memory()).unwrap_or(usize::MAX)
  }

  fn default_trace_cells(&self) -> Result<usize, String> {
    let cells = planning::configured_cells_for_device(self.device)?;
    usize::try_from(cells)
      .map_err(|e| format!("trace cell limit overflow: {e}"))
  }

  fn lane_workspace_bytes(&self, _cells: usize) -> Option<usize> {
    Some(self.workspace)
  }

  fn record_storage_factor(&self) -> f64 {
    ixon::shard::record_storage_factor(self.is_ixvm_a)
  }

  fn bind(&self, _reservation: &RecordReservation) {}

  fn execute_claim(
    &self,
    _lane: &V7Lane,
    env: &ixon::Env,
    inert: &FxHashSet<Address>,
    owned: &[Address],
    expected: &ixon::Claim,
    _budget: Option<usize>,
    reservation: &RecordReservation,
  ) -> Result<V7ClaimRecord, PrepareFailure> {
    let t0 = Instant::now();
    let (claim_bytes, decoded_args, mut record) = execute_ixvm_claim_record(
      self.ixvm.program(),
      self.ixvm_entry,
      self.lazy_assumed_cache.as_deref(),
      &self.role_maps_cache,
      env,
      inert,
      owned,
      expected,
      reservation,
    )?;
    compact_v7_host_record(
      self.ixvm.program(),
      self.ixvm_entry,
      &mut record,
      Some(reservation),
    )?;
    let exec_us = u64::try_from(t0.elapsed().as_micros()).unwrap_or(u64::MAX);
    self.claim_exec_us.fetch_add(exec_us, Ordering::Relaxed);
    Ok(V7ClaimRecord {
      claim: expected.clone(),
      claim_bytes,
      args: decoded_args,
      record,
    })
  }

  fn execute_aggregate(
    &self,
    lane: &V7Lane,
    run: Run<'_, Vec<u64>>,
    slot: usize,
    children: &[Arc<BackendSlot<Self>>],
    reservation: &RecordReservation,
  ) -> Result<V7Staged, PrepareFailure> {
    let spec = run.specs.get(slot).ok_or("missing v7 aggregate slot spec")?;
    if run.reuse_cache
      && run.reprove_slot != Some(slot)
      && let Some((decoded, address)) = load_cached(
        run.store_dir,
        run.cache_dir,
        slot,
        spec,
        |raw| self.decode_proof(raw),
        |outer, proof| self.verify(ChildKind::Aggr, outer, proof),
      )
    {
      return Ok(V7Staged::Cached(decoded, address));
    }
    // Pre-warm the lazy `Aggr` prover asynchronously while the first join
    // executes on CPU and final leaves finish on GPU (`gpu_use` serializes
    // device allocation safely against any in-flight leaf proof).
    lane.warm_aggr();
    let (streams, shape, child_kinds, child_shards) = match (spec.op, children) {
      (PlanOp::Join(..), [left, right]) => {
        let shape = if spec.structural {
          aggregate_controller::protocol::structural_shape_code(
            left.kind, right.kind,
          )
        } else {
          aggregate_controller::protocol::shape_code(
            left.kind,
            Some(right.kind),
          )
        };
        let streams = streams::pair_with_mode(
          self.keys(),
          self.ixvm_vk_mode,
          shape,
          v7_child(left).map_err(PrepareFailure::Other)?,
          v7_child(right).map_err(PrepareFailure::Other)?,
          &spec.statement,
          spec.structural,
          run.owner_by_address,
        )?;
        (
          streams,
          shape,
          vec![
            ProverChildKind::from(left.kind).label(),
            ProverChildKind::from(right.kind).label(),
          ],
          vec![left.proof.shards, right.proof.shards],
        )
      },
      (PlanOp::QuadJoin(..), [c0, c1, c2, c3]) => {
        if !self.aggr.program().supports_quad_joins() {
          return Err(
            "FormalV7: PlanOp::QuadJoin scheduled on an aggregation artifact lacking Shapes 19/20"
              .into(),
          );
        }
        let shape =
          aggregate_controller::protocol::quad_shape_code(spec.structural);
        let streams = streams::quad_with_mode(
          self.keys(),
          self.ixvm_vk_mode,
          [
            v7_child(c0).map_err(PrepareFailure::Other)?,
            v7_child(c1).map_err(PrepareFailure::Other)?,
            v7_child(c2).map_err(PrepareFailure::Other)?,
            v7_child(c3).map_err(PrepareFailure::Other)?,
          ],
          &spec.statement,
          spec.structural,
          run.owner_by_address,
        )?;
        (
          streams,
          shape,
          vec![
            ProverChildKind::from(c0.kind).label(),
            ProverChildKind::from(c1.kind).label(),
            ProverChildKind::from(c2.kind).label(),
            ProverChildKind::from(c3.kind).label(),
          ],
          vec![
            c0.proof.shards,
            c1.proof.shards,
            c2.proof.shards,
            c3.proof.shards,
          ],
        )
      },
      _ => {
        return Err(
          "FormalV7 proves binary (2-child) or quad (4-child) joins; wrap-first leaves are not scheduled"
            .into(),
        );
      },
    };
    let t_exec = Instant::now();
    let (args, mut record) =
      self.execute_v7_streams(&streams, &spec.statement.claim_bytes, reservation)?;
    drop(streams);
    compact_v7_host_record(
      self.aggr.program(),
      self.aggr_entry,
      &mut record,
      Some(reservation),
    )?;
    let exec_us =
      u64::try_from(t_exec.elapsed().as_micros()).unwrap_or(u64::MAX);
    self.aggr_exec_us.fetch_add(exec_us, Ordering::Relaxed);
    let depth = spec_tree_depth(run.specs, slot);
    Ok(V7Staged::Executed {
      args,
      record: Box::new(record),
      depth,
      shape,
      child_kinds,
      child_shards,
      exec_ms: exec_us as f64 / 1000.0,
    })
  }

  fn prove_claim(
    &self,
    lane: &V7Lane,
    record: V7ClaimRecord,
  ) -> Result<ProvenClaim<V7FormalProof>, String> {
    let V7ClaimRecord { claim, claim_bytes, args, record } = record;
    let proof = self.prove_v7_on_lane(
      lane,
      ChildKind::Ixvm,
      &record,
      self.ixvm_entry,
      &args,
      true,
    )?;
    self.dropper.defer(record);
    Ok(ProvenClaim { claim, claim_bytes, proof })
  }

  fn prove_claim_unverified(
    &self,
    lane: &V7Lane,
    record: V7ClaimRecord,
  ) -> Result<ProvenClaim<V7FormalProof>, String> {
    let V7ClaimRecord { claim, claim_bytes, args, record } = record;
    let proof = self.prove_v7_on_lane(
      lane,
      ChildKind::Ixvm,
      &record,
      self.ixvm_entry,
      &args,
      false,
    )?;
    self.dropper.defer(record);
    Ok(ProvenClaim { claim, claim_bytes, proof })
  }

  fn prove_aggregate(
    &self,
    lane: &V7Lane,
    run: Run<'_, Vec<u64>>,
    slot: usize,
    staged: V7Staged,
  ) -> Result<Arc<BackendSlot<Self>>, String> {
    let spec = run.specs.get(slot).ok_or("missing v7 aggregate slot spec")?;
    let (proof, proof_address) = match staged {
      V7Staged::Cached(proof, address) => (proof, Some(address)),
      V7Staged::Executed {
        args,
        record,
        depth,
        shape,
        child_kinds,
        child_shards,
        exec_ms,
      } => {
        let (proof, prove_wall_s, trace_s, proving_s) = self
          .prove_v7_on_lane_timed(
            lane,
            ChildKind::Aggr,
            &record,
            self.aggr_entry,
            &args,
            true,
          )?;
        self.dropper.defer(*record);
        let out_shards = proof.shards;
        let arity = child_shards.len();
        let child_sum = child_shards.iter().copied().sum::<usize>().max(1);
        let (left_kind, right_kind, left_shards, right_shards) =
          if arity == 4 {
            eprintln!(
              "[lanes-v7] quad-join slot={slot} depth={depth} shape={shape} ({}:{} + {}:{} + {}:{} + {}:{} -> {out_shards} shard(s), rho={:.3}) exec={exec_ms:.1}ms prove_wall={prove_wall_s:.2}s",
              child_kinds[0],
              child_shards[0],
              child_kinds[1],
              child_shards[1],
              child_kinds[2],
              child_shards[2],
              child_kinds[3],
              child_shards[3],
              out_shards as f64 / child_sum as f64,
            );
            (
              "quad",
              "quad",
              child_shards[0] + child_shards[1],
              child_shards[2] + child_shards[3],
            )
          } else {
            let lk = child_kinds.first().copied().unwrap_or("unknown");
            let rk = child_kinds.get(1).copied().unwrap_or("unknown");
            let ls = child_shards.first().copied().unwrap_or(0);
            let rs = child_shards.get(1).copied().unwrap_or(0);
            eprintln!(
              "[lanes-v7] join slot={slot} depth={depth} shape={shape} ({lk}:{ls} + {rk}:{rs} -> {out_shards} shard(s), rho={:.3}) exec={exec_ms:.1}ms prove_wall={prove_wall_s:.2}s",
              out_shards as f64 / child_sum as f64,
            );
            (lk, rk, ls, rs)
          };
        self.joins.lock().unwrap_or_else(PoisonError::into_inner).push(
          V7JoinTelemetry {
            slot,
            depth,
            shape,
            arity,
            left_kind,
            right_kind,
            left_shards,
            right_shards,
            child_kinds,
            child_shards,
            out_shards,
            exec_ms,
            prove_wall_s,
            trace_s,
            proving_s,
          },
        );
        let outer: Vec<u64> = self
          .aggr
          .backend()
          .claim(self.aggr_entry, &args, &[])?
          .iter()
          .map(PrimeField64::as_canonical_u64)
          .collect();
        if outer != spec.outer_claim {
          return Err(
            "v7 aggregate prover returned an unexpected outer claim".into(),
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
    lane: &V7Lane,
    run: Run<'_, Vec<u64>>,
    slot: usize,
    staged: V7Staged,
  ) -> Result<ProvenAggregate<V7FormalProof>, String> {
    let spec = run.specs.get(slot).ok_or("missing v7 aggregate slot spec")?;
    match staged {
      V7Staged::Cached(proof, address) => {
        Ok(ProvenAggregate::Cached { proof, address })
      },
      V7Staged::Executed {
        args,
        record,
        depth,
        shape,
        child_kinds,
        child_shards,
        exec_ms,
      } => {
        let (proof, prove_wall_s, trace_s, proving_s) = self
          .prove_v7_on_lane_timed(
            lane,
            ChildKind::Aggr,
            &record,
            self.aggr_entry,
            &args,
            false,
          )?;
        self.dropper.defer(*record);
        let out_shards = proof.shards;
        let arity = child_shards.len();
        let child_sum = child_shards.iter().copied().sum::<usize>().max(1);
        let (left_kind, right_kind, left_shards, right_shards) =
          if arity == 4 {
            eprintln!(
              "[lanes-v7] quad-join slot={slot} depth={depth} shape={shape} ({}:{} + {}:{} + {}:{} + {}:{} -> {out_shards} shard(s), rho={:.3}) exec={exec_ms:.1}ms prove_wall={prove_wall_s:.2}s",
              child_kinds[0],
              child_shards[0],
              child_kinds[1],
              child_shards[1],
              child_kinds[2],
              child_shards[2],
              child_kinds[3],
              child_shards[3],
              out_shards as f64 / child_sum as f64,
            );
            (
              "quad",
              "quad",
              child_shards[0] + child_shards[1],
              child_shards[2] + child_shards[3],
            )
          } else {
            let lk = child_kinds.first().copied().unwrap_or("unknown");
            let rk = child_kinds.get(1).copied().unwrap_or("unknown");
            let ls = child_shards.first().copied().unwrap_or(0);
            let rs = child_shards.get(1).copied().unwrap_or(0);
            eprintln!(
              "[lanes-v7] join slot={slot} depth={depth} shape={shape} ({lk}:{ls} + {rk}:{rs} -> {out_shards} shard(s), rho={:.3}) exec={exec_ms:.1}ms prove_wall={prove_wall_s:.2}s",
              out_shards as f64 / child_sum as f64,
            );
            (lk, rk, ls, rs)
          };
        self.joins.lock().unwrap_or_else(PoisonError::into_inner).push(
          V7JoinTelemetry {
            slot,
            depth,
            shape,
            arity,
            left_kind,
            right_kind,
            left_shards,
            right_shards,
            child_kinds,
            child_shards,
            out_shards,
            exec_ms,
            prove_wall_s,
            trace_s,
            proving_s,
          },
        );
        let outer: Vec<u64> = self
          .aggr
          .backend()
          .claim(self.aggr_entry, &args, &[])?
          .iter()
          .map(PrimeField64::as_canonical_u64)
          .collect();
        if outer != spec.outer_claim {
          return Err(
            "v7 aggregate prover returned an unexpected outer claim".into(),
          );
        }
        Ok(ProvenAggregate::Unverified(proof))
      },
    }
  }

  fn wrap_root(
    &self,
    lane: &V7Lane,
    _run: Run<'_, Vec<u64>>,
    root: &BackendSlot<Self>,
    proof: &V7FormalProof,
    reservation: &RecordReservation,
  ) -> Result<V7FormalProof, String> {
    lane.warm_aggr();
    let streams = streams::wrap_with_mode(
      self.keys(),
      self.ixvm_vk_mode,
      aggregate_controller::protocol::shape_code(ChildKind::Aggr, None),
      Transport {
        kind: ChildKind::Aggr,
        proof: proof.raw_bytes()?,
        claims: &root.claims_bytes,
      },
    );
    let (args, mut record) = self
      .execute_v7_streams(&streams, &root.statement.claim_bytes, reservation)
      .map_err(String::from)?;
    drop(streams);
    compact_v7_host_record(
      self.aggr.program(),
      self.aggr_entry,
      &mut record,
      Some(reservation),
    )
    .map_err(String::from)?;
    let wrapped = self.prove_v7_on_lane(
      lane,
      ChildKind::Aggr,
      &record,
      self.aggr_entry,
      &args,
      false,
    )?;
    self.dropper.defer(record);
    Ok(wrapped)
  }

  fn prove_extra(
    &self,
    lane: &V7Lane,
    node: ExtraNode<'_, V7FormalProof>,
    reservation: &RecordReservation,
  ) -> Result<V7FormalProof, String> {
    self.prove_extra_v7_mode(lane, &node, reservation, true)
  }

  fn prove_extra_unverified(
    &self,
    lane: &V7Lane,
    node: ExtraNode<'_, V7FormalProof>,
    reservation: &RecordReservation,
  ) -> Result<V7FormalProof, String> {
    self.prove_extra_v7_mode(lane, &node, reservation, false)
  }

  fn verify(
    &self,
    kind: ChildKind,
    outer: &Vec<u64>,
    proof: &V7FormalProof,
  ) -> Result<(), String> {
    if proof.kind != kind {
      return Err("v7 proof belongs to the other recursion kind".into());
    }
    let (system, entry, arity) = match kind {
      ChildKind::Ixvm => (&self.ixvm, self.ixvm_entry, ixvm::CLAIM_WORDS),
      ChildKind::Aggr => {
        (&self.aggr, self.aggr_entry, stark_verifier::v7::V7_AGGR_WORDS)
      },
    };
    let args = outer
      .get(2..)
      .filter(|args| args.len() == arity)
      .ok_or("v7 outer claim has the wrong arity")?;
    let args = system.program().checked().field().decode(args)?;
    // Fast path: verify freshly-proven in-memory `V7BatchProof` directly off
    // the GPU lane without a redundant `to_bytes` + `decode` roundtrip.
    if let Some(batch) = proof.parsed_batch() {
      system.verify_proof(entry, &args, &[], &batch)?;
      return Ok(());
    }
    let _ = system.verify_proof_bytes(entry, &args, &[], proof.raw_bytes()?)?;
    Ok(())
  }

  fn verify_on(
    &self,
    _lane: &V7Lane,
    kind: ChildKind,
    outer: &Vec<u64>,
    proof: &V7FormalProof,
  ) -> Result<(), String> {
    self.verify(kind, outer, proof)
  }

  fn release_device_memory(&self, lane: &V7Lane) {
    {
      let mut last =
        lane.last_prover.lock().unwrap_or_else(PoisonError::into_inner);
      *last = None;
    }
    if lane.device.is_some() {
      let _gpu_guard =
        lane.gpu_use.lock().unwrap_or_else(PoisonError::into_inner);
      #[cfg(feature = "cuda")]
      multi_stark::cuda::release_device_memory();
    }
  }

  fn trace_shards(&self, proof: &V7FormalProof) -> usize {
    proof.shards
  }

  fn encode_proof(&self, proof: &V7FormalProof) -> Result<Vec<u8>, String> {
    let raw = proof.raw_bytes()?;
    let mut bytes = Vec::with_capacity(v7_magic(proof.kind).len() + raw.len());
    bytes.extend_from_slice(v7_magic(proof.kind));
    bytes.extend_from_slice(raw);
    Ok(bytes)
  }

  fn decode_proof(&self, bytes: &[u8]) -> Result<V7FormalProof, String> {
    let (proof, _) = V7FormalProof::decode_with_batch(bytes)?;
    Ok(proof)
  }
}

/// Run the full `aggregate-controller` lanes pipeline under Protocol `v7`
/// (`F9 00`) / `v7-zk` (`F9 02`) + optional `< 500 KiB` `CertiWHIR` (`F9 04` /
/// `F9 05`) terminal root wrap on Blackwell GPU or CPU.
pub fn prove_lanes_v7(
  config: &LaneConfig,
  v7_config: FormalV7Config,
  env: &ixon::Env,
  ixvm_prog: &Program,
  aggr_prog: &Program,
) -> Result<V7RootBundle, String> {
  let backend = FormalV7::new(
    ixvm_prog,
    aggr_prog,
    config.lanes,
    config.device,
    v7_config,
  )?
  .with_max_ram_bytes(config.max_ram_bytes);
  let mut controller = lanes::Config::new(
    config.lanes,
    config.max_ram_bytes,
    config.exec_jobs,
    config.structural_above,
  );
  controller.fold.quad_joins = effective_quad_joins(config.quad_joins)?;
  controller.use_cache = config.use_cache;
  controller.use_index = config.use_index;
  controller.fresh = config.fresh;
  controller.out_manifest = config.out_manifest.clone();
  controller.claims_only = config.claims_only;
  controller.select = config.select.clone();
  controller.assume_binding = config.assume_binding;
  controller.binding_proof = config.binding_proof.clone();
  controller.store_dir = config.store_dir.clone();
  let text = lanes::run(&controller, &backend, env, &config.manifest)?;
  let root_address = store_address(text.trim())?;
  let store_dir = aggregate_controller::store::resolve_store_dir(
    config.store_dir.as_deref(),
  )?;
  let wrapper_raw =
    aggregate_controller::store::read_store(&store_dir, &root_address)?;
  let wrapper = aggregate_controller::store::decode_wrapper(&wrapper_raw)?;
  drop(wrapper_raw);
  let (decoded, batch) = V7FormalProof::decode_with_batch(&wrapper.proof)?;
  let mut root_claim_bytes = Vec::new();
  wrapper.claim.put(&mut root_claim_bytes);
  drop(wrapper);
  let (outer, claim_vals, root_vk_digest) = match decoded.kind {
    ChildKind::Aggr => {
      let outer = backend.outer_claim(ChildKind::Aggr, &root_claim_bytes);
      let args = backend
        .aggr
        .program()
        .checked()
        .field()
        .decode(&backend.public_input(&root_claim_bytes))?;
      let claim_vals =
        backend.aggr.backend().claim(backend.aggr_entry, &args, &[])?;
      (outer, claim_vals, backend.aggr.vk_digest_64())
    },
    ChildKind::Ixvm => {
      let outer = backend.outer_claim(ChildKind::Ixvm, &root_claim_bytes);
      let args = backend
        .ixvm
        .program()
        .checked()
        .field()
        .decode(&outer[2..])?;
      let claim_vals =
        backend.ixvm.backend().claim(backend.ixvm_entry, &args, &[])?;
      (outer, claim_vals, backend.ixvm.vk_digest_64())
    },
  };
  let claims_bytes = backend.claims_bytes(&outer);
  let header = stark_shrinker::v7::V7EnvelopeHeader {
    zk: false,
    ext_degree: u8::try_from(stark_key::security::EXTENSION_DEGREE_V7).unwrap(),
    params: backend.config.params,
    fixed_outer_shape: true,
    salt_bytes: 0,
    shrinker_vk_digest_64: root_vk_digest,
    claim_digest_64: stark_shrinker::v7::hash_publics_v7(&claim_vals),
  };
  let root_v7_envelope =
    stark_shrinker::v7::check_cdhz25_params(&backend.config.params)
      .ok()
      .and_then(|()| stark_shrinker::v7::encode_v7_envelope(&header, &batch).ok());
  drop(batch);

  let mut stats = backend.run_stats();
  let (root_v7_zk_envelope, terminal_whir_proof) =
    if backend.config.mode == ProtocolMode::V7Zk
      || backend.config.terminal_whir.is_some()
    {
      let lanes = backend.lanes(1)?;
      let t_wrap = Instant::now();
      let res = backend.wrap_root_terminal(
        &lanes[0],
        &root_claim_bytes,
        &decoded,
        &claims_bytes,
      )?;
      let wrap_ms = t_wrap.elapsed().as_secs_f64() * 1000.0;
      if res.0.is_some() {
        stats.wrap_zk_ms = wrap_ms;
      }
      if let Some(ref w) = res.1 {
        stats.wrap_whir_ms = w.stats.prove_ms;
      }
      res
    } else {
      (None, None)
    };
  let aggr_zk_vk = match backend.aggr_zk() {
    Some(zk) => Some(zk.vk_bytes()?),
    None => None,
  };
  let effective_shard_max_cells = backend.effective_shard_max_cells()?;
  let resolved_quad = aggregate_controller::plan::resolve_quad_joins(
    controller.fold.quad_joins,
    backend.supports_quad_joins(),
  )?;
  let joins = backend.join_telemetry();
  let quad_join_count = joins.iter().filter(|j| j.arity == 4).count();
  let binary_join_count = joins.iter().filter(|j| j.arity == 2).count();

  Ok(V7RootBundle {
    root_address,
    root_claim_bytes,
    root_outer_claims_bytes: claims_bytes,
    ixvm_vk: backend.ixvm_vk().to_vec(),
    aggr_vk: backend.aggr_vk().to_vec(),
    aggr_zk_vk,
    root_v7_proof_bytes: decoded.raw_bytes()?.to_vec(),
    root_v7_envelope,
    root_v7_zk_envelope,
    terminal_whir_proof,
    claim_trace_shards: backend.claim_trace_shards.load(Ordering::Relaxed),
    fixed_ixvm_vk: backend.ixvm_vk_mode() == IxvmVkMode::FixedInCircuit,
    quad_joins_mode: resolved_quad.as_str(),
    quad_join_count,
    binary_join_count,
    effective_shard_max_cells,
    stats,
    joins,
  })
}

/// Run `ix aggregate` under Protocol `v7` / `v7-zk` + optional `< 500 KiB`
/// `CertiWHIR` terminal root wrap.
pub fn aggregate_v7(
  config: &AggregateConfig,
  v7_config: FormalV7Config,
  env: &ixon::Env,
  ixvm_prog: &Program,
  aggr_prog: &Program,
  binding_proof_bytes: Option<Vec<u8>>,
) -> Result<
  Option<(aggregate_controller::aggregate::Output, Option<WhirHop4Proof>)>,
  String,
> {
  let backend = FormalV7::new(
    ixvm_prog,
    aggr_prog,
    config.lanes,
    config.device,
    v7_config,
  )?;
  let controller = aggregate_controller::aggregate::Config {
    lanes: config.lanes,
    exec_ahead: config.exec_ahead,
    structural_above: config.structural_above,
    quad_joins: effective_quad_joins(config.quad_joins)?,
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
    store_dir: config.store_dir.clone(),
    cache_dir: None,
  };
  let Some(output) = aggregate_controller::aggregate::run(
    &controller,
    &backend,
    env,
    &config.manifest,
    &config.proofs.iter().map(Address::hex).collect::<Vec<_>>().join("\n"),
  )?
  else {
    return Ok(None);
  };
  let whir = if backend.config.terminal_whir.is_some() {
    let wrapper_raw = match &output.wrapper {
      Some(bytes) => bytes.clone(),
      None => {
        let store_dir = aggregate_controller::store::resolve_store_dir(
          config.store_dir.as_deref(),
        )?;
        aggregate_controller::store::read_store(&store_dir, &output.address)?
      },
    };
    let wrapper = aggregate_controller::store::decode_wrapper(&wrapper_raw)?;
    let decoded = backend.decode_proof(&wrapper.proof)?;
    let mut root_claim_bytes = Vec::new();
    wrapper.claim.put(&mut root_claim_bytes);
    let outer = backend.outer_claim(ChildKind::Aggr, &root_claim_bytes);
    let claims_bytes = backend.claims_bytes(&outer);
    let lanes = backend.lanes(1)?;
    let (_, whir_proof) = backend.wrap_root_terminal(
      &lanes[0],
      &root_claim_bytes,
      &decoded,
      &claims_bytes,
    )?;
    whir_proof
  } else {
    None
  };
  Ok(Some((output, whir)))
}

/// Prove selected leaf claims under Protocol `v7` (`F9 00`) into `store_dir`,
/// returning the list of persisted store addresses (for subsequent `subtree`
/// folding via [`aggregate_v7_bundle`]).
pub fn prove_claims_v7(
  config: &LaneConfig,
  v7_config: FormalV7Config,
  env: &ixon::Env,
  ixvm_prog: &Program,
  aggr_prog: &Program,
) -> Result<(Vec<Address>, FormalV7RunStats), String> {
  let backend = FormalV7::new(
    ixvm_prog,
    aggr_prog,
    config.lanes,
    config.device,
    v7_config,
  )?
  .with_max_ram_bytes(config.max_ram_bytes);
  let mut controller = lanes::Config::new(
    config.lanes,
    config.max_ram_bytes,
    config.exec_jobs,
    config.structural_above,
  );
  controller.fold.quad_joins = effective_quad_joins(config.quad_joins)?;
  controller.use_cache = config.use_cache;
  controller.use_index = config.use_index;
  controller.fresh = config.fresh;
  controller.out_manifest = config.out_manifest.clone();
  controller.claims_only = true;
  controller.select = config.select.clone();
  controller.assume_binding = config.assume_binding;
  controller.binding_proof = config.binding_proof.clone();
  controller.store_dir = config.store_dir.clone();
  let text = lanes::run(&controller, &backend, env, &config.manifest)?;
  let addrs = text
    .lines()
    .map(str::trim)
    .filter(|line| !line.is_empty())
    .map(|line| {
      let addr_hex = line
        .split_once(' ')
        .map_or(line, |(_, a)| a.trim());
      store_address(addr_hex)
    })
    .collect::<Result<Vec<_>, _>>()?;
  Ok((addrs, backend.run_stats()))
}

/// Run `ix prove --lanes` under Pure Protocol `v7` / `v7-zk` and return a
/// [`LaneResult`] matching the Lean FFI (`rs_formal_prove_lanes`).
pub fn prove_lanes_v7_lane_result(
  config: &LaneConfig,
  v7_config: FormalV7Config,
  env: &ixon::Env,
  ixvm_prog: &Program,
  aggr_prog: &Program,
) -> Result<LaneResult, String> {
  if !config.claims_only {
    let bundle =
      prove_lanes_v7(config, v7_config, env, ixvm_prog, aggr_prog)?;
    return Ok(LaneResult::Root(
      bundle.root_address,
      bundle.claim_trace_shards,
    ));
  }
  let backend = FormalV7::new(
    ixvm_prog,
    aggr_prog,
    config.lanes,
    config.device,
    v7_config,
  )?
  .with_max_ram_bytes(config.max_ram_bytes);
  let mut controller = lanes::Config::new(
    config.lanes,
    config.max_ram_bytes,
    config.exec_jobs,
    config.structural_above,
  );
  controller.fold.quad_joins = effective_quad_joins(config.quad_joins)?;
  controller.use_cache = config.use_cache;
  controller.use_index = config.use_index;
  controller.fresh = config.fresh;
  controller.out_manifest = config.out_manifest.clone();
  controller.claims_only = true;
  controller.select = config.select.clone();
  controller.assume_binding = config.assume_binding;
  controller.binding_proof = config.binding_proof.clone();
  controller.store_dir = config.store_dir.clone();
  let text = lanes::run(&controller, &backend, env, &config.manifest)?;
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

/// Run `ix aggregate --ixc` under Pure Protocol `v7` / `v7-zk` (`FormalV7`).
pub fn aggregate_catalog_v7(
  config: &CatalogConfig,
  v7_config: FormalV7Config,
  ixvm_prog: &Program,
  aggr_prog: &Program,
) -> Result<Address, String> {
  let backend = FormalV7::new(ixvm_prog, aggr_prog, 1, config.device, v7_config)?;
  let controller = catalog::Config {
    use_cache: config.use_cache,
    write_outputs: config.write_outputs,
    store_dir: config.store_dir.clone(),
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

/// Run `ix aggregate` (full root or `config.subtree`) under Protocol `v7` /
/// `v7-zk` and return a full [`V7RootBundle`] with `F9 00` / `F9 02` wire
/// envelopes, dense VKs, outer claims, and run stats.
pub fn aggregate_v7_bundle(
  config: &AggregateConfig,
  v7_config: FormalV7Config,
  env: &ixon::Env,
  ixvm_prog: &Program,
  aggr_prog: &Program,
  binding_proof_bytes: Option<Vec<u8>>,
) -> Result<Option<V7RootBundle>, String> {
  let backend = FormalV7::new(
    ixvm_prog,
    aggr_prog,
    config.lanes,
    config.device,
    v7_config,
  )?;
  let controller = aggregate_controller::aggregate::Config {
    lanes: config.lanes,
    exec_ahead: config.exec_ahead,
    structural_above: config.structural_above,
    quad_joins: effective_quad_joins(config.quad_joins)?,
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
    store_dir: config.store_dir.clone(),
    cache_dir: None,
  };
  let Some(output) = aggregate_controller::aggregate::run(
    &controller,
    &backend,
    env,
    &config.manifest,
    &config.proofs.iter().map(Address::hex).collect::<Vec<_>>().join("\n"),
  )?
  else {
    return Ok(None);
  };
  let wrapper_raw = match output.wrapper {
    Some(bytes) => bytes,
    None => {
      let store_dir = aggregate_controller::store::resolve_store_dir(
        config.store_dir.as_deref(),
      )?;
      aggregate_controller::store::read_store(&store_dir, &output.address)?
    },
  };
  let wrapper = aggregate_controller::store::decode_wrapper(&wrapper_raw)?;
  drop(wrapper_raw);
  let (decoded, batch) = V7FormalProof::decode_with_batch(&wrapper.proof)?;
  let mut root_claim_bytes = Vec::new();
  wrapper.claim.put(&mut root_claim_bytes);
  drop(wrapper);
  let outer = backend.outer_claim(ChildKind::Aggr, &root_claim_bytes);
  let args = backend
    .aggr
    .program()
    .checked()
    .field()
    .decode(&backend.public_input(&root_claim_bytes))?;
  let claim_vals =
    backend.aggr.backend().claim(backend.aggr_entry, &args, &[])?;
  let claims_bytes = backend.claims_bytes(&outer);
  let header = stark_shrinker::v7::V7EnvelopeHeader {
    zk: false,
    ext_degree: u8::try_from(stark_key::security::EXTENSION_DEGREE_V7).unwrap(),
    params: backend.config.params,
    fixed_outer_shape: true,
    salt_bytes: 0,
    shrinker_vk_digest_64: backend.aggr.vk_digest_64(),
    claim_digest_64: stark_shrinker::v7::hash_publics_v7(&claim_vals),
  };
  let root_v7_envelope =
    stark_shrinker::v7::check_cdhz25_params(&backend.config.params)
      .ok()
      .and_then(|()| stark_shrinker::v7::encode_v7_envelope(&header, &batch).ok());
  drop(batch);
  let mut stats = backend.run_stats();
  let (root_v7_zk_envelope, terminal_whir_proof) =
    if backend.config.mode == ProtocolMode::V7Zk
      || backend.config.terminal_whir.is_some()
    {
      let lanes = backend.lanes(1)?;
      let t_wrap = Instant::now();
      let res = backend.wrap_root_terminal(
        &lanes[0],
        &root_claim_bytes,
        &decoded,
        &claims_bytes,
      )?;
      let wrap_ms = t_wrap.elapsed().as_secs_f64() * 1000.0;
      if res.0.is_some() {
        stats.wrap_zk_ms = wrap_ms;
      }
      if let Some(ref w) = res.1 {
        stats.wrap_whir_ms = w.stats.prove_ms;
      }
      res
    } else {
      (None, None)
    };
  let aggr_zk_vk = match backend.aggr_zk() {
    Some(zk) => Some(zk.vk_bytes()?),
    None => None,
  };
  let effective_shard_max_cells = backend.effective_shard_max_cells()?;
  let resolved_quad = aggregate_controller::plan::resolve_quad_joins(
    controller.quad_joins,
    backend.supports_quad_joins(),
  )?;
  let joins = backend.join_telemetry();
  let quad_join_count = joins.iter().filter(|j| j.arity == 4).count();
  let binary_join_count = joins.iter().filter(|j| j.arity == 2).count();
  Ok(Some(V7RootBundle {
    root_address: output.address,
    root_claim_bytes,
    root_outer_claims_bytes: claims_bytes,
    ixvm_vk: backend.ixvm_vk().to_vec(),
    aggr_vk: backend.aggr_vk().to_vec(),
    aggr_zk_vk,
    root_v7_proof_bytes: decoded.raw_bytes()?.to_vec(),
    root_v7_envelope,
    root_v7_zk_envelope,
    terminal_whir_proof,
    claim_trace_shards: backend.claim_trace_shards.load(Ordering::Relaxed),
    fixed_ixvm_vk: backend.ixvm_vk_mode() == IxvmVkMode::FixedInCircuit,
    quad_joins_mode: resolved_quad.as_str(),
    quad_join_count,
    binary_join_count,
    effective_shard_max_cells,
    stats,
    joins,
  }))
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
    assert_eq!(v7_magic(ChildKind::Ixvm), IXVM_V7_MAGIC);
    assert_eq!(v7_magic(ChildKind::Aggr), AGGR_V7_MAGIC);
    assert_eq!(ProverChildKind::from(ChildKind::Ixvm).magic(), IXVM_V7_MAGIC);
    assert_eq!(ProverChildKind::from(ChildKind::Aggr).magic(), AGGR_V7_MAGIC);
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
    let gpu_use = Arc::new(Mutex::new(()));

    // Lazy prover builds nothing until warmed or requested.
    let lazy = Arc::new(DeferredProver::lazy(
      0,
      ChildKind::Aggr,
      system.clone(),
      None,
      Arc::clone(&gpu_use),
    ));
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
      Arc::clone(&gpu_use),
    )
    .unwrap();
    assert_eq!(
      eager.get().unwrap().verifying_key_bytes().unwrap().as_slice(),
      system.key()
    );

    // Dropping an un-awaited background prover joins cleanly.
    let dropped = DeferredProver::spawn_background(
      1,
      ChildKind::Ixvm,
      system,
      None,
      gpu_use,
    )
    .unwrap();
    drop(dropped);
  }

  #[test]
  fn aggr_prover_warms_in_background_after_ixvm_ready() {
    let params = ProtocolParameters::default();
    let system = load_system(GROUPING_FIXTURE, params);
    let gpu_use = Arc::new(Mutex::new(()));
    let provers = [
      DeferredProver::spawn_background(
        0,
        ChildKind::Ixvm,
        system.clone(),
        None,
        Arc::clone(&gpu_use),
      )
      .unwrap(),
      DeferredProver::lazy(
        0,
        ChildKind::Aggr,
        system.clone(),
        None,
        Arc::clone(&gpu_use),
      ),
    ];
    let lane = Lane {
      provers,
      dynamic_provers: DynamicProverCache::new(None, 1).unwrap(),
      pool: rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap(),
      feed: ShardFeed::new(1).unwrap(),
      device: None,
      gpu_use,
      last_prover: Mutex::new(None),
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

    // Prover-switch tracking records transitions cleanly.
    lane.prepare_for_prover(ChildKind::Ixvm);
    assert_eq!(*lane.last_prover.lock().unwrap(), Some(ChildKind::Ixvm));
    lane.prepare_for_prover(ChildKind::Aggr);
    assert_eq!(*lane.last_prover.lock().unwrap(), Some(ChildKind::Aggr));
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
      vk_digest: *Address::hash(grouping.key()).as_bytes(),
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
      tlimb_count: 19 + 7 * sys.circuits.len(),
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
      None,
    )
    .unwrap();
    // Valid proof passes offloaded CPU batch verification before and after
    // `FormalProof` serialization round-trip.
    let formal = FormalProof::new(ChildKind::Ixvm, &proof).unwrap();
    let decoded = BatchProof::from_bytes(formal.raw_bytes().unwrap()).unwrap();
    grouping
      .verifier()
      .verify_batch("Grouped::run", &public_args, &output, &decoded)
      .unwrap();

    // Tampering serialized proof bytes must fail closed.
    let mut tampered_raw = formal.raw_bytes().unwrap().to_vec();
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

  #[test]
  fn formal_execute_claim_supports_compiled_ixvm_params_channels_and_dual_entries()
   {
    use aiur::{
      bytecode::{
        Entry, Function, Instruction, Program as RawProgram, Type, VERSION,
      },
      trace::{
        Chip, ChipDepth, ColumnWrite, FunctionPlan, Polynomial, TraceArtifact,
      },
      value::IoType,
    };
    use ixon::{
      Env,
      constant::{Axiom, Constant, ConstantInfo},
      env::RoleBinding,
      expr::Expr,
      role_table::{Role, RoleTable},
      witness::{self, WitnessRequest},
    };
    use multi_stark::p3_field::PrimeField64;

    // Build a minimal 1-constant bound environment with a valid 1-role binding.
    let mut env = Env::new();
    let const_addr = Address::hash(b"compiled-aggr-leaf-const");
    let constant = Constant::with_tables(
      ConstantInfo::Axio(Axiom {
        is_unsafe: false,
        lvls: 0,
        typ: Arc::new(Expr::Sort(0)),
      }),
      Vec::new(),
      Vec::new(),
      Vec::new(),
    );
    env.store_const(const_addr.clone(), constant);
    let role_bytes = RoleTable {
      version: 2,
      bound: vec![(Role::ALL[0], const_addr.clone())],
      evidence: vec![],
    }
    .to_bytes()
    .unwrap();
    let binding_addr = Address::hash(&role_bytes);
    env.role_binding =
      Some(RoleBinding { address: binding_addr, bytes: role_bytes.into() });

    let inert = ixon::shard_claim::inert_users(&env);
    let owned = vec![const_addr.clone()];
    let claim_witness = witness::witness(
      &env,
      WitnessRequest::ShardCheckEnv {
        owned: &owned,
        inert: &inert,
        assume_binding: false,
      },
    )
    .unwrap();
    let expected_claim = claim_witness.claim.clone();
    let claim_len =
      u64::try_from(claim_witness.streams[0].payload.len()).unwrap();

    // Minimal valid activated TraceArtifact with 1 chip over `n` field inputs, 0 outputs.
    let make_trace =
      |fn_name: &str, arity: usize, extra_fn: Option<&str>| -> TraceArtifact {
        let active_constraint = |col: usize| {
          Polynomial::Mul(Box::new([
            Polynomial::Var(col),
            Polynomial::Sub(Box::new([
              Polynomial::Const(1),
              Polynomial::Var(col),
            ])),
          ]))
        };
        let writes: Vec<ColumnWrite> = (0..arity)
          .map(|i| ColumnWrite {
            column: i,
            source: i,
            guard: Polynomial::Const(1),
          })
          .collect();
        let mut functions = vec![FunctionPlan {
          name: fn_name.into(),
          chip: fn_name.into(),
          witnesses: arity,
          inputs: (0..arity).collect(),
          output: vec![],
          steps: vec![],
          writes,
        }];
        let mut chips = vec![Chip {
          name: fn_name.into(),
          width: arity + 1,
          activation: arity,
          inputs: (0..arity).collect(),
          output: vec![],
          constraints: vec![active_constraint(arity)],
          sends: vec![],
          memory: vec![],
          depth: ChipDepth::default(),
        }];
        if let Some(extra) = extra_fn {
          functions.push(FunctionPlan {
            name: extra.into(),
            chip: extra.into(),
            witnesses: 0,
            inputs: vec![],
            output: vec![],
            steps: vec![],
            writes: vec![],
          });
          chips.push(Chip {
            name: extra.into(),
            width: 1,
            activation: 0,
            inputs: vec![],
            output: vec![],
            constraints: vec![active_constraint(0)],
            sends: vec![],
            memory: vec![],
            depth: ChipDepth::default(),
          });
        }
        TraceArtifact {
          version: 3,
          modulus: multi_stark::types::Val::ORDER_U64,
          limbs: vec![],
          functions,
          chips,
          groups: vec![],
          vectorized: vec![],
        }
      };

    // Synthetic compiled-IxVM program exercising all 5 `ixvm.params.*` channels
    // (`claim_len`, `count`, `key`, `span`, `tagkey`) plus `ixvm.io.read` on a
    // `ShardCheckEnv` leaf witness.
    let make_compiled_ixvm = |entry_name: &str| -> System {
      let pair = Type::Tuple { items: vec![Type::Field; 2] };
      let words8 = Type::Tuple { items: vec![Type::Field; 8] };
      let addr64 = Type::Tuple { items: vec![Type::Field; 64] };
      let mut code = Vec::new();
      let mut next = 16usize;
      fn push_lit(
        code: &mut Vec<Instruction>,
        next: &mut usize,
        v: u64,
      ) -> usize {
        let r = *next;
        *next += 1;
        code.push(Instruction::Literal { dest: r, value: v });
        r
      }
      let zero = push_lit(&mut code, &mut next, 0);
      let ch2 = push_lit(&mut code, &mut next, 2);
      let ch3 = push_lit(&mut code, &mut next, 3);
      let cl = next;
      next += 1;
      code.push(Instruction::Hint {
        channel: ixvm::PARAMS_CLAIM_LEN_CHANNEL.into(),
        key_type: Type::Field,
        r#type: Type::Field,
        key: vec![zero],
        dest: vec![cl],
      });
      let exp_cl = push_lit(&mut code, &mut next, claim_len);
      code.push(Instruction::AssertEq {
        left: vec![cl],
        right: vec![exp_cl],
        message: Some("claim_len".into()),
        runtime_check: true,
      });
      let cnt2 = next;
      next += 1;
      code.push(Instruction::Hint {
        channel: ixvm::PARAMS_COUNT_CHANNEL.into(),
        key_type: Type::Field,
        r#type: Type::Field,
        key: vec![ch2],
        dest: vec![cnt2],
      });
      let exp_one = push_lit(&mut code, &mut next, 1);
      code.push(Instruction::AssertEq {
        left: vec![cnt2],
        right: vec![exp_one],
        message: Some("ch2 count".into()),
        runtime_check: true,
      });
      let key_regs: Vec<usize> = (next..next + 8).collect();
      next += 8;
      code.push(Instruction::Hint {
        channel: ixvm::PARAMS_KEY_CHANNEL.into(),
        key_type: pair.clone(),
        r#type: words8,
        key: vec![ch2, zero],
        dest: key_regs,
      });
      let span_regs: Vec<usize> = (next..next + 2).collect();
      next += 2;
      code.push(Instruction::Hint {
        channel: ixvm::PARAMS_SPAN_CHANNEL.into(),
        key_type: pair.clone(),
        r#type: pair.clone(),
        key: vec![ch2, zero],
        dest: span_regs.clone(),
      });
      let first_byte = next;
      next += 1;
      code.push(Instruction::Hint {
        channel: "ixvm.io.read".into(),
        key_type: pair.clone(),
        r#type: Type::Field,
        key: vec![ch2, span_regs[0]],
        dest: vec![first_byte],
      });
      // Query `ixvm.params.count(3)` (0 tags here) and keep a dead-branch
      // reference to `ixvm.params.tagkey` so all 5 `ixvm.params.*` channels
      // are registered and checked.
      let cnt3 = next;
      next += 1;
      code.push(Instruction::Hint {
        channel: ixvm::PARAMS_COUNT_CHANNEL.into(),
        key_type: Type::Field,
        r#type: Type::Field,
        key: vec![ch3],
        dest: vec![cnt3],
      });
      code.push(Instruction::AssertEq {
        left: vec![cnt3],
        right: vec![zero],
        message: Some("ch3 count".into()),
        runtime_check: true,
      });
      code.push(Instruction::Ret { value: vec![] });

      // Unused helper referencing `ixvm.params.tagkey` so `has_all_params_channels` holds.
      let mut helper_code = Vec::new();
      let hz = 0usize;
      helper_code.push(Instruction::Literal { dest: hz, value: 0 });
      helper_code.push(Instruction::Hint {
        channel: ixvm::PARAMS_TAGKEY_CHANNEL.into(),
        key_type: pair,
        r#type: addr64,
        key: vec![hz, hz],
        dest: (1..65).collect(),
      });
      helper_code.push(Instruction::Ret { value: vec![] });

      let raw = RawProgram {
        version: VERSION,
        modulus: multi_stark::types::Val::ORDER_U64,
        functions: vec![
          Function {
            name: entry_name.into(),
            params: vec![Type::Field; 16],
            result: Type::Tuple { items: vec![] },
            registers: next,
            code,
          },
          Function {
            name: "tagkey_ref".into(),
            params: vec![],
            result: Type::Tuple { items: vec![] },
            registers: 65,
            code: helper_code,
          },
        ],
        enums: vec![],
        tables: vec![],
        maps: vec![],
        entries: vec![Entry {
          name: entry_name.into(),
          function: 0,
          inputs: vec![IoType::Field; 16],
          output: Some(IoType::Tuple { items: vec![] }),
        }],
      };
      assert!(ixvm::has_all_params_channels(&raw));
      let prog = Program::new(
        raw,
        make_trace(entry_name, 16, Some("tagkey_ref")),
        Digest(*blake3::hash(entry_name.as_bytes()).as_bytes()),
      )
      .unwrap();
      System::prepare(&prog, ProtocolParameters::default()).unwrap()
    };

    let aggr_raw = RawProgram {
      version: VERSION,
      modulus: multi_stark::types::Val::ORDER_U64,
      functions: vec![Function {
        name: AGGR_ENTRY.into(),
        params: vec![Type::Field; 16],
        result: Type::Tuple { items: vec![] },
        registers: 16,
        code: vec![Instruction::Ret { value: vec![] }],
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: AGGR_ENTRY.into(),
        function: 0,
        inputs: vec![IoType::Field; 16],
        output: Some(IoType::Tuple { items: vec![] }),
      }],
    };
    let aggr_prog = Program::new(
      aggr_raw,
      make_trace(AGGR_ENTRY, 16, None),
      Digest(*blake3::hash(b"synthetic-aggr").as_bytes()),
    )
    .unwrap();
    let aggr_sys =
      System::prepare(&aggr_prog, ProtocolParameters::default()).unwrap();

    // Test both canonical `IxVM::verify_claim` and unaliased `Prog::verify_claim`.
    for entry_name in [ixvm::IXVM_ENTRY, ixvm::PARAMS_ENTRY] {
      let ixvm_sys = make_compiled_ixvm(entry_name);
      let id = crate::tools::identity(&ixvm_sys, Kind::Ixvm).unwrap();
      assert_eq!(id.function_index, 0);
      assert_eq!(id.call_channel, FORMAL_CALL_CHANNEL);

      let formal = Formal::new(
        &ixvm_sys,
        &aggr_sys,
        1,
        None,
        Options { max_ram_bytes: Some(2 << 30), ..Options::default() },
      )
      .unwrap();
      assert_eq!(formal.ixvm_entry, entry_name);
      // Compiled `ixvm.params.*` programs (even when aliased to canonical
      // `IxVM::verify_claim`) must use the full IxVM-C record storage factor.
      assert!(!formal.is_ixvm_a);
      assert!(
        (formal.record_storage_factor() - ixon::shard::RECORD_STORAGE_FACTOR)
          .abs()
          < f64::EPSILON
      );
      // Any trace-shard count passes unless one trace shard is required.
      assert!(formal.check_ixvm_trace_shards("the claim", 3).is_ok());
      let single = Formal::new(
        &ixvm_sys,
        &aggr_sys,
        1,
        None,
        Options { max_ram_bytes: Some(2 << 30), ..Options::default() },
      )
      .unwrap()
      .with_single_trace_shard_ixvm(true);
      assert!(single.check_ixvm_trace_shards("the claim", 1).is_ok());
      let error = single.check_ixvm_trace_shards("the claim", 2).unwrap_err();
      assert!(error.contains("2 trace shards"), "{error}");
      drop(single);

      let lanes = formal.lanes(1).unwrap();
      let record_pool = record_pool::RecordPool::new(usize::MAX / 2, 16 << 20);
      let reservation = record_pool.try_admit().unwrap().unwrap();
      let claim_rec = formal
        .execute_claim(
          &lanes[0],
          &env,
          &inert,
          &owned,
          &expected_claim,
          None,
          &reservation,
        )
        .unwrap();
      drop(reservation);

      let proven = formal.prove_claim(&lanes[0], claim_rec).unwrap();
      let outer = formal.outer_claim(ChildKind::Ixvm, &proven.claim_bytes);
      formal.verify(ChildKind::Ixvm, &outer, &proven.proof).unwrap();

      let decoded_batch =
        BatchProof::from_bytes(proven.proof.raw_bytes().unwrap()).unwrap();
      let weighted_rows = ixvm::pin::batch_proof_trace_rows_weighted(
        &formal.ixvm_weights,
        &decoded_batch,
      )
      .unwrap();
      assert_eq!(weighted_rows, 1);
      let cap_ok = Formal::new(
        &ixvm_sys,
        &aggr_sys,
        1,
        None,
        Options { max_ram_bytes: Some(2 << 30), ..Options::default() },
      )
      .unwrap()
      .with_ixvm_row_cap(Some(u64::try_from(weighted_rows).unwrap()))
      .unwrap();
      cap_ok.verify(ChildKind::Ixvm, &outer, &proven.proof).unwrap();

      // Retired Protocol v6 `Formal::encode_proof` MUST fail closed and never
      // tag legacy `v6` proofs with Pure `v7` magic prefixes.
      let enc_err = formal
        .encode_proof(&proven.proof)
        .expect_err("retired v6 Formal::encode_proof must fail closed");
      assert!(enc_err.contains("retired"), "{enc_err}");
      let args = &outer[2..];
      crate::tools::verify(
        &ixvm_sys,
        ixvm::IXVM_ENTRY,
        args,
        proven.proof.raw_bytes().unwrap(),
      )
      .unwrap();
    }
  }

  #[test]
  fn formal_leaf_verify_enforces_weighted_row_cap_on_vectorized_circuits() {
    use aiur::{
      bytecode::{
        Entry, Function, Instruction, Program as RawProgram, Type, VERSION,
      },
      trace::{
        Action, Chip, ChipDepth, ColumnWrite, FunctionPlan, Polynomial,
        PopulationStep, Send, TraceArtifact, VectorizedChip,
      },
      value::IoType,
    };

    let mut ixvm_code = Vec::new();
    let mut reg = 16usize;
    for _ in 0..4 {
      ixvm_code.push(Instruction::Call {
        function: 1,
        args: vec![0],
        dest: vec![reg],
      });
      reg += 1;
    }
    ixvm_code.push(Instruction::Ret { value: vec![] });
    let ixvm_raw = RawProgram {
      version: VERSION,
      modulus: multi_stark::types::Val::ORDER_U64,
      functions: vec![
        Function {
          name: ixvm::IXVM_ENTRY.into(),
          params: vec![Type::Field; 16],
          result: Type::Tuple { items: vec![] },
          registers: reg,
          code: ixvm_code,
        },
        Function {
          name: "worker".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 1,
          code: vec![Instruction::Ret { value: vec![0] }],
        },
      ],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: ixvm::IXVM_ENTRY.into(),
        function: 0,
        inputs: vec![IoType::Field; 16],
        output: Some(IoType::Tuple { items: vec![] }),
      }],
    };
    let ixvm_trace = TraceArtifact {
      version: 4,
      modulus: multi_stark::types::Val::ORDER_U64,
      limbs: vec![],
      chips: vec![
        Chip {
          name: ixvm::IXVM_ENTRY.into(),
          width: 21,
          activation: 20,
          inputs: (0..16).collect(),
          output: vec![],
          constraints: vec![Polynomial::Mul(Box::new([
            Polynomial::Var(20),
            Polynomial::Sub(Box::new([
              Polynomial::Var(20),
              Polynomial::Const(1),
            ])),
          ]))],
          sends: (0..4)
            .map(|i| Send {
              channel: "worker".into(),
              args: vec![Polynomial::Var(0)],
              result: vec![16 + i],
              enable: Polynomial::Var(20),
            })
            .collect(),
          memory: vec![],
          depth: ChipDepth::default(),
        },
        Chip {
          name: "worker".into(),
          width: 3,
          activation: 2,
          inputs: vec![0],
          output: vec![Polynomial::Var(1)],
          constraints: vec![],
          sends: vec![],
          memory: vec![],
          depth: ChipDepth::default(),
        },
      ],
      functions: vec![
        FunctionPlan {
          name: ixvm::IXVM_ENTRY.into(),
          chip: ixvm::IXVM_ENTRY.into(),
          witnesses: 20,
          inputs: (0..16).collect(),
          output: vec![],
          steps: (0..4)
            .map(|i| PopulationStep {
              guard: Polynomial::Const(1),
              action: Action::Call {
                name: "worker".into(),
                args: vec![Polynomial::Var(0)],
                dest: vec![16 + i],
              },
            })
            .collect(),
          writes: (0..20)
            .map(|col| ColumnWrite {
              column: col,
              source: col,
              guard: Polynomial::Const(1),
            })
            .collect(),
        },
        FunctionPlan {
          name: "worker".into(),
          chip: "worker".into(),
          witnesses: 1,
          inputs: vec![0],
          output: vec![0],
          steps: vec![],
          writes: vec![
            ColumnWrite { column: 0, source: 0, guard: Polynomial::Const(1) },
            ColumnWrite { column: 1, source: 0, guard: Polynomial::Const(1) },
          ],
        },
      ],
      groups: vec![],
      vectorized: vec![VectorizedChip { chip: "worker".into(), lanes: 4 }],
    };
    let ixvm_prog = Program::new(
      ixvm_raw,
      ixvm_trace,
      Digest(*blake3::hash(b"synthetic-vec-ixvm").as_bytes()),
    )
    .unwrap()
    .with_row_cap(Some(4))
    .unwrap();
    let ixvm_sys =
      System::prepare(&ixvm_prog, ProtocolParameters::default()).unwrap();

    let aggr_raw = RawProgram {
      version: VERSION,
      modulus: multi_stark::types::Val::ORDER_U64,
      functions: vec![Function {
        name: AGGR_ENTRY.into(),
        params: vec![Type::Field; 16],
        result: Type::Tuple { items: vec![] },
        registers: 16,
        code: vec![Instruction::Ret { value: vec![] }],
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: AGGR_ENTRY.into(),
        function: 0,
        inputs: vec![IoType::Field; 16],
        output: Some(IoType::Tuple { items: vec![] }),
      }],
    };
    let aggr_trace = TraceArtifact {
      version: 3,
      modulus: multi_stark::types::Val::ORDER_U64,
      limbs: vec![],
      chips: vec![Chip {
        name: AGGR_ENTRY.into(),
        width: 17,
        activation: 16,
        inputs: (0..16).collect(),
        output: vec![],
        constraints: vec![],
        sends: vec![],
        memory: vec![],
        depth: ChipDepth::default(),
      }],
      functions: vec![FunctionPlan {
        name: AGGR_ENTRY.into(),
        chip: AGGR_ENTRY.into(),
        witnesses: 16,
        inputs: (0..16).collect(),
        output: vec![],
        steps: vec![],
        writes: (0..16)
          .map(|col| ColumnWrite {
            column: col,
            source: col,
            guard: Polynomial::Const(1),
          })
          .collect(),
      }],
      groups: vec![],
      vectorized: vec![],
    };
    let aggr_prog = Program::new(
      aggr_raw,
      aggr_trace,
      Digest(*blake3::hash(b"synthetic-vec-aggr").as_bytes()),
    )
    .unwrap();
    let aggr_sys =
      System::prepare(&aggr_prog, ProtocolParameters::default()).unwrap();

    let formal = Formal::new(
      &ixvm_sys,
      &aggr_sys,
      1,
      None,
      Options { max_ram_bytes: Some(2 << 30), ..Options::default() },
    )
    .unwrap();
    assert_eq!(formal.ixvm_weights, vec![1, 4]);
    assert_eq!(formal.ixvm_row_cap, Some(4));
    // Non-params `IxVM::verify_claim` programs use the IxVM-A storage factor.
    assert!(formal.is_ixvm_a);
    assert!(
      (formal.record_storage_factor()
        - ixon::shard::IXVM_A_RECORD_STORAGE_FACTOR)
        .abs()
        < f64::EPSILON
    );

    let claim_bytes = vec![0u8; 32];
    let outer = formal.outer_claim(ChildKind::Ixvm, &claim_bytes);
    let args: Vec<Element> =
      outer[2..].iter().copied().map(Element::new).collect();
    let record =
      ixvm_prog.checked().execute(ixvm::IXVM_ENTRY, args.clone()).unwrap();
    let lanes = formal.lanes(1).unwrap();
    let prover = lanes[0].prover(ChildKind::Ixvm).unwrap();
    let prepared =
      prover.prepare_host(record, ixvm::IXVM_ENTRY, &args).unwrap();

    // `prove_within_mode` sees unweighted = 2 <= 4, weighted = 5 > 4 -> MUST fail closed!
    let prove_err = formal
      .prove_within_mode(
        &lanes[0],
        ChildKind::Ixvm,
        &prepared,
        false,
        formal.workspace,
        false,
      )
      .err()
      .expect("prove_within_mode must refuse weighted row count > row_cap");
    assert!(prove_err.contains("S8-04 row_cap refused"), "{prove_err}");

    // With higher cap=5, proving succeeds, while `Formal::verify` under cap=4 refuses!
    let cap_5 = Formal::new(
      &ixvm_sys,
      &aggr_sys,
      1,
      None,
      Options { max_ram_bytes: Some(2 << 30), ..Options::default() },
    )
    .unwrap()
    .with_ixvm_row_cap(Some(5))
    .unwrap();
    let proven = cap_5.prove(&lanes[0], ChildKind::Ixvm, &prepared).unwrap();
    cap_5.verify(ChildKind::Ixvm, &outer, &proven).unwrap();
    let verify_err =
      formal.verify(ChildKind::Ixvm, &outer, &proven).unwrap_err();
    assert!(verify_err.contains("S8-04 row_cap refused"), "{verify_err}");

    // `System::verify` & `tools::verify` MUST enforce `program.row_cap()`
    // (unweighted=2 <= 4, weighted=5 > 4 -> rejected under cap=4, accepted under cap=5).
    let ixvm_prog_cap5 = ixvm_prog.with_row_cap(Some(5)).unwrap();
    let ixvm_sys_cap5 =
      System::prepare(&ixvm_prog_cap5, ProtocolParameters::default()).unwrap();
    let raw_args = &outer[2..];
    let proven_raw = proven.raw_bytes().unwrap();
    let sys_err =
      ixvm_sys.verify(ixvm::IXVM_ENTRY, raw_args, proven_raw).unwrap_err();
    assert!(sys_err.contains("S8-04 row_cap refused"), "{sys_err}");
    assert_eq!(
      ixvm_sys_cap5.verify(ixvm::IXVM_ENTRY, raw_args, proven_raw).unwrap(),
      1
    );

    // Unprefixed raw v6 bytes still enforce S8-04 row_cap in `tools::verify`.
    let tools_err = crate::tools::verify(
      &ixvm_sys,
      ixvm::IXVM_ENTRY,
      raw_args,
      proven_raw,
    )
    .unwrap_err();
    assert!(tools_err.contains("S8-04 row_cap refused"), "{tools_err}");
    assert_eq!(
      crate::tools::verify(
        &ixvm_sys_cap5,
        ixvm::IXVM_ENTRY,
        raw_args,
        proven_raw,
      )
      .unwrap(),
      1
    );
    // Pure Protocol v7 magic prefixes MUST NOT be stripped by legacy v6 `tools::verify`
    // (strict v6/v7 prefix disjointness).
    for v7_pfx in [IXVM_V7_MAGIC, AGGR_V7_MAGIC, b"IXV7VM0\0"] {
      let mut v7_tagged = v7_pfx.to_vec();
      v7_tagged.extend_from_slice(proven_raw);
      let v7_err = crate::tools::verify(
        &ixvm_sys_cap5,
        ixvm::IXVM_ENTRY,
        raw_args,
        &v7_tagged,
      )
      .unwrap_err();
      assert!(
        v7_err.contains("Pure Protocol v7") && v7_err.contains("V7System"),
        "expected v7 rejection, got: {v7_err}"
      );
    }
    // Retired Protocol v6 prefixes MUST be rejected fail-closed by `tools::verify`.
    for v6_pfx in [
      b"IXAIUR2\0".as_slice(),
      b"IXAGGR2\0".as_slice(),
      b"IXSTARK6\0".as_slice(),
      &[0xF8, 0x00, 0x00, 0x06],
    ] {
      let mut retired_v6 = v6_pfx.to_vec();
      retired_v6.extend_from_slice(proven_raw);
      let retired_err = crate::tools::verify(
        &ixvm_sys_cap5,
        ixvm::IXVM_ENTRY,
        raw_args,
        &retired_v6,
      )
      .unwrap_err();
      assert!(retired_err.contains("retired"), "{retired_err}");
    }

    // Legacy v6 `Formal::encode_proof`, `Formal::decode_proof`, `aggregate`,
    // `prove_lanes`, and `aggregate_catalog` MUST all fail closed and never
    // emit or accept Pure v7 magic prefixes over legacy v6 proofs.
    let enc_err = formal
      .encode_proof(&proven)
      .expect_err("Formal::encode_proof must fail closed");
    assert!(enc_err.contains("retired"), "{enc_err}");
    for prefix in [
      IXVM_V7_MAGIC,
      AGGR_V7_MAGIC,
      b"IXV7VM0\0",
      b"IXAIUR2\0",
      b"IXAGGR2\0",
      b"IXSTARK6\0",
      &[0xF8, 0x00, 0x00, 0x06][..],
      &[0xF9, 0x00, 0x00, 0x06][..],
    ] {
      let mut buf = prefix.to_vec();
      buf.extend_from_slice(proven_raw);
      let Err(dec_err) = formal.decode_proof(&buf) else {
        panic!("Formal::decode_proof must fail closed for prefix {prefix:?}");
      };
      assert!(dec_err.contains("retired"), "{dec_err}");
    }
    let dummy_env = ixon::Env::default();
    let aggr_cfg = AggregateConfig {
      manifest: PathBuf::new(),
      proofs: vec![],
      lanes: 1,
      device: None,
      exec_ahead: 0,
      structural_above: 0,
      quad_joins: None,
      reprove_slot: None,
      subtree: None,
      plan_only: true,
      use_cache: false,
      write_outputs: false,
      wrap_root: false,
      assume_binding: false,
      binding_proof: None,
      options: Options::default(),
      store_dir: None,
    };
    let aggr_err =
      aggregate(&aggr_cfg, &dummy_env, &ixvm_sys, &aggr_sys, None)
        .err()
        .expect("legacy v6 aggregate must fail closed");
    assert!(aggr_err.contains("retired"), "{aggr_err}");
    let lane_cfg = LaneConfig {
      manifest: PathBuf::new(),
      lanes: 1,
      device: None,
      max_ram_bytes: 2 << 30,
      exec_jobs: 1,
      structural_above: 0,
      quad_joins: None,
      use_cache: false,
      use_index: false,
      fresh: false,
      out_manifest: None,
      claims_only: false,
      select: None,
      assume_binding: false,
      binding_proof: None,
      options: Options::default(),
      store_dir: None,
    };
    let lanes_err = prove_lanes(&lane_cfg, &dummy_env, &ixvm_sys, &aggr_sys)
      .err()
      .expect("legacy v6 prove_lanes must fail closed");
    assert!(lanes_err.contains("retired"), "{lanes_err}");
    let cat_cfg = CatalogConfig {
      members: vec![],
      proofs: vec![],
      expected_root: vec![],
      device: None,
      use_cache: false,
      write_outputs: false,
      options: Options::default(),
      store_dir: None,
    };
    let cat_err = aggregate_catalog(&cat_cfg, &ixvm_sys, &aggr_sys)
      .err()
      .expect("legacy v6 aggregate_catalog must fail closed");
    assert!(cat_err.contains("retired"), "{cat_err}");

    // `Registry::system` MUST NOT conflate two `Program` handles with the same
    // identity but different `row_cap`s, and `with_tighter_row_cap` keeps the min.
    let reg = crate::system::Registry::default();
    let reg_cap5 =
      reg.system(&ixvm_prog_cap5, ProtocolParameters::default()).unwrap();
    let tighter = ixvm_prog_cap5.with_tighter_row_cap(Some(4)).unwrap();
    assert_eq!(tighter.row_cap(), Some(4));
    assert_eq!(
      tighter.with_tighter_row_cap(Some(10)).unwrap().row_cap(),
      Some(4)
    );
    assert!(tighter.with_tighter_row_cap(Some(0)).is_err());
    let reg_cap4 = reg.system(&tighter, ProtocolParameters::default()).unwrap();
    assert_eq!(
      reg_cap5.verify(ixvm::IXVM_ENTRY, raw_args, proven_raw).unwrap(),
      1
    );
    let reg_err =
      reg_cap4.verify(ixvm::IXVM_ENTRY, raw_args, proven_raw).unwrap_err();
    assert!(reg_err.contains("S8-04 row_cap refused"), "{reg_err}");

    // `DynamicCircuitRegistry::verify` and `prove_prepared` MUST enforce `program.row_cap()`.
    let dyn_reg_cap4 =
      DynamicCircuitRegistry::new(ProtocolParameters::default(), 2).unwrap();
    let dyn_digest = dyn_reg_cap4.register(ixvm_sys.clone()).unwrap();
    let dyn_reg_cap5 =
      DynamicCircuitRegistry::new(ProtocolParameters::default(), 2).unwrap();
    let dyn_digest5 = dyn_reg_cap5.register(ixvm_sys_cap5.clone()).unwrap();
    assert_eq!(dyn_digest, dyn_digest5);

    let batch_decoded = BatchProof::from_bytes(proven_raw).unwrap();
    let dyn_proof = DynamicProof::new(
      dyn_digest,
      ixvm::IXVM_ENTRY,
      &batch_decoded,
      outer.clone(),
      vec![],
    )
    .unwrap();
    let dyn_err = dyn_reg_cap4
      .verify(dyn_digest, ixvm::IXVM_ENTRY, raw_args, &[], &dyn_proof)
      .unwrap_err();
    assert!(dyn_err.contains("S8-04 row_cap refused"), "{dyn_err}");
    dyn_reg_cap5
      .verify(dyn_digest5, ixvm::IXVM_ENTRY, raw_args, &[], &dyn_proof)
      .unwrap();

    // `tools::prove` (retired Protocol v6 `IXAIUR2\0` emitter) MUST refuse
    // emitting any proof file fail-closed in Ix 0.6.0.
    let prove_dir = std::env::temp_dir()
      .join(format!("ix-prover-tools-rowcap-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&prove_dir);
    std::fs::create_dir_all(&prove_dir).unwrap();
    let req = crate::request::Request::buffers(
      ixvm::IXVM_ENTRY.to_owned(),
      raw_args.to_vec(),
      &[],
      &[],
      &[],
    )
    .unwrap();
    let opts = Options { max_ram_bytes: Some(2 << 30), ..Options::default() };
    let out_cap4 = prove_dir.join("cap4.proof");
    let tools_prove_err =
      crate::tools::prove(&ixvm_sys, &req, &opts, &out_cap4, 1)
        .err()
        .expect("tools::prove must fail closed as retired Protocol v6");
    assert!(
      tools_prove_err.contains("retired"),
      "{tools_prove_err}"
    );
    assert!(
      !out_cap4.exists(),
      "tools::prove must not emit retired v6 proof file"
    );
    let _ = std::fs::remove_dir_all(&prove_dir);
  }

  #[test]
  fn prover_spill_dir_env_parser_handles_unset_disable_and_paths() {
    assert_eq!(parse_prover_spill_dir_env(None), ProverSpillDirEnv::Unset);
    assert_eq!(
      parse_prover_spill_dir_env(Some("")),
      ProverSpillDirEnv::Disabled
    );
    assert_eq!(
      parse_prover_spill_dir_env(Some("0")),
      ProverSpillDirEnv::Disabled
    );
    assert_eq!(
      parse_prover_spill_dir_env(Some("OFF")),
      ProverSpillDirEnv::Disabled
    );
    assert_eq!(
      parse_prover_spill_dir_env(Some("none")),
      ProverSpillDirEnv::Disabled
    );
    assert_eq!(
      parse_prover_spill_dir_env(Some(" /var/cache/ix-prover-spill-test ")),
      ProverSpillDirEnv::Path(PathBuf::from("/var/cache/ix-prover-spill-test"))
    );
  }

  #[test]
  fn mountinfo_parser_identifies_ram_backed_and_disk_mounts() {
    let sample = "\
22 1 259:1 / / rw,relatime shared:1 - ext4 /dev/nvme0n1p1 rw
29 22 0:25 / /tmp rw,nosuid,nodev shared:12 - tmpfs tmpfs rw
30 29 259:2 / /tmp/nvme rw,relatime shared:13 - xfs /dev/nvme1n1 rw
31 22 0:26 / /mnt/ram\\040disk rw shared:14 - ramfs ramfs rw
32 22 259:3 / /run rw shared:15 - ext4 /dev/sda1 rw
33 32 0:27 / /run rw,nosuid shared:16 - tmpfs tmpfs rw
";
    assert_eq!(
      fs_type_from_mountinfo(sample, Path::new("/srv/ix/.ix/cache")).as_deref(),
      Some("ext4")
    );
    assert_eq!(
      fs_type_from_mountinfo(sample, Path::new("/tmp/spill")).as_deref(),
      Some("tmpfs")
    );
    // Component-wise match: `/tmpfs_disk` must not match `/tmp`.
    assert_eq!(
      fs_type_from_mountinfo(sample, Path::new("/tmpfs_disk/spill")).as_deref(),
      Some("ext4")
    );
    // Nested disk mount inside `/tmp` overrides parent `tmpfs`.
    assert_eq!(
      fs_type_from_mountinfo(sample, Path::new("/tmp/nvme/spill")).as_deref(),
      Some("xfs")
    );
    // Escaped spaces in mount point decode properly.
    assert_eq!(
      fs_type_from_mountinfo(sample, Path::new("/mnt/ram disk/spill"))
        .as_deref(),
      Some("ramfs")
    );
    // Stacked mount at the same path prefers the topmost (later) mount.
    assert_eq!(
      fs_type_from_mountinfo(sample, Path::new("/run/spill")).as_deref(),
      Some("tmpfs")
    );
    assert!(is_ram_backed_fs_type("tmpfs"));
    assert!(is_ram_backed_fs_type("ramfs"));
    assert!(is_ram_backed_fs_type("devtmpfs"));
    assert!(!is_ram_backed_fs_type("ext4"));
    assert!(!is_ram_backed_fs_type("xfs"));
  }

  #[test]
  fn resolve_prover_spill_dir_is_opt_in_and_rejects_ram_backed_mounts() {
    let disk_only = |_: &Path| None;
    let tmpfs_only = |_: &Path| Some("tmpfs".to_owned());

    // Spilling is strictly opt-in: unset or disabled env vars return `None`.
    assert_eq!(resolve_prover_spill_dir_with(None, disk_only).unwrap(), None);
    assert_eq!(resolve_prover_spill_dir_with(None, tmpfs_only).unwrap(), None);
    assert_eq!(
      resolve_prover_spill_dir_with(Some("0"), disk_only).unwrap(),
      None
    );
    assert_eq!(
      resolve_prover_spill_dir_with(Some("off"), tmpfs_only).unwrap(),
      None
    );

    // Explicit `IX_PROVER_SPILL_DIR` fails closed on tmpfs and succeeds on disk.
    let err = resolve_prover_spill_dir_with(Some("/tmp/spill"), tmpfs_only)
      .unwrap_err();
    assert!(err.contains("RAM-backed filesystem tmpfs"), "{err}");
    assert_eq!(
      resolve_prover_spill_dir_with(Some("/var/cache/ix-spill"), disk_only)
        .unwrap(),
      Some(PathBuf::from("/var/cache/ix-spill"))
    );
  }

  #[test]
  fn pinned_ixvm_c_artifact_uses_full_record_storage_factor() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let pin_path = repo_root.join("tools/ixvm-c.pin.json");
    let pin_text = std::fs::read_to_string(&pin_path)
      .unwrap_or_else(|e| panic!("read {}: {e}", pin_path.display()));
    let pin: serde_json::Value = serde_json::from_str(&pin_text)
      .unwrap_or_else(|e| panic!("parse {}: {e}", pin_path.display()));
    let pkg_blake3 = pin["package_blake3"]
      .as_str()
      .expect("tools/ixvm-c.pin.json missing package_blake3");

    let explicit = std::env::var("IX_IXVM_COMPILED_ARTIFACT")
      .ok()
      .filter(|v| !v.trim().is_empty());
    let require = explicit.is_some()
      || std::env::var("IX_REQUIRE_PINNED_IXVM_C").as_deref() == Ok("1");
    let artifact_path = if let Some(path) = explicit {
      PathBuf::from(path)
    } else if let Some(cache_dir) =
      std::env::var_os("IX_AIUR_ARTIFACT_CACHE").filter(|v| !v.is_empty())
    {
      PathBuf::from(cache_dir).join(format!("ixvm-c-{pkg_blake3}.ixa"))
    } else {
      repo_root.join(".lake/aiur").join(format!("ixvm-c-{pkg_blake3}.ixa"))
    };

    if !artifact_path.is_file() {
      assert!(
        !require,
        "pinned IxVM-C artifact missing at {}",
        artifact_path.display()
      );
      return;
    }

    let program = crate::load_program(&artifact_path).unwrap_or_else(|e| {
      panic!("load pinned IxVM-C {}: {e}", artifact_path.display())
    });
    let checked = program.checked();
    assert_eq!(ixvm::resolve_entry(checked).unwrap(), ixvm::IXVM_ENTRY);
    assert!(ixvm::uses_params_channels(checked));
    assert!(!is_ixvm_a_program(checked));
    assert!(
      (ixon::shard::record_storage_factor(is_ixvm_a_program(checked))
        - ixon::shard::RECORD_STORAGE_FACTOR)
        .abs()
        < f64::EPSILON
    );
  }

  #[test]
  fn shard_static_scope_err_retries_with_full_static_scope() {
    use aiur::{
      bytecode::{
        Entry, Function, Instruction, Program as RawProgram, Type, VERSION,
      },
      trace::{
        Chip, ChipDepth, ColumnWrite, FunctionPlan, Polynomial, TraceArtifact,
      },
      value::IoType,
    };
    use ix_common::env::DefinitionSafety;
    use ixon::{
      constant::{Axiom, Constant, ConstantInfo, DefKind, Definition},
      env::RoleBinding,
      expr::Expr,
      modes::DefAsserts,
      role_table::RoleTable,
      shard_claim::inert_users,
    };
    use std::sync::Arc;

    // 4-constant env where `pure_verify_shard_static_scope` omits `proof_dep`
    // (3 consts) while `pure_verify_static_scope` includes it (4 consts).
    let mut env = ixon::Env::new();
    let ty_dep = Address::hash(b"err-fb-ty-dep");
    let proof_dep = Address::hash(b"err-fb-proof-dep");
    let assumed_thm = Address::hash(b"err-fb-assumed-thm");
    let owned_thm = Address::hash(b"err-fb-owned-thm");
    for a in [&ty_dep, &proof_dep] {
      env.store_const(
        a.clone(),
        Constant::with_tables(
          ConstantInfo::Axio(Axiom {
            is_unsafe: false,
            lvls: 0,
            typ: Arc::new(Expr::Sort(0)),
          }),
          vec![],
          vec![],
          vec![],
        ),
      );
    }
    env.store_const(
      assumed_thm.clone(),
      Constant::with_tables(
        ConstantInfo::Defn(Definition {
          kind: DefKind::Theorem,
          safety: DefinitionSafety::Safe,
          asserts: DefAsserts::default(),
          lvls: 0,
          typ: Arc::new(Expr::Ref(0, vec![])),
          value: Arc::new(Expr::Ref(1, vec![])),
        }),
        vec![],
        vec![ty_dep.clone(), proof_dep.clone()],
        vec![],
      ),
    );
    env.store_const(
      owned_thm.clone(),
      Constant::with_tables(
        ConstantInfo::Defn(Definition {
          kind: DefKind::Theorem,
          safety: DefinitionSafety::Safe,
          asserts: DefAsserts::default(),
          lvls: 0,
          typ: Arc::new(Expr::Sort(0)),
          value: Arc::new(Expr::Ref(0, vec![])),
        }),
        vec![],
        vec![assumed_thm.clone()],
        vec![],
      ),
    );
    let table_bytes = RoleTable { version: 0, bound: vec![], evidence: vec![] }
      .to_bytes()
      .unwrap();
    let binding_addr = Address::hash(&table_bytes);
    env.role_binding = Some(RoleBinding {
      address: binding_addr.clone(),
      bytes: table_bytes.into(),
    });
    let inert = inert_users(&env);
    let owned = vec![owned_thm.clone()];
    let expected_claim = ixon::witness::witness(
      &env,
      WitnessRequest::ShardCheckEnv {
        owned: &owned,
        inert: &inert,
        assume_binding: true,
      },
    )
    .unwrap()
    .claim;

    // Confirm shard scope has 3 consts and full scope has 4 consts.
    let roles = crate::lazy_assumed::RoleMaps::extract(&env);
    let (sc, _) =
      crate::lazy_assumed::pure_verify_shard_static_scope(&env, &roles, &owned);
    let (fc, _) =
      crate::lazy_assumed::pure_verify_static_scope(&env, &roles, &owned);
    assert_eq!(sc.len(), 3);
    assert_eq!(fc.len(), 4);

    // Build a minimal `--params-entry` IxVM program that queries
    // `ixvm.params.count(CONSTANT_CHANNEL)` and asserts it equals `want_count`
    // via `AssertEq` (producing an `Err` rejection just like `Prog::params_main0`).
    let mk_params_ixvm = |want_count: u64, tag: &[u8]| {
      let raw = RawProgram {
        version: VERSION,
        modulus: multi_stark::types::Val::ORDER_U64,
        enums: vec![],
        tables: vec![],
        maps: vec![],
        functions: vec![Function {
          name: ixvm::IXVM_ENTRY.into(),
          params: vec![Type::Field; 16],
          result: Type::Tuple { items: vec![] },
          registers: 19,
          code: vec![
            Instruction::Literal {
              dest: 16,
              value: u64::from(ixon::witness::CONSTANT_CHANNEL),
            },
            Instruction::Hint {
              channel: ixvm::PARAMS_COUNT_CHANNEL.into(),
              r#type: Type::Field,
              key_type: Type::Field,
              key: vec![16],
              dest: vec![17],
            },
            Instruction::Literal { dest: 18, value: want_count },
            Instruction::AssertEq {
              left: vec![17],
              right: vec![18],
              message: Some("IxVM::verify_claim rejected".into()),
              runtime_check: true,
            },
            Instruction::Ret { value: vec![] },
          ],
        }],
        entries: vec![Entry {
          name: ixvm::IXVM_ENTRY.into(),
          function: 0,
          inputs: vec![IoType::Field; 16],
          output: Some(IoType::Tuple { items: vec![] }),
        }],
      };
      let trace = TraceArtifact {
        version: 3,
        modulus: multi_stark::types::Val::ORDER_U64,
        limbs: vec![],
        chips: vec![Chip {
          name: ixvm::IXVM_ENTRY.into(),
          width: 17,
          activation: 16,
          inputs: (0..16).collect(),
          output: vec![],
          constraints: vec![],
          sends: vec![],
          memory: vec![],
          depth: ChipDepth::default(),
        }],
        functions: vec![FunctionPlan {
          name: ixvm::IXVM_ENTRY.into(),
          chip: ixvm::IXVM_ENTRY.into(),
          witnesses: 16,
          inputs: (0..16).collect(),
          output: vec![],
          steps: vec![],
          writes: (0..16)
            .map(|col| ColumnWrite {
              column: col,
              source: col,
              guard: Polynomial::Const(1),
            })
            .collect(),
        }],
        groups: vec![],
        vectorized: vec![],
      };
      Program::new(
        raw,
        trace,
        Digest(*blake3::hash(tag).as_bytes()),
      )
      .unwrap()
    };

    let aggr_raw = RawProgram {
      version: VERSION,
      modulus: multi_stark::types::Val::ORDER_U64,
      enums: vec![],
      tables: vec![],
      maps: vec![],
      functions: vec![Function {
        name: AGGR_ENTRY.into(),
        params: vec![Type::Field; 16],
        result: Type::Tuple { items: vec![] },
        registers: 16,
        code: vec![Instruction::Ret { value: vec![] }],
      }],
      entries: vec![Entry {
        name: AGGR_ENTRY.into(),
        function: 0,
        inputs: vec![IoType::Field; 16],
        output: Some(IoType::Tuple { items: vec![] }),
      }],
    };
    let aggr_trace = TraceArtifact {
      version: 3,
      modulus: multi_stark::types::Val::ORDER_U64,
      limbs: vec![],
      chips: vec![Chip {
        name: AGGR_ENTRY.into(),
        width: 17,
        activation: 16,
        inputs: (0..16).collect(),
        output: vec![],
        constraints: vec![],
        sends: vec![],
        memory: vec![],
        depth: ChipDepth::default(),
      }],
      functions: vec![FunctionPlan {
        name: AGGR_ENTRY.into(),
        chip: AGGR_ENTRY.into(),
        witnesses: 16,
        inputs: (0..16).collect(),
        output: vec![],
        steps: vec![],
        writes: (0..16)
          .map(|col| ColumnWrite {
            column: col,
            source: col,
            guard: Polynomial::Const(1),
          })
          .collect(),
      }],
      groups: vec![],
      vectorized: vec![],
    };
    let aggr_prog = Program::new(
      aggr_raw,
      aggr_trace,
      Digest(*blake3::hash(b"err-fb-aggr").as_bytes()),
    )
    .unwrap();
    let aggr_sys =
      System::prepare(&aggr_prog, ProtocolParameters::default()).unwrap();

    // Positive control: `want_count = 4` fails under shard scope (3) with `Err`,
    // then succeeds on automatic retry with full static scope (4).
    let ixvm_prog_ok = mk_params_ixvm(4, b"err-fb-ixvm-4");
    assert!(ixvm::uses_params_channels(ixvm_prog_ok.checked()));
    let ixvm_sys_ok =
      System::prepare(&ixvm_prog_ok, ProtocolParameters::default()).unwrap();
    let formal_ok = Formal::new(
      &ixvm_sys_ok,
      &aggr_sys,
      1,
      None,
      Options { max_ram_bytes: Some(2 << 30), ..Options::default() },
    )
    .unwrap();
    let lanes = formal_ok.lanes(1).unwrap();
    let pool = record_pool::RecordPool::new(1 << 30, 16 << 20);
    let res = pool.try_admit().unwrap().unwrap();
    let claim_rec = formal_ok
      .execute_claim(&lanes[0], &env, &inert, &owned, &expected_claim, None, &res)
      .expect("Formal::execute_claim must retry on Err and succeed with full static scope");
    assert_eq!(claim_rec.claim, expected_claim);

    // Also verify `tools::execute` succeeds via the same full-scope Err fallback.
    let env_arc = Arc::new(crate::request::Environment::new(env.clone()));
    let req = crate::request::Request::Leaf {
      env: Arc::clone(&env_arc),
      leaf: crate::request::Leaf::Shard(owned.clone()),
      expected: expected_claim.clone(),
    };
    crate::tools::execute(&ixvm_sys_ok, &req).expect(
      "tools::execute must retry on Err and succeed with full static scope",
    );

    // Negative control: `want_count = 99` fails under BOTH shard and full scope -> Err.
    let ixvm_prog_bad = mk_params_ixvm(99, b"err-fb-ixvm-99");
    let ixvm_sys_bad =
      System::prepare(&ixvm_prog_bad, ProtocolParameters::default()).unwrap();
    let formal_bad = Formal::new(
      &ixvm_sys_bad,
      &aggr_sys,
      1,
      None,
      Options { max_ram_bytes: Some(2 << 30), ..Options::default() },
    )
    .unwrap();
    let lanes_bad = formal_bad.lanes(1).unwrap();
    let res_bad = pool.try_admit().unwrap().unwrap();
    assert!(
      formal_bad
        .execute_claim(
          &lanes_bad[0],
          &env,
          &inert,
          &owned,
          &expected_claim,
          None,
          &res_bad
        )
        .is_err(),
      "genuine rejection under both scopes must still fail"
    );
    assert!(
      crate::tools::execute(&ixvm_sys_bad, &req).is_err(),
      "tools::execute must still fail when full static scope also rejects"
    );
  }

  #[test]
  fn aggr_b2m16_two_leaf_live_e2e_roundtrip() {
    use crate::aggr_compare::legacy_v6_digest;
    use aggregate_controller::{
      protocol::{ChildKind, allowed_blob},
      statement::{CanonicalTree, ShardSet, Statement, SubjectTree},
      streams::{self, Child, Keys},
    };
    use ix_common::address::Address;
    use ixon::ClaimContext;
    use multi_stark::{
      batch::ShardInput,
      expr::Expr,
      lookup::Lookup,
      p3_field::PrimeCharacteristicRing,
      p3_matrix::dense::RowMajorMatrix,
      system::{CircuitInputs, System as StarkSystem, SystemWitness},
      types::{GoldilocksBlake3V6Config, Val},
    };
    use rustc_hash::FxHashMap;
    use std::path::{Path, PathBuf};

    // 1. Build a real Protocol v6 (Parameters::DEFAULT, stage_1_pinning=true)
    //    10-word `IxVM::verify_claim`-shaped leaf STARK system that can prove
    //    arbitrary `B2M16(claim_bytes)[..32]` 8-word digests under one `ixvm_vk`.
    let params = aiur::trace::stark::Parameters::DEFAULT;
    let (cp, fp) = (params.commitment(), params.fri());
    let sel = Expr::main(8);
    let one = Expr::constant(Val::ONE);
    let mut message = vec![one.clone(), Expr::constant(Val::ZERO)];
    for col in 0..8 {
      message.push(Expr::main(col));
    }
    let inputs = vec![CircuitInputs {
      main_width: 9,
      preprocessed: None,
      constraints: vec![
        sel.clone() * (sel.clone() - one.clone()),
        Expr::IsFirstRow * (sel.clone() - one),
        Expr::IsLastRow * sel.clone(),
      ],
      lookups: vec![Lookup::pull(sel, message)],
      ..Default::default()
    }];
    let (leaf_sys, leaf_pk) = StarkSystem::new(
      GoldilocksBlake3V6Config::new(cp, fp).with_stage_1_pinning(true),
      inputs,
    );
    let ixvm_vk = stark_key::to_bytes(&leaf_sys, cp, fp);

    let prove_leaf = |claim_bytes: &[u8]| -> (Vec<u8>, Vec<u8>) {
      let dig = legacy_v6_digest(claim_bytes);
      assert_eq!(dig.len(), 8);
      let mut claim = vec![Val::ONE, Val::ZERO];
      claim.extend(dig.iter().map(|&w| Val::from_u64(w)));
      let claims = vec![claim];
      let mut row_vals = Vec::with_capacity(18);
      row_vals.extend(dig.iter().map(|&w| Val::from_u64(w)));
      row_vals.push(Val::ONE);
      row_vals.extend(std::iter::repeat_n(Val::ZERO, 9));
      let witness = SystemWitness::from_stage_1(
        vec![RowMajorMatrix::new(row_vals, 9)],
        &leaf_sys,
      );
      let proof = leaf_sys.prove_batch(
        &leaf_pk,
        vec![ShardInput { claims: claims.clone(), witness }],
        vec![],
      );
      leaf_sys
        .verify_batch(&proof)
        .expect("leaf proof must verify natively");
      (
        proof.to_bytes().expect("serialize leaf proof"),
        stark_verifier::claims_bytes(&claims),
      )
    };

    // 2. Construct two real 64-byte B2M16 `CheckEnv` statements:
    //    left owns `subj0` (no assumptions); right owns `subj1` and assumes `subj0`.
    let spec = match std::env::var("IX_AGGR_B2M16_E2E_SPEC_HEX") {
      Ok(hex) if !hex.is_empty() => {
        Address::from_hex(&hex).expect("valid 128-hex IX_AGGR_B2M16_E2E_SPEC_HEX")
      },
      _ => ixon::proof::spec_digest(),
    };
    let binding = match std::env::var("IX_AGGR_B2M16_E2E_BINDING_HEX") {
      Ok(hex) if !hex.is_empty() => {
        Address::from_hex(&hex).expect("valid 128-hex IX_AGGR_B2M16_E2E_BINDING_HEX")
      },
      _ => Address::hash(b"ix/e2e/b2m16/binding"),
    };
    let a = Address::hash(b"ix/e2e/b2m16/subject-0");
    let b = Address::hash(b"ix/e2e/b2m16/subject-1");
    let (subj0, subj1) = if a < b { (a, b) } else { (b, a) };
    assert!(subj0 < subj1);

    let ctx = ClaimContext {
      spec,
      binding,
      axioms: None,
      binding_assumed: false,
      literal_class: false,
    };
    let left_tree =
      SubjectTree::canonical(vec![subj0.clone()], ShardSet::singleton(0, 2))
        .unwrap();
    let right_tree =
      SubjectTree::canonical(vec![subj1.clone()], ShardSet::singleton(1, 2))
        .unwrap();
    let right_asm = CanonicalTree::from_sorted(vec![subj0.clone()]).unwrap();
    let left_stmt = Statement::new(ctx.clone(), left_tree, None);
    let right_stmt = Statement::new(ctx, right_tree, right_asm);

    let mut owners = FxHashMap::default();
    owners.insert(subj0.clone(), 0usize);
    owners.insert(subj1.clone(), 1usize);

    let flat_out =
      Statement::join(&left_stmt, &right_stmt, false, &owners).unwrap();
    assert!(
      flat_out.assumptions.is_none(),
      "left subject must discharge right assumption in flat 2-leaf join"
    );
    let struct_out =
      Statement::join(&left_stmt, &right_stmt, true, &owners).unwrap();
    assert!(
      struct_out.assumptions.is_none(),
      "left subject must discharge right assumption in structural 2-leaf join"
    );

    let (left_proof, left_claims) = prove_leaf(&left_stmt.claim_bytes);
    let (right_proof, right_claims) = prove_leaf(&right_stmt.claim_bytes);

    // 3. Locate compiled dynamic `MultiStark::ix_aggr` `.ixa` artifact if present.
    let require_live = matches!(
      std::env::var("IX_REQUIRE_AGGR_B2M16_E2E").ok().as_deref(),
      Some("1" | "true" | "TRUE")
    );
    let explicit = std::env::var("IX_AGGR_B2M16_E2E_ARTIFACT")
      .ok()
      .filter(|s| !s.is_empty())
      .map(PathBuf::from);
    let aggr_artifact = if let Some(path) = explicit {
      assert!(
        path.is_file(),
        "IX_AGGR_B2M16_E2E_ARTIFACT points to missing file: {}",
        path.display()
      );
      Some(path)
    } else {
      let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root");
      let aiur_dir = workspace_root.join(".lake/aiur");
      let mut found = None;
      if let Ok(entries) = std::fs::read_dir(&aiur_dir) {
        for entry in entries.flatten() {
          let p = entry.path();
          let name = entry.file_name();
          let s = name.to_string_lossy();
          if s.starts_with("stark-export-")
            && !s.starts_with("stark-export-fixed-ixvm-")
            && s.ends_with(".ixa")
            && let Ok(loaded) = crate::load_program(&p)
            && loaded.fixed_ixvm_key().is_none()
            && loaded
              .checked()
              .program()
              .entries
              .iter()
              .any(|e| {
                e.name == AGGR_ENTRY
                  && e
                    .inputs
                    .iter()
                    .try_fold(0usize, |acc, t| {
                      t.checked_width().ok().map(|w| acc + w)
                    })
                    == Some(16)
              })
          {
            found = Some(p);
            break;
          }
        }
      }
      found
    };

    if aggr_artifact.is_none() {
      assert!(
        !require_live,
        "IX_REQUIRE_AGGR_B2M16_E2E=1 set, but no dynamic MultiStark::ix_aggr .ixa artifact found"
      );
      // Even without a compiled `.ixa`, verify 144 B allowed_blob + Shape 2/6 stream layouts.
      let dummy_aggr_vk = b"synthetic-aggr-vk-for-layout-check";
      let allowed = allowed_blob(&ixvm_vk, 0, dummy_aggr_vk, 0);
      assert_eq!(allowed.len(), 144);
      let keys = Keys { allowed: &allowed, ixvm: &ixvm_vk, aggr: dummy_aggr_vk };
      let c0 = Child {
        kind: ChildKind::Ixvm,
        statement: &left_stmt,
        proof: &left_proof,
        claims: &left_claims,
      };
      let c1 = Child {
        kind: ChildKind::Ixvm,
        statement: &right_stmt,
        proof: &right_proof,
        claims: &right_claims,
      };
      let s_flat =
        streams::pair(keys, 2, c0, c1, &flat_out, false, &owners).unwrap();
      let s_struct =
        streams::pair(keys, 6, c0, c1, &struct_out, true, &owners).unwrap();
      assert!(s_flat.entries().iter().any(|(ch, _, p)| *ch == 3 && p.len() == 144));
      assert!(s_struct.entries().iter().any(|(ch, k, _)| *ch == 6 && k.len() == 64));
      return;
    }

    // 4. Live execution + proving of BOTH Shape 2 (flat) and Shape 6 (structural)
    //    2-leaf aggregation with 144 B B2M16 `allowed_blob` via `execute_aggr_streams`!
    let aggr_path = aggr_artifact.unwrap();
    let aggr_prog = crate::load_program(&aggr_path).unwrap();
    let aggr_sys =
      System::prepare(&aggr_prog, ProtocolParameters::default()).unwrap();
    let aggr_vk = aggr_sys.key().to_vec();

    let allowed = allowed_blob(&ixvm_vk, 0, &aggr_vk, 0);
    assert_eq!(allowed.len(), 144, "allowed_blob must be 144 B (B2M16)");
    let keys = Keys { allowed: &allowed, ixvm: &ixvm_vk, aggr: &aggr_vk };
    let c0 = Child {
      kind: ChildKind::Ixvm,
      statement: &left_stmt,
      proof: &left_proof,
      claims: &left_claims,
    };
    let c1 = Child {
      kind: ChildKind::Ixvm,
      statement: &right_stmt,
      proof: &right_proof,
      claims: &right_claims,
    };

    let make_pub = |allowed_bytes: &[u8], out_claim_bytes: &[u8]| -> Vec<u64> {
      let mut args = legacy_v6_digest(allowed_bytes);
      args.extend(legacy_v6_digest(out_claim_bytes));
      args
    };

    let pool = record_pool::RecordPool::new(usize::MAX / 2, 16 << 20);

    // 4a. Execute Shape 6 (2-leaf structural pair with 64-field Channel-6 Merkle proof).
    let struct_streams =
      streams::pair(keys, 6, c0, c1, &struct_out, true, &owners).unwrap();
    let struct_args = make_pub(&allowed, &struct_out.claim_bytes);
    {
      let res = pool.try_admit().unwrap().unwrap();
      let _ = execute_aggr_streams(&aggr_sys, &struct_streams, &struct_args, &res)
        .expect("Shape 6 structural 2-leaf B2M16 execute_aggr_streams must succeed");
    }

    // 4b. Negative control: 1-bit flip in 144 B allowed_blob must be rejected fail-closed.
    {
      let mut bad_allowed = allowed.clone();
      bad_allowed[63] ^= 1;
      let bad_keys =
        Keys { allowed: &bad_allowed, ixvm: &ixvm_vk, aggr: &aggr_vk };
      let bad_streams =
        streams::pair(bad_keys, 2, c0, c1, &flat_out, false, &owners).unwrap();
      let bad_args = make_pub(&bad_allowed, &flat_out.claim_bytes);
      let res = pool.try_admit().unwrap().unwrap();
      assert!(
        execute_aggr_streams(&aggr_sys, &bad_streams, &bad_args, &res).is_err(),
        "1-bit mutated 144 B allowed_blob must fail in-circuit B2M16 VK check"
      );
    }

    // 4c. Execute AND PROVE Shape 2 (2-leaf flat pair discharging right assumption).
    let flat_streams =
      streams::pair(keys, 2, c0, c1, &flat_out, false, &owners).unwrap();
    let flat_args = make_pub(&allowed, &flat_out.claim_bytes);
    let res = pool.try_admit().unwrap().unwrap();
    let (decoded_args, record) =
      execute_aggr_streams(&aggr_sys, &flat_streams, &flat_args, &res)
        .expect("Shape 2 flat 2-leaf B2M16 execute_aggr_streams must succeed");
    let output = record.output.clone();
    let aggr_prover = aggr_sys.prover(None).unwrap();
    let prepared = prepare_host_deferred(
      &aggr_prover,
      record,
      AGGR_ENTRY,
      &decoded_args,
      Some(&res),
    )
    .expect("prepare_host_deferred for 2-leaf B2M16 aggr");
    let prove_opts =
      Options { max_ram_bytes: Some(6 << 30), ..Options::default() };
    let tpool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    let feed = ShardFeed::new(4).unwrap();
    let batch_proof = prove_prepared_with(
      &aggr_prover,
      &tpool,
      &feed,
      "b2m16-2leaf-e2e",
      &prepared,
      &output,
      &prove_opts,
      true,
      6 << 30,
    )
    .expect("proving 2-leaf B2M16 MultiStark::ix_aggr must succeed");
    let raw_proof = batch_proof.to_bytes().expect("serialize 2-leaf aggr proof");

    // 4d. Verify the resulting 2-leaf proof natively via Rust `System::verify`
    //     + negative controls (wrong public args / tampered proof bytes).
    let verified_shards = aggr_sys
      .verify(AGGR_ENTRY, &flat_args, &raw_proof)
      .expect("2-leaf B2M16 MultiStark::ix_aggr proof must verify natively");
    assert_eq!(verified_shards, 1);
    let mut bad_pub = flat_args.clone();
    bad_pub[0] ^= 1;
    assert!(
      aggr_sys.verify(AGGR_ENTRY, &bad_pub, &raw_proof).is_err(),
      "2-leaf proof must reject 1-bit mutated allowed_digest"
    );
    let mut bad_proof = raw_proof.clone();
    bad_proof[raw_proof.len() / 2] ^= 1;
    assert!(
      aggr_sys.verify(AGGR_ENTRY, &flat_args, &bad_proof).is_err(),
      "2-leaf proof must reject 1-bit mutated proof bytes"
    );

    // 4e. Optional dump for live Lean `PureStarkVerifier.verifyAggrRawProof` /
    //     `FormalAggregate.verifyAggrRaw` / `ix verify --aggregate` verification!
    if let Ok(dump_dir) = std::env::var("IX_AGGR_B2M16_E2E_DUMP_DIR")
      && !dump_dir.is_empty()
    {
      let dir = Path::new(&dump_dir);
      std::fs::create_dir_all(dir).unwrap();
      std::fs::write(dir.join("aggr.vk"), &aggr_vk).unwrap();
      std::fs::write(dir.join("ixvm.vk"), &ixvm_vk).unwrap();
      std::fs::write(dir.join("allowed.bin"), &allowed).unwrap();
      std::fs::write(dir.join("out_claim.bin"), &flat_out.claim_bytes).unwrap();
      std::fs::write(dir.join("raw_proof.bin"), &raw_proof).unwrap();
      // Legacy v6 test fixture: never tag with Pure v7 `IXV7AG0\0`.
      let mut prefixed = Vec::with_capacity(8 + raw_proof.len());
      prefixed.extend_from_slice(b"IXAGGR2\0");
      prefixed.extend_from_slice(&raw_proof);
      std::fs::write(dir.join("aggr_proof.bin"), &prefixed).unwrap();

      // Also persist the canonical `Ixon.Proof` wrapper (+ 1-bit tampered
      // negative-control wrapper) into `<dump_dir>/store` under their 64-byte
      // B2M16 content addresses for live `ix dev verify --aggregate` runs!
      let store_put = |store: &Path, bytes: &[u8]| -> String {
        let addr = Address::hash(bytes);
        let hex = addr.hex();
        let obj_dir = store.join(&hex[0..2]).join(&hex[2..4]).join(&hex[4..6]);
        std::fs::create_dir_all(&obj_dir).unwrap();
        std::fs::write(obj_dir.join(&hex[6..]), bytes).unwrap();
        hex
      };
      let store = dir.join("store");
      let claim = ixon::proof::Claim::get(&mut flat_out.claim_bytes.as_slice())
        .expect("decode flat_out claim");
      let mut good_buf = Vec::new();
      ixon::proof::Proof::new(claim.clone(), prefixed).put(&mut good_buf);
      let good_hex = store_put(&store, &good_buf);
      std::fs::write(dir.join("ixon_proof.addr"), &good_hex).unwrap();

      let mut bad_prefixed = Vec::with_capacity(8 + bad_proof.len());
      bad_prefixed.extend_from_slice(b"IXAGGR2\0");
      bad_prefixed.extend_from_slice(&bad_proof);
      let mut bad_buf = Vec::new();
      ixon::proof::Proof::new(claim, bad_prefixed).put(&mut bad_buf);
      let bad_hex = store_put(&store, &bad_buf);
      std::fs::write(dir.join("bad_ixon_proof.addr"), &bad_hex).unwrap();
    }
  }

  #[test]
  fn v7_root_decode_preserves_kind_bytes_and_suffix_checks() {
    // Codec-only fixture. The controller test below also verifies a real proof.
    let mut batch = aiur::trace::stark::V7BatchProof {
      preamble: multi_stark::batch::BatchPreamble {
        headers: vec![],
        messages: vec![],
      },
      proofs: vec![],
      pinned: vec![],
    };
    let unpinned = batch.to_bytes().unwrap();
    batch.pinned.push(vec![]);
    let raw = batch.to_bytes().unwrap();
    for kind in [ChildKind::Ixvm, ChildKind::Aggr] {
      let magic = v7_magic(kind);
      let missing = [magic, unpinned.as_slice()].concat();
      assert!(V7FormalProof::decode_with_batch(&missing).is_err());

      let mut bytes = [magic, raw.as_slice()].concat();
      let (proof, parsed) = V7FormalProof::decode_with_batch(&bytes).unwrap();
      assert_eq!(proof.kind, kind);
      assert_eq!(proof.shards, parsed.proofs.len());
      assert_eq!(proof.raw_bytes().unwrap(), raw.as_slice());
      assert_eq!(parsed.to_bytes().unwrap(), raw);
      assert!(proof.parsed_batch().is_none());

      bytes.push(0);
      assert!(V7FormalProof::decode_with_batch(&bytes).is_err());
    }
    assert!(V7FormalProof::decode_with_batch(&raw).is_err());
  }

  #[test]
  fn formal_v7_config_env_parsers_and_controller_terminal_whir_wrap() {
    use aiur::{
      artifact::{Digest, Package},
      bytecode::{
        Entry, Function, Instruction, Program as RawProgram, Type, VERSION,
      },
      trace::{
        Chip, ChipDepth, ColumnWrite, FunctionPlan, Polynomial, TraceArtifact,
      },
      value::IoType,
    };

    // 1. Protocol mode & terminal WHIR parsers accept Pure v7 values and fail closed on retired v6.
    assert_eq!(ProtocolMode::default(), ProtocolMode::V7);
    let v6_err = parse_protocol_mode("v6").unwrap_err();
    assert!(v6_err.contains("retired"), "{v6_err}");
    assert!(parse_protocol_mode("v6-zk").is_err());
    assert!(parse_protocol_mode("ixstark6").is_err());
    assert_eq!(parse_protocol_mode("v7").unwrap(), ProtocolMode::V7);
    assert_eq!(parse_protocol_mode("F900").unwrap(), ProtocolMode::V7);
    assert_eq!(parse_protocol_mode("v7-zk").unwrap(), ProtocolMode::V7Zk);
    assert_eq!(parse_protocol_mode("f902").unwrap(), ProtocolMode::V7Zk);
    assert!(parse_protocol_mode("v5").is_err());

    assert!(parse_terminal_whir(None, None, None, None).unwrap().is_none());
    assert!(
      parse_terminal_whir(Some("off"), None, None, None).unwrap().is_none()
    );
    let tw = parse_terminal_whir(Some("zk"), Some("v7-j"), Some("28"), None)
      .unwrap()
      .expect("terminal whir zk");
    assert_eq!(tw.mode, WhirMode::Zk);
    assert_eq!(tw.preset, Some(WhirPreset::V7J));
    assert_eq!(tw.params.query_pow_bits, 28);
    assert!(parse_terminal_whir(Some("bogus"), None, None, None).is_err());
    assert!(parse_terminal_whir(Some("zk"), Some("bad"), None, None).is_err());

    // 2. FormalV7Config validation enforces power-of-two shards and >= 32-byte zk_seed.
    assert!(
      FormalV7Config { shard_max_rows: 3, ..Default::default() }
        .validate()
        .is_err()
    );
    assert!(
      FormalV7Config {
        mode: ProtocolMode::V7Zk,
        zk_seed: Some(vec![0x55; 31]),
        ..Default::default()
      }
      .validate()
      .is_err()
    );

    // 3. Construct FormalV7 with compact synthetic 16-arg leaf + 32-arg aggr
    //    programs + small-domain CertiWHIR ZK terminal wrap and verify:
    //    - Identity domain-separates v7 cache keys from v6,
    //    - FormalV7::decode_proof rejects v6 magic prefixes,
    //    - FormalV7::wrap_root_terminal emits a verified < 500 KiB F9 05 proof!
    let make_arity_prog = |name: &str, arity: usize| -> Program {
      let raw = RawProgram {
        version: VERSION,
        modulus: multi_stark::types::Val::ORDER_U64,
        functions: vec![Function {
          name: name.into(),
          params: vec![Type::Field; arity],
          result: Type::Tuple { items: vec![] },
          registers: arity,
          code: vec![Instruction::Ret { value: vec![] }],
        }],
        enums: vec![],
        tables: vec![],
        maps: vec![],
        entries: vec![Entry {
          name: name.into(),
          function: 0,
          inputs: vec![IoType::Field; arity],
          output: Some(IoType::Tuple { items: vec![] }),
        }],
      };
      let trace = TraceArtifact {
        version: 3,
        modulus: multi_stark::types::Val::ORDER_U64,
        limbs: vec![],
        chips: vec![Chip {
          name: name.into(),
          width: arity + 1,
          activation: arity,
          inputs: (0..arity).collect(),
          output: vec![],
          constraints: vec![],
          sends: vec![],
          memory: vec![],
          depth: ChipDepth::default(),
        }],
        functions: vec![FunctionPlan {
          name: name.into(),
          chip: name.into(),
          witnesses: arity,
          inputs: (0..arity).collect(),
          output: vec![],
          steps: vec![],
          writes: (0..arity)
            .map(|col| ColumnWrite {
              column: col,
              source: col,
              guard: Polynomial::Const(1),
            })
            .collect(),
        }],
        groups: vec![],
        vectorized: vec![],
      };
      let digest = Digest::of(
        &Package { program: raw.clone(), trace: Some(trace.clone()) }.encode(),
      );
      Program::new(raw, trace, digest).expect("synthetic prog")
    };
    let leaf_prog = make_arity_prog("verify_claim", 16);
    let aggr_prog = make_arity_prog("ix_aggr_v7_stub", 32);
    let fast_v7 = aiur::trace::stark::V7Parameters {
      log_blowup: 3,
      num_queries: 4,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 1,
      log_final_poly_len: 0,
    };
    let test_zk_seed: Vec<u8> =
      (0..32usize).map(|i| u8::try_from((i * 23 + 0x99) & 0xFF).unwrap()).collect();
    let v7_cfg = FormalV7Config {
      params: fast_v7,
      mode: ProtocolMode::V7,
      terminal_whir: None,
      shard_max_cells: None,
      shard_max_cells_leaf: None,
      shard_max_cells_aggr: None,
      shard_max_rows: 1024,
      shard_max_rows_leaf: None,
      shard_max_rows_aggr: None,
      retention: aiur::trace::stark::V7Retention::Drop,
      zk_seed: Some(test_zk_seed),
    };
    let backend = FormalV7::new_with_entries(
      &leaf_prog,
      &aggr_prog,
      "verify_claim",
      "ix_aggr_v7_stub",
      1,
      None,
      v7_cfg,
      false,
    )
    .expect("FormalV7");
    let claim_bytes = b"formal-v7-controller-root-claim";
    let outer = backend.outer_claim(ChildKind::Aggr, claim_bytes);
    assert_eq!(outer.len(), 34);
    let lanes = backend.lanes(1).expect("v7 lane");
    let args = aggr_prog
      .checked()
      .field()
      .decode(&backend.public_input(claim_bytes))
      .expect("decode args");
    let mut rec = aggr_prog
      .checked()
      .execute("ix_aggr_v7_stub", args.clone())
      .expect("exec stub");
    // Compacting the v7 execution record prior to proving must preserve
    // `validate_record` compatibility and produce a valid verified proof.
    compact_v7_host_record(&aggr_prog, "ix_aggr_v7_stub", &mut rec, None)
      .expect("compact v7 host record");
    // CPU lanes reuse `FormalV7`'s pre-built `ixvm` and `aggr` `V7System`s
    // directly (zero duplicate `System::new` constructions).
    assert_eq!(
      lanes[0].prover(ChildKind::Ixvm).unwrap().vk_digest_64(),
      backend.ixvm.vk_digest_64()
    );
    assert_eq!(
      lanes[0].prover(ChildKind::Aggr).unwrap().vk_digest_64(),
      backend.aggr.vk_digest_64()
    );
    lanes[0].warm_aggr();
    let root_proof = backend
      .prove_v7_on_lane(
        &lanes[0],
        ChildKind::Aggr,
        &rec,
        "ix_aggr_v7_stub",
        &args,
        false,
      )
      .expect("prove v7 root");
    backend.dropper.defer(rec);
    // Fresh GPU-style `V7FormalProof::from_batch` skips GPU-thread `to_bytes()`.
    assert!(root_proof.parsed_batch().is_some());
    assert!(root_proof.raw.get().is_none());
    // Direct off-lane verification succeeds before serialization.
    backend
      .verify(ChildKind::Aggr, &outer, &root_proof)
      .expect("verify v7 root off-lane");
    // First `encode_proof` / `raw_bytes()` materializes canonical bytes and drops `parsed`.
    let enc = backend.encode_proof(&root_proof).expect("encode");
    assert!(root_proof.parsed_batch().is_none());
    assert!(root_proof.raw.get().is_some());
    assert!(enc.starts_with(AGGR_V7_MAGIC));
    {
      let (root, batch) =
        V7FormalProof::decode_with_batch(&enc).expect("decode root");
      assert_eq!(root.shards, 1);
      assert_eq!(root.kind, ChildKind::Aggr);
      assert_eq!(batch.to_bytes().unwrap(), root.raw_bytes().unwrap());
      backend
        .aggr
        .verify_proof("ix_aggr_v7_stub", &args, &[], &batch)
        .expect("verify root batch reused for the envelope");
    }
    let dec = backend.decode_proof(&enc).expect("decode");
    assert_eq!(dec.shards, 1);
    backend
      .verify(ChildKind::Aggr, &outer, &dec)
      .expect("verify decoded v7 root");
    let mut bad_enc = enc.clone();
    let mid = AGGR_V7_MAGIC.len() + (bad_enc.len() - AGGR_V7_MAGIC.len()) / 2;
    bad_enc[mid] ^= 1;
    let bad_ok = backend
      .decode_proof(&bad_enc)
      .and_then(|p| backend.verify(ChildKind::Aggr, &outer, &p));
    assert!(bad_ok.is_err(), "tampered v7 formal proof must fail closed");
    assert!(backend.decode_proof(b"IXAGGR2\0").is_err());
    assert!(backend.decode_proof(b"IXAIUR2\0").is_err());

    let claims_bytes = backend.claims_bytes(&outer);
    let (zk_env, whir_opt) = backend
      .wrap_root_terminal(&lanes[0], claim_bytes, &root_proof, &claims_bytes)
      .expect("terminal wrap without whir");
    assert!(zk_env.is_none());
    assert!(whir_opt.is_none());
    // Production Option D2 `prove_bound_root_d2` rejects sub-CDHZ25-floor synthetic VKs fail-closed.
    assert!(
      prove_bound_root_d2(
        &WhirConfig::v7_j_zk(),
        backend.aggr_vk(),
        &claims_bytes,
        root_proof.raw_bytes().unwrap(),
        root_proof.shards,
        Some(&[0x99; 32]),
        false,
      )
      .is_err(),
      "production Option D2 must reject sub-CDHZ25-floor synthetic VK fail-closed"
    );
  }

  #[test]
  fn gpu_lane_host_workspace_respects_max_ram_across_host_sizes() {
    let gib = 1usize << 30;
    // Strict `(budget / 3) / lanes` scaling across 16/32/48/80/256 GiB hosts,
    // capped at `DEFAULT_GPU_HOST_WORKSPACE_CAP_BYTES` (24 GiB) on high-RAM hosts.
    let ws_16 = default_lane_host_workspace(Some(0), 1, Some(16 * gib)).unwrap();
    assert_eq!(ws_16, (16 * gib) / 3);
    let ws_24 = default_lane_host_workspace(Some(0), 1, Some(24 * gib)).unwrap();
    assert_eq!(ws_24, 8 * gib);
    let ws_32 = default_lane_host_workspace(Some(0), 1, Some(32 * gib)).unwrap();
    assert_eq!(ws_32, (32 * gib) / 3);
    let ws_48 = default_lane_host_workspace(Some(0), 1, Some(48 * gib)).unwrap();
    assert_eq!(ws_48, 16 * gib);
    let ws_80 = default_lane_host_workspace(Some(0), 1, Some(80 * gib)).unwrap();
    assert_eq!(ws_80, DEFAULT_GPU_HOST_WORKSPACE_CAP_BYTES);
    let ws_256 =
      default_lane_host_workspace(Some(0), 1, Some(256 * gib)).unwrap();
    assert_eq!(ws_256, DEFAULT_GPU_HOST_WORKSPACE_CAP_BYTES);

    // Multi-lane GPU workspace divides strictly by lane count.
    let ws_80_2l =
      default_lane_host_workspace(Some(0), 2, Some(80 * gib)).unwrap();
    assert_eq!(ws_80_2l, (80 * gib / 3) / 2);
    let ws_256_2l =
      default_lane_host_workspace(Some(0), 2, Some(256 * gib)).unwrap();
    assert_eq!(ws_256_2l, DEFAULT_GPU_HOST_WORKSPACE_CAP_BYTES);

    // GPU lane helper thread sizing caps oversubscription while CPU lanes keep full width.
    assert_eq!(prover_threads_per_lane(24, 1, None).unwrap(), 24);
    assert_eq!(prover_threads_per_lane(24, 1, Some(0)).unwrap(), 12);
    assert_eq!(prover_threads_per_lane(32, 1, Some(0)).unwrap(), 16);
    assert_eq!(prover_threads_per_lane(64, 1, Some(0)).unwrap(), 16);
    assert_eq!(prover_threads_per_lane(24, 2, Some(0)).unwrap(), 6);
    assert_eq!(prover_threads_per_lane(4, 1, Some(0)).unwrap(), 2);

    // Bounded 2-slot BackgroundDropper cleanly drains & drops queued items without deadlock.
    let dropper = BackgroundDropper::<Vec<u8>>::new();
    for _ in 0..8 {
      dropper.defer(vec![0u8; 1024]);
    }
    drop(dropper);
  }

  #[test]
  fn root_shrink_record_pool_respects_cpu_budget() {
    // Exercise actual accounting without allocating the charged bytes.
    for cap in [1usize << 20, 8usize << 30, 80usize << 30] {
      let pool = root_shrink_record_pool(None, Some(cap as u64));
      assert_eq!(pool.limit(), cap);
      let reservation = pool.try_admit().unwrap().unwrap();
      reservation.reserve(cap).unwrap();
      assert_eq!(
        reservation.reserve(1),
        Err(BudgetError::Exceeded { bytes: cap + 1, cap })
      );
    }
    for (ram, expected) in [(8, 64), (80, 80)] {
      let pool = root_shrink_record_pool(Some(0), Some(ram << 30));
      assert_eq!(pool.limit(), expected << 30);
    }
  }

  #[test]
  fn root_shrink_validation_fails_closed_on_non_reducing_or_oversized_roots() {
    // Valid 18 -> 4 -> 1 shrink trajectory passes every guard.
    assert!(validate_root_shrink_progress(1, true, 18, 4).is_ok());
    assert!(validate_root_shrink_progress(2, true, 4, 1).is_ok());
    assert!(validate_root_shrink_final(2, 1).is_ok());
    assert!(validate_root_shrink_final(4, 8).is_ok());
    // Leaf -> Aggr initial wrap may keep 1 -> 1.
    assert!(validate_root_shrink_progress(1, false, 1, 1).is_ok());
    // Non-reducing or growing Aggr -> Aggr hop MUST fail closed.
    assert!(validate_root_shrink_progress(1, true, 4, 4).is_err());
    assert!(validate_root_shrink_progress(1, true, 4, 5).is_err());
    assert!(validate_root_shrink_progress(1, true, 4, 0).is_err());
    // Final shard count 0 or > 8 MUST fail closed.
    assert!(validate_root_shrink_final(4, 0).is_err());
    assert!(validate_root_shrink_final(4, 9).is_err());
    assert!(validate_root_shrink_final(4, 18).is_err());
  }

  #[test]
  fn lazy_formal_proof_verifies_off_lane_and_fails_closed_on_tamper() {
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
    let batch = prove_prepared_with_verify(
      &prover,
      &pool,
      &feed,
      "ixvm",
      &prepared,
      &output,
      &prove_options,
      false,
      2 << 30,
      false,
      None,
    )
    .unwrap();

    // 1. Fresh GPU-style `FormalProof::from_batch` skips GPU-thread `to_bytes()`.
    let lazy = FormalProof::from_batch(ChildKind::Ixvm, batch);
    assert!(lazy.parsed_batch().is_some());
    assert!(lazy.raw.get().is_none());

    // 2. Direct off-lane verification succeeds before serialization.
    grouping
      .verifier()
      .verify_batch(
        "Grouped::run",
        &public_args,
        &output,
        &lazy.parsed_batch().unwrap(),
      )
      .unwrap();

    // 3. First `raw_bytes()` materializes canonical bytes and releases `parsed`.
    let raw = lazy.raw_bytes().unwrap().to_vec();
    assert!(lazy.parsed_batch().is_none());
    assert!(lazy.raw.get().is_some());

    // 4. Reconstructed serialized-only `FormalProof` verifies cleanly and fails
    //    closed on tampered bytes, trailing bytes, or mismatched public args.
    let from_raw = FormalProof::from_raw(ChildKind::Ixvm, raw.clone().into(), lazy.shards);
    assert!(from_raw.parsed_batch().is_none());
    let decoded = aiur::trace::stark::decode_batch_proof(
      from_raw.raw_bytes().unwrap(),
    )
    .unwrap();
    grouping
      .verifier()
      .verify_batch("Grouped::run", &public_args, &output, &decoded)
      .unwrap();

    let mut tampered = raw.clone();
    let mid = tampered.len() / 2;
    tampered[mid] ^= 0xff;
    let tampered_check = aiur::trace::stark::decode_batch_proof(&tampered)
      .map_err(|e| e.to_string())
      .and_then(|b| {
        grouping
          .verifier()
          .verify_batch("Grouped::run", &public_args, &output, &b)
      });
    assert!(tampered_check.is_err(), "tampered proof must fail closed");

    let mut wrong_args = public_args.clone();
    wrong_args[0] = checked.field().decode(&[4]).unwrap()[0];
    assert!(
      grouping
        .verifier()
        .verify_batch("Grouped::run", &wrong_args, &output, &decoded)
        .is_err()
    );
  }

  /// Live multi-trace-shard (`shards >= 2`) Pure `v7` (`mla=4, lfp=8`)
  /// aggregation test for 64-byte `B2M16` `IxVM-A`. Runs only when
  /// `IX_TEST_IXVM_A_ARTIFACT`, `IX_TEST_IXE`, and `IX_TEST_IXES` are set.
  #[test]
  fn ixvm_a_multishard_v7_aggr_live() {
    let (Ok(ixvm_path), Ok(ixe_path), Ok(ixes_path)) = (
      std::env::var("IX_TEST_IXVM_A_ARTIFACT"),
      std::env::var("IX_TEST_IXE"),
      std::env::var("IX_TEST_IXES"),
    ) else {
      return;
    };
    use aggregate_controller::{
      protocol::{ChildKind, allowed_blob},
      statement::{CanonicalTree, ShardSet, Statement, SubjectTree},
      streams::{self, Child, Keys},
    };
    use aiur::trace::stark::{V7Parameters, V7Retention};
    use ixon::{
      Env,
      shard::ShardManifest,
      shard_claim::{inert_users, owned_per_shard, shard_check_env_claim},
      witness::claim_context,
    };
    use rustc_hash::{FxHashMap, FxHashSet};
    use std::path::PathBuf;

    let out_dir = std::env::var("IX_TEST_OUT_DIR").ok().map(PathBuf::from);
    if let Some(ref d) = out_dir {
      std::fs::create_dir_all(d).expect("mkdir IX_TEST_OUT_DIR");
    }

    let env = Env::get_anon_mmap(std::path::Path::new(&ixe_path)).unwrap();
    let manifest =
      ShardManifest::from_bytes(&std::fs::read(&ixes_path).unwrap()).unwrap();
    let ixvm_prog = crate::load_program(std::path::Path::new(&ixvm_path)).unwrap();
    assert!(is_ixvm_a_program(ixvm_prog.checked()), "expected IxVM-A program");

    let blocks_per_shard: Vec<Vec<Address>> =
      manifest.shards.iter().map(|s| s.blocks.clone()).collect();
    let owned_all = owned_per_shard(&env, &blocks_per_shard).unwrap();
    let inert: FxHashSet<Address> = inert_users(&env);
    let ctx = claim_context(&env, true).unwrap();

    // Pick shards 0 and 1 (or first two non-empty shards).
    let mut picked = Vec::new();
    for (i, owned) in owned_all.iter().enumerate() {
      if let Some((claim, frontier)) =
        shard_check_env_claim(&ctx, &env, &inert, owned)
      {
        picked.push((i, owned.clone(), claim, frontier));
        if picked.len() == 2 {
          break;
        }
      }
    }
    assert_eq!(picked.len(), 2, "need at least 2 non-empty shards");

    let pool = record_pool::RecordPool::new(64usize << 30, 1usize << 20);
    let role_maps_cache = Mutex::new(None);
    let mut execs = Vec::new();
    for (idx, owned, claim, frontier) in &picked {
      let res = pool.try_admit().unwrap().unwrap();
      let (claim_bytes, args, rec) = execute_ixvm_claim_record(
        &ixvm_prog,
        ixvm::IXVM_ENTRY,
        None,
        &role_maps_cache,
        &env,
        &inert,
        owned,
        claim,
        &res,
      )
      .expect("execute ixvm-a leaf");
      eprintln!(
        "[ixvm-a-ms] shard {idx}: owned={} consts, frontier={}, insns={}",
        owned.len(),
        frontier.len(),
        rec.instructions
      );
      let mut sorted_owned: Vec<Address> = owned.to_vec();
      sorted_owned.sort();
      sorted_owned.dedup();
      let tree = SubjectTree::canonical(
        sorted_owned.clone(),
        ShardSet::singleton(execs.len(), 2),
      )
      .unwrap();
      let mut sorted_asm = frontier.clone();
      sorted_asm.sort();
      sorted_asm.dedup();
      let asm = CanonicalTree::from_sorted(sorted_asm).unwrap();
      let stmt = Statement::new(ctx.clone(), tree, asm);
      assert_eq!(stmt.claim_bytes, claim_bytes, "statement claim_bytes match");
      execs.push((*idx, stmt, sorted_owned, args, rec, res));
    }

    let mut owners = FxHashMap::default();
    for (slot, (_, _, leaves, _, _, _)) in execs.iter().enumerate() {
      for a in leaves {
        owners.insert(a.clone(), slot);
      }
    }
    let out_stmt =
      Statement::join(&execs[0].1, &execs[1].1, false, &owners).unwrap();

    // Check Pure v7 `has_unsegmented_rom` + 2-trace-shard leaf proving + v7 aggr join + prove!
    if let Ok(aggr_v7_path) = std::env::var("IX_TEST_AGGR_V7_ARTIFACT")
      && !aggr_v7_path.is_empty()
    {
      let ixvm_v7 = V7System::prepare_batch(
        &ixvm_prog,
        V7Parameters::INNER_ARITY16_DEFAULT,
      )
      .unwrap();
      let has_unseg_v7 = ixvm_v7.backend().admission().has_unsegmented_rom;
      eprintln!(
        "[ixvm-a-ms] v7 ixvm-a has_unsegmented_rom={has_unseg_v7}, circuits={}",
        ixvm_v7.circuits()
      );
      let ixvm_v7_vk = ixvm_v7.vk_bytes().unwrap();
      if let Some(ref d) = out_dir {
        std::fs::write(d.join("ixvm-a-v7.vk.bin"), &ixvm_v7_vk).unwrap();
      }
      assert!(
        !has_unseg_v7,
        "64B IxVM-A v7 system must NOT be flagged has_unsegmented_rom"
      );

      let feed = ShardFeed::matching_current().unwrap();
      let v7_shard_max_rows: usize =
        std::env::var("IX_TEST_V7_SHARD_MAX_ROWS")
          .ok()
          .and_then(|s| s.parse().ok())
          .unwrap_or(32_768);
      let mut leaf_v7 = Vec::new();
      for (idx, stmt, _, args, rec, _) in &execs {
        // Force multi-trace-shard v7 leaves (`shard_max_rows`).
        let streamed = ixvm_v7
          .prove_record_streamed(
            rec,
            ixvm::IXVM_ENTRY,
            args,
            &rec.output,
            v7_shard_max_rows,
            V7Retention::Drop,
            Some(&feed),
            true,
          )
          .unwrap();
        let n_shards = streamed.proven.proof.proofs.len();
        eprintln!(
          "[ixvm-a-ms] v7 leaf shard {idx}: trace_shards={n_shards}, prove={:.1}ms, proof={}B",
          streamed.run.proving_seconds * 1000.0,
          streamed.proven.proof_bytes.len()
        );
        assert!(n_shards >= 2, "expected multi-shard v7 leaf, got {n_shards}");
        let claim = ixvm_v7
          .backend()
          .claim(ixvm::IXVM_ENTRY, args, &rec.output)
          .unwrap();
        let claims_bytes = stark_verifier::claims_bytes(&[claim]);
        if *idx == 0
          && let Some(ref d) = out_dir
          && let Some(ref env_bytes) = streamed.proven.envelope_bytes
        {
          std::fs::write(d.join("v7_leaf0_claims.bin"), &claims_bytes).unwrap();
          std::fs::write(d.join("v7_leaf0_envelope.bin"), env_bytes).unwrap();
        }
        leaf_v7.push((stmt, streamed.proven.proof_bytes, claims_bytes));
      }

      let aggr_v7_prog =
        crate::load_program(std::path::Path::new(&aggr_v7_path)).unwrap();
      let aggr_v7 = V7System::prepare_batch(
        &aggr_v7_prog,
        V7Parameters::INNER_ARITY16_DEFAULT,
      )
      .unwrap();
      let aggr_v7_vk = aggr_v7.vk_bytes().unwrap();
      let mode =
        select_ixvm_vk_mode(&ixvm_v7_vk, aggr_v7_prog.fixed_ixvm_key()).unwrap();
      let allowed = allowed_blob(&ixvm_v7_vk, 0, &aggr_v7_vk, 0);
      let keys =
        Keys { allowed: &allowed, ixvm: &ixvm_v7_vk, aggr: &aggr_v7_vk };
      let c0 = Child {
        kind: ChildKind::Ixvm,
        statement: leaf_v7[0].0,
        proof: &leaf_v7[0].1,
        claims: &leaf_v7[0].2,
      };
      let c1 = Child {
        kind: ChildKind::Ixvm,
        statement: leaf_v7[1].0,
        proof: &leaf_v7[1].1,
        claims: &leaf_v7[1].2,
      };
      let streams = streams::pair_with_mode(
        keys, mode, 2, c0, c1, &out_stmt, false, &owners,
      )
      .unwrap();
      let mut builder =
        AdviceBuilder::new(aggr_v7_prog.checked().field()).unwrap();
      for (ch, key, payload) in streams.entries() {
        builder.push_bytes(*ch, key, payload).unwrap();
      }
      let advice = builder.finish();
      let arg_words =
        stark_verifier::v7::v7_aggr_args(&allowed, &out_stmt.claim_bytes);
      let args = aggr_v7_prog.checked().field().decode(&arg_words).unwrap();
      let hints =
        stark_verifier::prepare_advice(aggr_v7_prog.checked(), &advice)
          .unwrap();
      let res = pool.try_admit().unwrap().unwrap();
      let t_exec = Instant::now();
      let (rec, exec_name) = aggr_v7_prog.executor().execute(
        &hints,
        stark_verifier::v7::V7_AGGR_ENTRY,
        args.clone(),
        &res,
      );
      let rec = rec.expect("v7 in-circuit aggr MUST accept multi-shard IxVM-A leaves");
      eprintln!(
        "[ixvm-a-ms] v7 aggr join (mode={mode:?}, exec={exec_name}) EXECUTED OK in {:.1}ms, insns={}",
        t_exec.elapsed().as_secs_f64() * 1000.0,
        rec.instructions
      );

      if std::env::var("IX_TEST_PROVE_V7_JOIN").as_deref() == Ok("1") {
        let streamed = aggr_v7
          .prove_record_streamed(
            &rec,
            stark_verifier::v7::V7_AGGR_ENTRY,
            &args,
            &rec.output,
            4_194_304,
            V7Retention::Drop,
            Some(&feed),
            true,
          )
          .unwrap();
        let env_bytes = streamed.proven.envelope_bytes.as_ref().unwrap();
        aggr_v7
          .verify_envelope(
            stark_verifier::v7::V7_AGGR_ENTRY,
            &args,
            &rec.output,
            env_bytes,
          )
          .expect("v7 join envelope native verify");
        let join_claim = aggr_v7
          .backend()
          .claim(stark_verifier::v7::V7_AGGR_ENTRY, &args, &rec.output)
          .unwrap();
        let join_claims_bytes = stark_verifier::claims_bytes(&[join_claim]);
        eprintln!(
          "[ixvm-a-ms] v7 aggr join PROVED & VERIFIED: trace_shards={}, prove={:.1}ms, env={}B",
          streamed.proven.proof.proofs.len(),
          streamed.run.proving_seconds * 1000.0,
          env_bytes.len()
        );
        if let Some(ref d) = out_dir {
          std::fs::write(d.join("v7_join_aggr.vk.bin"), &aggr_v7_vk).unwrap();
          std::fs::write(d.join("v7_join_claims.bin"), &join_claims_bytes)
            .unwrap();
          std::fs::write(d.join("v7_join_envelope.bin"), env_bytes).unwrap();
        }
      }
    }
  }

  #[test]
  fn parse_quad_joins_env_and_non_quad_program_detection() {
    assert_eq!(parse_quad_joins_env(None).unwrap(), None);
    assert_eq!(parse_quad_joins_env(Some("")).unwrap(), None);
    assert_eq!(
      parse_quad_joins_env(Some("off")).unwrap(),
      Some(QuadJoinMode::Off)
    );
    assert_eq!(
      parse_quad_joins_env(Some("HYBRID")).unwrap(),
      Some(QuadJoinMode::Hybrid)
    );
    assert_eq!(
      parse_quad_joins_env(Some(" full ")).unwrap(),
      Some(QuadJoinMode::Full)
    );
    assert!(parse_quad_joins_env(Some("invalid")).is_err());

    let prog = crate::load_program(Path::new(GROUPING_FIXTURE)).unwrap();
    assert!(!prog.supports_quad_joins());
  }
}

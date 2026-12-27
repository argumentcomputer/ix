//! Rust-owned programs, proving systems and the per-command registry that
//! shares them.
//!
//! A [`Program`] is one checked application revision: its bytecode, trace
//! artifact, trace plan and executor. A [`System`] adds explicit STARK
//! parameters and the device-independent verification data derived from
//! them: the verifying backend and key. Proving backends on a device belong
//! to a lane and are built from a system by [`System::prover`].
//!
//! Plans and backends read their program through [`aiur::shared::Shared`]:
//! a handle holds them with owned `Arc`s, so nothing borrows across calls
//! and the backing data is released with the last handle.
use std::{
  collections::HashMap,
  sync::{
    Arc, Mutex,
    atomic::{AtomicUsize, Ordering},
  },
  time::Instant,
};

use aiur::trace::{
  TraceArtifact, TracePlan,
  stark::{Backend, BatchProof, LookupGroupPolicy, Parameters},
};
use multi_stark::{p3_field::PrimeField64, types::Val};

use crate::{Field, executor::Executor};

static PROGRAMS: AtomicUsize = AtomicUsize::new(0);
static PLANS: AtomicUsize = AtomicUsize::new(0);
static SYSTEMS: AtomicUsize = AtomicUsize::new(0);
static PROVERS: AtomicUsize = AtomicUsize::new(0);

/// How many objects this process has constructed, for checking that repeated
/// operations reuse their handles.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counters {
  /// Programs checked from an artifact.
  pub programs: usize,
  /// Trace plans built from a program.
  pub plans: usize,
  /// Systems prepared: verifying backends and keys.
  pub systems: usize,
  /// Proving backends built for a lane or a single-claim scope.
  pub provers: usize,
}

pub fn counters() -> Counters {
  Counters {
    programs: PROGRAMS.load(Ordering::Relaxed),
    plans: PLANS.load(Ordering::Relaxed),
    systems: SYSTEMS.load(Ordering::Relaxed),
    provers: PROVERS.load(Ordering::Relaxed),
  }
}

type CheckedProgram = crate::Program;
type Plan = TracePlan<'static, Field>;
pub(crate) type Prover = Backend<'static, 'static, Field>;

struct ProgramInner {
  checked: Arc<CheckedProgram>,
  trace: TraceArtifact,
  plan: Mutex<Option<Arc<Plan>>>,
  executor: Executor,
  deferred_checks: Option<usize>,
  identity: [u8; 32],
  advice: Option<Arc<aiur::Program>>,
  prepared_advice:
    Option<Arc<aiur::library::ixcc::PreparedAdviceProgram<Field>>>,
  final_trie_locator: Option<Arc<crate::lazy_assumed::FinalTrieLocator>>,
  fixed_ixvm_key: Option<crate::fixed_ixvm_key::FixedIxvmKeyInfo>,
  row_cap: Option<u64>,
}

/// A checked program with its trace artifact. Cloning shares it.
#[derive(Clone)]
pub struct Program(Arc<ProgramInner>);

impl Program {
  /// Check `program` against the Goldilocks field, have its execution
  /// record the call heights the trace's depth circuits read and, in CUDA
  /// builds with `AIUR_RECORD_REFS=1`, the row references device
  /// population gathers per shard ([`aiur::refs`]), check its
  /// trace artifact by building the trace plan, and select its executor.
  /// The handle exists only once all of that succeeded. Its identity is the
  /// BLAKE3 digest of the artifact it was decoded from
  /// ([`aiur::artifact::Digest`]); programs with the same identity are
  /// interchangeable.
  pub fn new(
    program: aiur::Program,
    trace: TraceArtifact,
    identity: aiur::artifact::Digest,
  ) -> Result<Self, String> {
    Self::new_with_checks(program, trace, identity, false)
  }

  /// Enable deferred equality checks on the execution copy before dead code
  /// elimination. Keep the original artifact identity and trace. A native
  /// executor generated for the original code may omit these checks.
  pub(crate) fn new_with_checks(
    mut program: aiur::Program,
    trace: TraceArtifact,
    identity: aiur::artifact::Digest,
    enforce: bool,
  ) -> Result<Self, String> {
    let deferred_checks =
      enforce.then(|| program.enforce_deferred_assertions());
    let identity = identity.0;
    let mut checked = program.check_field::<Val>()?;
    checked.track_depth(&trace)?;
    #[cfg(feature = "cuda")]
    if std::env::var("AIUR_RECORD_REFS").as_deref() == Ok("1") {
      checked.record_refs(|_| true, &aiur::trace::lookup_aliases(&trace));
    }
    let checked = Arc::new(checked);
    let plan = Arc::new(TracePlan::new(Arc::clone(&checked), trace.clone())?);
    PLANS.fetch_add(1, Ordering::Relaxed);
    let executor =
      if enforce { Executor::Interpreter } else { Executor::select(&checked)? };
    let final_trie_locator =
      crate::lazy_assumed::FinalTrieLocator::locate(&checked).map(Arc::new);
    let fixed_ixvm_key =
      crate::fixed_ixvm_key::FixedIxvmKeyInfo::detect(checked.program())?;
    PROGRAMS.fetch_add(1, Ordering::Relaxed);
    Ok(Self(Arc::new(ProgramInner {
      checked,
      trace,
      plan: Mutex::new(Some(plan)),
      executor,
      deferred_checks,
      identity,
      advice: None,
      prepared_advice: None,
      final_trie_locator,
      fixed_ixvm_key,
      row_cap: None,
    })))
  }

  /// Optional pre-guess `ixcc-aiur --advice-out` program answering
  /// `"ixcc.guess.*"` channels for compiled circuits.
  pub fn advice(&self) -> Option<&aiur::Program> {
    self.0.advice.as_deref()
  }

  /// Pre-checked and U8-map-validated [`PreparedAdviceProgram`] shared across
  /// all shards/claims so `advice.ixa` is never re-checked per shard.
  pub fn prepared_advice(
    &self,
  ) -> Option<&aiur::library::ixcc::PreparedAdviceProgram<Field>> {
    self.0.prepared_advice.as_deref()
  }

  /// Cached structural locator for compiled `IxCK`'s `KeyTrie.find?` tables
  /// (`None` for hand-written `IxVM`, recursive verifier, and aggregation).
  pub(crate) fn final_trie_locator(
    &self,
  ) -> Option<&crate::lazy_assumed::FinalTrieLocator> {
    self.0.final_trie_locator.as_deref()
  }

  /// Fixed-`kind=0` `IxVM` verifying-key metadata when this program was
  /// compiled with `MultiStark.FixedIxvmKey` (`None` for dynamic-VK
  /// aggregation and other programs).
  pub fn fixed_ixvm_key(
    &self,
  ) -> Option<&crate::fixed_ixvm_key::FixedIxvmKeyInfo> {
    self.0.fixed_ixvm_key.as_ref()
  }

  /// Whether this checked program exports Protocol `v7` `k = 4` quad-arity
  /// aggregation functions (`AggregationV7::aggr_quad_v7` Shape 19 and
  /// `AggregationV7::aggr_quad_structural_v7` Shape 20).
  pub fn supports_quad_joins(&self) -> bool {
    let functions = &self.0.checked.program().functions;
    let has_flat =
      functions.iter().any(|f| f.name == "AggregationV7::aggr_quad_v7");
    let has_structural = functions
      .iter()
      .any(|f| f.name == "AggregationV7::aggr_quad_structural_v7");
    has_flat && has_structural
  }

  /// Optional `S8-04` compiled-IxVM logical row cap verified from an
  /// `ixcc-aiur-pin/1` pin at load time (`None` defaults to `2^39` at verify).
  pub fn row_cap(&self) -> Option<u64> {
    self.0.row_cap
  }

  /// Attach a validated `S8-04` compiled-IxVM row cap (`1..=2^39`) to this
  /// handle, sharing the checked program, trace plan, and advice.
  pub fn with_row_cap(&self, row_cap: Option<u64>) -> Result<Self, String> {
    if let Some(cap) = row_cap
      && (cap == 0 || cap > ixvm::pin::GOLDILOCKS_MAX_ROW_CAP)
    {
      return Err(format!(
        "S8-04 row_cap {cap} out of valid Goldilocks range 1..={}",
        ixvm::pin::GOLDILOCKS_MAX_ROW_CAP
      ));
    }
    let plan = self.plan()?;
    Ok(Self(Arc::new(ProgramInner {
      checked: Arc::clone(&self.0.checked),
      trace: self.0.trace.clone(),
      plan: Mutex::new(Some(plan)),
      executor: self.0.executor,
      deferred_checks: self.0.deferred_checks,
      identity: self.0.identity,
      advice: self.0.advice.clone(),
      prepared_advice: self.0.prepared_advice.clone(),
      final_trie_locator: self.0.final_trie_locator.clone(),
      fixed_ixvm_key: self.0.fixed_ixvm_key.clone(),
      row_cap,
    })))
  }

  /// Attach an optional `S8-04` row cap, keeping the tighter bound if this
  /// handle already carries one (e.g. from `IX_AIUR_PIN`). Validates any
  /// `Some(cap)` is within `1..=2^39` before merging.
  pub fn with_tighter_row_cap(
    &self,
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
    let effective = match (self.0.row_cap, row_cap) {
      (Some(a), Some(b)) => Some(a.min(b)),
      (a, b) => a.or(b),
    };
    self.with_row_cap(effective)
  }

  /// Attach a pre-guess `ixcc-aiur --advice-out` program to this handle,
  /// validating its field modulus and `"ixcc.guess.*"` channel bindings
  /// immediately. Shares the underlying checked program and trace plan.
  pub fn with_advice(&self, advice: aiur::Program) -> Result<Self, String> {
    let checked_adv = advice.clone().check_field::<Val>()?;
    let prepared_advice =
      Arc::new(aiur::library::ixcc::PreparedAdviceProgram::prepare(
        &self.0.checked,
        checked_adv,
      )?);
    let mut probe = aiur::hints::HintChannels::new();
    prepared_advice.register_into(&mut probe, None)?;
    let plan = self.plan()?;
    Ok(Self(Arc::new(ProgramInner {
      checked: Arc::clone(&self.0.checked),
      trace: self.0.trace.clone(),
      plan: Mutex::new(Some(plan)),
      executor: self.0.executor,
      deferred_checks: self.0.deferred_checks,
      identity: self.0.identity,
      advice: Some(Arc::new(advice)),
      prepared_advice: Some(prepared_advice),
      final_trie_locator: self.0.final_trie_locator.clone(),
      fixed_ixvm_key: self.0.fixed_ixvm_key.clone(),
      row_cap: self.0.row_cap,
    })))
  }

  /// Load a pre-guess `ixcc-aiur --advice-out` artifact from `path` and attach
  /// it via [`Self::with_advice`].
  pub fn with_advice_path(
    &self,
    path: &std::path::Path,
  ) -> Result<Self, String> {
    let (advice, _) = ixvm::load_advice_program(path)?;
    self.with_advice(advice)
  }

  pub fn checked(&self) -> &CheckedProgram {
    &self.0.checked
  }

  pub fn trace(&self) -> &TraceArtifact {
    &self.0.trace
  }

  pub fn identity(&self) -> &[u8; 32] {
    &self.0.identity
  }

  pub(crate) fn deferred_checks(&self) -> Option<usize> {
    self.0.deferred_checks
  }

  pub(crate) fn executor(&self) -> Executor {
    self.0.executor
  }

  /// The executor this program runs on: `interpreter`, or the name of the
  /// linked native executor generated from exactly this program.
  pub fn executor_name(&self) -> &'static str {
    self.0.executor.name()
  }

  /// The fingerprint a native executor generated from this program carries.
  pub fn native_fingerprint(&self) -> &str {
    self.0.checked.native_fingerprint()
  }

  /// The trace plan, built on first use and shared afterwards.
  pub fn plan(&self) -> Result<Arc<Plan>, String> {
    let mut slot = self
      .0
      .plan
      .lock()
      .map_err(|e| format!("trace plan lock poisoned: {e}"))?;
    if let Some(plan) = &*slot {
      return Ok(Arc::clone(plan));
    }
    let plan = Arc::new(TracePlan::new(
      Arc::clone(&self.0.checked),
      self.0.trace.clone(),
    )?);
    PLANS.fetch_add(1, Ordering::Relaxed);
    *slot = Some(Arc::clone(&plan));
    Ok(plan)
  }

  /// The first entry point's name.
  pub fn first_entry(&self) -> Result<&str, String> {
    Ok(
      &self
        .0
        .checked
        .program()
        .entries
        .first()
        .ok_or("program has no entrypoint")?
        .name,
    )
  }
}

/// The STARK parameters a system is prepared for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ProtocolParameters {
  pub log_blowup: usize,
  pub num_queries: usize,
  pub commit_proof_of_work_bits: usize,
  pub query_proof_of_work_bits: usize,
}

impl Default for ProtocolParameters {
  fn default() -> Self {
    Parameters::default().into()
  }
}

impl From<ProtocolParameters> for Parameters {
  fn from(p: ProtocolParameters) -> Self {
    Self {
      log_blowup: p.log_blowup,
      num_queries: p.num_queries,
      commit_proof_of_work_bits: p.commit_proof_of_work_bits,
      query_proof_of_work_bits: p.query_proof_of_work_bits,
    }
  }
}

impl From<Parameters> for ProtocolParameters {
  fn from(p: Parameters) -> Self {
    Self {
      log_blowup: p.log_blowup,
      num_queries: p.num_queries,
      commit_proof_of_work_bits: p.commit_proof_of_work_bits,
      query_proof_of_work_bits: p.query_proof_of_work_bits,
    }
  }
}

struct SystemInner {
  program: Program,
  parameters: ProtocolParameters,
  verifier: Prover,
  key: Vec<u8>,
  row_weights: Vec<u64>,
}

/// A program under explicit STARK parameters with its verifying backend and
/// key. Verification needs no CUDA context. Cloning shares it.
#[derive(Clone)]
pub struct System(Arc<SystemInner>);

/// How claims address a system: its verifying key, the entry's function
/// index and the call channel.
pub struct Identity {
  pub key: Vec<u8>,
  pub function_index: u64,
  pub call_channel: u64,
}

impl System {
  pub fn prepare(
    program: &Program,
    parameters: ProtocolParameters,
  ) -> Result<Self, String> {
    Self::prepare_with_lookup_group_policy(
      program,
      parameters,
      LookupGroupPolicy::FftDominance,
    )
  }

  /// Like [`Self::prepare`], selecting an explicit [`LookupGroupPolicy`]
  /// (changing the policy changes circuit lookup grouping and verifying keys).
  pub fn prepare_with_lookup_group_policy(
    program: &Program,
    parameters: ProtocolParameters,
    lookup_group_policy: LookupGroupPolicy,
  ) -> Result<Self, String> {
    let t_prepare = Instant::now();
    let plan = program.plan()?;
    let verifier = Backend::for_batch_verification_with_lookup_group_policy(
      plan,
      parameters.into(),
      lookup_group_policy,
    )?;
    let key = verifier.verifying_key_bytes()?;
    let row_weights = verifier.admission().row_weights.clone();
    SYSTEMS.fetch_add(1, Ordering::Relaxed);
    let entry = program.first_entry().unwrap_or("<unknown>");
    eprintln!(
      "[prover] prepare {entry}: {} circuits in {:.1}ms",
      verifier.system().circuits.len(),
      t_prepare.elapsed().as_secs_f64() * 1_000.0,
    );
    Ok(Self(Arc::new(SystemInner {
      program: program.clone(),
      parameters,
      verifier,
      key,
      row_weights,
    })))
  }

  pub fn program(&self) -> &Program {
    &self.0.program
  }

  /// Fixed-`kind=0` `IxVM` verifying-key metadata when this system's program
  /// was compiled with `MultiStark.FixedIxvmKey`.
  pub fn fixed_ixvm_key(
    &self,
  ) -> Option<&crate::fixed_ixvm_key::FixedIxvmKeyInfo> {
    self.0.program.fixed_ixvm_key()
  }

  pub fn parameters(&self) -> ProtocolParameters {
    self.0.parameters
  }

  pub fn key(&self) -> &[u8] {
    &self.0.key
  }

  pub(crate) fn verifier(&self) -> &Prover {
    &self.0.verifier
  }

  pub(crate) fn row_weights(&self) -> &[u64] {
    &self.0.row_weights
  }

  /// The identity of `entry`'s claims, from a claim over zero arguments.
  pub fn identity(
    &self,
    entry: &str,
    arity: usize,
  ) -> Result<Identity, String> {
    let claim =
      self.0.verifier.claim(entry, &vec![Val::default(); arity], &[])?;
    let [call_channel, function_index, ..] = claim[..] else {
      return Err("claim lacks its call namespace".into());
    };
    Ok(Identity {
      key: self.0.key.clone(),
      function_index: function_index.as_canonical_u64(),
      call_channel: call_channel.as_canonical_u64(),
    })
  }

  /// Enforce this system's `S8-04` weighted trace row cap
  /// (`program.row_cap()`, defaulting to `GOLDILOCKS_MAX_ROW_CAP = 2^39`) on
  /// `proof`. Returns the `C6`-weighted shard trace row sum on success.
  pub fn check_proof_row_cap(
    &self,
    proof: &BatchProof,
  ) -> Result<u128, String> {
    ixvm::pin::check_proof_row_cap_weighted(
      &self.0.row_weights,
      proof,
      self.0.program.row_cap(),
    )
  }

  /// Verify the raw batch proof `bytes` of `entry(args)` on the CPU. The
  /// bytes must be the proof's canonical encoding. Enforces `program.row_cap()`
  /// (or `2^39` when unset) against `C6`-weighted shard trace rows before
  /// accepting. Returns the shard count.
  pub fn verify(
    &self,
    entry: &str,
    args: &[u64],
    bytes: &[u8],
  ) -> Result<usize, String> {
    use aiur::field::FieldBackend;
    let args = self.0.program.checked().field().decode(args)?;
    let proof = aiur::trace::stark::decode_batch_proof(bytes)
      .map_err(|e| e.to_string())?;
    if proof.to_bytes().map_err(|e| e.to_string())? != bytes {
      return Err("noncanonical or trailing proof bytes".into());
    }
    self.check_proof_row_cap(&proof)?;
    self.0.verifier.verify_batch(entry, &args, &[], &proof)?;
    Ok(proof.proofs.len())
  }

  /// A proving backend on `device` (the CPU for `None`) whose key must equal
  /// the system's. Each lane or single-claim scope owns its own, reusing the
  /// compiled constraint graphs and lookup plans prepared on this system.
  pub fn prover(&self, device: Option<i32>) -> Result<Prover, String> {
    let t_prover = Instant::now();
    let prover = self.0.verifier.to_prover_on_device(device)?;
    PROVERS.fetch_add(1, Ordering::Relaxed);
    if prover.verifying_key_bytes()? != self.0.key {
      return Err("the proving key differs from the system's".into());
    }
    let entry = self.0.program.first_entry().unwrap_or("<unknown>");
    eprintln!(
      "[prover] prover_init {entry} (device={device:?}): {} circuits in {:.1}ms",
      prover.system().circuits.len(),
      t_prover.elapsed().as_secs_f64() * 1_000.0,
    );
    Ok(prover)
  }

  /// Like [`Self::prover`], overriding the FRI parameters while keeping the
  /// system's commitment parameters (`log_blowup`, `cap_height`) and compiled
  /// circuits intact (e.g. compact 8-ary `lb=2` normalized roots). Enforces
  /// [`stark_key::security::check_with_shape`].
  pub fn prover_with_fri(
    &self,
    fri: multi_stark::types::FriParameters,
    shape: stark_key::security::ShapeLimits,
    device: Option<i32>,
  ) -> Result<Prover, String> {
    let t_prover = Instant::now();
    let prover =
      self.0.verifier.to_prover_on_device_with_fri(fri, Some(shape), device)?;
    PROVERS.fetch_add(1, Ordering::Relaxed);
    let expected_key =
      self.0.verifier.verifying_key_bytes_with_fri(fri, shape)?;
    if prover.verifying_key_bytes()? != expected_key {
      return Err(
        "the FRI-overridden proving key differs from the verifier's".into(),
      );
    }
    let entry = self.0.program.first_entry().unwrap_or("<unknown>");
    eprintln!(
      "[prover] prover_init {entry} (device={device:?}, mla={}, q={}, qpow={}): {} circuits in {:.1}ms",
      fri.max_log_arity,
      fri.num_queries,
      fri.query_proof_of_work_bits,
      prover.system().circuits.len(),
      t_prover.elapsed().as_secs_f64() * 1_000.0,
    );
    Ok(prover)
  }
}

/// One entry, initialized once even when requested concurrently.
type Slot<T> = Arc<Mutex<Option<T>>>;
type SystemKey = ([u8; 32], ProtocolParameters, Option<u64>, LookupGroupPolicy);

fn slot<K: std::hash::Hash + Eq, T>(
  map: &Mutex<HashMap<K, Slot<T>>>,
  key: K,
) -> Result<Slot<T>, String> {
  let mut map =
    map.lock().map_err(|e| format!("registry lock poisoned: {e}"))?;
  Ok(Arc::clone(map.entry(key).or_default()))
}

fn get_or_init<T: Clone>(
  slot: &Slot<T>,
  init: impl FnOnce() -> Result<T, String>,
) -> Result<T, String> {
  let mut value =
    slot.lock().map_err(|e| format!("registry entry lock poisoned: {e}"))?;
  if let Some(value) = &*value {
    return Ok(value.clone());
  }
  let made = init()?;
  *value = Some(made.clone());
  Ok(made)
}

/// The programs and systems one command selected. Each is constructed once;
/// concurrent requests for the same entry wait for the first. A failed
/// construction leaves the entry empty. The registry belongs to the command
/// that created it and is released with it.
#[derive(Default)]
pub struct Registry {
  programs: Mutex<HashMap<String, Slot<Program>>>,
  systems: Mutex<HashMap<SystemKey, Slot<System>>>,
}

impl Registry {
  /// The program registered under `key`, made by `make` the first time.
  pub fn program(
    &self,
    key: &str,
    make: impl FnOnce() -> Result<Program, String>,
  ) -> Result<Program, String> {
    get_or_init(&slot(&self.programs, key.to_owned())?, make)
  }

  /// `program` under `parameters` with the default `FftDominance` lookup
  /// grouping policy.
  pub fn system(
    &self,
    program: &Program,
    parameters: ProtocolParameters,
  ) -> Result<System, String> {
    self.system_with_lookup_group_policy(
      program,
      parameters,
      LookupGroupPolicy::FftDominance,
    )
  }

  /// `program` under `parameters` with `LookupGroupPolicy::FriAware`.
  pub fn system_fri_aware(
    &self,
    program: &Program,
    parameters: ProtocolParameters,
  ) -> Result<System, String> {
    self.system_with_lookup_group_policy(
      program,
      parameters,
      LookupGroupPolicy::FriAware,
    )
  }

  /// `program` under `parameters` with an explicit [`LookupGroupPolicy`].
  pub fn system_with_lookup_group_policy(
    &self,
    program: &Program,
    parameters: ProtocolParameters,
    policy: LookupGroupPolicy,
  ) -> Result<System, String> {
    let entry = slot(
      &self.systems,
      (*program.identity(), parameters, program.row_cap(), policy),
    )?;
    get_or_init(&entry, || {
      System::prepare_with_lookup_group_policy(program, parameters, policy)
    })
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn registry_entries_initialize_once_and_retry_after_failure() {
    let entry: Slot<usize> = Arc::default();
    let made = AtomicUsize::new(0);
    std::thread::scope(|scope| {
      for _ in 0..8 {
        scope.spawn(|| {
          let value = get_or_init(&entry, || {
            std::thread::sleep(std::time::Duration::from_millis(20));
            Ok(made.fetch_add(1, Ordering::SeqCst) + 41)
          })
          .unwrap();
          assert_eq!(value, 41);
        });
      }
    });
    assert_eq!(made.load(Ordering::SeqCst), 1);
    let failing: Slot<usize> = Arc::default();
    assert!(get_or_init(&failing, || Err("no".into())).is_err());
    assert_eq!(get_or_init(&failing, || Ok(7)).unwrap(), 7);
    let map: Mutex<HashMap<String, Slot<u8>>> = Mutex::default();
    let a = slot(&map, "a".to_owned()).unwrap();
    let b = slot(&map, "a".to_owned()).unwrap();
    assert!(Arc::ptr_eq(&a, &b));
  }
}

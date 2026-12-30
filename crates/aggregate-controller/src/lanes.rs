//! Shared CPU preparation feeding one resident prover per GPU.
//!
//! Claims and ready joins execute through one bounded queue. Prepared
//! records go to the next available GPU, draining prepared claims ahead of
//! joins while claims remain so large host records release promptly without
//! idling the GPU when tail claims are still executing. When a GPU lane
//! switches between `Ixvm` claims and `Aggr` joins/roots, it releases retained
//! device memory (`Backend::release_device_memory`) before switching arenas.
//!
//! By default (`exec_jobs == 0`), concurrent executors per GPU are capped at
//! [`ixon::shard::EXECUTIONS_PER_GPU`] (`3`). An execution starts only when
//! both the record pool admits it (as the fixed three-per-GPU policy did up to
//! that count, and beyond it by its predicted record in `admission`, keeping
//! one record share free for executions that outgrow their predictions) and
//! the live OS `VmRSS` admission guard (`rss_admits`) confirms `VmRSS +
//! prediction <= host_limit` (bypassing only when zero records are in flight
//! across executors, prepared queues, and prover lanes to prevent deadlock,
//! and skipping synthetic sub-1 GiB test budgets). Record
//! reservations follow their storage through both proving rounds. Under memory
//! pressure executions wait for capacity; mutual blocking cancels the youngest
//! waiter so the selected execution can finish.

pub(crate) mod admission;
mod checkpoint;
mod limits;
mod memory_trace;
mod queue;
use admission::{
  AdmissionStats, Basis, Prediction, admission_buffer_ratio_from_env,
  aggregation_prediction, claim_prediction_with_factor, overshoot_buffer,
  scale_prediction,
};
use limits::HostBudget;
use queue::WorkQueue;

pub use limits::cell_workspace;

use std::cmp::Reverse;
use std::collections::{BTreeSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{
  Arc, Condvar, Mutex,
  atomic::{AtomicBool, Ordering},
  mpsc,
};
use std::thread;
use std::time::{Duration, Instant};

use ix_common::address::Address;
use ixon::Proof as IxonProof;
use ixon::shard::{ShardManifest, static_block_profile};
use rayon::prelude::*;
use record_pool::{PoolStats, ProverBudget, RecordPool, RecordReservation};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::backend::{
  Backend, BackendSlot, Identity, PrepareFailure, ProvenAggregate, ProvenClaim,
  Run,
};
use crate::discharge::{
  BindingProof, BindingSource, DischargeOutcome, discharge_unverified,
  load_binding, verify_and_persist_discharge,
};
use crate::plan::{
  FoldPolicy, PlanChildren, PlanOp, SlotSpec, build_specs,
  reshape_top_levels_by_cost,
};
use crate::prepare::{PreparedRun, prepare_run, validate_root_statement};
use crate::protocol::ChildKind;
use crate::store::{
  decode_wrapper, index_claim, load_cached, persist_cached,
  persist_cached_claim, persist_wrapper, read_store, resolve_cache_root,
  resolve_store_dir, write_store,
};
use crate::{format_gib, panic_text};

pub struct Config {
  pub lanes: usize,
  /// Process-wide host budget in bytes across all lanes; 0 uses
  /// [`record_pool::host::default_budget`].
  pub max_ram_bytes: usize,
  /// A cap on executions per GPU, combined into one process-wide pool of
  /// executor threads; `0` defaults to `(cores / lanes).max(1)` capped at
  /// [`ixon::shard::EXECUTIONS_PER_GPU`] (`3`) per GPU. Predicted memory
  /// admission and the live OS `VmRSS` guard further bound how many run at
  /// once.
  pub exec_jobs: usize,
  pub fold: FoldPolicy,
  /// Reuse and publish verified aggregate proofs in the aggregate cache.
  pub use_cache: bool,
  /// Reuse and publish claim proofs in the shard-proof index.
  pub use_index: bool,
  /// Bypass persisted proofs while publishing newly verified replacements,
  /// and start from the given partition instead of a checkpointed
  /// refinement of it (a refinement this run makes is still checkpointed).
  pub fresh: bool,
  pub out_manifest: Option<PathBuf>,
  /// The content-addressed store; `None` is `IX_STORE_DIR` or `~/.ix/store`.
  pub store_dir: Option<PathBuf>,
  /// The aggregate cache, shard-proof index and refined manifests; `None`
  /// is `AIUR_LANES_CACHE_DIR`, `IX_CACHE_DIR`, `<store>/.cache` when a
  /// custom store is active, or `~/.ix/cache`.
  pub cache_root: Option<PathBuf>,
  /// Prove claims only: no joins and no root; the run ends when every
  /// selected claim is proven, and returns one `id address` line per claim.
  pub claims_only: bool,
  /// The manifest claims to prove, by shard id, with `claims_only`; the
  /// parts of a selected claim that is bisected stay selected. `None`
  /// selects every claim.
  pub select: Option<Vec<u32>>,
  /// Claims assume their role binding meets the specifications instead of
  /// validating it.
  pub assume_binding: bool,
  /// The store address of a proof of the environment's `Binding` claim.
  /// The claims then assume their binding (as with `assume_binding`), and
  /// the root discharges that assumption before it is wrapped.
  pub binding_proof: Option<Address>,
}

impl Config {
  /// Legacy's GPU pipeline: direct joins, both caches, default paths.
  pub fn new(
    lanes: usize,
    max_ram_bytes: usize,
    exec_jobs: usize,
    structural_above: usize,
  ) -> Self {
    Self {
      lanes,
      max_ram_bytes,
      exec_jobs,
      fold: FoldPolicy {
        structural_above,
        direct_joins: true,
        quad_joins: None,
      },
      use_cache: true,
      use_index: true,
      fresh: false,
      out_manifest: None,
      store_dir: None,
      cache_root: None,
      claims_only: false,
      select: None,
      assume_binding: false,
      binding_proof: None,
    }
  }

  fn store_dir(&self) -> Result<PathBuf, String> {
    resolve_store_dir(self.store_dir.as_deref())
  }

  fn cache_root(&self) -> Result<PathBuf, String> {
    resolve_cache_root(self.cache_root.as_deref(), self.store_dir.as_deref())
  }
}

/// The default ceiling on one execution record's counted bytes: large
/// enough that any single constant of the environments proven so far
/// executes as one claim, small enough that one record cannot take most
/// of a four-lane pool. A claim over it is bisected rather than executed.
/// `AIUR_RECORD_MAX_BYTES` overrides it.
const DEFAULT_RECORD_MAX_BYTES: usize = 128 << 30;

enum PassOutcome {
  Complete { root: String, unproven: usize },
  Refine(Vec<u32>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Work {
  Claim(usize),
  Join(usize),
  Root,
}

struct Prep<B: Backend> {
  work: Work,
  children: Vec<Arc<BackendSlot<B>>>,
  reservation: RecordReservation,
}

/// A prepared host record consumed by whichever GPU becomes available.
enum Item<B: Backend> {
  Claim { shard: usize, record: B::ClaimRecord },
  Join { slot: usize, staged: Box<B::Staged> },
  Root { slot: usize, staged: Box<B::Staged> },
}

impl<B: Backend> Item<B> {
  fn work(&self) -> Work {
    match self {
      Self::Claim { shard, .. } => Work::Claim(*shard),
      Self::Join { slot, .. } => Work::Join(*slot),
      Self::Root { .. } => Work::Root,
    }
  }
}

enum Event<S> {
  ExecutionStarted {
    executor: usize,
    work: Work,
  },
  Prepared {
    executor: usize,
    work: Work,
    record_bytes: usize,
    secs: f64,
  },
  PrepAvailable,
  PrepFailed {
    executor: usize,
    work: Work,
    failure: PrepareFailure,
    secs: f64,
  },
  Proving {
    worker: usize,
    work: Work,
  },
  ProveFinished {
    worker: usize,
  },
  Proven {
    worker: usize,
    work: Work,
    result: Result<Arc<S>, String>,
    secs: f64,
  },
  RootProven {
    worker: usize,
    result: Result<String, String>,
  },
}

type BackendEvent<B> = Event<BackendSlot<B>>;

struct TrimState {
  pending: bool,
  closed: bool,
  trims: usize,
  total_secs: f64,
}

/// Runs `ix_common::release_host_memory()` off the GPU proving lane thread,
/// coalescing back-to-back trim requests and pressure-gating trims so host
/// allocator purges only fire when live OS RSS exceeds `85%` of `host_limit`
/// (eliminating the `183M+` minor page-fault storm under ample RAM headroom).
struct BackgroundTrimmer {
  host_limit: usize,
  state: Mutex<TrimState>,
  cvar: Condvar,
}

impl BackgroundTrimmer {
  fn new(host_limit: usize) -> Self {
    Self {
      host_limit,
      state: Mutex::new(TrimState {
        pending: false,
        closed: false,
        trims: 0,
        total_secs: 0.0,
      }),
      cvar: Condvar::new(),
    }
  }

  fn should_trim(host_limit: usize, live_rss: Option<usize>) -> bool {
    if host_limit < LIVE_RSS_GUARD_MIN_BUDGET {
      return false;
    }
    let Some(rss) = live_rss else {
      return true;
    };
    let threshold = usize::try_from((host_limit as u128 * 85) / 100)
      .unwrap_or(usize::MAX);
    rss > threshold
  }

  fn request(&self) {
    let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
    if !state.closed {
      state.pending = true;
      self.cvar.notify_one();
    }
  }

  fn close(&self) {
    let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
    state.closed = true;
    self.cvar.notify_all();
  }

  fn run(&self) {
    loop {
      {
        let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
        while !state.pending && !state.closed {
          state = self.cvar.wait(state).unwrap_or_else(|e| e.into_inner());
        }
        if state.closed {
          return;
        }
        state.pending = false;
      }
      if !Self::should_trim(self.host_limit, memory_trace::current_rss_bytes()) {
        continue;
      }
      let t0 = Instant::now();
      ix_common::release_host_memory();
      let trim_s = t0.elapsed().as_secs_f64();
      let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
      state.trims += 1;
      state.total_secs += trim_s;
      if trim_s >= 0.05 {
        say(&format!("host memory trim: trim_s {trim_s:.3}s"));
      }
    }
  }

  fn stats(&self) -> (usize, f64) {
    let state = self.state.lock().unwrap_or_else(|e| e.into_inner());
    (state.trims, state.total_secs)
  }
}

enum PostProveJob<B: Backend> {
  Claim {
    worker: usize,
    shard: usize,
    proven: Box<ProvenClaim<B::Proof>>,
    secs: f64,
  },
  Join {
    worker: usize,
    slot: usize,
    proven: ProvenAggregate<B::Proof>,
    secs: f64,
  },
}

#[derive(Default)]
struct PostProveStatsInner {
  claims: usize,
  joins: usize,
  verify_secs: f64,
  persist_secs: f64,
}

#[derive(Default)]
struct PostProveStats(Mutex<PostProveStatsInner>);

impl PostProveStats {
  fn record_claim(&self, verify_s: f64, persist_s: f64) {
    let mut inner = self.0.lock().unwrap_or_else(|e| e.into_inner());
    inner.claims += 1;
    inner.verify_secs += verify_s;
    inner.persist_secs += persist_s;
  }

  fn record_join(&self, verify_s: f64, persist_s: f64) {
    let mut inner = self.0.lock().unwrap_or_else(|e| e.into_inner());
    inner.joins += 1;
    inner.verify_secs += verify_s;
    inner.persist_secs += persist_s;
  }

  fn snapshot(&self) -> (usize, usize, f64, f64) {
    let inner = self.0.lock().unwrap_or_else(|e| e.into_inner());
    (inner.claims, inner.joins, inner.verify_secs, inner.persist_secs)
  }
}

struct ShutdownRun<'a, B: Backend> {
  pool: &'a RecordPool,
  prep: &'a WorkQueue<Prep<B>>,
  items: &'a WorkQueue<Item<B>>,
  trimmer: &'a BackgroundTrimmer,
  aborted: &'a AtomicBool,
}

impl<B: Backend> Drop for ShutdownRun<'_, B> {
  fn drop(&mut self) {
    self.aborted.store(true, Ordering::Release);
    self.pool.shutdown();
    self.prep.close();
    self.items.close();
    self.trimmer.close();
  }
}

/// A claim's proof from the shard-proof index, verified natively against
/// the claim this run expects, as a raw leaf slot; `None` when absent or
/// not acceptable, never an error.
fn resume_leaf<B: Backend>(
  backend: &B,
  lane: &B::Lane,
  run: Run<'_, B::Claim>,
  index_dir: &Path,
  slot_index: usize,
  shard: usize,
) -> Option<BackendSlot<B>> {
  let spec = &run.specs[slot_index];
  let statement = &run.prepared[shard].statement;
  let digest = Address::hash(&statement.claim_bytes);
  let raw = fs::read_to_string(index_dir.join(digest.hex())).ok()?;
  let address = Address::from_hex(raw.trim())?;
  let bytes = read_store(run.store_dir, &address).ok()?;
  if Address::hash(&bytes) != address {
    return None;
  }
  let wrapper = decode_wrapper(&bytes).ok()?;
  if wrapper.claim != statement.claim {
    return None;
  }
  let proof = backend.decode_proof(&wrapper.proof).ok()?;
  let inner = backend.outer_claim(ChildKind::Ixvm, &statement.claim_bytes);
  backend.verify_on(lane, ChildKind::Ixvm, &inner, &proof).ok()?;
  let claims_bytes = backend.claims_bytes(&inner);
  Some(BackendSlot::<B> {
    kind: ChildKind::Ixvm,
    statement: spec.statement.clone(),
    outer_claim: inner,
    proof,
    proof_address: Some(address),
    claims_bytes,
  })
}

/// Executes queued work on one executor thread, against the first lane's
/// prover.
fn prepare_loop<B: Backend>(
  backend: &B,
  lane: &B::Lane,
  run: Run<'_, B::Claim>,
  executor: usize,
  env: &ixon::Env,
  inert: &FxHashSet<Address>,
  owned: &[Vec<Address>],
  prep: &WorkQueue<Prep<B>>,
  items: &WorkQueue<Item<B>>,
  trimmer: &BackgroundTrimmer,
  events: &mpsc::Sender<BackendEvent<B>>,
) {
  while let Some(task) = prep.pop() {
    let Prep { work, children, reservation } = task;
    let began = Instant::now();
    let _ = events.send(Event::ExecutionStarted { executor, work });
    let binding = backend.bind(&reservation);
    let outcome = (|| -> Result<Item<B>, PrepareFailure> {
      match work {
        Work::Claim(shard) => {
          let record = backend.execute_claim(
            lane,
            env,
            inert,
            &owned[shard],
            &run.prepared[shard].statement.claim,
            run.wrap_budget,
            &reservation,
          )?;
          Ok(Item::Claim { shard, record })
        },
        Work::Join(slot) => {
          let staged = backend.execute_aggregate(
            lane,
            run,
            slot,
            &children,
            &reservation,
          )?;
          Ok(Item::Join { slot, staged: Box::new(staged) })
        },
        Work::Root => {
          let slot = run.specs.len() - 1;
          let staged = backend.execute_aggregate(
            lane,
            run,
            slot,
            &children,
            &reservation,
          )?;
          Ok(Item::Root { slot, staged: Box::new(staged) })
        },
      }
    })();
    reservation.finish_execution();
    // Calibrate future in-execution admission charges against the peak bytes
    // reached before post-prep compaction, while the finished reservation only
    // holds its compacted retained bytes in `RecordPool` during queueing and
    // proving.
    let measured = reservation.peak_bytes().max(reservation.bytes());
    drop(binding);
    drop(reservation);
    match outcome {
      Ok(item) => {
        // Publish preparation before handing ownership to a prover.
        let _ = events.send(Event::Prepared {
          executor,
          work,
          record_bytes: measured,
          secs: began.elapsed().as_secs_f64(),
        });
        // Prepared claims hold large host execution records and sit on the
        // leaf critical path; drain them ahead of joins while still letting
        // joins run whenever no prepared claim is waiting.
        if items.push(item, matches!(work, Work::Claim(_))).is_err() {
          return;
        }
        // A producer waiting on a full prepared queue still occupies its
        // execution slot and retains the record's memory charge.
        let _ = events.send(Event::PrepAvailable);
      },
      Err(failure) => {
        trimmer.request();
        let _ = events.send(Event::PrepFailed {
          executor,
          work,
          failure,
          secs: began.elapsed().as_secs_f64(),
        });
      },
    }
  }
}

/// Verifies, encodes, persists, and indexes proven claims and joins off the
/// GPU proving lane thread so the lane immediately starts the next prepared
/// proof with zero CPU-verify, serialization, disk-I/O, or host-trim bubble.
///
/// Strict fail-closed invariant: every unverified proof MUST pass
/// [`Backend::verify`] BEFORE it is written to store/cache/index or published
/// to the scheduler for downstream joins.
fn post_prove_loop<B: Backend>(
  backend: &B,
  run: Run<'_, B::Claim>,
  prepared: &PreparedRun,
  leaf_slot: &[usize],
  index_dir: Option<&Path>,
  jobs: &mpsc::Receiver<PostProveJob<B>>,
  aborted: &AtomicBool,
  stats: &PostProveStats,
  events: &mpsc::Sender<BackendEvent<B>>,
) {
  for job in jobs {
    if aborted.load(Ordering::Acquire) {
      break;
    }
    match job {
      PostProveJob::Claim { worker, shard, proven, secs } => {
        let id = prepared.shards[shard].original_id;
        let result = (|| -> Result<Arc<BackendSlot<B>>, String> {
          let ProvenClaim { claim, claim_bytes, proof } = *proven;
          if claim_bytes != prepared.shards[shard].statement.claim_bytes {
            return Err(format!(
              "claim {id} proof claim bytes do not match expected statement"
            ));
          }
          let inner = backend.outer_claim(ChildKind::Ixvm, &claim_bytes);
          let t_verify = Instant::now();
          backend.verify(ChildKind::Ixvm, &inner, &proof).map_err(|error| {
            format!("claim {id} proof failed verification: {error}")
          })?;
          let verify_s = t_verify.elapsed().as_secs_f64();
          let t_persist = Instant::now();
          let proof_bytes = backend
            .encode_proof(&proof)
            .map_err(|e| format!("proof serialization: {e}"))?;
          let wrapper = IxonProof::new(claim, proof_bytes);
          let mut wrapper_bytes = Vec::new();
          wrapper.put(&mut wrapper_bytes);
          write_store(run.store_dir, &claim_bytes)?;
          let address = write_store(run.store_dir, &wrapper_bytes)?;
          if let Some(index_dir) = index_dir {
            index_claim(index_dir, &claim_bytes, &address)?;
          }
          let persist_s = t_persist.elapsed().as_secs_f64();
          stats.record_claim(verify_s, persist_s);
          if verify_s + persist_s >= 0.05 {
            say(&format!(
              "post-prove claim {id} ({} trace shards): batch_verify_s {verify_s:.3}s, persist_s {persist_s:.3}s",
              backend.trace_shards(&proof),
            ));
          }
          let claims_bytes = backend.claims_bytes(&inner);
          Ok(Arc::new(BackendSlot::<B> {
            kind: ChildKind::Ixvm,
            statement: run.specs[leaf_slot[shard]].statement.clone(),
            outer_claim: inner,
            proof,
            proof_address: Some(address),
            claims_bytes,
          }))
        })();
        let _ = events.send(Event::Proven {
          worker,
          work: Work::Claim(shard),
          result,
          secs,
        });
      },
      PostProveJob::Join { worker, slot, proven, secs } => {
        let result = (|| -> Result<Arc<BackendSlot<B>>, String> {
          let spec =
            run.specs.get(slot).ok_or("missing aggregate slot spec")?;
          let (proof, proof_address) = match proven {
            ProvenAggregate::Cached { proof, address } => {
              (proof, Some(address))
            },
            ProvenAggregate::Unverified(proof) => {
              let t_verify = Instant::now();
              backend
                .verify(ChildKind::Aggr, &spec.outer_claim, &proof)
                .map_err(|error| {
                  format!("join {slot} proof failed verification: {error}")
                })?;
              let verify_s = t_verify.elapsed().as_secs_f64();
              let t_persist = Instant::now();
              let address = persist_cached(
                run.store_dir,
                run.cache_dir,
                run.write_outputs,
                slot,
                spec,
                || backend.encode_proof(&proof),
              )?;
              let persist_s = t_persist.elapsed().as_secs_f64();
              stats.record_join(verify_s, persist_s);
              if verify_s + persist_s >= 0.05 {
                say(&format!(
                  "post-prove join {slot} ({} trace shards): batch_verify_s {verify_s:.3}s, persist_s {persist_s:.3}s",
                  backend.trace_shards(&proof),
                ));
              }
              (proof, address)
            },
          };
          Ok(Arc::new(BackendSlot::<B> {
            kind: ChildKind::Aggr,
            statement: spec.statement.clone(),
            outer_claim: spec.outer_claim.clone(),
            proof,
            proof_address,
            claims_bytes: backend.claims_bytes(&spec.outer_claim),
          }))
        })();
        let _ = events.send(Event::Proven {
          worker,
          work: Work::Join(slot),
          result,
          secs,
        });
      },
    }
  }
}

/// Proving-lane priority metadata derived from the aggregation tree.
///
/// When multiple prepared claims are waiting in `item_queue` for a GPU lane,
/// preferring a claim whose direct sibling leaf is already proven or proving
/// unlocks its parent join immediately so that join's CPU execution overlaps
/// with proving unrelated tail leaves (e.g., on a 3-shard tree, proving the
/// sibling pair `(claim 0, claim 1)` before `claim 2` overlaps `join 2` CPU
/// execution with `claim 2` GPU proving even when `claim 2` finishes CPU
/// execution slightly earlier than `claim 0`).
struct ProvePriority {
  leaf_slot: Vec<usize>,
  siblings: Vec<PlanChildren>,
  parent_level: Vec<usize>,
  slot_level: Vec<usize>,
  started_or_done: Vec<AtomicBool>,
}

impl ProvePriority {
  fn new(
    ops: &[PlanOp],
    leaf_slot: &[usize],
    slot_level: &[usize],
    initially_done: &[bool],
  ) -> Self {
    let count = ops.len();
    let mut siblings = vec![PlanChildren::empty(); count];
    let mut parent_level = vec![usize::MAX; count];
    for (slot, op) in ops.iter().enumerate() {
      let children = op.children();
      if children.is_empty() {
        continue;
      }
      for (pos, &child) in children.iter().enumerate() {
        parent_level[child] = slot_level[slot];
        let mut sibs = [0usize; 4];
        let mut len = 0usize;
        for (other_pos, &other) in children.iter().enumerate() {
          if other_pos != pos {
            sibs[len] = other;
            len += 1;
          }
        }
        siblings[child] = PlanChildren::from_slice(&sibs[..len]);
      }
    }
    let started_or_done =
      initially_done.iter().map(|&done| AtomicBool::new(done)).collect();
    Self {
      leaf_slot: leaf_slot.to_vec(),
      siblings,
      parent_level,
      slot_level: slot_level.to_vec(),
      started_or_done,
    }
  }

  fn plan_slot(&self, work: Work) -> Option<usize> {
    match work {
      Work::Claim(shard) => self.leaf_slot.get(shard).copied(),
      Work::Join(slot) => Some(slot),
      Work::Root => None,
    }
  }

  fn mark_started(&self, work: Work) {
    if let Some(slot) = self.plan_slot(work)
      && let Some(flag) = self.started_or_done.get(slot)
    {
      flag.store(true, Ordering::Release);
    }
  }

  fn missing_siblings(&self, slot: usize) -> u8 {
    let sibs = self.siblings.get(slot).copied().unwrap_or(PlanChildren::empty());
    if sibs.is_empty() {
      return 1;
    }
    let missing = sibs
      .iter()
      .filter(|&&sib| !self.started_or_done[sib].load(Ordering::Acquire))
      .count();
    u8::try_from(missing).unwrap_or(u8::MAX)
  }

  /// Lower key means higher proving priority within the item's queue tier
  /// (`priority` for claims, `ordinary` for joins/root); ties keep FIFO order.
  fn key_for(&self, work: Work) -> (u8, usize) {
    match work {
      Work::Claim(shard) => {
        let Some(&slot) = self.leaf_slot.get(shard) else {
          return (1, usize::MAX);
        };
        (self.missing_siblings(slot), self.parent_level[slot])
      },
      Work::Join(slot) => {
        let level = self.slot_level.get(slot).copied().unwrap_or(0);
        (self.missing_siblings(slot), usize::MAX - level)
      },
      Work::Root => (0, 0),
    }
  }
}

/// Each job's proving rounds stay on this device; completed proofs
/// release records and hand off verification/persistence so dependent joins
/// only unlock after native verification passes.
#[allow(clippy::too_many_arguments)]
fn prove_loop<B: Backend>(
  backend: &B,
  lane: &B::Lane,
  run: Run<'_, B::Claim>,
  worker: usize,
  prepared_run: &PreparedRun,
  binding: Option<&BindingProof<B>>,
  items: &WorkQueue<Item<B>>,
  priority: &ProvePriority,
  pool: &RecordPool,
  post_prove: &mpsc::Sender<PostProveJob<B>>,
  trimmer: &BackgroundTrimmer,
  events: &mpsc::Sender<BackendEvent<B>>,
) {
  let mut last_kind: Option<ChildKind> = None;
  while let Some(item) =
    items.pop_best_by_key(|item| priority.key_for(item.work()))
  {
    priority.mark_started(item.work());
    let kind = match item {
      Item::Claim { .. } => ChildKind::Ixvm,
      Item::Join { .. } | Item::Root { .. } => ChildKind::Aggr,
    };
    if last_kind.is_some_and(|prev| prev != kind) {
      backend.release_device_memory(lane);
    }
    last_kind = Some(kind);
    let _ = events.send(Event::Proving { worker, work: item.work() });
    match item {
      Item::Claim { shard, record } => {
        let t_prove = Instant::now();
        let result = backend.prove_claim_unverified(lane, record);
        let secs = t_prove.elapsed().as_secs_f64();
        trimmer.request();
        match result {
          Ok(proven) => {
            let _ = events.send(Event::ProveFinished { worker });
            let proven = Box::new(proven);
            let job = PostProveJob::Claim { worker, shard, proven, secs };
            let _ = post_prove.send(job);
          },
          Err(error) => {
            let _ = events.send(Event::Proven {
              worker,
              work: Work::Claim(shard),
              result: Err(error),
              secs,
            });
            let _ = events.send(Event::ProveFinished { worker });
          },
        }
      },
      Item::Join { slot, staged } => {
        let t_prove = Instant::now();
        let result =
          backend.prove_aggregate_unverified(lane, run, slot, *staged);
        let secs = t_prove.elapsed().as_secs_f64();
        // A quad-join execution record is ~85-97 GiB; return freed glibc pages
        // to the OS immediately upon drop so the next join/leaf admission sees
        // exact post-drop RSS with zero allocator overhang.
        ix_common::release_host_memory();
        trimmer.request();
        match result {
          Ok(proven) => {
            let _ = events.send(Event::ProveFinished { worker });
            let job = PostProveJob::Join { worker, slot, proven, secs };
            let _ = post_prove.send(job);
          },
          Err(error) => {
            let _ = events.send(Event::Proven {
              worker,
              work: Work::Join(slot),
              result: Err(error),
              secs,
            });
            let _ = events.send(Event::ProveFinished { worker });
          },
        }
      },
      Item::Root { slot, staged } => {
        let result = thread::scope(|root_scope| -> Result<String, String> {
          let spec = run.specs.get(slot).ok_or("missing root slot spec")?;
          let proven_root =
            backend.prove_aggregate_unverified(lane, run, slot, *staged)?;
          trimmer.request();
          let (root_proof, root_cached_addr, root_needs_verify) =
            match proven_root {
              ProvenAggregate::Cached { proof, address } => {
                (proof, Some(address), false)
              },
              ProvenAggregate::Unverified(proof) => (proof, None, true),
            };
          let raw_root = Arc::new(BackendSlot::<B> {
            kind: ChildKind::Aggr,
            statement: spec.statement.clone(),
            outer_claim: spec.outer_claim.clone(),
            proof: root_proof,
            proof_address: root_cached_addr,
            claims_bytes: backend.claims_bytes(&spec.outer_claim),
          });
          validate_root_statement(prepared_run, &raw_root.statement)?;

          // Overlap raw-root native verification + cache persistence with
          // binding discharge / root wraps whenever another root stage follows.
          let root_has_followup =
            binding.is_some() || backend.trace_shards(&raw_root.proof) > 1;
          let mut root_bg: Option<
            thread::ScopedJoinHandle<'_, Result<Option<Address>, String>>,
          > = None;
          let mut root_inline_persist = false;
          if root_needs_verify {
            if root_has_followup {
              let raw_root_bg = Arc::clone(&raw_root);
              root_bg = Some(root_scope.spawn(move || {
                backend
                  .verify(
                    ChildKind::Aggr,
                    &spec.outer_claim,
                    &raw_root_bg.proof,
                  )
                  .map_err(|error| {
                    format!("root proof failed verification: {error}")
                  })?;
                persist_cached(
                  run.store_dir,
                  run.cache_dir,
                  run.write_outputs,
                  slot,
                  spec,
                  || backend.encode_proof(&raw_root_bg.proof),
                )
              }));
            } else {
              root_inline_persist = true;
            }
          }

          let mut discharge_bg: Option<
            thread::ScopedJoinHandle<'_, Result<Option<Address>, String>>,
          > = None;
          let mut discharge_inline_pending = None;
          let root = match binding {
            Some(binding) => {
              let reservation = pool
                .try_admit()
                .map_err(|error| {
                  format!("binding discharge admission: {error:?}")
                })?
                .ok_or("binding discharge cannot acquire record capacity")?;
              let bound = backend.bind(&reservation);
              let DischargeOutcome { slot: discharged, pending } =
                discharge_unverified(
                  backend,
                  lane,
                  run,
                  &raw_root,
                  binding,
                  &reservation,
                )?;
              drop(bound);
              drop(reservation);
              trimmer.request();
              if let Some(pending) = pending {
                if backend.trace_shards(&discharged.proof) > 1 {
                  let discharged_bg = Arc::clone(&discharged);
                  discharge_bg = Some(root_scope.spawn(move || {
                    verify_and_persist_discharge(
                      backend,
                      run,
                      &discharged_bg,
                      &pending,
                    )
                  }));
                } else {
                  discharge_inline_pending = Some(pending);
                }
              }
              discharged
            },
            None => raw_root,
          };
          // Wrap until the final proof is a single trace shard: ordinary
          // wraps while the root has more than three shards and keeps
          // shrinking, then a single-shard wrap (falling back to an ordinary
          // wrap if a 2- or 3-shard root does not fit in one shard). Ending
          // every root in one shard makes its shape, and the compression
          // layout derived from it, depend on the aggregation program only.
          let root_wrap_target_shards: usize = std::env::var(
            "IX_ROOT_WRAP_TARGET_SHARDS",
          )
          .ok()
          .and_then(|v| v.trim().parse::<usize>().ok())
          .filter(|&n| n >= 1)
          .unwrap_or(1);
          let mut wrapped: Option<B::Proof> = None;
          loop {
            let current = wrapped.as_ref().unwrap_or(&root.proof);
            let shards = backend.trace_shards(current);
            if shards <= root_wrap_target_shards {
              break;
            }
            let reservation = pool
              .try_admit()
              .map_err(|error| format!("root wrap admission: {error:?}"))?
              .ok_or("root wrap cannot acquire record capacity")?;
            let binding = backend.bind(&reservation);
            if shards > 3 {
              let next =
                backend.wrap_root(lane, run, &root, current, &reservation)?;
              if backend.trace_shards(&next) < shards {
                drop(binding);
                drop(reservation);
                trimmer.request();
                wrapped = Some(next);
                continue;
              }
            }
            let single =
              backend.wrap_root_single(lane, run, &root, current, &reservation);
            let next = match single {
              Ok(Some(proof)) => Some(proof),
              // No single-shard plan: an ordinary wrap may still shrink a
              // 2- or 3-shard root so a later pass can finish in one shard.
              Ok(None) if shards <= 3 => Some(backend.wrap_root(
                lane,
                run,
                &root,
                current,
                &reservation,
              )?),
              Ok(None) => None,
              // A 3-shard root that exceeds the single-shard memory budget can
              // still shrink via an ordinary wrap before trying single-shard
              // again at 2 shards.
              Err(error) if shards == 3 => {
                eprintln!(
                  "[lanes] single-shard wrap of {shards} trace shards failed \
                   ({error}); falling back to ordinary wrap"
                );
                Some(backend.wrap_root(
                  lane,
                  run,
                  &root,
                  current,
                  &reservation,
                )?)
              },
              Err(error) => {
                eprintln!(
                  "[lanes] root stays at {shards} trace shards: {error}"
                );
                None
              },
            };
            drop(binding);
            drop(reservation);
            trimmer.request();
            match next {
              Some(proof) if backend.trace_shards(&proof) < shards => {
                let next_shards = backend.trace_shards(&proof);
                wrapped = Some(proof);
                if next_shards > 1 {
                  continue;
                }
              },
              _ => eprintln!(
                "[lanes] root stays at {shards} trace shards: no wrap \
                 reduces it"
              ),
            }
            break;
          }
          let proof = wrapped.as_ref().unwrap_or(&root.proof);
          let t_verify = Instant::now();
          backend
            .verify_on(lane, ChildKind::Aggr, &root.outer_claim, proof)
            .map_err(|error| {
              format!("aggregate root proof failed verification: {error}")
            })?;
          say(&format!(
            "root verify: batch_verify_s {:.3}s",
            t_verify.elapsed().as_secs_f64()
          ));
          // Fail closed: join any background root / discharge verification and
          // cache persistence before publishing the final root address.
          let mut root_persisted_addr = root.proof_address.clone();
          if let Some(handle) = root_bg {
            let addr = handle.join().map_err(|payload| {
              format!(
                "root background verify thread panicked: {}",
                panic_text(&payload)
              )
            })??;
            if binding.is_none() && root_persisted_addr.is_none() {
              root_persisted_addr = addr;
            }
          } else if root_inline_persist {
            root_persisted_addr = persist_cached(
              run.store_dir,
              run.cache_dir,
              run.write_outputs,
              slot,
              spec,
              || backend.encode_proof(&root.proof),
            )?;
          }
          if let Some(handle) = discharge_bg {
            let addr = handle.join().map_err(|payload| {
              format!(
                "binding discharge background verify thread panicked: {}",
                panic_text(&payload)
              )
            })??;
            if root_persisted_addr.is_none() {
              root_persisted_addr = addr;
            }
          } else if let Some(pending) = discharge_inline_pending {
            root_persisted_addr = persist_cached_claim(
              run.store_dir,
              run.cache_dir,
              run.write_outputs,
              "binding discharge",
              &pending.key,
              &root.statement.claim,
              &root.statement.claim_bytes,
              || backend.encode_proof(&root.proof),
            )?;
          }
          let address = match (&wrapped, &root_persisted_addr) {
            (None, Some(address)) => address.clone(),
            _ => persist_wrapper(
              run.store_dir,
              &root.statement,
              backend.encode_proof(proof),
            )?,
          };
          Ok(address.hex())
        });
        let _ = events.send(Event::RootProven { worker, result });
      },
    }
  }
}

/// The composed verdict: every claim proof the run holds, proved or
/// reused, verified natively against its claim, in parallel. Returns the
/// failures and the number of claims without a proof to verify: claims
/// retired under a cached join whose proof the index no longer holds,
/// which rest on that join's own native verification when it was loaded.
fn composed_verdict<B: Backend>(
  backend: &B,
  prepared: &PreparedRun,
  leaves: &[Option<Arc<BackendSlot<B>>>],
) -> (Vec<String>, usize) {
  let started = Instant::now();
  let checked = leaves.iter().filter(|slot| slot.is_some()).count();
  let failures = leaves
    .par_iter()
    .enumerate()
    .filter_map(|(shard, slot)| {
      let slot = slot.as_ref()?;
      let inner = backend.outer_claim(
        ChildKind::Ixvm,
        &prepared.shards[shard].statement.claim_bytes,
      );
      backend.verify(ChildKind::Ixvm, &inner, &slot.proof).err().map(|error| {
        format!(
          "claim {}: proof fails verification: {error}",
          prepared.shards[shard].original_id
        )
      })
    })
    .collect();
  say(&format!(
    "composed verdict ({checked} claims): batch_verify_s {:.3}s",
    started.elapsed().as_secs_f64()
  ));
  (failures, leaves.iter().filter(|slot| slot.is_none()).count())
}

/// A claims-only pass's result: every selected claim's proof verified,
/// and one `id address` line per claim, in manifest order.
fn claims_outcome<B: Backend>(
  backend: &B,
  pass: &Pass<B>,
  selected: Option<&BTreeSet<u32>>,
  leaves: &[Option<Arc<BackendSlot<B>>>],
) -> Result<PassOutcome, String> {
  let wanted = |shard: usize| {
    selected
      .is_none_or(|ids| ids.contains(&pass.prepared.shards[shard].original_id))
  };
  let leaves: Vec<_> = leaves
    .iter()
    .enumerate()
    .map(|(shard, slot)| slot.clone().filter(|_| wanted(shard)))
    .collect();
  let (failures, _) = composed_verdict(backend, &pass.prepared, &leaves);
  if !failures.is_empty() {
    return Err(failures.join("; "));
  }
  let mut lines = Vec::new();
  for (shard, slot) in leaves.iter().enumerate() {
    if !wanted(shard) {
      continue;
    }
    let id = pass.prepared.shards[shard].original_id;
    let address = slot
      .as_ref()
      .and_then(|slot| slot.proof_address.as_ref())
      .ok_or_else(|| format!("claim {id} has no persisted proof"))?;
    lines.push(format!("{id} {}", address.hex()));
  }
  Ok(PassOutcome::Complete { root: lines.join("\n"), unproven: 0 })
}

/// The whole run. Prints progress on stderr and returns the verified
/// root address.
pub fn run<B: Backend>(
  cfg: &Config,
  backend: &B,
  env: &ixon::Env,
  manifest_path: &Path,
) -> Result<String, String> {
  let started = Instant::now();
  let manifest_bytes = fs::read(manifest_path).map_err(|error| {
    format!("read manifest {}: {error}", manifest_path.display())
  })?;
  let source = ShardManifest::from_bytes(&manifest_bytes)
    .map_err(|error| format!("manifest parse failed: {error}"))?;
  let cache_root = cfg.cache_root()?;
  let record_max_bytes = match std::env::var("AIUR_RECORD_MAX_BYTES") {
    Ok(value) => value
      .parse::<usize>()
      .ok()
      .filter(|&n| n > 0)
      .ok_or("AIUR_RECORD_MAX_BYTES must be a positive integer")?,
    Err(std::env::VarError::NotPresent) => DEFAULT_RECORD_MAX_BYTES,
    Err(error) => return Err(format!("AIUR_RECORD_MAX_BYTES: {error}")),
  };
  let checkpoint_path = cache_root.join("refined-manifests").join(format!(
    "{}.ixes",
    refined_checkpoint_key(
      backend,
      &manifest_bytes,
      record_max_bytes,
      cfg.assume_binding || cfg.binding_proof.is_some(),
    )
    .hex()
  ));
  // `--fresh` starts from the given partition; a refinement it makes is
  // still checkpointed for the next run.
  let checkpoint = if cfg.fresh {
    Err(std::io::Error::from(std::io::ErrorKind::NotFound))
  } else {
    fs::read(&checkpoint_path)
  };
  let resumed = match checkpoint {
    Ok(bytes) => {
      let refined = ShardManifest::from_bytes(&bytes).map_err(|error| {
        format!("refined manifest {}: {error}", checkpoint_path.display())
      })?;
      say(&format!(
        "resuming refined partition with {} claims from {}",
        refined.num_shards,
        checkpoint_path.display()
      ));
      Some(refined)
    },
    Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
    Err(error) => {
      return Err(format!("read {}: {error}", checkpoint_path.display()));
    },
  };
  if cfg.select.is_some() && !cfg.claims_only {
    return Err("a claim selection proves claims only".into());
  }
  let mut selected: Option<BTreeSet<u32>> =
    cfg.select.as_ref().map(|ids| ids.iter().copied().collect());
  let mut manifest = match resumed {
    Some(refined) => {
      if let Some(selected) = selected.as_mut() {
        *selected = descendants(&source, &refined, selected)?;
      }
      refined
    },
    None => source,
  };
  let reshape_top_levels = reshape_top_tree_levels_from_env()?;
  if !cfg.claims_only
    && let Some(keep_levels) = reshape_top_levels
    && let Some(tree) = &manifest.tree
  {
    let storage_factor = backend.record_storage_factor();
    let leaf_cost: FxHashMap<u32, u64> = manifest
      .shards
      .iter()
      .map(|shard| {
        let pred = u64::try_from(
          claim_prediction_with_factor(shard, storage_factor).bytes,
        )
        .unwrap_or(u64::MAX);
        let cost = if pred > 0 { pred } else { shard.own_size.max(1) };
        (shard.id, cost)
      })
      .collect();
    manifest.tree =
      Some(reshape_top_levels_by_cost(tree, &leaf_cost, keep_levels));
    say(&format!(
      "reshaped top of aggregation tree above bottom {keep_levels} level(s) by predicted leaf cost"
    ));
  }
  let binding = match &cfg.binding_proof {
    Some(address) if !cfg.claims_only => {
      let source = BindingSource::Stored(address.clone());
      Some(load_binding(backend, &cfg.store_dir()?, &source, env)?)
    },
    _ => None,
  };
  let mut profile = None;
  let mut pool_stats = PoolStats::default();
  let mut admission = AdmissionStats::default();
  // Proofs verified and persisted during *this* run (claim digests and join
  // cache keys), so `--fresh` reuses current-run work across dynamic bisection
  // passes while still ignoring stale prior-run caches.
  let mut run_completed: FxHashSet<Address> = FxHashSet::default();
  loop {
    let mut measured = FxHashMap::default();
    let outcome = run_manifest(
      cfg,
      backend,
      env,
      &manifest,
      selected.as_ref(),
      &cache_root,
      record_max_bytes,
      binding.as_ref(),
      started,
      &mut pool_stats,
      &mut admission,
      &mut measured,
      &mut run_completed,
    )?;
    let t_trim = Instant::now();
    ix_common::release_host_memory();
    let trim_s = t_trim.elapsed().as_secs_f64();
    if trim_s >= 0.05 {
      say(&format!("pass-end host memory trim: trim_s {trim_s:.3}s"));
    }
    // Measured records replace predictions in this run's later passes and
    // in the partition it writes, so the next run admits by them.
    for shard in &mut manifest.shards {
      if let Some(&bytes) = measured.get(&shard.id) {
        shard.measured_record_bytes = bytes;
      }
    }
    match outcome {
      PassOutcome::Complete { root, unproven } => {
        if let Some(path) = &cfg.out_manifest {
          checkpoint::write_atomic(path, &manifest.to_bytes())?;
          say(&format!(
            "final partition, with {} measured claim records: {}",
            manifest
              .shards
              .iter()
              .filter(|shard| shard.measured_record_bytes != 0)
              .count(),
            path.display()
          ));
        }
        say(&format!(
          "record pool: peak granted {} GiB, {} growth waits ({:.1}s summed across executions), {} contention retries",
          format_gib(pool_stats.peak_reserved),
          pool_stats.waits,
          pool_stats.wait_time.as_secs_f64(),
          pool_stats.retries,
        ));
        say(
          &admission
            .summary(pool_stats.freezes, pool_stats.frozen_time.as_secs_f64()),
        );
        let coverage = if unproven == 0 {
          String::new()
        } else {
          format!(
            " ({unproven} claims retired under verified cached joins have no indexed proof)"
          )
        };
        if cfg.claims_only {
          say(&format!(
            "{} claim proofs verified; end to end {}s",
            root.lines().count(),
            started.elapsed().as_secs()
          ));
        } else {
          say(&format!(
            "root {root} verified; composed verdict OK{coverage}; end to end {}s",
            started.elapsed().as_secs()
          ));
        }
        return Ok(root);
      },
      PassOutcome::Refine(ids) => {
        let profile = profile.get_or_insert_with(|| static_block_profile(env));
        let (refined, parts) = manifest.bisect_leaves(profile, &ids)?;
        checkpoint::write_atomic(&checkpoint_path, &refined.to_bytes())?;
        for (&id, parts) in ids.iter().zip(parts) {
          say(&format!("split claim {id} into claims {parts:?}"));
          if let Some(selected) = selected.as_mut()
            && selected.remove(&id)
          {
            selected.extend(parts);
          }
        }
        say(&format!(
          "refined partition: {} claims, saved to {}; continuing with completed proofs",
          refined.num_shards,
          checkpoint_path.display()
        ));
        manifest = refined;
      },
    }
  }
}

/// The key of the refined-partition checkpoint of `manifest_bytes`. Where a
/// claim is cut depends on its record size and the ceiling it is cut at:
/// the record depends on the route (the IxVM program, bound with the
/// aggregation key and entry indices by the backend's aggregate cache key)
/// and on whether claims validate their role binding. A checkpoint made on
/// one route or under another ceiling is therefore not resumed on another.
fn refined_checkpoint_key<B: Identity>(
  backend: &B,
  manifest_bytes: &[u8],
  record_max_bytes: usize,
  binding_assumed: bool,
) -> Address {
  let mut payload = Vec::with_capacity(64);
  payload.extend_from_slice(b"ix-refined-partition/1");
  payload.extend_from_slice(Address::hash(manifest_bytes).as_bytes());
  payload.extend_from_slice(&(record_max_bytes as u64).to_le_bytes());
  payload.push(u8::from(binding_assumed));
  backend.cache_key(&backend.outer_claim(ChildKind::Aggr, &payload))
}

/// The claims of `refined` that descend from the `selected` claims of
/// `source`. Refinement only cuts leaves into parts, so every refined claim's
/// blocks lie within exactly one source claim; this is the closure of the
/// part ids each split reports, recovered from a checkpoint alone.
fn descendants(
  source: &ShardManifest,
  refined: &ShardManifest,
  selected: &BTreeSet<u32>,
) -> Result<BTreeSet<u32>, String> {
  let mut origin: FxHashMap<&Address, u32> = FxHashMap::default();
  for shard in &source.shards {
    for block in &shard.blocks {
      origin.insert(block, shard.id);
    }
  }
  let mut out = BTreeSet::new();
  for shard in &refined.shards {
    let parent = shard.blocks.first().and_then(|block| origin.get(block));
    let Some(&parent) = parent else {
      return Err(format!(
        "refined claim {} has no block of the source manifest",
        shard.id
      ));
    };
    if selected.contains(&parent) {
      out.insert(shard.id);
    }
  }
  Ok(out)
}

/// Capacity of the prepared queue feeding proving lanes: two slots per lane so
/// one ready join per lane can stand by to prevent GPU bubbles while still
/// leaving an open slot for a prepared claim to overtake it in priority order.
const fn prepared_queue_capacity(lanes: usize) -> usize {
  lanes.saturating_mul(2)
}

/// Default GPU proving/execution duration seeds (seconds) before the first
/// claim or join completes in a pass, used for proactive join lookahead.
const DEFAULT_CLAIM_PROVE_SECS: f64 = 30.0;
const DEFAULT_JOIN_PROVE_SECS: f64 = 25.0;
const DEFAULT_JOIN_EXEC_SECS: f64 = 55.0;
const TIMING_EMA_ALPHA: f64 = 0.35;

fn update_ema(current: f64, sample: f64, seeded: &mut bool) -> f64 {
  let sample = sample.max(0.001);
  if !*seeded {
    *seeded = true;
    sample
  } else {
    TIMING_EMA_ALPHA * sample + (1.0 - TIMING_EMA_ALPHA) * current
  }
}

/// Snapshot of scheduler state for pure work selection.
#[derive(Clone, Copy, Debug)]
struct ScheduleState {
  claims_only: bool,
  next_claim: Option<usize>,
  all_claims_done: bool,
  /// Joins currently executing on CPU or sitting in `item_queue` (excludes
  /// joins already proving on GPU so the next join can prepare concurrently).
  active_non_proving_joins: usize,
  /// Total prepared items waiting in `item_queue` (claims + joins).
  prepared_waiting: usize,
  /// Estimated GPU proving seconds currently stocked in `item_queue`.
  prepared_gpu_secs: f64,
  /// Estimated CPU execution seconds for one join.
  join_exec_secs: f64,
  lane_count: usize,
  ready_join: Option<usize>,
  root_ready: bool,
}

fn select_next_work(state: ScheduleState) -> Option<Work> {
  if state.claims_only {
    return state.next_claim.map(Work::Claim);
  }
  let queue_cap = prepared_queue_capacity(state.lane_count);
  #[allow(clippy::cast_precision_loss)]
  let lookahead_secs = state.join_exec_secs * state.lane_count as f64;
  if let Some(shard) = state.next_claim {
    // Unified mixed Claim+Join lookahead: dispatch up to `lane_count`
    // executing/queued joins whenever the GPU prepared queue is hungry
    // (`prepared_waiting < lane_count`) OR has an open slot with fewer queued
    // proving seconds than a join's CPU execution time. Claims keep CPU
    // priority whenever the GPU queue is full or holds enough runway.
    let gpu_needs_join = state.prepared_waiting < state.lane_count
      || (state.prepared_waiting < queue_cap
        && state.prepared_gpu_secs < lookahead_secs);
    if gpu_needs_join
      && state.active_non_proving_joins < state.lane_count
      && let Some(slot) = state.ready_join
    {
      return Some(Work::Join(slot));
    }
    return Some(Work::Claim(shard));
  }
  // Once every claim has been dispatched and only tail leaves are finishing,
  // allow up to `prepared_queue_capacity(lane_count)` executing/queued joins
  // so join CPU execution overlaps GPU proving while `WorkQueue` priority
  // still drains finished tail claims ahead of queued joins without deadlock.
  if let Some(slot) = state.ready_join
    && (state.all_claims_done || state.active_non_proving_joins < queue_cap)
  {
    Some(Work::Join(slot))
  } else if state.all_claims_done && state.root_ready {
    Some(Work::Root)
  } else {
    None
  }
}

/// Tree height of every slot in a post-order plan (`0` for leaves, `1 + max`
/// for joins), used to prioritize higher-level critical-path joins when
/// multiple joins are ready simultaneously.
fn slot_levels(ops: &[PlanOp]) -> Vec<usize> {
  let mut levels = vec![0usize; ops.len()];
  for (index, op) in ops.iter().enumerate() {
    levels[index] = match *op {
      PlanOp::Leaf(_) => 0,
      other => {
        1 + other.children().iter().map(|&c| levels[c]).max().unwrap_or(0)
      },
    };
  }
  levels
}

/// Orders un-done leaf claims for dispatch:
/// 1. Groups sibling leaves sharing a direct parent join (binary or quad) so
///    sibling groups finish close together and unlock their level-1 join
///    immediately.
/// 2. Places the sibling group containing the globally smallest predicted
///    claim FIRST (lightest leaf first) to minimize cold-start latency before
///    GPU proving begins.
/// 3. Dispatches remaining sibling groups in descending total predicted size
///    (Longest Processing Time first) so heavy outlier leaves finish mid-run
///    while fast leaves finish last, breaking ties by ascending shard index so
///    uniform-size manifests preserve exact manifest order.
fn order_claim_queue(
  ops: &[PlanOp],
  claim_predictions: &[Prediction],
  claim_done: &[bool],
) -> VecDeque<usize> {
  if std::env::var("IX_CLAIM_ORDER").ok().as_deref().map(str::trim)
    == Some("manifest")
  {
    return (0..claim_done.len()).filter(|&s| !claim_done[s]).collect();
  }
  let shards = claim_done.len();
  let mut parent_by_shard = vec![None; shards];
  for (slot, op) in ops.iter().enumerate() {
    for &child in op.children().iter() {
      if let PlanOp::Leaf(shard) = ops[child] {
        parent_by_shard[shard] = Some(slot);
      }
    }
  }
  let mut groups_by_parent: FxHashMap<usize, Vec<usize>> = FxHashMap::default();
  let mut groups: Vec<Vec<usize>> = Vec::new();
  for (shard, &done) in claim_done.iter().enumerate() {
    if done {
      continue;
    }
    match parent_by_shard[shard] {
      Some(parent) => groups_by_parent.entry(parent).or_default().push(shard),
      None => groups.push(vec![shard]),
    }
  }
  groups.extend(groups_by_parent.into_values());
  if groups.is_empty() {
    return VecDeque::new();
  }
  for group in &mut groups {
    group.sort_by_key(|&shard| (claim_predictions[shard].bytes, shard));
  }
  // Pick the group with the lightest minimum leaf (tie-break by smallest shard
  // id) as the cold-start wave so GPU proving starts as early as possible.
  let first_idx = groups
    .iter()
    .enumerate()
    .min_by_key(|(_, group)| {
      let first = group[0];
      let min_shard = group.iter().copied().min().unwrap_or(first);
      (claim_predictions[first].bytes, min_shard)
    })
    .map(|(idx, _)| idx)
    .unwrap();
  let first_group = groups.swap_remove(first_idx);
  // Sort remaining groups in LPT order (heaviest group first, ties by ascending
  // minimum shard id so equal-size manifests keep exact manifest order).
  groups.sort_by_key(|group| {
    let total: usize = group
      .iter()
      .map(|&s| claim_predictions[s].bytes)
      .fold(0usize, usize::saturating_add);
    let min_shard = group.iter().copied().min().unwrap_or(0);
    (Reverse(total), min_shard)
  });
  let mut queue = VecDeque::with_capacity(shards);
  queue.extend(first_group);
  for group in groups {
    queue.extend(group);
  }
  queue
}

/// Optional opt-in env-var enabling top-of-tree reshaping above the bottom `k`
/// min-cut levels (`"off"` / unset preserves the canonical manifest tree
/// bit-for-bit).
pub const RESHAPE_TOP_TREE_LEVELS_ENV: &str = "IX_RESHAPE_TOP_TREE_LEVELS";

fn parse_reshape_top_tree_levels(
  raw: Option<&str>,
) -> Result<Option<usize>, String> {
  match raw.map(str::trim).filter(|s| !s.is_empty()) {
    None => Ok(None),
    Some(value)
      if value.eq_ignore_ascii_case("off")
        || value.eq_ignore_ascii_case("none") =>
    {
      Ok(None)
    },
    Some(value) => value.parse::<usize>().map(Some).map_err(|error| {
      format!(
        "{RESHAPE_TOP_TREE_LEVELS_ENV} must be a non-negative integer or 'off', got {value:?}: {error}"
      )
    }),
  }
}

fn reshape_top_tree_levels_from_env() -> Result<Option<usize>, String> {
  match std::env::var(RESHAPE_TOP_TREE_LEVELS_ENV) {
    Ok(value) => parse_reshape_top_tree_levels(Some(&value)),
    Err(std::env::VarError::NotPresent) => parse_reshape_top_tree_levels(None),
    Err(error) => Err(format!("{RESHAPE_TOP_TREE_LEVELS_ENV}: {error}")),
  }
}

/// Env-var capping concurrent CPU claim executions before the first prepared
/// item reaches the GPU prover queue (`"0"` / `"off"` disables the cap; unset
/// defaults to `1 * lanes` so sample #1 completes with zero L3/DRAM contention,
/// immediately calibrates live record predictions, and feeds the GPU without a
/// cold-start thundering herd).
pub const STARTUP_EXEC_JOBS_ENV: &str = "IX_STARTUP_EXEC_JOBS";

fn parse_startup_exec_jobs(
  raw: Option<&str>,
  lanes: usize,
  executions: usize,
) -> Result<Option<usize>, String> {
  match raw.map(str::trim).filter(|s| !s.is_empty()) {
    None => Ok(Some(lanes.clamp(1, executions.max(1)))),
    Some(value)
      if value == "0"
        || value.eq_ignore_ascii_case("off")
        || value.eq_ignore_ascii_case("none")
        || value.eq_ignore_ascii_case("unlimited") =>
    {
      Ok(None)
    },
    Some(value) => value
      .parse::<usize>()
      .ok()
      .filter(|&n| n > 0)
      .map(|n| Some(n.min(executions.max(1))))
      .ok_or_else(|| {
        format!(
          "{STARTUP_EXEC_JOBS_ENV} must be a non-negative integer or 'off', got {value:?}"
        )
      }),
  }
}

fn startup_exec_jobs_from_env(
  lanes: usize,
  executions: usize,
) -> Result<Option<usize>, String> {
  match std::env::var(STARTUP_EXEC_JOBS_ENV) {
    Ok(value) => parse_startup_exec_jobs(Some(&value), lanes, executions),
    Err(std::env::VarError::NotPresent) => {
      parse_startup_exec_jobs(None, lanes, executions)
    },
    Err(error) => Err(format!("{STARTUP_EXEC_JOBS_ENV}: {error}")),
  }
}

/// Maximum default CPU executor threads per GPU lane when `--exec-jobs` is
/// omitted (`0`).
///
/// Actual concurrent executions remain strictly bounded by `RecordPool`
/// predicted-record admission, the live OS `VmRSS` guard (`rss_admits`), and
/// the startup cap (`3 * lanes` until the first prepared item reaches a lane).
/// Allowing up to `6` executor threads per GPU lets smaller joins (~6 GiB) and
/// pruned leaves overlap cleanly on 24+ core hosts to eliminate GPU idle gaps
/// while never oversubscribing host RAM. Explicit `--exec-jobs N` overrides
/// this cap.
const DEFAULT_MAX_EXEC_JOBS_PER_LANE: usize = 6;

/// Default per-lane CPU executor thread cap when `--exec-jobs` is omitted (`0`).
fn default_exec_jobs_per_lane(cores: usize, lanes: usize) -> usize {
  let per_lane = (cores / lanes.max(1)).max(1);
  per_lane.min(DEFAULT_MAX_EXEC_JOBS_PER_LANE)
}

/// Minimum host budget (1 GiB) above which the live OS `VmRSS` admission guard
/// activates (synthetic byte-sized mock budgets in unit tests skip it).
const LIVE_RSS_GUARD_MIN_BUDGET: usize = 1usize << 30;

/// Un-materialized prover host workspace to reserve for proving lanes that are
/// currently idle.
///
/// Lanes already actively proving hold their workspace inside live OS `VmRSS`;
/// charging their workspace a second time against `host_limit` would shrink the
/// effective budget by one lane workspace and block overlapping CPU execution
/// during GPU proofs.
fn idle_workspace_bytes(
  total_workspace: usize,
  lanes: usize,
  proving_lanes: usize,
) -> usize {
  if lanes == 0 {
    return 0;
  }
  let idle_lanes = lanes.saturating_sub(proving_lanes);
  if idle_lanes == lanes {
    total_workspace
  } else {
    let scaled =
      (total_workspace as u128) * (idle_lanes as u128) / (lanes as u128);
    usize::try_from(scaled).unwrap_or(usize::MAX)
  }
}

/// Live OS `VmRSS` safety guard checked before admitting additional executions
/// while other records are already in flight (executing, queued for proving,
/// or proving on a lane).
///
/// Always admits when `in_flight == 0` so the pipeline can never deadlock,
/// and skips synthetic sub-GiB test budgets. When real OS RSS plus already
/// admitted but not-yet-materialized predictions (`pending_predicted_bytes`),
/// the un-materialized host workspace of currently idle proving lanes
/// (`idle_workspace_bytes`), and the next execution's predicted record
/// (`prediction_bytes`) would exceed `host_limit`, defers admission until
/// active work drains and releases host memory.
fn rss_admits(
  current_rss: Option<usize>,
  pending_predicted_bytes: usize,
  idle_workspace_bytes: usize,
  prediction_bytes: usize,
  host_limit: usize,
  in_flight: usize,
) -> bool {
  if in_flight == 0 || host_limit < LIVE_RSS_GUARD_MIN_BUDGET {
    return true;
  }
  match current_rss {
    Some(rss) => {
      rss
        .saturating_add(pending_predicted_bytes)
        .saturating_add(idle_workspace_bytes)
        .saturating_add(prediction_bytes)
        <= host_limit
    },
    None => true,
  }
}

/// Phase-2 pure-join pipelining decision when all leaf claims have finished and
/// exactly one aggregate join is currently proving on GPU.
#[derive(Clone, Copy, Debug, PartialEq)]
enum JoinPipelineDecision {
  /// Host RAM headroom is too tight to overlap two ~90-105 GiB join records;
  /// wait for the proving join to finish and release its record.
  WaitForFinish,
  /// Wait this long into the proving join before re-checking live RSS and
  /// dispatching the next join, ensuring the executing join cannot reach its
  /// peak footprint while the proving join is still resident.
  Delay(Duration),
  /// Safe to start executing the next join now; `overlap_rss_bytes` bounds the
  /// RAM the executing join can allocate before the proving join drops.
  AdmitNow { overlap_rss_bytes: usize },
}

/// Extra allocator/prover cushion kept below `host_limit` and live OS
/// `MemAvailable` during Phase-2 join-behind-join overlap so two ~95-105 GiB
/// join records never coexist at peak on a 249 GiB host.
const PURE_JOIN_OVERLAP_SAFETY_CUSHION_BYTES: usize = 16 << 30;
const PURE_JOIN_OVERLAP_MIN_USABLE_BYTES: usize = 32 << 30;
/// Cap Phase-2 join overlap to at most 50% of conservative join execution
/// (and <= 75s) so real RSS stays well below both `host_limit` and OS
/// `MemAvailable` even under prove-time variance or fast sibling execution.
const PURE_JOIN_MAX_OVERLAP_FRAC: f64 = 0.50;
const PURE_JOIN_MAX_OVERLAP_SECS: f64 = 75.0;
/// Conservative +15% margin on p90/max join proving time so a heavier sibling
/// join (e.g. 21 shards after a 19-shard join) does not dispatch prematurely.
const PURE_JOIN_PROVE_EST_MARGIN: f64 = 1.15;

/// Conservative join timing tracker for Phase-2 overlap admission.
///
/// Unlike a naive EMA (which underestimates heavy-tail prove variance and
/// overestimates fast-executing joins), this tracks:
/// - observed join prove durations -> conservative `max(ema, p90)` (which equals
///   the exact `max` when `<= 10` joins have been observed, and the 90th
///   percentile thereafter), preventing early dispatch during a slow join;
/// - observed join execution durations -> conservative `min(ema, min_exec)`,
///   preventing an unusually fast executing join from hitting peak RSS while
///   the proving join is still resident.
#[derive(Clone, Debug, Default)]
struct JoinTimingStats {
  prove_samples_secs: Vec<f64>,
  exec_min_secs: Option<f64>,
}

impl JoinTimingStats {
  fn record_prove(&mut self, secs: f64) {
    if secs.is_finite() && secs > 0.0 {
      self.prove_samples_secs.push(secs);
    }
  }

  fn record_exec(&mut self, secs: f64) {
    if secs.is_finite() && secs > 0.0 {
      self.exec_min_secs = Some(match self.exec_min_secs {
        Some(prev) => prev.min(secs),
        None => secs,
      });
    }
  }

  /// Conservative prove duration: `max(ema_secs, p90)` over observed join prove
  /// samples (equals exact `max` for `n <= 10`).
  fn conservative_prove_secs(&self, ema_secs: f64) -> f64 {
    if self.prove_samples_secs.is_empty() {
      return ema_secs;
    }
    let mut sorted = self.prove_samples_secs.clone();
    sorted.sort_by(f64::total_cmp);
    let n = sorted.len();
    // Nearest-rank p90: ceil(0.90 * n) - 1; exact max for n <= 10.
    let idx = (n.saturating_mul(90).div_ceil(100))
      .saturating_sub(1)
      .min(n - 1);
    sorted[idx].max(ema_secs)
  }

  /// Conservative exec duration: `min(ema_secs, min_observed_exec)` so a faster
  /// sibling join cannot allocate its peak before the proving join drops.
  fn conservative_exec_secs(&self, ema_secs: f64) -> f64 {
    self.exec_min_secs.map_or(ema_secs, |min_s| min_s.min(ema_secs))
  }
}

#[allow(
  clippy::cast_precision_loss,
  clippy::cast_possible_truncation,
  clippy::cast_sign_loss
)]
fn pure_join_pipeline_decision(
  live_rss: Option<usize>,
  mem_available: Option<usize>,
  host_limit: usize,
  pred_record_bytes: usize,
  conservative_join_prove_secs: f64,
  conservative_join_exec_secs: f64,
  proving_elapsed_secs: f64,
) -> JoinPipelineDecision {
  if host_limit < LIVE_RSS_GUARD_MIN_BUDGET || pred_record_bytes == 0 {
    return JoinPipelineDecision::WaitForFinish;
  }
  let (Some(rss), Some(avail)) = (live_rss, mem_available) else {
    return JoinPipelineDecision::WaitForFinish;
  };
  let rss_headroom = host_limit.saturating_sub(rss);
  // Gate on the tighter of process RSS headroom and live OS `MemAvailable` so
  // external host allocations, page cache, or pinned CUDA buffers cannot push
  // two overlapping ~100 GiB join records into OOM.
  let effective_headroom = rss_headroom.min(avail);
  // Keep at least max(16 GiB, 25% of pred_record_bytes) as an untouchable
  // safety cushion, and require usable headroom >= max(32 GiB, 50% of
  // pred_record_bytes) before permitting any Phase-2 join overlap.
  let safety_cushion =
    PURE_JOIN_OVERLAP_SAFETY_CUSHION_BYTES.max(pred_record_bytes / 4);
  let min_usable =
    PURE_JOIN_OVERLAP_MIN_USABLE_BYTES.max(pred_record_bytes / 2);
  let usable = effective_headroom.saturating_sub(safety_cushion);
  if usable < min_usable {
    return JoinPipelineDecision::WaitForFinish;
  }
  // Executing join transient peak (QueryRecord + HashMap/Vec slack before
  // `prepare_host`) is ~1.18x the final record size.
  let exec_peak_bytes = (pred_record_bytes as f64) * 1.18;
  let max_frac =
    (usable as f64 / exec_peak_bytes).clamp(0.0, PURE_JOIN_MAX_OVERLAP_FRAC);
  let safe_overlap_secs =
    (conservative_join_exec_secs * max_frac).min(PURE_JOIN_MAX_OVERLAP_SECS);
  if safe_overlap_secs < 10.0 {
    return JoinPipelineDecision::WaitForFinish;
  }
  let est_prove_secs =
    (conservative_join_prove_secs * PURE_JOIN_PROVE_EST_MARGIN).max(30.0);
  let remaining_prove_secs = (est_prove_secs - proving_elapsed_secs).max(0.0);
  if remaining_prove_secs > safe_overlap_secs {
    let wait_secs = (remaining_prove_secs - safe_overlap_secs).max(0.25);
    return JoinPipelineDecision::Delay(Duration::from_secs_f64(wait_secs));
  }
  let overlap_rss_bytes = ((exec_peak_bytes * (max_frac * 1.10).min(0.60))
    as usize)
    .min(usable)
    .min(pred_record_bytes);
  JoinPipelineDecision::AdmitNow { overlap_rss_bytes }
}

/// One pass over a manifest: the plan, the host budget it runs under, and
/// a resident prover pair per device.
struct Pass<B: Backend> {
  prepared: PreparedRun,
  specs: Vec<SlotSpec<B::Claim>>,
  root_slot: usize,
  root_children: PlanChildren,
  /// The plan slot holding each manifest shard's claim.
  leaf_slot: Vec<usize>,
  /// Tree height of each plan slot (0 for leaves, 1 + max child height for
  /// joins).
  slot_level: Vec<usize>,
  /// The sorted leaves of each shard's statement.
  owned: Vec<Vec<Address>>,
  store_dir: PathBuf,
  cache_dir: Option<PathBuf>,
  index_dir: Option<PathBuf>,
  fresh: bool,
  /// CPU execution threads shared by every lane.
  executions: usize,
  /// Optional cap on concurrent executions until the first prepared item
  /// enters the prover queue, reducing Claim-0 CPU/DRAM contention at startup.
  startup_exec_cap: Option<usize>,
  /// Process-wide host RAM budget (`--max-ram`, or `MemTotal` less reserve).
  host_limit: usize,
  /// The record share `s` `ix shard` sizes claims for.
  share: usize,
  /// Calibrated overshoot buffer kept free by predicted admission.
  buffer: usize,
  /// Each shard's predicted record, by prepared shard index.
  claim_predictions: Vec<Prediction>,
  /// The process-wide host limit, the prover budget of every slot.
  wrap_budget: Option<usize>,
  claims_only: bool,
  pool: RecordPool,
  /// What the host budget sets aside outside the pool.
  accounted: memory_trace::Accounted,
  lanes: Vec<B::Lane>,
}

impl<B: Backend> Pass<B> {
  fn shards(&self) -> usize {
    self.prepared.shards.len()
  }

  /// The run state every lane proves against.
  fn run(&self) -> Run<'_, B::Claim> {
    Run {
      specs: &self.specs,
      prepared: &self.prepared.shards,
      owner_by_address: &self.prepared.owner_by_address,
      store_dir: &self.store_dir,
      cache_dir: self.cache_dir.as_deref(),
      reuse_cache: !self.fresh,
      write_outputs: true,
      wrap_budget: self.wrap_budget,
      reprove_slot: None,
    }
  }
}

fn say(message: &str) {
  eprintln!("[lanes] {message}");
}

fn plan_pass<B: Backend>(
  cfg: &Config,
  backend: &B,
  env: &ixon::Env,
  manifest: &ShardManifest,
  cache_root: &Path,
  record_max_bytes: usize,
) -> Result<Pass<B>, String> {
  let ctx = crate::claim_context(
    env,
    cfg.assume_binding || cfg.binding_proof.is_some(),
  )?;
  let prepared = prepare_run(&ctx, env, manifest)?;
  if !cfg.fold.direct_joins {
    return Err(
      "the lane controller proves claims and joins directly; wrap-first leaves are not supported"
        .into(),
    );
  }
  let fold = cfg.fold.resolve(backend.supports_quad_joins())?;
  let specs = build_specs(&prepared, backend, fold)?;
  let root_slot = specs.len().checked_sub(1).ok_or("empty plan")?;
  let root_children = specs[root_slot].op.children();
  if root_children.is_empty() && !cfg.claims_only {
    return Err(
      "the manifest has one shard; there is nothing to join".into(),
    );
  }
  let quad_joins = specs
    .iter()
    .filter(|spec| matches!(spec.op, PlanOp::QuadJoin(_)))
    .count();
  let binary_joins = specs
    .iter()
    .filter(|spec| matches!(spec.op, PlanOp::Join(..)))
    .count();
  if quad_joins > 0 {
    say(&format!(
      "quad-arity tree schedule ({}): {quad_joins} quad joins + {binary_joins} binary joins",
      fold.quad_joins.unwrap_or_default().as_str()
    ));
  }
  let mut leaf_slot = vec![usize::MAX; prepared.shards.len()];
  for (index, spec) in specs.iter().enumerate() {
    if let PlanOp::Leaf(shard) = spec.op {
      leaf_slot[shard] = index;
    }
  }
  let ops: Vec<PlanOp> = specs.iter().map(|spec| spec.op).collect();
  let slot_level = slot_levels(&ops);
  let owned: Vec<Vec<Address>> = prepared
    .shards
    .iter()
    .map(|shard| {
      let mut leaves = Vec::new();
      shard.statement.subjects.collect_leaves(&mut leaves);
      leaves.sort_unstable();
      leaves
    })
    .collect();

  let store_dir = cfg.store_dir()?;
  let cache_dir = cfg.use_cache.then(|| cache_root.join("aggregate"));
  let index_dir = cfg.use_index.then(|| cache_root.join("formal-shard-proofs"));
  if let Some(cache_dir) = &cache_dir {
    fs::create_dir_all(cache_dir)
      .map_err(|error| format!("create {}: {error}", cache_dir.display()))?;
  }

  if cfg.lanes == 0 {
    return Err("at least one lane is required".into());
  }
  let exec_jobs = if cfg.exec_jobs == 0 {
    let cores = thread::available_parallelism().map_or(1, usize::from);
    default_exec_jobs_per_lane(cores, cfg.lanes)
  } else {
    cfg.exec_jobs
  };
  let executions = exec_jobs
    .checked_mul(cfg.lanes)
    .ok_or("execution thread count overflow")?;
  let startup_exec_cap = startup_exec_jobs_from_env(cfg.lanes, executions)?;
  let cells = match std::env::var("AIUR_TRACE_SHARD_MAX_CELLS") {
    Ok(value) => value
      .parse::<usize>()
      .ok()
      .filter(|&n| n > 0)
      .ok_or("AIUR_TRACE_SHARD_MAX_CELLS must be a positive integer")?,
    Err(std::env::VarError::NotPresent) => backend.default_trace_cells()?,
    Err(error) => return Err(format!("AIUR_TRACE_SHARD_MAX_CELLS: {error}")),
  };
  // The verifying keys must not depend on the device: every cache key and
  // claim binding is derived from them. Built before the budget, so the
  // backend's resident memory includes them.
  say(&format!("building {} resident workers", cfg.lanes));
  let lanes = backend.lanes(cfg.lanes)?;
  let workspace = backend
    .lane_workspace_bytes(cells)
    .ok_or("prover workspace budget overflow")?;
  let host = HostBudget::new(
    cfg.lanes,
    cfg.max_ram_bytes,
    record_pool::host::default_budget_for_lanes(cfg.lanes),
    workspace,
    backend.resident_bytes(),
  )?;
  let by_id: FxHashMap<u32, &ixon::shard::ShardInfo> =
    manifest.shards.iter().map(|shard| (shard.id, shard)).collect();
  let storage_factor = backend.record_storage_factor();
  let claim_predictions = prepared
    .shards
    .iter()
    .map(|shard| {
      by_id
        .get(&shard.original_id)
        .map(|info| claim_prediction_with_factor(info, storage_factor))
        .ok_or_else(|| {
          format!("claim {} is not in the manifest", shard.original_id)
        })
    })
    .collect::<Result<Vec<_>, String>>()?;
  let buffer_ratio = admission_buffer_ratio_from_env()?;
  // The share `ix shard` sizes claims for, from the same budget, workspace
  // and lane count; resident memory is outside it, as `ix shard` loads no
  // prover.
  let ixon::shard::RecordShare { share, records: held } =
    ixon::shard::record_share(host.limit, host.workspace, cfg.lanes);
  let buffer = overshoot_buffer(share, &claim_predictions, buffer_ratio);
  // Root wraps and the binding discharge, which run once nothing else
  // executes, are admitted with one share up front.
  let pool = RecordPool::for_provers(
    host.records,
    share.clamp(1, host.records),
    ProverBudget { trace_cells: cells, host_workspace: host.workspace },
  )
  .with_record_limit(record_max_bytes)
  .with_buffer(buffer);
  let startup_note = match startup_exec_cap {
    Some(cap) if cap < executions => {
      format!(" (startup cap {cap} until first prepared)")
    },
    _ => String::new(),
  };
  say(&format!(
    "host budget {} GiB process-wide ({}): {} GiB shared records, {} GiB workspace per GPU{}; record share {} GiB ({held} records held: {} executing per GPU, one queued and one proving per lane); concurrent executions admitted by predicted record with {} GiB overshoot buffer (deadlock escape only when idle), on up to {executions} executor threads{startup_note}; {} prepared queue slots; {cells} trace cells",
    format_gib(host.limit),
    if cfg.max_ram_bytes == 0 {
      format!(
        "default host budget (<= {} GiB/lane, MemTotal less {}% reserved)",
        record_pool::host::DEFAULT_MAX_BUDGET_BYTES >> 30,
        record_pool::host::RESERVED_PERCENT
      )
    } else {
      "--max-ram".into()
    },
    format_gib(host.records),
    format_gib(host.workspace),
    if host.resident == 0 {
      String::new()
    } else {
      format!(", {} GiB resident", format_gib(host.resident))
    },
    format_gib(share),
    ixon::shard::EXECUTIONS_PER_GPU,
    format_gib(buffer),
    prepared_queue_capacity(cfg.lanes),
  ));
  say(&format!(
    "per-record ceiling {} GiB; oversized environment claims are bisected automatically",
    format_gib(pool.record_limit())
  ));

  Ok(Pass {
    prepared,
    specs,
    root_slot,
    root_children,
    leaf_slot,
    slot_level,
    owned,
    store_dir,
    cache_dir,
    index_dir,
    fresh: cfg.fresh,
    executions,
    startup_exec_cap,
    host_limit: host.limit,
    share,
    buffer,
    claim_predictions,
    wrap_budget: Some(host.limit),
    claims_only: cfg.claims_only,
    pool,
    accounted: memory_trace::Accounted {
      workspace: host.workspace * cfg.lanes,
      resident: host.resident,
    },
    lanes,
  })
}

/// What persisted state fills before a pass dispatches anything: cached
/// joins with the subtrees they retire, and claims the index still proves.
struct Resumed<S> {
  slots: Vec<Option<Arc<S>>>,
  retired: Vec<bool>,
  claim_done: Vec<bool>,
}

fn resume_pass<B: Backend>(
  backend: &B,
  pass: &Pass<B>,
  run_completed: &FxHashSet<Address>,
) -> Resumed<BackendSlot<B>> {
  let count = pass.specs.len();
  let shards = pass.shards();
  let run = pass.run();
  let lane = &pass.lanes[0];
  // Cached joins from the root down retire their subtrees. Under `--fresh`,
  // only joins completed in the *current* run (`run_completed`) are eligible.
  let mut slots: Vec<Option<Arc<BackendSlot<B>>>> = vec![None; count];
  let mut retired = vec![false; count];
  let joins = if pass.claims_only || (pass.fresh && run_completed.is_empty()) {
    0
  } else {
    pass.root_slot
  };
  for index in (0..joins).rev() {
    let spec = &pass.specs[index];
    if retired[index]
      || spec.kind != ChildKind::Aggr
      || (pass.fresh && !run_completed.contains(&spec.cache_key))
    {
      continue;
    }
    let Some((proof, address)) = load_cached(
      run.store_dir,
      run.cache_dir,
      index,
      spec,
      |bytes| backend.decode_proof(bytes),
      |outer, proof| backend.verify_on(lane, ChildKind::Aggr, outer, proof),
    ) else {
      continue;
    };
    slots[index] = Some(Arc::new(BackendSlot::<B> {
      kind: ChildKind::Aggr,
      statement: spec.statement.clone(),
      outer_claim: spec.outer_claim.clone(),
      proof,
      proof_address: Some(address),
      claims_bytes: backend.claims_bytes(&spec.outer_claim),
    }));
    let mut stack = spec.op.children().to_vec();
    while let Some(slot) = stack.pop() {
      if retired[slot] {
        continue;
      }
      retired[slot] = true;
      stack.extend(pass.specs[slot].op.children().iter().copied());
    }
  }
  // Indexed claim proofs stand in for their claims. A claim retired under
  // a cached join is still loaded when the index holds its proof, so the
  // composed verdict can verify it independently.
  let mut claim_done = vec![false; shards];
  let resumed: Vec<Option<BackendSlot<B>>> = (0..shards)
    .into_par_iter()
    .map(|shard| {
      if pass.fresh {
        let digest =
          Address::hash(&pass.prepared.shards[shard].statement.claim_bytes);
        if !run_completed.contains(&digest) {
          return None;
        }
      }
      let index_dir = pass.index_dir.as_deref()?;
      resume_leaf(backend, lane, run, index_dir, pass.leaf_slot[shard], shard)
    })
    .collect();
  let mut reused = 0usize;
  for (shard, slot) in resumed.into_iter().enumerate() {
    if let Some(slot) = slot {
      slots[pass.leaf_slot[shard]] = Some(Arc::new(slot));
      claim_done[shard] = true;
      reused += 1;
    } else if retired[pass.leaf_slot[shard]] {
      claim_done[shard] = true;
    }
  }
  let cached_joins = slots
    .iter()
    .enumerate()
    .filter(|(i, s)| {
      s.is_some()
        && *i != pass.root_slot
        && !matches!(pass.specs[*i].op, PlanOp::Leaf(_))
    })
    .count();
  say(&format!(
    "{shards} claims ({reused} reused from the index, {} retired under cached joins without an indexed proof), {} joins ({cached_joins} cached)",
    claim_done.iter().filter(|d| **d).count() - reused,
    count - shards
  ));
  Resumed { slots, retired, claim_done }
}

/// The dispatch state of a running pass: which plan slots are proven,
/// queued, or executing, and how the pass ended.
struct Scheduler<'a, B: Backend> {
  pass: &'a Pass<B>,
  manifest: &'a ShardManifest,
  started: Instant,
  slots: Vec<Option<Arc<BackendSlot<B>>>>,
  retired: Vec<bool>,
  claim_done: Vec<bool>,
  claim_queue: VecDeque<usize>,
  /// Joins queued or executing.
  dispatched: FxHashSet<usize>,
  /// Joins currently executing on CPU (not yet in `item_queue`).
  executing_joins: usize,
  /// Prepared claims waiting in `item_queue` for a GPU proving lane to pop.
  queued_claims: usize,
  /// Prepared joins waiting in `item_queue` for a GPU proving lane to pop.
  queued_joins: usize,
  /// Whether each proving worker lane is currently executing a proof (whose
  /// host workspace is already reflected in live OS RSS).
  proving_workers: Vec<bool>,
  /// Whether each proving worker lane is currently proving an aggregate join
  /// or root (`~85-97 GiB` quad-join record).
  proving_joins: Vec<bool>,
  /// Timestamp when each proving lane started its active aggregate join, used
  /// to pace Phase-2 join-behind-join overlap safely into the tail of proving.
  proving_join_started: Vec<Option<Instant>>,
  claim_prove_secs: f64,
  claim_prove_seeded: bool,
  join_prove_secs: f64,
  join_prove_seeded: bool,
  join_exec_secs: f64,
  join_exec_seeded: bool,
  join_timing: JoinTimingStats,
  root_dispatched: bool,
  free_executors: usize,
  in_flight: usize,
  /// Claims whose records exceed the per-record ceiling, split once the
  /// active work drains.
  to_split: BTreeSet<u32>,
  root_address: Option<String>,
  failure: Option<String>,
  /// The measured record of each plan slot executed in this pass.
  slot_record: Vec<Option<usize>>,
  largest_aggregation: Option<usize>,
  /// The prediction each queued or executing unit was admitted by.
  predictions: FxHashMap<Work, Prediction>,
  executing: usize,
  /// Whether at least one unit has finished execution and entered the prover
  /// queue in this pass (unlocks full execution concurrency after startup).
  first_prepared: bool,
  admission: AdmissionStats,
  /// Measured claim records by manifest shard id.
  measured: FxHashMap<u32, u64>,
  /// Claim digests and join cache keys proven during the current run.
  completed_keys: FxHashSet<Address>,
}

impl<'a, B: Backend> Scheduler<'a, B> {
  fn new(
    pass: &'a Pass<B>,
    manifest: &'a ShardManifest,
    selected: Option<&BTreeSet<u32>>,
    started: Instant,
    resumed: Resumed<BackendSlot<B>>,
  ) -> Self {
    let Resumed { slots, retired, mut claim_done } = resumed;
    if let Some(selected) = selected {
      for (shard, done) in claim_done.iter_mut().enumerate() {
        if !selected.contains(&pass.prepared.shards[shard].original_id) {
          *done = true;
        }
      }
    }
    let ops: Vec<PlanOp> = pass.specs.iter().map(|spec| spec.op).collect();
    let claim_queue =
      order_claim_queue(&ops, &pass.claim_predictions, &claim_done);
    Self {
      pass,
      manifest,
      started,
      slots,
      retired,
      claim_done,
      claim_queue,
      dispatched: FxHashSet::default(),
      executing_joins: 0,
      queued_claims: 0,
      queued_joins: 0,
      proving_workers: vec![false; pass.lanes.len()],
      proving_joins: vec![false; pass.lanes.len()],
      proving_join_started: vec![None; pass.lanes.len()],
      claim_prove_secs: DEFAULT_CLAIM_PROVE_SECS,
      claim_prove_seeded: false,
      join_prove_secs: DEFAULT_JOIN_PROVE_SECS,
      join_prove_seeded: false,
      join_exec_secs: DEFAULT_JOIN_EXEC_SECS,
      join_exec_seeded: false,
      join_timing: JoinTimingStats::default(),
      root_dispatched: false,
      free_executors: pass.executions,
      in_flight: 0,
      to_split: BTreeSet::new(),
      root_address: None,
      failure: None,
      slot_record: vec![None; pass.specs.len()],
      largest_aggregation: None,
      predictions: FxHashMap::default(),
      executing: 0,
      first_prepared: false,
      admission: AdmissionStats {
        share: pass.share,
        buffer: pass.buffer,
        ..Default::default()
      },
      measured: FxHashMap::default(),
      completed_keys: FxHashSet::default(),
    }
  }

  fn work_name(&self, work: Work) -> String {
    match work {
      Work::Claim(shard) => {
        format!("claim {}", self.pass.prepared.shards[shard].original_id)
      },
      Work::Join(slot) => format!("join {slot}"),
      Work::Root => "root".to_string(),
    }
  }

  fn elapsed(&self) -> u64 {
    self.started.elapsed().as_secs()
  }

  fn idle(&self) -> bool {
    self.in_flight == 0 && self.free_executors == self.pass.executions
  }

  fn finished(&self) -> bool {
    self.failure.is_some() || self.root_address.is_some()
  }

  /// Proving lanes currently executing a proof (whose host workspace is
  /// already materialized inside live process RSS).
  fn proving_lanes(&self) -> usize {
    self.proving_workers.iter().filter(|&&active| active).count()
  }

  /// Proving lanes currently proving an aggregate join or root.
  fn proving_join_count(&self) -> usize {
    self.proving_joins.iter().filter(|&&active| active).count()
  }

  /// Elapsed proving seconds of an actively proving aggregate join, if any.
  fn proving_join_elapsed_secs(&self) -> Option<f64> {
    self
      .proving_join_started
      .iter()
      .flatten()
      .map(|started| started.elapsed().as_secs_f64())
      .next()
  }

  fn prepared_waiting(&self) -> usize {
    self.queued_claims + self.queued_joins
  }

  fn active_non_proving_joins(&self) -> usize {
    self.executing_joins + self.queued_joins
  }

  #[allow(clippy::cast_precision_loss)]
  fn prepared_gpu_secs(&self) -> f64 {
    self.queued_claims as f64 * self.claim_prove_secs
      + self.queued_joins as f64 * self.join_prove_secs
  }

  /// Highest-level ready join eligible to backfill an idle executor slot when
  /// the head leaf claim is temporarily blocked on RAM admission, keeping at
  /// most `lane_count` executing/queued joins so prepared claims always retain
  /// queue capacity.
  fn backfill_ready_join(&self) -> Option<usize> {
    let pass = self.pass;
    if pass.claims_only || self.active_non_proving_joins() >= pass.lanes.len() {
      return None;
    }
    (0..pass.root_slot)
      .filter(|&index| {
        if self.retired[index]
          || self.slots[index].is_some()
          || self.dispatched.contains(&index)
        {
          return false;
        }
        let children = pass.specs[index].op.children();
        !children.is_empty()
          && children.iter().all(|&child| self.slots[child].is_some())
      })
      .max_by_key(|&index| (pass.slot_level[index], Reverse(index)))
  }

  /// The next unit an executor can take from the unified mixed Claim+Join
  /// queue: proactively dispatches ready joins (prioritizing highest tree
  /// level) when the GPU prepared queue is hungry or has fewer queued proving
  /// seconds than a join's CPU execution time, while keeping claims primary
  /// when the GPU has ample runway, then up to `prepared_queue_capacity(lanes)`
  /// joins while tail leaves finish, and finally uncapped joins and the root.
  fn next_work(&self) -> Option<Work> {
    let pass = self.pass;
    let next_claim = self.claim_queue.front().copied();
    if pass.claims_only {
      return next_claim.map(Work::Claim);
    }
    let lane_count = pass.lanes.len();
    let prepared_waiting = self.prepared_waiting();
    let active_non_proving_joins = self.active_non_proving_joins();
    let prepared_gpu_secs = self.prepared_gpu_secs();
    let ready_join = (0..pass.root_slot)
      .filter(|&index| {
        if self.retired[index]
          || self.slots[index].is_some()
          || self.dispatched.contains(&index)
        {
          return false;
        }
        let children = pass.specs[index].op.children();
        !children.is_empty()
          && children.iter().all(|&child| self.slots[child].is_some())
      })
      .max_by_key(|&index| (pass.slot_level[index], Reverse(index)));
    // On large real host budgets (`>= 1 GiB`) with heavy ~90 GiB quad-joins,
    // drain leaf claims first at full executor saturation (`in_flight <= 4`,
    // avoiding post-join leaf gaps and `join + 2 leaves` RAM collisions), then
    // overlap `join 0` behind the final leaf and pipeline consecutive L1
    // quad-joins 1-behind-1 once `0` leaves remain (`~207 GiB` peak RSS, `0s`
    // join-exec idle). Binary-join runs keep normal backfill interleaving.
    let has_quad_joins = pass
      .specs
      .iter()
      .any(|spec| matches!(spec.op, PlanOp::QuadJoin(_)));
    if has_quad_joins
      && pass.host_limit >= LIVE_RSS_GUARD_MIN_BUDGET
      && let Some(claim) = next_claim
    {
      return Some(Work::Claim(claim));
    }
    #[allow(clippy::cast_precision_loss)]
    let lookahead_secs = self.join_exec_secs * lane_count as f64;
    let can_proactively_join = active_non_proving_joins < lane_count
      && (prepared_waiting < lane_count
        || (prepared_waiting < prepared_queue_capacity(lane_count)
          && prepared_gpu_secs < lookahead_secs));
    if next_claim.is_some() && !can_proactively_join {
      return next_claim.map(Work::Claim);
    }
    let all_claims_done = self.claim_done.iter().all(|d| *d);
    let root_ready = !self.root_dispatched
      && !pass.root_children.is_empty()
      && pass.root_children.iter().all(|&child| self.slots[child].is_some());
    select_next_work(ScheduleState {
      claims_only: pass.claims_only,
      next_claim,
      all_claims_done,
      active_non_proving_joins,
      prepared_waiting,
      prepared_gpu_secs,
      join_exec_secs: self.join_exec_secs,
      lane_count,
      ready_join,
      root_ready,
    })
  }

  /// The plan slots `work` joins.
  fn inputs(&self, work: Work) -> PlanChildren {
    match work {
      Work::Claim(_) => PlanChildren::empty(),
      Work::Join(slot) => self.pass.specs[slot].op.children(),
      Work::Root => self.pass.root_children,
    }
  }

  /// The proven inputs `work` joins.
  fn children(&self, work: Work) -> Vec<Arc<BackendSlot<B>>> {
    self
      .inputs(work)
      .iter()
      .map(|&child| self.slots[child].clone().unwrap())
      .collect()
  }

  /// Whether `work` is an aggregation with at least one leaf claim input.
  fn has_leaf_input(&self, work: Work) -> bool {
    self
      .inputs(work)
      .iter()
      .any(|&child| matches!(self.pass.specs[child].op, PlanOp::Leaf(_)))
  }

  /// The record `work` is admitted by, scaled by live actual/predicted
  /// calibration once enough samples have completed.
  fn predict(&self, work: Work) -> Prediction {
    match work {
      Work::Claim(shard) => {
        let base = self.pass.claim_predictions[shard];
        if base.basis == Basis::Model {
          let mut scaled =
            scale_prediction(base, self.admission.model_calibration_factor());
          if self.admission.claims.len() >= 3 {
            let max_obs = self
              .admission
              .claims
              .iter()
              .map(|&(_, actual)| actual)
              .max()
              .unwrap_or(0);
            if max_obs > 0 {
              // Prevent a single high-frontier outlier from inflating
              // remaining balanced leaves to 1.6-1.8x the heaviest observed
              // leaf and starving concurrent executors.
              let cap = max_obs.saturating_mul(21).div_ceil(20);
              scaled.bytes = scaled.bytes.min(cap);
            }
          }
          scaled
        } else {
          base
        }
      },
      Work::Join(_) | Work::Root => {
        let children = self.inputs(work);
        let mut records = [None; 4];
        for (slot_out, &child) in records.iter_mut().zip(children.iter()) {
          *slot_out = self.slot_record[child];
        }
        let base = aggregation_prediction(
          self.largest_aggregation,
          &records[..children.len()],
        );
        if base.basis == Basis::Inputs {
          let factor = if self.has_leaf_input(work) {
            self.admission.leaf_aggr_input_calibration_factor()
          } else {
            self.admission.aggr_input_calibration_factor()
          };
          if factor.is_some() {
            let mut scaled = scale_prediction(base, factor);
            if children.len() > 2
              && self.has_leaf_input(work)
              && let Some(largest) = self.largest_aggregation
            {
              // A `k = 4` quad-join verifies 4 child proofs (scaling roughly
              // with total child shard count, not linearly with the heaviest
              // single leaf's execution record). Cap calibrated charges at
              // `1.25 * largest` observed aggregation (at least `base.bytes`)
              // so heavy late leaves do not inflate quad-join charges past the
              // shared record budget and stall GPU backfill.
              let cap = largest.saturating_mul(5).div_ceil(4).max(base.bytes);
              scaled.bytes = scaled.bytes.min(cap);
            }
            scaled
          } else if children.len() > 2 && self.pass.host_limit >= LIVE_RSS_GUARD_MIN_BUDGET {
            // Uncalibrated `k = 4` quad-join predictor (before sample #1
            // calibrates live ratios): a quad-join verifies 4 child proofs
            // (scaling roughly with total child shard count: `~37–45 GiB` on
            // compact `Init-4`/`Init-32` leaves, `~68–88 GiB` on heavy
            // `Mathlib-16` `35–55 GiB` leaves with 50–75 child shards). Scale
            // `2 * max_child` clamped to `[65 GiB, 90 GiB]` so compact-leaf
            // runs keep a safe `65 GiB` floor, heavy-leaf runs never launch an
            // uncalibrated quad-join on top of two `50+ GiB` leaves (preventing
            // Linux OOM), and consecutive L1 quad-joins (`~75 + ~85 GiB`) still
            // overlap execution with proving inside a `~182 GiB` record pool!
            const QUAD_JOIN_INITIAL_RECORD_BYTES: usize = 65 << 30;
            const QUAD_JOIN_INITIAL_MAX_BYTES: usize = 90 << 30;
            let scaled_initial = base
              .bytes
              .saturating_mul(2)
              .min(QUAD_JOIN_INITIAL_MAX_BYTES);
            let floor = self
              .largest_aggregation
              .unwrap_or(QUAD_JOIN_INITIAL_RECORD_BYTES)
              .max(QUAD_JOIN_INITIAL_RECORD_BYTES)
              .max(scaled_initial);
            Prediction {
              bytes: base.bytes.max(floor),
              basis: base.basis,
            }
          } else {
            base
          }
        } else {
          base
        }
      },
    }
  }

  /// Executor threads holding work: executing, or holding an executed
  /// record until the prepared queue takes it.
  fn busy_executors(&self) -> usize {
    self.pass.executions - self.free_executors
  }

  /// Whether startup concurrency throttling should hold back further
  /// dispatches until the first prepared item reaches the prover queue.
  fn startup_throttled(&self) -> bool {
    !self.first_prepared
      && self
        .pass
        .startup_exec_cap
        .is_some_and(|cap| self.busy_executors() >= cap)
  }

  /// Accounts for `work` having left for an executor, admitted by
  /// `prediction`.
  fn queued(&mut self, work: Work, prediction: Prediction) {
    self.free_executors -= 1;
    self.in_flight += 1;
    self.predictions.insert(work, prediction);
    say(&format!(
      "{} dispatched at +{}s: predicted record {}, charge {} GiB",
      self.work_name(work),
      self.elapsed(),
      prediction.describe(),
      format_gib(prediction.bytes.min(self.pass.pool.record_limit())),
    ));
    match work {
      Work::Claim(shard) => {
        if let Some(pos) = self.claim_queue.iter().position(|&s| s == shard) {
          self.claim_queue.remove(pos);
        }
      },
      Work::Join(slot) => {
        self.dispatched.insert(slot);
        self.executing_joins += 1;
      },
      Work::Root => self.root_dispatched = true,
    }
  }

  /// Every claim's slot, in manifest shard order.
  fn leaves(&self) -> Vec<Option<Arc<BackendSlot<B>>>> {
    self.pass.leaf_slot.iter().map(|&slot| self.slots[slot].clone()).collect()
  }

  fn handle(&mut self, event: BackendEvent<B>) {
    match event {
      Event::ExecutionStarted { executor, work } => {
        self.executing += 1;
        self.admission.peak_executing =
          self.admission.peak_executing.max(self.executing);
        say(&format!(
          "executor {executor}: {} execution started at +{}s ({} executing)",
          self.work_name(work),
          self.elapsed(),
          self.executing,
        ));
      },
      Event::Prepared { executor, work, record_bytes, secs } => {
        self.executing -= 1;
        match work {
          Work::Claim(_) => {
            self.queued_claims += 1;
          },
          Work::Join(_) => {
            self.executing_joins -= 1;
            self.queued_joins += 1;
            self.join_exec_secs =
              update_ema(self.join_exec_secs, secs, &mut self.join_exec_seeded);
            self.join_timing.record_exec(secs);
          },
          Work::Root => {},
        }
        self.first_prepared = true;
        self.executed(work, record_bytes);
        let predicted = self.predictions.remove(&work);
        #[allow(clippy::cast_precision_loss)]
        let against = predicted.map_or_else(String::new, |prediction| {
          format!(
            ", predicted {} GiB, actual/predicted {:.2}",
            format_gib(prediction.bytes),
            record_bytes as f64 / prediction.bytes.max(1) as f64
          )
        });
        say(&format!(
          "executor {executor}: {} executed in {secs:.1}s, record {record_bytes} B ({} GiB{against}) at +{}s",
          self.work_name(work),
          format_gib(record_bytes),
          self.elapsed(),
        ));
      },
      Event::PrepAvailable => {
        self.free_executors += 1;
      },
      Event::PrepFailed { executor, work, failure, secs } => {
        self.executing -= 1;
        self.predictions.remove(&work);
        self.free_executors += 1;
        self.in_flight -= 1;
        if matches!(work, Work::Join(_)) {
          self.executing_joins -= 1;
        }
        if matches!(failure, PrepareFailure::MemoryContention) {
          self.admission.cancellations += 1;
          self.admission.discarded_secs += secs;
        }
        self.prep_failed(executor, work, failure);
      },
      Event::Proving { worker, work } => {
        if let Some(active) = self.proving_workers.get_mut(worker) {
          *active = true;
        }
        let is_join = matches!(work, Work::Join(_) | Work::Root);
        if let Some(join_active) = self.proving_joins.get_mut(worker) {
          *join_active = is_join;
        }
        if let Some(started) = self.proving_join_started.get_mut(worker) {
          *started = is_join.then(Instant::now);
        }
        match work {
          Work::Claim(_) => {
            self.queued_claims = self.queued_claims.saturating_sub(1);
          },
          Work::Join(_) => {
            self.queued_joins = self.queued_joins.saturating_sub(1);
          },
          Work::Root => {},
        }
        say(&format!(
          "worker {worker}: {} proving started at +{}s",
          self.work_name(work),
          self.elapsed(),
        ));
      },
      Event::ProveFinished { worker } => {
        if let Some(active) = self.proving_workers.get_mut(worker) {
          *active = false;
        }
        if let Some(join_active) = self.proving_joins.get_mut(worker) {
          *join_active = false;
        }
        if let Some(started) = self.proving_join_started.get_mut(worker) {
          *started = None;
        }
      },
      Event::Proven { worker, work, result, secs } => {
        self.in_flight -= 1;
        match (work, result) {
          (Work::Claim(shard), Ok(slot)) => {
            self.claim_prove_secs = update_ema(
              self.claim_prove_secs,
              secs,
              &mut self.claim_prove_seeded,
            );
            self.slots[self.pass.leaf_slot[shard]] = Some(slot);
            self.claim_done[shard] = true;
            self.completed_keys.insert(Address::hash(
              &self.pass.prepared.shards[shard].statement.claim_bytes,
            ));
            say(&format!(
              "worker {worker}: claim {} proven at +{}s ({} left)",
              self.pass.prepared.shards[shard].original_id,
              self.elapsed(),
              self.claim_done.iter().filter(|d| !**d).count()
            ));
          },
          (Work::Join(slot), Ok(proof)) => {
            self.join_prove_secs = update_ema(
              self.join_prove_secs,
              secs,
              &mut self.join_prove_seeded,
            );
            self.join_timing.record_prove(secs);
            self.slots[slot] = Some(proof);
            self.completed_keys.insert(self.pass.specs[slot].cache_key.clone());
            say(&format!(
              "worker {worker}: join {slot} published at +{}s",
              self.elapsed()
            ));
          },
          (_, Err(error)) => {
            self.failure = Some(format!("{}: {error}", self.work_name(work)));
          },
          (Work::Root, Ok(_)) => {
            unreachable!("root reports through RootProven")
          },
        }
      },
      Event::RootProven { worker, result } => {
        if let Some(active) = self.proving_workers.get_mut(worker) {
          *active = false;
        }
        if let Some(join_active) = self.proving_joins.get_mut(worker) {
          *join_active = false;
        }
        if let Some(started) = self.proving_join_started.get_mut(worker) {
          *started = None;
        }
        match result {
          Ok(address) => {
            say(&format!(
              "worker {worker}: root proven at +{}s",
              self.elapsed()
            ));
            self.root_address = Some(address);
          },
          Err(error) => self.failure = Some(format!("root: {error}")),
        }
      },
    }
  }

  /// Records `work`'s measured record for later predictions and the run's
  /// summary.
  fn executed(&mut self, work: Work, bytes: usize) {
    let predicted = self.predictions.get(&work).map(|p| p.bytes);
    match work {
      Work::Claim(shard) => {
        let model = self.pass.claim_predictions[shard];
        if model.basis == Basis::Model {
          self.admission.model.push((model.bytes, bytes));
        }
        self.slot_record[self.pass.leaf_slot[shard]] = Some(bytes);
        self.measured.insert(
          self.pass.prepared.shards[shard].original_id,
          u64::try_from(bytes).unwrap_or(u64::MAX),
        );
        if let Some(predicted) = predicted {
          self.admission.claims.push((predicted, bytes));
        }
      },
      Work::Join(_) | Work::Root => {
        let slot = match work {
          Work::Join(slot) => slot,
          _ => self.pass.root_slot,
        };
        let inputs = self.inputs(work);
        if !inputs.is_empty()
          && inputs.iter().all(|&child| self.slot_record[child].is_some())
        {
          let max_in = inputs
            .iter()
            .filter_map(|&child| self.slot_record[child])
            .max()
            .unwrap_or(0);
          let pair = (max_in, bytes);
          if self.has_leaf_input(work) {
            self.admission.leaf_aggr_inputs.push(pair);
          } else {
            self.admission.aggr_inputs.push(pair);
          }
        }
        self.slot_record[slot] = Some(bytes);
        self.largest_aggregation =
          Some(self.largest_aggregation.map_or(bytes, |b| b.max(bytes)));
        if let Some(predicted) = predicted {
          self.admission.aggregations.push((predicted, bytes));
        }
      },
    }
  }

  /// A contended execution is requeued; one over the record ceiling marks
  /// its claim for splitting, and anything else ends the pass.
  fn prep_failed(
    &mut self,
    executor: usize,
    work: Work,
    failure: PrepareFailure,
  ) {
    match failure {
      PrepareFailure::MemoryContention => {
        say(&format!(
          "executor {executor}: {} released for memory contention; requeued",
          self.work_name(work)
        ));
        match work {
          Work::Claim(shard) => self.claim_queue.push_back(shard),
          Work::Join(slot) => {
            self.dispatched.remove(&slot);
          },
          Work::Root => self.root_dispatched = false,
        }
      },
      PrepareFailure::OverRecordCap { bytes, cap } => {
        let Work::Claim(shard) = work else {
          self.failure = Some(format!(
            "{}: aggregation record needs {bytes} B, above the {cap} B per-record ceiling; an aggregation execution cannot be split as an environment claim",
            self.work_name(work)
          ));
          return;
        };
        let id = self.pass.prepared.shards[shard].original_id;
        let source = self
          .manifest
          .shards
          .iter()
          .find(|s| s.id == id)
          .expect("prepared claim belongs to the manifest");
        if source.blocks.len() > 1 {
          self.to_split.insert(id);
          say(&format!(
            "claim {id}: record needs {bytes} B, above the {cap} B per-record ceiling; draining active work before splitting this claim"
          ));
        } else {
          self.failure = Some(format!(
            "claim {id}: record needs {bytes} B, above the {cap} B per-record ceiling; its single atomic block cannot be split further"
          ));
        }
      },
      PrepareFailure::Other(error) => {
        self.failure = Some(format!("{}: {error}", self.work_name(work)));
      },
    }
  }
}

fn run_manifest<B: Backend>(
  cfg: &Config,
  backend: &B,
  env: &ixon::Env,
  manifest: &ShardManifest,
  selected: Option<&BTreeSet<u32>>,
  cache_root: &Path,
  record_max_bytes: usize,
  binding: Option<&BindingProof<B>>,
  started: Instant,
  pool_stats: &mut PoolStats,
  admission: &mut AdmissionStats,
  measured: &mut FxHashMap<u32, u64>,
  run_completed: &mut FxHashSet<Address>,
) -> Result<PassOutcome, String> {
  let pass =
    plan_pass(cfg, backend, env, manifest, cache_root, record_max_bytes)?;
  let resumed = resume_pass(backend, &pass, run_completed);
  let run = pass.run();
  let _memory_trace =
    memory_trace::MemoryTrace::start(&pass.pool, pass.accounted, started);

  let (events_tx, events_rx) = mpsc::channel::<BackendEvent<B>>();
  let trimmer = BackgroundTrimmer::new(pass.host_limit);
  let post_prove_stats = PostProveStats::default();
  let aborted = AtomicBool::new(false);
  let prep_queue = WorkQueue::<Prep<B>>::new(pass.executions);
  let item_queue =
    WorkQueue::<Item<B>>::new(prepared_queue_capacity(cfg.lanes));
  let plan_ops: Vec<PlanOp> = pass.specs.iter().map(|spec| spec.op).collect();
  let initially_done: Vec<bool> =
    resumed.slots.iter().map(Option::is_some).collect();
  let prove_priority = ProvePriority::new(
    &plan_ops,
    &pass.leaf_slot,
    &pass.slot_level,
    &initially_done,
  );
  let outcome = thread::scope(|scope| -> Result<PassOutcome, String> {
    let _shutdown = ShutdownRun {
      pool: &pass.pool,
      prep: &prep_queue,
      items: &item_queue,
      trimmer: &trimmer,
      aborted: &aborted,
    };
    {
      let trimmer = &trimmer;
      scope.spawn(move || trimmer.run());
    }
    for executor in 0..pass.executions {
      let events = events_tx.clone();
      let (pass, prep, items, trimmer) =
        (&pass, &prep_queue, &item_queue, &trimmer);
      scope.spawn(move || {
        prepare_loop(
          backend,
          &pass.lanes[0],
          run,
          executor,
          env,
          &pass.prepared.inert,
          &pass.owned,
          prep,
          items,
          trimmer,
          &events,
        )
      });
    }
    for (worker, lane) in pass.lanes.iter().enumerate() {
      let (post_prove_tx, post_prove_rx) = mpsc::channel::<PostProveJob<B>>();
      {
        let events = events_tx.clone();
        let (pass, aborted, stats) = (&pass, &aborted, &post_prove_stats);
        scope.spawn(move || {
          post_prove_loop(
            backend,
            run,
            &pass.prepared,
            &pass.leaf_slot,
            pass.index_dir.as_deref(),
            &post_prove_rx,
            aborted,
            stats,
            &events,
          )
        });
      }
      let events = events_tx.clone();
      let (pass, items, priority, trimmer) =
        (&pass, &item_queue, &prove_priority, &trimmer);
      scope.spawn(move || {
        prove_loop(
          backend,
          lane,
          run,
          worker,
          &pass.prepared,
          binding,
          items,
          priority,
          &pass.pool,
          &post_prove_tx,
          trimmer,
          &events,
        )
      });
    }
    drop(events_tx);

    let mut scheduler =
      Scheduler::new(&pass, manifest, selected, started, resumed);
    let mut verdict: Option<
      thread::ScopedJoinHandle<'_, (Vec<String>, usize)>,
    > = None;
    loop {
      let mut pure_join_wake: Option<Duration> = None;
      while scheduler.free_executors > 0
        && scheduler.to_split.is_empty()
        && !scheduler.startup_throttled()
      {
        let Some(next_work) = scheduler.next_work() else {
          break;
        };
        let mut live_rss = memory_trace::current_rss_bytes();
        let mut live_mem_available = memory_trace::mem_available_bytes();
        let mut trimmed_for_rss = false;
        // `pass.pool.admit` already accounts for 100% of every executing and
        // queued record; `live_rss` already includes the portion already
        // materialized by running executors (~50% on average), so charging
        // half of `pending_predicted_bytes` avoids double-counting 50-100 GiB
        // of phantom RAM and starving concurrent executors while still keeping
        // live OS RSS strictly bounded.
        let pending_predicted = pass.pool.pending_predicted_bytes() / 2;
        let idle_workspace = idle_workspace_bytes(
          pass.accounted.workspace,
          pass.lanes.len(),
          scheduler.proving_lanes(),
        );
        let in_flight = scheduler.in_flight;
        let guaranteed = in_flight == 0;
        let proving_joins = scheduler.proving_join_count();
        let non_proving_joins = scheduler.active_non_proving_joins();
        let all_leaves_done = scheduler.claim_queue.is_empty()
          && scheduler.claim_done.iter().all(|&done| done);
        let proving_join_elapsed =
          scheduler.proving_join_elapsed_secs().unwrap_or(0.0);
        let mut try_admit_work = |cand: Work| -> Result<Option<(Work, Prediction, RecordReservation)>, String> {
          // Always return freed leaf/join glibc pages to the OS before
          // evaluating host RSS for a ~90-105 GiB aggregate join or root so
          // stale arenas from just-finished claims never distort RSS or push
          // a concurrent join into OOM.
          if matches!(cand, Work::Join(_) | Work::Root)
            && pass.host_limit >= LIVE_RSS_GUARD_MIN_BUDGET
            && !trimmed_for_rss
          {
            trimmed_for_rss = true;
            ix_common::release_host_memory();
            live_rss = memory_trace::current_rss_bytes();
            live_mem_available = memory_trace::mem_available_bytes();
          }
          // Never overlap two ~90-105 GiB aggregate join records at peak in
          // host RAM. Once all leaves are done and exactly one join is proving,
          // pace the next L1 join into the tail of the proving join via
          // `pure_join_pipeline_decision` (using conservative p90/max prove
          // timing + live OS `MemAvailable` + `pred_record_bytes` cushion) so
          // prove-time variance cannot collide two join records in host RAM.
          let pure_join_candidate = matches!(cand, Work::Join(_))
            && pass.host_limit >= LIVE_RSS_GUARD_MIN_BUDGET
            && all_leaves_done
            && proving_joins == 1
            && non_proving_joins == 0
            && scheduler.executing == 0
            && scheduler.prepared_waiting() == 0;
          let pred = scheduler.predict(cand);
          let mut pure_join_overlap_rss: Option<usize> = None;
          if matches!(cand, Work::Join(_) | Work::Root)
            && pass.host_limit >= LIVE_RSS_GUARD_MIN_BUDGET
            && (proving_joins > 0 || non_proving_joins > 0)
          {
            if !pure_join_candidate {
              return Ok(None);
            }
            let conservative_prove = scheduler
              .join_timing
              .conservative_prove_secs(scheduler.join_prove_secs);
            let conservative_exec = scheduler
              .join_timing
              .conservative_exec_secs(scheduler.join_exec_secs);
            match pure_join_pipeline_decision(
              live_rss,
              live_mem_available,
              pass.host_limit,
              pred.bytes,
              conservative_prove,
              conservative_exec,
              proving_join_elapsed,
            ) {
              JoinPipelineDecision::WaitForFinish => return Ok(None),
              JoinPipelineDecision::Delay(wait) => {
                pure_join_wake = Some(
                  pure_join_wake.map_or(wait, |prev| prev.min(wait)),
                );
                return Ok(None);
              },
              JoinPipelineDecision::AdmitNow { overlap_rss_bytes } => {
                pure_join_overlap_rss = Some(overlap_rss_bytes);
              },
            }
          }
          // Cap total concurrent leaves to `<= 4` (`in_flight < 4`) so five
          // ~50 GiB leaves can never coexist and exceed host RAM, and never
          // start a join on top of two executing leaves (whose records would
          // all peak together with the join).
          if matches!(cand, Work::Claim(_))
            && pass.host_limit >= LIVE_RSS_GUARD_MIN_BUDGET
          {
            if (non_proving_joins > 0 && in_flight >= 2)
              || (proving_joins > 0 && in_flight >= 3)
              || in_flight >= 4
            {
              return Ok(None);
            }
          }
          if matches!(cand, Work::Join(_))
            && pass.host_limit >= LIVE_RSS_GUARD_MIN_BUDGET
            && !all_leaves_done
            && (in_flight > 2 || scheduler.executing >= 2)
          {
            return Ok(None);
          }
          let rss_pred_bytes = pure_join_overlap_rss.unwrap_or(pred.bytes);
          if !rss_admits(
            live_rss,
            pending_predicted,
            idle_workspace,
            rss_pred_bytes,
            pass.host_limit,
            in_flight,
          ) {
            // If allocator-retained freed pages sit below `BackgroundTrimmer`'s
            // 85% threshold yet push `live_rss + pred.bytes` above `host_limit`,
            // purge freed pages once synchronously and re-sample RSS so ready
            // claims are never starved behind stale allocator arenas.
            if !trimmed_for_rss && pass.host_limit >= LIVE_RSS_GUARD_MIN_BUDGET {
              trimmed_for_rss = true;
              ix_common::release_host_memory();
              live_rss = memory_trace::current_rss_bytes();
            }
            if !rss_admits(
              live_rss,
              pending_predicted,
              idle_workspace,
              rss_pred_bytes,
              pass.host_limit,
              in_flight,
            ) {
              return Ok(None);
            }
          }
          // Charge 96% upfront on leaf claims (`in_flight < 4` cap enforced
          // above) so slight model overestimation never blocks a 4th leaf while
          // avoiding artificial `RecordPool::overshoot() > buffer` freezes;
          // joins charge 100% of predicted bytes.
          let pool_charge = if pass.host_limit >= LIVE_RSS_GUARD_MIN_BUDGET
            && matches!(cand, Work::Claim(_))
          {
            pred.bytes.saturating_mul(96).div_ceil(100)
          } else {
            pred.bytes
          };
          match pass
            .pool
            .admit(pool_charge, guaranteed)
            .map_err(|e| format!("record admission: {e:?}"))?
          {
            Some(reservation) => Ok(Some((cand, pred, reservation))),
            None => Ok(None),
          }
        };
        let admitted = if let Some(hit) = try_admit_work(next_work)? {
          Some(hit)
        } else {
          // Symmetric RAM/pool-pressure backfill:
          // 1. If a heavy join did not fit, try any fitting queued claim.
          // 2. If a heavy head claim did not fit, try a smaller ready join
          //    first, then scan `claim_queue` for the first lighter claim that
          //    fits both `rss_admits` and `pool.admit` (eliminating head-of-line
          //    GPU starvation behind an oversized outlier claim).
          let mut found = None;
          if matches!(next_work, Work::Claim(_))
            && let Some(join_slot) = scheduler.backfill_ready_join()
          {
            found = try_admit_work(Work::Join(join_slot))?;
          }
          if found.is_none()
            && matches!(next_work, Work::Claim(_) | Work::Join(_))
          {
            for &shard in &scheduler.claim_queue {
              let cand = Work::Claim(shard);
              if cand == next_work {
                continue;
              }
              if let Some(hit) = try_admit_work(cand)? {
                found = Some(hit);
                break;
              }
            }
          }
          found
        };
        let Some((work, prediction, reservation)) = admitted else {
          break;
        };
        let children = scheduler.children(work);
        prep_queue
          .push(
            Prep { work, children, reservation },
            matches!(work, Work::Claim(_)),
          )
          .map_err(|Prep { work, .. }| {
            let kind =
              if matches!(work, Work::Claim(_)) { "claim" } else { "join" };
            format!("execution queue closed before a {kind} was queued")
          })?;
        scheduler.queued(work, prediction);
        if work == Work::Root && verdict.is_none() {
          let (leaves, pass) = (scheduler.leaves(), &pass);
          verdict =
            Some(scope.spawn(move || {
              composed_verdict(backend, &pass.prepared, &leaves)
            }));
        }
      }
      if scheduler.idle() {
        let claims_proven = pass.claims_only
          && scheduler.claim_queue.is_empty()
          && scheduler.claim_done.iter().all(|done| *done);
        if scheduler.to_split.is_empty() && !claims_proven {
          scheduler.failure = Some(
            "scheduler stalled: nothing runs and nothing can be admitted"
              .to_string(),
          );
        }
        break;
      }
      let event = if let Some(wait) = pure_join_wake {
        match events_rx.recv_timeout(wait) {
          Ok(event) => event,
          Err(mpsc::RecvTimeoutError::Timeout) => continue,
          Err(mpsc::RecvTimeoutError::Disconnected) => {
            return Err("worker channel closed".into());
          },
        }
      } else {
        events_rx.recv().map_err(|e| format!("worker channel closed: {e}"))?
      };
      scheduler.handle(event);
      if scheduler.finished() {
        break;
      }
    }
    drop(_shutdown);
    admission.merge(std::mem::take(&mut scheduler.admission));
    measured.extend(scheduler.measured.drain());
    run_completed.extend(scheduler.completed_keys.drain());
    if let Some(error) = scheduler.failure {
      return Err(format!(
        "{error}; rerun the same command to resume from what was persisted"
      ));
    }
    if !scheduler.to_split.is_empty() {
      return Ok(PassOutcome::Refine(scheduler.to_split.into_iter().collect()));
    }
    if pass.claims_only {
      return claims_outcome(backend, &pass, selected, &scheduler.leaves());
    }
    let root = scheduler.root_address.ok_or("no root proof")?;
    let (failures, unproven) = verdict
      .ok_or("root proven before composed verdict started")?
      .join()
      .map_err(|payload| {
        format!("composed verdict thread panicked: {}", panic_text(&payload))
      })?;
    if failures.is_empty() {
      Ok(PassOutcome::Complete { root, unproven })
    } else {
      Err(failures.join("; "))
    }
  });
  let (verified_claims, verified_joins, verify_secs, persist_secs) =
    post_prove_stats.snapshot();
  if verified_claims + verified_joins > 0 {
    say(&format!(
      "background post-prove: {verified_claims} claims, {verified_joins} joins verified ({verify_secs:.2}s total batch_verify_s, {persist_secs:.2}s total persist_s)"
    ));
  }
  let (trims, trim_secs) = trimmer.stats();
  if trims > 0 {
    say(&format!(
      "background host memory trims: {trims} ({trim_secs:.2}s total trim_s)"
    ));
  }
  let stats = pass.pool.stats();
  pool_stats.peak_reserved = pool_stats.peak_reserved.max(stats.peak_reserved);
  pool_stats.waits += stats.waits;
  pool_stats.wait_time += stats.wait_time;
  pool_stats.retries += stats.retries;
  pool_stats.freezes += stats.freezes;
  pool_stats.frozen_time += stats.frozen_time;
  outcome
}

#[cfg(test)]
mod tests {
  use super::{
    Basis, PlanOp, Prediction, ProvePriority, ScheduleState, Work, WorkQueue,
    default_exec_jobs_per_lane, idle_workspace_bytes, order_claim_queue,
    parse_reshape_top_tree_levels, parse_startup_exec_jobs,
    prepared_queue_capacity, rss_admits, select_next_work, slot_levels,
  };

  #[test]
  fn default_exec_jobs_caps_at_six_per_lane() {
    assert_eq!(default_exec_jobs_per_lane(24, 1), 6);
    assert_eq!(default_exec_jobs_per_lane(64, 2), 6);
    assert_eq!(default_exec_jobs_per_lane(4, 2), 2);
    assert_eq!(default_exec_jobs_per_lane(1, 4), 1);
  }

  #[test]
  fn live_rss_guard_bounds_concurrency_without_deadlock() {
    let gib = 1usize << 30;
    let limit = 188 * gib;
    let workspace = 24 * gib;
    // With zero in-flight records, admission always proceeds to prevent deadlock.
    assert!(rss_admits(
      Some(200 * gib),
      80 * gib,
      workspace,
      40 * gib,
      limit,
      0
    ));
    // While any record is in flight (executing, queued, or proving), admission
    // requires live RSS + pending un-materialized predictions + workspace +
    // next prediction <= host_limit.
    assert!(rss_admits(Some(100 * gib), 0, workspace, 40 * gib, limit, 1));
    assert!(!rss_admits(
      Some(100 * gib),
      30 * gib,
      workspace,
      40 * gib,
      limit,
      1
    ));
    assert!(!rss_admits(Some(130 * gib), 0, workspace, 40 * gib, limit, 1));
    assert!(!rss_admits(Some(155 * gib), 0, 0, 40 * gib, limit, 2));
    // Synthetic sub-GiB test budgets bypass the live RSS guard.
    assert!(rss_admits(Some(200 * gib), 100 * gib, workspace, 512, 1024, 2));
    // Hosts without /proc/self/status RSS data allow admission.
    assert!(rss_admits(None, 80 * gib, workspace, 40 * gib, limit, 2));
  }

  #[test]
  fn live_rss_guard_blocks_burst_with_pending_predictions_and_workspace() {
    let gib = 1usize << 30;
    let host_limit = 180 * gib;
    let workspace = 24 * gib;
    let baseline_rss = 16 * gib;

    // Simulate a synchronous dispatch burst against stale `baseline_rss`:
    // Shard 0 (45 GiB) starts when `in_flight == 0`.
    assert!(rss_admits(
      Some(baseline_rss),
      0,
      workspace,
      45 * gib,
      host_limit,
      0
    ));
    // Shard 1 (45 GiB) sees shard 0's 45 GiB un-materialized pending bytes +
    // 24 GiB workspace -> 16 + 45 + 24 + 45 = 130 GiB <= 180 GiB -> fits.
    assert!(rss_admits(
      Some(baseline_rss),
      45 * gib,
      workspace,
      45 * gib,
      host_limit,
      1
    ));
    // Shard 2 (45 GiB) sees 90 GiB pending + 24 GiB workspace ->
    // 16 + 90 + 24 + 45 = 175 GiB <= 180 GiB -> fits.
    assert!(rss_admits(
      Some(baseline_rss),
      90 * gib,
      workspace,
      45 * gib,
      host_limit,
      2
    ));
    // Shard 3 (45 GiB) sees 135 GiB pending + 24 GiB workspace ->
    // 16 + 135 + 24 + 45 = 220 GiB > 180 GiB -> blocked even while live RSS
    // has not risen yet!
    assert!(!rss_admits(
      Some(baseline_rss),
      135 * gib,
      workspace,
      45 * gib,
      host_limit,
      3
    ));
  }

  #[test]
  fn idle_workspace_only_charges_non_proving_lanes() {
    let gib = 1usize << 30;
    assert_eq!(idle_workspace_bytes(24 * gib, 1, 0), 24 * gib);
    assert_eq!(idle_workspace_bytes(24 * gib, 1, 1), 0);
    assert_eq!(idle_workspace_bytes(48 * gib, 2, 0), 48 * gib);
    assert_eq!(idle_workspace_bytes(48 * gib, 2, 1), 24 * gib);
    assert_eq!(idle_workspace_bytes(48 * gib, 2, 2), 0);
    assert_eq!(idle_workspace_bytes(24 * gib, 0, 0), 0);
    assert_eq!(idle_workspace_bytes(24 * gib, 1, 3), 0);
  }

  #[test]
  fn live_rss_guard_admits_overlapping_execution_while_lane_proves() {
    let gib = 1usize << 30;
    let host_limit = 180 * gib;
    let total_workspace = 24 * gib;

    // 1-lane run while claim 0 is actively proving: live RSS (120 GiB) already
    // includes resident memory + claim 0's record + claim 0's active 24 GiB
    // prover workspace. Reserving only idle workspace (0 GiB) allows claim 1
    // (50 GiB) to overlap the proof (120 + 0 + 0 + 50 = 170 <= 180 GiB),
    // whereas double-counting the active workspace would have rejected it at
    // 194 GiB.
    let idle_ws = idle_workspace_bytes(total_workspace, 1, 1);
    assert_eq!(idle_ws, 0);
    assert!(rss_admits(Some(120 * gib), 0, idle_ws, 50 * gib, host_limit, 1));
    assert!(!rss_admits(
      Some(120 * gib),
      0,
      total_workspace,
      50 * gib,
      host_limit,
      1
    ));

    // Once claim 1 is admitted (`pending = 50 GiB`, `in_flight = 2`), a third
    // concurrent claim (50 GiB) is still blocked (120 + 50 + 0 + 50 = 220 >
    // 180 GiB) so peak RSS stays bounded by `--max-ram`.
    assert!(!rss_admits(
      Some(120 * gib),
      50 * gib,
      idle_ws,
      50 * gib,
      host_limit,
      2
    ));

    // 2-lane run with 1 lane proving and 1 lane idle reserves only the single
    // idle lane's workspace (24 GiB, not 48 GiB).
    let two_lane_limit = 220 * gib;
    let idle_ws_one_busy = idle_workspace_bytes(48 * gib, 2, 1);
    assert_eq!(idle_ws_one_busy, 24 * gib);
    assert!(rss_admits(
      Some(130 * gib),
      0,
      idle_ws_one_busy,
      50 * gib,
      two_lane_limit,
      1
    ));
    assert!(!rss_admits(
      Some(130 * gib),
      0,
      idle_ws_one_busy,
      70 * gib,
      two_lane_limit,
      1
    ));
  }

  #[test]
  fn startup_exec_jobs_parser_defaults_and_overrides() {
    assert_eq!(parse_startup_exec_jobs(None, 1, 8).unwrap(), Some(1));
    assert_eq!(parse_startup_exec_jobs(Some(""), 2, 16).unwrap(), Some(2));
    assert_eq!(parse_startup_exec_jobs(None, 2, 4).unwrap(), Some(2));
    assert_eq!(parse_startup_exec_jobs(None, 2, 1).unwrap(), Some(1));
    assert_eq!(parse_startup_exec_jobs(Some("1"), 1, 8).unwrap(), Some(1));
    assert_eq!(parse_startup_exec_jobs(Some(" 12 "), 1, 6).unwrap(), Some(6));
    assert_eq!(parse_startup_exec_jobs(Some("0"), 1, 8).unwrap(), None);
    assert_eq!(parse_startup_exec_jobs(Some("OFF"), 1, 8).unwrap(), None);
    assert_eq!(parse_startup_exec_jobs(Some("unlimited"), 1, 8).unwrap(), None);
    assert!(parse_startup_exec_jobs(Some("-1"), 1, 8).is_err());
    assert!(parse_startup_exec_jobs(Some("bogus"), 1, 8).is_err());
  }

  #[test]
  fn reshape_top_tree_levels_parser_defaults_and_overrides() {
    assert_eq!(parse_reshape_top_tree_levels(None).unwrap(), None);
    assert_eq!(parse_reshape_top_tree_levels(Some("")).unwrap(), None);
    assert_eq!(parse_reshape_top_tree_levels(Some("off")).unwrap(), None);
    assert_eq!(parse_reshape_top_tree_levels(Some("NONE")).unwrap(), None);
    assert_eq!(parse_reshape_top_tree_levels(Some("0")).unwrap(), Some(0));
    assert_eq!(parse_reshape_top_tree_levels(Some(" 3 ")).unwrap(), Some(3));
    assert!(parse_reshape_top_tree_levels(Some("-1")).is_err());
    assert!(parse_reshape_top_tree_levels(Some("abc")).is_err());
  }

  #[test]
  fn prepared_claims_drain_ahead_of_joins_without_stalling() {
    // 1 GPU lane -> capacity 2: a waiting join leaves a slot open so a newly
    // prepared claim can enter immediately and preempt it on the GPU.
    let single = WorkQueue::new(prepared_queue_capacity(1));
    single.push(Work::Join(2), false).unwrap();
    single.push(Work::Claim(3), true).unwrap();
    assert_eq!(single.pop(), Some(Work::Claim(3)));
    assert_eq!(single.pop(), Some(Work::Join(2)));

    // When no prepared claim is ready (tail claims still executing on CPU),
    // the waiting join drains immediately so the GPU never idles.
    single.push(Work::Join(5), false).unwrap();
    assert_eq!(single.pop(), Some(Work::Join(5)));

    // Multi-lane preserves FIFO within each priority class while draining all
    // prepared claims ahead of waiting joins.
    let dual = WorkQueue::new(prepared_queue_capacity(2));
    dual.push(Work::Join(2), false).unwrap();
    dual.push(Work::Claim(3), true).unwrap();
    dual.push(Work::Join(5), false).unwrap();
    dual.push(Work::Claim(4), true).unwrap();
    assert_eq!(dual.pop(), Some(Work::Claim(3)));
    assert_eq!(dual.pop(), Some(Work::Claim(4)));
    assert_eq!(dual.pop(), Some(Work::Join(2)));
    assert_eq!(dual.pop(), Some(Work::Join(5)));
  }

  fn state(
    next_claim: Option<usize>,
    all_claims_done: bool,
    active_non_proving_joins: usize,
    prepared_waiting: usize,
    prepared_gpu_secs: f64,
    lane_count: usize,
    ready_join: Option<usize>,
  ) -> ScheduleState {
    ScheduleState {
      claims_only: false,
      next_claim,
      all_claims_done,
      active_non_proving_joins,
      prepared_waiting,
      prepared_gpu_secs,
      join_exec_secs: 55.0,
      lane_count,
      ready_join,
      root_ready: false,
    }
  }

  #[test]
  fn scheduler_unified_mixed_queue_proactive_lookahead_and_caps() {
    // When GPU prepared queue already has ample proving runway (>= join exec),
    // queued claims strictly keep CPU priority.
    assert_eq!(
      select_next_work(state(Some(3), false, 0, 1, 60.0, 1, Some(2))),
      Some(Work::Claim(3))
    );
    // Proactive lookahead: even with 1 prepared claim waiting (30s GPU), if
    // that runway is shorter than one join's CPU execution (55s) and an
    // item_queue slot is open, start 1 ready join ahead of the next claim.
    assert_eq!(
      select_next_work(state(Some(3), false, 0, 1, 30.0, 1, Some(2))),
      Some(Work::Join(2))
    );
    // When the prepared queue is full (`prepared_waiting == 2 * lanes`),
    // never dispatch a join ahead of claims even if runway is low.
    assert_eq!(
      select_next_work(state(Some(3), false, 0, 2, 10.0, 1, Some(2))),
      Some(Work::Claim(3))
    );
    // When GPU prepared queue is empty (`prepared_waiting == 0`) and a join
    // is ready, backfill it ahead of queued claims up to `lane_count`.
    assert_eq!(
      select_next_work(state(Some(3), false, 0, 0, 0.0, 1, Some(2))),
      Some(Work::Join(2))
    );
    // Once `lane_count` non-proving joins are executing/queued during leaf
    // phase, resume dispatching queued claims so leaves are never starved.
    assert_eq!(
      select_next_work(state(Some(3), false, 1, 0, 0.0, 1, Some(5))),
      Some(Work::Claim(3))
    );
    // Multi-lane leaf lookahead allows up to `lane_count` executing/queued
    // joins when runway < join_exec * lanes.
    assert_eq!(
      select_next_work(state(Some(3), false, 1, 2, 60.0, 2, Some(5))),
      Some(Work::Join(5))
    );
    assert_eq!(
      select_next_work(state(Some(3), false, 2, 0, 0.0, 2, Some(8))),
      Some(Work::Claim(3))
    );
    // With ample multi-lane runway (>= 110s) and >= lanes items waiting,
    // claims keep priority.
    assert_eq!(
      select_next_work(state(Some(3), false, 0, 2, 120.0, 2, Some(5))),
      Some(Work::Claim(3))
    );
    // With no join ready, hungry GPU still dispatches the next queued claim.
    assert_eq!(
      select_next_work(state(Some(3), false, 0, 0, 0.0, 1, None)),
      Some(Work::Claim(3))
    );
    // Once all claims are dispatched (`next_claim == None`) and tail leaves
    // are still proving, allow up to `prepared_queue_capacity(lane_count)`
    // executing/queued joins.
    assert_eq!(
      select_next_work(state(None, false, 0, 1, 30.0, 1, Some(2))),
      Some(Work::Join(2))
    );
    assert_eq!(
      select_next_work(state(None, false, 1, 1, 30.0, 1, Some(5))),
      Some(Work::Join(5))
    );
    assert_eq!(
      select_next_work(state(None, false, 2, 1, 30.0, 1, Some(8))),
      None
    );
    // Multi-lane tail allows up to `2 * lane_count` (= 4) joins.
    assert_eq!(
      select_next_work(state(None, false, 3, 1, 30.0, 2, Some(5))),
      Some(Work::Join(5))
    );
    assert_eq!(
      select_next_work(state(None, false, 4, 1, 30.0, 2, Some(8))),
      None
    );
    // Once all claims are proven, the join cap lifts completely.
    assert_eq!(
      select_next_work(state(None, true, 4, 1, 30.0, 1, Some(5))),
      Some(Work::Join(5))
    );
    // Root runs once all claims are proven and no joins remain.
    assert_eq!(
      select_next_work(ScheduleState {
        root_ready: true,
        ..state(None, true, 0, 0, 0.0, 1, None)
      }),
      Some(Work::Root)
    );
    // `claims_only` never dispatches joins or root even when GPU is hungry.
    assert_eq!(
      select_next_work(ScheduleState {
        claims_only: true,
        root_ready: true,
        ..state(Some(1), false, 0, 0, 0.0, 1, Some(2))
      }),
      Some(Work::Claim(1))
    );
    assert_eq!(
      select_next_work(ScheduleState {
        claims_only: true,
        root_ready: true,
        ..state(None, true, 0, 0, 0.0, 1, Some(2))
      }),
      None
    );
  }

  #[test]
  fn claim_queue_orders_lightest_pair_first_then_heavy_pairs_lpt() {
    // 6-leaf tree: pairs (0,1), (2,3), (4,5)
    let ops = vec![
      PlanOp::Leaf(0),
      PlanOp::Leaf(1),
      PlanOp::Join(0, 1),
      PlanOp::Leaf(2),
      PlanOp::Leaf(3),
      PlanOp::Join(3, 4),
      PlanOp::Leaf(4),
      PlanOp::Leaf(5),
      PlanOp::Join(6, 7),
      PlanOp::Join(2, 5),
      PlanOp::Join(9, 8),
    ];
    assert_eq!(slot_levels(&ops), vec![0, 0, 1, 0, 0, 1, 0, 0, 1, 2, 3]);

    // Equal predictions preserve exact manifest order 0..6.
    let equal = vec![Prediction { bytes: 100, basis: Basis::Model }; 6];
    let done = vec![false; 6];
    let ordered: Vec<usize> =
      order_claim_queue(&ops, &equal, &done).into_iter().collect();
    assert_eq!(ordered, vec![0, 1, 2, 3, 4, 5]);

    // Varied predictions: pair (4,5) has the globally lightest leaf (5, 20 B)
    // so (5, 4) goes first for fast cold start; remaining pairs sort LPT
    // descending: heavy pair (2,3) [500+400=900] before medium pair (0,1)
    // [200+150=350], lighter leaf first within each pair.
    let varied = vec![
      Prediction { bytes: 200, basis: Basis::Model },
      Prediction { bytes: 150, basis: Basis::Model },
      Prediction { bytes: 500, basis: Basis::Model },
      Prediction { bytes: 400, basis: Basis::Model },
      Prediction { bytes: 60, basis: Basis::Model },
      Prediction { bytes: 20, basis: Basis::Model },
    ];
    let ordered: Vec<usize> =
      order_claim_queue(&ops, &varied, &done).into_iter().collect();
    assert_eq!(ordered, vec![5, 4, 3, 2, 1, 0]);
  }

  #[test]
  fn prove_priority_unlocks_sibling_join_ahead_of_earlier_odd_leaf() {
    // 3-shard tree matching InitStd:
    //   slot 0 = Leaf(0), slot 1 = Leaf(1), slot 2 = Join(0, 1),
    //   slot 3 = Leaf(2), slot 4 = Join(2, 3) (root)
    let ops = vec![
      PlanOp::Leaf(0),
      PlanOp::Leaf(1),
      PlanOp::Join(0, 1),
      PlanOp::Leaf(2),
      PlanOp::Join(2, 3),
    ];
    let leaf_slot = vec![0, 1, 3];
    let levels = slot_levels(&ops);
    let priority = ProvePriority::new(&ops, &leaf_slot, &levels, &[false; 5]);

    // Reproduce the #503 arrival race: claim 1 starts proving first; while it
    // proves, claim 2 finishes 2s before claim 0 so the queue holds [claim 2,
    // claim 0]. Sibling-unlocking priority MUST pop claim 0 before claim 2 so
    // join 2 CPU execution overlaps claim 2 GPU proving.
    priority.mark_started(Work::Claim(1));
    let queue = WorkQueue::new(2);
    queue.push(Work::Claim(2), true).unwrap();
    queue.push(Work::Claim(0), true).unwrap();

    let first = queue.pop_best_by_key(|&w| priority.key_for(w)).unwrap();
    assert_eq!(first, Work::Claim(0));
    priority.mark_started(first);
    let second = queue.pop_best_by_key(|&w| priority.key_for(w)).unwrap();
    assert_eq!(second, Work::Claim(2));
  }

  #[test]
  fn prove_priority_prefers_level1_pair_and_ready_joins_on_5_shard_tree() {
    // 5-shard unbalanced tree:
    //   0: Leaf(0), 1: Leaf(1), 2: Join(0,1) [lvl 1]
    //   3: Leaf(2), 4: Leaf(3), 5: Join(3,4) [lvl 1]
    //   6: Join(2,5) [lvl 2]
    //   7: Leaf(4), 8: Join(6,7) [lvl 3, root]
    let ops = vec![
      PlanOp::Leaf(0),
      PlanOp::Leaf(1),
      PlanOp::Join(0, 1),
      PlanOp::Leaf(2),
      PlanOp::Leaf(3),
      PlanOp::Join(3, 4),
      PlanOp::Join(2, 5),
      PlanOp::Leaf(4),
      PlanOp::Join(6, 7),
    ];
    let leaf_slot = vec![0, 1, 3, 4, 7];
    let levels = slot_levels(&ops);
    let priority = ProvePriority::new(&ops, &leaf_slot, &levels, &[false; 9]);

    // Before any leaf starts proving, level-1 leaf (claim 2) beats level-3 odd
    // leaf (claim 4) even if claim 4 arrived first.
    let queue = WorkQueue::new(4);
    queue.push(Work::Claim(4), true).unwrap();
    queue.push(Work::Claim(2), true).unwrap();
    queue.push(Work::Claim(0), true).unwrap();
    assert_eq!(
      queue.pop_best_by_key(|&w| priority.key_for(w)),
      Some(Work::Claim(2))
    );
    priority.mark_started(Work::Claim(2));
    // Now claim 3 arrives — its sibling claim 2 is already proving, so claim 3
    // jumps ahead of claim 0 (whose sibling claim 1 has not started) and claim 4!
    queue.push(Work::Claim(3), true).unwrap();
    assert_eq!(
      queue.pop_best_by_key(|&w| priority.key_for(w)),
      Some(Work::Claim(3))
    );
  }

  #[test]
  fn background_trimmer_pressure_gates_at_85_percent_rss() {
    use super::BackgroundTrimmer;
    let gib = 1usize << 30;
    let limit = 180 * gib;
    // Below / at 85% (153 GiB): skip trim to avoid minor page-fault storms.
    assert!(!BackgroundTrimmer::should_trim(limit, Some(100 * gib)));
    assert!(!BackgroundTrimmer::should_trim(limit, Some(153 * gib)));
    // Strictly above 85%: trigger trim.
    assert!(BackgroundTrimmer::should_trim(limit, Some(154 * gib)));
    // Synthetic sub-1 GiB test budgets never trim.
    assert!(!BackgroundTrimmer::should_trim(64 << 20, Some(60 << 20)));
    // Missing RSS info falls back conservatively to trimming on real limits.
    assert!(BackgroundTrimmer::should_trim(limit, None));
  }

  #[test]
  fn pure_join_pipeline_paces_until_tail_and_blocks_under_tight_ram() {
    use super::{
      JoinPipelineDecision, JoinTimingStats,
      PURE_JOIN_OVERLAP_SAFETY_CUSHION_BYTES, pure_join_pipeline_decision,
    };
    let gib = 1usize << 30;
    let limit = 220 * gib;
    let pred = 103 * gib;
    let healthy_avail = Some(115 * gib);
    // Early in a 216s proving join (4s elapsed, 126 GiB RSS, 115 GiB MemAvail):
    // MUST delay dispatch rather than launching a second ~103 GiB join
    // immediately and colliding at ~252 GiB peak RSS.
    match pure_join_pipeline_decision(
      Some(126 * gib),
      healthy_avail,
      limit,
      pred,
      216.0,
      149.0,
      4.0,
    ) {
      JoinPipelineDecision::Delay(wait) => {
        assert!(
          wait.as_secs_f64() > 160.0 && wait.as_secs_f64() < 180.0,
          "expected ~170s tail delay, got {:.1}s",
          wait.as_secs_f64()
        );
      },
      other => panic!("expected Delay early in proving join, got {other:?}"),
    }
    // Deep into Round 2 (180s elapsed, 132 GiB live RSS, 115 GiB MemAvailable):
    // admits safely with bounded overlap RSS keeping >= max(16 GiB, 25% pred)
    // safety cushion below both host_limit and MemAvailable.
    let expected_cushion =
      PURE_JOIN_OVERLAP_SAFETY_CUSHION_BYTES.max(pred / 4);
    match pure_join_pipeline_decision(
      Some(132 * gib),
      healthy_avail,
      limit,
      pred,
      216.0,
      149.0,
      180.0,
    ) {
      JoinPipelineDecision::AdmitNow { overlap_rss_bytes } => {
        assert!(
          132 * gib + overlap_rss_bytes <= limit - expected_cushion,
          "overlap_rss_bytes {} breached cushion",
          overlap_rss_bytes
        );
        assert!(
          overlap_rss_bytes <= 115 * gib - expected_cushion,
          "overlap_rss_bytes {} breached MemAvailable cushion",
          overlap_rss_bytes
        );
      },
      other => panic!("expected AdmitNow in tail window, got {other:?}"),
    }
    // Low OS `MemAvailable` (70 GiB, e.g. pinned CUDA/page-cache pressure) MUST
    // fail closed (`WaitForFinish`) EVEN WHEN process `VmRSS` looks low (132 GiB).
    assert_eq!(
      pure_join_pipeline_decision(
        Some(132 * gib),
        Some(70 * gib),
        limit,
        pred,
        216.0,
        149.0,
        200.0,
      ),
      JoinPipelineDecision::WaitForFinish
    );
    // Tight process RSS headroom (150 GiB RSS -> 70 GiB headroom -> 44.25 GiB
    // usable < 51.5 GiB = 50% of 103 GiB pred_record_bytes): fails closed!
    assert_eq!(
      pure_join_pipeline_decision(
        Some(150 * gib),
        healthy_avail,
        limit,
        pred,
        216.0,
        149.0,
        200.0,
      ),
      JoinPipelineDecision::WaitForFinish
    );
    // Missing RSS, missing MemAvailable, or sub-1 GiB synthetic test budget
    // all fail closed.
    assert_eq!(
      pure_join_pipeline_decision(
        None,
        healthy_avail,
        limit,
        pred,
        216.0,
        149.0,
        200.0,
      ),
      JoinPipelineDecision::WaitForFinish
    );
    assert_eq!(
      pure_join_pipeline_decision(
        Some(132 * gib),
        None,
        limit,
        pred,
        216.0,
        149.0,
        200.0,
      ),
      JoinPipelineDecision::WaitForFinish
    );
    assert_eq!(
      pure_join_pipeline_decision(
        Some(10 << 20),
        Some(50 << 20),
        64 << 20,
        20 << 20,
        216.0,
        149.0,
        200.0,
      ),
      JoinPipelineDecision::WaitForFinish
    );

    // Prove-time variance & fast-exec guard via `JoinTimingStats`:
    // After joins proving in [190s, 200s, 270s], EMA is ~220s, but p90/max is
    // 270s (and fast min_exec is 110s vs 150s EMA). At elapsed=185s, naive EMA
    // would admit prematurely, while conservative p90/max + min_exec MUST delay!
    let mut stats = JoinTimingStats::default();
    for s in [190.0, 200.0, 270.0] {
      stats.record_prove(s);
    }
    for s in [150.0, 145.0, 110.0] {
      stats.record_exec(s);
    }
    let conservative_prove = stats.conservative_prove_secs(220.0);
    let conservative_exec = stats.conservative_exec_secs(145.0);
    assert!((conservative_prove - 270.0).abs() < 1e-9);
    assert!((conservative_exec - 110.0).abs() < 1e-9);
    match pure_join_pipeline_decision(
      Some(132 * gib),
      healthy_avail,
      limit,
      pred,
      conservative_prove,
      conservative_exec,
      185.0,
    ) {
      JoinPipelineDecision::Delay(wait) => {
        // est_prove = 270 * 1.15 = 310.5s; remaining = 125.5s;
        // safe_overlap = 110 * 0.50 = 55s -> wait ~ 70.5s.
        assert!(
          wait.as_secs_f64() > 65.0 && wait.as_secs_f64() < 76.0,
          "expected ~70.5s variance-protected delay, got {:.1}s",
          wait.as_secs_f64()
        );
      },
      other => {
        panic!("expected Delay under prove-time variance, got {other:?}")
      },
    }

    // With >10 samples, `conservative_prove_secs` uses nearest-rank p90.
    let mut many = JoinTimingStats::default();
    for s in [
      180.0, 185.0, 190.0, 195.0, 200.0, 205.0, 210.0, 215.0, 220.0, 260.0,
      300.0,
    ] {
      many.record_prove(s);
    }
    // 11 samples -> ceil(0.90 * 11) - 1 = 10 - 1 = 9 -> 260.0.
    assert!((many.conservative_prove_secs(210.0) - 260.0).abs() < 1e-9);
  }
}

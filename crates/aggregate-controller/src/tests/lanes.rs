//! The lane controller end to end over a fake backend: plans, resumption,
//! the cache and index switches, contention requeues, bisection and root
//! wrapping, with no prover.

use std::{
  fs,
  path::{Path, PathBuf},
  sync::{
    Arc, Condvar, Mutex,
    atomic::{AtomicU64, Ordering},
  },
  time::Duration,
};

use ix_common::address::Address;
use ixon::Expr;
use ixon::shard::{AggNode, ShardManifest};
use record_pool::RecordReservation;
use rustc_hash::FxHashSet;

use super::{shard, store_axiom};
use crate::{
  Backend, BackendSlot, ExtraNode, Identity, PrepareFailure, ProvenAggregate,
  ProvenClaim, Run, aggregate,
  discharge::{BindingSource, binding_claim},
  lanes::{self, Config},
  plan::QuadJoinMode,
  protocol::ChildKind,
  statement::{ShardSet, Statement, SubjectTree},
  store::{
    claim_wrapper_bytes, decode_wrapper, load_cached, persist_cached,
    read_store, write_store,
  },
};

static NEXT_DIR: AtomicU64 = AtomicU64::new(0);

/// A fresh directory under the system temporary directory, removed on drop.
struct TempDir(PathBuf);

impl TempDir {
  fn new() -> Self {
    let path = std::env::temp_dir().join(format!(
      "ix-lanes-test-{}-{}",
      std::process::id(),
      NEXT_DIR.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir_all(&path).unwrap();
    Self(path)
  }
}

impl Drop for TempDir {
  fn drop(&mut self) {
    let _ = fs::remove_dir_all(&self.0);
  }
}

#[derive(Clone, Debug, PartialEq)]
struct FakeProof {
  outer: Vec<u64>,
  shards: usize,
}

enum Staged {
  Cached(FakeProof, Address),
  Executed,
}

struct BackfillState {
  join_started: bool,
  claims_at_first_join: Option<usize>,
}

/// Holds selected claim executions until the first aggregation join executes
/// (or a safety timeout expires), verifying joins backfill alongside in-flight
/// claims without deadlock.
struct BackfillGate {
  hold_claims: FxHashSet<Address>,
  state: Mutex<BackfillState>,
  cvar: Condvar,
}

impl BackfillGate {
  fn new(hold_claims: FxHashSet<Address>) -> Self {
    Self {
      hold_claims,
      state: Mutex::new(BackfillState {
        join_started: false,
        claims_at_first_join: None,
      }),
      cvar: Condvar::new(),
    }
  }

  fn wait_if_held(&self, first: &Address) {
    if !self.hold_claims.contains(first) {
      return;
    }
    let state = self.state.lock().unwrap();
    let _ = self
      .cvar
      .wait_timeout_while(state, Duration::from_secs(5), |s| !s.join_started);
  }

  fn note_join(&self, claims_so_far: usize) {
    let mut state = self.state.lock().unwrap();
    if !state.join_started {
      state.join_started = true;
      state.claims_at_first_join = Some(claims_so_far);
      self.cvar.notify_all();
    }
  }
}

/// Proves by naming the outer claim. Every execution is logged; a claim's
/// execution over `oversized` or more constants exceeds the record ceiling,
/// and the first execution of a claim whose first constant is in `contend`
/// loses a memory contest. An ordinary root wrap halves the shard count,
/// except that with `stuck_at_two` a two-shard root wraps to two shards
/// again; `single_shard` gives the backend a one-shard final wrap.
struct Fake {
  log: Mutex<Vec<String>>,
  claim_order: Mutex<Vec<Address>>,
  decoded: Mutex<Vec<Vec<u8>>>,
  contend: Mutex<FxHashSet<Address>>,
  tamper_claim: Mutex<FxHashSet<Address>>,
  tamper_join: Mutex<FxHashSet<usize>>,
  tampered_keys: Mutex<Vec<Address>>,
  backfill_gate: Option<Arc<BackfillGate>>,
  oversized: usize,
  root_shards: usize,
  stuck_at_two: bool,
  single_shard: bool,
  single_shard_max_shards: usize,
  supports_quad: bool,
}

impl Fake {
  fn new() -> Self {
    Self {
      log: Mutex::new(Vec::new()),
      claim_order: Mutex::new(Vec::new()),
      decoded: Mutex::new(Vec::new()),
      contend: Mutex::new(FxHashSet::default()),
      tamper_claim: Mutex::new(FxHashSet::default()),
      tamper_join: Mutex::new(FxHashSet::default()),
      tampered_keys: Mutex::new(Vec::new()),
      backfill_gate: None,
      oversized: usize::MAX,
      root_shards: 1,
      stuck_at_two: false,
      single_shard: false,
      single_shard_max_shards: usize::MAX,
      supports_quad: false,
    }
  }

  fn record(&self, entry: String) {
    self.log.lock().unwrap().push(entry);
  }

  fn entries(&self, prefix: &str) -> usize {
    self.log.lock().unwrap().iter().filter(|e| e.starts_with(prefix)).count()
  }

  fn clear(&self) {
    self.log.lock().unwrap().clear();
    self.claim_order.lock().unwrap().clear();
    self.decoded.lock().unwrap().clear();
    self.tampered_keys.lock().unwrap().clear();
  }
}

impl Identity for Fake {
  type Claim = Vec<u64>;

  fn outer_claim(&self, kind: ChildKind, claim_bytes: &[u8]) -> Vec<u64> {
    let digest = blake3::hash(claim_bytes);
    let mut outer = vec![u64::from(kind.code())];
    outer.extend(
      digest
        .as_bytes()
        .as_chunks::<8>()
        .0
        .iter()
        .map(|w| u64::from_le_bytes(*w)),
    );
    outer
  }

  fn claims_bytes(&self, outer: &Vec<u64>) -> Vec<u8> {
    outer.iter().flat_map(|w| w.to_le_bytes()).collect()
  }

  fn cache_key(&self, outer: &Vec<u64>) -> Address {
    Address::hash(&self.claims_bytes(outer))
  }
}

impl Backend for Fake {
  type Lane = usize;
  type Proof = FakeProof;
  type ClaimRecord = (ixon::Claim, Vec<u8>, Address);
  type Staged = Staged;
  type Binding = ();

  fn lanes(&self, count: usize) -> Result<Vec<usize>, String> {
    Ok((0..count).collect())
  }

  fn supports_quad_joins(&self) -> bool {
    self.supports_quad
  }

  fn lane_workspace_bytes(&self, _cells: usize) -> Option<usize> {
    Some(1 << 20)
  }

  fn resident_bytes(&self) -> usize {
    1 << 20
  }

  fn bind(&self, _reservation: &RecordReservation) {}

  fn execute_claim(
    &self,
    _lane: &usize,
    _env: &ixon::Env,
    _inert: &FxHashSet<Address>,
    owned: &[Address],
    expected: &ixon::Claim,
    _budget: Option<usize>,
    _reservation: &RecordReservation,
  ) -> Result<Self::ClaimRecord, PrepareFailure> {
    self.record(format!("claim {}", owned.len()));
    self.claim_order.lock().unwrap().push(owned[0].clone());
    if owned.len() >= self.oversized {
      return Err(PrepareFailure::OverRecordCap { bytes: 2, cap: 1 });
    }
    if self.contend.lock().unwrap().remove(&owned[0]) {
      return Err(PrepareFailure::MemoryContention);
    }
    if let Some(gate) = &self.backfill_gate {
      gate.wait_if_held(&owned[0]);
    }
    let subjects =
      SubjectTree::canonical(owned.to_vec(), ShardSet::singleton(0, 1))?;
    let ctx = expected.context().ok_or("expected a CheckEnv claim")?;
    let statement = Statement::new(ctx.clone(), subjects, None);
    if &statement.claim != expected {
      return Err("the claim differs from the controller's statement".into());
    }
    Ok((
      statement.claim.clone(),
      statement.claim_bytes.clone(),
      owned[0].clone(),
    ))
  }

  fn execute_aggregate(
    &self,
    lane: &usize,
    run: Run<'_, Vec<u64>>,
    slot: usize,
    children: &[Arc<BackendSlot<Self>>],
    _reservation: &RecordReservation,
  ) -> Result<Staged, PrepareFailure> {
    let spec = &run.specs[slot];
    let expected_children = spec.op.children();
    if expected_children.is_empty() {
      return Err("a leaf slot reached aggregation".into());
    }
    if children.len() != expected_children.len() {
      return Err(
        format!(
          "slot {slot}: expected {} children, got {}",
          expected_children.len(),
          children.len()
        )
        .into(),
      );
    }
    for (child, &index) in children.iter().zip(expected_children.iter()) {
      if child.outer_claim != run.specs[index].outer_claim
        || child.proof.outer != child.outer_claim
      {
        return Err(
          format!("slot {slot}: child {index} is not its spec").into(),
        );
      }
    }
    if run.reuse_cache
      && let Some((proof, address)) = load_cached(
        run.store_dir,
        run.cache_dir,
        slot,
        spec,
        |bytes| self.decode_proof(bytes),
        |outer, proof| self.verify_on(lane, ChildKind::Aggr, outer, proof),
      )
    {
      return Ok(Staged::Cached(proof, address));
    }
    if let Some(gate) = &self.backfill_gate {
      let claims = self.entries("claim");
      gate.note_join(claims);
    }
    self.record(format!("aggregate {slot} shape {}", spec.shape.unwrap()));
    Ok(Staged::Executed)
  }

  fn prove_claim(
    &self,
    _lane: &usize,
    (claim, claim_bytes, first_block): Self::ClaimRecord,
  ) -> Result<ProvenClaim<FakeProof>, String> {
    let outer = if self.tamper_claim.lock().unwrap().contains(&first_block) {
      self.tampered_keys.lock().unwrap().push(Address::hash(&claim_bytes));
      vec![0xdead_beef]
    } else {
      self.outer_claim(ChildKind::Ixvm, &claim_bytes)
    };
    Ok(ProvenClaim {
      claim,
      claim_bytes,
      proof: FakeProof { outer, shards: 1 },
    })
  }

  fn prove_aggregate(
    &self,
    _lane: &usize,
    run: Run<'_, Vec<u64>>,
    slot: usize,
    staged: Staged,
  ) -> Result<Arc<BackendSlot<Self>>, String> {
    let spec = &run.specs[slot];
    let (proof, proof_address) = match staged {
      Staged::Cached(proof, address) => (proof, Some(address)),
      Staged::Executed => {
        let shards =
          if slot + 1 == run.specs.len() { self.root_shards } else { 1 };
        let proof = FakeProof { outer: spec.outer_claim.clone(), shards };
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
      claims_bytes: self.claims_bytes(&spec.outer_claim),
    }))
  }

  fn prove_aggregate_unverified(
    &self,
    _lane: &usize,
    run: Run<'_, Vec<u64>>,
    slot: usize,
    staged: Staged,
  ) -> Result<ProvenAggregate<FakeProof>, String> {
    let spec = &run.specs[slot];
    match staged {
      Staged::Cached(proof, address) => {
        Ok(ProvenAggregate::Cached { proof, address })
      },
      Staged::Executed => {
        let shards =
          if slot + 1 == run.specs.len() { self.root_shards } else { 1 };
        let outer = if self.tamper_join.lock().unwrap().contains(&slot) {
          self.tampered_keys.lock().unwrap().push(spec.cache_key.clone());
          vec![0xdead_beef]
        } else {
          spec.outer_claim.clone()
        };
        Ok(ProvenAggregate::Unverified(FakeProof { outer, shards }))
      },
    }
  }

  fn wrap_root(
    &self,
    _lane: &usize,
    _run: Run<'_, Vec<u64>>,
    root: &BackendSlot<Self>,
    proof: &FakeProof,
    _reservation: &RecordReservation,
  ) -> Result<FakeProof, String> {
    self.record(format!("wrap {}", proof.shards));
    let shards =
      if self.stuck_at_two && proof.shards == 2 { 2 } else { proof.shards / 2 };
    Ok(FakeProof { outer: root.outer_claim.clone(), shards })
  }

  fn wrap_root_single(
    &self,
    _lane: &usize,
    _run: Run<'_, Vec<u64>>,
    root: &BackendSlot<Self>,
    proof: &FakeProof,
    _reservation: &RecordReservation,
  ) -> Result<Option<FakeProof>, String> {
    if !self.single_shard {
      return Ok(None);
    }
    self.record(format!("single {}", proof.shards));
    if proof.shards > self.single_shard_max_shards {
      return Err(format!(
        "single-shard wrap of {} shards exceeds budget",
        proof.shards
      ));
    }
    Ok(Some(FakeProof { outer: root.outer_claim.clone(), shards: 1 }))
  }

  fn prove_extra(
    &self,
    _lane: &usize,
    node: ExtraNode<'_, FakeProof>,
    _reservation: &RecordReservation,
  ) -> Result<FakeProof, String> {
    let children = match &node {
      ExtraNode::Discharge { child, binding, .. } => [child, binding],
      ExtraNode::Catalog { children, .. } => [&children[0], &children[1]],
    };
    for child in children {
      let outer = self.outer_claim(child.kind, child.claim_bytes);
      if child.proof.outer != outer {
        return Err("an extra node's child is not its claim's proof".into());
      }
    }
    self.record(format!("extra {}", node.output().len()));
    Ok(FakeProof {
      outer: self.outer_claim(ChildKind::Aggr, node.output()),
      shards: 1,
    })
  }

  fn verify(
    &self,
    _kind: ChildKind,
    outer: &Vec<u64>,
    proof: &FakeProof,
  ) -> Result<(), String> {
    if &proof.outer == outer { Ok(()) } else { Err("wrong claim".into()) }
  }

  fn verify_on(
    &self,
    _lane: &usize,
    kind: ChildKind,
    outer: &Vec<u64>,
    proof: &FakeProof,
  ) -> Result<(), String> {
    self.verify(kind, outer, proof)
  }

  fn release_device_memory(&self, _lane: &usize) {
    self.record("release_device_memory".into());
  }

  fn trace_shards(&self, proof: &FakeProof) -> usize {
    proof.shards
  }

  fn encode_proof(&self, proof: &FakeProof) -> Result<Vec<u8>, String> {
    let mut bytes = (proof.shards as u64).to_le_bytes().to_vec();
    bytes.extend(proof.outer.iter().flat_map(|w| w.to_le_bytes()));
    Ok(bytes)
  }

  fn decode_proof(&self, bytes: &[u8]) -> Result<FakeProof, String> {
    self.decoded.lock().unwrap().push(bytes.to_vec());
    let (words, rest) = bytes.as_chunks::<8>();
    if !rest.is_empty() || words.is_empty() {
      return Err("malformed fake proof".into());
    }
    let mut words = words.iter().map(|w| u64::from_le_bytes(*w));
    let shards = usize::try_from(words.next().unwrap()).unwrap();
    Ok(FakeProof { outer: words.collect(), shards })
  }
}

/// An environment of `blocks.iter().sum()` axioms, one block each, and a
/// balanced manifest whose shard `i` owns `blocks[i]` of them.
fn environment(blocks: &[usize], dir: &Path) -> (ixon::Env, PathBuf) {
  let mut env = ixon::Env::new();
  let binding: Arc<[u8]> = b"test role binding".as_slice().into();
  env.role_binding = Some(ixon::env::RoleBinding {
    address: Address::hash(&binding),
    bytes: binding,
  });
  let mut next = 0u64;
  let shards: Vec<_> = blocks
    .iter()
    .enumerate()
    .map(|(id, &count)| {
      let mut info = shard(u32::try_from(id).unwrap(), Address::hash(b"none"));
      info.blocks = (0..count)
        .map(|_| {
          next += 1;
          store_axiom(&env, Expr::sort(next), vec![])
        })
        .collect();
      info
    })
    .collect();
  fn balanced(ids: &[u32]) -> AggNode {
    if ids.len() == 1 {
      return AggNode::Leaf(ids[0]);
    }
    let (left, right) = ids.split_at(ids.len() / 2);
    AggNode::Internal(Box::new(balanced(left)), Box::new(balanced(right)))
  }
  let ids: Vec<u32> = shards.iter().map(|s| s.id).collect();
  let manifest = ShardManifest {
    num_shards: u32::try_from(shards.len()).unwrap(),
    shards,
    total_cross_ingress: 0,
    tree: Some(balanced(&ids)),
  };
  let path = dir.join("env.ixes");
  fs::write(&path, manifest.to_bytes()).unwrap();
  (env, path)
}

fn config(dir: &Path) -> Config {
  Config {
    store_dir: Some(dir.join("store")),
    cache_root: Some(dir.join("cache")),
    ..Config::new(1, 1 << 30, 2, 0)
  }
}

#[test]
fn the_root_ends_in_one_shard_when_the_ordinary_wrap_stalls() {
  // Four root shards wrap to two, where the ordinary wrap stalls; the
  // single-shard wrap then ends the root in one shard.
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 1, 1, 1], &dir.0);
  let mut backend = Fake::new();
  backend.root_shards = 4;
  backend.stuck_at_two = true;
  backend.single_shard = true;
  lanes::run(&config(&dir.0), &backend, &env, &manifest).unwrap();
  assert_eq!(backend.entries("wrap"), 1);
  assert_eq!(backend.entries("single 2"), 1);

  // Without a single-shard wrap the stalled root keeps its two shards and
  // the run still completes.
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 1, 1, 1], &dir.0);
  let mut backend = Fake::new();
  backend.root_shards = 4;
  backend.stuck_at_two = true;
  lanes::run(&config(&dir.0), &backend, &env, &manifest).unwrap();
  assert_eq!(backend.entries("wrap"), 2);
  assert_eq!(backend.entries("single"), 0);

  // A three-shard root goes straight to one shard via `wrap_root_single`,
  // avoiding an intermediate 3 -> 2 ordinary wrap.
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 1, 1, 1], &dir.0);
  let mut backend = Fake::new();
  backend.root_shards = 3;
  backend.single_shard = true;
  lanes::run(&config(&dir.0), &backend, &env, &manifest).unwrap();
  assert_eq!(backend.entries("wrap"), 0);
  assert_eq!(backend.entries("single 3"), 1);

  // When a three-shard root does not fit in a single shard, the loop falls
  // back to an ordinary wrap and finishes cleanly.
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 1, 1, 1], &dir.0);
  let mut backend = Fake::new();
  backend.root_shards = 3;
  backend.single_shard = true;
  backend.single_shard_max_shards = 2;
  lanes::run(&config(&dir.0), &backend, &env, &manifest).unwrap();
  assert_eq!(backend.entries("single 3"), 1);
  assert_eq!(backend.entries("wrap 3"), 1);
}

#[test]
fn direct_plan_proves_resumes_and_honours_the_switches() {
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 1, 1, 1], &dir.0);
  let mut backend = Fake::new();
  backend.root_shards = 4;
  let cfg = config(&dir.0);
  let root = lanes::run(&cfg, &backend, &env, &manifest).unwrap();
  // Four claims, two structural joins of raw claims (shape 6), and the
  // root over two aggregates (shape 9), wrapped from four shards to one.
  assert_eq!(backend.entries("claim"), 4);
  let log = backend.log.lock().unwrap().clone();
  let shapes: Vec<&str> = log
    .iter()
    .filter_map(|e| e.strip_prefix("aggregate "))
    .map(|e| e.rsplit(' ').next().unwrap())
    .collect();
  assert_eq!(shapes, ["6", "6", "9"]);
  assert_eq!(backend.entries("wrap"), 2);

  // A rerun reuses the indexed claims, the cached joins and the cached
  // unwrapped root; only the root wraps run again, to the same root.
  backend.clear();
  assert_eq!(lanes::run(&cfg, &backend, &env, &manifest).unwrap(), root);
  assert_eq!(backend.entries("claim"), 0);
  assert_eq!(backend.entries("aggregate"), 0);
  assert_eq!(backend.entries("wrap"), 2);

  // Without the index and the cache everything executes again.
  backend.clear();
  let cold = Config { use_cache: false, use_index: false, ..config(&dir.0) };
  assert_eq!(lanes::run(&cold, &backend, &env, &manifest).unwrap(), root);
  assert_eq!(backend.entries("claim"), 4);
  assert_eq!(backend.entries("aggregate"), 3);
}

#[test]
fn fresh_proofs_bypass_reads_and_remain_available_for_resume() {
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 1, 1, 1], &dir.0);
  let backend = Fake::new();
  let fresh = Config { fresh: true, ..config(&dir.0) };
  let root = lanes::run(&fresh, &backend, &env, &manifest).unwrap();
  assert_eq!(backend.entries("claim"), 4);
  assert_eq!(backend.entries("aggregate"), 3);
  assert!(dir.0.join("cache").join("aggregate").exists());
  assert!(dir.0.join("cache").join("formal-shard-proofs").exists());

  backend.clear();
  assert_eq!(
    lanes::run(&config(&dir.0), &backend, &env, &manifest).unwrap(),
    root
  );
  assert_eq!(backend.entries("claim"), 0);
  assert_eq!(backend.entries("aggregate"), 0);

  backend.clear();
  assert_eq!(lanes::run(&fresh, &backend, &env, &manifest).unwrap(), root);
  assert_eq!(backend.entries("claim"), 4);
  assert_eq!(backend.entries("aggregate"), 3);
}

#[test]
fn fresh_claims_only_runs_bypass_the_shard_index() {
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 1, 1], &dir.0);
  let backend = Fake::new();
  let cfg = Config { claims_only: true, ..config(&dir.0) };
  lanes::run(&cfg, &backend, &env, &manifest).unwrap();
  backend.clear();
  lanes::run(&cfg, &backend, &env, &manifest).unwrap();
  assert_eq!(backend.entries("claim"), 0);
  backend.clear();
  lanes::run(&Config { fresh: true, ..cfg }, &backend, &env, &manifest)
    .unwrap();
  assert_eq!(backend.entries("claim"), 3);
  assert_eq!(backend.entries("aggregate"), 0);
}

#[test]
fn fresh_proofs_do_not_decode_invalid_or_stale_cached_proofs() {
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 1, 1, 1], &dir.0);
  let backend = Fake::new();
  let cfg = config(&dir.0);
  let root = lanes::run(&cfg, &backend, &env, &manifest).unwrap();
  let invalid = b"invalid".to_vec();
  let stale =
    backend.encode_proof(&FakeProof { outer: vec![99; 5], shards: 1 }).unwrap();
  let mut entries = 0usize;
  for namespace in ["aggregate", "formal-shard-proofs"] {
    for path in fs::read_dir(dir.0.join("cache").join(namespace)).unwrap() {
      let path = path.unwrap().path();
      let address =
        Address::from_hex(fs::read_to_string(&path).unwrap().trim()).unwrap();
      let wrapper =
        decode_wrapper(&read_store(&dir.0.join("store"), &address).unwrap())
          .unwrap();
      let poison = if entries.is_multiple_of(2) { &invalid } else { &stale };
      let bytes =
        claim_wrapper_bytes(&wrapper.claim, Ok(poison.clone())).unwrap();
      let address = write_store(&dir.0.join("store"), &bytes).unwrap();
      fs::write(path, address.hex()).unwrap();
      entries += 1;
    }
  }
  assert!(entries >= 7);
  backend.clear();
  assert_eq!(
    lanes::run(&Config { fresh: true, ..cfg }, &backend, &env, &manifest)
      .unwrap(),
    root
  );
  assert_eq!(backend.entries("claim"), 4);
  assert_eq!(backend.entries("aggregate"), 3);
  assert!(
    backend
      .decoded
      .lock()
      .unwrap()
      .iter()
      .all(|bytes| bytes != &invalid && bytes != &stale)
  );

  backend.clear();
  assert_eq!(
    lanes::run(&config(&dir.0), &backend, &env, &manifest).unwrap(),
    root
  );
  assert_eq!(backend.entries("claim"), 0);
  assert_eq!(backend.entries("aggregate"), 0);
}

#[test]
fn switches_off_write_no_index_or_cache_entries() {
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 1, 1], &dir.0);
  let backend = Fake::new();
  let cold = Config { use_cache: false, use_index: false, ..config(&dir.0) };
  lanes::run(&cold, &backend, &env, &manifest).unwrap();
  assert!(!dir.0.join("cache").join("aggregate").exists());
  assert!(!dir.0.join("cache").join("formal-shard-proofs").exists());
  backend.clear();
  lanes::run(&cold, &backend, &env, &manifest).unwrap();
  assert_eq!(backend.entries("claim"), 3);
}

#[test]
fn a_contended_claim_is_requeued() {
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 1, 1], &dir.0);
  let backend = Fake::new();
  let parsed =
    ShardManifest::from_bytes(&fs::read(&manifest).unwrap()).unwrap();
  backend.contend.lock().unwrap().insert(parsed.shards[1].blocks[0].clone());
  lanes::run(&config(&dir.0), &backend, &env, &manifest).unwrap();
  assert_eq!(backend.entries("claim"), 4);
  assert!(backend.contend.lock().unwrap().is_empty());
}

#[test]
fn an_oversized_claim_is_bisected_and_checkpointed() {
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 2, 1], &dir.0);
  let mut backend = Fake::new();
  backend.oversized = 2;
  let out = dir.0.join("proven.ixes");
  let cfg = Config { out_manifest: Some(out.clone()), ..config(&dir.0) };
  lanes::run(&cfg, &backend, &env, &manifest).unwrap();
  let proven = ShardManifest::from_bytes(&fs::read(&out).unwrap()).unwrap();
  assert_eq!(proven.shards.len(), 4);
  assert!(proven.shards.iter().all(|s| s.blocks.len() == 1));
  let checkpoints = fs::read_dir(dir.0.join("cache").join("refined-manifests"))
    .unwrap()
    .count();
  assert_eq!(checkpoints, 1);
  // A single-block claim over the ceiling cannot be split.
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 1], &dir.0);
  let mut backend = Fake::new();
  backend.oversized = 1;
  let error =
    lanes::run(&config(&dir.0), &backend, &env, &manifest).unwrap_err();
  assert!(error.contains("cannot be split further"), "{error}");
}

#[test]
fn the_refined_checkpoint_is_per_binding_mode_and_fresh_does_not_resume_it() {
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 2, 1], &dir.0);
  let mut backend = Fake::new();
  backend.oversized = 2;
  let refined = dir.0.join("cache").join("refined-manifests");
  let count = || fs::read_dir(&refined).unwrap().count();
  lanes::run(&config(&dir.0), &backend, &env, &manifest).unwrap();
  assert_eq!(backend.entries("claim 2"), 1);
  assert_eq!(count(), 1);
  // A rerun resumes the refinement: the cut claim does not run again.
  backend.clear();
  let cold = Config { use_cache: false, use_index: false, ..config(&dir.0) };
  lanes::run(&cold, &backend, &env, &manifest).unwrap();
  assert_eq!(backend.entries("claim 2"), 0);
  // A fresh run starts from the given partition and checkpoints its cut.
  backend.clear();
  let fresh = Config { fresh: true, ..config(&dir.0) };
  lanes::run(&fresh, &backend, &env, &manifest).unwrap();
  assert_eq!(backend.entries("claim 2"), 1);
  assert_eq!(count(), 1);
  // Claims that assume their binding have other records, so their own
  // checkpoint.
  backend.clear();
  let assumed = Config { assume_binding: true, ..cold };
  lanes::run(&assumed, &backend, &env, &manifest).unwrap();
  assert_eq!(backend.entries("claim 2"), 1);
  assert_eq!(count(), 2);
}

#[test]
fn wrap_first_folds_are_rejected() {
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 1], &dir.0);
  let mut cfg = config(&dir.0);
  cfg.fold.direct_joins = false;
  let error = lanes::run(&cfg, &Fake::new(), &env, &manifest).unwrap_err();
  assert!(error.contains("wrap-first"), "{error}");
}

#[test]
fn claims_only_runs_prove_the_selection_and_its_parts() {
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 2, 1], &dir.0);
  let mut backend = Fake::new();
  backend.oversized = 2;
  let parsed =
    ShardManifest::from_bytes(&fs::read(&manifest).unwrap()).unwrap();
  let wide = parsed.shards.iter().find(|s| s.blocks.len() == 2).unwrap().id;
  let cfg =
    Config { claims_only: true, select: Some(vec![wide]), ..config(&dir.0) };
  let lines = lanes::run(&cfg, &backend, &env, &manifest).unwrap();
  // The oversized claim was split; both parts, and nothing else, proved.
  assert_eq!(lines.lines().count(), 2);
  assert_eq!(backend.entries("aggregate"), 0);
  assert_eq!(backend.entries("claim 1"), 2);
  assert_eq!(backend.entries("claim 2"), 1);
  // Resuming from the refined checkpoint keeps both parts selected, now
  // served from the index.
  backend.clear();
  let resumed = lanes::run(&cfg, &backend, &env, &manifest).unwrap();
  assert_eq!(resumed, lines);
  assert_eq!(backend.entries("claim"), 0);
  // Every claim of a one-claim manifest, with nothing to join.
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1], &dir.0);
  let cfg = Config { claims_only: true, ..config(&dir.0) };
  let lines = lanes::run(&cfg, &Fake::new(), &env, &manifest).unwrap();
  assert_eq!(lines.lines().count(), 1);
}

fn aggregate_config(dir: &Path) -> aggregate::Config {
  aggregate::Config {
    lanes: 1,
    exec_ahead: 0,
    structural_above: 0,
    quad_joins: None,
    reprove_slot: None,
    subtree: None,
    plan_only: false,
    use_cache: true,
    write_outputs: false,
    wrap_root: false,
    assume_binding: false,
    binding_proof: None,
    store_dir: Some(dir.join("store")),
    cache_dir: Some(dir.join("cache").join("aggregate")),
  }
}

#[test]
fn explicit_wrap_requires_a_single_shard_even_for_a_cached_root() {
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 1], &dir.0);
  let mut backend = Fake::new();
  backend.root_shards = 4;
  backend.stuck_at_two = true;
  backend.single_shard = true;
  let root = lanes::run(&config(&dir.0), &backend, &env, &manifest).unwrap();
  let cfg = aggregate::Config { wrap_root: true, ..aggregate_config(&dir.0) };
  backend.clear();
  let output =
    aggregate::run(&cfg, &backend, &env, &manifest, "").unwrap().unwrap();
  assert_eq!(output.address.hex(), root);
  assert_eq!(backend.entries("wrap 4"), 1);
  assert_eq!(backend.entries("single 2"), 1);

  backend.single_shard = false;
  let error =
    aggregate::run(&cfg, &backend, &env, &manifest, "").err().unwrap();
  assert!(error.contains("below 2 trace shards"), "{error}");
}

/// The aggregate cache's entries: cache key file and the proof it names.
fn cache_entries(dir: &Path) -> Vec<(PathBuf, String)> {
  fs::read_dir(dir.join("cache").join("aggregate"))
    .unwrap()
    .map(|entry| {
      let path = entry.unwrap().path();
      let address = fs::read_to_string(&path).unwrap().trim().to_string();
      (path, address)
    })
    .collect()
}

#[test]
fn standalone_aggregation_needs_claim_proofs_only_below_known_joins() {
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 1, 1, 1], &dir.0);
  let backend = Fake::new();
  let root = lanes::run(&config(&dir.0), &backend, &env, &manifest).unwrap();
  let cfg = aggregate_config(&dir.0);

  // A cached root needs no claim proofs and proves nothing.
  backend.clear();
  let output =
    aggregate::run(&cfg, &backend, &env, &manifest, "").unwrap().unwrap();
  assert_eq!(output.address.hex(), root);
  assert_eq!(backend.entries("aggregate"), 0);

  // Supplied aggregate proofs stand in for the cache.
  let entries = cache_entries(&dir.0);
  assert_eq!(entries.len(), 3);
  let supplied: Vec<&str> = entries.iter().map(|(_, a)| a.as_str()).collect();
  let cold = aggregate::Config { use_cache: false, ..aggregate_config(&dir.0) };
  let output =
    aggregate::run(&cold, &backend, &env, &manifest, &supplied.join("\n"))
      .unwrap()
      .unwrap();
  assert_eq!(output.address.hex(), root);
  assert_eq!(backend.entries("aggregate"), 0);

  // Without the root entry, its two cached children are joined again.
  let (root_entry, _) =
    entries.iter().find(|(_, address)| *address == root).unwrap();
  fs::remove_file(root_entry).unwrap();
  let output =
    aggregate::run(&cfg, &backend, &env, &manifest, "").unwrap().unwrap();
  assert_eq!(output.address.hex(), root);
  assert_eq!(backend.entries("aggregate"), 1);

  // With nothing cached, every claim proof is required.
  let error =
    aggregate::run(&cold, &backend, &env, &manifest, "").err().unwrap();
  assert!(error.contains("requires 4 shard proofs"), "{error}");
}

/// Every file under `dir`, recursively.
fn files_under(dir: &Path) -> Vec<PathBuf> {
  let mut out = Vec::new();
  let mut stack = vec![dir.to_path_buf()];
  while let Some(dir) = stack.pop() {
    let Ok(entries) = fs::read_dir(&dir) else { continue };
    for entry in entries {
      let path = entry.unwrap().path();
      if path.is_dir() {
        stack.push(path);
      } else {
        out.push(path);
      }
    }
  }
  out.sort();
  out
}

#[test]
fn fresh_proofs_regenerate_binding_discharge() {
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 1], &dir.0);
  let backend = Fake::new();
  let claim = binding_claim(&env).unwrap();
  let mut claim_bytes = Vec::new();
  claim.put(&mut claim_bytes);
  let proof = FakeProof {
    outer: backend.outer_claim(ChildKind::Ixvm, &claim_bytes),
    shards: 1,
  };
  let wrapper =
    claim_wrapper_bytes(&claim, backend.encode_proof(&proof)).unwrap();
  let address = write_store(&dir.0.join("store"), &wrapper).unwrap();
  let cfg = Config { binding_proof: Some(address), ..config(&dir.0) };
  let root = lanes::run(&cfg, &backend, &env, &manifest).unwrap();
  assert_eq!(backend.entries("extra"), 1);
  backend.clear();
  assert_eq!(lanes::run(&cfg, &backend, &env, &manifest).unwrap(), root);
  assert_eq!(backend.entries("extra"), 0);
  backend.clear();
  assert_eq!(
    lanes::run(&Config { fresh: true, ..cfg }, &backend, &env, &manifest)
      .unwrap(),
    root
  );
  assert_eq!(backend.entries("claim"), 2);
  assert_eq!(backend.entries("aggregate"), 1);
  assert_eq!(backend.entries("extra"), 1);
}

#[test]
fn a_binding_proof_in_memory_discharges_without_writing() {
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 1], &dir.0);
  let backend = Fake::new();
  let assumed = Config { assume_binding: true, ..config(&dir.0) };
  lanes::run(&assumed, &backend, &env, &manifest).unwrap();
  let claim = binding_claim(&env).unwrap();
  let mut claim_bytes = Vec::new();
  claim.put(&mut claim_bytes);
  let proof = FakeProof {
    outer: backend.outer_claim(ChildKind::Ixvm, &claim_bytes),
    shards: 1,
  };
  let wrapper =
    claim_wrapper_bytes(&claim, backend.encode_proof(&proof)).unwrap();
  let before = files_under(&dir.0);
  backend.clear();
  let cfg = aggregate::Config {
    binding_proof: Some(BindingSource::Bytes(wrapper.clone())),
    ..aggregate_config(&dir.0)
  };
  let output =
    aggregate::run(&cfg, &backend, &env, &manifest, "").unwrap().unwrap();
  assert_eq!(backend.entries("extra"), 1);
  assert!(output.wrapper.is_some());
  assert_eq!(files_under(&dir.0), before);
  // The same proof by address needs it in the store.
  let stored = aggregate::Config {
    binding_proof: Some(BindingSource::Stored(Address::hash(&wrapper))),
    ..aggregate_config(&dir.0)
  };
  let error =
    aggregate::run(&stored, &backend, &env, &manifest, "").err().unwrap();
  assert!(error.contains("read"), "{error}");
}

#[test]
fn joins_backfill_alongside_in_flight_claims_without_deadlock() {
  // Multi-threaded fresh runs on 1 and 2 lanes: hold slow leaf claims until
  // a ready join executes alongside them, verifying joins run without waiting
  // for every claim to finish and never deadlock.
  for (lanes_count, hold_ids) in
    [(1usize, [2usize, 3].as_slice()), (2usize, [2, 3, 6, 7].as_slice())]
  {
    let dir = TempDir::new();
    let (env, manifest) = environment(&[1; 8], &dir.0);
    let parsed =
      ShardManifest::from_bytes(&fs::read(&manifest).unwrap()).unwrap();
    let hold: FxHashSet<Address> =
      hold_ids.iter().map(|&i| parsed.shards[i].blocks[0].clone()).collect();
    let gate = Arc::new(BackfillGate::new(hold));
    let mut backend = Fake::new();
    backend.backfill_gate = Some(Arc::clone(&gate));
    let cfg = Config {
      lanes: lanes_count,
      exec_jobs: 4,
      fresh: true,
      ..config(&dir.0)
    };
    let root = lanes::run(&cfg, &backend, &env, &manifest).unwrap();
    assert!(!root.is_empty());
    let state = gate.state.lock().unwrap();
    assert!(
      state.join_started,
      "lanes={lanes_count}: expected ready join to backfill before timeout"
    );
    drop(state);
    assert_eq!(backend.entries("claim"), 8);
    assert_eq!(backend.entries("aggregate"), 7);

    // Warm rerun verifies multi-lane background post-prove persisted every
    // claim and aggregate cleanly.
    backend.clear();
    backend.backfill_gate = None;
    let warm = Config { lanes: lanes_count, exec_jobs: 4, ..config(&dir.0) };
    assert_eq!(lanes::run(&warm, &backend, &env, &manifest).unwrap(), root);
    assert_eq!(backend.entries("claim"), 0);
    assert_eq!(backend.entries("aggregate"), 0);
  }

  // Deterministic leaf-phase backfill: with leaves 0 and 1 already indexed and
  // claims 2..8 queued (`next_claim.is_some()`), the ready (0, 1) join must
  // dispatch ahead of queued claims 3..8 when the GPU prepared queue is empty.
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1; 8], &dir.0);
  let parsed =
    ShardManifest::from_bytes(&fs::read(&manifest).unwrap()).unwrap();
  let mut backend = Fake::new();
  let pre =
    Config { claims_only: true, select: Some(vec![0, 1]), ..config(&dir.0) };
  lanes::run(&pre, &backend, &env, &manifest).unwrap();
  backend.clear();

  let hold: FxHashSet<Address> =
    [parsed.shards[2].blocks[0].clone()].into_iter().collect();
  let gate = Arc::new(BackfillGate::new(hold));
  backend.backfill_gate = Some(Arc::clone(&gate));
  let cfg = Config { lanes: 1, exec_jobs: 2, ..config(&dir.0) };
  let root = lanes::run(&cfg, &backend, &env, &manifest).unwrap();
  assert!(!root.is_empty());
  let state = gate.state.lock().unwrap();
  assert!(
    state.join_started,
    "expected ready join to backfill ahead of queued claims"
  );
  assert!(
    state.claims_at_first_join.is_some_and(|n| n <= 1),
    "expected ready join before queued claims 3..8, saw {:?} claims",
    state.claims_at_first_join
  );
  drop(state);
  assert_eq!(backend.entries("claim"), 6);
  assert_eq!(backend.entries("aggregate"), 7);
}

#[test]
fn smallest_claim_dispatches_first_and_background_post_prove_persists() {
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1; 8], &dir.0);
  let mut parsed =
    ShardManifest::from_bytes(&fs::read(&manifest).unwrap()).unwrap();
  // Distinct predicted record sizes across 4 sibling pairs:
  // (0,1)=35k, (2,3)=90k (heaviest), (4,5)=300 (lightest leaf 5), (6,7)=9k.
  let sizes = [20_000, 15_000, 50_000, 40_000, 200, 100, 5_000, 4_000];
  for (shard, bytes) in parsed.shards.iter_mut().zip(sizes) {
    shard.measured_record_bytes = bytes;
  }
  fs::write(&manifest, parsed.to_bytes()).unwrap();
  let blocks: Vec<Address> =
    parsed.shards.iter().map(|s| s.blocks[0].clone()).collect();

  let backend = Fake::new();
  let cfg = Config { lanes: 1, exec_jobs: 1, fresh: true, ..config(&dir.0) };
  let root = lanes::run(&cfg, &backend, &env, &manifest).unwrap();
  assert_eq!(backend.entries("claim"), 8);
  assert_eq!(backend.entries("aggregate"), 7);
  // Lightest sibling pair (5, 4) dispatches first for fastest cold start,
  // followed by remaining pairs in LPT descending order: (3, 2), (1, 0),
  // (7, 6).
  let expected_order: Vec<Address> =
    [5, 4, 3, 2, 1, 0, 7, 6].into_iter().map(|i| blocks[i].clone()).collect();
  assert_eq!(*backend.claim_order.lock().unwrap(), expected_order);

  // Warm rerun reuses all 8 background-persisted claims and 7 aggregates.
  backend.clear();
  let warm = Config { lanes: 1, exec_jobs: 1, ..config(&dir.0) };
  assert_eq!(lanes::run(&warm, &backend, &env, &manifest).unwrap(), root);
  assert_eq!(backend.entries("claim"), 0);
  assert_eq!(backend.entries("aggregate"), 0);
}

#[test]
fn tampered_claim_proof_fails_closed_before_persisting_or_joining() {
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 1], &dir.0);
  let parsed =
    ShardManifest::from_bytes(&fs::read(&manifest).unwrap()).unwrap();
  let backend = Fake::new();
  let block = parsed.shards[0].blocks[0].clone();
  backend.tamper_claim.lock().unwrap().insert(block);
  let cfg = Config { lanes: 2, exec_jobs: 2, fresh: true, ..config(&dir.0) };
  let error = lanes::run(&cfg, &backend, &env, &manifest).unwrap_err();
  assert!(error.contains("failed verification"), "{error}");
  // Tampered leaf proof must NEVER unlock its parent join or reach the shard
  // proof index.
  assert_eq!(backend.entries("aggregate"), 0);
  let tampered = backend.tampered_keys.lock().unwrap().clone();
  assert_eq!(tampered.len(), 1);
  let index_entry =
    dir.0.join("cache").join("formal-shard-proofs").join(tampered[0].hex());
  assert!(!index_entry.exists());
}

#[test]
fn tampered_join_proof_fails_closed_before_caching_or_root() {
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 1, 1, 1], &dir.0);
  let backend = Fake::new();
  // Post-order 4-leaf plan: leaves 0, 1 -> join 2; leaves 3, 4 -> join 5;
  // root join(2, 5) -> slot 6.
  backend.tamper_join.lock().unwrap().insert(2);
  let cfg = Config { lanes: 2, exec_jobs: 2, fresh: true, ..config(&dir.0) };
  let error = lanes::run(&cfg, &backend, &env, &manifest).unwrap_err();
  assert!(error.contains("failed verification"), "{error}");
  // Tampered join proof must NEVER be persisted to the aggregate cache or
  // consumed by the root join.
  assert_eq!(backend.entries("aggregate 6"), 0);
  assert_eq!(backend.entries("wrap"), 0);
  let tampered = backend.tampered_keys.lock().unwrap().clone();
  assert_eq!(tampered.len(), 1);
  let cache_entry =
    dir.0.join("cache").join("aggregate").join(tampered[0].hex());
  assert!(!cache_entry.exists());
}

#[test]
fn prover_switch_releases_device_memory_on_lane() {
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1, 1], &dir.0);
  let backend = Fake::new();
  let cfg = Config { lanes: 1, exec_jobs: 1, fresh: true, ..config(&dir.0) };
  lanes::run(&cfg, &backend, &env, &manifest).unwrap();
  // Single lane proves 2 claims (Ixvm) then 1 root (Aggr): exactly 1 switch.
  assert_eq!(backend.entries("release_device_memory"), 1);
}

#[test]
fn quad_join_lanes_and_standalone_match_binary_root_bit_exact() {
  // 8-leaf tree: binary has 7 joins; hybrid & full both have 2 quad joins +
  // 1 binary root = 3 joins, producing the exact same root claim and address!
  let dir = TempDir::new();
  let (env, manifest) = environment(&[1; 8], &dir.0);
  let mut backend = Fake::new();
  backend.supports_quad = true;

  let mut off_cfg = Config { lanes: 2, exec_jobs: 4, fresh: true, ..config(&dir.0) };
  off_cfg.fold.quad_joins = Some(QuadJoinMode::Off);
  let root_off = lanes::run(&off_cfg, &backend, &env, &manifest).unwrap();
  assert_eq!(backend.entries("claim"), 8);
  assert_eq!(backend.entries("aggregate"), 7);

  backend.clear();
  let mut hybrid_cfg =
    Config { lanes: 2, exec_jobs: 4, fresh: true, ..config(&dir.0) };
  hybrid_cfg.fold.quad_joins = None; // auto -> Hybrid on quad-capable backend
  let root_hybrid = lanes::run(&hybrid_cfg, &backend, &env, &manifest).unwrap();
  assert_eq!(root_hybrid, root_off);
  assert_eq!(backend.entries("claim"), 8);
  assert_eq!(backend.entries("aggregate"), 3);
  let shapes: Vec<String> = backend
    .log
    .lock()
    .unwrap()
    .iter()
    .filter_map(|e| e.strip_prefix("aggregate "))
    .map(|e| e.rsplit(' ').next().unwrap().to_owned())
    .collect();
  assert_eq!(shapes, vec!["20", "20", "9"]);

  // Warm rerun resumes cached quad joins cleanly (0 claims, 0 aggregates).
  backend.clear();
  let warm = Config { lanes: 2, exec_jobs: 4, ..config(&dir.0) };
  assert_eq!(lanes::run(&warm, &backend, &env, &manifest).unwrap(), root_off);
  assert_eq!(backend.entries("claim"), 0);
  assert_eq!(backend.entries("aggregate"), 0);

  // 4-leaf tree with Full mode: 1 Shape-20 quad root (0 binary joins) matches
  // binary root bit-exact; also test flat Shape-19 (`structural_above = 100`).
  for (threshold, expected_shape) in [(0usize, "20"), (100usize, "19")] {
    let dir4 = TempDir::new();
    let (env4, manifest4) = environment(&[1; 4], &dir4.0);
    let mut b4 = Fake::new();
    b4.supports_quad = true;
    let mut off4 = Config {
      lanes: 1,
      exec_jobs: 2,
      fresh: true,
      ..Config::new(1, 1 << 30, 2, threshold)
    };
    off4.store_dir = Some(dir4.0.join("store"));
    off4.cache_root = Some(dir4.0.join("cache"));
    off4.fold.quad_joins = Some(QuadJoinMode::Off);
    let r_bin = lanes::run(&off4, &b4, &env4, &manifest4).unwrap();

    b4.clear();
    let mut full4 = off4;
    full4.fold.quad_joins = Some(QuadJoinMode::Full);
    let r_quad = lanes::run(&full4, &b4, &env4, &manifest4).unwrap();
    assert_eq!(r_quad, r_bin);
    assert_eq!(b4.entries("aggregate"), 1);
    let log4 = b4.log.lock().unwrap().clone();
    assert!(
      log4.iter().any(|e| e.ends_with(&format!("shape {expected_shape}"))),
      "expected shape {expected_shape} in {log4:?}"
    );
  }

  // Fail-closed: requesting explicit QuadJoinMode on a non-quad backend errs.
  backend.supports_quad = false;
  let mut req_full = config(&dir.0);
  req_full.fold.quad_joins = Some(QuadJoinMode::Full);
  let err = lanes::run(&req_full, &backend, &env, &manifest).unwrap_err();
  assert!(err.contains("Shapes 19/20"), "{err}");

  let aggr_err = aggregate::run(
    &aggregate::Config {
      quad_joins: Some(QuadJoinMode::Hybrid),
      ..aggregate_config(&dir.0)
    },
    &backend,
    &env,
    &manifest,
    "",
  )
  .err()
  .unwrap();
  assert!(aggr_err.contains("Shapes 19/20"), "{aggr_err}");
}

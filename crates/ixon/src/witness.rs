//! Backend-independent advice recipe for IxVM `verify_claim` executions.
//!
//! A [`ClaimWitness`] is the claim together with the advice streams the
//! IxVM kernel reads while checking it, as `(channel, key, payload)`
//! triples whose payloads are still bytes or numeric tags. Converting the
//! payloads to field elements, and laying them out in arenas, is left to
//! the consumer: the legacy prover fills an `IOBuffer`, the formal prover
//! binds the streams to its hint providers. Keeping the recipe here, next
//! to the environment and claim conventions, keeps both backends on one
//! definition of what a witness contains.
//!
//! # Channels
//!
//! | ch | payload                         | key                         |
//! |----|---------------------------------|-----------------------------|
//! | 0  | claim wire bytes                | packed `blake3(claim)` (8 words) |
//! | 1  | assumption tree serialization   | tree root (32 bytes)        |
//! | 2  | constant wire bytes             | constant address            |
//! | 3  | reducibility hint, numeric tag  | definition address          |
//! | 4  | blob bytes                      | blob address                |
//! | 6  | role binding bytes              | binding address             |
//! | 7  | model payload ([`ModelAdvice`]) | inductive block address     |
//!
//! Constant and blob addresses share a hash codomain, so one address can
//! be seeded on both channel 2 and channel 4. The kernel decides which
//! table a reference means from its Expr context (`Ref`/`Prj` against
//! `Str`/`Nat`), so the two channels are filled independently and no
//! discriminator is shipped.
//!
//! Reducibility hints keep their numeric encoding ([`hint_tag`]); a tag
//! can exceed one byte and must not be truncated to a byte payload.
//!
//! # Stream order
//!
//! Arena offsets are assigned per channel in stream order and are visible
//! in execution records, so the order is part of the recipe:
//!
//! 1. channels ascend: 0, 1, 2, 3, 4, 6, 7;
//! 2. channel 1 follows the claim's fields: the subject tree of a
//!    `CheckEnv` claim, then its assumption tree when present;
//! 3. channels 2, 3, 4 and 7 ascend by address bytes.
//!
//! The order depends only on the environment and the request, never on
//! hash-set iteration, so building twice yields identical streams.
//!
//! # Role binding
//!
//! Every claim is made relative to the environment's own role binding
//! ([`ClaimContext::for_env`]), which the kernel reads from channel 6. Its
//! bound roles and proof evidence ([`binding_roots`]) are walked as extra
//! roots of the byte scope, so the kernel finds every record it validates
//! the binding against. This is what `IxVM.ClaimHarness.buildClaimWitness`
//! and `buildShardCheckEnvWitness` emit.
//!
//! # Scopes
//!
//! The thin frontier committed by a shard claim and the byte scope shipped
//! to the kernel are different sets; see [`crate::shard_claim`]. The byte
//! scope is [`witness_scope`]: the full structural closure of the roots,
//! including the projection wrappers the kernel synthesizes for every
//! `Muts` block it reaches, together with every primitive the kernel may
//! fabricate references to while reducing, and the binding's roots.
//!
//! # Models
//!
//! A mutual or nested inductive block is checked against model advice
//! ([`ModelAdvice`], carried by [`Env::models`]). The scope follows each
//! block's advice dependencies and the generated records' edges, the
//! records, hints and blobs ship on channels 2, 3 and 4 where the
//! environment has none of its own, and every block in scope with a
//! payload ships it on channel 7. This is `IxVM.ClaimHarness.addEntries`.

use std::borrow::Cow;
use std::fmt;

use ix_common::address::Address;
use ix_common::env::ReducibilityHints;
use ix_common::prim_addrs::PrimAddrs;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::assumption_tree::AssumptionTree;
use crate::env::Env;
use crate::lazy::BytesSource;
use crate::model_advice::ModelAdvice;
use crate::proof::{Claim, ClaimContext, spec_digest};
use crate::role_table::RoleTable;
use crate::shard_claim::{outside_logic_at, shard_check_env_claim};

pub const CLAIM_CHANNEL: u8 = 0;
pub const TREE_CHANNEL: u8 = 1;
pub const CONSTANT_CHANNEL: u8 = 2;
pub const HINT_CHANNEL: u8 = 3;
pub const BLOB_CHANNEL: u8 = 4;
pub const ROLE_CHANNEL: u8 = 6;
pub const MODEL_CHANNEL: u8 = 7;

/// The key a stream is stored under.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum StreamKey {
  /// A claim digest, keyed as the eight packed words `verify_claim`
  /// receives as its public input.
  ClaimDigest(Address),
  /// A content address, keyed as its 32 bytes.
  Address(Address),
}

impl StreamKey {
  /// The key as field-sized words: eight packed little-endian `u32`s for
  /// a claim digest, one word per byte for an address.
  pub fn words(&self) -> Vec<u64> {
    match self {
      StreamKey::ClaimDigest(digest) => packed_digest_words(digest).to_vec(),
      StreamKey::Address(addr) => {
        addr.as_bytes().iter().map(|b| u64::from(*b)).collect()
      },
    }
  }
}

/// An address as eight little-endian packed `u32` words: the
/// `verify_claim` public input and the channel 0 key. Matches the
/// in-circuit `b3_pack`.
pub fn packed_digest_words(addr: &Address) -> [u64; 8] {
  let words = addr.as_bytes().as_chunks::<4>().0;
  std::array::from_fn(|i| u64::from(u32::from_le_bytes(words[i])))
}

/// A stream payload before field-element expansion.
#[derive(Clone, Debug)]
pub enum Payload {
  /// One value per byte. Constant payloads share the environment's
  /// backing storage.
  Bytes(BytesSource),
  /// A single numeric value.
  Tag(u64),
}

impl Payload {
  /// Number of field values the payload expands to.
  pub fn len(&self) -> usize {
    match self {
      Payload::Bytes(bytes) => bytes.len(),
      Payload::Tag(_) => 1,
    }
  }

  pub fn is_empty(&self) -> bool {
    self.len() == 0
  }

  /// The payload's values, one `u64` per field element.
  pub fn values(&self) -> Vec<u64> {
    match self {
      Payload::Bytes(bytes) => {
        bytes.as_slice().iter().map(|b| u64::from(*b)).collect()
      },
      Payload::Tag(tag) => vec![*tag],
    }
  }
}

#[derive(Clone, Debug)]
pub struct AdviceStream {
  pub channel: u8,
  pub key: StreamKey,
  pub payload: Payload,
}

/// A claim and the advice its `verify_claim` execution reads, in the
/// module's stream order.
#[derive(Clone, Debug)]
pub struct ClaimWitness {
  pub claim: Claim,
  pub claim_bytes: Vec<u8>,
  /// `blake3(claim_bytes)`.
  pub digest: Address,
  pub streams: Vec<AdviceStream>,
}

impl ClaimWitness {
  /// The `verify_claim` public input.
  pub fn digest_words(&self) -> [u64; 8] {
    packed_digest_words(&self.digest)
  }
}

/// A claim form whose advice is prepared from the environment alone. The
/// typing claims are made under the environment's own binding, assumed
/// rather than validated with `assume_binding`.
#[derive(Clone, Copy, Debug)]
pub enum WitnessRequest<'a> {
  /// `Check { ctx, const_addr, assumptions: None }`.
  Check { target: &'a Address, assume_binding: bool },
  /// A shard `CheckEnv` over the given owned constants, with the thin
  /// frontier of [`crate::shard_claim`] as its assumptions. `inert` must be
  /// [`crate::shard_claim::inert_users`] of the environment the request is
  /// made against; it is passed in so that one environment pass serves every
  /// shard.
  ShardCheckEnv {
    owned: &'a [Address],
    inert: &'a FxHashSet<Address>,
    assume_binding: bool,
  },
  /// `Binding { spec, binding }` for the environment's own binding.
  Binding,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WitnessError {
  EmptyOwned,
  /// The environment carries no role binding.
  Unbound,
  /// A canonical tree's root disagrees with the claim computed from the
  /// same leaves.
  TreeMismatch,
  /// The claim's user-axioms root is not the root of the environment's
  /// user axioms.
  AxiomsMismatch,
  /// The claim recomputed from the request is not the expected claim.
  ClaimMismatch {
    expected: Box<Claim>,
    computed: Box<Claim>,
  },
}

impl fmt::Display for WitnessError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      WitnessError::EmptyOwned => write!(f, "shard owns no constants"),
      WitnessError::Unbound => {
        write!(f, "the environment carries no role binding")
      },
      WitnessError::TreeMismatch => {
        write!(f, "canonical tree root disagrees with the shard claim")
      },
      WitnessError::AxiomsMismatch => {
        write!(
          f,
          "the claim's axioms root is not the environment's user axioms"
        )
      },
      WitnessError::ClaimMismatch { expected, computed } => write!(
        f,
        "recomputed claim {computed:?} differs from expected claim {expected:?}"
      ),
    }
  }
}

impl std::error::Error for WitnessError {}

/// Recompute the claim for `request`, require it to equal `expected`, and
/// only then build its advice, in the `form` of the program that reads it.
/// The expected claim is never replaced: on a mismatch no advice is
/// produced.
pub fn prepare(
  env: &Env,
  request: WitnessRequest<'_>,
  expected: &Claim,
  form: ModelForm,
) -> Result<ClaimWitness, WitnessError> {
  let statement = Statement::new(env, request)?;
  if &statement.claim != expected {
    return Err(WitnessError::ClaimMismatch {
      expected: Box::new(expected.clone()),
      computed: Box::new(statement.claim),
    });
  }
  statement.into_witness(env, form)
}

/// The claim [`prepare`] would compare against, without building advice.
pub fn claim(
  env: &Env,
  request: WitnessRequest<'_>,
) -> Result<Claim, WitnessError> {
  Ok(Statement::new(env, request)?.claim)
}

/// The witness of `request` in `form`, whatever claim it recomputes.
pub fn witness(
  env: &Env,
  request: WitnessRequest<'_>,
  form: ModelForm,
) -> Result<ClaimWitness, WitnessError> {
  Statement::new(env, request)?.into_witness(env, form)
}

/// The context of a typing claim over `env`'s own role binding.
pub fn claim_context(
  env: &Env,
  assume_binding: bool,
) -> Result<ClaimContext, WitnessError> {
  let ctx =
    ClaimContext::for_env(env).map_err(|_unbound| WitnessError::Unbound)?;
  Ok(if assume_binding { ctx.assuming_binding() } else { ctx })
}

struct Statement<'a> {
  claim: Claim,
  roots: Cow<'a, [Address]>,
  trees: Vec<AssumptionTree>,
  /// The claim's assumption leaves.
  assumed: FxHashSet<Address>,
}

impl<'a> Statement<'a> {
  fn new(env: &Env, request: WitnessRequest<'a>) -> Result<Self, WitnessError> {
    match request {
      WitnessRequest::Check { target, assume_binding } => {
        Ok(Self::check(claim_context(env, assume_binding)?, target))
      },
      WitnessRequest::ShardCheckEnv { owned, inert, assume_binding } => {
        Self::shard(&claim_context(env, assume_binding)?, env, inert, owned)
      },
      WitnessRequest::Binding => Self::binding(env),
    }
  }

  fn check(ctx: ClaimContext, target: &'a Address) -> Self {
    Self {
      claim: Claim::Check {
        ctx,
        const_addr: target.clone(),
        assumptions: None,
      },
      roots: Cow::Borrowed(std::slice::from_ref(target)),
      trees: Vec::new(),
      assumed: FxHashSet::default(),
    }
  }

  /// The scope of a binding claim is the primitives and the binding's
  /// roots alone, which [`witness_scope`] adds to every scope.
  fn binding(env: &Env) -> Result<Self, WitnessError> {
    let binding =
      env.role_binding.as_ref().ok_or(WitnessError::Unbound)?.address.clone();
    Ok(Self {
      claim: Claim::Binding { spec: spec_digest(), binding },
      roots: Cow::Borrowed(&[]),
      trees: Vec::new(),
      assumed: FxHashSet::default(),
    })
  }

  /// The claim leaves out the owned constants outside Lean's logic
  /// ([`outside_logic_at`]) and those that use an inert axiom
  /// (`inert`, [`crate::shard_claim::inert_users`]), so its subject tree and
  /// the witness roots must too:
  /// IxVM refuses them as seeds, and no claimable constant needs them.
  fn shard(
    ctx: &ClaimContext,
    env: &Env,
    inert: &FxHashSet<Address>,
    owned: &'a [Address],
  ) -> Result<Self, WitnessError> {
    let claimable: Vec<Address> = owned
      .iter()
      .filter(|a| !outside_logic_at(env, a) && !inert.contains(*a))
      .cloned()
      .collect();
    let (claim, frontier) = shard_check_env_claim(ctx, env, inert, &claimable)
      .ok_or(WitnessError::EmptyOwned)?;
    let subject =
      AssumptionTree::canonical(&claimable).ok_or(WitnessError::EmptyOwned)?;
    let assumptions = AssumptionTree::canonical(&frontier);
    let consistent = matches!(
      &claim,
      Claim::CheckEnv { root, assumptions: asm, .. }
        if *root == subject.root()
          && *asm == assumptions.as_ref().map(AssumptionTree::root)
    );
    if !consistent {
      return Err(WitnessError::TreeMismatch);
    }
    let mut trees = vec![subject];
    trees.extend(assumptions);
    let assumed = frontier.into_iter().collect();
    Ok(Self { claim, roots: Cow::Owned(claimable), trees, assumed })
  }

  fn into_witness(
    self,
    env: &Env,
    form: ModelForm,
  ) -> Result<ClaimWitness, WitnessError> {
    let binding = env.role_binding.as_ref().ok_or(WitnessError::Unbound)?;
    // A context naming user axioms has the kernel load their tree and every
    // axiom in it (`KernelRoles::load_role_ctx`), whatever the target.
    let axioms = self
      .claim
      .context()
      .and_then(|c| c.axioms.as_ref())
      .map(|root| {
        ClaimContext::user_axiom_tree(env)
          .filter(|tree| tree.root() == *root)
          .ok_or(WitnessError::AxiomsMismatch)
      })
      .transpose()?;
    let mut claim_bytes = Vec::new();
    self.claim.put(&mut claim_bytes);
    let digest = Address::hash(&claim_bytes);
    let mut streams = vec![AdviceStream {
      channel: CLAIM_CHANNEL,
      key: StreamKey::ClaimDigest(digest.clone()),
      payload: Payload::Bytes(claim_bytes.clone().into()),
    }];
    streams.extend(self.trees.iter().map(tree_stream));
    let mut roots = self.roots.to_vec();
    if let Some(tree) = &axioms {
      if !self.trees.iter().any(|t| t.root() == tree.root()) {
        streams.push(tree_stream(tree));
      }
      roots.extend(ClaimContext::user_axioms(env));
    }
    let scope = witness_scope(env, &roots, &self.assumed, form);
    streams.extend(scope_streams(env, &scope));
    streams.push(AdviceStream {
      channel: ROLE_CHANNEL,
      key: StreamKey::Address(binding.address.clone()),
      payload: Payload::Bytes(BytesSource::Heap(binding.bytes.clone())),
    });
    streams.extend(model_streams(env, &scope));
    Ok(ClaimWitness { claim: self.claim, claim_bytes, digest, streams })
  }
}

/// An assumption tree's channel 1 stream, keyed by its root.
pub fn tree_stream(tree: &AssumptionTree) -> AdviceStream {
  AdviceStream {
    channel: TREE_CHANNEL,
    key: StreamKey::Address(tree.root()),
    payload: Payload::Bytes(tree.ser().into()),
  }
}

/// Numeric reducibility hint: `Opaque → 0`, `Abbrev → 0xFFFF_FFFF`,
/// `Regular n → min(1 + n, 0xFFFF_FFFE)`, as the kernel's
/// `load_constant_hint` decodes it.
pub fn hint_tag(hint: &ReducibilityHints) -> u64 {
  match hint {
    ReducibilityHints::Opaque => 0,
    ReducibilityHints::Abbrev => 0xFFFF_FFFF,
    ReducibilityHints::Regular(n) => (1 + u64::from(*n)).min(0xFFFF_FFFE),
  }
}

/// Every primitive address the kernel can name: the Lean parity table and
/// the reserved reduction markers.
pub fn primitive_addresses() -> Vec<Address> {
  let mut addrs: Vec<Address> = PrimAddrs::lean_parity_table()
    .iter()
    .map(|(name, hex)| {
      Address::from_hex(hex)
        .unwrap_or_else(|| panic!("primitive {name}: invalid address hex"))
    })
    .collect();
  addrs.extend(
    PrimAddrs::reserved_marker_addrs().into_iter().map(|(_, addr)| addr),
  );
  addrs
}

/// The constants the role binding names: every bound role and every proof
/// evidence theorem, as far as the environment carries them. An absent or
/// unparsable binding names none. Mirrors `IxVM.ClaimHarness.bindingRoots`.
pub fn binding_roots(env: &Env) -> Vec<Address> {
  let Some(binding) = &env.role_binding else { return Vec::new() };
  let Ok(table) = RoleTable::from_bytes(&binding.bytes) else {
    return Vec::new();
  };
  table.records().filter(|a| env.consts.contains_key(*a)).cloned().collect()
}

/// The byte scope of a witness for `roots`: [`Env::bfs_closure`] of the
/// roots together with every primitive present in the environment and the
/// role binding's roots ([`binding_roots`]).
///
/// `bfs_closure` follows `refs`, each projection's block, and every
/// member and constructor wrapper a `Muts` block derives. The kernel's
/// `get_ci` synthesizes those wrapper addresses itself and faults their
/// bytes, so they ship even when no `refs` edge names them.
///
/// Primitives are walked as additional roots because the kernel fabricates
/// references to them while reducing (`Nat.succ`, `Bool.true`, string
/// literal constructors, ...), and definitional equality may unfold their
/// bodies, whose references are reachable from nowhere else.
///
/// Every inductive block the claim's checker installs brings its recursor
/// records and their closure, and names its recursor block on channel 7
/// ([`add_recursors`]): IxVM installs an inductive block only with its
/// recursors, and no edge leads from a block to them. `assumed` holds the
/// claim's assumption leaves; a block reached only through them is not
/// installed and gains nothing. `form` says which program the witness is for
/// ([`ModelForm`]).
pub fn witness_scope(
  env: &Env,
  roots: &[Address],
  assumed: &FxHashSet<Address>,
  form: ModelForm,
) -> WitnessScope {
  let mut all_roots = roots.to_vec();
  all_roots.extend(
    primitive_addresses().into_iter().filter(|a| env.consts.contains_key(a)),
  );
  all_roots.extend(binding_roots(env));
  let addrs = match form.models(env) {
    Some(models) if !models.is_empty() => {
      let mut closure = FxHashSet::default();
      walk(env, Some(models), &mut closure, all_roots.clone(), None);
      closure
    },
    _ => env.bfs_closure(&all_roots),
  };
  #[cfg_attr(target_arch = "riscv64", allow(unused_mut))]
  let mut scope = WitnessScope { addrs, heads: FxHashMap::default(), form };
  #[cfg(not(target_arch = "riscv64"))]
  add_recursors(env, &mut scope, all_roots, assumed);
  #[cfg(target_arch = "riscv64")]
  let _ = assumed;
  scope
}

/// What a witness carries for inductive blocks, by the program that reads it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ModelForm {
  /// IxVM-A: the environment's model advice (records, hints and blobs on
  /// channels 2 to 4, dependencies in the scope), each model payload on
  /// channel 7, and a recursor head for every other installed block.
  Payloads,
  /// IxVM-C: no model advice at all; channel 7 carries exactly the recursor
  /// head of every installed safe inductive block, modeled or not.
  HeadsOnly,
}

impl ModelForm {
  /// The model advice a witness of this form draws on.
  fn models(self, env: &Env) -> Option<&ModelAdvice> {
    match self {
      ModelForm::Payloads => Some(&env.models),
      ModelForm::HeadsOnly => None,
    }
  }
}

/// A witness's byte scope ([`witness_scope`]) with the recursor block each
/// installed inductive block names on channel 7.
#[derive(Debug, Clone)]
pub struct WitnessScope {
  /// Every address whose constant, hint, blob or model payload ships.
  pub addrs: FxHashSet<Address>,
  /// Per installed inductive block that gets a recursor head
  /// ([`crate::model_advice::recursor_head`]), the recursor record it names:
  /// every installed block for [`ModelForm::HeadsOnly`], those without a model
  /// payload ([`crate::model_advice::carries_model`]) for
  /// [`ModelForm::Payloads`].
  pub heads: FxHashMap<Address, Address>,
  /// The program the scope is for.
  pub form: ModelForm,
}

/// Extend `scope` for the blocks the claim's checker installs: the safe
/// inductive blocks reached from `roots` without passing through an address
/// of `assumed` ([`installed_walk`]). Each brings every recursor record of
/// [`crate::shard::RecursorIndex`] that eliminates it, walked into
/// `scope.addrs` with the edges of [`witness_scope`]; what a recursor reaches
/// outside `assumed` is installed in turn, to a fixed point. Each such block
/// gets a recursor head naming its first recursor record, unless the scope
/// keeps model payloads and the block has one. Unsafe blocks gain none: IxVM
/// refuses them.
#[cfg(not(target_arch = "riscv64"))]
fn add_recursors(
  env: &Env,
  scope: &mut WitnessScope,
  roots: Vec<Address>,
  assumed: &FxHashSet<Address>,
) {
  use crate::model_advice::carries_model;
  use crate::shard::{RecursorIndex, is_safe_inductive_block_at};
  let models = scope.form.models(env);
  let has_model = |a: &Address| {
    models.is_some_and(|m| m.payloads.get(a).is_some_and(|p| carries_model(p)))
  };
  let mut index: Option<std::sync::Arc<RecursorIndex>> = None;
  // With no assumption every address of the scope is installed, and the
  // scope walk itself reports what each round adds.
  let mut installed: Option<FxHashSet<Address>> = None;
  let mut fresh: Vec<Address> = if assumed.is_empty() {
    scope.addrs.iter().cloned().collect()
  } else {
    let set = installed.insert(FxHashSet::default());
    installed_walk(env, models, set, roots, assumed)
  };
  loop {
    let mut recursors: Vec<Address> = Vec::new();
    for addr in &fresh {
      if !is_safe_inductive_block_at(env, addr) {
        continue;
      }
      let index = index.get_or_insert_with(|| RecursorIndex::of(env));
      let owners = index.recursors(addr);
      if let Some(first) = owners.first()
        && !has_model(addr)
      {
        scope.heads.insert(addr.clone(), first.clone());
      }
      recursors.extend(owners.iter().cloned());
    }
    if recursors.is_empty() {
      return;
    }
    let unseen: Vec<Address> =
      recursors.iter().filter(|r| !scope.addrs.contains(*r)).cloned().collect();
    let added = walk(env, models, &mut scope.addrs, unseen, None);
    fresh = match installed.as_mut() {
      None => added,
      Some(set) => installed_walk(env, models, set, recursors, assumed),
    };
  }
}

/// [`walk`] that neither enters nor expands an address of `assumed`: what
/// the claim's checker installs rather than takes as an assumption.
#[cfg(not(target_arch = "riscv64"))]
fn installed_walk(
  env: &Env,
  models: Option<&ModelAdvice>,
  installed: &mut FxHashSet<Address>,
  queue: Vec<Address>,
  assumed: &FxHashSet<Address>,
) -> Vec<Address> {
  walk(env, models, installed, queue, Some(assumed))
}

/// Extend `closure` with everything `queue` reaches along the edges of
/// [`Env::bfs_closure`] and, given model advice, each modeled block's advice
/// dependencies and the edges of the generated records (as
/// `IxVM.ClaimHarness.closureFromRoots` does), never entering an address of
/// `skip`. Returns the addresses it adds.
fn walk(
  env: &Env,
  models: Option<&ModelAdvice>,
  closure: &mut FxHashSet<Address>,
  mut queue: Vec<Address>,
  skip: Option<&FxHashSet<Address>>,
) -> Vec<Address> {
  let mut added: Vec<Address> = Vec::new();
  while let Some(addr) = queue.pop() {
    if skip.is_some_and(|s| s.contains(&addr)) || !closure.insert(addr.clone())
    {
      continue;
    }
    added.push(addr.clone());
    if let Some(deps) = models.and_then(|m| m.deps.get(&addr)) {
      queue.extend(deps.iter().cloned());
    }
    let constant =
      env.consts.get(&addr).and_then(|r| r.value().get().ok()).or_else(|| {
        models.and_then(|m| m.records.get(&addr)).and_then(|r| r.get().ok())
      });
    let Some(c) = constant else { continue };
    let mut edges = Vec::new();
    Env::closure_edges(&addr, &c, &mut edges);
    queue.extend(edges.into_iter().filter(|e| !closure.contains(e)));
  }
  added
}

/// Channel 2, 3 and 4 streams for every address of `scope` the environment
/// carries (or, for [`ModelForm::Payloads`], its model advice), in stream
/// order. Other addresses produce no stream.
pub fn scope_streams(env: &Env, scope: &WitnessScope) -> Vec<AdviceStream> {
  let mut addrs: Vec<&Address> = scope.addrs.iter().collect();
  addrs.sort_unstable();
  let stream = |channel, addr: &Address, payload| AdviceStream {
    channel,
    key: StreamKey::Address(addr.clone()),
    payload,
  };
  let models = scope.form.models(env);
  let mut streams = Vec::new();
  for addr in &addrs {
    let bytes = match env.consts.get(*addr) {
      Some(constant) => constant.bytes_source().clone(),
      None => match models.and_then(|m| m.records.get(*addr)) {
        Some(record) => record.bytes_source().clone(),
        None => continue,
      },
    };
    streams.push(stream(CONSTANT_CHANNEL, addr, Payload::Bytes(bytes)));
  }
  for addr in &addrs {
    let tag = match env.anon_hints.get(*addr) {
      Some(hint) => hint_tag(&hint),
      None => match models.and_then(|m| m.hints.get(*addr)) {
        Some(&tag) => tag,
        None => continue,
      },
    };
    streams.push(stream(HINT_CHANNEL, addr, Payload::Tag(tag)));
  }
  for addr in &addrs {
    let bytes = match env.blobs.get(*addr) {
      Some(blob) => BytesSource::from(blob.value().clone()),
      None => match models.and_then(|m| m.blobs.get(*addr)) {
        Some(blob) => BytesSource::from(blob.clone()),
        None => continue,
      },
    };
    streams.push(stream(BLOB_CHANNEL, addr, Payload::Bytes(bytes)));
  }
  streams
}

/// Channel 7 streams, in address order. This is the one place that decides
/// what channel 7 carries for each program ([`ModelForm`]):
/// - [`ModelForm::HeadsOnly`] (IxVM-C): the recursor head
///   ([`crate::model_advice::recursor_head`]) of every block of
///   `scope.heads`, and nothing else;
/// - [`ModelForm::Payloads`] (IxVM-A): every model payload of a block in
///   `scope.addrs`, with a recursor head in place of the empty or missing
///   payload of every block of `scope.heads`.
pub fn model_streams(env: &Env, scope: &WitnessScope) -> Vec<AdviceStream> {
  let payloads = scope.form.models(env).map(|m| &m.payloads);
  let mut blocks: Vec<&Address> = scope
    .addrs
    .iter()
    .filter(|a| {
      scope.heads.contains_key(*a)
        || payloads.is_some_and(|p| p.contains_key(*a))
    })
    .collect();
  blocks.sort_unstable();
  blocks
    .into_iter()
    .filter_map(|addr| {
      let payload = match (scope.heads.get(addr), payloads) {
        (Some(rec_block), _) => crate::model_advice::recursor_head(rec_block),
        (None, Some(p)) => p.get(addr)?.clone(),
        (None, None) => return None,
      };
      Some(AdviceStream {
        channel: MODEL_CHANNEL,
        key: StreamKey::Address(addr.clone()),
        payload: Payload::Bytes(BytesSource::from(payload)),
      })
    })
    .collect()
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::constant::{
    Axiom, Constant, ConstantInfo, DefKind, Definition, MutConst,
  };
  use crate::expr::Expr;
  use crate::lazy::LazyConstant;
  use crate::shard_claim::inert_users;
  use ix_common::env::DefinitionSafety;
  use std::sync::Arc;

  fn axiom_using(refs: Vec<Address>) -> Constant {
    let mut typ: Arc<Expr> = Arc::new(Expr::Sort(0));
    for i in 0..refs.len() {
      typ = Arc::new(Expr::App(typ, Arc::new(Expr::Ref(i as u64, vec![]))));
    }
    Constant::with_tables(
      ConstantInfo::Axio(Axiom { is_unsafe: false, lvls: 0, typ }),
      Vec::new(),
      refs,
      Vec::new(),
    )
  }

  /// a -> b -> c, with `b` a dual-use constant/blob address and `c`
  /// carrying a hint, bound to a role table that binds `Nat` to `r`, a
  /// constant no other constant reaches.
  fn chain() -> (Env, Address, Address, Address, Address) {
    let mut env = Env::new();
    let a = Address::hash(b"a");
    let b = Address::hash(b"b");
    let c = Address::hash(b"c");
    let r = Address::hash(b"r");
    env.store_const(a.clone(), axiom_using(vec![b.clone()]));
    env.store_const(b.clone(), axiom_using(vec![c.clone()]));
    env.store_const(c.clone(), axiom_using(vec![]));
    env.store_const(r.clone(), axiom_using(vec![]));
    env.blobs.insert(b.clone(), vec![7, 8, 9]);
    env.anon_hints.insert(c.clone(), ReducibilityHints::Regular(300));
    let bytes = RoleTable {
      version: 2,
      bound: vec![(crate::role_table::Role::Nat, r.clone())],
      evidence: vec![],
    }
    .to_bytes()
    .unwrap();
    env.role_binding = Some(crate::env::RoleBinding {
      address: Address::hash(&bytes),
      bytes: bytes.into(),
    });
    (env, a, b, c, r)
  }

  fn shard<'a>(env: &Env, owned: &'a [Address]) -> WitnessRequest<'a> {
    let inert = Box::leak(Box::new(inert_users(env)));
    WitnessRequest::ShardCheckEnv { owned, inert, assume_binding: false }
  }

  fn layout(w: &ClaimWitness) -> Vec<(u8, Vec<u64>, Vec<u64>)> {
    w.streams
      .iter()
      .map(|s| (s.channel, s.key.words(), s.payload.values()))
      .collect()
  }

  #[test]
  fn packed_digest_words_are_little_endian_u32() {
    let addr = Address::hash(b"digest");
    let words = packed_digest_words(&addr);
    let bytes = addr.as_bytes();
    assert_eq!(
      words[1],
      u64::from(bytes[4])
        | u64::from(bytes[5]) << 8
        | u64::from(bytes[6]) << 16
        | u64::from(bytes[7]) << 24
    );
  }

  #[test]
  fn model_advice_ships_on_its_channels() {
    let (mut env, a, _, c, _) = chain();
    let model = Address::hash(b"model");
    let elsewhere = Address::hash(b"elsewhere");
    let mut models = ModelAdvice::default();
    models
      .records
      .insert(model.clone(), LazyConstant::from_constant(axiom_using(vec![])));
    models.hints.insert(model.clone(), 5);
    models.hints.insert(c.clone(), 9);
    models.payloads.insert(c.clone(), b"payload".to_vec());
    models.payloads.insert(elsewhere.clone(), b"unused".to_vec());
    models.deps.insert(c.clone(), vec![model.clone()]);
    env.models = Arc::new(models);
    let owned = [a];
    let w = witness(&env, shard(&env, &owned), ModelForm::Payloads).unwrap();
    let channels: Vec<u8> = w.streams.iter().map(|s| s.channel).collect();
    assert!(channels.is_sorted());
    let find = |channel, addr: &Address| {
      w.streams.iter().find(|s| {
        s.channel == channel && s.key == StreamKey::Address(addr.clone())
      })
    };
    // The block's dependency is in scope with its record and hint.
    assert!(find(CONSTANT_CHANNEL, &model).is_some());
    assert_eq!(find(HINT_CHANNEL, &model).unwrap().payload.values(), [5]);
    // The environment's own hint wins over the advice's.
    assert_eq!(find(HINT_CHANNEL, &c).unwrap().payload.values(), [301]);
    // Only blocks in scope ship their payload, after the role binding.
    let last = w.streams.last().unwrap();
    assert_eq!(last.channel, MODEL_CHANNEL);
    assert_eq!(last.key, StreamKey::Address(c.clone()));
    assert_eq!(last.payload.values(), b"payload".map(u64::from));
    assert!(find(MODEL_CHANNEL, &elsewhere).is_none());
  }

  #[test]
  fn hint_tags_keep_numeric_encoding() {
    assert_eq!(hint_tag(&ReducibilityHints::Opaque), 0);
    assert_eq!(hint_tag(&ReducibilityHints::Abbrev), 0xFFFF_FFFF);
    assert_eq!(hint_tag(&ReducibilityHints::Regular(300)), 301);
    assert_eq!(hint_tag(&ReducibilityHints::Regular(u32::MAX)), 0xFFFF_FFFE);
  }

  #[test]
  fn shard_witness_streams_follow_documented_order() {
    let (env, a, b, c, r) = chain();
    let owned = [a.clone()];
    let w = witness(&env, shard(&env, &owned), ModelForm::Payloads).unwrap();
    let Claim::CheckEnv { ctx, root, assumptions: Some(asm) } = &w.claim else {
      panic!("unexpected claim {:?}", w.claim);
    };
    assert_eq!(*ctx, ClaimContext::for_env(&env).unwrap());
    let channels: Vec<u8> = w.streams.iter().map(|s| s.channel).collect();
    assert!(channels.is_sorted());
    assert_eq!(w.streams[0].key, StreamKey::ClaimDigest(w.digest.clone()));
    assert_eq!(w.streams[1].key, StreamKey::Address(root.clone()));
    assert_eq!(w.streams[2].key, StreamKey::Address(asm.clone()));
    let constants: Vec<&StreamKey> = w
      .streams
      .iter()
      .filter(|s| s.channel == CONSTANT_CHANNEL)
      .map(|s| &s.key)
      .collect();
    // The bound role `r` ships although nothing the shard owns reaches it.
    let mut sorted = vec![a.clone(), b.clone(), c.clone(), r];
    sorted.sort();
    let expected: Vec<StreamKey> =
      sorted.into_iter().map(StreamKey::Address).collect();
    assert_eq!(constants, expected.iter().collect::<Vec<_>>());
    // The dual-use address is seeded as both a constant and a blob, and
    // the scope reaches below the thin frontier ({b}) to c's hint.
    assert!(w.streams.iter().any(|s| s.channel == BLOB_CHANNEL
      && s.key == StreamKey::Address(b.clone())
      && s.payload.values() == vec![7, 8, 9]));
    assert!(w.streams.iter().any(|s| s.channel == HINT_CHANNEL
      && s.key == StreamKey::Address(c.clone())
      && s.payload.values() == vec![301]));
    let binding = env.role_binding.as_ref().unwrap();
    let last = w.streams.last().unwrap();
    assert_eq!(last.channel, ROLE_CHANNEL);
    assert_eq!(last.key, StreamKey::Address(binding.address.clone()));
    assert_eq!(
      last.payload.values(),
      binding.bytes.iter().map(|b| u64::from(*b)).collect::<Vec<_>>()
    );
    assert_eq!(
      layout(&w),
      layout(&witness(&env, shard(&env, &owned), ModelForm::Payloads).unwrap())
    );
  }

  /// Decision D20: a shard owning a constant outside Lean's logic proves the
  /// same claim as the shard without it, and ships the same witness.
  #[test]
  fn shard_witness_leaves_out_constants_outside_logic() {
    let (env, a, _, _, _) = chain();
    let unsafe_axiom = Address::hash(b"unsafe-axiom");
    env.store_const(
      unsafe_axiom.clone(),
      Constant::with_tables(
        ConstantInfo::Axio(Axiom {
          is_unsafe: true,
          lvls: 0,
          typ: Arc::new(Expr::Sort(0)),
        }),
        Vec::new(),
        Vec::new(),
        Vec::new(),
      ),
    );
    let with_outside = [a.clone(), unsafe_axiom];
    let safe_only = [a];
    let expected =
      witness(&env, shard(&env, &safe_only), ModelForm::Payloads).unwrap();
    let w =
      witness(&env, shard(&env, &with_outside), ModelForm::Payloads).unwrap();
    assert_eq!(w.claim, expected.claim);
    assert_eq!(layout(&w), layout(&expected));
    assert_eq!(
      prepare(
        &env,
        shard(&env, &with_outside),
        &expected.claim,
        ModelForm::Payloads,
      )
      .unwrap()
      .digest,
      w.digest
    );
  }

  #[test]
  fn check_witness_ships_the_user_axioms() {
    let (env, a, b, c, _) = chain();
    let w = witness(
      &env,
      WitnessRequest::Check { target: &c, assume_binding: false },
      ModelForm::Payloads,
    )
    .unwrap();
    let Claim::Check { ctx, .. } = &w.claim else { panic!() };
    let tree = ClaimContext::user_axiom_tree(&env).unwrap();
    assert_eq!(ctx.axioms, Some(tree.root()));
    assert!(w.streams.iter().any(|s| s.channel == TREE_CHANNEL
      && s.key == StreamKey::Address(tree.root())
      && s.payload.values()
        == tree.ser().iter().map(|b| u64::from(*b)).collect::<Vec<_>>()));
    // `c` reaches neither `a` nor `b`, but the kernel loads every user axiom.
    for x in [&a, &b] {
      assert!(w.streams.iter().any(|s| {
        s.channel == CONSTANT_CHANNEL && s.key == StreamKey::Address(x.clone())
      }));
    }
    let channels: Vec<u8> = w.streams.iter().map(|s| s.channel).collect();
    assert!(channels.is_sorted());
  }

  #[test]
  fn constant_payloads_share_environment_storage() {
    let (env, a, _, _, _) = chain();
    let w = witness(
      &env,
      WitnessRequest::Check { target: &a, assume_binding: false },
      ModelForm::Payloads,
    )
    .unwrap();
    let stream = w
      .streams
      .iter()
      .find(|s| {
        s.channel == CONSTANT_CHANNEL && s.key == StreamKey::Address(a.clone())
      })
      .unwrap();
    let Payload::Bytes(bytes) = &stream.payload else { panic!() };
    assert_eq!(
      bytes.as_slice().as_ptr(),
      env.consts.get(&a).unwrap().raw_bytes().as_ptr()
    );
  }

  #[test]
  fn prepare_rejects_a_different_expected_claim() {
    let (env, a, b, _, _) = chain();
    let ctx = ClaimContext::for_env(&env).unwrap();
    let check = WitnessRequest::Check { target: &a, assume_binding: false };
    let expected =
      Claim::Check { ctx: ctx.clone(), const_addr: b, assumptions: None };
    let err = prepare(&env, check, &expected, ModelForm::Payloads).unwrap_err();
    assert!(matches!(err, WitnessError::ClaimMismatch { .. }));

    let owned = [a.clone()];
    let computed = claim(&env, shard(&env, &owned)).unwrap();
    let Claim::CheckEnv { root, .. } = computed.clone() else { panic!() };
    let without_assumptions =
      Claim::CheckEnv { ctx: ctx.clone(), root, assumptions: None };
    assert!(
      prepare(
        &env,
        shard(&env, &owned),
        &without_assumptions,
        ModelForm::Payloads,
      )
      .is_err()
    );
    // An assumed binding is part of the claim.
    let inert = inert_users(&env);
    let assumed = WitnessRequest::ShardCheckEnv {
      owned: &owned,
      inert: &inert,
      assume_binding: true,
    };
    assert!(prepare(&env, assumed, &computed, ModelForm::Payloads).is_err());
    let w = prepare(&env, shard(&env, &owned), &computed, ModelForm::Payloads)
      .unwrap();
    assert_eq!(w.claim, computed);
    assert_eq!(
      prepare(&env, shard(&env, &[]), &computed, ModelForm::Payloads)
        .unwrap_err(),
      WitnessError::EmptyOwned
    );
    let mut unbound = env.clone();
    unbound.role_binding = None;
    assert_eq!(
      claim(&unbound, shard(&unbound, &owned)).unwrap_err(),
      WitnessError::Unbound
    );
  }

  #[test]
  fn binding_witness_ships_the_binding_roots() {
    let (env, a, _, _, r) = chain();
    let w =
      witness(&env, WitnessRequest::Binding, ModelForm::Payloads).unwrap();
    let binding = env.role_binding.as_ref().unwrap().address.clone();
    assert_eq!(w.claim, Claim::Binding { spec: spec_digest(), binding });
    let has = |x: &Address| {
      w.streams.iter().any(|s| {
        s.channel == CONSTANT_CHANNEL && s.key == StreamKey::Address(x.clone())
      })
    };
    assert!(has(&r) && !has(&a));
    assert!(!w.streams.iter().any(|s| s.channel == TREE_CHANNEL));
  }

  /// The kernel faults the wrapper addresses of every `Muts` block it
  /// loads, so the scope must carry them although no `refs` edge names
  /// them.
  #[test]
  fn scope_carries_synthesized_projection_wrappers() {
    let (env, _, _, _, _) = chain();
    let block = Address::hash(b"block");
    let defn = Definition {
      kind: DefKind::Definition,
      safety: DefinitionSafety::Safe,
      asserts: crate::modes::DefAsserts::default(),
      lvls: 0,
      typ: Arc::new(Expr::Sort(0)),
      value: Arc::new(Expr::Sort(0)),
    };
    env.store_const(
      block.clone(),
      Constant::new(ConstantInfo::Muts(vec![MutConst::Defn(defn)])),
    );
    let wrapper = crate::constant::defn_proj_address(0, &block);
    env.store_const(
      wrapper.clone(),
      crate::constant::defn_proj_constant(0, block.clone()),
    );
    let w = witness(
      &env,
      WitnessRequest::Check { target: &block, assume_binding: false },
      ModelForm::Payloads,
    )
    .unwrap();
    assert!(w.streams.iter().any(|s| s.channel == CONSTANT_CHANNEL
      && s.key == StreamKey::Address(wrapper.clone())));
  }

  /// For IxVM-A a block of `scope.heads` streams its recursor head in place
  /// of an empty payload and a model payload streams unchanged; for IxVM-C
  /// channel 7 carries the heads and nothing else. Only the shape of a head
  /// reads as carrying no model.
  #[test]
  fn model_streams_carry_heads_and_model_payloads() {
    use crate::model_advice::{carries_model, is_recursor_head, recursor_head};
    let modeled = Address::hash(b"modeled");
    let headed = Address::hash(b"headed");
    let bare = Address::hash(b"bare");
    let rec_block = Address::hash(b"rec-block");
    let modeled_rec = Address::hash(b"modeled-rec");
    let model = [recursor_head(&rec_block), vec![1, 0xaa]].concat();
    let mut env = Env::new();
    env.models = Arc::new(ModelAdvice {
      payloads: [
        (modeled.clone(), model.clone()),
        (headed.clone(), Vec::new()),
        (bare.clone(), Vec::new()),
      ]
      .into_iter()
      .collect(),
      ..ModelAdvice::default()
    });
    let addrs: FxHashSet<Address> =
      [modeled.clone(), headed.clone(), bare.clone()].into_iter().collect();
    let payloads = |scope: &WitnessScope| -> Vec<(Address, Vec<u8>)> {
      model_streams(&env, scope)
        .into_iter()
        .map(|s| match (s.key, s.payload) {
          (StreamKey::Address(k), Payload::Bytes(b)) => {
            (k, b.as_slice().to_vec())
          },
          _ => panic!("channel-7 stream shape"),
        })
        .collect()
    };
    let a = WitnessScope {
      addrs: addrs.clone(),
      heads: [(headed.clone(), rec_block.clone())].into_iter().collect(),
      form: ModelForm::Payloads,
    };
    let mut expected = vec![
      (modeled.clone(), model.clone()),
      (headed.clone(), recursor_head(&rec_block)),
      (bare.clone(), Vec::new()),
    ];
    expected.sort();
    assert_eq!(payloads(&a), expected);
    let c = WitnessScope {
      addrs,
      heads: [
        (headed.clone(), rec_block.clone()),
        (modeled.clone(), modeled_rec.clone()),
      ]
      .into_iter()
      .collect(),
      form: ModelForm::HeadsOnly,
    };
    let mut expected = vec![
      (modeled.clone(), recursor_head(&modeled_rec)),
      (headed.clone(), recursor_head(&rec_block)),
    ];
    expected.sort();
    assert_eq!(payloads(&c), expected);
    assert!(carries_model(&model) && !is_recursor_head(&model));
    assert!(!carries_model(&recursor_head(&rec_block)));
    assert!(!carries_model(&[]));
  }
}

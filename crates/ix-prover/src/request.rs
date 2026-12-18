//! What a job executes, and how its advice is prepared. A leaf request
//! names a Rust-owned environment, a target or the manifest blocks a shard
//! owns, and the claim the caller expects; the prover recomputes the claim,
//! builds the witness from the environment and binds it as compact advice.
//! Claim forms without a Rust builder arrive as prepared [`Advice`].
use crate::{Field, PrepFailure, Program, protocol::Kind};
use aiur::{
  field::FieldBackend,
  hints::PreparedHints,
  library::{
    advice::{Advice, AdviceBuilder},
    io::Invocation,
  },
};
use ix_common::address::Address;
use ixon::{
  Claim,
  witness::{
    self, AdviceStream, ClaimWitness, ModelForm, Payload, StreamKey,
    WitnessRequest,
  },
};
use record_pool::BudgetError;
use rustc_hash::{FxHashMap, FxHashSet};
use std::{
  borrow::Cow,
  collections::HashSet,
  path::Path,
  sync::{Arc, OnceLock},
  time::Instant,
};

pub(crate) const IXVM_ENTRY: &str = ixvm::IXVM_ENTRY;
pub(crate) const RECURSIVE_ENTRIES: [&str; 2] =
  ["MultiStark::verify_multi_stark_proof", "MultiStark::ix_aggr"];

/// Binary magic header for Channel-8 lazy-assumed allowlist caches
/// (`IX_LAZY_ASSUMED_CACHE`, dumped by `ix-prover fft-compare --dump-lazy-assumed`).
pub const LAZY_ASSUMED_CACHE_MAGIC: &[u8; 8] = b"IXLAZY1\0";

/// Claim-digest-keyed cache of Channel-8 lazy-assumed constant allowlists
/// (`BLAKE3(Ix.Claim.ser) -> HashSet<[u8; 32]>`). Zero TCB: compiled IxVM fails
/// closed if any needed assumed constant is omitted.
#[derive(Clone, Default)]
pub struct LazyAssumedCache {
  entries: FxHashMap<[u8; 32], Arc<HashSet<[u8; 32]>>>,
}

impl LazyAssumedCache {
  pub fn get(&self, claim_digest: &[u8; 32]) -> Option<Arc<HashSet<[u8; 32]>>> {
    self.entries.get(claim_digest).map(Arc::clone)
  }

  pub fn len(&self) -> usize {
    self.entries.len()
  }

  pub fn is_empty(&self) -> bool {
    self.entries.is_empty()
  }

  pub fn encode(entries: &[([u8; 32], Vec<[u8; 32]>)]) -> Vec<u8> {
    let total_addrs: usize = entries.iter().map(|(_, a)| a.len()).sum();
    let mut out =
      Vec::with_capacity(16 + entries.len() * 40 + total_addrs * 32);
    out.extend_from_slice(LAZY_ASSUMED_CACHE_MAGIC);
    out.extend_from_slice(&(entries.len() as u64).to_le_bytes());
    for (digest, addrs) in entries {
      out.extend_from_slice(digest);
      out.extend_from_slice(&(addrs.len() as u64).to_le_bytes());
      for addr in addrs {
        out.extend_from_slice(addr);
      }
    }
    out
  }

  pub fn decode(bytes: &[u8]) -> Result<Self, String> {
    let mut rest = bytes
      .strip_prefix(LAZY_ASSUMED_CACHE_MAGIC)
      .ok_or("invalid lazy-assumed cache magic (expected IXLAZY1\\0)")?;
    let read_u64 = |buf: &mut &[u8]| -> Result<u64, String> {
      let (head, tail) =
        buf.split_first_chunk::<8>().ok_or("truncated lazy-assumed cache")?;
      *buf = tail;
      Ok(u64::from_le_bytes(*head))
    };
    let read_hash = |buf: &mut &[u8]| -> Result<[u8; 32], String> {
      let (head, tail) =
        buf.split_first_chunk::<32>().ok_or("truncated lazy-assumed cache")?;
      *buf = tail;
      Ok(*head)
    };
    let count = usize::try_from(read_u64(&mut rest)?)
      .map_err(|e| format!("lazy-assumed cache entry count overflow: {e}"))?;
    let mut entries = FxHashMap::default();
    entries.reserve(count);
    for _ in 0..count {
      let digest = read_hash(&mut rest)?;
      let n = usize::try_from(read_u64(&mut rest)?)
        .map_err(|e| format!("lazy-assumed cache addr count overflow: {e}"))?;
      let byte_len = n
        .checked_mul(32)
        .filter(|&len| len <= rest.len())
        .ok_or("truncated lazy-assumed cache address list")?;
      let (addr_bytes, tail) = rest.split_at(byte_len);
      rest = tail;
      let (chunks, rem) = addr_bytes.as_chunks::<32>();
      debug_assert!(rem.is_empty());
      let set: HashSet<[u8; 32]> = chunks.iter().copied().collect();
      entries.insert(digest, Arc::new(set));
    }
    if !rest.is_empty() {
      return Err(format!(
        "trailing {} bytes in lazy-assumed cache",
        rest.len()
      ));
    }
    Ok(Self { entries })
  }

  pub fn load(path: &Path) -> Result<Self, String> {
    let bytes = std::fs::read(path)
      .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    Self::decode(&bytes).map_err(|e| {
      format!("invalid lazy-assumed cache {}: {e}", path.display())
    })
  }
}

/// An immutable environment shared by every job that names it, with its
/// ownership index and inert-axiom users built on first use.
pub struct Environment {
  env: ixon::Env,
  /// Each check-schedule block (a projection's `block`, otherwise the
  /// constant itself) with the constants it owns, sorted.
  owners: OnceLock<Result<FxHashMap<Address, Vec<Address>>, String>>,
  /// [`ixon::shard_claim::inert_users`] of `env`, which walks every constant.
  inert: OnceLock<FxHashSet<Address>>,
}

impl Environment {
  /// Map an `.ixe` file; constant bytes stay in the mapping.
  pub fn open(path: &Path) -> Result<Self, String> {
    Ok(Self::new(ixon::Env::get_anon_mmap(path)?))
  }

  /// Decode a serialized environment.
  pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
    let mut cursor = bytes;
    let env = ixon::Env::get(&mut cursor)?;
    if !cursor.is_empty() {
      return Err("trailing environment bytes".into());
    }
    Ok(Self::new(env))
  }

  pub fn new(env: ixon::Env) -> Self {
    Self { env, owners: OnceLock::new(), inert: OnceLock::new() }
  }

  /// Attach prover-side model advice (`IXVMMDL\0`,
  /// [`ixon::model_advice::ModelAdvice`]) for mutual/nested inductive blocks.
  pub fn with_models(
    mut self,
    models: Arc<ixon::model_advice::ModelAdvice>,
  ) -> Self {
    self.env.models = models;
    self
  }

  pub fn env(&self) -> &ixon::Env {
    &self.env
  }

  /// The constants of the environment that use an inert axiom.
  pub fn inert(&self) -> &FxHashSet<Address> {
    self.inert.get_or_init(|| ixon::shard_claim::inert_users(&self.env))
  }

  fn owners(&self) -> Result<&FxHashMap<Address, Vec<Address>>, String> {
    self
      .owners
      .get_or_init(|| {
        let mut owners: FxHashMap<Address, Vec<Address>> = FxHashMap::default();
        for entry in self.env.consts.iter() {
          let block =
            ixon::shard_claim::check_block(entry.key(), entry.value())?;
          owners.entry(block).or_default().push(entry.key().clone());
        }
        for owned in owners.values_mut() {
          owned.sort_unstable();
        }
        Ok(owners)
      })
      .as_ref()
      .map_err(Clone::clone)
  }

  /// The constants owned by `blocks`, sorted, as `Ix.Shard.ownedConstsPer`
  /// assigns them.
  pub fn owned(&self, blocks: &[Address]) -> Result<Vec<Address>, String> {
    let owners = self.owners()?;
    let mut owned: Vec<Address> = blocks
      .iter()
      .filter_map(|block| owners.get(block))
      .flatten()
      .cloned()
      .collect();
    owned.sort_unstable();
    owned.dedup();
    Ok(owned)
  }
}

/// A claim whose witness the prover builds from an environment.
#[derive(Clone)]
pub enum Leaf {
  /// `Check { ctx, target, assumptions: None }`.
  Check(Address),
  /// A shard `CheckEnv` over the constants these manifest blocks own.
  Shard(Vec<Address>),
}

#[derive(Clone)]
pub enum Request {
  /// An `Invocation` in Ixon (`aiur::artifact`): test fixtures and
  /// diagnostics.
  Invocation(Arc<[u8]>),
  /// A claim prepared by the prover; `expected` must equal the claim
  /// recomputed from the environment.
  Leaf { env: Arc<Environment>, leaf: Leaf, expected: Claim },
  /// An existing witness, already validated into compact advice.
  Advice { entry: String, args: Vec<u64>, advice: Advice<Field> },
  /// Executed: nothing is retained for proving.
  Released,
}

impl Request {
  /// `Check { ctx, target, assumptions: None }`, with the expected claim as
  /// `Ix.Claim.ser` bytes.
  pub fn check(
    env: Arc<Environment>,
    target: &[u8],
    expected: &[u8],
  ) -> Result<Self, String> {
    let target = Address::from_slice(target)
      .ok()
      .ok_or_else(|| "a target address has 32 bytes".to_owned())?;
    Ok(Self::Leaf {
      env,
      leaf: Leaf::Check(target),
      expected: parse_claim(expected)?,
    })
  }

  /// A shard `CheckEnv` over the constants owned by `blocks`, concatenated
  /// 32-byte addresses.
  pub fn shard(
    env: Arc<Environment>,
    blocks: &[u8],
    expected: &[u8],
  ) -> Result<Self, String> {
    let blocks = parse_addresses(blocks)?;
    if blocks.is_empty() {
      return Err("a shard request names at least one block".into());
    }
    Ok(Self::Leaf {
      env,
      leaf: Leaf::Shard(blocks),
      expected: parse_claim(expected)?,
    })
  }

  /// An existing witness as flat buffers; see [`buffer_advice`].
  pub fn buffers(
    entry: String,
    args: Vec<u64>,
    meta: &[u8],
    bytes: &[u8],
    words: &[u8],
  ) -> Result<Self, String> {
    let advice = buffer_advice(Field::default(), meta, bytes, words)?;
    Ok(Self::Advice { entry, args, advice })
  }
}

/// Decode `Ix.Claim.ser` bytes, rejecting trailing bytes.
pub fn parse_claim(bytes: &[u8]) -> Result<Claim, String> {
  let mut cursor = bytes;
  let claim = Claim::get(&mut cursor)?;
  if !cursor.is_empty() {
    return Err("trailing claim bytes".into());
  }
  Ok(claim)
}

/// Decode concatenated 32-byte addresses.
pub fn parse_addresses(bytes: &[u8]) -> Result<Vec<Address>, String> {
  let (chunks, rest) = bytes.as_chunks::<32>();
  if !rest.is_empty() {
    return Err("address list length is not a multiple of 32".into());
  }
  Ok(chunks.iter().map(|c| Address::from_slice(c).expect("32 bytes")).collect())
}

fn read_u64s(bytes: &[u8], what: &str) -> Result<Vec<u64>, String> {
  let (words, rest) = bytes.as_chunks::<8>();
  if !rest.is_empty() {
    return Err(format!("{what} length is not a multiple of 8"));
  }
  Ok(words.iter().map(|w| u64::from_le_bytes(*w)).collect())
}

/// Advice from flat buffers, streams in order. `meta` holds little-endian
/// words: per stream its channel, payload kind (0 bytes, 1 numeric words),
/// key length, the key words and the payload length. Byte payloads are
/// consecutive in `bytes`; numeric payloads are consecutive little-endian
/// words in `words`. Every buffer must be consumed exactly; channels, key
/// uniqueness and canonical words are validated as the advice is built.
pub fn buffer_advice(
  field: Field,
  meta: &[u8],
  bytes: &[u8],
  words: &[u8],
) -> Result<Advice<Field>, String> {
  let meta = read_u64s(meta, "stream metadata")?;
  let words = read_u64s(words, "numeric payload")?;
  let mut builder = AdviceBuilder::new(field)?;
  let mut meta = meta.iter().copied();
  let (mut byte_at, mut word_at) = (0usize, 0usize);
  let truncated = || "truncated stream metadata".to_owned();
  while let Some(channel) = meta.next() {
    let kind = meta.next().ok_or_else(truncated)?;
    let key_len = usize::try_from(meta.next().ok_or_else(truncated)?)
      .map_err(|e| e.to_string())?;
    let key: Vec<u64> = meta.by_ref().take(key_len).collect();
    if key.len() != key_len {
      return Err(truncated());
    }
    let len = usize::try_from(meta.next().ok_or_else(truncated)?)
      .map_err(|e| e.to_string())?;
    match kind {
      0 => {
        let end = byte_at
          .checked_add(len)
          .filter(|&end| end <= bytes.len())
          .ok_or("byte payload exceeds its buffer")?;
        builder.push_bytes(channel, &key, &bytes[byte_at..end])?;
        byte_at = end;
      },
      1 => {
        let end = word_at
          .checked_add(len)
          .filter(|&end| end <= words.len())
          .ok_or("numeric payload exceeds its buffer")?;
        builder.push_words(channel, &key, &words[word_at..end])?;
        word_at = end;
      },
      _ => return Err(format!("unknown stream payload kind {kind}")),
    }
  }
  if byte_at != bytes.len() || word_at != words.len() {
    return Err("unused payload bytes".into());
  }
  Ok(builder.finish())
}

/// An upper estimate of the advice built from `streams`, charged before it
/// is allocated.
fn advice_size(streams: &[AdviceStream]) -> usize {
  streams.iter().map(stream_size).sum()
}

fn stream_size(stream: &AdviceStream) -> usize {
  let key = match &stream.key {
    StreamKey::ClaimDigest(_) => 8,
    StreamKey::Address(_) => 32,
  };
  stream.payload.len()
    + key * 8
    + size_of::<aiur::library::advice::StreamInfo>()
}

fn push_stream(
  builder: &mut AdviceBuilder<Field>,
  stream: &AdviceStream,
) -> Result<(), String> {
  let key = stream.key.words();
  let channel = u64::from(stream.channel);
  match &stream.payload {
    Payload::Bytes(bytes) => {
      builder.push_bytes(channel, &key, bytes.as_slice())
    },
    Payload::Tag(tag) => builder.push_words(channel, &key, &[*tag]),
  }
}

/// Compact advice for a witness, in its stream order.
pub fn witness_advice(
  field: Field,
  witness: &ClaimWitness,
) -> Result<Advice<Field>, String> {
  streams_advice(field, &witness.streams)
}

fn streams_advice(
  field: Field,
  streams: &[AdviceStream],
) -> Result<Advice<Field>, String> {
  let mut builder = AdviceBuilder::new(field)?;
  for stream in streams {
    push_stream(&mut builder, stream)?;
  }
  Ok(builder.finish())
}

/// Charges against a job's record reservation, or nothing for stateless
/// checks.
pub(crate) trait Charge {
  fn reserve(&self, bytes: usize) -> Result<(), BudgetError>;
  fn release(&self, bytes: usize);
}
impl Charge for record_pool::RecordReservation {
  fn reserve(&self, bytes: usize) -> Result<(), BudgetError> {
    record_pool::RecordReservation::reserve(self, bytes)
  }
  fn release(&self, bytes: usize) {
    record_pool::RecordReservation::release(self, bytes);
  }
}
pub(crate) struct Uncharged;
impl Charge for Uncharged {
  fn reserve(&self, _: usize) -> Result<(), BudgetError> {
    Ok(())
  }
  fn release(&self, _: usize) {}
}

/// Hold `actual` instead of a reservation of `charged` bytes.
fn settle(
  charge: &impl Charge,
  charged: usize,
  actual: usize,
) -> Result<(), BudgetError> {
  if actual > charged {
    charge.reserve(actual - charged)
  } else {
    charge.release(charged - actual);
    Ok(())
  }
}

/// A request ready to execute: entry, arguments and bound hints. The hints
/// own the advice payload; its metadata is released once they are bound.
pub(crate) struct Bound<'a> {
  pub entry: String,
  pub args: Vec<<Field as FieldBackend>::Element>,
  pub hints: PreparedHints<'a, Field>,
  /// Bytes charged for the advice and the hint maps. Release them once the
  /// hints and the request that owns the advice are dropped.
  pub charged: usize,
  pub report: serde_json::Map<String, serde_json::Value>,
}

/// Prepare `request` for `kind`, charging advice before it is allocated
/// and holding the payload's retained bytes afterwards.
pub(crate) fn bind<'a>(
  program: &'a Program,
  advice_program: Option<&aiur::library::ixcc::PreparedAdviceProgram<Field>>,
  kind: Kind,
  request: &Request,
  charge: &impl Charge,
) -> Result<Bound<'a>, PrepFailure> {
  use serde_json::json;
  let other = PrepFailure::Other;
  let field = program.field();
  let mut report = serde_json::Map::new();
  let (entry, args, advice) = match request {
    Request::Invocation(input) => {
      // Parsing holds the decoded payloads alongside the text.
      let bytes = input.len() as u64;
      let parsing =
        usize::try_from(bytes.saturating_mul(8)).unwrap_or(usize::MAX);
      charge.reserve(parsing)?;
      let invocation = Invocation::decode(input).map_err(other)?;
      let advice =
        Advice::from_streams(field, &invocation.streams).map_err(other)?;
      settle(charge, parsing, advice.retained_bytes().total())?;
      report.insert("input_bytes".into(), json!(bytes));
      (invocation.entry, invocation.args, Cow::Owned(advice))
    },
    Request::Leaf { env, leaf, expected } => {
      if kind != Kind::Ixvm {
        return Err(other("leaf requests need the IxVM artifact".into()));
      }
      let owned;
      let assume_binding =
        expected.context().is_some_and(|c| c.binding_assumed);
      let request = match leaf {
        Leaf::Check(target) => WitnessRequest::Check { target, assume_binding },
        Leaf::Shard(blocks) => {
          owned = env.owned(blocks).map_err(other)?;
          report.insert("owned_constants".into(), json!(owned.len()));
          WitnessRequest::ShardCheckEnv {
            owned: &owned,
            inert: env.inert(),
            assume_binding,
          }
        },
      };
      let entry = ixvm::resolve_entry(program).map_err(other)?;
      let LeafAdvice { args, advice, .. } = leaf_advice(
        env.env(),
        request,
        expected,
        model_form(program),
        field,
        charge,
        &mut report,
      )?;
      (entry.to_owned(), args, Cow::Owned(advice))
    },
    Request::Advice { entry, args, advice } => {
      charge.reserve(advice.retained_bytes().total())?;
      (entry.clone(), args.clone(), Cow::Borrowed(advice))
    },
    Request::Released => {
      return Err(other("job input was already released".into()));
    },
  };
  bind_advice(
    program,
    advice_program,
    None,
    kind,
    entry,
    &args,
    &advice,
    charge,
    report,
  )
}

/// Compact advice prepared for a leaf claim together with the `verify_claim`
/// public arguments and the count of base constants (`CONSTANT_CHANNEL`) in
/// the claim's advice scope.
pub(crate) struct LeafAdvice {
  pub args: Vec<u64>,
  pub advice: Advice<Field>,
  pub scope_constants: usize,
}

/// The form of an IxVM witness for `program` ([`ModelForm`]): model payloads
/// for the hand-written IxVM-A backend, recursor heads only for compiled
/// IxVM-C. Every IxVM leaf witness the prover binds takes its form from here,
/// so the two programs' channel 7 cannot drift apart.
pub(crate) fn model_form<B: FieldBackend>(
  program: &aiur::bytecode::CheckedProgram<B>,
) -> ModelForm {
  if crate::aggregate::is_ixvm_a_program(program) {
    ModelForm::Payloads
  } else {
    ModelForm::HeadsOnly
  }
}

/// The witness of `request`, whose claim must be `expected`, in `form`
/// ([`model_form`]), as compact advice charged to `charge`, with the
/// `verify_claim` arguments.
pub(crate) fn leaf_advice(
  env: &ixon::Env,
  request: WitnessRequest<'_>,
  expected: &Claim,
  form: ModelForm,
  field: Field,
  charge: &impl Charge,
  report: &mut serde_json::Map<String, serde_json::Value>,
) -> Result<LeafAdvice, PrepFailure> {
  use serde_json::json;
  let other = PrepFailure::Other;
  let start = Instant::now();
  let witness = witness::prepare(env, request, expected, form)
    .map_err(|e| other(e.to_string()))?;
  let scope_constants = witness
    .streams
    .iter()
    .filter(|stream| stream.channel == witness::CONSTANT_CHANNEL)
    .count();
  report.insert("witness_seconds".into(), json!(start.elapsed().as_secs_f64()));
  report.insert("claim_digest".into(), json!(witness.digest.hex()));
  report.insert("scope_constants".into(), json!(scope_constants));
  let estimate = advice_size(&witness.streams);
  charge.reserve(estimate)?;
  let advice = witness_advice(field, &witness).map_err(other)?;
  settle(charge, estimate, advice.retained_bytes().total())?;
  Ok(LeafAdvice {
    args: witness.digest_words().to_vec(),
    advice,
    scope_constants,
  })
}

/// Binds advice whose payload is already charged: checks the entrypoint,
/// then charges the hint maps and builds the hints.
pub(crate) fn bind_advice<'a>(
  program: &'a Program,
  advice_program: Option<&aiur::library::ixcc::PreparedAdviceProgram<Field>>,
  needed_assumed: Option<Arc<HashSet<[u8; 32]>>>,
  kind: Kind,
  entry: String,
  args: &[u64],
  advice: &Advice<Field>,
  charge: &impl Charge,
  report: serde_json::Map<String, serde_json::Value>,
) -> Result<Bound<'a>, PrepFailure> {
  bind_advice_with_blobs(
    program,
    advice_program,
    needed_assumed,
    None,
    kind,
    entry,
    args,
    advice,
    charge,
    report,
  )
}

/// Like [`bind_advice`], also forwarding an optional `ixvm.params.*` channel-4
/// blob allowlist (`needed_blobs`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn bind_advice_with_blobs<'a>(
  program: &'a Program,
  advice_program: Option<&aiur::library::ixcc::PreparedAdviceProgram<Field>>,
  needed_assumed: Option<Arc<HashSet<[u8; 32]>>>,
  needed_blobs: Option<&HashSet<[u8; 32]>>,
  kind: Kind,
  entry: String,
  args: &[u64],
  advice: &Advice<Field>,
  charge: &impl Charge,
  mut report: serde_json::Map<String, serde_json::Value>,
) -> Result<Bound<'a>, PrepFailure> {
  use serde_json::json;
  let other = PrepFailure::Other;
  let field = program.field();
  let entry = match kind {
    Kind::Ixvm => {
      if !ixvm::is_ixvm_entry(&entry) || args.len() != 8 {
        return Err(other("wrong application entrypoint".into()));
      }
      let resolved =
        ixvm::resolve_invocation_entry(program, &entry).map_err(other)?;
      resolved.to_owned()
    },
    Kind::Recursion => {
      if !RECURSIVE_ENTRIES.contains(&entry.as_str()) || args.len() != 16 {
        return Err(other("wrong application entrypoint".into()));
      }
      entry
    },
  };
  let args = field.decode(args).map_err(other)?;
  let retained = advice.retained_bytes();
  // The hint providers copy every stream's key and metadata value into their
  // own maps, estimated at the size of the stream metadata. Charged before
  // binding, it stays charged with the payload until the hints are dropped.
  charge.reserve(retained.metadata)?;
  let binding = Instant::now();
  let hints = match kind {
    Kind::Ixvm => ixvm::prepare_advice_with_shared_and_params(
      program,
      advice,
      advice_program,
      needed_assumed,
      needed_blobs,
      None,
    ),
    Kind::Recursion => stark_verifier::prepare_advice(program, advice),
  }
  .map_err(other)?;
  report.insert(
    "hint_preparation_seconds".into(),
    json!(binding.elapsed().as_secs_f64()),
  );
  report.insert("advice_payload_bytes".into(), json!(retained.payload));
  report.insert("advice_metadata_bytes".into(), json!(retained.metadata));
  let charged = retained.total() + retained.metadata;
  report.insert("advice_reserved_bytes".into(), json!(charged));
  Ok(Bound { entry, args, hints, charged, report })
}

#[cfg(test)]
mod tests {
  use super::*;
  use aiur::field::NativeField;

  fn encode(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
  }

  #[test]
  fn buffer_validation() {
    let field = NativeField::default();
    let meta = encode(&[2, 0, 1, 7, 3, 3, 1, 1, 7, 1]);
    let advice =
      buffer_advice(field, &meta, &[1, 2, 3], &encode(&[300])).unwrap();
    assert_eq!(advice.streams().len(), 2);
    assert!(advice.is_byte_channel(2) && !advice.is_byte_channel(3));
    // Lengths must be consumed exactly.
    assert!(
      buffer_advice(field, &meta, &[1, 2, 3, 4], &encode(&[300])).is_err()
    );
    assert!(buffer_advice(field, &meta, &[1, 2], &encode(&[300])).is_err());
    assert!(
      buffer_advice(
        field,
        &meta[..meta.len() - 8],
        &[1, 2, 3],
        &encode(&[300])
      )
      .is_err()
    );
    assert!(buffer_advice(field, &meta[..5], &[], &[]).is_err());
    // Duplicate keys, out-of-range channels, unknown kinds, noncanonical words.
    let duplicate = encode(&[2, 0, 1, 7, 1, 2, 0, 1, 7, 1]);
    assert!(buffer_advice(field, &duplicate, &[1, 2], &[]).is_err());
    assert!(buffer_advice(field, &encode(&[256, 0, 0, 0]), &[], &[]).is_err());
    assert!(buffer_advice(field, &encode(&[1, 2, 0, 0]), &[], &[]).is_err());
    assert!(
      buffer_advice(field, &encode(&[1, 1, 0, 1]), &[], &encode(&[u64::MAX]))
        .is_err()
    );
    assert!(parse_addresses(&[0; 33]).is_err());
    assert_eq!(parse_addresses(&[0; 64]).unwrap().len(), 2);
    assert!(parse_claim(&[]).is_err());
  }

  #[test]
  fn lazy_assumed_cache_roundtrips_and_rejects_malformed() {
    let claim_a = [1u8; 32];
    let claim_b = [2u8; 32];
    let addr_1 = [10u8; 32];
    let addr_2 = [20u8; 32];
    let bytes = LazyAssumedCache::encode(&[
      (claim_a, vec![addr_1, addr_2]),
      (claim_b, vec![]),
    ]);
    let cache = LazyAssumedCache::decode(&bytes).unwrap();
    assert_eq!(cache.len(), 2);
    let set_a = cache.get(&claim_a).unwrap();
    assert_eq!(set_a.len(), 2);
    assert!(set_a.contains(&addr_1) && set_a.contains(&addr_2));
    assert!(cache.get(&claim_b).unwrap().is_empty());
    assert!(cache.get(&[99u8; 32]).is_none());

    assert!(LazyAssumedCache::decode(b"BADMAGIC").is_err());
    assert!(LazyAssumedCache::decode(&bytes[..bytes.len() - 1]).is_err());
    let mut extra = bytes;
    extra.push(0);
    assert!(LazyAssumedCache::decode(&extra).is_err());
  }

  #[test]
  fn binding_108_role_witness_serves_ixvm_params_and_dual_entries() {
    use aiur::{
      bytecode::{
        Entry, Function, Instruction, Program as RawProgram, Type, VERSION,
      },
      value::IoType,
    };
    use ixon::{
      Env,
      constant::{Axiom, Constant, ConstantInfo},
      env::RoleBinding,
      expr::Expr,
      role_table::{Role, RoleTable},
    };

    let field = Field::default();
    let mut env = Env::new();
    let mut bound_roles = Vec::with_capacity(Role::ALL.len());
    for role in Role::ALL {
      let label = format!("role-{:03}-{}", role.index(), role.lean_name());
      let addr = Address::hash(label.as_bytes());
      let constant = Constant::with_tables(
        ConstantInfo::Axio(Axiom {
          is_unsafe: false,
          lvls: u64::from(role.index()),
          typ: Arc::new(Expr::Sort(0)),
        }),
        Vec::new(),
        Vec::new(),
        Vec::new(),
      );
      env.store_const(addr.clone(), constant);
      bound_roles.push((role, addr));
    }
    assert_eq!(bound_roles.len(), 108);
    let role_bytes =
      RoleTable { version: 2, bound: bound_roles, evidence: vec![] }
        .to_bytes()
        .unwrap();
    assert_eq!(&role_bytes[..4], &[0xe8, 0x03, 2, 108]);
    let binding_addr = Address::hash(&role_bytes);
    env.role_binding = Some(RoleBinding {
      address: binding_addr.clone(),
      bytes: role_bytes.clone().into(),
    });

    let claim_witness =
      witness::witness(&env, WitnessRequest::Binding, ModelForm::Payloads)
        .unwrap();
    assert!(matches!(claim_witness.claim, Claim::Binding { .. }));
    let advice = witness_advice(field, &claim_witness).unwrap();
    let args = claim_witness.digest_words().to_vec();

    let Payload::Bytes(claim_bytes) = &claim_witness.streams[0].payload else {
      panic!("expected byte payload on channel 0");
    };
    let claim_len = u64::try_from(claim_bytes.as_slice().len()).unwrap();
    let claim_b0 = u64::from(claim_bytes.as_slice()[0]);

    let ch2: Vec<_> = claim_witness
      .streams
      .iter()
      .filter(|s| s.channel == witness::CONSTANT_CHANNEL)
      .collect();
    assert_eq!(ch2.len(), 108);
    let StreamKey::Address(const0_addr) = &ch2[0].key else {
      panic!("expected address key on channel 2[0]");
    };
    let StreamKey::Address(const107_addr) = &ch2[107].key else {
      panic!("expected address key on channel 2[107]");
    };
    let Payload::Bytes(const107_bytes) = &ch2[107].payload else {
      panic!("expected byte payload on channel 2[107]");
    };
    let const107_off: usize = ch2[..107].iter().map(|s| s.payload.len()).sum();
    assert!(const107_off > 107);
    let const107_off_u64 = u64::try_from(const107_off).unwrap();
    let const107_len_u64 =
      u64::try_from(const107_bytes.as_slice().len()).unwrap();
    let const107_b0 = u64::from(const107_bytes.as_slice()[0]);
    let role_len_u64 = u64::try_from(role_bytes.len()).unwrap();

    struct ProgBuilder {
      code: Vec<Instruction>,
      next: usize,
    }
    impl ProgBuilder {
      fn lit(&mut self, value: u64) -> usize {
        let dest = self.next;
        self.next += 1;
        self.code.push(Instruction::Literal { dest, value });
        dest
      }

      fn hint(
        &mut self,
        channel: &str,
        key_type: Type,
        r#type: Type,
        key: Vec<usize>,
        width: usize,
      ) -> Vec<usize> {
        let dest: Vec<usize> = (self.next..self.next + width).collect();
        self.next += width;
        self.code.push(Instruction::Hint {
          channel: channel.into(),
          r#type,
          key_type,
          key,
          dest: dest.clone(),
        });
        dest
      }

      fn hint1(
        &mut self,
        channel: &str,
        key_type: Type,
        key: Vec<usize>,
      ) -> usize {
        self.hint(channel, key_type, Type::Field, key, 1)[0]
      }

      fn assert_lit(&mut self, reg: usize, expected: u64, msg: &str) {
        let rhs = self.lit(expected);
        self.code.push(Instruction::AssertEq {
          left: vec![reg],
          right: vec![rhs],
          message: Some(msg.into()),
          runtime_check: true,
        });
      }
    }

    let build_program = |entry_name: &str| -> Program {
      let pair = Type::Tuple { items: vec![Type::Field; 2] };
      let words8 = Type::Tuple { items: vec![Type::Field; 8] };
      let mut b = ProgBuilder { code: Vec::new(), next: 8 };

      let zero = b.lit(0);
      let cl = b.hint1(ixvm::PARAMS_CLAIM_LEN_CHANNEL, Type::Field, vec![zero]);
      b.assert_lit(cl, claim_len, "binding claim_len mismatch");
      let cb0 = b.hint1("ixvm.io.read", pair.clone(), vec![zero, zero]);
      b.assert_lit(cb0, claim_b0, "binding claim byte 0 mismatch");

      let counts = [(1u64, 0u64), (2, 108), (3, 0), (4, 0), (6, 1), (7, 0)];
      for (ch, expected) in counts {
        let ch_r = b.lit(ch);
        let cnt = b.hint1(ixvm::PARAMS_COUNT_CHANNEL, Type::Field, vec![ch_r]);
        b.assert_lit(cnt, expected, "binding channel count mismatch");
      }

      let ch2_r = b.lit(2);
      let idx0 = b.lit(0);
      let idx107 = b.lit(107);
      let k0 = b.hint(
        ixvm::PARAMS_KEY_CHANNEL,
        pair.clone(),
        words8.clone(),
        vec![ch2_r, idx0],
        8,
      );
      for (reg, expected) in
        k0.into_iter().zip(witness::packed_digest_words(const0_addr))
      {
        b.assert_lit(reg, expected, "const[0] key mismatch");
      }
      let k107 = b.hint(
        ixvm::PARAMS_KEY_CHANNEL,
        pair.clone(),
        words8.clone(),
        vec![ch2_r, idx107],
        8,
      );
      for (reg, expected) in
        k107.into_iter().zip(witness::packed_digest_words(const107_addr))
      {
        b.assert_lit(reg, expected, "const[107] key mismatch");
      }
      let s107 = b.hint(
        ixvm::PARAMS_SPAN_CHANNEL,
        pair.clone(),
        pair.clone(),
        vec![ch2_r, idx107],
        2,
      );
      b.assert_lit(s107[0], const107_off_u64, "const[107] off");
      b.assert_lit(s107[1], const107_len_u64, "const[107] len");
      let b107 = b.hint1("ixvm.io.read", pair.clone(), vec![ch2_r, s107[0]]);
      b.assert_lit(b107, const107_b0, "const[107] byte 0");

      let ch6_r = b.lit(6);
      let kr = b.hint(
        ixvm::PARAMS_KEY_CHANNEL,
        pair.clone(),
        words8,
        vec![ch6_r, idx0],
        8,
      );
      for (reg, expected) in
        kr.into_iter().zip(witness::packed_digest_words(&binding_addr))
      {
        b.assert_lit(reg, expected, "role key mismatch");
      }
      let sr = b.hint(
        ixvm::PARAMS_SPAN_CHANNEL,
        pair.clone(),
        pair.clone(),
        vec![ch6_r, idx0],
        2,
      );
      b.assert_lit(sr[0], 0, "role offset mismatch");
      b.assert_lit(sr[1], role_len_u64, "role len mismatch");
      for (off, expected) in [0xe8u64, 0x03, 2, 108].into_iter().enumerate() {
        let off_r = b.lit(u64::try_from(off).unwrap());
        let rb = b.hint1("ixvm.io.read", pair.clone(), vec![ch6_r, off_r]);
        b.assert_lit(rb, expected, "role header byte mismatch");
      }

      b.code.push(Instruction::Ret { value: vec![] });
      RawProgram {
        version: VERSION,
        modulus: field.modulus(),
        functions: vec![Function {
          name: entry_name.into(),
          params: vec![Type::Field; 8],
          result: Type::Tuple { items: vec![] },
          registers: b.next,
          code: b.code,
        }],
        enums: vec![],
        tables: vec![],
        maps: vec![],
        entries: vec![Entry {
          name: entry_name.into(),
          function: 0,
          inputs: vec![IoType::Field; 8],
          output: Some(IoType::Tuple { items: vec![] }),
        }],
      }
      .check_with(field)
      .unwrap()
    };

    for (artifact_entry, requested_entry) in [
      (ixvm::IXVM_ENTRY, IXVM_ENTRY),
      (ixvm::PARAMS_ENTRY, IXVM_ENTRY),
      (ixvm::PARAMS_ENTRY, ixvm::PARAMS_ENTRY),
    ] {
      let prog = build_program(artifact_entry);
      let bound = bind_advice(
        &prog,
        None,
        None,
        Kind::Ixvm,
        requested_entry.to_owned(),
        &args,
        &advice,
        &Uncharged,
        serde_json::Map::new(),
      )
      .unwrap_or_else(|err| match err {
        PrepFailure::Resource(e) => {
          panic!("bind_advice budget failed for {artifact_entry}: {e}")
        },
        PrepFailure::Other(e) => {
          panic!("bind_advice failed for {artifact_entry}: {e}")
        },
      });
      assert_eq!(bound.entry, artifact_entry);
      let record = bound.hints.execute(&bound.entry, bound.args).unwrap();
      assert!(record.output.is_empty());
    }

    let prog = build_program(ixvm::IXVM_ENTRY);
    assert!(
      bind_advice(
        &prog,
        None,
        None,
        Kind::Ixvm,
        "Other::entry".to_owned(),
        &args,
        &advice,
        &Uncharged,
        serde_json::Map::new(),
      )
      .is_err()
    );
    assert!(
      bind_advice(
        &prog,
        None,
        None,
        Kind::Ixvm,
        IXVM_ENTRY.to_owned(),
        &args[..7],
        &advice,
        &Uncharged,
        serde_json::Map::new(),
      )
      .is_err()
    );
  }
}

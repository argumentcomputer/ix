//! IxVM-specific host advice. The Aiur runtime knows no scalar operations or
//! field-specific hint algorithms; these are supplied by the embedding program.
use aiur::{
  FxHashMap,
  artifact::{
    self, Digest, EXECUTION_MAGIC, ExecutionPackage, PACKAGE_MAGIC, Package,
  },
  bytecode::{CheckedProgram, Program},
  field::FieldBackend,
  hints::{HintChannels, HintEntry, PreparedHints},
  library::{
    advice::{Advice, ReadChannelObserver},
    io::{StreamAdvice, Streams},
    ixcc::{PreparedAdviceProgram, divmod_u64},
  },
  maps::MapOverrides,
};
use std::{
  collections::HashSet,
  path::Path,
  sync::{
    Arc, Mutex,
    atomic::{AtomicUsize, Ordering},
  },
};

#[cfg(feature = "stark")]
pub mod fft;
pub mod fixture;
mod io;
mod params;
pub use params::{
  PARAMS_CLAIM_LEN_CHANNEL, PARAMS_COUNT_CHANNEL, PARAMS_KEY_CHANNEL,
  PARAMS_SPAN_CHANNEL, PARAMS_TAGKEY_CHANNEL,
};
pub mod pin;

/// Channel 0 claim byte-length hint (`Field -> Field`, key `0`).
pub const PARAMS_CLAIM_LEN_CHANNEL: &str = "ixvm.params.claim_len";
/// Per-channel stream count hint (`Field -> Field`, key `ch ∈ {1,2,3,4,6,7}`).
pub const PARAMS_COUNT_CHANNEL: &str = "ixvm.params.count";
/// Indexed 32-byte address key packed as 8 LE `u32` words
/// (`(Field, Field) -> (Field; 8)`).
pub const PARAMS_KEY_CHANNEL: &str = "ixvm.params.key";
/// Indexed byte-stream arena span `(offset, len)` for `ch ∈ {1,2,4,6,7}`
/// (`(Field, Field) -> (Field, Field)`).
pub const PARAMS_SPAN_CHANNEL: &str = "ixvm.params.span";
/// Indexed 32-byte tag address key for `ch = 3`
/// (`(Field, Field) -> [Field; 32]`).
pub const PARAMS_TAGKEY_CHANNEL: &str = "ixvm.params.tagkey";

/// Canonical public entrypoint of the compiled IxVM verifier.
pub const IXVM_ENTRY: &str = "IxVM::verify_claim";

/// Unaliased `paramsEntryFn` entrypoint emitted inside `Prog` prior to
/// `CompressionIntrinsics.aliasEntry`.
pub const PARAMS_ENTRY: &str = "Prog::verify_claim";

/// Recognized IxVM claim-verification entrypoints (canonical first).
pub const ENTRY_NAMES: [&str; 2] = [IXVM_ENTRY, PARAMS_ENTRY];

/// Returns whether `name` is a recognized IxVM claim-verification entrypoint.
pub fn is_ixvm_entry(name: &str) -> bool {
  ENTRY_NAMES.contains(&name)
}

/// Resolves the IxVM claim-verification entrypoint exposed by `program`.
/// Prefers [`IXVM_ENTRY`] (`"IxVM::verify_claim"`), falling back to
/// [`PARAMS_ENTRY`] (`"Prog::verify_claim"`) for unaliased `paramsEntryFn`
/// artifacts. Fails closed if neither entrypoint exists or its flattened ABI
/// is not 8 field inputs returning unit.
pub fn resolve_entry<B: FieldBackend>(
  program: &CheckedProgram<B>,
) -> Result<&'static str, String> {
  for name in ENTRY_NAMES {
    if let Ok(entry) = program.entry(name) {
      if program.input_width(entry.function) != Some(8)
        || program.output_width(entry.function) != Some(0)
      {
        return Err(format!(
          "entrypoint {name:?} must take 8 field inputs and return unit"
        ));
      }
      return Ok(name);
    }
  }
  Err(format!("artifact exposes neither {IXVM_ENTRY:?} nor {PARAMS_ENTRY:?}"))
}

/// Resolves `requested` against `program`: if `requested` exists on `program`,
/// returns it unchanged; otherwise if `requested` is a recognized IxVM claim
/// entrypoint, resolves to the program's available IxVM claim entrypoint.
pub fn resolve_invocation_entry<'a, B: FieldBackend>(
  program: &CheckedProgram<B>,
  requested: &'a str,
) -> Result<&'a str, String> {
  if program.entry(requested).is_ok() {
    return Ok(requested);
  }
  if is_ixvm_entry(requested) {
    return resolve_entry(program);
  }
  Err(format!("unselected entrypoint {requested}"))
}

/// Host hint channel for optional lazy-assumed skip hints (`ixvm.io.tag(8, ...)`).
pub const LAZY_ASSUMED_CHANNEL: u64 = 8;

/// Activation sentinel key for Channel 8 (`ixvm.io.tag(8, [0u8; 32])`):
/// `0` disables lazy skipping (eager fallback), `1` enables skipping assumed
/// constants absent from the prover's allowlist.
pub const LAZY_ASSUMED_SENTINEL: [u8; 32] = [0u8; 32];

/// Thread-safe collector recording every 32-byte constant address queried on
/// channel 2 via `"ixvm.io.info"`. Used by the prover to observe the minimal
/// set of constants demanded during checking for Channel-8 lazy-assumed hints.
#[derive(Default)]
pub struct InfoKeyObserver {
  ch2_addrs: Mutex<HashSet<[u8; 32]>>,
}

impl InfoKeyObserver {
  pub fn new() -> Self {
    Self::default()
  }

  pub fn record_ch2(&self, addr: [u8; 32]) {
    if let Ok(mut guard) = self.ch2_addrs.lock() {
      guard.insert(addr);
    }
  }

  pub fn snapshot_ch2(&self) -> HashSet<[u8; 32]> {
    self.ch2_addrs.lock().ok().map_or_else(HashSet::new, |g| g.clone())
  }

  pub fn len(&self) -> usize {
    self.ch2_addrs.lock().ok().map_or(0, |g| g.len())
  }

  pub fn is_empty(&self) -> bool {
    self.len() == 0
  }
}

/// Wrong `ixcc.divmod64` answers derived from the true quotient and remainder,
/// used by wrong-advice negative controls.
pub const DIVMOD64_LIES: [(&str, fn(u64, u64) -> (u64, u64)); 3] = [
  ("q+1, r", |x, y| {
    let (q, r) = divmod_u64(x, y);
    (q.wrapping_add(1), r)
  }),
  ("q-1, r+y", |x, y| {
    let (q, r) = divmod_u64(x, y);
    (q.wrapping_sub(1), r.wrapping_add(y))
  }),
  ("q+1, r-y", |x, y| {
    let (q, r) = divmod_u64(x, y);
    (q.wrapping_add(1), r.wrapping_sub(y))
  }),
];

/// Optional `IxCCAiur` host-advice configuration for compiled IxVM circuits.
#[derive(Clone, Default)]
pub struct AdviceConfig<'a> {
  /// Unmodified pre-guess advice program (`ixcc-aiur --advice-out ADVICE.ixa`)
  /// answering `"ixcc.guess.<fn>"` channels automatically.
  pub program: Option<&'a Program>,
  /// Optional `"ixcc.guess.<fn>"` channel to perturb (`+1 mod p` on its last
  /// word) for wrong-hint negative-control testing. Requires `program`.
  pub tamper_channel: Option<&'a str>,
  /// Optional override for `ixcc.divmod64` answers (used by wrong-advice
  /// negative controls).
  pub divmod64_override: Option<fn(u64, u64) -> (u64, u64)>,
  /// Optional counter incremented on every `ixcc.divmod64` query.
  pub divmod64_calls: Option<Arc<AtomicUsize>>,
  /// Optional observer recording the first queried arena offset per
  /// `ixvm.io.read` channel (`< 64`) during execution.
  pub read_observer: Option<Arc<ReadChannelObserver>>,
  /// Optional Channel-8 lazy-assumed allowlist (`ixvm.io.tag(8, ...)`).
  /// When `Some(needed)`:
  /// - `(8, [0u8; 32])` returns `1` (activation sentinel: enabled),
  /// - `(8, addr)` returns `0` (load) if `addr` is in `needed`, else `1` (skip).
  ///
  /// When `None`, every `(8, _)` query returns `0` (disabled / eager fallback).
  pub needed_assumed: Option<Arc<HashSet<[u8; 32]>>>,
  /// Optional observer recording every 32-byte constant address queried on
  /// channel 2 via `"ixvm.io.info"`.
  pub info_observer: Option<Arc<InfoKeyObserver>>,
}

/// Prepared IxVM host hints together with any bound Tier-2 `"ixcc.guess.*"`
/// channel names and optional tamper-hit counter.
pub struct PreparedAdvice<'a, B: FieldBackend> {
  pub hints: PreparedHints<'a, B>,
  pub guess_channels: Vec<String>,
  pub tamper_hits: Option<Arc<AtomicUsize>>,
}

/// Decode an `ixcc-aiur --advice-out` artifact (`IXAIURP\0` or `IXAIURX\0`)
/// into its pre-guess bytecode program.
pub fn decode_advice_program(bytes: &[u8]) -> Result<Program, String> {
  let package = if bytes.starts_with(PACKAGE_MAGIC) {
    Package::decode(bytes)?
  } else if bytes.starts_with(EXECUTION_MAGIC) {
    ExecutionPackage::decode(bytes)?.package
  } else {
    return Err(
      "unrecognized advice artifact magic (expected IXAIURP\\0 or IXAIURX\\0)"
        .into(),
    );
  };
  Ok(package.program)
}

/// Load an `ixcc-aiur --advice-out` artifact from `path`, returning its
/// pre-guess bytecode program and file BLAKE3 digest.
pub fn load_advice_program(path: &Path) -> Result<(Program, Digest), String> {
  let (raw_bytes, digest) = artifact::read(path)?;
  let program = decode_advice_program(&raw_bytes)
    .map_err(|e| format!("invalid advice package {}: {e}", path.display()))?;
  Ok((program, digest))
}

/// Makes the compiled IxVM trace writers (`compiled-trace`) available to
/// proving backends built afterwards; `AIUR_GPU_TRACE=compiled` selects them.
/// Their hint writers assume the word-hint providers that this crate's
/// preparation binds.
pub fn register_compiled_trace() {
  #[cfg(feature = "compiled-trace")]
  aiur::trace::stark::compiled::register(&formal_generated::cuda::ixvm::BUNDLE);
}

/// Prepare a production claim witness from the JSON interchange format,
/// binding it as compact [`Advice`].
pub fn prepare_streams<'a, B: FieldBackend>(
  program: &'a CheckedProgram<B>,
  streams: &Streams,
) -> Result<PreparedHints<'a, B>, String> {
  prepare_advice(program, &Advice::from_streams(program.field(), streams)?)
}

/// Like [`prepare_streams`], additionally applying an [`AdviceConfig`] for
/// compiled IxVM `"ixcc.guess.*"` advice and negative-control overrides.
pub fn prepare_streams_with<'a, B: FieldBackend<Word = u64>>(
  program: &'a CheckedProgram<B>,
  streams: &Streams,
  config: &AdviceConfig<'_>,
) -> Result<PreparedAdvice<'a, B>, String> {
  prepare_advice_with(
    program,
    &Advice::from_streams(program.field(), streams)?,
    config,
  )
}

/// Bind a production claim witness. The hints share the advice payload;
/// dropping `advice` afterwards releases only its stream metadata.
pub fn prepare_advice<'a, B: FieldBackend>(
  program: &'a CheckedProgram<B>,
  advice: &Advice<B>,
) -> Result<PreparedHints<'a, B>, String> {
  bind_streams(program, advice)
}

/// Like [`prepare_advice`], additionally applying an [`AdviceConfig`] for
/// compiled IxVM `"ixcc.guess.*"` advice and negative-control overrides.
pub fn prepare_advice_with<'a, B: FieldBackend<Word = u64>>(
  program: &'a CheckedProgram<B>,
  advice: &Advice<B>,
  config: &AdviceConfig<'_>,
) -> Result<PreparedAdvice<'a, B>, String> {
  bind_streams_with(program, advice, config)
}

/// Bind a production claim witness with an optional pre-prepared Tier-2
/// `"ixcc.guess.*"` [`PreparedAdviceProgram`] (reusable across shards/threads
/// without re-checking or re-dispatching the advice bytecode).
pub fn prepare_advice_with_shared<'a, B: FieldBackend<Word = u64>>(
  program: &'a CheckedProgram<B>,
  advice: &Advice<B>,
  shared_advice: Option<&PreparedAdviceProgram<B>>,
) -> Result<PreparedHints<'a, B>, String> {
  prepare_advice_with_shared_and_lazy(
    program,
    advice,
    shared_advice,
    None,
    None,
  )
}

/// Like [`prepare_advice_with_shared`], additionally attaching an optional
/// Channel-8 lazy-assumed allowlist (`needed_assumed`) and/or channel-2
/// `"ixvm.io.info"` key observer (`info_observer`).
pub fn prepare_advice_with_shared_and_lazy<'a, B: FieldBackend<Word = u64>>(
  program: &'a CheckedProgram<B>,
  advice: &Advice<B>,
  shared_advice: Option<&PreparedAdviceProgram<B>>,
  needed_assumed: Option<Arc<HashSet<[u8; 32]>>>,
  info_observer: Option<Arc<InfoKeyObserver>>,
) -> Result<PreparedHints<'a, B>, String> {
  let mut channels = HintChannels::new();
  aiur::library::u32::register(&mut channels, program.field())?;
  aiur::library::u64::register(&mut channels, program.field())?;
  aiur::library::ixcc::register(&mut channels, program.field())?;
  advice.register_read::<1>(io::READ_CHANNEL, true, &mut channels)?;
  if let Some(shared) = shared_advice {
    shared.register_into(&mut channels, None)?;
  }
  let data = bind_stream_metadata(
    program,
    advice,
    needed_assumed,
    info_observer,
    &mut channels,
  )?;
  let hints = program.prepare_hint_channels(&data, &channels)?;
  let mut maps = MapOverrides::new();
  aiur::library::u8::register_maps(program, &mut maps)?;
  hints.with_map_overrides(&maps)
}

/// Reference binding through field-element arenas decoded from JSON.
pub fn prepare_streams_reference<'a, B: FieldBackend>(
  program: &'a CheckedProgram<B>,
  streams: &Streams,
) -> Result<PreparedHints<'a, B>, String> {
  bind_streams(program, &streams.prepare(program.field())?)
}

fn address_key_type() -> aiur::bytecode::Type {
  use aiur::bytecode::Type;
  let address = Type::Tuple { items: vec![Type::Field; 32] };
  Type::Tuple { items: vec![Type::Field, address] }
}

fn decode_address_bytes<B: FieldBackend>(
  field: B,
  words: &[B::Element],
) -> Result<[u8; 32], String> {
  if words.len() != 32 {
    return Err("invalid 32-byte address key length".into());
  }
  let mut addr = [0u8; 32];
  for (slot, &elem) in addr.iter_mut().zip(words) {
    let word = field.try_to_u64(elem)?;
    *slot = u8::try_from(word)
      .map_err(|err| format!("non-byte address word {word}: {err}"))?;
  }
  Ok(addr)
}

fn register_tag_channel<'a, B: FieldBackend>(
  field: B,
  tag_entries: impl IntoIterator<Item = &'a HintEntry>,
  needed_assumed: Option<Arc<HashSet<[u8; 32]>>>,
  channels: &mut HintChannels<B::Element>,
) -> Result<(), String> {
  use aiur::bytecode::Type;
  let key_type = address_key_type();
  let mut static_tags: FxHashMap<(B::Element, [B::Element; 32]), B::Element> =
    FxHashMap::default();
  for entry in tag_entries {
    if entry.key_type != key_type
      || entry.r#type != Type::Field
      || entry.key.len() != 33
      || entry.output.len() != 1
    {
      return Err("invalid ixvm.io.tag hint entry signature".into());
    }
    let decoded_key = field.decode(&entry.key)?;
    let decoded_out = field.decode(&entry.output)?;
    let addr: [B::Element; 32] = std::array::from_fn(|i| decoded_key[i + 1]);
    let map_key = (decoded_key[0], addr);
    if let Some(&prev) = static_tags.get(&map_key)
      && prev != decoded_out[0]
    {
      return Err("conflicting ixvm.io.tag hint entries".into());
    }
    static_tags.insert(map_key, decoded_out[0]);
  }
  let ch8 = field.from_u64(LAZY_ASSUMED_CHANNEL);
  let zero = field.zero();
  let one = field.one();
  channels.insert("ixvm.io.tag", key_type, Type::Field, move |key, output| {
    if key.len() != 33 {
      return Err("invalid ixvm.io.tag key length".into());
    }
    if key[0] == ch8 {
      output[0] = match &needed_assumed {
        None => {
          let addr_elems: [B::Element; 32] =
            std::array::from_fn(|i| key[i + 1]);
          static_tags.get(&(key[0], addr_elems)).copied().unwrap_or(zero)
        },
        Some(needed) => {
          let addr = decode_address_bytes(field, &key[1..33])?;
          if addr == LAZY_ASSUMED_SENTINEL || !needed.contains(&addr) {
            one
          } else {
            zero
          }
        },
      };
      return Ok(());
    }
    let addr_elems: [B::Element; 32] = std::array::from_fn(|i| key[i + 1]);
    let val = static_tags
      .get(&(key[0], addr_elems))
      .copied()
      .ok_or("missing hint data")?;
    output[0] = val;
    Ok(())
  })
}

fn register_observed_info_channel<'a, B: FieldBackend>(
  field: B,
  info_entries: impl IntoIterator<Item = &'a HintEntry>,
  observer: Arc<InfoKeyObserver>,
  channels: &mut HintChannels<B::Element>,
) -> Result<(), String> {
  use aiur::bytecode::Type;
  let key_type = address_key_type();
  let out_type = Type::Tuple { items: vec![Type::Field; 2] };
  let mut info_map: FxHashMap<(B::Element, [B::Element; 32]), [B::Element; 2]> =
    FxHashMap::default();
  for entry in info_entries {
    if entry.key_type != key_type
      || entry.r#type != out_type
      || entry.key.len() != 33
      || entry.output.len() != 2
    {
      return Err("invalid ixvm.io.info hint entry signature".into());
    }
    let decoded_key = field.decode(&entry.key)?;
    let decoded_out = field.decode(&entry.output)?;
    let addr: [B::Element; 32] = std::array::from_fn(|i| decoded_key[i + 1]);
    let map_key = (decoded_key[0], addr);
    let out = [decoded_out[0], decoded_out[1]];
    if let Some(&prev) = info_map.get(&map_key)
      && prev != out
    {
      return Err("conflicting ixvm.io.info hint entries".into());
    }
    info_map.insert(map_key, out);
  }
  let ch2 = field.from_u64(2);
  channels.insert("ixvm.io.info", key_type, out_type, move |key, output| {
    if key.len() != 33 {
      return Err("invalid ixvm.io.info key length".into());
    }
    let addr_elems: [B::Element; 32] = std::array::from_fn(|i| key[i + 1]);
    let val = info_map
      .get(&(key[0], addr_elems))
      .copied()
      .ok_or("missing hint data")?;
    if key[0] == ch2 {
      let addr = decode_address_bytes(field, &key[1..33])?;
      observer.record_ch2(addr);
    }
    output[0] = val[0];
    output[1] = val[1];
    Ok(())
  })
}

fn register_ixcc_word_hints<B: FieldBackend>(
  channels: &mut HintChannels<B::Element>,
  field: B,
  divmod64_override: Option<fn(u64, u64) -> (u64, u64)>,
  divmod64_calls: Option<Arc<AtomicUsize>>,
) -> Result<(), String> {
  aiur::library::ixcc::register_divmod(channels, field)?;
  match (divmod64_override, divmod64_calls) {
    (None, None) => aiur::library::ixcc::register_divmod64(channels, field),
    (override_fn, Some(counter)) => {
      let answer = override_fn.unwrap_or(divmod_u64);
      aiur::library::ixcc::register_divmod64_with(
        channels,
        field,
        move |x, y| {
          counter.fetch_add(1, Ordering::Relaxed);
          answer(x, y)
        },
      )
    },
    (Some(answer), None) => {
      aiur::library::ixcc::register_divmod64_with(channels, field, answer)
    },
  }
}

fn register_guess_channels<B: FieldBackend<Word = u64>>(
  channels: &mut HintChannels<B::Element>,
  program: &CheckedProgram<B>,
  config: &AdviceConfig<'_>,
) -> Result<(Vec<String>, Option<Arc<AtomicUsize>>), String> {
  if let Some(adv_raw) = config.program {
    let checked_adv = adv_raw.clone().check_with(program.field())?;
    if let Some(ch) = config.tamper_channel {
      let (regs, hits) = aiur::library::ixcc::register_tampered_advice_program(
        channels,
        program,
        checked_adv,
        ch,
      )?;
      Ok((regs, Some(hits)))
    } else {
      let regs = aiur::library::ixcc::register_advice_program(
        channels,
        program,
        checked_adv,
      )?;
      Ok((regs, None))
    }
  } else if config.tamper_channel.is_some() {
    Err("tamper_channel requires an advice program".into())
  } else {
    Ok((Vec::new(), None))
  }
}

fn is_params_channel(channel: &str) -> bool {
  matches!(
    channel,
    PARAMS_CLAIM_LEN_CHANNEL
      | PARAMS_COUNT_CHANNEL
      | PARAMS_KEY_CHANNEL
      | PARAMS_SPAN_CHANNEL
      | PARAMS_TAGKEY_CHANNEL
  )
}

fn byte_channel_slot(channel: u64) -> Option<usize> {
  match channel {
    1 => Some(0),
    2 => Some(1),
    4 => Some(2),
    6 => Some(3),
    7 => Some(4),
    _ => None,
  }
}

fn encode_canonical<B: FieldBackend>(
  field: B,
  word: u64,
) -> Result<B::Element, String> {
  if field.contains(word.into()) {
    Ok(field.from_u64(word))
  } else {
    Err("noncanonical ixvm.params hint field element".into())
  }
}

fn decode_addr_u64s(words: &[u64]) -> Result<[u8; 32], String> {
  if words.len() != 32 {
    return Err("invalid 32-byte address key length".into());
  }
  let mut addr = [0u8; 32];
  for (slot, &word) in addr.iter_mut().zip(words) {
    *slot = u8::try_from(word)
      .map_err(|err| format!("non-byte address word {word}: {err}"))?;
  }
  Ok(addr)
}

fn pack_digest_words<B: FieldBackend>(
  field: B,
  addr: &[u8; 32],
) -> Result<[B::Element; 8], String> {
  let (chunks, _) = addr.as_chunks::<4>();
  let mut out = [field.zero(); 8];
  for (slot, chunk) in out.iter_mut().zip(chunks) {
    let word = u32::from_le_bytes(*chunk);
    *slot = encode_canonical(field, u64::from(word))?;
  }
  Ok(out)
}

fn unpack_tag_key<B: FieldBackend>(
  field: B,
  addr: &[u8; 32],
) -> Result<[B::Element; 32], String> {
  let mut out = [field.zero(); 32];
  for (slot, &byte) in out.iter_mut().zip(addr) {
    *slot = encode_canonical(field, u64::from(byte))?;
  }
  Ok(out)
}

fn parse_index<B: FieldBackend>(
  field: B,
  elem: B::Element,
  channel: &str,
) -> Result<usize, String> {
  let raw = field.try_to_u64(elem)?;
  usize::try_from(raw)
    .map_err(|err| format!("{channel} index exceeds host range: {err}"))
}

struct ByteStreamEntry<E> {
  addr: [u8; 32],
  span: [E; 2],
}

struct ParamsData<E> {
  claim_len: Result<E, String>,
  byte_channels: [Vec<ByteStreamEntry<E>>; 5],
  tag_keys: Vec<[u8; 32]>,
}

/// Registers the five `ixvm.params.*` indexed witness-metadata hint channels
/// (`claim_len`, `count`, `key`, `span`, `tagkey`) derived from the stream
/// metadata entries for channels `0, 1, 2, 3, 4, 6, 7`.
///
/// Missing or non-zero-offset channel-0 claim entries do not fail registration
/// (preserving legacy fixtures that never query `ixvm.params.claim_len`), but
/// fail closed if `ixvm.params.claim_len` is queried.
fn register_params<'a, B: FieldBackend>(
  field: B,
  claim_entries: impl IntoIterator<Item = &'a HintEntry>,
  info_entries: impl IntoIterator<Item = &'a HintEntry>,
  tag_entries: impl IntoIterator<Item = &'a HintEntry>,
  channels: &mut HintChannels<B::Element>,
) -> Result<(), String> {
  use aiur::bytecode::Type;
  let claim_key_type = Type::Tuple { items: vec![Type::Field; 8] };
  let pair_type = Type::Tuple { items: vec![Type::Field; 2] };
  let addr32_type = Type::Tuple { items: vec![Type::Field; 32] };
  let addr_key_type =
    Type::Tuple { items: vec![Type::Field, addr32_type.clone()] };

  let mut seen_claims: FxHashMap<[u64; 8], [u64; 2]> = FxHashMap::default();
  let mut claim_spans: Vec<(u64, B::Element)> = Vec::new();
  for entry in claim_entries {
    if entry.key_type != claim_key_type
      || entry.r#type != pair_type
      || entry.key.len() != 8
      || entry.output.len() != 2
    {
      return Err("invalid ixvm.io.claim hint entry signature".into());
    }
    field.decode(&entry.key)?;
    let decoded_out = field.decode(&entry.output)?;
    let key_arr: [u64; 8] = std::array::from_fn(|i| entry.key[i]);
    let out = [entry.output[0], entry.output[1]];
    if let Some(&prev) = seen_claims.get(&key_arr) {
      if prev != out {
        return Err("conflicting ixvm.io.claim hint entries".into());
      }
      continue;
    }
    seen_claims.insert(key_arr, out);
    claim_spans.push((out[0], decoded_out[1]));
  }
  let claim_len = match claim_spans.as_slice() {
    [] => Err("missing hint data: missing ixvm claim stream".into()),
    [(0, len)] => Ok(*len),
    [(off, _)] => Err(format!(
      "ixvm.params.claim_len requires channel 0 offset 0, got {off}"
    )),
    many => Err(format!(
      "ixvm.params.claim_len requires a single channel 0 stream, got {}",
      many.len()
    )),
  };

  let mut byte_channels: [Vec<ByteStreamEntry<B::Element>>; 5] =
    std::array::from_fn(|_| Vec::new());
  let mut seen_info: FxHashMap<(u64, [u8; 32]), [u64; 2]> =
    FxHashMap::default();
  for entry in info_entries {
    if entry.key_type != addr_key_type
      || entry.r#type != pair_type
      || entry.key.len() != 33
      || entry.output.len() != 2
    {
      return Err("invalid ixvm.io.info hint entry signature".into());
    }
    let ch = entry.key[0];
    let Some(slot) = byte_channel_slot(ch) else {
      continue;
    };
    let addr = decode_addr_u64s(&entry.key[1..33])?;
    let decoded_out = field.decode(&entry.output)?;
    let out = [entry.output[0], entry.output[1]];
    if let Some(&prev) = seen_info.get(&(ch, addr)) {
      if prev != out {
        return Err("conflicting ixvm.io.info hint entries".into());
      }
      continue;
    }
    seen_info.insert((ch, addr), out);
    let span = [decoded_out[0], decoded_out[1]];
    byte_channels[slot].push(ByteStreamEntry { addr, span });
  }

  let mut tag_keys: Vec<[u8; 32]> = Vec::new();
  let mut seen_tags: FxHashMap<[u8; 32], u64> = FxHashMap::default();
  for entry in tag_entries {
    if entry.key_type != addr_key_type
      || entry.r#type != Type::Field
      || entry.key.len() != 33
      || entry.output.len() != 1
    {
      return Err("invalid ixvm.io.tag hint entry signature".into());
    }
    if entry.key[0] != 3 {
      continue;
    }
    let addr = decode_addr_u64s(&entry.key[1..33])?;
    field.decode(&entry.output)?;
    let tag = entry.output[0];
    if let Some(&prev) = seen_tags.get(&addr) {
      if prev != tag {
        return Err("conflicting ixvm.io.tag hint entries".into());
      }
      continue;
    }
    seen_tags.insert(addr, tag);
    tag_keys.push(addr);
  }

  let data = Arc::new(ParamsData { claim_len, byte_channels, tag_keys });

  let claim_data = Arc::clone(&data);
  channels.insert_fixed::<1, 1>(
    PARAMS_CLAIM_LEN_CHANNEL,
    Type::Field,
    Type::Field,
    move |[key]| {
      let key_word = field.try_to_u64(key)?;
      if key_word != 0 {
        return Err(format!(
          "missing hint data: {PARAMS_CLAIM_LEN_CHANNEL} \
           key must be 0, got {key_word}"
        ));
      }
      claim_data.claim_len.clone().map(|len| [len])
    },
  )?;

  let count_data = Arc::clone(&data);
  channels.insert_fixed::<1, 1>(
    PARAMS_COUNT_CHANNEL,
    Type::Field,
    Type::Field,
    move |[ch]| {
      let ch = field.try_to_u64(ch)?;
      let count = if let Some(slot) = byte_channel_slot(ch) {
        count_data.byte_channels[slot].len()
      } else if ch == 3 {
        count_data.tag_keys.len()
      } else {
        return Err(format!(
          "missing hint data: unknown {PARAMS_COUNT_CHANNEL} channel {ch}"
        ));
      };
      let count_u64 = u64::try_from(count)
        .map_err(|err| format!("{PARAMS_COUNT_CHANNEL} overflow: {err}"))?;
      Ok([encode_canonical(field, count_u64)?])
    },
  )?;

  let key_data = Arc::clone(&data);
  channels.insert_fixed::<2, 8>(
    PARAMS_KEY_CHANNEL,
    pair_type.clone(),
    claim_key_type,
    move |[ch, idx]| {
      let ch = field.try_to_u64(ch)?;
      let idx = parse_index(field, idx, PARAMS_KEY_CHANNEL)?;
      let addr = if let Some(slot) = byte_channel_slot(ch) {
        key_data.byte_channels[slot]
          .get(idx)
          .map(|entry| &entry.addr)
          .ok_or("missing hint data: ixvm.params.key index out of bounds")?
      } else if ch == 3 {
        key_data
          .tag_keys
          .get(idx)
          .ok_or("missing hint data: ixvm.params.key index out of bounds")?
      } else {
        return Err(format!(
          "missing hint data: unknown {PARAMS_KEY_CHANNEL} channel {ch}"
        ));
      };
      pack_digest_words(field, addr)
    },
  )?;

  let span_data = Arc::clone(&data);
  channels.insert_fixed::<2, 2>(
    PARAMS_SPAN_CHANNEL,
    pair_type.clone(),
    pair_type.clone(),
    move |[ch, idx]| {
      let ch = field.try_to_u64(ch)?;
      let idx = parse_index(field, idx, PARAMS_SPAN_CHANNEL)?;
      let Some(slot) = byte_channel_slot(ch) else {
        return Err(format!(
          "missing hint data: unknown {PARAMS_SPAN_CHANNEL} channel {ch}"
        ));
      };
      let entry = span_data.byte_channels[slot]
        .get(idx)
        .ok_or("missing hint data: ixvm.params.span index out of bounds")?;
      Ok(entry.span)
    },
  )?;

  let tagkey_data = data;
  channels.insert_fixed::<2, 32>(
    PARAMS_TAGKEY_CHANNEL,
    pair_type,
    addr32_type,
    move |[ch, idx]| {
      let ch = field.try_to_u64(ch)?;
      if ch != 3 {
        return Err(format!(
          "missing hint data: unknown {PARAMS_TAGKEY_CHANNEL} channel {ch}"
        ));
      }
      let idx = parse_index(field, idx, PARAMS_TAGKEY_CHANNEL)?;
      let addr = tagkey_data
        .tag_keys
        .get(idx)
        .ok_or("missing hint data: ixvm.params.tagkey index out of bounds")?;
      unpack_tag_key(field, addr)
    },
  )
}

fn bind_stream_metadata<B: FieldBackend>(
  program: &CheckedProgram<B>,
  arenas: &impl StreamAdvice<B>,
  needed_assumed: Option<Arc<HashSet<[u8; 32]>>>,
  info_observer: Option<Arc<InfoKeyObserver>>,
  channels: &mut HintChannels<B::Element>,
) -> Result<Vec<HintEntry>, String> {
  use aiur::bytecode::Type;
  let field = program.field();
  let address_key = address_key_type();
  let info_entries = arenas.metadata(
    "ixvm.io.info",
    &address_key,
    None,
    |channel, _| [1, 2, 4, 6, 7].contains(&channel),
    false,
  )?;
  let claim_entries = arenas.metadata(
    "ixvm.io.claim",
    &Type::Tuple { items: vec![Type::Field; 8] },
    Some(0),
    |channel, _| channel == 0,
    false,
  )?;
  let tag_entries = arenas.metadata(
    "ixvm.io.tag",
    &address_key,
    None,
    |channel, _| channel == 3,
    true,
  )?;
  if params::used_by(program) {
    params::register(field, &claim_entries, &info_entries, &tag_entries, channels)?;
  }
  let mut data = if let Some(observer) = info_observer {
    register_observed_info_channel(field, &info_entries, observer, channels)?;
    Vec::new()
  } else {
    info_entries
  };
  data.extend(claim_entries);
  register_tag_channel(field, &tag_entries, needed_assumed, channels)?;
  Ok(data)
}

fn bind_streams<'a, B: FieldBackend>(
  program: &'a CheckedProgram<B>,
  arenas: &impl StreamAdvice<B>,
) -> Result<PreparedHints<'a, B>, String> {
  let mut channels = HintChannels::new();
  aiur::library::u32::register(&mut channels, program.field())?;
  aiur::library::u64::register(&mut channels, program.field())?;
  aiur::library::ixcc::register(&mut channels, program.field())?;
  arenas.register_read::<1>(io::READ_CHANNEL, true, &mut channels)?;
  let data =
    bind_stream_metadata(program, arenas, None, None, &mut channels)?;
  let hints = program.prepare_hint_channels(&data, &channels)?;
  let mut maps = MapOverrides::new();
  aiur::library::u8::register_maps(program, &mut maps)?;
  hints.with_map_overrides(&maps)
}

fn bind_streams_with<'a, B: FieldBackend<Word = u64>>(
  program: &'a CheckedProgram<B>,
  arenas: &Advice<B>,
  config: &AdviceConfig<'_>,
) -> Result<PreparedAdvice<'a, B>, String> {
  let mut channels = HintChannels::new();
  aiur::library::u32::register(&mut channels, program.field())?;
  aiur::library::u64::register(&mut channels, program.field())?;
  register_ixcc_word_hints(
    &mut channels,
    program.field(),
    config.divmod64_override,
    config.divmod64_calls.clone(),
  )?;
  if let Some(observer) = &config.read_observer {
    arenas.register_read_observed::<1>(
      io::READ_CHANNEL,
      true,
      Arc::clone(observer),
      &mut channels,
    )?;
  } else {
    arenas.register_read::<1>(io::READ_CHANNEL, true, &mut channels)?;
  }
  let (guess_channels, tamper_hits) =
    register_guess_channels(&mut channels, program, config)?;
  let data = bind_stream_metadata(
    program,
    arenas,
    config.needed_assumed.clone(),
    config.info_observer.clone(),
    &mut channels,
  )?;
  let hints = program.prepare_hint_channels(&data, &channels)?;
  let mut maps = MapOverrides::new();
  aiur::library::u8::register_maps(program, &mut maps)?;
  Ok(PreparedAdvice {
    hints: hints.with_map_overrides(&maps)?,
    guess_channels,
    tamper_hits,
  })
}

pub fn prepare<'a, B: FieldBackend>(
  program: &'a CheckedProgram<B>,
  entries: &[HintEntry],
) -> Result<PreparedHints<'a, B>, String> {
  let mut channels = HintChannels::new();
  params::register_entries(program, entries, &mut channels)?;
  let hints = if std::env::var_os("AIUR_IXVM_DATA_HINTS").is_some() {
    program.prepare_hint_channels(entries, &channels)?
  } else {
    aiur::library::u32::register(&mut channels, program.field())?;
    aiur::library::u64::register(&mut channels, program.field())?;
    aiur::library::ixcc::register(&mut channels, program.field())?;
    // Metadata remains keyed by address. Dense byte arenas are captured by
    // the bound read closure, shared by execution and witness replay.
    let vector_io = std::env::var_os("AIUR_IXVM_DATA_IO").is_none()
      && io::register(program.field(), entries, &mut channels)?;
    if !entries.iter().any(|e| is_params_channel(&e.channel)) {
      register_params(
        program.field(),
        entries.iter().filter(|e| e.channel == "ixvm.io.claim"),
        entries.iter().filter(|e| e.channel == "ixvm.io.info"),
        entries.iter().filter(|e| e.channel == "ixvm.io.tag"),
        &mut channels,
      )?;
    }
    register_tag_channel(
      program.field(),
      entries.iter().filter(|e| e.channel == "ixvm.io.tag"),
      None,
      &mut channels,
    )?;
    let data: Vec<_> = entries
      .iter()
      .filter(|e| {
        e.channel != "bytes_le"
          && e.channel != "ixvm.io.tag"
          && !(vector_io && e.channel == io::READ_CHANNEL)
      })
      .cloned()
      .collect();
    program.prepare_hint_channels(&data, &channels)?
  };
  let mut maps = MapOverrides::new();
  // Benchmark ablation: keep row-count recording, but use original tables
  // for execution and population instead of native byte calculations.
  if std::env::var_os("AIUR_IXVM_TABLE_MAPS").is_none() {
    aiur::library::u8::register_maps(program, &mut maps)?;
  }
  hints.with_map_overrides(&maps)
}

/// Like [`prepare`], additionally applying an [`AdviceConfig`] for compiled
/// IxVM `"ixcc.guess.*"` advice and negative-control overrides.
pub fn prepare_with<'a, B: FieldBackend<Word = u64>>(
  program: &'a CheckedProgram<B>,
  entries: &[HintEntry],
  config: &AdviceConfig<'_>,
) -> Result<PreparedAdvice<'a, B>, String> {
  let mut channels = HintChannels::new();
  params::register_entries(program, entries, &mut channels)?;
  let (hints, guess_channels, tamper_hits) =
    if std::env::var_os("AIUR_IXVM_DATA_HINTS").is_some() {
      (program.prepare_hint_channels(entries, &channels)?, Vec::new(), None)
    } else {
      aiur::library::u32::register(&mut channels, program.field())?;
      aiur::library::u64::register(&mut channels, program.field())?;
      register_ixcc_word_hints(
        &mut channels,
        program.field(),
        config.divmod64_override,
        config.divmod64_calls.clone(),
      )?;
      let vector_io = std::env::var_os("AIUR_IXVM_DATA_IO").is_none()
        && io::register(program.field(), entries, &mut channels)?;
      if !entries.iter().any(|e| is_params_channel(&e.channel)) {
        register_params(
          program.field(),
          entries.iter().filter(|e| e.channel == "ixvm.io.claim"),
          entries.iter().filter(|e| e.channel == "ixvm.io.info"),
          entries.iter().filter(|e| e.channel == "ixvm.io.tag"),
          &mut channels,
        )?;
      }
      register_tag_channel(
        program.field(),
        entries.iter().filter(|e| e.channel == "ixvm.io.tag"),
        config.needed_assumed.clone(),
        &mut channels,
      )?;
      let observed_info = if let Some(observer) = &config.info_observer {
        register_observed_info_channel(
          program.field(),
          entries.iter().filter(|e| e.channel == "ixvm.io.info"),
          Arc::clone(observer),
          &mut channels,
        )?;
        true
      } else {
        false
      };
      let (guess_channels, tamper_hits) =
        register_guess_channels(&mut channels, program, config)?;
      let data: Vec<_> = entries
        .iter()
        .filter(|e| {
          e.channel != "bytes_le"
            && e.channel != "ixvm.io.tag"
            && !(observed_info && e.channel == "ixvm.io.info")
            && !(vector_io && e.channel == io::READ_CHANNEL)
        })
        .cloned()
        .collect();
      (
        program.prepare_hint_channels(&data, &channels)?,
        guess_channels,
        tamper_hits,
      )
    };
  let mut maps = MapOverrides::new();
  if std::env::var_os("AIUR_IXVM_TABLE_MAPS").is_none() {
    aiur::library::u8::register_maps(program, &mut maps)?;
  }
  Ok(PreparedAdvice {
    hints: hints.with_map_overrides(&maps)?,
    guess_channels,
    tamper_hits,
  })
}

#[cfg(test)]
mod tests {
  use super::*;
  use aiur::{
    bytecode::{Binary, Entry, Function, Instruction, Type, VERSION},
    field::NativeField,
    library::io::Stream,
    value::IoType,
  };
  use multi_stark::types::Val;

  const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;

  struct Builder {
    code: Vec<Instruction>,
    next: usize,
  }

  impl Builder {
    fn new(params: usize) -> Self {
      Self { code: Vec::new(), next: params }
    }

    fn alloc(&mut self, count: usize) -> Vec<usize> {
      let start = self.next;
      self.next += count;
      (start..start + count).collect()
    }

    fn lit(&mut self, value: u64) -> usize {
      let dest = self.next;
      self.next += 1;
      self.code.push(Instruction::Literal { dest, value });
      dest
    }

    fn add(&mut self, left: usize, right: usize) -> usize {
      let dest = self.next;
      self.next += 1;
      self.code.push(Instruction::Binary {
        dest,
        operator: Binary::Add,
        left,
        right,
      });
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
      let dest = self.alloc(width);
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

    fn assert_eq_lit(&mut self, reg: usize, expected: u64, msg: &str) {
      let rhs = self.lit(expected);
      self.code.push(Instruction::AssertEq {
        left: vec![reg],
        right: vec![rhs],
        message: Some(msg.into()),
        runtime_check: true,
      });
    }

    fn finish(mut self, name: &str, params: usize) -> Program {
      self.code.push(Instruction::Ret { value: vec![] });
      Program {
        version: VERSION,
        modulus: GOLDILOCKS,
        functions: vec![Function {
          name: name.into(),
          params: vec![Type::Field; params],
          result: Type::Tuple { items: vec![] },
          registers: self.next,
          code: self.code,
        }],
        enums: vec![],
        tables: vec![],
        maps: vec![],
        entries: vec![Entry {
          name: name.into(),
          function: 0,
          inputs: vec![IoType::Field; params],
          output: Some(IoType::Tuple { items: vec![] }),
        }],
      }
    }
  }

  fn addr_from_seed(seed: u8) -> [u8; 32] {
    std::array::from_fn(|i| {
      let step = u8::try_from(i).expect("index < 32");
      seed.wrapping_add(step.wrapping_mul(7))
    })
  }

  fn expected_le_words(addr: &[u8; 32]) -> [u64; 8] {
    let (chunks, _) = addr.as_chunks::<4>();
    std::array::from_fn(|j| u64::from(u32::from_le_bytes(chunks[j])))
  }

  fn addr_key_u64s(addr: &[u8; 32]) -> Vec<u64> {
    addr.iter().map(|&b| u64::from(b)).collect()
  }

  fn probe_single_hint(
    channel: &str,
    key_type: Type,
    r#type: Type,
    key_vals: &[u64],
    out_width: usize,
  ) -> CheckedProgram<NativeField<Val>> {
    let mut b = Builder::new(0);
    let key_regs: Vec<usize> = key_vals.iter().map(|&v| b.lit(v)).collect();
    b.hint(channel, key_type, r#type, key_regs, out_width);
    b.finish(IXVM_ENTRY, 0).check_field::<Val>().unwrap()
  }

  #[test]
  fn params_channels_serve_multi_entry_offsets_empty_channels_and_tags() {
    let field = NativeField::<Val>::new();
    let claim_digest = [10u64, 20, 30, 40, 50, 60, 70, 80];
    let addr_c0 = addr_from_seed(0x11);
    let addr_c1 = addr_from_seed(0x55);
    let addr_role = addr_from_seed(0xA3);
    let addr_t0 = addr_c0;
    let addr_t1 = addr_c1;

    let streams = Streams(vec![
      Stream {
        channel: 0,
        key: claim_digest.to_vec(),
        values: vec![0xDE, 0xAD, 0xBE],
      },
      // Two channel-2 entries: entry 0 is [0..3), entry 1 is [3..5).
      Stream {
        channel: 2,
        key: addr_key_u64s(&addr_c0),
        values: vec![0x11, 0x22, 0x33],
      },
      Stream {
        channel: 2,
        key: addr_key_u64s(&addr_c1),
        values: vec![0xAB, 0xCD],
      },
      // Two channel-3 tag entries.
      Stream { channel: 3, key: addr_key_u64s(&addr_t0), values: vec![301] },
      Stream {
        channel: 3,
        key: addr_key_u64s(&addr_t1),
        values: vec![0xFFFF_FFFF],
      },
      // One channel-6 role entry; channels 1, 4, 7 intentionally omitted.
      Stream {
        channel: 6,
        key: addr_key_u64s(&addr_role),
        values: vec![0xE8, 0x03, 0x02, 0x01],
      },
    ]);

    let pair = Type::Tuple { items: vec![Type::Field; 2] };
    let words8 = Type::Tuple { items: vec![Type::Field; 8] };
    let bytes32 = Type::Tuple { items: vec![Type::Field; 32] };
    let addr_key = Type::Tuple { items: vec![Type::Field, bytes32.clone()] };

    let mut b = Builder::new(8);
    // 1. claim_len(0) == 3, read claim bytes 0..3.
    let zero = b.lit(0);
    let claim_len = b.hint1(PARAMS_CLAIM_LEN_CHANNEL, Type::Field, vec![zero]);
    b.assert_eq_lit(claim_len, 3, "claim_len mismatch");
    for (idx, expected) in [0xDEu64, 0xAD, 0xBE].into_iter().enumerate() {
      let off = b.lit(u64::try_from(idx).unwrap());
      let byte = b.hint1(io::READ_CHANNEL, pair.clone(), vec![zero, off]);
      b.assert_eq_lit(byte, expected, "claim byte mismatch");
    }

    // 2. Counts across all 6 channels (empty channels return 0).
    let counts = [(1u64, 0u64), (2, 2), (3, 2), (4, 0), (6, 1), (7, 0)];
    for (ch, expected) in counts {
      let ch_r = b.lit(ch);
      let cnt = b.hint1(PARAMS_COUNT_CHANNEL, Type::Field, vec![ch_r]);
      b.assert_eq_lit(cnt, expected, "count mismatch");
    }

    // 3. Multi-entry channel 2: entry 0 at offset 0, entry 1 at byte offset 3!
    let ch2 = b.lit(2);
    let i0 = b.lit(0);
    let i1 = b.lit(1);
    let k2_0 = b.hint(
      PARAMS_KEY_CHANNEL,
      pair.clone(),
      words8.clone(),
      vec![ch2, i0],
      8,
    );
    for (reg, expected) in k2_0.into_iter().zip(expected_le_words(&addr_c0)) {
      b.assert_eq_lit(reg, expected, "ch2[0] key word mismatch");
    }
    let s2_0 =
      b.hint(PARAMS_SPAN_CHANNEL, pair.clone(), pair.clone(), vec![ch2, i0], 2);
    b.assert_eq_lit(s2_0[0], 0, "ch2[0] offset mismatch");
    b.assert_eq_lit(s2_0[1], 3, "ch2[0] len mismatch");

    let k2_1 = b.hint(
      PARAMS_KEY_CHANNEL,
      pair.clone(),
      words8.clone(),
      vec![ch2, i1],
      8,
    );
    for (reg, expected) in k2_1.into_iter().zip(expected_le_words(&addr_c1)) {
      b.assert_eq_lit(reg, expected, "ch2[1] key word mismatch");
    }
    let s2_1 =
      b.hint(PARAMS_SPAN_CHANNEL, pair.clone(), pair.clone(), vec![ch2, i1], 2);
    b.assert_eq_lit(s2_1[0], 3, "ch2[1] offset mismatch");
    b.assert_eq_lit(s2_1[1], 2, "ch2[1] len mismatch");
    let c1_b0 = b.hint1(io::READ_CHANNEL, pair.clone(), vec![ch2, s2_1[0]]);
    b.assert_eq_lit(c1_b0, 0xAB, "ch2[1] byte 0 mismatch");
    let one = b.lit(1);
    let off1 = b.add(s2_1[0], one);
    let c1_b1 = b.hint1(io::READ_CHANNEL, pair.clone(), vec![ch2, off1]);
    b.assert_eq_lit(c1_b1, 0xCD, "ch2[1] byte 1 mismatch");

    // 4. Channel 6 role stream.
    let ch6 = b.lit(6);
    let k6_0 = b.hint(
      PARAMS_KEY_CHANNEL,
      pair.clone(),
      words8.clone(),
      vec![ch6, i0],
      8,
    );
    for (reg, expected) in k6_0.into_iter().zip(expected_le_words(&addr_role)) {
      b.assert_eq_lit(reg, expected, "ch6[0] key word mismatch");
    }
    let s6_0 =
      b.hint(PARAMS_SPAN_CHANNEL, pair.clone(), pair.clone(), vec![ch6, i0], 2);
    b.assert_eq_lit(s6_0[0], 0, "ch6[0] offset mismatch");
    b.assert_eq_lit(s6_0[1], 4, "ch6[0] len mismatch");
    let r0 = b.hint1(io::READ_CHANNEL, pair.clone(), vec![ch6, s6_0[0]]);
    b.assert_eq_lit(r0, 0xE8, "ch6[0] byte 0 mismatch");

    // 5. Channel 3 tags: key + tagkey + ixvm.io.tag.
    let ch3 = b.lit(3);
    for (idx, (addr, expected_tag)) in
      [(addr_t0, 301u64), (addr_t1, 0xFFFF_FFFF)].into_iter().enumerate()
    {
      let idx_r = b.lit(u64::try_from(idx).unwrap());
      let k3 = b.hint(
        PARAMS_KEY_CHANNEL,
        pair.clone(),
        words8.clone(),
        vec![ch3, idx_r],
        8,
      );
      for (reg, expected) in k3.into_iter().zip(expected_le_words(&addr)) {
        b.assert_eq_lit(reg, expected, "ch3 key word mismatch");
      }
      let tk = b.hint(
        PARAMS_TAGKEY_CHANNEL,
        pair.clone(),
        bytes32.clone(),
        vec![ch3, idx_r],
        32,
      );
      let mut tag_in = Vec::with_capacity(33);
      tag_in.push(ch3);
      tag_in.extend(tk);
      let tag = b.hint1("ixvm.io.tag", addr_key.clone(), tag_in);
      b.assert_eq_lit(tag, expected_tag, "ch3 tag mismatch");
    }

    let program = b.finish(IXVM_ENTRY, 8).check_field::<Val>().unwrap();
    let args = field.decode(&claim_digest).unwrap();

    // Path 1: prepare_streams (compact Advice).
    let rec = prepare_streams(&program, &streams)
      .unwrap()
      .execute(IXVM_ENTRY, args.clone())
      .unwrap();
    assert!(rec.output.is_empty());

    // Path 2: prepare_streams_reference (field-element Arenas).
    let rec = prepare_streams_reference(&program, &streams)
      .unwrap()
      .execute(IXVM_ENTRY, args.clone())
      .unwrap();
    assert!(rec.output.is_empty());

    // Path 3: prepare_advice_with_shared_and_lazy with InfoKeyObserver active.
    let advice = Advice::from_streams(field, &streams).unwrap();
    let info_obs = Arc::new(InfoKeyObserver::new());
    let rec = prepare_advice_with_shared_and_lazy(
      &program,
      &advice,
      None,
      None,
      Some(info_obs),
    )
    .unwrap()
    .execute(IXVM_ENTRY, args.clone())
    .unwrap();
    assert!(rec.output.is_empty());

    // Path 4: legacy HintEntry slice via prepare().
    let entries = vec![
      HintEntry {
        channel: "ixvm.io.claim".into(),
        key_type: words8.clone(),
        key: claim_digest.to_vec(),
        r#type: pair.clone(),
        output: vec![0, 3],
      },
      HintEntry {
        channel: io::READ_CHANNEL.into(),
        key_type: pair.clone(),
        key: vec![0, 0],
        r#type: Type::Field,
        output: vec![0xDE],
      },
      HintEntry {
        channel: io::READ_CHANNEL.into(),
        key_type: pair.clone(),
        key: vec![0, 1],
        r#type: Type::Field,
        output: vec![0xAD],
      },
      HintEntry {
        channel: io::READ_CHANNEL.into(),
        key_type: pair.clone(),
        key: vec![0, 2],
        r#type: Type::Field,
        output: vec![0xBE],
      },
      HintEntry {
        channel: "ixvm.io.info".into(),
        key_type: addr_key.clone(),
        key: std::iter::once(2).chain(addr_key_u64s(&addr_c0)).collect(),
        r#type: pair.clone(),
        output: vec![0, 3],
      },
      HintEntry {
        channel: "ixvm.io.info".into(),
        key_type: addr_key.clone(),
        key: std::iter::once(2).chain(addr_key_u64s(&addr_c1)).collect(),
        r#type: pair.clone(),
        output: vec![3, 2],
      },
      HintEntry {
        channel: "ixvm.io.info".into(),
        key_type: addr_key.clone(),
        key: std::iter::once(6).chain(addr_key_u64s(&addr_role)).collect(),
        r#type: pair.clone(),
        output: vec![0, 4],
      },
      HintEntry {
        channel: io::READ_CHANNEL.into(),
        key_type: pair.clone(),
        key: vec![2, 3],
        r#type: Type::Field,
        output: vec![0xAB],
      },
      HintEntry {
        channel: io::READ_CHANNEL.into(),
        key_type: pair.clone(),
        key: vec![2, 4],
        r#type: Type::Field,
        output: vec![0xCD],
      },
      HintEntry {
        channel: io::READ_CHANNEL.into(),
        key_type: pair.clone(),
        key: vec![6, 0],
        r#type: Type::Field,
        output: vec![0xE8],
      },
      HintEntry {
        channel: "ixvm.io.tag".into(),
        key_type: addr_key.clone(),
        key: std::iter::once(3).chain(addr_key_u64s(&addr_t0)).collect(),
        r#type: Type::Field,
        output: vec![301],
      },
      HintEntry {
        channel: "ixvm.io.tag".into(),
        key_type: addr_key,
        key: std::iter::once(3).chain(addr_key_u64s(&addr_t1)).collect(),
        r#type: Type::Field,
        output: vec![0xFFFF_FFFF],
      },
    ];
    let rec =
      prepare(&program, &entries).unwrap().execute(IXVM_ENTRY, args).unwrap();
    assert!(rec.output.is_empty());
  }

  #[test]
  fn params_channels_fail_closed_on_missing_and_out_of_bounds() {
    let pair = Type::Tuple { items: vec![Type::Field; 2] };
    let words8 = Type::Tuple { items: vec![Type::Field; 8] };
    let bytes32 = Type::Tuple { items: vec![Type::Field; 32] };
    let addr = addr_from_seed(7);

    let no_claim_streams = Streams(vec![
      Stream { channel: 2, key: addr_key_u64s(&addr), values: vec![1, 2] },
      Stream { channel: 3, key: addr_key_u64s(&addr), values: vec![9] },
    ]);

    // Missing channel 0 fails lazily on claim_len query.
    let prog = probe_single_hint(
      PARAMS_CLAIM_LEN_CHANNEL,
      Type::Field,
      Type::Field,
      &[0],
      1,
    );
    let err = prepare_streams(&prog, &no_claim_streams)
      .unwrap()
      .execute(IXVM_ENTRY, vec![])
      .unwrap_err()
      .to_string();
    assert!(err.contains("missing hint data"), "unexpected error: {err}");

    // Non-zero key to claim_len fails closed even when channel 0 exists.
    let with_claim_streams = Streams(vec![
      Stream { channel: 0, key: vec![0; 8], values: vec![1] },
      Stream { channel: 2, key: addr_key_u64s(&addr), values: vec![1, 2] },
      Stream { channel: 3, key: addr_key_u64s(&addr), values: vec![9] },
    ]);
    let prog = probe_single_hint(
      PARAMS_CLAIM_LEN_CHANNEL,
      Type::Field,
      Type::Field,
      &[1],
      1,
    );
    let err = prepare_streams(&prog, &with_claim_streams)
      .unwrap()
      .execute(IXVM_ENTRY, vec![])
      .unwrap_err()
      .to_string();
    assert!(err.contains("missing hint data"), "unexpected error: {err}");

    // Non-zero channel-0 offset fails closed on claim_len query.
    let nonzero_off_entries = vec![HintEntry {
      channel: "ixvm.io.claim".into(),
      key_type: words8.clone(),
      key: vec![0; 8],
      r#type: pair.clone(),
      output: vec![4, 1],
    }];
    let prog = probe_single_hint(
      PARAMS_CLAIM_LEN_CHANNEL,
      Type::Field,
      Type::Field,
      &[0],
      1,
    );
    let err = prepare(&prog, &nonzero_off_entries)
      .unwrap()
      .execute(IXVM_ENTRY, vec![])
      .unwrap_err()
      .to_string();
    assert!(err.contains("offset 0"), "unexpected error: {err}");

    // Unknown channels on count, span (including ch3!), and tagkey (ch2!).
    for ch in [0u64, 5, 8] {
      let prog = probe_single_hint(
        PARAMS_COUNT_CHANNEL,
        Type::Field,
        Type::Field,
        &[ch],
        1,
      );
      let err = prepare_streams(&prog, &with_claim_streams)
        .unwrap()
        .execute(IXVM_ENTRY, vec![])
        .unwrap_err()
        .to_string();
      assert!(err.contains("missing hint data"), "ch {ch}: {err}");
    }

    for (channel, out_ty, width, key_vals) in [
      (PARAMS_KEY_CHANNEL, words8.clone(), 8, [5u64, 0]),
      (PARAMS_KEY_CHANNEL, words8, 8, [2, 1]),
      (PARAMS_SPAN_CHANNEL, pair.clone(), 2, [3, 0]),
      (PARAMS_SPAN_CHANNEL, pair.clone(), 2, [2, 1]),
      (PARAMS_TAGKEY_CHANNEL, bytes32.clone(), 32, [2, 0]),
      (PARAMS_TAGKEY_CHANNEL, bytes32, 32, [3, 1]),
    ] {
      let prog =
        probe_single_hint(channel, pair.clone(), out_ty, &key_vals, width);
      let err = prepare_streams(&prog, &with_claim_streams)
        .unwrap()
        .execute(IXVM_ENTRY, vec![])
        .unwrap_err()
        .to_string();
      assert!(
        err.contains("missing hint data"),
        "{channel} {key_vals:?}: {err}"
      );
    }
  }

  fn dummy_program(
    entries: &[(&str, usize, bool, Option<IoType>)],
  ) -> CheckedProgram<NativeField<Val>> {
    let mut functions = Vec::new();
    let mut entry_decls = Vec::new();
    for (idx, &(name, arity, returns_field, ref output)) in
      entries.iter().enumerate()
    {
      let (result, code) = if returns_field {
        (
          Type::Field,
          vec![
            Instruction::Literal { dest: arity, value: 1 },
            Instruction::Ret { value: vec![arity] },
          ],
        )
      } else {
        (
          Type::Tuple { items: vec![] },
          vec![Instruction::Ret { value: vec![] }],
        )
      };
      functions.push(Function {
        name: name.into(),
        params: vec![Type::Field; arity],
        result,
        registers: arity + usize::from(returns_field),
        code,
      });
      entry_decls.push(Entry {
        name: name.into(),
        function: idx,
        inputs: vec![IoType::Field; arity],
        output: output.clone(),
      });
    }
    Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      functions,
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: entry_decls,
    }
    .check_field::<Val>()
    .unwrap()
  }

  #[test]
  fn entry_resolution_supports_canonical_and_unaliased_params_entry() {
    let unit = Some(IoType::Tuple { items: vec![] });

    let canonical_none = dummy_program(&[(IXVM_ENTRY, 8, false, None)]);
    assert_eq!(resolve_entry(&canonical_none).unwrap(), IXVM_ENTRY);
    assert_eq!(
      resolve_invocation_entry(&canonical_none, IXVM_ENTRY).unwrap(),
      IXVM_ENTRY
    );
    assert_eq!(
      resolve_invocation_entry(&canonical_none, PARAMS_ENTRY).unwrap(),
      IXVM_ENTRY
    );

    let canonical_unit = dummy_program(&[(IXVM_ENTRY, 8, false, unit.clone())]);
    assert_eq!(resolve_entry(&canonical_unit).unwrap(), IXVM_ENTRY);

    let unaliased = dummy_program(&[(PARAMS_ENTRY, 8, false, unit.clone())]);
    assert_eq!(resolve_entry(&unaliased).unwrap(), PARAMS_ENTRY);
    assert_eq!(
      resolve_invocation_entry(&unaliased, IXVM_ENTRY).unwrap(),
      PARAMS_ENTRY
    );
    assert_eq!(
      resolve_invocation_entry(&unaliased, PARAMS_ENTRY).unwrap(),
      PARAMS_ENTRY
    );

    let both = dummy_program(&[
      (PARAMS_ENTRY, 8, false, unit.clone()),
      (IXVM_ENTRY, 8, false, unit.clone()),
    ]);
    assert_eq!(resolve_entry(&both).unwrap(), IXVM_ENTRY);

    let wrong_arity = dummy_program(&[(IXVM_ENTRY, 3, false, None)]);
    assert!(resolve_entry(&wrong_arity).is_err());

    let wrong_return =
      dummy_program(&[(PARAMS_ENTRY, 8, true, Some(IoType::Field))]);
    assert!(resolve_entry(&wrong_return).is_err());

    let other = dummy_program(&[("Other::helper", 2, false, unit)]);
    assert!(resolve_entry(&other).is_err());
    assert_eq!(
      resolve_invocation_entry(&other, "Other::helper").unwrap(),
      "Other::helper"
    );
    assert!(resolve_invocation_entry(&other, "Missing::fn").is_err());
    assert!(resolve_invocation_entry(&other, IXVM_ENTRY).is_err());
  }
}

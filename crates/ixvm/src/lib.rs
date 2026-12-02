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
pub mod pin;

pub use io::{
  PARAMS_CLAIM_LEN_CHANNEL, PARAMS_COUNT_CHANNEL, PARAMS_KEY_CHANNEL,
  PARAMS_SPAN_CHANNEL, PARAMS_TAGKEY_CHANNEL,
};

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
    program.field(),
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

fn bind_stream_metadata<B: FieldBackend>(
  field: B,
  arenas: &impl StreamAdvice<B>,
  needed_assumed: Option<Arc<HashSet<[u8; 32]>>>,
  info_observer: Option<Arc<InfoKeyObserver>>,
  channels: &mut HintChannels<B::Element>,
) -> Result<Vec<HintEntry>, String> {
  use aiur::bytecode::Type;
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
  io::register_params(
    field,
    &claim_entries,
    &info_entries,
    &tag_entries,
    channels,
  )?;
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
    bind_stream_metadata(program.field(), arenas, None, None, &mut channels)?;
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
    program.field(),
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
  let hints = if std::env::var_os("AIUR_IXVM_DATA_HINTS").is_some() {
    program.prepare_hints(entries)?
  } else {
    let mut channels = HintChannels::new();
    aiur::library::u32::register(&mut channels, program.field())?;
    aiur::library::u64::register(&mut channels, program.field())?;
    aiur::library::ixcc::register(&mut channels, program.field())?;
    // Metadata remains keyed by address. Dense byte arenas are captured by
    // the bound read closure, shared by execution and witness replay.
    let vector_io = std::env::var_os("AIUR_IXVM_DATA_IO").is_none()
      && io::register(program.field(), entries, &mut channels)?;
    if !entries.iter().any(|e| io::is_params_channel(&e.channel)) {
      io::register_params(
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
  let (hints, guess_channels, tamper_hits) =
    if std::env::var_os("AIUR_IXVM_DATA_HINTS").is_some() {
      (program.prepare_hints(entries)?, Vec::new(), None)
    } else {
      let mut channels = HintChannels::new();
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
      if !entries.iter().any(|e| io::is_params_channel(&e.channel)) {
        io::register_params(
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
    bytecode::{Entry, Function, Instruction, Type, VERSION},
    field::NativeField,
    value::IoType,
  };
  use multi_stark::types::Val;

  const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;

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

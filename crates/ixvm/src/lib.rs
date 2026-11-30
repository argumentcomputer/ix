//! IxVM-specific host advice. The Aiur runtime knows no scalar operations or
//! field-specific hint algorithms; these are supplied by the embedding program.
use aiur::{
  artifact::{self, Digest, EXECUTION_MAGIC, ExecutionPackage, PACKAGE_MAGIC, Package},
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
  path::Path,
  sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
  },
};

#[cfg(feature = "stark")]
pub mod fft;
pub mod fixture;
mod io;
pub mod pin;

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
  let mut channels = HintChannels::new();
  aiur::library::u32::register(&mut channels, program.field())?;
  aiur::library::u64::register(&mut channels, program.field())?;
  aiur::library::ixcc::register(&mut channels, program.field())?;
  advice.register_read::<1>(io::READ_CHANNEL, true, &mut channels)?;
  if let Some(shared) = shared_advice {
    shared.register_into(&mut channels, None)?;
  }
  let data = stream_metadata(advice)?;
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
      aiur::library::ixcc::register_divmod64_with(channels, field, move |x, y| {
        counter.fetch_add(1, Ordering::Relaxed);
        answer(x, y)
      })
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

fn stream_metadata<B: FieldBackend>(
  arenas: &impl StreamAdvice<B>,
) -> Result<Vec<HintEntry>, String> {
  use aiur::bytecode::Type;
  let address = Type::Tuple { items: vec![Type::Field; 32] };
  let address_key = Type::Tuple { items: vec![Type::Field, address] };
  let mut data = arenas.metadata(
    "ixvm.io.info",
    &address_key,
    None,
    |channel, _| [1, 2, 4, 6, 7].contains(&channel),
    false,
  )?;
  data.extend(arenas.metadata(
    "ixvm.io.claim",
    &Type::Tuple { items: vec![Type::Field; 8] },
    Some(0),
    |channel, _| channel == 0,
    false,
  )?);
  data.extend(arenas.metadata(
    "ixvm.io.tag",
    &address_key,
    None,
    |channel, _| channel == 3,
    true,
  )?);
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
  let data = stream_metadata(arenas)?;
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
  let data = stream_metadata(arenas)?;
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
    let data: Vec<_> = entries
      .iter()
      .filter(|e| {
        e.channel != "bytes_le" && !(vector_io && e.channel == io::READ_CHANNEL)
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
      let (guess_channels, tamper_hits) =
        register_guess_channels(&mut channels, program, config)?;
      let data: Vec<_> = entries
        .iter()
        .filter(|e| {
          e.channel != "bytes_le"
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

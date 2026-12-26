//! Advice for programs lowered from IxCC's first-order IR (Lean package
//! `IxCCAiur`, `IxCCAiur/IxCCAiur/Lower.lean` and `GuessLower.lean`):
//!
//! 1. `ixcc.divmod`: quotient and remainder `(x / y, x % y)` on fields below
//!    `2^56`. The lowered program range-checks both words and asserts
//!    `q * y + r = x` and `r < y`.
//! 2. `ixcc.divmod64`: quotient and remainder `(x / y, x % y)` on 64-bit words
//!    passed as little-endian bytes (`([U8; 8], [U8; 8])`) and returned as
//!    32-bit halves `(q_lo, q_hi, r_lo, r_hi)`. The lowered program checks
//!    `q * y + r = x` without overflow and `r < y` on the words.
//! 3. `ixcc.guess.<fn>`: universal Tier-2 `guess` host advice channel. Given
//!    the unmodified pre-guess advice package (`--advice ADVICE.ixa`),
//!    [`register_advice_program`] automatically scans every `"ixcc.guess.*"`
//!    hint site in the circuit program and binds each channel to the matching
//!    `Prog::<fn>` (or `Prog::<fn>_advice`) entrypoint in the advice program,
//!    with zero per-function hardcoding. Every answer is memoized per key so
//!    execution and witness-generation replay are identical and fast; the
//!    circuit itself enforces U4 bounds and runs the verified checker `c`.
use crate::{
  bytecode::{CheckedProgram, Instruction, Type},
  field::FieldBackend,
  hints::{HintChannels, OwnedPreparedHints},
  host::DirectHintKind,
  maps::MapOverrides,
};
use rustc_hash::{FxHashMap, FxHasher};
use std::{
  collections::BTreeMap,
  hash::{Hash, Hasher},
  sync::{
    Arc, RwLock,
    atomic::{AtomicUsize, Ordering},
  },
};

const ADVICE_CACHE_SHARDS: usize = 16;

/// Maximum memoized entries retained per shard of the 16-shard `"ixcc.guess.*"`
/// advice cache (`16 * 16_384 = 262_144` entries per channel). When a shard
/// reaches this cap and receives a new key, it is cleared before inserting so
/// memory cannot grow unbounded on high-cardinality `@[circuit_guess]`
/// workloads (e.g. BLS12-381).
pub const MAX_CACHE_ENTRIES_PER_SHARD: usize = 16_384;

type AdviceCacheShard<F> = RwLock<FxHashMap<Vec<F>, Vec<F>>>;

#[inline]
#[allow(clippy::cast_possible_truncation)]
fn advice_cache_shard<F: Hash>(key: &[F]) -> usize {
  let mut hasher = FxHasher::default();
  key.hash(&mut hasher);
  (hasher.finish() as usize) & (ADVICE_CACHE_SHARDS - 1)
}

fn insert_bounded_cache_entry<F: Eq + Hash>(
  map: &mut FxHashMap<Vec<F>, Vec<F>>,
  key: Vec<F>,
  value: Vec<F>,
  max_entries: usize,
) {
  if max_entries == 0 || map.contains_key(&key) {
    return;
  }
  if map.len() >= max_entries {
    map.clear();
  }
  map.insert(key, value);
}

pub const DIVMOD: &str = "ixcc.divmod";
pub const DIVMOD64: &str = "ixcc.divmod64";

/// Channel prefix for Tier-2 `guess` advice (`IxCCAiur.GuessLower`).
pub const GUESS_PREFIX: &str = "ixcc.guess.";

/// Both division channels (`ixcc.divmod` and `ixcc.divmod64`), with the
/// honest answers.
pub fn register<B: FieldBackend>(
  channels: &mut HintChannels<B::Element>,
  field: B,
) -> Result<(), String> {
  register_divmod(channels, field)?;
  register_divmod64(channels, field)
}

/// `(x / y, x % y)` with Lean's conventions at `y = 0` (quotient `0`,
/// remainder `x`), as the Lean provider answers
/// (`IxCC.AiurBackend.Hints.dispatcher`).
#[inline(always)]
pub fn divmod_u64(x: u64, y: u64) -> (u64, u64) {
  (x.checked_div(y).unwrap_or(0), x.checked_rem(y).unwrap_or(x))
}

/// `ixcc.divmod`: `(x, y) -> (x / y, x % y)` on canonical values that fit in a
/// `u64`.
pub fn register_divmod<B: FieldBackend>(
  channels: &mut HintChannels<B::Element>,
  field: B,
) -> Result<(), String> {
  let pair = Type::Tuple { items: vec![Type::Field; 2] };
  channels.insert_direct_fixed::<2, 2>(
    DIVMOD,
    pair.clone(),
    pair,
    DirectHintKind::IxccDivMod,
    move |input| {
      let x = field.try_to_u64(input[0])?;
      let y = field.try_to_u64(input[1])?;
      let (q, r) = divmod_u64(x, y);
      Ok([field.from_u64(q), field.from_u64(r)])
    },
  )
}

/// Honest `ixcc.divmod64` using the direct interpreter/trace fast path.
pub fn register_divmod64<B: FieldBackend>(
  channels: &mut HintChannels<B::Element>,
  field: B,
) -> Result<(), String> {
  let word = Type::Tuple { items: vec![Type::Field; 8] };
  let key = Type::Tuple { items: vec![word.clone(), word] };
  let output = Type::Tuple { items: vec![Type::Field; 4] };
  channels.insert_direct_fixed::<16, 4>(
    DIVMOD64,
    key,
    output,
    DirectHintKind::IxccDivMod64,
    move |input| {
      let x = word_le(field, &input[..8])?;
      let y = word_le(field, &input[8..])?;
      let (q, r) = divmod_u64(x, y);
      Ok(
        [q & 0xffff_ffff, q >> 32, r & 0xffff_ffff, r >> 32]
          .map(|half| field.from_u64(half)),
      )
    },
  )
}

/// `ixcc.divmod64` with the answer `answer(x, y) = (q, r)`: the key is the two
/// words' little-endian bytes (`([U8; 8], [U8; 8])`), the output `q` and `r`
/// as 32-bit halves, low half first. `answer` is `divmod_u64` for the honest
/// provider; a test can register a wrong one.
pub fn register_divmod64_with<B: FieldBackend>(
  channels: &mut HintChannels<B::Element>,
  field: B,
  answer: impl Fn(u64, u64) -> (u64, u64) + Send + Sync + 'static,
) -> Result<(), String> {
  let word = Type::Tuple { items: vec![Type::Field; 8] };
  let key = Type::Tuple { items: vec![word.clone(), word] };
  let output = Type::Tuple { items: vec![Type::Field; 4] };
  channels.insert_fixed::<16, 4>(DIVMOD64, key, output, move |input| {
    let x = word_le(field, &input[..8])?;
    let y = word_le(field, &input[8..])?;
    let (q, r) = answer(x, y);
    Ok(
      [q & 0xffff_ffff, q >> 32, r & 0xffff_ffff, r >> 32]
        .map(|half| field.from_u64(half)),
    )
  })
}

/// The word whose little-endian bytes are `bytes`, each below `256`.
fn word_le<B: FieldBackend>(
  field: B,
  bytes: &[B::Element],
) -> Result<u64, String> {
  let mut word = 0u64;
  for (index, byte) in bytes.iter().enumerate() {
    let byte = field.try_to_u64(*byte)?;
    if byte >= 256 {
      return Err(format!(
        "{DIVMOD64}: key byte {index} is {byte}, not below 256"
      ));
    }
    word |= byte << (8 * index);
  }
  Ok(word)
}

/// Scan `main_program` for all distinct `"ixcc.guess.*"` hint channels and
/// verify that repeated sites for the same channel agree on `(key_type, r#type)`.
pub fn collect_guess_channels<B: FieldBackend>(
  main_program: &CheckedProgram<B>,
) -> Result<BTreeMap<String, (Type, Type)>, String> {
  let mut found: BTreeMap<String, (Type, Type)> = BTreeMap::new();
  for function in &main_program.program().functions {
    for op in &function.code {
      let Instruction::Hint { channel, key_type, r#type, .. } = op else {
        continue;
      };
      if !channel.starts_with(GUESS_PREFIX) {
        continue;
      }
      if let Some((prev_key, prev_out)) = found.get(channel) {
        if prev_key != key_type || prev_out != r#type {
          return Err(format!(
            "inconsistent hint signature for channel {channel:?}"
          ));
        }
      } else {
        found.insert(channel.clone(), (key_type.clone(), r#type.clone()));
      }
    }
  }
  Ok(found)
}

#[derive(Clone)]
struct PreparedGuessChannel {
  channel: String,
  key_type: Type,
  output_type: Type,
  entry_name: String,
}

/// Pre-checked, pre-dispatched `"ixcc.guess.*"` advice program ready to bind
/// cheaply into any number of per-shard [`HintChannels`] (across threads)
/// without re-checking or re-preparing the advice bytecode.
pub struct PreparedAdviceProgram<B: FieldBackend> {
  field: B,
  prepared: Option<Arc<OwnedPreparedHints<B>>>,
  channels: Vec<PreparedGuessChannel>,
}

impl<B: FieldBackend> Clone for PreparedAdviceProgram<B> {
  fn clone(&self) -> Self {
    Self {
      field: self.field,
      prepared: self.prepared.clone(),
      channels: self.channels.clone(),
    }
  }
}

impl<B: FieldBackend> PreparedAdviceProgram<B> {
  /// Check `advice_program` against `main_program`, resolve every
  /// `"ixcc.guess.*"` channel entrypoint, and prepare the advice hints and
  /// dispatch table once.
  pub fn prepare(
    main_program: &CheckedProgram<B>,
    advice_program: CheckedProgram<B>,
  ) -> Result<Self, String> {
    let field = main_program.field();
    if advice_program.field().modulus() != field.modulus() {
      return Err("advice program field modulus mismatch".into());
    }
    let guess_channels = collect_guess_channels(main_program)?;
    if guess_channels.is_empty() {
      return Ok(Self { field, prepared: None, channels: Vec::new() });
    }

    let mut resolved = Vec::with_capacity(guess_channels.len());
    for (channel, (key_type, output_type)) in guess_channels {
      let fn_name = channel
        .strip_prefix(GUESS_PREFIX)
        .ok_or_else(|| format!("invalid guess channel {channel:?}"))?;
      let adapter = format!("Prog::{fn_name}_advice");
      let direct = format!("Prog::{fn_name}");
      let entry_name = if advice_program.entry(&adapter).is_ok() {
        adapter
      } else if advice_program.entry(&direct).is_ok() {
        direct
      } else {
        return Err(format!(
          "advice program missing entrypoint for guess channel {channel:?} \
           (expected {direct:?} or {adapter:?})"
        ));
      };
      resolved.push(PreparedGuessChannel {
        channel,
        key_type,
        output_type,
        entry_name,
      });
    }

    let mut base_channels = HintChannels::new();
    crate::library::u32::register(&mut base_channels, field)?;
    crate::library::u64::register(&mut base_channels, field)?;
    register(&mut base_channels, field)?;
    let mut maps = MapOverrides::new();
    crate::library::u8::register_maps(&advice_program, &mut maps)?;

    let advice_program = Arc::new(advice_program);
    // Prepare bindings, U8 map overrides, and dispatch table ONCE up front so
    // cache misses and multi-shard executions never rebuild `PreparedHints` /
    // `DispatchProgram`.
    let prepared = Arc::new(OwnedPreparedHints::prepare(
      advice_program,
      &[],
      &base_channels,
      Some(&maps),
    )?);
    Ok(Self { field, prepared: Some(prepared), channels: resolved })
  }

  /// Names of the bound `"ixcc.guess.*"` channels.
  pub fn channel_names(&self) -> Vec<String> {
    self.channels.iter().map(|c| c.channel.clone()).collect()
  }

  /// Bind all resolved `"ixcc.guess.*"` channels into `channels`, sharing the
  /// pre-prepared advice executor with a fresh per-execution memoization cache
  /// capped at [`MAX_CACHE_ENTRIES_PER_SHARD`] entries per shard.
  pub fn register_into(
    &self,
    channels: &mut HintChannels<B::Element>,
    tamper_channel: Option<&str>,
  ) -> Result<(Vec<String>, Arc<AtomicUsize>), String> {
    self.register_into_with_cap(
      channels,
      tamper_channel,
      MAX_CACHE_ENTRIES_PER_SHARD,
    )
  }

  fn register_into_with_cap(
    &self,
    channels: &mut HintChannels<B::Element>,
    tamper_channel: Option<&str>,
    max_entries_per_shard: usize,
  ) -> Result<(Vec<String>, Arc<AtomicUsize>), String> {
    let tamper_hits = Arc::new(AtomicUsize::new(0));
    if let Some(target) = tamper_channel
      && !self.channels.iter().any(|c| c.channel == target)
    {
      return Err(format!(
        "cannot tamper channel {target:?}: not referenced by circuit program"
      ));
    }
    let Some(prepared_advice) = &self.prepared else {
      return Ok((Vec::new(), tamper_hits));
    };

    let field = self.field;
    let mut registered = Vec::with_capacity(self.channels.len());
    for spec in &self.channels {
      let advice = Arc::clone(prepared_advice);
      let cache: Arc<[AdviceCacheShard<B::Element>; ADVICE_CACHE_SHARDS]> =
        Arc::new(std::array::from_fn(|_| RwLock::new(FxHashMap::default())));
      let should_tamper = tamper_channel == Some(spec.channel.as_str());
      let hits = Arc::clone(&tamper_hits);
      let channel_label = spec.channel.clone();
      let entry_name = spec.entry_name.clone();

      channels.insert(
        spec.channel.clone(),
        spec.key_type.clone(),
        spec.output_type.clone(),
        move |key, output| {
          if should_tamper {
            hits.fetch_add(1, Ordering::Relaxed);
          }
          let shard = &cache[advice_cache_shard(key)];
          {
            let guard = shard.read().map_err(|e| {
              format!("advice cache poisoned on {channel_label}: {e}")
            })?;
            if let Some(cached) = guard.get(key) {
              if cached.len() != output.len() {
                return Err(format!(
                  "advice width mismatch on {channel_label}: got {}, expected {}",
                  cached.len(),
                  output.len()
                ));
              }
              output.copy_from_slice(cached);
              return Ok(());
            }
          }

          let mut answer = advice
            .execute_advice_only(&entry_name, key.to_vec())
            .map_err(|e| e.to_string())?;
          if answer.len() != output.len() {
            return Err(format!(
              "advice entrypoint {entry_name:?} returned {} words, expected {}",
              answer.len(),
              output.len()
            ));
          }
          if should_tamper && let Some(word) = answer.last_mut() {
            // Perturb the last payload word (+1 mod p) so enum tags remain valid
            // while the mathematical witness fails the circuit's verified checker.
            *word = field.add(*word, field.one());
          }
          output.copy_from_slice(&answer);
          {
            let mut guard = shard.write().map_err(|e| {
              format!("advice cache poisoned on {channel_label}: {e}")
            })?;
            insert_bounded_cache_entry(
              &mut guard,
              key.to_vec(),
              answer,
              max_entries_per_shard,
            );
          }
          Ok(())
        },
      )?;
      registered.push(spec.channel.clone());
    }

    Ok((registered, tamper_hits))
  }
}

fn register_advice_program_inner<B: FieldBackend>(
  channels: &mut HintChannels<B::Element>,
  main_program: &CheckedProgram<B>,
  advice_program: CheckedProgram<B>,
  tamper_channel: Option<&str>,
) -> Result<(Vec<String>, Arc<AtomicUsize>), String> {
  PreparedAdviceProgram::prepare(main_program, advice_program)?
    .register_into(channels, tamper_channel)
}

/// Automatically discover every `"ixcc.guess.<fn>"` hint channel in
/// `main_program` and bind it to the matching `Prog::<fn>` (or
/// `Prog::<fn>_advice`) entrypoint in the unmodified pre-guess
/// `advice_program`. Returns the sorted list of registered channel names.
pub fn register_advice_program<B: FieldBackend>(
  channels: &mut HintChannels<B::Element>,
  main_program: &CheckedProgram<B>,
  advice_program: CheckedProgram<B>,
) -> Result<Vec<String>, String> {
  register_advice_program_inner(channels, main_program, advice_program, None)
    .map(|(registered, _)| registered)
}

/// Like [`register_advice_program`], but deterministically corrupts the
/// returned witness for `tamper_channel` (`+1 mod p` on the last word) for
/// negative-control testing that the circuit rejects wrong advice.
/// Returns `(registered_channels, tampered_call_counter)`.
pub fn register_tampered_advice_program<B: FieldBackend>(
  channels: &mut HintChannels<B::Element>,
  main_program: &CheckedProgram<B>,
  advice_program: CheckedProgram<B>,
  tamper_channel: &str,
) -> Result<(Vec<String>, Arc<AtomicUsize>), String> {
  register_advice_program_inner(
    channels,
    main_program,
    advice_program,
    Some(tamper_channel),
  )
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::{
    bytecode::{Binary, Entry, Function, Program, VERSION},
    field::PrimeField,
    value::IoType,
  };

  const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;

  fn sample_guess_and_advice()
  -> (CheckedProgram<PrimeField>, CheckedProgram<PrimeField>) {
    // Main circuit: hints y = x + 7 on "ixcc.guess.f1", checks y == x + 7, returns y.
    let main_prog = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      functions: vec![Function {
        name: "Prog::main0".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 4,
        code: vec![
          Instruction::Hint {
            channel: "ixcc.guess.f1".into(),
            r#type: Type::Field,
            key_type: Type::Field,
            key: vec![0],
            dest: vec![1],
          },
          Instruction::Literal { dest: 2, value: 7 },
          Instruction::Binary {
            dest: 3,
            operator: Binary::Add,
            left: 0,
            right: 2,
          },
          Instruction::AssertEq {
            left: vec![1],
            right: vec![3],
            message: Some("guess checker mismatch".into()),
            runtime_check: true,
          },
          Instruction::Ret { value: vec![1] },
        ],
        is_mutable: false,
        no_memoize: false,
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "Prog::main0".into(),
        function: 0,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    };
    // Advice program: computes f1(x) = x + 7.
    let advice_prog = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      functions: vec![Function {
        name: "Prog::f1".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 3,
        code: vec![
          Instruction::Literal { dest: 1, value: 7 },
          Instruction::Binary {
            dest: 2,
            operator: Binary::Add,
            left: 0,
            right: 1,
          },
          Instruction::Ret { value: vec![2] },
        ],
        is_mutable: false,
        no_memoize: false,
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "Prog::f1".into(),
        function: 0,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    };
    (main_prog.check().unwrap(), advice_prog.check().unwrap())
  }

  #[test]
  fn universal_advice_executes_and_rejects_tampered_hint() {
    let (main_prog, advice_prog) = sample_guess_and_advice();
    let mut channels = HintChannels::new();
    let registered =
      register_advice_program(&mut channels, &main_prog, advice_prog).unwrap();
    assert_eq!(registered, vec!["ixcc.guess.f1".to_string()]);
    let hints = main_prog.prepare_hint_channels(&[], &channels).unwrap();
    let rec = hints.execute("Prog::main0", vec![35]).unwrap();
    assert_eq!(rec.output, vec![42]);

    // Tampered advice (+1 mod p) must fail the circuit assertion!
    let (main_prog2, advice_prog2) = sample_guess_and_advice();
    let mut bad_channels = HintChannels::new();
    let (_, hits) = register_tampered_advice_program(
      &mut bad_channels,
      &main_prog2,
      advice_prog2,
      "ixcc.guess.f1",
    )
    .unwrap();
    let bad_hints =
      main_prog2.prepare_hint_channels(&[], &bad_channels).unwrap();
    let err =
      bad_hints.execute("Prog::main0", vec![35]).unwrap_err().to_string();
    assert!(hits.load(Ordering::Relaxed) > 0);
    assert!(
      err.contains("guess checker mismatch") || err.contains("assert"),
      "unexpected error: {err}"
    );
  }

  fn sample_divmod64_program() -> CheckedProgram<PrimeField> {
    let word = Type::Tuple { items: vec![Type::Field; 8] };
    let key_type = Type::Tuple { items: vec![word.clone(), word] };
    let out_type = Type::Tuple { items: vec![Type::Field; 4] };
    let prog = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      functions: vec![Function {
        name: "Prog::dm64".into(),
        params: vec![key_type.clone()],
        result: out_type.clone(),
        registers: 20,
        code: vec![
          Instruction::Hint {
            channel: DIVMOD64.into(),
            r#type: out_type,
            key_type,
            key: (0..16).collect(),
            dest: vec![16, 17, 18, 19],
          },
          Instruction::Ret { value: vec![16, 17, 18, 19] },
        ],
        is_mutable: false,
        no_memoize: false,
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "Prog::dm64".into(),
        function: 0,
        inputs: vec![IoType::Tuple {
          items: vec![
            IoType::Array { element: Box::new(IoType::Field), length: 8 },
            IoType::Array { element: Box::new(IoType::Field), length: 8 },
          ],
        }],
        output: Some(IoType::Tuple { items: vec![IoType::Field; 4] }),
      }],
    };
    prog.check().unwrap()
  }

  fn u64_le_fields(x: u64) -> Vec<u64> {
    x.to_le_bytes().into_iter().map(u64::from).collect()
  }

  #[test]
  fn divmod64_honest_full_64bit_zero_divisor_and_custom_lie() {
    let prog = sample_divmod64_program();
    let field = prog.field();
    let mut channels = HintChannels::new();
    register(&mut channels, field).unwrap();
    let hints = prog.prepare_hint_channels(&[], &channels).unwrap();

    // Full 64-bit operands (>= 2^56): u64::MAX / 0x0001_0000_0000_0003
    let x: u64 = u64::MAX;
    let y: u64 = 0x0001_0000_0000_0003;
    let mut args = u64_le_fields(x);
    args.extend(u64_le_fields(y));
    let rec = hints.execute("Prog::dm64", args.clone()).unwrap();
    let (q, r) = (x / y, x % y);
    assert_eq!(
      rec.output,
      vec![q & 0xffff_ffff, q >> 32, r & 0xffff_ffff, r >> 32]
    );

    // Lean convention at y = 0: quotient 0, remainder x.
    let mut args_zero = u64_le_fields(x);
    args_zero.extend(u64_le_fields(0));
    let rec0 = hints.execute("Prog::dm64", args_zero).unwrap();
    assert_eq!(rec0.output, vec![0, 0, x & 0xffff_ffff, x >> 32]);

    // Custom answer callback via register_divmod64_with.
    let mut lie_channels = HintChannels::new();
    register_divmod64_with(&mut lie_channels, field, |a, b| {
      let (q, r) = divmod_u64(a, b);
      (q.wrapping_add(1), r)
    })
    .unwrap();
    let lie_hints = prog.prepare_hint_channels(&[], &lie_channels).unwrap();
    let lie_rec = lie_hints.execute("Prog::dm64", args).unwrap();
    let q_lie = q.wrapping_add(1);
    assert_eq!(
      lie_rec.output,
      vec![q_lie & 0xffff_ffff, q_lie >> 32, r & 0xffff_ffff, r >> 32]
    );
  }

  #[test]
  fn divmod64_rejects_non_byte_key() {
    let prog = sample_divmod64_program();
    let field = prog.field();
    let mut channels = HintChannels::new();
    register(&mut channels, field).unwrap();
    let hints = prog.prepare_hint_channels(&[], &channels).unwrap();

    let mut bad_args = u64_le_fields(42);
    bad_args[3] = 256;
    bad_args.extend(u64_le_fields(7));
    let err = hints.execute("Prog::dm64", bad_args).unwrap_err().to_string();
    assert!(err.contains("not below 256"), "unexpected error: {err}");
  }

  #[test]
  fn advice_only_and_sharded_cache_match_full_execution_under_concurrency() {
    let (main_prog, advice_prog) = sample_guess_and_advice();
    let shared =
      PreparedAdviceProgram::prepare(&main_prog, advice_prog).unwrap();
    let mut channels = HintChannels::new();
    let (names, _) = shared.register_into(&mut channels, None).unwrap();
    assert_eq!(names, vec!["ixcc.guess.f1"]);
    let hints =
      Arc::new(main_prog.prepare_hint_channels(&[], &channels).unwrap());

    std::thread::scope(|scope| {
      for t in 0u64..8 {
        let hints = Arc::clone(&hints);
        scope.spawn(move || {
          for i in 0u64..64 {
            let x = (i + t * 13) % 48;
            let expected = vec![x + 7];
            let full = hints.execute("Prog::main0", vec![x]).unwrap();
            assert_eq!(full.output, expected);
            let fast =
              hints.execute_advice_only("Prog::main0", vec![x]).unwrap();
            assert_eq!(fast, expected);
          }
        });
      }
    });
  }

  #[test]
  fn bounded_cache_evicts_shard_on_overflow_and_preserves_existing_keys() {
    let mut map: FxHashMap<Vec<u64>, Vec<u64>> = FxHashMap::default();

    // Zero cap never retains entries.
    insert_bounded_cache_entry(&mut map, vec![0], vec![10], 0);
    assert!(map.is_empty());

    // Fill up to cap = 4.
    for k in 0u64..4 {
      insert_bounded_cache_entry(&mut map, vec![k], vec![k + 100], 4);
    }
    assert_eq!(map.len(), 4);

    // Re-inserting an existing key at capacity does not evict the shard.
    insert_bounded_cache_entry(&mut map, vec![2], vec![999], 4);
    assert_eq!(map.len(), 4);
    assert_eq!(
      map.get([2].as_slice()).map(Vec::as_slice),
      Some([102].as_slice())
    );

    // Inserting a new key at capacity clears the shard and inserts only it.
    insert_bounded_cache_entry(&mut map, vec![4], vec![104], 4);
    assert_eq!(map.len(), 1);
    assert_eq!(
      map.get([4].as_slice()).map(Vec::as_slice),
      Some([104].as_slice())
    );
    assert!(!map.contains_key([0].as_slice()));

    // Repeated insertions never exceed the cap.
    for k in 5u64..100 {
      insert_bounded_cache_entry(&mut map, vec![k], vec![k + 100], 4);
      assert!(map.len() <= 4);
    }
  }

  #[test]
  fn guess_cache_cap_recomputes_evicted_entries_accurately() {
    let (main_prog, advice_prog) = sample_guess_and_advice();
    let shared =
      PreparedAdviceProgram::prepare(&main_prog, advice_prog).unwrap();
    let mut channels = HintChannels::new();
    let (names, _) =
      shared.register_into_with_cap(&mut channels, None, 2).unwrap();
    assert_eq!(names, vec!["ixcc.guess.f1"]);
    let hints = main_prog.prepare_hint_channels(&[], &channels).unwrap();

    // More than 16 * 2 = 32 distinct keys forces evictions across shards;
    // re-running must recompute evicted answers identically.
    for pass in 0..2 {
      for x in 0u64..128 {
        let rec = hints.execute("Prog::main0", vec![x]).unwrap();
        assert_eq!(rec.output, vec![x + 7], "pass {pass}, x {x}");
      }
    }
  }
}

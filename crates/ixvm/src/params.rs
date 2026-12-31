//! Indexed stream metadata for the compiled IxVM parameter reader.
use aiur::{
  FxHashMap,
  bytecode::{CheckedProgram, Instruction},
  field::FieldBackend,
  hints::{HintChannels, HintEntry},
};
use std::{collections::HashSet, sync::Arc};

/// Channel 0 claim byte-length hint (`Field -> Field`, key `0`).
pub const PARAMS_CLAIM_LEN_CHANNEL: &str = "ixvm.params.claim_len";
/// Per-channel stream count hint (`Field -> Field`, key `ch ∈ {1,2,3,4,6,7}`).
pub const PARAMS_COUNT_CHANNEL: &str = "ixvm.params.count";
/// Indexed address prefix (not a public claim) packed as 8 LE `u32` words
/// (`(Field, Field) -> (Field; 8)`).
pub const PARAMS_KEY_CHANNEL: &str = "ixvm.params.key";
/// Indexed byte-stream arena span `(offset, len)` for `ch ∈ {1,2,4,6,7}`
/// (`(Field, Field) -> (Field, Field)`).
pub const PARAMS_SPAN_CHANNEL: &str = "ixvm.params.span";
/// Indexed 32-byte tag address key for `ch = 3`
/// (`(Field, Field) -> [Field; 32]`).
pub const PARAMS_TAGKEY_CHANNEL: &str = "ixvm.params.tagkey";

/// All five certified `--params-entry` ABI hint channels.
pub const ALL_PARAMS_CHANNELS: [&str; 5] = [
  PARAMS_CLAIM_LEN_CHANNEL,
  PARAMS_COUNT_CHANNEL,
  PARAMS_KEY_CHANNEL,
  PARAMS_SPAN_CHANNEL,
  PARAMS_TAGKEY_CHANNEL,
];

fn is_params_channel(channel: &str) -> bool {
  ALL_PARAMS_CHANNELS.contains(&channel)
}

/// Returns the certified `--params-entry` hint channels not referenced by
/// `program` (empty iff `program` uses the complete certified `--params-entry`
/// ABI).
pub fn missing_params_channels(
  program: &aiur::bytecode::Program,
) -> Vec<&'static str> {
  let mut present = [false; 5];
  for f in &program.functions {
    for op in &f.code {
      if let Instruction::Hint { channel, .. } = op
        && let Some(idx) =
          ALL_PARAMS_CHANNELS.iter().position(|&c| c == channel.as_str())
      {
        present[idx] = true;
      }
    }
  }
  ALL_PARAMS_CHANNELS
    .iter()
    .zip(present)
    .filter_map(|(&ch, ok)| (!ok).then_some(ch))
    .collect()
}

/// Returns whether `program` uses all five certified `--params-entry` hint
/// channels (`claim_len`, `count`, `key`, `span`, `tagkey`).
pub fn has_all_params_channels(program: &aiur::bytecode::Program) -> bool {
  missing_params_channels(program).is_empty()
}

/// Returns whether `program` queries any `ixvm.params.*` channel.
pub fn uses_params_channels<B: FieldBackend>(
  program: &CheckedProgram<B>,
) -> bool {
  used_by(program)
}

pub(super) fn used_by<B: FieldBackend>(program: &CheckedProgram<B>) -> bool {
  program.program().functions.iter().any(|f| {
    f.code.iter().any(|op| {
      matches!(op, Instruction::Hint { channel, .. } if is_params_channel(channel))
    })
  })
}

pub(super) fn register_entries<B: FieldBackend>(
  program: &CheckedProgram<B>,
  entries: &[HintEntry],
  needed_consts: Option<&HashSet<[u8; 64]>>,
  needed_blobs: Option<&HashSet<[u8; 64]>>,
  channels: &mut HintChannels<B::Element>,
) -> Result<(), String> {
  if !used_by(program) || entries.iter().any(|e| is_params_channel(&e.channel))
  {
    return Ok(());
  }
  register(
    program.field(),
    entries.iter().filter(|e| e.channel == "ixvm.io.claim"),
    entries.iter().filter(|e| e.channel == "ixvm.io.info"),
    entries.iter().filter(|e| e.channel == "ixvm.io.tag"),
    needed_consts,
    needed_blobs,
    channels,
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

fn decode_addr_u64s(words: &[u64]) -> Result<[u8; 64], String> {
  if words.len() != 64 {
    return Err("invalid 64-byte address key length".into());
  }
  let mut addr = [0u8; 64];
  for (slot, &word) in addr.iter_mut().zip(words) {
    *slot = u8::try_from(word)
      .map_err(|err| format!("non-byte address word {word}: {err}"))?;
  }
  Ok(addr)
}

fn pack_lookup_prefix<B: FieldBackend>(
  field: B,
  addr: &[u8; 64],
) -> Result<[B::Element; 8], String> {
  // ixvm.params.key returns the existing 32-byte lookup prefix.
  // The claim metadata uses all 16 words independently of this hint.
  let (chunks, _) = addr[..32].as_chunks::<4>();
  let mut out = [field.zero(); 8];
  for (slot, chunk) in out.iter_mut().zip(chunks) {
    let word = u32::from_le_bytes(*chunk);
    *slot = encode_canonical(field, u64::from(word))?;
  }
  Ok(out)
}

fn unpack_tag_key<B: FieldBackend>(
  field: B,
  addr: &[u8; 64],
) -> Result<[B::Element; 64], String> {
  let mut out = [field.zero(); 64];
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
  addr: [u8; 64],
  span: [E; 2],
}

struct ParamsData<E> {
  claim_len: Result<E, String>,
  byte_channels: [Vec<ByteStreamEntry<E>>; 5],
  tag_keys: Vec<[u8; 64]>,
}

/// Registers the five `ixvm.params.*` indexed witness-metadata hint channels
/// (`claim_len`, `count`, `key`, `span`, `tagkey`) derived from the stream
/// metadata entries for channels `0, 1, 2, 3, 4, 6, 7`.
///
/// When `needed_consts` is `Some(allowlist)`, channels `2` (constants), `3`
/// (reducibility hints), and `7` (model advice) expose only entries whose
/// 32-byte address is in `allowlist` (omitted constants appear absent to
/// `Store.absent` and are never read upfront by the compiled parameter reader).
/// When `needed_blobs` is `Some(allowlist)`, channel `4` (blobs) likewise
/// exposes only entries in `allowlist`. Channels `0`, `1`, and `6` are never
/// filtered. Every entry's signature and consistency are still validated before
/// filtering.
///
/// Missing or non-zero-offset channel-0 claim entries do not fail registration
/// (preserving legacy fixtures that never query `ixvm.params.claim_len`), but
/// fail closed if `ixvm.params.claim_len` is queried.
pub(super) fn register<'a, B: FieldBackend>(
  field: B,
  claim_entries: impl IntoIterator<Item = &'a HintEntry>,
  info_entries: impl IntoIterator<Item = &'a HintEntry>,
  tag_entries: impl IntoIterator<Item = &'a HintEntry>,
  needed_consts: Option<&HashSet<[u8; 64]>>,
  needed_blobs: Option<&HashSet<[u8; 64]>>,
  channels: &mut HintChannels<B::Element>,
) -> Result<(), String> {
  use aiur::bytecode::Type;
  let claim_key_type =
    Type::Tuple { items: vec![Type::Field; crate::CLAIM_WORDS] };
  let pair_type = Type::Tuple { items: vec![Type::Field; 2] };
  let addr64_type = Type::Tuple { items: vec![Type::Field; 64] };
  let addr_key_type =
    Type::Tuple { items: vec![Type::Field, addr64_type.clone()] };

  let mut seen_claims: FxHashMap<[u64; crate::CLAIM_WORDS], [u64; 2]> =
    FxHashMap::default();
  let mut claim_spans: Vec<(u64, B::Element)> = Vec::new();
  for entry in claim_entries {
    if entry.key_type != claim_key_type
      || entry.r#type != pair_type
      || entry.key.len() != crate::CLAIM_WORDS
      || entry.key.iter().any(|&word| word > u64::from(u32::MAX))
      || entry.output.len() != 2
    {
      return Err("invalid ixvm.io.claim hint entry signature".into());
    }
    field.decode(&entry.key)?;
    let decoded_out = field.decode(&entry.output)?;
    let key_arr: [u64; crate::CLAIM_WORDS] =
      std::array::from_fn(|i| entry.key[i]);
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
  let mut seen_info: FxHashMap<(u64, [u8; 64]), [u64; 2]> =
    FxHashMap::default();
  for entry in info_entries {
    if entry.key_type != addr_key_type
      || entry.r#type != pair_type
      || entry.key.len() != 65
      || entry.output.len() != 2
    {
      return Err("invalid ixvm.io.info hint entry signature".into());
    }
    let ch = entry.key[0];
    let Some(slot) = byte_channel_slot(ch) else {
      continue;
    };
    let addr = decode_addr_u64s(&entry.key[1..65])?;
    let decoded_out = field.decode(&entry.output)?;
    let out = [entry.output[0], entry.output[1]];
    if let Some(&prev) = seen_info.get(&(ch, addr)) {
      if prev != out {
        return Err("conflicting ixvm.io.info hint entries".into());
      }
      continue;
    }
    seen_info.insert((ch, addr), out);
    let keep = match ch {
      2 | 7 => needed_consts.is_none_or(|allow| allow.contains(&addr)),
      4 => needed_blobs.is_none_or(|allow| allow.contains(&addr)),
      _ => true,
    };
    if !keep {
      continue;
    }
    let span = [decoded_out[0], decoded_out[1]];
    byte_channels[slot].push(ByteStreamEntry { addr, span });
  }

  let mut tag_keys: Vec<[u8; 64]> = Vec::new();
  let mut seen_tags: FxHashMap<[u8; 64], u64> = FxHashMap::default();
  for entry in tag_entries {
    if entry.key_type != addr_key_type
      || entry.r#type != Type::Field
      || entry.key.len() != 65
      || entry.output.len() != 1
    {
      return Err("invalid ixvm.io.tag hint entry signature".into());
    }
    if entry.key[0] != 3 {
      continue;
    }
    let addr = decode_addr_u64s(&entry.key[1..65])?;
    field.decode(&entry.output)?;
    let tag = entry.output[0];
    if let Some(&prev) = seen_tags.get(&addr) {
      if prev != tag {
        return Err("conflicting ixvm.io.tag hint entries".into());
      }
      continue;
    }
    seen_tags.insert(addr, tag);
    if needed_consts.is_some_and(|allow| !allow.contains(&addr)) {
      continue;
    }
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
    Type::Tuple { items: vec![Type::Field; 8] },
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
      pack_lookup_prefix(field, addr)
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
  channels.insert_fixed::<2, 64>(
    PARAMS_TAGKEY_CHANNEL,
    pair_type,
    addr64_type,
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

#[cfg(test)]
mod tests;

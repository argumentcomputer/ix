//! The IxVM fixture stores constant and blob bytes at contiguous offsets.
//! Bind those rows to immutable field-element vectors once, without a per-byte
//! key hash. Metadata hints still use the ordinary address-keyed data provider.
//! Indexed `ixvm.params.*` metadata hints expose the same witness channels to
//! `paramsEntryFn`-compiled `IxCCAiur.IxVM.verify` artifacts.
use aiur::{
  FxHashMap,
  bytecode::Type,
  field::FieldBackend,
  hints::{HintChannels, HintEntry},
};
use std::sync::Arc;

pub(super) const READ_CHANNEL: &str = "ixvm.io.read";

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

pub(super) fn is_params_channel(channel: &str) -> bool {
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
pub(super) fn register_params<'a, B: FieldBackend>(
  field: B,
  claim_entries: impl IntoIterator<Item = &'a HintEntry>,
  info_entries: impl IntoIterator<Item = &'a HintEntry>,
  tag_entries: impl IntoIterator<Item = &'a HintEntry>,
  channels: &mut HintChannels<B::Element>,
) -> Result<(), String> {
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
    byte_channels[slot].push(ByteStreamEntry {
      addr,
      span: [decoded_out[0], decoded_out[1]],
    });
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

/// Returns false for sparse/other IO channels, retaining the ordinary data
/// provider. In particular, missing entries must not silently become zeroes.
/// Sorting avoids allocating an arena proportional to an unchecked offset.
pub(super) fn register<B: FieldBackend>(
  field: B,
  entries: &[HintEntry],
  channels: &mut HintChannels<B::Element>,
) -> Result<bool, String> {
  let key_type = Type::Tuple { items: vec![Type::Field; 2] };
  let mut rows = [vec![], vec![], vec![], vec![]];
  for entry in entries.iter().filter(|e| e.channel == READ_CHANNEL) {
    if entry.key_type != key_type
      || entry.r#type != Type::Field
      || entry.key.len() != 2
      || entry.output.len() != 1
    {
      return Err("invalid IO byte hint signature".into());
    }
    if !entry
      .key
      .iter()
      .chain(&entry.output)
      .all(|&word| field.contains(word.into()))
    {
      return Err("noncanonical IO byte hint field element".into());
    }
    let arena = match entry.key[0] {
      2 => 0,
      4 => 1,
      6 => 2,
      7 => 3,
      _ => return Ok(false),
    };
    rows[arena].push(entry);
  }
  let mut arenas = [vec![], vec![], vec![], vec![]];
  for (rows, arena) in rows.iter_mut().zip(&mut arenas) {
    rows.sort_unstable_by_key(|entry| entry.key[1]);
    for entry in rows {
      let Ok(offset) = usize::try_from(entry.key[1]) else {
        return Ok(false);
      };
      if offset > arena.len() {
        return Ok(false);
      }
      let value = field.from_u64(entry.output[0]);
      if offset == arena.len() {
        arena.push(value);
      } else if arena[offset] != value {
        return Err("conflicting IO byte hint entries".into());
      }
    }
  }
  let [constants, blobs, roles, models] = arenas;
  let values = Arc::new(vec![
    vec![],
    vec![],
    constants,
    vec![],
    blobs,
    vec![],
    roles,
    models,
  ]);
  let device =
    Arc::new(aiur::library::io::Values { field, values: values.clone() });
  channels.insert(
    READ_CHANNEL,
    key_type,
    Type::Field,
    move |key, output| {
      let arena = match field.try_to_u64(key[0])? {
        2 => &values[2],
        4 => &values[4],
        6 => &values[6],
        7 => &values[7],
        _ => return Err("missing hint data: unknown IO channel".into()),
      };
      let offset = usize::try_from(field.try_to_u64(key[1])?)
        .ok()
        .ok_or("IO byte offset exceeds host index range")?;
      output[0] = *arena
        .get(offset)
        .ok_or("missing hint data: IO byte offset out of bounds")?;
      Ok(())
    },
  )?;
  channels.set_device_arenas(READ_CHANNEL, device)?;
  Ok(true)
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::{
    IXVM_ENTRY, InfoKeyObserver, prepare, prepare_advice_with_shared_and_lazy,
    prepare_streams, prepare_streams_reference,
  };
  use aiur::{
    bytecode::{
      Binary, CheckedProgram, Entry, Function, Instruction, Program, VERSION,
    },
    field::NativeField,
    library::{
      advice::Advice,
      io::{Stream, Streams},
    },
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
    let claim_len = b.hint(
      PARAMS_CLAIM_LEN_CHANNEL,
      Type::Field,
      Type::Field,
      vec![zero],
      1,
    )[0];
    b.assert_eq_lit(claim_len, 3, "claim_len mismatch");
    for (idx, expected) in [0xDEu64, 0xAD, 0xBE].into_iter().enumerate() {
      let off = b.lit(u64::try_from(idx).unwrap());
      let byte =
        b.hint(READ_CHANNEL, pair.clone(), Type::Field, vec![zero, off], 1)[0];
      b.assert_eq_lit(byte, expected, "claim byte mismatch");
    }

    // 2. Counts across all 6 channels (empty channels return 0).
    for (ch, expected) in
      [(1u64, 0u64), (2, 2), (3, 2), (4, 0), (6, 1), (7, 0)]
    {
      let ch_r = b.lit(ch);
      let cnt = b.hint(
        PARAMS_COUNT_CHANNEL,
        Type::Field,
        Type::Field,
        vec![ch_r],
        1,
      )[0];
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
    let c1_b0 =
      b.hint(READ_CHANNEL, pair.clone(), Type::Field, vec![ch2, s2_1[0]], 1)[0];
    b.assert_eq_lit(c1_b0, 0xAB, "ch2[1] byte 0 mismatch");
    let one = b.lit(1);
    let off1 = b.add(s2_1[0], one);
    let c1_b1 =
      b.hint(READ_CHANNEL, pair.clone(), Type::Field, vec![ch2, off1], 1)[0];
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
    let r0 =
      b.hint(READ_CHANNEL, pair.clone(), Type::Field, vec![ch6, s6_0[0]], 1)[0];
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
      let tag =
        b.hint("ixvm.io.tag", addr_key.clone(), Type::Field, tag_in, 1)[0];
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
        channel: READ_CHANNEL.into(),
        key_type: pair.clone(),
        key: vec![0, 0],
        r#type: Type::Field,
        output: vec![0xDE],
      },
      HintEntry {
        channel: READ_CHANNEL.into(),
        key_type: pair.clone(),
        key: vec![0, 1],
        r#type: Type::Field,
        output: vec![0xAD],
      },
      HintEntry {
        channel: READ_CHANNEL.into(),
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
        channel: READ_CHANNEL.into(),
        key_type: pair.clone(),
        key: vec![2, 3],
        r#type: Type::Field,
        output: vec![0xAB],
      },
      HintEntry {
        channel: READ_CHANNEL.into(),
        key_type: pair.clone(),
        key: vec![2, 4],
        r#type: Type::Field,
        output: vec![0xCD],
      },
      HintEntry {
        channel: READ_CHANNEL.into(),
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
}

use crate::{
  AdviceConfig, InfoKeyObserver, PARAMS_CLAIM_LEN_CHANNEL,
  PARAMS_COUNT_CHANNEL, PARAMS_KEY_CHANNEL, PARAMS_SPAN_CHANNEL,
  PARAMS_TAGKEY_CHANNEL, io, prepare, prepare_advice_with,
  prepare_advice_with_shared_and_lazy, prepare_streams,
  prepare_streams_reference, prepare_with,
};
use aiur::{
  bytecode::{Binary, Entry, Function, Instruction, Type, VERSION},
  field::NativeField,
  library::io::Stream,
  value::IoType,
};
use aiur::{
  bytecode::{CheckedProgram, Program},
  field::FieldBackend,
  hints::HintEntry,
  library::{advice::Advice, io::Streams},
};
use multi_stark::types::Val;
use std::sync::Arc;

const IXVM_ENTRY: &str = "IxVM::verify_claim";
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

  fn hint1(&mut self, channel: &str, key_type: Type, key: Vec<usize>) -> usize {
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
  // Descending addresses distinguish submission order from lexicographic order.
  let addr_c0 = addr_from_seed(0xE3);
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
  let counts = [(1u64, 0u64), (2, 2), (3, 2), (4, 0), (6, 1)];
  for (ch, expected) in counts {
    let ch_r = b.lit(ch);
    let cnt = b.hint1(PARAMS_COUNT_CHANNEL, Type::Field, vec![ch_r]);
    b.assert_eq_lit(cnt, expected, "count mismatch");
  }

  // 3. Multi-entry channel 2: entry 0 at offset 0, entry 1 at byte offset 3!
  let ch2 = b.lit(2);
  let i0 = b.lit(0);
  let i1 = b.lit(1);
  let k2_0 =
    b.hint(PARAMS_KEY_CHANNEL, pair.clone(), words8.clone(), vec![ch2, i0], 8);
  for (reg, expected) in k2_0.into_iter().zip(expected_le_words(&addr_c0)) {
    b.assert_eq_lit(reg, expected, "ch2[0] key word mismatch");
  }
  let s2_0 =
    b.hint(PARAMS_SPAN_CHANNEL, pair.clone(), pair.clone(), vec![ch2, i0], 2);
  b.assert_eq_lit(s2_0[0], 0, "ch2[0] offset mismatch");
  b.assert_eq_lit(s2_0[1], 3, "ch2[0] len mismatch");

  let k2_1 =
    b.hint(PARAMS_KEY_CHANNEL, pair.clone(), words8.clone(), vec![ch2, i1], 8);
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
  let k6_0 =
    b.hint(PARAMS_KEY_CHANNEL, pair.clone(), words8.clone(), vec![ch6, i0], 8);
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
  for hints in [
    prepare(&program, &entries).unwrap(),
    prepare_with(&program, &entries, &AdviceConfig::default()).unwrap().hints,
    prepare_advice_with(&program, &advice, &AdviceConfig::default())
      .unwrap()
      .hints,
  ] {
    assert!(hints.execute(IXVM_ENTRY, args.clone()).unwrap().output.is_empty());
  }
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
    assert!(err.contains("missing hint data"), "{channel} {key_vals:?}: {err}");
  }
}

#[test]
fn params_channel_seven_is_unknown_even_with_metadata() {
  let streams = Streams(vec![Stream {
    channel: 7,
    key: addr_key_u64s(&[0x22; 32]),
    values: vec![0x99],
  }]);
  let pair = Type::Tuple { items: vec![Type::Field; 2] };
  let words = Type::Tuple { items: vec![Type::Field; 8] };
  for (channel, input, output, key, width) in [
    (PARAMS_COUNT_CHANNEL, Type::Field, Type::Field, vec![7], 1),
    (PARAMS_KEY_CHANNEL, pair.clone(), words, vec![7, 0], 8),
    (PARAMS_SPAN_CHANNEL, pair.clone(), pair, vec![7, 0], 2),
  ] {
    let prog = probe_single_hint(channel, input, output, &key, width);
    let err = prepare_streams(&prog, &streams)
      .unwrap()
      .execute(IXVM_ENTRY, vec![])
      .unwrap_err()
      .to_string();
    assert!(
      err.contains(&format!("unknown {channel} channel 7")),
      "unexpected error: {err}"
    );
  }
}

#[test]
fn params_metadata_rejects_nonbyte_keys_and_conflicting_spans() {
  let pair = Type::Tuple { items: vec![Type::Field; 2] };
  let program =
    probe_single_hint(PARAMS_COUNT_CHANNEL, Type::Field, Type::Field, &[2], 1);
  let info = HintEntry {
    channel: "ixvm.io.info".into(),
    key_type: crate::address_key_type(),
    key: std::iter::once(2).chain([0; 32]).collect(),
    r#type: pair,
    output: vec![0, 1],
  };
  let mut bad = info.clone();
  bad.key[32] = 256;
  let err = prepare(&program, &[bad]).err().unwrap();
  assert!(err.contains("non-byte address"), "{err}");
  let mut conflict = info.clone();
  conflict.output[1] = 2;
  let err = prepare(&program, &[info.clone(), conflict]).err().unwrap();
  assert!(err.contains("conflicting ixvm.io.info"), "{err}");
  let mut b = Builder::new(0);
  let ch = b.lit(2);
  let count = b.hint1(PARAMS_COUNT_CHANNEL, Type::Field, vec![ch]);
  b.assert_eq_lit(count, 1, "duplicate metadata must keep a single index");
  let program = b.finish(IXVM_ENTRY, 0).check_field::<Val>().unwrap();
  prepare(&program, &[info.clone(), info])
    .unwrap()
    .execute(IXVM_ENTRY, vec![])
    .unwrap();
}

#[test]
fn params_explicit_rows_and_legacy_programs_preserve_data_binding() {
  let b = Builder::new(0);
  let legacy = b.finish(IXVM_ENTRY, 0).check_field::<Val>().unwrap();
  let mut entry = HintEntry {
    channel: "ixvm.io.claim".into(),
    key_type: Type::Field,
    key: vec![0],
    r#type: Type::Field,
    output: vec![19],
  };
  prepare(&legacy, &[entry.clone()])
    .unwrap()
    .execute(IXVM_ENTRY, vec![])
    .unwrap();
  let mut b = Builder::new(0);
  let key = b.lit(0);
  let len = b.hint1(PARAMS_CLAIM_LEN_CHANNEL, Type::Field, vec![key]);
  b.assert_eq_lit(len, 19, "explicit data must supply the claim length");
  let program = b.finish(IXVM_ENTRY, 0).check_field::<Val>().unwrap();
  entry.channel = PARAMS_CLAIM_LEN_CHANNEL.into();
  prepare(&program, &[entry]).unwrap().execute(IXVM_ENTRY, vec![]).unwrap();
}

#[test]
fn params_allowlists_preserve_spans_and_ignore_unlisted_channels() {
  use std::collections::HashSet;
  let field = NativeField::<Val>::new();
  let claim_digest = [1u64, 2, 3, 4, 5, 6, 7, 8];
  let addr_c0 = addr_from_seed(0x11);
  let addr_c1 = addr_from_seed(0x22);
  let addr_b0 = addr_from_seed(0x33);
  let addr_b1 = addr_from_seed(0x44);
  let addr_tree = addr_from_seed(0x55);
  let addr_role = addr_from_seed(0x66);
  let streams = Streams(vec![
    Stream { channel: 0, key: claim_digest.to_vec(), values: vec![0xAA, 0xBB] },
    Stream {
      channel: 1,
      key: addr_key_u64s(&addr_tree),
      values: vec![0xE2, 0x01],
    },
    Stream {
      channel: 2,
      key: addr_key_u64s(&addr_c0),
      values: vec![0x01, 0x02, 0x03],
    },
    Stream {
      channel: 2,
      key: addr_key_u64s(&addr_c1),
      values: vec![0x04, 0x05],
    },
    Stream { channel: 3, key: addr_key_u64s(&addr_c0), values: vec![10] },
    Stream { channel: 3, key: addr_key_u64s(&addr_c1), values: vec![20] },
    Stream {
      channel: 4,
      key: addr_key_u64s(&addr_b0),
      values: vec![0x10, 0x20],
    },
    Stream {
      channel: 4,
      key: addr_key_u64s(&addr_b1),
      values: vec![0x30, 0x40, 0x50],
    },
    Stream {
      channel: 6,
      key: addr_key_u64s(&addr_role),
      values: vec![0xE8, 0x03],
    },
    Stream { channel: 7, key: addr_key_u64s(&addr_c0), values: vec![0x99] },
    Stream {
      channel: 7,
      key: addr_key_u64s(&addr_c1),
      values: vec![0x88, 0x77],
    },
  ]);

  let pair = Type::Tuple { items: vec![Type::Field; 2] };
  let words8 = Type::Tuple { items: vec![Type::Field; 8] };
  let bytes32 = Type::Tuple { items: vec![Type::Field; 32] };

  let mut b = Builder::new(0);
  // Ignored channels cannot add entries even when they name an allowed constant.
  // The surviving constant and blob retain their original arena offsets.
  for (ch, expected) in [(1u64, 1u64), (2, 1), (3, 1), (4, 1), (6, 1)] {
    let ch_r = b.lit(ch);
    let cnt = b.hint1(PARAMS_COUNT_CHANNEL, Type::Field, vec![ch_r]);
    b.assert_eq_lit(cnt, expected, "filtered count mismatch");
  }
  let i0 = b.lit(0);
  let ch2 = b.lit(2);
  let k2 =
    b.hint(PARAMS_KEY_CHANNEL, pair.clone(), words8.clone(), vec![ch2, i0], 8);
  for (reg, expected) in k2.into_iter().zip(expected_le_words(&addr_c1)) {
    b.assert_eq_lit(reg, expected, "kept ch2 key mismatch");
  }
  let s2 =
    b.hint(PARAMS_SPAN_CHANNEL, pair.clone(), pair.clone(), vec![ch2, i0], 2);
  b.assert_eq_lit(s2[0], 3, "kept ch2 arena offset must stay 3");
  b.assert_eq_lit(s2[1], 2, "kept ch2 length mismatch");
  let ch4 = b.lit(4);
  let s4 =
    b.hint(PARAMS_SPAN_CHANNEL, pair.clone(), pair.clone(), vec![ch4, i0], 2);
  b.assert_eq_lit(s4[0], 2, "kept ch4 arena offset must stay 2");
  b.assert_eq_lit(s4[1], 3, "kept ch4 length mismatch");
  let ch3 = b.lit(3);
  let tk = b.hint(
    PARAMS_TAGKEY_CHANNEL,
    pair.clone(),
    bytes32.clone(),
    vec![ch3, i0],
    32,
  );
  for (reg, &expected) in tk.iter().zip(&addr_c1) {
    b.assert_eq_lit(*reg, u64::from(expected), "kept ch3 tagkey mismatch");
  }

  let program = b.finish(IXVM_ENTRY, 0).check_field::<Val>().unwrap();
  let advice = Advice::from_streams(field, &streams).unwrap();
  let needed_consts: HashSet<[u8; 32]> = [addr_c1].into_iter().collect();
  let needed_blobs: HashSet<[u8; 32]> = [addr_b1].into_iter().collect();
  let hints = crate::prepare_advice_with_shared_and_params(
    &program,
    &advice,
    None,
    Some(Arc::new(needed_consts)),
    Some(&needed_blobs),
    None,
  )
  .unwrap();
  hints.execute(IXVM_ENTRY, vec![]).unwrap();
}

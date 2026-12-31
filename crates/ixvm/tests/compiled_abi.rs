//! Tests for `IxCCAiur`-compiled IxVM ABI host hints: `ixcc.divmod`,
//! `ixcc.divmod64` (including lying-advice controls), Tier-2 `"ixcc.guess.*"`
//! advice programs, and coexistence with `ixvm.io.{claim,info,read,tag}`.
use aiur::{
  artifact::Package,
  bytecode::{Binary, Entry, Function, Instruction, Program, Type, VERSION},
  field::{FieldBackend, NativeField},
  library::{
    advice::ReadChannelObserver,
    io::{Stream, Streams},
  },
  value::IoType,
};
use multi_stark::types::Val;
use std::{
  collections::HashSet,
  sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
  },
};

const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;

fn u64_le_fields(x: u64) -> Vec<u64> {
  x.to_le_bytes().into_iter().map(u64::from).collect()
}

/// Program exercising `IxVM::verify_claim` (16 field args, unit return),
/// `ixvm.io.{claim,info,read,tag}`, `ixcc.divmod`, `ixcc.divmod64`, and
/// `ixcc.guess.helper`.
fn compiled_ixvm_probe_program() -> Program {
  let pair = Type::Tuple { items: vec![Type::Field; 2] };
  let word8 = Type::Tuple { items: vec![Type::Field; 8] };
  let dm64_key = Type::Tuple { items: vec![word8.clone(), word8] };
  let dm64_out = Type::Tuple { items: vec![Type::Field; 4] };
  let addr64 = Type::Tuple { items: vec![Type::Field; 64] };
  let addr_key = Type::Tuple { items: vec![Type::Field, addr64] };

  // Registers for `IxVM::verify_claim`:
  // 0..16  : input claim digest words
  // 16, 17 : (claim_off, claim_len) from ixvm.io.claim
  // 18     : literal 0 (claim channel)
  // 19     : first claim byte from ixvm.io.read(0, claim_off)
  // 20, 21 : (q, r) from ixcc.divmod(arg0, arg1)
  // 22     : expected q = arg0 / arg1 = 5 (we check q == 5)
  // 23..39 : divmod64 key (25, 7 in LE bytes)
  // 39..43 : divmod64 out (q_lo, q_hi, r_lo, r_hi)
  // 43     : literal 3 (expected q_lo of 25 / 7)
  // 44     : literal 4 (expected r_lo of 25 % 7)
  // 45     : guess output from ixcc.guess.helper(first_claim_byte)
  // 46     : literal 7
  // 47     : first_claim_byte + 7 (checker expected value)
  // 48     : literal 2 (constant channel)
  // 49..113: 64-byte address [1, 0, ..., 0]
  // 113, 114: (const_off, const_len) from ixvm.io.info(2, addr)
  // 115    : literal 3 (tag channel)
  // 116    : tag from ixvm.io.tag(3, addr)
  // 117    : expected tag = 99
  // 118    : first constant byte from ixvm.io.read(2, const_off)
  // 119    : expected first constant byte = 0xAB
  let mut code = vec![
    // 1. ixvm.io.claim(digest[0..16]) -> (16, 17)
    Instruction::Hint {
      channel: "ixvm.io.claim".into(),
      key_type: Type::Tuple { items: vec![Type::Field; 16] },
      r#type: pair.clone(),
      key: (0..16).collect(),
      dest: vec![16, 17],
    },
    Instruction::Literal { dest: 18, value: 0 },
    // 2. ixvm.io.read(0, claim_off) -> 19
    Instruction::Hint {
      channel: "ixvm.io.read".into(),
      key_type: pair.clone(),
      r#type: Type::Field,
      key: vec![18, 16],
      dest: vec![19],
    },
    // 3. ixcc.divmod(arg0, arg1) -> (20, 21); assert q == 5
    Instruction::Hint {
      channel: "ixcc.divmod".into(),
      key_type: pair.clone(),
      r#type: pair.clone(),
      key: vec![0, 1],
      dest: vec![20, 21],
    },
    Instruction::Literal { dest: 22, value: 5 },
    Instruction::AssertEq {
      left: vec![20],
      right: vec![22],
      message: Some("divmod quotient mismatch".into()),
      runtime_check: true,
    },
  ];
  // 4. ixcc.divmod64(25, 7) -> (39..43); assert q_lo == 3, r_lo == 4
  let mut dm_inputs = u64_le_fields(25);
  dm_inputs.extend(u64_le_fields(7));
  for (i, byte) in dm_inputs.into_iter().enumerate() {
    code.push(Instruction::Literal { dest: 23 + i, value: byte });
  }
  code.extend([
    Instruction::Hint {
      channel: "ixcc.divmod64".into(),
      key_type: dm64_key,
      r#type: dm64_out,
      key: (23..39).collect(),
      dest: vec![39, 40, 41, 42],
    },
    Instruction::Literal { dest: 43, value: 3 },
    Instruction::Literal { dest: 44, value: 4 },
    Instruction::AssertEq {
      left: vec![39],
      right: vec![43],
      message: Some("divmod64 quotient mismatch".into()),
      runtime_check: true,
    },
    Instruction::AssertEq {
      left: vec![41],
      right: vec![44],
      message: Some("divmod64 remainder mismatch".into()),
      runtime_check: true,
    },
    // 5. ixcc.guess.helper(first_claim_byte) -> 45; assert == first_claim_byte + 7
    Instruction::Hint {
      channel: "ixcc.guess.helper".into(),
      key_type: Type::Field,
      r#type: Type::Field,
      key: vec![19],
      dest: vec![45],
    },
    Instruction::Literal { dest: 46, value: 7 },
    Instruction::Binary {
      dest: 47,
      operator: Binary::Add,
      left: 19,
      right: 46,
    },
    Instruction::AssertEq {
      left: vec![45],
      right: vec![47],
      message: Some("guess checker mismatch".into()),
      runtime_check: true,
    },
    // 6. ixvm.io.info(2, addr) & ixvm.io.tag(3, addr) & ixvm.io.read(2, const_off)
    Instruction::Literal { dest: 48, value: 2 },
    Instruction::Literal { dest: 49, value: 1 },
  ]);
  for i in 1..64 {
    code.push(Instruction::Literal { dest: 49 + i, value: 0 });
  }
  let mut info_key = vec![48];
  info_key.extend(49..113);
  let mut tag_key = vec![115];
  tag_key.extend(49..113);
  code.extend([
    Instruction::Hint {
      channel: "ixvm.io.info".into(),
      key_type: addr_key.clone(),
      r#type: pair.clone(),
      key: info_key,
      dest: vec![113, 114],
    },
    Instruction::Literal { dest: 115, value: 3 },
    Instruction::Hint {
      channel: "ixvm.io.tag".into(),
      key_type: addr_key,
      r#type: Type::Field,
      key: tag_key,
      dest: vec![116],
    },
    Instruction::Literal { dest: 117, value: 99 },
    Instruction::AssertEq {
      left: vec![116],
      right: vec![117],
      message: Some("tag mismatch".into()),
      runtime_check: true,
    },
    Instruction::Hint {
      channel: "ixvm.io.read".into(),
      key_type: pair,
      r#type: Type::Field,
      key: vec![48, 113],
      dest: vec![118],
    },
    Instruction::Literal { dest: 119, value: 0xAB },
    Instruction::AssertEq {
      left: vec![118],
      right: vec![119],
      message: Some("constant byte mismatch".into()),
      runtime_check: true,
    },
    Instruction::Ret { value: vec![] },
  ]);

  Program {
    version: VERSION,
    modulus: GOLDILOCKS,
    functions: vec![Function {
      name: "IxVM::verify_claim".into(),
      params: vec![Type::Field; 16],
      result: Type::Tuple { items: vec![] },
      registers: 120,
      code,
    }],
    enums: vec![],
    tables: vec![],
    maps: vec![],
    entries: vec![Entry {
      name: "IxVM::verify_claim".into(),
      function: 0,
      inputs: vec![IoType::Field; 16],
      output: None,
    }],
  }
}

fn advice_helper_program() -> Program {
  Program {
    version: VERSION,
    modulus: GOLDILOCKS,
    functions: vec![Function {
      name: "Prog::helper".into(),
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
    }],
    enums: vec![],
    tables: vec![],
    maps: vec![],
    entries: vec![Entry {
      name: "Prog::helper".into(),
      function: 0,
      inputs: vec![IoType::Field],
      output: Some(IoType::Field),
    }],
  }
}

fn sample_streams(claim_key: &[u64]) -> Streams {
  let mut unread_addr = vec![0u64; 64];
  unread_addr[0] = 9;
  let mut addr = vec![0u64; 64];
  addr[0] = 1;
  Streams(vec![
    Stream { channel: 0, key: claim_key.to_vec(), values: vec![42, 1, 2] },
    // Unread first channel-2 entry to verify ReadChannelObserver targets the
    // queried entry (offset 3, stream index 2) rather than entry 0.
    Stream { channel: 2, key: unread_addr, values: vec![0x11, 0x22, 0x33] },
    Stream { channel: 2, key: addr.clone(), values: vec![0xAB, 0xCD] },
    Stream { channel: 3, key: addr, values: vec![99] },
  ])
}

#[test]
fn compiled_ixvm_hints_execute_and_reject_tampered_advice_and_streams() {
  let field = NativeField::<Val>::new();
  let prog = compiled_ixvm_probe_program().check_field::<Val>().unwrap();
  let adv_raw = advice_helper_program();
  let adv_bytes = Package { program: adv_raw, trace: None }.encode();
  let decoded_adv = ixvm::decode_advice_program(&adv_bytes).unwrap();

  let mut args_u64 = [0u64; 16];
  args_u64[..2].copy_from_slice(&[35, 7]);
  let args = field.decode(&args_u64).unwrap();
  let streams = sample_streams(&args_u64);

  // Honest execution succeeds, counts divmod64, and records exact read offsets.
  let dm_calls = Arc::new(AtomicUsize::new(0));
  let observer = Arc::new(ReadChannelObserver::new());
  let cfg = ixvm::AdviceConfig {
    program: Some(&decoded_adv),
    divmod64_calls: Some(Arc::clone(&dm_calls)),
    read_observer: Some(Arc::clone(&observer)),
    ..ixvm::AdviceConfig::default()
  };
  let prepared = ixvm::prepare_streams_with(&prog, &streams, &cfg).unwrap();
  assert_eq!(prepared.guess_channels, vec!["ixcc.guess.helper".to_string()]);
  let rec = prepared.hints.execute("IxVM::verify_claim", args.clone()).unwrap();
  assert!(rec.output.is_empty());
  assert_eq!(dm_calls.load(Ordering::Relaxed), 1);
  assert_eq!(observer.channel_mask(), (1u64 << 0) | (1u64 << 2));
  assert_eq!(observer.locate_stream_byte(&streams, 0), Some((0, 0, 0)));
  assert_eq!(observer.locate_stream_byte(&streams, 2), Some((3, 2, 0)));
  assert_eq!(observer.locate_stream_byte(&streams, 6), None);

  // Reject a legacy digest, malformed limb, and a different high half.
  for n in [8, 15] {
    assert!(
      ixvm::prepare_streams_with(&prog, &sample_streams(&args_u64[..n]), &cfg)
        .is_err()
    );
  }
  let mut bad_key = args_u64;
  bad_key[15] = 1 << 32;
  assert!(
    ixvm::prepare_streams_with(&prog, &sample_streams(&bad_key), &cfg).is_err()
  );
  bad_key[15] = 1;
  assert!(
    prepared
      .hints
      .execute(ixvm::IXVM_ENTRY, field.decode(&bad_key).unwrap())
      .is_err()
  );

  // Negative control 1: tampered guess hint rejected.
  let bad_guess_cfg = ixvm::AdviceConfig {
    program: Some(&decoded_adv),
    tamper_channel: Some("ixcc.guess.helper"),
    ..ixvm::AdviceConfig::default()
  };
  let bad_guess =
    ixvm::prepare_streams_with(&prog, &streams, &bad_guess_cfg).unwrap();
  let err = bad_guess
    .hints
    .execute("IxVM::verify_claim", args.clone())
    .unwrap_err()
    .to_string();
  assert!(err.contains("guess checker mismatch"), "unexpected error: {err}");
  assert_eq!(bad_guess.tamper_hits.unwrap().load(Ordering::Relaxed), 1);

  // Negative control 2: all 3 divmod64 lies rejected.
  for (label, lie) in ixvm::DIVMOD64_LIES {
    let lie_cfg = ixvm::AdviceConfig {
      program: Some(&decoded_adv),
      divmod64_override: Some(lie),
      ..ixvm::AdviceConfig::default()
    };
    let lie_hints =
      ixvm::prepare_streams_with(&prog, &streams, &lie_cfg).unwrap();
    let err = lie_hints
      .hints
      .execute("IxVM::verify_claim", args.clone())
      .unwrap_err()
      .to_string();
    assert!(
      err.contains("divmod64"),
      "lie {label} produced unexpected error: {err}"
    );
  }

  // Negative control 3: tampered queried witness stream byte rejected.
  let (_, stream_idx, byte_idx) =
    observer.locate_stream_byte(&streams, 2).unwrap();
  let mut bad_streams = streams;
  bad_streams.0[stream_idx].values[byte_idx] ^= 1;
  let bad_stream_hints =
    ixvm::prepare_streams_with(&prog, &bad_streams, &cfg).unwrap();
  let err = bad_stream_hints
    .hints
    .execute("IxVM::verify_claim", args)
    .unwrap_err()
    .to_string();
  assert!(err.contains("constant byte mismatch"), "unexpected error: {err}");
}

fn channel8_probe_program() -> Program {
  let pair = Type::Tuple { items: vec![Type::Field; 2] };
  let addr64 = Type::Tuple { items: vec![Type::Field; 64] };
  let addr_key = Type::Tuple { items: vec![Type::Field, addr64] };

  let mut code =
    vec![Instruction::Literal { dest: 3, value: ixvm::LAZY_ASSUMED_CHANNEL }];
  for r in 4..68 {
    code.push(Instruction::Literal { dest: r, value: 0 });
  }
  let mut sentinel_key = vec![3];
  sentinel_key.extend(4..68);
  let mut a_ch8_key = vec![3, 69];
  a_ch8_key.extend(5..68);
  let mut b_ch8_key = vec![3, 71];
  b_ch8_key.extend(5..68);
  let mut a_ch3_key = vec![73, 69];
  a_ch3_key.extend(5..68);
  let mut a_ch2_info_key = vec![76, 69];
  a_ch2_info_key.extend(5..68);
  let mut b_ch4_info_key = vec![79, 71];
  b_ch4_info_key.extend(5..68);

  code.extend([
    Instruction::Hint {
      channel: "ixvm.io.tag".into(),
      key_type: addr_key.clone(),
      r#type: Type::Field,
      key: sentinel_key,
      dest: vec![68],
    },
    Instruction::AssertEq {
      left: vec![68],
      right: vec![0],
      message: Some("ch8 sentinel mismatch".into()),
      runtime_check: true,
    },
    Instruction::Literal { dest: 69, value: 1 },
    Instruction::Hint {
      channel: "ixvm.io.tag".into(),
      key_type: addr_key.clone(),
      r#type: Type::Field,
      key: a_ch8_key,
      dest: vec![70],
    },
    Instruction::AssertEq {
      left: vec![70],
      right: vec![1],
      message: Some("ch8 needed addr mismatch".into()),
      runtime_check: true,
    },
    Instruction::Literal { dest: 71, value: 2 },
    Instruction::Hint {
      channel: "ixvm.io.tag".into(),
      key_type: addr_key.clone(),
      r#type: Type::Field,
      key: b_ch8_key,
      dest: vec![72],
    },
    Instruction::AssertEq {
      left: vec![72],
      right: vec![2],
      message: Some("ch8 skipped addr mismatch".into()),
      runtime_check: true,
    },
    Instruction::Literal { dest: 73, value: 3 },
    Instruction::Hint {
      channel: "ixvm.io.tag".into(),
      key_type: addr_key.clone(),
      r#type: Type::Field,
      key: a_ch3_key,
      dest: vec![74],
    },
    Instruction::Literal { dest: 75, value: 99 },
    Instruction::AssertEq {
      left: vec![74],
      right: vec![75],
      message: Some("ch3 tag mismatch".into()),
      runtime_check: true,
    },
    Instruction::Literal { dest: 76, value: 2 },
    Instruction::Hint {
      channel: "ixvm.io.info".into(),
      key_type: addr_key.clone(),
      r#type: pair.clone(),
      key: a_ch2_info_key,
      dest: vec![77, 78],
    },
    Instruction::Literal { dest: 79, value: 4 },
    Instruction::Hint {
      channel: "ixvm.io.info".into(),
      key_type: addr_key,
      r#type: pair,
      key: b_ch4_info_key,
      dest: vec![80, 81],
    },
    Instruction::Ret { value: vec![] },
  ]);

  Program {
    version: VERSION,
    modulus: GOLDILOCKS,
    functions: vec![Function {
      name: "IxVM::verify_claim".into(),
      params: vec![Type::Field; 3],
      result: Type::Tuple { items: vec![] },
      registers: 82,
      code,
    }],
    enums: vec![],
    tables: vec![],
    maps: vec![],
    entries: vec![Entry {
      name: "IxVM::verify_claim".into(),
      function: 0,
      inputs: vec![IoType::Field; 3],
      output: None,
    }],
  }
}

#[test]
fn channel8_lazy_assumed_hints_and_info_key_observer() {
  let field = NativeField::<Val>::new();
  let prog = channel8_probe_program().check_field::<Val>().unwrap();

  let mut unread = [0u8; 64];
  unread[0] = 9;
  let mut addr_a = [0u8; 64];
  addr_a[0] = 1;
  let mut addr_b = [0u8; 64];
  addr_b[0] = 2;

  let to_key = |a: [u8; 64]| a.into_iter().map(u64::from).collect::<Vec<_>>();
  let streams = Streams(vec![
    Stream { channel: 2, key: to_key(unread), values: vec![0x11] },
    Stream { channel: 2, key: to_key(addr_a), values: vec![0xAB, 0xCD] },
    Stream { channel: 3, key: to_key(addr_a), values: vec![99] },
    Stream { channel: 4, key: to_key(addr_b), values: vec![0xEE] },
  ]);
  let advice =
    aiur::library::advice::Advice::from_streams(field, &streams).unwrap();

  // 1. Unhinted default (`needed_assumed: None`): sentinel & all ch8 queries
  //    return 0 (disabled / eager fallback), while InfoKeyObserver records
  //    only actually queried channel-2 addresses.
  let info_obs = Arc::new(ixvm::InfoKeyObserver::new());
  let unhinted_args = field.decode(&[0, 0, 0]).unwrap();
  let unhinted = ixvm::prepare_streams(&prog, &streams).unwrap();
  let rec =
    unhinted.execute("IxVM::verify_claim", unhinted_args.clone()).unwrap();
  assert!(rec.output.is_empty());

  let observed_hints = ixvm::prepare_advice_with_shared_and_lazy(
    &prog,
    &advice,
    None,
    None,
    Some(Arc::clone(&info_obs)),
  )
  .unwrap();
  let rec =
    observed_hints.execute("IxVM::verify_claim", unhinted_args).unwrap();
  assert!(rec.output.is_empty());
  assert_eq!(info_obs.len(), 1);
  let captured = info_obs.snapshot_ch2();
  assert!(captured.contains(&addr_a));
  assert!(!captured.contains(&unread));
  assert!(!captured.contains(&addr_b));

  // 2. Hinted (`needed_assumed: Some({addr_a})`): sentinel -> 1 (enabled),
  //    addr_a -> 0 (LOAD), addr_b -> 1 (SKIP), ch3 -> 99.
  let needed = Arc::new(captured);
  let hinted_args = field.decode(&[1, 0, 1]).unwrap();
  let hinted_cfg = ixvm::AdviceConfig {
    needed_assumed: Some(Arc::clone(&needed)),
    ..ixvm::AdviceConfig::default()
  };
  let hinted =
    ixvm::prepare_streams_with(&prog, &streams, &hinted_cfg).unwrap();
  let rec =
    hinted.hints.execute("IxVM::verify_claim", hinted_args.clone()).unwrap();
  assert!(rec.output.is_empty());

  let shared_hinted = ixvm::prepare_advice_with_shared_and_lazy(
    &prog,
    &advice,
    None,
    Some(needed),
    None,
  )
  .unwrap();
  let rec =
    shared_hinted.execute("IxVM::verify_claim", hinted_args.clone()).unwrap();
  assert!(rec.output.is_empty());

  // 3. Negative control (0 TCB): omitting `addr_a` from the allowlist tells
  //    the circuit to skip a required constant (returns 1 instead of 0), which
  //    fails closed.
  let empty_needed = Arc::new(HashSet::new());
  let bad_cfg = ixvm::AdviceConfig {
    needed_assumed: Some(empty_needed),
    ..ixvm::AdviceConfig::default()
  };
  let bad_hinted =
    ixvm::prepare_streams_with(&prog, &streams, &bad_cfg).unwrap();
  let err = bad_hinted
    .hints
    .execute("IxVM::verify_claim", hinted_args)
    .unwrap_err()
    .to_string();
  assert!(err.contains("ch8 needed addr mismatch"), "unexpected error: {err}");
}

/// Certified `--params-entry` compiled IxVM program using all five
/// `ixvm.params.{claim_len,count,key,span,tagkey}` channels and zero guesses.
fn certified_params_entry_program() -> Program {
  let pair = Type::Tuple { items: vec![Type::Field; 2] };
  let words8 = Type::Tuple { items: vec![Type::Field; 8] };
  let bytes64 = Type::Tuple { items: vec![Type::Field; 64] };
  let addr_key = Type::Tuple { items: vec![Type::Field, bytes64.clone()] };

  let mut code = vec![
    Instruction::Literal { dest: 16, value: 0 },
    Instruction::Literal { dest: 17, value: 2 },
    Instruction::Literal { dest: 18, value: 3 },
    // 1. ixvm.params.claim_len(0) == 3
    Instruction::Hint {
      channel: ixvm::PARAMS_CLAIM_LEN_CHANNEL.into(),
      key_type: Type::Field,
      r#type: Type::Field,
      key: vec![16],
      dest: vec![19],
    },
    Instruction::Literal { dest: 20, value: 3 },
    Instruction::AssertEq {
      left: vec![19],
      right: vec![20],
      message: Some("claim_len mismatch".into()),
      runtime_check: true,
    },
    // 2. ixvm.params.count(2) == 1
    Instruction::Hint {
      channel: ixvm::PARAMS_COUNT_CHANNEL.into(),
      key_type: Type::Field,
      r#type: Type::Field,
      key: vec![17],
      dest: vec![21],
    },
    Instruction::Literal { dest: 22, value: 1 },
    Instruction::AssertEq {
      left: vec![21],
      right: vec![22],
      message: Some("count mismatch".into()),
      runtime_check: true,
    },
    // 3. ixvm.params.key(2, 0) -> 23..31
    Instruction::Hint {
      channel: ixvm::PARAMS_KEY_CHANNEL.into(),
      key_type: pair.clone(),
      r#type: words8,
      key: vec![17, 16],
      dest: (23..31).collect(),
    },
    // 4. ixvm.params.span(2, 0) -> (31, 32) == (0, 2)
    Instruction::Hint {
      channel: ixvm::PARAMS_SPAN_CHANNEL.into(),
      key_type: pair.clone(),
      r#type: pair.clone(),
      key: vec![17, 16],
      dest: vec![31, 32],
    },
    Instruction::Literal { dest: 33, value: 2 },
    Instruction::AssertEq {
      left: vec![32],
      right: vec![33],
      message: Some("span len mismatch".into()),
      runtime_check: true,
    },
    // 5. ixvm.params.tagkey(3, 0) -> 34..98; ixvm.io.tag(3, tagkey) == 99
    Instruction::Hint {
      channel: ixvm::PARAMS_TAGKEY_CHANNEL.into(),
      key_type: pair,
      r#type: bytes64,
      key: vec![18, 16],
      dest: (34..98).collect(),
    },
  ];
  let mut tag_in = vec![18];
  tag_in.extend(34..98);
  code.extend([
    Instruction::Hint {
      channel: "ixvm.io.tag".into(),
      key_type: addr_key,
      r#type: Type::Field,
      key: tag_in,
      dest: vec![98],
    },
    Instruction::Literal { dest: 99, value: 99 },
    Instruction::AssertEq {
      left: vec![98],
      right: vec![99],
      message: Some("tag mismatch".into()),
      runtime_check: true,
    },
    Instruction::Ret { value: vec![] },
  ]);

  Program {
    version: VERSION,
    modulus: GOLDILOCKS,
    functions: vec![Function {
      name: ixvm::IXVM_ENTRY.into(),
      params: vec![Type::Field; 16],
      result: Type::Tuple { items: vec![] },
      registers: 100,
      code,
    }],
    enums: vec![],
    tables: vec![],
    maps: vec![],
    entries: vec![Entry {
      name: ixvm::IXVM_ENTRY.into(),
      function: 0,
      inputs: vec![IoType::Field; 16],
      output: None,
    }],
  }
}

#[test]
fn certified_params_entry_program_passes_pin_and_executes_and_rejects_tamper() {
  let prog = certified_params_entry_program();
  assert!(ixvm::has_all_params_channels(&prog));
  assert!(ixvm::missing_params_channels(&prog).is_empty());

  let pkg_bytes = Package { program: prog.clone(), trace: None }.encode();
  let pkg_digest = aiur::artifact::Digest::of(&pkg_bytes);
  let pin_json = serde_json::json!({
    "format": ixvm::pin::FORMAT,
    "entry": ixvm::IXVM_ENTRY,
    "program_bytes": pkg_bytes.len(),
    "program_blake3": pkg_digest.to_string(),
    "package_bytes": pkg_bytes.len(),
    "package_blake3": pkg_digest.to_string(),
    "certified_build": true,
    "certified_artifact": true,
    "params_entry": true,
    "const_fold": false,
    "inline_fuse": false,
    "fuel_erase_min": ixvm::pin::MIN_FUEL_ERASE_55,
    "row_cap": 1u64 << 30,
    "static_hfuel_ok": true,
    "inlined_fn_count": 10u64,
    "max_expand_depth": 2u64,
    "bind_slope": 0u64,
    "bind_slack": 0u64,
    "ptr_slope": 0u64,
    "ptr_slack": 0u64,
    "rom_depth": 0u64,
    "u32_d": 0u64,
    "root_address": ixvm::pin::canonical_ixvm_root_address().to_string(),
    "certified_bindings_allowlist_count": ixvm::pin::CANONICAL_IXVM_ALLOWLIST_COUNT,
    "certified_bindings_allowlist_blake3": ixvm::pin::canonical_ixvm_allowlist_blake3().to_string(),
    "vectorized": false,
    "vectorized_count": 0,
  });
  let report = ixvm::pin::check_pin_bytes(
    "certified-ixvm.ixa.pin.json",
    &serde_json::to_vec(&pin_json).unwrap(),
    &pkg_bytes,
    pkg_digest,
    Some(ixvm::IXVM_ENTRY),
  )
  .unwrap();
  assert!(report.checked && report.certified_policy_enforced);

  // Certified --const-fold + --inline-fuse is accepted when S8-04 clock, 8x depth, and u32_d >= 16 bounds hold.
  let mut fused_pin = pin_json.clone();
  fused_pin["const_fold"] = serde_json::json!(true);
  fused_pin["inline_fuse"] = serde_json::json!(true);
  fused_pin["u32_d"] = serde_json::json!(16u64);
  let fused_report = ixvm::pin::check_pin_bytes(
    "fused.pin.json",
    &serde_json::to_vec(&fused_pin).unwrap(),
    &pkg_bytes,
    pkg_digest,
    Some(ixvm::IXVM_ENTRY),
  )
  .unwrap();
  assert!(
    fused_report.checked
      && fused_report.certified_policy_enforced
      && fused_report.const_fold == Some(true)
      && fused_report.inline_fuse == Some(true)
  );

  // Tamper: inline_fuse=true with u32_d < 16 fails closed.
  let mut low_u32d_fused = fused_pin.clone();
  low_u32d_fused["u32_d"] = serde_json::json!(0u64);
  assert!(
    ixvm::pin::check_pin_bytes(
      "low-u32d-fused.pin.json",
      &serde_json::to_vec(&low_u32d_fused).unwrap(),
      &pkg_bytes,
      pkg_digest,
      Some(ixvm::IXVM_ENTRY),
    )
    .unwrap_err()
    .contains("u32_d")
  );

  // Tamper: fused pin violating the 8x 2^56 depth cap or omitting inline_fuse fails closed.
  let mut overflow_fused = fused_pin.clone();
  overflow_fused["row_cap"] = serde_json::json!(1u64 << 39);
  overflow_fused["inlined_fn_count"] = serde_json::json!(3394u64);
  overflow_fused["max_expand_depth"] = serde_json::json!(5u64);
  overflow_fused["u32_d"] = serde_json::json!(16u64);
  assert!(
    ixvm::pin::check_pin_bytes(
      "overflow-fused.pin.json",
      &serde_json::to_vec(&overflow_fused).unwrap(),
      &pkg_bytes,
      pkg_digest,
      Some(ixvm::IXVM_ENTRY),
    )
    .unwrap_err()
    .contains("grouped_call_depth")
  );

  let mut missing_fused = pin_json.clone();
  missing_fused.as_object_mut().unwrap().remove("inline_fuse");
  assert!(
    ixvm::pin::check_pin_bytes(
      "missing-fused.pin.json",
      &serde_json::to_vec(&missing_fused).unwrap(),
      &pkg_bytes,
      pkg_digest,
      Some(ixvm::IXVM_ENTRY),
    )
    .unwrap_err()
    .contains("inline_fuse")
  );

  // Execution over certified --params-entry channels succeeds on honest witness.
  let checked = prog.check_field::<Val>().unwrap();
  let field = NativeField::<Val>::new();
  let args_u64 = std::array::from_fn::<_, 16, _>(|i| i as u64 + 1);
  let args = field.decode(&args_u64).unwrap();
  let mut addr = vec![0u64; 64];
  addr[0] = 7;
  let streams = Streams(vec![
    Stream {
      channel: 0,
      key: args_u64.to_vec(),
      values: vec![0xAA, 0xBB, 0xCC],
    },
    Stream { channel: 2, key: addr.clone(), values: vec![0x10, 0x20] },
    Stream { channel: 3, key: addr, values: vec![99] },
  ]);
  let rec = ixvm::prepare_streams(&checked, &streams)
    .unwrap()
    .execute(ixvm::IXVM_ENTRY, args)
    .unwrap();
  assert!(rec.output.is_empty());
}

/// P0 #1 + P1 #1 end-to-end negative security test:
/// 1. An attacker's self-signed `.ixa` (no-op `IxVM::verify_claim` carrying
///    dead `ixvm.params.*` hints) + matching self-asserted `certified_build: true`
///    `.pin.json` MUST be rejected by `ixvm-proof verify --pin <file>` without
///    `--allow-unpinned` (both default `ixvm-a` and `--ixvm-compiled` `ixvm-c`).
/// 2. With explicit `--allow-unpinned`, `ixvm-proof verify` accepts the proof
///    when shard trace row sum <= `row_cap`, and REJECTS it when shard trace
///    row sum exceeds `row_cap` (`S8-04`).
#[cfg(feature = "stark")]
#[test]
fn ixvm_proof_verify_rejects_self_signed_attacker_pin_and_enforces_row_cap() {
  use aiur::{
    library::io::Invocation,
    trace::{
      Action, Chip, ChipDepth, ColumnWrite, FunctionPlan, Polynomial,
      PopulationStep, Send, TraceArtifact,
    },
  };
  use std::process::Command;

  let mut prog = certified_params_entry_program();
  // Add a second helper function called once from `IxVM::verify_claim` so the
  // proved STARK batch has 2 active trace rows (1 + 1), allowing `row_cap = 1`
  // to trigger the S8-04 proof-side row-cap refusal cleanly.
  let ret = prog.functions[0].code.pop().unwrap();
  let helper_dest = prog.functions[0].registers;
  prog.functions[0].registers += 1;
  prog.functions[0].code.push(Instruction::Call {
    function: 1,
    args: vec![0],
    dest: vec![helper_dest],
  });
  prog.functions[0].code.push(ret);
  prog.functions.push(Function {
    name: "helper".into(),
    params: vec![Type::Field],
    result: Type::Field,
    registers: 1,
    code: vec![Instruction::Ret { value: vec![0] }],
  });

  let trace = TraceArtifact {
    version: 3,
    modulus: GOLDILOCKS,
    limbs: vec![],
    chips: vec![
      Chip {
        name: ixvm::IXVM_ENTRY.into(),
        width: 18,
        activation: 17,
        inputs: (0..16).collect(),
        output: vec![],
        constraints: vec![],
        sends: vec![Send {
          channel: "helper".into(),
          args: vec![Polynomial::Var(0)],
          result: vec![16],
          enable: Polynomial::Var(17),
        }],
        memory: vec![],
        depth: ChipDepth::default(),
      },
      Chip {
        name: "helper".into(),
        width: 3,
        activation: 2,
        inputs: vec![0],
        output: vec![Polynomial::Var(1)],
        constraints: vec![],
        sends: vec![],
        memory: vec![],
        depth: ChipDepth::default(),
      },
    ],
    functions: vec![
      FunctionPlan {
        name: ixvm::IXVM_ENTRY.into(),
        chip: ixvm::IXVM_ENTRY.into(),
        witnesses: 17,
        inputs: (0..16).collect(),
        output: vec![],
        steps: vec![PopulationStep {
          guard: Polynomial::Const(1),
          action: Action::Call {
            name: "helper".into(),
            args: vec![Polynomial::Var(0)],
            dest: vec![16],
          },
        }],
        writes: (0..17)
          .map(|col| ColumnWrite {
            column: col,
            source: col,
            guard: Polynomial::Const(1),
          })
          .collect(),
      },
      FunctionPlan {
        name: "helper".into(),
        chip: "helper".into(),
        witnesses: 1,
        inputs: vec![0],
        output: vec![0],
        steps: vec![],
        writes: vec![
          ColumnWrite { column: 0, source: 0, guard: Polynomial::Const(1) },
          ColumnWrite { column: 1, source: 0, guard: Polynomial::Const(1) },
        ],
      },
    ],
    groups: vec![],
    vectorized: vec![],
  };

  let prog_only_bytes = Package { program: prog.clone(), trace: None }.encode();
  let pkg_bytes = Package { program: prog, trace: Some(trace) }.encode();
  let pkg_digest = aiur::artifact::Digest::of(&pkg_bytes);
  let prog_digest = aiur::artifact::Digest::of(&prog_only_bytes);

  let dir = std::env::temp_dir().join(format!(
    "ixvm-sec-p0-p1-test-{}-{}",
    std::process::id(),
    std::time::SystemTime::now()
      .duration_since(std::time::UNIX_EPOCH)
      .unwrap()
      .as_nanos()
  ));
  std::fs::create_dir_all(&dir).unwrap();

  let ixa_path = dir.join("attacker.ixa");
  let inv_path = dir.join("input.ixi");
  let proof_path = dir.join("proof.bin");
  let pin_ok_path = dir.join("attacker.pin.json");
  let pin_tight_path = dir.join("tight.pin.json");

  std::fs::write(&ixa_path, &pkg_bytes).unwrap();

  let args_u64 = std::array::from_fn::<_, 16, _>(|i| i as u64 + 1);
  let mut addr = vec![0u64; 64];
  addr[0] = 7;
  let inv = Invocation {
    entry: ixvm::IXVM_ENTRY.into(),
    args: args_u64.to_vec(),
    streams: Streams(vec![
      Stream {
        channel: 0,
        key: args_u64.to_vec(),
        values: vec![0xAA, 0xBB, 0xCC],
      },
      Stream { channel: 2, key: addr.clone(), values: vec![0x10, 0x20] },
      Stream { channel: 3, key: addr, values: vec![99] },
    ]),
  };
  inv.store(&inv_path).unwrap();

  let make_pin = |row_cap: u64| {
    serde_json::json!({
      "format": ixvm::pin::FORMAT,
      "entry": ixvm::IXVM_ENTRY,
      "program_bytes": prog_only_bytes.len(),
      "program_blake3": prog_digest.to_string(),
      "package_bytes": pkg_bytes.len(),
      "package_blake3": pkg_digest.to_string(),
      "certified_build": true,
      "certified_artifact": true,
      "params_entry": true,
      "const_fold": false,
      "inline_fuse": false,
      "fuel_erase_min": ixvm::pin::MIN_FUEL_ERASE_55,
      "row_cap": row_cap,
      "static_hfuel_ok": true,
      "inlined_fn_count": 10u64,
      "max_expand_depth": 2u64,
      "bind_slope": 0u64,
      "bind_slack": 0u64,
      "ptr_slope": 0u64,
      "ptr_slack": 0u64,
      "rom_depth": 0u64,
      "u32_d": 0u64,
      "root_address": ixvm::pin::canonical_ixvm_root_address().to_string(),
      "certified_bindings_allowlist_count": ixvm::pin::CANONICAL_IXVM_ALLOWLIST_COUNT,
      "certified_bindings_allowlist_blake3": ixvm::pin::canonical_ixvm_allowlist_blake3().to_string(),
      "vectorized": false,
      "vectorized_count": 0,
    })
  };
  std::fs::write(
    &pin_ok_path,
    serde_json::to_vec_pretty(&make_pin(1024)).unwrap(),
  )
  .unwrap();
  std::fs::write(
    &pin_tight_path,
    serde_json::to_vec_pretty(&make_pin(1)).unwrap(),
  )
  .unwrap();

  let bin = env!("CARGO_BIN_EXE_ixvm-proof");

  // Step 1: Prove a real Protocol v6 IXAIUR2 proof on the attacker's `.ixa`.
  let prove_out = Command::new(bin)
    .args([
      "prove",
      ixa_path.to_str().unwrap(),
      inv_path.to_str().unwrap(),
      proof_path.to_str().unwrap(),
      "--pin",
      pin_ok_path.to_str().unwrap(),
    ])
    .output()
    .expect("spawn ixvm-proof prove");
  assert!(
    prove_out.status.success(),
    "prove failed:\nstdout: {}\nstderr: {}",
    String::from_utf8_lossy(&prove_out.stdout),
    String::from_utf8_lossy(&prove_out.stderr),
  );

  // Step 2 (P0 #1): `ixvm-proof verify --pin <attacker.pin.json>` WITHOUT
  // `--allow-unpinned` MUST fail closed against `tools/formal-aiur.keys`!
  let verify_bypass = Command::new(bin)
    .args([
      "verify",
      ixa_path.to_str().unwrap(),
      inv_path.to_str().unwrap(),
      proof_path.to_str().unwrap(),
      "--pin",
      pin_ok_path.to_str().unwrap(),
    ])
    .output()
    .expect("spawn ixvm-proof verify (bypass attempt)");
  assert!(
    !verify_bypass.status.success(),
    "P0 #1 REGRESSION: ixvm-proof verify accepted attacker .ixa via --pin without --allow-unpinned!\nstdout: {}\nstderr: {}",
    String::from_utf8_lossy(&verify_bypass.stdout),
    String::from_utf8_lossy(&verify_bypass.stderr),
  );
  let bypass_err = String::from_utf8_lossy(&verify_bypass.stderr);
  assert!(
    bypass_err.contains("does not match pinned ixvm-a digest"),
    "expected pinned ixvm-a digest mismatch error, got: {bypass_err}"
  );

  // Step 3 (P0 #1 `--ixvm-compiled`): without `--allow-unpinned`, also fails closed.
  let verify_compiled = Command::new(bin)
    .args([
      "verify",
      ixa_path.to_str().unwrap(),
      inv_path.to_str().unwrap(),
      proof_path.to_str().unwrap(),
      "--ixvm-compiled",
      "--pin",
      pin_ok_path.to_str().unwrap(),
    ])
    .output()
    .expect("spawn ixvm-proof verify --ixvm-compiled");
  assert!(
    !verify_compiled.status.success(),
    "ixvm-proof verify --ixvm-compiled accepted unpinned attacker .ixa without --allow-unpinned!"
  );

  // Step 4: Explicit `--allow-unpinned` with `row_cap = 16` accepts and warns.
  let verify_ok = Command::new(bin)
    .args([
      "verify",
      ixa_path.to_str().unwrap(),
      inv_path.to_str().unwrap(),
      proof_path.to_str().unwrap(),
      "--pin",
      pin_ok_path.to_str().unwrap(),
      "--allow-unpinned",
    ])
    .output()
    .expect("spawn ixvm-proof verify --allow-unpinned");
  assert!(
    verify_ok.status.success(),
    "verify with --allow-unpinned and row_cap=16 should succeed:\nstdout: {}\nstderr: {}",
    String::from_utf8_lossy(&verify_ok.stdout),
    String::from_utf8_lossy(&verify_ok.stderr),
  );
  let ok_stderr = String::from_utf8_lossy(&verify_ok.stderr);
  assert!(
    ok_stderr.contains("--allow-unpinned"),
    "expected unpinned warning even when --pin is passed, got: {ok_stderr}"
  );

  // Step 5 (P1 #1): Proof shard trace row sum (>= 2) exceeding pinned `row_cap = 1`
  // MUST fail closed!
  let verify_over_cap = Command::new(bin)
    .args([
      "verify",
      ixa_path.to_str().unwrap(),
      inv_path.to_str().unwrap(),
      proof_path.to_str().unwrap(),
      "--pin",
      pin_tight_path.to_str().unwrap(),
      "--allow-unpinned",
    ])
    .output()
    .expect("spawn ixvm-proof verify (exceeds row_cap)");
  assert!(
    !verify_over_cap.status.success(),
    "P1 #1 REGRESSION: ixvm-proof verify accepted proof exceeding row_cap=1!\nstdout: {}\nstderr: {}",
    String::from_utf8_lossy(&verify_over_cap.stdout),
    String::from_utf8_lossy(&verify_over_cap.stderr),
  );
  let cap_err = String::from_utf8_lossy(&verify_over_cap.stderr);
  assert!(
    cap_err.contains("S8-04 row_cap refused"),
    "expected S8-04 row_cap refused error, got: {cap_err}"
  );

  std::fs::remove_dir_all(&dir).ok();
}

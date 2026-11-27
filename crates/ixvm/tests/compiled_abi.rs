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
use std::sync::{
  Arc,
  atomic::{AtomicUsize, Ordering},
};

const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;

fn u64_le_fields(x: u64) -> Vec<u64> {
  x.to_le_bytes().into_iter().map(u64::from).collect()
}

/// Program exercising `IxVM::verify_claim` (8 field args, unit return),
/// `ixvm.io.{claim,info,read,tag}`, `ixcc.divmod`, `ixcc.divmod64`, and
/// `ixcc.guess.helper`.
fn compiled_ixvm_probe_program() -> Program {
  let pair = Type::Tuple { items: vec![Type::Field; 2] };
  let word8 = Type::Tuple { items: vec![Type::Field; 8] };
  let dm64_key = Type::Tuple { items: vec![word8.clone(), word8.clone()] };
  let dm64_out = Type::Tuple { items: vec![Type::Field; 4] };
  let addr32 = Type::Tuple { items: vec![Type::Field; 32] };
  let addr_key = Type::Tuple { items: vec![Type::Field, addr32] };

  // Registers for `IxVM::verify_claim`:
  // 0..8   : input claim digest words
  // 8, 9   : (claim_off, claim_len) from ixvm.io.claim
  // 10     : literal 0 (claim channel)
  // 11     : first claim byte from ixvm.io.read(0, claim_off)
  // 12, 13 : (q, r) from ixcc.divmod(arg0, arg1)
  // 14     : expected q = arg0 / arg1 = 5 (we check q == 5)
  // 15..31 : divmod64 key (25, 7 in LE bytes)
  // 31..35 : divmod64 out (q_lo, q_hi, r_lo, r_hi)
  // 35     : literal 3 (expected q_lo of 25 / 7)
  // 36     : literal 4 (expected r_lo of 25 % 7)
  // 37     : guess output from ixcc.guess.helper(first_claim_byte)
  // 38     : literal 7
  // 39     : first_claim_byte + 7 (checker expected value)
  // 40     : literal 2 (constant channel)
  // 41..73 : 32-byte address [1, 0, ..., 0]
  // 73, 74 : (const_off, const_len) from ixvm.io.info(2, addr)
  // 75     : literal 3 (tag channel)
  // 76     : tag from ixvm.io.tag(3, addr)
  // 77     : expected tag = 99
  // 78     : first constant byte from ixvm.io.read(2, const_off)
  // 79     : expected first constant byte = 0xAB
  let mut code = vec![
    // 1. ixvm.io.claim(digest[0..8]) -> (8, 9)
    Instruction::Hint {
      channel: "ixvm.io.claim".into(),
      key_type: word8,
      r#type: pair.clone(),
      key: (0..8).collect(),
      dest: vec![8, 9],
    },
    Instruction::Literal { dest: 10, value: 0 },
    // 2. ixvm.io.read(0, claim_off) -> 11
    Instruction::Hint {
      channel: "ixvm.io.read".into(),
      key_type: pair.clone(),
      r#type: Type::Field,
      key: vec![10, 8],
      dest: vec![11],
    },
    // 3. ixcc.divmod(arg0, arg1) -> (12, 13); assert q == 5
    Instruction::Hint {
      channel: "ixcc.divmod".into(),
      key_type: pair.clone(),
      r#type: pair.clone(),
      key: vec![0, 1],
      dest: vec![12, 13],
    },
    Instruction::Literal { dest: 14, value: 5 },
    Instruction::AssertEq {
      left: vec![12],
      right: vec![14],
      message: Some("divmod quotient mismatch".into()),
      runtime_check: true,
    },
  ];
  // 4. ixcc.divmod64(25, 7) -> (31..35); assert q_lo == 3, r_lo == 4
  let mut dm_inputs = u64_le_fields(25);
  dm_inputs.extend(u64_le_fields(7));
  for (i, byte) in dm_inputs.into_iter().enumerate() {
    code.push(Instruction::Literal { dest: 15 + i, value: byte });
  }
  code.extend([
    Instruction::Hint {
      channel: "ixcc.divmod64".into(),
      key_type: dm64_key,
      r#type: dm64_out,
      key: (15..31).collect(),
      dest: vec![31, 32, 33, 34],
    },
    Instruction::Literal { dest: 35, value: 3 },
    Instruction::Literal { dest: 36, value: 4 },
    Instruction::AssertEq {
      left: vec![31],
      right: vec![35],
      message: Some("divmod64 quotient mismatch".into()),
      runtime_check: true,
    },
    Instruction::AssertEq {
      left: vec![33],
      right: vec![36],
      message: Some("divmod64 remainder mismatch".into()),
      runtime_check: true,
    },
    // 5. ixcc.guess.helper(first_claim_byte) -> 37; assert == first_claim_byte + 7
    Instruction::Hint {
      channel: "ixcc.guess.helper".into(),
      key_type: Type::Field,
      r#type: Type::Field,
      key: vec![11],
      dest: vec![37],
    },
    Instruction::Literal { dest: 38, value: 7 },
    Instruction::Binary {
      dest: 39,
      operator: Binary::Add,
      left: 11,
      right: 38,
    },
    Instruction::AssertEq {
      left: vec![37],
      right: vec![39],
      message: Some("guess checker mismatch".into()),
      runtime_check: true,
    },
    // 6. ixvm.io.info(2, addr) & ixvm.io.tag(3, addr) & ixvm.io.read(2, const_off)
    Instruction::Literal { dest: 40, value: 2 },
    Instruction::Literal { dest: 41, value: 1 },
  ]);
  for i in 1..32 {
    code.push(Instruction::Literal { dest: 41 + i, value: 0 });
  }
  let mut info_key = vec![40];
  info_key.extend(41..73);
  let mut tag_key = vec![75];
  tag_key.extend(41..73);
  code.extend([
    Instruction::Hint {
      channel: "ixvm.io.info".into(),
      key_type: addr_key.clone(),
      r#type: pair.clone(),
      key: info_key,
      dest: vec![73, 74],
    },
    Instruction::Literal { dest: 75, value: 3 },
    Instruction::Hint {
      channel: "ixvm.io.tag".into(),
      key_type: addr_key,
      r#type: Type::Field,
      key: tag_key,
      dest: vec![76],
    },
    Instruction::Literal { dest: 77, value: 99 },
    Instruction::AssertEq {
      left: vec![76],
      right: vec![77],
      message: Some("tag mismatch".into()),
      runtime_check: true,
    },
    Instruction::Hint {
      channel: "ixvm.io.read".into(),
      key_type: pair,
      r#type: Type::Field,
      key: vec![40, 73],
      dest: vec![78],
    },
    Instruction::Literal { dest: 79, value: 0xAB },
    Instruction::AssertEq {
      left: vec![78],
      right: vec![79],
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
      params: vec![Type::Field; 8],
      result: Type::Tuple { items: vec![] },
      registers: 80,
      code,
    }],
    enums: vec![],
    tables: vec![],
    maps: vec![],
    entries: vec![Entry {
      name: "IxVM::verify_claim".into(),
      function: 0,
      inputs: vec![IoType::Field; 8],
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
  let mut unread_addr = vec![0u64; 32];
  unread_addr[0] = 9;
  let mut addr = vec![0u64; 32];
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

  let args_u64 = [35u64, 7, 0, 0, 0, 0, 0, 0];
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

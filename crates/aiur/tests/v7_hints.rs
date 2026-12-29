use aiur::{
  bytecode::{Entry, Function, Instruction, Program, Type, VERSION},
  field::{FieldBackend, NativeField, PrimeField},
  hints::HintChannels,
  value::IoType,
};
use multi_stark::{
  p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64},
  p3_goldilocks::Goldilocks,
  types::ExtVal5,
};

fn exercise_u64_adds<B: FieldBackend<Word = u64>>(field: B) {
  for (channel, words) in [("u64.add2", 2usize), ("u64.add3", 3usize)] {
    let width = words * 8;
    let word = Type::Tuple { items: vec![Type::Field; 8] };
    let p = Program {
      version: VERSION,
      modulus: field.modulus(),
      no_memoize: false,
      enums: vec![],
      tables: vec![],
      maps: vec![],
      functions: vec![Function {
        name: "sum64".into(),
        params: vec![Type::Field; width],
        result: word.clone(),
        registers: width + 8,
        code: vec![
          Instruction::Hint {
            channel: channel.into(),
            key_type: Type::Tuple { items: vec![word; words] },
            r#type: Type::Tuple { items: vec![Type::Field; 8] },
            key: (0..width).collect(),
            dest: (width..width + 8).collect(),
          },
          Instruction::Ret { value: (width..width + 8).collect() },
        ],
        is_mutable: false,
      }],
      entries: vec![Entry {
        name: "sum64".into(),
        function: 0,
        inputs: vec![IoType::Field; width],
        output: None,
      }],
    }
    .check_with(field)
    .unwrap();
    let mut channels = HintChannels::new();
    aiur::library::u64::register(&mut channels, field).unwrap();
    let prepared = p.prepare_hint_channels(&[], &channels).unwrap();
    for operands in [
      [0u64, 0, 0],
      [u64::MAX, 1, u64::MAX],
      [0x0000_0000_ffff_ffff, 1, 0x0000_0001_0000_0000],
      [0x6a09_e667_f3bc_c908, 0xbb67_ae85_84ca_a73b, 0x3c6e_f372_fe94_f82b],
    ] {
      let input: Vec<_> = operands[..words]
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .map(|b| field.from_u64(u64::from(b)))
        .collect();
      let result = prepared.execute("sum64", input).unwrap();
      let expected =
        operands[..words].iter().copied().fold(0u64, u64::wrapping_add);
      let got_bytes: [u8; 8] = std::array::from_fn(|i| {
        u8::try_from(field.try_to_u64(result.output[i]).unwrap()).unwrap()
      });
      assert_eq!(u64::from_le_bytes(got_bytes), expected);
    }
  }
}

fn exercise_ext5_inverse<B: FieldBackend<Word = u64>>(field: B) {
  let ext5 = Type::Tuple { items: vec![Type::Field; 5] };
  let p = Program {
    version: VERSION,
    modulus: field.modulus(),
    no_memoize: false,
    enums: vec![],
    tables: vec![],
    maps: vec![],
    functions: vec![Function {
      name: "inv5".into(),
      params: vec![Type::Field; 5],
      result: ext5.clone(),
      registers: 10,
      code: vec![
        Instruction::Hint {
          channel: "goldilocks.ext5_inverse".into(),
          key_type: ext5.clone(),
          r#type: ext5,
          key: (0..5).collect(),
          dest: (5..10).collect(),
        },
        Instruction::Ret { value: (5..10).collect() },
      ],
      is_mutable: false,
    }],
    entries: vec![Entry {
      name: "inv5".into(),
      function: 0,
      inputs: vec![IoType::Field; 5],
      output: None,
    }],
  }
  .check_with(field)
  .unwrap();
  let mut channels = HintChannels::new();
  aiur::library::goldilocks::register_ext5(&mut channels, field).unwrap();
  let prepared = p.prepare_hint_channels(&[], &channels).unwrap();
  for coeffs in [
    [1u64, 0, 0, 0, 0],
    [0, 1, 0, 0, 0],
    [3, 7, 11, 13, 17],
    [0xffff_ffff_0000_0000, 123456789, 9876543210, 42, 7777777],
  ] {
    let input: Vec<_> = coeffs.iter().map(|&c| field.from_u64(c)).collect();
    let result = prepared.execute("inv5", input).unwrap();
    let a = ExtVal5::from_basis_coefficients_fn(|i| Goldilocks::new(coeffs[i]));
    let inv = ExtVal5::from_basis_coefficients_fn(|i| {
      Goldilocks::new(field.try_to_u64(result.output[i]).unwrap())
    });
    assert_eq!(a * inv, ExtVal5::ONE);
  }
}

#[test]
fn v7_u64_add_and_ext5_inverse_hints_match_native() {
  let gl = PrimeField::new(Goldilocks::ORDER_U64).unwrap();
  exercise_u64_adds(gl);
  exercise_ext5_inverse(gl);
  let native = NativeField::<Goldilocks>::new();
  exercise_u64_adds(native);
  exercise_ext5_inverse(native);
}

#[cfg(feature = "stark")]
#[test]
fn v7_primitives_aiur_execute_and_prove_on_cpu() {
  use aiur::{
    artifact::Package,
    maps::MapOverrides,
    trace::{
      TracePlan,
      stark::{V7Backend, V7Parameters},
    },
  };
  use multi_stark::p3_adapter::domain_blake2b::{
    Blake2bDomain, bytes_to_digest64,
  };
  let path = std::env::var("IX_V7_PRIMITIVES_IXA").ok();
  let Some(path) = path else {
    return;
  };
  let bytes = std::fs::read(&path).expect("read v7-primitives.ixa");
  let pkg = Package::decode(&bytes).expect("decode package");
  let field = NativeField::<Goldilocks>::new();
  let program = pkg.program.check_with(field).expect("check program");
  let trace = pkg.trace.expect("trace artifact present");
  let plan = TracePlan::new(&program, trace).expect("trace plan");

  let mut channels = HintChannels::new();
  aiur::library::u32::register(&mut channels, field).unwrap();
  aiur::library::u64::register(&mut channels, field).unwrap();
  aiur::library::goldilocks::register_ext5(&mut channels, field).unwrap();
  let mut maps = MapOverrides::new();
  aiur::library::u8::register_maps(&program, &mut maps).unwrap();
  let prepared = program
    .prepare_hint_channels(&[], &channels)
    .unwrap()
    .with_map_overrides(&maps)
    .unwrap();

  let a_u64 = [3u64, 7, 11, 13, 17];
  let b_u64 = [19u64, 23, 29, 31, 37];
  let args: Vec<Goldilocks> =
    a_u64.iter().chain(&b_u64).map(|&v| Goldilocks::new(v)).collect();
  let exec = prepared
    .execute("V7Entry::verify_v7_roundtrip", args.clone())
    .expect("execute V7Entry::verify_v7_roundtrip");

  // Cross-check bit-exact against native Rust `ExtVal5` + `Blake2bDomain`:
  let a = ExtVal5::from_basis_coefficients_fn(|i| Goldilocks::new(a_u64[i]));
  let b = ExtVal5::from_basis_coefficients_fn(|i| Goldilocks::new(b_u64[i]));
  let prod = a * b;
  let mut h0 = [0u64; 8];
  // Compute v7_merkle_leaf_init words directly from RFC 7693 IV ^ params:
  let iv: [u64; 8] = [
    0x6a09e667f3bcc908,
    0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b,
    0xa54ff53a5f1d36f1,
    0x510e527fade682d1,
    0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b,
    0x5be0cd19137e2179,
  ];
  h0.copy_from_slice(&iv);
  h0[0] ^= 0x0101_0040;
  let p = Blake2bDomain::V7MerkleLeaf.personal();
  h0[6] ^= u64::from_le_bytes(p[0..8].try_into().unwrap());
  h0[7] ^= u64::from_le_bytes(p[8..16].try_into().unwrap());
  let node = Blake2bDomain::V7MerkleCompress.compress_words(&h0, &h0);
  let mut sqz_in = [0u8; 80];
  sqz_in[0..8].copy_from_slice(&1u64.to_le_bytes());
  for (i, &w) in node.iter().enumerate() {
    sqz_in[8 + 8 * i..16 + 8 * i].copy_from_slice(&w.to_le_bytes());
  }
  sqz_in[72..80].copy_from_slice(&0u64.to_le_bytes());
  let sqz_words = bytes_to_digest64(
    &Blake2bDomain::V7TranscriptSqueezeBatch.hash_bytes(&sqz_in),
  );
  let chal =
    ExtVal5::from_basis_coefficients_fn(|i| Goldilocks::new(sqz_words[i]));
  let expected = prod + chal;
  let exp_coeffs: &[Goldilocks] = expected.as_basis_coefficients_slice();
  assert_eq!(
    exec.output.as_slice(),
    exp_coeffs,
    "in-circuit Aiur Blake2b512 + GoldilocksExt5 output must match Rust bit-for-bit!"
  );

  // Now PROVE and VERIFY the entire Blake2b512 + GoldilocksExt5 Aiur circuit
  // using Protocol v7 (`V7Backend`, Goldilocks^5 + BLAKE2b-512 + Stage-1 pinning)!
  let params = V7Parameters {
    log_blowup: 3,
    num_queries: 16,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 8,
    max_log_arity: 1,
    log_final_poly_len: 0,
  };
  let backend = V7Backend::new_below_floor(&plan, params).expect("v7 backend");
  let witness = backend
    .generate(&exec, "V7Entry::verify_v7_roundtrip", &args)
    .expect("generate witness");
  let proof = backend
    .prove("V7Entry::verify_v7_roundtrip", &args, &exec.output, witness)
    .expect("v7 prove");
  backend
    .verify("V7Entry::verify_v7_roundtrip", &args, &exec.output, &proof)
    .expect("v7 verify");
  // Tampered output must fail verification!
  let mut bad_out = exec.output.clone();
  bad_out[0] += Goldilocks::ONE;
  assert!(
    backend
      .verify("V7Entry::verify_v7_roundtrip", &args, &bad_out, &proof)
      .is_err()
  );
}

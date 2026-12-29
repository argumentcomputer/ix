#![cfg(feature = "stark")]
//! Tests for the optimized Mutable AIR compiler (`crates/aiur/src/trace/stark/ram.rs`):
//! - Affine expression folding (`Add`, `Sub`, `Neg`, const `Mul`/`Div`, `cur_ts + 1`)
//! - Exact mutually exclusive CFG block column sharing & Phi coalescing
//! - Mutually exclusive LogUp lookup merging with pooled mux columns
//! - Dead error-branch folding & degree-2 inverse-free exhaustive switches
//! - Width/lookup regression checks on real Lean-exported `ixcc_fbip_*.ixa` fixtures
//! - Adversarial negative controls targeting shared columns, merged lookups,
//!   mux constraints, collapsed `AssertNeq`, and exhaustive switches.

use aiur::{
  artifact::Package,
  bytecode::{
    Binary, Entry, Function, Instruction as Op, Program, Type, VERSION,
  },
  hints::HintChannels,
  trace::stark::{MutableStarkBackend, Parameters},
  value::IoType,
};
use multi_stark::{
  p3_field::{PrimeCharacteristicRing, PrimeField64},
  p3_matrix::dense::RowMajorMatrix,
  types::Val,
};

const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;

fn fast_params() -> Parameters {
  Parameters {
    log_blowup: 2,
    num_queries: 16,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 0,
  }
}

fn mut_ptr(target: Type) -> Type {
  Type::MutPtr { target: Box::new(target) }
}

fn make_program(functions: Vec<Function>, entries: Vec<Entry>) -> Program {
  Program {
    version: VERSION,
    modulus: GOLDILOCKS,
    no_memoize: true,
    functions,
    enums: vec![],
    tables: vec![],
    maps: vec![],
    entries,
  }
}

/// Hint channels matching `IxCC` `PrimSpec` (used by `ixcc_fbip_*.ixa`).
fn ixcc_prim_hints() -> HintChannels<u64> {
  let mut channels = HintChannels::new();
  let pair = Type::Tuple { items: vec![Type::Field; 2] };
  let triple = Type::Tuple { items: vec![Type::Field; 3] };
  let quad = Type::Tuple { items: vec![Type::Field; 4] };
  let quint = Type::Tuple { items: vec![Type::Field; 5] };
  let oct = Type::Tuple { items: vec![Type::Field; 8] };

  channels
    .insert_fixed::<1, 2>("prim.range16", Type::Field, pair.clone(), |[x]| {
      Ok([x & 0xffu64, (x >> 8) & 0xffu64])
    })
    .unwrap();
  channels
    .insert_fixed::<1, 2>("prim.split16", Type::Field, pair.clone(), |[x]| {
      Ok([x & 0xffffu64, (x >> 16) & 0xffffu64])
    })
    .unwrap();
  channels
    .insert_fixed::<1, 4>("prim.range31", Type::Field, quad.clone(), |[x]| {
      Ok([
        x & 0xffu64,
        (x >> 8) & 0xffu64,
        (x >> 16) & 0xffu64,
        (x >> 24) & 0x7fu64,
      ])
    })
    .unwrap();
  channels
    .insert_fixed::<1, 4>("prim.range32", Type::Field, quad.clone(), |[x]| {
      Ok([
        x & 0xffu64,
        (x >> 8) & 0xffu64,
        (x >> 16) & 0xffu64,
        (x >> 24) & 0xffu64,
      ])
    })
    .unwrap();
  channels
    .insert_fixed::<2, 2>("prim.sub31", pair.clone(), pair.clone(), |[a, b]| {
      if a < b { Ok([1, b - a - 1]) } else { Ok([0, a - b]) }
    })
    .unwrap();
  channels
    .insert_fixed::<2, 2>("prim.blt31", pair.clone(), pair.clone(), |[a, b]| {
      if a < b { Ok([1, b - a - 1]) } else { Ok([0, a - b]) }
    })
    .unwrap();
  channels
    .insert_fixed::<1, 2>(
      "prim.u64_of_field",
      Type::Field,
      pair.clone(),
      |[x]| Ok([x & 0xffff_ffffu64, (x >> 32) & 0x7fff_ffffu64]),
    )
    .unwrap();
  #[allow(clippy::cast_possible_truncation)]
  channels
    .insert_fixed::<4, 4>(
      "prim.u64_add_c",
      quad.clone(),
      quad.clone(),
      |[al, ah, bl, bh]| {
        let s0 = u128::from(al) + u128::from(bl);
        let r_lo = (s0 & 0xffff_ffff) as u64;
        let c_lo = (s0 >> 32) as u64;
        let s1 = u128::from(ah) + u128::from(bh) + u128::from(c_lo);
        let r_hi = (s1 & 0xffff_ffff) as u64;
        let c_hi = (s1 >> 32) as u64;
        Ok([r_lo, c_lo, r_hi, c_hi])
      },
    )
    .unwrap();
  #[allow(clippy::cast_possible_truncation)]
  channels
    .insert_fixed::<4, 4>(
      "prim.u64_sub_b",
      quad.clone(),
      quad.clone(),
      |[al, ah, bl, bh]| {
        let (al, ah, bl, bh) =
          (u128::from(al), u128::from(ah), u128::from(bl), u128::from(bh));
        let br0: u128 = u128::from(al < bl);
        let r_lo = (al + (br0 << 32) - bl) as u64;
        let br1: u128 = u128::from(ah < bh + br0);
        let r_hi = (ah + (br1 << 32) - (bh + br0)) as u64;
        Ok([r_lo, br0 as u64, r_hi, br1 as u64])
      },
    )
    .unwrap();
  #[allow(clippy::cast_possible_truncation)]
  channels
    .insert_fixed::<4, 4>(
      "prim.u64_mul_w",
      quad.clone(),
      quad.clone(),
      |[al, ah, bl, bh]| {
        let (al, ah, bl, bh) =
          (u128::from(al), u128::from(ah), u128::from(bl), u128::from(bh));
        let (a0, a1, a2, a3) = (al & 0xffff, al >> 16, ah & 0xffff, ah >> 16);
        let (b0, b1, b2, b3) = (bl & 0xffff, bl >> 16, bh & 0xffff, bh >> 16);
        let s0 = a0 * b0 + ((a0 * b1 + a1 * b0) << 16);
        let r_lo = (s0 & 0xffff_ffff) as u64;
        let k1 = s0 >> 32;
        let s1 = k1
          + (a0 * b2 + a1 * b1 + a2 * b0)
          + ((a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) << 16);
        let r_hi = (s1 & 0xffff_ffff) as u64;
        let k2 = s1 >> 32;
        Ok([r_lo, k1 as u64, r_hi, k2 as u64])
      },
    )
    .unwrap();
  #[allow(clippy::cast_possible_truncation)]
  channels
    .insert_fixed::<4, 4>(
      "prim.u64_divmod",
      quad.clone(),
      quad.clone(),
      |[al, ah, bl, bh]| {
        let a = u128::from(al) + (u128::from(ah) << 32);
        let b = u128::from(bl) + (u128::from(bh) << 32);
        if let Some(q) = a.checked_div(b) {
          let r = a % b;
          Ok([
            (q & 0xffff_ffff) as u64,
            (q >> 32) as u64,
            (r & 0xffff_ffff) as u64,
            (r >> 32) as u64,
          ])
        } else {
          Ok([0, 0, al, ah])
        }
      },
    )
    .unwrap();
  channels
    .insert_fixed::<2, 4>("prim.u8_bitops", pair.clone(), quad, |[a, b]| {
      Ok([a & 0xfu64, (a >> 4) & 0xfu64, b & 0xfu64, (b >> 4) & 0xfu64])
    })
    .unwrap();
  channels
    .insert_fixed::<2, 8>("prim.u32_bitops", pair, oct, |[a, b]| {
      Ok([
        a & 0xffu64,
        (a >> 8) & 0xffu64,
        (a >> 16) & 0xffu64,
        (a >> 24) & 0xffu64,
        b & 0xffu64,
        (b >> 8) & 0xffu64,
        (b >> 16) & 0xffu64,
        (b >> 24) & 0xffu64,
      ])
    })
    .unwrap();
  channels
    .insert_fixed::<1, 1>("prim.u64_pow2", Type::Field, Type::Field, |[k]| {
      Ok([if k < 32 { 0 } else { 1 }])
    })
    .unwrap();
  channels
    .insert_fixed::<3, 5>(
      "prim.u64_shr_k",
      triple.clone(),
      quint.clone(),
      |[al, ah, k]| {
        if k < 32 {
          let p = 1u64 << k;
          Ok([0, al / p, al % p, ah / p, ah % p])
        } else {
          let m = (k - 32) % 32;
          let p = 1u64 << m;
          Ok([1, 0, 0, ah / p, ah % p])
        }
      },
    )
    .unwrap();
  channels
    .insert_fixed::<3, 5>("prim.u64_shl_k", triple, quint, |[al, ah, k]| {
      if k < 32 {
        if k == 0 {
          Ok([0, al, 0, ah, 0])
        } else {
          let pc = 1u64 << (32 - k);
          Ok([0, al % pc, al / pc, ah % pc, ah / pc])
        }
      } else {
        let m = (k - 32) % 32;
        if m == 0 {
          Ok([1, al, 0, 0, 0])
        } else {
          let pc = 1u64 << (32 - m);
          Ok([1, al % pc, al / pc, 0, 0])
        }
      }
    })
    .unwrap();
  channels
    .insert_fixed::<1, 1>("prim.u32_ge64", Type::Field, Type::Field, |[b]| {
      Ok([u64::from(b >= 64)])
    })
    .unwrap();
  channels
}

/// Build a 16-arm match program (`exhaustive == true` ends in `Fail`;
/// `exhaustive == false` ends in a live default arm) where EVERY arm performs
/// `Read`, `Add`/`Sub`, `Mul`, `Write`, `SliceRead`, and a mutable `Call`.
fn sixteen_arm_match_program(exhaustive: bool) -> Program {
  let pair = Type::Tuple { items: vec![Type::Field, Type::Field] };

  // fn 0: mut fn bump_cell(p: MutPtr<Field>, delta: Field) -> Field
  let bump_cell = Function {
    name: "bump_cell".into(),
    params: vec![mut_ptr(Type::Field), Type::Field],
    result: Type::Field,
    registers: 4,
    is_mutable: true,
    code: vec![
      Op::Read { r#type: Type::Field, pointer: 0, dest: vec![2] },
      Op::Binary { dest: 3, operator: Binary::Add, left: 2, right: 1 },
      Op::Write { r#type: Type::Field, pointer: 0, values: vec![3] },
      Op::Ret { value: vec![3] },
    ],
  };

  // fn 1: mut fn dispatch16(tag: Field, x: Field) -> Field
  //   r0 = tag, r1 = x
  //   r2 = 10, r3 = 20 -> r4 = alloc(pair, [r2, r3])
  //   r5 = 100 -> r6 = alloc(Field, [r5])
  //   r7 = 5, r8 = 4 -> (r9, r10) = alloc_slice(Field, [r7], len=r8)
  //   r11 = result register written by every arm before jumping to join!
  let mut code = vec![
    Op::Literal { dest: 2, value: 10 },
    Op::Literal { dest: 3, value: 20 },
    Op::Alloc { r#type: pair.clone(), values: vec![2, 3], dest: 4 },
    Op::Literal { dest: 5, value: 100 },
    Op::Alloc { r#type: Type::Field, values: vec![5], dest: 6 },
    Op::Literal { dest: 7, value: 5 },
    Op::Literal { dest: 8, value: 4 },
    Op::AllocSlice {
      r#type: Type::Field,
      init: vec![7],
      len: 8,
      dest: vec![9, 10],
    },
  ];

  let mut next_reg = 12usize;
  let mut branch_pcs = Vec::with_capacity(16);
  let mut jump_pcs = Vec::with_capacity(16);

  for arm in 0u64..16 {
    let b_pc = code.len();
    branch_pcs.push(b_pc);
    code.push(Op::Branch { tests: vec![(0, arm)], otherwise: 0 }); // patched below

    let v0 = next_reg;
    let v1 = next_reg + 1;
    let c_arm = next_reg + 2;
    let sum1 = next_reg + 3;
    let prod = next_reg + 4;
    let diff1 = next_reg + 5;
    let idx_r = next_reg + 6;
    let sl_val = next_reg + 7;
    let call_res = next_reg + 8;
    let tot1 = next_reg + 9;
    next_reg += 10;

    code.push(Op::Read {
      r#type: pair.clone(),
      pointer: 4,
      dest: vec![v0, v1],
    });
    code.push(Op::Literal { dest: c_arm, value: arm + 1 });
    code.push(Op::Binary {
      dest: sum1,
      operator: Binary::Add,
      left: v0,
      right: c_arm,
    });
    code.push(Op::Binary {
      dest: prod,
      operator: Binary::Mul,
      left: sum1,
      right: 1,
    });
    code.push(Op::Binary {
      dest: diff1,
      operator: Binary::Sub,
      left: v1,
      right: c_arm,
    });
    code.push(Op::Write {
      r#type: pair.clone(),
      pointer: 4,
      values: vec![prod, diff1],
    });
    code.push(Op::Literal { dest: idx_r, value: arm % 4 });
    code.push(Op::SliceRead {
      r#type: Type::Field,
      slice: vec![9, 10],
      index: idx_r,
      dest: vec![sl_val],
    });
    code.push(Op::Call {
      function: 0,
      args: vec![6, c_arm],
      dest: vec![call_res],
    });
    code.push(Op::Binary {
      dest: tot1,
      operator: Binary::Add,
      left: prod,
      right: sl_val,
    });
    code.push(Op::Binary {
      dest: 11,
      operator: Binary::Add,
      left: tot1,
      right: call_res,
    });
    jump_pcs.push(code.len());
    code.push(Op::Jump { target: 0 }); // patched to join_pc
  }

  let default_pc = code.len();
  if exhaustive {
    code.push(Op::Fail { message: "bad tag".into() });
  } else {
    code.push(Op::Literal { dest: 11, value: 999 });
    jump_pcs.push(code.len());
    code.push(Op::Jump { target: 0 });
  }

  let join_pc = code.len();
  code.push(Op::Ret { value: vec![11] });

  // Patch branch `otherwise` targets and `jump` targets.
  for i in 0..16 {
    let next_pc = if i + 1 < 16 { branch_pcs[i + 1] } else { default_pc };
    if let Op::Branch { otherwise, .. } = &mut code[branch_pcs[i]] {
      *otherwise = next_pc;
    }
  }
  for jpc in jump_pcs {
    if let Op::Jump { target } = &mut code[jpc] {
      *target = join_pc;
    }
  }

  let dispatch16 = Function {
    name: "dispatch16".into(),
    params: vec![Type::Field, Type::Field],
    result: Type::Field,
    registers: next_reg,
    is_mutable: true,
    code,
  };

  make_program(
    vec![bump_cell, dispatch16],
    vec![Entry {
      name: "dispatch16".into(),
      function: 1,
      inputs: vec![IoType::Field, IoType::Field],
      output: Some(IoType::Field),
    }],
  )
}

#[test]
fn sixteen_arm_match_shares_columns_merges_lookups_and_proves_verifies() {
  let checked = sixteen_arm_match_program(true).check().unwrap();
  let backend =
    MutableStarkBackend::new_below_floor(&checked, fast_params()).unwrap();

  let c = &backend.system().circuits[1];
  let layout = backend.function_layout(1).unwrap();
  println!(
    "[16-arm exhaustive match] main_width={}, num_lookups={}, stage2_width={}, max_deg={}",
    c.main_width, c.num_lookups, c.stage_2_width, c.graph.max_constraint_degree
  );

  // Without optimization + Sorted `<MEM_TRACE:w>`, 16 arms x (Read(2) + Write(2)
  // + SliceRead(1) + Mul + Call + Add/Sub + Branch) + entry + join > 650 cols
  // and 358 lookups; with Sorted `<MEM_TRACE:w>` + column sharing + lookup
  // merging + linear `op` muxing, collapses to 46 cols and 14 lookups!
  assert!(
    c.main_width < 60,
    "expected <60 cols on 16-arm match with Sorted RAM, got main_width={}",
    c.main_width
  );
  assert!(
    c.num_lookups <= 16,
    "expected <=16 lookups on 16-arm match with Sorted RAM, got num_lookups={}",
    c.num_lookups
  );
  for (ci, circ) in backend.system().circuits.iter().enumerate() {
    assert!(
      circ.graph.max_constraint_degree <= 3,
      "circuit {ci} ({}) exceeded degree 3: {}",
      backend.circuit_names()[ci],
      circ.graph.max_constraint_degree
    );
  }

  // Verify ALL 16 Read sites share the exact same physical `value_cols`!
  assert_eq!(layout.read_sites.len(), 16);
  let r0 = &layout.read_sites[0];
  for (i, ri) in layout.read_sites.iter().enumerate().skip(1) {
    assert_eq!(
      ri.value_cols, r0.value_cols,
      "arm {i} Read should share value_cols with arm 0"
    );
  }

  // Prove & verify representative arms across the 16-way switch (first, middle, last).
  for tag in [0u64, 5, 11, 15] {
    let x = 7u64;
    let expected = (10 + (tag + 1)) * x + 5 + (100 + (tag + 1));
    let rec = checked.execute("dispatch16", vec![tag, x]).unwrap();
    assert_eq!(rec.output, vec![expected], "arm {tag} output");

    let proof = backend.prove("dispatch16", &[tag, x], &rec).unwrap();
    backend
      .verify("dispatch16", &[tag, x], &[expected], rec.final_clock, &proof)
      .unwrap();
    assert!(
      backend
        .verify(
          "dispatch16",
          &[tag, x],
          &[expected + 1],
          rec.final_clock,
          &proof
        )
        .is_err(),
      "tampered output on arm {tag} must be rejected"
    );
    assert!(
      backend
        .verify(
          "dispatch16",
          &[tag, x],
          &[expected],
          rec.final_clock + 1,
          &proof
        )
        .is_err(),
      "tampered clock on arm {tag} must be rejected"
    );
  }
}

#[test]
fn non_exhaustive_sixteen_arm_match_and_affine_arithmetic_compactness() {
  // 1. Non-exhaustive 16-arm match (with live default arm).
  let checked = sixteen_arm_match_program(false).check().unwrap();
  let backend =
    MutableStarkBackend::new_below_floor(&checked, fast_params()).unwrap();
  let c = &backend.system().circuits[1];
  println!(
    "[16-arm non-exhaustive match] main_width={}, num_lookups={}, stage2_width={}, max_deg={}",
    c.main_width, c.num_lookups, c.stage_2_width, c.graph.max_constraint_degree
  );
  assert!(
    c.main_width < 80,
    "expected <80 cols on non-exhaustive 16-arm match with Sorted RAM, got main_width={}",
    c.main_width
  );
  assert!(
    c.num_lookups <= 16,
    "expected <=16 lookups on non-exhaustive 16-arm match with Sorted RAM, got {}",
    c.num_lookups
  );
  assert!(c.graph.max_constraint_degree <= 3);

  for (tag, expected) in
    [(0u64, 11 * 3 + 5 + 101), (15u64, 26 * 3 + 5 + 116), (42u64, 999)]
  {
    let rec = checked.execute("dispatch16", vec![tag, 3]).unwrap();
    assert_eq!(rec.output, vec![expected]);
    let proof = backend.prove("dispatch16", &[tag, 3], &rec).unwrap();
    backend
      .verify("dispatch16", &[tag, 3], &[expected], rec.final_clock, &proof)
      .unwrap();
    assert!(
      backend
        .verify(
          "dispatch16",
          &[tag, 3],
          &[expected + 1],
          rec.final_clock,
          &proof
        )
        .is_err()
    );
  }

  // 2. Pure affine arithmetic compactness:
  //    pack4(b0, b1, b2, b3) = b0 + 256*b1 + 65536*b2 + 16777216*b3 (0 extra cols!)
  //    sum7(a0..a6) = a0 + a1 + a2 + a3 + a4 + a5 - a6 (exceeds MAX_AFFINE_TERMS=4 -> 1 materialized col!)
  let affine_prog = make_program(
    vec![
      Function {
        name: "pack4".into(),
        params: vec![Type::Field; 4],
        result: Type::Field,
        registers: 14,
        is_mutable: false,
        code: vec![
          Op::Literal { dest: 4, value: 256 },
          Op::Literal { dest: 5, value: 65536 },
          Op::Literal { dest: 6, value: 16_777_216 },
          Op::Binary { dest: 7, operator: Binary::Mul, left: 1, right: 4 },
          Op::Binary { dest: 8, operator: Binary::Mul, left: 2, right: 5 },
          Op::Binary { dest: 9, operator: Binary::Mul, left: 3, right: 6 },
          Op::Binary { dest: 10, operator: Binary::Add, left: 0, right: 7 },
          Op::Binary { dest: 11, operator: Binary::Add, left: 10, right: 8 },
          Op::Binary { dest: 12, operator: Binary::Add, left: 11, right: 9 },
          Op::Neg { dest: 13, source: 12 },
          Op::Neg { dest: 12, source: 13 },
          Op::Ret { value: vec![12] },
        ],
      },
      Function {
        name: "sum7".into(),
        params: vec![Type::Field; 7],
        result: Type::Field,
        registers: 13,
        is_mutable: false,
        code: vec![
          Op::Binary { dest: 7, operator: Binary::Add, left: 0, right: 1 },
          Op::Binary { dest: 8, operator: Binary::Add, left: 7, right: 2 },
          Op::Binary { dest: 9, operator: Binary::Add, left: 8, right: 3 },
          Op::Binary { dest: 10, operator: Binary::Add, left: 9, right: 4 },
          Op::Binary { dest: 11, operator: Binary::Add, left: 10, right: 5 },
          Op::Binary { dest: 12, operator: Binary::Sub, left: 11, right: 6 },
          Op::Ret { value: vec![12] },
        ],
      },
    ],
    vec![
      Entry {
        name: "pack4".into(),
        function: 0,
        inputs: vec![IoType::Field; 4],
        output: Some(IoType::Field),
      },
      Entry {
        name: "sum7".into(),
        function: 1,
        inputs: vec![IoType::Field; 7],
        output: Some(IoType::Field),
      },
    ],
  )
  .check()
  .unwrap();

  let aback =
    MutableStarkBackend::new_below_floor(&affine_prog, fast_params()).unwrap();
  // pack4 core = active(1) + 4 args + 1 out = 6 cols (0 extra witness cols vs 8 before!).
  assert_eq!(aback.system().circuits[0].main_width, 6);
  // sum7 core = active(1) + 7 args + 1 out = 9 + 1 materialized EvalAffine = 10 cols (vs 15 before!).
  assert_eq!(aback.system().circuits[1].main_width, 10);

  let r1 = affine_prog.execute("pack4", vec![1, 2, 3, 4]).unwrap();
  assert_eq!(r1.output, vec![1 + 2 * 256 + 3 * 65536 + 4 * 16_777_216]);
  let p1 = aback.prove("pack4", &[1, 2, 3, 4], &r1).unwrap();
  aback.verify("pack4", &[1, 2, 3, 4], &r1.output, 0, &p1).unwrap();

  let r2 =
    affine_prog.execute("sum7", vec![10, 20, 30, 40, 50, 60, 7]).unwrap();
  assert_eq!(r2.output, vec![203]);
  let p2 = aback.prove("sum7", &[10, 20, 30, 40, 50, 60, 7], &r2).unwrap();
  aback.verify("sum7", &[10, 20, 30, 40, 50, 60, 7], &[203], 0, &p2).unwrap();
  assert!(
    aback.verify("sum7", &[10, 20, 30, 40, 50, 60, 7], &[204], 0, &p2).is_err()
  );
}

#[test]
fn fourteen_arm_rc_dec_fanout_merges_quadratic_calls_to_linear() {
  // Models real IxCK `rt_rc_dec` with 14 constructors of arity 0..13:
  // Arm k makes k recursive calls + 1 free call (total 1+2+...+14 = 105 calls!).
  // Without optimization: >250 cols, 106+ lookups!
  // With optimization: merges all 105 calls into <= 15 lookups!
  let mut code = vec![];
  let mut next_reg = 3usize; // r0 = tag, r1 = depth, r2 = cell_ptr
  // Base case: if depth == 0 -> ret 0
  code.push(Op::Branch { tests: vec![(1, 0)], otherwise: 3 });
  code.push(Op::Literal { dest: next_reg, value: 0 });
  code.push(Op::Ret { value: vec![next_reg] });
  next_reg += 1;

  // r_d1 = depth - 1
  let r_one = next_reg;
  let r_d1 = next_reg + 1;
  next_reg += 2;
  code.push(Op::Literal { dest: r_one, value: 1 });
  code.push(Op::Binary {
    dest: r_d1,
    operator: Binary::Sub,
    left: 1,
    right: r_one,
  });

  let mut branch_pcs = Vec::with_capacity(14);
  let mut jump_pcs = Vec::with_capacity(14);
  let out_reg = next_reg;
  next_reg += 1;

  for k in 0usize..14 {
    branch_pcs.push(code.len());
    code.push(Op::Branch { tests: vec![(0, k as u64)], otherwise: 0 });
    let mut acc = r_one;
    for j in 0..k {
      let child_tag = next_reg;
      let call_out = next_reg + 1;
      let next_acc = next_reg + 2;
      next_reg += 3;
      code.push(Op::Literal { dest: child_tag, value: (j % 3) as u64 });
      code.push(Op::Call {
        function: 0,
        args: vec![child_tag, r_d1, 2],
        dest: vec![call_out],
      });
      code.push(Op::Binary {
        dest: next_acc,
        operator: Binary::Add,
        left: acc,
        right: call_out,
      });
      acc = next_acc;
    }
    // Every arm also calls free_cell(r2) (fn 1).
    let free_out = next_reg;
    next_reg += 1;
    code.push(Op::Call { function: 1, args: vec![2], dest: vec![free_out] });
    code.push(Op::Binary {
      dest: out_reg,
      operator: Binary::Add,
      left: acc,
      right: free_out,
    });
    jump_pcs.push(code.len());
    code.push(Op::Jump { target: 0 });
  }
  let fail_pc = code.len();
  code.push(Op::Fail { message: "bad ctor".into() });
  let join_pc = code.len();
  code.push(Op::Ret { value: vec![out_reg] });

  for i in 0..14 {
    let next_pc = if i + 1 < 14 { branch_pcs[i + 1] } else { fail_pc };
    if let Op::Branch { otherwise, .. } = &mut code[branch_pcs[i]] {
      *otherwise = next_pc;
    }
  }
  for jpc in jump_pcs {
    if let Op::Jump { target } = &mut code[jpc] {
      *target = join_pc;
    }
  }

  let prog = make_program(
    vec![
      Function {
        name: "rc_dec_14".into(),
        params: vec![Type::Field, Type::Field, mut_ptr(Type::Field)],
        result: Type::Field,
        registers: next_reg,
        is_mutable: true,
        code,
      },
      Function {
        name: "free_cell".into(),
        params: vec![mut_ptr(Type::Field)],
        result: Type::Field,
        registers: 2,
        is_mutable: true,
        code: vec![
          Op::Read { r#type: Type::Field, pointer: 0, dest: vec![1] },
          Op::Ret { value: vec![1] },
        ],
      },
      Function {
        name: "driver".into(),
        params: vec![Type::Field, Type::Field],
        result: Type::Field,
        registers: 5,
        is_mutable: true,
        code: vec![
          Op::Literal { dest: 2, value: 10 },
          Op::Alloc { r#type: Type::Field, values: vec![2], dest: 3 },
          Op::Call { function: 0, args: vec![0, 1, 3], dest: vec![4] },
          Op::Ret { value: vec![4] },
        ],
      },
    ],
    vec![Entry {
      name: "driver".into(),
      function: 2,
      inputs: vec![IoType::Field, IoType::Field],
      output: Some(IoType::Field),
    }],
  )
  .check()
  .unwrap();

  let backend =
    MutableStarkBackend::new_below_floor(&prog, fast_params()).unwrap();
  let c = &backend.system().circuits[0];
  println!(
    "[14-arm rc_dec fanout (105 raw calls)] main_width={}, num_lookups={}, stage2_width={}, max_deg={}",
    c.main_width, c.num_lookups, c.stage_2_width, c.graph.max_constraint_degree
  );
  // 105 raw CALL lookups + 1 receive = 106 raw lookups -> collapses to <= 17 lookups!
  assert!(
    c.num_lookups <= 17,
    "expected 105 calls to merge to <= 17 lookups, got {}",
    c.num_lookups
  );
  // Unoptimized width was > 450 cols -> collapses to < 90 cols!
  assert!(
    c.main_width < 90,
    "expected < 90 cols on 14-arm rc_dec, got {}",
    c.main_width
  );
  assert!(c.graph.max_constraint_degree <= 3);

  // Execute with tag=13, depth=1 (fires all 13 recursive calls + free_cell!).
  let rec = prog.execute("driver", vec![13, 1]).unwrap();
  assert_eq!(rec.output, vec![11]);
  let proof = backend.prove("driver", &[13, 1], &rec).unwrap();
  backend
    .verify("driver", &[13, 1], &rec.output, rec.final_clock, &proof)
    .unwrap();
  assert!(
    backend.verify("driver", &[13, 1], &[12], rec.final_clock, &proof).is_err()
  );
}

#[test]
fn ixcc_fbip_list_and_array_fixture_width_and_lookup_reductions() {
  struct FixtureCheck {
    label: &'static str,
    bytes: &'static [u8],
    max_total_main: usize,
    max_chip_main: usize,
    max_rc_dec_main: usize,
    max_ensure_unique_main: usize,
    max_total_lookups: usize,
    prove_cases: &'static [(&'static str, u64, u64)],
  }

  let fixtures = [
    FixtureCheck {
      label: "ixcc_fbip_list",
      bytes: include_bytes!("fixtures/ixcc_fbip_list.ixa"),
      // 93 functions (3 size-class CellS/M/L runtime + 47 8-bit PrimSpec fns)
      // with offloaded Sorted `<MEM_TRACE:w>` + unified 1-lookup `RAM` bus:
      // total_main=2229 (down from 2819), total_lookups=525 (down from 875),
      // max_main=103 (down from 132), rt_rc_dec=15, rt_ensure_unique=21.
      max_total_main: 2300,
      max_chip_main: 110,
      max_rc_dec_main: 18,
      max_ensure_unique_main: 24,
      max_total_lookups: 560,
      prove_cases: &[("main0", 5, 20), ("main1", 5, 35)],
    },
    FixtureCheck {
      label: "ixcc_fbip_array",
      bytes: include_bytes!("fixtures/ixcc_fbip_array.ixa"),
      // 93 functions (3 size-class CellS/M/L runtime + 47 8-bit PrimSpec fns):
      // total_main=2124 (down from 2601), total_lookups=516 (down from 790),
      // max_main=103 (down from 111), rt_rc_dec=15, rt_ensure_unique=21.
      max_total_main: 2200,
      max_chip_main: 110,
      max_rc_dec_main: 18,
      max_ensure_unique_main: 24,
      max_total_lookups: 550,
      prove_cases: &[
        ("main0", 4, 1_944_323_620_504_734_340),
        ("main1", 4, 2_106_795_716_588_200_736),
      ],
    },
  ];

  for fx in fixtures {
    let pkg = Package::decode(fx.bytes).unwrap();
    let checked = pkg.program.check().unwrap();
    let backend =
      MutableStarkBackend::new_below_floor(&checked, fast_params()).unwrap();
    let num_fns = checked.program().functions.len();

    let mut total_main = 0usize;
    let mut total_s2 = 0usize;
    let mut total_lookups = 0usize;
    let mut max_main = (0usize, String::new());
    let mut rc_dec_stats = None;
    let mut ensure_unique_stats = None;

    for i in 0..num_fns {
      let c = &backend.system().circuits[i];
      let name = &backend.circuit_names()[i];
      assert!(
        c.graph.max_constraint_degree <= 3,
        "{}: circuit {name} exceeded degree 3 ({})",
        fx.label,
        c.graph.max_constraint_degree
      );
      total_main += c.main_width;
      total_s2 += c.stage_2_width;
      total_lookups += c.num_lookups;
      if c.main_width > max_main.0 {
        max_main = (c.main_width, name.clone());
      }
      if name == "rt_rc_dec" {
        rc_dec_stats = Some((c.main_width, c.num_lookups, c.stage_2_width));
      }
      if name == "rt_ensure_unique" {
        ensure_unique_stats =
          Some((c.main_width, c.num_lookups, c.stage_2_width));
      }
    }

    let rc = rc_dec_stats.expect("rt_rc_dec circuit");
    let eu = ensure_unique_stats.expect("rt_ensure_unique circuit");
    println!(
      "[{}] total_main={total_main}, total_s2={total_s2}, total_lookups={total_lookups}, max_main={} ({}), rt_rc_dec=(main={}, lk={}, s2={}), rt_ensure_unique=(main={}, lk={}, s2={})",
      fx.label, max_main.0, max_main.1, rc.0, rc.1, rc.2, eu.0, eu.1, eu.2
    );

    assert!(total_main <= fx.max_total_main);
    assert!(max_main.0 <= fx.max_chip_main);
    assert!(rc.0 <= fx.max_rc_dec_main);
    assert!(eu.0 <= fx.max_ensure_unique_main);
    assert!(total_lookups <= fx.max_total_lookups);

    // End-to-end real Goldilocks STARK prove + verify + tamper rejection.
    let hints = checked.prepare_hint_channels(&[], &ixcc_prim_hints()).unwrap();
    for &(entry, n, expected) in fx.prove_cases {
      let rec = hints.execute(entry, vec![n]).unwrap();
      assert_eq!(rec.output, vec![expected]);
      let proof = backend.prove(entry, &[n], &rec).unwrap();
      backend
        .verify(entry, &[n], &[expected], rec.final_clock, &proof)
        .unwrap();
      assert!(
        backend
          .verify(entry, &[n], &[expected ^ 1], rec.final_clock, &proof)
          .is_err()
      );
    }
  }
}

/// Helper: 4-arm exhaustive match where every arm performs a `Read` of cell `p`
/// (after an entry `Alloc(10)` + `Write(99)`) and calls `bump(q, x + (arm+1)*100)`.
/// Passing the dynamic non-constant `AffineExpr` `x + (arm+1)*100` ensures the
/// merged `CALL bump` lookup allocates a real pooled `mux_col` so adversarial
/// mux-column tampering can be directly tested!
fn four_arm_shared_ram_and_call_program() -> Program {
  // fn 0: mut fn bump(q: MutPtr<Field>, delta: Field) -> Field
  let bump = Function {
    name: "bump".into(),
    params: vec![mut_ptr(Type::Field), Type::Field],
    result: Type::Field,
    registers: 4,
    is_mutable: true,
    code: vec![
      Op::Read { r#type: Type::Field, pointer: 0, dest: vec![2] },
      Op::Binary { dest: 3, operator: Binary::Add, left: 2, right: 1 },
      Op::Write { r#type: Type::Field, pointer: 0, values: vec![3] },
      Op::Ret { value: vec![3] },
    ],
  };

  // fn 1: mut fn four_arms(tag: Field, x: Field) -> Field
  //   r2 = 10 -> r3 = alloc(Field, [r2])     // t=1 -> 2, addr=0, val=10
  //   r4 = 99 -> write(Field, r3, [r4])      // t=2 -> 3, addr=0, val=99
  //   r5 = 5  -> r6 = alloc(Field, [r5])     // t=3 -> 4, addr=1, val=5
  //   match tag:
  //     arm in 0..4:
  //       rv = read(r3); cv = (arm+1)*100; dv = x + cv; bv = bump(r6, dv); ret rv + bv
  //     _: fail
  let mut code = vec![
    Op::Literal { dest: 2, value: 10 },
    Op::Alloc { r#type: Type::Field, values: vec![2], dest: 3 },
    Op::Literal { dest: 4, value: 99 },
    Op::Write { r#type: Type::Field, pointer: 3, values: vec![4] },
    Op::Literal { dest: 5, value: 5 },
    Op::Alloc { r#type: Type::Field, values: vec![5], dest: 6 },
  ];
  let mut branch_pcs = Vec::new();
  let mut next_reg = 7usize;
  for arm in 0u64..4 {
    branch_pcs.push(code.len());
    code.push(Op::Branch { tests: vec![(0, arm)], otherwise: 0 });
    let rv = next_reg;
    let cv = next_reg + 1;
    let dv = next_reg + 2;
    let bv = next_reg + 3;
    let out = next_reg + 4;
    next_reg += 5;
    code.push(Op::Read { r#type: Type::Field, pointer: 3, dest: vec![rv] });
    code.push(Op::Literal { dest: cv, value: (arm + 1) * 100 });
    code.push(Op::Binary {
      dest: dv,
      operator: Binary::Add,
      left: 1,
      right: cv,
    });
    code.push(Op::Call { function: 0, args: vec![6, dv], dest: vec![bv] });
    code.push(Op::Binary {
      dest: out,
      operator: Binary::Add,
      left: rv,
      right: bv,
    });
    code.push(Op::Ret { value: vec![out] });
  }
  let fail_pc = code.len();
  code.push(Op::Fail { message: "bad tag".into() });
  for i in 0..4 {
    let next_pc = if i + 1 < 4 { branch_pcs[i + 1] } else { fail_pc };
    if let Op::Branch { otherwise, .. } = &mut code[branch_pcs[i]] {
      *otherwise = next_pc;
    }
  }

  let four_arms = Function {
    name: "four_arms".into(),
    params: vec![Type::Field, Type::Field],
    result: Type::Field,
    registers: next_reg,
    is_mutable: true,
    code,
  };

  make_program(
    vec![bump, four_arms],
    vec![Entry {
      name: "four_arms".into(),
      function: 1,
      inputs: vec![IoType::Field, IoType::Field],
      output: Some(IoType::Field),
    }],
  )
}

#[test]
fn unified_mutually_exclusive_ram_ops_merge_into_one_lookup_with_linear_op() {
  // 4-arm exhaustive switch where mutually exclusive arms perform Alloc (op=0),
  // Read (op=1), Write (op=2), and SliceRead (op=1) on width-1 RAM.
  // All 4 mutually exclusive RAM lookups MUST merge into ONE RAM lookup with
  // 0 extra mux column for the constant `op` position!
  let prog = make_program(
    vec![Function {
      name: "mixed_ram_arms".into(),
      params: vec![Type::Field, Type::Field],
      result: Type::Field,
      registers: 16,
      is_mutable: true,
      code: vec![
        // Entry: p = alloc(10), s = alloc_slice(init=20, len=2)
        Op::Literal { dest: 2, value: 10 },
        Op::Alloc { r#type: Type::Field, values: vec![2], dest: 3 },
        Op::Literal { dest: 4, value: 20 },
        Op::Literal { dest: 5, value: 2 },
        Op::AllocSlice {
          r#type: Type::Field,
          init: vec![4],
          len: 5,
          dest: vec![6, 7],
        },
        // arm 0: Alloc(x) -> ret x
        Op::Branch { tests: vec![(0, 0)], otherwise: 8 },
        Op::Alloc { r#type: Type::Field, values: vec![1], dest: 8 },
        Op::Ret { value: vec![1] },
        // arm 1: Read(p) -> ret val
        Op::Branch { tests: vec![(0, 1)], otherwise: 11 },
        Op::Read { r#type: Type::Field, pointer: 3, dest: vec![9] },
        Op::Ret { value: vec![9] },
        // arm 2: Write(p, x) -> ret x
        Op::Branch { tests: vec![(0, 2)], otherwise: 14 },
        Op::Write { r#type: Type::Field, pointer: 3, values: vec![1] },
        Op::Ret { value: vec![1] },
        // arm 3: SliceRead(s, 1) -> ret val
        Op::Branch { tests: vec![(0, 3)], otherwise: 18 },
        Op::Literal { dest: 10, value: 1 },
        Op::SliceRead {
          r#type: Type::Field,
          slice: vec![6, 7],
          index: 10,
          dest: vec![11],
        },
        Op::Ret { value: vec![11] },
        Op::Fail { message: "bad tag".into() },
      ],
    }],
    vec![Entry {
      name: "mixed_ram_arms".into(),
      function: 0,
      inputs: vec![IoType::Field, IoType::Field],
      output: Some(IoType::Field),
    }],
  )
  .check()
  .unwrap();

  let backend =
    MutableStarkBackend::new_below_floor(&prog, fast_params()).unwrap();
  let c = &backend.system().circuits[0];
  assert!(c.graph.max_constraint_degree <= 3);
  // Lookups: 1 recv + 1 entry Alloc RAM + 1 entry AllocSlice SLICE_INIT +
  // 1 MERGED arm RAM (Alloc+Read+Write+SliceRead!) + 6 SliceRead bounds RANGE16 = 10!
  assert_eq!(
    c.num_lookups, 10,
    "expected all 4 mutually exclusive Alloc/Read/Write/SliceRead ops to merge into 1 RAM lookup"
  );

  for (tag, x, expected) in
    [(0u64, 77u64, 77u64), (1, 77, 10), (2, 77, 77), (3, 77, 20)]
  {
    let rec = prog.execute("mixed_ram_arms", vec![tag, x]).unwrap();
    assert_eq!(rec.output, vec![expected]);
    let proof = backend.prove("mixed_ram_arms", &[tag, x], &rec).unwrap();
    backend
      .verify("mixed_ram_arms", &[tag, x], &[expected], rec.final_clock, &proof)
      .unwrap();
    assert!(
      backend
        .verify(
          "mixed_ram_arms",
          &[tag, x],
          &[expected + 1],
          rec.final_clock,
          &proof
        )
        .is_err()
    );
  }
}

#[test]
fn adversarial_shared_ram_and_mem_trace_tampering_rejected() {
  let prog = four_arm_shared_ram_and_call_program().check().unwrap();
  let backend =
    MutableStarkBackend::new_below_floor(&prog, fast_params()).unwrap();

  let layout = backend.function_layout(1).unwrap();
  assert_eq!(layout.read_sites.len(), 4);
  // Confirm the 4 arm Read sites genuinely SHARE physical `value_cols`!
  let r0 = &layout.read_sites[0];
  for (i, ri) in layout.read_sites.iter().enumerate().skip(1) {
    assert_eq!(ri.value_cols, r0.value_cols, "arm {i} shares value_cols");
  }
  // With Sorted `<MEM_TRACE:1>`, lookups collapse from 16 (Spice) down to 6:
  // 1 recv + 2 entry Alloc + 1 entry Write + 1 merged arm Read + 1 merged arm Call!
  let circ = &backend.system().circuits[1];
  assert_eq!(
    circ.num_lookups, 6,
    "expected 6 total lookups on four_arms with Sorted RAM, got {}",
    circ.num_lookups
  );

  // Honest execution of arm 0 with x=7: read(addr 0)=99 + bump(addr 1, 107)=112 -> 211.
  let rec = prog.execute("four_arms", vec![0, 7]).unwrap();
  assert_eq!(rec.output, vec![211]);
  let honest = backend.prove("four_arms", &[0, 7], &rec).unwrap();
  backend
    .verify("four_arms", &[0, 7], &[211], rec.final_clock, &honest)
    .unwrap();

  let mt_ci = backend.mem_trace_circuit_index(1).unwrap();
  let mt_w = 8;

  // Attack A: Stale read via SHARED `value_cols` + matching `<MEM_TRACE:1>` tamper:
  // Read at ts=4 returns stale val=10 instead of 99. Both function chip and
  // `<MEM_TRACE:1>` agree on the `RAM` bus — ONLY `<MEM_TRACE:1>` read consistency rejects!
  let mut stale = backend.build_traces(&rec).unwrap();
  {
    let vals = &mut stale[layout.circuit_index].values;
    vals[r0.value_cols[0]] = Val::from_u64(10);
    vals[layout.out_cols[0]] = Val::from_u64(122); // 10 + 112
  }
  // `<MEM_TRACE:1>` row 2 is Read(addr=0, ts=4, val=99) -> tamper val to 10.
  assert_eq!(stale[mt_ci].values[2 * mt_w + 3], Val::ONE);
  stale[mt_ci].values[2 * mt_w + 7] = Val::from_u64(10);

  let forged_stale = backend
    .prove_traces("four_arms", &[0, 7], &[122], rec.final_clock, stale)
    .unwrap();
  assert!(
    backend
      .verify("four_arms", &[0, 7], &[122], rec.final_clock, &forged_stale)
      .is_err(),
    "multi-stark MUST reject stale Read on shared value_cols + <MEM_TRACE:1>"
  );

  // Attack B: Execute arm 2 (tag=2, x=7 -> 99 + 312 = 411) and tamper `<MEM_TRACE:1>`
  // timestamp on the Read row to `ts = 2` (non-strict ordering vs Write at ts=2).
  let rec2 = prog.execute("four_arms", vec![2, 7]).unwrap();
  assert_eq!(rec2.output, vec![411]);
  let mut bad_ts = backend.build_traces(&rec2).unwrap();
  bad_ts[mt_ci].values[2 * mt_w + 2] = Val::from_u64(2);
  let forged_ts = backend
    .prove_traces("four_arms", &[2, 7], &[411], rec2.final_clock, bad_ts)
    .unwrap();
  assert!(
    backend
      .verify("four_arms", &[2, 7], &[411], rec2.final_clock, &forged_ts)
      .is_err(),
    "multi-stark MUST reject non-strict timestamp in <MEM_TRACE:1> on arm 2"
  );
}

#[test]
fn adversarial_merged_lookup_enable_and_selector_forgery_rejected() {
  let prog = four_arm_shared_ram_and_call_program().check().unwrap();
  let backend =
    MutableStarkBackend::new_below_floor(&prog, fast_params()).unwrap();
  let layout = backend.function_layout(1).unwrap();
  let bump_layout = backend.function_layout(0).unwrap();

  let rec0 = prog.execute("four_arms", vec![0, 7]).unwrap();
  let rec1 = prog.execute("four_arms", vec![1, 7]).unwrap();
  assert_eq!(rec0.output, vec![211]);
  assert_eq!(rec1.output, vec![311]);

  let t0 = backend.build_traces(&rec0).unwrap();
  let t1 = backend.build_traces(&rec1).unwrap();
  let w = layout.main_width;

  // Locate the arm-0 and arm-1 switch selector columns directly from the honest
  // traces (columns that are 1 on arm 0 / 0 on arm 1, and vice versa).
  let arm0_sel = (0..w)
    .find(|&c| {
      c != layout.active_col
        && t0[layout.circuit_index].values[c] == Val::ONE
        && t1[layout.circuit_index].values[c] == Val::ZERO
    })
    .expect("arm-0 selector column");
  let arm1_sel = (0..w)
    .find(|&c| {
      c != layout.active_col
        && t0[layout.circuit_index].values[c] == Val::ZERO
        && t1[layout.circuit_index].values[c] == Val::ONE
    })
    .expect("arm-1 selector column");

  // Locate the merged CALL mux column (holds x+100 = 107 on arm 0 and x+200 = 207 on arm 1!).
  let mux_col = (0..w)
    .find(|&c| {
      t0[layout.circuit_index].values[c] == Val::from_u64(107)
        && t1[layout.circuit_index].values[c] == Val::from_u64(207)
    })
    .expect("merged CALL delta mux column");

  // Attack A: Double-arm activation (forge merged lookup enable `arm0_sel + arm1_sel = 2`).
  let mut dbl = t0.clone();
  dbl[layout.circuit_index].values[arm1_sel] = Val::ONE;
  let forged_dbl = backend
    .prove_traces("four_arms", &[0, 7], &[211], rec0.final_clock, dbl)
    .unwrap();
  assert!(
    backend
      .verify("four_arms", &[0, 7], &[211], rec0.final_clock, &forged_dbl)
      .is_err(),
    "multi-stark MUST reject activating two mutually exclusive arms simultaneously"
  );

  // Attack B: Wrong-arm swap — start from arm 1's valid trace (outputs 311) and
  // only overwrite `arg_cols[0]` to `tag = 0`, attempting to claim four_arms(0, 7) = 311!
  let mut swap = t1.clone();
  swap[layout.circuit_index].values[layout.arg_cols[0]] = Val::ZERO;
  let forged_swap = backend
    .prove_traces("four_arms", &[0, 7], &[311], rec1.final_clock, swap)
    .unwrap();
  assert!(
    backend
      .verify("four_arms", &[0, 7], &[311], rec1.final_clock, &forged_swap)
      .is_err(),
    "multi-stark MUST reject taking arm 1 when tag == 0"
  );

  // Attack C: Tamper the merged CALL mux column on arm 0 from 107 -> 207 AND
  // simultaneously update `bump` chip, `<MEM_TRACE:1>`, and `out_cols[0]` to 311 so
  // CALL + RAM + `<MEM_TRACE:1>` + RANGE16 all balance — ONLY the mux constraint
  // `sum en_i * (mux_col - arg_i) = 0` rejects!
  let mut bad_mux = t0.clone();
  bad_mux[layout.circuit_index].values[mux_col] = Val::from_u64(207);
  // Also copy bump's result column and out_cols from t1 (since bump now returns 212).
  for c in 0..w {
    if t0[layout.circuit_index].values[c] == Val::from_u64(112)
      && t1[layout.circuit_index].values[c] == Val::from_u64(212)
    {
      bad_mux[layout.circuit_index].values[c] = Val::from_u64(212);
    }
  }
  bad_mux[layout.circuit_index].values[layout.out_cols[0]] = Val::from_u64(311);
  bad_mux[bump_layout.circuit_index] = t1[bump_layout.circuit_index].clone();
  let mt_ci = backend.mem_trace_circuit_index(1).unwrap();
  bad_mux[mt_ci] = t1[mt_ci].clone();

  let forged_mux = backend
    .prove_traces("four_arms", &[0, 7], &[311], rec0.final_clock, bad_mux)
    .unwrap();
  assert!(
    backend
      .verify("four_arms", &[0, 7], &[311], rec0.final_clock, &forged_mux)
      .is_err(),
    "multi-stark MUST reject tampering a merged-lookup mux column"
  );

  // Attack D: Padding-row selector activation (`active = 0`, `arm0_sel = 1`) on row 1.
  let mut pad_act = t0;
  let mut two_rows = pad_act[layout.circuit_index].values.clone();
  two_rows.resize(2 * w, Val::ZERO);
  two_rows[w + arm0_sel] = Val::ONE; // active = 0 on row 1, but arm0_sel = 1!
  pad_act[layout.circuit_index] = RowMajorMatrix::new(two_rows, w);
  let forged_pad = backend
    .prove_traces("four_arms", &[0, 7], &[211], rec0.final_clock, pad_act)
    .unwrap();
  assert!(
    backend
      .verify("four_arms", &[0, 7], &[211], rec0.final_clock, &forged_pad)
      .is_err(),
    "multi-stark MUST reject non-zero arm selector on inactive padding row"
  );
}

#[test]
fn adversarial_collapsed_assert_neq_and_exhaustive_switch_oob_rejected() {
  // fn 0: pure_guard_switch(x: Field, tag: Field, flag: Field) -> Field
  //   0: branch [(x, 0)] otherwise 4          // taken does assert_eq(0, 1) -> AssertNeq!
  //   1: r3 = 0
  //   2: r4 = 1
  //   3: assert_eq(r3, r4)
  //   4: branch [(tag, 0)] otherwise 7        // 3-way exhaustive switch on tag in {0,1,2}
  //   5: r5 = 10
  //   6: jump 14
  //   7: branch [(tag, 1)] otherwise 10
  //   8: r5 = 20
  //   9: jump 14
  //  10: branch [(tag, 2)] otherwise 13
  //  11: r5 = 30
  //  12: jump 14
  //  13: fail
  //  14: branch [(flag, 1)] otherwise 18      // live 2-way BranchSingle!
  //  15: r6 = 1
  //  16: r7 = r5 + r6
  //  17: ret r7
  //  18: r8 = 2
  //  19: r9 = r5 + r8
  //  20: ret r9
  let prog = make_program(
    vec![Function {
      name: "guard_switch".into(),
      params: vec![Type::Field, Type::Field, Type::Field],
      result: Type::Field,
      registers: 10,
      is_mutable: false,
      code: vec![
        Op::Branch { tests: vec![(0, 0)], otherwise: 4 },
        Op::Literal { dest: 3, value: 0 },
        Op::Literal { dest: 4, value: 1 },
        Op::AssertEq {
          left: vec![3],
          right: vec![4],
          message: Some("x must be non-zero".into()),
          runtime_check: true,
        },
        Op::Branch { tests: vec![(1, 0)], otherwise: 7 },
        Op::Literal { dest: 5, value: 10 },
        Op::Jump { target: 14 },
        Op::Branch { tests: vec![(1, 1)], otherwise: 10 },
        Op::Literal { dest: 5, value: 20 },
        Op::Jump { target: 14 },
        Op::Branch { tests: vec![(1, 2)], otherwise: 13 },
        Op::Literal { dest: 5, value: 30 },
        Op::Jump { target: 14 },
        Op::Fail { message: "bad tag".into() },
        Op::Branch { tests: vec![(2, 1)], otherwise: 18 },
        Op::Literal { dest: 6, value: 1 },
        Op::Binary { dest: 7, operator: Binary::Add, left: 5, right: 6 },
        Op::Ret { value: vec![7] },
        Op::Literal { dest: 8, value: 2 },
        Op::Binary { dest: 9, operator: Binary::Add, left: 5, right: 8 },
        Op::Ret { value: vec![9] },
      ],
    }],
    vec![Entry {
      name: "guard_switch".into(),
      function: 0,
      inputs: vec![IoType::Field, IoType::Field, IoType::Field],
      output: Some(IoType::Field),
    }],
  )
  .check()
  .unwrap();

  let backend =
    MutableStarkBackend::new_below_floor(&prog, fast_params()).unwrap();
  let layout = backend.function_layout(0).unwrap();
  assert!(backend.system().circuits[0].graph.max_constraint_degree <= 3);

  let rec = prog.execute("guard_switch", vec![5, 1, 1]).unwrap();
  assert_eq!(rec.output, vec![21]);
  let honest = backend.prove("guard_switch", &[5, 1, 1], &rec).unwrap();
  backend.verify("guard_switch", &[5, 1, 1], &[21], 0, &honest).unwrap();

  // Attack A: Forge x = 0 past collapsed `AssertNeq`!
  let mut zero_x = backend.build_traces(&rec).unwrap();
  zero_x[0].values[layout.arg_cols[0]] = Val::ZERO;
  let forged_x =
    backend.prove_traces("guard_switch", &[0, 1, 1], &[21], 0, zero_x).unwrap();
  assert!(
    backend.verify("guard_switch", &[0, 1, 1], &[21], 0, &forged_x).is_err(),
    "multi-stark MUST reject x == 0 past collapsed AssertNeq"
  );

  // Attack B: Forge out-of-range tag = 99 past `SwitchExhaustive`!
  let mut bad_tag = backend.build_traces(&rec).unwrap();
  bad_tag[0].values[layout.arg_cols[1]] = Val::from_u64(99);
  let forged_tag = backend
    .prove_traces("guard_switch", &[5, 99, 1], &[21], 0, bad_tag)
    .unwrap();
  assert!(
    backend.verify("guard_switch", &[5, 99, 1], &[21], 0, &forged_tag).is_err(),
    "multi-stark MUST reject out-of-range tag past SwitchExhaustive"
  );

  // Attack C: Flip `BranchSingle` flow selector on flag = 1 to claim the `other`
  // arm's output `22` instead of `21`!
  let rec_other = prog.execute("guard_switch", vec![5, 1, 0]).unwrap();
  assert_eq!(rec_other.output, vec![22]);
  let mut bad_flag = backend.build_traces(&rec_other).unwrap();
  // Set flag = 1 in the trace of flag = 0 (which took `other` arm and output 22).
  bad_flag[0].values[layout.arg_cols[2]] = Val::ONE;
  // Also make sure `inv` isn't what's tripping — even with arbitrary inv,
  // `(1 - taken) * (1 - 0 * inv) = 1 != 0` MUST reject!
  let forged_flag = backend
    .prove_traces("guard_switch", &[5, 1, 1], &[22], 0, bad_flag)
    .unwrap();
  assert!(
    backend.verify("guard_switch", &[5, 1, 1], &[22], 0, &forged_flag).is_err(),
    "multi-stark MUST reject taking other arm of BranchSingle when flag == 1"
  );
  // Sanity: verify `Val::as_canonical_u64` is exercised (no unused import).
  assert_eq!(Val::from_u64(21).as_canonical_u64(), 21);
}

#[test]
fn multi_test_exhaustive_switch_and_adversarial_tampering_rejected() {
  // fn 0: pure 6-arm 2-test exhaustive switch `(tag, ctor)` ending in `Fail`,
  // including a reordered test `[(1, 30), (0, 2)]` to verify canonical order
  // merging and repeated first-coordinate values across arms.
  //   (1, 10) -> 100
  //   (1, 20) -> 200
  //   (2, 10) -> 300
  //   (2, 30) -> 400   <-- encoded in reversed order [(1, 30), (0, 2)]!
  //   (3, 40) -> 500
  //   (3, 50) -> 600
  //   _       -> Fail
  let switch2d = Function {
    name: "switch2d".into(),
    params: vec![Type::Field, Type::Field],
    result: Type::Field,
    registers: 3,
    is_mutable: false,
    code: vec![
      Op::Branch { tests: vec![(0, 1), (1, 10)], otherwise: 3 },
      Op::Literal { dest: 2, value: 100 },
      Op::Ret { value: vec![2] },
      Op::Branch { tests: vec![(0, 1), (1, 20)], otherwise: 6 },
      Op::Literal { dest: 2, value: 200 },
      Op::Ret { value: vec![2] },
      Op::Branch { tests: vec![(0, 2), (1, 10)], otherwise: 9 },
      Op::Literal { dest: 2, value: 300 },
      Op::Ret { value: vec![2] },
      Op::Branch { tests: vec![(1, 30), (0, 2)], otherwise: 12 },
      Op::Literal { dest: 2, value: 400 },
      Op::Ret { value: vec![2] },
      Op::Branch { tests: vec![(0, 3), (1, 40)], otherwise: 15 },
      Op::Literal { dest: 2, value: 500 },
      Op::Ret { value: vec![2] },
      Op::Branch { tests: vec![(0, 3), (1, 50)], otherwise: 18 },
      Op::Literal { dest: 2, value: 600 },
      Op::Ret { value: vec![2] },
      Op::Fail { message: "bad tuple".into() },
    ],
  };

  // fn 1: non-exhaustive 2-test Bezout `BranchMulti` with live default arm:
  //   (a == 1 && b == 2) -> 100 else 200
  let bezout_branch = Function {
    name: "bezout_branch".into(),
    params: vec![Type::Field, Type::Field],
    result: Type::Field,
    registers: 3,
    is_mutable: false,
    code: vec![
      Op::Branch { tests: vec![(0, 1), (1, 2)], otherwise: 3 },
      Op::Literal { dest: 2, value: 100 },
      Op::Ret { value: vec![2] },
      Op::Literal { dest: 2, value: 200 },
      Op::Ret { value: vec![2] },
    ],
  };

  // fn 2: 2-test Bezout `AssertNotAllEq` (`taken -> Fail`):
  //   forbids (a == 1 && b == 2), returns a + b otherwise.
  let bezout_neq = Function {
    name: "bezout_neq".into(),
    params: vec![Type::Field, Type::Field],
    result: Type::Field,
    registers: 3,
    is_mutable: false,
    code: vec![
      Op::Branch { tests: vec![(0, 1), (1, 2)], otherwise: 2 },
      Op::Fail { message: "forbidden pair".into() },
      Op::Binary { dest: 2, operator: Binary::Add, left: 0, right: 1 },
      Op::Ret { value: vec![2] },
    ],
  };

  let prog = make_program(
    vec![switch2d, bezout_branch, bezout_neq],
    vec![
      Entry {
        name: "switch2d".into(),
        function: 0,
        inputs: vec![IoType::Field, IoType::Field],
        output: Some(IoType::Field),
      },
      Entry {
        name: "bezout_branch".into(),
        function: 1,
        inputs: vec![IoType::Field, IoType::Field],
        output: Some(IoType::Field),
      },
      Entry {
        name: "bezout_neq".into(),
        function: 2,
        inputs: vec![IoType::Field, IoType::Field],
        output: Some(IoType::Field),
      },
    ],
  )
  .check()
  .unwrap();

  let backend =
    MutableStarkBackend::new_below_floor(&prog, fast_params()).unwrap();

  // `switch2d` collapses into degree-<=2 inverse-free `SwitchExhaustive`:
  //   active(1) + args(2) + out(1) + 5 flow cols = 9 cols (vs 40 cols uncollapsed!).
  let c0 = &backend.system().circuits[0];
  assert_eq!(c0.main_width, 9, "expected 9 cols for 6-arm 2D SwitchExhaustive");
  assert!(
    c0.graph.max_constraint_degree <= 2,
    "expected degree <= 2 for 2D SwitchExhaustive, got {}",
    c0.graph.max_constraint_degree
  );
  assert_eq!(c0.num_lookups, 1);

  // `bezout_branch` uses Bezout `BranchMulti` (0 eq_col, 0 and_col):
  //   active(1) + args(2) + out(1) + taken(1) + 2 inv cols = 7 cols (vs 10 before!).
  let c1 = &backend.system().circuits[1];
  assert_eq!(c1.main_width, 7, "expected 7 cols for Bezout BranchMulti");
  assert!(c1.graph.max_constraint_degree <= 3);

  // `bezout_neq` uses Bezout `AssertNotAllEq` (0 eq_col, 0 and_col):
  //   active(1) + args(2) + out(1) + 2 inv cols = 6 cols (vs 9 before!).
  let c2 = &backend.system().circuits[2];
  assert_eq!(c2.main_width, 6, "expected 6 cols for Bezout AssertNotAllEq");
  assert!(c2.graph.max_constraint_degree <= 3);

  // Positive: prove & verify all 6 arms (including the reordered arm (2, 30)).
  for (a, b, expected) in [
    (1u64, 10u64, 100u64),
    (1, 20, 200),
    (2, 10, 300),
    (2, 30, 400),
    (3, 40, 500),
    (3, 50, 600),
  ] {
    let rec = prog.execute("switch2d", vec![a, b]).unwrap();
    assert_eq!(rec.output, vec![expected]);
    let proof = backend.prove("switch2d", &[a, b], &rec).unwrap();
    backend.verify("switch2d", &[a, b], &[expected], 0, &proof).unwrap();
  }

  let l0 = backend.function_layout(0).unwrap();
  let w0 = l0.main_width;
  let rec_0 = prog.execute("switch2d", vec![1, 10]).unwrap();
  let rec_1 = prog.execute("switch2d", vec![1, 20]).unwrap();
  let rec_3 = prog.execute("switch2d", vec![2, 30]).unwrap();
  let t0 = backend.build_traces(&rec_0).unwrap();
  let t1 = backend.build_traces(&rec_1).unwrap();
  let t3 = backend.build_traces(&rec_3).unwrap();

  let flow0_col = (0..w0)
    .find(|&c| {
      c != l0.active_col
        && !l0.arg_cols.contains(&c)
        && !l0.out_cols.contains(&c)
        && t0[0].values[c] == Val::ONE
        && t1[0].values[c] == Val::ZERO
    })
    .expect("arm-0 switch flow column");
  let flow1_col = (0..w0)
    .find(|&c| {
      c != l0.active_col
        && !l0.arg_cols.contains(&c)
        && !l0.out_cols.contains(&c)
        && t0[0].values[c] == Val::ZERO
        && t1[0].values[c] == Val::ONE
    })
    .expect("arm-1 switch flow column");

  // Attack 1: Wrong tuple value (out-of-range second coordinate: (1, 99)).
  let mut oob = t0.clone();
  oob[0].values[l0.arg_cols[1]] = Val::from_u64(99);
  let forged_oob =
    backend.prove_traces("switch2d", &[1, 99], &[100], 0, oob).unwrap();
  assert!(
    backend.verify("switch2d", &[1, 99], &[100], 0, &forged_oob).is_err(),
    "2D SwitchExhaustive MUST reject out-of-table tuple (1, 99)"
  );

  // Attack 2: Wrong arm selected — use arm (2, 30) trace claiming (1, 10) -> 400.
  let mut swap_arm = t3;
  swap_arm[0].values[l0.arg_cols[0]] = Val::from_u64(1);
  swap_arm[0].values[l0.arg_cols[1]] = Val::from_u64(10);
  let forged_swap =
    backend.prove_traces("switch2d", &[1, 10], &[400], 0, swap_arm).unwrap();
  assert!(
    backend.verify("switch2d", &[1, 10], &[400], 0, &forged_swap).is_err(),
    "2D SwitchExhaustive MUST reject selecting wrong arm for (1, 10)"
  );

  // Attack 3: Duplicate / ambiguous flow (`t_0 = 1` AND `t_1 = 1` simultaneously).
  let mut dup = t0.clone();
  dup[0].values[flow1_col] = Val::ONE;
  let forged_dup =
    backend.prove_traces("switch2d", &[1, 10], &[100], 0, dup).unwrap();
  assert!(
    backend.verify("switch2d", &[1, 10], &[100], 0, &forged_dup).is_err(),
    "2D SwitchExhaustive MUST reject two flow columns equal to 1"
  );

  // Attack 4: Non-boolean `t_0 = 2` (with `t_1 = -1` so `sum t_i = 1` still holds!).
  let mut non_bool = t0.clone();
  non_bool[0].values[flow0_col] = Val::from_u64(2);
  non_bool[0].values[flow1_col] = Val::ZERO - Val::ONE;
  let forged_nb =
    backend.prove_traces("switch2d", &[1, 10], &[100], 0, non_bool).unwrap();
  assert!(
    backend.verify("switch2d", &[1, 10], &[100], 0, &forged_nb).is_err(),
    "2D SwitchExhaustive MUST reject non-boolean t_0 = 2"
  );

  // Attack 5: Inactive padding row (`active = 0`) with non-zero `t_0 = 1`.
  let mut pad = t0;
  let mut two_rows = pad[0].values.clone();
  two_rows.resize(2 * w0, Val::ZERO);
  two_rows[w0 + flow0_col] = Val::ONE;
  pad[0] = RowMajorMatrix::new(two_rows, w0);
  let forged_pad =
    backend.prove_traces("switch2d", &[1, 10], &[100], 0, pad).unwrap();
  assert!(
    backend.verify("switch2d", &[1, 10], &[100], 0, &forged_pad).is_err(),
    "2D SwitchExhaustive MUST reject active = 0 with non-zero t_0"
  );

  // Positive + adversarial tests for Bezout `BranchMulti` and `AssertNotAllEq`.
  let l1 = backend.function_layout(1).unwrap();
  let rec_taken = prog.execute("bezout_branch", vec![1, 2]).unwrap();
  assert_eq!(rec_taken.output, vec![100]);
  let p_taken = backend.prove("bezout_branch", &[1, 2], &rec_taken).unwrap();
  backend.verify("bezout_branch", &[1, 2], &[100], 0, &p_taken).unwrap();

  let rec_other = prog.execute("bezout_branch", vec![1, 99]).unwrap();
  assert_eq!(rec_other.output, vec![200]);
  let p_other = backend.prove("bezout_branch", &[1, 99], &rec_other).unwrap();
  backend.verify("bezout_branch", &[1, 99], &[200], 0, &p_other).unwrap();

  // Attack 6: Bezout `BranchMulti` taking `other` when BOTH coords match (1, 2).
  let mut bad_other = backend.build_traces(&rec_other).unwrap();
  bad_other[1].values[l1.arg_cols[1]] = Val::from_u64(2);
  let forged_other = backend
    .prove_traces("bezout_branch", &[1, 2], &[200], 0, bad_other)
    .unwrap();
  assert!(
    backend.verify("bezout_branch", &[1, 2], &[200], 0, &forged_other).is_err(),
    "Bezout BranchMulti MUST reject taking other arm when all tests match"
  );

  // Attack 7: Bezout `BranchMulti` taking `taken` when second coord mismatches.
  let mut bad_taken = backend.build_traces(&rec_taken).unwrap();
  bad_taken[1].values[l1.arg_cols[1]] = Val::from_u64(99);
  let forged_taken = backend
    .prove_traces("bezout_branch", &[1, 99], &[100], 0, bad_taken)
    .unwrap();
  assert!(
    backend
      .verify("bezout_branch", &[1, 99], &[100], 0, &forged_taken)
      .is_err(),
    "Bezout BranchMulti MUST reject taking taken arm on partial mismatch"
  );

  // Attack 8: Bezout `AssertNotAllEq` forging forbidden pair (1, 2).
  let l2 = backend.function_layout(2).unwrap();
  let rec_neq = prog.execute("bezout_neq", vec![1, 99]).unwrap();
  assert_eq!(rec_neq.output, vec![100]);
  let p_neq = backend.prove("bezout_neq", &[1, 99], &rec_neq).unwrap();
  backend.verify("bezout_neq", &[1, 99], &[100], 0, &p_neq).unwrap();

  let mut bad_neq = backend.build_traces(&rec_neq).unwrap();
  bad_neq[2].values[l2.arg_cols[1]] = Val::from_u64(2);
  bad_neq[2].values[l2.out_cols[0]] = Val::from_u64(3);
  let forged_neq =
    backend.prove_traces("bezout_neq", &[1, 2], &[3], 0, bad_neq).unwrap();
  assert!(
    backend.verify("bezout_neq", &[1, 2], &[3], 0, &forged_neq).is_err(),
    "Bezout AssertNotAllEq MUST reject forbidden tuple (1, 2)"
  );
}

#[test]
fn known_bool_branch_single_and_adversarial_tampering_rejected() {
  // fn 0: check_ptr_eq(same: Field, x: Field) -> Field
  //   Allocates p = alloc(10), q = alloc(20). If same == 1 uses p2 = p else p2 = q.
  //   Computes eq = MutPtrEq(p, p2) (provably in {0, 1}!) and branches on:
  //   - `Branch [(eq, 1)]` (`BranchSingleBool`, expect_one = true, 0 inv_col!)
  //   - `Branch [(eq, 0)]` (`BranchSingleBool`, expect_one = false, 0 inv_col!)
  let check_bool = Function {
    name: "check_bool".into(),
    params: vec![mut_ptr(Type::Field), mut_ptr(Type::Field), Type::Field],
    result: Type::Field,
    registers: 8,
    is_mutable: true,
    code: vec![
      Op::MutPtrEq { dest: 3, left: 0, right: 1 },
      Op::Branch { tests: vec![(3, 1)], otherwise: 5 },
      Op::Literal { dest: 4, value: 10 },
      Op::Binary { dest: 5, operator: Binary::Add, left: 2, right: 4 },
      Op::Ret { value: vec![5] },
      Op::Literal { dest: 6, value: 20 },
      Op::Binary { dest: 7, operator: Binary::Add, left: 2, right: 6 },
      Op::Ret { value: vec![7] },
    ],
  };

  // fn 1: check_bool_zero(p, q, x) -> tests `eq == 0` (`expect_one = false`).
  let check_bool_zero = Function {
    name: "check_bool_zero".into(),
    params: vec![mut_ptr(Type::Field), mut_ptr(Type::Field), Type::Field],
    result: Type::Field,
    registers: 8,
    is_mutable: true,
    code: vec![
      Op::MutPtrEq { dest: 3, left: 0, right: 1 },
      Op::Branch { tests: vec![(3, 0)], otherwise: 5 },
      Op::Literal { dest: 4, value: 30 },
      Op::Binary { dest: 5, operator: Binary::Add, left: 2, right: 4 },
      Op::Ret { value: vec![5] },
      Op::Literal { dest: 6, value: 40 },
      Op::Binary { dest: 7, operator: Binary::Add, left: 2, right: 6 },
      Op::Ret { value: vec![7] },
    ],
  };

  // fn 2: assert_ptr_eq_bool(p, q, x) -> `Branch [(eq, 0)]` to `Fail`,
  // collapsing known-boolean `AssertNeq` to a 0-inv_col `GuardEq(eq, 1)`!
  let assert_bool = Function {
    name: "assert_bool".into(),
    params: vec![mut_ptr(Type::Field), mut_ptr(Type::Field), Type::Field],
    result: Type::Field,
    registers: 5,
    is_mutable: true,
    code: vec![
      Op::MutPtrEq { dest: 3, left: 0, right: 1 },
      Op::Branch { tests: vec![(3, 0)], otherwise: 3 },
      Op::Fail { message: "pointers must match".into() },
      Op::Binary { dest: 4, operator: Binary::Add, left: 2, right: 3 },
      Op::Ret { value: vec![4] },
    ],
  };

  // fn 3: driver(same: Field, x: Field) -> Field
  let driver = Function {
    name: "driver".into(),
    params: vec![Type::Field, Type::Field],
    result: Type::Field,
    registers: 10,
    is_mutable: true,
    code: vec![
      Op::Literal { dest: 2, value: 1 },
      Op::Alloc { r#type: Type::Field, values: vec![2], dest: 3 },
      Op::Alloc { r#type: Type::Field, values: vec![2], dest: 4 },
      Op::Branch { tests: vec![(0, 1)], otherwise: 8 },
      Op::Call { function: 0, args: vec![3, 3, 1], dest: vec![5] },
      Op::Call { function: 1, args: vec![3, 3, 1], dest: vec![6] },
      Op::Call { function: 2, args: vec![3, 3, 1], dest: vec![7] },
      Op::Jump { target: 11 },
      Op::Call { function: 0, args: vec![3, 4, 1], dest: vec![5] },
      Op::Call { function: 1, args: vec![3, 4, 1], dest: vec![6] },
      Op::Literal { dest: 7, value: 0 },
      Op::Binary { dest: 8, operator: Binary::Add, left: 5, right: 6 },
      Op::Binary { dest: 9, operator: Binary::Add, left: 8, right: 7 },
      Op::Ret { value: vec![9] },
    ],
  };

  let prog = make_program(
    vec![check_bool, check_bool_zero, assert_bool, driver],
    vec![Entry {
      name: "driver".into(),
      function: 3,
      inputs: vec![IoType::Field, IoType::Field],
      output: Some(IoType::Field),
    }],
  )
  .check()
  .unwrap();

  let backend =
    MutableStarkBackend::new_below_floor(&prog, fast_params()).unwrap();

  // `check_bool` and `check_bool_zero` width =
  //   active(1) + t_in(1) + t_out(1) + args(3) + out(1) + taken(1) + eq(1) + eq_inv(1) = 10
  // (0 branch inv_col and 0 t0_col vs 12 before!).
  assert_eq!(backend.system().circuits[0].main_width, 10);
  assert_eq!(backend.system().circuits[1].main_width, 10);
  // `assert_bool` width =
  //   active(1) + t_in(1) + t_out(1) + args(3) + out(1) + eq(1) + eq_inv(1) = 9
  // (0 AssertNeq inv_col and 0 t0_col!).
  assert_eq!(backend.system().circuits[2].main_width, 9);
  for circ in &backend.system().circuits {
    assert!(circ.graph.max_constraint_degree <= 3);
  }

  // Positive: both `same == 1` (eq=1) and `same == 0` (eq=0).
  let rec_same = prog.execute("driver", vec![1, 5]).unwrap();
  // (5+10) + (5+40) + (5+1) = 66
  assert_eq!(rec_same.output, vec![66]);
  let p_same = backend.prove("driver", &[1, 5], &rec_same).unwrap();
  backend
    .verify("driver", &[1, 5], &[66], rec_same.final_clock, &p_same)
    .unwrap();

  let rec_diff = prog.execute("driver", vec![0, 5]).unwrap();
  // (5+20) + (5+30) + 0 = 60
  assert_eq!(rec_diff.output, vec![60]);
  let p_diff = backend.prove("driver", &[0, 5], &rec_diff).unwrap();
  backend
    .verify("driver", &[0, 5], &[60], rec_diff.final_clock, &p_diff)
    .unwrap();

  let l0 = backend.function_layout(0).unwrap();
  let t_same = backend.build_traces(&rec_same).unwrap();
  let t_diff = backend.build_traces(&rec_diff).unwrap();
  let w0 = l0.main_width;

  // Locate `taken_flow_col` and `eq_col` inside `check_bool` (circuit 0):
  // both are 1 when `same == 1` and 0 when `same == 0` (excluding active/t_in/t_out/args/outs).
  let bool_cols: Vec<usize> = (0..w0)
    .filter(|&c| {
      c != l0.active_col
        && Some(c) != l0.t_in_col
        && Some(c) != l0.t_out_col
        && !l0.arg_cols.contains(&c)
        && !l0.out_cols.contains(&c)
        && t_same[0].values[c] == Val::ONE
        && t_diff[0].values[c] == Val::ZERO
    })
    .collect();
  assert_eq!(
    bool_cols.len(),
    2,
    "expected exactly eq_col and taken_flow_col to flip 1 <-> 0"
  );
  // Pinned columns come before poolable columns, so `bool_cols[0]` is `taken_flow_col`
  // and `bool_cols[1]` is `eq_col`!
  let taken_col = bool_cols[0];
  let eq_col = bool_cols[1];

  // Attack 1: Flip `taken_flow_col` from 1 -> 0 while keeping `eq_col = 1`
  // (and update `out` of `check_bool` + `driver` so CALL balances, leaving ONLY
  // `BranchSingleBool`'s `taken - sel * eq = 0` constraint to catch it!).
  let mut flip_taken = t_same.clone();
  flip_taken[0].values[taken_col] = Val::ZERO;
  flip_taken[0].values[l0.out_cols[0]] = Val::from_u64(25); // 5 + 20
  let l_drv = backend.function_layout(3).unwrap();
  for v in &mut flip_taken[3].values {
    if *v == Val::from_u64(15) {
      *v = Val::from_u64(25);
    }
  }
  flip_taken[3].values[l_drv.out_cols[0]] = Val::from_u64(76);
  let forged_flip = backend
    .prove_traces("driver", &[1, 5], &[76], rec_same.final_clock, flip_taken)
    .unwrap();
  assert!(
    backend
      .verify("driver", &[1, 5], &[76], rec_same.final_clock, &forged_flip)
      .is_err(),
    "BranchSingleBool MUST reject flipping taken_flow_col against eq_col"
  );

  // Attack 2: Set `eq_col = 2` AND `taken_flow_col = 2` so `taken - sel * eq = 0`
  // is satisfied while `EqTest`'s `sel * eq * (eq - 1) = 0` MUST reject!
  let mut non_bool_eq = t_same;
  non_bool_eq[0].values[eq_col] = Val::from_u64(2);
  non_bool_eq[0].values[taken_col] = Val::from_u64(2);
  let forged_eq2 = backend
    .prove_traces("driver", &[1, 5], &[66], rec_same.final_clock, non_bool_eq)
    .unwrap();
  assert!(
    backend
      .verify("driver", &[1, 5], &[66], rec_same.final_clock, &forged_eq2)
      .is_err(),
    "known-bool BranchSingle MUST reject non-boolean eq_col = 2"
  );
}

#[test]
fn eliminated_t0_col_enforces_entry_clock_bump_and_rejects_tampering() {
  // fn 0: noop_mut(x: Field) -> Field (0 RAM ops, tests entry bump t_out = t_in + 1)
  let noop_mut = Function {
    name: "noop_mut".into(),
    params: vec![Type::Field],
    result: Type::Field,
    registers: 3,
    is_mutable: true,
    code: vec![
      Op::Literal { dest: 1, value: 1 },
      Op::Binary { dest: 2, operator: Binary::Add, left: 0, right: 1 },
      Op::Ret { value: vec![2] },
    ],
  };

  // fn 1: alloc_read(x: Field) -> Field (Alloc at ts = t_in + 1 = 1, Read at ts = 2, t_out = 3)
  let alloc_read = Function {
    name: "alloc_read".into(),
    params: vec![Type::Field],
    result: Type::Field,
    registers: 3,
    is_mutable: true,
    code: vec![
      Op::Alloc { r#type: Type::Field, values: vec![0], dest: 1 },
      Op::Read { r#type: Type::Field, pointer: 1, dest: vec![2] },
      Op::Ret { value: vec![2] },
    ],
  };

  let prog = make_program(
    vec![noop_mut, alloc_read],
    vec![
      Entry {
        name: "noop_mut".into(),
        function: 0,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      },
      Entry {
        name: "alloc_read".into(),
        function: 1,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      },
    ],
  )
  .check()
  .unwrap();

  let backend =
    MutableStarkBackend::new_below_floor(&prog, fast_params()).unwrap();
  // Without `t0_col`, `noop_mut` has ONLY 5 cols: active + t_in + t_out + arg + out!
  assert_eq!(backend.system().circuits[0].main_width, 5);
  assert!(backend.system().circuits[0].graph.max_constraint_degree <= 3);

  let rec0 = prog.execute("noop_mut", vec![41]).unwrap();
  assert_eq!(rec0.output, vec![42]);
  assert_eq!(rec0.final_clock, 1);
  let p0 = backend.prove("noop_mut", &[41], &rec0).unwrap();
  backend.verify("noop_mut", &[41], &[42], 1, &p0).unwrap();

  let l0 = backend.function_layout(0).unwrap();
  let t0 = backend.build_traces(&rec0).unwrap();

  // Attack 1: Skip entry clock bump (`t_out = 0` matching `t_in = 0`).
  let mut skip_bump = t0.clone();
  skip_bump[0].values[l0.t_out_col.unwrap()] = Val::ZERO;
  let forged_skip =
    backend.prove_traces("noop_mut", &[41], &[42], 0, skip_bump).unwrap();
  assert!(
    backend.verify("noop_mut", &[41], &[42], 0, &forged_skip).is_err(),
    "eliminated t0_col MUST still enforce t_out = t_in + 1 (reject t_out = 0)"
  );

  // Attack 2: `t_out` off by +1 (`t_out = 2`).
  let mut plus_one = t0.clone();
  plus_one[0].values[l0.t_out_col.unwrap()] = Val::from_u64(2);
  let forged_plus =
    backend.prove_traces("noop_mut", &[41], &[42], 2, plus_one).unwrap();
  assert!(
    backend.verify("noop_mut", &[41], &[42], 2, &forged_plus).is_err(),
    "eliminated t0_col MUST reject t_out = t_in + 2"
  );

  // Attack 3: Tamper `t_in` from 0 -> 1 and `t_out` from 1 -> 2 (entry claim binds t_in = 0).
  let mut shift_in = t0;
  shift_in[0].values[l0.t_in_col.unwrap()] = Val::ONE;
  shift_in[0].values[l0.t_out_col.unwrap()] = Val::from_u64(2);
  let forged_shift =
    backend.prove_traces("noop_mut", &[41], &[42], 2, shift_in).unwrap();
  assert!(
    backend.verify("noop_mut", &[41], &[42], 2, &forged_shift).is_err(),
    "eliminated t0_col MUST reject shifted t_in = 1 on entry row"
  );

  // Attack 4: Tamper `alloc_read` + `<MEM_TRACE:1>` timestamps down by 1
  // (Alloc at ts = 0 instead of t_in + 1 = 1, Read at ts = 1, t_out = 2).
  let rec1 = prog.execute("alloc_read", vec![77]).unwrap();
  assert_eq!(rec1.output, vec![77]);
  assert_eq!(rec1.final_clock, 3);
  let p1 = backend.prove("alloc_read", &[77], &rec1).unwrap();
  backend.verify("alloc_read", &[77], &[77], 3, &p1).unwrap();

  let l1 = backend.function_layout(1).unwrap();
  let mt_ci = backend.mem_trace_circuit_index(1).unwrap();
  let mt_w = 8;
  let mut bad_ts = backend.build_traces(&rec1).unwrap();
  bad_ts[1].values[l1.t_out_col.unwrap()] = Val::from_u64(2);
  bad_ts[mt_ci].values[2] = Val::ZERO; // Alloc ts 1 -> 0
  bad_ts[mt_ci].values[mt_w + 2] = Val::ONE; // Read ts 2 -> 1
  let forged_ram_ts =
    backend.prove_traces("alloc_read", &[77], &[77], 2, bad_ts).unwrap();
  assert!(
    backend.verify("alloc_read", &[77], &[77], 2, &forged_ram_ts).is_err(),
    "eliminated t0_col MUST reject RAM events shifted to t_in instead of t_in + 1"
  );
}

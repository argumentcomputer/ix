#![cfg(feature = "stark")]
//! Tests for multi-function chip grouping in `MutableStarkBackend`
//! (`crates/aiur/src/trace/stark/ram.rs`):
//! - Synthetic multi-function mutable + pure `no_memoize` + `MutSlice` grouping
//! - Pure memoized grouping, cross-signature singleton merging, dead members,
//!   and profile-guided hot/cold grouping
//! - Real Lean-exported `ixcc_fbip_list.ixa` & `ixcc_fbip_array.ixa` grouped vs
//!   ungrouped circuit counts, widths, proof sizes, and prove/verify timings
//! - Adversarial negative controls on grouped chips:
//!   1. Double `member_sel` activation & padding-row `member_sel` activation
//!   2. Wrong `fn_id` / swapping member `f_0` selector with `f_1`'s body
//!   3. Shared RAM `value_cols` / `<MEM_TRACE:w>` tampering & cross-member
//!      merged lookup mux column tampering.

use aiur::{
  artifact::Package,
  bytecode::{
    Binary, Entry, Function, Instruction as Op, Program, Type, VERSION,
  },
  hints::HintChannels,
  trace::stark::{MutableStarkBackend, Parameters, ram::MutableGroupConfig},
  value::IoType,
};
use multi_stark::{
  p3_field::PrimeCharacteristicRing, p3_matrix::dense::RowMajorMatrix,
  types::Val,
};
use std::time::Instant;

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

fn mut_slice(target: Type) -> Type {
  Type::MutSlice { target: Box::new(target) }
}

fn make_program(
  no_memoize: bool,
  functions: Vec<Function>,
  entries: Vec<Entry>,
) -> Program {
  Program {
    version: VERSION,
    modulus: GOLDILOCKS,
    no_memoize,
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

fn assert_all_degree_le_3(backend: &MutableStarkBackend<'_>, label: &str) {
  for (ci, circ) in backend.system().circuits.iter().enumerate() {
    assert!(
      circ.graph.max_constraint_degree <= 3,
      "{label}: circuit {ci} ({}) exceeded degree 3: {}",
      backend.circuit_names()[ci],
      circ.graph.max_constraint_degree
    );
  }
}

/// Synthetic 25-function program:
/// - 8 pure `no_memoize` helpers `(Field, Field) -> Field` (each with a branch)
/// - 16 mutable workers `(MutPtr<Field>, MutSlice<Field>, Field) -> Field`
///   (each doing `Read`, `Write`, `SliceRead`, `SliceWrite`, a `Branch`, and a
///   call to one of the pure helpers)
/// - 1 mutable `driver(x: Field) -> Field` calling all 16 workers in sequence.
#[test]
fn synthetic_sixteen_mutable_and_eight_pure_no_memoize_grouping() {
  let mut functions = Vec::new();

  // fns 0..8: pure no_memoize helpers(a, b) -> if a == 0 { b + (k+1) } else { a*b + (k+1) }
  for k in 0u64..8 {
    functions.push(Function {
      name: format!("pure_helper_{k}"),
      params: vec![Type::Field, Type::Field],
      result: Type::Field,
      registers: 6,
      is_mutable: false,
      code: vec![
        Op::Literal { dest: 2, value: k + 1 },
        Op::Branch { tests: vec![(0, 0)], otherwise: 4 },
        Op::Binary { dest: 3, operator: Binary::Add, left: 1, right: 2 },
        Op::Ret { value: vec![3] },
        Op::Binary { dest: 4, operator: Binary::Mul, left: 0, right: 1 },
        Op::Binary { dest: 5, operator: Binary::Add, left: 4, right: 2 },
        Op::Ret { value: vec![5] },
      ],
    });
  }

  // fns 8..24: 16 mutable workers(p: MutPtr<Field>, s: MutSlice<Field>, x: Field) -> Field
  //   r0 = p, (r1, r2) = s, r3 = x
  for m in 0u64..16 {
    let helper_id = (m % 8) as usize;
    let idx_val = m % 4;
    functions.push(Function {
      name: format!("mut_worker_{m}"),
      params: vec![mut_ptr(Type::Field), mut_slice(Type::Field), Type::Field],
      result: Type::Field,
      registers: 14,
      is_mutable: true,
      code: vec![
        Op::Read { r#type: Type::Field, pointer: 0, dest: vec![4] },
        Op::Literal { dest: 5, value: m + 1 },
        Op::Binary { dest: 6, operator: Binary::Add, left: 4, right: 5 },
        Op::Write { r#type: Type::Field, pointer: 0, values: vec![6] },
        Op::Literal { dest: 7, value: idx_val },
        Op::SliceRead {
          r#type: Type::Field,
          slice: vec![1, 2],
          index: 7,
          dest: vec![8],
        },
        Op::Call { function: helper_id, args: vec![3, 8], dest: vec![9] },
        Op::Branch { tests: vec![(3, m)], otherwise: 10 },
        Op::Binary { dest: 10, operator: Binary::Add, left: 9, right: 5 },
        Op::Jump { target: 11 },
        Op::Binary { dest: 10, operator: Binary::Add, left: 9, right: 6 },
        Op::SliceWrite {
          r#type: Type::Field,
          slice: vec![1, 2],
          index: 7,
          values: vec![10],
        },
        Op::Binary { dest: 11, operator: Binary::Add, left: 6, right: 10 },
        Op::Ret { value: vec![11] },
      ],
    });
  }

  // fn 24: mut fn driver(x: Field) -> Field
  let mut dcode = vec![
    Op::Literal { dest: 1, value: 10 },
    Op::Alloc { r#type: Type::Field, values: vec![1], dest: 2 },
    Op::Literal { dest: 3, value: 5 },
    Op::Literal { dest: 4, value: 4 },
    Op::AllocSlice {
      r#type: Type::Field,
      init: vec![3],
      len: 4,
      dest: vec![5, 6],
    },
    Op::Literal { dest: 7, value: 0 }, // running sum
  ];
  let mut next_reg = 8usize;
  let mut acc_reg = 7usize;
  for m in 0usize..16 {
    let out_r = next_reg;
    let sum_r = next_reg + 1;
    next_reg += 2;
    dcode.push(Op::Call {
      function: 8 + m,
      args: vec![2, 5, 6, 0],
      dest: vec![out_r],
    });
    dcode.push(Op::Binary {
      dest: sum_r,
      operator: Binary::Add,
      left: acc_reg,
      right: out_r,
    });
    acc_reg = sum_r;
  }
  dcode.push(Op::Ret { value: vec![acc_reg] });

  functions.push(Function {
    name: "driver".into(),
    params: vec![Type::Field],
    result: Type::Field,
    registers: next_reg,
    is_mutable: true,
    code: dcode,
  });

  let checked = make_program(
    true,
    functions,
    vec![Entry {
      name: "driver".into(),
      function: 24,
      inputs: vec![IoType::Field],
      output: Some(IoType::Field),
    }],
  )
  .check()
  .unwrap();

  let ungrouped =
    MutableStarkBackend::new_below_floor(&checked, fast_params()).unwrap();
  let grouped = MutableStarkBackend::new_grouped_below_floor(
    &checked,
    fast_params(),
    &MutableGroupConfig::default(),
  )
  .unwrap();

  assert_all_degree_le_3(&grouped, "synthetic_16mut_8pure");

  let ug_fn_circs = ungrouped.num_function_circuits();
  let gr_fn_circs = grouped.num_function_circuits();
  let ug_total_main: usize = ungrouped.system().circuits[..ug_fn_circs]
    .iter()
    .map(|c| c.main_width)
    .sum();
  let gr_total_main: usize =
    grouped.system().circuits[..gr_fn_circs].iter().map(|c| c.main_width).sum();
  let ug_total_lk: usize = ungrouped.system().circuits[..ug_fn_circs]
    .iter()
    .map(|c| c.num_lookups)
    .sum();
  let gr_total_lk: usize = grouped.system().circuits[..gr_fn_circs]
    .iter()
    .map(|c| c.num_lookups)
    .sum();

  println!(
    "[synthetic 16 mut + 8 pure + driver] fn_circs: {} -> {}, total_circs: {} -> {}, fn_main_width: {} -> {}, fn_lookups: {} -> {}",
    ug_fn_circs,
    gr_fn_circs,
    ungrouped.system().circuits.len(),
    grouped.system().circuits.len(),
    ug_total_main,
    gr_total_main,
    ug_total_lk,
    gr_total_lk
  );

  // 8 pure helpers -> 1 group, 16 mut workers -> 1 group, driver -> 1 group (or merged): <= 3 fn circuits!
  assert_eq!(ug_fn_circs, 25);
  assert!(
    gr_fn_circs <= 3,
    "expected 25 functions to collapse to <= 3 circuits, got {gr_fn_circs} ({:?})",
    grouped.function_groups()
  );
  // All 16 mutable workers live in ONE grouped circuit!
  let worker_ci = grouped.function_layout(8).unwrap().circuit_index;
  for m in 0..16 {
    assert_eq!(
      grouped.function_layout(8 + m).unwrap().circuit_index,
      worker_ci,
      "mut_worker_{m} should share one grouped circuit"
    );
  }
  // All 8 pure helpers live in ONE grouped circuit!
  let pure_ci = grouped.function_layout(0).unwrap().circuit_index;
  for k in 0..8 {
    assert_eq!(
      grouped.function_layout(k).unwrap().circuit_index,
      pure_ci,
      "pure_helper_{k} should share one grouped circuit"
    );
  }
  // Massive column & lookup compression across grouped members!
  assert!(
    gr_total_main * 4 < ug_total_main,
    "expected >4x total main_width reduction ({ug_total_main} -> {gr_total_main})"
  );
  assert!(
    gr_total_lk * 7 < ug_total_lk,
    "expected >7x total lookup reduction ({ug_total_lk} -> {gr_total_lk})"
  );

  // Execute, prove, verify, and check tamper rejection on multiple inputs
  // (including x=0 hitting the pure branch and x=5 hitting worker_5's branch!).
  for x in [0u64, 5u64] {
    let rec = checked.execute("driver", vec![x]).unwrap();
    let proof_ug = ungrouped.prove("driver", &[x], &rec).unwrap();
    let proof_gr = grouped.prove("driver", &[x], &rec).unwrap();
    let ug_bytes = proof_ug.to_bytes().unwrap().len();
    let gr_bytes = proof_gr.to_bytes().unwrap().len();
    #[allow(clippy::cast_precision_loss)]
    let ratio = ug_bytes as f64 / gr_bytes as f64;
    println!(
      "  x={x}: output={}, proof_bytes: {} -> {} ({ratio:.2}x smaller)",
      rec.output[0], ug_bytes, gr_bytes,
    );
    assert!(
      gr_bytes < ug_bytes,
      "grouped proof should be smaller ({gr_bytes} vs {ug_bytes})"
    );
    grouped
      .verify("driver", &[x], &rec.output, rec.final_clock, &proof_gr)
      .unwrap();
    assert!(
      grouped
        .verify(
          "driver",
          &[x],
          &[rec.output[0] + 1],
          rec.final_clock,
          &proof_gr
        )
        .is_err(),
      "tampered output must be rejected"
    );
    assert!(
      grouped
        .verify("driver", &[x], &rec.output, rec.final_clock + 1, &proof_gr)
        .is_err(),
      "tampered final_clock must be rejected"
    );
  }
}

/// Tests:
/// 1. Pure memoized (`no_memoize: false`) grouping (same `(in_w, out_w)` grouped
///    with shared `mult_col`; distinct `(in_w, out_w)` kept separate) + mutable grouping
/// 2. Cross-signature singleton merging (`uses_push_log: true`) across 6 distinct
///    `(in_w, out_w)` signatures into ONE grouped chip
/// 3. Dead (`Fail`-only) member grouped alongside live members
/// 4. Profile-guided hot/cold grouping keeping hot functions standalone.
#[test]
fn pure_memoized_cross_signature_dead_member_and_profile_guided_grouping() {
  // --- 1. Pure memoized (`no_memoize = false`) + mutable ---
  {
    let mut fns = Vec::new();
    // 4 pure (Field, Field) -> Field
    for k in 0u64..4 {
      fns.push(Function {
        name: format!("p2_{k}"),
        params: vec![Type::Field, Type::Field],
        result: Type::Field,
        registers: 4,
        is_mutable: false,
        code: vec![
          Op::Literal { dest: 2, value: k + 10 },
          Op::Binary { dest: 3, operator: Binary::Mul, left: 0, right: 1 },
          Op::Binary { dest: 3, operator: Binary::Add, left: 3, right: 2 },
          Op::Ret { value: vec![3] },
        ],
      });
    }
    // 3 pure (Field) -> Field
    for k in 0u64..3 {
      fns.push(Function {
        name: format!("p1_{k}"),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 3,
        is_mutable: false,
        code: vec![
          Op::Literal { dest: 1, value: k + 100 },
          Op::Binary { dest: 2, operator: Binary::Add, left: 0, right: 1 },
          Op::Ret { value: vec![2] },
        ],
      });
    }
    // 4 mutable (MutPtr<Field>, Field) -> Field
    for k in 0usize..4 {
      fns.push(Function {
        name: format!("m2_{k}"),
        params: vec![mut_ptr(Type::Field), Type::Field],
        result: Type::Field,
        registers: 6,
        is_mutable: true,
        code: vec![
          Op::Read { r#type: Type::Field, pointer: 0, dest: vec![2] },
          Op::Call { function: k, args: vec![2, 1], dest: vec![3] },
          Op::Call { function: 4 + (k % 3), args: vec![3], dest: vec![4] },
          Op::Write { r#type: Type::Field, pointer: 0, values: vec![4] },
          Op::Ret { value: vec![4] },
        ],
      });
    }
    // fn 11: driver(x: Field) -> Field
    fns.push(Function {
      name: "driver".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 7,
      is_mutable: true,
      code: vec![
        Op::Alloc { r#type: Type::Field, values: vec![0], dest: 1 },
        Op::Call { function: 7, args: vec![1, 0], dest: vec![2] },
        Op::Call { function: 8, args: vec![1, 2], dest: vec![3] },
        Op::Call { function: 9, args: vec![1, 3], dest: vec![4] },
        Op::Call { function: 10, args: vec![1, 4], dest: vec![5] },
        // Call p2_0 twice with identical args to test memoized mult > 1!
        Op::Call { function: 0, args: vec![0, 0], dest: vec![6] },
        Op::Binary { dest: 6, operator: Binary::Add, left: 5, right: 6 },
        Op::Ret { value: vec![6] },
      ],
    });

    let prog = make_program(
      false,
      fns,
      vec![Entry {
        name: "driver".into(),
        function: 11,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    )
    .check()
    .unwrap();
    let backend = MutableStarkBackend::new_grouped_below_floor(
      &prog,
      fast_params(),
      &MutableGroupConfig::default(),
    )
    .unwrap();
    assert_all_degree_le_3(&backend, "pure_memoized_and_mutable");

    // p2_0..3 grouped together; p1_0..2 grouped together (separate from p2 because memoized!);
    // m2_0..3 grouped together.
    let p2_ci = backend.function_layout(0).unwrap().circuit_index;
    for i in 1..4 {
      assert_eq!(backend.function_layout(i).unwrap().circuit_index, p2_ci);
    }
    let p1_ci = backend.function_layout(4).unwrap().circuit_index;
    assert_ne!(p1_ci, p2_ci);
    for i in 5..7 {
      assert_eq!(backend.function_layout(i).unwrap().circuit_index, p1_ci);
    }
    let m2_ci = backend.function_layout(7).unwrap().circuit_index;
    for i in 8..11 {
      assert_eq!(backend.function_layout(i).unwrap().circuit_index, m2_ci);
    }

    let rec = prog.execute("driver", vec![3]).unwrap();
    let proof = backend.prove("driver", &[3], &rec).unwrap();
    backend
      .verify("driver", &[3], &rec.output, rec.final_clock, &proof)
      .unwrap();
    assert!(
      backend
        .verify("driver", &[3], &[rec.output[0] + 1], rec.final_clock, &proof)
        .is_err()
    );
  }

  // --- 2. Cross-signature singleton merging (6 distinct (in_w, out_w)!) ---
  {
    let pair_ty = Type::Tuple { items: vec![Type::Field; 2] };
    let triple_ty = Type::Tuple { items: vec![Type::Field; 3] };
    let fns = vec![
      // fn 0: (1 -> 1)
      Function {
        name: "sig_1_1".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 3,
        is_mutable: true,
        code: vec![
          Op::Literal { dest: 1, value: 11 },
          Op::Binary { dest: 2, operator: Binary::Add, left: 0, right: 1 },
          Op::Ret { value: vec![2] },
        ],
      },
      // fn 1: (2 -> 1)
      Function {
        name: "sig_2_1".into(),
        params: vec![Type::Field, Type::Field],
        result: Type::Field,
        registers: 3,
        is_mutable: true,
        code: vec![
          Op::Binary { dest: 2, operator: Binary::Add, left: 0, right: 1 },
          Op::Ret { value: vec![2] },
        ],
      },
      // fn 2: (3 -> 1)
      Function {
        name: "sig_3_1".into(),
        params: vec![Type::Field; 3],
        result: Type::Field,
        registers: 5,
        is_mutable: true,
        code: vec![
          Op::Binary { dest: 3, operator: Binary::Add, left: 0, right: 1 },
          Op::Binary { dest: 4, operator: Binary::Add, left: 3, right: 2 },
          Op::Ret { value: vec![4] },
        ],
      },
      // fn 3: (2 -> 2)
      Function {
        name: "sig_2_2".into(),
        params: vec![Type::Field; 2],
        result: pair_ty.clone(),
        registers: 4,
        is_mutable: true,
        code: vec![
          Op::Binary { dest: 2, operator: Binary::Add, left: 0, right: 1 },
          Op::Binary { dest: 3, operator: Binary::Mul, left: 0, right: 1 },
          Op::Ret { value: vec![2, 3] },
        ],
      },
      // fn 4: (4 -> 2)
      Function {
        name: "sig_4_2".into(),
        params: vec![Type::Field; 4],
        result: pair_ty,
        registers: 6,
        is_mutable: true,
        code: vec![
          Op::Binary { dest: 4, operator: Binary::Add, left: 0, right: 1 },
          Op::Binary { dest: 5, operator: Binary::Add, left: 2, right: 3 },
          Op::Ret { value: vec![4, 5] },
        ],
      },
      // fn 5: (1 -> 3)
      Function {
        name: "sig_1_3".into(),
        params: vec![Type::Field],
        result: triple_ty,
        registers: 4,
        is_mutable: true,
        code: vec![
          Op::Literal { dest: 1, value: 1 },
          Op::Binary { dest: 2, operator: Binary::Add, left: 0, right: 1 },
          Op::Binary { dest: 3, operator: Binary::Add, left: 2, right: 1 },
          Op::Ret { value: vec![0, 2, 3] },
        ],
      },
      // fn 6: driver calling all 6 distinct signatures!
      Function {
        name: "cross_driver".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 15,
        is_mutable: true,
        code: vec![
          Op::Call { function: 0, args: vec![0], dest: vec![1] },
          Op::Call { function: 1, args: vec![0, 1], dest: vec![2] },
          Op::Call { function: 2, args: vec![0, 1, 2], dest: vec![3] },
          Op::Call { function: 3, args: vec![1, 2], dest: vec![4, 5] },
          Op::Call { function: 4, args: vec![1, 2, 3, 4], dest: vec![6, 7] },
          Op::Call { function: 5, args: vec![6], dest: vec![8, 9, 10] },
          Op::Binary { dest: 11, operator: Binary::Add, left: 5, right: 7 },
          Op::Binary { dest: 12, operator: Binary::Add, left: 8, right: 9 },
          Op::Binary { dest: 13, operator: Binary::Add, left: 10, right: 11 },
          Op::Binary { dest: 14, operator: Binary::Add, left: 12, right: 13 },
          Op::Ret { value: vec![14] },
        ],
      },
    ];

    let prog = make_program(
      true,
      fns,
      vec![Entry {
        name: "cross_driver".into(),
        function: 6,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    )
    .check()
    .unwrap();
    let backend = MutableStarkBackend::new_grouped_below_floor(
      &prog,
      fast_params(),
      &MutableGroupConfig::default(),
    )
    .unwrap();
    assert_all_degree_le_3(&backend, "cross_sig_singletons");
    assert!(
      backend.num_function_circuits() <= 2,
      "expected 7 cross-sig singletons to pack into <= 2 circuits, got {} ({:?})",
      backend.num_function_circuits(),
      backend.function_groups()
    );
    // Verify at least 5 of the distinct signatures merged into the same circuit!
    let max_group_len =
      backend.function_groups().iter().map(Vec::len).max().unwrap();
    assert!(
      max_group_len >= 5,
      "expected cross-signature merging of >=5 singletons, groups={:?}",
      backend.function_groups()
    );

    let rec = prog.execute("cross_driver", vec![7]).unwrap();
    let proof = backend.prove("cross_driver", &[7], &rec).unwrap();
    backend
      .verify("cross_driver", &[7], &rec.output, rec.final_clock, &proof)
      .unwrap();
    assert!(
      backend
        .verify(
          "cross_driver",
          &[7],
          &[rec.output[0] + 1],
          rec.final_clock,
          &proof
        )
        .is_err()
    );
  }

  // --- 3. Dead (`Fail`-only) member grouped alongside live members ---
  // --- 4. Profile-guided hot/cold grouping keeping hot function standalone ---
  {
    let fns = vec![
      // fn 0: dead (always Fail)
      Function {
        name: "dead_fn".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 1,
        is_mutable: true,
        code: vec![Op::Fail { message: "unreachable".into() }],
      },
      // fn 1: hot_loop(n) -> if n == 0 { 0 } else { hot_loop(n - 1) + 1 }
      Function {
        name: "hot_loop".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 5,
        is_mutable: true,
        code: vec![
          Op::Branch { tests: vec![(0, 0)], otherwise: 3 },
          Op::Literal { dest: 1, value: 0 },
          Op::Ret { value: vec![1] },
          Op::Literal { dest: 2, value: 1 },
          Op::Binary { dest: 3, operator: Binary::Sub, left: 0, right: 2 },
          Op::Call { function: 1, args: vec![3], dest: vec![4] },
          Op::Binary { dest: 4, operator: Binary::Add, left: 4, right: 2 },
          Op::Ret { value: vec![4] },
        ],
      },
      // fn 2: cold_a(x) -> x + 5
      Function {
        name: "cold_a".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 3,
        is_mutable: true,
        code: vec![
          Op::Literal { dest: 1, value: 5 },
          Op::Binary { dest: 2, operator: Binary::Add, left: 0, right: 1 },
          Op::Ret { value: vec![2] },
        ],
      },
      // fn 3: cold_b(x) -> hot_loop(x) + cold_a(x)
      Function {
        name: "cold_b".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 4,
        is_mutable: true,
        code: vec![
          Op::Call { function: 1, args: vec![0], dest: vec![1] },
          Op::Call { function: 2, args: vec![0], dest: vec![2] },
          Op::Binary { dest: 3, operator: Binary::Add, left: 1, right: 2 },
          Op::Ret { value: vec![3] },
        ],
      },
    ];

    let prog = make_program(
      true,
      fns,
      vec![Entry {
        name: "cold_b".into(),
        function: 3,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    )
    .check()
    .unwrap();

    let rec = prog.execute("cold_b", vec![20]).unwrap();
    assert_eq!(rec.output, vec![45]); // 20 + 25

    // Profile-guided: hot_threshold = 10 keeps `hot_loop` (21 rows) standalone,
    // while grouping `dead_fn` (0 rows), `cold_a` (1 row), `cold_b` (1 row) together!
    let mut cfg =
      MutableGroupConfig::default().with_execution_profile(&prog, &rec);
    cfg.hot_threshold = 10;
    cfg.max_width_ratio_num = 4;
    cfg.max_width_ratio_den = 1;

    let backend =
      MutableStarkBackend::new_grouped_below_floor(&prog, fast_params(), &cfg)
        .unwrap();
    assert_all_degree_le_3(&backend, "dead_and_profile_guided");

    // Verify `hot_loop` (fn 1) is standalone!
    let hot_ci = backend.function_layout(1).unwrap().circuit_index;
    assert_eq!(
      backend.function_groups()[hot_ci],
      vec![1],
      "hot_loop must remain standalone under profile-guided threshold"
    );
    // Verify `dead_fn` (fn 0) is grouped with live cold functions!
    let dead_ci = backend.function_layout(0).unwrap().circuit_index;
    assert!(
      backend.function_groups()[dead_ci].len() >= 2,
      "dead_fn should be grouped with cold functions, groups={:?}",
      backend.function_groups()
    );

    let proof = backend.prove("cold_b", &[20], &rec).unwrap();
    backend.verify("cold_b", &[20], &[45], rec.final_clock, &proof).unwrap();
    assert!(
      backend.verify("cold_b", &[20], &[46], rec.final_clock, &proof).is_err()
    );
  }
}

/// Real Lean-exported `ixcc_fbip_list.ixa` and `ixcc_fbip_array.ixa`:
/// measures exact circuit counts, widths, proof sizes, setup/prove/verify times
/// before vs after grouping, and verifies honest proofs + tamper rejection.
#[test]
fn ixcc_fbip_list_and_array_grouped_benchmarks_and_verification() {
  struct FixtureCase {
    label: &'static str,
    bytes: &'static [u8],
    cases: &'static [(&'static str, u64, u64)],
  }

  let fixtures = [
    FixtureCase {
      label: "ixcc_fbip_list",
      bytes: include_bytes!("fixtures/ixcc_fbip_list.ixa"),
      cases: &[("main0", 5, 20), ("main1", 5, 35)],
    },
    FixtureCase {
      label: "ixcc_fbip_array",
      bytes: include_bytes!("fixtures/ixcc_fbip_array.ixa"),
      cases: &[
        ("main0", 4, 1_944_323_620_504_734_340),
        ("main1", 4, 2_106_795_716_588_200_736),
      ],
    },
  ];

  let cfg = MutableGroupConfig::default();

  for fx in fixtures {
    let pkg = Package::decode(fx.bytes).unwrap();
    let checked = pkg.program.check().unwrap();
    let num_fns = checked.program().functions.len();

    let t0 = Instant::now();
    let ug =
      MutableStarkBackend::new_below_floor(&checked, fast_params()).unwrap();
    let ug_setup_ms = t0.elapsed().as_secs_f64() * 1e3;

    let t1 = Instant::now();
    let gr = MutableStarkBackend::new_grouped_below_floor(
      &checked,
      fast_params(),
      &cfg,
    )
    .unwrap();
    let gr_setup_ms = t1.elapsed().as_secs_f64() * 1e3;

    assert_all_degree_le_3(&gr, fx.label);

    let ug_fn_circs = ug.num_function_circuits();
    let gr_fn_circs = gr.num_function_circuits();
    let ug_total_circs = ug.system().circuits.len();
    let gr_total_circs = gr.system().circuits.len();

    let ug_fn_main: usize =
      ug.system().circuits[..ug_fn_circs].iter().map(|c| c.main_width).sum();
    let gr_fn_main: usize =
      gr.system().circuits[..gr_fn_circs].iter().map(|c| c.main_width).sum();
    let ug_fn_s2: usize =
      ug.system().circuits[..ug_fn_circs].iter().map(|c| c.stage_2_width).sum();
    let gr_fn_s2: usize =
      gr.system().circuits[..gr_fn_circs].iter().map(|c| c.stage_2_width).sum();
    let ug_fn_lk: usize =
      ug.system().circuits[..ug_fn_circs].iter().map(|c| c.num_lookups).sum();
    let gr_fn_lk: usize =
      gr.system().circuits[..gr_fn_circs].iter().map(|c| c.num_lookups).sum();
    let gr_max_main = gr.system().circuits[..gr_fn_circs]
      .iter()
      .map(|c| c.main_width)
      .max()
      .unwrap_or(0);

    #[allow(clippy::cast_precision_loss)]
    let circ_ratio = ug_fn_circs as f64 / gr_fn_circs as f64;
    println!(
      "\n[{}] fns={num_fns} | fn_circs: {ug_fn_circs} -> {gr_fn_circs} ({circ_ratio:.2}x) | total_circs: {ug_total_circs} -> {gr_total_circs} | fn_main: {ug_fn_main} -> {gr_fn_main} (max={gr_max_main}) | fn_s2: {ug_fn_s2} -> {gr_fn_s2} | fn_lk: {ug_fn_lk} -> {gr_fn_lk} | setup_ms: {ug_setup_ms:.1} -> {gr_setup_ms:.1}",
      fx.label,
    );

    // Expect at least 5x reduction in function circuit count (93 -> <= 18)!
    assert!(
      gr_fn_circs * 5 <= ug_fn_circs,
      "{}: expected >=5x function circuit reduction ({ug_fn_circs} -> {gr_fn_circs}), groups={:?}",
      fx.label,
      gr.function_groups()
    );
    assert!(
      gr_fn_main <= 1100,
      "{}: expected grouped total fn main_width <= 1100 ({ug_fn_main} -> {gr_fn_main})",
      fx.label
    );
    assert!(
      gr_fn_lk <= 320,
      "{}: expected grouped total fn lookups <= 320 ({ug_fn_lk} -> {gr_fn_lk})",
      fx.label
    );

    let hints = checked.prepare_hint_channels(&[], &ixcc_prim_hints()).unwrap();
    for &(entry, n, expected) in fx.cases {
      let rec = hints.execute(entry, vec![n]).unwrap();
      assert_eq!(rec.output, vec![expected]);

      let tp0 = Instant::now();
      let proof_ug = ug.prove(entry, &[n], &rec).unwrap();
      let ug_prove_ms = tp0.elapsed().as_secs_f64() * 1e3;
      let tv0 = Instant::now();
      ug.verify(entry, &[n], &[expected], rec.final_clock, &proof_ug).unwrap();
      let ug_verify_ms = tv0.elapsed().as_secs_f64() * 1e3;
      let ug_bytes = proof_ug.to_bytes().unwrap().len();
      let ug_active = proof_ug.active.iter().filter(|&&a| a).count();

      let tp1 = Instant::now();
      let proof_gr = gr.prove(entry, &[n], &rec).unwrap();
      let gr_prove_ms = tp1.elapsed().as_secs_f64() * 1e3;
      let tv1 = Instant::now();
      gr.verify(entry, &[n], &[expected], rec.final_clock, &proof_gr).unwrap();
      let gr_verify_ms = tv1.elapsed().as_secs_f64() * 1e3;
      let gr_bytes = proof_gr.to_bytes().unwrap().len();
      let gr_active = proof_gr.active.iter().filter(|&&a| a).count();

      let ug_act_main: usize = proof_ug
        .active
        .iter()
        .enumerate()
        .filter(|&(_, &a)| a)
        .map(|(i, _)| ug.system().circuits[i].main_width)
        .sum();
      let gr_act_main: usize = proof_gr
        .active
        .iter()
        .enumerate()
        .filter(|&(_, &a)| a)
        .map(|(i, _)| gr.system().circuits[i].main_width)
        .sum();
      let ug_act_s2: usize = proof_ug
        .active
        .iter()
        .enumerate()
        .filter(|&(_, &a)| a)
        .map(|(i, _)| ug.system().circuits[i].stage_2_width)
        .sum();
      let gr_act_s2: usize = proof_gr
        .active
        .iter()
        .enumerate()
        .filter(|&(_, &a)| a)
        .map(|(i, _)| gr.system().circuits[i].stage_2_width)
        .sum();

      #[allow(clippy::cast_precision_loss)]
      let bytes_ratio = ug_bytes as f64 / gr_bytes as f64;
      println!(
        "  {entry}({n}): active_circs: {ug_active} -> {gr_active} | act_main: {ug_act_main} -> {gr_act_main} | act_s2: {ug_act_s2} -> {gr_act_s2} | proof_bytes: {ug_bytes} -> {gr_bytes} ({bytes_ratio:.2}x) | prove_ms: {ug_prove_ms:.1} -> {gr_prove_ms:.1} | verify_ms: {ug_verify_ms:.2} -> {gr_verify_ms:.2}",
      );

      assert!(
        gr_active < ug_active,
        "{}/{entry}: expected fewer active circuits ({ug_active} -> {gr_active})",
        fx.label
      );
      // On sparse small runs (e.g. CellS-only `ixcc_fbip_list`), static grouping
      // can pull inactive CellM/L siblings into an active group, slightly
      // changing proof size; keep it bounded within +10% while verifying exact
      // acceptance and tamper rejection.
      assert!(
        gr_bytes * 10 <= ug_bytes * 11,
        "{}/{entry}: grouped proof grew unexpectedly ({ug_bytes} -> {gr_bytes})",
        fx.label
      );

      // Tampered output and tampered clock MUST be rejected.
      assert!(
        gr.verify(entry, &[n], &[expected ^ 1], rec.final_clock, &proof_gr)
          .is_err(),
        "{}/{entry}: tampered output must be rejected",
        fx.label
      );
      assert!(
        gr.verify(entry, &[n], &[expected], rec.final_clock + 1, &proof_gr)
          .is_err(),
        "{}/{entry}: tampered clock must be rejected",
        fx.label
      );
    }
  }
}

/// Adversarial negative controls on grouped chips:
/// 1. Activating TWO `member_sel` columns on the same row (`ms_0 = 1, ms_1 = 1`)
/// 2. Activating a `member_sel` column on an inactive padding row (`active = 0`)
/// 3. Deactivating all `member_sel` columns on an active row (`active = 1`).
#[test]
fn adversarial_grouped_double_member_sel_and_padding_activation_rejected() {
  let mut fns = Vec::new();
  for k in 0u64..4 {
    fns.push(Function {
      name: format!("add_{k}"),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 3,
      is_mutable: true,
      code: vec![
        Op::Literal { dest: 1, value: (k + 1) * 100 },
        Op::Binary { dest: 2, operator: Binary::Add, left: 0, right: 1 },
        Op::Ret { value: vec![2] },
      ],
    });
  }
  let prog = make_program(
    true,
    fns,
    vec![
      Entry {
        name: "add_0".into(),
        function: 0,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      },
      Entry {
        name: "add_1".into(),
        function: 1,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      },
    ],
  )
  .check()
  .unwrap();

  let backend = MutableStarkBackend::new_grouped_below_floor(
    &prog,
    fast_params(),
    &MutableGroupConfig::default(),
  )
  .unwrap();
  assert_eq!(backend.num_function_circuits(), 1);
  let l0 = backend.function_layout(0).unwrap();
  let l1 = backend.function_layout(1).unwrap();
  assert_eq!(l0.circuit_index, l1.circuit_index);
  assert_ne!(l0.member_sel_col, l1.member_sel_col);
  assert_ne!(l0.member_sel_col, l0.active_col);

  let rec0 = prog.execute("add_0", vec![7]).unwrap();
  assert_eq!(rec0.output, vec![107]);
  let honest_traces = backend.build_traces(&rec0).unwrap();
  let honest_proof = backend
    .prove_traces(
      "add_0",
      &[7],
      &[107],
      rec0.final_clock,
      honest_traces.clone(),
    )
    .unwrap();
  backend
    .verify("add_0", &[7], &[107], rec0.final_clock, &honest_proof)
    .unwrap();

  let ci = l0.circuit_index;
  let w = l0.main_width;

  // Attack 1: Activate BOTH `member_sel_0 = 1` AND `member_sel_1 = 1` on row 0!
  let mut dbl = honest_traces.clone();
  dbl[ci].values[l1.member_sel_col] = Val::ONE;
  let forged_dbl =
    backend.prove_traces("add_0", &[7], &[107], rec0.final_clock, dbl).unwrap();
  assert!(
    backend
      .verify("add_0", &[7], &[107], rec0.final_clock, &forged_dbl)
      .is_err(),
    "multi-stark MUST reject activating two member_sel columns on the same row"
  );

  // Attack 2: Activate `member_sel_0 = 1` on an inactive padding row (`active = 0`)!
  let mut pad = honest_traces.clone();
  let mut two_rows = pad[ci].values.clone();
  two_rows.resize(2 * w, Val::ZERO);
  two_rows[w + l0.member_sel_col] = Val::ONE;
  pad[ci] = RowMajorMatrix::new(two_rows, w);
  let forged_pad =
    backend.prove_traces("add_0", &[7], &[107], rec0.final_clock, pad).unwrap();
  assert!(
    backend
      .verify("add_0", &[7], &[107], rec0.final_clock, &forged_pad)
      .is_err(),
    "multi-stark MUST reject non-zero member_sel on an inactive padding row"
  );

  // Attack 3: `active = 1` with ALL `member_sel_m = 0`!
  let mut zero_sel = honest_traces;
  zero_sel[ci].values[l0.member_sel_col] = Val::ZERO;
  let forged_zero = backend
    .prove_traces("add_0", &[7], &[107], rec0.final_clock, zero_sel)
    .unwrap();
  assert!(
    backend
      .verify("add_0", &[7], &[107], rec0.final_clock, &forged_zero)
      .is_err(),
    "multi-stark MUST reject active = 1 when all member_sel columns are 0"
  );
}

/// Adversarial negative controls for `fn_id` forgery / member-body swapping:
/// - Same-signature group: executing `f_1`'s body with `f_0`'s selector (or
///   claiming `f_0` on `f_1`'s row) MUST be rejected!
/// - Cross-signature group: swapping selectors across different `(in_w, out_w)`
///   signature buckets MUST be rejected!
#[test]
fn adversarial_grouped_wrong_fn_id_member_swap_rejected() {
  // --- Part A: Same-signature member swap ---
  {
    let fns = vec![
      // fn 0: f0(x) = x + 100
      Function {
        name: "f0".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 3,
        is_mutable: true,
        code: vec![
          Op::Literal { dest: 1, value: 100 },
          Op::Binary { dest: 2, operator: Binary::Add, left: 0, right: 1 },
          Op::Ret { value: vec![2] },
        ],
      },
      // fn 1: f1(x) = x + 200
      Function {
        name: "f1".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 3,
        is_mutable: true,
        code: vec![
          Op::Literal { dest: 1, value: 200 },
          Op::Binary { dest: 2, operator: Binary::Add, left: 0, right: 1 },
          Op::Ret { value: vec![2] },
        ],
      },
    ];
    let prog = make_program(
      true,
      fns,
      vec![
        Entry {
          name: "f0".into(),
          function: 0,
          inputs: vec![IoType::Field],
          output: Some(IoType::Field),
        },
        Entry {
          name: "f1".into(),
          function: 1,
          inputs: vec![IoType::Field],
          output: Some(IoType::Field),
        },
      ],
    )
    .check()
    .unwrap();

    let backend = MutableStarkBackend::new_grouped_below_floor(
      &prog,
      fast_params(),
      &MutableGroupConfig::default(),
    )
    .unwrap();
    assert_eq!(backend.num_function_circuits(), 1);
    let l0 = backend.function_layout(0).unwrap();
    let l1 = backend.function_layout(1).unwrap();
    let ci = l0.circuit_index;

    let rec1 = prog.execute("f1", vec![7]).unwrap();
    assert_eq!(rec1.output, vec![207]);
    let t1 = backend.build_traces(&rec1).unwrap();

    // Attack A1: Keep `f1`'s valid trace row (output 207) unchanged, but swap
    // `member_sel_1 = 0, member_sel_0 = 1` to forge `f0(7) = 207`!
    let mut swapped = t1.clone();
    swapped[ci].values[l1.member_sel_col] = Val::ZERO;
    swapped[ci].values[l0.member_sel_col] = Val::ONE;
    let forged_swap = backend
      .prove_traces("f0", &[7], &[207], rec1.final_clock, swapped)
      .unwrap();
    assert!(
      backend
        .verify("f0", &[7], &[207], rec1.final_clock, &forged_swap)
        .is_err(),
      "multi-stark MUST reject running f1's body under f0's selector"
    );

    // Attack A2: Keep `f1`'s trace completely intact (`member_sel_1 = 1`),
    // prove under claim `f0(7) = 207` -> receive lookup `fn_id_expr = 1 != 0`
    // MUST reject!
    let forged_claim =
      backend.prove_traces("f0", &[7], &[207], rec1.final_clock, t1).unwrap();
    assert!(
      backend
        .verify("f0", &[7], &[207], rec1.final_clock, &forged_claim)
        .is_err(),
      "multi-stark MUST reject f1's row satisfying an f0 claim"
    );
  }

  // --- Part B: Cross-signature member swap ---
  {
    let fns = vec![
      // fn 0: g1(x) = x + 10   (in_w=1, out_w=1)
      Function {
        name: "g1".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 3,
        is_mutable: true,
        code: vec![
          Op::Literal { dest: 1, value: 10 },
          Op::Binary { dest: 2, operator: Binary::Add, left: 0, right: 1 },
          Op::Ret { value: vec![2] },
        ],
      },
      // fn 1: g2(x, y) = x + y + 20   (in_w=2, out_w=1)
      Function {
        name: "g2".into(),
        params: vec![Type::Field, Type::Field],
        result: Type::Field,
        registers: 5,
        is_mutable: true,
        code: vec![
          Op::Literal { dest: 2, value: 20 },
          Op::Binary { dest: 3, operator: Binary::Add, left: 0, right: 1 },
          Op::Binary { dest: 4, operator: Binary::Add, left: 3, right: 2 },
          Op::Ret { value: vec![4] },
        ],
      },
    ];
    let prog = make_program(
      true,
      fns,
      vec![
        Entry {
          name: "g1".into(),
          function: 0,
          inputs: vec![IoType::Field],
          output: Some(IoType::Field),
        },
        Entry {
          name: "g2".into(),
          function: 1,
          inputs: vec![IoType::Field, IoType::Field],
          output: Some(IoType::Field),
        },
      ],
    )
    .check()
    .unwrap();
    let backend = MutableStarkBackend::new_grouped_below_floor(
      &prog,
      fast_params(),
      &MutableGroupConfig::default(),
    )
    .unwrap();
    assert_eq!(backend.num_function_circuits(), 1);
    let l0 = backend.function_layout(0).unwrap();
    let l1 = backend.function_layout(1).unwrap();
    let ci = l0.circuit_index;

    let rec2 = prog.execute("g2", vec![5, 3]).unwrap();
    assert_eq!(rec2.output, vec![28]);
    let mut swapped = backend.build_traces(&rec2).unwrap();
    swapped[ci].values[l1.member_sel_col] = Val::ZERO;
    swapped[ci].values[l0.member_sel_col] = Val::ONE;
    let forged = backend
      .prove_traces("g1", &[5], &[28], rec2.final_clock, swapped)
      .unwrap();
    assert!(
      backend.verify("g1", &[5], &[28], rec2.final_clock, &forged).is_err(),
      "multi-stark MUST reject cross-signature member selector swap"
    );
  }
}

/// Adversarial negative controls for shared RAM `value_cols`, `<MEM_TRACE:1>`,
/// and cross-member merged lookup mux columns inside ONE grouped chip!
#[test]
fn adversarial_grouped_shared_ram_and_merged_lookup_mux_tampering_rejected() {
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

  // fns 1..5: 4 members of IDENTICAL signature
  // `(MutPtr<Field>, MutPtr<Field>, Field) -> Field`:
  //   read(p) + bump(q, x + (m+1)*100)
  // All 4 pack into ONE grouped chip, sharing physical `Read` value columns AND
  // merging their `CALL bump` lookups via ONE pooled mux column for `x + (m+1)*100`!
  let mut fns = vec![bump];
  for m in 0u64..4 {
    fns.push(Function {
      name: format!("member_{m}"),
      params: vec![mut_ptr(Type::Field), mut_ptr(Type::Field), Type::Field],
      result: Type::Field,
      registers: 8,
      is_mutable: true,
      code: vec![
        Op::Read { r#type: Type::Field, pointer: 0, dest: vec![3] },
        Op::Literal { dest: 4, value: (m + 1) * 100 },
        Op::Binary { dest: 5, operator: Binary::Add, left: 2, right: 4 },
        Op::Call { function: 0, args: vec![1, 5], dest: vec![6] },
        Op::Binary { dest: 7, operator: Binary::Add, left: 3, right: 6 },
        Op::Ret { value: vec![7] },
      ],
    });
  }

  // fn 5: driver(which: Field, x: Field) -> Field
  //   alloc(10) -> p (t=1->2, addr=0, val=10)
  //   write(p, 99)   (t=2->3, addr=0, val=99)
  //   alloc(5)  -> q (t=3->4, addr=1, val=5)
  //   match which { 0 => member_0(p,q,x), 1 => member_1(p,q,x), 2 => member_2(p,q,x), _ => member_3(p,q,x) }
  let driver = Function {
    name: "driver".into(),
    params: vec![Type::Field, Type::Field],
    result: Type::Field,
    registers: 11,
    is_mutable: true,
    code: vec![
      Op::Literal { dest: 2, value: 10 },
      Op::Alloc { r#type: Type::Field, values: vec![2], dest: 3 },
      Op::Literal { dest: 4, value: 99 },
      Op::Write { r#type: Type::Field, pointer: 3, values: vec![4] },
      Op::Literal { dest: 5, value: 5 },
      Op::Alloc { r#type: Type::Field, values: vec![5], dest: 6 },
      Op::Branch { tests: vec![(0, 0)], otherwise: 9 },
      Op::Call { function: 1, args: vec![3, 6, 1], dest: vec![7] },
      Op::Ret { value: vec![7] },
      Op::Branch { tests: vec![(0, 1)], otherwise: 12 },
      Op::Call { function: 2, args: vec![3, 6, 1], dest: vec![8] },
      Op::Ret { value: vec![8] },
      Op::Branch { tests: vec![(0, 2)], otherwise: 15 },
      Op::Call { function: 3, args: vec![3, 6, 1], dest: vec![9] },
      Op::Ret { value: vec![9] },
      Op::Call { function: 4, args: vec![3, 6, 1], dest: vec![10] },
      Op::Ret { value: vec![10] },
    ],
  };
  fns.push(driver);

  let prog = make_program(
    true,
    fns,
    vec![Entry {
      name: "driver".into(),
      function: 5,
      inputs: vec![IoType::Field, IoType::Field],
      output: Some(IoType::Field),
    }],
  )
  .check()
  .unwrap();

  let backend = MutableStarkBackend::new_grouped_below_floor(
    &prog,
    fast_params(),
    &MutableGroupConfig::default(),
  )
  .unwrap();
  assert_all_degree_le_3(&backend, "adversarial_grouped_shared_ram_mux");

  // Confirm member_0..member_3 share ONE grouped circuit AND share physical
  // Read `value_cols`!
  let m0 = backend.function_layout(1).unwrap();
  let m1 = backend.function_layout(2).unwrap();
  let m2 = backend.function_layout(3).unwrap();
  let m3 = backend.function_layout(4).unwrap();
  let grp_ci = m0.circuit_index;
  assert_eq!(m1.circuit_index, grp_ci);
  assert_eq!(m2.circuit_index, grp_ci);
  assert_eq!(m3.circuit_index, grp_ci);

  let r0 = &m0.read_sites[0];
  for (idx, ml) in [m1, m2, m3].iter().enumerate() {
    let ri = &ml.read_sites[0];
    assert_eq!(
      ri.value_cols,
      r0.value_cols,
      "member_{} must share value_cols with member_0",
      idx + 1
    );
  }

  let rec0 = prog.execute("driver", vec![0, 7]).unwrap();
  let rec1 = prog.execute("driver", vec![1, 7]).unwrap();
  let rec2 = prog.execute("driver", vec![2, 7]).unwrap();
  assert_eq!(rec0.output, vec![211]); // 99 + 112
  assert_eq!(rec1.output, vec![311]); // 99 + 212
  assert_eq!(rec2.output, vec![411]); // 99 + 312

  let t0 = backend.build_traces(&rec0).unwrap();
  let t1 = backend.build_traces(&rec1).unwrap();
  let t2 = backend.build_traces(&rec2).unwrap();

  let honest0 = backend
    .prove_traces("driver", &[0, 7], &[211], rec0.final_clock, t0.clone())
    .unwrap();
  backend
    .verify("driver", &[0, 7], &[211], rec0.final_clock, &honest0)
    .unwrap();

  let mt_ci = backend.mem_trace_circuit_index(1).unwrap();
  let mt_w = 8;
  let driver_layout = backend.function_layout(5).unwrap();
  let bump_layout = backend.function_layout(0).unwrap();

  // Attack A: Stale read via SHARED `value_cols` inside the grouped chip +
  // matching `<MEM_TRACE:1>` tamper (member_0 reads val=10 instead of 99).
  // CALL + RAM bus all balance — ONLY `<MEM_TRACE:1>` read consistency rejects!
  let mut stale = t0.clone();
  stale[grp_ci].values[r0.value_cols[0]] = Val::from_u64(10);
  stale[grp_ci].values[m0.out_cols[0]] = Val::from_u64(122);
  for v in &mut stale[driver_layout.circuit_index].values {
    if *v == Val::from_u64(211) {
      *v = Val::from_u64(122);
    }
  }
  assert_eq!(stale[mt_ci].values[2 * mt_w + 3], Val::ONE);
  stale[mt_ci].values[2 * mt_w + 7] = Val::from_u64(10);

  let forged_stale = backend
    .prove_traces("driver", &[0, 7], &[122], rec0.final_clock, stale)
    .unwrap();
  assert!(
    backend
      .verify("driver", &[0, 7], &[122], rec0.final_clock, &forged_stale)
      .is_err(),
    "multi-stark MUST reject stale Read on shared value_cols in grouped chip"
  );

  // Attack B: Tamper `<MEM_TRACE:1>` timestamp on member_2's Read row to
  // non-strict `ts = 2`!
  let mut bad_ts = t2;
  bad_ts[mt_ci].values[2 * mt_w + 2] = Val::from_u64(2);
  let forged_ts = backend
    .prove_traces("driver", &[2, 7], &[411], rec2.final_clock, bad_ts)
    .unwrap();
  assert!(
    backend
      .verify("driver", &[2, 7], &[411], rec2.final_clock, &forged_ts)
      .is_err(),
    "multi-stark MUST reject non-strict timestamp in <MEM_TRACE:1> on grouped member_2"
  );

  // Attack C: Locate the cross-member merged CALL `delta` mux column inside the
  // grouped chip (holds 107 on member_0's trace and 207 on member_1's trace!),
  // tamper 107 -> 207 AND update bump chip, `<MEM_TRACE:1>`, member_0 out_cols,
  // and driver so CALL + RAM + `<MEM_TRACE:1>` + RANGE16 all balance and ONLY
  // the cross-member mux constraint rejects!
  let w = m0.main_width;
  let mux_col = (0..w)
    .find(|&c| {
      t0[grp_ci].values[c] == Val::from_u64(107)
        && t1[grp_ci].values[c] == Val::from_u64(207)
    })
    .expect("cross-member merged CALL delta mux column");

  let mut bad_mux = t0.clone();
  bad_mux[grp_ci].values[mux_col] = Val::from_u64(207);
  for c in 0..w {
    if t0[grp_ci].values[c] == Val::from_u64(112)
      && t1[grp_ci].values[c] == Val::from_u64(212)
    {
      bad_mux[grp_ci].values[c] = Val::from_u64(212);
    }
  }
  bad_mux[grp_ci].values[m0.out_cols[0]] = Val::from_u64(311);
  for v in &mut bad_mux[driver_layout.circuit_index].values {
    if *v == Val::from_u64(211) {
      *v = Val::from_u64(311);
    }
  }
  bad_mux[bump_layout.circuit_index] = t1[bump_layout.circuit_index].clone();
  bad_mux[mt_ci] = t1[mt_ci].clone();

  let forged_mux = backend
    .prove_traces("driver", &[0, 7], &[311], rec0.final_clock, bad_mux)
    .unwrap();
  assert!(
    backend
      .verify("driver", &[0, 7], &[311], rec0.final_clock, &forged_mux)
      .is_err(),
    "multi-stark MUST reject tampering a cross-member merged-lookup mux column"
  );
}

/// Validates `MutableGroupConfig` rejection of invalid parameters, `max_members = 1`
/// equivalence to ungrouped mode, and `MutableStarkBackend::new_grouped` with
/// production `Parameters::DEFAULT`.
#[test]
fn grouped_config_validation_and_production_default_parameters() {
  let fns = vec![
    Function {
      name: "inc_a".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 3,
      is_mutable: true,
      code: vec![
        Op::Literal { dest: 1, value: 1 },
        Op::Binary { dest: 2, operator: Binary::Add, left: 0, right: 1 },
        Op::Ret { value: vec![2] },
      ],
    },
    Function {
      name: "inc_b".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 3,
      is_mutable: true,
      code: vec![
        Op::Literal { dest: 1, value: 2 },
        Op::Binary { dest: 2, operator: Binary::Add, left: 0, right: 1 },
        Op::Ret { value: vec![2] },
      ],
    },
    Function {
      name: "entry".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 3,
      is_mutable: true,
      code: vec![
        Op::Call { function: 0, args: vec![0], dest: vec![1] },
        Op::Call { function: 1, args: vec![1], dest: vec![2] },
        Op::Ret { value: vec![2] },
      ],
    },
  ];
  let prog = make_program(
    true,
    fns,
    vec![Entry {
      name: "entry".into(),
      function: 2,
      inputs: vec![IoType::Field],
      output: Some(IoType::Field),
    }],
  )
  .check()
  .unwrap();

  // Invalid configs rejected cleanly.
  assert!(
    MutableStarkBackend::new_grouped_below_floor(
      &prog,
      fast_params(),
      &MutableGroupConfig { max_members: 0, ..Default::default() },
    )
    .is_err()
  );
  assert!(
    MutableStarkBackend::new_grouped_below_floor(
      &prog,
      fast_params(),
      &MutableGroupConfig {
        max_width_ratio_num: 1,
        max_width_ratio_den: 2,
        ..Default::default()
      },
    )
    .is_err()
  );
  assert!(
    MutableStarkBackend::new_grouped_below_floor(
      &prog,
      fast_params(),
      &MutableGroupConfig { max_width_ratio_den: 0, ..Default::default() },
    )
    .is_err()
  );
  assert!(
    MutableStarkBackend::new_grouped_below_floor(
      &prog,
      fast_params(),
      &MutableGroupConfig {
        hot_row_counts: Some(vec![1, 2]),
        ..Default::default()
      },
    )
    .is_err()
  );

  // `max_members = 1` keeps every function standalone.
  let no_group = MutableStarkBackend::new_grouped_below_floor(
    &prog,
    fast_params(),
    &MutableGroupConfig { max_members: 1, ..Default::default() },
  )
  .unwrap();
  assert_eq!(no_group.num_function_circuits(), 3);
  assert_eq!(no_group.function_groups(), &[vec![0], vec![1], vec![2]]);

  // Production `MutableStarkBackend::new_grouped` with `Parameters::DEFAULT`.
  let prod = MutableStarkBackend::new_grouped(
    &prog,
    Parameters::DEFAULT,
    &MutableGroupConfig::default(),
  )
  .unwrap();
  assert_eq!(prod.num_function_circuits(), 1);
  assert_eq!(prod.range16_circuit_index(), None);
  assert_all_degree_le_3(&prod, "prod_default_params");
  let rec = prog.execute("entry", vec![40]).unwrap();
  assert_eq!(rec.output, vec![43]);
  let proof = prod.prove("entry", &[40], &rec).unwrap();
  prod.verify("entry", &[40], &[43], rec.final_clock, &proof).unwrap();
  assert!(prod.verify("entry", &[40], &[44], rec.final_clock, &proof).is_err());
}

/// Validates static fan-in hot-function protection during unprofiled grouping
/// (`hot_row_counts == None`):
/// - A high-fan-in helper (`>= 64` static call sites across `>= 8` distinct
///   caller functions) stays standalone.
/// - A leaf callee of that small hot wrapper inherits static hotness and also
///   stays standalone.
/// - A local helper called `>= 64` times from only ONE caller function stays
///   cold and groups with same-signature cold siblings.
#[test]
fn static_hot_fanin_keeps_hot_helper_and_callee_standalone_while_grouping_cold()
{
  let mut fns = Vec::new();

  // fn 0: hot_leaf(x) -> x + 1 (called only by hot_wrapper, inherits hotness!)
  fns.push(Function {
    name: "hot_leaf".into(),
    params: vec![Type::Field],
    result: Type::Field,
    registers: 3,
    is_mutable: true,
    code: vec![
      Op::Literal { dest: 1, value: 1 },
      Op::Binary { dest: 2, operator: Binary::Add, left: 0, right: 1 },
      Op::Ret { value: vec![2] },
    ],
  });

  // fn 1: hot_wrapper(x) -> hot_leaf(x) (1 callee; called 72 times from 9 callers!)
  fns.push(Function {
    name: "hot_wrapper".into(),
    params: vec![Type::Field],
    result: Type::Field,
    registers: 2,
    is_mutable: true,
    code: vec![
      Op::Call { function: 0, args: vec![0], dest: vec![1] },
      Op::Ret { value: vec![1] },
    ],
  });

  // fn 2: local_join(x) -> x + 2 (called 72 times, but from ONLY 1 caller!)
  fns.push(Function {
    name: "local_join".into(),
    params: vec![Type::Field],
    result: Type::Field,
    registers: 3,
    is_mutable: true,
    code: vec![
      Op::Literal { dest: 1, value: 2 },
      Op::Binary { dest: 2, operator: Binary::Add, left: 0, right: 1 },
      Op::Ret { value: vec![2] },
    ],
  });

  // fns 3..9: 6 cold siblings of identical signature `(Field) -> Field`.
  for k in 0u64..6 {
    fns.push(Function {
      name: format!("cold_{k}"),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 3,
      is_mutable: true,
      code: vec![
        Op::Literal { dest: 1, value: 10 + k },
        Op::Binary { dest: 2, operator: Binary::Add, left: 0, right: 1 },
        Op::Ret { value: vec![2] },
      ],
    });
  }

  // fns 9..18: 9 distinct callers, each calling `hot_wrapper` 8 times (72 total).
  for c in 0..9 {
    let mut code = Vec::new();
    let mut cur = 0usize;
    let mut next_reg = 1usize;
    for _ in 0..8 {
      let dst = next_reg;
      next_reg += 1;
      code.push(Op::Call { function: 1, args: vec![cur], dest: vec![dst] });
      cur = dst;
    }
    code.push(Op::Ret { value: vec![cur] });
    fns.push(Function {
      name: format!("hot_caller_{c}"),
      params: vec![Type::Field],
      result: Type::Field,
      registers: next_reg,
      is_mutable: true,
      code,
    });
  }

  // fn 18: single_caller_72(x) -> calls `local_join` 72 times (only 1 distinct caller!).
  {
    let mut code = Vec::new();
    let mut cur = 0usize;
    let mut next_reg = 1usize;
    for _ in 0..72 {
      let dst = next_reg;
      next_reg += 1;
      code.push(Op::Call { function: 2, args: vec![cur], dest: vec![dst] });
      cur = dst;
    }
    code.push(Op::Ret { value: vec![cur] });
    fns.push(Function {
      name: "single_caller_72".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: next_reg,
      is_mutable: true,
      code,
    });
  }

  // fn 19: entry driver calling hot_caller_0, cold_0..cold_5, and local_join.
  {
    let mut code = Vec::new();
    let mut cur = 0usize;
    let mut next_reg = 1usize;
    for callee in [9usize, 3, 4, 5, 6, 7, 8, 2] {
      let dst = next_reg;
      next_reg += 1;
      code.push(Op::Call {
        function: callee,
        args: vec![cur],
        dest: vec![dst],
      });
      cur = dst;
    }
    code.push(Op::Ret { value: vec![cur] });
    fns.push(Function {
      name: "driver".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: next_reg,
      is_mutable: true,
      code,
    });
  }

  let prog = make_program(
    true,
    fns,
    vec![Entry {
      name: "driver".into(),
      function: 19,
      inputs: vec![IoType::Field],
      output: Some(IoType::Field),
    }],
  )
  .check()
  .unwrap();

  let backend = MutableStarkBackend::new_grouped_below_floor(
    &prog,
    fast_params(),
    &MutableGroupConfig::default(),
  )
  .unwrap();
  assert_all_degree_le_3(&backend, "static_hot_fanin");

  // `hot_wrapper` (fn 1) and its callee `hot_leaf` (fn 0) MUST stay standalone!
  let leaf_ci = backend.function_layout(0).unwrap().circuit_index;
  let wrap_ci = backend.function_layout(1).unwrap().circuit_index;
  assert_eq!(
    backend.function_groups()[leaf_ci],
    vec![0],
    "hot_leaf (callee of hot_wrapper) must stay standalone"
  );
  assert_eq!(
    backend.function_groups()[wrap_ci],
    vec![1],
    "hot_wrapper (72 call sites across 9 callers) must stay standalone"
  );

  // `local_join` (fn 2: 72 calls from 1 caller) and `cold_0..5` (fns 3..8) MUST group!
  let local_ci = backend.function_layout(2).unwrap().circuit_index;
  assert!(
    backend.function_groups()[local_ci].len() >= 2,
    "local_join (only 1 distinct caller) should group with cold siblings, got {:?}",
    backend.function_groups()[local_ci]
  );
  let cold0_ci = backend.function_layout(3).unwrap().circuit_index;
  assert!(
    backend.function_groups()[cold0_ci].len() >= 6,
    "cold siblings should group together, got {:?}",
    backend.function_groups()[cold0_ci]
  );

  // Prove, verify, and verify tampered output & clock are rejected.
  let rec = prog.execute("driver", vec![5]).unwrap();
  // 5 + 8 (hot_caller_0) + (10+11+12+13+14+15) + 2 (local_join) = 90
  assert_eq!(rec.output, vec![90]);
  let proof = backend.prove("driver", &[5], &rec).unwrap();
  backend.verify("driver", &[5], &[90], rec.final_clock, &proof).unwrap();
  assert!(
    backend.verify("driver", &[5], &[91], rec.final_clock, &proof).is_err()
  );
  assert!(
    backend.verify("driver", &[5], &[90], rec.final_clock + 1, &proof).is_err()
  );
}

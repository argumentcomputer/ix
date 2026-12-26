//! End-to-end execution, static effect-checking, artifact round-tripping,
//! real Multi-STARK offline-RAM proving/verifying, and adversarial witness-
//! tampering negative controls for mutable pointers (`MutPtr<T>`) and mutable
//! functions (`is_mutable: true`).
#[cfg(feature = "stark")]
use aiur::trace::stark::{MutableStarkBackend, Parameters};
use aiur::{
  QueryInput,
  artifact::Package,
  bytecode::{
    Binary, Entry, Function, Instruction as Op, Map, Program, Table, Type,
    VERSION,
  },
  hints::HintChannels,
  ram::RamOpKind,
  value::IoType,
};
#[cfg(feature = "stark")]
use multi_stark::{
  p3_field::PrimeCharacteristicRing,
  p3_matrix::{Matrix, dense::RowMajorMatrix},
  types::Val,
};

const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;

#[cfg(feature = "stark")]
fn fast_stark_params() -> Parameters {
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

fn imm_ptr(target: Type) -> Type {
  Type::Ptr { target: Box::new(target) }
}

fn make_program(functions: Vec<Function>, entries: Vec<Entry>) -> Program {
  Program {
    version: VERSION,
    modulus: GOLDILOCKS,
    functions,
    enums: vec![],
    tables: vec![],
    maps: vec![],
    entries,
  }
}

// ---------------------------------------------------------------------------
// Test 1: Basic alloc -> read -> write -> read counter (scalar + multi-word)

fn counter_program() -> Program {
  // mut fn counter(init: Field) -> Field:
  //   r0 = init
  //   r1 = alloc(Field, [r0])         // t=1 -> 2
  //   r2 = read(Field, r1)            // t=2 -> 3
  //   r3 = 1
  //   r4 = r2 + r3
  //   write(Field, r1, [r4])          // t=3 -> 4
  //   r5 = read(Field, r1)            // t=4 -> 5
  //   ret r5
  make_program(
    vec![Function {
      name: "counter".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 6,
      is_mutable: true,
      no_memoize: false,
      code: vec![
        Op::Alloc { r#type: Type::Field, values: vec![0], dest: 1 },
        Op::Read { r#type: Type::Field, pointer: 1, dest: vec![2] },
        Op::Literal { dest: 3, value: 1 },
        Op::Binary { dest: 4, operator: Binary::Add, left: 2, right: 3 },
        Op::Write { r#type: Type::Field, pointer: 1, values: vec![4] },
        Op::Read { r#type: Type::Field, pointer: 1, dest: vec![5] },
        Op::Ret { value: vec![5] },
      ],
    }],
    vec![Entry {
      name: "counter".into(),
      function: 0,
      inputs: vec![IoType::Field],
      output: Some(IoType::Field),
    }],
  )
}

#[test]
fn counter_alloc_read_write_read_executes_and_logs_accurately() {
  let checked = counter_program().check().unwrap();
  assert!(checked.has_mutable_functions());
  assert!(checked.is_mutable(0));
  assert_eq!(checked.ram_widths(), &[1]);

  let rec = checked.execute("counter", vec![41]).unwrap();
  assert_eq!(rec.output, vec![42]);
  // t=0 -> entry bump -> 1 (alloc) -> 2 (read) -> 3 (write) -> 4 (read) -> 5
  assert_eq!(rec.final_clock, 5);
  assert_eq!(rec.queries.len(), 0);
  assert_eq!(rec.mutable_queries.len(), 1);

  let call = rec.mutable_queries.table(0).unwrap().get(0).unwrap();
  assert_eq!(call.t_in, 0);
  assert_eq!(call.t_out, 5);
  assert_eq!(call.args, &[41]);
  assert_eq!(call.output, &[42]);
  assert_eq!(call.ram_event_start, 0);
  assert_eq!(call.ram_event_end, 4);
  assert_eq!(call.direct_ram_events, &[0, 1, 2, 3]);
  assert!(call.mutable_subcalls.is_empty());

  assert_eq!(rec.ram.log().len(), 4);
  let e0 = rec.ram.log().get(0).unwrap();
  assert_eq!(
    (e0.kind, e0.addr, e0.prev_ts, e0.cur_ts, e0.old_words, e0.new_words),
    (RamOpKind::Alloc, 0, 0, 1, &[][..], &[41][..])
  );
  let e1 = rec.ram.log().get(1).unwrap();
  assert_eq!(
    (e1.kind, e1.addr, e1.prev_ts, e1.cur_ts, e1.old_words, e1.new_words),
    (RamOpKind::Read, 0, 1, 2, &[41][..], &[41][..])
  );
  let e2 = rec.ram.log().get(2).unwrap();
  assert_eq!(
    (e2.kind, e2.addr, e2.prev_ts, e2.cur_ts, e2.old_words, e2.new_words),
    (RamOpKind::Write, 0, 2, 3, &[41][..], &[42][..])
  );
  let e3 = rec.ram.log().get(3).unwrap();
  assert_eq!(
    (e3.kind, e3.addr, e3.prev_ts, e3.cur_ts, e3.old_words, e3.new_words),
    (RamOpKind::Read, 0, 3, 4, &[42][..], &[42][..])
  );

  let bucket = rec.ram.bucket(1).unwrap();
  assert_eq!(bucket.len(), 1);
  assert_eq!(bucket.cell_words(0), Some(&[42][..]));
  assert_eq!(bucket.cell_last_ts(0), Some(4));
}

#[cfg(feature = "stark")]
#[test]
fn stark_counter_proves_verifies_and_rejects_wrong_claims() {
  let checked = counter_program().check().unwrap();
  let backend =
    MutableStarkBackend::new_below_floor(&checked, fast_stark_params())
      .unwrap();
  let rec = checked.execute("counter", vec![41]).unwrap();
  let proof = backend.prove("counter", &[41], &rec).unwrap();

  backend
    .verify("counter", &[41], &rec.output, rec.final_clock, &proof)
    .unwrap();
  // Wrong output rejected.
  assert!(
    backend.verify("counter", &[41], &[41], rec.final_clock, &proof).is_err()
  );
  // Wrong final_clock rejected.
  assert!(
    backend
      .verify("counter", &[41], &[42], rec.final_clock + 1, &proof)
      .is_err()
  );
  // Wrong input rejected.
  assert!(
    backend.verify("counter", &[40], &[42], rec.final_clock, &proof).is_err()
  );
}

#[cfg(feature = "stark")]
#[test]
fn stark_counter_passes_production_default_security_parameters() {
  let checked = counter_program().check().unwrap();
  let backend =
    MutableStarkBackend::new(&checked, Parameters::DEFAULT).unwrap();
  let rec = checked.execute("counter", vec![7]).unwrap();
  assert_eq!(rec.output, vec![8]);
  let proof = backend.prove("counter", &[7], &rec).unwrap();
  backend
    .verify("counter", &[7], &rec.output, rec.final_clock, &proof)
    .unwrap();
}

#[cfg(feature = "stark")]
#[test]
fn stark_multi_word_ram_bucket_proves_and_verifies() {
  let triple = Type::Tuple { items: vec![Type::Field; 3] };
  let io_triple = IoType::Tuple { items: vec![IoType::Field; 3] };
  let prog = make_program(
    vec![Function {
      name: "swap_triple".into(),
      params: vec![triple.clone()],
      result: triple.clone(),
      registers: 10,
      is_mutable: true,
      no_memoize: false,
      code: vec![
        Op::Alloc { r#type: triple.clone(), values: vec![0, 1, 2], dest: 3 },
        Op::Read { r#type: triple.clone(), pointer: 3, dest: vec![4, 5, 6] },
        Op::Write { r#type: triple.clone(), pointer: 3, values: vec![6, 5, 4] },
        Op::Read { r#type: triple, pointer: 3, dest: vec![7, 8, 9] },
        Op::Ret { value: vec![7, 8, 9] },
      ],
    }],
    vec![Entry {
      name: "swap_triple".into(),
      function: 0,
      inputs: vec![io_triple.clone()],
      output: Some(io_triple),
    }],
  )
  .check()
  .unwrap();

  let rec = prog.execute("swap_triple", vec![11, 22, 33]).unwrap();
  assert_eq!(rec.output, vec![33, 22, 11]);
  assert_eq!(rec.final_clock, 5);
  let backend =
    MutableStarkBackend::new_below_floor(&prog, fast_stark_params()).unwrap();
  assert!(backend.alloc_circuit_index(3).is_some());
  assert!(backend.ram_final_circuit_index(3).is_some());
  let proof = backend.prove("swap_triple", &[11, 22, 33], &rec).unwrap();
  backend
    .verify("swap_triple", &[11, 22, 33], &rec.output, rec.final_clock, &proof)
    .unwrap();
}

// ---------------------------------------------------------------------------
// Test 2: Two aliased pointers AND two distinct alloc(0) cells

fn aliasing_program() -> Program {
  // mut fn aliasing() -> (Field, Field, Field):
  //   r0 = 0
  //   r1 = alloc(Field, [r0])        // p = addr 0
  //   r2 = copy(r1)                  // q = p (alias)
  //   r3 = alloc(Field, [r0])        // r = addr 1 (distinct cell with same value 0!)
  //   r4 = mut_ptr_eq(r1, r2)        // 1 (p == q)
  //   r5 = mut_ptr_eq(r1, r3)        // 0 (p != r)
  //   r6 = 10
  //   write(Field, r1, [r6])         // *p = 10
  //   r7 = read(Field, r2)           // *q == 10
  //   r8 = read(Field, r3)           // *r == 0
  //   assert_eq(r8, r0)
  //   ret (r4, r5, r7)               // (1, 0, 10)
  let out_ty = Type::Tuple { items: vec![Type::Field; 3] };
  let io_out = IoType::Tuple { items: vec![IoType::Field; 3] };
  make_program(
    vec![Function {
      name: "aliasing".into(),
      params: vec![],
      result: out_ty,
      registers: 9,
      is_mutable: true,
      no_memoize: false,
      code: vec![
        Op::Literal { dest: 0, value: 0 },
        Op::Alloc { r#type: Type::Field, values: vec![0], dest: 1 },
        Op::Copy { dest: vec![2], source: vec![1] },
        Op::Alloc { r#type: Type::Field, values: vec![0], dest: 3 },
        Op::MutPtrEq { dest: 4, left: 1, right: 2 },
        Op::MutPtrEq { dest: 5, left: 1, right: 3 },
        Op::Literal { dest: 6, value: 10 },
        Op::Write { r#type: Type::Field, pointer: 1, values: vec![6] },
        Op::Read { r#type: Type::Field, pointer: 2, dest: vec![7] },
        Op::Read { r#type: Type::Field, pointer: 3, dest: vec![8] },
        Op::AssertEq {
          left: vec![8],
          right: vec![0],
          message: Some("distinct alloc cell was clobbered".into()),
          runtime_check: true,
        },
        Op::Ret { value: vec![4, 5, 7] },
      ],
    }],
    vec![Entry {
      name: "aliasing".into(),
      function: 0,
      inputs: vec![],
      output: Some(io_out),
    }],
  )
}

#[test]
fn aliasing_and_distinct_alloc_identity_execute_correctly() {
  let checked = aliasing_program().check().unwrap();
  let rec = checked.execute("aliasing", vec![]).unwrap();
  assert_eq!(rec.output, vec![1, 0, 10]);
  // 1 (entry) + 2 (allocs) + 1 (write) + 2 (reads) = 6; MutPtrEq does not bump clock!
  assert_eq!(rec.final_clock, 6);
  let bucket = rec.ram.bucket(1).unwrap();
  assert_eq!(bucket.len(), 2);
  assert_eq!(bucket.cell_words(0), Some(&[10][..]));
  assert_eq!(bucket.cell_words(1), Some(&[0][..]));
}

#[cfg(feature = "stark")]
#[test]
fn stark_aliasing_and_distinct_alloc_identity_proves_and_verifies() {
  let checked = aliasing_program().check().unwrap();
  let backend =
    MutableStarkBackend::new_below_floor(&checked, fast_stark_params())
      .unwrap();
  let rec = checked.execute("aliasing", vec![]).unwrap();
  let proof = backend.prove("aliasing", &[], &rec).unwrap();
  backend
    .verify("aliasing", &[], &rec.output, rec.final_clock, &proof)
    .unwrap();
}

// ---------------------------------------------------------------------------
// Test 3: Recursive mutable function with branching & joining timestamps

fn recursive_sum_program() -> Program {
  // fn 0 (mut): accum_loop(n: Field, acc: MutPtr<Field>) -> Field
  //   0: branch [(r0, 0)] otherwise 3
  //   1: r2 = read(Field, r1)
  //   2: ret r2
  //   3: r3 = read(Field, r1)
  //   4: branch [(r0, 2)] otherwise 10      // unequal RAM ops on branches -> tests timestamp join!
  //   5: r4 = 100
  //   6: r5 = r3 + r4
  //   7: write(Field, r1, [r5])
  //   8: r6 = read(Field, r1)               // scratch read -> branch A advances clock by +3
  //   9: jump 10                            // wait: let branch A write final r3+2 then jump to join!
  // Let's write cleanly with explicit jump to join at PC 13:
  //   0: branch [(r0, 0)] otherwise 3
  //   1: r2 = read(Field, r1)
  //   2: ret r2
  //   3: r3 = read(Field, r1)
  //   4: branch [(r0, 2)] otherwise 11
  //   5: r4 = 100
  //   6: r5 = r3 + r4
  //   7: write(Field, r1, [r5])             // extra write (+1 clock)
  //   8: r6 = read(Field, r1)               // extra read  (+1 clock)
  //   9: r7 = r6 - r4                       // restores r3
  //  10: r8 = r7 + r0
  //  11: write(Field, r1, [r8])             // write (+1 clock)
  //  12: jump 15
  //  -- otherwise at PC 13:
  //  13: r8 = r3 + r0
  //  14: write(Field, r1, [r8])             // single write (+1 clock)
  //  -- join at PC 15 (branch A advanced +3, branch B advanced +1!):
  //  15: r9 = 1
  //  16: r10 = r0 - r9
  //  17: r11 = call accum_loop(r10, r1)
  //  18: ret r11
  //
  // fn 1 (mut, entry): sum_to_n(n: Field) -> Field
  //   0: r1 = 0
  //   1: r2 = alloc(Field, [r1])
  //   2: r3 = call accum_loop(r0, r2)
  //   3: ret r3
  make_program(
    vec![
      Function {
        name: "accum_loop".into(),
        params: vec![Type::Field, mut_ptr(Type::Field)],
        result: Type::Field,
        registers: 12,
        is_mutable: true,
        no_memoize: false,
        code: vec![
          Op::Branch { tests: vec![(0, 0)], otherwise: 3 },
          Op::Read { r#type: Type::Field, pointer: 1, dest: vec![2] },
          Op::Ret { value: vec![2] },
          Op::Read { r#type: Type::Field, pointer: 1, dest: vec![3] },
          Op::Branch { tests: vec![(0, 2)], otherwise: 13 },
          Op::Literal { dest: 4, value: 100 },
          Op::Binary { dest: 5, operator: Binary::Add, left: 3, right: 4 },
          Op::Write { r#type: Type::Field, pointer: 1, values: vec![5] },
          Op::Read { r#type: Type::Field, pointer: 1, dest: vec![6] },
          Op::Binary { dest: 7, operator: Binary::Sub, left: 6, right: 4 },
          Op::Binary { dest: 8, operator: Binary::Add, left: 7, right: 0 },
          Op::Write { r#type: Type::Field, pointer: 1, values: vec![8] },
          Op::Jump { target: 15 },
          // otherwise (PC 13)
          Op::Binary { dest: 8, operator: Binary::Add, left: 3, right: 0 },
          Op::Write { r#type: Type::Field, pointer: 1, values: vec![8] },
          // join (PC 15)
          Op::Literal { dest: 9, value: 1 },
          Op::Binary { dest: 10, operator: Binary::Sub, left: 0, right: 9 },
          Op::Call { function: 0, args: vec![10, 1], dest: vec![11] },
          Op::Ret { value: vec![11] },
        ],
      },
      Function {
        name: "sum_to_n".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 4,
        is_mutable: true,
        no_memoize: false,
        code: vec![
          Op::Literal { dest: 1, value: 0 },
          Op::Alloc { r#type: Type::Field, values: vec![1], dest: 2 },
          Op::Call { function: 0, args: vec![0, 2], dest: vec![3] },
          Op::Ret { value: vec![3] },
        ],
      },
    ],
    vec![Entry {
      name: "sum_to_n".into(),
      function: 1,
      inputs: vec![IoType::Field],
      output: Some(IoType::Field),
    }],
  )
}

#[test]
fn recursive_mutable_sum_with_branch_join_timestamps_executes() {
  let checked = recursive_sum_program().check().unwrap();
  let rec = checked.execute("sum_to_n", vec![5]).unwrap();
  assert_eq!(rec.output, vec![15]); // 5 + 4 + 3 + 2 + 1 = 15
  assert_eq!(rec.mutable_queries.table(1).unwrap().len(), 1);
  let loop_tbl = rec.mutable_queries.table(0).unwrap();
  assert_eq!(loop_tbl.len(), 6); // n = 5, 4, 3, 2, 1, 0
  // Verify strictly nested telescoping timestamps across every recursive call!
  for i in 0..5 {
    let parent = loop_tbl.get(i).unwrap();
    let child = loop_tbl.get(i + 1).unwrap();
    assert!(parent.t_in < child.t_in);
    assert_eq!(child.t_out, parent.t_out);
    assert_eq!(parent.mutable_subcalls, &[(0, i + 1)]);
  }
  assert!(loop_tbl.get(5).unwrap().mutable_subcalls.is_empty());
  assert_eq!(rec.ram.bucket(1).unwrap().cell_words(0), Some(&[15][..]));
}

#[cfg(feature = "stark")]
#[test]
fn stark_recursive_mutable_sum_with_branch_join_proves_and_verifies() {
  let checked = recursive_sum_program().check().unwrap();
  let backend =
    MutableStarkBackend::new_below_floor(&checked, fast_stark_params())
      .unwrap();
  let rec = checked.execute("sum_to_n", vec![5]).unwrap();
  let proof = backend.prove("sum_to_n", &[5], &rec).unwrap();
  backend
    .verify("sum_to_n", &[5], &rec.output, rec.final_clock, &proof)
    .unwrap();
  assert!(
    backend.verify("sum_to_n", &[5], &[14], rec.final_clock, &proof).is_err()
  );
}

// ---------------------------------------------------------------------------
// Test 4: Mixed mutable + pure memoized functions

fn mixed_pure_and_mutable_program() -> Program {
  // fn 0 (PURE): square_plus_one(x: Field) -> Field = x * x + 1
  // fn 1 (MUT):  entry(x: Field) -> Field:
  //   p = alloc(0)                 // t=1 -> 2
  //   a = square_plus_one(x)       // pure call #1 (clock unchanged!)
  //   write(p, a)                  // t=2 -> 3
  //   b = square_plus_one(x)       // pure call #2 -> memo hit!
  //   c = square_plus_one(x)       // pure call #3 -> memo hit!
  //   v = read(p)                  // t=3 -> 4
  //   ret v + b + c                // 3 * (x*x + 1)
  make_program(
    vec![
      Function {
        name: "square_plus_one".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 4,
        is_mutable: false,
        no_memoize: false,
        code: vec![
          Op::Binary { dest: 1, operator: Binary::Mul, left: 0, right: 0 },
          Op::Literal { dest: 2, value: 1 },
          Op::Binary { dest: 3, operator: Binary::Add, left: 1, right: 2 },
          Op::Ret { value: vec![3] },
        ],
      },
      Function {
        name: "mixed_entry".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 9,
        is_mutable: true,
        no_memoize: false,
        code: vec![
          Op::Literal { dest: 1, value: 0 },
          Op::Alloc { r#type: Type::Field, values: vec![1], dest: 2 },
          Op::Call { function: 0, args: vec![0], dest: vec![3] },
          Op::Write { r#type: Type::Field, pointer: 2, values: vec![3] },
          Op::Call { function: 0, args: vec![0], dest: vec![4] },
          Op::Call { function: 0, args: vec![0], dest: vec![5] },
          Op::Read { r#type: Type::Field, pointer: 2, dest: vec![6] },
          Op::Binary { dest: 7, operator: Binary::Add, left: 6, right: 4 },
          Op::Binary { dest: 8, operator: Binary::Add, left: 7, right: 5 },
          Op::Ret { value: vec![8] },
        ],
      },
    ],
    vec![Entry {
      name: "mixed_entry".into(),
      function: 1,
      inputs: vec![IoType::Field],
      output: Some(IoType::Field),
    }],
  )
}

#[test]
fn mixed_mutable_and_pure_memoized_execution_keeps_tables_disjoint() {
  let checked = mixed_pure_and_mutable_program().check().unwrap();
  let rec = checked.execute("mixed_entry", vec![6]).unwrap();
  // 6*6 + 1 = 37; 3 * 37 = 111
  assert_eq!(rec.output, vec![111]);
  // Pure helper called 3 times with same input => 1 memo row with multiplicity 3!
  let pure_out =
    rec.queries.get(&QueryInput { function: 0, args: vec![6] }).unwrap();
  assert_eq!(pure_out.output.as_ref(), &[37]);
  assert_eq!(pure_out.multiplicity, 3);
  // Mutable entry bypasses QueryMap completely and uses append-only MutableQueryLog!
  assert_eq!(rec.queries.callable_rows(1), Some(0));
  assert_eq!(rec.mutable_queries.table(0).unwrap().len(), 0);
  assert_eq!(rec.mutable_queries.table(1).unwrap().len(), 1);
  // Pure calls do NOT advance logical clock: 1 (entry) + 1 (alloc) + 1 (write) + 1 (read) = 4.
  assert_eq!(rec.final_clock, 4);
}

#[cfg(feature = "stark")]
#[test]
fn stark_mixed_mutable_and_pure_memoized_proves_and_verifies() {
  let checked = mixed_pure_and_mutable_program().check().unwrap();
  let backend =
    MutableStarkBackend::new_below_floor(&checked, fast_stark_params())
      .unwrap();
  let rec = checked.execute("mixed_entry", vec![6]).unwrap();
  let proof = backend.prove("mixed_entry", &[6], &rec).unwrap();
  backend
    .verify("mixed_entry", &[6], &rec.output, rec.final_clock, &proof)
    .unwrap();
}

// ---------------------------------------------------------------------------
// Test 5: Mixed immutable Ptr (ROM) + mutable MutPtr (RAM) in same program

fn mixed_rom_and_ram_program() -> Program {
  let pair = Type::Tuple { items: vec![Type::Field; 2] };
  let out_ty = Type::Tuple { items: vec![Type::Field; 3] };
  let io_out = IoType::Tuple { items: vec![IoType::Field; 3] };
  make_program(
    vec![Function {
      name: "rom_and_ram".into(),
      params: vec![Type::Field, Type::Field],
      result: out_ty,
      registers: 19,
      is_mutable: true,
      no_memoize: false,
      code: vec![
        // Immutable ROM: two stores of (a, b) intern to the SAME address!
        Op::Store { r#type: pair.clone(), value: vec![0, 1], dest: 2 },
        Op::Store { r#type: pair.clone(), value: vec![0, 1], dest: 3 },
        Op::PtrEq { dest: 4, left: 2, right: 3 }, // == 1
        // Mutable RAM: two allocs of (a, b) get DISTINCT addresses!
        Op::Alloc { r#type: pair.clone(), values: vec![0, 1], dest: 5 },
        Op::Alloc { r#type: pair.clone(), values: vec![0, 1], dest: 6 },
        Op::MutPtrEq { dest: 7, left: 5, right: 6 }, // == 0
        // Load from ROM, mutate ram1, verify ram2 unchanged.
        Op::Load { r#type: pair.clone(), pointer: 2, dest: vec![8, 9] },
        Op::Literal { dest: 10, value: 1 },
        Op::Literal { dest: 11, value: 2 },
        Op::Binary { dest: 12, operator: Binary::Add, left: 8, right: 10 },
        Op::Binary { dest: 13, operator: Binary::Add, left: 9, right: 11 },
        Op::Write { r#type: pair.clone(), pointer: 5, values: vec![12, 13] },
        Op::Read { r#type: pair.clone(), pointer: 5, dest: vec![14, 15] },
        Op::Read { r#type: pair, pointer: 6, dest: vec![16, 17] },
        Op::Binary { dest: 18, operator: Binary::Add, left: 14, right: 15 },
        Op::Binary { dest: 18, operator: Binary::Add, left: 18, right: 16 },
        Op::Binary { dest: 18, operator: Binary::Add, left: 18, right: 17 },
        Op::Ret { value: vec![4, 7, 18] },
      ],
    }],
    vec![Entry {
      name: "rom_and_ram".into(),
      function: 0,
      inputs: vec![IoType::Field, IoType::Field],
      output: Some(io_out),
    }],
  )
}

#[test]
fn mixed_immutable_rom_and_mutable_ram_execute_distinctly() {
  let checked = mixed_rom_and_ram_program().check().unwrap();
  assert_eq!(checked.rom_widths(), vec![2]);
  assert_eq!(checked.ram_widths(), &[2]);

  let rec = checked.execute("rom_and_ram", vec![10, 20]).unwrap();
  // rom_same = 1, ram_same = 0, sum = (11 + 22) + (10 + 20) = 63
  assert_eq!(rec.output, vec![1, 0, 63]);
  // ROM interned into 1 cell with multiplicity 3 (2 stores + 1 load).
  assert_eq!(rec.memory.len(), 1);
  assert_eq!(rec.memory.get(0).unwrap().multiplicity, 3);
  // RAM allocated 2 distinct cells (0 and 1).
  assert_eq!(rec.ram.bucket(2).unwrap().len(), 2);
  assert_eq!(rec.ram.bucket(2).unwrap().cell_words(0), Some(&[11, 22][..]));
  assert_eq!(rec.ram.bucket(2).unwrap().cell_words(1), Some(&[10, 20][..]));
  // ROM store/load do NOT bump clock: 1 (entry) + 2 (alloc) + 1 (write) + 2 (read) = 6.
  assert_eq!(rec.final_clock, 6);
}

#[cfg(feature = "stark")]
#[test]
fn stark_mixed_immutable_rom_and_mutable_ram_proves_and_verifies() {
  let checked = mixed_rom_and_ram_program().check().unwrap();
  let backend =
    MutableStarkBackend::new_below_floor(&checked, fast_stark_params())
      .unwrap();
  assert!(backend.rom_circuit_index(2).is_some());
  assert!(backend.alloc_circuit_index(2).is_some());
  assert!(backend.ram_final_circuit_index(2).is_some());
  let rec = checked.execute("rom_and_ram", vec![10, 20]).unwrap();
  let proof = backend.prove("rom_and_ram", &[10, 20], &rec).unwrap();
  backend
    .verify("rom_and_ram", &[10, 20], &rec.output, rec.final_clock, &proof)
    .unwrap();
}

// ---------------------------------------------------------------------------
// Test 6: Static effect-checker negative tests & artifact/serde roundtrip

#[test]
fn effect_checker_rejects_ram_ops_and_mutable_calls_in_pure_functions() {
  // 6a: Pure function with Alloc -> rejected.
  let p_alloc = make_program(
    vec![Function {
      name: "bad_alloc".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 2,
      is_mutable: false,
      no_memoize: false,
      code: vec![
        Op::Alloc { r#type: Type::Field, values: vec![0], dest: 1 },
        Op::Ret { value: vec![0] },
      ],
    }],
    vec![],
  );
  assert!(p_alloc.check().unwrap_err().contains("mutable"));

  // 6b: Pure function with Read -> rejected.
  let p_read = make_program(
    vec![Function {
      name: "bad_read".into(),
      params: vec![mut_ptr(Type::Field)],
      result: Type::Field,
      registers: 2,
      is_mutable: false,
      no_memoize: false,
      code: vec![
        Op::Read { r#type: Type::Field, pointer: 0, dest: vec![1] },
        Op::Ret { value: vec![1] },
      ],
    }],
    vec![],
  );
  assert!(p_read.check().unwrap_err().contains("mutable"));

  // 6c: Pure function with Write -> rejected.
  let p_write = make_program(
    vec![Function {
      name: "bad_write".into(),
      params: vec![mut_ptr(Type::Field), Type::Field],
      result: Type::Field,
      registers: 2,
      is_mutable: false,
      no_memoize: false,
      code: vec![
        Op::Write { r#type: Type::Field, pointer: 0, values: vec![1] },
        Op::Ret { value: vec![1] },
      ],
    }],
    vec![],
  );
  assert!(p_write.check().unwrap_err().contains("mutable"));

  // 6d: Pure function calling a mutable function -> rejected.
  let p_call_mut = make_program(
    vec![
      Function {
        name: "mut_helper".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 2,
        is_mutable: true,
        no_memoize: false,
        code: vec![
          Op::Alloc { r#type: Type::Field, values: vec![0], dest: 1 },
          Op::Ret { value: vec![0] },
        ],
      },
      Function {
        name: "pure_caller".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 2,
        is_mutable: false,
        no_memoize: false,
        code: vec![
          Op::Call { function: 0, args: vec![0], dest: vec![1] },
          Op::Ret { value: vec![1] },
        ],
      },
    ],
    vec![],
  );
  assert!(p_call_mut.check().unwrap_err().contains("mutable"));
}

#[test]
fn mut_ptr_is_rejected_in_entry_args_hints_tables_maps_and_assert_eq() {
  // Entry parameter containing MutPtr -> rejected.
  let p_entry = make_program(
    vec![Function {
      name: "bad_entry".into(),
      params: vec![mut_ptr(Type::Field)],
      result: Type::Field,
      registers: 2,
      is_mutable: true,
      no_memoize: false,
      code: vec![Op::Literal { dest: 1, value: 0 }, Op::Ret { value: vec![1] }],
    }],
    vec![Entry {
      name: "bad_entry".into(),
      function: 0,
      inputs: vec![IoType::Field],
      output: Some(IoType::Field),
    }],
  );
  assert!(p_entry.check().unwrap_err().contains("pointer"));

  // Hint producing or keyed by MutPtr -> rejected.
  for (r#type, key_type) in
    [(mut_ptr(Type::Field), Type::Field), (Type::Field, mut_ptr(Type::Field))]
  {
    let p_hint = make_program(
      vec![Function {
        name: "bad_hint".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 2,
        is_mutable: true,
        no_memoize: false,
        code: vec![
          Op::Hint {
            channel: "c".into(),
            r#type,
            key_type,
            key: vec![0],
            dest: vec![1],
          },
          Op::Ret { value: vec![0] },
        ],
      }],
      vec![],
    );
    assert!(p_hint.check().unwrap_err().contains("hint"));
  }

  // Table / Map containing MutPtr -> rejected.
  let p_table = Program {
    version: VERSION,
    modulus: GOLDILOCKS,
    functions: vec![],
    enums: vec![],
    tables: vec![
      Table {
        name: "bad_in".into(),
        r#type: Type::Tuple { items: vec![mut_ptr(Type::Field)] },
        rows: vec![vec![0]],
      },
      Table { name: "ok_out".into(), r#type: Type::Field, rows: vec![vec![0]] },
    ],
    maps: vec![Map {
      name: "bad_map".into(),
      params: vec![mut_ptr(Type::Field)],
      result: Type::Field,
      input: 0,
      output: 1,
    }],
    entries: vec![],
  };
  assert!(p_table.check().unwrap_err().contains("pointer"));

  // AssertEq on a MutPtr register (direct or after Copy) -> rejected.
  let p_assert_eq = make_program(
    vec![Function {
      name: "bad_assert".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 4,
      is_mutable: true,
      no_memoize: false,
      code: vec![
        Op::Alloc { r#type: Type::Field, values: vec![0], dest: 1 },
        Op::Copy { dest: vec![2], source: vec![1] },
        Op::Alloc { r#type: Type::Field, values: vec![0], dest: 3 },
        Op::AssertEq {
          left: vec![2],
          right: vec![3],
          message: None,
          runtime_check: true,
        },
        Op::Ret { value: vec![0] },
      ],
    }],
    vec![],
  );
  assert!(p_assert_eq.check().unwrap_err().contains("mutable pointer"));

  // Sanity: AssertEq on immutable Ptr (or Field) is still allowed!
  let p_imm_ok = make_program(
    vec![Function {
      name: "ok_imm_ptr".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 3,
      is_mutable: false,
      no_memoize: false,
      code: vec![
        Op::Store { r#type: Type::Field, value: vec![0], dest: 1 },
        Op::Store { r#type: Type::Field, value: vec![0], dest: 2 },
        Op::AssertEq {
          left: vec![1],
          right: vec![2],
          message: None,
          runtime_check: true,
        },
        Op::Ret { value: vec![0] },
      ],
    }],
    vec![Entry {
      name: "ok_imm_ptr".into(),
      function: 0,
      inputs: vec![IoType::Field],
      output: Some(IoType::Field),
    }],
  );
  assert_eq!(
    p_imm_ok.check().unwrap().execute("ok_imm_ptr", vec![9]).unwrap().output,
    vec![9]
  );
  let _ = imm_ptr(Type::Field);
}

#[test]
fn mutable_program_roundtrips_through_binary_artifact_and_json() {
  let orig = recursive_sum_program();
  // JSON roundtrip (including `is_mutable` and `Type::MutPtr`).
  let json = serde_json::to_string(&orig).unwrap();
  let from_json: Program = serde_json::from_str(&json).unwrap();
  assert_eq!(from_json, orig);

  // Legacy JSON without `is_mutable` defaults cleanly to `false`.
  let legacy_fn_json = r#"{
    "name": "id",
    "params": [{"kind": "field"}],
    "result": {"kind": "field"},
    "registers": 1,
    "code": [{"op": "ret", "value": [0]}]
  }"#;
  let legacy_fn: Function = serde_json::from_str(legacy_fn_json).unwrap();
  assert!(!legacy_fn.is_mutable);

  // Binary `.ixa` Package roundtrip preserves `is_mutable`, `MutPtr`, and RAM ops.
  let pkg = Package { program: orig.clone(), trace: None };
  let encoded = pkg.encode();
  let decoded = Package::decode(&encoded).unwrap();
  assert_eq!(decoded.program.version, 3);
  assert_eq!(decoded.program.functions, orig.functions);
  let checked = decoded.program.check().unwrap();
  assert_eq!(checked.execute("sum_to_n", vec![4]).unwrap().output, vec![10]);
}

// ---------------------------------------------------------------------------
// Test 7: Adversarial STARK witness-tampering negative controls (real multi-stark!)

#[cfg(feature = "stark")]
#[test]
fn adversarial_stale_read_is_rejected_by_multi_stark() {
  // mut fn stale_target() -> Field:
  //   r0 = 10
  //   r1 = alloc(Field, [r0])        // t=1 -> 2, addr=0, val=10
  //   r2 = 99
  //   write(Field, r1, [r2])         // t=2 -> 3, addr=0, old=(1,10), new=(2,99)
  //   r3 = read(Field, r1)           // t=3 -> 4, addr=0, honest=(2,99)
  //   ret r3                         // honest output = 99
  let prog = make_program(
    vec![Function {
      name: "stale_target".into(),
      params: vec![],
      result: Type::Field,
      registers: 4,
      is_mutable: true,
      no_memoize: false,
      code: vec![
        Op::Literal { dest: 0, value: 10 },
        Op::Alloc { r#type: Type::Field, values: vec![0], dest: 1 },
        Op::Literal { dest: 2, value: 99 },
        Op::Write { r#type: Type::Field, pointer: 1, values: vec![2] },
        Op::Read { r#type: Type::Field, pointer: 1, dest: vec![3] },
        Op::Ret { value: vec![3] },
      ],
    }],
    vec![Entry {
      name: "stale_target".into(),
      function: 0,
      inputs: vec![],
      output: Some(IoType::Field),
    }],
  )
  .check()
  .unwrap();

  let backend =
    MutableStarkBackend::new_below_floor(&prog, fast_stark_params()).unwrap();
  let rec = prog.execute("stale_target", vec![]).unwrap();
  assert_eq!(rec.output, vec![99]);
  assert_eq!(rec.final_clock, 4);

  // Honest baseline passes.
  let honest_proof = backend.prove("stale_target", &[], &rec).unwrap();
  backend
    .verify("stale_target", &[], &[99], rec.final_clock, &honest_proof)
    .unwrap();

  let layout = backend.function_layout(0).unwrap();
  let read_site = &layout.read_sites[0];
  let range16_ci = backend.range16_circuit_index().unwrap();
  let ram_final_ci = backend.ram_final_circuit_index(1).unwrap();

  // Attack 1A: Tamper the Read row to return stale value `10` with older `t_prev = 1`
  // (updating limbs to `3 - 1 - 1 = 1`, updating `<RANGE16>` counts AND `<RAM_FINAL:1>`
  // so every local polynomial & range constraint STILL passes — LogUp MUST reject!).
  let mut tampered = backend.build_traces(&rec).unwrap();
  {
    let fn_trace = &mut tampered[layout.circuit_index];
    fn_trace.values[read_site.value_cols[0]] = Val::from_u64(10);
    fn_trace.values[read_site.t_prev_col] = Val::from_u64(1);
    fn_trace.values[read_site.limb_cols[0]] = Val::from_u64(1);
    fn_trace.values[read_site.limb_cols[1]] = Val::ZERO;
    fn_trace.values[read_site.limb_cols[2]] = Val::ZERO;
    fn_trace.values[layout.out_cols[0]] = Val::from_u64(10);
  }
  // Adjust `<RANGE16>` counts: old delta was `3 - 2 - 1 = 0`, new delta is `3 - 1 - 1 = 1`.
  tampered[range16_ci].values[0] -= Val::ONE;
  tampered[range16_ci].values[1] += Val::ONE;
  // Adjust `<RAM_FINAL:1>` final payload to `10` at ts=3 so the Read's push matches RAM_FINAL.
  tampered[ram_final_ci].values[3] = Val::from_u64(10);

  let forged = backend
    .prove_traces("stale_target", &[], &[10], rec.final_clock, tampered)
    .unwrap();
  assert!(
    backend
      .verify("stale_target", &[], &[10], rec.final_clock, &forged)
      .is_err(),
    "multi-stark MUST reject stale Read returning older (t_prev=1, val=10)"
  );

  // Attack 1B: Tamper `t_prev` to `cur_ts = 3` (non-strict timestamp attempt).
  let mut bad_ts = backend.build_traces(&rec).unwrap();
  bad_ts[layout.circuit_index].values[read_site.t_prev_col] = Val::from_u64(3);
  let forged_ts = backend
    .prove_traces("stale_target", &[], &[99], rec.final_clock, bad_ts)
    .unwrap();
  assert!(
    backend
      .verify("stale_target", &[], &[99], rec.final_clock, &forged_ts)
      .is_err(),
    "multi-stark MUST reject Read with t_prev >= cur_ts"
  );
}

#[cfg(feature = "stark")]
#[test]
fn adversarial_uncalled_ghost_write_row_is_rejected_by_multi_stark() {
  // fn 0 (mut): set_val(p: MutPtr<Field>, v: Field) -> Field
  //   write(Field, p, [v])
  //   ret v
  // fn 1 (mut, entry): main() -> Field
  //   p = alloc(5)                   // t=1 -> 2, addr=0, val=5
  //   res = set_val(p, 6)            // t_in=2 -> t0=3 -> write@3(prev=1,old=5,new=6) -> t_out=4
  //   ret res (== 6)
  let prog = make_program(
    vec![
      Function {
        name: "set_val".into(),
        params: vec![mut_ptr(Type::Field), Type::Field],
        result: Type::Field,
        registers: 2,
        is_mutable: true,
        no_memoize: false,
        code: vec![
          Op::Write { r#type: Type::Field, pointer: 0, values: vec![1] },
          Op::Ret { value: vec![1] },
        ],
      },
      Function {
        name: "main".into(),
        params: vec![],
        result: Type::Field,
        registers: 4,
        is_mutable: true,
        no_memoize: false,
        code: vec![
          Op::Literal { dest: 0, value: 5 },
          Op::Alloc { r#type: Type::Field, values: vec![0], dest: 1 },
          Op::Literal { dest: 2, value: 6 },
          Op::Call { function: 0, args: vec![1, 2], dest: vec![3] },
          Op::Ret { value: vec![3] },
        ],
      },
    ],
    vec![Entry {
      name: "main".into(),
      function: 1,
      inputs: vec![],
      output: Some(IoType::Field),
    }],
  )
  .check()
  .unwrap();

  let backend =
    MutableStarkBackend::new_below_floor(&prog, fast_stark_params()).unwrap();
  let rec = prog.execute("main", vec![]).unwrap();
  assert_eq!(rec.output, vec![6]);
  assert_eq!(rec.final_clock, 4);

  let honest = backend.prove("main", &[], &rec).unwrap();
  backend.verify("main", &[], &rec.output, rec.final_clock, &honest).unwrap();

  // Inject an uncalled stealth ghost write row (`active = 1`) into `set_val` (fn 0)
  // that overwrites addr=0 from (ts=3, val=6) to (ts=6, val=106) at t_in=5, t0=6, t_out=7!
  // We ALSO update `<RAM_FINAL:1>` to `(1, 0, 6, 106)` and `<RANGE16>` counts for
  // delta = `6 - 3 - 1 = 2` so EVERY algebraic constraint, ALLOC, RAM, and RANGE16
  // lookup is 100% balanced — ONLY the fixed-multiplicity `CALL` pull (`active = 1`,
  // no free `mult_col`) prevents this ghost write!
  let mut tampered = backend.build_traces(&rec).unwrap();
  let set_layout = backend.function_layout(0).unwrap();
  let w = set_layout.main_width;
  let row0 = tampered[set_layout.circuit_index].values[0..w].to_vec();
  let mut ghost = vec![Val::ZERO; w];
  let wsite = &set_layout.write_sites[0];
  ghost[set_layout.active_col] = Val::ONE;
  ghost[set_layout.t_in_col.unwrap()] = Val::from_u64(5);
  ghost[set_layout.t0_col.unwrap()] = Val::from_u64(6);
  ghost[set_layout.t_out_col.unwrap()] = Val::from_u64(7);
  ghost[set_layout.arg_cols[0]] = Val::ZERO; // addr = 0
  ghost[set_layout.arg_cols[1]] = Val::from_u64(106);
  ghost[set_layout.out_cols[0]] = Val::from_u64(106);
  ghost[wsite.old_value_cols[0]] = Val::from_u64(6);
  ghost[wsite.t_prev_col] = Val::from_u64(3);
  ghost[wsite.limb_cols[0]] = Val::from_u64(2); // 6 - 3 - 1 = 2
  ghost[wsite.limb_cols[1]] = Val::ZERO;
  ghost[wsite.limb_cols[2]] = Val::ZERO;
  ghost[wsite.ts_next_col] = Val::from_u64(7);
  let mut two_rows = row0;
  two_rows.extend_from_slice(&ghost);
  tampered[set_layout.circuit_index] = RowMajorMatrix::new(two_rows, w);

  let ram_final_ci = backend.ram_final_circuit_index(1).unwrap();
  tampered[ram_final_ci].values[2] = Val::from_u64(6); // last_ts = 6
  tampered[ram_final_ci].values[3] = Val::from_u64(106); // val = 106
  let range16_ci = backend.range16_circuit_index().unwrap();
  tampered[range16_ci].values[2] += Val::ONE;
  tampered[range16_ci].values[0] += Val::from_u64(2);

  let forged = backend
    .prove_traces("main", &[], &rec.output, rec.final_clock, tampered)
    .unwrap();
  assert!(
    backend.verify("main", &[], &rec.output, rec.final_clock, &forged).is_err(),
    "multi-stark MUST reject stealth uncalled ghost write row in mutable chip"
  );
}

#[cfg(feature = "stark")]
#[test]
fn adversarial_duplicate_alloc_address_is_rejected_by_multi_stark() {
  let checked = aliasing_program().check().unwrap();
  let backend =
    MutableStarkBackend::new_below_floor(&checked, fast_stark_params())
      .unwrap();
  let rec = checked.execute("aliasing", vec![]).unwrap();

  let alloc_ci = backend.alloc_circuit_index(1).unwrap();

  // Attack 3A: Duplicate address `0` in `<ALLOC:1>`: rows [(1, 0), (1, 0)].
  let mut dup_alloc = backend.build_traces(&rec).unwrap();
  assert_eq!(dup_alloc[alloc_ci].height(), 2);
  dup_alloc[alloc_ci].values[2] = Val::ONE; // row 1 active = 1
  dup_alloc[alloc_ci].values[3] = Val::ZERO; // row 1 addr = 0 (DUPLICATE!)
  let forged = backend
    .prove_traces("aliasing", &[], &rec.output, rec.final_clock, dup_alloc)
    .unwrap();
  assert!(
    backend
      .verify("aliasing", &[], &rec.output, rec.final_clock, &forged)
      .is_err(),
    "multi-stark MUST reject duplicate address in <ALLOC:w>"
  );

  // Attack 3B: Non-contiguous active gap in `<ALLOC:1>`: [(1,0), (0,0), (1,1), (0,0)].
  let mut gapped = backend.build_traces(&rec).unwrap();
  gapped[alloc_ci] = RowMajorMatrix::new(
    vec![
      Val::ONE,
      Val::ZERO,
      Val::ZERO,
      Val::ZERO,
      Val::ONE,
      Val::ONE,
      Val::ZERO,
      Val::ZERO,
    ],
    2,
  );
  let forged_gap = backend
    .prove_traces("aliasing", &[], &rec.output, rec.final_clock, gapped)
    .unwrap();
  assert!(
    backend
      .verify("aliasing", &[], &rec.output, rec.final_clock, &forged_gap)
      .is_err(),
    "multi-stark MUST reject non-contiguous active rows in <ALLOC:w>"
  );
}

#[cfg(feature = "stark")]
#[test]
fn adversarial_omitted_or_tampered_ram_final_cell_is_rejected_by_multi_stark() {
  let checked = aliasing_program().check().unwrap();
  let backend =
    MutableStarkBackend::new_below_floor(&checked, fast_stark_params())
      .unwrap();
  let rec = checked.execute("aliasing", vec![]).unwrap();

  let ram_final_ci = backend.ram_final_circuit_index(1).unwrap();
  let rf_width = 4; // [active, addr, last_ts, word0]

  // Attack 4A: Omit live cell `addr = 1` from `<RAM_FINAL:1>` by zeroing row 1.
  let mut omitted = backend.build_traces(&rec).unwrap();
  assert_eq!(omitted[ram_final_ci].height(), 2);
  for c in 0..rf_width {
    omitted[ram_final_ci].values[rf_width + c] = Val::ZERO;
  }
  let forged_omit = backend
    .prove_traces("aliasing", &[], &rec.output, rec.final_clock, omitted)
    .unwrap();
  assert!(
    backend
      .verify("aliasing", &[], &rec.output, rec.final_clock, &forged_omit)
      .is_err(),
    "multi-stark MUST reject omitting a live cell from <RAM_FINAL:w>"
  );

  // Attack 4B: Tamper the final stored value of live cell `addr = 0` in `<RAM_FINAL:1>`.
  let mut bad_val = backend.build_traces(&rec).unwrap();
  bad_val[ram_final_ci].values[3] = Val::from_u64(999);
  let forged_val = backend
    .prove_traces("aliasing", &[], &rec.output, rec.final_clock, bad_val)
    .unwrap();
  assert!(
    backend
      .verify("aliasing", &[], &rec.output, rec.final_clock, &forged_val)
      .is_err(),
    "multi-stark MUST reject tampered payload in <RAM_FINAL:w>"
  );
}

// ---------------------------------------------------------------------------
// Test 8: Pure `no_memoize: true` functions (append-only push log without clock/RAM)

fn mut_calling_no_memoize_helper_program() -> Program {
  // fn 0 (PURE, no_memoize: true): cube_plus_one(x: Field) -> Field = x*x*x + 1
  // fn 1 (MUT, entry): entry(x: Field) -> Field:
  //   p = alloc(0)                 // t=1 -> 2
  //   a = cube_plus_one(x)         // push call #1 (clock unchanged!)
  //   write(p, a)                  // t=2 -> 3
  //   b = cube_plus_one(x)         // push call #2 (NOT memoized!)
  //   c = cube_plus_one(x)         // push call #3 (NOT memoized!)
  //   v = read(p)                  // t=3 -> 4
  //   ret v + b + c
  make_program(
    vec![
      Function {
        name: "cube_plus_one".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 5,
        is_mutable: false,
        no_memoize: true,
        code: vec![
          Op::Binary { dest: 1, operator: Binary::Mul, left: 0, right: 0 },
          Op::Binary { dest: 2, operator: Binary::Mul, left: 1, right: 0 },
          Op::Literal { dest: 3, value: 1 },
          Op::Binary { dest: 4, operator: Binary::Add, left: 2, right: 3 },
          Op::Ret { value: vec![4] },
        ],
      },
      Function {
        name: "mut_caller".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 9,
        is_mutable: true,
        no_memoize: false,
        code: vec![
          Op::Literal { dest: 1, value: 0 },
          Op::Alloc { r#type: Type::Field, values: vec![1], dest: 2 },
          Op::Call { function: 0, args: vec![0], dest: vec![3] },
          Op::Write { r#type: Type::Field, pointer: 2, values: vec![3] },
          Op::Call { function: 0, args: vec![0], dest: vec![4] },
          Op::Call { function: 0, args: vec![0], dest: vec![5] },
          Op::Read { r#type: Type::Field, pointer: 2, dest: vec![6] },
          Op::Binary { dest: 7, operator: Binary::Add, left: 6, right: 4 },
          Op::Binary { dest: 8, operator: Binary::Add, left: 7, right: 5 },
          Op::Ret { value: vec![8] },
        ],
      },
    ],
    vec![Entry {
      name: "mut_caller".into(),
      function: 1,
      inputs: vec![IoType::Field],
      output: Some(IoType::Field),
    }],
  )
}

#[test]
fn pure_no_memoize_helper_bypasses_query_map_and_leaves_clock_unchanged() {
  let checked = mut_calling_no_memoize_helper_program().check().unwrap();
  assert!(!checked.is_mutable(0));
  assert!(checked.no_memoize(0));
  assert!(checked.uses_push_log(0));
  assert!(checked.is_mutable(1));
  assert!(!checked.no_memoize(1));
  assert!(checked.uses_push_log(1));

  let rec = checked.execute("mut_caller", vec![3]).unwrap();
  // 3^3 + 1 = 28; 3 * 28 = 84
  assert_eq!(rec.output, vec![84]);
  // Zero rows in memoized QueryMap for BOTH functions!
  assert_eq!(rec.queries.len(), 0);
  assert_eq!(rec.queries.callable_rows(0), Some(0));
  assert_eq!(rec.queries.callable_rows(1), Some(0));
  // Helper recorded 3 distinct append-only push records with t_in=0, t_out=0!
  let helper_tbl = rec.mutable_queries.table(0).unwrap();
  assert_eq!(helper_tbl.len(), 3);
  for call in helper_tbl.iter() {
    assert_eq!(call.t_in, 0);
    assert_eq!(call.t_out, 0);
    assert_eq!(call.args, &[3]);
    assert_eq!(call.output, &[28]);
    assert_eq!(call.ram_event_start, 0);
    assert_eq!(call.ram_event_end, 0);
    assert!(call.direct_ram_events.is_empty());
  }
  // Clock is completely untouched by pure `no_memoize` calls:
  // 1 (entry) + 1 (alloc) + 1 (write) + 1 (read) = 4.
  assert_eq!(rec.final_clock, 4);
}

#[cfg(feature = "stark")]
#[test]
fn stark_pure_no_memoize_helper_proves_verifies_and_rejects_tamper() {
  let checked = mut_calling_no_memoize_helper_program().check().unwrap();
  let backend =
    MutableStarkBackend::new_below_floor(&checked, fast_stark_params())
      .unwrap();
  let helper_layout = backend.function_layout(0).unwrap();
  assert!(!helper_layout.is_mutable);
  assert!(helper_layout.no_memoize);
  assert_eq!(helper_layout.mult_col, None);
  assert_eq!(helper_layout.t_in_col, None);
  assert_eq!(helper_layout.t_out_col, None);

  let rec = checked.execute("mut_caller", vec![3]).unwrap();
  let honest = backend.prove("mut_caller", &[3], &rec).unwrap();
  backend
    .verify("mut_caller", &[3], &rec.output, rec.final_clock, &honest)
    .unwrap();

  // Negative control A: tamper the output of row 1 of the `no_memoize` helper chip.
  let mut bad_out = backend.build_traces(&rec).unwrap();
  let w = helper_layout.main_width;
  // 3 calls -> padded to height 4. Row 1 is at offset `w`.
  assert_eq!(bad_out[helper_layout.circuit_index].height(), 4);
  bad_out[helper_layout.circuit_index].values[w + helper_layout.out_cols[0]] =
    Val::from_u64(29);
  let forged_out = backend
    .prove_traces("mut_caller", &[3], &rec.output, rec.final_clock, bad_out)
    .unwrap();
  assert!(
    backend
      .verify("mut_caller", &[3], &rec.output, rec.final_clock, &forged_out)
      .is_err(),
    "multi-stark MUST reject tampered output row in pure no_memoize chip"
  );

  // Negative control B: activate padding row 3 (`active = 1`) as an uncalled ghost
  // copy of row 0 in the `no_memoize` chip -> fixed receive multiplicity `active`
  // leaves an unmatched CALL pull of -1, so multi-stark MUST reject!
  let mut ghost = backend.build_traces(&rec).unwrap();
  let row0 = ghost[helper_layout.circuit_index].values[0..w].to_vec();
  ghost[helper_layout.circuit_index].values[3 * w..4 * w]
    .copy_from_slice(&row0);
  let forged_ghost = backend
    .prove_traces("mut_caller", &[3], &rec.output, rec.final_clock, ghost)
    .unwrap();
  assert!(
    backend
      .verify("mut_caller", &[3], &rec.output, rec.final_clock, &forged_ghost)
      .is_err(),
    "multi-stark MUST reject uncalled ghost row in pure no_memoize chip"
  );
}

#[cfg(feature = "stark")]
#[test]
fn stark_pure_no_memoize_entry_and_pure_memoized_caller_prove_and_verify() {
  // fn 0 (PURE, no_memoize: true): double_add(x: Field) -> Field = 2*x + 5
  // fn 1 (PURE, no_memoize: true, entry): entry_no_memo(x: Field) -> Field
  //   calls fn 0 twice on x and returns sum (also tests push-pure -> push-pure!)
  // fn 2 (PURE, memoized, entry): entry_memo_caller(x: Field) -> Field
  //   calls fn 0 twice on x (tests memoized pure -> no_memoize pure!)
  let prog = make_program(
    vec![
      Function {
        name: "double_add".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 4,
        is_mutable: false,
        no_memoize: true,
        code: vec![
          Op::Binary { dest: 1, operator: Binary::Add, left: 0, right: 0 },
          Op::Literal { dest: 2, value: 5 },
          Op::Binary { dest: 3, operator: Binary::Add, left: 1, right: 2 },
          Op::Ret { value: vec![3] },
        ],
      },
      Function {
        name: "entry_no_memo".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 4,
        is_mutable: false,
        no_memoize: true,
        code: vec![
          Op::Call { function: 0, args: vec![0], dest: vec![1] },
          Op::Call { function: 0, args: vec![0], dest: vec![2] },
          Op::Binary { dest: 3, operator: Binary::Add, left: 1, right: 2 },
          Op::Ret { value: vec![3] },
        ],
      },
      Function {
        name: "entry_memo_caller".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 4,
        is_mutable: false,
        no_memoize: false,
        code: vec![
          Op::Call { function: 0, args: vec![0], dest: vec![1] },
          Op::Call { function: 0, args: vec![0], dest: vec![2] },
          Op::Binary { dest: 3, operator: Binary::Add, left: 1, right: 2 },
          Op::Ret { value: vec![3] },
        ],
      },
    ],
    vec![
      Entry {
        name: "entry_no_memo".into(),
        function: 1,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      },
      Entry {
        name: "entry_memo_caller".into(),
        function: 2,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      },
    ],
  )
  .check()
  .unwrap();

  assert!(!prog.has_mutable_functions());
  assert!(prog.has_push_log_functions());

  let backend =
    MutableStarkBackend::new_below_floor(&prog, fast_stark_params()).unwrap();
  // Pure-only program emits NO <RANGE16> / <ALLOC> / <RAM_FINAL> overhead!
  assert_eq!(backend.range16_circuit_index(), None);

  // 1. Pure `no_memoize: true` entry point.
  let rec1 = prog.execute("entry_no_memo", vec![7]).unwrap();
  // 2 * (2*7 + 5) = 38
  assert_eq!(rec1.output, vec![38]);
  assert_eq!(rec1.final_clock, 0);
  assert_eq!(rec1.queries.len(), 0);
  assert_eq!(rec1.mutable_queries.table(0).unwrap().len(), 2);
  assert_eq!(rec1.mutable_queries.table(1).unwrap().len(), 1);
  let proof1 = backend.prove("entry_no_memo", &[7], &rec1).unwrap();
  backend.verify("entry_no_memo", &[7], &[38], 0, &proof1).unwrap();
  assert!(backend.verify("entry_no_memo", &[7], &[39], 0, &proof1).is_err());

  // 2. Pure memoized entry calling pure `no_memoize: true` helper twice.
  let rec2 = prog.execute("entry_memo_caller", vec![7]).unwrap();
  assert_eq!(rec2.output, vec![38]);
  assert_eq!(rec2.final_clock, 0);
  assert_eq!(rec2.queries.callable_rows(2), Some(1));
  assert_eq!(rec2.queries.callable_rows(0), Some(0));
  assert_eq!(rec2.mutable_queries.table(0).unwrap().len(), 2);
  let proof2 = backend.prove("entry_memo_caller", &[7], &rec2).unwrap();
  backend.verify("entry_memo_caller", &[7], &[38], 0, &proof2).unwrap();
  assert!(
    backend.verify("entry_memo_caller", &[7], &[37], 0, &proof2).is_err()
  );
}

#[test]
fn pure_no_memoize_function_still_enforces_pure_effect_checking() {
  // Pure `no_memoize: true` with Alloc -> rejected.
  let p_alloc = make_program(
    vec![Function {
      name: "bad_nm_alloc".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 2,
      is_mutable: false,
      no_memoize: true,
      code: vec![
        Op::Alloc { r#type: Type::Field, values: vec![0], dest: 1 },
        Op::Ret { value: vec![0] },
      ],
    }],
    vec![],
  );
  assert!(p_alloc.check().unwrap_err().contains("mutable"));

  // Pure `no_memoize: true` with Read -> rejected.
  let p_read = make_program(
    vec![Function {
      name: "bad_nm_read".into(),
      params: vec![mut_ptr(Type::Field)],
      result: Type::Field,
      registers: 2,
      is_mutable: false,
      no_memoize: true,
      code: vec![
        Op::Read { r#type: Type::Field, pointer: 0, dest: vec![1] },
        Op::Ret { value: vec![1] },
      ],
    }],
    vec![],
  );
  assert!(p_read.check().unwrap_err().contains("mutable"));

  // Pure `no_memoize: true` with Write -> rejected.
  let p_write = make_program(
    vec![Function {
      name: "bad_nm_write".into(),
      params: vec![mut_ptr(Type::Field), Type::Field],
      result: Type::Field,
      registers: 2,
      is_mutable: false,
      no_memoize: true,
      code: vec![
        Op::Write { r#type: Type::Field, pointer: 0, values: vec![1] },
        Op::Ret { value: vec![1] },
      ],
    }],
    vec![],
  );
  assert!(p_write.check().unwrap_err().contains("mutable"));

  // Pure `no_memoize: true` calling a mutable function -> rejected.
  let p_call = make_program(
    vec![
      Function {
        name: "mut_callee".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 2,
        is_mutable: true,
        no_memoize: false,
        code: vec![
          Op::Alloc { r#type: Type::Field, values: vec![0], dest: 1 },
          Op::Ret { value: vec![0] },
        ],
      },
      Function {
        name: "pure_nm_caller".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 2,
        is_mutable: false,
        no_memoize: true,
        code: vec![
          Op::Call { function: 0, args: vec![0], dest: vec![1] },
          Op::Ret { value: vec![1] },
        ],
      },
    ],
    vec![],
  );
  assert!(p_call.check().unwrap_err().contains("mutable"));
}

#[test]
fn no_memoize_roundtrips_through_v3_binary_artifact_and_json_and_preserves_v2()
{
  // 1. Pure memoized program stays version 2 and omits both flags in JSON.
  let pure_v2 = make_program(
    vec![Function {
      name: "id".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 1,
      is_mutable: false,
      no_memoize: false,
      code: vec![Op::Ret { value: vec![0] }],
    }],
    vec![],
  );
  let pure_json = serde_json::to_string(&pure_v2).unwrap();
  assert!(!pure_json.contains("is_mutable"));
  assert!(!pure_json.contains("no_memoize"));
  let pure_pkg = Package { program: pure_v2.clone(), trace: None };
  let decoded_pure = Package::decode(&pure_pkg.encode()).unwrap();
  assert_eq!(decoded_pure.program.version, 2);
  assert_eq!(decoded_pure.program, pure_v2);

  // 2. Program exercising all 4 flag combinations (0, 1, 2, 3) encodes as v3 and round-trips!
  let all_flags = make_program(
    vec![
      Function {
        name: "f00".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 1,
        is_mutable: false,
        no_memoize: false,
        code: vec![Op::Ret { value: vec![0] }],
      },
      Function {
        name: "f10".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 1,
        is_mutable: true,
        no_memoize: false,
        code: vec![Op::Ret { value: vec![0] }],
      },
      Function {
        name: "f01".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 1,
        is_mutable: false,
        no_memoize: true,
        code: vec![Op::Ret { value: vec![0] }],
      },
      Function {
        name: "f11".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 1,
        is_mutable: true,
        no_memoize: true,
        code: vec![Op::Ret { value: vec![0] }],
      },
    ],
    vec![],
  );
  let json = serde_json::to_string(&all_flags).unwrap();
  let from_json: Program = serde_json::from_str(&json).unwrap();
  assert_eq!(from_json, all_flags);

  let encoded = Package { program: all_flags.clone(), trace: None }.encode();
  let decoded = Package::decode(&encoded).unwrap();
  assert_eq!(decoded.program.version, 3);
  assert_eq!(decoded.program.functions, all_flags.functions);

  // 3. Invalid flags byte (>= 4) in v3 binary artifact MUST be rejected!
  let single_nm = make_program(
    vec![Function {
      name: "nm".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 1,
      is_mutable: false,
      no_memoize: true,
      code: vec![Op::Ret { value: vec![0] }],
    }],
    vec![],
  );
  let mut bad_bytes = Package { program: single_nm, trace: None }.encode();
  // Locate the flags byte (0x02) right after `code = [Ret([0])]` (`[1, 12, 1, 0]`)
  // and mutate it to invalid flags byte `4`.
  let pat = [1u8, 12, 1, 0, 2];
  let pos = bad_bytes
    .windows(pat.len())
    .position(|w| w == pat)
    .expect("v3 flags byte after Ret([0])");
  bad_bytes[pos + 4] = 4;
  let err = Package::decode(&bad_bytes).unwrap_err();
  assert!(err.contains("function flags tag 4"), "{err}");
}

#[test]
fn lean_exported_mutable_and_no_memoize_decodes_and_executes() {
  let ixa_bytes = include_bytes!("fixtures/lean_mutable_cross.ixa");
  let json_str = include_str!("fixtures/lean_mutable_cross.json");

  let pkg = Package::decode(ixa_bytes).expect("decode Lean-exported v3 .ixa");
  let from_json: Program =
    serde_json::from_str(json_str).expect("decode Lean-exported JSON");
  assert_eq!(pkg.program, from_json);
  assert_eq!(pkg.program.version, 3);
  assert!(!pkg.program.functions[0].is_mutable);
  assert!(pkg.program.functions[0].no_memoize);
  assert!(pkg.program.functions[1].is_mutable);
  assert!(!pkg.program.functions[1].no_memoize);

  let checked = pkg.program.check().expect("check Lean-exported program");
  let rec = checked.execute("cross_demo", vec![3, 7]).unwrap();
  // swap + bump_val(+10): (7 + 10, 3 + 10) = (17, 13)
  assert_eq!(rec.output, vec![17, 13]);
  // ZERO hashmap queries (both functions use append-only push log)!
  assert_eq!(rec.queries.len(), 0);
  assert_eq!(rec.mutable_queries.table(0).unwrap().len(), 2);
  assert_eq!(rec.mutable_queries.table(1).unwrap().len(), 1);
  // 1 entry bump + 2 alloc + 4 read + 2 write = 9 clock ticks
  assert_eq!(rec.final_clock, 9);
}

#[cfg(feature = "stark")]
#[test]
fn stark_lean_exported_mutable_and_no_memoize_proves_and_verifies() {
  let ixa_bytes = include_bytes!("fixtures/lean_mutable_cross.ixa");
  let pkg = Package::decode(ixa_bytes).expect("decode Lean-exported v3 .ixa");
  let checked = pkg.program.check().expect("check Lean-exported program");
  let rec = checked.execute("cross_demo", vec![11, 29]).unwrap();
  assert_eq!(rec.output, vec![39, 21]);
  assert_eq!(rec.queries.len(), 0);

  let backend =
    MutableStarkBackend::new_below_floor(&checked, fast_stark_params())
      .unwrap();
  let proof = backend.prove("cross_demo", &[11, 29], &rec).unwrap();
  backend
    .verify("cross_demo", &[11, 29], &[39, 21], rec.final_clock, &proof)
    .unwrap();
  // Wrong output rejected!
  assert!(
    backend
      .verify("cross_demo", &[11, 29], &[39, 22], rec.final_clock, &proof)
      .is_err()
  );
}

// ---------------------------------------------------------------------------
// Test 10: IxCC.Fir -> Aiur.Mutable Perceus/FBIP compiler cross-language STARK

fn ixcc_mutable_prim_hints() -> HintChannels<u64> {
  let mut channels = HintChannels::new();
  let pair = Type::Tuple { items: vec![Type::Field, Type::Field] };
  let quad = Type::Tuple {
    items: vec![Type::Field, Type::Field, Type::Field, Type::Field],
  };
  channels
    .insert_fixed::<1, 4>("prim.range31", Type::Field, quad, |[x]| {
      Ok([
        x & 0xffu64,
        (x >> 8) & 0xffu64,
        (x >> 16) & 0xffu64,
        (x >> 24) & 0x7fu64,
      ])
    })
    .unwrap();
  channels
    .insert_fixed::<2, 2>("prim.sub", pair.clone(), pair.clone(), |[a, b]| {
      if a < b { Ok([1, b - a - 1]) } else { Ok([0, a - b]) }
    })
    .unwrap();
  channels
    .insert_fixed::<2, 2>("prim.blt", pair.clone(), pair.clone(), |[a, b]| {
      if a < b { Ok([1, b - a - 1]) } else { Ok([0, a - b]) }
    })
    .unwrap();
  channels
    .insert_fixed::<2, 2>("prim.ble", pair.clone(), pair.clone(), |[a, b]| {
      if a <= b { Ok([1, b - a]) } else { Ok([0, a - b - 1]) }
    })
    .unwrap();
  channels
    .insert_fixed::<2, 2>("prim.divmod", pair.clone(), pair, |[a, b]| {
      if b == 0 { Ok([0, a]) } else { Ok([a / b, a % b]) }
    })
    .unwrap();
  channels
}

#[test]
fn ixcc_mutable_fbip_list_executes_with_zero_hashmaps_and_reduced_allocs() {
  let ixa_bytes = include_bytes!("fixtures/ixcc_fbip_list.ixa");
  let json_str = include_str!("fixtures/ixcc_fbip_list.json");

  let pkg = Package::decode(ixa_bytes)
    .expect("decode Lean-exported IxCC Perceus/FBIP v3 .ixa");
  let from_json: Program = serde_json::from_str(json_str)
    .expect("decode Lean-exported IxCC Perceus/FBIP JSON");
  assert_eq!(pkg.program, from_json);
  assert_eq!(pkg.program.version, 3);
  assert!(
    pkg.program.functions.iter().all(|f| f.is_mutable || f.no_memoize),
    "every compiled IxCC.Fir -> Aiur.Mutable function must use the push log"
  );

  let checked = pkg.program.check().expect("check IxCC Perceus/FBIP program");
  let hints = checked
    .prepare_hint_channels(&[], &ixcc_mutable_prim_hints())
    .expect("bind PrimSpec hint channels");
  let num_fns = checked.program().functions.len();

  for (entry, n, expected_out, expected_cells) in [
    ("main0", 5u64, 20u64, 6usize),
    ("main0", 8u64, 44u64, 9usize),
    ("main1", 5u64, 35u64, 6usize),
    ("main1", 8u64, 80u64, 9usize),
  ] {
    let rec = hints.execute(entry, vec![n]).unwrap();
    assert_eq!(rec.output, vec![expected_out], "{entry}({n}) output");
    // ZERO immutable ROM allocations (100% MutPtr heap).
    assert_eq!(rec.memory.len(), 0, "{entry}({n}) must allocate 0 ROM cells");
    // ZERO memoized function QueryMap entries (every function uses push log).
    for fn_id in 0..num_fns {
      assert_eq!(
        rec.queries.callable_rows(fn_id),
        Some(0),
        "{entry}({n}) function {fn_id} ({}) must have 0 QueryMap rows",
        checked.program().functions[fn_id].name
      );
    }
    // Perceus FBIP + intrusive free-list recycling: only `n + 1` physical RAM
    // cells total (1 root free-list cell + `n` recycled `Cell` nodes).
    assert_eq!(
      rec.ram.total_cells(),
      expected_cells,
      "{entry}({n}) physical RAM cells (FBIP + free-list reuse)"
    );
  }
}

#[cfg(feature = "stark")]
#[test]
fn stark_ixcc_mutable_fbip_list_proves_and_verifies() {
  let ixa_bytes = include_bytes!("fixtures/ixcc_fbip_list.ixa");
  let pkg = Package::decode(ixa_bytes)
    .expect("decode Lean-exported IxCC Perceus/FBIP v3 .ixa");
  let checked = pkg.program.check().expect("check IxCC Perceus/FBIP program");
  let hints = checked
    .prepare_hint_channels(&[], &ixcc_mutable_prim_hints())
    .expect("bind PrimSpec hint channels");
  let backend =
    MutableStarkBackend::new_below_floor(&checked, fast_stark_params())
      .expect("build MutableStarkBackend for IxCC Perceus/FBIP program");

  for (entry, n, expected_out, expected_cells) in
    [("main0", 5u64, 20u64, 6usize), ("main1", 5u64, 35u64, 6usize)]
  {
    let rec = hints.execute(entry, vec![n]).unwrap();
    assert_eq!(rec.output, vec![expected_out]);
    assert_eq!(rec.ram.total_cells(), expected_cells);

    let proof = backend.prove(entry, &[n], &rec).unwrap();
    backend
      .verify(entry, &[n], &[expected_out], rec.final_clock, &proof)
      .expect("honest Goldilocks STARK proof of IxCC Perceus/FBIP program must verify");
    assert!(
      backend
        .verify(entry, &[n], &[expected_out + 1], rec.final_clock, &proof)
        .is_err(),
      "tampered output must be rejected by multi-stark"
    );
  }
}

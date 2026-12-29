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

fn mut_slice(target: Type) -> Type {
  Type::MutSlice { target: Box::new(target) }
}

fn imm_ptr(target: Type) -> Type {
  Type::Ptr { target: Box::new(target) }
}

fn make_program(functions: Vec<Function>, entries: Vec<Entry>) -> Program {
  Program {
    version: VERSION,
    modulus: GOLDILOCKS,
    no_memoize: false,
    functions,
    enums: vec![],
    tables: vec![],
    maps: vec![],
    entries,
  }
}

fn make_no_memoize_program(
  functions: Vec<Function>,
  entries: Vec<Entry>,
) -> Program {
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

  // Height-1 `<MEM_TRACE:1>` edge case (single Alloc, 0 Reads/Writes) proves & verifies!
  let single_alloc = make_program(
    vec![Function {
      name: "only_alloc".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 2,
      is_mutable: true,
      code: vec![
        Op::Alloc { r#type: Type::Field, values: vec![0], dest: 1 },
        Op::Ret { value: vec![0] },
      ],
    }],
    vec![Entry {
      name: "only_alloc".into(),
      function: 0,
      inputs: vec![IoType::Field],
      output: Some(IoType::Field),
    }],
  )
  .check()
  .unwrap();
  let single_backend =
    MutableStarkBackend::new_below_floor(&single_alloc, fast_stark_params())
      .unwrap();
  let single_rec = single_alloc.execute("only_alloc", vec![77]).unwrap();
  let single_traces = single_backend.build_traces(&single_rec).unwrap();
  assert_eq!(
    single_traces[single_backend.mem_trace_circuit_index(1).unwrap()].height(),
    1
  );
  let single_proof =
    single_backend.prove("only_alloc", &[77], &single_rec).unwrap();
  single_backend
    .verify("only_alloc", &[77], &[77], single_rec.final_clock, &single_proof)
    .unwrap();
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
  let mt_ci = backend.mem_trace_circuit_index(3).unwrap();
  assert_eq!(backend.system().circuits[mt_ci].main_width, 3 + 7);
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
  assert!(backend.mem_trace_circuit_index(2).is_some());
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
    no_memoize: false,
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
  let mt_ci = backend.mem_trace_circuit_index(1).unwrap();
  let mt_w = 8; // [active, addr, ts, is_read, is_write, d0, d1, val_0]

  // Honest `<MEM_TRACE:1>` has 3 active rows (height 4):
  //   row 0: [1, 0, 1, 0, 0, 0, 0, 10]  (Alloc)
  //   row 1: [1, 0, 2, 0, 1, 0, 0, 99]  (Write, d0 = 2-1-1 = 0)
  //   row 2: [1, 0, 3, 1, 0, 0, 0, 99]  (Read,  d0 = 3-2-1 = 0)
  //   row 3: [0, 0, 0, 0, 0, 0, 0,  0]  (padding)

  // Attack 1A: Forged stale read value (`is_read' = 1`, `val' != val`):
  // Tamper function Read output & `<MEM_TRACE:1>` row 2 `val_0` from 99 -> 10 so
  // the `RAM` bus balances 100% — ONLY `<MEM_TRACE:1>` read-consistency rejects!
  let mut stale_val = backend.build_traces(&rec).unwrap();
  assert_eq!(stale_val[mt_ci].height(), 4);
  stale_val[layout.circuit_index].values[read_site.value_cols[0]] =
    Val::from_u64(10);
  stale_val[layout.circuit_index].values[layout.out_cols[0]] =
    Val::from_u64(10);
  stale_val[mt_ci].values[2 * mt_w + 7] = Val::from_u64(10);

  let forged_stale = backend
    .prove_traces("stale_target", &[], &[10], rec.final_clock, stale_val)
    .unwrap();
  assert!(
    backend
      .verify("stale_target", &[], &[10], rec.final_clock, &forged_stale)
      .is_err(),
    "multi-stark MUST reject stale Read returning older val=10 in <MEM_TRACE:1>"
  );

  // Attack 1B: Backward timestamp on same address (`ts' < ts`) by reordering
  // `<MEM_TRACE:1>` to `[Alloc@1(10), Read@3(10), Write@2(99)]` so Read matches
  // Alloc's value `10` AND the `RAM` bus balances — ONLY strict timestamp
  // ordering in `<MEM_TRACE:1>` rejects!
  let mut reordered = backend.build_traces(&rec).unwrap();
  reordered[layout.circuit_index].values[read_site.value_cols[0]] =
    Val::from_u64(10);
  reordered[layout.circuit_index].values[layout.out_cols[0]] =
    Val::from_u64(10);
  // Row 1: Read@3(10), d0 = 3-1-1 = 1, d1 = 0
  let r1 = mt_w;
  reordered[mt_ci].values[r1..r1 + mt_w].copy_from_slice(&[
    Val::ONE,
    Val::ZERO,
    Val::from_u64(3),
    Val::ONE,
    Val::ZERO,
    Val::ONE,
    Val::ZERO,
    Val::from_u64(10),
  ]);
  // Row 2: Write@2(99), ts' = 2 < ts = 3 (backward timestamp!)
  let r2 = 2 * mt_w;
  reordered[mt_ci].values[r2..r2 + mt_w].copy_from_slice(&[
    Val::ONE,
    Val::ZERO,
    Val::from_u64(2),
    Val::ZERO,
    Val::ONE,
    Val::ZERO,
    Val::ZERO,
    Val::from_u64(99),
  ]);
  reordered[range16_ci].values[0] -= Val::ONE;
  reordered[range16_ci].values[1] += Val::ONE;

  let forged_back = backend
    .prove_traces("stale_target", &[], &[10], rec.final_clock, reordered)
    .unwrap();
  assert!(
    backend
      .verify("stale_target", &[], &[10], rec.final_clock, &forged_back)
      .is_err(),
    "multi-stark MUST reject backward timestamp reordering in <MEM_TRACE:1>"
  );

  // Attack 1C: Equal timestamp (`ts' == ts`) with wrapped field-element `d0 = -1`
  // (satisfies `next_ts - ts - 1 - d0 - 65536*d1 = 0` algebraically, rejected by
  // `<RANGE16>`) AND tampered `d0` on honest row (rejected by transition constraint).
  let mut eq_ts = backend.build_traces(&rec).unwrap();
  eq_ts[mt_ci].values[2 * mt_w + 2] = Val::from_u64(2); // ts' == ts = 2
  eq_ts[mt_ci].values[2 * mt_w + 5] = Val::ZERO - Val::ONE; // d0 = -1 mod p
  let forged_eq_ts = backend
    .prove_traces("stale_target", &[], &[99], rec.final_clock, eq_ts)
    .unwrap();
  assert!(
    backend
      .verify("stale_target", &[], &[99], rec.final_clock, &forged_eq_ts)
      .is_err(),
    "multi-stark MUST reject equal timestamp (ts' == ts) in <MEM_TRACE:1>"
  );

  let mut bad_d0 = backend.build_traces(&rec).unwrap();
  bad_d0[mt_ci].values[2 * mt_w + 5] = Val::ONE; // d0 = 1 != 3 - 2 - 1 = 0
  bad_d0[range16_ci].values[0] -= Val::ONE;
  bad_d0[range16_ci].values[1] += Val::ONE;
  let forged_d0 = backend
    .prove_traces("stale_target", &[], &[99], rec.final_clock, bad_d0)
    .unwrap();
  assert!(
    backend
      .verify("stale_target", &[], &[99], rec.final_clock, &forged_d0)
      .is_err(),
    "multi-stark MUST reject tampered d0 limb in <MEM_TRACE:1>"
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
  //   res = set_val(p, 6)            // t_in=2 -> t0=3 -> write@3(new=6) -> t_out=4
  //   ret res (== 6)
  let prog = make_program(
    vec![
      Function {
        name: "set_val".into(),
        params: vec![mut_ptr(Type::Field), Type::Field],
        result: Type::Field,
        registers: 2,
        is_mutable: true,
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
  // We ALSO append the matching Write row into `<MEM_TRACE:1>` (delta = `6 - 3 - 1 = 2`)
  // and update `<RANGE16>` counts so EVERY algebraic constraint, `<MEM_TRACE:1>`, `RAM`,
  // and `RANGE16` lookup is 100% balanced — ONLY the fixed-multiplicity `CALL` pull
  // (`active = 1`, no free `mult_col`) prevents this ghost write!
  let mut tampered = backend.build_traces(&rec).unwrap();
  let set_layout = backend.function_layout(0).unwrap();
  let w = set_layout.main_width;
  let row0 = tampered[set_layout.circuit_index].values[0..w].to_vec();
  let mut ghost = vec![Val::ZERO; w];
  ghost[set_layout.active_col] = Val::ONE;
  ghost[set_layout.t_in_col.unwrap()] = Val::from_u64(5);
  ghost[set_layout.t_out_col.unwrap()] = Val::from_u64(7);
  ghost[set_layout.arg_cols[0]] = Val::ZERO; // addr = 0
  ghost[set_layout.arg_cols[1]] = Val::from_u64(106);
  ghost[set_layout.out_cols[0]] = Val::from_u64(106);
  let mut two_rows = row0;
  two_rows.extend_from_slice(&ghost);
  tampered[set_layout.circuit_index] = RowMajorMatrix::new(two_rows, w);

  let mt_ci = backend.mem_trace_circuit_index(1).unwrap();
  let mt_w = 8;
  assert_eq!(tampered[mt_ci].height(), 2);
  let mut mt_four = tampered[mt_ci].values.clone();
  mt_four.resize(4 * mt_w, Val::ZERO);
  mt_four[2 * mt_w..3 * mt_w].copy_from_slice(&[
    Val::ONE,
    Val::ZERO,
    Val::from_u64(6),
    Val::ZERO,
    Val::ONE,
    Val::from_u64(2), // 6 - 3 - 1 = 2
    Val::ZERO,
    Val::from_u64(106),
  ]);
  tampered[mt_ci] = RowMajorMatrix::new(mt_four, mt_w);
  let range16_ci = backend.range16_circuit_index().unwrap();
  tampered[range16_ci].values[2] += Val::ONE;
  tampered[range16_ci].values[0] += Val::ONE;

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
fn adversarial_mem_trace_structural_and_bus_attacks_are_rejected() {
  let checked = aliasing_program().check().unwrap();
  let backend =
    MutableStarkBackend::new_below_floor(&checked, fast_stark_params())
      .unwrap();
  let rec = checked.execute("aliasing", vec![]).unwrap();
  // aliasing events in `<MEM_TRACE:1>` (5 events -> height 8, width 8):
  //   row 0: [1, 0, 1, 0, 0, 0, 0,  0] (Alloc addr 0 @ 1, val 0)
  //   row 1: [1, 0, 3, 0, 1, 1, 0, 10] (Write addr 0 @ 3, val 10, d0=1)
  //   row 2: [1, 0, 4, 1, 0, 0, 0, 10] (Read  addr 0 @ 4, val 10, d0=0)
  //   row 3: [1, 1, 2, 0, 0, 0, 0,  0] (Alloc addr 1 @ 2, val 0)
  //   row 4: [1, 1, 5, 1, 0, 2, 0,  0] (Read  addr 1 @ 5, val 0,  d0=2)
  //   rows 5..7: padding zeros
  let mt_ci = backend.mem_trace_circuit_index(1).unwrap();
  let range16_ci = backend.range16_circuit_index().unwrap();
  let mt_w = 8;
  let base_traces = backend.build_traces(&rec).unwrap();
  assert_eq!(base_traces[mt_ci].height(), 8);

  // Attack A: Duplicate `Alloc` at same address (`is_alloc' = 1`, `addr' = addr`).
  let mut dup_alloc = base_traces.clone();
  dup_alloc[mt_ci].values[3 * mt_w + 1] = Val::ZERO; // addr 1 -> 0 on Alloc row 3
  let forged = backend
    .prove_traces("aliasing", &[], &rec.output, rec.final_clock, dup_alloc)
    .unwrap();
  assert!(
    backend
      .verify("aliasing", &[], &rec.output, rec.final_clock, &forged)
      .is_err(),
    "multi-stark MUST reject duplicate Alloc at same address in <MEM_TRACE:1>"
  );

  // Attack B1: Unallocated read — row 0 starts at `addr = 1` instead of `0`.
  let mut bad_first_addr = base_traces.clone();
  bad_first_addr[mt_ci].values[1] = Val::ONE;
  let forged = backend
    .prove_traces("aliasing", &[], &rec.output, rec.final_clock, bad_first_addr)
    .unwrap();
  assert!(
    backend
      .verify("aliasing", &[], &rec.output, rec.final_clock, &forged)
      .is_err(),
    "multi-stark MUST reject non-zero addr on row 0 of <MEM_TRACE:1>"
  );

  // Attack B2: Unallocated read — row 0 has `is_read = 1` (`same_addr = 1`).
  let mut first_is_read = base_traces.clone();
  first_is_read[mt_ci].values[3] = Val::ONE;
  first_is_read[range16_ci].values[0] += Val::from_u64(2);
  let forged = backend
    .prove_traces("aliasing", &[], &rec.output, rec.final_clock, first_is_read)
    .unwrap();
  assert!(
    backend
      .verify("aliasing", &[], &rec.output, rec.final_clock, &forged)
      .is_err(),
    "multi-stark MUST reject is_read=1 on row 0 of <MEM_TRACE:1>"
  );

  // Attack B3: Unallocated read — `addr' = addr + 1` with `is_read' = 1` (row 3).
  let mut unalloc_read = base_traces.clone();
  unalloc_read[mt_ci].values[3 * mt_w + 3] = Val::ONE; // row 3: addr=1, is_read=1
  unalloc_read[range16_ci].values[0] += Val::from_u64(2);
  let forged = backend
    .prove_traces("aliasing", &[], &rec.output, rec.final_clock, unalloc_read)
    .unwrap();
  assert!(
    backend
      .verify("aliasing", &[], &rec.output, rec.final_clock, &forged)
      .is_err(),
    "multi-stark MUST reject advancing addr with is_read=1 in <MEM_TRACE:1>"
  );

  // Attack C: Address jump (`addr' = addr + 2` on `Alloc` row 3).
  let mut addr_jump = base_traces.clone();
  addr_jump[mt_ci].values[3 * mt_w + 1] = Val::from_u64(2);
  addr_jump[mt_ci].values[4 * mt_w + 1] = Val::from_u64(2);
  let forged = backend
    .prove_traces("aliasing", &[], &rec.output, rec.final_clock, addr_jump)
    .unwrap();
  assert!(
    backend
      .verify("aliasing", &[], &rec.output, rec.final_clock, &forged)
      .is_err(),
    "multi-stark MUST reject address jump (addr' = addr + 2) in <MEM_TRACE:1>"
  );

  // Attack D1: Non-prefix activation (`active = 0` at row 5, `active = 1` at row 6).
  let mut non_prefix = base_traces.clone();
  non_prefix[mt_ci].values[6 * mt_w..7 * mt_w].copy_from_slice(&[
    Val::ONE,
    Val::from_u64(2),
    Val::from_u64(6),
    Val::ZERO,
    Val::ZERO,
    Val::ZERO,
    Val::ZERO,
    Val::ZERO,
  ]);
  let forged = backend
    .prove_traces("aliasing", &[], &rec.output, rec.final_clock, non_prefix)
    .unwrap();
  assert!(
    backend
      .verify("aliasing", &[], &rec.output, rec.final_clock, &forged)
      .is_err(),
    "multi-stark MUST reject non-prefix activation in <MEM_TRACE:1>"
  );

  // Attack D2: Invalid `(is_read, is_write) = (1, 1)` on active row 1.
  let mut both_rw = base_traces.clone();
  both_rw[mt_ci].values[mt_w + 3] = Val::ONE; // is_read=1 alongside is_write=1
  let forged = backend
    .prove_traces("aliasing", &[], &rec.output, rec.final_clock, both_rw)
    .unwrap();
  assert!(
    backend
      .verify("aliasing", &[], &rec.output, rec.final_clock, &forged)
      .is_err(),
    "multi-stark MUST reject (is_read=1, is_write=1) in <MEM_TRACE:1>"
  );

  // Attack E: Omitted RAM row (zeroing active row 4 in `<MEM_TRACE:1>`, updating
  // `<RANGE16>` counts) — every `<MEM_TRACE:1>` local & transition constraint
  // still holds, so ONLY `RAM` bus LogUp balance rejects!
  let mut omitted = base_traces.clone();
  for c in 0..mt_w {
    omitted[mt_ci].values[4 * mt_w + c] = Val::ZERO;
  }
  omitted[range16_ci].values[2] -= Val::ONE;
  omitted[range16_ci].values[0] -= Val::ONE;
  let forged = backend
    .prove_traces("aliasing", &[], &rec.output, rec.final_clock, omitted)
    .unwrap();
  assert!(
    backend
      .verify("aliasing", &[], &rec.output, rec.final_clock, &forged)
      .is_err(),
    "multi-stark MUST reject omitted RAM row in <MEM_TRACE:1>"
  );

  // Attack F: Ghost uncalled write row appended at row 5 of `<MEM_TRACE:1>`
  // (`addr=1, ts=6, is_write=1, d0=0, d1=0, val=777`) with balanced `<RANGE16>`
  // counts — every `<MEM_TRACE:1>` constraint holds, so ONLY `RAM` bus rejects!
  let mut ghost_mt = base_traces;
  ghost_mt[mt_ci].values[5 * mt_w..6 * mt_w].copy_from_slice(&[
    Val::ONE,
    Val::ONE,
    Val::from_u64(6),
    Val::ZERO,
    Val::ONE,
    Val::ZERO, // 6 - 5 - 1 = 0
    Val::ZERO,
    Val::from_u64(777),
  ]);
  ghost_mt[range16_ci].values[0] += Val::from_u64(2);
  let forged = backend
    .prove_traces("aliasing", &[], &rec.output, rec.final_clock, ghost_mt)
    .unwrap();
  assert!(
    backend
      .verify("aliasing", &[], &rec.output, rec.final_clock, &forged)
      .is_err(),
    "multi-stark MUST reject ghost uncalled write row in <MEM_TRACE:1>"
  );

  // Attack G: Fail-closed 32-bit clock bound check (`final_clock >= 2^32`).
  assert!(
    backend.claim("aliasing", &[], &rec.output, 1u64 << 32).is_err(),
    "claim MUST fail closed for final_clock >= 2^32"
  );
  let mut overflow_rec = rec.clone();
  overflow_rec.final_clock = 1u64 << 32;
  assert!(
    backend.prove("aliasing", &[], &overflow_rec).is_err(),
    "prove MUST fail closed for final_clock >= 2^32"
  );
}

// ---------------------------------------------------------------------------
// Test 8: Global `Program.no_memoize = true` (append-only push log without QueryMap)

fn mut_calling_no_memoize_helper_program() -> Program {
  // Program with `no_memoize: true`:
  // fn 0 (PURE): cube_plus_one(x: Field) -> Field = x*x*x + 1
  // fn 1 (MUT, entry): entry(x: Field) -> Field:
  //   p = alloc(0)                 // t=1 -> 2
  //   a = cube_plus_one(x)         // push call #1 (clock unchanged!)
  //   write(p, a)                  // t=2 -> 3
  //   b = cube_plus_one(x)         // push call #2 (NOT memoized!)
  //   c = cube_plus_one(x)         // push call #3 (NOT memoized!)
  //   v = read(p)                  // t=3 -> 4
  //   ret v + b + c
  make_no_memoize_program(
    vec![
      Function {
        name: "cube_plus_one".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 5,
        is_mutable: false,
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
  assert!(checked.no_memoize());
  assert!(!checked.is_mutable(0));
  assert!(checked.uses_push_log(0));
  assert!(checked.is_mutable(1));
  assert!(checked.uses_push_log(1));

  let rec = checked.execute("mut_caller", vec![3]).unwrap();
  // 3^3 + 1 = 28; 3 * 28 = 84
  assert_eq!(rec.output, vec![84]);
  // Zero QueryMap hash tables allocated or populated for functions!
  assert_eq!(rec.queries.len(), 0);
  assert_eq!(rec.queries.allocated_table_count(), 0);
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
fn stark_global_no_memoize_recursive_pure_fib_proves_with_zero_query_maps() {
  // Pure recursive `fib(n)` under global `Program.no_memoize = true`:
  //   0: branch [(r0, 0)] otherwise 3
  //   1: r1 = 0
  //   2: ret r1
  //   3: branch [(r0, 1)] otherwise 6
  //   4: r1 = 1
  //   5: ret r1
  //   6: r2 = 1
  //   7: r3 = r0 - r2
  //   8: r4 = call fib(r3)
  //   9: r5 = 2
  //  10: r6 = r0 - r5
  //  11: r7 = call fib(r6)
  //  12: r8 = r4 + r7
  //  13: ret r8
  let prog = make_no_memoize_program(
    vec![Function {
      name: "fib".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 9,
      is_mutable: false,
      code: vec![
        Op::Branch { tests: vec![(0, 0)], otherwise: 3 },
        Op::Literal { dest: 1, value: 0 },
        Op::Ret { value: vec![1] },
        Op::Branch { tests: vec![(0, 1)], otherwise: 6 },
        Op::Literal { dest: 1, value: 1 },
        Op::Ret { value: vec![1] },
        Op::Literal { dest: 2, value: 1 },
        Op::Binary { dest: 3, operator: Binary::Sub, left: 0, right: 2 },
        Op::Call { function: 0, args: vec![3], dest: vec![4] },
        Op::Literal { dest: 5, value: 2 },
        Op::Binary { dest: 6, operator: Binary::Sub, left: 0, right: 5 },
        Op::Call { function: 0, args: vec![6], dest: vec![7] },
        Op::Binary { dest: 8, operator: Binary::Add, left: 4, right: 7 },
        Op::Ret { value: vec![8] },
      ],
    }],
    vec![Entry {
      name: "fib".into(),
      function: 0,
      inputs: vec![IoType::Field],
      output: Some(IoType::Field),
    }],
  )
  .check()
  .unwrap();

  assert!(prog.no_memoize());
  assert!(!prog.has_mutable_functions());
  assert!(prog.has_push_log_functions());

  let backend =
    MutableStarkBackend::new_below_floor(&prog, fast_stark_params()).unwrap();
  // Pure-only program emits NO <RANGE16> / <MEM_TRACE> overhead!
  assert_eq!(backend.range16_circuit_index(), None);
  let layout = backend.function_layout(0).unwrap();
  assert!(!layout.is_mutable);
  assert!(layout.no_memoize);
  assert_eq!(layout.mult_col, None);
  assert_eq!(layout.t_in_col, None);
  assert_eq!(layout.t_out_col, None);

  let rec = prog.execute("fib", vec![6]).unwrap();
  assert_eq!(rec.output, vec![8]);
  assert_eq!(rec.final_clock, 0);
  // ZERO QueryMap entries AND zero QueryTable allocations!
  assert_eq!(rec.queries.len(), 0);
  assert_eq!(rec.queries.allocated_table_count(), 0);
  // Unmemoized call tree of fib(6) has 2 * F(7) - 1 = 25 invocations.
  assert_eq!(rec.mutable_queries.table(0).unwrap().len(), 25);

  let proof = backend.prove("fib", &[6], &rec).unwrap();
  backend.verify("fib", &[6], &[8], 0, &proof).unwrap();
  assert!(backend.verify("fib", &[6], &[9], 0, &proof).is_err());

  // Negative control: activate an uncalled ghost row in padding -> rejected!
  let mut ghost = backend.build_traces(&rec).unwrap();
  let w = layout.main_width;
  assert_eq!(ghost[0].height(), 32);
  let row0 = ghost[0].values[0..w].to_vec();
  ghost[0].values[25 * w..26 * w].copy_from_slice(&row0);
  let forged = backend.prove_traces("fib", &[6], &[8], 0, ghost).unwrap();
  assert!(
    backend.verify("fib", &[6], &[8], 0, &forged).is_err(),
    "multi-stark MUST reject uncalled ghost row in global no_memoize fib chip"
  );
}

#[test]
fn pure_no_memoize_function_still_enforces_pure_effect_checking() {
  // Pure function under global `no_memoize: true` with Alloc -> rejected.
  let p_alloc = make_no_memoize_program(
    vec![Function {
      name: "bad_nm_alloc".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 2,
      is_mutable: false,
      code: vec![
        Op::Alloc { r#type: Type::Field, values: vec![0], dest: 1 },
        Op::Ret { value: vec![0] },
      ],
    }],
    vec![],
  );
  assert!(p_alloc.check().unwrap_err().contains("mutable"));

  // Pure function under global `no_memoize: true` with Read -> rejected.
  let p_read = make_no_memoize_program(
    vec![Function {
      name: "bad_nm_read".into(),
      params: vec![mut_ptr(Type::Field)],
      result: Type::Field,
      registers: 2,
      is_mutable: false,
      code: vec![
        Op::Read { r#type: Type::Field, pointer: 0, dest: vec![1] },
        Op::Ret { value: vec![1] },
      ],
    }],
    vec![],
  );
  assert!(p_read.check().unwrap_err().contains("mutable"));

  // Pure function under global `no_memoize: true` with Write -> rejected.
  let p_write = make_no_memoize_program(
    vec![Function {
      name: "bad_nm_write".into(),
      params: vec![mut_ptr(Type::Field), Type::Field],
      result: Type::Field,
      registers: 2,
      is_mutable: false,
      code: vec![
        Op::Write { r#type: Type::Field, pointer: 0, values: vec![1] },
        Op::Ret { value: vec![1] },
      ],
    }],
    vec![],
  );
  assert!(p_write.check().unwrap_err().contains("mutable"));

  // Pure function under global `no_memoize: true` calling a mutable function -> rejected.
  let p_call = make_no_memoize_program(
    vec![
      Function {
        name: "mut_callee".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 2,
        is_mutable: true,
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

  // 2. Global `no_memoize: true` program with pure + mutable functions encodes
  //    as v3 and round-trips through JSON and binary `.ixa`.
  let nm_mixed = make_no_memoize_program(
    vec![
      Function {
        name: "pure_fn".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 1,
        is_mutable: false,
        code: vec![Op::Ret { value: vec![0] }],
      },
      Function {
        name: "mut_fn".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 1,
        is_mutable: true,
        code: vec![Op::Ret { value: vec![0] }],
      },
    ],
    vec![],
  );
  let json = serde_json::to_string(&nm_mixed).unwrap();
  assert!(json.contains("\"no_memoize\":true"));
  let from_json: Program = serde_json::from_str(&json).unwrap();
  assert_eq!(from_json, nm_mixed);

  let encoded = Package { program: nm_mixed.clone(), trace: None }.encode();
  let decoded = Package::decode(&encoded).unwrap();
  assert_eq!(decoded.program.version, 3);
  assert!(decoded.program.no_memoize);
  assert_eq!(decoded.program.functions, nm_mixed.functions);

  // 3a. Invalid program_flags byte (>= 2) in v3 binary artifact MUST be rejected!
  let single_nm = make_no_memoize_program(
    vec![Function {
      name: "nm".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 1,
      is_mutable: false,
      code: vec![Op::Ret { value: vec![0] }],
    }],
    vec![],
  );
  let good_bytes = Package { program: single_nm, trace: None }.encode();
  // Header is: 8-byte magic ("IXAIURP\0"), 1-byte format_version (2),
  // 1-byte program version (3), 9-byte Goldilocks modulus (0xf8 + 8 LE bytes),
  // then 1-byte `program_flags` (0x01) at offset 19!
  assert_eq!(good_bytes[19], 1);
  let mut bad_prog_flags = good_bytes.clone();
  bad_prog_flags[19] = 2;
  let err = Package::decode(&bad_prog_flags).unwrap_err();
  assert!(err.contains("program flags tag 2"), "{err}");

  // 3b. Invalid fn_flags byte (>= 2) in v3 binary artifact MUST be rejected!
  // Locate the function flags byte (0x00) right after `code = [Ret([0])]` (`[1, 12, 1, 0]`)
  // and mutate it to invalid flags byte `2`.
  let mut bad_fn_flags = good_bytes;
  let pat = [1u8, 12, 1, 0, 0];
  let pos = bad_fn_flags
    .windows(pat.len())
    .position(|w| w == pat)
    .expect("v3 fn_flags byte after Ret([0])");
  bad_fn_flags[pos + 4] = 2;
  let err = Package::decode(&bad_fn_flags).unwrap_err();
  assert!(err.contains("function flags tag 2"), "{err}");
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
  assert!(pkg.program.no_memoize);
  assert!(!pkg.program.functions[0].is_mutable);
  assert!(pkg.program.functions[1].is_mutable);

  let checked = pkg.program.check().expect("check Lean-exported program");
  let rec = checked.execute("cross_demo", vec![3, 7]).unwrap();
  // swap + bump_val(+10): (7 + 10, 3 + 10) = (17, 13)
  assert_eq!(rec.output, vec![17, 13]);
  // ZERO hashmap queries and zero function QueryTable allocations!
  assert_eq!(rec.queries.len(), 0);
  assert_eq!(rec.queries.allocated_table_count(), 0);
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

#[cfg(feature = "stark")]
#[test]
fn stark_lean_exported_mut_slice_and_no_memoize_proves_and_verifies() {
  let ixa_bytes = include_bytes!("fixtures/lean_slice_cross.ixa");
  let json_str = include_str!("fixtures/lean_slice_cross.json");

  let pkg =
    Package::decode(ixa_bytes).expect("decode Lean-exported v3 MutSlice .ixa");
  let from_json: Program =
    serde_json::from_str(json_str).expect("decode Lean-exported MutSlice JSON");
  assert_eq!(pkg.program, from_json);
  assert_eq!(pkg.program.version, 3);
  assert!(pkg.program.no_memoize);
  assert!(!pkg.program.functions[0].is_mutable);
  assert!(pkg.program.functions[1].is_mutable);

  let checked = pkg.program.check().expect("check Lean-exported MutSlice prog");
  // sum_to(5) = 15, s = [5, 42, 15, 5], sub = s[1..3] = [42, 15] -> (2, 42, 15)
  let rec = checked.execute("slice_demo", vec![5, 42]).unwrap();
  assert_eq!(rec.output, vec![2, 42, 15]);
  assert_eq!(rec.queries.len(), 0);
  assert_eq!(rec.queries.allocated_table_count(), 0);

  let backend =
    MutableStarkBackend::new_below_floor(&checked, fast_stark_params())
      .unwrap();
  let proof = backend.prove("slice_demo", &[5, 42], &rec).unwrap();
  backend
    .verify("slice_demo", &[5, 42], &[2, 42, 15], rec.final_clock, &proof)
    .unwrap();
  assert!(
    backend
      .verify("slice_demo", &[5, 42], &[2, 42, 16], rec.final_clock, &proof)
      .is_err()
  );
}

// ---------------------------------------------------------------------------
// Test 10: IxCC.Fir -> Aiur.Mutable Perceus/FBIP compiler cross-language STARK

fn ixcc_mutable_prim_hints() -> HintChannels<u64> {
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
    pkg.program.no_memoize,
    "IxCC.Fir -> Aiur.Mutable program must enable global program.no_memoize"
  );

  let checked = pkg.program.check().expect("check IxCC Perceus/FBIP program");
  let hints = checked
    .prepare_hint_channels(&[], &ixcc_mutable_prim_hints())
    .expect("bind PrimSpec hint channels");
  let num_fns = checked.program().functions.len();

  for (entry, n, expected_out, expected_cells) in [
    ("main0", 5u64, 20u64, 5usize),
    ("main0", 8u64, 44u64, 8usize),
    ("main1", 5u64, 35u64, 10usize),
    ("main1", 8u64, 80u64, 16usize),
  ] {
    let rec = hints.execute(entry, vec![n]).unwrap();
    assert_eq!(rec.output, vec![expected_out], "{entry}({n}) output");
    // ZERO immutable ROM allocations (100% MutPtr heap).
    assert_eq!(rec.memory.len(), 0, "{entry}({n}) must allocate 0 ROM cells");
    // ONLY the 2 static maps live in `queries` (ZERO function QueryTables allocated!).
    assert_eq!(
      rec.queries.allocated_table_count(),
      checked.program().maps.len(),
      "{entry}({n}) must allocate QueryTables only for static maps"
    );
    for fn_id in 0..num_fns {
      assert_eq!(
        rec.queries.callable_rows(fn_id),
        Some(0),
        "{entry}({n}) function {fn_id} ({}) must have 0 QueryMap rows",
        checked.program().functions[fn_id].name
      );
    }
    // Full-RC + leaking FBIP: `main0` reuses all `n` `Cell` nodes in place (`n`
    // cells total, zero root `fl` cell); `main1` leaks list A before allocating
    // list B (`2n` cells total, still in-place FBIP within `mapInc`/`revList`).
    assert_eq!(
      rec.ram.total_cells(),
      expected_cells,
      "{entry}({n}) physical RAM cells (FBIP in-place reuse + leaking)"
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
    [("main0", 5u64, 20u64, 5usize), ("main1", 5u64, 35u64, 10usize)]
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

#[test]
fn ixcc_mutable_fbip_array_executes_with_zero_hashmaps_and_in_place_slices() {
  let ixa_bytes = include_bytes!("fixtures/ixcc_fbip_array.ixa");
  let json_str = include_str!("fixtures/ixcc_fbip_array.json");

  let pkg = Package::decode(ixa_bytes)
    .expect("decode Lean-exported IxCC MutSlice Array FBIP v3 .ixa");
  let from_json: Program = serde_json::from_str(json_str)
    .expect("decode Lean-exported IxCC MutSlice Array FBIP JSON");
  assert_eq!(pkg.program, from_json);
  assert_eq!(pkg.program.version, 3);
  assert!(pkg.program.no_memoize);

  let checked = pkg.program.check().expect("check IxCC Array FBIP program");
  let hints = checked
    .prepare_hint_channels(&[], &ixcc_mutable_prim_hints())
    .expect("bind PrimSpec hint channels");
  let num_fns = checked.program().functions.len();

  for (entry, n, expected_out, expected_cells) in [
    ("main0", 0u64, 0u64, 0usize),
    ("main0", 1u64, 8_127_964_987_469_403_345u64, 5usize),
    ("main0", 4u64, 1_944_323_620_504_734_340u64, 5usize),
    ("main0", 6u64, 425_461_055_186_793_640u64, 13usize),
    ("main1", 0u64, 0u64, 0usize),
    ("main1", 1u64, 2_230_704_212_436_683_194u64, 7usize),
    ("main1", 4u64, 2_106_795_716_588_200_736u64, 10usize),
    ("main1", 6u64, 7_181_229_119_152_895_928u64, 20usize),
  ] {
    let rec = hints.execute(entry, vec![n]).unwrap();
    assert_eq!(rec.output, vec![expected_out], "{entry}({n}) 63-bit output");
    assert_eq!(rec.memory.len(), 0, "{entry}({n}) must allocate 0 ROM cells");
    assert_eq!(
      rec.queries.allocated_table_count(),
      checked.program().maps.len(),
      "{entry}({n}) must allocate QueryTables only for static maps"
    );
    for fn_id in 0..num_fns {
      assert_eq!(
        rec.queries.callable_rows(fn_id),
        Some(0),
        "{entry}({n}) function {fn_id} must have 0 QueryMap rows"
      );
    }
    assert_eq!(
      rec.ram.total_cells(),
      expected_cells,
      "{entry}({n}) physical RAM+slice cells (O(1) in-place MutSlice reuse)"
    );
  }
}

#[cfg(feature = "stark")]
#[test]
fn stark_ixcc_mutable_fbip_array_proves_and_verifies() {
  let ixa_bytes = include_bytes!("fixtures/ixcc_fbip_array.ixa");
  let pkg = Package::decode(ixa_bytes)
    .expect("decode Lean-exported IxCC MutSlice Array FBIP v3 .ixa");
  let checked = pkg.program.check().expect("check IxCC Array FBIP program");
  let hints = checked
    .prepare_hint_channels(&[], &ixcc_mutable_prim_hints())
    .expect("bind PrimSpec hint channels");
  let backend =
    MutableStarkBackend::new_below_floor(&checked, fast_stark_params())
      .expect("build MutableStarkBackend for IxCC Array FBIP program");

  for (entry, n, expected_out, expected_cells) in [
    ("main0", 4u64, 1_944_323_620_504_734_340u64, 5usize),
    ("main1", 4u64, 2_106_795_716_588_200_736u64, 10usize),
  ] {
    let rec = hints.execute(entry, vec![n]).unwrap();
    assert_eq!(rec.output, vec![expected_out]);
    assert_eq!(rec.ram.total_cells(), expected_cells);

    let proof = backend.prove(entry, &[n], &rec).unwrap();
    backend
      .verify(entry, &[n], &[expected_out], rec.final_clock, &proof)
      .expect("honest Goldilocks STARK proof of IxCC Array FBIP must verify");
    assert!(
      backend
        .verify(entry, &[n], &[expected_out ^ 1], rec.final_clock, &proof)
        .is_err(),
      "tampered output must be rejected by multi-stark"
    );
  }
}

// ---------------------------------------------------------------------------
// Test 11: MutSlice<Field> lifecycle (empty & non-empty alloc, loop read/write,
//          in-place reverse, sub-slice aliasing parent, pure SliceLen/SliceSub,
//          v3 binary/JSON round-trip, and Goldilocks multi-stark prove + verify)

fn scalar_slice_demo_program() -> Program {
  let out_ty = Type::Tuple { items: vec![Type::Field; 4] };
  let io_out = IoType::Tuple { items: vec![IoType::Field; 4] };
  make_no_memoize_program(
    vec![
      Function {
        name: "pure_sub_len".into(),
        params: vec![mut_slice(Type::Field)],
        result: Type::Field,
        registers: 7,
        is_mutable: false,
        code: vec![
          Op::Literal { dest: 2, value: 1 },
          Op::Literal { dest: 3, value: 2 },
          Op::SliceSub {
            r#type: Type::Field,
            slice: vec![0, 1],
            start: 2,
            len: 3,
            dest: vec![4, 5],
          },
          Op::SliceLen { r#type: Type::Field, slice: vec![4, 5], dest: 6 },
          Op::Ret { value: vec![6] },
        ],
      },
      Function {
        name: "fill_loop".into(),
        params: vec![mut_slice(Type::Field), Type::Field, Type::Field],
        result: Type::Tuple { items: vec![] },
        registers: 10,
        is_mutable: true,
        code: vec![
          Op::Binary { dest: 4, operator: Binary::Sub, left: 3, right: 2 },
          Op::Branch { tests: vec![(4, 0)], otherwise: 3 },
          Op::Ret { value: vec![] },
          Op::Literal { dest: 5, value: 1 },
          Op::Binary { dest: 6, operator: Binary::Add, left: 2, right: 5 },
          Op::Literal { dest: 7, value: 10 },
          Op::Binary { dest: 8, operator: Binary::Mul, left: 6, right: 7 },
          Op::SliceWrite {
            r#type: Type::Field,
            slice: vec![0, 1],
            index: 2,
            values: vec![8],
          },
          Op::Call { function: 1, args: vec![0, 1, 6, 3], dest: vec![] },
          Op::Ret { value: vec![] },
        ],
      },
      Function {
        name: "sum_loop".into(),
        params: vec![mut_slice(Type::Field), Type::Field, Type::Field],
        result: Type::Field,
        registers: 12,
        is_mutable: true,
        code: vec![
          Op::SliceLen { r#type: Type::Field, slice: vec![0, 1], dest: 4 },
          Op::Binary { dest: 5, operator: Binary::Sub, left: 4, right: 2 },
          Op::Branch { tests: vec![(5, 0)], otherwise: 4 },
          Op::Ret { value: vec![3] },
          Op::SliceRead {
            r#type: Type::Field,
            slice: vec![0, 1],
            index: 2,
            dest: vec![6],
          },
          Op::Binary { dest: 7, operator: Binary::Add, left: 3, right: 6 },
          Op::Literal { dest: 8, value: 1 },
          Op::Binary { dest: 9, operator: Binary::Add, left: 2, right: 8 },
          Op::Call { function: 2, args: vec![0, 1, 9, 7], dest: vec![10] },
          Op::Ret { value: vec![10] },
        ],
      },
      Function {
        name: "slice_demo".into(),
        params: vec![Type::Field],
        result: out_ty,
        registers: 26,
        is_mutable: true,
        code: vec![
          Op::Literal { dest: 1, value: 77 },
          Op::Literal { dest: 2, value: 0 },
          Op::AllocSlice {
            r#type: Type::Field,
            init: vec![1],
            len: 2,
            dest: vec![3, 4],
          },
          Op::SliceLen { r#type: Type::Field, slice: vec![3, 4], dest: 5 },
          Op::Literal { dest: 6, value: 10 },
          Op::AllocSlice {
            r#type: Type::Field,
            init: vec![6],
            len: 0,
            dest: vec![7, 8],
          },
          Op::Call { function: 1, args: vec![7, 8, 2, 0], dest: vec![] },
          Op::Literal { dest: 9, value: 1 },
          Op::Literal { dest: 10, value: 3 },
          Op::SliceSub {
            r#type: Type::Field,
            slice: vec![7, 8],
            start: 9,
            len: 10,
            dest: vec![11, 12],
          },
          Op::SliceLen { r#type: Type::Field, slice: vec![11, 12], dest: 13 },
          Op::Literal { dest: 14, value: 2 },
          Op::SliceSub {
            r#type: Type::Field,
            slice: vec![7, 8],
            start: 14,
            len: 2,
            dest: vec![15, 16],
          },
          Op::SliceLen { r#type: Type::Field, slice: vec![15, 16], dest: 17 },
          Op::AssertEq {
            left: vec![17],
            right: vec![2],
            message: Some("empty sub-slice must have length 0".into()),
            runtime_check: true,
          },
          Op::Call { function: 0, args: vec![7, 8], dest: vec![18] },
          Op::Literal { dest: 19, value: 200 },
          Op::Literal { dest: 20, value: 400 },
          Op::SliceWrite {
            r#type: Type::Field,
            slice: vec![11, 12],
            index: 2,
            values: vec![19],
          },
          Op::SliceWrite {
            r#type: Type::Field,
            slice: vec![11, 12],
            index: 14,
            values: vec![20],
          },
          Op::SliceRead {
            r#type: Type::Field,
            slice: vec![11, 12],
            index: 2,
            dest: vec![21],
          },
          Op::SliceRead {
            r#type: Type::Field,
            slice: vec![11, 12],
            index: 14,
            dest: vec![22],
          },
          Op::SliceWrite {
            r#type: Type::Field,
            slice: vec![11, 12],
            index: 2,
            values: vec![22],
          },
          Op::SliceWrite {
            r#type: Type::Field,
            slice: vec![11, 12],
            index: 14,
            values: vec![21],
          },
          Op::Call { function: 2, args: vec![7, 8, 2, 2], dest: vec![23] },
          Op::Ret { value: vec![5, 13, 18, 23] },
        ],
      },
    ],
    vec![Entry {
      name: "slice_demo".into(),
      function: 3,
      inputs: vec![IoType::Field],
      output: Some(io_out),
    }],
  )
}

#[test]
fn mut_slice_scalar_executes_and_roundtrips_json_and_v3_binary() {
  let prog = scalar_slice_demo_program();
  let json = serde_json::to_string(&prog).unwrap();
  assert!(json.contains("\"mut_slice\""));
  assert!(json.contains("\"alloc_slice\""));
  assert!(json.contains("\"slice_len\""));
  assert!(json.contains("\"slice_read\""));
  assert!(json.contains("\"slice_write\""));
  assert!(json.contains("\"slice_sub\""));
  let from_json: Program = serde_json::from_str(&json).unwrap();
  assert_eq!(from_json, prog);

  let encoded = Package { program: prog.clone(), trace: None }.encode();
  let decoded = Package::decode(&encoded).unwrap();
  assert_eq!(decoded.program.version, 3);
  assert!(decoded.program.no_memoize);
  assert_eq!(decoded.program.functions, prog.functions);

  let checked = decoded.program.check().unwrap();
  assert_eq!(checked.ram_widths(), &[1]);
  assert_eq!(checked.slice_widths(), &[1]);

  let rec = checked.execute("slice_demo", vec![5]).unwrap();
  assert_eq!(rec.output, vec![0, 3, 2, 690]);
  assert_eq!(rec.queries.len(), 0);
  assert_eq!(rec.queries.allocated_table_count(), 0);
  assert_eq!(rec.ram.bucket(1).unwrap().len(), 5);
  assert_eq!(rec.ram.slice_inits().len(), 1);
  assert_eq!(rec.ram.slice_inits()[0].len, 5);
  assert_eq!(rec.ram.slice_inits()[0].base_addr, 0);
  let final_elems: Vec<u64> = (0..5)
    .map(|i| rec.ram.bucket(1).unwrap().cell_words(i).unwrap()[0])
    .collect();
  assert_eq!(final_elems, vec![10, 400, 30, 200, 50]);
}

#[cfg(feature = "stark")]
#[test]
fn stark_mut_slice_scalar_loop_and_subslice_proves_and_verifies() {
  let checked = scalar_slice_demo_program().check().unwrap();
  let backend =
    MutableStarkBackend::new_below_floor(&checked, fast_stark_params())
      .unwrap();
  assert!(backend.slice_init_circuit_index(1).is_some());
  assert!(backend.mem_trace_circuit_index(1).is_some());

  let rec = checked.execute("slice_demo", vec![5]).unwrap();
  assert_eq!(rec.output, vec![0, 3, 2, 690]);

  let proof = backend.prove("slice_demo", &[5], &rec).unwrap();
  backend
    .verify("slice_demo", &[5], &rec.output, rec.final_clock, &proof)
    .unwrap();
  assert!(
    backend
      .verify("slice_demo", &[5], &[0, 3, 2, 691], rec.final_clock, &proof)
      .is_err()
  );
  assert!(
    backend
      .verify("slice_demo", &[5], &rec.output, rec.final_clock + 1, &proof)
      .is_err()
  );
}

// ---------------------------------------------------------------------------
// Test 12: Multi-word `MutSlice<(Field, Field)>` in-place open-addressed
//          hash table (insert + linear probe) + MutSlice inside an Enum!

#[cfg(feature = "stark")]
fn multi_word_slice_hashtable_program() -> Program {
  use aiur::bytecode::{Constructor, Enum};
  let pair = Type::Tuple { items: vec![Type::Field, Type::Field] };
  let tbl_enum = Type::Enum { name: "HashTable".into() };
  let out_ty = Type::Tuple { items: vec![Type::Field; 3] };
  let io_out = IoType::Tuple { items: vec![IoType::Field; 3] };

  Program {
    version: VERSION,
    modulus: GOLDILOCKS,
    no_memoize: true,
    enums: vec![Enum {
      name: "HashTable".into(),
      constructors: vec![
        Constructor { name: "Empty".into(), fields: vec![] },
        Constructor {
          name: "Live".into(),
          fields: vec![mut_slice(pair.clone())],
        },
      ],
    }],
    tables: vec![],
    maps: vec![],
    functions: vec![
      Function {
        name: "ht_insert".into(),
        params: vec![
          mut_slice(pair.clone()),
          Type::Field,
          Type::Field,
          Type::Field,
        ],
        result: Type::Tuple { items: vec![] },
        registers: 10,
        is_mutable: true,
        code: vec![
          Op::SliceRead {
            r#type: pair.clone(),
            slice: vec![0, 1],
            index: 2,
            dest: vec![5, 6],
          },
          Op::Branch { tests: vec![(5, 0)], otherwise: 4 },
          Op::SliceWrite {
            r#type: pair.clone(),
            slice: vec![0, 1],
            index: 2,
            values: vec![3, 4],
          },
          Op::Ret { value: vec![] },
          Op::Literal { dest: 7, value: 1 },
          Op::Binary { dest: 8, operator: Binary::Add, left: 2, right: 7 },
          Op::Call { function: 0, args: vec![0, 1, 8, 3, 4], dest: vec![] },
          Op::Ret { value: vec![] },
        ],
      },
      Function {
        name: "ht_probe".into(),
        params: vec![mut_slice(pair.clone()), Type::Field, Type::Field],
        result: Type::Field,
        registers: 11,
        is_mutable: true,
        code: vec![
          Op::SliceRead {
            r#type: pair.clone(),
            slice: vec![0, 1],
            index: 2,
            dest: vec![4, 5],
          },
          Op::Binary { dest: 6, operator: Binary::Sub, left: 4, right: 3 },
          Op::Branch { tests: vec![(6, 0)], otherwise: 4 },
          Op::Ret { value: vec![5] },
          Op::Literal { dest: 7, value: 1 },
          Op::Binary { dest: 8, operator: Binary::Add, left: 2, right: 7 },
          Op::Call { function: 1, args: vec![0, 1, 8, 3], dest: vec![9] },
          Op::Ret { value: vec![9] },
        ],
      },
      Function {
        name: "unwrap_ht".into(),
        params: vec![tbl_enum],
        result: mut_slice(pair.clone()),
        registers: 3,
        is_mutable: false,
        code: vec![
          Op::Guard { tests: vec![(0, 1)], message: "expected Live".into() },
          Op::Ret { value: vec![1, 2] },
        ],
      },
      Function {
        name: "ht_demo".into(),
        params: vec![],
        result: out_ty,
        registers: 20,
        is_mutable: true,
        code: vec![
          Op::Literal { dest: 0, value: 0 },
          Op::Literal { dest: 1, value: 4 },
          Op::AllocSlice {
            r#type: pair.clone(),
            init: vec![0, 0],
            len: 1,
            dest: vec![2, 3],
          },
          Op::Literal { dest: 4, value: 1 },
          Op::Call { function: 2, args: vec![4, 2, 3], dest: vec![5, 6] },
          Op::Literal { dest: 7, value: 101 },
          Op::Literal { dest: 8, value: 1001 },
          Op::Call { function: 0, args: vec![5, 6, 4, 7, 8], dest: vec![] },
          Op::Literal { dest: 9, value: 2 },
          Op::Literal { dest: 10, value: 202 },
          Op::Literal { dest: 11, value: 2002 },
          Op::Call { function: 0, args: vec![5, 6, 9, 10, 11], dest: vec![] },
          Op::Literal { dest: 12, value: 303 },
          Op::Literal { dest: 13, value: 3003 },
          Op::Call { function: 0, args: vec![5, 6, 4, 12, 13], dest: vec![] },
          Op::Call { function: 1, args: vec![5, 6, 4, 12], dest: vec![14] },
          Op::Call { function: 1, args: vec![5, 6, 4, 7], dest: vec![15] },
          Op::SliceLen { r#type: pair, slice: vec![5, 6], dest: 16 },
          Op::Ret { value: vec![14, 15, 16] },
        ],
      },
    ],
    entries: vec![Entry {
      name: "ht_demo".into(),
      function: 3,
      inputs: vec![],
      output: Some(io_out),
    }],
  }
}

#[cfg(feature = "stark")]
#[test]
fn stark_multi_word_mut_slice_hashtable_and_enum_wrapping_proves_and_verifies()
{
  let checked = multi_word_slice_hashtable_program().check().unwrap();
  assert_eq!(checked.ram_widths(), &[2]);
  assert_eq!(checked.slice_widths(), &[2]);

  let rec = checked.execute("ht_demo", vec![]).unwrap();
  assert_eq!(rec.output, vec![3003, 1001, 4]);
  assert_eq!(rec.queries.len(), 0);
  assert_eq!(rec.queries.allocated_table_count(), 0);
  let bucket = rec.ram.bucket(2).unwrap();
  assert_eq!(bucket.len(), 4);
  assert_eq!(bucket.cell_words(0), Some(&[0, 0][..]));
  assert_eq!(bucket.cell_words(1), Some(&[101, 1001][..]));
  assert_eq!(bucket.cell_words(2), Some(&[202, 2002][..]));
  assert_eq!(bucket.cell_words(3), Some(&[303, 3003][..]));

  let backend =
    MutableStarkBackend::new_below_floor(&checked, fast_stark_params())
      .unwrap();
  assert!(backend.slice_init_circuit_index(2).is_some());
  let proof = backend.prove("ht_demo", &[], &rec).unwrap();
  backend
    .verify("ht_demo", &[], &[3003, 1001, 4], rec.final_clock, &proof)
    .unwrap();
  assert!(
    backend
      .verify("ht_demo", &[], &[3004, 1001, 4], rec.final_clock, &proof)
      .is_err()
  );
}

// ---------------------------------------------------------------------------
// Test 13: Static validation & runtime bounds-check negative controls for MutSlice

#[test]
fn mut_slice_static_checks_and_runtime_bounds_reject_all_violations() {
  let p_pure_alloc = make_program(
    vec![Function {
      name: "bad_alloc_slice".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 4,
      is_mutable: false,
      code: vec![
        Op::Literal { dest: 1, value: 2 },
        Op::AllocSlice {
          r#type: Type::Field,
          init: vec![0],
          len: 1,
          dest: vec![2, 3],
        },
        Op::Ret { value: vec![0] },
      ],
    }],
    vec![],
  );
  assert!(p_pure_alloc.check().unwrap_err().contains("mutable"));

  let p_pure_read = make_program(
    vec![Function {
      name: "bad_slice_read".into(),
      params: vec![mut_slice(Type::Field), Type::Field],
      result: Type::Field,
      registers: 4,
      is_mutable: false,
      code: vec![
        Op::SliceRead {
          r#type: Type::Field,
          slice: vec![0, 1],
          index: 2,
          dest: vec![3],
        },
        Op::Ret { value: vec![3] },
      ],
    }],
    vec![],
  );
  assert!(p_pure_read.check().unwrap_err().contains("mutable"));

  let p_pure_write = make_program(
    vec![Function {
      name: "bad_slice_write".into(),
      params: vec![mut_slice(Type::Field), Type::Field, Type::Field],
      result: Type::Field,
      registers: 4,
      is_mutable: false,
      code: vec![
        Op::SliceWrite {
          r#type: Type::Field,
          slice: vec![0, 1],
          index: 2,
          values: vec![3],
        },
        Op::Ret { value: vec![2] },
      ],
    }],
    vec![],
  );
  assert!(p_pure_write.check().unwrap_err().contains("mutable"));

  let p_entry = make_program(
    vec![Function {
      name: "bad_slice_entry".into(),
      params: vec![mut_slice(Type::Field)],
      result: Type::Field,
      registers: 3,
      is_mutable: true,
      code: vec![Op::Literal { dest: 2, value: 0 }, Op::Ret { value: vec![2] }],
    }],
    vec![Entry {
      name: "bad_slice_entry".into(),
      function: 0,
      inputs: vec![IoType::Tuple { items: vec![IoType::Field; 2] }],
      output: Some(IoType::Field),
    }],
  );
  assert!(p_entry.check().unwrap_err().contains("pointer"));

  for (r#type, key_type) in [
    (mut_slice(Type::Field), Type::Field),
    (Type::Field, mut_slice(Type::Field)),
  ] {
    let p_hint = make_program(
      vec![Function {
        name: "bad_slice_hint".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 4,
        is_mutable: true,
        code: vec![
          Op::Hint {
            channel: "c".into(),
            r#type,
            key_type,
            key: vec![0],
            dest: vec![1, 2],
          },
          Op::Ret { value: vec![0] },
        ],
      }],
      vec![],
    );
    assert!(p_hint.check().unwrap_err().contains("hint"));
  }

  let p_table = Program {
    version: VERSION,
    modulus: GOLDILOCKS,
    no_memoize: false,
    functions: vec![],
    enums: vec![],
    tables: vec![
      Table {
        name: "bad_slice_in".into(),
        r#type: Type::Tuple { items: vec![mut_slice(Type::Field)] },
        rows: vec![vec![0, 0]],
      },
      Table { name: "ok_out".into(), r#type: Type::Field, rows: vec![vec![0]] },
    ],
    maps: vec![Map {
      name: "bad_slice_map".into(),
      params: vec![mut_slice(Type::Field)],
      result: Type::Field,
      input: 0,
      output: 1,
    }],
    entries: vec![],
  };
  assert!(p_table.check().unwrap_err().contains("pointer"));

  let p_assert = make_program(
    vec![Function {
      name: "bad_slice_assert".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 6,
      is_mutable: true,
      code: vec![
        Op::Literal { dest: 1, value: 2 },
        Op::AllocSlice {
          r#type: Type::Field,
          init: vec![0],
          len: 1,
          dest: vec![2, 3],
        },
        Op::Copy { dest: vec![4, 5], source: vec![2, 3] },
        Op::AssertEq {
          left: vec![2, 3],
          right: vec![4, 5],
          message: None,
          runtime_check: true,
        },
        Op::Ret { value: vec![0] },
      ],
    }],
    vec![],
  );
  assert!(p_assert.check().unwrap_err().contains("mutable pointer"));

  let bounds_prog = make_program(
    vec![
      Function {
        name: "read_at".into(),
        params: vec![Type::Field, Type::Field],
        result: Type::Field,
        registers: 6,
        is_mutable: true,
        code: vec![
          Op::Literal { dest: 2, value: 42 },
          Op::AllocSlice {
            r#type: Type::Field,
            init: vec![2],
            len: 0,
            dest: vec![3, 4],
          },
          Op::SliceRead {
            r#type: Type::Field,
            slice: vec![3, 4],
            index: 1,
            dest: vec![5],
          },
          Op::Ret { value: vec![5] },
        ],
      },
      Function {
        name: "write_at".into(),
        params: vec![Type::Field, Type::Field],
        result: Type::Field,
        registers: 6,
        is_mutable: true,
        code: vec![
          Op::Literal { dest: 2, value: 42 },
          Op::AllocSlice {
            r#type: Type::Field,
            init: vec![2],
            len: 0,
            dest: vec![3, 4],
          },
          Op::SliceWrite {
            r#type: Type::Field,
            slice: vec![3, 4],
            index: 1,
            values: vec![2],
          },
          Op::Ret { value: vec![2] },
        ],
      },
      Function {
        name: "sub_at".into(),
        params: vec![Type::Field, Type::Field, Type::Field],
        result: Type::Field,
        registers: 9,
        is_mutable: true,
        code: vec![
          Op::Literal { dest: 3, value: 42 },
          Op::AllocSlice {
            r#type: Type::Field,
            init: vec![3],
            len: 0,
            dest: vec![4, 5],
          },
          Op::SliceSub {
            r#type: Type::Field,
            slice: vec![4, 5],
            start: 1,
            len: 2,
            dest: vec![6, 7],
          },
          Op::SliceLen { r#type: Type::Field, slice: vec![6, 7], dest: 8 },
          Op::Ret { value: vec![8] },
        ],
      },
    ],
    vec![
      Entry {
        name: "read_at".into(),
        function: 0,
        inputs: vec![IoType::Field, IoType::Field],
        output: Some(IoType::Field),
      },
      Entry {
        name: "write_at".into(),
        function: 1,
        inputs: vec![IoType::Field, IoType::Field],
        output: Some(IoType::Field),
      },
      Entry {
        name: "sub_at".into(),
        function: 2,
        inputs: vec![IoType::Field, IoType::Field, IoType::Field],
        output: Some(IoType::Field),
      },
    ],
  )
  .check()
  .unwrap();

  assert_eq!(bounds_prog.execute("read_at", vec![3, 2]).unwrap().output, [42]);
  assert_eq!(bounds_prog.execute("write_at", vec![3, 2]).unwrap().output, [42]);
  assert_eq!(bounds_prog.execute("sub_at", vec![3, 1, 2]).unwrap().output, [2]);
  assert_eq!(bounds_prog.execute("sub_at", vec![3, 3, 0]).unwrap().output, [0]);
  assert!(
    bounds_prog
      .execute("read_at", vec![3, 3])
      .unwrap_err()
      .message
      .contains("out of bounds")
  );
  assert!(
    bounds_prog
      .execute("read_at", vec![0, 0])
      .unwrap_err()
      .message
      .contains("out of bounds")
  );
  assert!(
    bounds_prog
      .execute("write_at", vec![3, 3])
      .unwrap_err()
      .message
      .contains("out of bounds")
  );
  assert!(
    bounds_prog
      .execute("write_at", vec![0, 0])
      .unwrap_err()
      .message
      .contains("out of bounds")
  );
  assert!(
    bounds_prog
      .execute("sub_at", vec![3, 2, 2])
      .unwrap_err()
      .message
      .contains("out of bounds")
  );
  assert!(
    bounds_prog
      .execute("sub_at", vec![3, 4, 0])
      .unwrap_err()
      .message
      .contains("out of bounds")
  );
}

// ---------------------------------------------------------------------------
// Test 14: Adversarial STARK negative controls for MutSlice (real multi-stark!)

#[cfg(feature = "stark")]
#[test]
fn adversarial_slice_read_oob_into_adjacent_slice_is_rejected_by_multi_stark() {
  let prog = make_program(
    vec![Function {
      name: "read_first_slice".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 9,
      is_mutable: true,
      code: vec![
        Op::Literal { dest: 1, value: 11 },
        Op::Literal { dest: 2, value: 2 },
        Op::AllocSlice {
          r#type: Type::Field,
          init: vec![1],
          len: 2,
          dest: vec![3, 4],
        },
        Op::Literal { dest: 5, value: 99 },
        Op::AllocSlice {
          r#type: Type::Field,
          init: vec![5],
          len: 2,
          dest: vec![6, 7],
        },
        Op::SliceRead {
          r#type: Type::Field,
          slice: vec![3, 4],
          index: 0,
          dest: vec![8],
        },
        Op::Ret { value: vec![8] },
      ],
    }],
    vec![Entry {
      name: "read_first_slice".into(),
      function: 0,
      inputs: vec![IoType::Field],
      output: Some(IoType::Field),
    }],
  )
  .check()
  .unwrap();

  let backend =
    MutableStarkBackend::new_below_floor(&prog, fast_stark_params()).unwrap();
  let rec = prog.execute("read_first_slice", vec![1]).unwrap();
  assert_eq!(rec.output, vec![11]);
  assert_eq!(rec.final_clock, 6);
  let honest = backend.prove("read_first_slice", &[1], &rec).unwrap();
  backend
    .verify("read_first_slice", &[1], &[11], rec.final_clock, &honest)
    .unwrap();

  // Attack: Forge a trace for `claim(idx = 2, output = 99)` reading OOB `idx = 2 == s1.len`
  // right into `s2[0]` (addr 2, val 99, ts 5, d0 = 5 - 3 - 1 = 1),
  // balancing RAM, `<MEM_TRACE:1>`, `<SLICE_INIT:1>`, and `<RANGE16>` counts for idx & d0!
  let mut tampered = backend.build_traces(&rec).unwrap();
  let layout = backend.function_layout(0).unwrap();
  let rsite = &layout.slice_read_sites[0];
  let mt_ci = backend.mem_trace_circuit_index(1).unwrap();
  let range16_ci = backend.range16_circuit_index().unwrap();
  let mt_w = 8;

  {
    let fn_vals = &mut tampered[layout.circuit_index].values;
    fn_vals[layout.arg_cols[0]] = Val::from_u64(2);
    fn_vals[rsite.idx_limb_cols[0]] = Val::from_u64(2);
    fn_vals[rsite.eff_addr_col] = Val::from_u64(2);
    fn_vals[rsite.value_cols[0]] = Val::from_u64(99);
    fn_vals[layout.out_cols[0]] = Val::from_u64(99);
  }
  // Honest `<MEM_TRACE:1>` (5 events, height 8):
  //   0: Alloc(0, ts=1, val=11)
  //   1: Alloc(1, ts=2, val=11)
  //   2: Read (1, ts=5, val=11, d0=2)
  //   3: Alloc(2, ts=3, val=99)
  //   4: Alloc(3, ts=4, val=99)
  // Replace with Read on addr 2 (d0 = 5 - 3 - 1 = 1, val = 99) so `<MEM_TRACE:1>`
  // and `RAM` bus balance 100%!
  assert_eq!(tampered[mt_ci].height(), 8);
  tampered[mt_ci].values[2 * mt_w..3 * mt_w].copy_from_slice(&[
    Val::ONE,
    Val::from_u64(2),
    Val::from_u64(3),
    Val::ZERO,
    Val::ZERO,
    Val::ZERO,
    Val::ZERO,
    Val::from_u64(99),
  ]);
  tampered[mt_ci].values[3 * mt_w..4 * mt_w].copy_from_slice(&[
    Val::ONE,
    Val::from_u64(2),
    Val::from_u64(5),
    Val::ONE,
    Val::ZERO,
    Val::ONE, // 5 - 3 - 1 = 1
    Val::ZERO,
    Val::from_u64(99),
  ]);
  // RANGE16 counts: idx changed 1 -> 2, d0 changed 2 -> 1 (net change 0!).
  let _ = range16_ci;

  let forged = backend
    .prove_traces("read_first_slice", &[2], &[99], rec.final_clock, tampered)
    .unwrap();
  assert!(
    backend
      .verify("read_first_slice", &[2], &[99], rec.final_clock, &forged)
      .is_err(),
    "multi-stark MUST reject OOB SliceRead reading idx == len into adjacent slice"
  );
}

#[cfg(feature = "stark")]
#[test]
fn adversarial_slice_init_tampering_is_rejected_by_multi_stark() {
  let prog = make_program(
    vec![Function {
      name: "alloc_two".into(),
      params: vec![],
      result: Type::Field,
      registers: 5,
      is_mutable: true,
      code: vec![
        Op::Literal { dest: 0, value: 7 },
        Op::Literal { dest: 1, value: 2 },
        Op::AllocSlice {
          r#type: Type::Field,
          init: vec![0],
          len: 1,
          dest: vec![2, 3],
        },
        Op::SliceLen { r#type: Type::Field, slice: vec![2, 3], dest: 4 },
        Op::Ret { value: vec![4] },
      ],
    }],
    vec![Entry {
      name: "alloc_two".into(),
      function: 0,
      inputs: vec![],
      output: Some(IoType::Field),
    }],
  )
  .check()
  .unwrap();

  let backend =
    MutableStarkBackend::new_below_floor(&prog, fast_stark_params()).unwrap();
  let rec = prog.execute("alloc_two", vec![]).unwrap();
  assert_eq!(rec.output, vec![2]);
  assert_eq!(rec.final_clock, 3);

  let honest = backend.prove("alloc_two", &[], &rec).unwrap();
  backend.verify("alloc_two", &[], &[2], rec.final_clock, &honest).unwrap();

  let si_ci = backend.slice_init_circuit_index(1).unwrap();
  let si_w = 8;

  // Attack 2A: Orphan active row (`active=1, is_start=0, is_end=1`) appended in row 2
  // with NO continuing predecessor — while balancing `<MEM_TRACE:1>` (adding
  // Alloc addr 2 at ts=3, val=7) so ONLY `<SLICE_INIT:1>`'s segment-continuity
  // transition constraint rejects this orphan row!
  let mt_ci = backend.mem_trace_circuit_index(1).unwrap();
  let mt_w = 8;
  let mut orphan = backend.build_traces(&rec).unwrap();
  assert_eq!(orphan[si_ci].height(), 2);
  let mut four_rows = orphan[si_ci].values.clone();
  four_rows.resize(4 * si_w, Val::ZERO);
  let r2 = 2 * si_w;
  four_rows[r2] = Val::ONE;
  four_rows[r2 + 1] = Val::ZERO;
  four_rows[r2 + 2] = Val::ONE;
  four_rows[r2 + 3] = Val::from_u64(2);
  four_rows[r2 + 4] = Val::ONE;
  four_rows[r2 + 5] = Val::from_u64(3);
  four_rows[r2 + 7] = Val::from_u64(7);
  orphan[si_ci] = RowMajorMatrix::new(four_rows, si_w);
  let mut mt_four = orphan[mt_ci].values.clone();
  mt_four.resize(4 * mt_w, Val::ZERO);
  mt_four[2 * mt_w..3 * mt_w].copy_from_slice(&[
    Val::ONE,
    Val::from_u64(2),
    Val::from_u64(3),
    Val::ZERO,
    Val::ZERO,
    Val::ZERO,
    Val::ZERO,
    Val::from_u64(7),
  ]);
  orphan[mt_ci] = RowMajorMatrix::new(mt_four, mt_w);
  let forged_orphan = backend
    .prove_traces("alloc_two", &[], &[2], rec.final_clock, orphan)
    .unwrap();
  assert!(
    backend
      .verify("alloc_two", &[], &[2], rec.final_clock, &forged_orphan)
      .is_err(),
    "multi-stark MUST reject orphan active row in <SLICE_INIT:w>"
  );

  // Attack 2B: Wrong `rem` / premature segment end (`is_end = 1` on row 0 where rem = 2).
  let mut bad_rem = backend.build_traces(&rec).unwrap();
  bad_rem[si_ci].values[2] = Val::ONE;
  let forged_rem = backend
    .prove_traces("alloc_two", &[], &[2], rec.final_clock, bad_rem)
    .unwrap();
  assert!(
    backend
      .verify("alloc_two", &[], &[2], rec.final_clock, &forged_rem)
      .is_err(),
    "multi-stark MUST reject wrong rem / premature end in <SLICE_INIT:w>"
  );

  // Attack 2C: Overlapping address in `<SLICE_INIT:1>` (row 1 reuses `cur_addr = 0`).
  let mut dup_addr = backend.build_traces(&rec).unwrap();
  dup_addr[si_ci].values[si_w + 3] = Val::ZERO;
  let forged_addr = backend
    .prove_traces("alloc_two", &[], &[2], rec.final_clock, dup_addr)
    .unwrap();
  assert!(
    backend
      .verify("alloc_two", &[], &[2], rec.final_clock, &forged_addr)
      .is_err(),
    "multi-stark MUST reject overlapping address in <SLICE_INIT:w>"
  );
}

#[cfg(feature = "stark")]
#[test]
fn adversarial_slice_sub_oob_is_rejected_by_multi_stark() {
  let prog = make_program(
    vec![Function {
      name: "sub_len_of_two".into(),
      params: vec![Type::Field, Type::Field],
      result: Type::Field,
      registers: 9,
      is_mutable: true,
      code: vec![
        Op::Literal { dest: 2, value: 42 },
        Op::Literal { dest: 3, value: 2 },
        Op::AllocSlice {
          r#type: Type::Field,
          init: vec![2],
          len: 3,
          dest: vec![4, 5],
        },
        Op::SliceSub {
          r#type: Type::Field,
          slice: vec![4, 5],
          start: 0,
          len: 1,
          dest: vec![6, 7],
        },
        Op::SliceLen { r#type: Type::Field, slice: vec![6, 7], dest: 8 },
        Op::Ret { value: vec![8] },
      ],
    }],
    vec![Entry {
      name: "sub_len_of_two".into(),
      function: 0,
      inputs: vec![IoType::Field, IoType::Field],
      output: Some(IoType::Field),
    }],
  )
  .check()
  .unwrap();

  let backend =
    MutableStarkBackend::new_below_floor(&prog, fast_stark_params()).unwrap();
  let rec = prog.execute("sub_len_of_two", vec![1, 1]).unwrap();
  assert_eq!(rec.output, vec![1]);
  let honest = backend.prove("sub_len_of_two", &[1, 1], &rec).unwrap();
  backend
    .verify("sub_len_of_two", &[1, 1], &[1], rec.final_clock, &honest)
    .unwrap();

  // Attack: Tamper SliceSub witness for `claim(start=1, new_len=2, out=2)`
  // extending past parent `len = 2` (1 + 2 = 3 > 2)!
  let mut tampered = backend.build_traces(&rec).unwrap();
  let layout = backend.function_layout(0).unwrap();
  let ssite = &layout.slice_sub_sites[0];
  let range16_ci = backend.range16_circuit_index().unwrap();

  let inv2 = Val::from_u64(GOLDILOCKS.div_ceil(2));
  {
    let fn_vals = &mut tampered[layout.circuit_index].values;
    fn_vals[layout.arg_cols[1]] = Val::from_u64(2);
    fn_vals[ssite.new_len_limb_cols[0]] = Val::from_u64(2);
    fn_vals[ssite.inv_new_col] = inv2;
    fn_vals[layout.out_cols[0]] = Val::from_u64(2);
  }
  tampered[range16_ci].values[1] -= Val::ONE;
  tampered[range16_ci].values[2] += Val::ONE;

  let forged = backend
    .prove_traces("sub_len_of_two", &[1, 2], &[2], rec.final_clock, tampered)
    .unwrap();
  assert!(
    backend
      .verify("sub_len_of_two", &[1, 2], &[2], rec.final_clock, &forged)
      .is_err(),
    "multi-stark MUST reject SliceSub extending past parent slice length"
  );
}

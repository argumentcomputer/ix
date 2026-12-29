//! Differential regression tests for `aiur_codegen::opt`:
//! - In-place `Sub` followed by dead `Div` (`CheckNonZero`) must not rewrite
//!   into `CheckNe(r, y)` / `CheckNe(y, r)`.
//! - Duplicate-dest `Copy` must clear stale aliases from earlier lanes.
use aiur::{
  bytecode::{Binary, Entry, Function, Instruction, Program, Type, VERSION},
  execute::ExecutionError,
  field::{FieldBackend, NativeField},
  native::record_diff,
  value::IoType,
};
use multi_stark::p3_goldilocks::Goldilocks;

const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;

#[allow(warnings, clippy::all, clippy::pedantic)]
mod generated {
  include!(concat!(env!("OUT_DIR"), "/opt_regressions.rs"));
}
use generated::OptRegressions;

fn program() -> Program {
  Program {
    version: VERSION,
    modulus: GOLDILOCKS,
    no_memoize: false,
    functions: vec![
      Function {
        name: "inplace_sub_left".into(),
        params: vec![Type::Field, Type::Field],
        result: Type::Field,
        registers: 4,
        code: vec![
          Instruction::Literal { dest: 2, value: 1 },
          Instruction::Binary {
            operator: Binary::Sub,
            dest: 0,
            left: 0,
            right: 1,
          },
          Instruction::Binary {
            operator: Binary::Div,
            dest: 3,
            left: 2,
            right: 0,
          },
          Instruction::Ret { value: vec![1] },
        ],
        is_mutable: false,
      },
      Function {
        name: "inplace_sub_right".into(),
        params: vec![Type::Field, Type::Field],
        result: Type::Field,
        registers: 4,
        code: vec![
          Instruction::Literal { dest: 2, value: 1 },
          Instruction::Binary {
            operator: Binary::Sub,
            dest: 0,
            left: 1,
            right: 0,
          },
          Instruction::Binary {
            operator: Binary::Div,
            dest: 3,
            left: 2,
            right: 0,
          },
          Instruction::Ret { value: vec![0] },
        ],
        is_mutable: false,
      },
      Function {
        name: "dup_copy_self".into(),
        params: vec![Type::Field, Type::Field],
        result: Type::Field,
        registers: 3,
        code: vec![
          Instruction::Copy { dest: vec![0, 0], source: vec![1, 0] },
          Instruction::Binary {
            operator: Binary::Add,
            dest: 2,
            left: 0,
            right: 0,
          },
          Instruction::Ret { value: vec![2] },
        ],
        is_mutable: false,
      },
      Function {
        name: "dup_copy_clobbered_src".into(),
        params: vec![Type::Field, Type::Field, Type::Field],
        result: Type::Field,
        registers: 4,
        code: vec![
          Instruction::Copy { dest: vec![0, 2, 0], source: vec![1, 1, 2] },
          Instruction::Binary {
            operator: Binary::Add,
            dest: 3,
            left: 0,
            right: 2,
          },
          Instruction::Ret { value: vec![3] },
        ],
        is_mutable: false,
      },
    ],
    enums: vec![],
    tables: vec![],
    maps: vec![],
    entries: vec![
      Entry {
        name: "inplace_sub_left".into(),
        function: 0,
        inputs: vec![IoType::Field, IoType::Field],
        output: Some(IoType::Field),
      },
      Entry {
        name: "inplace_sub_right".into(),
        function: 1,
        inputs: vec![IoType::Field, IoType::Field],
        output: Some(IoType::Field),
      },
      Entry {
        name: "dup_copy_self".into(),
        function: 2,
        inputs: vec![IoType::Field, IoType::Field],
        output: Some(IoType::Field),
      },
      Entry {
        name: "dup_copy_clobbered_src".into(),
        function: 3,
        inputs: vec![IoType::Field, IoType::Field, IoType::Field],
        output: Some(IoType::Field),
      },
    ],
  }
}

fn same_error(a: &ExecutionError, b: &ExecutionError) -> bool {
  a.function == b.function
    && a.instruction == b.instruction
    && a.message == b.message
}

fn check<B: FieldBackend<Word = u64>>(
  program: &aiur::bytecode::CheckedProgram<B>,
  field: B,
) {
  let prepared = program.prepare_hints(&[]).unwrap();
  let native = prepared.bind_native::<OptRegressions>().unwrap();

  // In-place `r0 = r0 - r1; _ = 1 / r0; ret r1`:
  // - `(5, 5)` and `(0, 0)` must fail with division by zero (not false-accept).
  // - `(10, 5)` (`x == 2y`) and `(7, 3)` must succeed (not false-reject).
  let mut left_ok = 0usize;
  let mut left_err = 0usize;
  for (x, y) in [(5u64, 5u64), (0, 0), (10, 5), (7, 3), (0, 5)] {
    let args = vec![field.from_u64(x), field.from_u64(y)];
    match (
      prepared.execute("inplace_sub_left", args.clone()),
      native.execute("inplace_sub_left", args),
    ) {
      (Ok(a), Ok(b)) => {
        assert_eq!(a.output, vec![field.from_u64(y)]);
        record_diff(&a, &b)
          .unwrap_or_else(|e| panic!("inplace_sub_left({x}, {y}): {e}"));
        left_ok += 1;
      },
      (Err(a), Err(b)) => {
        assert!(same_error(&a, &b), "inplace_sub_left({x}, {y}): {a} vs {b}");
        left_err += 1;
      },
      (a, b) => panic!(
        "inplace_sub_left({x}, {y}): interpreter {:?}, native {:?}",
        a.map(|r| r.output),
        b.map(|r| r.output)
      ),
    }
  }
  assert_eq!((left_ok, left_err), (3, 2));

  // In-place `r0 = r1 - r0; _ = 1 / r0; ret r0`:
  // - `(5, 5)` and `(0, 0)` must fail with division by zero.
  // - `(0, 5)` (`y - x == y`) and `(3, 7)` must succeed.
  let mut right_ok = 0usize;
  let mut right_err = 0usize;
  for (x, y) in [(5u64, 5u64), (0, 0), (0, 5), (3, 7), (10, 5)] {
    let args = vec![field.from_u64(x), field.from_u64(y)];
    match (
      prepared.execute("inplace_sub_right", args.clone()),
      native.execute("inplace_sub_right", args),
    ) {
      (Ok(a), Ok(b)) => {
        record_diff(&a, &b)
          .unwrap_or_else(|e| panic!("inplace_sub_right({x}, {y}): {e}"));
        right_ok += 1;
      },
      (Err(a), Err(b)) => {
        assert!(same_error(&a, &b), "inplace_sub_right({x}, {y}): {a} vs {b}");
        right_err += 1;
      },
      (a, b) => panic!(
        "inplace_sub_right({x}, {y}): interpreter {:?}, native {:?}",
        a.map(|r| r.output),
        b.map(|r| r.output)
      ),
    }
  }
  assert_eq!((right_ok, right_err), (3, 2));

  // Duplicate-dest `Copy { dest: [0, 0], source: [1, 0] }; r2 = r0 + r0`:
  // must compute `2 * x`, not `2 * y`.
  for (x, y) in [(3u64, 9u64), (0, 7), (42, 1)] {
    let args = vec![field.from_u64(x), field.from_u64(y)];
    let a = prepared.execute("dup_copy_self", args.clone()).unwrap();
    let b = native.execute("dup_copy_self", args).unwrap();
    assert_eq!(a.output, vec![field.from_u64(2 * x)]);
    record_diff(&a, &b)
      .unwrap_or_else(|e| panic!("dup_copy_self({x}, {y}): {e}"));
  }

  // Duplicate-dest `Copy { dest: [0, 2, 0], source: [1, 1, 2] }; r3 = r0 + r2`:
  // writes `r0 = z` and `r2 = y`, so must compute `z + y`, not `2 * y`.
  for (x, y, z) in [(3u64, 9u64, 17u64), (100, 5, 20), (1, 0, 8)] {
    let args = vec![field.from_u64(x), field.from_u64(y), field.from_u64(z)];
    let a = prepared.execute("dup_copy_clobbered_src", args.clone()).unwrap();
    let b = native.execute("dup_copy_clobbered_src", args).unwrap();
    assert_eq!(a.output, vec![field.from_u64(z + y)]);
    record_diff(&a, &b)
      .unwrap_or_else(|e| panic!("dup_copy_clobbered_src({x}, {y}, {z}): {e}"));
  }
}

#[test]
fn opt_regressions_match_interpreter_over_prime_field() {
  let program = program().check().unwrap();
  check(&program, program.field());
}

#[test]
fn opt_regressions_match_interpreter_over_goldilocks() {
  let program = program().check_field::<Goldilocks>().unwrap();
  check(&program, NativeField::<Goldilocks>::new());
}

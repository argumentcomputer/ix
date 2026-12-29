//! Differential test for submodule-chunked native codegen (`>= 64` functions).
//! Compiles and executes a 68-function cross-submodule call chain and checks
//! exact record parity against the interpreter.
use aiur::{
  bytecode::{Binary, Entry, Function, Instruction, Program, Type, VERSION},
  field::{FieldBackend, NativeField},
  native::record_diff,
  value::IoType,
};
use multi_stark::p3_goldilocks::Goldilocks;

const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;

#[allow(warnings, clippy::all, clippy::pedantic)]
mod generated {
  include!(concat!(env!("OUT_DIR"), "/chunked.rs"));
}
use generated::Chunked;

fn program() -> Program {
  let n = 68usize;
  let mut functions = Vec::with_capacity(n);
  for i in 0..n {
    let code = if i + 1 < n {
      vec![
        Instruction::Call { function: i + 1, args: vec![0], dest: vec![1] },
        Instruction::Literal { dest: 2, value: 1 },
        Instruction::Binary {
          operator: Binary::Add,
          dest: 3,
          left: 1,
          right: 2,
        },
        Instruction::Ret { value: vec![3] },
      ]
    } else {
      vec![Instruction::Ret { value: vec![0] }]
    };
    functions.push(Function {
      name: format!("fn_{i}"),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 4,
      code,
      is_mutable: false,
    });
  }
  Program {
    version: VERSION,
    modulus: GOLDILOCKS,
    no_memoize: false,
    functions,
    enums: vec![],
    tables: vec![],
    maps: vec![],
    entries: vec![Entry {
      name: "chain".into(),
      function: 0,
      inputs: vec![IoType::Field],
      output: Some(IoType::Field),
    }],
  }
}

fn check<B: FieldBackend<Word = u64>>(
  program: &aiur::bytecode::CheckedProgram<B>,
  field: B,
) {
  let prepared = program.prepare_hints(&[]).unwrap();
  let native = prepared.bind_native::<Chunked>().unwrap();
  for x in [0u64, 5, 42] {
    let args = vec![field.from_u64(x)];
    let interp = prepared.execute("chain", args.clone()).unwrap();
    let generated = native.execute("chain", args).unwrap();
    assert_eq!(interp.output, vec![field.from_u64(x + 67)]);
    record_diff(&interp, &generated)
      .unwrap_or_else(|e| panic!("chain({x}): {e}"));
  }
}

#[test]
fn chunked_native_matches_interpreter_over_prime_field() {
  let program = program().check().unwrap();
  check(&program, program.field());
}

#[test]
fn chunked_native_matches_interpreter_over_goldilocks() {
  let program = program().check_field::<Goldilocks>().unwrap();
  check(&program, NativeField::<Goldilocks>::new());
}

//! End-to-end tests for native Rust codegen of mutable functions,
//! `Program.no_memoize`, `Type::MutPtr`, `Type::MutSlice`, and all 9 mutable
//! RAM & slice opcodes (`Alloc`, `Read`, `Write`, `MutPtrEq`, `AllocSlice`,
//! `SliceLen`, `SliceRead`, `SliceWrite`, `SliceSub`).
#![cfg(feature = "native")]

use aiur::{
  bytecode::{Binary, Entry, Function, Instruction as Op, Program, Type},
  native::{
    ABI_VERSION, Failed, Kernel, NativeOp, NativePlan, Runtime,
    native_fingerprint, record_diff, record_digest,
  },
  value::IoType,
};
use std::path::{Path, PathBuf};
use std::process::Command;

const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;

fn mut_ptr(target: Type) -> Type {
  Type::MutPtr { target: Box::new(target) }
}

fn mut_slice(target: Type) -> Type {
  Type::MutSlice { target: Box::new(target) }
}

fn all_9_mutable_ops_program() -> Program {
  Program {
    version: 3,
    modulus: GOLDILOCKS,
    no_memoize: true,
    enums: vec![],
    tables: vec![],
    maps: vec![],
    functions: vec![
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
        name: "mut_ptr_bump".into(),
        params: vec![mut_ptr(Type::Field)],
        result: Type::Field,
        registers: 4,
        is_mutable: true,
        code: vec![
          Op::Read { r#type: Type::Field, pointer: 0, dest: vec![1] },
          Op::Literal { dest: 2, value: 1 },
          Op::Binary { dest: 3, operator: Binary::Add, left: 1, right: 2 },
          Op::Write { r#type: Type::Field, pointer: 0, values: vec![3] },
          Op::Ret { value: vec![3] },
        ],
      },
      Function {
        name: "all_ops".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 16,
        is_mutable: true,
        code: vec![
          Op::Alloc { r#type: Type::Field, values: vec![0], dest: 1 },
          Op::Read { r#type: Type::Field, pointer: 1, dest: vec![2] },
          Op::Literal { dest: 3, value: 1 },
          Op::Binary { dest: 4, operator: Binary::Add, left: 2, right: 3 },
          Op::Write { r#type: Type::Field, pointer: 1, values: vec![4] },
          Op::MutPtrEq { dest: 5, left: 1, right: 1 },
          Op::Literal { dest: 6, value: 4 },
          Op::AllocSlice {
            r#type: Type::Field,
            init: vec![4],
            len: 6,
            dest: vec![7, 8],
          },
          Op::Literal { dest: 9, value: 0 },
          Op::SliceWrite {
            r#type: Type::Field,
            slice: vec![7, 8],
            index: 9,
            values: vec![5],
          },
          Op::SliceRead {
            r#type: Type::Field,
            slice: vec![7, 8],
            index: 9,
            dest: vec![10],
          },
          Op::Call { function: 0, args: vec![7, 8], dest: vec![11] },
          Op::Call { function: 1, args: vec![1], dest: vec![12] },
          Op::Binary { dest: 13, operator: Binary::Add, left: 10, right: 11 },
          Op::Binary { dest: 14, operator: Binary::Add, left: 13, right: 12 },
          Op::Ret { value: vec![14] },
        ],
      },
    ],
    entries: vec![Entry {
      name: "all_ops".into(),
      function: 2,
      inputs: vec![IoType::Field],
      output: Some(IoType::Field),
    }],
  }
}

#[test]
fn native_plan_and_fingerprint_cover_no_memoize_mutable_and_all_9_opcodes() {
  let checked = all_9_mutable_ops_program().check().unwrap();
  let plan = checked.native_plan();
  assert_eq!(plan.abi, ABI_VERSION);
  assert!(plan.no_memoize);
  assert!(!plan.functions[0].is_mutable);
  assert!(plan.functions[1].is_mutable);
  assert!(plan.functions[2].is_mutable);

  let ops0: Vec<&NativeOp> =
    plan.functions[0].entries.iter().map(|e| &e.op).collect();
  assert!(ops0.iter().any(|op| matches!(op, NativeOp::SliceSub { .. })));
  assert!(ops0.iter().any(|op| matches!(op, NativeOp::SliceLen { .. })));
  assert!(!ops0.iter().any(|op| matches!(op, NativeOp::Fail { .. })));

  let ops2: Vec<&NativeOp> =
    plan.functions[2].entries.iter().map(|e| &e.op).collect();
  assert!(ops2.iter().any(|op| matches!(op, NativeOp::Alloc { .. })));
  assert!(ops2.iter().any(|op| matches!(op, NativeOp::Read { .. })));
  assert!(ops2.iter().any(|op| matches!(op, NativeOp::Write { .. })));
  assert!(ops2.iter().any(|op| matches!(op, NativeOp::PtrEq { .. })));
  assert!(ops2.iter().any(|op| matches!(op, NativeOp::AllocSlice { .. })));
  assert!(ops2.iter().any(|op| matches!(op, NativeOp::SliceWrite { .. })));
  assert!(ops2.iter().any(|op| matches!(op, NativeOp::SliceRead { .. })));
  assert!(!ops2.iter().any(|op| matches!(op, NativeOp::Fail { .. })));

  let base = checked.native_fingerprint().to_owned();
  let prog = checked.program();
  let changed = |edit: &dyn Fn(&mut NativePlan)| {
    let mut p = plan.clone();
    edit(&mut p);
    native_fingerprint(prog, &p)
  };
  assert_ne!(changed(&|p| p.no_memoize = false), base);
  assert_ne!(changed(&|p| p.functions[2].is_mutable = false), base);
  for (fn_idx, entry_idx) in [
    (0, 0), // SliceSub
    (0, 1), // SliceLen
    (2, 0), // Alloc
    (2, 1), // Read
    (2, 3), // Write
    (2, 4), // PtrEq
    (2, 5), // AllocSlice
    (2, 6), // SliceWrite
    (2, 7), // SliceRead
  ] {
    assert_ne!(
      changed(&|p| p.functions[fn_idx].entries[entry_idx].op = NativeOp::Nop),
      base,
      "fn {fn_idx} entry {entry_idx} must enter native_fingerprint"
    );
  }
}

#[test]
fn record_diff_and_digest_detect_ram_clock_and_mutable_query_divergences() {
  let checked = all_9_mutable_ops_program().check().unwrap();
  let a = checked.execute("all_ops", vec![41]).unwrap();
  let b = checked.execute("all_ops", vec![41]).unwrap();
  record_diff(&a, &b).unwrap();
  assert_eq!(record_digest(&a), record_digest(&b));

  let mut bad_clock = b.clone();
  bad_clock.final_clock += 1;
  assert!(record_diff(&a, &bad_clock).unwrap_err().contains("final clocks"));
  assert_ne!(record_digest(&a), record_digest(&bad_clock));

  let mut bad_ram = b.clone();
  bad_ram.ram.alloc(1, &[999], 999);
  assert!(record_diff(&a, &bad_ram).unwrap_err().contains("RAM"));
  assert_ne!(record_digest(&a), record_digest(&bad_ram));

  let mut bad_mq = b.clone();
  bad_mq.mutable_queries.table_mut(1).unwrap().start(0, &[0], 0, 0);
  assert!(record_diff(&a, &bad_mq).unwrap_err().contains("mutable function"));
  assert_ne!(record_digest(&a), record_digest(&bad_mq));
}

#[test]
fn execute_native_rejects_mismatched_kernel_fingerprint() {
  struct WrongKernel;
  impl Kernel for WrongKernel {
    const FINGERPRINT: &'static str = "0000000000000000";
    fn run<B: aiur::field::FieldBackend<Word = u64>>(
      _rt: &mut Runtime<'_, B>,
      _function: usize,
      _row: usize,
      _args: &[B::Element],
      _output: &mut Vec<B::Element>,
    ) -> Result<(), Failed> {
      unreachable!()
    }
  }
  let checked = all_9_mutable_ops_program().check().unwrap();
  let err =
    checked.execute_native::<WrongKernel>("all_ops", vec![5]).unwrap_err();
  assert!(err.message.contains("fingerprint"), "{err}");
}

// ---------------------------------------------------------------------------
// Full end-to-end compilation & execution of aiur-codegen output in a temp
// crate under /tmp/cargo-a3-gen (including synthetic mutable + MutSlice +
// no_memoize + hybrid programs AND real Lean-exported ixcc_fbip_list.ixa and
// ixcc_fbip_array.ixa fixtures, plus MutableStarkBackend prove & verify).

fn write_if_changed(path: &Path, content: &str) {
  if let Ok(existing) = std::fs::read_to_string(path)
    && existing == content
  {
    return;
  }
  if let Some(parent) = path.parent() {
    std::fs::create_dir_all(parent).unwrap();
  }
  std::fs::write(path, content).unwrap();
}

#[test]
fn end_to_end_generated_mutable_slice_no_memoize_and_fbip_fixtures() {
  let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
  let crates_dir = manifest_dir.parent().expect("crates dir");
  let repo_root = crates_dir.parent().expect("repo root");
  let aiur_dir = manifest_dir.display();
  let codegen_dir = crates_dir.join("aiur-codegen");
  let multi_stark_dir = repo_root
    .parent()
    .expect("workspace parent")
    .join("Cryptix")
    .join("multi-stark");
  let fixtures_dir = manifest_dir.join("tests").join("fixtures");

  let gen_root = PathBuf::from("/tmp/cargo-a3-gen");
  std::fs::create_dir_all(&gen_root).unwrap();

  let lock_src =
    std::fs::read_to_string(repo_root.join("Cargo.lock")).expect("read Cargo.lock");
  write_if_changed(&gen_root.join("Cargo.lock"), &lock_src);

  let cargo_toml = format!(
    r#"[package]
name = "mutable-codegen-e2e"
version = "0.1.0"
edition = "2024"

[workspace]

[features]
default = []
stark = ["aiur/stark", "aiur/parallel"]

[dependencies]
aiur = {{ path = "{aiur_dir}", features = ["native"] }}
multi-stark = {{ path = "{multi_stark_dir}" }}
serde_json = "1"

[build-dependencies]
aiur = {{ path = "{aiur_dir}", features = ["native"] }}
aiur-codegen = {{ path = "{codegen_dir}" }}
serde_json = "1"
"#,
    codegen_dir = codegen_dir.display(),
    multi_stark_dir = multi_stark_dir.display(),
  );

  let shared_programs = r##"
use aiur::bytecode::{
  Binary, Constructor, Entry, Enum, Function, Instruction as Op, Map, Program,
  Table, Type, VERSION,
};
use aiur::value::IoType;

pub const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;

fn mut_ptr(target: Type) -> Type {
  Type::MutPtr { target: Box::new(target) }
}

fn mut_slice(target: Type) -> Type {
  Type::MutSlice { target: Box::new(target) }
}

fn imm_ptr(target: Type) -> Type {
  Type::Ptr { target: Box::new(target) }
}

/// Comprehensive `no_memoize = true` mutable + MutPtr + MutSlice + static map +
/// multi-constructor Enum + zero-width cell + bounds-error suite.
pub fn mut_suite_program() -> Program {
  let pair = Type::Tuple { items: vec![Type::Field, Type::Field] };
  let triple = Type::Tuple { items: vec![Type::Field; 3] };
  let quad = Type::Tuple { items: vec![Type::Field; 4] };
  let unit = Type::Tuple { items: vec![] };
  let io_triple = IoType::Tuple { items: vec![IoType::Field; 3] };
  let io_quad = IoType::Tuple { items: vec![IoType::Field; 4] };
  let tbl_enum = Type::Enum { name: "SliceBox".into() };
  let opt_enum = Type::Enum { name: "OptVal".into() };

  // Small 16-row closed-form xor map `u2_xor: (0..4, 0..4) -> Field` to test
  // closed-form tallying & `table_offset == num_functions` under `no_memoize`.
  let mut xor_in = Vec::with_capacity(16);
  let mut xor_out = Vec::with_capacity(16);
  for a in 0..4u64 {
    for b in 0..4u64 {
      xor_in.push(vec![a, b]);
      xor_out.push(vec![a ^ b]);
    }
  }
  // Map callable ID = functions.len() = 17.
  let map_id = 17usize;

  Program {
    version: 3,
    modulus: GOLDILOCKS,
    no_memoize: true,
    enums: vec![
      Enum {
        name: "SliceBox".into(),
        constructors: vec![
          Constructor { name: "Empty".into(), fields: vec![] },
          Constructor {
            name: "Live".into(),
            fields: vec![mut_slice(pair.clone())],
          },
        ],
      },
      Enum {
        name: "OptVal".into(),
        constructors: vec![
          Constructor { name: "None".into(), fields: vec![] },
          Constructor { name: "Some".into(), fields: vec![Type::Field] },
        ],
      },
    ],
    tables: vec![
      Table { name: "xor_in".into(), r#type: pair.clone(), rows: xor_in },
      Table { name: "xor_out".into(), r#type: Type::Field, rows: xor_out },
    ],
    maps: vec![Map {
      name: "u2_xor".into(),
      params: vec![Type::Field, Type::Field],
      result: Type::Field,
      input: 0,
      output: 1,
    }],
    functions: vec![
      // fn 0: pure no_memoize leaf `pure_add(x, y) -> x + y`
      Function {
        name: "pure_add".into(),
        params: vec![Type::Field, Type::Field],
        result: Type::Field,
        registers: 3,
        is_mutable: false,
        code: vec![
          Op::Binary { dest: 2, operator: Binary::Add, left: 0, right: 1 },
          Op::Ret { value: vec![2] },
        ],
      },
      // fn 1: pure no_memoize recursive sum `pure_sum(n) -> n*(n+1)/2` calling fn 0
      Function {
        name: "pure_sum".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 6,
        is_mutable: false,
        code: vec![
          Op::Branch { tests: vec![(0, 0)], otherwise: 3 },
          Op::Literal { dest: 1, value: 0 },
          Op::Ret { value: vec![1] },
          Op::Literal { dest: 2, value: 1 },
          Op::Binary { dest: 3, operator: Binary::Sub, left: 0, right: 2 },
          Op::Call { function: 1, args: vec![3], dest: vec![4] },
          Op::Call { function: 0, args: vec![0, 4], dest: vec![5] },
          Op::Ret { value: vec![5] },
        ],
      },
      // fn 2: pure no_memoize helper taking MutSlice, running SliceSub + SliceLen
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
      // fn 3: mutable counter + zero-width MutPtr<()> + aliasing + MutPtrEq + static map
      Function {
        name: "counter_and_alias".into(),
        params: vec![Type::Field],
        result: quad.clone(),
        registers: 16,
        is_mutable: true,
        code: vec![
          Op::Alloc { r#type: Type::Field, values: vec![0], dest: 1 },
          Op::Copy { dest: vec![2], source: vec![1] },
          Op::Alloc { r#type: Type::Field, values: vec![0], dest: 3 },
          Op::MutPtrEq { dest: 4, left: 1, right: 2 }, // 1
          Op::MutPtrEq { dest: 5, left: 1, right: 3 }, // 0
          Op::Read { r#type: Type::Field, pointer: 1, dest: vec![6] },
          Op::Literal { dest: 7, value: 1 },
          Op::Binary { dest: 8, operator: Binary::Add, left: 6, right: 7 },
          Op::Write { r#type: Type::Field, pointer: 1, values: vec![8] },
          Op::Read { r#type: Type::Field, pointer: 2, dest: vec![9] },
          // Zero-width MutPtr<()> alloc / read / write
          Op::Alloc { r#type: unit.clone(), values: vec![], dest: 10 },
          Op::Read { r#type: unit.clone(), pointer: 10, dest: vec![] },
          Op::Write { r#type: unit.clone(), pointer: 10, values: vec![] },
          // Closed-form static map call inside no_memoize mutable fn
          Op::Literal { dest: 11, value: 3 },
          Op::Literal { dest: 12, value: 2 },
          Op::Call { function: map_id, args: vec![11, 12], dest: vec![13] }, // 3^2 = 1
          Op::Ret { value: vec![4, 5, 9, 13] },
        ],
      },
      // fn 4: recursive mutable accumulator with unequal-RAM-cost branches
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
          Op::Branch { tests: vec![(0, 2)], otherwise: 12 },
          Op::Literal { dest: 4, value: 100 },
          Op::Binary { dest: 5, operator: Binary::Add, left: 3, right: 4 },
          Op::Write { r#type: Type::Field, pointer: 1, values: vec![5] },
          Op::Read { r#type: Type::Field, pointer: 1, dest: vec![6] },
          Op::Binary { dest: 7, operator: Binary::Sub, left: 6, right: 4 },
          Op::Binary { dest: 8, operator: Binary::Add, left: 7, right: 0 },
          Op::Jump { target: 13 },
          Op::Binary { dest: 8, operator: Binary::Add, left: 3, right: 0 },
          Op::Write { r#type: Type::Field, pointer: 1, values: vec![8] },
          Op::Literal { dest: 9, value: 1 },
          Op::Binary { dest: 10, operator: Binary::Sub, left: 0, right: 9 },
          Op::Call { function: 4, args: vec![10, 1], dest: vec![11] },
          Op::Ret { value: vec![11] },
        ],
      },
      // fn 5: mutable entry `sum_to_n(n)`
      Function {
        name: "sum_to_n".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 4,
        is_mutable: true,
        code: vec![
          Op::Literal { dest: 1, value: 0 },
          Op::Alloc { r#type: Type::Field, values: vec![1], dest: 2 },
          Op::Call { function: 4, args: vec![0, 2], dest: vec![3] },
          Op::Ret { value: vec![3] },
        ],
      },
      // fn 6: mutable recursive fill_loop(slice, idx, len) -> ()
      Function {
        name: "fill_loop".into(),
        params: vec![mut_slice(Type::Field), Type::Field, Type::Field],
        result: unit.clone(),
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
          Op::Call { function: 6, args: vec![0, 1, 6, 3], dest: vec![] },
          Op::Ret { value: vec![] },
        ],
      },
      // fn 7: mutable recursive sum_loop(slice, idx, acc) -> Field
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
          Op::Call { function: 7, args: vec![0, 1, 9, 7], dest: vec![10] },
          Op::Ret { value: vec![10] },
        ],
      },
      // fn 8: mutable `slice_demo(n)` (empty alloc, fill, subslice, pure call, swap, sum)
      Function {
        name: "slice_demo".into(),
        params: vec![Type::Field],
        result: quad.clone(),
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
          Op::Call { function: 6, args: vec![7, 8, 2, 0], dest: vec![] },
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
          Op::Call { function: 2, args: vec![7, 8], dest: vec![18] },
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
          Op::Call { function: 7, args: vec![7, 8, 2, 2], dest: vec![23] },
          Op::Ret { value: vec![5, 13, 18, 23] },
        ],
      },
      // fn 9: pure enum unwrapper for multi-word `MutSlice<(Field, Field)>`
      Function {
        name: "unwrap_box".into(),
        params: vec![tbl_enum],
        result: mut_slice(pair.clone()),
        registers: 3,
        is_mutable: false,
        code: vec![
          Op::Guard { tests: vec![(0, 1)], message: "expected Live".into() },
          Op::Ret { value: vec![1, 2] },
        ],
      },
      // fn 10: multi-word `MutSlice<(Field, Field)>` + Enum wrapping + multi-word tail read
      Function {
        name: "pair_slice_demo".into(),
        params: vec![],
        result: triple,
        registers: 16,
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
          Op::Call { function: 9, args: vec![4, 2, 3], dest: vec![5, 6] },
          Op::Literal { dest: 7, value: 101 },
          Op::Literal { dest: 8, value: 1001 },
          Op::SliceWrite {
            r#type: pair.clone(),
            slice: vec![5, 6],
            index: 4,
            values: vec![7, 8],
          },
          Op::SliceRead {
            r#type: pair.clone(),
            slice: vec![5, 6],
            index: 4,
            dest: vec![9, 10],
          },
          Op::SliceLen { r#type: pair.clone(), slice: vec![5, 6], dest: 11 },
          Op::Ret { value: vec![9, 10, 11] },
        ],
      },
      // fn 11: bounds-check test `slice_bounds(len, idx, sub_start, sub_len)`
      Function {
        name: "slice_bounds".into(),
        params: vec![Type::Field; 4],
        result: Type::Field,
        registers: 12,
        is_mutable: true,
        code: vec![
          Op::Literal { dest: 4, value: 42 },
          Op::AllocSlice {
            r#type: Type::Field,
            init: vec![4],
            len: 0,
            dest: vec![5, 6],
          },
          Op::SliceSub {
            r#type: Type::Field,
            slice: vec![5, 6],
            start: 2,
            len: 3,
            dest: vec![7, 8],
          },
          Op::SliceWrite {
            r#type: Type::Field,
            slice: vec![7, 8],
            index: 1,
            values: vec![4],
          },
          Op::SliceRead {
            r#type: Type::Field,
            slice: vec![7, 8],
            index: 1,
            dest: vec![9],
          },
          Op::Ret { value: vec![9] },
        ],
      },
      // fn 12: dangling MutPtr read test (reads unallocated pointer 7)
      Function {
        name: "dangling_ram".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 5,
        is_mutable: true,
        code: vec![
          Op::Alloc { r#type: Type::Field, values: vec![0], dest: 1 },
          Op::Literal { dest: 2, value: 7 },
          Op::Read { r#type: Type::Field, pointer: 2, dest: vec![3] },
          Op::Ret { value: vec![3] },
        ],
      },
      // fn 13: enum shape check on RAM Alloc (`OptVal` tag & padding validation)
      Function {
        name: "alloc_opt".into(),
        params: vec![Type::Field, Type::Field],
        result: Type::Field,
        registers: 6,
        is_mutable: true,
        code: vec![
          Op::Alloc { r#type: opt_enum.clone(), values: vec![0, 1], dest: 2 },
          Op::Read { r#type: opt_enum.clone(), pointer: 2, dest: vec![3, 4] },
          Op::Ret { value: vec![4] },
        ],
      },
      // fn 14: SliceRead OOB + multi-word tail-forwarded Read/SliceRead
      Function {
        name: "slice_read_at".into(),
        params: vec![Type::Field, Type::Field],
        result: pair.clone(),
        registers: 8,
        is_mutable: true,
        code: vec![
          Op::Literal { dest: 2, value: 11 },
          Op::Literal { dest: 3, value: 22 },
          Op::AllocSlice {
            r#type: pair.clone(),
            init: vec![2, 3],
            len: 0,
            dest: vec![4, 5],
          },
          Op::SliceRead {
            r#type: pair.clone(),
            slice: vec![4, 5],
            index: 1,
            dest: vec![6, 7],
          },
          Op::Ret { value: vec![6, 7] },
        ],
      },
      // fn 15: dangling RAM Write test
      Function {
        name: "dangling_ram_write".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 4,
        is_mutable: true,
        code: vec![
          Op::Alloc { r#type: Type::Field, values: vec![0], dest: 1 },
          Op::Literal { dest: 2, value: 9 },
          Op::Write { r#type: Type::Field, pointer: 2, values: vec![0] },
          Op::Ret { value: vec![0] },
        ],
      },
      // fn 16: enum shape checks on Write, AllocSlice, SliceWrite, and mutable Ret
      Function {
        name: "opt_write_slice".into(),
        params: vec![Type::Field, Type::Field, Type::Field],
        result: opt_enum.clone(),
        registers: 8,
        is_mutable: true,
        code: vec![
          Op::Literal { dest: 3, value: 1 },
          Op::AllocSlice {
            r#type: opt_enum.clone(),
            init: vec![0, 1],
            len: 3,
            dest: vec![4, 5],
          },
          Op::Literal { dest: 6, value: 0 },
          Op::SliceWrite {
            r#type: opt_enum.clone(),
            slice: vec![4, 5],
            index: 6,
            values: vec![2, 1],
          },
          Op::SliceRead {
            r#type: opt_enum,
            slice: vec![4, 5],
            index: 6,
            dest: vec![6, 7],
          },
          Op::Ret { value: vec![6, 7] },
        ],
      },
    ],
    entries: vec![
      Entry {
        name: "pure_sum".into(),
        function: 1,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      },
      Entry {
        name: "counter_and_alias".into(),
        function: 3,
        inputs: vec![IoType::Field],
        output: Some(io_quad.clone()),
      },
      Entry {
        name: "sum_to_n".into(),
        function: 5,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      },
      Entry {
        name: "slice_demo".into(),
        function: 8,
        inputs: vec![IoType::Field],
        output: Some(io_quad),
      },
      Entry {
        name: "pair_slice_demo".into(),
        function: 10,
        inputs: vec![],
        output: Some(io_triple),
      },
      Entry {
        name: "slice_bounds".into(),
        function: 11,
        inputs: vec![IoType::Field; 4],
        output: Some(IoType::Field),
      },
      Entry {
        name: "dangling_ram".into(),
        function: 12,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      },
      Entry {
        name: "alloc_opt".into(),
        function: 13,
        inputs: vec![IoType::Field, IoType::Field],
        output: Some(IoType::Field),
      },
      Entry {
        name: "slice_read_at".into(),
        function: 14,
        inputs: vec![IoType::Field, IoType::Field],
        output: Some(IoType::Tuple { items: vec![IoType::Field; 2] }),
      },
      Entry {
        name: "dangling_ram_write".into(),
        function: 15,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      },
      Entry {
        name: "opt_write_slice".into(),
        function: 16,
        inputs: vec![IoType::Field; 3],
        output: None,
      },
    ],
  }
}

/// Hybrid `no_memoize = false` program combining memoized pure functions,
/// immutable ROM `Store`/`Load`, pure `SliceSub`/`SliceLen`, and mutable RAM.
pub fn hybrid_program() -> Program {
  let pair = Type::Tuple { items: vec![Type::Field, Type::Field] };
  Program {
    version: VERSION,
    modulus: GOLDILOCKS,
    no_memoize: false,
    enums: vec![],
    tables: vec![],
    maps: vec![],
    functions: vec![
      // fn 0: pure memoized fib(n)
      Function {
        name: "fib".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 8,
        is_mutable: false,
        code: vec![
          Op::Branch { tests: vec![(0, 0)], otherwise: 3 },
          Op::Literal { dest: 1, value: 0 },
          Op::Ret { value: vec![1] },
          Op::Branch { tests: vec![(0, 1)], otherwise: 6 },
          Op::Literal { dest: 2, value: 1 },
          Op::Ret { value: vec![2] },
          Op::Literal { dest: 3, value: 1 },
          Op::Binary { dest: 4, operator: Binary::Sub, left: 0, right: 3 },
          Op::Call { function: 0, args: vec![4], dest: vec![5] },
          Op::Binary { dest: 6, operator: Binary::Sub, left: 4, right: 3 },
          Op::Call { function: 0, args: vec![6], dest: vec![7] },
          Op::Binary { dest: 1, operator: Binary::Add, left: 5, right: 7 },
          Op::Ret { value: vec![1] },
        ],
      },
      // fn 1: pure memoized ROM reader
      Function {
        name: "rom_sum".into(),
        params: vec![imm_ptr(pair.clone())],
        result: Type::Field,
        registers: 4,
        is_mutable: false,
        code: vec![
          Op::Load { r#type: pair.clone(), pointer: 0, dest: vec![1, 2] },
          Op::Binary { dest: 3, operator: Binary::Add, left: 1, right: 2 },
          Op::Ret { value: vec![3] },
        ],
      },
      // fn 2: mutable entry calling pure memoized fib twice + ROM + RAM
      Function {
        name: "hybrid_main".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 10,
        is_mutable: true,
        code: vec![
          Op::Call { function: 0, args: vec![0], dest: vec![1] },
          Op::Call { function: 0, args: vec![0], dest: vec![2] },
          Op::Alloc { r#type: Type::Field, values: vec![1], dest: 3 },
          Op::Write { r#type: Type::Field, pointer: 3, values: vec![2] },
          Op::Read { r#type: Type::Field, pointer: 3, dest: vec![4] },
          Op::Store { r#type: pair, value: vec![1, 4], dest: 5 },
          Op::Call { function: 1, args: vec![5], dest: vec![6] },
          Op::Call { function: 1, args: vec![5], dest: vec![7] },
          Op::Binary { dest: 8, operator: Binary::Add, left: 6, right: 7 },
          Op::Ret { value: vec![8] },
        ],
      },
    ],
    entries: vec![Entry {
      name: "hybrid_main".into(),
      function: 2,
      inputs: vec![IoType::Field],
      output: Some(IoType::Field),
    }],
  }
}
"##;

  let build_rs = format!(
    r#"mod shared;

fn main() {{
  let out = std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
  let fixtures = std::path::PathBuf::from({fixtures:?});

  let mut_suite = shared::mut_suite_program().check().unwrap();
  std::fs::write(
    out.join("mut_suite.rs"),
    aiur_codegen::native_executor(&mut_suite, "MutSuite").unwrap(),
  )
  .unwrap();

  let hybrid = shared::hybrid_program().check().unwrap();
  std::fs::write(
    out.join("hybrid.rs"),
    aiur_codegen::native_executor(&hybrid, "HybridSuite").unwrap(),
  )
  .unwrap();

  for (file, name, out_file) in [
    ("ixcc_fbip_list.ixa", "IxccFbipList", "ixcc_fbip_list.rs"),
    ("ixcc_fbip_array.ixa", "IxccFbipArray", "ixcc_fbip_array.rs"),
  ] {{
    let path = fixtures.join(file);
    println!("cargo:rerun-if-changed={{}}", path.display());
    let bytes = std::fs::read(&path).expect("read fixture");
    let pkg = aiur::artifact::Package::decode(&bytes).expect("decode fixture");
    let checked = pkg.program.check().expect("check fixture");
    let src = aiur_codegen::native_executor(&checked, name).expect("codegen");
    std::fs::write(out.join(out_file), src).unwrap();
  }}
}}
"#,
    fixtures = fixtures_dir.display().to_string(),
  );

  let main_rs = format!(
    r##"mod shared;

// Intentionally compiled WITHOUT `#[allow(warnings)]` under `RUSTFLAGS="-D warnings"`
// to verify generated code itself emits zero warnings!
mod gen_mut_suite {{
  include!(concat!(env!("OUT_DIR"), "/mut_suite.rs"));
}}
mod gen_hybrid {{
  include!(concat!(env!("OUT_DIR"), "/hybrid.rs"));
}}
mod gen_fbip_list {{
  include!(concat!(env!("OUT_DIR"), "/ixcc_fbip_list.rs"));
}}
mod gen_fbip_array {{
  include!(concat!(env!("OUT_DIR"), "/ixcc_fbip_array.rs"));
}}

use aiur::artifact::Package;
use aiur::bytecode::Type;
use aiur::field::{{FieldBackend, NativeField}};
use aiur::hints::HintChannels;
use aiur::native::{{Kernel, outcome_diff, record_diff, record_digest}};
#[cfg(feature = "stark")]
use aiur::trace::stark::{{MutableStarkBackend, Parameters}};
use gen_fbip_array::IxccFbipArray;
use gen_fbip_list::IxccFbipList;
use gen_hybrid::HybridSuite;
use gen_mut_suite::MutSuite;
use multi_stark::p3_goldilocks::Goldilocks;
use std::path::PathBuf;

#[cfg(feature = "stark")]
fn fast_stark_params() -> Parameters {{
  Parameters {{
    log_blowup: 2,
    num_queries: 16,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 0,
  }}
}}

fn ixcc_mutable_prim_hints<B: FieldBackend<Word = u64>>(
  fd: B,
) -> HintChannels<B::Element> {{
  let pair = Type::Tuple {{ items: vec![Type::Field; 2] }};
  let triple = Type::Tuple {{ items: vec![Type::Field; 3] }};
  let quad = Type::Tuple {{ items: vec![Type::Field; 4] }};
  let quint = Type::Tuple {{ items: vec![Type::Field; 5] }};
  let oct = Type::Tuple {{ items: vec![Type::Field; 8] }};
  let mut channels = HintChannels::new();
  channels
    .insert_fixed::<1, 2>("prim.range16", Type::Field, pair.clone(), move |[x]| {{
      let x = fd.to_u64(x);
      Ok([fd.from_u64(x & 0xff), fd.from_u64((x >> 8) & 0xff)])
    }})
    .unwrap();
  channels
    .insert_fixed::<1, 2>("prim.split16", Type::Field, pair.clone(), move |[x]| {{
      let x = fd.to_u64(x);
      Ok([fd.from_u64(x & 0xffff), fd.from_u64((x >> 16) & 0xffff)])
    }})
    .unwrap();
  channels
    .insert_fixed::<1, 4>("prim.range31", Type::Field, quad.clone(), move |[x]| {{
      let x = fd.to_u64(x);
      Ok([
        fd.from_u64(x & 0xff),
        fd.from_u64((x >> 8) & 0xff),
        fd.from_u64((x >> 16) & 0xff),
        fd.from_u64((x >> 24) & 0x7f),
      ])
    }})
    .unwrap();
  channels
    .insert_fixed::<1, 4>("prim.range32", Type::Field, quad.clone(), move |[x]| {{
      let x = fd.to_u64(x);
      Ok([
        fd.from_u64(x & 0xff),
        fd.from_u64((x >> 8) & 0xff),
        fd.from_u64((x >> 16) & 0xff),
        fd.from_u64((x >> 24) & 0xff),
      ])
    }})
    .unwrap();
  channels
    .insert_fixed::<2, 2>("prim.sub31", pair.clone(), pair.clone(), move |[a, b]| {{
      let (a, b) = (fd.to_u64(a), fd.to_u64(b));
      if a < b {{
        Ok([fd.one(), fd.from_u64(b - a - 1)])
      }} else {{
        Ok([fd.zero(), fd.from_u64(a - b)])
      }}
    }})
    .unwrap();
  channels
    .insert_fixed::<2, 2>("prim.blt31", pair.clone(), pair.clone(), move |[a, b]| {{
      let (a, b) = (fd.to_u64(a), fd.to_u64(b));
      if a < b {{
        Ok([fd.one(), fd.from_u64(b - a - 1)])
      }} else {{
        Ok([fd.zero(), fd.from_u64(a - b)])
      }}
    }})
    .unwrap();
  channels
    .insert_fixed::<1, 2>(
      "prim.u64_of_field",
      Type::Field,
      pair.clone(),
      move |[x]| {{
        let x = fd.to_u64(x);
        Ok([
          fd.from_u64(x & 0xffff_ffff),
          fd.from_u64((x >> 32) & 0x7fff_ffff),
        ])
      }},
    )
    .unwrap();
  channels
    .insert_fixed::<4, 4>(
      "prim.u64_add_c",
      quad.clone(),
      quad.clone(),
      move |[al, ah, bl, bh]| {{
        let (al, ah, bl, bh) = (
          u128::from(fd.to_u64(al)),
          u128::from(fd.to_u64(ah)),
          u128::from(fd.to_u64(bl)),
          u128::from(fd.to_u64(bh)),
        );
        let s0 = al + bl;
        let r_lo = (s0 & 0xffff_ffff) as u64;
        let c_lo = (s0 >> 32) as u64;
        let s1 = ah + bh + u128::from(c_lo);
        let r_hi = (s1 & 0xffff_ffff) as u64;
        let c_hi = (s1 >> 32) as u64;
        Ok([fd.from_u64(r_lo), fd.from_u64(c_lo), fd.from_u64(r_hi), fd.from_u64(c_hi)])
      }},
    )
    .unwrap();
  channels
    .insert_fixed::<4, 4>(
      "prim.u64_sub_b",
      quad.clone(),
      quad.clone(),
      move |[al, ah, bl, bh]| {{
        let (al, ah, bl, bh) = (
          u128::from(fd.to_u64(al)),
          u128::from(fd.to_u64(ah)),
          u128::from(fd.to_u64(bl)),
          u128::from(fd.to_u64(bh)),
        );
        let br0: u128 = u128::from(al < bl);
        let r_lo = (al + (br0 << 32) - bl) as u64;
        let br1: u128 = u128::from(ah < bh + br0);
        let r_hi = (ah + (br1 << 32) - (bh + br0)) as u64;
        Ok([fd.from_u64(r_lo), fd.from_u64(br0 as u64), fd.from_u64(r_hi), fd.from_u64(br1 as u64)])
      }},
    )
    .unwrap();
  channels
    .insert_fixed::<4, 4>(
      "prim.u64_mul_w",
      quad.clone(),
      quad.clone(),
      move |[al, ah, bl, bh]| {{
        let (al, ah, bl, bh) = (
          u128::from(fd.to_u64(al)),
          u128::from(fd.to_u64(ah)),
          u128::from(fd.to_u64(bl)),
          u128::from(fd.to_u64(bh)),
        );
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
        Ok([fd.from_u64(r_lo), fd.from_u64(k1 as u64), fd.from_u64(r_hi), fd.from_u64(k2 as u64)])
      }},
    )
    .unwrap();
  channels
    .insert_fixed::<4, 4>(
      "prim.u64_divmod",
      quad.clone(),
      quad.clone(),
      move |[al, ah, bl, bh]| {{
        let (al_u, ah_u, bl_u, bh_u) = (
          fd.to_u64(al),
          fd.to_u64(ah),
          fd.to_u64(bl),
          fd.to_u64(bh),
        );
        let a = u128::from(al_u) + (u128::from(ah_u) << 32);
        let b = u128::from(bl_u) + (u128::from(bh_u) << 32);
        if b == 0 {{
          Ok([fd.zero(), fd.zero(), al, ah])
        }} else {{
          let q = a / b;
          let r = a % b;
          Ok([
            fd.from_u64((q & 0xffff_ffff) as u64),
            fd.from_u64((q >> 32) as u64),
            fd.from_u64((r & 0xffff_ffff) as u64),
            fd.from_u64((r >> 32) as u64),
          ])
        }}
      }},
    )
    .unwrap();
  channels
    .insert_fixed::<2, 4>("prim.u8_bitops", pair.clone(), quad, move |[a, b]| {{
      let (a, b) = (fd.to_u64(a), fd.to_u64(b));
      Ok([
        fd.from_u64(a & 0xf),
        fd.from_u64((a >> 4) & 0xf),
        fd.from_u64(b & 0xf),
        fd.from_u64((b >> 4) & 0xf),
      ])
    }})
    .unwrap();
  channels
    .insert_fixed::<2, 8>("prim.u32_bitops", pair, oct, move |[a, b]| {{
      let (a, b) = (fd.to_u64(a), fd.to_u64(b));
      Ok([
        fd.from_u64(a & 0xff),
        fd.from_u64((a >> 8) & 0xff),
        fd.from_u64((a >> 16) & 0xff),
        fd.from_u64((a >> 24) & 0xff),
        fd.from_u64(b & 0xff),
        fd.from_u64((b >> 8) & 0xff),
        fd.from_u64((b >> 16) & 0xff),
        fd.from_u64((b >> 24) & 0xff),
      ])
    }})
    .unwrap();
  channels
    .insert_fixed::<1, 1>("prim.u64_pow2", Type::Field, Type::Field, move |[k]| {{
      Ok([fd.from_u64(u64::from(fd.to_u64(k) >= 32))])
    }})
    .unwrap();
  channels
    .insert_fixed::<3, 5>(
      "prim.u64_shr_k",
      triple.clone(),
      quint.clone(),
      move |[al, ah, k]| {{
        let (al, ah, k) = (fd.to_u64(al), fd.to_u64(ah), fd.to_u64(k));
        let out = if k < 32 {{
          let p = 1u64 << k;
          [0, al / p, al % p, ah / p, ah % p]
        }} else {{
          let m = (k - 32) % 32;
          let p = 1u64 << m;
          [1, 0, 0, ah / p, ah % p]
        }};
        Ok(out.map(|v| fd.from_u64(v)))
      }},
    )
    .unwrap();
  channels
    .insert_fixed::<3, 5>(
      "prim.u64_shl_k",
      triple,
      quint,
      move |[al, ah, k]| {{
        let (al, ah, k) = (fd.to_u64(al), fd.to_u64(ah), fd.to_u64(k));
        let out = if k < 32 {{
          if k == 0 {{
            [0, al, 0, ah, 0]
          }} else {{
            let pc = 1u64 << (32 - k);
            [0, al % pc, al / pc, ah % pc, ah / pc]
          }}
        }} else {{
          let m = (k - 32) % 32;
          if m == 0 {{
            [1, al, 0, 0, 0]
          }} else {{
            let pc = 1u64 << (32 - m);
            [1, al % pc, al / pc, 0, 0]
          }}
        }};
        Ok(out.map(|v| fd.from_u64(v)))
      }},
    )
    .unwrap();
  channels
    .insert_fixed::<1, 1>("prim.u32_ge64", Type::Field, Type::Field, move |[b]| {{
      Ok([fd.from_u64(u64::from(fd.to_u64(b) >= 64))])
    }})
    .unwrap();
  channels
}}

fn check_mut_suite<B: FieldBackend<Word = u64>, K: Kernel>(
  checked: &aiur::bytecode::CheckedProgram<B>,
  fd: B,
) {{
  let f = |v: u64| fd.from_u64(v);
  let hints = checked.prepare_hints(&[]).unwrap();
  let native = hints.bind_native::<K>().unwrap();

  let ok_cases: &[(&str, Vec<u64>, Vec<u64>)] = &[
    ("pure_sum", vec![6], vec![21]),
    ("counter_and_alias", vec![41], vec![1, 0, 42, 1]),
    ("sum_to_n", vec![5], vec![15]),
    ("slice_demo", vec![5], vec![0, 3, 2, 690]),
    ("pair_slice_demo", vec![], vec![101, 1001, 4]),
    ("slice_bounds", vec![4, 1, 1, 2], vec![42]),
    ("alloc_opt", vec![0, 0], vec![0]),
    ("alloc_opt", vec![1, 77], vec![77]),
    ("slice_read_at", vec![3, 2], vec![11, 22]),
    ("opt_write_slice", vec![0, 0, 1], vec![1, 0]),
  ];
  for (entry, raw_args, expected) in ok_cases {{
    let args: Vec<B::Element> = raw_args.iter().map(|&x| f(x)).collect();
    let interp = hints.execute(entry, args.clone()).unwrap();
    let gen_rec = native.execute(entry, args.clone()).unwrap();
    let exp_elems: Vec<B::Element> = expected.iter().map(|&x| f(x)).collect();
    assert_eq!(gen_rec.output, exp_elems, "{{entry}}({{raw_args:?}})");
    record_diff(&interp, &gen_rec)
      .unwrap_or_else(|e| panic!("{{entry}}({{raw_args:?}}): {{e}}"));
    assert_eq!(record_digest(&interp), record_digest(&gen_rec));
    // Verify zero function QueryTables allocated under no_memoize!
    assert_eq!(
      gen_rec.queries.allocated_table_count(),
      checked.program().maps.len(),
      "{{entry}}: must allocate QueryTables only for static maps"
    );
    // Also check `CheckedProgram::execute_native` convenience wrapper on first case.
    if *entry == "slice_demo" {{
      let direct = checked.execute_native::<K>(entry, args).unwrap();
      record_diff(&interp, &direct).unwrap();
    }}
  }}

  // Pure no_memoize entry leaves final_clock == 0 and ram empty.
  let pure_rec = native.execute("pure_sum", vec![f(5)]).unwrap();
  assert_eq!(pure_rec.final_clock, 0);
  assert!(pure_rec.ram.is_empty());
  assert_eq!(pure_rec.mutable_queries.table(1).unwrap().len(), 6);
  assert_eq!(pure_rec.mutable_queries.table(0).unwrap().len(), 5);

  // Error parity checks: every failure must match (function, pc, message) bit-for-bit!
  let err_cases: &[(&str, Vec<u64>, &str)] = &[
    // SliceSub OOB
    ("slice_bounds", vec![3, 0, 2, 2], "out of bounds"),
    ("slice_bounds", vec![3, 0, 4, 0], "out of bounds"),
    // SliceWrite OOB on empty sub-slice & index == len
    ("slice_bounds", vec![3, 0, 3, 0], "out of bounds"),
    ("slice_bounds", vec![3, 2, 1, 2], "out of bounds"),
    // AllocSlice 48-bit bound
    ("slice_bounds", vec![1u64 << 48, 0, 0, 0], "48-bit"),
    // Dangling RAM pointer read & write
    ("dangling_ram", vec![9], "dangling mutable pointer"),
    ("dangling_ram_write", vec![9], "dangling mutable pointer"),
    // SliceRead OOB (index == len & empty slice)
    ("slice_read_at", vec![3, 3], "out of bounds"),
    ("slice_read_at", vec![0, 0], "out of bounds"),
    // Invalid enum tag & non-zero enum padding on Alloc, AllocSlice, SliceWrite
    ("alloc_opt", vec![2, 0], "invalid enum tag"),
    ("alloc_opt", vec![0, 1], "nonzero enum padding"),
    ("opt_write_slice", vec![2, 0, 0], "invalid enum tag"),
    ("opt_write_slice", vec![0, 1, 0], "nonzero enum padding"),
    ("opt_write_slice", vec![1, 5, 0], "nonzero enum padding"),
    ("opt_write_slice", vec![1, 5, 2], "invalid enum tag"),
  ];
  for (entry, raw_args, substr) in err_cases {{
    let args: Vec<B::Element> = raw_args.iter().map(|&x| f(x)).collect();
    let interp = hints.execute(entry, args.clone());
    let gen_res = native.execute(entry, args);
    let err = gen_res.as_ref().expect_err(&format!("expected error for {{entry}}({{raw_args:?}})"));
    assert!(
      err.message.contains(substr),
      "{{entry}}({{raw_args:?}}): expected '{{substr}}', got '{{}}'",
      err.message
    );
    outcome_diff(&interp, &gen_res)
      .unwrap_or_else(|e| panic!("{{entry}}({{raw_args:?}}): {{e}}"));
  }}
}}

fn check_hybrid<B: FieldBackend<Word = u64>, K: Kernel>(
  checked: &aiur::bytecode::CheckedProgram<B>,
  fd: B,
) {{
  let hints = checked.prepare_hints(&[]).unwrap();
  let native = hints.bind_native::<K>().unwrap();
  for n in [0u64, 1, 7, 12] {{
    let args = vec![fd.from_u64(n)];
    let interp = hints.execute("hybrid_main", args.clone()).unwrap();
    let gen_rec = native.execute("hybrid_main", args).unwrap();
    record_diff(&interp, &gen_rec)
      .unwrap_or_else(|e| panic!("hybrid_main({{n}}): {{e}}"));
    assert_eq!(record_digest(&interp), record_digest(&gen_rec));
    // Verify pure fib was memoized in QueryMap while mutable hybrid_main was in MutableQueryLog!
    assert!(gen_rec.queries.callable_rows(0).unwrap() > 0);
    assert_eq!(gen_rec.mutable_queries.table(2).unwrap().len(), 1);
    assert_eq!(gen_rec.memory.len(), 1);
    assert_eq!(gen_rec.ram.total_cells(), 1);
  }}
}}

fn check_fbip_fixture<B: FieldBackend<Word = u64>, K: Kernel>(
  fixtures: &PathBuf,
  file: &str,
  cases: &[(&str, u64, u64, usize)],
  check_field: impl Fn(aiur::Program) -> aiur::bytecode::CheckedProgram<B>,
) {{
  let bytes = std::fs::read(fixtures.join(file)).unwrap();
  let pkg = Package::decode(&bytes).unwrap();
  let checked = check_field(pkg.program);
  let fd = checked.field();
  let channels = ixcc_mutable_prim_hints(fd);
  let hints = checked.prepare_hint_channels(&[], &channels).unwrap();
  let native = hints.bind_native::<K>().unwrap();

  for &(entry, n, expected_out, expected_cells) in cases {{
    let args = vec![fd.from_u64(n)];
    let interp = hints.execute(entry, args.clone()).unwrap();
    let gen_rec = native.execute(entry, args).unwrap();
    assert_eq!(gen_rec.output, vec![fd.from_u64(expected_out)], "{{file}} {{entry}}({{n}})");
    assert_eq!(gen_rec.ram.total_cells(), expected_cells, "{{file}} {{entry}}({{n}}) cells");
    assert_eq!(gen_rec.memory.len(), 0);
    assert_eq!(
      gen_rec.queries.allocated_table_count(),
      checked.program().maps.len()
    );
    record_diff(&interp, &gen_rec)
      .unwrap_or_else(|e| panic!("{{file}} {{entry}}({{n}}): {{e}}"));
    assert_eq!(record_digest(&interp), record_digest(&gen_rec));
  }}
}}

fn main() {{
  let fixtures = PathBuf::from({fixtures:?});

  // 1. MutSuite on PrimeField AND NativeField<Goldilocks>.
  let mut_pf = shared::mut_suite_program().check().unwrap();
  check_mut_suite::<_, MutSuite>(&mut_pf, mut_pf.field());
  let mut_gl = shared::mut_suite_program().check_field::<Goldilocks>().unwrap();
  check_mut_suite::<_, MutSuite>(&mut_gl, NativeField::<Goldilocks>::new());

  // 2. HybridSuite on PrimeField AND NativeField<Goldilocks>.
  let hyb_pf = shared::hybrid_program().check().unwrap();
  check_hybrid::<_, HybridSuite>(&hyb_pf, hyb_pf.field());
  let hyb_gl = shared::hybrid_program().check_field::<Goldilocks>().unwrap();
  check_hybrid::<_, HybridSuite>(&hyb_gl, NativeField::<Goldilocks>::new());

  // 3. Real Lean-exported ixcc_fbip_list.ixa (PrimeField + Goldilocks).
  let list_cases = [
    ("main0", 5u64, 20u64, 5usize),
    ("main0", 8u64, 44u64, 8usize),
    ("main1", 5u64, 35u64, 10usize),
    ("main1", 8u64, 80u64, 16usize),
  ];
  check_fbip_fixture::<_, IxccFbipList>(
    &fixtures,
    "ixcc_fbip_list.ixa",
    &list_cases,
    |p| p.check().unwrap(),
  );
  check_fbip_fixture::<_, IxccFbipList>(
    &fixtures,
    "ixcc_fbip_list.ixa",
    &list_cases,
    |p| p.check_field::<Goldilocks>().unwrap(),
  );

  // 4. Real Lean-exported ixcc_fbip_array.ixa (PrimeField + Goldilocks).
  let array_cases = [
    ("main0", 0u64, 0u64, 0usize),
    ("main0", 1u64, 8_127_964_987_469_403_345u64, 5usize),
    ("main0", 4u64, 1_944_323_620_504_734_340u64, 5usize),
    ("main0", 6u64, 425_461_055_186_793_640u64, 13usize),
    ("main1", 0u64, 0u64, 0usize),
    ("main1", 1u64, 2_230_704_212_436_683_194u64, 7usize),
    ("main1", 4u64, 2_106_795_716_588_200_736u64, 10usize),
    ("main1", 6u64, 7_181_229_119_152_895_928u64, 20usize),
  ];
  check_fbip_fixture::<_, IxccFbipArray>(
    &fixtures,
    "ixcc_fbip_array.ixa",
    &array_cases,
    |p| p.check().unwrap(),
  );
  check_fbip_fixture::<_, IxccFbipArray>(
    &fixtures,
    "ixcc_fbip_array.ixa",
    &array_cases,
    |p| p.check_field::<Goldilocks>().unwrap(),
  );

  // 5. Prove & verify codegen-produced Execution with MutableStarkBackend!
  #[cfg(feature = "stark")]
  {{
    // 5a. Prove MutSuite (`slice_demo`, `pair_slice_demo`, `sum_to_n`, `pure_sum`)
    let backend =
      MutableStarkBackend::new_below_floor(&mut_pf, fast_stark_params()).unwrap();
    for (entry, args) in [
      ("pure_sum", vec![5u64]),
      ("counter_and_alias", vec![41u64]),
      ("sum_to_n", vec![5u64]),
      ("slice_demo", vec![5u64]),
      ("pair_slice_demo", vec![]),
    ] {{
      let rec = mut_pf.execute_native::<MutSuite>(entry, args.clone()).unwrap();
      let proof = backend.prove(entry, &args, &rec).unwrap();
      backend
        .verify(entry, &args, &rec.output, rec.final_clock, &proof)
        .unwrap_or_else(|e| panic!("STARK verify failed for MutSuite::{{entry}}: {{e}}"));
      let mut wrong_out = rec.output.clone();
      wrong_out[0] ^= 1;
      assert!(
        backend
          .verify(entry, &args, &wrong_out, rec.final_clock, &proof)
          .is_err(),
        "tampered output must fail STARK verification for {{entry}}"
      );
      if rec.final_clock > 0 {{
        assert!(
          backend
            .verify(entry, &args, &rec.output, rec.final_clock + 1, &proof)
            .is_err(),
          "tampered final_clock must fail STARK verification for {{entry}}"
        );
      }}
    }}

    // 5b. Prove codegen-produced Execution of real Lean-exported ixcc_fbip_list.ixa
    {{
      let bytes = std::fs::read(fixtures.join("ixcc_fbip_list.ixa")).unwrap();
      let checked = Package::decode(&bytes).unwrap().program.check().unwrap();
      let hints = checked
        .prepare_hint_channels(&[], &ixcc_mutable_prim_hints(checked.field()))
        .unwrap();
      let native = hints.bind_native::<IxccFbipList>().unwrap();
      let backend =
        MutableStarkBackend::new_below_floor(&checked, fast_stark_params()).unwrap();
      for (entry, n, expected_out) in [("main0", 5u64, 20u64), ("main1", 5u64, 35u64)] {{
        let rec = native.execute(entry, vec![n]).unwrap();
        assert_eq!(rec.output, vec![expected_out]);
        let proof = backend.prove(entry, &[n], &rec).unwrap();
        backend
          .verify(entry, &[n], &[expected_out], rec.final_clock, &proof)
          .unwrap();
        assert!(
          backend
            .verify(entry, &[n], &[expected_out ^ 1], rec.final_clock, &proof)
            .is_err()
        );
      }}
    }}

    // 5c. Prove codegen-produced Execution of real Lean-exported ixcc_fbip_array.ixa
    {{
      let bytes = std::fs::read(fixtures.join("ixcc_fbip_array.ixa")).unwrap();
      let checked = Package::decode(&bytes).unwrap().program.check().unwrap();
      let hints = checked
        .prepare_hint_channels(&[], &ixcc_mutable_prim_hints(checked.field()))
        .unwrap();
      let native = hints.bind_native::<IxccFbipArray>().unwrap();
      let backend =
        MutableStarkBackend::new_below_floor(&checked, fast_stark_params()).unwrap();
      for (entry, n, expected_out) in [
        ("main0", 4u64, 1_944_323_620_504_734_340u64),
        ("main1", 4u64, 2_106_795_716_588_200_736u64),
      ] {{
        let rec = native.execute(entry, vec![n]).unwrap();
        assert_eq!(rec.output, vec![expected_out]);
        let proof = backend.prove(entry, &[n], &rec).unwrap();
        backend
          .verify(entry, &[n], &[expected_out], rec.final_clock, &proof)
          .unwrap();
        assert!(
          backend
            .verify(entry, &[n], &[expected_out ^ 1], rec.final_clock, &proof)
            .is_err()
        );
      }}
    }}
  }}
}}
"##,
    fixtures = fixtures_dir.display().to_string(),
  );

  write_if_changed(&gen_root.join("Cargo.toml"), &cargo_toml);
  write_if_changed(&gen_root.join("shared.rs"), shared_programs);
  write_if_changed(&gen_root.join("build.rs"), &build_rs);
  write_if_changed(&gen_root.join("src/shared.rs"), shared_programs);
  write_if_changed(&gen_root.join("src/main.rs"), &main_rs);

  let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
  let mut cmd = Command::new(&cargo);
  cmd
    .arg("run")
    .arg("--offline")
    .arg("--manifest-path")
    .arg(gen_root.join("Cargo.toml"));
  if cfg!(feature = "stark") {
    cmd.arg("--features").arg("stark");
  }
  let output = cmd
    .env("CARGO_TARGET_DIR", gen_root.join("target"))
    .env("RUSTFLAGS", "-D warnings")
    .output()
    .expect("spawn cargo run on generated mutable codegen crate");

  assert!(
    output.status.success(),
    "generated mutable codegen crate failed (status {:?})\n--- stdout ---\n{}\n--- stderr ---\n{}",
    output.status,
    String::from_utf8_lossy(&output.stdout),
    String::from_utf8_lossy(&output.stderr),
  );
}

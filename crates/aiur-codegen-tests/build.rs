//! Generates the native executors of `tests/fixtures/{coverage,heights}.json`
//! into `$OUT_DIR/{coverage,heights}.rs` and of the depth fixture
//! (`crates/aiur/tests/fixtures/depth.ixa`) into `$OUT_DIR/depth.rs`.
fn main() {
  let out = std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap());

  for (name, executor) in
    [("coverage", "Coverage"), ("heights", "Heights"), ("ptreq", "PtrEq")]
  {
    let fixture = format!("tests/fixtures/{name}.json");
    println!("cargo:rerun-if-changed={fixture}");
    let bytes = std::fs::read(&fixture).expect("the fixture reads");
    let program: aiur::Program =
      serde_json::from_slice(&bytes).expect("the fixture parses");
    let program = program.check().expect("the fixture checks");
    let source = aiur_codegen::native_executor(&program, executor)
      .expect("the fixture generates");
    std::fs::write(out.join(format!("{name}.rs")), source).unwrap();
  }

  let fixture = "../aiur/tests/fixtures/depth.ixa";
  println!("cargo:rerun-if-changed={fixture}");
  let bytes = std::fs::read(fixture).expect("the depth fixture reads");
  let package =
    aiur::artifact::Package::decode(&bytes).expect("the depth fixture parses");
  let program = package.program.check().expect("the depth fixture checks");
  let source = aiur_codegen::native_executor(&program, "Depth")
    .expect("the depth fixture generates");
  std::fs::write(out.join("depth.rs"), source).unwrap();

  // Synthetic 68-function call chain exercising submodule-chunked codegen
  // (>= 64 functions) through full rustc compilation and execution.
  let n = 68usize;
  let mut functions = Vec::with_capacity(n);
  for i in 0..n {
    let code = if i + 1 < n {
      vec![
        aiur::bytecode::Instruction::Call {
          function: i + 1,
          args: vec![0],
          dest: vec![1],
        },
        aiur::bytecode::Instruction::Literal { dest: 2, value: 1 },
        aiur::bytecode::Instruction::Binary {
          operator: aiur::bytecode::Binary::Add,
          dest: 3,
          left: 1,
          right: 2,
        },
        aiur::bytecode::Instruction::Ret { value: vec![3] },
      ]
    } else {
      vec![aiur::bytecode::Instruction::Ret { value: vec![0] }]
    };
    functions.push(aiur::bytecode::Function {
      name: format!("fn_{i}"),
      params: vec![aiur::bytecode::Type::Field],
      result: aiur::bytecode::Type::Field,
      registers: 4,
      code,
    });
  }
  let chunked = aiur::Program {
    version: aiur::bytecode::VERSION,
    modulus: 0xffff_ffff_0000_0001,
    functions,
    enums: vec![],
    tables: vec![],
    maps: vec![],
    entries: vec![aiur::bytecode::Entry {
      name: "chain".into(),
      function: 0,
      inputs: vec![aiur::value::IoType::Field],
      output: Some(aiur::value::IoType::Field),
    }],
  }
  .check()
  .expect("chunked fixture checks");
  let source = aiur_codegen::native_executor(&chunked, "Chunked")
    .expect("chunked fixture generates");
  std::fs::write(out.join("chunked.rs"), source).unwrap();
}

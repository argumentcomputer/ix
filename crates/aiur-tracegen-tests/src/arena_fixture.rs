// Minimal program and trace artifact reading one value (`ixvm.io.read`) and
// a pair (`ixvm.io.read2`) from device advice arenas.
use aiur::{
  bytecode::{
    CheckedProgram, Entry, Function, Instruction, Program, Type, VERSION,
  },
  trace::{
    Action, Chip, ChipDepth, ColumnWrite, FunctionPlan, Polynomial,
    PopulationStep, TraceArtifact,
  },
  value::IoType,
};

pub const GOLDILOCKS_MODULUS: u64 = 0xffff_ffff_0000_0001;

pub fn build() -> (CheckedProgram, TraceArtifact) {
  let pair = Type::Tuple { items: vec![Type::Field, Type::Field] };
  let program = Program {
    version: VERSION,
    modulus: GOLDILOCKS_MODULUS,
    no_memoize: false,
    functions: vec![Function {
      name: "root".into(),
      params: vec![Type::Field, Type::Field],
      result: Type::Field,
      registers: 6,
      is_mutable: false,
      code: vec![
        Instruction::Hint {
          channel: "ixvm.io.read".into(),
          r#type: Type::Field,
          key_type: pair.clone(),
          key: vec![0, 1],
          dest: vec![2],
        },
        Instruction::Hint {
          channel: "ixvm.io.read2".into(),
          r#type: pair.clone(),
          key_type: pair.clone(),
          key: vec![0, 1],
          dest: vec![3, 4],
        },
        Instruction::Literal { dest: 5, value: 0 },
        Instruction::Ret { value: vec![5] },
      ],
    }],
    enums: vec![],
    tables: vec![],
    maps: vec![],
    entries: vec![Entry {
      name: "root".into(),
      function: 0,
      inputs: vec![IoType::Field, IoType::Field],
      output: Some(IoType::Field),
    }],
  };
  let active = Polynomial::Var(6);
  let inactive =
    Polynomial::Sub(Box::new([Polynomial::Const(1), active.clone()]));
  let artifact = TraceArtifact {
    version: 3,
    modulus: GOLDILOCKS_MODULUS,
    limbs: vec![],
    functions: vec![FunctionPlan {
      name: "root".into(),
      chip: "root".into(),
      witnesses: 6,
      inputs: vec![0, 1],
      output: vec![5],
      steps: vec![
        PopulationStep {
          guard: Polynomial::Const(1),
          action: Action::Hint {
            channel: "ixvm.io.read".into(),
            instruction: 0,
            r#type: Type::Field,
            key_type: pair.clone(),
            key: vec![Polynomial::Var(0), Polynomial::Var(1)],
            dest: vec![2],
          },
        },
        PopulationStep {
          guard: Polynomial::Const(1),
          action: Action::Hint {
            channel: "ixvm.io.read2".into(),
            instruction: 1,
            r#type: pair.clone(),
            key_type: pair,
            key: vec![Polynomial::Var(0), Polynomial::Var(1)],
            dest: vec![3, 4],
          },
        },
      ],
      writes: (0..6)
        .map(|i| ColumnWrite {
          column: i,
          source: i,
          guard: Polynomial::Const(1),
        })
        .collect(),
    }],
    chips: vec![Chip {
      name: "root".into(),
      width: 7,
      activation: 6,
      inputs: vec![0, 1],
      output: vec![Polynomial::Var(5)],
      constraints: vec![Polynomial::Mul(Box::new([active, inactive]))],
      sends: vec![],
      memory: vec![],
      depth: ChipDepth::default(),
    }],
    groups: vec![],
    vectorized: vec![],
  };
  (program.check().expect("arena fixture checks"), artifact)
}

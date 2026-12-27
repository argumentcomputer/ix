//! Real Multi-STARK offline-RAM backend for mutable Aiur functions and
//! mutable pointers (`MutPtr<T>`).
//!
//! Compiles a validated [`CheckedProgram`] (containing mutable functions,
//! pure memoized functions, immutable ROM `Ptr<T>`, fixed tables, and mutable
//! RAM `MutPtr<T>`) directly into a `multi_stark::system::System` over
//! [`GoldilocksBlake3V6Config`]:
//! - **Pure function chips**: memoized receive lookup with free multiplicity
//!   `Lookup::pull(mult_col, [CALL, fn_id, args..., output...])` and
//!   `(1 - active) * mult_col = 0`.
//! - **Mutable function chips**: fixed receive multiplicity `active` (NO free
//!   multiplicity column!) `Lookup::pull(active, [CALL, fn_id, t_in, args...,
//!   t_out, output...])` with `active * (active - 1) = 0`, mandatory entry
//!   clock bump `t_0 = t_in + 1`, chronological timestamp threading across
//!   branches/joins and mutable subcalls, and 48-bit `RANGE16` timestamp-gap
//!   proofs on every `Read` and `Write`.
//! - **`<ALLOC:w>` chip** (`[active, addr]`): contiguous zero-based fresh
//!   address supplier with `Lookup::push(active, [ALLOC, w, addr])`.
//! - **`<RAM_FINAL:w>` chip** (`[active, addr, last_ts, payload...]`): drains
//!   every live cell's final state with `Lookup::pull(active, [RAM, w, addr,
//!   last_ts, payload...])`.
//! - **`<RANGE16>` fixed preprocessed chip** (height `2^16 = 65536`): proves
//!   every 16-bit timestamp-difference limb lies in `[0, 65536)`.
//! - **`<ROM:w>` scalar chips** (when immutable `Store`/`Load` are present) and
//!   fixed table chips (when static `Map`s are present).
use super::{
  ALLOC, CALL, Parameters, Proof, RAM, RANGE16, ROM, SLICE_INIT, WitnessField,
  build_system_with_fri, check_system_shape, constant, main_var,
};
use crate::{
  Execution,
  bytecode::{Binary, CheckedProgram, Function, Instruction},
  field::{FieldBackend, NativeField, PrimeField},
  ram::{RamBucket, RamOpKind},
};
use multi_stark::{
  expr::Expr,
  lookup::Lookup,
  p3_field::{PrimeCharacteristicRing, PrimeField64},
  p3_matrix::{Matrix, dense::RowMajorMatrix},
  system::{CircuitInputs, ProverKey, System, SystemWitness},
  types::{GoldilocksBlake3V6Config, Val},
};
use rustc_hash::FxHashMap;

/// Height of the fixed `<RANGE16>` preprocessed lookup table (`2^16`).
pub const RANGE16_HEIGHT: usize = 1 << 16;

/// Maximum logical timestamp difference supported by 3×16-bit `RANGE16` limbs.
const MAX_TS_DELTA_EXCLUSIVE: u64 = 1u64 << 48;

/// Physical columns allocated for one `Alloc` site inside a mutable function chip.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AllocSiteLayout {
  pub pc: usize,
  pub width: usize,
  pub enable_col: usize,
  pub addr_col: usize,
  pub ts_next_col: usize,
}

/// Physical columns allocated for one `Read` site inside a mutable function chip.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReadSiteLayout {
  pub pc: usize,
  pub width: usize,
  pub enable_col: usize,
  pub value_cols: Vec<usize>,
  pub t_prev_col: usize,
  pub limb_cols: [usize; 3],
  pub ts_next_col: usize,
}

/// Physical columns allocated for one `Write` site inside a mutable function chip.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WriteSiteLayout {
  pub pc: usize,
  pub width: usize,
  pub enable_col: usize,
  pub old_value_cols: Vec<usize>,
  pub t_prev_col: usize,
  pub limb_cols: [usize; 3],
  pub ts_next_col: usize,
}

/// Physical columns allocated for one `AllocSlice` site inside a mutable function chip.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AllocSliceSiteLayout {
  pub pc: usize,
  pub width: usize,
  pub enable_col: usize,
  pub is_zero_len_col: usize,
  pub non_empty_col: usize,
  pub inv_len_col: usize,
  pub base_col: usize,
  pub t_after_col: usize,
}

/// Physical columns allocated for one `SliceRead` site inside a mutable function chip.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SliceReadSiteLayout {
  pub pc: usize,
  pub width: usize,
  pub enable_col: usize,
  pub idx_limb_cols: [usize; 3],
  pub rem_limb_cols: [usize; 3],
  pub eff_addr_col: usize,
  pub value_cols: Vec<usize>,
  pub t_prev_col: usize,
  pub ts_limb_cols: [usize; 3],
  pub ts_next_col: usize,
}

/// Physical columns allocated for one `SliceWrite` site inside a mutable function chip.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SliceWriteSiteLayout {
  pub pc: usize,
  pub width: usize,
  pub enable_col: usize,
  pub idx_limb_cols: [usize; 3],
  pub rem_limb_cols: [usize; 3],
  pub eff_addr_col: usize,
  pub old_value_cols: Vec<usize>,
  pub t_prev_col: usize,
  pub ts_limb_cols: [usize; 3],
  pub ts_next_col: usize,
}

/// Physical columns allocated for one `SliceSub` site inside a function chip.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SliceSubSiteLayout {
  pub pc: usize,
  pub enable_col: usize,
  pub start_limb_cols: [usize; 3],
  pub new_len_limb_cols: [usize; 3],
  pub rem_limb_cols: [usize; 3],
  pub is_zero_new_col: usize,
  pub non_empty_new_col: usize,
  pub inv_new_col: usize,
  pub out_base_col: usize,
}

/// Public physical column layout of one compiled function chip.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionChipLayout {
  pub fn_id: usize,
  pub circuit_index: usize,
  pub name: String,
  pub is_mutable: bool,
  pub no_memoize: bool,
  pub main_width: usize,
  pub active_col: usize,
  /// Multiplicity column for memoized pure functions (`None` for mutable and
  /// `no_memoize` functions, whose receive lookup is fixed to `active`).
  pub mult_col: Option<usize>,
  pub t_in_col: Option<usize>,
  pub t0_col: Option<usize>,
  pub t_out_col: Option<usize>,
  pub arg_cols: Vec<usize>,
  pub out_cols: Vec<usize>,
  pub alloc_sites: Vec<AllocSiteLayout>,
  pub read_sites: Vec<ReadSiteLayout>,
  pub write_sites: Vec<WriteSiteLayout>,
  pub alloc_slice_sites: Vec<AllocSliceSiteLayout>,
  pub slice_read_sites: Vec<SliceReadSiteLayout>,
  pub slice_write_sites: Vec<SliceWriteSiteLayout>,
  pub slice_sub_sites: Vec<SliceSubSiteLayout>,
}

/// A degree-<=1 value in a function chip: either a compile-time field constant
/// or a main-trace column index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RegExpr {
  Const(u64),
  Col(usize),
}

impl RegExpr {
  fn to_expr(self) -> Expr<Val> {
    match self {
      Self::Const(c) => constant(c),
      Self::Col(col) => main_var(col),
    }
  }

  fn eval(self, row: &[Val]) -> Val {
    match self {
      Self::Const(c) => Val::from_u64(c),
      Self::Col(col) => row[col],
    }
  }
}

#[derive(Clone, Debug)]
struct PhiOp {
  dest_col: usize,
  sources: Vec<(usize, RegExpr)>,
}

#[derive(Clone, Debug)]
enum CompiledOp {
  Neg {
    dest_col: usize,
    src: RegExpr,
  },
  Add {
    dest_col: usize,
    left: RegExpr,
    right: RegExpr,
  },
  Sub {
    dest_col: usize,
    left: RegExpr,
    right: RegExpr,
  },
  Mul {
    dest_col: usize,
    left: RegExpr,
    right: RegExpr,
  },
  Div {
    dest_col: usize,
    inv_col: usize,
    left: RegExpr,
    right: RegExpr,
  },
  EqTest {
    dest_col: usize,
    inv_col: usize,
    left: RegExpr,
    right: RegExpr,
  },
  Store {
    values: Vec<RegExpr>,
    addr_col: usize,
  },
  Load {
    width: usize,
    pointer: RegExpr,
    dest_cols: Vec<usize>,
  },
  Alloc {
    width: usize,
    addr_col: usize,
    ts_next_col: usize,
  },
  Read {
    width: usize,
    dest_cols: Vec<usize>,
    t_prev_col: usize,
    limb_cols: [usize; 3],
    ts_next_col: usize,
  },
  Write {
    width: usize,
    old_cols: Vec<usize>,
    t_prev_col: usize,
    limb_cols: [usize; 3],
    ts_next_col: usize,
  },
  AllocSlice {
    width: usize,
    len: RegExpr,
    is_zero_len_col: usize,
    non_empty_col: usize,
    inv_len_col: usize,
    base_col: usize,
    t_after_col: usize,
  },
  SliceRead {
    width: usize,
    base: RegExpr,
    len: RegExpr,
    index: RegExpr,
    idx_limb_cols: [usize; 3],
    rem_limb_cols: [usize; 3],
    eff_addr_col: usize,
    dest_cols: Vec<usize>,
    t_prev_col: usize,
    ts_limb_cols: [usize; 3],
    ts_next_col: usize,
  },
  SliceWrite {
    width: usize,
    base: RegExpr,
    len: RegExpr,
    index: RegExpr,
    idx_limb_cols: [usize; 3],
    rem_limb_cols: [usize; 3],
    eff_addr_col: usize,
    old_cols: Vec<usize>,
    t_prev_col: usize,
    ts_limb_cols: [usize; 3],
    ts_next_col: usize,
  },
  SliceSub {
    base: RegExpr,
    parent_len: RegExpr,
    start: RegExpr,
    new_len: RegExpr,
    start_limb_cols: [usize; 3],
    new_len_limb_cols: [usize; 3],
    rem_limb_cols: [usize; 3],
    is_zero_new_col: usize,
    non_empty_new_col: usize,
    inv_new_col: usize,
    out_base_col: usize,
  },
  CallPure {
    callee: usize,
    args: Vec<RegExpr>,
    dest_cols: Vec<usize>,
  },
  CallPurePush {
    callee: usize,
    dest_cols: Vec<usize>,
  },
  CallMutable {
    callee: usize,
    t_out_col: usize,
    dest_cols: Vec<usize>,
  },
  Hint {
    pc: usize,
    key: Vec<RegExpr>,
    dest_cols: Vec<usize>,
  },
}

#[derive(Clone, Debug)]
struct BranchTestCols {
  reg: RegExpr,
  value: u64,
  eq_col: usize,
  inv_col: usize,
}

#[derive(Clone, Debug)]
enum BlockTerm {
  Fallthrough {
    target: usize,
  },
  Branch {
    tests: Vec<BranchTestCols>,
    and_cols: Vec<usize>,
    taken_target: usize,
    taken_flow_col: usize,
    other_target: usize,
    other_flow_col: usize,
  },
  Ret {
    values: Vec<RegExpr>,
    ts_out: Option<RegExpr>,
  },
  Fail,
}

#[derive(Clone, Debug)]
struct CompiledBlock {
  sel_col: usize,
  /// `true` when `sel_col` is freshly allocated as the sum of incoming edges
  /// (join block); `false` when `sel_col` is directly `active_col` or the single
  /// predecessor edge's flow column.
  sel_is_sum: bool,
  incoming_flows: Vec<usize>,
  phis: Vec<PhiOp>,
  ops: Vec<CompiledOp>,
  term: BlockTerm,
}

#[derive(Clone, Debug)]
struct CompiledFunction {
  layout: FunctionChipLayout,
  blocks: Vec<CompiledBlock>,
}

#[derive(Clone, Debug)]
struct FixedTableSpec {
  maps: Vec<usize>,
  height: usize,
}

/// Self-contained Multi-STARK backend supporting mutable functions, mutable
/// pointers (`MutPtr<T>`), offline RAM checking (`<ALLOC:w>`, `<RAM_FINAL:w>`,
/// `<RANGE16>`), pure memoized functions, immutable ROM (`<ROM:w>`), and static
/// fixed tables.
pub struct MutableStarkBackend<'a, B: WitnessField = PrimeField> {
  program: &'a CheckedProgram<B>,
  system: System<GoldilocksBlake3V6Config>,
  key: ProverKey<GoldilocksBlake3V6Config>,
  names: Vec<String>,
  functions: Vec<CompiledFunction>,
  fixed_tables: Vec<FixedTableSpec>,
  fixed_table_offset: usize,
  rom_widths: Vec<usize>,
  rom_offset: usize,
  ram_widths: Vec<usize>,
  alloc_offset: usize,
  ram_final_offset: usize,
  slice_widths: Vec<usize>,
  slice_init_offset: usize,
  range16_circuit: Option<usize>,
  parameters: Parameters,
  enforce_floor: bool,
}

impl<'a, B: WitnessField> MutableStarkBackend<'a, B> {
  /// Build a production backend enforcing [`Parameters::check`] (the proved
  /// security floor).
  pub fn new(
    program: &'a CheckedProgram<B>,
    parameters: Parameters,
  ) -> Result<Self, String> {
    parameters.check()?;
    Self::build(program, parameters, true)
  }

  /// Build a backend without the security floor, for fast unit/integration tests.
  /// Verification still enforces every algebraic constraint, LogUp balance, and
  /// trace shape invariant.
  pub fn new_below_floor(
    program: &'a CheckedProgram<B>,
    parameters: Parameters,
  ) -> Result<Self, String> {
    if !stark_key::security::LOG_BLOWUP_RANGE.contains(&parameters.log_blowup)
      || parameters.num_queries == 0
    {
      return Err(
        "expected log_blowup in 1..=4 and positive num_queries".into(),
      );
    }
    Self::build(program, parameters, false)
  }

  fn build(
    program: &'a CheckedProgram<B>,
    parameters: Parameters,
    enforce_floor: bool,
  ) -> Result<Self, String> {
    if program.field.modulus() != Val::ORDER_U64 {
      return Err("MutableStarkBackend requires the Goldilocks field".into());
    }
    let mut circuits = Vec::new();
    let mut names = Vec::new();
    let mut compiled_functions =
      Vec::with_capacity(program.program.functions.len());

    // 1. Function circuits (pure + mutable), in exact function-ID order.
    for fn_id in 0..program.program.functions.len() {
      let (compiled, input) = compile_function_chip(program, fn_id)?;
      names.push(compiled.layout.name.clone());
      circuits.push(input);
      compiled_functions.push(compiled);
    }

    // 2. Fixed table circuits (for any static `Map`s in the program).
    let fixed_table_offset = circuits.len();
    let fixed_tables = build_fixed_tables(program, &mut circuits, &mut names)?;

    // 3. Immutable `<ROM:w>` scalar circuits.
    let rom_widths = program.rom_widths();
    let rom_offset = circuits.len();
    for &w in &rom_widths {
      circuits.push(build_rom_circuit(w)?);
      names.push(format!("<ROM:{w}>"));
    }

    // 4. Mutable `<ALLOC:w>` circuits.
    let ram_widths = program.ram_widths().to_vec();
    let alloc_offset = circuits.len();
    for &w in &ram_widths {
      circuits.push(build_alloc_circuit(w));
      names.push(format!("<ALLOC:{w}>"));
    }

    // 5. Mutable `<RAM_FINAL:w>` circuits.
    let ram_final_offset = circuits.len();
    for &w in &ram_widths {
      circuits.push(build_ram_final_circuit(w)?);
      names.push(format!("<RAM_FINAL:{w}>"));
    }

    // 6. Mutable `<SLICE_INIT:w>` circuits (one per width used by `AllocSlice`).
    let slice_widths = program.slice_widths().to_vec();
    let slice_init_offset = circuits.len();
    for &w in &slice_widths {
      circuits.push(build_slice_init_circuit(w)?);
      names.push(format!("<SLICE_INIT:{w}>"));
    }

    // 7. `<RANGE16>` fixed preprocessed circuit (height 2^16 = 65536).
    let range16_circuit = if !ram_widths.is_empty()
      || program.has_mutable_functions()
      || program.has_slice_sub()
    {
      let idx = circuits.len();
      circuits.push(build_range16_circuit());
      names.push("<RANGE16>".into());
      Some(idx)
    } else {
      None
    };

    let (system, key) = build_system_with_fri(
      circuits,
      &names,
      parameters.commitment(),
      parameters.fri(),
      None,
      super::LookupGroupPolicy::FftDominance,
      false,
    )?;

    Ok(Self {
      program,
      system,
      key,
      names,
      functions: compiled_functions,
      fixed_tables,
      fixed_table_offset,
      rom_widths,
      rom_offset,
      ram_widths,
      alloc_offset,
      ram_final_offset,
      slice_widths,
      slice_init_offset,
      range16_circuit,
      parameters,
      enforce_floor,
    })
  }

  pub const fn system(&self) -> &System<GoldilocksBlake3V6Config> {
    &self.system
  }

  pub const fn parameters(&self) -> Parameters {
    self.parameters
  }

  pub fn circuit_names(&self) -> &[String] {
    &self.names
  }

  pub fn circuit_index(&self, name: &str) -> Option<usize> {
    self.names.iter().position(|n| n == name)
  }

  pub fn function_layout(&self, fn_id: usize) -> Option<&FunctionChipLayout> {
    self.functions.get(fn_id).map(|f| &f.layout)
  }

  pub fn rom_circuit_index(&self, width: usize) -> Option<usize> {
    self.rom_widths.binary_search(&width).ok().map(|i| self.rom_offset + i)
  }

  pub fn alloc_circuit_index(&self, width: usize) -> Option<usize> {
    self.ram_widths.binary_search(&width).ok().map(|i| self.alloc_offset + i)
  }

  pub fn ram_final_circuit_index(&self, width: usize) -> Option<usize> {
    self
      .ram_widths
      .binary_search(&width)
      .ok()
      .map(|i| self.ram_final_offset + i)
  }

  pub fn slice_init_circuit_index(&self, width: usize) -> Option<usize> {
    self
      .slice_widths
      .binary_search(&width)
      .ok()
      .map(|i| self.slice_init_offset + i)
  }

  pub const fn range16_circuit_index(&self) -> Option<usize> {
    self.range16_circuit
  }

  /// Build the public claim vector for an execution of `entry`:
  /// - Mutable entry: `[CALL, entry_id, t_in=0, args..., t_out=final_clock, output...]`
  /// - Pure entry: `[CALL, entry_id, args..., output...]`
  pub fn claim(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    final_clock: u64,
  ) -> Result<Vec<Val>, String> {
    let fn_id = self.program.entry(entry)?.function;
    self.program.inputs[fn_id].validate(args, self.program.field)?;
    self.program.outputs[fn_id].validate(output, self.program.field)?;
    if self.program.is_mutable(fn_id) {
      if final_clock >= MAX_TS_DELTA_EXCLUSIVE {
        return Err("final_clock exceeds 48-bit timestamp bound".into());
      }
      let mut claim = Vec::with_capacity(4 + args.len() + output.len());
      claim.push(Val::from_u64(CALL));
      claim.push(Val::from_usize(fn_id));
      claim.push(Val::ZERO); // t_in = 0
      claim.extend(args.iter().copied().map(B::into_stark));
      claim.push(Val::from_u64(final_clock));
      claim.extend(output.iter().copied().map(B::into_stark));
      Ok(claim)
    } else {
      let mut claim = Vec::with_capacity(2 + args.len() + output.len());
      claim.push(Val::from_u64(CALL));
      claim.push(Val::from_usize(fn_id));
      claim.extend(args.iter().copied().map(B::into_stark));
      claim.extend(output.iter().copied().map(B::into_stark));
      Ok(claim)
    }
  }

  /// Generate all Stage-1 trace matrices linearly from an [`Execution`] record.
  ///
  /// Mutable function chips scan `record.mutable_queries` and `record.ram.log()`
  /// linearly without hash lookups; pure function chips read `record.queries`.
  pub fn build_traces(
    &self,
    record: &Execution<B>,
  ) -> Result<Vec<RowMajorMatrix<Val>>, String> {
    let mut range16_counts = if self.range16_circuit.is_some() {
      vec![0u64; RANGE16_HEIGHT]
    } else {
      Vec::new()
    };

    let mut traces = Vec::with_capacity(self.system.circuits.len());

    // 1. Function traces.
    let program_no_memoize = self.program.program.no_memoize;
    for compiled in &self.functions {
      let matrix = if compiled.layout.is_mutable {
        populate_mutable_function_trace(
          self.program,
          compiled,
          record,
          &mut range16_counts,
        )?
      } else if program_no_memoize {
        populate_push_pure_function_trace(
          self.program,
          compiled,
          record,
          &mut range16_counts,
        )?
      } else {
        populate_pure_function_trace(
          self.program,
          compiled,
          record,
          &mut range16_counts,
        )?
      };
      traces.push(matrix);
    }

    // 2. Fixed table traces.
    let num_fns = self.program.program.functions.len();
    for table in &self.fixed_tables {
      let mut values = Vec::with_capacity(table.height * table.maps.len());
      for row in 0..table.height {
        for &mi in &table.maps {
          let count = record
            .queries
            .fixed_counts(num_fns + mi)
            .and_then(|cs| cs.get(row).copied())
            .unwrap_or(0);
          values.push(Val::from_u64(count));
        }
      }
      traces.push(RowMajorMatrix::new(values, table.maps.len()));
    }
    debug_assert_eq!(
      traces.len(),
      self.fixed_table_offset + self.fixed_tables.len()
    );

    // 3. Immutable `<ROM:w>` traces.
    for &w in &self.rom_widths {
      traces.push(populate_rom_trace(record, w)?);
    }

    // 4. Mutable `<ALLOC:w>` traces.
    for &w in &self.ram_widths {
      traces.push(populate_alloc_trace(record, w)?);
    }

    // 5. Mutable `<RAM_FINAL:w>` traces.
    for &w in &self.ram_widths {
      traces.push(populate_ram_final_trace(record, w)?);
    }

    // 6. Mutable `<SLICE_INIT:w>` traces.
    for &w in &self.slice_widths {
      traces.push(populate_slice_init_trace(record, w)?);
    }

    // 7. `<RANGE16>` trace.
    if self.range16_circuit.is_some() {
      let values: Vec<Val> =
        range16_counts.into_iter().map(Val::from_u64).collect();
      traces.push(RowMajorMatrix::new(values, 1));
    }

    Ok(traces)
  }

  /// Generate traces from `record` and prove them with real `multi-stark`.
  pub fn prove(
    &self,
    entry: &str,
    args: &[B::Element],
    record: &Execution<B>,
  ) -> Result<Proof, String> {
    let traces = self.build_traces(record)?;
    self.prove_traces(entry, args, &record.output, record.final_clock, traces)
  }

  /// Prove prebuilt (or adversarially tampered) Stage-1 trace matrices.
  ///
  /// Uses `SystemWitness::from_stage_1` so callers (including negative-control
  /// tampering tests) can pass modified trace matrices and test that [`Self::verify`]
  /// cryptographically rejects them.
  pub fn prove_traces(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    final_clock: u64,
    traces: Vec<RowMajorMatrix<Val>>,
  ) -> Result<Proof, String> {
    let claim = self.claim(entry, args, output, final_clock)?;
    self.check_trace_shapes(&traces)?;
    let witness = SystemWitness::from_stage_1(traces, &self.system);
    Ok(self.system.prove(&self.key, &claim, witness))
  }

  /// Cryptographically verify a proof against the trusted compiled system and
  /// public claim `(entry, args, output, final_clock)`.
  pub fn verify(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    final_clock: u64,
    proof: &Proof,
  ) -> Result<(), String> {
    let claim = self.claim(entry, args, output, final_clock)?;
    check_system_shape(&self.system, &proof.active, &proof.log_degrees)?;
    if self.enforce_floor {
      stark_key::security::check_shard_htensor_cap(
        &self.system,
        &proof.active,
        &proof.log_degrees,
        self.parameters.log_blowup,
        stark_key::security::DEFAULT_HTENSOR_CAP,
      )?;
    }
    self
      .system
      .verify(&claim, proof)
      .map_err(|e| format!("STARK verification failed: {e:?}"))
  }

  fn check_trace_shapes(
    &self,
    traces: &[RowMajorMatrix<Val>],
  ) -> Result<(), String> {
    if traces.len() != self.system.circuits.len() {
      return Err("wrong circuit count".into());
    }
    let mut active = Vec::with_capacity(traces.len());
    let mut degrees = Vec::new();
    for (trace, circuit) in traces.iter().zip(&self.system.circuits) {
      let height = trace.height();
      if trace.width != circuit.main_width
        || !trace.values.len().is_multiple_of(trace.width)
        || (height != 0 && !height.is_power_of_two())
      {
        return Err("invalid main trace shape".into());
      }
      active.push(height != 0);
      if height != 0 {
        degrees.push(
          u8::try_from(height.ilog2())
            .map_err(|_e| "trace height log overflow")?,
        );
      }
    }
    check_system_shape(&self.system, &active, &degrees)
  }
}

// ---------------------------------------------------------------------------
// Auxiliary circuit builders: <ROM:w>, <ALLOC:w>, <RAM_FINAL:w>, <RANGE16>, fixed tables

fn build_rom_circuit(
  payload_width: usize,
) -> Result<CircuitInputs<Val>, String> {
  // Scalar layout: [count, active, addr, payload_0..payload_{w-1}].
  let width = payload_width
    .checked_add(3)
    .filter(|&w| u32::try_from(w).is_ok())
    .ok_or("ROM too wide")?;
  let count = main_var(0);
  let active = main_var(1);
  let address = main_var(2);
  let mut args =
    vec![constant(ROM), constant(payload_width as u64), address.clone()];
  args.extend((3..width).map(main_var));
  let transition = Expr::IsTransition * Expr::main_next(1);
  let constraints = vec![
    active.clone() * (active.clone() - constant(1)),
    count.clone() * (constant(1) - active.clone()),
    Expr::IsFirstRow * address.clone(),
    transition.clone() * (active - constant(1)),
    transition * (Expr::main_next(2) - address - constant(1)),
  ];
  Ok(CircuitInputs {
    main_width: width,
    constraints,
    lookups: vec![Lookup::pull(count, args)],
    ..Default::default()
  })
}

fn build_alloc_circuit(payload_width: usize) -> CircuitInputs<Val> {
  // 2 cols: [active, addr].
  let active = main_var(0);
  let addr = main_var(1);
  let transition = Expr::IsTransition * Expr::main_next(0);
  let constraints = vec![
    active.clone() * (active.clone() - constant(1)),
    transition.clone() * (active.clone() - constant(1)),
    Expr::IsFirstRow * addr.clone(),
    transition * (Expr::main_next(1) - addr.clone() - constant(1)),
  ];
  let lookups = vec![Lookup::push(
    active,
    vec![constant(ALLOC), constant(payload_width as u64), addr],
  )];
  CircuitInputs { main_width: 2, constraints, lookups, ..Default::default() }
}

fn build_ram_final_circuit(
  payload_width: usize,
) -> Result<CircuitInputs<Val>, String> {
  // [active, addr, last_ts, payload_0..payload_{w-1}].
  let width = payload_width
    .checked_add(3)
    .filter(|&w| u32::try_from(w).is_ok())
    .ok_or("RAM_FINAL too wide")?;
  let active = main_var(0);
  let addr = main_var(1);
  let last_ts = main_var(2);
  let mut args =
    vec![constant(RAM), constant(payload_width as u64), addr, last_ts];
  args.extend((3..width).map(main_var));
  let constraints = vec![active.clone() * (active.clone() - constant(1))];
  let lookups = vec![Lookup::pull(active, args)];
  Ok(CircuitInputs {
    main_width: width,
    constraints,
    lookups,
    ..Default::default()
  })
}

fn build_slice_init_circuit(
  payload_width: usize,
) -> Result<CircuitInputs<Val>, String> {
  // [active, is_start, is_end, cur_addr, rem, cur_ts, inv_rem_m1, init_0..init_{w-1}].
  let width = payload_width
    .checked_add(7)
    .filter(|&w| u32::try_from(w).is_ok())
    .ok_or("SLICE_INIT too wide")?;
  let active = main_var(0);
  let is_start = main_var(1);
  let is_end = main_var(2);
  let cur_addr = main_var(3);
  let rem = main_var(4);
  let cur_ts = main_var(5);
  let inv_rem_m1 = main_var(6);

  let next_active = Expr::main_next(0);
  let next_is_start = Expr::main_next(1);
  let next_cur_addr = Expr::main_next(3);
  let next_rem = Expr::main_next(4);
  let next_cur_ts = Expr::main_next(5);

  // Given active, is_end ∈ {0, 1} and (1 - active) * is_end = 0,
  // `cont = active - is_end` equals `active * (1 - is_end)` at degree 1.
  let cont = active.clone() - is_end.clone();
  let rem_m1 = rem.clone() - constant(1);

  let mut constraints = vec![
    active.clone() * (active.clone() - constant(1)),
    is_start.clone() * (is_start.clone() - constant(1)),
    is_end.clone() * (is_end.clone() - constant(1)),
    (constant(1) - active.clone()) * is_start.clone(),
    (constant(1) - active.clone()) * is_end.clone(),
    is_end.clone() * rem_m1.clone(),
    cont.clone() * (constant(1) - rem_m1 * inv_rem_m1),
    Expr::IsFirstRow * (active.clone() - is_start.clone()),
    Expr::IsLastRow * cont.clone(),
    Expr::IsTransition
      * (next_active * (constant(1) - next_is_start) - cont.clone()),
    Expr::IsTransition
      * cont.clone()
      * (next_cur_addr - cur_addr.clone() - constant(1)),
    Expr::IsTransition
      * cont.clone()
      * (next_cur_ts - cur_ts.clone() - constant(1)),
    Expr::IsTransition * cont.clone() * (next_rem - rem.clone() + constant(1)),
  ];
  for j in 0..payload_width {
    let col = 7 + j;
    let col_u32 = u32::try_from(col).map_err(|_e| "SLICE_INIT col overflow")?;
    constraints.push(
      Expr::IsTransition
        * cont.clone()
        * (Expr::main_next(col_u32) - main_var(col)),
    );
  }

  let mut slice_args = Vec::with_capacity(6 + payload_width);
  slice_args.push(constant(SLICE_INIT));
  slice_args.push(constant(payload_width as u64));
  slice_args.push(cur_ts.clone());
  slice_args.push(rem.clone());
  slice_args.extend((7..width).map(main_var));
  slice_args.push(cur_addr.clone());
  slice_args.push(cur_ts.clone() + rem);

  let alloc_args =
    vec![constant(ALLOC), constant(payload_width as u64), cur_addr.clone()];

  let mut ram_args = Vec::with_capacity(4 + payload_width);
  ram_args.push(constant(RAM));
  ram_args.push(constant(payload_width as u64));
  ram_args.push(cur_addr);
  ram_args.push(cur_ts);
  ram_args.extend((7..width).map(main_var));

  let lookups = vec![
    Lookup::pull(is_start, slice_args),
    Lookup::pull(active.clone(), alloc_args),
    Lookup::push(active, ram_args),
  ];
  Ok(CircuitInputs {
    main_width: width,
    constraints,
    lookups,
    ..Default::default()
  })
}

fn build_range16_circuit() -> CircuitInputs<Val> {
  let prep_values: Vec<Val> =
    (0..RANGE16_HEIGHT).map(Val::from_usize).collect();
  let preprocessed = RowMajorMatrix::new(prep_values, 1);
  let lookups = vec![Lookup::pull(
    main_var(0),
    vec![constant(RANGE16), Expr::preprocessed(0)],
  )];
  CircuitInputs {
    main_width: 1,
    preprocessed: Some(preprocessed),
    constraints: vec![],
    lookups,
    ..Default::default()
  }
}

fn build_fixed_tables<B: WitnessField>(
  checked: &CheckedProgram<B>,
  circuits: &mut Vec<CircuitInputs<Val>>,
  names: &mut Vec<String>,
) -> Result<Vec<FixedTableSpec>, String> {
  let program = &checked.program;
  let mut groups: Vec<(usize, Vec<usize>)> = vec![];
  for (id, map) in program.maps.iter().enumerate() {
    if let Some((_, maps)) = groups.iter_mut().find(|(input, _)| {
      program.tables[*input].rows.len() == program.tables[map.input].rows.len()
    }) {
      maps.push(id);
    } else {
      groups.push((map.input, vec![id]));
    }
  }
  let mut specs = Vec::with_capacity(groups.len());
  for (input_id, maps) in groups {
    let input = &program.tables[input_id];
    let real_height = input.rows.len();
    let height =
      if real_height == 0 { 0 } else { real_height.next_power_of_two() };
    let mut width = 1usize;
    let mut columns: Vec<(usize, usize, usize)> = vec![];
    let mut lookups = vec![];
    let mut constraints = vec![];
    for (col, &mi) in maps.iter().enumerate() {
      let map = &program.maps[mi];
      let in_w = checked.inputs[program.functions.len() + mi].width();
      let out_w = checked.outputs[program.functions.len() + mi].width();
      let mut offsets = [0usize; 2];
      for ((table, size), offset) in
        [(map.input, in_w), (map.output, out_w)].into_iter().zip(&mut offsets)
      {
        *offset = if let Some((_, start, _)) =
          columns.iter().find(|(id, _, _)| *id == table)
        {
          *start
        } else {
          let start = width;
          width =
            width.checked_add(size).ok_or("fixed table width overflow")?;
          columns.push((table, start, size));
          start
        };
      }
      let mut args =
        vec![constant(CALL), constant((program.functions.len() + mi) as u64)];
      if height == 0 {
        args.resize(2 + in_w + out_w, constant(0));
        constraints.push(main_var(col));
      } else {
        for (start, len) in [(offsets[0], in_w), (offsets[1], out_w)] {
          let s =
            u32::try_from(start).map_err(|_e| "fixed table col overflow")?;
          let e = u32::try_from(start + len)
            .map_err(|_e| "fixed table col overflow")?;
          args.extend((s..e).map(Expr::preprocessed));
        }
      }
      lookups.push(Lookup::pull(main_var(col), args));
    }
    let preprocessed = if height == 0 {
      None
    } else {
      let mut values = Vec::with_capacity(height * width);
      for row in 0..height {
        let row = if row < real_height { row } else { 0 };
        values.push(Val::ONE);
        for &(id, _, _) in &columns {
          values.extend(
            program.tables[id].rows[row].iter().copied().map(Val::from_u64),
          );
        }
      }
      Some(RowMajorMatrix::new(values, width))
    };
    circuits.push(CircuitInputs {
      main_width: maps.len(),
      preprocessed,
      constraints,
      lookups,
      ..Default::default()
    });
    names.push(format!("<table:{}>", input.name));
    specs.push(FixedTableSpec { maps, height });
  }
  Ok(specs)
}

// ---------------------------------------------------------------------------
// Bytecode-to-AIR compiler for one function (pure or mutable)

struct RawBlock {
  pcs: Vec<usize>,
  succs: Vec<usize>,
}

fn build_cfg(f: &Function<u64>) -> Result<Vec<RawBlock>, String> {
  let n = f.code.len();
  if n == 0 {
    return Err("empty function bytecode".into());
  }
  // 1. Forward reachability from PC 0.
  let mut reachable = vec![false; n];
  let mut stack = vec![0usize];
  while let Some(pc) = stack.pop() {
    if pc >= n || reachable[pc] {
      continue;
    }
    reachable[pc] = true;
    match &f.code[pc] {
      Instruction::Ret { .. } | Instruction::Fail { .. } => {},
      Instruction::Jump { target } => stack.push(*target),
      Instruction::Branch { tests, otherwise } => {
        if !tests.is_empty() {
          stack.push(*otherwise);
        }
        stack.push(pc + 1);
      },
      _ => stack.push(pc + 1),
    }
  }

  // 2. Basic block leaders among reachable PCs.
  let mut is_leader = vec![false; n];
  is_leader[0] = true;
  for pc in 0..n {
    if !reachable[pc] {
      continue;
    }
    match &f.code[pc] {
      Instruction::Jump { target } => {
        if *target < n {
          is_leader[*target] = true;
        }
      },
      Instruction::Branch { tests, otherwise } if !tests.is_empty() => {
        if pc + 1 < n {
          is_leader[pc + 1] = true;
        }
        if *otherwise < n {
          is_leader[*otherwise] = true;
        }
      },
      _ => {},
    }
  }

  let leaders: Vec<usize> =
    (0..n).filter(|&pc| reachable[pc] && is_leader[pc]).collect();
  let mut leader_to_block = FxHashMap::default();
  for (bi, &pc) in leaders.iter().enumerate() {
    leader_to_block.insert(pc, bi);
  }

  let mut blocks = Vec::with_capacity(leaders.len());
  for &start in &leaders {
    let mut pcs = Vec::new();
    let mut pc = start;
    let succs = loop {
      pcs.push(pc);
      match &f.code[pc] {
        Instruction::Ret { .. } | Instruction::Fail { .. } => break vec![],
        Instruction::Jump { target } => {
          break vec![leader_to_block[target]];
        },
        Instruction::Branch { tests, otherwise } if !tests.is_empty() => {
          break vec![leader_to_block[&(pc + 1)], leader_to_block[otherwise]];
        },
        _ => {
          let next = pc + 1;
          if next < n && is_leader[next] {
            break vec![leader_to_block[&next]];
          }
          pc = next;
        },
      }
    };
    blocks.push(RawBlock { pcs, succs });
  }
  Ok(blocks)
}

fn compile_function_chip<B: WitnessField>(
  checked: &CheckedProgram<B>,
  fn_id: usize,
) -> Result<(CompiledFunction, CircuitInputs<Val>), String> {
  let f = &checked.program.functions[fn_id];
  let input_width = checked.inputs[fn_id].width();
  let output_width = checked.outputs[fn_id].width();
  let num_functions = checked.program.functions.len();
  let raw_blocks = build_cfg(f)?;
  let num_blocks = raw_blocks.len();

  // Compute predecessors (all edges strictly increase block index since CFG is forward-only).
  let mut preds: Vec<Vec<usize>> = vec![Vec::new(); num_blocks];
  for (bi, b) in raw_blocks.iter().enumerate() {
    for &succ in &b.succs {
      if succ <= bi {
        return Err("non-forward CFG edge in bytecode".into());
      }
      preds[succ].push(bi);
    }
  }

  let mut next_col = 0usize;
  let mut alloc_col = || -> usize {
    let c = next_col;
    next_col += 1;
    c
  };

  let mut constraints: Vec<Expr<Val>> = Vec::new();
  let mut lookups: Vec<Lookup<Expr<Val>>> = Vec::new();

  // Core row columns.
  let active_col = alloc_col();
  let active = main_var(active_col);
  constraints.push(active.clone() * (active.clone() - constant(1)));

  let program_no_memoize = checked.program.no_memoize;
  let uses_push_log = f.is_mutable || program_no_memoize;
  let mult_col = if uses_push_log {
    None
  } else {
    let m = alloc_col();
    constraints.push((constant(1) - active.clone()) * main_var(m));
    Some(m)
  };

  let (t_in_col, t0_col, t_out_col) = if f.is_mutable {
    let tin = alloc_col();
    let t0 = alloc_col();
    let tout = alloc_col();
    // Mandatory entry bump: t0 = t_in + active (t_in + 1 on active row, 0 on padding row).
    constraints.push(main_var(t0) - main_var(tin) - active.clone());
    (Some(tin), Some(t0), Some(tout))
  } else {
    (None, None, None)
  };

  let arg_cols: Vec<usize> = (0..input_width).map(|_| alloc_col()).collect();
  let out_cols: Vec<usize> = (0..output_width).map(|_| alloc_col()).collect();

  // Receive lookup for this function chip.
  if f.is_mutable {
    let mut recv_args = Vec::with_capacity(4 + input_width + output_width);
    recv_args.push(constant(CALL));
    recv_args.push(constant(fn_id as u64));
    recv_args.push(main_var(t_in_col.unwrap()));
    recv_args.extend(arg_cols.iter().copied().map(main_var));
    recv_args.push(main_var(t_out_col.unwrap()));
    recv_args.extend(out_cols.iter().copied().map(main_var));
    // FIXED multiplicity = `active` (NO free mult_col!).
    lookups.push(Lookup::pull(active.clone(), recv_args));
  } else if program_no_memoize {
    let mut recv_args = Vec::with_capacity(2 + input_width + output_width);
    recv_args.push(constant(CALL));
    recv_args.push(constant(fn_id as u64));
    recv_args.extend(arg_cols.iter().copied().map(main_var));
    recv_args.extend(out_cols.iter().copied().map(main_var));
    // Pure `no_memoize`: NO timestamps, FIXED multiplicity = `active` (NO free mult_col!).
    lookups.push(Lookup::pull(active.clone(), recv_args));
  } else {
    let mut recv_args = Vec::with_capacity(2 + input_width + output_width);
    recv_args.push(constant(CALL));
    recv_args.push(constant(fn_id as u64));
    recv_args.extend(arg_cols.iter().copied().map(main_var));
    recv_args.extend(out_cols.iter().copied().map(main_var));
    lookups.push(Lookup::pull(main_var(mult_col.unwrap()), recv_args));
  }

  // Incoming edge states for each block: (flow_col, exit_env, exit_ts).
  type EdgeState = (usize, Vec<Option<RegExpr>>, Option<RegExpr>);
  let mut incoming: Vec<Vec<EdgeState>> = vec![Vec::new(); num_blocks];

  let mut compiled_blocks = Vec::with_capacity(num_blocks);
  let mut alloc_sites = Vec::new();
  let mut read_sites = Vec::new();
  let mut write_sites = Vec::new();
  let mut alloc_slice_sites = Vec::new();
  let mut slice_read_sites = Vec::new();
  let mut slice_write_sites = Vec::new();
  let mut slice_sub_sites = Vec::new();
  let mut return_terms: Vec<(usize, Vec<RegExpr>, Option<RegExpr>)> =
    Vec::new();

  let pow2_16 = constant(1u64 << 16);
  let pow2_32 = constant(1u64 << 32);

  for (bi, raw) in raw_blocks.iter().enumerate() {
    let mut phis = Vec::new();
    let (sel_col, sel_is_sum, incoming_flows, mut env, mut ts_cur) = if bi == 0
    {
      let mut env = vec![None; f.registers];
      for (i, &col) in arg_cols.iter().enumerate() {
        env[i] = Some(RegExpr::Col(col));
      }
      let ts_init = t0_col.map(RegExpr::Col);
      (active_col, false, vec![], env, ts_init)
    } else {
      let edges = &incoming[bi];
      assert!(!edges.is_empty(), "reachable block must have incoming edges");
      let incoming_flows: Vec<usize> = edges.iter().map(|e| e.0).collect();
      if edges.len() == 1 {
        (edges[0].0, false, incoming_flows, edges[0].1.clone(), edges[0].2)
      } else {
        // Join block: sel_col = sum of incoming edge flow columns.
        let sel_col = alloc_col();
        let mut sum_expr = main_var(incoming_flows[0]);
        for &fc in &incoming_flows[1..] {
          sum_expr = sum_expr + main_var(fc);
        }
        constraints.push(main_var(sel_col) - sum_expr);

        // Register phi merges for registers initialized on ALL incoming edges.
        let mut env = vec![None; f.registers];
        for r in 0..f.registers {
          if edges.iter().all(|(_, e, _)| e[r].is_some()) {
            let first = edges[0].1[r].unwrap();
            if edges.iter().all(|(_, e, _)| e[r] == Some(first)) {
              env[r] = Some(first);
            } else {
              let phi_col = alloc_col();
              let mut sources = Vec::with_capacity(edges.len());
              let mut sum = main_var(edges[0].0) * first.to_expr();
              sources.push((edges[0].0, first));
              for (fc, e, _) in &edges[1..] {
                let val = e[r].unwrap();
                sum = sum + main_var(*fc) * val.to_expr();
                sources.push((*fc, val));
              }
              constraints.push(main_var(phi_col) - sum);
              phis.push(PhiOp { dest_col: phi_col, sources });
              env[r] = Some(RegExpr::Col(phi_col));
            }
          }
        }

        // Timestamp phi merge for mutable functions.
        let ts_cur = if f.is_mutable {
          let first = edges[0].2.unwrap();
          if edges.iter().all(|(_, _, ts)| *ts == Some(first)) {
            Some(first)
          } else {
            let phi_ts = alloc_col();
            let mut sources = Vec::with_capacity(edges.len());
            let mut sum = main_var(edges[0].0) * first.to_expr();
            sources.push((edges[0].0, first));
            for (fc, _, ts) in &edges[1..] {
              let val = ts.unwrap();
              sum = sum + main_var(*fc) * val.to_expr();
              sources.push((*fc, val));
            }
            constraints.push(main_var(phi_ts) - sum);
            phis.push(PhiOp { dest_col: phi_ts, sources });
            Some(RegExpr::Col(phi_ts))
          }
        } else {
          None
        };
        (sel_col, true, incoming_flows, env, ts_cur)
      }
    };

    let sel = main_var(sel_col);
    let mut ops = Vec::new();
    let mut term = None;

    for &pc in &raw.pcs {
      match &f.code[pc] {
        Instruction::Literal { dest, value } => {
          env[*dest] = Some(RegExpr::Const(*value));
        },
        Instruction::Copy { dest, source } => {
          let vals: Vec<RegExpr> =
            source.iter().map(|&r| env[r].expect("defined reg")).collect();
          for (&d, v) in dest.iter().zip(vals) {
            env[d] = Some(v);
          }
        },
        Instruction::Neg { dest, source } => {
          let src = env[*source].expect("defined reg");
          let dest_col = alloc_col();
          constraints.push(main_var(dest_col) + sel.clone() * src.to_expr());
          env[*dest] = Some(RegExpr::Col(dest_col));
          ops.push(CompiledOp::Neg { dest_col, src });
        },
        Instruction::Binary { dest, operator, left, right } => {
          let l = env[*left].expect("defined reg");
          let r = env[*right].expect("defined reg");
          let dest_col = alloc_col();
          match operator {
            Binary::Add => {
              constraints.push(
                main_var(dest_col) - sel.clone() * (l.to_expr() + r.to_expr()),
              );
              ops.push(CompiledOp::Add { dest_col, left: l, right: r });
            },
            Binary::Sub => {
              constraints.push(
                main_var(dest_col) - sel.clone() * (l.to_expr() - r.to_expr()),
              );
              ops.push(CompiledOp::Sub { dest_col, left: l, right: r });
            },
            Binary::Mul => {
              constraints.push(
                sel.clone() * (main_var(dest_col) - l.to_expr() * r.to_expr()),
              );
              ops.push(CompiledOp::Mul { dest_col, left: l, right: r });
            },
            Binary::Div => {
              let inv_col = alloc_col();
              constraints.push(sel.clone() - r.to_expr() * main_var(inv_col));
              constraints.push(
                main_var(dest_col) * r.to_expr() - sel.clone() * l.to_expr(),
              );
              ops.push(CompiledOp::Div {
                dest_col,
                inv_col,
                left: l,
                right: r,
              });
            },
          }
          env[*dest] = Some(RegExpr::Col(dest_col));
        },
        Instruction::PtrEq { dest, left, right }
        | Instruction::MutPtrEq { dest, left, right } => {
          let l = env[*left].expect("defined reg");
          let r = env[*right].expect("defined reg");
          let eq_col = alloc_col();
          let inv_col = alloc_col();
          let diff = l.to_expr() - r.to_expr();
          constraints.push(main_var(eq_col) * (main_var(eq_col) - constant(1)));
          constraints.push(main_var(eq_col) * diff.clone());
          constraints.push(
            sel.clone() * (constant(1) - main_var(eq_col))
              - diff * main_var(inv_col),
          );
          env[*dest] = Some(RegExpr::Col(eq_col));
          ops.push(CompiledOp::EqTest {
            dest_col: eq_col,
            inv_col,
            left: l,
            right: r,
          });
        },
        Instruction::Guard { tests, .. } => {
          for &(reg, val) in tests {
            let v = env[reg].expect("defined reg");
            constraints.push(sel.clone() * (v.to_expr() - constant(val)));
          }
        },
        Instruction::AssertEq { left, right, .. } => {
          for (&l, &r) in left.iter().zip(right) {
            let lv = env[l].expect("defined reg");
            let rv = env[r].expect("defined reg");
            constraints.push(sel.clone() * (lv.to_expr() - rv.to_expr()));
          }
        },
        Instruction::Store { value, dest, .. } => {
          let width = value.len();
          let vals: Vec<RegExpr> =
            value.iter().map(|&r| env[r].expect("defined reg")).collect();
          let addr_col = alloc_col();
          let mut l_args = Vec::with_capacity(3 + width);
          l_args.push(constant(ROM));
          l_args.push(constant(width as u64));
          l_args.push(main_var(addr_col));
          l_args.extend(vals.iter().map(|v| v.to_expr()));
          lookups.push(Lookup::push(sel.clone(), l_args));
          env[*dest] = Some(RegExpr::Col(addr_col));
          ops.push(CompiledOp::Store { values: vals, addr_col });
        },
        Instruction::Load { pointer, dest, .. } => {
          let width = dest.len();
          let ptr = env[*pointer].expect("defined reg");
          let dest_cols: Vec<usize> = (0..width).map(|_| alloc_col()).collect();
          let mut l_args = Vec::with_capacity(3 + width);
          l_args.push(constant(ROM));
          l_args.push(constant(width as u64));
          l_args.push(ptr.to_expr());
          l_args.extend(dest_cols.iter().copied().map(main_var));
          lookups.push(Lookup::push(sel.clone(), l_args));
          for (&r, &col) in dest.iter().zip(&dest_cols) {
            env[r] = Some(RegExpr::Col(col));
          }
          ops.push(CompiledOp::Load { width, pointer: ptr, dest_cols });
        },
        Instruction::Alloc { values, dest, .. } => {
          let width = values.len();
          let vals: Vec<RegExpr> =
            values.iter().map(|&r| env[r].expect("defined reg")).collect();
          let addr_col = alloc_col();
          let ts_next_col = alloc_col();
          let cur_ts = ts_cur.expect("mutable function clock");
          // ts_next = sel * (cur_ts + 1): equals cur_ts + 1 when active, 0 when inactive.
          constraints.push(
            main_var(ts_next_col)
              - sel.clone() * (cur_ts.to_expr() + constant(1)),
          );
          lookups.push(Lookup::pull(
            sel.clone(),
            vec![constant(ALLOC), constant(width as u64), main_var(addr_col)],
          ));
          let mut ram_args = Vec::with_capacity(4 + width);
          ram_args.push(constant(RAM));
          ram_args.push(constant(width as u64));
          ram_args.push(main_var(addr_col));
          ram_args.push(cur_ts.to_expr());
          ram_args.extend(vals.iter().map(|v| v.to_expr()));
          lookups.push(Lookup::push(sel.clone(), ram_args));
          ts_cur = Some(RegExpr::Col(ts_next_col));
          env[*dest] = Some(RegExpr::Col(addr_col));
          alloc_sites.push(AllocSiteLayout {
            pc,
            width,
            enable_col: sel_col,
            addr_col,
            ts_next_col,
          });
          ops.push(CompiledOp::Alloc { width, addr_col, ts_next_col });
        },
        Instruction::Read { pointer, dest, .. } => {
          let width = dest.len();
          let ptr = env[*pointer].expect("defined reg");
          let dest_cols: Vec<usize> = (0..width).map(|_| alloc_col()).collect();
          let t_prev_col = alloc_col();
          let l0 = alloc_col();
          let l1 = alloc_col();
          let l2 = alloc_col();
          let ts_next_col = alloc_col();
          let cur_ts = ts_cur.expect("mutable function clock");
          // Clock bump: ts_next = sel * (cur_ts + 1).
          constraints.push(
            main_var(ts_next_col)
              - sel.clone() * (cur_ts.to_expr() + constant(1)),
          );
          // 48-bit strict timestamp ordering: cur_ts - t_prev - 1 = l0 + 2^16*l1 + 2^32*l2.
          let limbs_sum = main_var(l0)
            + pow2_16.clone() * main_var(l1)
            + pow2_32.clone() * main_var(l2);
          constraints.push(
            sel.clone()
              * (cur_ts.to_expr()
                - main_var(t_prev_col)
                - constant(1)
                - limbs_sum),
          );
          lookups.push(Lookup::push(
            sel.clone(),
            vec![constant(RANGE16), main_var(l0)],
          ));
          lookups.push(Lookup::push(
            sel.clone(),
            vec![constant(RANGE16), main_var(l1)],
          ));
          lookups.push(Lookup::push(
            sel.clone(),
            vec![constant(RANGE16), main_var(l2)],
          ));
          let mut pull_args = Vec::with_capacity(4 + width);
          pull_args.push(constant(RAM));
          pull_args.push(constant(width as u64));
          pull_args.push(ptr.to_expr());
          pull_args.push(main_var(t_prev_col));
          pull_args.extend(dest_cols.iter().copied().map(main_var));
          lookups.push(Lookup::pull(sel.clone(), pull_args));

          let mut push_args = Vec::with_capacity(4 + width);
          push_args.push(constant(RAM));
          push_args.push(constant(width as u64));
          push_args.push(ptr.to_expr());
          push_args.push(cur_ts.to_expr());
          push_args.extend(dest_cols.iter().copied().map(main_var));
          lookups.push(Lookup::push(sel.clone(), push_args));

          ts_cur = Some(RegExpr::Col(ts_next_col));
          for (&r, &col) in dest.iter().zip(&dest_cols) {
            env[r] = Some(RegExpr::Col(col));
          }
          read_sites.push(ReadSiteLayout {
            pc,
            width,
            enable_col: sel_col,
            value_cols: dest_cols.clone(),
            t_prev_col,
            limb_cols: [l0, l1, l2],
            ts_next_col,
          });
          ops.push(CompiledOp::Read {
            width,
            dest_cols,
            t_prev_col,
            limb_cols: [l0, l1, l2],
            ts_next_col,
          });
        },
        Instruction::Write { pointer, values, .. } => {
          let width = values.len();
          let ptr = env[*pointer].expect("defined reg");
          let new_vals: Vec<RegExpr> =
            values.iter().map(|&r| env[r].expect("defined reg")).collect();
          let old_cols: Vec<usize> = (0..width).map(|_| alloc_col()).collect();
          let t_prev_col = alloc_col();
          let l0 = alloc_col();
          let l1 = alloc_col();
          let l2 = alloc_col();
          let ts_next_col = alloc_col();
          let cur_ts = ts_cur.expect("mutable function clock");
          // Clock bump: ts_next = sel * (cur_ts + 1).
          constraints.push(
            main_var(ts_next_col)
              - sel.clone() * (cur_ts.to_expr() + constant(1)),
          );
          // 48-bit strict timestamp ordering.
          let limbs_sum = main_var(l0)
            + pow2_16.clone() * main_var(l1)
            + pow2_32.clone() * main_var(l2);
          constraints.push(
            sel.clone()
              * (cur_ts.to_expr()
                - main_var(t_prev_col)
                - constant(1)
                - limbs_sum),
          );
          lookups.push(Lookup::push(
            sel.clone(),
            vec![constant(RANGE16), main_var(l0)],
          ));
          lookups.push(Lookup::push(
            sel.clone(),
            vec![constant(RANGE16), main_var(l1)],
          ));
          lookups.push(Lookup::push(
            sel.clone(),
            vec![constant(RANGE16), main_var(l2)],
          ));
          let mut pull_args = Vec::with_capacity(4 + width);
          pull_args.push(constant(RAM));
          pull_args.push(constant(width as u64));
          pull_args.push(ptr.to_expr());
          pull_args.push(main_var(t_prev_col));
          pull_args.extend(old_cols.iter().copied().map(main_var));
          lookups.push(Lookup::pull(sel.clone(), pull_args));

          let mut push_args = Vec::with_capacity(4 + width);
          push_args.push(constant(RAM));
          push_args.push(constant(width as u64));
          push_args.push(ptr.to_expr());
          push_args.push(cur_ts.to_expr());
          push_args.extend(new_vals.iter().map(|v| v.to_expr()));
          lookups.push(Lookup::push(sel.clone(), push_args));

          ts_cur = Some(RegExpr::Col(ts_next_col));
          write_sites.push(WriteSiteLayout {
            pc,
            width,
            enable_col: sel_col,
            old_value_cols: old_cols.clone(),
            t_prev_col,
            limb_cols: [l0, l1, l2],
            ts_next_col,
          });
          ops.push(CompiledOp::Write {
            width,
            old_cols,
            t_prev_col,
            limb_cols: [l0, l1, l2],
            ts_next_col,
          });
        },
        Instruction::AllocSlice { init, len, dest, .. } => {
          let width = init.len();
          let init_exprs: Vec<RegExpr> =
            init.iter().map(|&r| env[r].expect("defined reg")).collect();
          let len_expr = env[*len].expect("defined reg");
          let cur_ts = ts_cur.expect("mutable function clock");
          let is_zero_len_col = alloc_col();
          let non_empty_col = alloc_col();
          let inv_len_col = alloc_col();
          let base_col = alloc_col();
          let t_after_col = alloc_col();
          let is_zero = main_var(is_zero_len_col);
          let non_empty = main_var(non_empty_col);
          let inv_len = main_var(inv_len_col);
          let base = main_var(base_col);
          let t_after = main_var(t_after_col);
          // All constraints degree <= 3:
          //   is_zero * (is_zero - 1) = 0
          //   is_zero * len = 0
          //   non_empty = sel * (1 - is_zero)
          //   non_empty * (1 - len * inv_len) = 0
          //   (sel - non_empty) * base = 0
          //   (sel - non_empty) * (t_after - cur_ts) = 0
          //   non_empty * (t_after - cur_ts - len) = 0
          constraints.push(is_zero.clone() * (is_zero.clone() - constant(1)));
          constraints.push(is_zero.clone() * len_expr.to_expr());
          constraints
            .push(non_empty.clone() - sel.clone() * (constant(1) - is_zero));
          constraints.push(
            non_empty.clone() * (constant(1) - len_expr.to_expr() * inv_len),
          );
          let empty_active = sel.clone() - non_empty.clone();
          constraints.push(empty_active.clone() * base.clone());
          constraints.push(empty_active * (t_after.clone() - cur_ts.to_expr()));
          constraints.push(
            non_empty.clone()
              * (t_after.clone() - cur_ts.to_expr() - len_expr.to_expr()),
          );
          let mut l_args = Vec::with_capacity(6 + width);
          l_args.push(constant(SLICE_INIT));
          l_args.push(constant(width as u64));
          l_args.push(cur_ts.to_expr());
          l_args.push(len_expr.to_expr());
          l_args.extend(init_exprs.iter().map(|v| v.to_expr()));
          l_args.push(base);
          l_args.push(t_after);
          lookups.push(Lookup::push(non_empty, l_args));

          ts_cur = Some(RegExpr::Col(t_after_col));
          env[dest[0]] = Some(RegExpr::Col(base_col));
          env[dest[1]] = Some(len_expr);
          alloc_slice_sites.push(AllocSliceSiteLayout {
            pc,
            width,
            enable_col: sel_col,
            is_zero_len_col,
            non_empty_col,
            inv_len_col,
            base_col,
            t_after_col,
          });
          ops.push(CompiledOp::AllocSlice {
            width,
            len: len_expr,
            is_zero_len_col,
            non_empty_col,
            inv_len_col,
            base_col,
            t_after_col,
          });
        },
        Instruction::SliceLen { slice, dest, .. } => {
          let len_expr = env[slice[1]].expect("defined reg");
          env[*dest] = Some(len_expr);
        },
        Instruction::SliceRead { slice, index, dest, .. } => {
          let width = dest.len();
          let base = env[slice[0]].expect("defined reg");
          let len = env[slice[1]].expect("defined reg");
          let idx = env[*index].expect("defined reg");
          let cur_ts = ts_cur.expect("mutable function clock");
          let idx_l0 = alloc_col();
          let idx_l1 = alloc_col();
          let idx_l2 = alloc_col();
          let rem_l0 = alloc_col();
          let rem_l1 = alloc_col();
          let rem_l2 = alloc_col();
          let eff_addr_col = alloc_col();
          let dest_cols: Vec<usize> = (0..width).map(|_| alloc_col()).collect();
          let t_prev_col = alloc_col();
          let ts_l0 = alloc_col();
          let ts_l1 = alloc_col();
          let ts_l2 = alloc_col();
          let ts_next_col = alloc_col();

          // 2-sided 48-bit RANGE16 bounds check: 0 <= idx < len in Nat (rejects len == 0!).
          let idx_sum = main_var(idx_l0)
            + pow2_16.clone() * main_var(idx_l1)
            + pow2_32.clone() * main_var(idx_l2);
          let rem_sum = main_var(rem_l0)
            + pow2_16.clone() * main_var(rem_l1)
            + pow2_32.clone() * main_var(rem_l2);
          constraints.push(sel.clone() * (idx.to_expr() - idx_sum));
          constraints.push(
            sel.clone()
              * (len.to_expr() - constant(1) - idx.to_expr() - rem_sum),
          );
          constraints.push(
            sel.clone()
              * (main_var(eff_addr_col) - base.to_expr() - idx.to_expr()),
          );
          // Clock bump & 48-bit strict timestamp ordering.
          constraints.push(
            main_var(ts_next_col)
              - sel.clone() * (cur_ts.to_expr() + constant(1)),
          );
          let ts_sum = main_var(ts_l0)
            + pow2_16.clone() * main_var(ts_l1)
            + pow2_32.clone() * main_var(ts_l2);
          constraints.push(
            sel.clone()
              * (cur_ts.to_expr()
                - main_var(t_prev_col)
                - constant(1)
                - ts_sum),
          );
          for limb in [
            idx_l0, idx_l1, idx_l2, rem_l0, rem_l1, rem_l2, ts_l0, ts_l1, ts_l2,
          ] {
            lookups.push(Lookup::push(
              sel.clone(),
              vec![constant(RANGE16), main_var(limb)],
            ));
          }
          let mut pull_args = Vec::with_capacity(4 + width);
          pull_args.push(constant(RAM));
          pull_args.push(constant(width as u64));
          pull_args.push(main_var(eff_addr_col));
          pull_args.push(main_var(t_prev_col));
          pull_args.extend(dest_cols.iter().copied().map(main_var));
          lookups.push(Lookup::pull(sel.clone(), pull_args));

          let mut push_args = Vec::with_capacity(4 + width);
          push_args.push(constant(RAM));
          push_args.push(constant(width as u64));
          push_args.push(main_var(eff_addr_col));
          push_args.push(cur_ts.to_expr());
          push_args.extend(dest_cols.iter().copied().map(main_var));
          lookups.push(Lookup::push(sel.clone(), push_args));

          ts_cur = Some(RegExpr::Col(ts_next_col));
          for (&r, &col) in dest.iter().zip(&dest_cols) {
            env[r] = Some(RegExpr::Col(col));
          }
          slice_read_sites.push(SliceReadSiteLayout {
            pc,
            width,
            enable_col: sel_col,
            idx_limb_cols: [idx_l0, idx_l1, idx_l2],
            rem_limb_cols: [rem_l0, rem_l1, rem_l2],
            eff_addr_col,
            value_cols: dest_cols.clone(),
            t_prev_col,
            ts_limb_cols: [ts_l0, ts_l1, ts_l2],
            ts_next_col,
          });
          ops.push(CompiledOp::SliceRead {
            width,
            base,
            len,
            index: idx,
            idx_limb_cols: [idx_l0, idx_l1, idx_l2],
            rem_limb_cols: [rem_l0, rem_l1, rem_l2],
            eff_addr_col,
            dest_cols,
            t_prev_col,
            ts_limb_cols: [ts_l0, ts_l1, ts_l2],
            ts_next_col,
          });
        },
        Instruction::SliceWrite { slice, index, values, .. } => {
          let width = values.len();
          let base = env[slice[0]].expect("defined reg");
          let len = env[slice[1]].expect("defined reg");
          let idx = env[*index].expect("defined reg");
          let new_vals: Vec<RegExpr> =
            values.iter().map(|&r| env[r].expect("defined reg")).collect();
          let cur_ts = ts_cur.expect("mutable function clock");
          let idx_l0 = alloc_col();
          let idx_l1 = alloc_col();
          let idx_l2 = alloc_col();
          let rem_l0 = alloc_col();
          let rem_l1 = alloc_col();
          let rem_l2 = alloc_col();
          let eff_addr_col = alloc_col();
          let old_cols: Vec<usize> = (0..width).map(|_| alloc_col()).collect();
          let t_prev_col = alloc_col();
          let ts_l0 = alloc_col();
          let ts_l1 = alloc_col();
          let ts_l2 = alloc_col();
          let ts_next_col = alloc_col();

          // 2-sided 48-bit RANGE16 bounds check: 0 <= idx < len in Nat.
          let idx_sum = main_var(idx_l0)
            + pow2_16.clone() * main_var(idx_l1)
            + pow2_32.clone() * main_var(idx_l2);
          let rem_sum = main_var(rem_l0)
            + pow2_16.clone() * main_var(rem_l1)
            + pow2_32.clone() * main_var(rem_l2);
          constraints.push(sel.clone() * (idx.to_expr() - idx_sum));
          constraints.push(
            sel.clone()
              * (len.to_expr() - constant(1) - idx.to_expr() - rem_sum),
          );
          constraints.push(
            sel.clone()
              * (main_var(eff_addr_col) - base.to_expr() - idx.to_expr()),
          );
          // Clock bump & 48-bit strict timestamp ordering.
          constraints.push(
            main_var(ts_next_col)
              - sel.clone() * (cur_ts.to_expr() + constant(1)),
          );
          let ts_sum = main_var(ts_l0)
            + pow2_16.clone() * main_var(ts_l1)
            + pow2_32.clone() * main_var(ts_l2);
          constraints.push(
            sel.clone()
              * (cur_ts.to_expr()
                - main_var(t_prev_col)
                - constant(1)
                - ts_sum),
          );
          for limb in [
            idx_l0, idx_l1, idx_l2, rem_l0, rem_l1, rem_l2, ts_l0, ts_l1, ts_l2,
          ] {
            lookups.push(Lookup::push(
              sel.clone(),
              vec![constant(RANGE16), main_var(limb)],
            ));
          }
          let mut pull_args = Vec::with_capacity(4 + width);
          pull_args.push(constant(RAM));
          pull_args.push(constant(width as u64));
          pull_args.push(main_var(eff_addr_col));
          pull_args.push(main_var(t_prev_col));
          pull_args.extend(old_cols.iter().copied().map(main_var));
          lookups.push(Lookup::pull(sel.clone(), pull_args));

          let mut push_args = Vec::with_capacity(4 + width);
          push_args.push(constant(RAM));
          push_args.push(constant(width as u64));
          push_args.push(main_var(eff_addr_col));
          push_args.push(cur_ts.to_expr());
          push_args.extend(new_vals.iter().map(|v| v.to_expr()));
          lookups.push(Lookup::push(sel.clone(), push_args));

          ts_cur = Some(RegExpr::Col(ts_next_col));
          slice_write_sites.push(SliceWriteSiteLayout {
            pc,
            width,
            enable_col: sel_col,
            idx_limb_cols: [idx_l0, idx_l1, idx_l2],
            rem_limb_cols: [rem_l0, rem_l1, rem_l2],
            eff_addr_col,
            old_value_cols: old_cols.clone(),
            t_prev_col,
            ts_limb_cols: [ts_l0, ts_l1, ts_l2],
            ts_next_col,
          });
          ops.push(CompiledOp::SliceWrite {
            width,
            base,
            len,
            index: idx,
            idx_limb_cols: [idx_l0, idx_l1, idx_l2],
            rem_limb_cols: [rem_l0, rem_l1, rem_l2],
            eff_addr_col,
            old_cols,
            t_prev_col,
            ts_limb_cols: [ts_l0, ts_l1, ts_l2],
            ts_next_col,
          });
        },
        Instruction::SliceSub { slice, start, len, dest, .. } => {
          let base = env[slice[0]].expect("defined reg");
          let parent_len = env[slice[1]].expect("defined reg");
          let start_expr = env[*start].expect("defined reg");
          let new_len_expr = env[*len].expect("defined reg");
          let s0 = alloc_col();
          let s1 = alloc_col();
          let s2 = alloc_col();
          let n0 = alloc_col();
          let n1 = alloc_col();
          let n2 = alloc_col();
          let r0 = alloc_col();
          let r1 = alloc_col();
          let r2 = alloc_col();
          let is_zero_new_col = alloc_col();
          let non_empty_new_col = alloc_col();
          let inv_new_col = alloc_col();
          let out_base_col = alloc_col();

          // 3-sided 48-bit RANGE16 bounds check: start + new_len <= parent_len in Nat.
          let start_sum = main_var(s0)
            + pow2_16.clone() * main_var(s1)
            + pow2_32.clone() * main_var(s2);
          let new_len_sum = main_var(n0)
            + pow2_16.clone() * main_var(n1)
            + pow2_32.clone() * main_var(n2);
          let rem_sum = main_var(r0)
            + pow2_16.clone() * main_var(r1)
            + pow2_32.clone() * main_var(r2);
          constraints.push(sel.clone() * (start_expr.to_expr() - start_sum));
          constraints
            .push(sel.clone() * (new_len_expr.to_expr() - new_len_sum));
          constraints.push(
            sel.clone()
              * (parent_len.to_expr()
                - start_expr.to_expr()
                - new_len_expr.to_expr()
                - rem_sum),
          );
          for limb in [s0, s1, s2, n0, n1, n2, r0, r1, r2] {
            lookups.push(Lookup::push(
              sel.clone(),
              vec![constant(RANGE16), main_var(limb)],
            ));
          }
          // Zero-length canonicalization (all constraints degree <= 3):
          //   out_base = 0 if new_len == 0 else base + start.
          let is_zero = main_var(is_zero_new_col);
          let non_empty = main_var(non_empty_new_col);
          let inv_new = main_var(inv_new_col);
          let out_base = main_var(out_base_col);
          constraints.push(is_zero.clone() * (is_zero.clone() - constant(1)));
          constraints.push(is_zero.clone() * new_len_expr.to_expr());
          constraints
            .push(non_empty.clone() - sel.clone() * (constant(1) - is_zero));
          constraints.push(
            non_empty.clone()
              * (constant(1) - new_len_expr.to_expr() * inv_new),
          );
          constraints
            .push((sel.clone() - non_empty.clone()) * out_base.clone());
          constraints.push(
            non_empty * (out_base - base.to_expr() - start_expr.to_expr()),
          );

          env[dest[0]] = Some(RegExpr::Col(out_base_col));
          env[dest[1]] = Some(new_len_expr);
          slice_sub_sites.push(SliceSubSiteLayout {
            pc,
            enable_col: sel_col,
            start_limb_cols: [s0, s1, s2],
            new_len_limb_cols: [n0, n1, n2],
            rem_limb_cols: [r0, r1, r2],
            is_zero_new_col,
            non_empty_new_col,
            inv_new_col,
            out_base_col,
          });
          ops.push(CompiledOp::SliceSub {
            base,
            parent_len,
            start: start_expr,
            new_len: new_len_expr,
            start_limb_cols: [s0, s1, s2],
            new_len_limb_cols: [n0, n1, n2],
            rem_limb_cols: [r0, r1, r2],
            is_zero_new_col,
            non_empty_new_col,
            inv_new_col,
            out_base_col,
          });
        },
        Instruction::Call { function: callee, args, dest } => {
          let arg_exprs: Vec<RegExpr> =
            args.iter().map(|&r| env[r].expect("defined reg")).collect();
          let dest_cols: Vec<usize> =
            (0..dest.len()).map(|_| alloc_col()).collect();
          if *callee < num_functions && checked.is_mutable(*callee) {
            let t_call_out = alloc_col();
            let cur_ts = ts_cur.expect("mutable function clock");
            let mut l_args =
              Vec::with_capacity(4 + arg_exprs.len() + dest_cols.len());
            l_args.push(constant(CALL));
            l_args.push(constant(*callee as u64));
            l_args.push(cur_ts.to_expr());
            l_args.extend(arg_exprs.iter().map(|v| v.to_expr()));
            l_args.push(main_var(t_call_out));
            l_args.extend(dest_cols.iter().copied().map(main_var));
            lookups.push(Lookup::push(sel.clone(), l_args));
            ts_cur = Some(RegExpr::Col(t_call_out));
            ops.push(CompiledOp::CallMutable {
              callee: *callee,
              t_out_col: t_call_out,
              dest_cols: dest_cols.clone(),
            });
          } else if *callee < num_functions && program_no_memoize {
            let mut l_args =
              Vec::with_capacity(2 + arg_exprs.len() + dest_cols.len());
            l_args.push(constant(CALL));
            l_args.push(constant(*callee as u64));
            l_args.extend(arg_exprs.iter().map(|v| v.to_expr()));
            l_args.extend(dest_cols.iter().copied().map(main_var));
            lookups.push(Lookup::push(sel.clone(), l_args));
            ops.push(CompiledOp::CallPurePush {
              callee: *callee,
              dest_cols: dest_cols.clone(),
            });
          } else {
            let mut l_args =
              Vec::with_capacity(2 + arg_exprs.len() + dest_cols.len());
            l_args.push(constant(CALL));
            l_args.push(constant(*callee as u64));
            l_args.extend(arg_exprs.iter().map(|v| v.to_expr()));
            l_args.extend(dest_cols.iter().copied().map(main_var));
            lookups.push(Lookup::push(sel.clone(), l_args));
            ops.push(CompiledOp::CallPure {
              callee: *callee,
              args: arg_exprs,
              dest_cols: dest_cols.clone(),
            });
          }
          for (&r, &col) in dest.iter().zip(&dest_cols) {
            env[r] = Some(RegExpr::Col(col));
          }
        },
        Instruction::Hint { key, dest, .. } => {
          let key_exprs: Vec<RegExpr> =
            key.iter().map(|&r| env[r].expect("defined reg")).collect();
          let dest_cols: Vec<usize> =
            (0..dest.len()).map(|_| alloc_col()).collect();
          for (&r, &col) in dest.iter().zip(&dest_cols) {
            env[r] = Some(RegExpr::Col(col));
          }
          ops.push(CompiledOp::Hint { pc, key: key_exprs, dest_cols });
        },
        Instruction::Branch { tests, .. } if !tests.is_empty() => {
          let mut test_cols = Vec::with_capacity(tests.len());
          for &(reg, val) in tests {
            let reg_expr = env[reg].expect("defined reg");
            let eq_col = alloc_col();
            let inv_col = alloc_col();
            let diff = reg_expr.to_expr() - constant(val);
            constraints
              .push(main_var(eq_col) * (main_var(eq_col) - constant(1)));
            constraints.push(main_var(eq_col) * diff.clone());
            constraints.push(
              sel.clone() * (constant(1) - main_var(eq_col))
                - diff * main_var(inv_col),
            );
            test_cols.push(BranchTestCols {
              reg: reg_expr,
              value: val,
              eq_col,
              inv_col,
            });
          }
          let mut and_cols = Vec::new();
          let mut all_col = test_cols[0].eq_col;
          for tc in &test_cols[1..] {
            let next_and = alloc_col();
            constraints.push(
              main_var(next_and) - main_var(all_col) * main_var(tc.eq_col),
            );
            and_cols.push(next_and);
            all_col = next_and;
          }
          let taken_flow_col = alloc_col();
          let other_flow_col = alloc_col();
          constraints
            .push(main_var(taken_flow_col) - sel.clone() * main_var(all_col));
          constraints.push(
            main_var(other_flow_col) + main_var(taken_flow_col) - sel.clone(),
          );
          let taken_target = raw.succs[0];
          let other_target = raw.succs[1];
          incoming[taken_target].push((taken_flow_col, env.clone(), ts_cur));
          incoming[other_target].push((other_flow_col, env.clone(), ts_cur));
          term = Some(BlockTerm::Branch {
            tests: test_cols,
            and_cols,
            taken_target,
            taken_flow_col,
            other_target,
            other_flow_col,
          });
        },
        Instruction::Branch { .. } => {
          // Empty test list: unconditional fallthrough.
        },
        Instruction::Jump { .. } => {
          let target = raw.succs[0];
          incoming[target].push((sel_col, env.clone(), ts_cur));
          term = Some(BlockTerm::Fallthrough { target });
        },
        Instruction::Ret { value } => {
          let ret_vals: Vec<RegExpr> =
            value.iter().map(|&r| env[r].expect("defined reg")).collect();
          return_terms.push((sel_col, ret_vals.clone(), ts_cur));
          term = Some(BlockTerm::Ret { values: ret_vals, ts_out: ts_cur });
        },
        Instruction::Fail { .. } => {
          constraints.push(sel.clone());
          term = Some(BlockTerm::Fail);
        },
      }
    }

    let term = match term {
      Some(t) => t,
      None => {
        let target = raw.succs[0];
        incoming[target].push((sel_col, env, ts_cur));
        BlockTerm::Fallthrough { target }
      },
    };

    compiled_blocks.push(CompiledBlock {
      sel_col,
      sel_is_sum,
      incoming_flows,
      phis,
      ops,
      term,
    });
  }

  // Tie active and return columns to the sum of return blocks.
  if return_terms.is_empty() {
    constraints.push(active);
  } else {
    let mut ret_sel_sum = main_var(return_terms[0].0);
    for (sc, _, _) in &return_terms[1..] {
      ret_sel_sum = ret_sel_sum + main_var(*sc);
    }
    constraints.push(active - ret_sel_sum);

    for (j, &out_col) in out_cols.iter().enumerate() {
      let mut sum =
        main_var(return_terms[0].0) * return_terms[0].1[j].to_expr();
      for (sc, vals, _) in &return_terms[1..] {
        sum = sum + main_var(*sc) * vals[j].to_expr();
      }
      constraints.push(main_var(out_col) - sum);
    }
    if let Some(tout_col) = t_out_col {
      let mut sum =
        main_var(return_terms[0].0) * return_terms[0].2.unwrap().to_expr();
      for (sc, _, ts) in &return_terms[1..] {
        sum = sum + main_var(*sc) * ts.unwrap().to_expr();
      }
      constraints.push(main_var(tout_col) - sum);
    }
  }

  let main_width = next_col;
  if u32::try_from(main_width).is_err() {
    return Err(format!("{}: chip width overflow", f.name));
  }

  let layout = FunctionChipLayout {
    fn_id,
    circuit_index: fn_id,
    name: f.name.clone(),
    is_mutable: f.is_mutable,
    no_memoize: program_no_memoize,
    main_width,
    active_col,
    mult_col,
    t_in_col,
    t0_col,
    t_out_col,
    arg_cols,
    out_cols,
    alloc_sites,
    read_sites,
    write_sites,
    alloc_slice_sites,
    slice_read_sites,
    slice_write_sites,
    slice_sub_sites,
  };
  let circuit =
    CircuitInputs { main_width, constraints, lookups, ..Default::default() };
  Ok((CompiledFunction { layout, blocks: compiled_blocks }, circuit))
}

// ---------------------------------------------------------------------------
// Witness population (pure linear scan for mutable chips; memoized for pure chips)

fn populate_pure_function_trace<B: WitnessField>(
  checked: &CheckedProgram<B>,
  compiled: &CompiledFunction,
  record: &Execution<B>,
  range16_counts: &mut [u64],
) -> Result<RowMajorMatrix<Val>, String> {
  let fn_id = compiled.layout.fn_id;
  let width = compiled.layout.main_width;
  let table = &record.queries.tables[fn_id];
  let n_rows = table.len();
  if n_rows == 0 {
    return Ok(RowMajorMatrix::new(Vec::new(), width));
  }
  let height = n_rows
    .checked_next_power_of_two()
    .ok_or("function trace height overflow")?;
  let mut values = Val::zero_vec(
    height.checked_mul(width).ok_or("function trace size overflow")?,
  );
  let mut in_buf = Vec::new();
  let mut out_buf = Vec::new();
  let mut row_idx = 0usize;
  let mut result = Ok(());
  record.queries.for_each_row_in(
    fn_id,
    &mut in_buf,
    &mut out_buf,
    |args, out, mult| {
      if result.is_err() {
        return;
      }
      let row = &mut values[row_idx * width..(row_idx + 1) * width];
      row[compiled.layout.active_col] = Val::ONE;
      row[compiled.layout.mult_col.unwrap()] = Val::from_u64(mult);
      for (&col, &v) in compiled.layout.arg_cols.iter().zip(args) {
        row[col] = B::into_stark(v);
      }
      if let Err(e) = populate_function_row(
        checked,
        compiled,
        record,
        row,
        None,
        &[],
        &[],
        range16_counts,
      ) {
        result = Err(e);
        return;
      }
      for (&col, &expected) in compiled.layout.out_cols.iter().zip(out) {
        if row[col] != B::into_stark(expected) {
          result = Err(format!(
            "{}: witness output mismatch at row {row_idx}",
            compiled.layout.name
          ));
          return;
        }
      }
      row_idx += 1;
    },
  );
  result?;
  Ok(RowMajorMatrix::new(values, width))
}

fn populate_push_pure_function_trace<B: WitnessField>(
  checked: &CheckedProgram<B>,
  compiled: &CompiledFunction,
  record: &Execution<B>,
  range16_counts: &mut [u64],
) -> Result<RowMajorMatrix<Val>, String> {
  let fn_id = compiled.layout.fn_id;
  let width = compiled.layout.main_width;
  let Some(table) = record.mutable_queries.table(fn_id) else {
    return Ok(RowMajorMatrix::new(Vec::new(), width));
  };
  let n_rows = table.len();
  if n_rows == 0 {
    return Ok(RowMajorMatrix::new(Vec::new(), width));
  }
  let height = n_rows
    .checked_next_power_of_two()
    .ok_or("no_memoize function trace height overflow")?;
  let mut values = Val::zero_vec(
    height
      .checked_mul(width)
      .ok_or("no_memoize function trace size overflow")?,
  );
  for (row_idx, rec) in table.iter().enumerate() {
    let row = &mut values[row_idx * width..(row_idx + 1) * width];
    row[compiled.layout.active_col] = Val::ONE;
    for (&col, &v) in compiled.layout.arg_cols.iter().zip(rec.args) {
      row[col] = B::into_stark(v);
    }
    populate_function_row(
      checked,
      compiled,
      record,
      row,
      None,
      &[],
      rec.mutable_subcalls,
      range16_counts,
    )?;
    for (&col, &expected) in compiled.layout.out_cols.iter().zip(rec.output) {
      if row[col] != B::into_stark(expected) {
        return Err(format!(
          "{}: witness output mismatch at row {row_idx}",
          compiled.layout.name
        ));
      }
    }
  }
  Ok(RowMajorMatrix::new(values, width))
}

fn populate_mutable_function_trace<B: WitnessField>(
  checked: &CheckedProgram<B>,
  compiled: &CompiledFunction,
  record: &Execution<B>,
  range16_counts: &mut [u64],
) -> Result<RowMajorMatrix<Val>, String> {
  let fn_id = compiled.layout.fn_id;
  let width = compiled.layout.main_width;
  let Some(table) = record.mutable_queries.table(fn_id) else {
    return Ok(RowMajorMatrix::new(Vec::new(), width));
  };
  let n_rows = table.len();
  if n_rows == 0 {
    return Ok(RowMajorMatrix::new(Vec::new(), width));
  }
  let height = n_rows
    .checked_next_power_of_two()
    .ok_or("mutable function trace height overflow")?;
  let mut values = Val::zero_vec(
    height.checked_mul(width).ok_or("mutable function trace size overflow")?,
  );
  for (row_idx, rec) in table.iter().enumerate() {
    let row = &mut values[row_idx * width..(row_idx + 1) * width];
    row[compiled.layout.active_col] = Val::ONE;
    row[compiled.layout.t_in_col.unwrap()] = Val::from_u64(rec.t_in);
    row[compiled.layout.t0_col.unwrap()] = Val::from_u64(rec.t_in + 1);
    for (&col, &v) in compiled.layout.arg_cols.iter().zip(rec.args) {
      row[col] = B::into_stark(v);
    }
    populate_function_row(
      checked,
      compiled,
      record,
      row,
      Some(rec.t_in + 1),
      rec.direct_ram_events,
      rec.mutable_subcalls,
      range16_counts,
    )?;
    if row[compiled.layout.t_out_col.unwrap()] != Val::from_u64(rec.t_out) {
      return Err(format!(
        "{}: witness t_out mismatch at row {row_idx}",
        compiled.layout.name
      ));
    }
    for (&col, &expected) in compiled.layout.out_cols.iter().zip(rec.output) {
      if row[col] != B::into_stark(expected) {
        return Err(format!(
          "{}: witness output mismatch at row {row_idx}",
          compiled.layout.name
        ));
      }
    }
  }
  Ok(RowMajorMatrix::new(values, width))
}

#[allow(clippy::too_many_arguments)]
fn populate_function_row<B: WitnessField>(
  checked: &CheckedProgram<B>,
  compiled: &CompiledFunction,
  record: &Execution<B>,
  row: &mut [Val],
  mut cur_ts: Option<u64>,
  direct_ram_events: &[usize],
  mutable_subcalls: &[(usize, usize)],
  range16_counts: &mut [u64],
) -> Result<(), String> {
  let stark_field = NativeField::<Val>::new();
  let mut ram_cursor = 0usize;
  let mut subcall_cursor = 0usize;
  let mut block_active = vec![false; compiled.blocks.len()];
  block_active[0] = true;

  for (bi, block) in compiled.blocks.iter().enumerate() {
    if !block_active[bi] {
      continue;
    }
    if block.sel_is_sum {
      let mut sum = Val::ZERO;
      for &fc in &block.incoming_flows {
        sum += row[fc];
      }
      row[block.sel_col] = sum;
    }
    debug_assert_eq!(row[block.sel_col], Val::ONE);

    for phi in &block.phis {
      let mut sum = Val::ZERO;
      for &(fc, expr) in &phi.sources {
        sum += row[fc] * expr.eval(row);
      }
      row[phi.dest_col] = sum;
    }

    for op in &block.ops {
      match op {
        CompiledOp::Neg { dest_col, src } => {
          row[*dest_col] = Val::ZERO - src.eval(row);
        },
        CompiledOp::Add { dest_col, left, right } => {
          row[*dest_col] = left.eval(row) + right.eval(row);
        },
        CompiledOp::Sub { dest_col, left, right } => {
          row[*dest_col] = left.eval(row) - right.eval(row);
        },
        CompiledOp::Mul { dest_col, left, right } => {
          row[*dest_col] = left.eval(row) * right.eval(row);
        },
        CompiledOp::Div { dest_col, inv_col, left, right } => {
          let r = right.eval(row);
          let inv = stark_field
            .inverse(r)
            .ok_or_else(|| "division by zero in witness".to_owned())?;
          row[*inv_col] = inv;
          row[*dest_col] = left.eval(row) * inv;
        },
        CompiledOp::EqTest { dest_col, inv_col, left, right } => {
          let diff = left.eval(row) - right.eval(row);
          if diff == Val::ZERO {
            row[*dest_col] = Val::ONE;
            row[*inv_col] = Val::ZERO;
          } else {
            row[*dest_col] = Val::ZERO;
            row[*inv_col] = stark_field.inverse(diff).unwrap();
          }
        },
        CompiledOp::Store { values, addr_col, .. } => {
          let field = checked.field;
          let words: Vec<B::Element> = values
            .iter()
            .map(|v| field.from_u64(v.eval(row).as_canonical_u64()))
            .collect();
          let addr = record.memory.address_of(&words).ok_or_else(|| {
            "missing ROM cell during witness population".to_owned()
          })?;
          row[*addr_col] = Val::from_usize(addr);
        },
        CompiledOp::Load { width, pointer, dest_cols } => {
          let addr = usize::try_from(pointer.eval(row).as_canonical_u64())
            .map_err(|_e| "ROM address overflow")?;
          let mut buf = vec![checked.field.zero(); *width];
          if !record.memory.read_words_by_width(*width, addr, &mut buf) {
            return Err(
              "dangling ROM pointer during witness population".into(),
            );
          }
          for (&col, &val) in dest_cols.iter().zip(&buf) {
            row[col] = B::into_stark(val);
          }
        },
        CompiledOp::Alloc { width, addr_col, ts_next_col } => {
          let ev_idx = *direct_ram_events
            .get(ram_cursor)
            .ok_or("missing direct RAM event for Alloc")?;
          ram_cursor += 1;
          let ev = record
            .ram
            .log()
            .get(ev_idx)
            .ok_or("RAM log index out of bounds")?;
          let ts = cur_ts.expect("mutable clock");
          if ev.kind != RamOpKind::Alloc
            || ev.width != *width
            || ev.cur_ts != ts
          {
            return Err("RAM log mismatch at Alloc".into());
          }
          row[*addr_col] = Val::from_usize(ev.addr);
          row[*ts_next_col] = Val::from_u64(ts + 1);
          cur_ts = Some(ts + 1);
        },
        CompiledOp::Read {
          width,
          dest_cols,
          t_prev_col,
          limb_cols,
          ts_next_col,
        } => {
          let ev_idx = *direct_ram_events
            .get(ram_cursor)
            .ok_or("missing direct RAM event for Read")?;
          ram_cursor += 1;
          let ev = record
            .ram
            .log()
            .get(ev_idx)
            .ok_or("RAM log index out of bounds")?;
          let ts = cur_ts.expect("mutable clock");
          if ev.kind != RamOpKind::Read || ev.width != *width || ev.cur_ts != ts
          {
            return Err("RAM log mismatch at Read".into());
          }
          for (&col, &val) in dest_cols.iter().zip(ev.old_words) {
            row[col] = B::into_stark(val);
          }
          let limbs = record_ts_delta_limbs(ts, ev.prev_ts, range16_counts)?;
          row[*t_prev_col] = Val::from_u64(ev.prev_ts);
          row[limb_cols[0]] = Val::from_u64(limbs[0]);
          row[limb_cols[1]] = Val::from_u64(limbs[1]);
          row[limb_cols[2]] = Val::from_u64(limbs[2]);
          row[*ts_next_col] = Val::from_u64(ts + 1);
          cur_ts = Some(ts + 1);
        },
        CompiledOp::Write {
          width,
          old_cols,
          t_prev_col,
          limb_cols,
          ts_next_col,
        } => {
          let ev_idx = *direct_ram_events
            .get(ram_cursor)
            .ok_or("missing direct RAM event for Write")?;
          ram_cursor += 1;
          let ev = record
            .ram
            .log()
            .get(ev_idx)
            .ok_or("RAM log index out of bounds")?;
          let ts = cur_ts.expect("mutable clock");
          if ev.kind != RamOpKind::Write
            || ev.width != *width
            || ev.cur_ts != ts
          {
            return Err("RAM log mismatch at Write".into());
          }
          for (&col, &val) in old_cols.iter().zip(ev.old_words) {
            row[col] = B::into_stark(val);
          }
          let limbs = record_ts_delta_limbs(ts, ev.prev_ts, range16_counts)?;
          row[*t_prev_col] = Val::from_u64(ev.prev_ts);
          row[limb_cols[0]] = Val::from_u64(limbs[0]);
          row[limb_cols[1]] = Val::from_u64(limbs[1]);
          row[limb_cols[2]] = Val::from_u64(limbs[2]);
          row[*ts_next_col] = Val::from_u64(ts + 1);
          cur_ts = Some(ts + 1);
        },
        CompiledOp::AllocSlice {
          width,
          len,
          is_zero_len_col,
          non_empty_col,
          inv_len_col,
          base_col,
          t_after_col,
        } => {
          let ts = cur_ts.expect("mutable clock");
          let len_val = len.eval(row);
          let len_u64 = len_val.as_canonical_u64();
          if len_u64 == 0 {
            row[*is_zero_len_col] = Val::ONE;
            row[*non_empty_col] = Val::ZERO;
            row[*inv_len_col] = Val::ZERO;
            row[*base_col] = Val::ZERO;
            row[*t_after_col] = Val::from_u64(ts);
          } else {
            let ev_idx = *direct_ram_events
              .get(ram_cursor)
              .ok_or("missing direct RAM event for AllocSlice")?;
            ram_cursor += 1;
            let ev = record
              .ram
              .log()
              .get(ev_idx)
              .ok_or("RAM log index out of bounds")?;
            if ev.kind != RamOpKind::Alloc
              || ev.width != *width
              || ev.cur_ts != ts
            {
              return Err("RAM log mismatch at AllocSlice".into());
            }
            row[*is_zero_len_col] = Val::ZERO;
            row[*non_empty_col] = Val::ONE;
            row[*inv_len_col] = stark_field.inverse(len_val).unwrap();
            row[*base_col] = Val::from_usize(ev.addr);
            let t_after =
              ts.checked_add(len_u64).ok_or("AllocSlice timestamp overflow")?;
            row[*t_after_col] = Val::from_u64(t_after);
            cur_ts = Some(t_after);
          }
        },
        CompiledOp::SliceRead {
          width,
          base,
          len,
          index,
          idx_limb_cols,
          rem_limb_cols,
          eff_addr_col,
          dest_cols,
          t_prev_col,
          ts_limb_cols,
          ts_next_col,
        } => {
          let base_u64 = base.eval(row).as_canonical_u64();
          let len_u64 = len.eval(row).as_canonical_u64();
          let idx_u64 = index.eval(row).as_canonical_u64();
          if idx_u64 >= len_u64 {
            return Err("SliceRead index out of bounds in witness".into());
          }
          let idx_limbs =
            record_u48_limbs(idx_u64, range16_counts, "SliceRead index")?;
          let rem_limbs = record_u48_limbs(
            len_u64 - 1 - idx_u64,
            range16_counts,
            "SliceRead remaining",
          )?;
          for i in 0..3 {
            row[idx_limb_cols[i]] = Val::from_u64(idx_limbs[i]);
            row[rem_limb_cols[i]] = Val::from_u64(rem_limbs[i]);
          }
          let eff_addr = base_u64 + idx_u64;
          row[*eff_addr_col] = Val::from_u64(eff_addr);

          let ev_idx = *direct_ram_events
            .get(ram_cursor)
            .ok_or("missing direct RAM event for SliceRead")?;
          ram_cursor += 1;
          let ev = record
            .ram
            .log()
            .get(ev_idx)
            .ok_or("RAM log index out of bounds")?;
          let ts = cur_ts.expect("mutable clock");
          if ev.kind != RamOpKind::Read
            || ev.width != *width
            || ev.cur_ts != ts
            || u64::try_from(ev.addr).ok() != Some(eff_addr)
          {
            return Err("RAM log mismatch at SliceRead".into());
          }
          for (&col, &val) in dest_cols.iter().zip(ev.old_words) {
            row[col] = B::into_stark(val);
          }
          let ts_limbs = record_ts_delta_limbs(ts, ev.prev_ts, range16_counts)?;
          row[*t_prev_col] = Val::from_u64(ev.prev_ts);
          for i in 0..3 {
            row[ts_limb_cols[i]] = Val::from_u64(ts_limbs[i]);
          }
          row[*ts_next_col] = Val::from_u64(ts + 1);
          cur_ts = Some(ts + 1);
        },
        CompiledOp::SliceWrite {
          width,
          base,
          len,
          index,
          idx_limb_cols,
          rem_limb_cols,
          eff_addr_col,
          old_cols,
          t_prev_col,
          ts_limb_cols,
          ts_next_col,
        } => {
          let base_u64 = base.eval(row).as_canonical_u64();
          let len_u64 = len.eval(row).as_canonical_u64();
          let idx_u64 = index.eval(row).as_canonical_u64();
          if idx_u64 >= len_u64 {
            return Err("SliceWrite index out of bounds in witness".into());
          }
          let idx_limbs =
            record_u48_limbs(idx_u64, range16_counts, "SliceWrite index")?;
          let rem_limbs = record_u48_limbs(
            len_u64 - 1 - idx_u64,
            range16_counts,
            "SliceWrite remaining",
          )?;
          for i in 0..3 {
            row[idx_limb_cols[i]] = Val::from_u64(idx_limbs[i]);
            row[rem_limb_cols[i]] = Val::from_u64(rem_limbs[i]);
          }
          let eff_addr = base_u64 + idx_u64;
          row[*eff_addr_col] = Val::from_u64(eff_addr);

          let ev_idx = *direct_ram_events
            .get(ram_cursor)
            .ok_or("missing direct RAM event for SliceWrite")?;
          ram_cursor += 1;
          let ev = record
            .ram
            .log()
            .get(ev_idx)
            .ok_or("RAM log index out of bounds")?;
          let ts = cur_ts.expect("mutable clock");
          if ev.kind != RamOpKind::Write
            || ev.width != *width
            || ev.cur_ts != ts
            || u64::try_from(ev.addr).ok() != Some(eff_addr)
          {
            return Err("RAM log mismatch at SliceWrite".into());
          }
          for (&col, &val) in old_cols.iter().zip(ev.old_words) {
            row[col] = B::into_stark(val);
          }
          let ts_limbs = record_ts_delta_limbs(ts, ev.prev_ts, range16_counts)?;
          row[*t_prev_col] = Val::from_u64(ev.prev_ts);
          for i in 0..3 {
            row[ts_limb_cols[i]] = Val::from_u64(ts_limbs[i]);
          }
          row[*ts_next_col] = Val::from_u64(ts + 1);
          cur_ts = Some(ts + 1);
        },
        CompiledOp::SliceSub {
          base,
          parent_len,
          start,
          new_len,
          start_limb_cols,
          new_len_limb_cols,
          rem_limb_cols,
          is_zero_new_col,
          non_empty_new_col,
          inv_new_col,
          out_base_col,
        } => {
          let base_u64 = base.eval(row).as_canonical_u64();
          let parent_len_u64 = parent_len.eval(row).as_canonical_u64();
          let start_u64 = start.eval(row).as_canonical_u64();
          let new_len_val = new_len.eval(row);
          let new_len_u64 = new_len_val.as_canonical_u64();
          if u128::from(start_u64) + u128::from(new_len_u64)
            > u128::from(parent_len_u64)
          {
            return Err("SliceSub out of bounds in witness".into());
          }
          let rem_u64 = parent_len_u64 - start_u64 - new_len_u64;
          let start_limbs =
            record_u48_limbs(start_u64, range16_counts, "SliceSub start")?;
          let new_len_limbs =
            record_u48_limbs(new_len_u64, range16_counts, "SliceSub len")?;
          let rem_limbs =
            record_u48_limbs(rem_u64, range16_counts, "SliceSub remaining")?;
          for i in 0..3 {
            row[start_limb_cols[i]] = Val::from_u64(start_limbs[i]);
            row[new_len_limb_cols[i]] = Val::from_u64(new_len_limbs[i]);
            row[rem_limb_cols[i]] = Val::from_u64(rem_limbs[i]);
          }
          if new_len_u64 == 0 {
            row[*is_zero_new_col] = Val::ONE;
            row[*non_empty_new_col] = Val::ZERO;
            row[*inv_new_col] = Val::ZERO;
            row[*out_base_col] = Val::ZERO;
          } else {
            row[*is_zero_new_col] = Val::ZERO;
            row[*non_empty_new_col] = Val::ONE;
            row[*inv_new_col] = stark_field.inverse(new_len_val).unwrap();
            row[*out_base_col] = Val::from_u64(base_u64 + start_u64);
          }
        },
        CompiledOp::CallPure { callee, args, dest_cols } => {
          let field = checked.field;
          let key_args: Vec<B::Element> = args
            .iter()
            .map(|v| field.from_u64(v.eval(row).as_canonical_u64()))
            .collect();
          let out = record
            .queries
            .get(&crate::QueryInput { function: *callee, args: key_args })
            .ok_or_else(|| {
              format!("missing pure query for callable {callee}")
            })?;
          for (&col, &val) in dest_cols.iter().zip(out.output.iter()) {
            row[col] = B::into_stark(val);
          }
        },
        CompiledOp::CallPurePush { callee, dest_cols } => {
          let &(sub_fn, sub_idx) = mutable_subcalls
            .get(subcall_cursor)
            .ok_or("missing push-log pure subcall record")?;
          subcall_cursor += 1;
          if sub_fn != *callee {
            return Err("push-log pure subcall callee mismatch".into());
          }
          let sub_rec = record
            .mutable_queries
            .table(*callee)
            .and_then(|t| t.get(sub_idx))
            .ok_or("push-log pure subcall record index out of bounds")?;
          for (&col, &val) in dest_cols.iter().zip(sub_rec.output) {
            row[col] = B::into_stark(val);
          }
        },
        CompiledOp::CallMutable { callee, t_out_col, dest_cols } => {
          let &(sub_fn, sub_idx) = mutable_subcalls
            .get(subcall_cursor)
            .ok_or("missing mutable subcall record")?;
          subcall_cursor += 1;
          if sub_fn != *callee {
            return Err("mutable subcall callee mismatch".into());
          }
          let sub_rec = record
            .mutable_queries
            .table(*callee)
            .and_then(|t| t.get(sub_idx))
            .ok_or("mutable subcall record index out of bounds")?;
          let ts = cur_ts.expect("mutable clock");
          if sub_rec.t_in != ts {
            return Err("mutable subcall t_in mismatch".into());
          }
          row[*t_out_col] = Val::from_u64(sub_rec.t_out);
          for (&col, &val) in dest_cols.iter().zip(sub_rec.output) {
            row[col] = B::into_stark(val);
          }
          cur_ts = Some(sub_rec.t_out);
        },
        CompiledOp::Hint { pc, key, dest_cols } => {
          let field = checked.field;
          let key_vals: Vec<B::Element> = key
            .iter()
            .map(|v| field.from_u64(v.eval(row).as_canonical_u64()))
            .collect();
          let mut out_vals = vec![field.zero(); dest_cols.len()];
          let site = record.hints.sites[compiled.layout.fn_id][*pc]
            .as_ref()
            .ok_or("missing hint site")?;
          site.evaluate(&key_vals, &mut out_vals, field)?;
          for (&col, &val) in dest_cols.iter().zip(&out_vals) {
            row[col] = B::into_stark(val);
          }
        },
      }
    }

    match &block.term {
      BlockTerm::Fallthrough { target, .. } => {
        block_active[*target] = true;
      },
      BlockTerm::Branch {
        tests,
        and_cols,
        taken_target,
        taken_flow_col,
        other_target,
        other_flow_col,
      } => {
        let mut all = true;
        for tc in tests {
          let diff = tc.reg.eval(row) - Val::from_u64(tc.value);
          if diff == Val::ZERO {
            row[tc.eq_col] = Val::ONE;
            row[tc.inv_col] = Val::ZERO;
          } else {
            row[tc.eq_col] = Val::ZERO;
            row[tc.inv_col] = stark_field.inverse(diff).unwrap();
            all = false;
          }
        }
        let mut running = row[tests[0].eq_col];
        for (tc, &and_col) in tests[1..].iter().zip(and_cols) {
          running *= row[tc.eq_col];
          row[and_col] = running;
        }
        if all {
          row[*taken_flow_col] = Val::ONE;
          row[*other_flow_col] = Val::ZERO;
          block_active[*taken_target] = true;
        } else {
          row[*taken_flow_col] = Val::ZERO;
          row[*other_flow_col] = Val::ONE;
          block_active[*other_target] = true;
        }
      },
      BlockTerm::Ret { values, ts_out } => {
        for (&out_col, val) in compiled.layout.out_cols.iter().zip(values) {
          row[out_col] = val.eval(row);
        }
        if let Some(tout_col) = compiled.layout.t_out_col {
          row[tout_col] = ts_out.unwrap().eval(row);
        }
      },
      BlockTerm::Fail => {
        return Err("executed Fail block during witness population".into());
      },
    }
  }

  if ram_cursor != direct_ram_events.len() {
    return Err(
      "unconsumed direct RAM events during witness population".into(),
    );
  }
  if subcall_cursor != mutable_subcalls.len() {
    return Err("unconsumed mutable subcalls during witness population".into());
  }
  Ok(())
}

fn record_u48_limbs(
  val: u64,
  range16_counts: &mut [u64],
  label: &str,
) -> Result<[u64; 3], String> {
  if val >= MAX_TS_DELTA_EXCLUSIVE {
    return Err(format!("{label} value {val} exceeds 48 bits"));
  }
  let l0 = val & 0xffff;
  let l1 = (val >> 16) & 0xffff;
  let l2 = (val >> 32) & 0xffff;
  range16_counts[l0 as usize] += 1;
  range16_counts[l1 as usize] += 1;
  range16_counts[l2 as usize] += 1;
  Ok([l0, l1, l2])
}

fn record_ts_delta_limbs(
  cur_ts: u64,
  prev_ts: u64,
  range16_counts: &mut [u64],
) -> Result<[u64; 3], String> {
  if cur_ts <= prev_ts {
    return Err(format!(
      "RAM timestamp did not strictly increase: prev_ts={prev_ts}, cur_ts={cur_ts}"
    ));
  }
  record_u48_limbs(cur_ts - prev_ts - 1, range16_counts, "RAM timestamp delta")
}

fn populate_rom_trace<B: WitnessField>(
  record: &Execution<B>,
  payload_width: usize,
) -> Result<RowMajorMatrix<Val>, String> {
  let width = payload_width + 3;
  let cells = record.memory.width_cells(payload_width);
  let len = cells.len();
  if len == 0 {
    return Ok(RowMajorMatrix::new(Vec::new(), width));
  }
  let height = len.checked_next_power_of_two().ok_or("ROM height overflow")?;
  let mut values =
    Val::zero_vec(height.checked_mul(width).ok_or("ROM size overflow")?);
  for addr in 0..len {
    let row = &mut values[addr * width..(addr + 1) * width];
    let mult = cells.multiplicity(addr).ok_or("missing ROM multiplicity")?;
    row[0] = Val::from_u64(mult);
    row[1] = Val::ONE;
    row[2] = Val::from_usize(addr);
    match cells.row_words(addr).ok_or("missing ROM cell")? {
      crate::memory::RomRow::Wide(words) => {
        for (dst, &w) in row[3..].iter_mut().zip(words) {
          *dst = B::into_stark(w);
        }
      },
      crate::memory::RomRow::Narrow(words) => {
        for (dst, &w) in row[3..].iter_mut().zip(words) {
          *dst = Val::from_u64(u64::from(w));
        }
      },
    }
  }
  Ok(RowMajorMatrix::new(values, width))
}

fn populate_alloc_trace<B: WitnessField>(
  record: &Execution<B>,
  payload_width: usize,
) -> Result<RowMajorMatrix<Val>, String> {
  let len = record.ram.bucket(payload_width).map_or(0, RamBucket::len);
  if len == 0 {
    return Ok(RowMajorMatrix::new(Vec::new(), 2));
  }
  let height =
    len.checked_next_power_of_two().ok_or("ALLOC height overflow")?;
  let mut values =
    Val::zero_vec(height.checked_mul(2).ok_or("ALLOC size overflow")?);
  for addr in 0..len {
    values[addr * 2] = Val::ONE;
    values[addr * 2 + 1] = Val::from_usize(addr);
  }
  Ok(RowMajorMatrix::new(values, 2))
}

fn populate_ram_final_trace<B: WitnessField>(
  record: &Execution<B>,
  payload_width: usize,
) -> Result<RowMajorMatrix<Val>, String> {
  let width = payload_width + 3;
  let Some(bucket) = record.ram.bucket(payload_width) else {
    return Ok(RowMajorMatrix::new(Vec::new(), width));
  };
  let len = bucket.len();
  if len == 0 {
    return Ok(RowMajorMatrix::new(Vec::new(), width));
  }
  let height =
    len.checked_next_power_of_two().ok_or("RAM_FINAL height overflow")?;
  let mut values =
    Val::zero_vec(height.checked_mul(width).ok_or("RAM_FINAL size overflow")?);
  for (addr, last_ts, words) in bucket.iter() {
    let row = &mut values[addr * width..(addr + 1) * width];
    row[0] = Val::ONE;
    row[1] = Val::from_usize(addr);
    row[2] = Val::from_u64(last_ts);
    for (dst, &w) in row[3..].iter_mut().zip(words) {
      *dst = B::into_stark(w);
    }
  }
  Ok(RowMajorMatrix::new(values, width))
}

fn populate_slice_init_trace<B: WitnessField>(
  record: &Execution<B>,
  payload_width: usize,
) -> Result<RowMajorMatrix<Val>, String> {
  let col_width = payload_width + 7;
  let total_rows: usize = record
    .ram
    .slice_inits()
    .iter()
    .filter(|r| r.width == payload_width)
    .map(|r| r.len)
    .sum();
  if total_rows == 0 {
    return Ok(RowMajorMatrix::new(Vec::new(), col_width));
  }
  let height = total_rows
    .checked_next_power_of_two()
    .ok_or("SLICE_INIT height overflow")?;
  let mut values = Val::zero_vec(
    height.checked_mul(col_width).ok_or("SLICE_INIT size overflow")?,
  );
  let stark_field = NativeField::<Val>::new();
  let mut row_idx = 0usize;
  for rec in record.ram.slice_inits() {
    if rec.width != payload_width {
      continue;
    }
    let mut ts = rec.start_ts;
    for k in 0..rec.len {
      let row = &mut values[row_idx * col_width..(row_idx + 1) * col_width];
      let rem = rec.len - k;
      row[0] = Val::ONE;
      row[1] = if k == 0 { Val::ONE } else { Val::ZERO };
      row[2] = if k + 1 == rec.len { Val::ONE } else { Val::ZERO };
      row[3] = Val::from_usize(rec.base_addr + k);
      row[4] = Val::from_usize(rem);
      row[5] = Val::from_u64(ts);
      row[6] = if rem == 1 {
        Val::ZERO
      } else {
        stark_field.inverse(Val::from_usize(rem - 1)).unwrap()
      };
      for (dst, &w) in row[7..].iter_mut().zip(&rec.init_words) {
        *dst = B::into_stark(w);
      }
      row_idx += 1;
      ts += 1;
    }
  }
  Ok(RowMajorMatrix::new(values, col_width))
}

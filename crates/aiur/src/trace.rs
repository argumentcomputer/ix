//! Witness population plans and incremental trace-shard packing for Formal Aiur.
//!
//! This is an untrusted witness generator. Plans are exported by Lean alongside
//! the compiled circuits. Population never executes a callee or obtains fresh
//! hints; constraints and exact integer message balance are checked separately.
//!
//! ### Incremental Trace Generation & Packing (`stark/{streaming,planning,batch}.rs`)
//! - Every formal proving path plans with `Backend::plan_record` (`plan_incremental`)
//!   and populates one trace shard at a time from the immutable [`Execution`] record
//!   without materializing a full-trace matrix on the host (`Backend::generate` in
//!   `stark/witness.rs` remains only for FFI trace export and differential tests).
//! - An **environment shard** selects constants for one claim; a **trace shard**
//!   slices circuit rows within one claim's execution (`BatchLayout = { version,
//!   shards: [ShardLayout], memory_intervals }`, where each `CircuitSlice` holds
//!   `{ first, rows, height }`). `Backend::validate_layout` checks exact non-overlapping
//!   coverage of every non-fixed circuit, power-of-two heights, `1..=65536` shards
//!   with `fixed_counts` on shard 0 only, per-shard `check_shape`, and batch-wide
//!   `Σ height · max(num_lookups, 1) < p`.
//! - `prepare_incremental` borrows the `Execution` and precomputes row spans and
//!   auxiliary multiplicities once; `incremental_witness` populates each shard's
//!   function, ROM (preserving width-local addresses), and fixed-table slices in
//!   parallel. Under CUDA, `stark/gpu.rs` populates eligible circuits directly on GPU.
use crate::bytecode::{CheckedProgram, Instruction, Type};
use crate::execute::Execution;
use crate::field::{FieldBackend, PrimeField, Word};
#[cfg(feature = "parallel")]
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};

pub(crate) mod depth;
pub mod describe;
mod plan;
#[cfg(feature = "stark")]
pub mod stark;
pub use depth::{DepthStatistics, RangeCounts, SccStatistics};
#[cfg(test)]
mod tests;

/// The maps device population evaluates, in the order of their kinds in
/// `cuda/population.cu`.
#[cfg_attr(not(feature = "cuda"), allow(dead_code))]
pub(crate) const DEVICE_MAPS: &[&str] = &[
  "UInt8::from_field",
  "UInt8::raw_bit_decomposition",
  "UInt8::range_pair",
  "UInt8::raw_xor",
  "UInt8::raw_and",
  "UInt8::raw_or",
  "UInt8::raw_lt",
  "UInt8::raw_add",
  "UInt8::raw_sub",
  "UInt8::raw_mul",
  "UInt8::raw_xor_split4",
  "UInt8::raw_xor_split7",
  "UInt8::raw_sum_byte",
];

/// The hint channels device population evaluates, in the order of their
/// kinds in `cuda/population.cu`.
#[cfg_attr(not(feature = "cuda"), allow(dead_code))]
pub(crate) const DEVICE_HINTS: &[&str] = &[
  "u32.bytes",
  "u32.sub",
  "u32.add",
  "u32.add3",
  "u32.lt",
  "bytes_le",
  "ixcc.divmod",
  "ixcc.divmod64",
];

/// Per function of `trace`: the other functions sharing its representative
/// chip, in which a depth slot reading one of its rows also looks.
pub fn lookup_aliases(trace: &TraceArtifact) -> Vec<Vec<usize>> {
  trace
    .functions
    .iter()
    .enumerate()
    .map(|(f, function)| {
      trace
        .functions
        .iter()
        .enumerate()
        .filter(|&(g, other)| g != f && other.chip == function.chip)
        .map(|(g, _)| g)
        .collect()
    })
    .collect()
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Polynomial<F = u64> {
  Const(F),
  Var(usize),
  Add(Box<[Polynomial<F>; 2]>),
  Sub(Box<[Polynomial<F>; 2]>),
  Mul(Box<[Polynomial<F>; 2]>),
}

impl<W: Word> Polynomial<W> {
  fn visit(&self, f: &mut impl FnMut(usize)) {
    match self {
      Self::Var(v) => f(*v),
      Self::Const(_) => (),
      Self::Add(xs) | Self::Sub(xs) | Self::Mul(xs) => {
        xs[0].visit(f);
        xs[1].visit(f);
      },
    }
  }
  pub fn validate<B: FieldBackend<Word = W>>(
    &self,
    width: usize,
    field: B,
  ) -> Result<(), String> {
    match self {
      Self::Var(v) if *v >= width => {
        Err(format!("out-of-bounds witness {v}/{width}"))
      },
      Self::Const(v) if !field.contains(*v) => {
        Err("noncanonical plan constant".into())
      },
      Self::Add(xs) | Self::Sub(xs) | Self::Mul(xs) => {
        xs[0].validate(width, field)?;
        xs[1].validate(width, field)
      },
      _ => Ok(()),
    }
  }
  pub(crate) fn eval<B: FieldBackend<Word = W>>(
    &self,
    row: &[B::Element],
    field: B,
  ) -> B::Element {
    match self {
      Self::Const(v) => field.from_word(*v),
      Self::Var(v) => row[*v],
      Self::Add(xs) => {
        field.add(xs[0].eval(row, field), xs[1].eval(row, field))
      },
      Self::Sub(xs) => {
        field.sub(xs[0].eval(row, field), xs[1].eval(row, field))
      },
      Self::Mul(xs) => {
        field.mul(xs[0].eval(row, field), xs[1].eval(row, field))
      },
    }
  }
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum Action<F = u64> {
  Assign {
    dest: Vec<usize>,
    values: Vec<Polynomial<F>>,
  },
  Inverse {
    dest: usize,
    value: Polynomial<F>,
  },
  Choose {
    dest: Vec<usize>,
    tests: Vec<Vec<Polynomial<F>>>,
  },
  Failure {
    dest: Vec<usize>,
    differences: Vec<Polynomial<F>>,
  },
  Call {
    name: String,
    args: Vec<Polynomial<F>>,
    dest: Vec<usize>,
  },
  Store {
    r#type: Type,
    values: Vec<Polynomial<F>>,
    dest: usize,
  },
  Load {
    r#type: Type,
    address: Polynomial<F>,
    dest: Vec<usize>,
  },
  Hint {
    #[serde(default)]
    channel: String,
    instruction: usize,
    r#type: Type,
    key_type: Type,
    key: Vec<Polynomial<F>>,
    dest: Vec<usize>,
  },
}

impl<W> Action<W> {
  fn dest(&self) -> &[usize] {
    match self {
      Self::Assign { dest, .. }
      | Self::Choose { dest, .. }
      | Self::Failure { dest, .. }
      | Self::Call { dest, .. }
      | Self::Load { dest, .. }
      | Self::Hint { dest, .. } => dest,
      Self::Inverse { dest, .. } | Self::Store { dest, .. } => {
        std::slice::from_ref(dest)
      },
    }
  }
  fn expressions(&self) -> Vec<&Polynomial<W>> {
    match self {
      Self::Assign { values, .. } | Self::Store { values, .. } => {
        values.iter().collect()
      },
      Self::Inverse { value, .. } => vec![value],
      Self::Choose { tests, .. } => tests.iter().flatten().collect(),
      Self::Failure { differences, .. } => differences.iter().collect(),
      Self::Call { args, .. } => args.iter().collect(),
      Self::Load { address, .. } => vec![address],
      Self::Hint { key, .. } => key.iter().collect(),
    }
  }
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct PopulationStep<F = u64> {
  pub guard: Polynomial<F>,
  pub action: Action<F>,
}
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct ColumnWrite<F = u64> {
  pub column: usize,
  pub source: usize,
  pub guard: Polynomial<F>,
}
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct FunctionPlan<F = u64> {
  pub name: String,
  pub chip: String,
  pub witnesses: usize,
  pub inputs: Vec<usize>,
  pub output: Vec<usize>,
  pub steps: Vec<PopulationStep<F>>,
  pub writes: Vec<ColumnWrite<F>>,
}
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct Send<F = u64> {
  pub channel: String,
  pub args: Vec<Polynomial<F>>,
  pub result: Vec<usize>,
  pub enable: Polynomial<F>,
}
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct MemoryLookup<F = u64> {
  pub r#type: Type,
  pub address: Polynomial<F>,
  pub values: Vec<Polynomial<F>>,
  pub enable: Polynomial<F>,
}
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct Chip<F = u64> {
  pub name: String,
  pub width: usize,
  /// The last physical column is the proved row-activation selector.
  pub activation: usize,
  pub inputs: Vec<usize>,
  pub output: Vec<Polynomial<F>>,
  pub constraints: Vec<Polynomial<F>>,
  pub sends: Vec<Send<F>>,
  pub memory: Vec<MemoryLookup<F>>,
  /// How the depth pass (Track A, H1) extended this circuit. Absent for a
  /// hand-written circuit: no depth column and only plain slots.
  #[serde(default)]
  pub depth: ChipDepth,
}

/// How a call slot carries its callee's depth word, as the Lean depth pass
/// (`Aiur.Optimized.Depth`) allocated it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum DepthSlot {
  /// The callee carries no depth word: not recursive, or a fixed map.
  Plain,
  /// Same SCC: the callee's depth word is `d - 1`.
  Exact,
  /// Same SCC: the callee's depth word is `d - 1 - gap`. The gap's limbs
  /// ([`TraceArtifact::limbs`], low first) occupy columns from `column`.
  Gap { column: usize },
  /// Another SCC: the callee's depth word is column `column` (option E1).
  External { column: usize },
}

/// A depth circuit's population metadata.
#[derive(Clone, Debug, Default, PartialEq, Eq, Deserialize)]
pub struct ChipDepth {
  /// The depth word's column, for a recursive circuit. It is also the last
  /// word of the provided call message.
  #[serde(default)]
  pub column: Option<usize>,
  /// The SCC rank: recursive circuits of equal rank share an SCC.
  #[serde(default)]
  pub rank: u64,
  /// One slot per original send, in send order. The gap slots' limb range
  /// checks are the sends that follow.
  #[serde(default)]
  pub slots: Vec<DepthSlot>,
}

/// Maximum horizontal vectorization lane factor `K` (`S7-02`), matching
/// Lean's `Aiur.Optimized.Vectorize.maxVectorizeLanes`. Keeps every active
/// circuit's weighted logical row contribution `K * 2^ld <= 16 * 2^32 = 2^36`
/// far below the Goldilocks modulus inside in-circuit `StarkVerifier` sums.
pub const MAX_VECTORIZE_LANES: usize = 16;

/// Certified horizontal vectorization entry (`K`-lane packing of an ungrouped
/// chip, exported in `planVersion = 4` or an `IXAIURV\0` sidecar).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VectorizedChip {
  pub chip: String,
  pub lanes: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct TraceArtifact<F = u64> {
  pub version: u32,
  pub modulus: F,
  /// Bit widths of the gap limbs, low limb first (`[16, 8]`: gaps below
  /// `2^24`). Each width `w` has the fixed map `Depth::range{w}`.
  #[serde(default)]
  pub limbs: Vec<usize>,
  pub functions: Vec<FunctionPlan<F>>,
  pub chips: Vec<Chip<F>>,
  /// Physical function groups emitted by the Lean layout pass. Clearing this
  /// list selects the identical logical program with singleton circuits.
  #[serde(default)]
  pub groups: Vec<FunctionGroup<F>>,
  /// Opt-in certified horizontal vectorization entries (`K >= 2` lanes per row
  /// on ungrouped chips). Clearing this list selects the identical logical
  /// program with scalar 1-lane chips.
  #[serde(default)]
  pub vectorized: Vec<VectorizedChip>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GroupWrite<F = u64> {
  pub column: usize,
  pub value: Polynomial<F>,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct GroupMember<F = u64> {
  pub name: String,
  pub columns: Vec<usize>,
  pub selector: usize,
  pub writes: Vec<GroupWrite<F>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct GroupLookup<F = u64> {
  pub enable: Polynomial<F>,
  pub args: Vec<Polynomial<F>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct FunctionGroup<F = u64> {
  pub name: String,
  pub width: usize,
  pub activation: Polynomial<F>,
  pub constraints: Vec<Polynomial<F>>,
  pub receive: Vec<Polynomial<F>>,
  pub sends: Vec<GroupLookup<F>>,
  pub members: Vec<GroupMember<F>>,
}

/// Where one function's logical columns land in its physical circuit. A
/// physical row is the function's column writes through `columns`, then the
/// `selector` set to one, then each group write in order (evaluated over the
/// row written so far), then the multiplicity in the last column.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Placement<W = u64> {
  pub grouped: bool,
  /// Index among the function circuits, in [`Layout::circuits`] order.
  pub circuit: usize,
  pub columns: Vec<usize>,
  pub selector: usize,
  pub writes: Vec<GroupWrite<W>>,
  /// Horizontal vectorization lane count (`1` for scalar chips and function
  /// groups, `K >= 2` for `K`-lane vectorized ungrouped chips).
  pub lanes: usize,
}

/// The artifact source of one physical function circuit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FunctionCircuit {
  /// An index into [`TraceArtifact::groups`].
  Group(usize),
  /// An index into [`TraceArtifact::chips`] of an ungrouped chip.
  Chip(usize),
}

/// The certified physical placement of every chip: function circuits are
/// emitted in chip order, a group at its first member chip.
#[derive(Clone, Debug)]
pub struct Layout<W = u64> {
  /// By chip index.
  pub placements: Vec<Placement<W>>,
  pub circuits: Vec<FunctionCircuit>,
}

/// Height is explicit: a zero-column circuit can still provide a claim.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Matrix<F = u64> {
  pub chip: String,
  pub width: usize,
  pub height: usize,
  pub unpadded_height: usize,
  pub values: Vec<F>,
  pub multiplicities: Vec<u64>,
}
impl<F> Matrix<F> {
  pub fn row(&self, index: usize) -> &[F] {
    &self.values[index * self.width..(index + 1) * self.width]
  }
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Trace<F = u64> {
  pub matrices: Vec<Matrix<F>>,
  /// Population's uses of the depth range tables, which execution never
  /// calls ([`TraceArtifact::limbs`]).
  #[serde(default)]
  pub ranges: RangeCounts,
}

#[derive(Clone, Debug, Default, Serialize)]
pub struct PopulationTimings {
  pub validate_seconds: f64,
  pub bind_seconds: f64,
  pub fill_seconds: f64,
  pub padding_seconds: f64,
  pub count_seconds: f64,
}

/// A checked plan is tied to the immutable checked execution program.
pub struct TracePlan<'a, B: FieldBackend = PrimeField> {
  program: crate::shared::Shared<'a, CheckedProgram<B>>,
  artifact: TraceArtifact<B::Word>,
  callables: FxHashMap<String, usize>,
  members: Vec<usize>,
  fills: Vec<plan::FillPlan<B>>,
  #[cfg(feature = "stark")]
  gap_fills: Vec<Option<plan::FillPlan<B>>>,
  depth: depth::DepthPlan<B::Word>,
}

const CALL_CHANNEL_TAG: u64 = 1;
const ROM_CHANNEL_TAG: u64 = 2;

fn indices(xs: &[usize], width: usize) -> Result<(), String> {
  if xs.iter().any(|x| *x >= width) {
    Err("plan index out of bounds".into())
  } else {
    Ok(())
  }
}

fn record_ungrouped_arity(
  arities: &mut FxHashMap<(u64, u64), usize>,
  tag: u64,
  id: u64,
  arity: usize,
) -> Result<(), String> {
  if let Some(&prev) = arities.get(&(tag, id)) {
    if prev != arity {
      return Err(format!(
        "inconsistent ungrouped lookup arity for ({tag}, {id}): {prev} vs {arity}"
      ));
    }
  } else {
    arities.insert((tag, id), arity);
  }
  Ok(())
}

fn constant_tag_id<B: FieldBackend>(
  field: B,
  args: &[Polynomial<B::Word>],
) -> Option<(u64, u64)> {
  let [Polynomial::Const(tag), Polynomial::Const(id), ..] = args else {
    return None;
  };
  let tag = field.try_to_u64(field.from_word(*tag)).ok()?;
  let id = field.try_to_u64(field.from_word(*id)).ok()?;
  Some((tag, id))
}

/// Validate uniform per-`(tag, id)` message arity across `(is_grouped, args)`
/// lookups.
///
/// LogUp's polynomial fingerprint ignores trailing zeros, so two ungrouped
/// lookups sharing a constant `(tag, id)` prefix with different arities would
/// alias when the extra words are zero. Ungrouped lookups must therefore agree
/// on exact arity per `(tag, id)`, while grouped CALL slots (`is_grouped &&
/// tag == 1`) may zero-pad to the group's maximum slot width (`arity >=
/// expected`) and may never truncate below `expected`.
pub fn check_constant_prefix_lookup_arities<'b, B: FieldBackend>(
  field: B,
  arities: &mut FxHashMap<(u64, u64), usize>,
  lookups: impl IntoIterator<Item = (bool, &'b [Polynomial<B::Word>])>,
) -> Result<(), String> {
  let mut grouped_checks = Vec::new();
  for (is_grouped, args) in lookups {
    if let Some((tag, id)) = constant_tag_id(field, args) {
      if is_grouped {
        grouped_checks.push((tag, id, args.len()));
      } else {
        record_ungrouped_arity(arities, tag, id, args.len())?;
      }
    }
  }
  for (tag, id, arity) in grouped_checks {
    if let Some(&expected) = arities.get(&(tag, id)) {
      if tag == CALL_CHANNEL_TAG {
        if arity < expected {
          return Err(format!(
            "truncated grouped CALL lookup arity for ({tag}, {id}): {arity} < {expected}"
          ));
        }
      } else if arity != expected {
        return Err(format!(
          "inconsistent grouped lookup arity for ({tag}, {id}): {arity} vs {expected}"
        ));
      }
    } else if tag != CALL_CHANNEL_TAG {
      record_ungrouped_arity(arities, tag, id, arity)?;
    }
  }
  Ok(())
}

impl<'a, B: FieldBackend> TracePlan<'a, B> {
  pub fn new(
    program: impl Into<crate::shared::Shared<'a, CheckedProgram<B>>>,
    mut artifact: TraceArtifact<B::Word>,
  ) -> Result<Self, String> {
    let shared = program.into();
    let program = &*shared;
    if (artifact.version != 3 && artifact.version != 4)
      || artifact.modulus != program.field.modulus()
    {
      return Err("trace version or field mismatch".into());
    }
    if artifact.functions.len() != program.program.functions.len() {
      return Err("trace function count mismatch".into());
    }
    let mut chips = FxHashMap::default();
    for (i, chip) in artifact.chips.iter().enumerate() {
      if chips.insert(chip.name.clone(), i).is_some() {
        return Err("duplicate trace chip".into());
      }
    }
    let callables: FxHashMap<_, _> = (0..program.inputs.len())
      .map(|id| (program.callable_name(id).unwrap().to_owned(), id))
      .collect();
    if callables.len() != program.inputs.len() {
      return Err("duplicate callable name".into());
    }
    let mut group_names = FxHashSet::default();
    for group in &artifact.groups {
      if chips.contains_key(&group.name) || !group_names.insert(&group.name) {
        return Err("duplicate circuit or group name".into());
      }
    }
    let field = program.field;
    let mut members = vec![];
    for (id, function) in artifact.functions.iter_mut().enumerate() {
      if function.name != program.program.functions[id].name {
        return Err("trace function order mismatch".into());
      }
      let chip =
        *chips.get(&function.chip).ok_or("unknown representative chip")?;
      members.push(chip);
      if function.inputs.len() != program.inputs[id].width()
        || function.output.len() != program.outputs[id].width()
      {
        return Err("trace function interface width mismatch".into());
      }
      indices(&function.inputs, function.witnesses)?;
      indices(&function.output, function.witnesses)?;
      for step in &function.steps {
        step.guard.validate(function.witnesses, field)?;
        indices(step.action.dest(), function.witnesses)?;
        for expr in step.action.expressions() {
          expr.validate(function.witnesses, field)?;
        }
        match &step.action {
          Action::Assign { dest, values } if dest.len() != values.len() => {
            return Err("assignment shape mismatch".into());
          },
          Action::Choose { dest, tests } if dest.len() != tests.len() => {
            return Err("choice shape mismatch".into());
          },
          Action::Failure { dest, differences }
            if dest.len() != differences.len() =>
          {
            return Err("failure shape mismatch".into());
          },
          Action::Call { name, args, dest } => {
            let id = *callables.get(name).ok_or("unknown trace callable")?;
            if args.len() != program.inputs[id].width()
              || dest.len() != program.outputs[id].width()
            {
              return Err("trace call shape mismatch".into());
            }
          },
          Action::Store { r#type, values, .. } => {
            if r#type.layout(&program.program.enums, &mut vec![])?.width()
              != values.len()
            {
              return Err("trace store shape mismatch".into());
            }
          },
          Action::Load { r#type, dest, .. } => {
            if r#type.layout(&program.program.enums, &mut vec![])?.width()
              != dest.len()
            {
              return Err("trace load shape mismatch".into());
            }
          },
          Action::Hint {
            channel,
            instruction,
            r#type,
            key_type,
            key,
            dest,
          } => match program.program.functions[id].code.get(*instruction) {
            Some(Instruction::Hint {
              channel: c,
              r#type: t,
              key_type: k,
              key: ks,
              dest: ds,
            }) if c == channel
              && t == r#type
              && k == key_type
              && ks.len() == key.len()
              && ds.len() == dest.len() => {},
            _ => return Err("trace hint site mismatch".into()),
          },
          _ => (),
        }
      }
      for write in &function.writes {
        indices(&[write.source], function.witnesses)?;
        // The row writer owns the activation column, never a recipe.
        indices(&[write.column], artifact.chips[chip].activation)?;
        write.guard.validate(function.witnesses, field)?;
      }
      // Conservative dependency closure. Guarded assignments do not kill
      // alternative branch definitions of the same logical destination.
      let mut live = FxHashSet::default();
      for write in &function.writes {
        live.insert(write.source);
        write.guard.visit(&mut |v| {
          live.insert(v);
        });
      }
      loop {
        let before = live.len();
        for step in function.steps.iter().rev() {
          if step.action.dest().iter().any(|v| live.contains(v)) {
            step.guard.visit(&mut |v| {
              live.insert(v);
            });
            for p in step.action.expressions() {
              p.visit(&mut |v| {
                live.insert(v);
              });
            }
          }
        }
        if live.len() == before {
          break;
        }
      }
      function
        .steps
        .retain(|s| s.action.dest().iter().any(|v| live.contains(v)));
    }
    // A recursive circuit's call message ends with its depth word.
    let depth_words = |name: &str| {
      usize::from(
        chips
          .get(name)
          .is_some_and(|&c| artifact.chips[c].depth.column.is_some()),
      )
    };
    let mut lookup_arities: FxHashMap<(u64, u64), usize> = FxHashMap::default();
    for map_id in 0..program.program.maps.len() {
      let callable = program.program.functions.len() + map_id;
      let arity = 2
        + program.inputs[callable].width()
        + program.outputs[callable].width();
      record_ungrouped_arity(
        &mut lookup_arities,
        CALL_CHANNEL_TAG,
        callable as u64,
        arity,
      )?;
    }
    for layout in program.memory_layouts.values() {
      let width = layout.width();
      record_ungrouped_arity(
        &mut lookup_arities,
        ROM_CHANNEL_TAG,
        width as u64,
        3 + width,
      )?;
    }
    for chip in &artifact.chips {
      if chip.activation.checked_add(1) != Some(chip.width) {
        return Err("invalid activation column".into());
      }
      let callable =
        *callables.get(&chip.name).ok_or("unknown chip callable")?;
      if callable >= program.program.functions.len() {
        return Err(
          "trace chip names a static map rather than a function".into(),
        );
      }
      if chip.inputs.len()
        != program.inputs[callable].width() + depth_words(&chip.name)
        || chip.output.len() != program.outputs[callable].width()
      {
        return Err("circuit interface width mismatch".into());
      }
      record_ungrouped_arity(
        &mut lookup_arities,
        CALL_CHANNEL_TAG,
        callable as u64,
        2 + chip.inputs.len() + chip.output.len(),
      )?;
      indices(&chip.inputs, chip.width)?;
      for p in chip.constraints.iter().chain(&chip.output) {
        p.validate(chip.width, field)?;
      }
      for send in &chip.sends {
        send.enable.validate(chip.width, field)?;
        for p in &send.args {
          p.validate(chip.width, field)?;
        }
        indices(&send.result, chip.width)?;
        let id =
          *callables.get(&send.channel).ok_or("unknown circuit channel")?;
        if send.args.len()
          != program.inputs[id].width() + depth_words(&send.channel)
          || send.result.len() != program.outputs[id].width()
        {
          return Err("circuit send shape mismatch".into());
        }
        record_ungrouped_arity(
          &mut lookup_arities,
          CALL_CHANNEL_TAG,
          id as u64,
          2 + send.args.len() + send.result.len(),
        )?;
      }
      for cell in &chip.memory {
        cell.enable.validate(chip.width, field)?;
        cell.address.validate(chip.width, field)?;
        for p in &cell.values {
          p.validate(chip.width, field)?;
        }
        if cell.r#type.layout(&program.program.enums, &mut vec![])?.width()
          != cell.values.len()
        {
          return Err("circuit memory shape mismatch".into());
        }
        record_ungrouped_arity(
          &mut lookup_arities,
          ROM_CHANNEL_TAG,
          cell.values.len() as u64,
          3 + cell.values.len(),
        )?;
      }
    }
    let zero_word = B::Word::from(0u64);
    let mut group_lookups = Vec::new();
    for group in &artifact.groups {
      if let Some(Polynomial::Const(tag)) = group.receive.first() {
        let tag = field
          .try_to_u64(field.from_word(*tag))
          .map_err(|err| format!("invalid group receive channel tag: {err}"))?;
        if tag != CALL_CHANNEL_TAG {
          return Err("group receive has non-CALL channel tag".into());
        }
      }
      let is_grouped = group.members.len() > 1;
      group_lookups.push((is_grouped, group.receive.as_slice()));
      for send in &group.sends {
        if send.enable != Polynomial::Const(zero_word) {
          if let Some(Polynomial::Const(tag)) = send.args.first() {
            let tag =
              field.try_to_u64(field.from_word(*tag)).map_err(|err| {
                format!("invalid group send channel tag: {err}")
              })?;
            if tag != CALL_CHANNEL_TAG && tag != ROM_CHANNEL_TAG {
              return Err("group send has invalid channel tag".into());
            }
          }
          group_lookups.push((is_grouped, send.args.as_slice()));
        }
      }
    }
    check_constant_prefix_lookup_arities(
      field,
      &mut lookup_arities,
      group_lookups,
    )?;
    let fills: Vec<_> = artifact
      .functions
      .iter()
      .map(|f| plan::FillPlan::compile(f, &callables, program))
      .collect();
    let depth = depth::DepthPlan::compile(
      &artifact, &chips, &callables, &members, program,
    )?;
    #[cfg(feature = "stark")]
    let gap_fills = fills
      .iter()
      .enumerate()
      .map(|(f, fill)| {
        let chip = members[f];
        let width = artifact.chips[chip].width;
        depth
          .gap_columns(chip, width)
          .map(|needed| fill.prune_for_columns(&needed))
      })
      .collect();
    let sccs = depth::function_sccs(&artifact)?;
    if sccs.iter().any(|&s| s != depth::NO_SCC)
      && program.depth.as_deref() != Some(sccs.as_slice())
    {
      return Err(
        "these depth circuits need recorded heights: prepare the program with \
         CheckedProgram::track_depth"
          .into(),
      );
    }
    Ok(Self {
      program: shared,
      artifact,
      callables,
      members,
      fills,
      #[cfg(feature = "stark")]
      gap_fills,
      depth,
    })
  }

  pub fn artifact(&self) -> &TraceArtifact<B::Word> {
    &self.artifact
  }

  pub fn program(&self) -> &CheckedProgram<B> {
    &self.program
  }

  /// The chip that represents each function, by function index.
  pub fn function_chips(&self) -> &[usize] {
    &self.members
  }

  pub fn callable_id(&self, name: &str) -> Option<usize> {
    self.callables.get(name).copied()
  }

  /// Each depth range table's count-vector index and global callable index.
  /// Global callable indices include functions before static maps.
  pub fn depth_range_tables(
    &self,
  ) -> impl Iterator<Item = (usize, usize)> + '_ {
    self
      .depth
      .tables
      .iter()
      .enumerate()
      .map(|(index, table)| (index, table.map))
  }

  /// The ordinary Aiur call message, including a recursive entry's public
  /// depth word. Its typed arguments and result are checked independently of
  /// any execution record.
  pub fn public_claim(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
  ) -> Result<Vec<B::Element>, String> {
    let id = self.program.entry(entry)?.function;
    let chip = &self.artifact.chips[self.members[id]];
    let (inputs, depth) = self.entry_args(id, args);
    let field = self.program.field;
    self.program.inputs[id].validate(inputs, field)?;
    self.program.outputs[id].validate(output, field)?;
    if chip.depth.column.is_some() && depth.is_none() {
      return Err(format!(
        "{entry} is recursive: its public claim needs a depth word after its arguments"
      ));
    }
    if depth.is_some_and(|value| !field.valid(value)) {
      return Err("noncanonical public depth word".into());
    }
    let callable = u64::try_from(self.callables[&chip.name])
      .map_err(|error| format!("callable index: {error}"))?;
    if !field.contains(B::Word::from(callable)) {
      return Err("callable index reaches field characteristic".into());
    }
    let mut claim = Vec::with_capacity(
      2 + inputs.len() + usize::from(depth.is_some()) + output.len(),
    );
    claim.extend([field.one(), field.from_u64(callable)]);
    claim.extend_from_slice(inputs);
    claim.extend(depth);
    claim.extend_from_slice(output);
    Ok(claim)
  }

  /// The physical placement of every chip, validated against the groups.
  pub fn layout(&self) -> Result<Layout<B::Word>, String> {
    let artifact = &self.artifact;
    let mut grouped = FxHashMap::default();
    for (gi, group) in artifact.groups.iter().enumerate() {
      if group.members.is_empty() || group.width >= u32::MAX as usize {
        return Err("invalid function group size".into());
      }
      for member in &group.members {
        if grouped.insert(member.name.as_str(), gi).is_some() {
          return Err("function appears in multiple groups".into());
        }
      }
    }
    let mut vectorized = FxHashMap::default();
    for entry in &artifact.vectorized {
      if !(2..=MAX_VECTORIZE_LANES).contains(&entry.lanes) {
        return Err(format!(
          "vectorized chip {:?} has invalid lane count {} (expected 2..={MAX_VECTORIZE_LANES})",
          entry.chip, entry.lanes
        ));
      }
      if vectorized.insert(entry.chip.as_str(), entry.lanes).is_some() {
        return Err(format!("duplicate vectorized chip {:?}", entry.chip));
      }
      if grouped.contains_key(entry.chip.as_str()) {
        return Err(format!(
          "vectorized chip {:?} also appears in a function group",
          entry.chip
        ));
      }
    }
    let mut matched_vectorized = 0usize;
    let mut placements: Vec<Option<Placement<B::Word>>> =
      (0..artifact.chips.len()).map(|_| None).collect();
    let mut circuits = vec![];
    let mut emitted = vec![false; artifact.groups.len()];
    for (ci, chip) in artifact.chips.iter().enumerate() {
      if let Some(&gi) = grouped.get(chip.name.as_str()) {
        if emitted[gi] {
          continue;
        }
        emitted[gi] = true;
        let group = &artifact.groups[gi];
        for member in &group.members {
          let original = artifact
            .chips
            .iter()
            .position(|c| c.name == member.name)
            .ok_or("unknown grouped function chip")?;
          self.validate_member(
            group.width,
            member,
            &artifact.chips[original],
          )?;
          placements[original] = Some(Placement {
            grouped: true,
            circuit: circuits.len(),
            columns: member.columns.clone(),
            selector: member.selector,
            writes: member.writes.clone(),
            lanes: 1,
          });
        }
        circuits.push(FunctionCircuit::Group(gi));
        continue;
      }
      if chip.width >= u32::MAX as usize {
        return Err("too many circuit columns".into());
      }
      let lanes = match vectorized.get(chip.name.as_str()) {
        Some(&k) => {
          matched_vectorized += 1;
          k
        },
        None => 1,
      };
      if lanes > 1
        && chip
          .width
          .checked_add(1)
          .and_then(|w| w.checked_mul(lanes))
          .is_none_or(|w| w > usize::from(u16::MAX))
      {
        return Err(format!(
          "vectorized chip {:?} ({lanes} lanes, width {}) exceeds Protocol v6 u16 main_width limit",
          chip.name, chip.width
        ));
      }
      placements[ci] = Some(Placement {
        grouped: false,
        circuit: circuits.len(),
        columns: (0..chip.width).collect(),
        selector: chip.activation,
        writes: vec![],
        lanes,
      });
      circuits.push(FunctionCircuit::Chip(ci));
    }
    if emitted.contains(&false) {
      return Err("unknown function group members".into());
    }
    if matched_vectorized != vectorized.len() {
      return Err("unknown vectorized chip".into());
    }
    let placements = placements
      .into_iter()
      .map(|p| p.ok_or_else(|| "missing function placement".to_owned()))
      .collect::<Result<_, _>>()?;
    Ok(Layout { placements, circuits })
  }

  fn validate_member(
    &self,
    width: usize,
    member: &GroupMember<B::Word>,
    source: &Chip<B::Word>,
  ) -> Result<(), String> {
    if member.columns.len() != source.width
      || member.selector >= width
      || member.columns[source.activation] != member.selector
    {
      return Err("invalid grouped member layout".into());
    }
    let mut used = member.columns.clone();
    used.sort_unstable();
    used.dedup();
    if used.len() != member.columns.len() || used.iter().any(|&c| c >= width) {
      return Err("non-injective group column mapping".into());
    }
    for write in &member.writes {
      if write.column >= width || used.contains(&write.column) {
        return Err("group message column aliases a source column".into());
      }
      write.value.validate(width, self.program.field)?;
      used.push(write.column);
    }
    Ok(())
  }

  /// Populate each original query once. Power-of-two padding remains all
  /// zero, with no activation, provides, or outgoing requirements.
  pub fn generate(
    &self,
    record: &Execution<B>,
    entry: &str,
    args: &[B::Element],
    pad: bool,
  ) -> Result<Trace<B::Element>, String> {
    self.generate_impl(
      record,
      entry,
      args,
      pad,
      false,
      &mut PopulationTimings::default(),
    )
  }

  /// Slow logical recipe interpreter for differential checks and benchmarks.
  pub fn generate_reference(
    &self,
    record: &Execution<B>,
    entry: &str,
    args: &[B::Element],
    pad: bool,
  ) -> Result<Trace<B::Element>, String> {
    self.generate_impl(
      record,
      entry,
      args,
      pad,
      true,
      &mut PopulationTimings::default(),
    )
  }

  pub fn generate_profiled(
    &self,
    record: &Execution<B>,
    entry: &str,
    args: &[B::Element],
    pad: bool,
    reference: bool,
  ) -> Result<(Trace<B::Element>, PopulationTimings), String> {
    let mut timings = PopulationTimings::default();
    let trace =
      self.generate_impl(record, entry, args, pad, reference, &mut timings)?;
    Ok((trace, timings))
  }

  fn generate_impl(
    &self,
    record: &Execution<B>,
    entry: &str,
    args: &[B::Element],
    pad: bool,
    reference: bool,
    timings: &mut PopulationTimings,
  ) -> Result<Trace<B::Element>, String> {
    let start = std::time::Instant::now();
    self.validate_record(record)?;
    self.root(record, entry, args)?;
    timings.validate_seconds = start.elapsed().as_secs_f64();
    let start = std::time::Instant::now();
    let mut matrices: Vec<_> = self
      .artifact
      .chips
      .iter()
      .map(|chip| Matrix {
        chip: chip.name.clone(),
        width: chip.width,
        height: 0,
        unpadded_height: 0,
        values: vec![],
        multiplicities: vec![],
      })
      .collect();
    for (function, &chip) in self.members.iter().enumerate() {
      matrices[chip].unpadded_height = matrices[chip]
        .unpadded_height
        .checked_add(record.queries.tables[function].len())
        .ok_or("trace height overflow")?;
    }
    for matrix in &mut matrices {
      matrix.height = if pad && matrix.unpadded_height > 0 {
        matrix
          .unpadded_height
          .checked_next_power_of_two()
          .ok_or("padded height overflow")?
      } else {
        matrix.unpadded_height
      };
      let size =
        matrix.height.checked_mul(matrix.width).ok_or("trace size overflow")?;
      matrix.values.try_reserve_exact(size).map_err(|e| e.to_string())?;
      // Filled in parallel: a serial fill of the largest chips takes seconds.
      #[cfg(feature = "parallel")]
      {
        use rayon::prelude::*;
        let zero = self.program.field.zero();
        matrix.values.par_extend((0..size).into_par_iter().map(|_| zero));
      }
      #[cfg(not(feature = "parallel"))]
      matrix.values.resize(size, self.program.field.zero());
      matrix.multiplicities.resize(matrix.height, 0);
    }
    // Keep reference population independent of the retained interning index.
    // Production population resolves stores from the immutable record itself.
    let memory: Option<FxHashMap<&[B::Element], usize>> = if reference {
      let memory: FxHashMap<_, _> =
        record.memory.iter().map(|m| (m.cell.value, m.address)).collect();
      if memory.len() != record.memory.len() {
        return Err("duplicate interned ROM payload".into());
      }
      Some(memory)
    } else {
      None
    };
    let mut offsets = vec![0usize; matrices.len()];
    let mut scratch = vec![];
    let mut buffer = vec![];
    let mut hint_output = vec![];
    let mut ranges = RangeCounts::default();
    let field = self.program.field;
    timings.bind_seconds = start.elapsed().as_secs_f64();
    let start = std::time::Instant::now();
    #[cfg(feature = "parallel")]
    if !reference {
      let ranges = self.fill_parallel(record, &mut matrices)?;
      timings.fill_seconds = start.elapsed().as_secs_f64();
      return Ok(Trace { matrices, ranges });
    }
    for (function, plan) in self.artifact.functions.iter().enumerate() {
      let table = &record.queries.tables[function];
      let matrix = &mut matrices[self.members[function]];
      scratch.resize(plan.witnesses, field.zero());
      for query in 0..table.len() {
        let offset = offsets[self.members[function]];
        matrix.values[offset * matrix.width
          + self.artifact.chips[self.members[function]].activation] =
          field.one();
        matrix.multiplicities[offset] = table.count(query);
        if !reference {
          let row = &mut matrix.values
            [offset * matrix.width..(offset + 1) * matrix.width];
          self.fills[function]
            .fill(record, (table, query), &mut scratch, &mut buffer, row)
            .and_then(|()| {
              self.depth.fill(
                self.members[function],
                record,
                table.depth(query),
                row,
                field,
                &mut buffer,
                Some(&mut ranges),
              )
            })
            .map_err(|e| format!("{} query {query}: {e}", plan.name))?;
          offsets[self.members[function]] += 1;
          continue;
        }
        scratch.fill(field.zero());
        let input = table.input(query);
        let output = table.output(query);
        for (&dest, &v) in plan.inputs.iter().zip(input.iter()) {
          scratch[dest] = v;
        }
        for (&dest, &v) in plan.output.iter().zip(output.output.iter()) {
          scratch[dest] = v;
        }
        for (step_id, step) in plan.steps.iter().enumerate() {
          if step.guard.eval(&scratch, field) != field.one() {
            continue;
          }
          let mut fill = || -> Result<(), String> {
            match &step.action {
              Action::Assign { dest, values } => {
                buffer.clear();
                buffer.extend(values.iter().map(|p| p.eval(&scratch, field)));
                for (&d, &v) in dest.iter().zip(&buffer) {
                  scratch[d] = v;
                }
              },
              Action::Inverse { dest, value } => {
                scratch[*dest] = field
                  .inverse(value.eval(&scratch, field))
                  .ok_or("active zero denominator")?;
              },
              Action::Choose { dest, tests } => {
                let selected = tests
                  .iter()
                  .position(|xs| {
                    xs.iter().all(|p| p.eval(&scratch, field) == field.zero())
                  })
                  .ok_or("no matching trace arm")?;
                for (i, &d) in dest.iter().enumerate() {
                  scratch[d] = field.from_u64(u64::from(i == selected));
                }
              },
              Action::Failure { dest, differences } => {
                let (selected, v) = differences
                  .iter()
                  .enumerate()
                  .find_map(|(i, p)| {
                    let v = p.eval(&scratch, field);
                    (v != field.zero()).then_some((i, v))
                  })
                  .ok_or("rejected pattern actually matches")?;
                for &d in dest {
                  scratch[d] = field.zero();
                }
                scratch[dest[selected]] =
                  field.inverse(v).ok_or("zero failure witness")?;
              },
              Action::Call { name, args, dest } => {
                buffer.clear();
                buffer.extend(args.iter().map(|p| p.eval(&scratch, field)));
                let table = &record.queries.tables[self.callables[name]];
                // Independent reference population always uses
                // the original table, never a host override.
                let values = if let Some(map) = &table.static_map {
                  std::borrow::Cow::Borrowed(
                    map.binding.output(map.binding.row(&buffer)?),
                  )
                } else {
                  if let Some(id) = table.lookup(&buffer).1 {
                    let answer = table.output(id);
                    if answer.multiplicity == 0 {
                      return Err("pending recorded callee".into());
                    }
                    answer.output
                  } else {
                    return Err("missing recorded callee".into());
                  }
                };
                for (&d, &v) in dest.iter().zip(values.iter()) {
                  scratch[d] = v;
                }
              },
              Action::Store { values, dest, .. } => {
                buffer.clear();
                buffer.extend(values.iter().map(|p| p.eval(&scratch, field)));
                let address = *memory
                  .as_ref()
                  .unwrap()
                  .get(buffer.as_slice())
                  .ok_or("missing recorded store")?;
                scratch[*dest] = field.from_u64(
                  u64::try_from(address).ok().ok_or("ROM address overflow")?,
                );
              },
              Action::Load { address, dest, .. } => {
                let address = usize::try_from(
                  field
                    .try_to_u64(address.eval(&scratch, field))
                    .map_err(|_error| "ROM address overflow")?,
                )
                .ok()
                .ok_or("ROM address overflow")?;
                let cell = &record
                  .memory
                  .get_by_width(dest.len(), address)
                  .ok_or("missing recorded load")?
                  .cell;
                if cell.value.len() != dest.len() {
                  return Err("ROM load shape mismatch".into());
                }
                for (&d, &v) in dest.iter().zip(cell.value) {
                  scratch[d] = v;
                }
              },
              Action::Hint { instruction, key, dest, .. } => {
                buffer.clear();
                buffer.extend(key.iter().map(|p| p.eval(&scratch, field)));
                hint_output.resize(dest.len(), field.zero());
                record.hints.sites[function][*instruction]
                  .as_ref()
                  .ok_or("missing hint site")?
                  .evaluate(&buffer, &mut hint_output, field)?;
                for (&d, &v) in dest.iter().zip(&hint_output) {
                  scratch[d] = v;
                }
              },
            }
            Ok(())
          };
          fill().map_err(|e| {
            format!(
              "{} query {query}, population step {step_id}: {e}",
              plan.name
            )
          })?;
        }
        let offset = offsets[self.members[function]];
        let row = &mut matrix.values
          [offset * matrix.width..(offset + 1) * matrix.width];
        for write in &plan.writes {
          if write.guard.eval(&scratch, field) == field.one() {
            row[write.column] = scratch[write.source];
          }
        }
        self
          .depth
          .fill(
            self.members[function],
            record,
            table.depth(query),
            row,
            field,
            &mut buffer,
            Some(&mut ranges),
          )
          .map_err(|e| format!("{} query {query}, depth: {e}", plan.name))?;
        offsets[self.members[function]] += 1;
      }
    }
    timings.fill_seconds = start.elapsed().as_secs_f64();
    // Allocation already zeroed the inactive padding rows. Their lookup
    // multiplicities are zero, so execution counts require no repair.
    Ok(Trace { matrices, ranges })
  }

  #[cfg(feature = "parallel")]
  fn fill_parallel(
    &self,
    record: &Execution<B>,
    matrices: &mut [Matrix<B::Element>],
  ) -> Result<RangeCounts, String> {
    let field = self.program.field;
    let mut offsets = vec![0usize; matrices.len()];
    let mut ranges = RangeCounts::default();
    for (function, plan) in self.artifact.functions.iter().enumerate() {
      let chip = self.members[function];
      let table = &record.queries.tables[function];
      let matrix = &mut matrices[chip];
      let start = offsets[chip];
      let end = start + table.len();
      let values = &mut matrix.values[start * matrix.width..end * matrix.width];
      let counts = &mut matrix.multiplicities[start..end];
      let init = || {
        (vec![field.zero(); plan.witnesses], Vec::new(), RangeCounts::default())
      };
      let local = values
        .par_chunks_mut(matrix.width)
        .zip(counts.par_iter_mut())
        .enumerate()
        .try_fold(init, |mut state, (query, (row, count))| {
          *count = table.count(query);
          row[self.artifact.chips[chip].activation] = field.one();
          self.fills[function]
            .fill(record, (table, query), &mut state.0, &mut state.1, row)
            .and_then(|()| {
              self.depth.fill(
                chip,
                record,
                table.depth(query),
                row,
                field,
                &mut state.1,
                Some(&mut state.2),
              )
            })
            .map_err(|error| format!("{} query {query}: {error}", plan.name))?;
          Ok::<_, String>(state)
        })
        .try_reduce(init, |mut left, right| {
          left.2 = left.2.merge(right.2);
          Ok(left)
        })?;
      ranges = ranges.merge(local.2);
      offsets[chip] = end;
    }
    Ok(ranges)
  }

  fn validate_record_shape(&self, record: &Execution<B>) -> Result<(), String> {
    if !std::sync::Arc::ptr_eq(&record.hints.program, &self.program.program) {
      return Err("hint providers belong to another program".into());
    }
    if record.queries.tables.len() != self.program.inputs.len() {
      return Err("query record callable count mismatch".into());
    }
    for (i, table) in record.queries.tables.iter().enumerate() {
      if table.widths()
        != (self.program.inputs[i].width(), self.program.outputs[i].width())
      {
        return Err("query record width mismatch".into());
      }
      if i >= self.program.program.functions.len() {
        let map =
          table.static_map.as_ref().ok_or("missing static map record")?;
        if !std::sync::Arc::ptr_eq(&map.binding.program, &self.program.program)
          || map.binding.id != i - self.program.program.functions.len()
        {
          return Err(
            "static map record belongs to another program/map".into(),
          );
        }
        if map.counts.len() != map.binding.rows() {
          return Err("malformed static map counts".into());
        }
        // Inputs/results are borrowed from already validated tables.
        continue;
      }
      if table.static_map.is_some() {
        return Err("function record contains a static map".into());
      }
      if self.depth.fills[self.members[i]].column.is_some()
        && table.depths_len() != table.len()
      {
        return Err("query record is missing depth heights".into());
      }
      for row in 0..table.depths_len() {
        let depth = table.depth(row);
        if depth == u64::from(u32::MAX) {
          return Err("query record depth overflows".into());
        }
        if !self.program.field.contains(B::Word::from(depth)) {
          return Err("query record depth reaches field characteristic".into());
        }
      }
    }
    Ok(())
  }

  pub(crate) fn validate_record(
    &self,
    record: &Execution<B>,
  ) -> Result<(), String> {
    self.validate_record_shape(record)?;
    let validate_table = |(i, table): (usize, &crate::query::QueryTable<B>)| {
      if i >= self.program.program.functions.len() {
        return Ok(());
      }
      let inputs = &self.program.inputs[i];
      let outputs = &self.program.outputs[i];
      // Without tags or padding to check, a row of every-valid elements at
      // the layouts' widths is valid, so only the counts need reading.
      if B::ALL_ELEMENTS_VALID
        && !inputs.has_shape_checks()
        && !outputs.has_shape_checks()
      {
        if table.widths() != (inputs.width(), outputs.width()) {
          return Err(
            "incorrect value width or noncanonical field element".into(),
          );
        }
        if (0..table.len()).any(|row| table.count(row) == 0) {
          return Err("incomplete query record".into());
        }
        return Ok(());
      }
      let mut buffer = vec![];
      for row in 0..table.len() {
        if table.count(row) == 0 {
          return Err("incomplete query record".into());
        }
        self.program.inputs[i]
          .validate(table.input_in(row, &mut buffer), self.program.field)?;
        self.program.outputs[i]
          .validate(table.output_in(row, &mut buffer), self.program.field)?;
      }
      Ok::<_, String>(())
    };
    #[cfg(feature = "parallel")]
    record
      .queries
      .tables
      .par_iter()
      .enumerate()
      .try_for_each(validate_table)?;
    #[cfg(not(feature = "parallel"))]
    record.queries.tables.iter().enumerate().try_for_each(validate_table)?;
    if record.memory.slots_dropped() {
      return Err("compacted execution record cannot be re-validated".into());
    }
    if record.memory.iter().any(|m| {
      u64::try_from(m.address).map_or(true, |address| {
        !self.program.field.contains(B::Word::from(address))
      })
    }) {
      return Err("ROM exceeds field capacity".into());
    }
    let validate_memory = |m: crate::memory::MemoryEntryRef<'_, B::Element>| {
      self
        .program
        .memory_layouts
        .get(m.cell.r#type)
        .ok_or("unknown recorded ROM type")?
        .validate(m.cell.value, self.program.field)
    };
    #[cfg(feature = "parallel")]
    record.memory.par_iter().try_for_each(validate_memory)?;
    #[cfg(not(feature = "parallel"))]
    record.memory.iter().try_for_each(validate_memory)?;
    Ok(())
  }

  /// Split a recursive entry's public depth word off its arguments. A
  /// recursive circuit provides its call with a final depth word, so its
  /// public claim carries one too; the soundness theorem holds for every
  /// value. Callers pass it after the arguments.
  pub(crate) fn entry_args<'x>(
    &self,
    id: usize,
    args: &'x [B::Element],
  ) -> (&'x [B::Element], Option<B::Element>) {
    if self.artifact.chips[self.members[id]].depth.column.is_some()
      && args.len() == self.program.inputs[id].width() + 1
      && let Some((depth, inputs)) = args.split_last()
    {
      (inputs, Some(*depth))
    } else {
      (args, None)
    }
  }

  /// The public arguments of `entry` for the claim `record` proves: `args`,
  /// followed for a recursive entry by its recorded depth word.
  pub fn public_args(
    &self,
    record: &Execution<B>,
    entry: &str,
    args: &[B::Element],
  ) -> Result<Vec<B::Element>, String> {
    Ok(self.root(record, entry, args)?.args)
  }

  fn root(
    &self,
    record: &Execution<B>,
    entry: &str,
    args: &[B::Element],
  ) -> Result<Claim<B::Element>, String> {
    let id = self.program.entry(entry)?.function;
    let (inputs, depth) = self.entry_args(id, args);
    self.program.inputs[id].validate(inputs, self.program.field)?;
    let table = &record.queries.tables[id];
    let query = table.lookup(inputs).1.ok_or("missing entry query")?;
    if *table.output(query).output != *record.output {
      return Err("root output mismatch".into());
    }
    let chip = self.members[id];
    let mut args = inputs.to_vec();
    if self.artifact.chips[chip].depth.column.is_some() {
      let recorded = self.program.field.from_u64(table.depth(query));
      if depth.is_some_and(|d| d != recorded) {
        return Err("entry depth word differs from the record".into());
      }
      args.push(recorded);
    }
    Ok(Claim {
      channel: self.callables[&self.artifact.chips[chip].name],
      args,
      output: record.output.clone(),
    })
  }

  fn claim(
    &self,
    chip: &Chip<B::Word>,
    row: &[B::Element],
  ) -> Claim<B::Element> {
    Claim {
      channel: self.callables[&chip.name],
      args: chip.inputs.iter().map(|&i| row[i]).collect(),
      output: chip
        .output
        .iter()
        .map(|p| p.eval(row, self.program.field))
        .collect(),
    }
  }
  fn send_claim(
    &self,
    send: &Send<B::Word>,
    row: &[B::Element],
  ) -> Claim<B::Element> {
    Claim {
      channel: self.callables[&send.channel],
      args: send.args.iter().map(|p| p.eval(row, self.program.field)).collect(),
      output: send.result.iter().map(|&i| row[i]).collect(),
    }
  }
  fn static_claim(&self, claim: &Claim<B::Element>) -> Result<bool, String> {
    let Some(map) = self
      .program
      .program
      .maps
      .get(claim.channel.wrapping_sub(self.program.program.functions.len()))
    else {
      return Ok(false);
    };
    let index = self.program.map_indexes[map.input]
      .as_ref()
      .ok_or("missing static map index")?;
    let row = index.get(&claim.args).ok_or("unavailable static map claim")?;
    if self.program.tables[map.output][row] != claim.output {
      return Err("wrong static map result".into());
    }
    Ok(true)
  }

  /// Independent diagnostic validation of every physical row, typed ROM
  /// lookup, static map membership and exact integer message balance.
  pub fn check(
    &self,
    record: &Execution<B>,
    trace: &Trace<B::Element>,
    entry: &str,
    args: &[B::Element],
  ) -> Result<(), String> {
    self.validate_record(record)?;
    if trace.matrices.len() != self.artifact.chips.len() {
      return Err("trace matrix count mismatch".into());
    }
    let field = self.program.field;
    let mut ledger: FxHashMap<Claim<B::Element>, i128> = FxHashMap::default();
    ledger.insert(self.root(record, entry, args)?, -1);
    for (chip, matrix) in self.artifact.chips.iter().zip(&trace.matrices) {
      if matrix.chip != chip.name
        || matrix.width != chip.width
        || matrix.unpadded_height > matrix.height
        || matrix.height.checked_mul(matrix.width) != Some(matrix.values.len())
        || matrix.multiplicities.len() != matrix.height
        || matrix.values.iter().any(|v| !field.valid(*v))
      {
        return Err("malformed trace matrix".into());
      }
      for row_id in 0..matrix.height {
        let row = matrix.row(row_id);
        if (row[chip.activation] != field.zero()
          && row[chip.activation] != field.one())
          || (row[chip.activation] == field.zero()
            && matrix.multiplicities[row_id] != 0)
        {
          return Err("invalid inactive row multiplicity or activation".into());
        }
        for (i, p) in chip.constraints.iter().enumerate() {
          if p.eval(row, field) != field.zero() {
            return Err(format!(
              "{} row {row_id}: constraint {i} is nonzero",
              chip.name
            ));
          }
        }
        for (i, cell) in chip.memory.iter().enumerate() {
          if cell.enable.eval(row, field) != field.one() {
            continue;
          }
          let address = usize::try_from(
            field
              .try_to_u64(cell.address.eval(row, field))
              .map_err(|_error| "ROM address overflow")?,
          )
          .ok()
          .ok_or("ROM address overflow")?;
          let value = &record
            .memory
            .get_by_width(cell.values.len(), address)
            .ok_or("missing circuit ROM cell")?
            .cell;
          if value.value.len() != cell.values.len()
            || value
              .value
              .iter()
              .zip(&cell.values)
              .any(|(&v, p)| v != p.eval(row, field))
          {
            return Err(format!(
              "{} row {row_id}: memory lookup {i} mismatch",
              chip.name
            ));
          }
        }
        let balance = ledger.entry(self.claim(chip, row)).or_default();
        *balance = balance
          .checked_add(i128::from(matrix.multiplicities[row_id]))
          .ok_or("ledger overflow")?;
        for send in &chip.sends {
          if send.enable.eval(row, field) == field.one() {
            let claim = self.send_claim(send, row);
            if !self.static_claim(&claim)? {
              let balance = ledger.entry(claim).or_default();
              *balance = balance.checked_sub(1).ok_or("ledger overflow")?;
            }
          }
        }
      }
    }
    if ledger.values().any(|&count| count != 0) {
      return Err("unbalanced trace messages".into());
    }
    Ok(())
  }
}

#[derive(Debug, PartialEq, Eq, Hash)]
struct Claim<F> {
  channel: usize,
  args: Vec<F>,
  output: Vec<F>,
}

//! Runtime for generated (native) executors.
//!
//! A generator turns a [`NativePlan`] into Rust function bodies; this module
//! owns everything those bodies may not reimplement: memoized calls, pending
//! query rejection, fixed-table calls, hint evaluation, typed ROM operations,
//! record accounting (including the call heights depth circuits read) and
//! error attribution. The plan is derived from the same normalized
//! representation the interpreter runs (dead code removed, registers
//! aliased, skippable instructions folded into dispatch entries, copy/jump
//! suffixes folded into return plans), so a generated executor produces the
//! interpreter's record, row for row, and its instruction count. Call heights
//! are kept by the runtime, so generated code does not depend on the trace.
//!
//! Memory-type indices are assigned from a hash map when a program is checked
//! and may differ between processes. Plans therefore name ROM operations by
//! function and PC, and the runtime resolves their type at execution time.
//!
//! Native executors for the four formal programs (`ixvm`, `verifier`,
//! `aggregation`, `aggregation_fixed`) are generated into `crates/formal-generated`
//! by `crates/ix-prover/src/codegen.rs` during `lake build ix` (selected by
//! default when compiled with `--features native`; the bytecode interpreter
//! in [`crate::execute`] serves as the differential reference oracle).
use crate::bytecode::{Binary, CheckedProgram, Instruction, Type};
use crate::execute::demand::{
  CallPolicy, DemandExecution, DemandPlan, DemandScratch, DemandStats,
  InterceptOutcome, MAX_DEMAND_FRAME_DEPTH, NO_MEMO_QUERY, next_adaptive_epoch,
  should_evict_active, should_evict_idle, should_evict_keep_active,
  should_evict_keep_idle, try_intercept,
};
use crate::execute::{Execution, ExecutionError};
use crate::field::FieldBackend;
use crate::hints::{
  ArenaData, DirectReadArenas, HintEntry, HintSite, PreparedHints,
};
use crate::host::DirectHintKind;
use crate::ixon::Writer;
use crate::query::{
  DemandFixedStep, FixedStep, HitError, LeafProbe, MutableQueryLog,
};
use crate::ram::RamStore;
use serde::{Deserialize, Serialize};

/// Version of the interface between generated code and this runtime. A
/// change to [`NativePlan`]'s meaning or to [`Runtime`]'s contract must bump it.
pub const ABI_VERSION: u32 = 3;

/// Word/arithmetic hint channels that generated native executors evaluate
/// inline through [`Runtime`]'s `hint_*` fast paths whenever the bound
/// [`PreparedHints`] registers the matching direct provider.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DirectHint {
  /// `u32.bytes`: 1 field -> 4 little-endian bytes of `x as u32`.
  U32Bytes,
  /// `u32.sub`: 2 fields -> 4 little-endian bytes of wrapping 32-bit `a - b`.
  U32Sub,
  /// `u32.add`: 2 little-endian 4-byte words -> 4-byte wrapping sum.
  U32Add,
  /// `u32.add3`: 3 little-endian 4-byte words -> 4-byte wrapping sum.
  U32Add3,
  /// `u32.lt`: 2 fields -> 12 bytes (`a`, `a - b`, `b`).
  U32Lt,
  /// `bytes_le`: 1 field -> 8 little-endian bytes.
  BytesLe,
  /// `ixcc.divmod`: 2 fields -> `(x / y, x % y)` (`(0, x)` at `y == 0`).
  IxccDivMod,
  /// `ixcc.divmod64`: 2 little-endian 8-byte words -> `(q_lo, q_hi, r_lo, r_hi)`.
  IxccDivMod64,
}

fn is_field_tuple(ty: &Type, n: usize) -> bool {
  matches!(
    ty,
    Type::Tuple { items }
      if items.len() == n && items.iter().all(|t| *t == Type::Field)
  )
}

fn is_nested_field_tuple(ty: &Type, outer: usize, inner: usize) -> bool {
  matches!(
    ty,
    Type::Tuple { items }
      if items.len() == outer
        && items.iter().all(|t| is_field_tuple(t, inner))
  )
}

impl DirectHint {
  /// Returns the [`DirectHint`] matching `op`'s channel name, nominal
  /// signature, and operand register widths, if any.
  pub fn match_instruction<W>(op: &Instruction<W>) -> Option<Self> {
    let Instruction::Hint { channel, key_type, r#type, key, dest } = op else {
      return None;
    };
    let kind = match channel.as_str() {
      "u32.bytes" if *key_type == Type::Field && is_field_tuple(r#type, 4) => {
        Self::U32Bytes
      },
      "u32.sub" if is_field_tuple(key_type, 2) && is_field_tuple(r#type, 4) => {
        Self::U32Sub
      },
      "u32.add"
        if is_nested_field_tuple(key_type, 2, 4)
          && is_field_tuple(r#type, 4) =>
      {
        Self::U32Add
      },
      "u32.add3"
        if is_nested_field_tuple(key_type, 3, 4)
          && is_field_tuple(r#type, 4) =>
      {
        Self::U32Add3
      },
      "u32.lt"
        if is_field_tuple(key_type, 2)
          && is_nested_field_tuple(r#type, 3, 4) =>
      {
        Self::U32Lt
      },
      "bytes_le" if *key_type == Type::Field && is_field_tuple(r#type, 8) => {
        Self::BytesLe
      },
      crate::library::ixcc::DIVMOD
        if is_field_tuple(key_type, 2) && is_field_tuple(r#type, 2) =>
      {
        Self::IxccDivMod
      },
      crate::library::ixcc::DIVMOD64
        if is_nested_field_tuple(key_type, 2, 8)
          && is_field_tuple(r#type, 4) =>
      {
        Self::IxccDivMod64
      },
      _ => return None,
    };
    (key.len() == kind.inputs() && dest.len() == kind.outputs()).then_some(kind)
  }

  /// Expected flat key width in field elements.
  pub const fn inputs(self) -> usize {
    match self {
      Self::U32Bytes | Self::BytesLe => 1,
      Self::U32Sub | Self::U32Lt | Self::IxccDivMod => 2,
      Self::U32Add => 8,
      Self::U32Add3 => 12,
      Self::IxccDivMod64 => 16,
    }
  }

  /// Expected flat output width in field elements.
  pub const fn outputs(self) -> usize {
    match self {
      Self::IxccDivMod => 2,
      Self::U32Bytes
      | Self::U32Sub
      | Self::U32Add
      | Self::U32Add3
      | Self::IxccDivMod64 => 4,
      Self::BytesLe => 8,
      Self::U32Lt => 12,
    }
  }

  /// The [`Runtime`] method name generated code calls for this hint.
  pub const fn runtime_method(self) -> &'static str {
    match self {
      Self::U32Bytes => "hint_u32_bytes",
      Self::U32Sub => "hint_u32_sub",
      Self::U32Add => "hint_u32_add",
      Self::U32Add3 => "hint_u32_add3",
      Self::U32Lt => "hint_u32_lt",
      Self::BytesLe => "hint_bytes_le",
      Self::IxccDivMod => "hint_ixcc_divmod",
      Self::IxccDivMod64 => "hint_ixcc_divmod64",
    }
  }

  const fn bit(self) -> u8 {
    1u8 << (self as u8)
  }

  fn from_host(kind: DirectHintKind) -> Self {
    match kind {
      DirectHintKind::U32Bytes => Self::U32Bytes,
      DirectHintKind::U32Sub => Self::U32Sub,
      DirectHintKind::U32Add => Self::U32Add,
      DirectHintKind::U32Add3 => Self::U32Add3,
      DirectHintKind::U32Lt => Self::U32Lt,
      DirectHintKind::BytesLe => Self::BytesLe,
      DirectHintKind::IxccDivMod => Self::IxccDivMod,
      DirectHintKind::IxccDivMod64 => Self::IxccDivMod64,
    }
  }
}

fn compute_direct_hints<B: FieldBackend<Word = u64>>(
  program: &CheckedProgram<B>,
  sites: &[Vec<Option<HintSite<B::Element>>>],
) -> u8 {
  let mut enabled = 0u8;
  let mut disabled = 0u8;
  for ((function, exec), site_row) in program
    .program
    .functions
    .iter()
    .zip(&program.execution_functions)
    .zip(sites)
  {
    for ((op, exec_op), site) in
      function.code.iter().zip(&exec.code).zip(site_row)
    {
      if !matches!(exec_op, Instruction::Hint { .. }) {
        continue;
      }
      let Some(expected) = DirectHint::match_instruction(op) else {
        continue;
      };
      let bit = expected.bit();
      if site.as_ref().and_then(|s| s.direct).map(DirectHint::from_host)
        == Some(expected)
      {
        enabled |= bit;
      } else {
        disabled |= bit;
      }
    }
  }
  enabled & !disabled
}

/// Stream-read hint channels (`(channel, offset) -> Field | [Field; N]`) that
/// generated native executors evaluate inline through [`Runtime::hint_io_read`]
/// whenever every live matching site binds the same unobserved
/// [`DirectReadArenas`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DirectIoRead {
  /// `ixvm.io.read`: `(Field, Field) -> Field`.
  Read1Scalar,
  /// `stark.io.read1`: `(Field, Field) -> [Field; 1]`.
  Read1,
  /// `stark.io.read8`: `(Field, Field) -> [Field; 8]`.
  Read8,
  /// `stark.io.read64`: `(Field, Field) -> [Field; 64]`.
  Read64,
}

impl DirectIoRead {
  /// Returns the [`DirectIoRead`] matching `op`'s channel name, nominal
  /// signature, and operand widths, if any.
  pub fn match_instruction<W>(op: &Instruction<W>) -> Option<Self> {
    let Instruction::Hint { channel, key_type, r#type, key, dest } = op else {
      return None;
    };
    if !is_field_tuple(key_type, 2) || key.len() != 2 {
      return None;
    }
    let kind = match channel.as_str() {
      "ixvm.io.read" if *r#type == Type::Field => Self::Read1Scalar,
      "stark.io.read1" if is_field_tuple(r#type, 1) => Self::Read1,
      "stark.io.read8" if is_field_tuple(r#type, 8) => Self::Read8,
      "stark.io.read64" if is_field_tuple(r#type, 64) => Self::Read64,
      _ => return None,
    };
    (dest.len() == kind.outputs()).then_some(kind)
  }

  /// Expected flat output width in field elements.
  pub const fn outputs(self) -> usize {
    match self {
      Self::Read1Scalar | Self::Read1 => 1,
      Self::Read8 => 8,
      Self::Read64 => 64,
    }
  }
}

fn compute_direct_io_arenas<B: FieldBackend<Word = u64>>(
  program: &CheckedProgram<B>,
  sites: &[Vec<Option<HintSite<B::Element>>>],
) -> Option<DirectReadArenas<B::Element>> {
  let mut chosen: Option<DirectReadArenas<B::Element>> = None;
  for ((function, exec), site_row) in program
    .program
    .functions
    .iter()
    .zip(&program.execution_functions)
    .zip(sites)
  {
    for ((op, exec_op), site) in
      function.code.iter().zip(&exec.code).zip(site_row)
    {
      if !matches!(exec_op, Instruction::Hint { .. }) {
        continue;
      }
      if DirectIoRead::match_instruction(op).is_none() {
        continue;
      }
      let arenas = site.as_ref().and_then(|s| s.direct_read.as_ref())?;
      match &chosen {
        None => chosen = Some(arenas.clone()),
        Some(prev) if prev.ptr_eq(arenas) => {},
        Some(_) => return None,
      }
    }
  }
  chosen
}

#[inline(always)]
fn u32_bytes<B: FieldBackend<Word = u64>>(fd: B, word: u32) -> [B::Element; 4] {
  let bytes = word.to_le_bytes();
  [
    fd.from_u64(u64::from(bytes[0])),
    fd.from_u64(u64::from(bytes[1])),
    fd.from_u64(u64::from(bytes[2])),
    fd.from_u64(u64::from(bytes[3])),
  ]
}

#[inline(always)]
#[allow(clippy::cast_possible_truncation)] // Bounds are checked before casting.
fn read_u32_word<B: FieldBackend<Word = u64>>(
  fd: B,
  bytes: &[B::Element],
) -> Option<u32> {
  let b0 = fd.to_u64(bytes[0]);
  let b1 = fd.to_u64(bytes[1]);
  let b2 = fd.to_u64(bytes[2]);
  let b3 = fd.to_u64(bytes[3]);
  if (b0 | b1 | b2 | b3) > 255 {
    return None;
  }
  Some(u32::from_le_bytes([b0 as u8, b1 as u8, b2 as u8, b3 as u8]))
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct NativePlan {
  pub abi: u32,
  pub modulus: u64,
  #[serde(default)]
  pub no_memoize: bool,
  pub functions: Vec<NativeFunction>,
  /// Callables after `functions` are fixed-table maps, in program order.
  pub maps: Vec<NativeMap>,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct NativeMap {
  pub name: String,
  pub inputs: usize,
  pub outputs: usize,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct NativeFunction {
  pub name: String,
  pub inputs: usize,
  pub outputs: usize,
  pub registers: usize,
  #[serde(default)]
  pub is_mutable: bool,
  /// Registers written once by a literal, set before the body runs.
  pub initial: Vec<(usize, u64)>,
  /// Dispatch entries; execution starts at entry 0.
  pub entries: Vec<NativeEntry>,
}

/// One interpreter dispatch: the operation at `pc`, after any folded
/// instructions, which are included in `instructions`.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct NativeEntry {
  pub pc: usize,
  pub instructions: u64,
  pub op: NativeOp,
  /// The entry that follows when control falls through.
  pub next: Option<usize>,
}

/// Register-level operations. Branch and jump targets are entry indices.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum NativeOp {
  Literal {
    dest: usize,
    value: u64,
  },
  Copy {
    dest: Vec<usize>,
    source: Vec<usize>,
  },
  Neg {
    dest: usize,
    source: usize,
  },
  Binary {
    dest: usize,
    operator: Binary,
    left: usize,
    right: usize,
  },
  Guard {
    tests: Vec<(usize, u64)>,
    message: String,
  },
  /// Falls through when every test holds, otherwise continues at `target`.
  Branch {
    tests: Vec<(usize, u64)>,
    target: usize,
  },
  Jump {
    target: usize,
  },
  Call {
    function: usize,
    args: Vec<usize>,
    dest: Vec<usize>,
  },
  Map {
    function: usize,
    args: Vec<usize>,
    dest: Vec<usize>,
  },
  Store {
    value: Vec<usize>,
    dest: usize,
  },
  Load {
    pointer: usize,
    dest: Vec<usize>,
  },
  Hint {
    key: Vec<usize>,
    dest: Vec<usize>,
  },
  Assert {
    left: Vec<usize>,
    right: Vec<usize>,
    message: String,
  },
  /// An operation with no runtime effect (an unchecked assertion).
  Nop,
  Return {
    values: Vec<usize>,
  },
  Fail {
    message: String,
  },
  PtrEq {
    dest: usize,
    left: usize,
    right: usize,
  },
  Alloc {
    values: Vec<usize>,
    dest: usize,
  },
  Read {
    pointer: usize,
    dest: Vec<usize>,
  },
  Write {
    pointer: usize,
    values: Vec<usize>,
  },
  AllocSlice {
    init: Vec<usize>,
    len: usize,
    dest: [usize; 2],
  },
  SliceLen {
    slice: [usize; 2],
    dest: usize,
  },
  SliceRead {
    slice: [usize; 2],
    index: usize,
    dest: Vec<usize>,
  },
  SliceWrite {
    slice: [usize; 2],
    index: usize,
    values: Vec<usize>,
  },
  SliceSub {
    slice: [usize; 2],
    start: usize,
    len: usize,
    dest: [usize; 2],
  },
}

impl<B: FieldBackend<Word = u64>> CheckedProgram<B> {
  /// The normalized execution representation, in the form generators consume.
  pub fn native_plan(&self) -> NativePlan {
    let field = self.field;
    let functions = self.program.functions.len();
    let mut out = Vec::with_capacity(functions);
    for function in 0..functions {
      let steps = &self.steps[function];
      let code = &self.execution_functions[function].code;
      let returns = &self.returns[function];
      // The same reachable entries, in the same order, as dispatch::prepare.
      let mut reachable = vec![false; steps.len()];
      let mut pending = vec![0];
      while let Some(pc) = pending.pop() {
        if std::mem::replace(&mut reachable[pc], true) {
          continue;
        }
        let step = &steps[pc];
        if returns[step.pc].is_some() {
          continue;
        }
        match &code[step.pc] {
          Instruction::Ret { .. } | Instruction::Fail { .. } => (),
          Instruction::Jump { target } => pending.push(*target),
          Instruction::Branch { tests, otherwise } => {
            if !tests.is_empty() {
              pending.push(*otherwise);
            }
            pending.push(step.pc + 1);
          },
          _ => pending.push(step.pc + 1),
        }
      }
      let pcs: Vec<_> = reachable
        .iter()
        .enumerate()
        .filter_map(|(pc, &reachable)| reachable.then_some(pc))
        .collect();
      let mut index = vec![usize::MAX; steps.len()];
      for (i, &pc) in pcs.iter().enumerate() {
        index[pc] = i;
      }
      let entry =
        |pc: usize| index.get(pc).copied().filter(|&i| i != usize::MAX);
      let word = |value: &B::Element| field.to_u64(*value);
      let tests = |tests: &[(usize, B::Element)]| {
        tests.iter().map(|(r, v)| (*r, word(v))).collect::<Vec<_>>()
      };
      let entries = pcs
        .iter()
        .map(|&pc| {
          let step = &steps[pc];
          if let Some(ret) = &returns[step.pc] {
            return NativeEntry {
              pc: ret.pc,
              instructions: step.skipped + ret.instructions,
              op: NativeOp::Return { values: ret.values.clone() },
              next: None,
            };
          }
          use Instruction as I;
          let op = match &code[step.pc] {
            I::Literal { dest, value } => {
              NativeOp::Literal { dest: *dest, value: word(value) }
            },
            I::Copy { dest, source } => {
              NativeOp::Copy { dest: dest.clone(), source: source.clone() }
            },
            I::Neg { dest, source } => {
              NativeOp::Neg { dest: *dest, source: *source }
            },
            I::Binary { dest, operator, left, right } => NativeOp::Binary {
              dest: *dest,
              operator: *operator,
              left: *left,
              right: *right,
            },
            I::Guard { tests: t, message } => {
              NativeOp::Guard { tests: tests(t), message: message.clone() }
            },
            I::Branch { tests: t, otherwise } if !t.is_empty() => {
              NativeOp::Branch {
                tests: tests(t),
                target: entry(*otherwise).expect("reachable branch target"),
              }
            },
            I::Branch { .. } => NativeOp::Nop,
            I::Jump { target } => NativeOp::Jump {
              target: entry(*target).expect("reachable jump target"),
            },
            I::Call { function: callee, args, dest } => {
              if *callee < functions {
                NativeOp::Call {
                  function: *callee,
                  args: args.clone(),
                  dest: dest.clone(),
                }
              } else {
                NativeOp::Map {
                  function: *callee,
                  args: args.clone(),
                  dest: dest.clone(),
                }
              }
            },
            I::Store { value, dest, .. } => {
              NativeOp::Store { value: value.clone(), dest: *dest }
            },
            I::Load { pointer, dest, .. } => {
              NativeOp::Load { pointer: *pointer, dest: dest.clone() }
            },
            I::Hint { key, dest, .. } => {
              NativeOp::Hint { key: key.clone(), dest: dest.clone() }
            },
            I::AssertEq { left, right, message, runtime_check } => {
              if *runtime_check {
                NativeOp::Assert {
                  left: left.clone(),
                  right: right.clone(),
                  message: message
                    .clone()
                    .unwrap_or_else(|| "equality assertion failed".into()),
                }
              } else {
                NativeOp::Nop
              }
            },
            I::Ret { value } => NativeOp::Return { values: value.clone() },
            I::Fail { message } => NativeOp::Fail { message: message.clone() },
            I::PtrEq { dest, left, right }
            | I::MutPtrEq { dest, left, right } => {
              NativeOp::PtrEq { dest: *dest, left: *left, right: *right }
            },
            I::Alloc { values, dest, .. } => {
              NativeOp::Alloc { values: values.clone(), dest: *dest }
            },
            I::Read { pointer, dest, .. } => {
              NativeOp::Read { pointer: *pointer, dest: dest.clone() }
            },
            I::Write { pointer, values, .. } => {
              NativeOp::Write { pointer: *pointer, values: values.clone() }
            },
            I::AllocSlice { init, len, dest, .. } => NativeOp::AllocSlice {
              init: init.clone(),
              len: *len,
              dest: [dest[0], dest[1]],
            },
            I::SliceLen { slice, dest, .. } => {
              NativeOp::SliceLen { slice: [slice[0], slice[1]], dest: *dest }
            },
            I::SliceRead { slice, index, dest, .. } => NativeOp::SliceRead {
              slice: [slice[0], slice[1]],
              index: *index,
              dest: dest.clone(),
            },
            I::SliceWrite { slice, index, values, .. } => {
              NativeOp::SliceWrite {
                slice: [slice[0], slice[1]],
                index: *index,
                values: values.clone(),
              }
            },
            I::SliceSub { slice, start, len, dest, .. } => NativeOp::SliceSub {
              slice: [slice[0], slice[1]],
              start: *start,
              len: *len,
              dest: [dest[0], dest[1]],
            },
          };
          let next = match op {
            NativeOp::Return { .. }
            | NativeOp::Fail { .. }
            | NativeOp::Jump { .. } => None,
            _ => entry(step.pc + 1),
          };
          NativeEntry { pc: step.pc, instructions: step.skipped + 1, op, next }
        })
        .collect();
      out.push(NativeFunction {
        name: self.program.functions[function].name.clone(),
        inputs: self.inputs[function].width(),
        outputs: self.outputs[function].width(),
        registers: self.execution_functions[function].registers,
        is_mutable: self.program.functions[function].is_mutable,
        initial: self.initial_registers[function]
          .iter()
          .map(|(r, v)| (*r, word(v)))
          .collect(),
        entries,
      });
    }
    let maps = self
      .program
      .maps
      .iter()
      .enumerate()
      .map(|(i, map)| NativeMap {
        name: map.name.clone(),
        inputs: self.inputs[functions + i].width(),
        outputs: self.outputs[functions + i].width(),
      })
      .collect();
    NativePlan {
      abi: ABI_VERSION,
      modulus: field.modulus(),
      no_memoize: self.program.no_memoize,
      functions: out,
      maps,
    }
  }

  /// Execute with a generated [`Kernel`] and no hints, mirroring
  /// [`CheckedProgram::execute`].
  pub fn execute_native<K: Kernel>(
    &self,
    entry: &str,
    args: Vec<B::Element>,
  ) -> Result<Execution<B>, ExecutionError> {
    self.execute_native_with_hints::<K>(entry, args, &[])
  }

  /// Execute with a generated [`Kernel`] and explicit hint entries, mirroring
  /// [`CheckedProgram::execute_with_hints`].
  pub fn execute_native_with_hints<K: Kernel>(
    &self,
    entry: &str,
    args: Vec<B::Element>,
    hints: &[HintEntry],
  ) -> Result<Execution<B>, ExecutionError> {
    let error = |message| ExecutionError {
      function: entry.into(),
      instruction: 0,
      resource: None,
      message,
    };
    let selected = self.entry(entry).map_err(error)?;
    self.inputs[selected.function]
      .validate(&args, self.field)
      .map_err(error)?;
    let prepared = self.prepare_hints(hints).map_err(error)?;
    let native = prepared.bind_native::<K>().map_err(error)?;
    native.execute(entry, args)
  }

  /// Identifies the program and the plan generated code was emitted from:
  /// the whole serialized program (bytecode, enums, tables, maps, entries and
  /// hint-site metadata), its normalized plan, the field and the ABI version.
  /// Computed once per checked program.
  pub fn native_fingerprint(&self) -> &str {
    self
      .native_fingerprint
      .get_or_init(|| native_fingerprint(&self.program, &self.native_plan()))
  }
}

/// Version of the encoding hashed by [`native_fingerprint`]. Bumping it
/// invalidates every generated executor.
pub const NATIVE_FINGERPRINT_SCHEME: u32 = 2;

const NATIVE_FINGERPRINT_DOMAIN: &[u8] = b"aiur-native-fingerprint\0";

/// BLAKE3, as lowercase hex, over the domain, [`NATIVE_FINGERPRINT_SCHEME`],
/// [`ABI_VERSION`], the plan's modulus, the bytecode in Ixon serialization
/// with table rows inline ([`crate::artifact::program_bytes`]) and the
/// encoding of every field of `plan`.
pub fn native_fingerprint(
  program: &crate::Program,
  plan: &NativePlan,
) -> String {
  let program = crate::artifact::program_bytes(program);
  let encoded = plan_bytes(plan);
  let mut hasher = blake3::Hasher::new();
  hasher.update(NATIVE_FINGERPRINT_DOMAIN);
  hasher.update(&NATIVE_FINGERPRINT_SCHEME.to_le_bytes());
  hasher.update(&ABI_VERSION.to_le_bytes());
  hasher.update(&plan.modulus.to_le_bytes());
  hasher.update(&(program.len() as u64).to_le_bytes());
  hasher.update(&program);
  hasher.update(&(encoded.len() as u64).to_le_bytes());
  hasher.update(&encoded);
  hasher.finalize().to_hex().to_string()
}

/// The canonical encoding of every field of a plan, with one tag per
/// operation variant.
fn plan_bytes(plan: &NativePlan) -> Vec<u8> {
  let mut w = Writer::new();
  w.nat(u64::from(plan.abi));
  w.nat(plan.modulus);
  w.u8(u8::from(plan.no_memoize));
  w.usize(plan.functions.len());
  for function in &plan.functions {
    w.str(&function.name);
    w.usize(function.inputs);
    w.usize(function.outputs);
    w.usize(function.registers);
    w.u8(u8::from(function.is_mutable));
    w.usize(function.initial.len());
    for &(register, value) in &function.initial {
      w.usize(register);
      w.nat(value);
    }
    w.usize(function.entries.len());
    for entry in &function.entries {
      w.usize(entry.pc);
      w.nat(entry.instructions);
      write_op(&mut w, &entry.op);
      match entry.next {
        None => w.u8(0),
        Some(next) => {
          w.u8(1);
          w.usize(next);
        },
      }
    }
  }
  w.usize(plan.maps.len());
  for map in &plan.maps {
    w.str(&map.name);
    w.usize(map.inputs);
    w.usize(map.outputs);
  }
  w.into_bytes()
}

fn write_op(w: &mut Writer, op: &NativeOp) {
  let tests = |w: &mut Writer, tests: &[(usize, u64)]| {
    w.usize(tests.len());
    for &(register, value) in tests {
      w.usize(register);
      w.nat(value);
    }
  };
  match op {
    NativeOp::Literal { dest, value } => {
      w.u8(0);
      w.usize(*dest);
      w.nat(*value);
    },
    NativeOp::Copy { dest, source } => {
      w.u8(1);
      w.usizes(dest);
      w.usizes(source);
    },
    NativeOp::Neg { dest, source } => {
      w.u8(2);
      w.usize(*dest);
      w.usize(*source);
    },
    NativeOp::Binary { dest, operator, left, right } => {
      w.u8(3);
      w.usize(*dest);
      w.u8(match operator {
        Binary::Add => 0,
        Binary::Sub => 1,
        Binary::Mul => 2,
        Binary::Div => 3,
      });
      w.usize(*left);
      w.usize(*right);
    },
    NativeOp::Guard { tests: t, message } => {
      w.u8(4);
      tests(w, t);
      w.str(message);
    },
    NativeOp::Branch { tests: t, target } => {
      w.u8(5);
      tests(w, t);
      w.usize(*target);
    },
    NativeOp::Jump { target } => {
      w.u8(6);
      w.usize(*target);
    },
    NativeOp::Call { function, args, dest } => {
      w.u8(7);
      w.usize(*function);
      w.usizes(args);
      w.usizes(dest);
    },
    NativeOp::Map { function, args, dest } => {
      w.u8(8);
      w.usize(*function);
      w.usizes(args);
      w.usizes(dest);
    },
    NativeOp::Store { value, dest } => {
      w.u8(9);
      w.usizes(value);
      w.usize(*dest);
    },
    NativeOp::Load { pointer, dest } => {
      w.u8(10);
      w.usize(*pointer);
      w.usizes(dest);
    },
    NativeOp::Hint { key, dest } => {
      w.u8(11);
      w.usizes(key);
      w.usizes(dest);
    },
    NativeOp::Assert { left, right, message } => {
      w.u8(12);
      w.usizes(left);
      w.usizes(right);
      w.str(message);
    },
    NativeOp::Nop => w.u8(13),
    NativeOp::Return { values } => {
      w.u8(14);
      w.usizes(values);
    },
    NativeOp::Fail { message } => {
      w.u8(15);
      w.str(message);
    },
    NativeOp::PtrEq { dest, left, right } => {
      w.u8(16);
      w.usize(*dest);
      w.usize(*left);
      w.usize(*right);
    },
    NativeOp::Alloc { values, dest } => {
      w.u8(17);
      w.usizes(values);
      w.usize(*dest);
    },
    NativeOp::Read { pointer, dest } => {
      w.u8(18);
      w.usize(*pointer);
      w.usizes(dest);
    },
    NativeOp::Write { pointer, values } => {
      w.u8(19);
      w.usize(*pointer);
      w.usizes(values);
    },
    NativeOp::AllocSlice { init, len, dest } => {
      w.u8(20);
      w.usizes(init);
      w.usize(*len);
      w.usize(dest[0]);
      w.usize(dest[1]);
    },
    NativeOp::SliceLen { slice, dest } => {
      w.u8(21);
      w.usize(slice[0]);
      w.usize(slice[1]);
      w.usize(*dest);
    },
    NativeOp::SliceRead { slice, index, dest } => {
      w.u8(22);
      w.usize(slice[0]);
      w.usize(slice[1]);
      w.usize(*index);
      w.usizes(dest);
    },
    NativeOp::SliceWrite { slice, index, values } => {
      w.u8(23);
      w.usize(slice[0]);
      w.usize(slice[1]);
      w.usize(*index);
      w.usizes(values);
    },
    NativeOp::SliceSub { slice, start, len, dest } => {
      w.u8(24);
      w.usize(slice[0]);
      w.usize(slice[1]);
      w.usize(*start);
      w.usize(*len);
      w.usize(dest[0]);
      w.usize(dest[1]);
    },
  }
}

/// A generated executor for one program.
pub trait Kernel {
  /// [`CheckedProgram::native_fingerprint`] of the program it was emitted from.
  const FINGERPRINT: &'static str;
  /// Run `function`'s body for the pending query `row`, writing its result.
  fn run<B: FieldBackend<Word = u64>>(
    rt: &mut Runtime<'_, B>,
    function: usize,
    row: usize,
    args: &[B::Element],
    output: &mut Vec<B::Element>,
  ) -> Result<(), Failed>;

  /// Demand-mode entry point monomorphized with `DEMAND = true` so sound
  /// execution (`run`, `DEMAND = false`) pays zero demand branching or
  /// bookkeeping overhead. Defaults to [`Self::run`] for legacy kernels.
  fn run_demand<B: FieldBackend<Word = u64>>(
    rt: &mut Runtime<'_, B>,
    function: usize,
    row: usize,
    args: &[B::Element],
    output: &mut Vec<B::Element>,
  ) -> Result<(), Failed> {
    Self::run(rt, function, row, args, output)
  }
}

/// Stack reserved for the thread a native execution runs on. Pages are only
/// committed when touched, so this bounds recursion depth, not memory use.
const NATIVE_STACK: usize = 4 << 30;

/// Size of each heap segment `stacker` adds beyond [`NATIVE_STACK`].
const STACK_SEGMENT: usize = 1 << 30;

/// Per-thread stack accounting for the running native execution: the stack
/// top when it started, the cached lower stack limit on the thread's own
/// stack, the lowest address [`grow`] has seen on that stack, and the number
/// of heap segments added beyond it.
#[derive(Clone, Copy)]
struct StackUse {
  top: usize,
  limit: usize,
  lowest: usize,
  segments: usize,
}

thread_local! {
  static STACK_USE: std::cell::Cell<StackUse> = const {
    std::cell::Cell::new(StackUse { top: 0, limit: 0, lowest: 0, segments: 0 })
  };
}

#[inline(always)]
fn stack_address() -> usize {
  let marker = 0u8;
  std::hint::black_box(&marker) as *const u8 as usize
}

/// Bytes of stack the current thread's native execution has touched: the
/// depth reached on its own stack plus any heap segments, at their full size.
fn stack_bytes() -> usize {
  let used = STACK_USE.get();
  (used.top - used.lowest) + used.segments * STACK_SEGMENT
}

/// Run `f` with at least `red_zone` bytes of stack. Native executions run on
/// a thread with [`NATIVE_STACK`] bytes, so the hot path verifies remaining
/// space against the cached thread stack limit without calling into `stacker`,
/// falling back to [`grow_slow`] only near the limit or on heap segments.
#[inline(always)]
pub fn grow<R>(red_zone: usize, f: impl FnOnce() -> R) -> R {
  let here = stack_address();
  let used = STACK_USE.get();
  if here <= used.top && here.saturating_sub(used.limit) >= red_zone {
    if here < used.lowest {
      STACK_USE.set(StackUse { lowest: here, ..used });
    }
    return f();
  }
  grow_slow(red_zone, here, f)
}

#[cold]
#[inline(never)]
fn grow_slow<R>(red_zone: usize, here: usize, f: impl FnOnce() -> R) -> R {
  let mut used = STACK_USE.get();
  // Addresses on a heap segment are outside the thread's own stack range.
  if here < used.lowest && here <= used.top && used.top - here <= NATIVE_STACK {
    used.lowest = here;
    STACK_USE.set(used);
  }
  if stacker::remaining_stack().is_some_and(|left| left < red_zone) {
    used.segments += 1;
    STACK_USE.set(used);
  }
  stacker::maybe_grow(red_zone, STACK_SEGMENT, f)
}

/// The outcome of requesting a query.
pub enum Begin {
  /// A completed query; its multiplicity has been incremented.
  Cached(usize),
  /// A new pending row; the caller must run the body and [`Runtime::finish`] it.
  Started(usize),
}

type Narrow = u16;

/// Call counts of one fixed table's rows, kept outside the record while
/// generated code runs. A row counts in a `u16` and carries each wrap into
/// a `u64`, so the counters calls touch at random take a quarter of the
/// cache a `u64` per row would; the arrays are added into the table's
/// record when the execution succeeds ([`Runtime::merge_tallies`]). They
/// are reached only through raw pointers, never through a reference, so
/// [`Tally`] handles stay valid while generated code borrows the runtime.
struct TallyStore {
  narrow: std::ptr::NonNull<Narrow>,
  wraps: std::ptr::NonNull<u64>,
  rows: usize,
}

impl TallyStore {
  fn new(rows: usize) -> Self {
    let narrow =
      Box::into_raw(vec![Narrow::default(); rows].into_boxed_slice());
    let wraps = Box::into_raw(vec![0u64; rows].into_boxed_slice());
    // SAFETY: `Box::into_raw` never returns null.
    unsafe {
      Self {
        narrow: std::ptr::NonNull::new_unchecked(narrow.cast()),
        wraps: std::ptr::NonNull::new_unchecked(wraps.cast()),
        rows,
      }
    }
  }

  /// The total count of `row`.
  fn count(&self, row: usize) -> Option<u64> {
    assert!(row < self.rows);
    // SAFETY: both arrays have `rows` entries.
    let (narrow, wraps) = unsafe {
      (*self.narrow.as_ptr().add(row), *self.wraps.as_ptr().add(row))
    };
    u64::try_from((u128::from(wraps) << Narrow::BITS) + u128::from(narrow)).ok()
  }
}

impl Drop for TallyStore {
  fn drop(&mut self) {
    // SAFETY: both arrays came from `Box::into_raw` with `rows` entries and
    // are freed only here.
    unsafe {
      drop(Box::from_raw(std::ptr::slice_from_raw_parts_mut(
        self.narrow.as_ptr(),
        self.rows,
      )));
      drop(Box::from_raw(std::ptr::slice_from_raw_parts_mut(
        self.wraps.as_ptr(),
        self.rows,
      )));
    }
  }
}

/// A handle to the counters of a fixed table with `ROWS` rows
/// ([`Runtime::tally`]), for generated code that computes a call's row and
/// outputs itself.
#[derive(Clone, Copy)]
pub struct Tally<const ROWS: usize> {
  narrow: std::ptr::NonNull<Narrow>,
  wraps: std::ptr::NonNull<u64>,
}

impl<const ROWS: usize> Tally<ROWS> {
  /// Count one call that selected `row`. A `u64` total cannot overflow
  /// within one execution, so no overflow check is made here; the totals
  /// are checked when they are added into the record.
  #[inline(always)]
  pub fn bump(self, row: usize) {
    assert!(row < ROWS, "fixed-table row out of range");
    // SAFETY: `Runtime::tally` handed out this handle for arrays of `ROWS`
    // entries, which outlive every use its contract allows.
    unsafe {
      let narrow = self.narrow.as_ptr().add(row);
      let count = (*narrow).wrapping_add(1);
      *narrow = count;
      if count == 0 {
        *self.wraps.as_ptr().add(row) += 1;
      }
    }
  }
  /// Count one call that selected `row` without a bounds check.
  ///
  /// # Safety
  ///
  /// `row` must be strictly less than `ROWS`.
  #[inline(always)]
  unsafe fn bump_unchecked(self, row: usize) {
    debug_assert!(row < ROWS);
    // SAFETY: caller guarantees `row < ROWS`.
    unsafe {
      let narrow = self.narrow.as_ptr().add(row);
      let count = (*narrow).wrapping_add(1);
      *narrow = count;
      if count == 0 {
        *self.wraps.as_ptr().add(row) += 1;
      }
    }
  }
}

/// A failed operation. The error itself is held by the [`Runtime`]
/// ([`Runtime::take_failure`]); keeping `Result`s one word wide keeps the
/// many `?` branches in generated code small.
#[derive(Clone, Copy, Debug)]
pub struct Failed;

/// Sentinel query row returned by [`Runtime::begin`] / [`Runtime::begin_or_read`]
/// for non-memoized frames in untrusted demand mode.
const NO_MEMO_ROW: usize = NO_MEMO_QUERY;

/// Sentinel query row returned by [`Runtime::begin`] (`M > 8`) when a native
/// demand intercept handled the call and wrote its result into
/// `demand.scratch.intercept_out`. The generated caller immediately reads it
/// via [`Runtime::read_output`] before any other runtime call.
const INTERCEPT_ROW: usize = usize::MAX - 1;

const _: () = assert!(usize::BITS >= 64);

/// Packs `(epoch, row)` into an opaque native frame token for started
/// `MemoAdaptive` calls. `QueryTable` row indices are strictly `< u32::MAX`
/// and `epoch` skips `u32::MAX`, so tokens never collide with [`NO_MEMO_ROW`]
/// (`usize::MAX`) or [`INTERCEPT_ROW`] (`usize::MAX - 1`).
#[inline(always)]
fn encode_adaptive_row(epoch: u32, row: usize) -> usize {
  debug_assert!(row < u32::MAX as usize);
  debug_assert_ne!(epoch, u32::MAX);
  ((epoch as usize) << 32) | (row & 0xffff_ffff)
}

#[inline(always)]
fn decode_adaptive_row(token: usize) -> (u32, usize) {
  #[allow(clippy::cast_possible_truncation)] // Top 32 bits hold the u32 epoch.
  let epoch = (token >> 32) as u32;
  (epoch, token & 0xffff_ffff)
}

struct NativeDemand<'a, B: FieldBackend<Word = u64>> {
  policies: Vec<CallPolicy>,
  hits: Vec<u32>,
  active: Vec<u32>,
  epochs: Vec<u32>,
  arenas: Option<&'a [ArenaData<'a>]>,
  scratch: DemandScratch<B::Element>,
  stats: DemandStats,
  profile: bool,
  depth: usize,
}

/// The execution state generated code operates on. Hot entry points are
/// small; everything else is out of line, because generated bodies are
/// straight-line code whose size, not instruction count, limits their speed.
pub struct Runtime<'a, B: FieldBackend<Word = u64>> {
  program: &'a CheckedProgram<B>,
  sites: &'a [Vec<Option<HintSite<B::Element>>>],
  /// Bitmask of [`DirectHint`] kinds whose live sites in `program` all bind
  /// their matching direct provider (`HintSite::direct`).
  direct_hints: u8,
  /// Backing immutable arenas when every live [`DirectIoRead`] site in
  /// `program` binds the same unobserved [`DirectReadArenas`].
  io_arenas: Option<&'a DirectReadArenas<B::Element>>,
  record: Execution<B>,
  failure: Option<ExecutionError>,
  /// Function SCCs of the depth circuits, when heights are recorded.
  sccs: Option<&'a [u32]>,
  /// While heights are recorded, one entry per pending query, innermost
  /// last: its function's SCC and its height so far, one more than its
  /// highest finished or cached callee in the same SCC.
  heights: Vec<(u32, u64)>,
  /// Which functions record row references, when any do.
  refs: Option<&'a crate::refs::RefPlan>,
  /// While references are recorded, one entry per pending query, innermost
  /// last: its function's reference sites if it records them, its row and
  /// where its pending references start.
  frames: Vec<(Option<&'a crate::refs::FunctionRefs>, usize, usize)>,
  pending: crate::refs::Pending,
  /// The counters [`Self::tally`] handed out, by callable index.
  tallies: Vec<Option<TallyStore>>,
  /// Monotonic logical clock threaded through mutable functions and RAM ops.
  clock: u64,
  /// LIFO stack of direct RAM event indices for active mutable frames.
  pending_ram: Vec<usize>,
  /// LIFO stack of direct push-log subcall `(callee, record_idx)` pairs.
  pending_subcalls: Vec<(usize, usize)>,
  /// LIFO stack of `(ram_mark, subcall_mark)` for active push-log frames
  /// (mutable or `no_memoize` pure).
  push_marks: Vec<(usize, usize)>,
  /// Present only during untrusted Pass-1 demand execution
  /// ([`NativeExecutor::execute_demand`]). Always `None` on full proving
  /// executions.
  demand: Option<Box<NativeDemand<'a, B>>>,
}

impl<'a, B: FieldBackend<Word = u64>> Runtime<'a, B> {
  #[inline(always)]
  pub fn field(&self) -> B {
    self.program.field
  }

  /// Current logical clock value for mutable execution.
  #[inline(always)]
  pub fn clock(&self) -> u64 {
    self.clock
  }

  /// Mutable RAM store recorded so far.
  #[inline(always)]
  pub fn ram(&self) -> &RamStore<B::Element> {
    &self.record.ram
  }

  /// Append-only push-log call records recorded so far.
  #[inline(always)]
  pub fn mutable_queries(&self) -> &MutableQueryLog<B::Element> {
    &self.record.mutable_queries
  }

  fn error(
    &self,
    function: usize,
    pc: usize,
    message: impl Into<String>,
  ) -> ExecutionError {
    ExecutionError {
      function: self
        .program
        .callable_name(function)
        .unwrap_or("<unknown>")
        .to_owned(),
      instruction: pc,
      message: message.into(),
      resource: None,
    }
  }

  #[cold]
  #[inline(never)]
  fn raise(&mut self, error: ExecutionError) -> Failed {
    self.failure = Some(error);
    Failed
  }

  /// Fail at `function`/`pc` with `message`, as the interpreter reports it.
  #[cold]
  #[inline(never)]
  pub fn fail(&mut self, function: usize, pc: usize, message: &str) -> Failed {
    let error = self.error(function, pc, message);
    self.raise(error)
  }

  /// The error behind a [`Failed`].
  pub fn take_failure(&mut self) -> ExecutionError {
    self.failure.take().expect("a failed operation recorded its error")
  }

  #[inline(always)]
  pub fn count(&mut self, instructions: u64) -> Result<(), Failed> {
    match self.record.instructions.checked_add(instructions) {
      Some(total) => {
        self.record.instructions = total;
        Ok(())
      },
      None => Err(self.raise(ExecutionError {
        function: "<native>".into(),
        instruction: 0,
        message: "instruction counter overflow".into(),
        resource: None,
      })),
    }
  }

  #[cold]
  #[inline(never)]
  fn begin_hit_err(
    &mut self,
    caller: usize,
    pc: usize,
    err: HitError,
  ) -> Failed {
    match err {
      HitError::Pending => {
        self.fail(caller, pc, "recursive query is already being evaluated")
      },
      HitError::Overflow => self.raise(ExecutionError {
        function: "<query>".into(),
        instruction: 0,
        resource: None,
        message: "query multiplicity overflow".into(),
      }),
    }
  }

  #[cold]
  #[inline(never)]
  #[allow(clippy::needless_pass_by_value)]
  fn storage_err(
    &mut self,
    function: usize,
    pc: usize,
    err: crate::budget::StorageError,
  ) -> Failed {
    match err {
      crate::budget::StorageError::Resource(e) => self.raise(e.into()),
      crate::budget::StorageError::Invalid(e) => self.fail(function, pc, e),
    }
  }

  #[cold]
  #[inline(never)]
  fn intern_bump_err(
    &mut self,
    function: usize,
    pc: usize,
    err: crate::memory::InternBumpError,
  ) -> Failed {
    match err {
      crate::memory::InternBumpError::Storage(e) => {
        self.storage_err(function, pc, e)
      },
      crate::memory::InternBumpError::MultiplicityOverflow => {
        self.raise(ExecutionError {
          function: "<ROM>".into(),
          instruction: 0,
          resource: None,
          message: "ROM multiplicity overflow".into(),
        })
      },
    }
  }

  #[cold]
  #[inline(never)]
  #[allow(clippy::needless_pass_by_value)]
  fn load_err(
    &mut self,
    function: usize,
    pc: usize,
    err: crate::memory::LoadError,
  ) -> Failed {
    match err {
      crate::memory::LoadError::Dangling => {
        self.fail(function, pc, "dangling pointer")
      },
      crate::memory::LoadError::MultiplicityOverflow => {
        self.raise(ExecutionError {
          function: "<ROM>".into(),
          instruction: 0,
          resource: None,
          message: "ROM multiplicity overflow".into(),
        })
      },
    }
  }

  /// Request `function(args)` from `caller` at `pc`, for a function of `N`
  /// inputs and `M` outputs. A completed query is counted and returned; a
  /// pending one is an error; a new one is inserted before its body runs,
  /// exactly as the interpreter orders rows. Fixed widths let the key's
  /// hash, comparison and copy compile to straight-line code.
  #[inline(always)]
  pub fn begin<const N: usize, const M: usize>(
    &mut self,
    caller: usize,
    pc: usize,
    function: usize,
    args: &[B::Element; N],
  ) -> Result<Begin, Failed> {
    if self.demand.is_some() {
      self.begin_mode::<N, M, true>(caller, pc, function, args)
    } else {
      self.begin_mode::<N, M, false>(caller, pc, function, args)
    }
  }

  #[cold]
  #[inline(never)]
  fn update_cached_scc_cold(&mut self, caller: usize, scc: u32, height: u64) {
    if let Some(sccs) = self.sccs
      && sccs[caller] == scc
      && let Some(top) = self.heights.last_mut()
    {
      top.1 = top.1.max(height.saturating_add(1));
    }
  }

  #[cold]
  #[inline(never)]
  fn record_started_refs_cold(
    &mut self,
    caller: usize,
    pc: usize,
    function: usize,
    row: usize,
  ) -> Result<(), Failed> {
    if let Some(plan) = self.refs {
      self.note(caller, pc, row)?;
      let refs = plan.functions[function].as_ref();
      self.frames.push((refs, row, self.pending.mark()));
    }
    Ok(())
  }

  #[cold]
  #[inline(never)]
  fn pop_scc_depth_cold(&mut self, scc: u32) -> Option<u64> {
    if let Some((popped_scc, height)) = self.heights.pop() {
      debug_assert_eq!(popped_scc, scc);
      if let Some(parent) = self.heights.last_mut()
        && parent.0 == scc
      {
        parent.1 = parent.1.max(height.saturating_add(1));
      }
      Some(height)
    } else {
      None
    }
  }

  /// Const-monomorphized [`Self::begin`]: `DEMAND = false` eliminates all
  /// demand-mode branches and bookkeeping from the sound hot loop, and skips
  /// `heights` push/pop for non-SCC (`NO_SCC`) functions.
  #[inline]
  pub fn begin_mode<const N: usize, const M: usize, const DEMAND: bool>(
    &mut self,
    caller: usize,
    pc: usize,
    function: usize,
    args: &[B::Element; N],
  ) -> Result<Begin, Failed> {
    if DEMAND {
      return self.begin_demand::<N, M>(caller, pc, function, args);
    }
    let step = self.record.queries.tables[function]
      .lookup_or_start_fixed::<N, M>(args, None);
    match step {
      FixedStep::Cached(row, height) => {
        if let Some(sccs) = self.sccs {
          let scc = sccs[function];
          if scc != crate::trace::depth::NO_SCC {
            self.update_cached_scc_cold(caller, scc, height);
          }
        }
        if self.refs.is_some() {
          self.note(caller, pc, row)?;
        }
        Ok(Begin::Cached(row))
      },
      FixedStep::Started(row) => {
        if let Some(sccs) = self.sccs {
          let scc = sccs[function];
          if scc != crate::trace::depth::NO_SCC {
            self.heights.push((scc, 0));
          }
        }
        if self.refs.is_some() {
          self.record_started_refs_cold(caller, pc, function, row)?;
        }
        Ok(Begin::Started(row))
      },
      FixedStep::HitErr(err) => Err(self.begin_hit_err(caller, pc, err)),
      FixedStep::StorageErr(err) => Err(self.storage_err(caller, pc, err)),
    }
  }

  /// Like [`Self::begin`], but on a cache hit reads the cached output directly
  /// into `output` while `tables[function]` is already borrowed and returns
  /// `Ok(None)`; on a cache miss returns `Ok(Some(row))`.
  #[inline(always)]
  pub fn begin_or_read<const N: usize, const M: usize>(
    &mut self,
    caller: usize,
    pc: usize,
    function: usize,
    args: &[B::Element; N],
    output: &mut [B::Element; M],
  ) -> Result<Option<usize>, Failed> {
    if self.demand.is_some() {
      self.begin_or_read_mode::<N, M, true>(caller, pc, function, args, output)
    } else {
      self.begin_or_read_mode::<N, M, false>(caller, pc, function, args, output)
    }
  }

  /// Const-monomorphized [`Self::begin_or_read`]: `DEMAND = false` compiles
  /// strictly to the sound lookup/start path with zero demand checks and skips
  /// `heights` push/pop for non-SCC (`NO_SCC`) functions.
  #[inline]
  pub fn begin_or_read_mode<
    const N: usize,
    const M: usize,
    const DEMAND: bool,
  >(
    &mut self,
    caller: usize,
    pc: usize,
    function: usize,
    args: &[B::Element; N],
    output: &mut [B::Element; M],
  ) -> Result<Option<usize>, Failed> {
    if DEMAND {
      return self
        .begin_or_read_demand::<N, M>(caller, pc, function, args, output);
    }
    let step = self.record.queries.tables[function]
      .lookup_or_start_fixed::<N, M>(args, Some(output));
    match step {
      FixedStep::Cached(row, height) => {
        if let Some(sccs) = self.sccs {
          let scc = sccs[function];
          if scc != crate::trace::depth::NO_SCC {
            self.update_cached_scc_cold(caller, scc, height);
          }
        }
        if self.refs.is_some() {
          self.note(caller, pc, row)?;
        }
        Ok(None)
      },
      FixedStep::Started(row) => {
        if let Some(sccs) = self.sccs {
          let scc = sccs[function];
          if scc != crate::trace::depth::NO_SCC {
            self.heights.push((scc, 0));
          }
        }
        if self.refs.is_some() {
          self.record_started_refs_cold(caller, pc, function, row)?;
        }
        Ok(Some(row))
      },
      FixedStep::HitErr(err) => Err(self.begin_hit_err(caller, pc, err)),
      FixedStep::StorageErr(err) => Err(self.storage_err(caller, pc, err)),
    }
  }

  /// Sound-mode [`Self::finish_mode`] specialized for functions whose result
  /// type consists solely of `Type::Field` (skipping `output_needs_check` at
  /// compile time while preserving exact `sccs` depth tracking under arbitrary
  /// trace chip groupings).
  #[inline]
  pub fn finish_unchecked<const M: usize>(
    &mut self,
    function: usize,
    row: usize,
    pc: usize,
    output: &[B::Element; M],
  ) -> Result<(), Failed> {
    let depth = if let Some(sccs) = self.sccs {
      let scc = sccs[function];
      if scc != crate::trace::depth::NO_SCC {
        self.pop_scc_depth_cold(scc)
      } else {
        None
      }
    } else {
      None
    };
    let err = {
      let table = &mut self.record.queries.tables[function];
      match table.finish_with_depth_fixed::<M>(row, output, depth) {
        Ok(()) => {
          if self.refs.is_some()
            && let Some((_, finished, mark)) = self.frames.pop()
          {
            debug_assert_eq!(finished, row);
            if let Some(refs) = &mut table.refs {
              let budget = &table.budget;
              self
                .pending
                .take(mark, |pending| refs.finish(row, pending, budget))
                .err()
                .map(crate::budget::StorageError::Resource)
            } else {
              None
            }
          } else {
            None
          }
        },
        Err(e) => Some(e),
      }
    };
    match err {
      None => Ok(()),
      Some(e) => Err(self.storage_err(function, pc, e)),
    }
  }

  /// Whether `function`'s query table has promoted to the flat `512 KiB`
  /// `(u8, u8)` L2 direct-LUT (used by generated wrappers to skip speculative
  /// body prefetches on 99.99%-hit small-domain tables like `xorByte`).
  #[inline(always)]
  pub fn has_direct_u8_pair(&self, function: usize) -> bool {
    self.record.queries.tables[function].has_direct_u8_pair()
  }

  /// Sound-mode fast path for an immediately repeated identical call to a
  /// statically non-recursive `N <= 2` function whose outputs are already live
  /// in the caller's registers/buffer: bumps multiplicity on `mru_row[0]` and
  /// propagates depth / caller refs without re-hashing or re-reading outputs.
  #[inline(always)]
  pub fn repeat_mru0_hit(
    &mut self,
    caller: usize,
    pc: usize,
    function: usize,
  ) -> Result<(), Failed> {
    let (row, height) = match self.record.queries.tables[function]
      .bump_mru0_and_depth()
    {
      Ok(hit) => hit,
      Err(err) => return Err(self.begin_hit_err(caller, pc, err)),
    };
    if let Some(sccs) = self.sccs {
      let scc = sccs[function];
      if scc != crate::trace::depth::NO_SCC
        && sccs[caller] == scc
        && let Some(top) = self.heights.last_mut()
      {
        top.1 = top.1.max(height.saturating_add(1));
      }
    }
    if self.refs.is_some() {
      self.note(caller, pc, row)?;
    }
    Ok(())
  }

  /// Propagates a pure leaf's height (`0`) to `caller` when a trace artifact
  /// places both into the same depth rank. For ungrouped leaves (`NO_SCC`),
  /// this is a single predicted-not-taken branch.
  #[inline(always)]
  fn note_pure_leaf_depth(&mut self, caller: usize, function: usize) {
    if let Some(sccs) = self.sccs {
      let scc = sccs[function];
      if scc != crate::trace::depth::NO_SCC
        && sccs[caller] == scc
        && let Some(top) = self.heights.last_mut()
      {
        top.1 = top.1.max(1);
      }
    }
  }

  /// Fused sound-mode execution for pure `BytesLe` `check_u24` (`1 -> 0`):
  /// canonicalizes `args[0]` once, probes/hits in L1 MRU / direct-pages /
  /// `RowIndex`, bumps the `256×256` `range_map` tally twice without redundant
  /// bounds checks, and commits the completed row in one write.
  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)]
  pub fn call_bytes_le_check_u24<
    F: FnOnce(&mut Self, &[B::Element; 1]) -> Result<(), Failed>,
  >(
    &mut self,
    caller: usize,
    pc: usize,
    function: usize,
    range_map: usize,
    total_ic: u64,
    args: &[B::Element; 1],
    fallback: F,
  ) -> Result<(), Failed> {
    let field = self.program.field;
    let x = field.to_u64(args[0]);
    let canon = [x];
    let mut empty = [field.zero(); 0];
    let probe = match self.record.queries.tables[function]
      .lookup_or_prepare_leaf_fixed::<1, 0, false>(&canon, &mut empty)
    {
      Ok(LeafProbe::Hit(row)) => {
        self.note_pure_leaf_depth(caller, function);
        if self.refs.is_some() {
          self.note(caller, pc, row)?;
        }
        return Ok(());
      },
      Ok(miss) => miss,
      Err(err) => return Err(self.begin_hit_err(caller, pc, err)),
    };
    if (self.direct_hints & DirectHint::BytesLe.bit()) != 0 && x < (1u64 << 24)
    {
      // SAFETY: `self.tally` outlives this call and indices are `< 65536`.
      let t = unsafe { self.tally::<65536>(range_map) };
      unsafe {
        t.bump_unchecked((((x & 0xff) << 8) | ((x >> 8) & 0xff)) as usize);
        t.bump_unchecked((((x >> 16) & 0xff) << 8) as usize);
      }
      self.count(total_ic)?;
    } else {
      fallback(self, args)?;
    }
    let row = match self.record.queries.tables[function]
      .insert_completed_leaf_with_canon::<1, 0>(&canon, args, &[], &empty, probe)
    {
      Ok(row) => row,
      Err(err) => return Err(self.storage_err(caller, pc, err)),
    };
    self.note_pure_leaf_depth(caller, function);
    if self.refs.is_some() {
      self.note(caller, pc, row)?;
    }
    Ok(())
  }

  /// Fused sound-mode execution for pure `BytesLe` `check_u56` (`1 -> 0`).
  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)]
  pub fn call_bytes_le_check_u56<
    F: FnOnce(&mut Self, &[B::Element; 1]) -> Result<(), Failed>,
  >(
    &mut self,
    caller: usize,
    pc: usize,
    function: usize,
    range_map: usize,
    total_ic: u64,
    args: &[B::Element; 1],
    fallback: F,
  ) -> Result<(), Failed> {
    let field = self.program.field;
    let x = field.to_u64(args[0]);
    let canon = [x];
    let mut empty = [field.zero(); 0];
    let probe = match self.record.queries.tables[function]
      .lookup_or_prepare_leaf_fixed::<1, 0, false>(&canon, &mut empty)
    {
      Ok(LeafProbe::Hit(row)) => {
        self.note_pure_leaf_depth(caller, function);
        if self.refs.is_some() {
          self.note(caller, pc, row)?;
        }
        return Ok(());
      },
      Ok(miss) => miss,
      Err(err) => return Err(self.begin_hit_err(caller, pc, err)),
    };
    if (self.direct_hints & DirectHint::BytesLe.bit()) != 0 && x < (1u64 << 56)
    {
      // SAFETY: `self.tally` outlives this call and indices are `< 65536`.
      let t = unsafe { self.tally::<65536>(range_map) };
      unsafe {
        t.bump_unchecked((((x & 0xff) << 8) | ((x >> 8) & 0xff)) as usize);
        t.bump_unchecked(
          ((((x >> 16) & 0xff) << 8) | ((x >> 24) & 0xff)) as usize,
        );
        t.bump_unchecked(
          ((((x >> 32) & 0xff) << 8) | ((x >> 40) & 0xff)) as usize,
        );
        t.bump_unchecked((((x >> 48) & 0xff) << 8) as usize);
      }
      self.count(total_ic)?;
    } else {
      fallback(self, args)?;
    }
    let row = match self.record.queries.tables[function]
      .insert_completed_leaf_with_canon::<1, 0>(&canon, args, &[], &empty, probe)
    {
      Ok(row) => row,
      Err(err) => return Err(self.storage_err(caller, pc, err)),
    };
    self.note_pure_leaf_depth(caller, function);
    if self.refs.is_some() {
      self.note(caller, pc, row)?;
    }
    Ok(())
  }

  /// Fused sound-mode execution for pure `BytesLe` `divmod_256_56` (`1 -> 2`):
  /// avoids double `to_u64` on both inputs and outputs.
  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)]
  pub fn call_bytes_le_divmod_256_56<
    F: FnOnce(
      &mut Self,
      &[B::Element; 1],
      &mut [B::Element; 2],
    ) -> Result<(), Failed>,
  >(
    &mut self,
    caller: usize,
    pc: usize,
    function: usize,
    range_map: usize,
    total_ic: u64,
    args: &[B::Element; 1],
    output: &mut [B::Element; 2],
    fallback: F,
  ) -> Result<(), Failed> {
    let field = self.program.field;
    let x = field.to_u64(args[0]);
    let canon = [x];
    let fast_ok =
      (self.direct_hints & DirectHint::BytesLe.bit()) != 0 && x < (1u64 << 56);
    let probe = if fast_ok {
      self.record.queries.tables[function]
        .lookup_or_prepare_leaf_fixed::<1, 2, false>(&canon, output)
    } else {
      self.record.queries.tables[function]
        .lookup_or_prepare_leaf_fixed::<1, 2, true>(&canon, output)
    };
    let probe = match probe {
      Ok(LeafProbe::Hit(row)) => {
        if fast_ok {
          *output = [
            field.from_canonical_u64(x >> 8),
            field.from_canonical_u64(x & 0xff),
          ];
        }
        self.note_pure_leaf_depth(caller, function);
        if self.refs.is_some() {
          self.note(caller, pc, row)?;
        }
        return Ok(());
      },
      Ok(miss) => miss,
      Err(err) => return Err(self.begin_hit_err(caller, pc, err)),
    };
    let out_canon = if fast_ok {
      // SAFETY: `self.tally` outlives this call and indices are `< 65536`.
      let t = unsafe { self.tally::<65536>(range_map) };
      let b0 = x & 0xff;
      unsafe {
        t.bump_unchecked(((b0 << 8) | ((x >> 8) & 0xff)) as usize);
        t.bump_unchecked(
          ((((x >> 16) & 0xff) << 8) | ((x >> 24) & 0xff)) as usize,
        );
        t.bump_unchecked(
          ((((x >> 32) & 0xff) << 8) | ((x >> 40) & 0xff)) as usize,
        );
        t.bump_unchecked((((x >> 48) & 0xff) << 8) as usize);
      }
      let q = x >> 8;
      *output = [field.from_canonical_u64(q), field.from_canonical_u64(b0)];
      self.count(total_ic)?;
      [q, b0]
    } else {
      fallback(self, args, output)?;
      [field.to_u64(output[0]), field.to_u64(output[1])]
    };
    let row = match self.record.queries.tables[function]
      .insert_completed_leaf_with_canon::<1, 2>(
        &canon, args, &out_canon, output, probe,
      ) {
      Ok(row) => row,
      Err(err) => return Err(self.storage_err(caller, pc, err)),
    };
    self.note_pure_leaf_depth(caller, function);
    if self.refs.is_some() {
      self.note(caller, pc, row)?;
    }
    Ok(())
  }

  /// Fused sound-mode execution for pure `BytesLe` `sub_borrow_56` (`2 -> 2`):
  /// avoids double `to_u64` on both inputs and outputs.
  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)]
  pub fn call_bytes_le_sub_borrow_56<
    F: FnOnce(
      &mut Self,
      &[B::Element; 2],
      &mut [B::Element; 2],
    ) -> Result<(), Failed>,
  >(
    &mut self,
    caller: usize,
    pc: usize,
    function: usize,
    range_map: usize,
    total_ic: u64,
    args: &[B::Element; 2],
    output: &mut [B::Element; 2],
    fallback: F,
  ) -> Result<(), Failed> {
    const U56: u64 = 1u64 << 56;
    let field = self.program.field;
    let a = field.to_u64(args[0]);
    let b = field.to_u64(args[1]);
    let canon = [a, b];
    let fast_ok =
      (self.direct_hints & DirectHint::BytesLe.bit()) != 0 && (a | b) < U56;
    let probe = if fast_ok {
      self.record.queries.tables[function]
        .lookup_or_prepare_leaf_fixed::<2, 2, false>(&canon, output)
    } else {
      self.record.queries.tables[function]
        .lookup_or_prepare_leaf_fixed::<2, 2, true>(&canon, output)
    };
    let probe = match probe {
      Ok(LeafProbe::Hit(row)) => {
        if fast_ok {
          let ge = a >= b;
          *output = [
            field.from_canonical_u64(if ge { a - b } else { 0 }),
            field.from_canonical_u64(u64::from(ge)),
          ];
        }
        self.note_pure_leaf_depth(caller, function);
        if self.refs.is_some() {
          self.note(caller, pc, row)?;
        }
        return Ok(());
      },
      Ok(miss) => miss,
      Err(err) => return Err(self.begin_hit_err(caller, pc, err)),
    };
    let out_canon = if fast_ok {
      let ge = a >= b;
      let rem = if ge { a - b } else { U56 + a - b };
      // SAFETY: `self.tally` outlives this call and indices are `< 65536`.
      let t = unsafe { self.tally::<65536>(range_map) };
      unsafe {
        t.bump_unchecked((((rem & 0xff) << 8) | ((rem >> 8) & 0xff)) as usize);
        t.bump_unchecked(
          ((((rem >> 16) & 0xff) << 8) | ((rem >> 24) & 0xff)) as usize,
        );
        t.bump_unchecked(
          ((((rem >> 32) & 0xff) << 8) | ((rem >> 40) & 0xff)) as usize,
        );
        t.bump_unchecked((((rem >> 48) & 0xff) << 8) as usize);
      }
      let out0 = if ge { rem } else { 0 };
      let out1 = u64::from(ge);
      *output = [field.from_canonical_u64(out0), field.from_canonical_u64(out1)];
      self.count(total_ic)?;
      [out0, out1]
    } else {
      fallback(self, args, output)?;
      [field.to_u64(output[0]), field.to_u64(output[1])]
    };
    let row = match self.record.queries.tables[function]
      .insert_completed_leaf_with_canon::<2, 2>(
        &canon, args, &out_canon, output, probe,
      ) {
      Ok(row) => row,
      Err(err) => return Err(self.storage_err(caller, pc, err)),
    };
    self.note_pure_leaf_depth(caller, function);
    if self.refs.is_some() {
      self.note(caller, pc, row)?;
    }
    Ok(())
  }

  /// Fused sound-mode execution for pure non-recursive leaf functions (zero
  /// child `Call`s, zero `Load`/`Store`, `output_needs_check == false`).
  ///
  /// On a cache hit, bumps multiplicity, reads `output` (using L1 MRU / flat L2
  /// LUT when available), propagates leaf depth if grouped, notes caller refs
  /// if active, and returns immediately. On a cache miss, computes `output` via
  /// `body` and commits the already-completed row (`count = 1`, `depth = 0`) in
  /// one combined write at the already-probed slot, skipping `finish_mode` and
  /// `frames` completely.
  #[inline(always)]
  pub fn call_pure_leaf<
    const N: usize,
    const M: usize,
    F: FnOnce(
      &mut Self,
      &[B::Element; N],
      &mut [B::Element; M],
    ) -> Result<(), Failed>,
  >(
    &mut self,
    caller: usize,
    pc: usize,
    function: usize,
    args: &[B::Element; N],
    output: &mut [B::Element; M],
    body: F,
  ) -> Result<(), Failed> {
    let field = self.program.field;
    let canon: [u64; N] = std::array::from_fn(|i| field.to_u64(args[i]));
    let probe = match self.record.queries.tables[function]
      .lookup_or_prepare_leaf_fixed::<N, M, true>(&canon, output)
    {
      Ok(LeafProbe::Hit(row)) => {
        self.note_pure_leaf_depth(caller, function);
        if self.refs.is_some() {
          self.note(caller, pc, row)?;
        }
        return Ok(());
      },
      Ok(miss) => miss,
      Err(err) => return Err(self.begin_hit_err(caller, pc, err)),
    };
    body(self, args, output)?;
    let row = match self.record.queries.tables[function]
      .insert_completed_leaf_u64::<N, M>(&canon, args, output, probe)
    {
      Ok(row) => row,
      Err(err) => return Err(self.storage_err(caller, pc, err)),
    };
    self.note_pure_leaf_depth(caller, function);
    if self.refs.is_some() {
      self.note(caller, pc, row)?;
    }
    Ok(())
  }

  /// [`Self::begin`] for widths known only at run time.
  #[inline(always)]
  fn begin_slice(
    &mut self,
    caller: usize,
    pc: usize,
    function: usize,
    args: &[B::Element],
    outputs: usize,
  ) -> Result<Begin, Failed> {
    let table = &mut self.record.queries.tables[function];
    debug_assert_eq!(table.widths(), (args.len(), outputs));
    let (hash, found) = table.lookup(args);
    if let Some(row) = found {
      if table.count(row) == 0 {
        return Err(self.fail(
          caller,
          pc,
          "recursive query is already being evaluated",
        ));
      }
      if table.bump(row).is_none() {
        return Err(self.raise(ExecutionError {
          function: "<query>".into(),
          instruction: 0,
          resource: None,
          message: "query multiplicity overflow".into(),
        }));
      }
      if let Some(sccs) = self.sccs {
        let height = table.depth(row);
        self.raise_cached(sccs, caller, function, height);
      }
      self.note(caller, pc, row)?;
      return Ok(Begin::Cached(row));
    }
    match table.start(args, outputs, hash) {
      Ok(row) => {
        if let Some(sccs) = self.sccs {
          let scc = sccs[function];
          if scc != crate::trace::depth::NO_SCC {
            self.heights.push((scc, 0));
          }
        }
        if let Some(plan) = self.refs {
          self.note(caller, pc, row)?;
          let refs = plan.functions[function].as_ref();
          self.frames.push((refs, row, self.pending.mark()));
        }
        Ok(Begin::Started(row))
      },
      Err(crate::budget::StorageError::Resource(e)) => {
        Err(self.raise(e.into()))
      },
      Err(crate::budget::StorageError::Invalid(e)) => {
        Err(self.fail(caller, pc, e))
      },
    }
  }

  /// Records that the pending query of `function`, the innermost one, read
  /// row or address `value` at `pc`, when its function records references.
  #[inline(always)]
  fn note(
    &mut self,
    function: usize,
    pc: usize,
    value: usize,
  ) -> Result<(), Failed> {
    if let Some(&(Some(refs), row, _)) = self.frames.last() {
      let site = refs.site(pc);
      match refs.encode(site, value) {
        Some(reference) => self.pending.push(reference),
        None => self.wide(function, row, site, value)?,
      }
    }
    Ok(())
  }

  #[cold]
  #[inline(never)]
  fn wide(
    &mut self,
    function: usize,
    row: usize,
    site: u16,
    value: usize,
  ) -> Result<(), Failed> {
    let table = &mut self.record.queries.tables[function];
    if let Some(refs) = &mut table.refs
      && let Err(e) = refs.wide(row, site, value, &table.budget)
    {
      return Err(self.raise(e.into()));
    }
    Ok(())
  }

  /// A cache hit within the caller's SCC bounds the caller's height, as a
  /// finished call does. The caller is the innermost pending query.
  #[inline(always)]
  fn raise_cached(
    &mut self,
    sccs: &[u32],
    caller: usize,
    callee: usize,
    height: u64,
  ) {
    let scc = sccs[callee];
    if scc != crate::trace::depth::NO_SCC
      && sccs[caller] == scc
      && let Some(top) = self.heights.last_mut()
    {
      top.1 = top.1.max(height.saturating_add(1));
    }
  }

  /// Write the output of a completed query into `output`.
  #[inline(always)]
  pub fn read_output(
    &self,
    function: usize,
    row: usize,
    output: &mut [B::Element],
  ) {
    if self.demand.is_some() {
      self.read_output_mode::<true>(function, row, output);
    } else {
      self.read_output_mode::<false>(function, row, output);
    }
  }

  /// Const-monomorphized [`Self::read_output`].
  #[inline(always)]
  pub fn read_output_mode<const DEMAND: bool>(
    &self,
    function: usize,
    row: usize,
    output: &mut [B::Element],
  ) {
    if DEMAND
      && row == INTERCEPT_ROW
      && let Some(demand) = self.demand.as_deref()
    {
      output.copy_from_slice(&demand.scratch.intercept_out[..output.len()]);
      return;
    }
    self.record.queries.tables[function].read_output(row, output);
  }

  #[cold]
  #[inline(never)]
  fn begin_demand<const N: usize, const M: usize>(
    &mut self,
    caller: usize,
    pc: usize,
    function: usize,
    args: &[B::Element; N],
  ) -> Result<Begin, Failed> {
    enum Step {
      Cached(usize),
      Started(usize),
      Pending,
      Overflow,
      DepthExceeded,
      StorageErr(crate::budget::StorageError),
      InterceptErr(ExecutionError),
    }
    let step = {
      let demand = self.demand.as_deref_mut().expect("demand mode");
      match demand.policies[function] {
        CallPolicy::Intercept(ic) => match try_intercept(
          ic,
          args,
          &mut self.record.memory,
          self.program.field,
          self.sites,
          demand.arenas,
          &mut demand.scratch,
          self.program,
          caller,
          pc,
        ) {
          Ok(InterceptOutcome::Handled(out_len)) => {
            debug_assert_eq!(out_len, M);
            demand.stats.intercept_hits += 1;
            Step::Cached(INTERCEPT_ROW)
          },
          Ok(InterceptOutcome::Fallback) => {
            demand.stats.intercept_fallbacks += 1;
            if demand.depth >= MAX_DEMAND_FRAME_DEPTH {
              Step::DepthExceeded
            } else {
              demand.depth += 1;
              if demand.profile {
                demand.stats.fn_calls[function] += 1;
              }
              Step::Started(NO_MEMO_ROW)
            }
          },
          Err(err) => Step::InterceptErr(err),
        },
        CallPolicy::NoMemo => {
          if demand.depth >= MAX_DEMAND_FRAME_DEPTH {
            Step::DepthExceeded
          } else {
            demand.depth += 1;
            if demand.profile {
              demand.stats.fn_calls[function] += 1;
            }
            Step::Started(NO_MEMO_ROW)
          }
        },
        CallPolicy::MemoRetained => {
          if demand.depth >= MAX_DEMAND_FRAME_DEPTH {
            Step::DepthExceeded
          } else {
            let table = &mut self.record.queries.tables[function];
            match table.lookup_or_start_demand_fixed::<N, M>(
              args,
              None,
              true,
              true,
              |_| false,
            ) {
              DemandFixedStep::Cached(row) => Step::Cached(row),
              DemandFixedStep::Started { row, .. } => {
                demand.depth += 1;
                if demand.profile {
                  demand.stats.fn_calls[function] += 1;
                }
                Step::Started(row)
              },
              DemandFixedStep::HitErr(HitError::Pending) => Step::Pending,
              DemandFixedStep::HitErr(HitError::Overflow) => Step::Overflow,
              DemandFixedStep::StorageErr(e) => Step::StorageErr(e),
            }
          }
        },
        CallPolicy::MemoKeep => {
          if demand.depth >= MAX_DEMAND_FRAME_DEPTH {
            Step::DepthExceeded
          } else {
            let table = &mut self.record.queries.tables[function];
            let check_pending = demand.active[function] != 0;
            let hits = demand.hits[function];
            match table.lookup_or_start_demand_fixed::<N, M>(
              args,
              None,
              false,
              check_pending,
              |len| should_evict_keep_active(len, hits),
            ) {
              DemandFixedStep::Cached(row) => {
                demand.hits[function] = demand.hits[function].saturating_add(1);
                Step::Cached(row)
              },
              DemandFixedStep::Started { row, evicted } => {
                if evicted {
                  demand.hits[function] = 0;
                  demand.active[function] = 0;
                  demand.epochs[function] =
                    next_adaptive_epoch(demand.epochs[function]);
                  demand.stats.evicted_tables += 1;
                }
                demand.active[function] =
                  demand.active[function].saturating_add(1);
                demand.depth += 1;
                if demand.profile {
                  demand.stats.fn_calls[function] += 1;
                }
                Step::Started(encode_adaptive_row(demand.epochs[function], row))
              },
              DemandFixedStep::HitErr(HitError::Pending) => Step::Pending,
              DemandFixedStep::HitErr(HitError::Overflow) => Step::Overflow,
              DemandFixedStep::StorageErr(e) => Step::StorageErr(e),
            }
          }
        },
        CallPolicy::MemoAdaptive => {
          if demand.depth >= MAX_DEMAND_FRAME_DEPTH {
            Step::DepthExceeded
          } else {
            let table = &mut self.record.queries.tables[function];
            let check_pending = demand.active[function] != 0;
            let hits = demand.hits[function];
            match table.lookup_or_start_demand_fixed::<N, M>(
              args,
              None,
              false,
              check_pending,
              |len| should_evict_active(len, hits),
            ) {
              DemandFixedStep::Cached(row) => {
                demand.hits[function] = demand.hits[function].saturating_add(1);
                Step::Cached(row)
              },
              DemandFixedStep::Started { row, evicted } => {
                if evicted {
                  demand.hits[function] = 0;
                  demand.active[function] = 0;
                  demand.epochs[function] =
                    next_adaptive_epoch(demand.epochs[function]);
                  demand.stats.evicted_tables += 1;
                }
                demand.active[function] =
                  demand.active[function].saturating_add(1);
                demand.depth += 1;
                if demand.profile {
                  demand.stats.fn_calls[function] += 1;
                }
                Step::Started(encode_adaptive_row(demand.epochs[function], row))
              },
              DemandFixedStep::HitErr(HitError::Pending) => Step::Pending,
              DemandFixedStep::HitErr(HitError::Overflow) => Step::Overflow,
              DemandFixedStep::StorageErr(e) => Step::StorageErr(e),
            }
          }
        },
      }
    };
    match step {
      Step::Cached(row) => Ok(Begin::Cached(row)),
      Step::Started(row) => Ok(Begin::Started(row)),
      Step::Pending => {
        Err(self.fail(caller, pc, "recursive query is already being evaluated"))
      },
      Step::Overflow => Err(self.raise(ExecutionError {
        function: "<query>".into(),
        instruction: 0,
        resource: None,
        message: "query multiplicity overflow".into(),
      })),
      Step::DepthExceeded => {
        Err(self.fail(caller, pc, "demand frame depth limit exceeded"))
      },
      Step::StorageErr(crate::budget::StorageError::Resource(e)) => {
        Err(self.raise(e.into()))
      },
      Step::StorageErr(crate::budget::StorageError::Invalid(e)) => {
        Err(self.fail(caller, pc, e))
      },
      Step::InterceptErr(err) => Err(self.raise(err)),
    }
  }

  #[cold]
  #[inline(never)]
  fn begin_or_read_demand<const N: usize, const M: usize>(
    &mut self,
    caller: usize,
    pc: usize,
    function: usize,
    args: &[B::Element; N],
    output: &mut [B::Element; M],
  ) -> Result<Option<usize>, Failed> {
    enum Step {
      Cached,
      Started(usize),
      Pending,
      Overflow,
      DepthExceeded,
      StorageErr(crate::budget::StorageError),
      InterceptErr(ExecutionError),
    }
    let step = {
      let demand = self.demand.as_deref_mut().expect("demand mode");
      match demand.policies[function] {
        CallPolicy::Intercept(ic) => match try_intercept(
          ic,
          args,
          &mut self.record.memory,
          self.program.field,
          self.sites,
          demand.arenas,
          &mut demand.scratch,
          self.program,
          caller,
          pc,
        ) {
          Ok(InterceptOutcome::Handled(out_len)) => {
            debug_assert_eq!(out_len, M);
            demand.stats.intercept_hits += 1;
            output.copy_from_slice(&demand.scratch.intercept_out[..M]);
            Step::Cached
          },
          Ok(InterceptOutcome::Fallback) => {
            demand.stats.intercept_fallbacks += 1;
            if demand.depth >= MAX_DEMAND_FRAME_DEPTH {
              Step::DepthExceeded
            } else {
              demand.depth += 1;
              if demand.profile {
                demand.stats.fn_calls[function] += 1;
              }
              Step::Started(NO_MEMO_ROW)
            }
          },
          Err(err) => Step::InterceptErr(err),
        },
        CallPolicy::NoMemo => {
          if demand.depth >= MAX_DEMAND_FRAME_DEPTH {
            Step::DepthExceeded
          } else {
            demand.depth += 1;
            if demand.profile {
              demand.stats.fn_calls[function] += 1;
            }
            Step::Started(NO_MEMO_ROW)
          }
        },
        CallPolicy::MemoRetained => {
          if demand.depth >= MAX_DEMAND_FRAME_DEPTH {
            Step::DepthExceeded
          } else {
            let table = &mut self.record.queries.tables[function];
            match table.lookup_or_start_demand_fixed::<N, M>(
              args,
              Some(output),
              true,
              true,
              |_| false,
            ) {
              DemandFixedStep::Cached(_) => Step::Cached,
              DemandFixedStep::Started { row, .. } => {
                demand.depth += 1;
                if demand.profile {
                  demand.stats.fn_calls[function] += 1;
                }
                Step::Started(row)
              },
              DemandFixedStep::HitErr(HitError::Pending) => Step::Pending,
              DemandFixedStep::HitErr(HitError::Overflow) => Step::Overflow,
              DemandFixedStep::StorageErr(e) => Step::StorageErr(e),
            }
          }
        },
        CallPolicy::MemoKeep => {
          if demand.depth >= MAX_DEMAND_FRAME_DEPTH {
            Step::DepthExceeded
          } else {
            let table = &mut self.record.queries.tables[function];
            let check_pending = demand.active[function] != 0;
            let hits = demand.hits[function];
            match table.lookup_or_start_demand_fixed::<N, M>(
              args,
              Some(output),
              false,
              check_pending,
              |len| should_evict_keep_active(len, hits),
            ) {
              DemandFixedStep::Cached(_) => {
                demand.hits[function] = demand.hits[function].saturating_add(1);
                Step::Cached
              },
              DemandFixedStep::Started { row, evicted } => {
                if evicted {
                  demand.hits[function] = 0;
                  demand.active[function] = 0;
                  demand.epochs[function] =
                    next_adaptive_epoch(demand.epochs[function]);
                  demand.stats.evicted_tables += 1;
                }
                demand.active[function] =
                  demand.active[function].saturating_add(1);
                demand.depth += 1;
                if demand.profile {
                  demand.stats.fn_calls[function] += 1;
                }
                Step::Started(encode_adaptive_row(demand.epochs[function], row))
              },
              DemandFixedStep::HitErr(HitError::Pending) => Step::Pending,
              DemandFixedStep::HitErr(HitError::Overflow) => Step::Overflow,
              DemandFixedStep::StorageErr(e) => Step::StorageErr(e),
            }
          }
        },
        CallPolicy::MemoAdaptive => {
          if demand.depth >= MAX_DEMAND_FRAME_DEPTH {
            Step::DepthExceeded
          } else {
            let table = &mut self.record.queries.tables[function];
            let check_pending = demand.active[function] != 0;
            let hits = demand.hits[function];
            match table.lookup_or_start_demand_fixed::<N, M>(
              args,
              Some(output),
              false,
              check_pending,
              |len| should_evict_active(len, hits),
            ) {
              DemandFixedStep::Cached(_) => {
                demand.hits[function] = demand.hits[function].saturating_add(1);
                Step::Cached
              },
              DemandFixedStep::Started { row, evicted } => {
                if evicted {
                  demand.hits[function] = 0;
                  demand.active[function] = 0;
                  demand.epochs[function] =
                    next_adaptive_epoch(demand.epochs[function]);
                  demand.stats.evicted_tables += 1;
                }
                demand.active[function] =
                  demand.active[function].saturating_add(1);
                demand.depth += 1;
                if demand.profile {
                  demand.stats.fn_calls[function] += 1;
                }
                Step::Started(encode_adaptive_row(demand.epochs[function], row))
              },
              DemandFixedStep::HitErr(HitError::Pending) => Step::Pending,
              DemandFixedStep::HitErr(HitError::Overflow) => Step::Overflow,
              DemandFixedStep::StorageErr(e) => Step::StorageErr(e),
            }
          }
        },
      }
    };
    match step {
      Step::Cached => Ok(None),
      Step::Started(row) => Ok(Some(row)),
      Step::Pending => {
        Err(self.fail(caller, pc, "recursive query is already being evaluated"))
      },
      Step::Overflow => Err(self.raise(ExecutionError {
        function: "<query>".into(),
        instruction: 0,
        resource: None,
        message: "query multiplicity overflow".into(),
      })),
      Step::DepthExceeded => {
        Err(self.fail(caller, pc, "demand frame depth limit exceeded"))
      },
      Step::StorageErr(crate::budget::StorageError::Resource(e)) => {
        Err(self.raise(e.into()))
      },
      Step::StorageErr(crate::budget::StorageError::Invalid(e)) => {
        Err(self.fail(caller, pc, e))
      },
      Step::InterceptErr(err) => Err(self.raise(err)),
    }
  }

  #[cold]
  #[inline(never)]
  fn begin_demand_root(
    &mut self,
    root: usize,
    args: &[B::Element],
    outputs: usize,
    output: &mut Vec<B::Element>,
  ) -> Result<Option<usize>, Failed> {
    enum Step {
      Handled,
      Started(usize),
      StorageErr(crate::budget::StorageError),
      InterceptErr(ExecutionError),
    }
    let step = {
      let demand = self.demand.as_deref_mut().expect("demand mode");
      match demand.policies[root] {
        CallPolicy::Intercept(ic) => match try_intercept(
          ic,
          args,
          &mut self.record.memory,
          self.program.field,
          self.sites,
          demand.arenas,
          &mut demand.scratch,
          self.program,
          root,
          0,
        ) {
          Ok(InterceptOutcome::Handled(len)) => {
            demand.stats.intercept_hits += 1;
            output.clear();
            output.extend_from_slice(&demand.scratch.intercept_out[..len]);
            Step::Handled
          },
          Ok(InterceptOutcome::Fallback) => {
            demand.stats.intercept_fallbacks += 1;
            demand.depth += 1;
            if demand.profile {
              demand.stats.fn_calls[root] += 1;
            }
            Step::Started(NO_MEMO_ROW)
          },
          Err(err) => Step::InterceptErr(err),
        },
        CallPolicy::NoMemo => {
          demand.depth += 1;
          if demand.profile {
            demand.stats.fn_calls[root] += 1;
          }
          Step::Started(NO_MEMO_ROW)
        },
        CallPolicy::MemoRetained => {
          let table = &mut self.record.queries.tables[root];
          debug_assert_eq!(table.widths(), (args.len(), outputs));
          let (hash, _) = table.lookup(args);
          match table.start(args, outputs, hash) {
            Ok(row) => {
              demand.depth += 1;
              if demand.profile {
                demand.stats.fn_calls[root] += 1;
              }
              Step::Started(row)
            },
            Err(e) => Step::StorageErr(e),
          }
        },
        CallPolicy::MemoKeep | CallPolicy::MemoAdaptive => {
          let table = &mut self.record.queries.tables[root];
          debug_assert_eq!(table.widths(), (args.len(), outputs));
          let (hash, _) = table.lookup(args);
          match table.start(args, outputs, hash) {
            Ok(row) => {
              demand.active[root] = demand.active[root].saturating_add(1);
              demand.depth += 1;
              if demand.profile {
                demand.stats.fn_calls[root] += 1;
              }
              Step::Started(encode_adaptive_row(demand.epochs[root], row))
            },
            Err(e) => Step::StorageErr(e),
          }
        },
      }
    };
    match step {
      Step::Handled => Ok(None),
      Step::Started(row) => Ok(Some(row)),
      Step::StorageErr(crate::budget::StorageError::Resource(e)) => {
        Err(self.raise(e.into()))
      },
      Step::StorageErr(crate::budget::StorageError::Invalid(e)) => {
        Err(self.fail(root, 0, e))
      },
      Step::InterceptErr(err) => Err(self.raise(err)),
    }
  }

  #[cold]
  #[inline(never)]
  fn finish_demand(
    &mut self,
    function: usize,
    row: usize,
    pc: usize,
    output: &[B::Element],
  ) -> Result<(), Failed> {
    let err = {
      let demand = self.demand.as_deref_mut().expect("demand mode");
      demand.depth = demand.depth.saturating_sub(1);
      if row == NO_MEMO_ROW {
        return Ok(());
      }
      let policy = demand.policies[function];
      let table_row = match policy {
        CallPolicy::MemoAdaptive | CallPolicy::MemoKeep => {
          let (epoch, table_row) = decode_adaptive_row(row);
          if epoch != demand.epochs[function] {
            return Ok(());
          }
          table_row
        },
        _ => row,
      };
      let table = &mut self.record.queries.tables[function];
      match table.finish(table_row, output) {
        Ok(()) => {
          match policy {
            CallPolicy::MemoAdaptive => {
              demand.active[function] -= 1;
              if demand.active[function] == 0
                && should_evict_idle(table.len(), demand.hits[function])
              {
                table.clear_storage();
                demand.hits[function] = 0;
                demand.epochs[function] =
                  next_adaptive_epoch(demand.epochs[function]);
                demand.stats.evicted_tables += 1;
              }
            },
            CallPolicy::MemoKeep => {
              demand.active[function] -= 1;
              if demand.active[function] == 0
                && should_evict_keep_idle(table.len(), demand.hits[function])
              {
                table.clear_storage();
                demand.hits[function] = 0;
                demand.epochs[function] =
                  next_adaptive_epoch(demand.epochs[function]);
                demand.stats.evicted_tables += 1;
              }
            },
            _ => {},
          }
          None
        },
        Err(e) => Some(e),
      }
    };
    match err {
      None => Ok(()),
      Some(crate::budget::StorageError::Resource(e)) => {
        Err(self.raise(e.into()))
      },
      Some(crate::budget::StorageError::Invalid(e)) => {
        Err(self.fail(function, pc, e))
      },
    }
  }

  /// Validate and record the result of `function`'s pending `row`, returned
  /// at `pc`. Generated code has already proven field and pointer shapes;
  /// only layouts with tags or padding are checked here.
  #[inline(always)]
  pub fn finish<const M: usize>(
    &mut self,
    function: usize,
    row: usize,
    pc: usize,
    output: &[B::Element; M],
  ) -> Result<(), Failed> {
    if self.demand.is_some() {
      self.finish_mode::<M, true>(function, row, pc, output)
    } else {
      self.finish_mode::<M, false>(function, row, pc, output)
    }
  }

  /// Const-monomorphized [`Self::finish`]: `DEMAND = false` eliminates all
  /// demand checks and skips `heights` pop for non-SCC (`NO_SCC`) functions.
  #[inline(never)]
  pub fn finish_mode<const M: usize, const DEMAND: bool>(
    &mut self,
    function: usize,
    row: usize,
    pc: usize,
    output: &[B::Element; M],
  ) -> Result<(), Failed> {
    if DEMAND {
      return self.finish_demand(function, row, pc, output);
    }
    if self.program.output_needs_check[function]
      && let Err(e) = self.program.outputs[function]
        .validate_registers(output, self.program.field)
    {
      return Err(self.fail(function, pc, &e));
    }
    let depth = if let Some(sccs) = self.sccs {
      let scc = sccs[function];
      if scc != crate::trace::depth::NO_SCC
        && let Some((popped_scc, height)) = self.heights.pop()
      {
        debug_assert_eq!(popped_scc, scc);
        if let Some(parent) = self.heights.last_mut()
          && parent.0 == scc
        {
          parent.1 = parent.1.max(height.saturating_add(1));
        }
        Some(height)
      } else {
        None
      }
    } else {
      None
    };
    let err = {
      let table = &mut self.record.queries.tables[function];
      match table.finish_with_depth_fixed::<M>(row, output, depth) {
        Ok(()) => {
          if self.refs.is_some()
            && let Some((_, finished, mark)) = self.frames.pop()
          {
            debug_assert_eq!(finished, row);
            if let Some(refs) = &mut table.refs {
              let budget = &table.budget;
              self
                .pending
                .take(mark, |pending| refs.finish(row, pending, budget))
                .err()
                .map(crate::budget::StorageError::Resource)
            } else {
              None
            }
          } else {
            None
          }
        },
        Err(e) => Some(e),
      }
    };
    match err {
      None => Ok(()),
      Some(e) => Err(self.storage_err(function, pc, e)),
    }
  }

  /// Start a `no_memoize` pure function call (`FrameKind::PushPure`): zero
  /// `QueryMap` hashing, zero clock increment; simply reserves the next
  /// append-only record slot in `mutable_queries`.
  #[inline]
  pub fn begin_push_pure<const N: usize>(
    &mut self,
    function: usize,
    args: &[B::Element; N],
  ) -> usize {
    self.begin_push_pure_slice(function, args)
  }

  #[inline]
  fn begin_push_pure_slice(
    &mut self,
    function: usize,
    args: &[B::Element],
  ) -> usize {
    let row = self.record.mutable_queries.table_mut(function).unwrap().start(
      0,
      args,
      self.program.field.zero(),
      0,
    );
    if !self.push_marks.is_empty() {
      self.pending_subcalls.push((function, row));
    }
    self.push_marks.push((self.pending_ram.len(), self.pending_subcalls.len()));
    row
  }

  /// Complete a `no_memoize` pure function call on return at `pc`.
  #[inline]
  pub fn finish_push_pure<const M: usize>(
    &mut self,
    function: usize,
    row: usize,
    pc: usize,
    output: &[B::Element; M],
  ) -> Result<(), Failed> {
    if self.program.output_needs_check[function]
      && let Err(e) = self.program.outputs[function]
        .validate_registers(output, self.program.field)
    {
      return Err(self.fail(function, pc, &e));
    }
    let (_ram_mark, subcall_mark) =
      self.push_marks.pop().expect("balanced push-pure frame");
    let subcalls = &self.pending_subcalls[subcall_mark..];
    self.record.mutable_queries.table_mut(function).unwrap().finish(
      row,
      0,
      output,
      0,
      &[],
      subcalls,
    );
    self.pending_subcalls.truncate(subcall_mark);
    Ok(())
  }

  /// Start a mutable function call (`FrameKind::Mutable`): records
  /// `t_in = clock`, performs the mandatory entry bump (`clock += 1`), and
  /// reserves an append-only slot in `mutable_queries`.
  #[inline]
  pub fn begin_mutable<const N: usize>(
    &mut self,
    caller: usize,
    pc: usize,
    function: usize,
    args: &[B::Element; N],
  ) -> Result<usize, Failed> {
    self.begin_mutable_slice(caller, pc, function, args)
  }

  #[inline]
  fn begin_mutable_slice(
    &mut self,
    caller: usize,
    pc: usize,
    function: usize,
    args: &[B::Element],
  ) -> Result<usize, Failed> {
    let t_in = self.clock;
    let Some(next_clock) = self.clock.checked_add(1) else {
      return Err(self.fail(caller, pc, "logical clock overflow"));
    };
    self.clock = next_clock;
    let ram_event_start = self.record.ram.log().len();
    let row = self.record.mutable_queries.table_mut(function).unwrap().start(
      t_in,
      args,
      self.program.field.zero(),
      ram_event_start,
    );
    if !self.push_marks.is_empty() {
      self.pending_subcalls.push((function, row));
    }
    self.push_marks.push((self.pending_ram.len(), self.pending_subcalls.len()));
    Ok(row)
  }

  /// Complete a mutable function call on return at `pc`, recording `t_out`,
  /// `ram_event_end`, direct RAM event indices, and direct push-log subcalls.
  #[inline]
  pub fn finish_mutable<const M: usize>(
    &mut self,
    function: usize,
    row: usize,
    pc: usize,
    output: &[B::Element; M],
  ) -> Result<(), Failed> {
    if self.program.output_needs_check[function]
      && let Err(e) = self.program.outputs[function]
        .validate_registers(output, self.program.field)
    {
      return Err(self.fail(function, pc, &e));
    }
    let (ram_mark, subcall_mark) =
      self.push_marks.pop().expect("balanced mutable frame");
    let t_out = self.clock;
    let ram_event_end = self.record.ram.log().len();
    let direct_ram = &self.pending_ram[ram_mark..];
    let subcalls = &self.pending_subcalls[subcall_mark..];
    self.record.mutable_queries.table_mut(function).unwrap().finish(
      row,
      t_out,
      output,
      ram_event_end,
      direct_ram,
      subcalls,
    );
    self.pending_ram.truncate(ram_mark);
    self.pending_subcalls.truncate(subcall_mark);
    if self.push_marks.is_empty() {
      self.record.final_clock = self.clock;
    }
    Ok(())
  }

  /// Allocate a mutable RAM cell at `function`/`pc`, advancing the logical
  /// clock by 1 and returning its width-local address.
  #[inline]
  pub fn ram_alloc<const N: usize>(
    &mut self,
    function: usize,
    pc: usize,
    values: &[B::Element; N],
  ) -> Result<B::Element, Failed> {
    let program = self.program;
    let ram_type = program.steps[function][pc].ram_type;
    if program.ram_needs_check[ram_type]
      && let Err(e) =
        program.ram_types[ram_type].1.validate_registers(values, program.field)
    {
      return Err(self.fail(function, pc, &e));
    }
    debug_assert_eq!(program.ram_types[ram_type].1.width(), N);
    let cur_ts = self.clock;
    let ev_idx = self.record.ram.log().len();
    let addr = match self.record.ram.try_alloc(N, values, cur_ts) {
      Ok(addr) => addr,
      Err(e) => return Err(self.fail(function, pc, &e.to_string())),
    };
    let Ok(addr_u64) = u64::try_from(addr) else {
      return Err(self.fail(function, pc, "RAM address overflow"));
    };
    if addr_u64 >= program.field.modulus() {
      return Err(self.fail(function, pc, "RAM exceeds field capacity"));
    }
    self.pending_ram.push(ev_idx);
    let Some(next_clock) = self.clock.checked_add(1) else {
      return Err(self.fail(function, pc, "logical clock overflow"));
    };
    self.clock = next_clock;
    Ok(program.field.from_u64(addr_u64))
  }

  /// Read a mutable RAM cell at `pointer` for `function`/`pc`, advancing the
  /// logical clock by 1.
  #[inline]
  pub fn ram_read<const N: usize>(
    &mut self,
    function: usize,
    pc: usize,
    pointer: B::Element,
    output: &mut [B::Element; N],
  ) -> Result<(), Failed> {
    let program = self.program;
    debug_assert_eq!(
      program.ram_types[program.steps[function][pc].ram_type].1.width(),
      N
    );
    let Ok(addr) = usize::try_from(program.field.to_u64(pointer)) else {
      return Err(self.fail(function, pc, "RAM address overflow"));
    };
    let cur_ts = self.clock;
    let ev_idx = self.record.ram.log().len();
    let (words, _prev_ts) = match self.record.ram.read(N, addr, cur_ts) {
      Ok(res) => res,
      Err(e) => return Err(self.fail(function, pc, &e.to_string())),
    };
    output.copy_from_slice(words);
    self.pending_ram.push(ev_idx);
    let Some(next_clock) = self.clock.checked_add(1) else {
      return Err(self.fail(function, pc, "logical clock overflow"));
    };
    self.clock = next_clock;
    Ok(())
  }

  /// Write `values` into mutable RAM cell `pointer` at `function`/`pc`,
  /// advancing the logical clock by 1.
  #[inline]
  pub fn ram_write<const N: usize>(
    &mut self,
    function: usize,
    pc: usize,
    pointer: B::Element,
    values: &[B::Element; N],
  ) -> Result<(), Failed> {
    let program = self.program;
    let ram_type = program.steps[function][pc].ram_type;
    let Ok(addr) = usize::try_from(program.field.to_u64(pointer)) else {
      return Err(self.fail(function, pc, "RAM address overflow"));
    };
    if program.ram_needs_check[ram_type]
      && let Err(e) =
        program.ram_types[ram_type].1.validate_registers(values, program.field)
    {
      return Err(self.fail(function, pc, &e));
    }
    debug_assert_eq!(program.ram_types[ram_type].1.width(), N);
    let cur_ts = self.clock;
    let ev_idx = self.record.ram.log().len();
    if let Err(e) = self.record.ram.write_in_place(N, addr, values, cur_ts) {
      return Err(self.fail(function, pc, &e.to_string()));
    }
    self.pending_ram.push(ev_idx);
    let Some(next_clock) = self.clock.checked_add(1) else {
      return Err(self.fail(function, pc, "logical clock overflow"));
    };
    self.clock = next_clock;
    Ok(())
  }

  /// Allocate a contiguous mutable slice of `len` cells initialized to `init`
  /// at `function`/`pc`, advancing the logical clock by `len` and enforcing
  /// the 48-bit length bound and canonical empty slice `(0, 0)`.
  #[inline]
  pub fn slice_alloc<const N: usize>(
    &mut self,
    function: usize,
    pc: usize,
    init: &[B::Element; N],
    len: B::Element,
  ) -> Result<[B::Element; 2], Failed> {
    let program = self.program;
    let ram_type = program.steps[function][pc].ram_type;
    let len_u64 = program.field.to_u64(len);
    if len_u64 >= (1u64 << 48) {
      return Err(self.fail(function, pc, "slice length exceeds 48-bit bound"));
    }
    let Ok(len_usize) = usize::try_from(len_u64) else {
      return Err(self.fail(function, pc, "slice length overflow"));
    };
    if program.ram_needs_check[ram_type]
      && let Err(e) =
        program.ram_types[ram_type].1.validate_registers(init, program.field)
    {
      return Err(self.fail(function, pc, &e));
    }
    debug_assert_eq!(program.ram_types[ram_type].1.width(), N);
    let cur_ts = self.clock;
    let ev_start = self.record.ram.log().len();
    let (base, end_ts) =
      match self.record.ram.alloc_slice(N, init, len_usize, cur_ts) {
        Ok(res) => res,
        Err(e) => return Err(self.fail(function, pc, &e.to_string())),
      };
    let Ok(base_u64) = u64::try_from(base) else {
      return Err(self.fail(function, pc, "RAM address overflow"));
    };
    if len_usize > 0 {
      let Some(last_addr) = base_u64.checked_add(len_u64 - 1) else {
        return Err(self.fail(function, pc, "RAM address overflow"));
      };
      if last_addr >= program.field.modulus() {
        return Err(self.fail(function, pc, "RAM exceeds field capacity"));
      }
      self.pending_ram.push(ev_start);
    }
    self.clock = end_ts;
    Ok([program.field.from_u64(base_u64), program.field.from_u64(len_u64)])
  }

  #[cold]
  #[inline(never)]
  fn fail_slice_oob(
    &mut self,
    function: usize,
    pc: usize,
    idx: u64,
    len: u64,
  ) -> Failed {
    let msg = format!("slice index {idx} out of bounds for slice length {len}");
    self.fail(function, pc, &msg)
  }

  #[cold]
  #[inline(never)]
  fn fail_slice_sub_oob(
    &mut self,
    function: usize,
    pc: usize,
    start: u64,
    new_len: u64,
    slice_len: u64,
  ) -> Failed {
    let msg = format!(
      "slice_sub [{start}..+{new_len}) out of bounds for slice length {slice_len}"
    );
    self.fail(function, pc, &msg)
  }

  /// Bounds-checked mutable slice read at `function`/`pc`, enforcing the exact
  /// 48-bit index and remaining-length bounds and advancing the clock by 1.
  #[inline]
  pub fn slice_read<const N: usize>(
    &mut self,
    function: usize,
    pc: usize,
    base: B::Element,
    len: B::Element,
    index: B::Element,
    output: &mut [B::Element; N],
  ) -> Result<(), Failed> {
    let program = self.program;
    debug_assert_eq!(
      program.ram_types[program.steps[function][pc].ram_type].1.width(),
      N
    );
    let fd = program.field;
    let base_u64 = fd.to_u64(base);
    let len_u64 = fd.to_u64(len);
    let idx_u64 = fd.to_u64(index);
    if idx_u64 >= len_u64 {
      return Err(self.fail_slice_oob(function, pc, idx_u64, len_u64));
    }
    if idx_u64 >= (1u64 << 48) || (len_u64 - 1 - idx_u64) >= (1u64 << 48) {
      return Err(self.fail(
        function,
        pc,
        "slice index or length exceeds 48-bit bound",
      ));
    }
    let Some(addr_u64) = base_u64.checked_add(idx_u64) else {
      return Err(self.fail(function, pc, "RAM address overflow"));
    };
    let Ok(addr) = usize::try_from(addr_u64) else {
      return Err(self.fail(function, pc, "RAM address overflow"));
    };
    let cur_ts = self.clock;
    let ev_idx = self.record.ram.log().len();
    let (words, _prev_ts) = match self.record.ram.read(N, addr, cur_ts) {
      Ok(res) => res,
      Err(e) => return Err(self.fail(function, pc, &e.to_string())),
    };
    output.copy_from_slice(words);
    self.pending_ram.push(ev_idx);
    let Some(next_clock) = self.clock.checked_add(1) else {
      return Err(self.fail(function, pc, "logical clock overflow"));
    };
    self.clock = next_clock;
    Ok(())
  }

  /// Bounds-checked mutable slice write at `function`/`pc`, enforcing the
  /// exact 48-bit index and remaining-length bounds and advancing the clock
  /// by 1.
  #[inline]
  pub fn slice_write<const N: usize>(
    &mut self,
    function: usize,
    pc: usize,
    base: B::Element,
    len: B::Element,
    index: B::Element,
    values: &[B::Element; N],
  ) -> Result<(), Failed> {
    let program = self.program;
    let ram_type = program.steps[function][pc].ram_type;
    let fd = program.field;
    let base_u64 = fd.to_u64(base);
    let len_u64 = fd.to_u64(len);
    let idx_u64 = fd.to_u64(index);
    if idx_u64 >= len_u64 {
      return Err(self.fail_slice_oob(function, pc, idx_u64, len_u64));
    }
    if idx_u64 >= (1u64 << 48) || (len_u64 - 1 - idx_u64) >= (1u64 << 48) {
      return Err(self.fail(
        function,
        pc,
        "slice index or length exceeds 48-bit bound",
      ));
    }
    let Some(addr_u64) = base_u64.checked_add(idx_u64) else {
      return Err(self.fail(function, pc, "RAM address overflow"));
    };
    let Ok(addr) = usize::try_from(addr_u64) else {
      return Err(self.fail(function, pc, "RAM address overflow"));
    };
    if program.ram_needs_check[ram_type]
      && let Err(e) =
        program.ram_types[ram_type].1.validate_registers(values, fd)
    {
      return Err(self.fail(function, pc, &e));
    }
    debug_assert_eq!(program.ram_types[ram_type].1.width(), N);
    let cur_ts = self.clock;
    let ev_idx = self.record.ram.log().len();
    if let Err(e) = self.record.ram.write_in_place(N, addr, values, cur_ts) {
      return Err(self.fail(function, pc, &e.to_string()));
    }
    self.pending_ram.push(ev_idx);
    let Some(next_clock) = self.clock.checked_add(1) else {
      return Err(self.fail(function, pc, "logical clock overflow"));
    };
    self.clock = next_clock;
    Ok(())
  }

  /// Pure bounds-checked sub-slice projection at `function`/`pc`, enforcing
  /// 48-bit bounds and canonicalizing empty sub-slices to `(0, 0)`.
  #[inline]
  pub fn slice_sub(
    &mut self,
    function: usize,
    pc: usize,
    base: B::Element,
    slice_len: B::Element,
    start: B::Element,
    new_len: B::Element,
  ) -> Result<[B::Element; 2], Failed> {
    let fd = self.program.field;
    let base_u64 = fd.to_u64(base);
    let slice_len_u64 = fd.to_u64(slice_len);
    let start_u64 = fd.to_u64(start);
    let new_len_u64 = fd.to_u64(new_len);
    let end_u128 = u128::from(start_u64) + u128::from(new_len_u64);
    if end_u128 > u128::from(slice_len_u64) {
      return Err(self.fail_slice_sub_oob(
        function,
        pc,
        start_u64,
        new_len_u64,
        slice_len_u64,
      ));
    }
    let rem_u64 = slice_len_u64 - start_u64 - new_len_u64;
    if start_u64 >= (1u64 << 48)
      || new_len_u64 >= (1u64 << 48)
      || rem_u64 >= (1u64 << 48)
    {
      return Err(self.fail(
        function,
        pc,
        "slice_sub bounds exceed 48-bit bound",
      ));
    }
    let out_base_u64 = if new_len_u64 == 0 {
      0
    } else {
      let Some(addr) = base_u64.checked_add(start_u64) else {
        return Err(self.fail(function, pc, "slice_sub address overflow"));
      };
      addr
    };
    Ok([fd.from_u64(out_base_u64), fd.from_u64(new_len_u64)])
  }

  /// A fixed-table call from `caller` at `pc`, through the bound map and
  /// so through the same registered implementation the interpreter uses.
  #[inline(never)]
  pub fn map(
    &mut self,
    caller: usize,
    pc: usize,
    map: usize,
    args: &[B::Element],
    output: &mut [B::Element],
  ) -> Result<(), Failed> {
    let record = self
      .record
      .queries
      .table_mut(map)
      .and_then(|t| t.static_map.as_mut())
      .unwrap();
    match record.call(args, output) {
      Ok(()) => Ok(()),
      Err(message) => Err(self.fail(caller, pc, &message)),
    }
  }

  /// The counters of the fixed table `map`, which has `ROWS` rows, for
  /// generated code that has verified the table's outputs against every
  /// row and so computes a call's row and outputs itself.
  ///
  /// # Safety
  ///
  /// The handle must not be used after this runtime is dropped.
  #[inline(always)]
  pub unsafe fn tally<const ROWS: usize>(&mut self, map: usize) -> Tally<ROWS> {
    let store = match self.tallies.get(map) {
      Some(Some(store)) => store,
      _ => self.new_tally(map, ROWS),
    };
    assert_eq!(store.rows, ROWS, "fixed-table row count mismatch");
    Tally { narrow: store.narrow, wraps: store.wraps }
  }

  #[cold]
  #[inline(never)]
  fn new_tally(&mut self, map: usize, expected_rows: usize) -> &TallyStore {
    let rows = if self.demand.is_some() {
      expected_rows
    } else {
      self
        .record
        .queries
        .table(map)
        .and_then(|t| t.static_map.as_ref())
        .expect("a tallied callable is a fixed table")
        .counts
        .len()
    };
    if self.tallies.len() <= map {
      self.tallies.resize_with(map + 1, || None);
    }
    self.tallies[map].insert(TallyStore::new(rows))
  }

  /// Add the counts [`Self::tally`] handed out into the record.
  fn merge_tallies(&mut self) -> Result<(), ExecutionError> {
    let overflow = || ExecutionError {
      function: "<native>".into(),
      instruction: 0,
      resource: None,
      message: "map multiplicity overflow".into(),
    };
    for (map, store) in self.tallies.iter().enumerate() {
      let Some(store) = store else { continue };
      let record = self
        .record
        .queries
        .table_mut(map)
        .and_then(|t| t.static_map.as_mut())
        .unwrap();
      for (row, count) in record.counts.iter_mut().enumerate() {
        *count = store
          .count(row)
          .and_then(|n| count.checked_add(n))
          .ok_or_else(overflow)?;
      }
    }
    self.tallies.clear();
    Ok(())
  }

  /// Evaluate the hint site at `function`/`pc`.
  #[inline(never)]
  pub fn hint(
    &mut self,
    function: usize,
    pc: usize,
    key: &[B::Element],
    output: &mut [B::Element],
  ) -> Result<(), Failed> {
    let site = self.sites[function][pc].as_ref().unwrap();
    match site.evaluate(key, output, self.program.field) {
      Ok(()) => Ok(()),
      Err(message) => Err(self.fail(function, pc, &message)),
    }
  }

  #[cold]
  #[inline(never)]
  fn hint_fallback<const M: usize>(
    &mut self,
    function: usize,
    pc: usize,
    key: &[B::Element],
  ) -> Result<[B::Element; M], Failed> {
    let mut output = [self.program.field.zero(); M];
    self.hint(function, pc, key, &mut output)?;
    Ok(output)
  }

  #[cold]
  #[inline(never)]
  fn fail_divmod64_key(
    &mut self,
    function: usize,
    pc: usize,
    key: &[B::Element; 16],
  ) -> Failed {
    let fd = self.program.field;
    for half in [&key[0..8], &key[8..16]] {
      for (i, &elem) in half.iter().enumerate() {
        let byte = fd.to_u64(elem);
        if byte >= 256 {
          let message = format!(
            "{}: key byte {i} is {byte}, not below 256",
            crate::library::ixcc::DIVMOD64
          );
          return self.fail(function, pc, &message);
        }
      }
    }
    unreachable!("fail_divmod64_key called with all bytes below 256")
  }

  /// Inline fast path for `u32.bytes` (`DirectHintKind::U32Bytes`).
  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)] // Low 32-bit truncation is the hint contract.
  pub fn hint_u32_bytes(
    &mut self,
    function: usize,
    pc: usize,
    key: &[B::Element; 1],
  ) -> Result<[B::Element; 4], Failed> {
    if self.direct_hints & DirectHint::U32Bytes.bit() != 0 {
      let fd = self.program.field;
      return Ok(u32_bytes(fd, fd.to_u64(key[0]) as u32));
    }
    self.hint_fallback(function, pc, key)
  }

  /// Inline fast path for `u32.sub` (`DirectHintKind::U32Sub`).
  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)] // Low 32-bit truncation is the hint contract.
  pub fn hint_u32_sub(
    &mut self,
    function: usize,
    pc: usize,
    key: &[B::Element; 2],
  ) -> Result<[B::Element; 4], Failed> {
    if self.direct_hints & DirectHint::U32Sub.bit() != 0 {
      let fd = self.program.field;
      let a = fd.to_u64(key[0]) as u32;
      let b = fd.to_u64(key[1]) as u32;
      return Ok(u32_bytes(fd, a.wrapping_sub(b)));
    }
    self.hint_fallback(function, pc, key)
  }

  /// Inline fast path for `u32.add` (`DirectHintKind::U32Add`).
  #[inline(always)]
  pub fn hint_u32_add(
    &mut self,
    function: usize,
    pc: usize,
    key: &[B::Element; 8],
  ) -> Result<[B::Element; 4], Failed> {
    if self.direct_hints & DirectHint::U32Add.bit() != 0 {
      let fd = self.program.field;
      let (Some(w0), Some(w1)) =
        (read_u32_word(fd, &key[0..4]), read_u32_word(fd, &key[4..8]))
      else {
        return Err(self.fail(function, pc, "non-byte u32 sum operand"));
      };
      return Ok(u32_bytes(fd, w0.wrapping_add(w1)));
    }
    self.hint_fallback(function, pc, key)
  }

  /// Inline fast path for `u32.add3` (`DirectHintKind::U32Add3`).
  #[inline(always)]
  pub fn hint_u32_add3(
    &mut self,
    function: usize,
    pc: usize,
    key: &[B::Element; 12],
  ) -> Result<[B::Element; 4], Failed> {
    if self.direct_hints & DirectHint::U32Add3.bit() != 0 {
      let fd = self.program.field;
      let (Some(w0), Some(w1), Some(w2)) = (
        read_u32_word(fd, &key[0..4]),
        read_u32_word(fd, &key[4..8]),
        read_u32_word(fd, &key[8..12]),
      ) else {
        return Err(self.fail(function, pc, "non-byte u32 sum operand"));
      };
      return Ok(u32_bytes(fd, w0.wrapping_add(w1).wrapping_add(w2)));
    }
    self.hint_fallback(function, pc, key)
  }

  /// Inline fast path for `u32.lt` (`DirectHintKind::U32Lt`).
  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)] // Low 32-bit truncation is the hint contract.
  pub fn hint_u32_lt(
    &mut self,
    function: usize,
    pc: usize,
    key: &[B::Element; 2],
  ) -> Result<[B::Element; 12], Failed> {
    if self.direct_hints & DirectHint::U32Lt.bit() != 0 {
      let fd = self.program.field;
      let a = fd.to_u64(key[0]) as u32;
      let b = fd.to_u64(key[1]) as u32;
      let ab = a.to_le_bytes();
      let db = a.wrapping_sub(b).to_le_bytes();
      let bb = b.to_le_bytes();
      return Ok([
        fd.from_u64(u64::from(ab[0])),
        fd.from_u64(u64::from(ab[1])),
        fd.from_u64(u64::from(ab[2])),
        fd.from_u64(u64::from(ab[3])),
        fd.from_u64(u64::from(db[0])),
        fd.from_u64(u64::from(db[1])),
        fd.from_u64(u64::from(db[2])),
        fd.from_u64(u64::from(db[3])),
        fd.from_u64(u64::from(bb[0])),
        fd.from_u64(u64::from(bb[1])),
        fd.from_u64(u64::from(bb[2])),
        fd.from_u64(u64::from(bb[3])),
      ]);
    }
    self.hint_fallback(function, pc, key)
  }

  /// Inline fast path for `bytes_le` (`DirectHintKind::BytesLe`).
  #[inline(always)]
  pub fn hint_bytes_le(
    &mut self,
    function: usize,
    pc: usize,
    key: &[B::Element; 1],
  ) -> Result<[B::Element; 8], Failed> {
    if self.direct_hints & DirectHint::BytesLe.bit() != 0 {
      let fd = self.program.field;
      let bytes = fd.to_u64(key[0]).to_le_bytes();
      return Ok([
        fd.from_u64(u64::from(bytes[0])),
        fd.from_u64(u64::from(bytes[1])),
        fd.from_u64(u64::from(bytes[2])),
        fd.from_u64(u64::from(bytes[3])),
        fd.from_u64(u64::from(bytes[4])),
        fd.from_u64(u64::from(bytes[5])),
        fd.from_u64(u64::from(bytes[6])),
        fd.from_u64(u64::from(bytes[7])),
      ]);
    }
    self.hint_fallback(function, pc, key)
  }

  /// Inline fast path for `ixcc.divmod` (`DirectHintKind::IxccDivMod`).
  #[inline(always)]
  pub fn hint_ixcc_divmod(
    &mut self,
    function: usize,
    pc: usize,
    key: &[B::Element; 2],
  ) -> Result<[B::Element; 2], Failed> {
    if self.direct_hints & DirectHint::IxccDivMod.bit() != 0 {
      let fd = self.program.field;
      let x = fd.to_u64(key[0]);
      let y = fd.to_u64(key[1]);
      let (q, r) = crate::library::ixcc::divmod_u64(x, y);
      return Ok([fd.from_u64(q), fd.from_u64(r)]);
    }
    self.hint_fallback(function, pc, key)
  }

  /// Inline fast path for `ixcc.divmod64` (`DirectHintKind::IxccDivMod64`).
  #[inline(always)]
  pub fn hint_ixcc_divmod64(
    &mut self,
    function: usize,
    pc: usize,
    key: &[B::Element; 16],
  ) -> Result<[B::Element; 4], Failed> {
    if self.direct_hints & DirectHint::IxccDivMod64.bit() != 0 {
      let fd = self.program.field;
      let x0 = fd.to_u64(key[0]);
      let x1 = fd.to_u64(key[1]);
      let x2 = fd.to_u64(key[2]);
      let x3 = fd.to_u64(key[3]);
      let x4 = fd.to_u64(key[4]);
      let x5 = fd.to_u64(key[5]);
      let x6 = fd.to_u64(key[6]);
      let x7 = fd.to_u64(key[7]);
      let y0 = fd.to_u64(key[8]);
      let y1 = fd.to_u64(key[9]);
      let y2 = fd.to_u64(key[10]);
      let y3 = fd.to_u64(key[11]);
      let y4 = fd.to_u64(key[12]);
      let y5 = fd.to_u64(key[13]);
      let y6 = fd.to_u64(key[14]);
      let y7 = fd.to_u64(key[15]);
      if (x0
        | x1
        | x2
        | x3
        | x4
        | x5
        | x6
        | x7
        | y0
        | y1
        | y2
        | y3
        | y4
        | y5
        | y6
        | y7)
        >= 256
      {
        return Err(self.fail_divmod64_key(function, pc, key));
      }
      let x = x0
        | (x1 << 8)
        | (x2 << 16)
        | (x3 << 24)
        | (x4 << 32)
        | (x5 << 40)
        | (x6 << 48)
        | (x7 << 56);
      let y = y0
        | (y1 << 8)
        | (y2 << 16)
        | (y3 << 24)
        | (y4 << 32)
        | (y5 << 40)
        | (y6 << 48)
        | (y7 << 56);
      let (q, r) = crate::library::ixcc::divmod_u64(x, y);
      return Ok([
        fd.from_u64(q & 0xffff_ffff),
        fd.from_u64(q >> 32),
        fd.from_u64(r & 0xffff_ffff),
        fd.from_u64(r >> 32),
      ]);
    }
    self.hint_fallback(function, pc, key)
  }

  /// Inline fast path for unobserved stream read hints (`ixvm.io.read`,
  /// `stark.io.read{1,8,64}`), reading directly from the
  /// bound [`DirectReadArenas`] and falling back to [`Self::hint_fallback`] on
  /// any bounds error, observer, override, unbound channel, or non-native field.
  #[inline(always)]
  pub fn hint_io_read<const N: usize>(
    &mut self,
    function: usize,
    pc: usize,
    key: &[B::Element; 2],
  ) -> Result<[B::Element; N], Failed> {
    if let Some(arenas) = self.io_arenas {
      let fd = self.program.field;
      if let (Ok(channel), Ok(offset)) =
        (usize::try_from(fd.to_u64(key[0])), usize::try_from(fd.to_u64(key[1])))
        && let Some(row) = arenas.read::<B, N>(fd, channel, offset)
      {
        return Ok(row);
      }
    }
    self.hint_fallback(function, pc, key)
  }

  /// Start loading what [`Self::begin`] for `function(args)` reads first,
  /// for generated code that has work to do before the call.
  #[inline(always)]
  pub fn prefetch_call<const N: usize>(
    &self,
    function: usize,
    args: &[B::Element; N],
  ) {
    self.record.queries.tables[function].prefetch_fixed(args);
  }

  /// Start loading what [`Self::store`] of `values` reads first.
  #[inline(always)]
  pub fn prefetch_store<const N: usize>(&self, values: &[B::Element; N]) {
    self.record.memory.prefetch_intern(values);
  }

  /// Start loading the cell [`Self::load`] at `function`/`pc` reads.
  #[inline(always)]
  pub fn prefetch_load(&self, function: usize, pc: usize, pointer: B::Element) {
    let memory_type = self.program.steps[function][pc].memory_type;
    if let Ok(address) = usize::try_from(self.program.field.to_u64(pointer))
      && let Some(cell) = self.record.memory.cell(memory_type, address)
    {
      self.record.memory.prefetch_cell(cell);
    }
  }

  /// Store `values` at the ROM type of `function`/`pc`; returns its pointer.
  #[inline(always)]
  pub fn store<const N: usize>(
    &mut self,
    function: usize,
    pc: usize,
    values: &[B::Element; N],
  ) -> Result<B::Element, Failed> {
    if self.demand.is_some() {
      self.store_mode::<N, true>(function, pc, values)
    } else {
      self.store_mode::<N, false>(function, pc, values)
    }
  }

  /// Const-monomorphized [`Self::store`].
  #[inline(never)]
  pub fn store_mode<const N: usize, const DEMAND: bool>(
    &mut self,
    function: usize,
    pc: usize,
    values: &[B::Element; N],
  ) -> Result<B::Element, Failed> {
    if DEMAND {
      return self.store_demand::<N>(function, pc, values);
    }
    let program = self.program;
    let memory_type = program.steps[function][pc].memory_type;
    if program.memory_needs_check[memory_type]
      && let Err(e) = program.memory_types[memory_type]
        .1
        .validate_registers(values, program.field)
    {
      return Err(self.fail(function, pc, &e));
    }
    let address = match self.record.memory.intern_and_bump_fixed::<N, B>(
      memory_type,
      values,
      program.field,
    ) {
      Ok(address) => address,
      Err(err) => return Err(self.intern_bump_err(function, pc, err)),
    };
    let Ok(address_usize) = usize::try_from(address) else {
      return Err(self.fail(function, pc, "ROM address overflow"));
    };
    if self.refs.is_some() {
      self.note(function, pc, address_usize)?;
    }
    Ok(program.field.from_u64(address))
  }

  #[cold]
  #[inline(never)]
  fn store_demand<const N: usize>(
    &mut self,
    function: usize,
    pc: usize,
    values: &[B::Element; N],
  ) -> Result<B::Element, Failed> {
    let program = self.program;
    let memory_type = program.steps[function][pc].memory_type;
    let canon: [u64; N] =
      std::array::from_fn(|i| program.field.to_u64(values[i]));
    let address = match self.record.memory.intern_demand_fixed::<N, _>(
      memory_type,
      values,
      &canon,
      program.field.modulus(),
    ) {
      Ok(address) => address,
      Err(err) => return Err(self.intern_bump_err(function, pc, err)),
    };
    Ok(program.field.from_u64(address))
  }

  /// Load the ROM cell at `pointer` with the type of `function`/`pc`.
  #[inline(always)]
  pub fn load<const N: usize>(
    &mut self,
    function: usize,
    pc: usize,
    pointer: B::Element,
    output: &mut [B::Element; N],
  ) -> Result<(), Failed> {
    if self.demand.is_some() {
      self.load_mode::<N, true>(function, pc, pointer, output)
    } else {
      self.load_mode::<N, false>(function, pc, pointer, output)
    }
  }

  /// Const-monomorphized [`Self::load`].
  #[inline(never)]
  pub fn load_mode<const N: usize, const DEMAND: bool>(
    &mut self,
    function: usize,
    pc: usize,
    pointer: B::Element,
    output: &mut [B::Element; N],
  ) -> Result<(), Failed> {
    if DEMAND {
      return self.load_demand::<N>(function, pc, pointer, output);
    }
    let program = self.program;
    let memory_type = program.steps[function][pc].memory_type;
    let Ok(address) = usize::try_from(program.field.to_u64(pointer)) else {
      return Err(self.fail(function, pc, "ROM address overflow"));
    };
    let words = match self.record.memory.load_and_bump(memory_type, address) {
      Ok(words) => words,
      Err(err) => return Err(self.load_err(function, pc, err)),
    };
    output.copy_from_slice(words);
    if self.refs.is_some() {
      self.note(function, pc, address)?;
    }
    Ok(())
  }

  #[cold]
  #[inline(never)]
  fn load_demand<const N: usize>(
    &mut self,
    function: usize,
    pc: usize,
    pointer: B::Element,
    output: &mut [B::Element; N],
  ) -> Result<(), Failed> {
    let program = self.program;
    let memory_type = program.steps[function][pc].memory_type;
    let Ok(address) = usize::try_from(program.field.to_u64(pointer)) else {
      return Err(self.fail(function, pc, "ROM address overflow"));
    };
    let words = match self.record.memory.load_demand(memory_type, address) {
      Ok(words) => words,
      Err(err) => return Err(self.load_err(function, pc, err)),
    };
    output.copy_from_slice(words);
    Ok(())
  }

  /// Native exact-tally fast path for compiled `Blake3::compress` (`106 -> 32`):
  /// computes 7-round BLAKE3 compression in native `u32` registers while
  /// bumping the exact same `u8_range`, `u8_xor`, `u8_xor_rot4`, and
  /// `u8_xor_rot7` fixed-table tallies, counting `total_ic`, and finishing
  /// `row`. Returns `Ok(None)` to fall back to the generated body whenever
  /// direct `u32.add`/`u32.add3` hints are disabled (e.g. observer/override) or
  /// any input element is `>= 256`.
  #[inline(never)]
  #[allow(clippy::too_many_arguments, clippy::cast_possible_truncation)]
  pub fn blake3_compress_direct(
    &mut self,
    function: usize,
    row: usize,
    ret_pc: usize,
    total_ic: u64,
    range_map: usize,
    xor_map: usize,
    rot4_map: usize,
    rot7_map: usize,
    a: &[B::Element; 106],
  ) -> Result<Option<[B::Element; 32]>, Failed> {
    let needed_hints = DirectHint::U32Add.bit() | DirectHint::U32Add3.bit();
    if self.demand.is_some()
      || (self.direct_hints & needed_hints) != needed_hints
    {
      return Ok(None);
    }
    let fd = self.program.field;
    let mut raw = [0u8; 106];
    let mut overflow = 0u64;
    for i in 0..106 {
      let v = fd.to_u64(a[i]);
      overflow |= v;
      raw[i] = v as u8;
    }
    if overflow >= 256 {
      return Ok(None);
    }
    // SAFETY: `self.tally` handles outlive this call and do not alias.
    let t_range = unsafe { self.tally::<256>(range_map) };
    let t_xor = unsafe { self.tally::<65536>(xor_map) };
    let t_rot4 = unsafe { self.tally::<65536>(rot4_map) };
    let t_rot7 = unsafe { self.tally::<65536>(rot7_map) };

    t_range.bump(usize::from(raw[104]));
    t_range.bump(usize::from(raw[105]));

    const IV: [u32; 4] = [0x6A09_E667, 0xBB67_AE85, 0x3C6E_F372, 0xA54F_F53A];
    const MSG_PERM: [usize; 16] =
      [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

    let mut v = [0u32; 16];
    for i in 0..8 {
      v[i] = u32::from_le_bytes([
        raw[i * 4],
        raw[i * 4 + 1],
        raw[i * 4 + 2],
        raw[i * 4 + 3],
      ]);
    }
    v[8] = IV[0];
    v[9] = IV[1];
    v[10] = IV[2];
    v[11] = IV[3];
    v[12] = u32::from_le_bytes([raw[96], raw[97], raw[98], raw[99]]);
    v[13] = u32::from_le_bytes([raw[100], raw[101], raw[102], raw[103]]);
    v[14] = u32::from(raw[104]);
    v[15] = u32::from(raw[105]);

    let mut m: [u32; 16] = std::array::from_fn(|i| {
      let off = 32 + i * 4;
      u32::from_le_bytes([raw[off], raw[off + 1], raw[off + 2], raw[off + 3]])
    });

    #[inline(always)]
    fn bump4(t: Tally<65536>, lhs: u32, rhs: u32) {
      let lb = lhs.to_le_bytes();
      let rb = rhs.to_le_bytes();
      t.bump((usize::from(lb[0]) << 8) | usize::from(rb[0]));
      t.bump((usize::from(lb[1]) << 8) | usize::from(rb[1]));
      t.bump((usize::from(lb[2]) << 8) | usize::from(rb[2]));
      t.bump((usize::from(lb[3]) << 8) | usize::from(rb[3]));
    }

    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    fn g(
      v: &mut [u32; 16],
      ai: usize,
      bi: usize,
      ci: usize,
      di: usize,
      mx: u32,
      my: u32,
      t_xor: Tally<65536>,
      t_rot4: Tally<65536>,
      t_rot7: Tally<65536>,
    ) {
      v[ai] = v[ai].wrapping_add(v[bi]).wrapping_add(mx);
      bump4(t_xor, v[di], v[ai]);
      v[di] = (v[di] ^ v[ai]).rotate_right(16);
      v[ci] = v[ci].wrapping_add(v[di]);
      bump4(t_rot4, v[bi], v[ci]);
      v[bi] = (v[bi] ^ v[ci]).rotate_right(12);
      v[ai] = v[ai].wrapping_add(v[bi]).wrapping_add(my);
      bump4(t_xor, v[di], v[ai]);
      v[di] = (v[di] ^ v[ai]).rotate_right(8);
      v[ci] = v[ci].wrapping_add(v[di]);
      bump4(t_rot7, v[bi], v[ci]);
      v[bi] = (v[bi] ^ v[ci]).rotate_right(7);
    }

    for round in 0..7 {
      g(&mut v, 0, 4, 8, 12, m[0], m[1], t_xor, t_rot4, t_rot7);
      g(&mut v, 1, 5, 9, 13, m[2], m[3], t_xor, t_rot4, t_rot7);
      g(&mut v, 2, 6, 10, 14, m[4], m[5], t_xor, t_rot4, t_rot7);
      g(&mut v, 3, 7, 11, 15, m[6], m[7], t_xor, t_rot4, t_rot7);
      g(&mut v, 0, 5, 10, 15, m[8], m[9], t_xor, t_rot4, t_rot7);
      g(&mut v, 1, 6, 11, 12, m[10], m[11], t_xor, t_rot4, t_rot7);
      g(&mut v, 2, 7, 8, 13, m[12], m[13], t_xor, t_rot4, t_rot7);
      g(&mut v, 3, 4, 9, 14, m[14], m[15], t_xor, t_rot4, t_rot7);
      if round < 6 {
        m = std::array::from_fn(|i| m[MSG_PERM[i]]);
      }
    }

    let mut out = [fd.zero(); 32];
    for w in 0..8 {
      bump4(t_xor, v[w], v[w + 8]);
      let x = (v[w] ^ v[w + 8]).to_le_bytes();
      out[w * 4] = fd.from_u64(u64::from(x[0]));
      out[w * 4 + 1] = fd.from_u64(u64::from(x[1]));
      out[w * 4 + 2] = fd.from_u64(u64::from(x[2]));
      out[w * 4 + 3] = fd.from_u64(u64::from(x[3]));
    }
    self.count(total_ic)?;
    self.finish::<32>(function, row, ret_pc, &out)?;
    Ok(Some(out))
  }

  /// Native exact-tally fast path for compiled `MmcsV7::b2_round1_m1`
  /// (`104 -> 81`): executes 7.75 packed `BLAKE2b-512` `G` quarter-rounds in
  /// native `u64` registers while bumping the exact same `xor_map` (`191`
  /// lookups) and `split7_map` (`56` lookups) fixed-table tallies, counting
  /// `total_ic`, and finishing `row`. Returns `Ok(false)` to fall back to the
  /// generated body whenever direct `u32.bytes` hints are disabled (e.g.
  /// observer/override) or any input element exceeds its circuit range.
  #[inline(never)]
  #[allow(clippy::too_many_arguments, clippy::cast_possible_truncation)]
  pub fn b2_round1_m1_direct(
    &mut self,
    function: usize,
    row: usize,
    ret_pc: usize,
    total_ic: u64,
    xor_map: usize,
    split7_map: usize,
    a: &[B::Element; 104],
    out: &mut [B::Element; 81],
  ) -> Result<bool, Failed> {
    if self.demand.is_some()
      || (self.direct_hints & DirectHint::U32Bytes.bit()) == 0
      || self.program.program.modulus <= (3u64 << 32)
    {
      return Ok(false);
    }
    const MAX_AM_LIMB: u64 = 2 * (u32::MAX as u64);
    const U32_LIM: u64 = 1u64 << 32;
    let fd = self.program.field;

    let mut am_lo = [0u64; 4];
    let mut am_hi = [0u64; 4];
    for i in 0..4 {
      let lo = fd.to_u64(a[i * 2]);
      let hi = fd.to_u64(a[i * 2 + 1]);
      if lo > MAX_AM_LIMB || hi > MAX_AM_LIMB {
        return Ok(false);
      }
      am_lo[i] = lo;
      am_hi[i] = hi;
    }

    let mut vb = [0u64; 4];
    let mut byte_or = 0u64;
    for i in 0..4 {
      let off = 8 + i * 8;
      let mut bytes = [0u8; 8];
      for j in 0..8 {
        let b = fd.to_u64(a[off + j]);
        byte_or |= b;
        bytes[j] = b as u8;
      }
      vb[i] = u64::from_le_bytes(bytes);
    }

    let mut vc = [0u64; 4];
    let mut limb_or = 0u64;
    for i in 0..4 {
      let lo = fd.to_u64(a[40 + i * 2]);
      let hi = fd.to_u64(a[40 + i * 2 + 1]);
      limb_or |= lo | hi;
      vc[i] = lo | (hi << 32);
    }

    let mut vd = [0u64; 4];
    for i in 0..4 {
      let off = 48 + i * 8;
      let mut bytes = [0u8; 8];
      for j in 0..8 {
        let b = fd.to_u64(a[off + j]);
        byte_or |= b;
        bytes[j] = b as u8;
      }
      vd[i] = u64::from_le_bytes(bytes);
    }

    let mut m0r = [0u64; 12];
    for i in 0..12 {
      let lo = fd.to_u64(a[80 + i * 2]);
      let hi = fd.to_u64(a[80 + i * 2 + 1]);
      limb_or |= lo | hi;
      m0r[i] = lo | (hi << 32);
    }

    if byte_or >= 256 || limb_or >= U32_LIM {
      return Ok(false);
    }

    // SAFETY: `self.tally` handles outlive this call and do not alias.
    let t_xor = unsafe { self.tally::<65536>(xor_map) };
    let t_split7 = unsafe { self.tally::<65536>(split7_map) };

    #[inline(always)]
    fn bump8(t: Tally<65536>, lhs: u64, rhs: u64) {
      let lb = lhs.to_le_bytes();
      let rb = rhs.to_le_bytes();
      t.bump((usize::from(lb[0]) << 8) | usize::from(rb[0]));
      t.bump((usize::from(lb[1]) << 8) | usize::from(rb[1]));
      t.bump((usize::from(lb[2]) << 8) | usize::from(rb[2]));
      t.bump((usize::from(lb[3]) << 8) | usize::from(rb[3]));
      t.bump((usize::from(lb[4]) << 8) | usize::from(rb[4]));
      t.bump((usize::from(lb[5]) << 8) | usize::from(rb[5]));
      t.bump((usize::from(lb[6]) << 8) | usize::from(rb[6]));
      t.bump((usize::from(lb[7]) << 8) | usize::from(rb[7]));
    }

    #[inline(always)]
    fn g_fused(
      am_l: u64,
      am_h: u64,
      b: &mut u64,
      c: &mut u64,
      d: &mut u64,
      y: u64,
      t_xor: Tally<65536>,
      t_split7: Tally<65536>,
    ) -> u64 {
      let sum_lo = am_l + (*b & 0xffff_ffff);
      let res_lo = sum_lo & 0xffff_ffff;
      let sum_hi = am_h + (*b >> 32) + (sum_lo >> 32);
      let mut va = res_lo | ((sum_hi & 0xffff_ffff) << 32);
      bump8(t_xor, *d, va);
      *d = (*d ^ va).rotate_right(32);

      *c = c.wrapping_add(*d);
      bump8(t_xor, *b, *c);
      *b = (*b ^ *c).rotate_right(24);

      va = va.wrapping_add(*b).wrapping_add(y);
      bump8(t_xor, *d, va);
      *d = (*d ^ va).rotate_right(16);

      *c = c.wrapping_add(*d);
      bump8(t_split7, *b, *c);
      *b = (*b ^ *c).rotate_right(63);
      va
    }

    #[inline(always)]
    fn g_full(
      va: &mut u64,
      vb: &mut u64,
      vc: &mut u64,
      vd: &mut u64,
      x: u64,
      y: u64,
      t_xor: Tally<65536>,
      t_split7: Tally<65536>,
    ) {
      *va = va.wrapping_add(*vb).wrapping_add(x);
      bump8(t_xor, *vd, *va);
      *vd = (*vd ^ *va).rotate_right(32);

      *vc = vc.wrapping_add(*vd);
      bump8(t_xor, *vb, *vc);
      *vb = (*vb ^ *vc).rotate_right(24);

      *va = va.wrapping_add(*vb).wrapping_add(y);
      bump8(t_xor, *vd, *va);
      *vd = (*vd ^ *va).rotate_right(16);

      *vc = vc.wrapping_add(*vd);
      bump8(t_split7, *vb, *vc);
      *vb = (*vb ^ *vc).rotate_right(63);
    }

    let mut v = [0u64; 16];
    // Column half (fused am[0..4]).
    for i in 0..4 {
      let mut b = vb[i];
      let mut c = vc[i];
      let mut d = vd[i];
      v[i] = g_fused(am_lo[i], am_hi[i], &mut b, &mut c, &mut d, m0r[i], t_xor, t_split7);
      v[4 + i] = b;
      v[8 + i] = c;
      v[12 + i] = d;
    }

    // Diagonal half: G4, G5, G6 full.
    let (mut v0, mut v5, mut v10, mut v15) = (v[0], v[5], v[10], v[15]);
    g_full(&mut v0, &mut v5, &mut v10, &mut v15, m0r[4], m0r[5], t_xor, t_split7);
    v[0] = v0;
    v[5] = v5;
    v[10] = v10;
    v[15] = v15;

    let (mut v1, mut v6, mut v11, mut v12) = (v[1], v[6], v[11], v[12]);
    g_full(&mut v1, &mut v6, &mut v11, &mut v12, m0r[6], m0r[7], t_xor, t_split7);
    v[1] = v1;
    v[6] = v6;
    v[11] = v11;
    v[12] = v12;

    let (mut v2, mut v7, mut v8, mut v13) = (v[2], v[7], v[8], v[13]);
    g_full(&mut v2, &mut v7, &mut v8, &mut v13, m0r[8], m0r[9], t_xor, t_split7);
    v[2] = v2;
    v[7] = v7;
    v[8] = v8;
    v[13] = v13;

    // G7: `g_fn_p_no63_m1` defers byte 7 of `rotr16` (`hi_rem`) and `rotr63`.
    let (mut v3, mut v4, mut v9, mut v14) = (v[3], v[4], v[9], v[14]);
    v3 = v3.wrapping_add(v4).wrapping_add(m0r[10]);
    bump8(t_xor, v14, v3);
    v14 = (v14 ^ v3).rotate_right(32);

    v9 = v9.wrapping_add(v14);
    bump8(t_xor, v4, v9);
    v4 = (v4 ^ v9).rotate_right(24);

    let sum_lo = (v3 & 0xffff_ffff) + (v4 & 0xffff_ffff) + (m0r[11] & 0xffff_ffff);
    let res_lo = sum_lo & 0xffff_ffff;
    let sum_hi = (v3 >> 32) + (v4 >> 32) + (m0r[11] >> 32) + (sum_lo >> 32);
    let res_hi_lo3 = sum_hi & 0x00ff_ffff;
    let hi_rem = sum_hi >> 24;

    let d7_bytes = v14.to_le_bytes();
    let r7_bytes = (res_lo | (res_hi_lo3 << 32)).to_le_bytes();
    for k in 0..7 {
      t_xor.bump((usize::from(d7_bytes[k]) << 8) | usize::from(r7_bytes[k]));
    }
    let v14_out = [
      d7_bytes[2] ^ r7_bytes[2],
      d7_bytes[3] ^ r7_bytes[3],
      d7_bytes[4] ^ r7_bytes[4],
      d7_bytes[5] ^ r7_bytes[5],
      d7_bytes[6] ^ r7_bytes[6],
      d7_bytes[7],
      d7_bytes[0] ^ r7_bytes[0],
      d7_bytes[1] ^ r7_bytes[1],
    ];
    v[4] = v4;
    v[9] = v9;

    // Pack 81 output elements: `[v0..3 (WordP), v4..7 (U64), v8..11 (WordP), v12..15 (U64), hi_rem]`.
    for i in 0..3 {
      out[i * 2] = fd.from_canonical_u64(v[i] & 0xffff_ffff);
      out[i * 2 + 1] = fd.from_canonical_u64(v[i] >> 32);
    }
    out[6] = fd.from_canonical_u64(res_lo);
    out[7] = fd.from_canonical_u64(res_hi_lo3);
    for i in 0..4 {
      let bytes = v[4 + i].to_le_bytes();
      let off = 8 + i * 8;
      for j in 0..8 {
        out[off + j] = fd.from_canonical_u64(u64::from(bytes[j]));
      }
    }
    for i in 0..4 {
      out[40 + i * 2] = fd.from_canonical_u64(v[8 + i] & 0xffff_ffff);
      out[40 + i * 2 + 1] = fd.from_canonical_u64(v[8 + i] >> 32);
    }
    for (idx, word) in [(0usize, v[12]), (1usize, v[13]), (3usize, v[15])] {
      let bytes = word.to_le_bytes();
      let off = 48 + idx * 8;
      for j in 0..8 {
        out[off + j] = fd.from_canonical_u64(u64::from(bytes[j]));
      }
    }
    for j in 0..8 {
      out[64 + j] = fd.from_canonical_u64(u64::from(v14_out[j]));
    }
    out[80] = fd.from_canonical_u64(hi_rem);

    self.count(total_ic)?;
    self.finish::<81>(function, row, ret_pc, out)?;
    Ok(true)
  }

  /// Native exact-tally fast path for compiled `MmcsV7::b2_round2_m1`
  /// (`136 -> 81`): executes 15.75 packed `BLAKE2b-512` `G` quarter-rounds
  /// (full round `2k` + round `2k+1` with `G15` deferring byte 7 of `rotr16`
  /// and final `rotr63`) in native `u64` registers while bumping the exact
  /// same `xor_map` (`383` lookups) and `split7_map` (`120` lookups)
  /// fixed-table tallies, counting `total_ic`, and finishing `row`. Returns
  /// `Ok(false)` to fall back to the generated body whenever direct
  /// `u32.bytes` hints are disabled or any input element exceeds its range.
  #[inline(never)]
  #[allow(clippy::too_many_arguments, clippy::cast_possible_truncation)]
  pub fn b2_round2_m1_direct(
    &mut self,
    function: usize,
    row: usize,
    ret_pc: usize,
    total_ic: u64,
    xor_map: usize,
    split7_map: usize,
    a: &[B::Element; 136],
    out: &mut [B::Element; 81],
  ) -> Result<bool, Failed> {
    if self.demand.is_some()
      || (self.direct_hints & DirectHint::U32Bytes.bit()) == 0
      || self.program.program.modulus <= (3u64 << 32)
    {
      return Ok(false);
    }
    const MAX_AM_LIMB: u64 = 2 * (u32::MAX as u64);
    const U32_LIM: u64 = 1u64 << 32;
    let fd = self.program.field;

    let mut am_lo = [0u64; 4];
    let mut am_hi = [0u64; 4];
    for i in 0..4 {
      let lo = fd.to_u64(a[i * 2]);
      let hi = fd.to_u64(a[i * 2 + 1]);
      if lo > MAX_AM_LIMB || hi > MAX_AM_LIMB {
        return Ok(false);
      }
      am_lo[i] = lo;
      am_hi[i] = hi;
    }

    let mut vb = [0u64; 4];
    let mut byte_or = 0u64;
    for i in 0..4 {
      let off = 8 + i * 8;
      let mut bytes = [0u8; 8];
      for j in 0..8 {
        let b = fd.to_u64(a[off + j]);
        byte_or |= b;
        bytes[j] = b as u8;
      }
      vb[i] = u64::from_le_bytes(bytes);
    }

    let mut vc = [0u64; 4];
    let mut limb_or = 0u64;
    for i in 0..4 {
      let lo = fd.to_u64(a[40 + i * 2]);
      let hi = fd.to_u64(a[40 + i * 2 + 1]);
      limb_or |= lo | hi;
      vc[i] = lo | (hi << 32);
    }

    let mut vd = [0u64; 4];
    for i in 0..4 {
      let off = 48 + i * 8;
      let mut bytes = [0u8; 8];
      for j in 0..8 {
        let b = fd.to_u64(a[off + j]);
        byte_or |= b;
        bytes[j] = b as u8;
      }
      vd[i] = u64::from_le_bytes(bytes);
    }

    let mut m0r = [0u64; 12];
    for i in 0..12 {
      let lo = fd.to_u64(a[80 + i * 2]);
      let hi = fd.to_u64(a[80 + i * 2 + 1]);
      limb_or |= lo | hi;
      m0r[i] = lo | (hi << 32);
    }

    let mut m1 = [0u64; 16];
    for i in 0..16 {
      let lo = fd.to_u64(a[104 + i * 2]);
      let hi = fd.to_u64(a[104 + i * 2 + 1]);
      limb_or |= lo | hi;
      m1[i] = lo | (hi << 32);
    }

    if byte_or >= 256 || limb_or >= U32_LIM {
      return Ok(false);
    }

    // SAFETY: `self.tally` handles outlive this call and do not alias.
    let t_xor = unsafe { self.tally::<65536>(xor_map) };
    let t_split7 = unsafe { self.tally::<65536>(split7_map) };

    #[inline(always)]
    fn bump8(t: Tally<65536>, lhs: u64, rhs: u64) {
      let lb = lhs.to_le_bytes();
      let rb = rhs.to_le_bytes();
      t.bump((usize::from(lb[0]) << 8) | usize::from(rb[0]));
      t.bump((usize::from(lb[1]) << 8) | usize::from(rb[1]));
      t.bump((usize::from(lb[2]) << 8) | usize::from(rb[2]));
      t.bump((usize::from(lb[3]) << 8) | usize::from(rb[3]));
      t.bump((usize::from(lb[4]) << 8) | usize::from(rb[4]));
      t.bump((usize::from(lb[5]) << 8) | usize::from(rb[5]));
      t.bump((usize::from(lb[6]) << 8) | usize::from(rb[6]));
      t.bump((usize::from(lb[7]) << 8) | usize::from(rb[7]));
    }

    #[inline(always)]
    fn g_fused(
      am_l: u64,
      am_h: u64,
      b: &mut u64,
      c: &mut u64,
      d: &mut u64,
      y: u64,
      t_xor: Tally<65536>,
      t_split7: Tally<65536>,
    ) -> u64 {
      let sum_lo = am_l + (*b & 0xffff_ffff);
      let res_lo = sum_lo & 0xffff_ffff;
      let sum_hi = am_h + (*b >> 32) + (sum_lo >> 32);
      let mut va = res_lo | ((sum_hi & 0xffff_ffff) << 32);
      bump8(t_xor, *d, va);
      *d = (*d ^ va).rotate_right(32);

      *c = c.wrapping_add(*d);
      bump8(t_xor, *b, *c);
      *b = (*b ^ *c).rotate_right(24);

      va = va.wrapping_add(*b).wrapping_add(y);
      bump8(t_xor, *d, va);
      *d = (*d ^ va).rotate_right(16);

      *c = c.wrapping_add(*d);
      bump8(t_split7, *b, *c);
      *b = (*b ^ *c).rotate_right(63);
      va
    }

    #[inline(always)]
    fn g_full(
      v: &mut [u64; 16],
      ai: usize,
      bi: usize,
      ci: usize,
      di: usize,
      x: u64,
      y: u64,
      t_xor: Tally<65536>,
      t_split7: Tally<65536>,
    ) {
      let (mut va, mut vb, mut vc, mut vd) = (v[ai], v[bi], v[ci], v[di]);
      va = va.wrapping_add(vb).wrapping_add(x);
      bump8(t_xor, vd, va);
      vd = (vd ^ va).rotate_right(32);

      vc = vc.wrapping_add(vd);
      bump8(t_xor, vb, vc);
      vb = (vb ^ vc).rotate_right(24);

      va = va.wrapping_add(vb).wrapping_add(y);
      bump8(t_xor, vd, va);
      vd = (vd ^ va).rotate_right(16);

      vc = vc.wrapping_add(vd);
      bump8(t_split7, vb, vc);
      vb = (vb ^ vc).rotate_right(63);
      v[ai] = va;
      v[bi] = vb;
      v[ci] = vc;
      v[di] = vd;
    }

    let mut v = [0u64; 16];
    // Round 1 column half (fused am[0..4]).
    for i in 0..4 {
      let mut b = vb[i];
      let mut c = vc[i];
      let mut d = vd[i];
      v[i] = g_fused(am_lo[i], am_hi[i], &mut b, &mut c, &mut d, m0r[i], t_xor, t_split7);
      v[4 + i] = b;
      v[8 + i] = c;
      v[12 + i] = d;
    }

    // Round 1 diagonal half (all 4 full).
    g_full(&mut v, 0, 5, 10, 15, m0r[4], m0r[5], t_xor, t_split7);
    g_full(&mut v, 1, 6, 11, 12, m0r[6], m0r[7], t_xor, t_split7);
    g_full(&mut v, 2, 7, 8, 13, m0r[8], m0r[9], t_xor, t_split7);
    g_full(&mut v, 3, 4, 9, 14, m0r[10], m0r[11], t_xor, t_split7);

    // Round 2 column half (all 4 full).
    g_full(&mut v, 0, 4, 8, 12, m1[0], m1[1], t_xor, t_split7);
    g_full(&mut v, 1, 5, 9, 13, m1[2], m1[3], t_xor, t_split7);
    g_full(&mut v, 2, 6, 10, 14, m1[4], m1[5], t_xor, t_split7);
    g_full(&mut v, 3, 7, 11, 15, m1[6], m1[7], t_xor, t_split7);

    // Round 2 diagonal half: G12..G14 full, G15 defers byte 7 of `rotr16` and `rotr63`.
    g_full(&mut v, 0, 5, 10, 15, m1[8], m1[9], t_xor, t_split7);
    g_full(&mut v, 1, 6, 11, 12, m1[10], m1[11], t_xor, t_split7);
    g_full(&mut v, 2, 7, 8, 13, m1[12], m1[13], t_xor, t_split7);

    let (mut v3, mut v4, mut v9, mut v14) = (v[3], v[4], v[9], v[14]);
    v3 = v3.wrapping_add(v4).wrapping_add(m1[14]);
    bump8(t_xor, v14, v3);
    v14 = (v14 ^ v3).rotate_right(32);

    v9 = v9.wrapping_add(v14);
    bump8(t_xor, v4, v9);
    v4 = (v4 ^ v9).rotate_right(24);

    let sum_lo = (v3 & 0xffff_ffff) + (v4 & 0xffff_ffff) + (m1[15] & 0xffff_ffff);
    let res_lo = sum_lo & 0xffff_ffff;
    let sum_hi = (v3 >> 32) + (v4 >> 32) + (m1[15] >> 32) + (sum_lo >> 32);
    let res_hi_lo3 = sum_hi & 0x00ff_ffff;
    let hi_rem = sum_hi >> 24;

    let d7_bytes = v14.to_le_bytes();
    let r7_bytes = (res_lo | (res_hi_lo3 << 32)).to_le_bytes();
    for k in 0..7 {
      t_xor.bump((usize::from(d7_bytes[k]) << 8) | usize::from(r7_bytes[k]));
    }
    let v14_out = [
      d7_bytes[2] ^ r7_bytes[2],
      d7_bytes[3] ^ r7_bytes[3],
      d7_bytes[4] ^ r7_bytes[4],
      d7_bytes[5] ^ r7_bytes[5],
      d7_bytes[6] ^ r7_bytes[6],
      d7_bytes[7],
      d7_bytes[0] ^ r7_bytes[0],
      d7_bytes[1] ^ r7_bytes[1],
    ];
    v[4] = v4;
    v[9] = v9;

    // Pack 81 output elements: `[v0..3 (WordP), v4..7 (U64), v8..11 (WordP), v12..15 (U64), hi_rem]`.
    for i in 0..3 {
      out[i * 2] = fd.from_canonical_u64(v[i] & 0xffff_ffff);
      out[i * 2 + 1] = fd.from_canonical_u64(v[i] >> 32);
    }
    out[6] = fd.from_canonical_u64(res_lo);
    out[7] = fd.from_canonical_u64(res_hi_lo3);
    for i in 0..4 {
      let bytes = v[4 + i].to_le_bytes();
      let off = 8 + i * 8;
      for j in 0..8 {
        out[off + j] = fd.from_canonical_u64(u64::from(bytes[j]));
      }
    }
    for i in 0..4 {
      out[40 + i * 2] = fd.from_canonical_u64(v[8 + i] & 0xffff_ffff);
      out[40 + i * 2 + 1] = fd.from_canonical_u64(v[8 + i] >> 32);
    }
    for (idx, word) in [(0usize, v[12]), (1usize, v[13]), (3usize, v[15])] {
      let bytes = word.to_le_bytes();
      let off = 48 + idx * 8;
      for j in 0..8 {
        out[off + j] = fd.from_canonical_u64(u64::from(bytes[j]));
      }
    }
    for j in 0..8 {
      out[64 + j] = fd.from_canonical_u64(u64::from(v14_out[j]));
    }
    out[80] = fd.from_canonical_u64(hi_rem);

    self.count(total_ic)?;
    self.finish::<81>(function, row, ret_pc, out)?;
    Ok(true)
  }

  /// `a / b` for the division at `function`/`pc`.
  #[inline(never)]
  pub fn divide(
    &mut self,
    function: usize,
    pc: usize,
    a: B::Element,
    b: B::Element,
  ) -> Result<B::Element, Failed> {
    let field = self.program.field;
    match self.program.division_inverses[function][pc]
      .or_else(|| field.inverse(b))
    {
      Some(inverse) => Ok(field.mul(a, inverse)),
      None => Err(self.fail(function, pc, "division by zero")),
    }
  }
}

/// Prepared hints bound to a generated kernel whose fingerprint matches.
pub struct NativeExecutor<'p, 'a, B: FieldBackend<Word = u64>, K: Kernel> {
  hints: &'p PreparedHints<'a, B>,
  direct_hints: u8,
  direct_io_arenas: Option<DirectReadArenas<B::Element>>,
  kernel: std::marker::PhantomData<fn() -> K>,
}

impl<'a, B: FieldBackend<Word = u64>> PreparedHints<'a, B> {
  /// Bind a generated kernel. Fails unless it was generated from exactly this
  /// program and plan under the current runtime ABI, and unless every bound
  /// map override answers exactly as its table does: generated code may
  /// compute a table call's outputs from the table itself, where the
  /// interpreter takes the override's.
  pub fn bind_native<K: Kernel>(
    &self,
  ) -> Result<NativeExecutor<'_, 'a, B, K>, String> {
    let expected = self.program.native_fingerprint();
    if K::FINGERPRINT != expected {
      return Err(format!(
        "native kernel fingerprint {} does not match program {expected}",
        K::FINGERPRINT
      ));
    }
    for map in &self.maps {
      map.override_matches_table()?;
    }
    let direct_hints = compute_direct_hints(self.program, &self.bindings.sites);
    let direct_io_arenas =
      compute_direct_io_arenas(self.program, &self.bindings.sites);
    Ok(NativeExecutor {
      hints: self,
      direct_hints,
      direct_io_arenas,
      kernel: std::marker::PhantomData,
    })
  }
}

impl<B: FieldBackend<Word = u64>, K: Kernel> NativeExecutor<'_, '_, B, K> {
  // Takes the arguments as `PreparedHints::execute` does, so the two are
  // interchangeable.
  #[allow(clippy::needless_pass_by_value)]
  pub fn execute(
    &self,
    entry: &str,
    args: Vec<B::Element>,
  ) -> Result<Execution<B>, ExecutionError> {
    self.execute_inner(entry, &args, None)
  }

  /// Execute under a shared record reservation, as
  /// [`PreparedHints::execute_reserved`] does. Record storage is charged as
  /// in the interpreter; native stack frames are not charged.
  #[allow(clippy::needless_pass_by_value)]
  pub fn execute_reserved(
    &self,
    entry: &str,
    args: Vec<B::Element>,
    reservation: &crate::budget::RecordReservation,
  ) -> Result<Execution<B>, ExecutionError> {
    self.execute_inner(entry, &args, Some(reservation))
  }

  /// Execute in untrusted Pass-1 demand mode (native primitive intercepts,
  /// adaptive eviction, read-only ROM loads, zero proving metadata), returning
  /// a [`DemandExecution`] that cannot be passed to STARK proving.
  #[allow(clippy::needless_pass_by_value)]
  pub fn execute_demand(
    &self,
    entry: &str,
    args: Vec<B::Element>,
    plan: &DemandPlan,
  ) -> Result<DemandExecution<B>, ExecutionError> {
    self.execute_demand_inner(entry, &args, plan, None)
  }

  /// Like [`Self::execute_demand`], charging live storage to `reservation`.
  #[allow(clippy::needless_pass_by_value)]
  pub fn execute_demand_reserved(
    &self,
    entry: &str,
    args: Vec<B::Element>,
    plan: &DemandPlan,
    reservation: &crate::budget::RecordReservation,
  ) -> Result<DemandExecution<B>, ExecutionError> {
    self.execute_demand_inner(entry, &args, plan, Some(reservation))
  }

  fn execute_inner(
    &self,
    entry: &str,
    args: &[B::Element],
    reservation: Option<&crate::budget::RecordReservation>,
  ) -> Result<Execution<B>, ExecutionError> {
    std::thread::scope(|scope| {
      std::thread::Builder::new()
        .name("aiur-native".into())
        .stack_size(NATIVE_STACK)
        .spawn_scoped(scope, || self.run(entry, args, reservation))
        .map_err(|e| ExecutionError {
          function: "<native>".into(),
          instruction: 0,
          resource: None,
          message: format!("cannot start the native execution thread: {e}"),
        })?
        .join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })
  }

  fn execute_demand_inner(
    &self,
    entry: &str,
    args: &[B::Element],
    plan: &DemandPlan,
    reservation: Option<&crate::budget::RecordReservation>,
  ) -> Result<DemandExecution<B>, ExecutionError> {
    std::thread::scope(|scope| {
      std::thread::Builder::new()
        .name("aiur-native-demand".into())
        .stack_size(NATIVE_STACK)
        .spawn_scoped(scope, || self.run_demand(entry, args, plan, reservation))
        .map_err(|e| ExecutionError {
          function: "<native>".into(),
          instruction: 0,
          resource: None,
          message: format!(
            "cannot start the native demand execution thread: {e}"
          ),
        })?
        .join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })
  }

  fn run(
    &self,
    entry: &str,
    args: &[B::Element],
    reservation: Option<&crate::budget::RecordReservation>,
  ) -> Result<Execution<B>, ExecutionError> {
    let hints = self.hints;
    let program = hints.program;
    let error = |message| ExecutionError {
      function: entry.into(),
      instruction: 0,
      resource: None,
      message,
    };
    let selected = program.entry(entry).map_err(error)?;
    let root = selected.function;
    program.inputs[root].validate(args, program.field).map_err(error)?;
    let (queries, memory) = hints.fresh_storage(reservation)?;
    let ram = RamStore::with_widths(program.ram_widths.iter().copied());
    let mutable_queries = MutableQueryLog::from_widths(
      (0..program.program.functions.len())
        .map(|i| (program.inputs[i].width(), program.outputs[i].width())),
    );
    let top = stack_address();
    let limit = stacker::remaining_stack()
      .map_or(top, |rem| top.saturating_sub(rem.min(NATIVE_STACK)));
    STACK_USE.set(StackUse { top, limit, lowest: top, segments: 0 });
    let mut rt = Runtime {
      program,
      sites: &hints.bindings.sites,
      direct_hints: self.direct_hints,
      io_arenas: self.direct_io_arenas.as_ref(),
      failure: None,
      sccs: program.depth.as_deref(),
      heights: vec![],
      refs: program.refs.as_deref(),
      frames: vec![],
      pending: crate::refs::Pending::default(),
      tallies: vec![],
      clock: 0,
      pending_ram: vec![],
      pending_subcalls: vec![],
      push_marks: vec![],
      demand: None,
      record: Execution {
        hints: hints.bindings.clone(),
        output: vec![],
        queries,
        memory,
        ram,
        mutable_queries,
        final_clock: 0,
        instructions: 0,
        native_stack_bytes: 0,
        host_population: Default::default(),
      },
    };
    let mut output = vec![];
    if root >= program.program.functions.len() {
      output.resize(program.outputs[root].width(), program.field.zero());
      let record = rt
        .record
        .queries
        .table_mut(root)
        .and_then(|t| t.static_map.as_mut())
        .unwrap();
      record.call(args, &mut output).map_err(|e| ExecutionError {
        function: "<entry>".into(),
        instruction: 0,
        resource: None,
        message: e,
      })?;
    } else if program.is_mutable(root) {
      let row = match rt.begin_mutable_slice(root, 0, root, args) {
        Ok(row) => row,
        Err(Failed) => return Err(rt.take_failure()),
      };
      if K::run(&mut rt, root, row, args, &mut output).is_err() {
        return Err(rt.take_failure());
      }
    } else if program.no_memoize() {
      let row = rt.begin_push_pure_slice(root, args);
      if K::run(&mut rt, root, row, args, &mut output).is_err() {
        return Err(rt.take_failure());
      }
    } else {
      let outputs = program.outputs[root].width();
      let row = match rt.begin_slice(root, 0, root, args, outputs) {
        Ok(Begin::Started(row)) => row,
        Ok(Begin::Cached(_)) => {
          unreachable!("a fresh session has no completed queries")
        },
        Err(Failed) => return Err(rt.take_failure()),
      };
      if K::run(&mut rt, root, row, args, &mut output).is_err() {
        return Err(rt.take_failure());
      }
    }
    rt.merge_tallies()?;
    rt.record.output = output;
    rt.record.native_stack_bytes = stack_bytes();
    rt.record.queries.drop_prefetched();
    rt.record.memory.drop_prefetched();
    program.record_index_sizes(&rt.record.queries, &rt.record.memory);
    if program.refs.is_some() {
      rt.record.queries.compact_refs()?;
    }
    Ok(rt.record)
  }

  fn run_demand(
    &self,
    entry: &str,
    args: &[B::Element],
    plan: &DemandPlan,
    reservation: Option<&crate::budget::RecordReservation>,
  ) -> Result<DemandExecution<B>, ExecutionError> {
    let hints = self.hints;
    let program = hints.program;
    let error = |message| ExecutionError {
      function: entry.into(),
      instruction: 0,
      resource: None,
      message,
    };
    let selected = program.entry(entry).map_err(error)?;
    let root = selected.function;
    program.inputs[root].validate(args, program.field).map_err(error)?;

    let mut queries = crate::query::QueryMap::from_templates(
      &program.query_templates,
      program.field,
    );
    queries.reserve_with(reservation);
    queries.bind_maps_uncounted(&hints.maps);

    let mut memory =
      crate::memory::Memory::from_layout_demand(program.memory_layout.clone());
    memory.budget = queries.budget.clone();
    let stream_bucket = memory.bucket_for_width(3);
    let addr_bucket = memory.bucket_for_width(32);
    let addr64_bucket = memory.bucket_for_width(64);

    let num_functions = program.program.functions.len();
    let device_arenas = plan.resolve_io_read_arenas(&hints.bindings.sites);
    let arena_views = device_arenas.as_ref().map(|a| a.arenas());
    let profile = matches!(
      std::env::var("IX_DEMAND_PROFILE").ok().as_deref(),
      Some("1" | "true" | "TRUE")
    );
    let stats = DemandStats {
      intercept_hits: 0,
      intercept_fallbacks: 0,
      evicted_tables: 0,
      fn_steps: Vec::new(),
      fn_calls: if profile { vec![0; num_functions] } else { Vec::new() },
    };

    let top = stack_address();
    let limit = stacker::remaining_stack()
      .map_or(top, |rem| top.saturating_sub(rem.min(NATIVE_STACK)));
    STACK_USE.set(StackUse { top, limit, lowest: top, segments: 0 });

    let mut rt = Runtime {
      program,
      sites: &hints.bindings.sites,
      direct_hints: self.direct_hints,
      io_arenas: self.direct_io_arenas.as_ref(),
      failure: None,
      sccs: None,
      heights: vec![],
      refs: None,
      frames: vec![],
      pending: crate::refs::Pending::default(),
      tallies: vec![],
      clock: 0,
      pending_ram: vec![],
      pending_subcalls: vec![],
      push_marks: vec![],
      demand: Some(Box::new(NativeDemand {
        policies: plan.policies.clone(),
        hits: vec![0; num_functions],
        active: vec![0; num_functions],
        epochs: vec![0; num_functions],
        arenas: arena_views.as_deref(),
        scratch: DemandScratch::new(
          program.field.zero(),
          stream_bucket,
          addr_bucket,
          addr64_bucket,
        ),
        stats,
        profile,
        depth: 0,
      })),
      record: Execution {
        hints: hints.bindings.clone(),
        output: vec![],
        queries,
        memory,
        ram: Default::default(),
        mutable_queries: Default::default(),
        final_clock: 0,
        instructions: 0,
        native_stack_bytes: 0,
        host_population: Default::default(),
      },
    };
    let mut output = vec![];
    if root >= num_functions {
      output.resize(program.outputs[root].width(), program.field.zero());
      let record = rt
        .record
        .queries
        .table_mut(root)
        .and_then(|t| t.static_map.as_mut())
        .unwrap();
      record.call(args, &mut output).map_err(|e| ExecutionError {
        function: "<entry>".into(),
        instruction: 0,
        resource: None,
        message: e,
      })?;
    } else {
      let outputs = program.outputs[root].width();
      match rt.begin_demand_root(root, args, outputs, &mut output) {
        Ok(None) => {},
        Ok(Some(row)) => {
          if K::run_demand(&mut rt, root, row, args, &mut output).is_err() {
            return Err(rt.take_failure());
          }
        },
        Err(Failed) => return Err(rt.take_failure()),
      }
    }
    let demand = rt.demand.take().expect("demand mode");
    let mut queries = rt.record.queries;
    let mut memory = rt.record.memory;
    queries.drop_prefetched();
    memory.drop_prefetched();
    Ok(DemandExecution {
      output,
      queries,
      memory,
      instructions: rt.record.instructions,
      stats: demand.stats,
    })
  }
}

/// [`record_diff`] for two executions that may fail: `Ok` means identical
/// records, or failures at the same function, instruction and message.
pub fn outcome_diff<B: FieldBackend<Word = u64>>(
  a: &Result<Execution<B>, ExecutionError>,
  b: &Result<Execution<B>, ExecutionError>,
) -> Result<(), String> {
  match (a, b) {
    (Ok(a), Ok(b)) => record_diff(a, b),
    (Err(a), Err(b)) => {
      if (&a.function, a.instruction, &a.message)
        == (&b.function, b.instruction, &b.message)
      {
        Ok(())
      } else {
        Err(format!("different failures: {a} and {b}"))
      }
    },
    (Ok(_), Err(e)) => Err(format!("only the second failed: {e}")),
    (Err(e), Ok(_)) => Err(format!("only the first failed: {e}")),
  }
}

/// The first difference between two records, comparing everything a trace
/// or proof can depend on, including row order. `Ok` means identical.
pub fn record_diff<B: FieldBackend<Word = u64>>(
  a: &Execution<B>,
  b: &Execution<B>,
) -> Result<(), String> {
  if a.output != b.output {
    return Err("outputs differ".into());
  }
  if a.instructions != b.instructions {
    return Err(format!(
      "instruction counts differ: {} and {}",
      a.instructions, b.instructions
    ));
  }
  if a.final_clock != b.final_clock {
    return Err(format!(
      "final clocks differ: {} and {}",
      a.final_clock, b.final_clock
    ));
  }
  if a.queries.table_offset != b.queries.table_offset {
    return Err(format!(
      "query table offsets differ: {} and {}",
      a.queries.table_offset, b.queries.table_offset
    ));
  }
  if a.queries.tables.len() != b.queries.tables.len() {
    return Err("callable counts differ".into());
  }
  for (idx, (x, y)) in
    a.queries.tables.iter().zip(&b.queries.tables).enumerate()
  {
    let function = a.queries.table_offset + idx;
    match (&x.static_map, &y.static_map) {
      (Some(p), Some(q)) => {
        if p.counts != q.counts {
          return Err(format!("map {function}: row counts differ"));
        }
      },
      (None, None) => {
        if x.len() != y.len() {
          return Err(format!(
            "function {function}: {} rows and {} rows",
            x.len(),
            y.len()
          ));
        }
        if x.depths_len() != y.depths_len() {
          return Err(format!(
            "function {function}: only one record has heights"
          ));
        }
        for row in 0..x.len() {
          if x.input(row) != y.input(row)
            || x.output(row).output != y.output(row).output
            || x.count(row) != y.count(row)
            || x.depth(row) != y.depth(row)
          {
            return Err(format!("function {function}: row {row} differs"));
          }
        }
        if x.refs != y.refs {
          return Err(format!("function {function}: row references differ"));
        }
      },
      _ => return Err(format!("callable {function}: kinds differ")),
    }
  }
  if a.memory.len() != b.memory.len() {
    return Err(format!(
      "ROM sizes differ: {} and {}",
      a.memory.len(),
      b.memory.len()
    ));
  }
  for (index, (x, y)) in a.memory.iter().zip(b.memory.iter()).enumerate() {
    if x.address != y.address
      || x.multiplicity != y.multiplicity
      || x.cell.value != y.cell.value
      || x.cell.r#type != y.cell.r#type
    {
      return Err(format!("ROM entry {index} differs"));
    }
  }
  if a.ram.log().len() != b.ram.log().len() {
    return Err(format!(
      "RAM log lengths differ: {} and {}",
      a.ram.log().len(),
      b.ram.log().len()
    ));
  }
  for (i, (x, y)) in a.ram.log().iter().zip(b.ram.log().iter()).enumerate() {
    if x != y {
      return Err(format!("RAM log event {i} differs"));
    }
  }
  if a.ram.slice_inits() != b.ram.slice_inits() {
    return Err(format!(
      "RAM slice_inits differ: {} and {}",
      a.ram.slice_inits().len(),
      b.ram.slice_inits().len()
    ));
  }
  if a.ram.non_empty_widths() != b.ram.non_empty_widths() {
    return Err("RAM non-empty widths differ".into());
  }
  for width in a.ram.non_empty_widths() {
    if a.ram.bucket(width) != b.ram.bucket(width) {
      return Err(format!("RAM bucket width {width} differs"));
    }
  }
  if a.ram != b.ram {
    return Err("RAM stores differ".into());
  }
  if a.mutable_queries.function_count() != b.mutable_queries.function_count() {
    return Err(format!(
      "mutable query table counts differ: {} and {}",
      a.mutable_queries.function_count(),
      b.mutable_queries.function_count()
    ));
  }
  for fn_id in 0..a.mutable_queries.function_count() {
    let ta = a.mutable_queries.table(fn_id).unwrap();
    let tb = b.mutable_queries.table(fn_id).unwrap();
    if ta.len() != tb.len() {
      return Err(format!(
        "mutable function {fn_id}: {} calls and {} calls",
        ta.len(),
        tb.len()
      ));
    }
    for row in 0..ta.len() {
      if ta.get(row) != tb.get(row) {
        return Err(format!("mutable function {fn_id}: call {row} differs"));
      }
    }
  }
  if a.mutable_queries != b.mutable_queries {
    return Err("mutable query logs differ".into());
  }
  Ok(())
}

/// A BLAKE3 digest of everything [`record_diff`] compares, in row order, so
/// two records from separate processes can be checked for equality.
pub fn record_digest<B: FieldBackend>(record: &Execution<B>) -> blake3::Hash {
  use std::hash::{Hash, Hasher};
  struct Blake3(blake3::Hasher);
  impl Hasher for Blake3 {
    fn finish(&self) -> u64 {
      unreachable!("only the BLAKE3 digest is read")
    }
    fn write(&mut self, bytes: &[u8]) {
      self.0.update(bytes);
    }
  }
  let mut h = Blake3(blake3::Hasher::new());
  record.output.hash(&mut h);
  record.instructions.hash(&mut h);
  record.final_clock.hash(&mut h);
  record.queries.table_offset.hash(&mut h);
  record.queries.tables.len().hash(&mut h);
  for table in &record.queries.tables {
    if let Some(map) = &table.static_map {
      map.counts.hash(&mut h);
      continue;
    }
    table.len().hash(&mut h);
    table.depths_len().hash(&mut h);
    let mut buffer = vec![];
    for row in 0..table.len() {
      table.input_in(row, &mut buffer).hash(&mut h);
      table.output_in(row, &mut buffer).hash(&mut h);
      table.count(row).hash(&mut h);
      table.depth(row).hash(&mut h);
    }
    if let Some(refs) = &table.refs {
      format!("{refs:?}").hash(&mut h);
    }
  }
  record.memory.len().hash(&mut h);
  for entry in record.memory.iter() {
    entry.address.hash(&mut h);
    entry.multiplicity.hash(&mut h);
    entry.cell.value.hash(&mut h);
    format!("{:?}", entry.cell.r#type).hash(&mut h);
  }
  record.ram.log().len().hash(&mut h);
  for ev in record.ram.log().iter() {
    ev.width.hash(&mut h);
    ev.kind.hash(&mut h);
    ev.addr.hash(&mut h);
    ev.prev_ts.hash(&mut h);
    ev.cur_ts.hash(&mut h);
    ev.old_words.hash(&mut h);
    ev.new_words.hash(&mut h);
  }
  record.ram.slice_inits().len().hash(&mut h);
  for init in record.ram.slice_inits() {
    init.width.hash(&mut h);
    init.start_ts.hash(&mut h);
    init.len.hash(&mut h);
    init.init_words.hash(&mut h);
    init.base_addr.hash(&mut h);
    init.end_ts.hash(&mut h);
  }
  let widths = record.ram.non_empty_widths();
  widths.hash(&mut h);
  for width in widths {
    let bucket = record.ram.bucket(width).unwrap();
    bucket.len().hash(&mut h);
    for (addr, ts, words) in bucket.iter() {
      addr.hash(&mut h);
      ts.hash(&mut h);
      words.hash(&mut h);
    }
  }
  record.mutable_queries.function_count().hash(&mut h);
  for table in record.mutable_queries.tables() {
    table.input_width().hash(&mut h);
    table.output_width().hash(&mut h);
    table.len().hash(&mut h);
    for rec in table.iter() {
      rec.t_in.hash(&mut h);
      rec.args.hash(&mut h);
      rec.t_out.hash(&mut h);
      rec.output.hash(&mut h);
      rec.ram_event_start.hash(&mut h);
      rec.ram_event_end.hash(&mut h);
      rec.direct_ram_events.hash(&mut h);
      rec.mutable_subcalls.hash(&mut h);
    }
  }
  h.0.finalize()
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::bytecode::{Entry, Function, Program};
  use crate::field::{NativeField, PrimeField64};
  use crate::hints::{HintChannels, HintEntry};
  use crate::value::IoType;
  use multi_stark::p3_goldilocks::Goldilocks;

  fn program(literal: u64, channel: &str) -> Program {
    use Instruction as I;
    Program {
      version: 2,
      modulus: 0xffff_ffff_0000_0001,
      no_memoize: false,
      functions: vec![Function {
        name: "main".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 3,
        code: vec![
          I::Literal { dest: 1, value: literal },
          I::Hint {
            channel: channel.into(),
            r#type: Type::Field,
            key_type: Type::Field,
            key: vec![0],
            dest: vec![2],
          },
          I::Binary { dest: 1, operator: Binary::Add, left: 1, right: 2 },
          I::Ret { value: vec![1] },
        ],
        is_mutable: false,
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "main".into(),
        function: 0,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    }
  }

  fn fingerprint(program: Program) -> (String, Program, NativePlan) {
    let checked = program.check().unwrap();
    let plan = checked.native_plan();
    let fingerprint = native_fingerprint(checked.program(), &plan);
    assert_eq!(checked.native_fingerprint(), fingerprint);
    (fingerprint, checked.program().clone(), plan)
  }

  #[test]
  fn fingerprint_is_deterministic_and_covers_its_inputs() {
    let (base, program, plan) = fingerprint(program(5, "c"));
    assert_eq!(base.len(), 64);
    assert!(base.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')));
    assert_eq!(fingerprint(self::program(5, "c")).0, base);
    assert_ne!(fingerprint(self::program(6, "c")).0, base);
    assert_ne!(fingerprint(self::program(5, "d")).0, base);

    let changed = |edit: &dyn Fn(&mut NativePlan)| {
      let mut plan = plan.clone();
      edit(&mut plan);
      native_fingerprint(&program, &plan)
    };
    assert_ne!(changed(&|p| p.functions[0].entries[0].next = None), base);
    assert_ne!(changed(&|p| p.functions[0].entries[0].instructions += 1), base);
    assert_ne!(changed(&|p| p.functions[0].registers += 1), base);
    assert_ne!(
      changed(&|p| p.functions[0].entries[0].op = NativeOp::Nop),
      base
    );
    assert_ne!(
      changed(&|p| p.maps.push(NativeMap {
        name: "m".into(),
        inputs: 1,
        outputs: 1
      })),
      base
    );
    let mut renamed = program.clone();
    renamed.entries[0].name = "start".into();
    assert_ne!(native_fingerprint(&renamed, &plan), base);
  }

  #[test]
  fn fingerprint_hashes_the_versioned_domain() {
    let (base, program, plan) = fingerprint(program(5, "c"));
    let hash = |scheme: u32| {
      let program = crate::artifact::program_bytes(&program);
      let encoded = plan_bytes(&plan);
      let mut hasher = blake3::Hasher::new();
      hasher.update(b"aiur-native-fingerprint\0");
      hasher.update(&scheme.to_le_bytes());
      hasher.update(&ABI_VERSION.to_le_bytes());
      hasher.update(&plan.modulus.to_le_bytes());
      hasher.update(&(program.len() as u64).to_le_bytes());
      hasher.update(&program);
      hasher.update(&(encoded.len() as u64).to_le_bytes());
      hasher.update(&encoded);
      hasher.finalize().to_hex().to_string()
    };
    assert_eq!(hash(NATIVE_FINGERPRINT_SCHEME), base);
    assert_ne!(hash(1), base);
  }

  fn fields(n: usize) -> Type {
    Type::Tuple { items: vec![Type::Field; n] }
  }

  fn io_fields(n: usize) -> IoType {
    IoType::Tuple { items: vec![IoType::Field; n] }
  }

  fn hint_program_all_direct() -> Program {
    let bytes = fields(4);
    let io_bytes = io_fields(4);
    let pair = fields(2);
    let io_pair = io_fields(2);
    let word8 = fields(8);
    let io_word8 = io_fields(8);
    let words = |n: usize| Type::Tuple { items: vec![bytes.clone(); n] };
    let io_words =
      |n: usize| IoType::Tuple { items: vec![io_bytes.clone(); n] };

    let specs = [
      (
        "u32_bytes",
        "u32.bytes",
        Type::Field,
        bytes.clone(),
        IoType::Field,
        io_bytes.clone(),
        1usize,
        4usize,
      ),
      (
        "u32_sub",
        "u32.sub",
        pair.clone(),
        bytes.clone(),
        io_pair.clone(),
        io_bytes.clone(),
        2,
        4,
      ),
      (
        "u32_add",
        "u32.add",
        words(2),
        bytes.clone(),
        io_words(2),
        io_bytes.clone(),
        8,
        4,
      ),
      (
        "u32_add3",
        "u32.add3",
        words(3),
        bytes.clone(),
        io_words(3),
        io_bytes.clone(),
        12,
        4,
      ),
      (
        "u32_lt",
        "u32.lt",
        pair.clone(),
        words(3),
        io_pair.clone(),
        io_words(3),
        2,
        12,
      ),
      (
        "bytes_le",
        "bytes_le",
        Type::Field,
        word8.clone(),
        IoType::Field,
        io_word8.clone(),
        1,
        8,
      ),
      (
        "ixcc_divmod",
        crate::library::ixcc::DIVMOD,
        pair.clone(),
        pair,
        io_pair.clone(),
        io_pair,
        2,
        2,
      ),
      (
        "ixcc_divmod64",
        crate::library::ixcc::DIVMOD64,
        Type::Tuple { items: vec![word8.clone(), word8] },
        bytes,
        IoType::Tuple { items: vec![io_word8.clone(), io_word8] },
        io_bytes,
        16,
        4,
      ),
    ];

    let mut functions = Vec::with_capacity(specs.len());
    let mut entries = Vec::with_capacity(specs.len());
    for (id, (name, channel, key_type, out_type, io_key, io_out, kw, ow)) in
      specs.into_iter().enumerate()
    {
      functions.push(Function {
        name: name.into(),
        params: vec![key_type.clone()],
        result: out_type.clone(),
        registers: kw + ow,
        code: vec![
          Instruction::Hint {
            channel: channel.into(),
            r#type: out_type,
            key_type,
            key: (0..kw).collect(),
            dest: (kw..kw + ow).collect(),
          },
          Instruction::Ret { value: (kw..kw + ow).collect() },
        ],
        is_mutable: false,
      });
      entries.push(Entry {
        name: name.into(),
        function: id,
        inputs: vec![io_key],
        output: Some(io_out),
      });
    }

    Program {
      version: 2,
      modulus: Goldilocks::ORDER_U64,
      no_memoize: false,
      functions,
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries,
    }
  }

  fn eval_runtime_hint<B: FieldBackend<Word = u64>, const M: usize>(
    hints: &PreparedHints<'_, B>,
    direct_hints: u8,
    call: impl FnOnce(&mut Runtime<'_, B>) -> Result<[B::Element; M], Failed>,
  ) -> Result<Vec<B::Element>, ExecutionError> {
    eval_runtime_hint_with_io(hints, direct_hints, None, call)
  }

  fn eval_runtime_hint_with_io<B: FieldBackend<Word = u64>, const M: usize>(
    hints: &PreparedHints<'_, B>,
    direct_hints: u8,
    io_arenas: Option<&DirectReadArenas<B::Element>>,
    call: impl FnOnce(&mut Runtime<'_, B>) -> Result<[B::Element; M], Failed>,
  ) -> Result<Vec<B::Element>, ExecutionError> {
    let (queries, memory) = hints.fresh_storage(None)?;
    let mut rt = Runtime {
      program: hints.program,
      sites: &hints.bindings.sites,
      direct_hints,
      io_arenas,
      failure: None,
      sccs: None,
      heights: vec![],
      refs: None,
      frames: vec![],
      pending: crate::refs::Pending::default(),
      tallies: vec![],
      clock: 0,
      pending_ram: vec![],
      pending_subcalls: vec![],
      push_marks: vec![],
      demand: None,
      record: Execution {
        hints: hints.bindings.clone(),
        output: vec![],
        queries,
        memory,
        ram: Default::default(),
        mutable_queries: Default::default(),
        final_clock: 0,
        instructions: 0,
        native_stack_bytes: 0,
        host_population: Default::default(),
      },
    };
    match call(&mut rt) {
      Ok(out) => Ok(out.to_vec()),
      Err(Failed) => Err(rt.take_failure()),
    }
  }

  fn assert_same_hint_result<B: FieldBackend<Word = u64>>(
    label: &str,
    interp: &Result<Execution<B>, ExecutionError>,
    direct: &Result<Vec<B::Element>, ExecutionError>,
  ) {
    match (interp, direct) {
      (Ok(rec), Ok(out)) => {
        assert_eq!(&rec.output, out, "{label}: outputs differ");
      },
      (Err(a), Err(b)) => assert_eq!(
        (&a.function, a.instruction, &a.message),
        (&b.function, b.instruction, &b.message),
        "{label}: errors differ"
      ),
      (a, b) => panic!(
        "{label}: interpreter {:?}, direct {:?}",
        a.as_ref().map(|r| &r.output),
        b
      ),
    }
  }

  #[test]
  fn direct_hint_match_instruction_accepts_exact_contracts_and_rejects_mismatches()
   {
    let prog = hint_program_all_direct();
    let expected = [
      (DirectHint::U32Bytes, 1, 4, "hint_u32_bytes"),
      (DirectHint::U32Sub, 2, 4, "hint_u32_sub"),
      (DirectHint::U32Add, 8, 4, "hint_u32_add"),
      (DirectHint::U32Add3, 12, 4, "hint_u32_add3"),
      (DirectHint::U32Lt, 2, 12, "hint_u32_lt"),
      (DirectHint::BytesLe, 1, 8, "hint_bytes_le"),
      (DirectHint::IxccDivMod, 2, 2, "hint_ixcc_divmod"),
      (DirectHint::IxccDivMod64, 16, 4, "hint_ixcc_divmod64"),
    ];
    for (func, (kind, inputs, outputs, method)) in
      prog.functions.iter().zip(expected)
    {
      let matched = DirectHint::match_instruction(&func.code[0]).unwrap();
      assert_eq!(matched, kind);
      assert_eq!(matched.inputs(), inputs);
      assert_eq!(matched.outputs(), outputs);
      assert_eq!(matched.runtime_method(), method);
    }

    // Reject unknown channels, mismatched types, wrong register counts, non-hints.
    let bad_ops = [
      Instruction::Ret { value: vec![0] },
      Instruction::Hint {
        channel: "ixcc.guess.foo".into(),
        key_type: fields(2),
        r#type: fields(2),
        key: vec![0, 1],
        dest: vec![2, 3],
      },
      Instruction::Hint {
        channel: "u32.bytes".into(),
        key_type: Type::Field,
        r#type: Type::Field,
        key: vec![0],
        dest: vec![1],
      },
      Instruction::Hint {
        channel: "u32.bytes".into(),
        key_type: Type::Field,
        r#type: fields(4),
        key: vec![0, 1],
        dest: vec![2, 3, 4, 5],
      },
      Instruction::Hint {
        channel: crate::library::ixcc::DIVMOD64.into(),
        key_type: fields(16),
        r#type: fields(4),
        key: (0..16).collect(),
        dest: (16..20).collect(),
      },
    ];
    for op in &bad_ops {
      assert_eq!(DirectHint::match_instruction::<u64>(op), None);
    }
  }

  #[test]
  fn direct_hint_fast_paths_match_interpreter_across_edge_cases() {
    let checked =
      hint_program_all_direct().check_field::<Goldilocks>().unwrap();
    let field = NativeField::<Goldilocks>::new();
    let f = |v: u64| field.from_u64(v);
    let max_f = Goldilocks::ORDER_U64 - 1;

    let mut channels = HintChannels::new();
    crate::library::u32::register(&mut channels, field).unwrap();
    crate::library::u64::register(&mut channels, field).unwrap();
    crate::library::ixcc::register(&mut channels, field).unwrap();
    let hints = checked.prepare_hint_channels(&[], &channels).unwrap();
    let mask = compute_direct_hints(&checked, &hints.bindings.sites);
    assert_eq!(
      mask, 0xff,
      "all 8 direct hints should be enabled on Goldilocks"
    );

    // 0: u32.bytes (including > 2^32 truncation and max field element).
    for x in [
      0,
      1,
      0xff,
      0x1234_5678,
      u64::from(u32::MAX),
      1u64 << 32,
      0x1234_5678_9abc_def0,
      max_f,
    ] {
      let key = [f(x)];
      let interp = hints.execute("u32_bytes", key.to_vec());
      let direct =
        eval_runtime_hint(&hints, mask, |rt| rt.hint_u32_bytes(0, 0, &key));
      assert_same_hint_result(&format!("u32.bytes({x:#x})"), &interp, &direct);
    }

    // 1: u32.sub (underflow wrap, high-bit truncation, max values).
    for (a, b) in [
      (0, 0),
      (0, 1),
      (5, 3),
      (3, 5),
      (u64::from(u32::MAX), u64::from(u32::MAX)),
      (u64::from(u32::MAX), 0),
      (1u64 << 32, 1),
      (max_f, max_f - 1),
    ] {
      let key = [f(a), f(b)];
      let interp = hints.execute("u32_sub", key.to_vec());
      let direct =
        eval_runtime_hint(&hints, mask, |rt| rt.hint_u32_sub(1, 0, &key));
      assert_same_hint_result(
        &format!("u32.sub({a:#x}, {b:#x})"),
        &interp,
        &direct,
      );
    }

    // 2: u32.add (valid wrapping sums + non-byte error at every position).
    let u32_le = |w: u32| w.to_le_bytes().map(|b| f(u64::from(b)));
    for (a, b) in [
      (0u32, 0u32),
      (u32::MAX, 1),
      (u32::MAX, u32::MAX),
      (0x1234_5678, 0x9abc_def0),
    ] {
      let [a0, a1, a2, a3] = u32_le(a);
      let [b0, b1, b2, b3] = u32_le(b);
      let key = [a0, a1, a2, a3, b0, b1, b2, b3];
      let interp = hints.execute("u32_add", key.to_vec());
      let direct =
        eval_runtime_hint(&hints, mask, |rt| rt.hint_u32_add(2, 0, &key));
      assert_same_hint_result(
        &format!("u32.add({a:#x}, {b:#x})"),
        &interp,
        &direct,
      );
    }
    for bad_idx in 0..8 {
      let mut key = [f(1); 8];
      key[bad_idx] = f(if bad_idx == 5 { max_f } else { 256 });
      let interp = hints.execute("u32_add", key.to_vec());
      let direct =
        eval_runtime_hint(&hints, mask, |rt| rt.hint_u32_add(2, 0, &key));
      assert!(direct.is_err());
      assert_same_hint_result(
        &format!("u32.add bad[{bad_idx}]"),
        &interp,
        &direct,
      );
    }

    // 3: u32.add3 (double wrapping + non-byte error at every position).
    for (a, b, c) in [
      (0u32, 0u32, 0u32),
      (u32::MAX, u32::MAX, u32::MAX),
      (0x8000_0000, 0x8000_0000, 1),
      (0x1122_3344, 0x5566_7788, 0x99aa_bbcc),
    ] {
      let [a0, a1, a2, a3] = u32_le(a);
      let [b0, b1, b2, b3] = u32_le(b);
      let [c0, c1, c2, c3] = u32_le(c);
      let key = [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3];
      let interp = hints.execute("u32_add3", key.to_vec());
      let direct =
        eval_runtime_hint(&hints, mask, |rt| rt.hint_u32_add3(3, 0, &key));
      assert_same_hint_result(
        &format!("u32.add3({a:#x}, {b:#x}, {c:#x})"),
        &interp,
        &direct,
      );
    }
    for bad_idx in 0..12 {
      let mut key = [f(2); 12];
      key[bad_idx] = f(256);
      let interp = hints.execute("u32_add3", key.to_vec());
      let direct =
        eval_runtime_hint(&hints, mask, |rt| rt.hint_u32_add3(3, 0, &key));
      assert!(direct.is_err());
      assert_same_hint_result(
        &format!("u32.add3 bad[{bad_idx}]"),
        &interp,
        &direct,
      );
    }

    // 4: u32.lt.
    for (a, b) in [
      (0, 0),
      (0, 1),
      (1, 0),
      (u64::from(u32::MAX), 0),
      (0, u64::from(u32::MAX)),
      (u64::from(u32::MAX), u64::from(u32::MAX)),
      (0x0001_0000_0005, 0x0002_0000_0003),
      (max_f, 7),
    ] {
      let key = [f(a), f(b)];
      let interp = hints.execute("u32_lt", key.to_vec());
      let direct =
        eval_runtime_hint(&hints, mask, |rt| rt.hint_u32_lt(4, 0, &key));
      assert_same_hint_result(
        &format!("u32.lt({a:#x}, {b:#x})"),
        &interp,
        &direct,
      );
    }

    // 5: bytes_le.
    for x in [0, 1, 0xff, 0x0102_0304_0506_0708, u64::from(u32::MAX), max_f] {
      let key = [f(x)];
      let interp = hints.execute("bytes_le", key.to_vec());
      let direct =
        eval_runtime_hint(&hints, mask, |rt| rt.hint_bytes_le(5, 0, &key));
      assert_same_hint_result(&format!("bytes_le({x:#x})"), &interp, &direct);
    }

    // 6: ixcc.divmod (including y == 0 and max field element).
    for (x, y) in [
      (0, 0),
      (47, 0),
      (0, 7),
      (47, 9),
      (max_f, 1),
      (max_f, 2),
      (max_f, max_f),
      (max_f, 0),
    ] {
      let key = [f(x), f(y)];
      let interp = hints.execute("ixcc_divmod", key.to_vec());
      let direct =
        eval_runtime_hint(&hints, mask, |rt| rt.hint_ixcc_divmod(6, 0, &key));
      assert_same_hint_result(
        &format!("ixcc.divmod({x:#x}, {y:#x})"),
        &interp,
        &direct,
      );
    }

    // 7: ixcc.divmod64 (full 64-bit, y == 0, non-byte errors in every slot & both halves).
    let divmod64_key = |x: u64, y: u64| -> [Goldilocks; 16] {
      let xb = x.to_le_bytes();
      let yb = y.to_le_bytes();
      std::array::from_fn(|i| {
        f(u64::from(if i < 8 { xb[i] } else { yb[i - 8] }))
      })
    };
    for (x, y) in [
      (0, 0),
      (u64::MAX, 0),
      (0, u64::MAX),
      (u64::MAX, 1),
      (u64::MAX, u64::MAX),
      (u64::MAX, 0x0001_0000_0000_0003),
      (0xfedc_ba98_7654_3210, 0x0000_0001_2345_6789),
    ] {
      let key = divmod64_key(x, y);
      let interp = hints.execute("ixcc_divmod64", key.to_vec());
      let direct =
        eval_runtime_hint(&hints, mask, |rt| rt.hint_ixcc_divmod64(7, 0, &key));
      assert_same_hint_result(
        &format!("ixcc.divmod64({x:#x}, {y:#x})"),
        &interp,
        &direct,
      );
    }
    for bad_idx in 0..16 {
      let mut key = divmod64_key(42, 7);
      key[bad_idx] = f(256 + u64::try_from(bad_idx).unwrap());
      let interp = hints.execute("ixcc_divmod64", key.to_vec());
      let direct =
        eval_runtime_hint(&hints, mask, |rt| rt.hint_ixcc_divmod64(7, 0, &key));
      assert!(direct.is_err());
      assert_same_hint_result(
        &format!("ixcc.divmod64 bad[{bad_idx}]"),
        &interp,
        &direct,
      );
    }
    // Both x[5] and y[1] invalid: x[5] must be reported first.
    let mut both_bad = divmod64_key(100, 3);
    both_bad[5] = f(300);
    both_bad[9] = f(400);
    let interp = hints.execute("ixcc_divmod64", both_bad.to_vec());
    let direct = eval_runtime_hint(&hints, mask, |rt| {
      rt.hint_ixcc_divmod64(7, 0, &both_bad)
    });
    assert!(direct.as_ref().unwrap_err().message.contains("key byte 5 is 300"));
    assert_same_hint_result("ixcc.divmod64 both bad", &interp, &direct);
  }

  #[test]
  fn direct_hint_falls_back_on_override_unbound_data_and_prime_field() {
    let checked =
      hint_program_all_direct().check_field::<Goldilocks>().unwrap();
    let field = NativeField::<Goldilocks>::new();
    let f = |v: u64| field.from_u64(v);

    // 1. Custom lying divmod64 override disables ONLY DirectHint::IxccDivMod64.
    let mut channels = HintChannels::new();
    crate::library::u32::register(&mut channels, field).unwrap();
    crate::library::u64::register(&mut channels, field).unwrap();
    crate::library::ixcc::register_divmod(&mut channels, field).unwrap();
    crate::library::ixcc::register_divmod64_with(
      &mut channels,
      field,
      |x, y| {
        let (q, r) = crate::library::ixcc::divmod_u64(x, y);
        (q.wrapping_add(1), r)
      },
    )
    .unwrap();
    let hints = checked.prepare_hint_channels(&[], &channels).unwrap();
    let mask = compute_direct_hints(&checked, &hints.bindings.sites);
    assert_eq!(mask, !DirectHint::IxccDivMod64.bit());
    let key16: [Goldilocks; 16] = std::array::from_fn(|i| {
      let xb = 47u64.to_le_bytes();
      let yb = 9u64.to_le_bytes();
      f(u64::from(if i < 8 { xb[i] } else { yb[i - 8] }))
    });
    let interp = hints.execute("ixcc_divmod64", key16.to_vec());
    let direct =
      eval_runtime_hint(&hints, mask, |rt| rt.hint_ixcc_divmod64(7, 0, &key16));
    assert_eq!(direct.as_deref().unwrap(), [f(6), f(0), f(2), f(0)].as_slice());
    assert_same_hint_result("override divmod64", &interp, &direct);

    // 2. Unbound channels disable all direct hints and report missing provider.
    let unbound = checked.prepare_hints(&[]).unwrap();
    let unbound_mask = compute_direct_hints(&checked, &unbound.bindings.sites);
    assert_eq!(unbound_mask, 0);
    let interp = unbound.execute("u32_bytes", vec![f(123)]);
    let direct = eval_runtime_hint(&unbound, unbound_mask, |rt| {
      rt.hint_u32_bytes(0, 0, &[f(123)])
    });
    assert!(direct.as_ref().unwrap_err().message.contains("missing hint"));
    assert_same_hint_result("unbound u32.bytes", &interp, &direct);

    // 3. Data-backed HintEntry on "u32.bytes" disables direct path and returns entry.
    let data = checked
      .prepare_hints(&[HintEntry {
        channel: "u32.bytes".into(),
        key_type: Type::Field,
        r#type: fields(4),
        key: vec![123],
        output: vec![9, 8, 7, 6],
      }])
      .unwrap();
    let data_mask = compute_direct_hints(&checked, &data.bindings.sites);
    assert_eq!(data_mask, 0);
    let interp = data.execute("u32_bytes", vec![f(123)]);
    let direct = eval_runtime_hint(&data, data_mask, |rt| {
      rt.hint_u32_bytes(0, 0, &[f(123)])
    });
    assert_eq!(direct.as_deref().unwrap(), [f(9), f(8), f(7), f(6)].as_slice());
    assert_same_hint_result("data u32.bytes", &interp, &direct);

    // 4. PrimeField (ALL_ELEMENTS_VALID == false) falls back cleanly.
    let prime_checked = hint_program_all_direct().check().unwrap();
    let pf = prime_checked.field();
    let mut pf_channels = HintChannels::new();
    crate::library::u32::register(&mut pf_channels, pf).unwrap();
    crate::library::u64::register(&mut pf_channels, pf).unwrap();
    crate::library::ixcc::register(&mut pf_channels, pf).unwrap();
    let pf_hints =
      prime_checked.prepare_hint_channels(&[], &pf_channels).unwrap();
    let pf_mask =
      compute_direct_hints(&prime_checked, &pf_hints.bindings.sites);
    assert_eq!(pf_mask, 0);
    let pf_key = [47u64, 9u64];
    let interp = pf_hints.execute("ixcc_divmod", pf_key.to_vec());
    let direct = eval_runtime_hint(&pf_hints, pf_mask, |rt| {
      rt.hint_ixcc_divmod(6, 0, &pf_key)
    });
    assert_same_hint_result("prime field divmod", &interp, &direct);
  }

  fn io_read_program() -> Program {
    let pair = fields(2);
    let io_pair = io_fields(2);
    let specs = [
      ("ixvm_read", "ixvm.io.read", Type::Field, IoType::Field, 1usize),
      ("stark_read1", "stark.io.read1", fields(1), io_fields(1), 1),
      ("stark_read8", "stark.io.read8", fields(8), io_fields(8), 8),
      ("stark_read64", "stark.io.read64", fields(64), io_fields(64), 64),
    ];
    let mut functions = Vec::with_capacity(specs.len());
    let mut entries = Vec::with_capacity(specs.len());
    for (id, (name, channel, out_type, io_out, ow)) in
      specs.into_iter().enumerate()
    {
      functions.push(Function {
        name: name.into(),
        params: vec![pair.clone()],
        result: out_type.clone(),
        registers: 2 + ow,
        code: vec![
          Instruction::Hint {
            channel: channel.into(),
            r#type: out_type,
            key_type: pair.clone(),
            key: vec![0, 1],
            dest: (2..2 + ow).collect(),
          },
          Instruction::Ret { value: (2..2 + ow).collect() },
        ],
        is_mutable: false,
      });
      entries.push(Entry {
        name: name.into(),
        function: id,
        inputs: vec![io_pair.clone()],
        output: Some(io_out),
      });
    }
    Program {
      version: 2,
      modulus: Goldilocks::ORDER_U64,
      no_memoize: false,
      functions,
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries,
    }
  }

  #[test]
  fn direct_io_read_fast_path_matches_interpreter_and_falls_back_cleanly() {
    use crate::library::advice::{AdviceBuilder, ReadChannelObserver};
    use crate::library::io::{Stream, StreamAdvice, Streams};
    use std::sync::Arc;

    let prog = io_read_program();
    assert_eq!(
      DirectIoRead::match_instruction(&prog.functions[0].code[0]),
      Some(DirectIoRead::Read1Scalar)
    );
    assert_eq!(
      DirectIoRead::match_instruction(&prog.functions[1].code[0]),
      Some(DirectIoRead::Read1)
    );
    assert_eq!(
      DirectIoRead::match_instruction(&prog.functions[2].code[0]),
      Some(DirectIoRead::Read8)
    );
    assert_eq!(
      DirectIoRead::match_instruction(&prog.functions[3].code[0]),
      Some(DirectIoRead::Read64)
    );
    let wrong_sig = Instruction::Hint::<u64> {
      channel: "ixvm.io.read".into(),
      key_type: Type::Field,
      r#type: Type::Field,
      key: vec![0],
      dest: vec![1],
    };
    assert_eq!(DirectIoRead::match_instruction(&wrong_sig), None);

    let checked = prog.check_field::<Goldilocks>().unwrap();
    let field = NativeField::<Goldilocks>::new();
    let f = |v: u64| field.from_u64(v);

    // 1. Compact Advice with both Bytes (ch 0) and Words (ch 1) arenas.
    let mut builder = AdviceBuilder::new(field).unwrap();
    let payload: Vec<u8> =
      (0u8..80).map(|i| i.wrapping_mul(3).wrapping_add(7)).collect();
    builder.push_bytes(0, &[1], &payload).unwrap();
    let words: Vec<u64> = (0..16).map(|i| 1000 + i * 17).collect();
    builder.push_words(1, &[2], &words).unwrap();
    let advice = builder.finish();

    let mut channels = HintChannels::new();
    advice.register_read::<1>("ixvm.io.read", true, &mut channels).unwrap();
    advice.register_read::<1>("stark.io.read1", false, &mut channels).unwrap();
    advice.register_read::<8>("stark.io.read8", false, &mut channels).unwrap();
    advice
      .register_read::<64>("stark.io.read64", false, &mut channels)
      .unwrap();
    let hints = checked.prepare_hint_channels(&[], &channels).unwrap();
    let arenas = compute_direct_io_arenas(&checked, &hints.bindings.sites);
    assert!(
      arenas.is_some(),
      "unobserved shared Advice should enable direct IO"
    );

    for (ch, off) in [(0u64, 0u64), (0, 79), (1, 5), (0, 80), (9, 0)] {
      let key = [f(ch), f(off)];
      let interp = hints.execute("ixvm_read", key.to_vec());
      let direct =
        eval_runtime_hint_with_io(&hints, 0, arenas.as_ref(), |rt| {
          rt.hint_io_read::<1>(0, 0, &key)
        });
      assert_same_hint_result(
        &format!("ixvm.io.read({ch},{off})"),
        &interp,
        &direct,
      );
    }
    for (ch, off) in [(0u64, 0u64), (0, 72), (0, 73), (1, 8), (1, 9)] {
      let key = [f(ch), f(off)];
      let interp = hints.execute("stark_read8", key.to_vec());
      let direct =
        eval_runtime_hint_with_io(&hints, 0, arenas.as_ref(), |rt| {
          rt.hint_io_read::<8>(2, 0, &key)
        });
      assert_same_hint_result(
        &format!("stark.io.read8({ch},{off})"),
        &interp,
        &direct,
      );
    }
    for (ch, off) in [(0u64, 0u64), (0, 16), (0, 17)] {
      let key = [f(ch), f(off)];
      let interp = hints.execute("stark_read64", key.to_vec());
      let direct =
        eval_runtime_hint_with_io(&hints, 0, arenas.as_ref(), |rt| {
          rt.hint_io_read::<64>(3, 0, &key)
        });
      assert_same_hint_result(
        &format!("stark.io.read64({ch},{off})"),
        &interp,
        &direct,
      );
    }

    // 2. Reference io::Arenas also enables direct IO and matches interpreter.
    let streams = Streams(vec![Stream {
      channel: 0,
      key: vec![1],
      values: payload.iter().map(|&b| u64::from(b)).collect(),
    }]);
    let ref_arenas = streams.prepare(field).unwrap();
    let mut ref_channels = HintChannels::new();
    ref_arenas
      .register_read::<1>("ixvm.io.read", true, &mut ref_channels)
      .unwrap();
    ref_arenas
      .register_read::<1>("stark.io.read1", false, &mut ref_channels)
      .unwrap();
    ref_arenas
      .register_read::<8>("stark.io.read8", false, &mut ref_channels)
      .unwrap();
    ref_arenas
      .register_read::<64>("stark.io.read64", false, &mut ref_channels)
      .unwrap();
    let ref_hints = checked.prepare_hint_channels(&[], &ref_channels).unwrap();
    let ref_direct =
      compute_direct_io_arenas(&checked, &ref_hints.bindings.sites);
    assert!(ref_direct.is_some());
    let key = [f(0), f(10)];
    let interp = ref_hints.execute("stark_read8", key.to_vec());
    let direct =
      eval_runtime_hint_with_io(&ref_hints, 0, ref_direct.as_ref(), |rt| {
        rt.hint_io_read::<8>(2, 0, &key)
      });
    assert_same_hint_result("io::Arenas stark.io.read8", &interp, &direct);

    // 3. Observed reads MUST disable direct IO so the observer fires every time.
    let observer = Arc::new(ReadChannelObserver::new());
    let mut obs_channels = HintChannels::new();
    advice
      .register_read_observed::<1>(
        "ixvm.io.read",
        true,
        Arc::clone(&observer),
        &mut obs_channels,
      )
      .unwrap();
    advice
      .register_read::<1>("stark.io.read1", false, &mut obs_channels)
      .unwrap();
    advice
      .register_read::<8>("stark.io.read8", false, &mut obs_channels)
      .unwrap();
    advice
      .register_read::<64>("stark.io.read64", false, &mut obs_channels)
      .unwrap();
    let obs_hints = checked.prepare_hint_channels(&[], &obs_channels).unwrap();
    let obs_arenas =
      compute_direct_io_arenas(&checked, &obs_hints.bindings.sites);
    assert!(
      obs_arenas.is_none(),
      "observed read channel must disable direct IO bypass"
    );
    let obs_key = [f(0), f(13)];
    let out =
      eval_runtime_hint_with_io(&obs_hints, 0, obs_arenas.as_ref(), |rt| {
        rt.hint_io_read::<1>(0, 0, &obs_key)
      })
      .unwrap();
    assert_eq!(out, vec![f(u64::from(payload[13]))]);
    assert_eq!(observer.first_offset(0), Some(13));

    // 4. PrimeField (ALL_ELEMENTS_VALID == false) disables direct IO and falls back.
    let prime_checked = io_read_program().check().unwrap();
    let pf = prime_checked.field();
    let mut pf_builder = AdviceBuilder::new(pf).unwrap();
    pf_builder.push_bytes(0, &[1], &payload).unwrap();
    let pf_advice = pf_builder.finish();
    let mut pf_channels = HintChannels::new();
    pf_advice
      .register_read::<1>("ixvm.io.read", true, &mut pf_channels)
      .unwrap();
    pf_advice
      .register_read::<1>("stark.io.read1", false, &mut pf_channels)
      .unwrap();
    pf_advice
      .register_read::<8>("stark.io.read8", false, &mut pf_channels)
      .unwrap();
    pf_advice
      .register_read::<64>("stark.io.read64", false, &mut pf_channels)
      .unwrap();
    let pf_hints =
      prime_checked.prepare_hint_channels(&[], &pf_channels).unwrap();
    let pf_arenas =
      compute_direct_io_arenas(&prime_checked, &pf_hints.bindings.sites);
    assert!(pf_arenas.is_none());
    let pf_key = [0u64, 7u64];
    let interp = pf_hints.execute("ixvm_read", pf_key.to_vec());
    let direct =
      eval_runtime_hint_with_io(&pf_hints, 0, pf_arenas.as_ref(), |rt| {
        rt.hint_io_read::<1>(0, 0, &pf_key)
      });
    assert_same_hint_result("PrimeField ixvm.io.read", &interp, &direct);
  }

  #[test]
  fn begin_or_read_dense_backfill_and_grow_fast_path_work() {
    let checked = program(5, "c").check_field::<Goldilocks>().unwrap();
    let field = NativeField::<Goldilocks>::new();
    let f = |v: u64| field.from_u64(v);
    let hints = checked.prepare_hints(&[]).unwrap();
    let (queries, memory) = hints.fresh_storage(None).unwrap();
    let mut rt = Runtime {
      program: hints.program,
      sites: &hints.bindings.sites,
      direct_hints: 0,
      io_arenas: None,
      failure: None,
      sccs: None,
      heights: vec![],
      refs: None,
      frames: vec![],
      pending: crate::refs::Pending::default(),
      tallies: vec![],
      clock: 0,
      pending_ram: vec![],
      pending_subcalls: vec![],
      push_marks: vec![],
      demand: None,
      record: Execution {
        hints: hints.bindings.clone(),
        output: vec![],
        queries,
        memory,
        ram: Default::default(),
        mutable_queries: Default::default(),
        final_clock: 0,
        instructions: 0,
        native_stack_bytes: 0,
        host_population: Default::default(),
      },
    };

    // Insert key 80 early before dense_index grows past 64.
    let mut out = [field.zero(); 1];
    let early = rt.begin_or_read::<1, 1>(0, 0, 0, &[f(80)], &mut out).unwrap();
    assert_eq!(early, Some(0));
    // Re-entering pending row 0 must fail with cycle error.
    assert!(rt.begin_or_read::<1, 1>(0, 0, 0, &[f(80)], &mut out).is_err());
    assert!(
      rt.take_failure()
        .message
        .contains("recursive query is already being evaluated")
    );
    rt.finish::<1>(0, 0, 0, &[f(800)]).unwrap();

    // Insert 0..100 (excluding 80) so dense_index grows past 80.
    for k in 0u64..100 {
      if k == 80 {
        continue;
      }
      let row =
        rt.begin_or_read::<1, 1>(0, 0, 0, &[f(k)], &mut out).unwrap().unwrap();
      rt.finish::<1>(0, row, 0, &[f(k * 10)]).unwrap();
    }
    // Looking up 80 via begin_or_read hits, reads 800, bumps count, and
    // backfills dense_index[80] = 0 for subsequent O(1) hits.
    assert_eq!(
      rt.begin_or_read::<1, 1>(0, 0, 0, &[f(80)], &mut out).unwrap(),
      None
    );
    assert_eq!(out, [f(800)]);
    assert_eq!(
      rt.begin_or_read::<1, 1>(0, 0, 0, &[f(80)], &mut out).unwrap(),
      None
    );
    assert_eq!(out, [f(800)]);
    assert_eq!(rt.record.queries.tables[0].count(0), 3);

    // Exercise grow fast path inside a thread with initialized StackUse.
    let top = stack_address();
    let limit = stacker::remaining_stack()
      .map_or(top, |rem| top.saturating_sub(rem.min(NATIVE_STACK)));
    STACK_USE.set(StackUse { top, limit, lowest: top, segments: 0 });
    #[inline(never)]
    fn recurse(n: usize) -> usize {
      if n == 0 { 0 } else { grow(65536, || 1 + recurse(n - 1)) }
    }
    assert_eq!(recurse(16), 16);
    assert!(stack_bytes() > 0);
  }

  #[test]
  fn native_demand_runtime_intercepts_eviction_and_rom() {
    use Instruction as I;

    let pair = Type::Tuple { items: vec![Type::Field; 2] };
    let word8 = Type::Tuple { items: vec![Type::Field; 8] };
    let add_out = Type::Tuple { items: vec![Type::Field; 9] };
    let prog = Program {
      version: 2,
      modulus: 0xffff_ffff_0000_0001,
      no_memoize: false,
      functions: vec![
        // fn 0: MemoRetained
        Function {
          name: "retained".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 1,
          code: vec![I::Ret { value: vec![0] }],
          is_mutable: false,
        },
        // fn 1: MemoKeep (calls fn 0)
        Function {
          name: "keeper".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 2,
          code: vec![
            I::Call { function: 0, args: vec![0], dest: vec![1] },
            I::Ret { value: vec![1] },
          ],
          is_mutable: false,
        },
        // fn 2: MemoAdaptive (does not reach retained)
        Function {
          name: "adaptive".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 1,
          code: vec![I::Ret { value: vec![0] }],
          is_mutable: false,
        },
        // fn 3: Intercept M=1 (<= 8 -> begin_or_read)
        Function {
          name: "UInt32::less_than_fields".into(),
          params: vec![Type::Field, Type::Field],
          result: Type::Field,
          registers: 2,
          code: vec![I::Ret { value: vec![0] }],
          is_mutable: false,
        },
        // fn 4: Intercept M=9 (> 8 -> begin + read_output INTERCEPT_ROW)
        Function {
          name: "UInt64::add".into(),
          params: vec![word8.clone(), word8],
          result: add_out,
          registers: 16,
          code: vec![I::Ret { value: (0..9).collect() }],
          is_mutable: false,
        },
        // fn 5: ROM store + load
        Function {
          name: "rom_rw".into(),
          params: vec![Type::Field, Type::Field],
          result: pair.clone(),
          registers: 5,
          code: vec![
            I::Store { r#type: pair.clone(), value: vec![0, 1], dest: 2 },
            I::Load { r#type: pair, pointer: 2, dest: vec![3, 4] },
            I::Ret { value: vec![3, 4] },
          ],
          is_mutable: false,
        },
        // fn 6: second MemoAdaptive for mid-recursion active eviction test
        Function {
          name: "deep_adaptive".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 1,
          code: vec![I::Ret { value: vec![0] }],
          is_mutable: false,
        },
      ],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "keeper".into(),
        function: 1,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    };
    let checked = prog.check_field::<Goldilocks>().unwrap();
    let field = NativeField::<Goldilocks>::new();
    let f = |v: u64| field.from_u64(v);
    let plan = DemandPlan::prepare(&checked, &[0]);
    assert_eq!(plan.intercept_count(), 2);

    let hints = checked.prepare_hints(&[]).unwrap();
    let mut queries =
      crate::query::QueryMap::from_templates(&checked.query_templates, field);
    queries.bind_maps_uncounted(&hints.maps);
    let memory =
      crate::memory::Memory::from_layout_demand(checked.memory_layout.clone());
    let num_fns = checked.program.functions.len();
    let mut rt = Runtime {
      program: &checked,
      sites: &hints.bindings.sites,
      direct_hints: 0,
      io_arenas: None,
      failure: None,
      sccs: None,
      heights: vec![],
      refs: None,
      frames: vec![],
      pending: crate::refs::Pending::default(),
      tallies: vec![],
      clock: 0,
      pending_ram: vec![],
      pending_subcalls: vec![],
      push_marks: vec![],
      demand: Some(Box::new(NativeDemand {
        policies: plan.policies.clone(),
        hits: vec![0; num_fns],
        active: vec![0; num_fns],
        epochs: vec![0; num_fns],
        arenas: None,
        scratch: DemandScratch::new(field.zero(), None, None, None),
        stats: DemandStats::default(),
        profile: false,
        depth: 0,
      })),
      record: Execution {
        hints: hints.bindings.clone(),
        output: vec![],
        queries,
        memory,
        ram: Default::default(),
        mutable_queries: Default::default(),
        final_clock: 0,
        instructions: 0,
        native_stack_bytes: 0,
        host_population: Default::default(),
      },
    };

    // 1. M <= 8 intercept via begin_or_read: 10 < 20 -> 1, 20 < 10 -> 0.
    let mut out1 = [field.zero(); 1];
    assert_eq!(
      rt.begin_or_read::<2, 1>(1, 0, 3, &[f(10), f(20)], &mut out1).unwrap(),
      None
    );
    assert_eq!(out1, [f(1)]);
    assert_eq!(
      rt.begin_or_read::<2, 1>(1, 0, 3, &[f(20), f(10)], &mut out1).unwrap(),
      None
    );
    assert_eq!(out1, [f(0)]);

    // 2. M > 8 intercept via begin + read_output (INTERCEPT_ROW): u64::MAX + 1 = (0, carry=1).
    let mut add_args = [field.zero(); 16];
    for slot in &mut add_args[..8] {
      *slot = f(0xff);
    }
    add_args[8] = f(1);
    let Begin::Cached(row) = rt.begin::<16, 9>(1, 0, 4, &add_args).unwrap()
    else {
      panic!("expected UInt64::add intercept hit");
    };
    assert_eq!(row, INTERCEPT_ROW);
    let mut out9 = [field.zero(); 9];
    rt.read_output(4, row, &mut out9);
    assert_eq!(out9[..8], [f(0); 8]);
    assert_eq!(out9[8], f(1));

    // 3. Intercept fallback (non-byte arg) starts a NoMemo row and finishes cleanly.
    add_args[0] = f(300);
    let Begin::Started(fb_row) = rt.begin::<16, 9>(1, 0, 4, &add_args).unwrap()
    else {
      panic!("expected UInt64::add fallback");
    };
    assert_eq!(fb_row, NO_MEMO_ROW);
    rt.finish::<9>(4, fb_row, 0, &[f(0); 9]).unwrap();
    assert_eq!(rt.demand.as_deref().unwrap().stats.intercept_hits, 3);
    assert_eq!(rt.demand.as_deref().unwrap().stats.intercept_fallbacks, 1);

    // 4. MemoRetained keeps exact multiplicities; MemoKeep hits are read-only.
    let r0 =
      rt.begin_or_read::<1, 1>(1, 0, 0, &[f(7)], &mut out1).unwrap().unwrap();
    rt.finish::<1>(0, r0, 0, &[f(70)]).unwrap();
    assert_eq!(
      rt.begin_or_read::<1, 1>(1, 0, 0, &[f(7)], &mut out1).unwrap(),
      None
    );
    assert_eq!(out1, [f(70)]);
    assert_eq!(rt.record.queries.tables[0].count(r0), 2);

    let k0 =
      rt.begin_or_read::<1, 1>(1, 0, 1, &[f(9)], &mut out1).unwrap().unwrap();
    rt.finish::<1>(1, k0, 0, &[f(90)]).unwrap();
    assert_eq!(
      rt.begin_or_read::<1, 1>(1, 0, 1, &[f(9)], &mut out1).unwrap(),
      None
    );
    assert_eq!(out1, [f(90)]);
    assert_eq!(rt.record.queries.tables[1].count(k0), 1);

    // 5. MemoAdaptive clears at ADAPTIVE_EVICT_ROWS unique calls with 0 hits
    //    and keeps memoizing in a fresh window (never flipping to NoMemo).
    let idle_limit = crate::execute::demand::ADAPTIVE_EVICT_ROWS;
    for i in 0..idle_limit {
      let row = rt
        .begin_or_read::<1, 1>(1, 0, 2, &[f(i as u64)], &mut out1)
        .unwrap()
        .unwrap();
      rt.finish::<1>(2, row, 0, &[f(i as u64)]).unwrap();
    }
    assert_eq!(rt.demand.as_deref().unwrap().stats.evicted_tables, 1);
    assert_eq!(rt.record.queries.tables[2].len(), 0);
    let post_row = rt
      .begin_or_read::<1, 1>(1, 0, 2, &[f(99_999)], &mut out1)
      .unwrap()
      .unwrap();
    assert_ne!(post_row, NO_MEMO_ROW);
    rt.finish::<1>(2, post_row, 0, &[f(99_999)]).unwrap();
    assert_eq!(
      rt.begin_or_read::<1, 1>(1, 0, 2, &[f(99_999)], &mut out1).unwrap(),
      None
    );
    assert_eq!(out1, [f(99_999)]);

    // 6. Demand ROM store + prefetch_load + load (track_meta == false).
    let ptr = rt.store::<2>(5, 0, &[f(11), f(22)]).unwrap();
    rt.prefetch_load(5, 1, ptr);
    let mut loaded = [field.zero(); 2];
    rt.load::<2>(5, 1, ptr, &mut loaded).unwrap();
    assert_eq!(loaded, [f(11), f(22)]);
    assert!(rt.load::<2>(5, 1, f(99), &mut loaded).is_err());
    assert!(rt.take_failure().message.contains("dangling"));

    // 7. Mid-recursion active MemoAdaptive clear (non-TCO deep loop):
    //    ADAPTIVE_EVICT_ACTIVE_ROWS nested active calls clear storage and bump
    //    the epoch immediately while keeping fn 6 MemoAdaptive so subsequent
    //    nested calls still memoize; unwinding stale-epoch frames is a no-op.
    let active_limit = crate::execute::demand::ADAPTIVE_EVICT_ACTIVE_ROWS;
    let mut open_rows = Vec::with_capacity(active_limit);
    for i in 0..active_limit {
      let row = rt
        .begin_or_read::<1, 1>(1, 0, 6, &[f(i as u64)], &mut out1)
        .unwrap()
        .unwrap();
      assert_ne!(row, NO_MEMO_ROW);
      open_rows.push((i as u64, row));
    }
    assert_eq!(rt.record.queries.tables[6].len(), active_limit);
    assert_eq!(rt.demand.as_deref().unwrap().stats.evicted_tables, 1);
    // Next nested call clears storage, bumps epoch, and memoizes anew.
    let fresh_row = rt
      .begin_or_read::<1, 1>(1, 0, 6, &[f(active_limit as u64)], &mut out1)
      .unwrap()
      .unwrap();
    assert_ne!(fresh_row, NO_MEMO_ROW);
    assert_eq!(rt.record.queries.tables[6].len(), 1);
    assert_eq!(rt.demand.as_deref().unwrap().active[6], 1);
    assert_eq!(rt.demand.as_deref().unwrap().stats.evicted_tables, 2);
    rt.finish::<1>(6, fresh_row, 0, &[f(active_limit as u64)]).unwrap();
    // Repeated nested call inside still-active outer recursion hits cache.
    assert_eq!(
      rt.begin_or_read::<1, 1>(1, 0, 6, &[f(active_limit as u64)], &mut out1)
        .unwrap(),
      None
    );
    assert_eq!(out1, [f(active_limit as u64)]);
    // Unwind all stale-epoch outer rows without corrupting fresh epoch.
    for (v, row) in open_rows.into_iter().rev() {
      rt.finish::<1>(6, row, 0, &[f(v)]).unwrap();
    }
    assert_eq!(rt.record.queries.tables[6].len(), 1);
    assert_eq!(rt.demand.as_deref().unwrap().active[6], 0);
    assert_eq!(rt.demand.as_deref().unwrap().stats.evicted_tables, 2);
  }

  #[test]
  fn native_demand_memo_adaptive_dag_after_20k_unique_and_active_clear() {
    use Instruction as I;

    let prog = Program {
      version: 2,
      modulus: Goldilocks::ORDER_U64,
      no_memoize: false,
      functions: vec![
        Function {
          name: "retained".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 1,
          code: vec![I::Ret { value: vec![0] }],
          is_mutable: false,
        },
        Function {
          name: "adaptive_dag".into(),
          params: vec![Type::Field, Type::Field],
          result: Type::Field,
          registers: 2,
          code: vec![I::Ret { value: vec![1] }],
          is_mutable: false,
        },
      ],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "retained".into(),
        function: 0,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    };
    let checked = prog.check_field::<Goldilocks>().unwrap();
    let field = NativeField::<Goldilocks>::new();
    let f = |v: u64| field.from_u64(v);
    let plan = DemandPlan::prepare(&checked, &[0]);
    let hints = checked.prepare_hints(&[]).unwrap();
    let mut queries =
      crate::query::QueryMap::from_templates(&checked.query_templates, field);
    queries.bind_maps_uncounted(&hints.maps);
    let memory =
      crate::memory::Memory::from_layout_demand(checked.memory_layout.clone());
    let num_fns = checked.program.functions.len();
    let mut rt = Runtime {
      program: &checked,
      sites: &hints.bindings.sites,
      direct_hints: 0,
      io_arenas: None,
      failure: None,
      sccs: None,
      heights: vec![],
      refs: None,
      frames: vec![],
      pending: crate::refs::Pending::default(),
      tallies: vec![],
      clock: 0,
      pending_ram: vec![],
      pending_subcalls: vec![],
      push_marks: vec![],
      demand: Some(Box::new(NativeDemand {
        policies: plan.policies.clone(),
        hits: vec![0; num_fns],
        active: vec![0; num_fns],
        epochs: vec![0; num_fns],
        arenas: None,
        scratch: DemandScratch::new(field.zero(), None, None, None),
        stats: DemandStats::default(),
        profile: false,
        depth: 0,
      })),
      record: Execution {
        hints: hints.bindings.clone(),
        output: vec![],
        queries,
        memory,
        ram: Default::default(),
        mutable_queries: Default::default(),
        final_clock: 0,
        instructions: 0,
        native_stack_bytes: 0,
        host_population: Default::default(),
      },
    };

    let idle_limit = crate::execute::demand::ADAPTIVE_EVICT_ROWS;
    let active_limit = crate::execute::demand::ADAPTIVE_EVICT_ACTIVE_ROWS;

    // 1. Run 20,000 unique low-hit-rate calls (mode=0), asserting table stays
    //    strictly bounded at <= ADAPTIVE_EVICT_ROWS on every step.
    let mut out1 = [field.zero(); 1];
    let mut peak_idle_rows = 0usize;
    for i in 0..20_000u64 {
      let row = rt
        .begin_or_read::<2, 1>(0, 0, 1, &[f(0), f(i)], &mut out1)
        .unwrap()
        .unwrap();
      peak_idle_rows = peak_idle_rows.max(rt.record.queries.tables[1].len());
      rt.finish::<1>(1, row, 0, &[f(i + 1)]).unwrap();
    }
    assert_eq!(peak_idle_rows, idle_limit);
    assert_eq!(
      rt.demand.as_deref().unwrap().stats.evicted_tables,
      20_000 / idle_limit
    );

    // Helper running f(n) = f(n - 1) + f(n - 1) (`f(0) = 1`) through the
    // native demand Runtime API with MemoAdaptive caching.
    fn eval_dag(
      rt: &mut Runtime<'_, NativeField<Goldilocks>>,
      mode: u64,
      n: u64,
      misses: &mut usize,
    ) -> u64 {
      let field = rt.field();
      let mut out = [field.zero(); 1];
      let Some(row) = rt
        .begin_or_read::<2, 1>(
          0,
          0,
          1,
          &[field.from_u64(mode), field.from_u64(n)],
          &mut out,
        )
        .unwrap()
      else {
        return field.to_u64(out[0]);
      };
      *misses += 1;
      let val = if n == 0 {
        1u64
      } else {
        let a = eval_dag(rt, mode, n - 1, misses);
        let b = eval_dag(rt, mode, n - 1, misses);
        a + b
      };
      rt.finish::<1>(1, row, 0, &[field.from_u64(val)]).unwrap();
      val
    }

    // 2. Depth-45 shared binary DAG immediately after 20k unique calls must
    //    complete in < 10 ms with only 46 evaluations (instead of 2^45 hang).
    let mut misses = 0usize;
    let start = std::time::Instant::now();
    let dag_val = eval_dag(&mut rt, 1, 45, &mut misses);
    let elapsed = start.elapsed();
    assert_eq!(dag_val, 1u64 << 45);
    assert_eq!(misses, 46);
    assert!(
      elapsed < std::time::Duration::from_millis(10),
      "d=45 binary DAG after 20k unique calls took {elapsed:?} (>= 10ms)"
    );

    // 3. Push active_limit + 64 nested active frames (triggering mid-recursion
    //    clear + epoch bump), then run a fresh d=45 binary DAG while those
    //    outer frames remain active on the stack.
    let mut open_rows = Vec::with_capacity(active_limit + 64);
    let mut peak_active_rows = 0usize;
    for i in 0..(active_limit + 64) {
      let row = rt
        .begin_or_read::<2, 1>(0, 0, 1, &[f(2), f(i as u64)], &mut out1)
        .unwrap()
        .unwrap();
      peak_active_rows =
        peak_active_rows.max(rt.record.queries.tables[1].len());
      open_rows.push(row);
    }
    assert_eq!(peak_active_rows, active_limit);

    let mut nested_misses = 0usize;
    let start_nested = std::time::Instant::now();
    let nested_val = eval_dag(&mut rt, 3, 45, &mut nested_misses);
    let elapsed_nested = start_nested.elapsed();
    assert_eq!(nested_val, 1u64 << 45);
    assert_eq!(nested_misses, 46);
    assert!(
      elapsed_nested < std::time::Duration::from_millis(10),
      "nested d=45 DAG after active clear took {elapsed_nested:?} (>= 10ms)"
    );
    assert!(rt.record.queries.tables[1].len() <= active_limit);

    for row in open_rows.into_iter().rev() {
      rt.finish::<1>(1, row, 0, &[f(0)]).unwrap();
    }
    assert_eq!(rt.demand.as_deref().unwrap().active[1], 0);
  }

  #[test]
  fn const_demand_mode_and_no_scc_height_skip_preserve_exact_semantics() {
    use crate::bytecode::{Entry, Function, Instruction, Program, Type, VERSION};
    use crate::field::NativeField;
    use crate::trace::depth::NO_SCC;
    use crate::value::IoType;
    use multi_stark::p3_goldilocks::Goldilocks;

    // fn 0 (NO_SCC): leaf(x, y) -> x + y
    // fn 1 (SCC 0): rec(n) -> if n == 0 then 0 else rec(n - 1) + leaf(n, 1)
    let prog = Program {
      version: VERSION,
      modulus: 0xffff_ffff_0000_0001,
      no_memoize: false,
      enums: vec![],
      tables: vec![],
      maps: vec![],
      functions: vec![
        Function {
          name: "leaf".into(),
          params: vec![Type::Field, Type::Field],
          result: Type::Field,
          registers: 3,
          code: vec![
            Instruction::Binary {
              dest: 2,
              operator: Binary::Add,
              left: 0,
              right: 1,
            },
            Instruction::Ret { value: vec![2] },
          ],
          is_mutable: false,
        },
        Function {
          name: "rec".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 4,
          code: vec![
            Instruction::Branch { tests: vec![(0, 0)], otherwise: 2 },
            Instruction::Ret { value: vec![0] },
            Instruction::Literal { dest: 1, value: 1 },
            Instruction::Binary {
              dest: 2,
              operator: Binary::Sub,
              left: 0,
              right: 1,
            },
            Instruction::Call { function: 1, args: vec![2], dest: vec![3] },
            Instruction::Ret { value: vec![3] },
          ],
          is_mutable: false,
        },
      ],
      entries: vec![Entry {
        name: "rec".into(),
        function: 1,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    }
    .check_field::<Goldilocks>()
    .unwrap();

    let field = NativeField::<Goldilocks>::new();
    let f = |v: u64| field.from_u64(v);
    let hints = prog.prepare_hints(&[]).unwrap();
    let (mut queries, memory) = hints.fresh_storage(None).unwrap();
    let sccs = [NO_SCC, 0u32];
    queries.track_depth(&sccs);

    let mut rt = Runtime {
      program: &prog,
      sites: &hints.bindings.sites,
      direct_hints: 0,
      io_arenas: None,
      failure: None,
      sccs: Some(&sccs),
      heights: vec![],
      refs: None,
      frames: vec![],
      pending: crate::refs::Pending::default(),
      tallies: vec![],
      clock: 0,
      pending_ram: vec![],
      pending_subcalls: vec![],
      push_marks: vec![],
      demand: None,
      record: Execution {
        hints: hints.bindings.clone(),
        output: vec![],
        queries,
        memory,
        ram: Default::default(),
        mutable_queries: Default::default(),
        final_clock: 0,
        instructions: 0,
        native_stack_bytes: 0,
        host_population: Default::default(),
      },
    };

    // Start SCC function rec(2) -> pushes height (0, 0).
    let mut out1 = [f(0)];
    let r2 = rt.begin_or_read_mode::<1, 1, false>(1, 0, 1, &[f(2)], &mut out1).unwrap().unwrap();
    assert_eq!(rt.heights, vec![(0, 0)]);

    // Start NO_SCC function leaf(2, 1) -> heights stack MUST NOT grow!
    let l0 = rt.begin_or_read_mode::<2, 1, false>(1, 0, 0, &[f(2), f(1)], &mut out1).unwrap().unwrap();
    assert_eq!(rt.heights, vec![(0, 0)]);
    rt.finish_mode::<1, false>(0, l0, 1, &[f(3)]).unwrap();
    assert_eq!(rt.heights, vec![(0, 0)]);
    // Cache hit on NO_SCC leaf(2, 1) -> returns cached output without touching SCC height!
    assert_eq!(
      rt.begin_or_read_mode::<2, 1, false>(1, 0, 0, &[f(2), f(1)], &mut out1).unwrap(),
      None
    );
    assert_eq!(out1[0], f(3));
    assert_eq!(rt.heights, vec![(0, 0)]);

    // Nested SCC call rec(1) -> pushes (0, 0), finishes with height 0 -> bumps rec(2) height to 1!
    let r1 = rt.begin_or_read_mode::<1, 1, false>(1, 0, 1, &[f(1)], &mut out1).unwrap().unwrap();
    assert_eq!(rt.heights, vec![(0, 0), (0, 0)]);
    rt.finish_mode::<1, false>(1, r1, 1, &[f(10)]).unwrap();
    assert_eq!(rt.heights, vec![(0, 1)]);
    rt.finish_mode::<1, false>(1, r2, 1, &[f(20)]).unwrap();
    assert!(rt.heights.is_empty());
    assert_eq!(rt.record.queries.tables[1].depth(r1), 0);
    assert_eq!(rt.record.queries.tables[1].depth(r2), 1);
    assert_eq!(rt.record.queries.tables[0].depth(l0), 0);
  }
}

//! Intra-procedural IR optimizer for generated native executors.
//!
//! Operates purely on [`NativeFunction`]s (plus closed-form fixed-table
//! metadata) and produces an optimized CFG [`OptFunction`] with:
//! - Forward flow-sensitive constant propagation, branch/guard/assert path
//!   refinement, algebraic simplification, intra-block alias & difference
//!   folding, and constant closed-form map tally folding;
//! - Unreachable block pruning and single-predecessor block merging while
//!   preserving exact per-path instruction counts (`ic`);
//! - Exact backward-liveness dead-code elimination, dead-destination division
//!   lowering (`CheckNonZero` / `CheckNe`), and dead output-lane masking;
//! - Sequential single-register branch-chain collapsing into multi-way
//!   `Switch` terminators;
//! - Read-only input promotion (`Val::Arg`) and exact backward-liveness
//!   register compaction on every function;
//! - Dominator-tree join-block layout for structured loop-free emission of
//!   acyclic CFGs.

use crate::native::ClosedForm;
use aiur::bytecode::Binary;
use aiur::native::{NativeFunction, NativeOp};
use std::collections::{BTreeMap, HashSet, VecDeque};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Val {
  Reg(usize),
  Arg(usize),
  /// Canonical field element (`< modulus`).
  Const(u64),
}

#[derive(Clone, Debug)]
pub(crate) enum OptOp {
  Assign {
    dest: usize,
    value: Val,
  },
  Copy {
    dest: Vec<usize>,
    source: Vec<Val>,
  },
  Neg {
    dest: usize,
    source: Val,
  },
  Binary {
    dest: usize,
    operator: Binary,
    left: Val,
    right: Val,
  },
  Div {
    pc: usize,
    dest: usize,
    left: Val,
    right: Val,
  },
  /// Dead-destination division check: fails with `"division by zero"` iff `value == 0`.
  CheckNonZero {
    pc: usize,
    value: Val,
  },
  /// Dead-destination division check on `left - right`: fails iff `left == right`.
  CheckNe {
    pc: usize,
    left: Val,
    right: Val,
  },
  PtrEq {
    dest: usize,
    left: Val,
    right: Val,
  },
  Guard {
    pc: usize,
    tests: Vec<(Val, u64)>,
    message: String,
  },
  Call {
    pc: usize,
    function: usize,
    args: Vec<Val>,
    dest: Vec<Option<usize>>,
  },
  Map {
    pc: usize,
    function: usize,
    args: Vec<Val>,
    dest: Vec<Option<usize>>,
  },
  /// Closed-form map whose arguments are statically known in-range constants.
  BumpTally {
    function: usize,
    row: usize,
  },
  Store {
    pc: usize,
    value: Vec<Val>,
    dest: Option<usize>,
  },
  Load {
    pc: usize,
    pointer: Val,
    dest: Vec<Option<usize>>,
  },
  Hint {
    pc: usize,
    key: Vec<Val>,
    dest: Vec<Option<usize>>,
  },
  Assert {
    pc: usize,
    total_len: usize,
    pairs: Vec<(usize, Val, Val)>,
    message: String,
  },
  Alloc {
    pc: usize,
    values: Vec<Val>,
    dest: Option<usize>,
  },
  Read {
    pc: usize,
    pointer: Val,
    dest: Vec<Option<usize>>,
  },
  Write {
    pc: usize,
    pointer: Val,
    values: Vec<Val>,
  },
  AllocSlice {
    pc: usize,
    init: Vec<Val>,
    len: Val,
    dest: [Option<usize>; 2],
  },
  SliceRead {
    pc: usize,
    slice: [Val; 2],
    index: Val,
    dest: Vec<Option<usize>>,
  },
  SliceWrite {
    pc: usize,
    slice: [Val; 2],
    index: Val,
    values: Vec<Val>,
  },
  SliceSub {
    pc: usize,
    slice: [Val; 2],
    start: Val,
    len: Val,
    dest: [Option<usize>; 2],
  },
}

#[derive(Clone, Debug)]
pub(crate) enum OptTerm {
  Return {
    pc: usize,
    values: Vec<Val>,
  },
  Fail {
    pc: usize,
    message: String,
  },
  EndOfFunction {
    pc: usize,
  },
  Jump {
    target: usize,
  },
  Branch {
    tests: Vec<(Val, u64)>,
    target: usize,
    fallthrough: usize,
  },
  Switch {
    scrutinee: Val,
    /// `(canonical_value, extra_ic, target_block)`
    arms: Vec<(u64, u64, usize)>,
    default_ic: u64,
    default_target: usize,
  },
}

#[derive(Clone, Debug)]
pub(crate) struct OptBlock {
  pub(crate) ic: u64,
  pub(crate) ops: Vec<OptOp>,
  pub(crate) term: OptTerm,
}

#[derive(Clone, Debug)]
pub(crate) struct DomLayout {
  pub(crate) in_edges: Vec<usize>,
  /// For each block `d`, join blocks (`in_edges[j] >= 2`) with `idom[j] == d`,
  /// sorted in topological order.
  pub(crate) joins: Vec<Vec<usize>>,
}

#[derive(Clone, Debug)]
pub(crate) struct OptFunction {
  pub(crate) inputs: usize,
  pub(crate) outputs: usize,
  pub(crate) registers: usize,
  /// `(input_idx, reg_slot)` pairs copied on entry (`r[slot] = a[input_idx]`).
  pub(crate) live_inputs: Vec<(usize, usize)>,
  /// `(reg_slot, canonical_val)` pairs (non-zero) initialized on entry.
  pub(crate) initial: Vec<(usize, u64)>,
  pub(crate) blocks: Vec<OptBlock>,
  pub(crate) dom: Option<DomLayout>,
}

// --- Field arithmetic modulo a prime `m >= 2` ---

#[inline]
fn field_mod(v: u64, m: u64) -> u64 {
  v % m
}

#[inline]
#[allow(clippy::cast_possible_truncation)]
fn field_add(a: u64, b: u64, m: u64) -> u64 {
  ((u128::from(a) + u128::from(b)) % u128::from(m)) as u64
}

#[inline]
fn field_sub(a: u64, b: u64, m: u64) -> u64 {
  if a >= b { a - b } else { m - (b - a) }
}

#[inline]
fn field_neg(a: u64, m: u64) -> u64 {
  if a == 0 { 0 } else { m - a }
}

#[inline]
#[allow(clippy::cast_possible_truncation)]
fn field_mul(a: u64, b: u64, m: u64) -> u64 {
  ((u128::from(a) * u128::from(b)) % u128::from(m)) as u64
}

#[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
fn field_inv(a: u64, m: u64) -> Option<u64> {
  if a == 0 {
    return None;
  }
  let (mut t, mut new_t) = (0i128, 1i128);
  let (mut r, mut new_r) = (i128::from(m), i128::from(a));
  while new_r != 0 {
    let q = r / new_r;
    (t, new_t) = (new_t, t - q * new_t);
    (r, new_r) = (new_r, r - q * new_r);
  }
  if r != 1 {
    return None;
  }
  if t < 0 {
    t += i128::from(m);
  }
  Some(t as u64)
}

// --- CFG helpers ---

fn term_succs(term: &OptTerm, out: &mut Vec<usize>) {
  out.clear();
  match term {
    OptTerm::Return { .. }
    | OptTerm::Fail { .. }
    | OptTerm::EndOfFunction { .. } => {},
    OptTerm::Jump { target } => out.push(*target),
    OptTerm::Branch { target, fallthrough, .. } => {
      out.push(*fallthrough);
      out.push(*target);
    },
    OptTerm::Switch { arms, default_target, .. } => {
      for &(_, _, tgt) in arms {
        out.push(tgt);
      }
      out.push(*default_target);
    },
  }
}

fn op_reads_regs(op: &OptOp, out: &mut Vec<usize>) {
  out.clear();
  let mut push_val = |v: Val| {
    if let Val::Reg(r) = v {
      out.push(r);
    }
  };
  match op {
    OptOp::Assign { value, .. } | OptOp::CheckNonZero { value, .. } => {
      push_val(*value);
    },
    OptOp::Copy { source, .. } => {
      for &v in source {
        push_val(v);
      }
    },
    OptOp::Neg { source, .. } => push_val(*source),
    OptOp::Binary { left, right, .. }
    | OptOp::Div { left, right, .. }
    | OptOp::CheckNe { left, right, .. }
    | OptOp::PtrEq { left, right, .. } => {
      push_val(*left);
      push_val(*right);
    },
    OptOp::Guard { tests, .. } => {
      for &(v, _) in tests {
        push_val(v);
      }
    },
    OptOp::Call { args, .. } | OptOp::Map { args, .. } => {
      for &v in args {
        push_val(v);
      }
    },
    OptOp::BumpTally { .. } => {},
    OptOp::Store { value, .. } => {
      for &v in value {
        push_val(v);
      }
    },
    OptOp::Load { pointer, .. } | OptOp::Read { pointer, .. } => {
      push_val(*pointer);
    },
    OptOp::Hint { key, .. } => {
      for &v in key {
        push_val(v);
      }
    },
    OptOp::Assert { pairs, .. } => {
      for &(_, l, r) in pairs {
        push_val(l);
        push_val(r);
      }
    },
    OptOp::Alloc { values, .. } => {
      for &v in values {
        push_val(v);
      }
    },
    OptOp::Write { pointer, values, .. } => {
      push_val(*pointer);
      for &v in values {
        push_val(v);
      }
    },
    OptOp::AllocSlice { init, len, .. } => {
      for &v in init {
        push_val(v);
      }
      push_val(*len);
    },
    OptOp::SliceRead { slice, index, .. } => {
      push_val(slice[0]);
      push_val(slice[1]);
      push_val(*index);
    },
    OptOp::SliceWrite { slice, index, values, .. } => {
      push_val(slice[0]);
      push_val(slice[1]);
      push_val(*index);
      for &v in values {
        push_val(v);
      }
    },
    OptOp::SliceSub { slice, start, len, .. } => {
      push_val(slice[0]);
      push_val(slice[1]);
      push_val(*start);
      push_val(*len);
    },
  }
}

fn term_reads_regs(term: &OptTerm, out: &mut Vec<usize>) {
  out.clear();
  let mut push_val = |v: Val| {
    if let Val::Reg(r) = v {
      out.push(r);
    }
  };
  match term {
    OptTerm::Return { values, .. } => {
      for &v in values {
        push_val(v);
      }
    },
    OptTerm::Branch { tests, .. } => {
      for &(v, _) in tests {
        push_val(v);
      }
    },
    OptTerm::Switch { scrutinee, .. } => push_val(*scrutinee),
    OptTerm::Fail { .. }
    | OptTerm::EndOfFunction { .. }
    | OptTerm::Jump { .. } => {},
  }
}

fn op_writes_regs(op: &OptOp, out: &mut Vec<usize>) {
  out.clear();
  match op {
    OptOp::Assign { dest, .. }
    | OptOp::Neg { dest, .. }
    | OptOp::Binary { dest, .. }
    | OptOp::Div { dest, .. }
    | OptOp::PtrEq { dest, .. } => out.push(*dest),
    OptOp::Copy { dest, .. } => out.extend_from_slice(dest),
    OptOp::Call { dest, .. }
    | OptOp::Map { dest, .. }
    | OptOp::Load { dest, .. }
    | OptOp::Hint { dest, .. }
    | OptOp::Read { dest, .. }
    | OptOp::SliceRead { dest, .. } => {
      for d in dest.iter().flatten() {
        out.push(*d);
      }
    },
    OptOp::AllocSlice { dest, .. } | OptOp::SliceSub { dest, .. } => {
      for d in dest.iter().flatten() {
        out.push(*d);
      }
    },
    OptOp::Store { dest, .. } | OptOp::Alloc { dest, .. } => {
      if let Some(d) = *dest {
        out.push(d);
      }
    },
    OptOp::CheckNonZero { .. }
    | OptOp::CheckNe { .. }
    | OptOp::Guard { .. }
    | OptOp::BumpTally { .. }
    | OptOp::Assert { .. }
    | OptOp::Write { .. }
    | OptOp::SliceWrite { .. } => {},
  }
}

/// Build initial `OptBlock` CFG from `f.entries`.
fn build_initial_blocks(f: &NativeFunction, modulus: u64) -> Vec<OptBlock> {
  let entries = &f.entries;
  if entries.is_empty() {
    return Vec::new();
  }

  let mut preds = vec![0usize; entries.len()];
  let mut targets = vec![false; entries.len()];
  let mut after_branch = vec![false; entries.len()];
  for e in entries {
    if let Some(n) = e.next {
      preds[n] += 1;
    }
    match &e.op {
      NativeOp::Branch { target, .. } => {
        preds[*target] += 1;
        targets[*target] = true;
        if let Some(n) = e.next {
          after_branch[n] = true;
        }
      },
      NativeOp::Jump { target } => {
        preds[*target] += 1;
        targets[*target] = true;
      },
      _ => {},
    }
  }
  let is_leader =
    |i: usize| i == 0 || targets[i] || after_branch[i] || preds[i] != 1;

  let mut entry_to_block = vec![usize::MAX; entries.len()];
  let mut raw_seqs: Vec<Vec<usize>> = Vec::new();
  for start in (0..entries.len()).filter(|&i| is_leader(i)) {
    let bid = raw_seqs.len();
    let mut seq = Vec::new();
    let mut i = start;
    loop {
      entry_to_block[i] = bid;
      seq.push(i);
      let e = &entries[i];
      if matches!(
        e.op,
        NativeOp::Branch { .. }
          | NativeOp::Jump { .. }
          | NativeOp::Return { .. }
          | NativeOp::Fail { .. }
      ) {
        break;
      }
      match e.next {
        Some(n) if !is_leader(n) => i = n,
        _ => break,
      }
    }
    raw_seqs.push(seq);
  }

  let mut blocks: Vec<OptBlock> = Vec::with_capacity(raw_seqs.len());
  let mut extra_blocks: Vec<OptBlock> = Vec::new();
  let base_extra = raw_seqs.len();

  for seq in &raw_seqs {
    let mut ic = 0u64;
    let mut ops = Vec::with_capacity(seq.len());
    let mut term = None;
    for &idx in seq {
      let e = &entries[idx];
      ic += e.instructions;
      let pc = e.pc;
      match &e.op {
        NativeOp::Literal { dest, value } => {
          ops.push(OptOp::Assign {
            dest: *dest,
            value: Val::Const(field_mod(*value, modulus)),
          });
        },
        NativeOp::Copy { dest, source } => {
          if let ([d], [s]) = (dest.as_slice(), source.as_slice()) {
            ops.push(OptOp::Assign { dest: *d, value: Val::Reg(*s) });
          } else {
            ops.push(OptOp::Copy {
              dest: dest.clone(),
              source: source.iter().map(|&r| Val::Reg(r)).collect(),
            });
          }
        },
        NativeOp::Neg { dest, source } => {
          ops.push(OptOp::Neg { dest: *dest, source: Val::Reg(*source) });
        },
        NativeOp::Binary { dest, operator, left, right } => {
          if matches!(operator, Binary::Div) {
            ops.push(OptOp::Div {
              pc,
              dest: *dest,
              left: Val::Reg(*left),
              right: Val::Reg(*right),
            });
          } else {
            ops.push(OptOp::Binary {
              dest: *dest,
              operator: *operator,
              left: Val::Reg(*left),
              right: Val::Reg(*right),
            });
          }
        },
        NativeOp::PtrEq { dest, left, right } => {
          ops.push(OptOp::PtrEq {
            dest: *dest,
            left: Val::Reg(*left),
            right: Val::Reg(*right),
          });
        },
        NativeOp::Alloc { values, dest } => {
          ops.push(OptOp::Alloc {
            pc,
            values: values.iter().map(|&r| Val::Reg(r)).collect(),
            dest: Some(*dest),
          });
        },
        NativeOp::Read { pointer, dest } => {
          ops.push(OptOp::Read {
            pc,
            pointer: Val::Reg(*pointer),
            dest: dest.iter().map(|&d| Some(d)).collect(),
          });
        },
        NativeOp::Write { pointer, values } => {
          ops.push(OptOp::Write {
            pc,
            pointer: Val::Reg(*pointer),
            values: values.iter().map(|&r| Val::Reg(r)).collect(),
          });
        },
        NativeOp::AllocSlice { init, len, dest } => {
          ops.push(OptOp::AllocSlice {
            pc,
            init: init.iter().map(|&r| Val::Reg(r)).collect(),
            len: Val::Reg(*len),
            dest: [Some(dest[0]), Some(dest[1])],
          });
        },
        NativeOp::SliceLen { slice, dest } => {
          ops.push(OptOp::Assign { dest: *dest, value: Val::Reg(slice[1]) });
        },
        NativeOp::SliceRead { slice, index, dest } => {
          ops.push(OptOp::SliceRead {
            pc,
            slice: [Val::Reg(slice[0]), Val::Reg(slice[1])],
            index: Val::Reg(*index),
            dest: dest.iter().map(|&d| Some(d)).collect(),
          });
        },
        NativeOp::SliceWrite { slice, index, values } => {
          ops.push(OptOp::SliceWrite {
            pc,
            slice: [Val::Reg(slice[0]), Val::Reg(slice[1])],
            index: Val::Reg(*index),
            values: values.iter().map(|&r| Val::Reg(r)).collect(),
          });
        },
        NativeOp::SliceSub { slice, start, len, dest } => {
          ops.push(OptOp::SliceSub {
            pc,
            slice: [Val::Reg(slice[0]), Val::Reg(slice[1])],
            start: Val::Reg(*start),
            len: Val::Reg(*len),
            dest: [Some(dest[0]), Some(dest[1])],
          });
        },
        NativeOp::Guard { tests, message } => {
          if !tests.is_empty() {
            ops.push(OptOp::Guard {
              pc,
              tests: tests
                .iter()
                .map(|&(r, v)| (Val::Reg(r), field_mod(v, modulus)))
                .collect(),
              message: message.clone(),
            });
          }
        },
        NativeOp::Call { function, args, dest } => {
          ops.push(OptOp::Call {
            pc,
            function: *function,
            args: args.iter().map(|&r| Val::Reg(r)).collect(),
            dest: dest.iter().map(|&d| Some(d)).collect(),
          });
        },
        NativeOp::Map { function, args, dest } => {
          ops.push(OptOp::Map {
            pc,
            function: *function,
            args: args.iter().map(|&r| Val::Reg(r)).collect(),
            dest: dest.iter().map(|&d| Some(d)).collect(),
          });
        },
        NativeOp::Store { value, dest } => {
          ops.push(OptOp::Store {
            pc,
            value: value.iter().map(|&r| Val::Reg(r)).collect(),
            dest: Some(*dest),
          });
        },
        NativeOp::Load { pointer, dest } => {
          ops.push(OptOp::Load {
            pc,
            pointer: Val::Reg(*pointer),
            dest: dest.iter().map(|&d| Some(d)).collect(),
          });
        },
        NativeOp::Hint { key, dest } => {
          ops.push(OptOp::Hint {
            pc,
            key: key.iter().map(|&r| Val::Reg(r)).collect(),
            dest: dest.iter().map(|&d| Some(d)).collect(),
          });
        },
        NativeOp::Assert { left, right, message } => {
          if !left.is_empty() {
            let pairs = left
              .iter()
              .zip(right)
              .enumerate()
              .map(|(i, (&l, &r))| (i, Val::Reg(l), Val::Reg(r)))
              .collect();
            ops.push(OptOp::Assert {
              pc,
              total_len: left.len(),
              pairs,
              message: message.clone(),
            });
          }
        },
        NativeOp::Nop => {},
        NativeOp::Return { values } => {
          term = Some(OptTerm::Return {
            pc,
            values: values.iter().map(|&r| Val::Reg(r)).collect(),
          });
        },
        NativeOp::Fail { message } => {
          term = Some(OptTerm::Fail { pc, message: message.clone() });
        },
        NativeOp::Jump { target } => {
          term = Some(OptTerm::Jump { target: entry_to_block[*target] });
        },
        NativeOp::Branch { tests, target } => {
          let fallthrough = match e.next {
            Some(n) => entry_to_block[n],
            None => {
              let id = base_extra + extra_blocks.len();
              extra_blocks.push(OptBlock {
                ic: 0,
                ops: Vec::new(),
                term: OptTerm::EndOfFunction { pc },
              });
              id
            },
          };
          term = Some(OptTerm::Branch {
            tests: tests
              .iter()
              .map(|&(r, v)| (Val::Reg(r), field_mod(v, modulus)))
              .collect(),
            target: entry_to_block[*target],
            fallthrough,
          });
        },
      }
    }
    let last = &entries[*seq.last().unwrap()];
    let term = term.unwrap_or_else(|| match last.next {
      Some(n) => OptTerm::Jump { target: entry_to_block[n] },
      None => OptTerm::EndOfFunction { pc: last.pc },
    });
    blocks.push(OptBlock { ic, ops, term });
  }
  blocks.extend(extra_blocks);
  blocks
}

/// Topological sort (Kahn's algorithm) starting from all blocks; returns `Some(topo)`
/// if acyclic, `None` if cyclic.
fn topo_order(blocks: &[OptBlock]) -> Option<Vec<usize>> {
  let nb = blocks.len();
  if nb == 0 {
    return Some(Vec::new());
  }
  let mut indeg = vec![0usize; nb];
  let mut succs = Vec::new();
  for b in blocks {
    term_succs(&b.term, &mut succs);
    for &s in &succs {
      indeg[s] += 1;
    }
  }
  let mut q = VecDeque::new();
  for (i, &d) in indeg.iter().enumerate() {
    if d == 0 {
      q.push_back(i);
    }
  }
  let mut order = Vec::with_capacity(nb);
  while let Some(u) = q.pop_front() {
    order.push(u);
    term_succs(&blocks[u].term, &mut succs);
    for &s in &succs {
      indeg[s] -= 1;
      if indeg[s] == 0 {
        q.push_back(s);
      }
    }
  }
  (order.len() == nb).then_some(order)
}

/// Prune unreachable blocks and renumber densely (`0` stays `0`).
fn prune_unreachable(blocks: &mut Vec<OptBlock>) -> bool {
  let nb = blocks.len();
  if nb == 0 {
    return false;
  }
  let mut visited = vec![false; nb];
  let mut stack = vec![0usize];
  visited[0] = true;
  let mut succs = Vec::new();
  while let Some(u) = stack.pop() {
    term_succs(&blocks[u].term, &mut succs);
    for &s in &succs {
      if !visited[s] {
        visited[s] = true;
        stack.push(s);
      }
    }
  }
  let reachable_count = visited.iter().filter(|&&v| v).count();
  if reachable_count == nb {
    return false;
  }
  let mut remap = vec![usize::MAX; nb];
  let mut new_blocks = Vec::with_capacity(reachable_count);
  for (old_id, keep) in visited.into_iter().enumerate() {
    if keep {
      remap[old_id] = new_blocks.len();
      new_blocks.push(std::mem::replace(
        &mut blocks[old_id],
        OptBlock {
          ic: 0,
          ops: Vec::new(),
          term: OptTerm::EndOfFunction { pc: 0 },
        },
      ));
    }
  }
  for b in &mut new_blocks {
    remap_term_targets(&mut b.term, &remap);
  }
  *blocks = new_blocks;
  true
}

fn remap_term_targets(term: &mut OptTerm, remap: &[usize]) {
  match term {
    OptTerm::Jump { target } => *target = remap[*target],
    OptTerm::Branch { target, fallthrough, .. } => {
      *target = remap[*target];
      *fallthrough = remap[*fallthrough];
    },
    OptTerm::Switch { arms, default_target, .. } => {
      for arm in arms {
        arm.2 = remap[arm.2];
      }
      *default_target = remap[*default_target];
    },
    OptTerm::Return { .. }
    | OptTerm::Fail { .. }
    | OptTerm::EndOfFunction { .. } => {},
  }
}

/// Forward lattice value for a virtual register at a program point.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ConstLat {
  Const(u64),
  Top,
}

impl ConstLat {
  #[inline]
  fn join(self, other: Self) -> Self {
    match (self, other) {
      (Self::Const(a), Self::Const(b)) if a == b => Self::Const(a),
      _ => Self::Top,
    }
  }
}

/// Intra-block O(1) generation-stamped alias & difference tracker.
struct LocalTracker {
  ver: Vec<u32>,
  alias: Vec<Option<(usize, u32)>>,
  diff: Vec<Option<(Val, u32, Val, u32)>>,
  dirty: Vec<usize>,
}

impl LocalTracker {
  fn new(num_regs: usize) -> Self {
    Self {
      ver: vec![0; num_regs],
      alias: vec![None; num_regs],
      diff: vec![None; num_regs],
      dirty: Vec::new(),
    }
  }

  fn reset(&mut self) {
    for r in self.dirty.drain(..) {
      self.alias[r] = None;
      self.diff[r] = None;
    }
  }

  #[inline]
  fn touch(&mut self, r: usize) {
    if self.alias[r].is_none() && self.diff[r].is_none() {
      self.dirty.push(r);
    }
  }

  #[inline]
  fn kill(&mut self, r: usize) {
    self.ver[r] = self.ver[r].wrapping_add(1);
    self.alias[r] = None;
    self.diff[r] = None;
  }

  #[inline]
  fn resolve_val(&self, v: Val, state: &[ConstLat]) -> Val {
    match v {
      Val::Reg(mut r) => {
        if let ConstLat::Const(c) = state[r] {
          return Val::Const(c);
        }
        // Follow valid alias chain (bounded to avoid any pathological chain).
        for _ in 0..8 {
          if let Some((src, src_ver)) = self.alias[r]
            && self.ver[src] == src_ver
          {
            r = src;
            if let ConstLat::Const(c) = state[r] {
              return Val::Const(c);
            }
          } else {
            break;
          }
        }
        Val::Reg(r)
      },
      other => other,
    }
  }

  #[inline]
  fn set_alias(&mut self, dest: usize, src: usize) {
    if dest != src {
      self.touch(dest);
      self.alias[dest] = Some((src, self.ver[src]));
    }
  }

  #[inline]
  fn set_diff(&mut self, dest: usize, a: Val, b: Val) {
    if matches!(a, Val::Reg(r) if r == dest)
      || matches!(b, Val::Reg(r) if r == dest)
    {
      return;
    }
    let ga = match a {
      Val::Reg(r) => self.ver[r],
      _ => 0,
    };
    let gb = match b {
      Val::Reg(r) => self.ver[r],
      _ => 0,
    };
    self.touch(dest);
    self.diff[dest] = Some((a, ga, b, gb));
  }

  #[inline]
  fn get_diff(&self, r: usize) -> Option<(Val, Val)> {
    let (a, ga, b, gb) = self.diff[r]?;
    if let Val::Reg(ra) = a
      && self.ver[ra] != ga
    {
      return None;
    }
    if let Val::Reg(rb) = b
      && self.ver[rb] != gb
    {
      return None;
    }
    Some((a, b))
  }
}

/// Evaluate & simplify a list of equality tests `[(val, expected_canon)]`.
/// Returns `Ok(simplified_tests)` (empty means unconditionally true), or
/// `Err(())` if unconditionally false.
fn simplify_tests(
  tests: &[(Val, u64)],
  state: &[ConstLat],
  local: &LocalTracker,
  modulus: u64,
) -> Result<Vec<(Val, u64)>, ()> {
  let mut out: Vec<(Val, u64)> = Vec::with_capacity(tests.len());
  for &(raw_val, raw_expected) in tests {
    let mut val = local.resolve_val(raw_val, state);
    let mut expected = field_mod(raw_expected, modulus);

    // Peel `r = x - k` / `r = k - x` differences when testing `r == expected`.
    for _ in 0..4 {
      let Val::Reg(r) = val else { break };
      let Some((a, b)) = local.get_diff(r) else { break };
      match (a, b) {
        (Val::Reg(x), Val::Const(k)) => {
          val = local.resolve_val(Val::Reg(x), state);
          expected = field_add(k, expected, modulus);
        },
        (Val::Const(k), Val::Reg(x)) => {
          val = local.resolve_val(Val::Reg(x), state);
          expected = field_sub(k, expected, modulus);
        },
        _ => break,
      }
    }

    match val {
      Val::Const(c) => {
        if c != expected {
          return Err(());
        }
      },
      Val::Reg(_) | Val::Arg(_) => {
        // Check for duplicate or contradictory tests on the same value.
        if let Some(&(_, prev)) = out.iter().find(|&&(v, _)| v == val) {
          if prev != expected {
            return Err(());
          }
        } else {
          out.push((val, expected));
        }
      },
    }
  }
  Ok(out)
}

/// Execute one block symbolically on `state` (mutating `state` to the block's
/// exit state), optionally producing rewritten `OptBlock`.
/// Returns the outgoing edges `(target_bb, edge_state)` that are feasible.
#[allow(clippy::too_many_arguments)]
fn eval_block(
  block: &OptBlock,
  state: &mut [ConstLat],
  local: &mut LocalTracker,
  modulus: u64,
  functions: usize,
  closed: &[Option<ClosedForm>],
  rewritten_out: Option<&mut OptBlock>,
) -> Vec<(usize, Vec<ConstLat>)> {
  local.reset();
  let mut new_ops = if rewritten_out.is_some() {
    Vec::with_capacity(block.ops.len())
  } else {
    Vec::new()
  };
  let mut early_term: Option<OptTerm> = None;

  for op in &block.ops {
    match op {
      OptOp::Assign { dest, value } => {
        let v = local.resolve_val(*value, state);
        local.kill(*dest);
        match v {
          Val::Const(c) => state[*dest] = ConstLat::Const(c),
          Val::Reg(src) => {
            state[*dest] = state[src];
            local.set_alias(*dest, src);
          },
          Val::Arg(_) => state[*dest] = ConstLat::Top,
        }
        if rewritten_out.is_some() {
          new_ops.push(OptOp::Assign { dest: *dest, value: v });
        }
      },
      OptOp::Copy { dest, source } => {
        let resolved: Vec<Val> =
          source.iter().map(|&v| local.resolve_val(v, state)).collect();
        let src_states: Vec<ConstLat> = resolved
          .iter()
          .map(|&v| match v {
            Val::Const(c) => ConstLat::Const(c),
            Val::Reg(r) => state[r],
            Val::Arg(_) => ConstLat::Top,
          })
          .collect();
        // Record pre-write generations so aliases remain valid unless overwritten.
        let src_vers: Vec<Option<(usize, u32)>> = resolved
          .iter()
          .map(|&v| match v {
            Val::Reg(r) => Some((r, local.ver[r])),
            _ => None,
          })
          .collect();
        for (&d, &st) in dest.iter().zip(&src_states) {
          local.kill(d);
          state[d] = st;
        }
        for (&d, &sg) in dest.iter().zip(&src_vers) {
          if let Some((src, g)) = sg
            && d != src
            && local.ver[src] == g
          {
            local.touch(d);
            local.alias[d] = Some((src, g));
          } else {
            local.alias[d] = None;
          }
        }
        if rewritten_out.is_some() {
          new_ops.push(OptOp::Copy { dest: dest.clone(), source: resolved });
        }
      },
      OptOp::Neg { dest, source } => {
        let s = local.resolve_val(*source, state);
        local.kill(*dest);
        match s {
          Val::Const(c) => {
            let res = field_neg(c, modulus);
            state[*dest] = ConstLat::Const(res);
            if rewritten_out.is_some() {
              new_ops
                .push(OptOp::Assign { dest: *dest, value: Val::Const(res) });
            }
          },
          _ => {
            state[*dest] = ConstLat::Top;
            local.set_diff(*dest, Val::Const(0), s);
            if rewritten_out.is_some() {
              new_ops.push(OptOp::Neg { dest: *dest, source: s });
            }
          },
        }
      },
      OptOp::Binary { dest, operator, left, right } => {
        let l = local.resolve_val(*left, state);
        let r = local.resolve_val(*right, state);
        local.kill(*dest);
        match (operator, l, r) {
          (Binary::Add, Val::Const(a), Val::Const(b)) => {
            let res = field_add(a, b, modulus);
            state[*dest] = ConstLat::Const(res);
            if rewritten_out.is_some() {
              new_ops
                .push(OptOp::Assign { dest: *dest, value: Val::Const(res) });
            }
          },
          (Binary::Add, x, Val::Const(0)) | (Binary::Add, Val::Const(0), x) => {
            state[*dest] = match x {
              Val::Const(c) => ConstLat::Const(c),
              Val::Reg(rx) => {
                local.set_alias(*dest, rx);
                state[rx]
              },
              Val::Arg(_) => ConstLat::Top,
            };
            if rewritten_out.is_some() {
              new_ops.push(OptOp::Assign { dest: *dest, value: x });
            }
          },
          (Binary::Add, Val::Reg(rx), Val::Const(k))
          | (Binary::Add, Val::Const(k), Val::Reg(rx)) => {
            state[*dest] = ConstLat::Top;
            local.set_diff(
              *dest,
              Val::Reg(rx),
              Val::Const(field_neg(k, modulus)),
            );
            if rewritten_out.is_some() {
              new_ops.push(OptOp::Binary {
                dest: *dest,
                operator: Binary::Add,
                left: Val::Reg(rx),
                right: Val::Const(k),
              });
            }
          },
          (Binary::Sub, Val::Const(a), Val::Const(b)) => {
            let res = field_sub(a, b, modulus);
            state[*dest] = ConstLat::Const(res);
            if rewritten_out.is_some() {
              new_ops
                .push(OptOp::Assign { dest: *dest, value: Val::Const(res) });
            }
          },
          (Binary::Sub, x, y) if x == y => {
            state[*dest] = ConstLat::Const(0);
            if rewritten_out.is_some() {
              new_ops.push(OptOp::Assign { dest: *dest, value: Val::Const(0) });
            }
          },
          (Binary::Sub, x, Val::Const(0)) => {
            state[*dest] = match x {
              Val::Const(c) => ConstLat::Const(c),
              Val::Reg(rx) => {
                local.set_alias(*dest, rx);
                state[rx]
              },
              Val::Arg(_) => ConstLat::Top,
            };
            if rewritten_out.is_some() {
              new_ops.push(OptOp::Assign { dest: *dest, value: x });
            }
          },
          (Binary::Sub, Val::Const(0), x) => {
            state[*dest] = ConstLat::Top;
            local.set_diff(*dest, Val::Const(0), x);
            if rewritten_out.is_some() {
              new_ops.push(OptOp::Neg { dest: *dest, source: x });
            }
          },
          (Binary::Sub, a, b) => {
            state[*dest] = ConstLat::Top;
            local.set_diff(*dest, a, b);
            if rewritten_out.is_some() {
              new_ops.push(OptOp::Binary {
                dest: *dest,
                operator: Binary::Sub,
                left: a,
                right: b,
              });
            }
          },
          (Binary::Mul, Val::Const(a), Val::Const(b)) => {
            let res = field_mul(a, b, modulus);
            state[*dest] = ConstLat::Const(res);
            if rewritten_out.is_some() {
              new_ops
                .push(OptOp::Assign { dest: *dest, value: Val::Const(res) });
            }
          },
          (Binary::Mul, _, Val::Const(0)) | (Binary::Mul, Val::Const(0), _) => {
            state[*dest] = ConstLat::Const(0);
            if rewritten_out.is_some() {
              new_ops.push(OptOp::Assign { dest: *dest, value: Val::Const(0) });
            }
          },
          (Binary::Mul, x, Val::Const(1)) | (Binary::Mul, Val::Const(1), x) => {
            state[*dest] = match x {
              Val::Const(c) => ConstLat::Const(c),
              Val::Reg(rx) => {
                local.set_alias(*dest, rx);
                state[rx]
              },
              Val::Arg(_) => ConstLat::Top,
            };
            if rewritten_out.is_some() {
              new_ops.push(OptOp::Assign { dest: *dest, value: x });
            }
          },
          (Binary::Mul, x, Val::Const(k)) | (Binary::Mul, Val::Const(k), x)
            if k == modulus - 1 =>
          {
            state[*dest] = ConstLat::Top;
            local.set_diff(*dest, Val::Const(0), x);
            if rewritten_out.is_some() {
              new_ops.push(OptOp::Neg { dest: *dest, source: x });
            }
          },
          (_, a, b) => {
            state[*dest] = ConstLat::Top;
            if rewritten_out.is_some() {
              new_ops.push(OptOp::Binary {
                dest: *dest,
                operator: *operator,
                left: a,
                right: b,
              });
            }
          },
        }
      },
      OptOp::Div { pc, dest, left, right } => {
        let l = local.resolve_val(*left, state);
        let r = local.resolve_val(*right, state);
        match (l, r) {
          (_, Val::Const(0)) => {
            early_term = Some(OptTerm::Fail {
              pc: *pc,
              message: "division by zero".into(),
            });
            break;
          },
          (Val::Const(a), Val::Const(b)) => {
            local.kill(*dest);
            if let Some(inv) = field_inv(b, modulus) {
              let res = field_mul(a, inv, modulus);
              state[*dest] = ConstLat::Const(res);
              if rewritten_out.is_some() {
                new_ops
                  .push(OptOp::Assign { dest: *dest, value: Val::Const(res) });
              }
            } else {
              state[*dest] = ConstLat::Top;
              if rewritten_out.is_some() {
                new_ops.push(OptOp::Div {
                  pc: *pc,
                  dest: *dest,
                  left: l,
                  right: r,
                });
              }
            }
          },
          (x, Val::Const(1)) => {
            local.kill(*dest);
            state[*dest] = match x {
              Val::Const(c) => ConstLat::Const(c),
              Val::Reg(rx) => {
                local.set_alias(*dest, rx);
                state[rx]
              },
              Val::Arg(_) => ConstLat::Top,
            };
            if rewritten_out.is_some() {
              new_ops.push(OptOp::Assign { dest: *dest, value: x });
            }
          },
          (x, Val::Const(b)) => {
            local.kill(*dest);
            if let Some(inv) = field_inv(b, modulus) {
              state[*dest] = ConstLat::Top;
              if rewritten_out.is_some() {
                new_ops.push(OptOp::Binary {
                  dest: *dest,
                  operator: Binary::Mul,
                  left: x,
                  right: Val::Const(inv),
                });
              }
            } else {
              state[*dest] = ConstLat::Top;
              if rewritten_out.is_some() {
                new_ops.push(OptOp::Div {
                  pc: *pc,
                  dest: *dest,
                  left: x,
                  right: r,
                });
              }
            }
          },
          (Val::Const(0), r_dyn) => {
            local.kill(*dest);
            state[*dest] = ConstLat::Const(0);
            if rewritten_out.is_some() {
              new_ops.push(OptOp::CheckNonZero { pc: *pc, value: r_dyn });
              new_ops.push(OptOp::Assign { dest: *dest, value: Val::Const(0) });
            }
          },
          (a, b) => {
            local.kill(*dest);
            state[*dest] = ConstLat::Top;
            if rewritten_out.is_some() {
              new_ops.push(OptOp::Div {
                pc: *pc,
                dest: *dest,
                left: a,
                right: b,
              });
            }
          },
        }
      },
      OptOp::CheckNonZero { pc, value } => {
        let v = local.resolve_val(*value, state);
        match v {
          Val::Const(0) => {
            early_term = Some(OptTerm::Fail {
              pc: *pc,
              message: "division by zero".into(),
            });
            break;
          },
          Val::Const(_) => {},
          Val::Reg(_) | Val::Arg(_) => {
            if rewritten_out.is_some() {
              new_ops.push(OptOp::CheckNonZero { pc: *pc, value: v });
            }
          },
        }
      },
      OptOp::CheckNe { pc, left, right } => {
        let l = local.resolve_val(*left, state);
        let r = local.resolve_val(*right, state);
        if l == r {
          early_term =
            Some(OptTerm::Fail { pc: *pc, message: "division by zero".into() });
          break;
        }
        if matches!((l, r), (Val::Const(_), Val::Const(_))) {
          // Unequal constants: always passes.
        } else if rewritten_out.is_some() {
          new_ops.push(OptOp::CheckNe { pc: *pc, left: l, right: r });
        }
      },
      OptOp::PtrEq { dest, left, right } => {
        let l = local.resolve_val(*left, state);
        let r = local.resolve_val(*right, state);
        local.kill(*dest);
        match (l, r) {
          (a, b) if a == b => {
            state[*dest] = ConstLat::Const(1);
            if rewritten_out.is_some() {
              new_ops.push(OptOp::Assign { dest: *dest, value: Val::Const(1) });
            }
          },
          (Val::Const(_), Val::Const(_)) => {
            state[*dest] = ConstLat::Const(0);
            if rewritten_out.is_some() {
              new_ops.push(OptOp::Assign { dest: *dest, value: Val::Const(0) });
            }
          },
          _ => {
            state[*dest] = ConstLat::Top;
            if rewritten_out.is_some() {
              new_ops.push(OptOp::PtrEq { dest: *dest, left: l, right: r });
            }
          },
        }
      },
      OptOp::Guard { pc, tests, message } => {
        match simplify_tests(tests, state, local, modulus) {
          Err(()) => {
            early_term =
              Some(OptTerm::Fail { pc: *pc, message: message.clone() });
            break;
          },
          Ok(simp) => {
            if !simp.is_empty() {
              for &(v, c) in &simp {
                if let Val::Reg(r) = v {
                  state[r] = ConstLat::Const(c);
                }
              }
              if rewritten_out.is_some() {
                new_ops.push(OptOp::Guard {
                  pc: *pc,
                  tests: simp,
                  message: message.clone(),
                });
              }
            }
          },
        }
      },
      OptOp::Call { pc, function, args, dest } => {
        let resolved: Vec<Val> =
          args.iter().map(|&v| local.resolve_val(v, state)).collect();
        for d in dest.iter().flatten() {
          local.kill(*d);
          state[*d] = ConstLat::Top;
        }
        if rewritten_out.is_some() {
          new_ops.push(OptOp::Call {
            pc: *pc,
            function: *function,
            args: resolved,
            dest: dest.clone(),
          });
        }
      },
      OptOp::Map { pc, function, args, dest } => {
        let resolved: Vec<Val> =
          args.iter().map(|&v| local.resolve_val(v, state)).collect();
        // Constant-fold closed-form fixed-table maps whose inputs are in-range
        // constants, keeping the exact tally bump.
        if let Some(form) = (*function)
          .checked_sub(functions)
          .and_then(|idx| closed.get(idx)?.as_ref())
          && resolved.len() == form.radix.len()
          && resolved
            .iter()
            .zip(&form.radix)
            .all(|(&v, &d)| matches!(v, Val::Const(c) if c < d))
        {
          let a = match resolved[0] {
            Val::Const(c) => c,
            _ => unreachable!(),
          };
          let b = match resolved.get(1) {
            Some(&Val::Const(c)) => c,
            _ => 0,
          };
          let row_u64 =
            if form.radix.len() == 2 { a * form.radix[1] + b } else { a };
          #[allow(clippy::cast_possible_truncation)]
          let row = row_u64 as usize;
          if rewritten_out.is_some() {
            new_ops.push(OptOp::BumpTally { function: *function, row });
          }
          for (d_opt, &eval_fn) in dest.iter().zip(&form.eval_fns) {
            let out_val = field_mod(eval_fn(a, b), modulus);
            if let Some(d) = *d_opt {
              local.kill(d);
              state[d] = ConstLat::Const(out_val);
              if rewritten_out.is_some() {
                new_ops
                  .push(OptOp::Assign { dest: d, value: Val::Const(out_val) });
              }
            }
          }
        } else {
          for d in dest.iter().flatten() {
            local.kill(*d);
            state[*d] = ConstLat::Top;
          }
          if rewritten_out.is_some() {
            new_ops.push(OptOp::Map {
              pc: *pc,
              function: *function,
              args: resolved,
              dest: dest.clone(),
            });
          }
        }
      },
      OptOp::BumpTally { function, row } => {
        if rewritten_out.is_some() {
          new_ops.push(OptOp::BumpTally { function: *function, row: *row });
        }
      },
      OptOp::Store { pc, value, dest } => {
        let resolved: Vec<Val> =
          value.iter().map(|&v| local.resolve_val(v, state)).collect();
        if let Some(d) = *dest {
          local.kill(d);
          state[d] = ConstLat::Top;
        }
        if rewritten_out.is_some() {
          new_ops.push(OptOp::Store { pc: *pc, value: resolved, dest: *dest });
        }
      },
      OptOp::Load { pc, pointer, dest } => {
        let ptr = local.resolve_val(*pointer, state);
        for d in dest.iter().flatten() {
          local.kill(*d);
          state[*d] = ConstLat::Top;
        }
        if rewritten_out.is_some() {
          new_ops.push(OptOp::Load {
            pc: *pc,
            pointer: ptr,
            dest: dest.clone(),
          });
        }
      },
      OptOp::Hint { pc, key, dest } => {
        let resolved: Vec<Val> =
          key.iter().map(|&v| local.resolve_val(v, state)).collect();
        for d in dest.iter().flatten() {
          local.kill(*d);
          state[*d] = ConstLat::Top;
        }
        if rewritten_out.is_some() {
          new_ops.push(OptOp::Hint {
            pc: *pc,
            key: resolved,
            dest: dest.clone(),
          });
        }
      },
      OptOp::Assert { pc, total_len, pairs, message } => {
        let mut kept = Vec::with_capacity(pairs.len());
        let mut static_fail: Option<String> = None;
        for &(idx, l_raw, r_raw) in pairs {
          let l = local.resolve_val(l_raw, state);
          let r = local.resolve_val(r_raw, state);
          if l == r {
            continue;
          }
          if let (Val::Const(lv), Val::Const(rv)) = (l, r)
            && kept.is_empty()
          {
            static_fail = Some(if *total_len == 1 {
              format!(
                "{message} (got=0x{lv:x} ({lv}), expected=0x{rv:x} ({rv}))"
              )
            } else {
              format!(
                "{message} (word {idx}: got=0x{lv:x} ({lv}), expected=0x{rv:x} ({rv}))"
              )
            });
            break;
          }
          kept.push((idx, l, r));
        }
        if let Some(fail_msg) = static_fail {
          early_term = Some(OptTerm::Fail { pc: *pc, message: fail_msg });
          break;
        }
        if !kept.is_empty() {
          // After the assertion succeeds, any `Reg == Const` pair refines `state`.
          for &(_, l, r) in &kept {
            match (l, r) {
              (Val::Reg(reg), Val::Const(c))
              | (Val::Const(c), Val::Reg(reg)) => {
                state[reg] = ConstLat::Const(c);
              },
              _ => {},
            }
          }
          if rewritten_out.is_some() {
            new_ops.push(OptOp::Assert {
              pc: *pc,
              total_len: *total_len,
              pairs: kept,
              message: message.clone(),
            });
          }
        }
      },
      OptOp::Alloc { pc, values, dest } => {
        let resolved: Vec<Val> =
          values.iter().map(|&v| local.resolve_val(v, state)).collect();
        if let Some(d) = *dest {
          local.kill(d);
          state[d] = ConstLat::Top;
        }
        if rewritten_out.is_some() {
          new_ops.push(OptOp::Alloc { pc: *pc, values: resolved, dest: *dest });
        }
      },
      OptOp::Read { pc, pointer, dest } => {
        let ptr = local.resolve_val(*pointer, state);
        for d in dest.iter().flatten() {
          local.kill(*d);
          state[*d] = ConstLat::Top;
        }
        if rewritten_out.is_some() {
          new_ops.push(OptOp::Read {
            pc: *pc,
            pointer: ptr,
            dest: dest.clone(),
          });
        }
      },
      OptOp::Write { pc, pointer, values } => {
        let ptr = local.resolve_val(*pointer, state);
        let resolved: Vec<Val> =
          values.iter().map(|&v| local.resolve_val(v, state)).collect();
        if rewritten_out.is_some() {
          new_ops.push(OptOp::Write {
            pc: *pc,
            pointer: ptr,
            values: resolved,
          });
        }
      },
      OptOp::AllocSlice { pc, init, len, dest } => {
        let resolved_init: Vec<Val> =
          init.iter().map(|&v| local.resolve_val(v, state)).collect();
        let resolved_len = local.resolve_val(*len, state);
        for d in dest.iter().flatten() {
          local.kill(*d);
          state[*d] = ConstLat::Top;
        }
        if rewritten_out.is_some() {
          new_ops.push(OptOp::AllocSlice {
            pc: *pc,
            init: resolved_init,
            len: resolved_len,
            dest: *dest,
          });
        }
      },
      OptOp::SliceRead { pc, slice, index, dest } => {
        let resolved_slice = [
          local.resolve_val(slice[0], state),
          local.resolve_val(slice[1], state),
        ];
        let resolved_index = local.resolve_val(*index, state);
        for d in dest.iter().flatten() {
          local.kill(*d);
          state[*d] = ConstLat::Top;
        }
        if rewritten_out.is_some() {
          new_ops.push(OptOp::SliceRead {
            pc: *pc,
            slice: resolved_slice,
            index: resolved_index,
            dest: dest.clone(),
          });
        }
      },
      OptOp::SliceWrite { pc, slice, index, values } => {
        let resolved_slice = [
          local.resolve_val(slice[0], state),
          local.resolve_val(slice[1], state),
        ];
        let resolved_index = local.resolve_val(*index, state);
        let resolved_values: Vec<Val> =
          values.iter().map(|&v| local.resolve_val(v, state)).collect();
        if rewritten_out.is_some() {
          new_ops.push(OptOp::SliceWrite {
            pc: *pc,
            slice: resolved_slice,
            index: resolved_index,
            values: resolved_values,
          });
        }
      },
      OptOp::SliceSub { pc, slice, start, len, dest } => {
        let resolved_slice = [
          local.resolve_val(slice[0], state),
          local.resolve_val(slice[1], state),
        ];
        let resolved_start = local.resolve_val(*start, state);
        let resolved_len = local.resolve_val(*len, state);
        for d in dest.iter().flatten() {
          local.kill(*d);
          state[*d] = ConstLat::Top;
        }
        if rewritten_out.is_some() {
          new_ops.push(OptOp::SliceSub {
            pc: *pc,
            slice: resolved_slice,
            start: resolved_start,
            len: resolved_len,
            dest: *dest,
          });
        }
      },
    }
  }

  let mut out_ic = block.ic;
  let (new_term, edges) = if let Some(term) = early_term {
    (term, Vec::new())
  } else {
    match &block.term {
      OptTerm::Return { pc, values } => {
        let resolved =
          values.iter().map(|&v| local.resolve_val(v, state)).collect();
        (OptTerm::Return { pc: *pc, values: resolved }, Vec::new())
      },
      OptTerm::Fail { pc, message } => {
        (OptTerm::Fail { pc: *pc, message: message.clone() }, Vec::new())
      },
      OptTerm::EndOfFunction { pc } => {
        (OptTerm::EndOfFunction { pc: *pc }, Vec::new())
      },
      OptTerm::Jump { target } => {
        (OptTerm::Jump { target: *target }, vec![(*target, state.to_vec())])
      },
      OptTerm::Branch { tests, target, fallthrough } => {
        match simplify_tests(tests, state, local, modulus) {
          Err(()) => {
            (OptTerm::Jump { target: *target }, vec![(*target, state.to_vec())])
          },
          Ok(simp) if simp.is_empty() => (
            OptTerm::Jump { target: *fallthrough },
            vec![(*fallthrough, state.to_vec())],
          ),
          Ok(simp) => {
            if target == fallthrough {
              (
                OptTerm::Jump { target: *target },
                vec![(*target, state.to_vec())],
              )
            } else {
              let mut ft_state = state.to_vec();
              for &(v, c) in &simp {
                if let Val::Reg(r) = v {
                  ft_state[r] = ConstLat::Const(c);
                }
              }
              let tgt_state = state.to_vec();
              (
                OptTerm::Branch {
                  tests: simp,
                  target: *target,
                  fallthrough: *fallthrough,
                },
                vec![(*fallthrough, ft_state), (*target, tgt_state)],
              )
            }
          },
        }
      },
      OptTerm::Switch { scrutinee, arms, default_ic, default_target } => {
        let s = local.resolve_val(*scrutinee, state);
        if let Val::Const(c) = s {
          if let Some(&(_, extra_ic, tgt)) = arms.iter().find(|a| a.0 == c) {
            out_ic += extra_ic;
            (OptTerm::Jump { target: tgt }, vec![(tgt, state.to_vec())])
          } else {
            out_ic += *default_ic;
            (
              OptTerm::Jump { target: *default_target },
              vec![(*default_target, state.to_vec())],
            )
          }
        } else {
          let mut edges = Vec::with_capacity(arms.len() + 1);
          for &(val, _, tgt) in arms {
            let mut arm_state = state.to_vec();
            if let Val::Reg(r) = s {
              arm_state[r] = ConstLat::Const(val);
            }
            edges.push((tgt, arm_state));
          }
          edges.push((*default_target, state.to_vec()));
          (
            OptTerm::Switch {
              scrutinee: s,
              arms: arms.clone(),
              default_ic: *default_ic,
              default_target: *default_target,
            },
            edges,
          )
        }
      },
    }
  };

  if let Some(out) = rewritten_out {
    out.ic = out_ic;
    out.ops = new_ops;
    out.term = new_term;
  }
  edges
}

/// Forward constant propagation + path refinement + CFG simplification pass.
/// Returns `true` if the CFG changed (blocks pruned/merged or edges folded).
fn forward_pass(
  blocks: &mut Vec<OptBlock>,
  num_regs: usize,
  inputs: usize,
  initial: &[(usize, u64)],
  modulus: u64,
  functions: usize,
  closed: &[Option<ClosedForm>],
) -> bool {
  let nb = blocks.len();
  if nb == 0 {
    return false;
  }

  let mut entry_state = vec![ConstLat::Const(0); num_regs];
  for s in entry_state.iter_mut().take(inputs) {
    *s = ConstLat::Top;
  }
  for &(r, v) in initial {
    let c = field_mod(v, modulus);
    if c != 0 && r < num_regs {
      entry_state[r] = ConstLat::Const(c);
    }
  }

  let mut in_states: Vec<Option<Vec<ConstLat>>> = vec![None; nb];
  in_states[0] = Some(entry_state);
  let mut local = LocalTracker::new(num_regs);

  let join_into =
    |dst: &mut Option<Vec<ConstLat>>, incoming: Vec<ConstLat>| -> bool {
      match dst {
        None => {
          *dst = Some(incoming);
          true
        },
        Some(cur) => {
          let mut changed = false;
          for (a, b) in cur.iter_mut().zip(incoming) {
            let j = a.join(b);
            if j != *a {
              *a = j;
              changed = true;
            }
          }
          changed
        },
      }
    };

  if let Some(topo) = topo_order(blocks) {
    // Acyclic CFG: a single topological sweep computes the exact fixed point.
    for u in topo {
      let Some(mut state) = in_states[u].clone() else {
        continue;
      };
      let edges = eval_block(
        &blocks[u], &mut state, &mut local, modulus, functions, closed, None,
      );
      for (tgt, edge_state) in edges {
        join_into(&mut in_states[tgt], edge_state);
      }
    }
  } else {
    // Cyclic CFG fallback: worklist fixed point.
    let mut queue = VecDeque::new();
    let mut in_queue = vec![false; nb];
    queue.push_back(0usize);
    in_queue[0] = true;
    while let Some(u) = queue.pop_front() {
      in_queue[u] = false;
      let Some(mut state) = in_states[u].clone() else {
        continue;
      };
      let edges = eval_block(
        &blocks[u], &mut state, &mut local, modulus, functions, closed, None,
      );
      for (tgt, edge_state) in edges {
        if join_into(&mut in_states[tgt], edge_state) && !in_queue[tgt] {
          in_queue[tgt] = true;
          queue.push_back(tgt);
        }
      }
    }
  }

  // Rewrite every reachable block using its converged input state.
  let mut cfg_changed = false;
  for u in 0..nb {
    let Some(mut state) = in_states[u].take() else {
      continue;
    };
    let old_term_disc = std::mem::discriminant(&blocks[u].term);
    let mut rewritten = OptBlock {
      ic: 0,
      ops: Vec::new(),
      term: OptTerm::EndOfFunction { pc: 0 },
    };
    eval_block(
      &blocks[u],
      &mut state,
      &mut local,
      modulus,
      functions,
      closed,
      Some(&mut rewritten),
    );
    if std::mem::discriminant(&rewritten.term) != old_term_disc {
      cfg_changed = true;
    }
    blocks[u] = rewritten;
  }

  if prune_unreachable(blocks) {
    cfg_changed = true;
  }
  if merge_blocks(blocks) {
    cfg_changed = true;
  }
  cfg_changed
}

/// Merge single-predecessor `Jump` chains and bypass zero-`ic` empty trampolines.
fn merge_blocks(blocks: &mut Vec<OptBlock>) -> bool {
  let mut changed = false;
  loop {
    let nb = blocks.len();
    if nb <= 1 {
      break;
    }
    let mut in_edges = vec![0usize; nb];
    let mut succs = Vec::new();
    for b in blocks.iter() {
      term_succs(&b.term, &mut succs);
      for &s in &succs {
        in_edges[s] += 1;
      }
    }

    // 1. Bypass empty zero-ic Jump blocks (`E != 0: ic==0, ops==[], Jump(T)`).
    let mut forwarded = false;
    let zero_jump: Vec<Option<usize>> = blocks
      .iter()
      .enumerate()
      .map(|(i, b)| match b.term {
        OptTerm::Jump { target }
          if i != 0 && b.ic == 0 && b.ops.is_empty() && target != i =>
        {
          Some(target)
        },
        _ => None,
      })
      .collect();
    if zero_jump.iter().any(Option::is_some) {
      for b in blocks.iter_mut() {
        let mut follow = |tgt: &mut usize| {
          let orig = *tgt;
          let mut cur = orig;
          for _ in 0..32 {
            if let Some(next) = zero_jump[cur] {
              if next == orig {
                break;
              }
              cur = next;
            } else {
              break;
            }
          }
          if cur != orig {
            *tgt = cur;
            forwarded = true;
          }
        };
        match &mut b.term {
          OptTerm::Jump { target } => follow(target),
          OptTerm::Branch { target, fallthrough, .. } => {
            follow(target);
            follow(fallthrough);
            if *target == *fallthrough {
              b.term = OptTerm::Jump { target: *target };
              forwarded = true;
            }
          },
          OptTerm::Switch { arms, default_target, .. } => {
            for arm in arms {
              follow(&mut arm.2);
            }
            follow(default_target);
          },
          _ => {},
        }
      }
    }
    if forwarded {
      prune_unreachable(blocks);
      changed = true;
      continue;
    }

    // 2. Merge `u -> Jump(v)` when `v != 0 && v != u && in_edges[v] == 1`.
    let mut merged = false;
    for u in 0..nb {
      if let OptTerm::Jump { target: v } = blocks[u].term
        && v != 0
        && v != u
        && in_edges[v] == 1
      {
        let mut taken = std::mem::replace(
          &mut blocks[v],
          OptBlock {
            ic: 0,
            ops: Vec::new(),
            term: OptTerm::EndOfFunction { pc: 0 },
          },
        );
        blocks[u].ic += taken.ic;
        blocks[u].ops.append(&mut taken.ops);
        blocks[u].term = taken.term;
        merged = true;
        break;
      }
    }
    if merged {
      prune_unreachable(blocks);
      changed = true;
      continue;
    }

    break;
  }
  changed
}

/// Compute exact block-level backward liveness `(live_in, live_out)` over `0..num_regs`.
fn compute_liveness(
  blocks: &[OptBlock],
  num_regs: usize,
) -> (Vec<Vec<u64>>, Vec<Vec<u64>>) {
  let nb = blocks.len();
  let words = num_regs.div_ceil(64).max(1);
  let mut b_use = vec![vec![0u64; words]; nb];
  let mut b_def = vec![vec![0u64; words]; nb];
  let mut reads = Vec::new();
  let mut writes = Vec::new();

  for (bid, b) in blocks.iter().enumerate() {
    let use_set = &mut b_use[bid];
    let def_set = &mut b_def[bid];
    for op in &b.ops {
      op_reads_regs(op, &mut reads);
      for &r in &reads {
        let w = r >> 6;
        let bit = 1u64 << (r & 63);
        if (def_set[w] & bit) == 0 {
          use_set[w] |= bit;
        }
      }
      op_writes_regs(op, &mut writes);
      for &d in &writes {
        def_set[d >> 6] |= 1u64 << (d & 63);
      }
    }
    term_reads_regs(&b.term, &mut reads);
    for &r in &reads {
      let w = r >> 6;
      let bit = 1u64 << (r & 63);
      if (def_set[w] & bit) == 0 {
        use_set[w] |= bit;
      }
    }
  }

  let mut live_in = vec![vec![0u64; words]; nb];
  let mut live_out = vec![vec![0u64; words]; nb];
  let mut succs = Vec::new();
  let mut changed = true;
  while changed {
    changed = false;
    for bid in (0..nb).rev() {
      let mut out = vec![0u64; words];
      term_succs(&blocks[bid].term, &mut succs);
      for &s in &succs {
        let sin = &live_in[s];
        for w in 0..words {
          out[w] |= sin[w];
        }
      }
      let mut inn = vec![0u64; words];
      let bu = &b_use[bid];
      let bd = &b_def[bid];
      for w in 0..words {
        inn[w] = bu[w] | (out[w] & !bd[w]);
      }
      if inn != live_in[bid] || out != live_out[bid] {
        live_in[bid] = inn;
        live_out[bid] = out;
        changed = true;
      }
    }
  }
  (live_in, live_out)
}

#[inline]
fn bit_get(bits: &[u64], r: usize) -> bool {
  (bits[r >> 6] & (1u64 << (r & 63))) != 0
}

#[inline]
fn bit_set(bits: &mut [u64], r: usize) {
  bits[r >> 6] |= 1u64 << (r & 63);
}

#[inline]
fn bit_clear(bits: &mut [u64], r: usize) {
  bits[r >> 6] &= !(1u64 << (r & 63));
}

/// Backward DCE + dead-`Div` -> `CheckNonZero` / `CheckNe` + dead output masking.
fn dce_and_dead_div(blocks: &mut [OptBlock], num_regs: usize) {
  if blocks.is_empty() || num_regs == 0 {
    return;
  }
  let mut reads = Vec::new();
  let mut writes = Vec::new();
  for _iter in 0..8 {
    let (_, live_out) = compute_liveness(blocks, num_regs);
    let mut changed = false;

    for (bid, b) in blocks.iter_mut().enumerate() {
      let mut live = live_out[bid].clone();
      term_reads_regs(&b.term, &mut reads);
      for &r in &reads {
        bit_set(&mut live, r);
      }

      let mut keep = vec![true; b.ops.len()];
      for idx in (0..b.ops.len()).rev() {
        match &mut b.ops[idx] {
          OptOp::Assign { dest, value } => {
            if !bit_get(&live, *dest) || *value == Val::Reg(*dest) {
              keep[idx] = false;
              changed = true;
              continue;
            }
          },
          OptOp::Copy { dest, source } => {
            // Keep only live lanes (and if a dest appears twice, only the last write).
            let mut seen_dest = HashSet::new();
            let mut new_dest = Vec::with_capacity(dest.len());
            let mut new_src = Vec::with_capacity(source.len());
            for (&d, &s) in dest.iter().zip(source.iter()).rev() {
              if bit_get(&live, d) && seen_dest.insert(d) && s != Val::Reg(d) {
                new_dest.push(d);
                new_src.push(s);
              }
            }
            new_dest.reverse();
            new_src.reverse();
            if new_dest.len() != dest.len() {
              changed = true;
            }
            if new_dest.is_empty() {
              keep[idx] = false;
              continue;
            }
            if new_dest.len() == 1 {
              let (d, s) = (new_dest[0], new_src[0]);
              if s == Val::Reg(d) {
                keep[idx] = false;
                changed = true;
                continue;
              }
              b.ops[idx] = OptOp::Assign { dest: d, value: s };
              changed = true;
            } else {
              *dest = new_dest;
              *source = new_src;
            }
          },
          OptOp::Neg { dest, .. }
          | OptOp::Binary { dest, .. }
          | OptOp::PtrEq { dest, .. } => {
            if !bit_get(&live, *dest) {
              keep[idx] = false;
              changed = true;
              continue;
            }
          },
          OptOp::Div { pc, dest, right, .. } => {
            if !bit_get(&live, *dest) {
              b.ops[idx] = OptOp::CheckNonZero { pc: *pc, value: *right };
              changed = true;
            }
          },
          OptOp::Call { dest, .. }
          | OptOp::Map { dest, .. }
          | OptOp::Load { dest, .. }
          | OptOp::Hint { dest, .. }
          | OptOp::Read { dest, .. }
          | OptOp::SliceRead { dest, .. } => {
            let mut seen = HashSet::new();
            for slot in dest.iter_mut().rev() {
              if let Some(d) = *slot
                && (!bit_get(&live, d) || !seen.insert(d))
              {
                *slot = None;
                changed = true;
              }
            }
          },
          OptOp::AllocSlice { dest, .. } | OptOp::SliceSub { dest, .. } => {
            let mut seen = HashSet::new();
            for slot in dest.iter_mut().rev() {
              if let Some(d) = *slot
                && (!bit_get(&live, d) || !seen.insert(d))
              {
                *slot = None;
                changed = true;
              }
            }
          },
          OptOp::Store { dest, .. } | OptOp::Alloc { dest, .. } => {
            if let Some(d) = *dest
              && !bit_get(&live, d)
            {
              *dest = None;
              changed = true;
            }
          },
          OptOp::CheckNonZero { .. }
          | OptOp::CheckNe { .. }
          | OptOp::Guard { .. }
          | OptOp::BumpTally { .. }
          | OptOp::Assert { .. }
          | OptOp::Write { .. }
          | OptOp::SliceWrite { .. } => {},
        }

        // Update live set for surviving op `idx`.
        op_writes_regs(&b.ops[idx], &mut writes);
        for &d in &writes {
          bit_clear(&mut live, d);
        }
        op_reads_regs(&b.ops[idx], &mut reads);
        for &r in &reads {
          bit_set(&mut live, r);
        }
      }

      if keep.iter().any(|&k| !k) {
        let mut new_ops = Vec::with_capacity(b.ops.len());
        for (op, k) in b.ops.drain(..).zip(keep) {
          if k {
            new_ops.push(op);
          }
        }
        b.ops = new_ops;
      }

      // Peephole: `r = x - y; ...; CheckNonZero(r)` -> `CheckNe(x, y)` if
      // `x`, `y` are neither `r` (in-place update) nor modified in between.
      for idx in 0..b.ops.len() {
        let OptOp::CheckNonZero { pc, value: Val::Reg(r) } = b.ops[idx] else {
          continue;
        };
        let mut sub_def = None;
        for prev in (0..idx).rev() {
          op_writes_regs(&b.ops[prev], &mut writes);
          if writes.contains(&r) {
            if let OptOp::Binary { dest, operator: Binary::Sub, left, right } =
              b.ops[prev]
              && dest == r
              && left != Val::Reg(r)
              && right != Val::Reg(r)
            {
              sub_def = Some((prev, left, right));
            }
            break;
          }
        }
        if let Some((def_idx, left, right)) = sub_def {
          let mut clobbered = false;
          for mid in (def_idx + 1)..idx {
            op_writes_regs(&b.ops[mid], &mut writes);
            if matches!(left, Val::Reg(rx) if writes.contains(&rx))
              || matches!(right, Val::Reg(ry) if writes.contains(&ry))
            {
              clobbered = true;
              break;
            }
          }
          if !clobbered {
            b.ops[idx] = OptOp::CheckNe { pc, left, right };
            changed = true;
          }
        }
      }
    }

    if !changed {
      break;
    }
  }
}

/// Collapse sequential single-register equality branch chains into `OptTerm::Switch`.
fn collapse_switches(blocks: &mut Vec<OptBlock>) {
  let nb = blocks.len();
  if nb < 2 {
    return;
  }
  let order = topo_order(blocks).unwrap_or_else(|| (0..nb).collect());
  let mut any_collapsed = false;
  for u in order {
    let OptTerm::Branch { ref tests, target, fallthrough } = blocks[u].term
    else {
      continue;
    };
    if tests.len() != 1 {
      continue;
    }
    let (scrutinee, first_val) = tests[0];
    if matches!(scrutinee, Val::Const(_)) {
      continue;
    }
    let mut arms: Vec<(u64, u64, usize)> = vec![(first_val, 0, fallthrough)];
    let mut seen_vals: HashSet<u64> = HashSet::new();
    seen_vals.insert(first_val);
    let mut visited_blocks: HashSet<usize> = HashSet::new();
    visited_blocks.insert(u);
    let mut cum_ic = 0u64;
    let mut cur = target;

    while visited_blocks.insert(cur) {
      if !blocks[cur].ops.is_empty() {
        break;
      }
      let OptTerm::Branch { ref tests, target: next_tgt, fallthrough: arm_tgt } =
        blocks[cur].term
      else {
        break;
      };
      if tests.len() != 1 || tests[0].0 != scrutinee {
        break;
      }
      let v = tests[0].1;
      cum_ic += blocks[cur].ic;
      if seen_vals.insert(v) {
        arms.push((v, cum_ic, arm_tgt));
      }
      cur = next_tgt;
    }

    if arms.len() >= 2 {
      blocks[u].term = OptTerm::Switch {
        scrutinee,
        arms,
        default_ic: cum_ic,
        default_target: cur,
      };
      any_collapsed = true;
    }
  }
  if any_collapsed {
    prune_unreachable(blocks);
  }
}

/// Promote input registers `0..inputs` that are never written (and not
/// overwritten by non-zero `f.initial`) directly to `Val::Arg(i)`.
fn promote_readonly_inputs(
  blocks: &mut [OptBlock],
  inputs: usize,
  initial: &[(usize, u64)],
  modulus: u64,
) {
  if inputs == 0 {
    return;
  }
  let mut written = vec![false; inputs];
  for &(r, v) in initial {
    if r < inputs && field_mod(v, modulus) != 0 {
      written[r] = true;
    }
  }
  let mut writes = Vec::new();
  for b in blocks.iter() {
    for op in &b.ops {
      op_writes_regs(op, &mut writes);
      for &d in &writes {
        if d < inputs {
          written[d] = true;
        }
      }
    }
  }
  if written.iter().all(|&w| w) {
    return;
  }
  let map_val = |v: &mut Val| {
    if let Val::Reg(r) = *v
      && r < inputs
      && !written[r]
    {
      *v = Val::Arg(r);
    }
  };
  for b in blocks.iter_mut() {
    for op in &mut b.ops {
      visit_op_read_vals_mut(op, map_val);
    }
    visit_term_read_vals_mut(&mut b.term, map_val);
  }
}

fn visit_op_read_vals_mut(op: &mut OptOp, mut f: impl FnMut(&mut Val)) {
  match op {
    OptOp::Assign { value, .. } | OptOp::CheckNonZero { value, .. } => {
      f(value);
    },
    OptOp::Copy { source, .. } => {
      for v in source {
        f(v);
      }
    },
    OptOp::Neg { source, .. } => f(source),
    OptOp::Binary { left, right, .. }
    | OptOp::Div { left, right, .. }
    | OptOp::CheckNe { left, right, .. }
    | OptOp::PtrEq { left, right, .. } => {
      f(left);
      f(right);
    },
    OptOp::Guard { tests, .. } => {
      for (v, _) in tests {
        f(v);
      }
    },
    OptOp::Call { args, .. } | OptOp::Map { args, .. } => {
      for v in args {
        f(v);
      }
    },
    OptOp::BumpTally { .. } => {},
    OptOp::Store { value, .. } => {
      for v in value {
        f(v);
      }
    },
    OptOp::Load { pointer, .. } | OptOp::Read { pointer, .. } => f(pointer),
    OptOp::Hint { key, .. } => {
      for v in key {
        f(v);
      }
    },
    OptOp::Assert { pairs, .. } => {
      for (_, l, r) in pairs {
        f(l);
        f(r);
      }
    },
    OptOp::Alloc { values, .. } => {
      for v in values {
        f(v);
      }
    },
    OptOp::Write { pointer, values, .. } => {
      f(pointer);
      for v in values {
        f(v);
      }
    },
    OptOp::AllocSlice { init, len, .. } => {
      for v in init {
        f(v);
      }
      f(len);
    },
    OptOp::SliceRead { slice, index, .. } => {
      f(&mut slice[0]);
      f(&mut slice[1]);
      f(index);
    },
    OptOp::SliceWrite { slice, index, values, .. } => {
      f(&mut slice[0]);
      f(&mut slice[1]);
      f(index);
      for v in values {
        f(v);
      }
    },
    OptOp::SliceSub { slice, start, len, .. } => {
      f(&mut slice[0]);
      f(&mut slice[1]);
      f(start);
      f(len);
    },
  }
}

fn visit_term_read_vals_mut(term: &mut OptTerm, mut f: impl FnMut(&mut Val)) {
  match term {
    OptTerm::Return { values, .. } => {
      for v in values {
        f(v);
      }
    },
    OptTerm::Branch { tests, .. } => {
      for (v, _) in tests {
        f(v);
      }
    },
    OptTerm::Switch { scrutinee, .. } => f(scrutinee),
    OptTerm::Fail { .. }
    | OptTerm::EndOfFunction { .. }
    | OptTerm::Jump { .. } => {},
  }
}

fn remap_opt_regs(blocks: &mut [OptBlock], color: &[usize]) {
  let map_val = |v: &mut Val| {
    if let Val::Reg(r) = *v {
      *v = Val::Reg(color[r]);
    }
  };
  for b in blocks.iter_mut() {
    for op in &mut b.ops {
      visit_op_read_vals_mut(op, map_val);
      match op {
        OptOp::Assign { dest, .. }
        | OptOp::Neg { dest, .. }
        | OptOp::Binary { dest, .. }
        | OptOp::Div { dest, .. }
        | OptOp::PtrEq { dest, .. } => *dest = color[*dest],
        OptOp::Copy { dest, .. } => {
          for d in dest {
            *d = color[*d];
          }
        },
        OptOp::Call { dest, .. }
        | OptOp::Map { dest, .. }
        | OptOp::Load { dest, .. }
        | OptOp::Hint { dest, .. }
        | OptOp::Read { dest, .. }
        | OptOp::SliceRead { dest, .. } => {
          for d in dest.iter_mut().flatten() {
            *d = color[*d];
          }
        },
        OptOp::AllocSlice { dest, .. } | OptOp::SliceSub { dest, .. } => {
          for d in dest.iter_mut().flatten() {
            *d = color[*d];
          }
        },
        OptOp::Store { dest, .. } | OptOp::Alloc { dest, .. } => {
          if let Some(d) = dest {
            *d = color[*d];
          }
        },
        OptOp::CheckNonZero { .. }
        | OptOp::CheckNe { .. }
        | OptOp::Guard { .. }
        | OptOp::BumpTally { .. }
        | OptOp::Assert { .. }
        | OptOp::Write { .. }
        | OptOp::SliceWrite { .. } => {},
      }
    }
    visit_term_read_vals_mut(&mut b.term, map_val);
  }
}

/// Exact backward-liveness graph-coloring register compaction over `OptBlock`s.
fn compact_opt_registers(
  blocks: &mut [OptBlock],
  num_regs: usize,
  inputs: usize,
  initial: &[(usize, u64)],
  modulus: u64,
) -> (usize, Vec<(usize, usize)>, Vec<(usize, u64)>) {
  if blocks.is_empty() || num_regs == 0 {
    return (0, Vec::new(), Vec::new());
  }
  let (live_in, live_out) = compute_liveness(blocks, num_regs);

  let mut adj: Vec<Vec<u32>> = vec![Vec::new(); num_regs];
  let mut add_edge = |a: usize, b: usize| {
    if a != b {
      #[allow(clippy::cast_possible_truncation)]
      {
        adj[a].push(b as u32);
        adj[b].push(a as u32);
      }
    }
  };

  let mut def_order = Vec::new();
  let mut seen_def = vec![false; num_regs];
  let mut record_def = |r: usize| {
    if !seen_def[r] {
      seen_def[r] = true;
      def_order.push(r);
    }
  };

  // All registers live at entry 0 (live mutable inputs, live initial values,
  // or uninitialized-zero registers read before write) mutually interfere.
  let mut entry_live = Vec::new();
  for (w, &word) in live_in[0].iter().enumerate() {
    let mut bits = word;
    while bits != 0 {
      let r = (w << 6) + bits.trailing_zeros() as usize;
      entry_live.push(r);
      record_def(r);
      bits &= bits - 1;
    }
  }
  for i in 0..entry_live.len() {
    for j in (i + 1)..entry_live.len() {
      add_edge(entry_live[i], entry_live[j]);
    }
  }

  let mut writes = Vec::new();
  let mut reads = Vec::new();
  for b in blocks.iter() {
    for op in &b.ops {
      op_writes_regs(op, &mut writes);
      for &d in &writes {
        record_def(d);
      }
    }
  }

  let mut live_list: Vec<usize> = Vec::new();
  let mut live_pos: Vec<u32> = vec![u32::MAX; num_regs];
  let live_insert = |r: usize, list: &mut Vec<usize>, pos: &mut [u32]| {
    if pos[r] == u32::MAX {
      #[allow(clippy::cast_possible_truncation)]
      {
        pos[r] = list.len() as u32;
      }
      list.push(r);
    }
  };
  let live_remove = |r: usize, list: &mut Vec<usize>, pos: &mut [u32]| {
    let idx = pos[r];
    if idx != u32::MAX {
      let last = list.pop().unwrap();
      let idx_usize = idx as usize;
      if idx_usize < list.len() {
        list[idx_usize] = last;
        pos[last] = idx;
      }
      pos[r] = u32::MAX;
    }
  };

  for (bid, b) in blocks.iter().enumerate() {
    for &r in &live_list {
      live_pos[r] = u32::MAX;
    }
    live_list.clear();
    for (w, &word) in live_out[bid].iter().enumerate() {
      let mut bits = word;
      while bits != 0 {
        let r = (w << 6) + bits.trailing_zeros() as usize;
        live_insert(r, &mut live_list, &mut live_pos);
        bits &= bits - 1;
      }
    }
    term_reads_regs(&b.term, &mut reads);
    for &r in &reads {
      live_insert(r, &mut live_list, &mut live_pos);
    }
    for op in b.ops.iter().rev() {
      op_writes_regs(op, &mut writes);
      for (wi, &d) in writes.iter().enumerate() {
        for &l in &live_list {
          add_edge(d, l);
        }
        for &d2 in &writes[wi + 1..] {
          add_edge(d, d2);
        }
      }
      for &d in &writes {
        live_remove(d, &mut live_list, &mut live_pos);
      }
      op_reads_regs(op, &mut reads);
      for &r in &reads {
        live_insert(r, &mut live_list, &mut live_pos);
      }
    }
  }

  let mut color = vec![usize::MAX; num_regs];
  let mut used_stamp = vec![0u32; num_regs];
  let mut stamp = 0u32;
  let mut max_slot = 0usize;
  for &r in &def_order {
    if color[r] != usize::MAX {
      continue;
    }
    stamp += 1;
    for &nbr in &adj[r] {
      let c = color[nbr as usize];
      if c != usize::MAX {
        used_stamp[c] = stamp;
      }
    }
    let slot = used_stamp.iter().position(|&s| s != stamp).unwrap();
    color[r] = slot;
    max_slot = max_slot.max(slot + 1);
  }
  for c in &mut color {
    if *c == usize::MAX {
      *c = 0;
    }
  }

  let mut live_inputs = Vec::new();
  for (i, &slot) in color.iter().enumerate().take(inputs) {
    if bit_get(&live_in[0], i) {
      live_inputs.push((i, slot));
    }
  }
  let mut opt_initial = Vec::new();
  for &(r, v) in initial {
    let c = field_mod(v, modulus);
    if c != 0 && r < num_regs && bit_get(&live_in[0], r) {
      opt_initial.push((color[r], c));
    }
  }

  remap_opt_regs(blocks, &color);
  // Drop any `Assign { dest, value: Reg(dest) }` introduced by coalescing.
  for b in blocks.iter_mut() {
    b.ops.retain(
      |op| !matches!(op, OptOp::Assign { dest, value } if *value == Val::Reg(*dest)),
    );
  }

  (max_slot, live_inputs, opt_initial)
}

/// Compute dominator-tree join layout if the CFG is acyclic.
fn compute_dom_layout(blocks: &[OptBlock]) -> Option<DomLayout> {
  let nb = blocks.len();
  if nb == 0 {
    return Some(DomLayout { in_edges: Vec::new(), joins: Vec::new() });
  }
  let topo = topo_order(blocks)?;
  if topo[0] != 0 {
    return None;
  }
  let mut topo_pos = vec![0usize; nb];
  for (pos, &u) in topo.iter().enumerate() {
    topo_pos[u] = pos;
  }

  let mut in_edges = vec![0usize; nb];
  let mut preds: Vec<Vec<usize>> = vec![Vec::new(); nb];
  let mut succs = Vec::new();
  for (u, b) in blocks.iter().enumerate() {
    term_succs(&b.term, &mut succs);
    for &s in &succs {
      in_edges[s] += 1;
      preds[s].push(u);
    }
  }

  let mut idom = vec![0usize; nb];
  let mut depth = vec![0usize; nb];
  let dom_lca =
    |mut a: usize, mut b: usize, idom: &[usize], depth: &[usize]| {
      while depth[a] > depth[b] {
        a = idom[a];
      }
      while depth[b] > depth[a] {
        b = idom[b];
      }
      while a != b {
        a = idom[a];
        b = idom[b];
      }
      a
    };

  for &v in &topo[1..] {
    let mut dom = preds[v][0];
    for &p in &preds[v][1..] {
      dom = dom_lca(dom, p, &idom, &depth);
    }
    idom[v] = dom;
    depth[v] = depth[dom] + 1;
  }

  let mut joins: Vec<Vec<usize>> = vec![Vec::new(); nb];
  for v in 1..nb {
    if in_edges[v] >= 2 {
      joins[idom[v]].push(v);
    }
  }
  for list in &mut joins {
    list.sort_by_key(|&j| topo_pos[j]);
  }

  Some(DomLayout { in_edges, joins })
}

/// Run the full intra-procedural optimization pipeline on `f`.
pub(crate) fn optimize_function(
  f: &NativeFunction,
  modulus: u64,
  functions: usize,
  closed: &[Option<ClosedForm>],
) -> OptFunction {
  let num_regs = f.registers.max(f.inputs);
  let mut blocks = build_initial_blocks(f, modulus);
  prune_unreachable(&mut blocks);

  for _round in 0..3 {
    let cfg_changed = forward_pass(
      &mut blocks,
      num_regs,
      f.inputs,
      &f.initial,
      modulus,
      functions,
      closed,
    );
    if !cfg_changed {
      break;
    }
  }

  dce_and_dead_div(&mut blocks, num_regs);
  collapse_switches(&mut blocks);
  // One quick cleanup if switch collapsing merged/pruned blocks.
  merge_blocks(&mut blocks);
  promote_readonly_inputs(&mut blocks, f.inputs, &f.initial, modulus);

  let (registers, live_inputs, initial) =
    compact_opt_registers(&mut blocks, num_regs, f.inputs, &f.initial, modulus);
  let dom = compute_dom_layout(&blocks);

  OptFunction {
    inputs: f.inputs,
    outputs: f.outputs,
    registers,
    live_inputs,
    initial,
    blocks,
    dom,
  }
}

/// Call-graph stack-growth plan: acyclic functions with bounded subtree stack
/// frame size skip `grow(...)` in their call wrapper (allowing direct tail
/// calls into `f_{id}`), while recursive / large functions reserve enough
/// red-zone headroom for any acyclic callee subtree they may enter.
pub(crate) struct StackPlan {
  pub(crate) skip_grow: Vec<bool>,
  pub(crate) red_zone_base: Vec<usize>,
}

const ACYCLIC_SKIP_LIMIT_BYTES: usize = 32 * 1024;
const BASE_RED_ZONE_BYTES: usize = 64 * 1024;

pub(crate) fn compute_stack_plan(funcs: &[OptFunction]) -> StackPlan {
  let n = funcs.len();
  let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
  for (u, f) in funcs.iter().enumerate() {
    let mut seen = HashSet::new();
    for b in &f.blocks {
      for op in &b.ops {
        if let OptOp::Call { function, .. } = *op
          && function < n
          && seen.insert(function)
        {
          adj[u].push(function);
        }
      }
    }
  }

  // Iterative Tarjan SCC; components are emitted in reverse topological order
  // (callees before callers).
  let mut index = vec![usize::MAX; n];
  let mut lowlink = vec![0usize; n];
  let mut on_stack = vec![false; n];
  let mut tarjan_stack = Vec::new();
  let mut next_index = 0usize;
  let mut sccs: Vec<Vec<usize>> = Vec::new();

  for start in 0..n {
    if index[start] != usize::MAX {
      continue;
    }
    let mut dfs: Vec<(usize, usize)> = vec![(start, 0)];
    index[start] = next_index;
    lowlink[start] = next_index;
    next_index += 1;
    tarjan_stack.push(start);
    on_stack[start] = true;

    while let Some((v, ei)) = dfs.last_mut() {
      let v = *v;
      if *ei < adj[v].len() {
        let w = adj[v][*ei];
        *ei += 1;
        if index[w] == usize::MAX {
          index[w] = next_index;
          lowlink[w] = next_index;
          next_index += 1;
          tarjan_stack.push(w);
          on_stack[w] = true;
          dfs.push((w, 0));
        } else if on_stack[w] {
          lowlink[v] = lowlink[v].min(index[w]);
        }
      } else {
        if lowlink[v] == index[v] {
          let mut comp = Vec::new();
          while let Some(w) = tarjan_stack.pop() {
            on_stack[w] = false;
            comp.push(w);
            if w == v {
              break;
            }
          }
          sccs.push(comp);
        }
        let child_low = lowlink[v];
        dfs.pop();
        if let Some(&(parent, _)) = dfs.last() {
          lowlink[parent] = lowlink[parent].min(child_low);
        }
      }
    }
  }

  let mut skip_grow = vec![false; n];
  let mut acyclic_bytes = vec![0usize; n];

  for comp in &sccs {
    let is_rec =
      comp.len() > 1 || (comp.len() == 1 && adj[comp[0]].contains(&comp[0]));
    if is_rec {
      for &u in comp {
        skip_grow[u] = false;
        acyclic_bytes[u] = 0;
      }
    } else {
      let u = comp[0];
      let f = &funcs[u];
      // Conservative upper bound on the function's local stack frame.
      let local_frame = 2048usize
        .saturating_add(f.registers.saturating_mul(32))
        .saturating_add(f.inputs.saturating_add(f.outputs).saturating_mul(16));
      let max_child =
        adj[u].iter().map(|&w| acyclic_bytes[w]).max().unwrap_or(0);
      let total = local_frame.saturating_add(max_child);
      if total <= ACYCLIC_SKIP_LIMIT_BYTES {
        skip_grow[u] = true;
        acyclic_bytes[u] = total;
      } else {
        skip_grow[u] = false;
        acyclic_bytes[u] = 0;
      }
    }
  }

  let mut red_zone_base = vec![BASE_RED_ZONE_BYTES; n];
  for u in 0..n {
    let max_child = adj[u].iter().map(|&w| acyclic_bytes[w]).max().unwrap_or(0);
    red_zone_base[u] = BASE_RED_ZONE_BYTES.saturating_add(max_child);
  }

  StackPlan { skip_grow, red_zone_base }
}

/// Identify functions whose memo tables or bodies are heavy enough (recursive,
/// deep acyclic stack, touching ROM via `Load`/`Store`, executing wide-domain
/// arithmetic hints like `BytesLe`/`IxccDivMod`, or transitively calling heavy
/// helpers) that software `prefetch_call` is worthwhile. Push-log functions
/// (`no_memoize` or `is_mutable`) have no `QueryTable` and are always excluded,
/// as are tiny cache-hot leaf helpers (like 2-op field addition) so we do not
/// waste cycles hashing keys for L1-resident helpers.
pub(crate) fn compute_heavy_callees(
  plan: &aiur::native::NativePlan,
  funcs: &[OptFunction],
  stack_plan: &StackPlan,
  program: &aiur::Program,
) -> Vec<bool> {
  use aiur::native::DirectHint;
  let n = funcs.len();
  let mut heavy: Vec<bool> = funcs
    .iter()
    .enumerate()
    .map(|(id, f)| {
      if f.inputs == 0 || plan.no_memoize || plan.functions[id].is_mutable {
        return false;
      }
      if !stack_plan.skip_grow[id] {
        return true;
      }
      let source_code = &program.functions[id].code;
      f.blocks.iter().any(|b| {
        b.ops.iter().any(|op| match op {
          OptOp::Load { .. } | OptOp::Store { .. } => true,
          OptOp::Hint { pc, .. } => matches!(
            source_code.get(*pc).and_then(DirectHint::match_instruction),
            Some(
              DirectHint::BytesLe
                | DirectHint::IxccDivMod
                | DirectHint::IxccDivMod64
                | DirectHint::U32Add
                | DirectHint::U32Add3
                | DirectHint::U32Sub
                | DirectHint::U32Lt
            )
          ),
          _ => false,
        })
      })
    })
    .collect();

  // Propagate heaviness to callers of heavy wide-domain functions (e.g.
  // `divmod_56`, `xor32`, `add64_32`, `mix64_32`), keeping `inputs == 0`
  // and push-log (`no_memoize` / `is_mutable`) functions non-heavy.
  let mut changed = true;
  while changed {
    changed = false;
    for (id, f) in funcs.iter().enumerate() {
      if heavy[id]
        || f.inputs == 0
        || plan.no_memoize
        || plan.functions[id].is_mutable
      {
        continue;
      }
      let calls_heavy = f.blocks.iter().any(|b| {
        b.ops.iter().any(|op| {
          matches!(op, OptOp::Call { function, .. } if *function < n && heavy[*function])
        })
      });
      if calls_heavy {
        heavy[id] = true;
        changed = true;
      }
    }
  }
  heavy
}

/// A prefetch scheduled to be emitted inside a basic block or call wrapper.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum PrefetchSpec {
  /// Prefetch a ROM `Load` cell (`words` + `cells`).
  Load { pc: usize, pointer: Val },
  /// Prefetch a callee's memo table lookup (`direct_data` or hash `index`).
  Call { function: usize, args: Vec<Val> },
}

pub(crate) fn spec_same_target(a: &PrefetchSpec, b: &PrefetchSpec) -> bool {
  match (a, b) {
    (
      PrefetchSpec::Load { pointer: pa, .. },
      PrefetchSpec::Load { pointer: pb, .. },
    ) => pa == pb,
    (
      PrefetchSpec::Call { function: fa, args: aa },
      PrefetchSpec::Call { function: fb, args: ab },
    ) => fa == fb && aa == ab,
    _ => false,
  }
}

/// Compute early prefetch emission points within `blocks[bid]` (intra-block
/// 1-miss-ahead prefetches and cross-block prefetches hoisted across narrow
/// `<= 2`-way branches/switches for `Load` and heavy `Call` ops).
///
/// Keyed by `None` (block start) or `Some(op_idx)` (right after `ops[op_idx]`).
pub(crate) fn block_early_prefetches(
  blocks: &[OptBlock],
  bid: usize,
  is_heavy: &[bool],
) -> BTreeMap<Option<usize>, Vec<PrefetchSpec>> {
  let ops = &blocks[bid].ops;
  let mut early = BTreeMap::<Option<usize>, Vec<PrefetchSpec>>::new();
  let mut written = std::collections::HashMap::<usize, usize>::new();
  let mut miss_history: Vec<usize> = Vec::new();
  let mut writes = Vec::new();
  let mut seen_ops: Vec<(PrefetchSpec, Option<usize>)> = Vec::new();

  // 1. Intra-block prefetches: schedule independent `Call` prefetches up to
  //    4 misses ahead (overlapping 4–5 DRAM `RowIndex` fetches in parallel in
  //    straight-line blocks like `xor32` / `divmod_56` / `add64_32`), and
  //    `Load` prefetches 1 miss ahead so prefetched lines stay hot in L1/L2.
  for (pos, op) in ops.iter().enumerate() {
    let (spec_opt, miss_vals): (Option<PrefetchSpec>, Option<&[Val]>) = match op
    {
      OptOp::Call { function, args, .. } => (
        is_heavy[*function].then(|| PrefetchSpec::Call {
          function: *function,
          args: args.clone(),
        }),
        Some(args),
      ),
      // `Store` still acts as a cache-missing op that hides a following
      // call/load miss, while skipping `prefetch_store`.
      OptOp::Store { value, .. } => (None, Some(value)),
      OptOp::Load { pc, pointer, .. } => (
        Some(PrefetchSpec::Load { pc: *pc, pointer: *pointer }),
        Some(std::slice::from_ref(pointer)),
      ),
      _ => (None, None),
    };
    if let Some(vals) = miss_vals {
      let ready = vals
        .iter()
        .filter_map(|v| match v {
          Val::Reg(r) => written.get(r).copied(),
          Val::Arg(_) | Val::Const(_) => None,
        })
        .max();
      if let Some(spec) = spec_opt {
        let already_seen = seen_ops.iter().any(|(prev_spec, prev_ready)| {
          spec_same_target(prev_spec, &spec) && *prev_ready == ready
        });
        let anchor = if matches!(spec, PrefetchSpec::Call { .. }) {
          let lookback = miss_history.len().saturating_sub(4);
          miss_history[lookback..]
            .iter()
            .copied()
            .find(|&pm| ready.is_none_or(|r| r < pm))
        } else {
          miss_history.last().copied()
        };
        if !already_seen
          && let Some(prev_miss) = anchor
          && ready.is_none_or(|r| r < prev_miss)
        {
          let before_prev = prev_miss.checked_sub(1);
          let emit_at = match (ready, before_prev) {
            (Some(r), Some(bp)) => Some(r.max(bp)),
            (Some(r), None) => Some(r),
            (None, Some(bp)) => Some(bp),
            (None, None) => None,
          };
          let bucket = early.entry(emit_at).or_default();
          if !bucket.iter().any(|s| spec_same_target(s, &spec)) {
            bucket.push(spec.clone());
          }
        }
        seen_ops.push((spec, ready));
      }
      miss_history.push(pos);
    }
    op_writes_regs(op, &mut writes);
    for &r in &writes {
      written.insert(r, pos);
    }
  }

  let Some(&last_miss_pos) = miss_history.last() else {
    return early;
  };
  let mut raw_succs = Vec::new();
  term_succs(&blocks[bid].term, &mut raw_succs);
  let mut non_fail_succs = Vec::new();
  for s in raw_succs {
    if s != bid
      && !matches!(
        blocks[s].term,
        OptTerm::Fail { .. } | OptTerm::EndOfFunction { .. }
      )
      && !non_fail_succs.contains(&s)
    {
      non_fail_succs.push(s);
    }
  }
  if non_fail_succs.is_empty() || non_fail_succs.len() > 2 {
    return early;
  }

  // 2. Narrow-branch (`<= 2` non-fail successors) cross-block hoisting for
  //    `Load` and heavy `Call`.
  let mut hoisted: Vec<PrefetchSpec> = Vec::new();
  for succ in non_fail_succs {
    let mut succ_written = HashSet::<usize>::new();
    for sop in &blocks[succ].ops {
      match sop {
        OptOp::Load { pc, pointer, .. } => {
          let ok_in_succ = match *pointer {
            Val::Reg(r) => !succ_written.contains(&r),
            Val::Arg(_) | Val::Const(_) => true,
          };
          if ok_in_succ {
            let ready = match *pointer {
              Val::Reg(r) => written.get(&r).copied(),
              Val::Arg(_) | Val::Const(_) => None,
            };
            let spec = PrefetchSpec::Load { pc: *pc, pointer: *pointer };
            let dup_in_pred = ops.iter().any(|op| {
              matches!(op, OptOp::Load { pointer: p, .. } if *p == *pointer)
            });
            if ready.is_none_or(|r| r < last_miss_pos)
              && !dup_in_pred
              && !hoisted.iter().any(|h| spec_same_target(h, &spec))
            {
              let bucket = early.entry(ready).or_default();
              if !bucket.iter().any(|s| spec_same_target(s, &spec)) {
                bucket.push(spec.clone());
              }
              hoisted.push(spec);
            }
          }
          break;
        },
        OptOp::Call { function, args, .. } => {
          if is_heavy[*function] {
            let ok_in_succ = args.iter().all(|v| match *v {
              Val::Reg(r) => !succ_written.contains(&r),
              Val::Arg(_) | Val::Const(_) => true,
            });
            if ok_in_succ {
              let ready = args
                .iter()
                .filter_map(|v| match *v {
                  Val::Reg(r) => written.get(&r).copied(),
                  Val::Arg(_) | Val::Const(_) => None,
                })
                .max();
              let spec =
                PrefetchSpec::Call { function: *function, args: args.clone() };
              let dup_in_pred = ops.iter().any(|op| {
                matches!(op, OptOp::Call { function: f, args: a, .. } if *f == *function && a == args)
              });
              if ready.is_none_or(|r| r < last_miss_pos)
                && !dup_in_pred
                && !hoisted.iter().any(|h| spec_same_target(h, &spec))
              {
                let bucket = early.entry(ready).or_default();
                if !bucket.iter().any(|s| spec_same_target(s, &spec)) {
                  bucket.push(spec.clone());
                }
                hoisted.push(spec);
              }
            }
          }
          break;
        },
        OptOp::Store { .. }
        | OptOp::Alloc { .. }
        | OptOp::Read { .. }
        | OptOp::Write { .. }
        | OptOp::AllocSlice { .. }
        | OptOp::SliceRead { .. }
        | OptOp::SliceWrite { .. }
        | OptOp::SliceSub { .. } => break,
        _ => {
          op_writes_regs(sop, &mut writes);
          for &r in &writes {
            succ_written.insert(r);
          }
        },
      }
    }
  }

  early
}

/// Compute prefetches to emit inside `c_{id}` right BEFORE `rt.begin_or_read`
/// so the function's entry ROM load / heavy entry call overlaps the memo-table
/// DRAM lookup of `c_{id}` itself. Every returned spec uses only `Val::Arg` and
/// `Val::Const` operands (never `Val::Reg`).
pub(crate) fn call_wrapper_entry_prefetches(
  func: &OptFunction,
  skip_grow: bool,
  is_heavy: &[bool],
) -> Vec<PrefetchSpec> {
  let mut out: Vec<PrefetchSpec> = Vec::new();
  let Some(b0) = func.blocks.first() else {
    return out;
  };
  let is_entry_val = |v: Val| !matches!(v, Val::Reg(_));

  // 1. First unconditional cache-missing op in block 0, if its operands are
  //    pure function inputs / constants.
  for op in &b0.ops {
    match op {
      OptOp::Load { pc, pointer, .. } => {
        if is_entry_val(*pointer) {
          out.push(PrefetchSpec::Load { pc: *pc, pointer: *pointer });
        }
        break;
      },
      OptOp::Call { function, args, .. } => {
        if is_heavy[*function]
          && args.iter().all(|&v| is_entry_val(v))
          && (args.len() <= 2 || !skip_grow)
        {
          out.push(PrefetchSpec::Call {
            function: *function,
            args: args.clone(),
          });
        }
        break;
      },
      OptOp::Store { .. }
      | OptOp::Alloc { .. }
      | OptOp::Read { .. }
      | OptOp::Write { .. }
      | OptOp::AllocSlice { .. }
      | OptOp::SliceRead { .. }
      | OptOp::SliceWrite { .. }
      | OptOp::SliceSub { .. } => break,
      _ => {},
    }
  }

  // 2. Also hoist any block-0 start (`None`) `Load` prefetches (e.g. a
  //    narrow-branch `rt.load(arg[k])` following an entry call or load) into
  //    `c_{id}` so independent entry DRAM fetches overlap `begin_or_read`.
  let early0 = block_early_prefetches(&func.blocks, 0, is_heavy);
  if let Some(specs) = early0.get(&None) {
    for spec in specs {
      if let PrefetchSpec::Load { pc, pointer } = spec
        && is_entry_val(*pointer)
      {
        let cand = PrefetchSpec::Load { pc: *pc, pointer: *pointer };
        if !out.iter().any(|s| spec_same_target(s, &cand)) {
          out.push(cand);
        }
      }
    }
  }

  out
}

#[cfg(test)]
mod tests {
  use super::*;
  use aiur::native::NativeEntry;

  const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;

  #[test]
  fn inplace_sub_dead_div_is_not_rewritten_to_check_ne() {
    for (name, left, right) in
      [("inplace_left", 0usize, 1usize), ("inplace_right", 1usize, 0usize)]
    {
      let func = NativeFunction {
        name: name.into(),
        inputs: 2,
        outputs: 1,
        registers: 4,
        is_mutable: false,
        initial: vec![(2, 1)],
        entries: vec![
          NativeEntry {
            pc: 0,
            instructions: 1,
            op: NativeOp::Binary {
              dest: 0,
              operator: Binary::Sub,
              left,
              right,
            },
            next: Some(1),
          },
          NativeEntry {
            pc: 1,
            instructions: 1,
            op: NativeOp::Binary {
              dest: 3,
              operator: Binary::Div,
              left: 2,
              right: 0,
            },
            next: Some(2),
          },
          NativeEntry {
            pc: 2,
            instructions: 1,
            op: NativeOp::Return { values: vec![1] },
            next: None,
          },
        ],
      };
      let opt = optimize_function(&func, GOLDILOCKS, 0, &[]);
      let ops: Vec<&OptOp> =
        opt.blocks.iter().flat_map(|b| b.ops.iter()).collect();
      assert!(
        !ops.iter().any(|op| matches!(op, OptOp::CheckNe { .. })),
        "{name}: in-place sub must not rewrite CheckNonZero to CheckNe: {ops:?}"
      );
      assert!(
        ops.iter().any(|op| matches!(op, OptOp::CheckNonZero { .. })),
        "{name}: dead div must still emit CheckNonZero: {ops:?}"
      );
      assert!(
        ops
          .iter()
          .any(|op| matches!(op, OptOp::Binary { operator: Binary::Sub, .. })),
        "{name}: in-place sub must remain live for CheckNonZero: {ops:?}"
      );
    }

    // Positive control: non-in-place `r3 = r0 - r1; _ = 1 / r3` still folds
    // into `CheckNe(Arg(0), Arg(1))` and drops the subtraction.
    let non_inplace = NativeFunction {
      name: "non_inplace".into(),
      inputs: 2,
      outputs: 1,
      registers: 5,
      is_mutable: false,
      initial: vec![(2, 1)],
      entries: vec![
        NativeEntry {
          pc: 0,
          instructions: 1,
          op: NativeOp::Binary {
            dest: 3,
            operator: Binary::Sub,
            left: 0,
            right: 1,
          },
          next: Some(1),
        },
        NativeEntry {
          pc: 1,
          instructions: 1,
          op: NativeOp::Binary {
            dest: 4,
            operator: Binary::Div,
            left: 2,
            right: 3,
          },
          next: Some(2),
        },
        NativeEntry {
          pc: 2,
          instructions: 1,
          op: NativeOp::Return { values: vec![1] },
          next: None,
        },
      ],
    };
    let opt = optimize_function(&non_inplace, GOLDILOCKS, 0, &[]);
    let ops: Vec<&OptOp> =
      opt.blocks.iter().flat_map(|b| b.ops.iter()).collect();
    assert!(
      ops.iter().any(|op| matches!(
        op,
        OptOp::CheckNe { left: Val::Arg(0), right: Val::Arg(1), .. }
      )),
      "non-in-place sub should rewrite CheckNonZero to CheckNe: {ops:?}"
    );
    assert!(
      !ops
        .iter()
        .any(|op| matches!(op, OptOp::Binary { operator: Binary::Sub, .. })),
      "dead non-in-place sub should be eliminated after CheckNe rewrite: {ops:?}"
    );
  }

  #[test]
  fn duplicate_dest_copy_clears_stale_alias() {
    // Case 1: `dest: [0, 0], source: [1, 0]` — lane 0 sets alias `0 -> 1`,
    // lane 1 writes `0 <- 0` (self-copy) and must clear the stale alias.
    let self_overwrite = NativeFunction {
      name: "dup_copy_self".into(),
      inputs: 2,
      outputs: 1,
      registers: 3,
      is_mutable: false,
      initial: vec![],
      entries: vec![
        NativeEntry {
          pc: 0,
          instructions: 1,
          op: NativeOp::Copy { dest: vec![0, 0], source: vec![1, 0] },
          next: Some(1),
        },
        NativeEntry {
          pc: 1,
          instructions: 1,
          op: NativeOp::Binary {
            dest: 2,
            operator: Binary::Add,
            left: 0,
            right: 0,
          },
          next: Some(2),
        },
        NativeEntry {
          pc: 2,
          instructions: 1,
          op: NativeOp::Return { values: vec![2] },
          next: None,
        },
      ],
    };
    let opt = optimize_function(&self_overwrite, GOLDILOCKS, 0, &[]);
    let ops: Vec<&OptOp> =
      opt.blocks.iter().flat_map(|b| b.ops.iter()).collect();
    assert!(
      ops.iter().any(|op| matches!(
        op,
        OptOp::Binary {
          operator: Binary::Add,
          left: Val::Arg(0),
          right: Val::Arg(0),
          ..
        }
      )),
      "duplicate-dest self-copy must preserve r0 instead of aliasing r1: {ops:?}"
    );

    // Case 2: `dest: [0, 2, 0], source: [1, 1, 2]` — lane 0 aliases `0 -> 1`,
    // lane 1 clobbers `2`, lane 2 writes pre-copy `2` to `0` (ver mismatch)
    // and must clear `alias[0]` so `r0 + r2` does not alias `r0` to `r1`.
    let clobbered_src = NativeFunction {
      name: "dup_copy_clobbered_src".into(),
      inputs: 3,
      outputs: 1,
      registers: 4,
      is_mutable: false,
      initial: vec![],
      entries: vec![
        NativeEntry {
          pc: 0,
          instructions: 1,
          op: NativeOp::Copy { dest: vec![0, 2, 0], source: vec![1, 1, 2] },
          next: Some(1),
        },
        NativeEntry {
          pc: 1,
          instructions: 1,
          op: NativeOp::Binary {
            dest: 3,
            operator: Binary::Add,
            left: 0,
            right: 2,
          },
          next: Some(2),
        },
        NativeEntry {
          pc: 2,
          instructions: 1,
          op: NativeOp::Return { values: vec![3] },
          next: None,
        },
      ],
    };
    let opt = optimize_function(&clobbered_src, GOLDILOCKS, 0, &[]);
    let ops: Vec<&OptOp> =
      opt.blocks.iter().flat_map(|b| b.ops.iter()).collect();
    assert!(
      !ops.iter().any(|op| matches!(
        op,
        OptOp::Binary {
          operator: Binary::Add,
          left: Val::Arg(1),
          right: Val::Arg(1),
          ..
        }
      )),
      "duplicate-dest copy with clobbered src must not alias r0 to r1: {ops:?}"
    );
    assert!(
      ops
        .iter()
        .any(|op| matches!(op, OptOp::Assign { value: Val::Arg(2), .. })),
      "duplicate-dest copy must preserve pre-copy r2 load into r0: {ops:?}"
    );
  }

  #[test]
  fn mutable_ram_and_slice_ops_survive_dce_with_dead_dest_masking() {
    let func = NativeFunction {
      name: "dead_ram_and_slice".into(),
      inputs: 1,
      outputs: 1,
      registers: 12,
      is_mutable: true,
      initial: vec![(1, 0), (2, 4)],
      entries: vec![
        // Dead-dest Alloc must survive for clock + RAM cell allocation.
        NativeEntry {
          pc: 0,
          instructions: 1,
          op: NativeOp::Alloc { values: vec![0], dest: 3 },
          next: Some(1),
        },
        // Live Alloc -> Read (dead dest) -> Write.
        NativeEntry {
          pc: 1,
          instructions: 1,
          op: NativeOp::Alloc { values: vec![0], dest: 4 },
          next: Some(2),
        },
        NativeEntry {
          pc: 2,
          instructions: 1,
          op: NativeOp::Read { pointer: 4, dest: vec![5] },
          next: Some(3),
        },
        NativeEntry {
          pc: 3,
          instructions: 1,
          op: NativeOp::Write { pointer: 4, values: vec![0] },
          next: Some(4),
        },
        // AllocSlice -> SliceSub (dead dests, must keep bounds check!) -> SliceLen -> SliceRead (dead) -> SliceWrite.
        NativeEntry {
          pc: 4,
          instructions: 1,
          op: NativeOp::AllocSlice { init: vec![0], len: 2, dest: [6, 7] },
          next: Some(5),
        },
        NativeEntry {
          pc: 5,
          instructions: 1,
          op: NativeOp::SliceSub {
            slice: [6, 7],
            start: 1,
            len: 2,
            dest: [8, 9],
          },
          next: Some(6),
        },
        NativeEntry {
          pc: 6,
          instructions: 1,
          op: NativeOp::SliceLen { slice: [6, 7], dest: 10 },
          next: Some(7),
        },
        NativeEntry {
          pc: 7,
          instructions: 1,
          op: NativeOp::SliceRead { slice: [6, 7], index: 1, dest: vec![11] },
          next: Some(8),
        },
        NativeEntry {
          pc: 8,
          instructions: 1,
          op: NativeOp::SliceWrite {
            slice: [6, 7],
            index: 1,
            values: vec![10],
          },
          next: Some(9),
        },
        NativeEntry {
          pc: 9,
          instructions: 1,
          op: NativeOp::Return { values: vec![10] },
          next: None,
        },
      ],
    };
    let opt = optimize_function(&func, GOLDILOCKS, 1, &[]);
    let ops: Vec<&OptOp> =
      opt.blocks.iter().flat_map(|b| b.ops.iter()).collect();
    assert!(
      ops.iter().any(|op| matches!(op, OptOp::Alloc { pc: 0, dest: None, .. })),
      "dead Alloc must survive with dest=None: {ops:?}"
    );
    assert!(
      ops.iter().any(
        |op| matches!(op, OptOp::Read { pc: 2, dest, .. } if dest == &[None])
      ),
      "dead Read must survive with masked dest: {ops:?}"
    );
    assert!(
      ops.iter().any(|op| matches!(op, OptOp::Write { pc: 3, .. })),
      "Write must survive: {ops:?}"
    );
    assert!(
      ops.iter().any(|op| matches!(op, OptOp::AllocSlice { pc: 4, .. })),
      "AllocSlice must survive: {ops:?}"
    );
    assert!(
      ops.iter().any(|op| matches!(
        op,
        OptOp::SliceSub { pc: 5, dest: [None, None], .. }
      )),
      "dead SliceSub must survive with dest=[None, None]: {ops:?}"
    );
    assert!(
      ops
        .iter()
        .any(|op| matches!(op, OptOp::SliceRead { pc: 7, dest, .. } if dest == &[None])),
      "dead SliceRead must survive with masked dest: {ops:?}"
    );
    assert!(
      ops.iter().any(|op| matches!(op, OptOp::SliceWrite { pc: 8, .. })),
      "SliceWrite must survive: {ops:?}"
    );
  }
}

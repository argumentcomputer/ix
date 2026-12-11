//! Rust source for a native kernel.
//!
//! Each function becomes a Rust function over a local register array, so
//! registers written on several paths (match arms joining into shared result
//! registers, overwrites, simultaneous copies) keep their bytecode semantics
//! without SSA conversion. Control flow is forward-only, which the checker
//! enforces; it is emitted as a dispatch loop over basic blocks. A block
//! starts at entry 0, at every branch or jump target and at every entry with
//! several predecessors; every other entry has exactly one predecessor, the
//! fall-through of the entry before it, and is emitted inline after it. No
//! block is duplicated.
use aiur::bytecode::Binary;
use aiur::native::{
  DirectHint, DirectIoRead, NativeFunction, NativeOp, NativePlan,
};
use std::fmt::Write;

pub(crate) struct Kernel<'a> {
  pub(crate) program: &'a aiur::Program,
  pub(crate) public: bool,
  pub(crate) name: &'a str,
  pub(crate) fingerprint: &'a str,
  pub(crate) plan: &'a NativePlan,
}

const SUBMODULE_THRESHOLD: usize = 64;
const SUBMODULE_CHUNKS: usize = 32;

pub(crate) fn kernel(k: &Kernel<'_>) -> String {
  let mut s = String::new();
  let vis = if k.public { "pub " } else { "" };
  let name = k.name;
  let n_fns = k.plan.functions.len();
  let chunk_size =
    (n_fns >= SUBMODULE_THRESHOLD).then(|| n_fns.div_ceil(SUBMODULE_CHUNKS));
  let _ = writeln!(
    s,
    "#[doc = \"Generated native executor (fingerprint {fp}).\"]\n\
     #[derive(Clone, Copy, Debug, Default)]\n{vis}struct {name};",
    fp = k.fingerprint
  );
  let _ = writeln!(
    s,
    "#[allow(non_snake_case)]\nmod __{name}_kernel {{\n\
     #[allow(unused_imports)]\n\
     use super::{name};\n\
     #[allow(unused_imports)]\n\
     use ::aiur::native::{{Begin, Failed, Kernel, Runtime, grow}};\n\
     use ::aiur::field::FieldBackend;"
  );
  let _ = writeln!(s, "impl Kernel for {name} {{");
  let _ = writeln!(s, "const FINGERPRINT: &'static str = {:?};", k.fingerprint);
  s.push_str(
    "fn run<B: FieldBackend<Word = u64>>(rt: &mut Runtime<'_, B>, function: usize, row: usize, \
     args: &[B::Element], output: &mut Vec<B::Element>) -> Result<(), Failed> {\n\
     match function {\n",
  );
  for (id, f) in k.plan.functions.iter().enumerate() {
    let target = match chunk_size {
      Some(cs) => format!("p{}::f_{id}", id / cs),
      None => format!("f_{id}"),
    };
    let _ = writeln!(
      s,
      "{id} => {{ let a: [B::Element; {n}] = args.try_into().expect(\"argument width\"); \
       let o = {target}::<B>(rt, row, a)?; output.extend_from_slice(&o); }}",
      n = f.inputs
    );
  }
  s.push_str("_ => unreachable!(\"unknown function\"),\n}\nOk(())\n}\n}\n");
  let closed = closed_forms(k.program);
  let compacted: Vec<std::borrow::Cow<'_, NativeFunction>> = k
    .plan
    .functions
    .iter()
    .map(|f| {
      if f.registers > COMPACT_REGISTERS_THRESHOLD {
        std::borrow::Cow::Owned(compact_registers(f))
      } else {
        std::borrow::Cow::Borrowed(f)
      }
    })
    .collect();
  if let Some(cs) = chunk_size {
    for (chunk_idx, chunk) in compacted.chunks(cs).enumerate() {
      let base = chunk_idx * cs;
      let _ = writeln!(
        s,
        "mod p{chunk_idx} {{\n\
         #[allow(unused_imports)]\n\
         use ::aiur::native::{{Begin, Failed, Runtime, grow}};\n\
         #[allow(unused_imports)]\n\
         use ::aiur::field::FieldBackend;"
      );
      for (offset, f) in chunk.iter().enumerate() {
        let id = base + offset;
        call_wrapper(&mut s, "pub(super) ", id, f);
        body(
          &mut s,
          "pub(super) ",
          Some(cs),
          k.program,
          k.plan,
          &closed,
          id,
          f,
        );
      }
      s.push_str("}\n");
    }
  } else {
    for (id, f) in compacted.iter().enumerate() {
      call_wrapper(&mut s, "", id, f);
      body(&mut s, "", None, k.program, k.plan, &closed, id, f);
    }
  }
  s.push_str("}\n");
  s
}

fn call_wrapper(s: &mut String, vis: &str, id: usize, f: &NativeFunction) {
  let (n, m) = (f.inputs, f.outputs);
  if m <= 8 {
    let _ = writeln!(
      s,
      "#[inline(never)]\n#[allow(non_snake_case, clippy::all)]\n\
       {vis}fn c_{id}<B: FieldBackend<Word = u64>>(rt: &mut Runtime<'_, B>, caller: usize, pc: usize, \
       a: [B::Element; {n}]) -> Result<[B::Element; {m}], Failed> {{\n\
       let mut o = [rt.field().zero(); {m}];\n\
       match rt.begin_or_read::<{n}, {m}>(caller, pc, {id}, &a, &mut o)? {{\n\
       None => Ok(o),\n\
       Some(row) => grow(65536 + 2 * {regs} * ::core::mem::size_of::<B::Element>(), \
       || f_{id}::<B>(rt, row, a)),\n}}\n}}",
      regs = f.registers
    );
  } else {
    let _ = writeln!(
      s,
      "#[inline(never)]\n#[allow(non_snake_case, clippy::all)]\n\
       {vis}fn c_{id}<B: FieldBackend<Word = u64>>(rt: &mut Runtime<'_, B>, caller: usize, pc: usize, \
       a: [B::Element; {n}]) -> Result<[B::Element; {m}], Failed> {{\n\
       match rt.begin::<{n}, {m}>(caller, pc, {id}, &a)? {{\n\
       Begin::Cached(row) => {{ let mut o = [rt.field().zero(); {m}]; \
       rt.read_output({id}, row, &mut o); Ok(o) }}\n\
       Begin::Started(row) => grow(65536 + 2 * {regs} * ::core::mem::size_of::<B::Element>(), \
       || f_{id}::<B>(rt, row, a)),\n}}\n}}",
      regs = f.registers
    );
  }
}

fn regs(list: &[usize]) -> String {
  list.iter().map(|r| format!("r[{r}]")).collect::<Vec<_>>().join(", ")
}

fn tests(list: &[(usize, u64)]) -> String {
  if list.is_empty() {
    return "true".into();
  }
  list
    .iter()
    .map(|(r, v)| format!("r[{r}] == fd.from_u64({v})"))
    .collect::<Vec<_>>()
    .join(" && ")
}

fn writes(dest: &[usize], source: &str) -> String {
  dest
    .iter()
    .enumerate()
    .map(|(i, d)| format!("r[{d}] = {source}[{i}];"))
    .collect::<Vec<_>>()
    .join(" ")
}

/// A fixed table whose rows the generated code can compute: the input table
/// lists every argument tuple once in mixed-radix order (first argument most
/// significant) and each output column equals one of [`CANDIDATES`] on every
/// row. Calls then cost arithmetic and one counter increment.
struct ClosedForm {
  radix: Vec<u64>,
  outputs: Vec<&'static str>,
}

type Candidate = (&'static str, fn(u64, u64) -> u64);

/// Expressions over the arguments `a` and `b` (`b` is 0 for unary maps).
const CANDIDATES: &[Candidate] = &[
  ("a", |a, _| a),
  ("b", |_, b| b),
  ("a ^ b", |a, b| a ^ b),
  ("a & b", |a, b| a & b),
  ("a | b", |a, b| a | b),
  ("(a + b) & 255", |a, b| (a + b) & 255),
  ("(a + b) >> 8", |a, b| (a + b) >> 8),
  ("a.wrapping_sub(b) & 255", |a, b| a.wrapping_sub(b) & 255),
  ("u64::from(a < b)", |a, b| u64::from(a < b)),
  ("(a * b) & 255", |a, b| (a * b) & 255),
  ("(a * b) >> 8", |a, b| (a * b) >> 8),
  ("(a ^ b) >> 4", |a, b| (a ^ b) >> 4),
  ("((a ^ b) & 15) << 4", |a, b| ((a ^ b) & 15) << 4),
  ("(a ^ b) >> 7", |a, b| (a ^ b) >> 7),
  ("((a ^ b) & 127) << 1", |a, b| ((a ^ b) & 127) << 1),
  ("a & 255", |a, _| a & 255),
  ("a >> 8", |a, _| a >> 8),
  ("a & 1", |a, _| a & 1),
  ("(a >> 1) & 1", |a, _| (a >> 1) & 1),
  ("(a >> 2) & 1", |a, _| (a >> 2) & 1),
  ("(a >> 3) & 1", |a, _| (a >> 3) & 1),
  ("(a >> 4) & 1", |a, _| (a >> 4) & 1),
  ("(a >> 5) & 1", |a, _| (a >> 5) & 1),
  ("(a >> 6) & 1", |a, _| (a >> 6) & 1),
  ("(a >> 7) & 1", |a, _| (a >> 7) & 1),
];

fn closed_forms(program: &aiur::Program) -> Vec<Option<ClosedForm>> {
  program
    .maps
    .iter()
    .map(|map| {
      let inputs = &program.tables.get(map.input)?.rows;
      let outputs = &program.tables.get(map.output)?.rows;
      let width = inputs.first()?.len();
      if !(1..=2).contains(&width) || outputs.len() != inputs.len() {
        return None;
      }
      let radix: Vec<u64> = (0..width)
        .map(|c| inputs.iter().map(|r| r[c]).max().unwrap_or(0) + 1)
        .collect();
      let total = radix.iter().try_fold(1u64, |n, &d| n.checked_mul(d))?;
      if total != inputs.len() as u64 || radix.iter().any(|&d| d > 1 << 16) {
        return None;
      }
      for (i, row) in inputs.iter().enumerate() {
        let mut rest = i as u64;
        for c in (0..width).rev() {
          if row[c] != rest % radix[c] {
            return None;
          }
          rest /= radix[c];
        }
      }
      let columns = outputs.first().map_or(0, Vec::len);
      let mut forms = vec![];
      for c in 0..columns {
        let (name, _) = CANDIDATES.iter().find(|(_, f)| {
          inputs.iter().zip(outputs).all(|(input, output)| {
            output.len() == columns
              && f(input[0], input.get(1).copied().unwrap_or(0)) == output[c]
          })
        })?;
        forms.push(*name);
      }
      Some(ClosedForm { radix, outputs: forms })
    })
    .collect()
}

/// Functions with more virtual registers than this threshold undergo exact
/// backward-liveness register compaction so large straight-line circuits (such
/// as `Blake3::compress` with >12K SSA registers) keep their local register
/// frame inside L1d cache instead of zeroing ~96 KiB per call.
const COMPACT_REGISTERS_THRESHOLD: usize = 64;

fn op_reads(op: &NativeOp, out: &mut Vec<usize>) {
  out.clear();
  match op {
    NativeOp::Literal { .. }
    | NativeOp::Jump { .. }
    | NativeOp::Nop
    | NativeOp::Fail { .. } => {},
    NativeOp::Copy { source, .. } => out.extend_from_slice(source),
    NativeOp::Neg { source, .. } => out.push(*source),
    NativeOp::Binary { left, right, .. }
    | NativeOp::PtrEq { left, right, .. } => {
      out.push(*left);
      out.push(*right);
    },
    NativeOp::Guard { tests, .. } | NativeOp::Branch { tests, .. } => {
      for &(r, _) in tests {
        out.push(r);
      }
    },
    NativeOp::Call { args, .. } | NativeOp::Map { args, .. } => {
      out.extend_from_slice(args);
    },
    NativeOp::Store { value, .. } => out.extend_from_slice(value),
    NativeOp::Load { pointer, .. } => out.push(*pointer),
    NativeOp::Hint { key, .. } => out.extend_from_slice(key),
    NativeOp::Assert { left, right, .. } => {
      out.extend_from_slice(left);
      out.extend_from_slice(right);
    },
    NativeOp::Return { values } => out.extend_from_slice(values),
  }
}

fn remap_op(op: &NativeOp, map: &[usize]) -> NativeOp {
  let m = |r: usize| map[r];
  let mv = |rs: &[usize]| rs.iter().map(|&r| map[r]).collect();
  match op {
    NativeOp::Literal { dest, value } => {
      NativeOp::Literal { dest: m(*dest), value: *value }
    },
    NativeOp::Copy { dest, source } => {
      NativeOp::Copy { dest: mv(dest), source: mv(source) }
    },
    NativeOp::Neg { dest, source } => {
      NativeOp::Neg { dest: m(*dest), source: m(*source) }
    },
    NativeOp::Binary { dest, operator, left, right } => NativeOp::Binary {
      dest: m(*dest),
      operator: *operator,
      left: m(*left),
      right: m(*right),
    },
    NativeOp::Guard { tests, message } => NativeOp::Guard {
      tests: tests.iter().map(|&(r, v)| (m(r), v)).collect(),
      message: message.clone(),
    },
    NativeOp::Branch { tests, target } => NativeOp::Branch {
      tests: tests.iter().map(|&(r, v)| (m(r), v)).collect(),
      target: *target,
    },
    NativeOp::Jump { target } => NativeOp::Jump { target: *target },
    NativeOp::Call { function, args, dest } => {
      NativeOp::Call { function: *function, args: mv(args), dest: mv(dest) }
    },
    NativeOp::Map { function, args, dest } => {
      NativeOp::Map { function: *function, args: mv(args), dest: mv(dest) }
    },
    NativeOp::Store { value, dest } => {
      NativeOp::Store { value: mv(value), dest: m(*dest) }
    },
    NativeOp::Load { pointer, dest } => {
      NativeOp::Load { pointer: m(*pointer), dest: mv(dest) }
    },
    NativeOp::Hint { key, dest } => {
      NativeOp::Hint { key: mv(key), dest: mv(dest) }
    },
    NativeOp::Assert { left, right, message } => NativeOp::Assert {
      left: mv(left),
      right: mv(right),
      message: message.clone(),
    },
    NativeOp::Nop => NativeOp::Nop,
    NativeOp::Return { values } => NativeOp::Return { values: mv(values) },
    NativeOp::Fail { message } => NativeOp::Fail { message: message.clone() },
    NativeOp::PtrEq { dest, left, right } => {
      NativeOp::PtrEq { dest: m(*dest), left: m(*left), right: m(*right) }
    },
  }
}

/// Exact basic-block backward-liveness register compaction.
///
/// Preserves bytecode semantics identically for multi-def non-SSA functions,
/// simultaneous multi-register copies/calls, and any register read before an
/// explicit write (which remains live from entry 0 so its initial `fd.zero()`
/// or `f.initial` value is never clobbered).
fn compact_registers(f: &NativeFunction) -> NativeFunction {
  let num_regs = f.registers.max(f.inputs);
  let entries = &f.entries;
  if entries.is_empty() || num_regs <= f.inputs {
    return f.clone();
  }

  // Partition into true single-entry, single-exit CFG basic blocks: a block
  // starts at entry 0, every branch/jump target, every entry following a
  // `Branch`, and every entry with `preds != 1`.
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
  let mut blocks: Vec<Vec<usize>> = Vec::new();
  for start in (0..entries.len()).filter(|&i| is_leader(i)) {
    let bid = blocks.len();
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
    blocks.push(seq);
  }

  let nb = blocks.len();
  let words = num_regs.div_ceil(64);
  let mut b_use = vec![vec![0u64; words]; nb];
  let mut b_def = vec![vec![0u64; words]; nb];
  let mut b_succs: Vec<[Option<usize>; 2]> = vec![[None, None]; nb];
  let mut reads = Vec::new();

  for (bid, seq) in blocks.iter().enumerate() {
    let use_set = &mut b_use[bid];
    let def_set = &mut b_def[bid];
    for &idx in seq {
      let op = &entries[idx].op;
      op_reads(op, &mut reads);
      for &r in &reads {
        let w = r >> 6;
        let bit = 1u64 << (r & 63);
        if (def_set[w] & bit) == 0 {
          use_set[w] |= bit;
        }
      }
      for &d in op_writes(op) {
        def_set[d >> 6] |= 1u64 << (d & 63);
      }
    }
    let last = &entries[*seq.last().unwrap()];
    b_succs[bid] = match &last.op {
      NativeOp::Return { .. } | NativeOp::Fail { .. } => [None, None],
      NativeOp::Jump { target } => [Some(entry_to_block[*target]), None],
      NativeOp::Branch { target, .. } => {
        [Some(entry_to_block[*target]), last.next.map(|n| entry_to_block[n])]
      },
      _ => [last.next.map(|n| entry_to_block[n]), None],
    };
  }

  // Backward liveness fixed point over basic blocks (converges in 1 pass on
  // forward-only CFGs).
  let mut live_in = vec![vec![0u64; words]; nb];
  let mut live_out = vec![vec![0u64; words]; nb];
  let mut changed = true;
  while changed {
    changed = false;
    for bid in (0..nb).rev() {
      let mut out = vec![0u64; words];
      for succ in b_succs[bid].into_iter().flatten() {
        let sin = &live_in[succ];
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

  // Sparse interference graph + compact active live-set tracking.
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

  // Record first-definition order for greedy coloring (interval-optimal on
  // straight-line SSA functions like `Blake3::compress`).
  let mut def_order = Vec::with_capacity(num_regs);
  let mut seen_def = vec![false; num_regs];
  let mut record_def = |r: usize| {
    if !seen_def[r] {
      seen_def[r] = true;
      def_order.push(r);
    }
  };
  for r in 0..f.inputs {
    record_def(r);
  }
  for &(r, _) in &f.initial {
    record_def(r);
  }

  // All registers live at entry 0 (inputs, live `f.initial`, and any
  // uninitialized-zero register read before write) mutually interfere so no
  // initial value is ever overwritten before its use.
  let mut entry_live: Vec<usize> = (0..f.inputs).collect();
  for (w, &word) in live_in[0].iter().enumerate() {
    let mut bits = word;
    while bits != 0 {
      let r = (w << 6) + bits.trailing_zeros() as usize;
      if r >= f.inputs {
        entry_live.push(r);
        record_def(r);
      }
      bits &= bits - 1;
    }
  }
  for i in 0..entry_live.len() {
    for j in (i + 1)..entry_live.len() {
      add_edge(entry_live[i], entry_live[j]);
    }
  }

  // Walk entries forward once to record definition order.
  for seq in &blocks {
    for &idx in seq {
      for &d in op_writes(&entries[idx].op) {
        record_def(d);
      }
    }
  }

  // Walk each basic block backward to add exact def-vs-live_out interferences.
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

  for (bid, seq) in blocks.iter().enumerate() {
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
    for &idx in seq.iter().rev() {
      let op = &entries[idx].op;
      let writes = op_writes(op);
      for (wi, &d) in writes.iter().enumerate() {
        for &l in &live_list {
          add_edge(d, l);
        }
        for &d2 in &writes[wi + 1..] {
          add_edge(d, d2);
        }
      }
      for &d in writes {
        live_remove(d, &mut live_list, &mut live_pos);
      }
      op_reads(op, &mut reads);
      for &r in &reads {
        live_insert(r, &mut live_list, &mut live_pos);
      }
    }
  }

  // Greedy lowest-slot coloring with inputs pinned to `0..f.inputs`.
  let mut color = vec![usize::MAX; num_regs];
  for (r, slot) in color.iter_mut().enumerate().take(f.inputs) {
    *slot = r;
  }
  let mut used_stamp = vec![0u32; num_regs];
  let mut stamp = 0u32;
  let mut max_slot = f.inputs;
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
  // Any completely unused register gets slot 0 (never referenced in entries).
  for c in &mut color {
    if *c == usize::MAX {
      *c = 0;
    }
  }

  // Only keep initial literals that are live at entry 0 (and non-zero, since
  // `let mut r = [fd.zero(); N]` already zero-initializes every slot).
  let mut initial = Vec::new();
  for &(r, v) in &f.initial {
    let is_live = (live_in[0][r >> 6] & (1u64 << (r & 63))) != 0;
    if is_live && v != 0 {
      initial.push((color[r], v));
    }
  }
  let new_entries = entries
    .iter()
    .map(|e| aiur::native::NativeEntry {
      pc: e.pc,
      instructions: e.instructions,
      op: remap_op(&e.op, &color),
      next: e.next,
    })
    .collect();

  NativeFunction {
    name: f.name.clone(),
    inputs: f.inputs,
    outputs: f.outputs,
    registers: max_slot.max(f.inputs),
    initial,
    entries: new_entries,
  }
}

/// The registers `op` reads, when it is a call, store or load: each one's
/// first access usually misses the cache (an index bucket, a row or a cell).
fn miss_reads(op: &NativeOp) -> Option<&[usize]> {
  match op {
    NativeOp::Call { args, .. } => Some(args),
    NativeOp::Store { value, .. } => Some(value),
    NativeOp::Load { pointer, .. } => Some(std::slice::from_ref(pointer)),
    _ => None,
  }
}

/// The registers `op` writes.
fn op_writes(op: &NativeOp) -> &[usize] {
  match op {
    NativeOp::Literal { dest, .. }
    | NativeOp::Neg { dest, .. }
    | NativeOp::Binary { dest, .. }
    | NativeOp::PtrEq { dest, .. }
    | NativeOp::Store { dest, .. } => std::slice::from_ref(dest),
    NativeOp::Copy { dest, .. }
    | NativeOp::Call { dest, .. }
    | NativeOp::Map { dest, .. }
    | NativeOp::Load { dest, .. }
    | NativeOp::Hint { dest, .. } => dest,
    _ => &[],
  }
}

/// The calls, stores and loads of the block at `start` whose first access
/// can be prefetched before another one runs: those whose operands are
/// final before an earlier call, store or load of the block. Each is keyed
/// by the entry after which its operands are final (`None`: the block's
/// start), where its prefetch is emitted, so the misses of independent
/// accesses overlap instead of following one another.
fn early_prefetches(
  entries: &[aiur::native::NativeEntry],
  start: usize,
  leader: impl Fn(usize) -> bool,
) -> std::collections::BTreeMap<Option<usize>, Vec<usize>> {
  let mut block = vec![];
  let mut i = start;
  loop {
    block.push(i);
    let e = &entries[i];
    if matches!(
      e.op,
      NativeOp::Jump { .. } | NativeOp::Return { .. } | NativeOp::Fail { .. }
    ) {
      break;
    }
    match e.next {
      Some(n) if !leader(n) => i = n,
      _ => break,
    }
  }
  let mut early = std::collections::BTreeMap::<_, Vec<_>>::new();
  // The position after which each register was last written, and the
  // position of the last call, store or load.
  let mut written = std::collections::HashMap::new();
  let mut last_miss = None;
  for (position, &i) in block.iter().enumerate() {
    let op = &entries[i].op;
    if let Some(reads) = miss_reads(op) {
      let ready = reads.iter().filter_map(|r| written.get(r)).copied().max();
      if last_miss.is_some_and(|miss| ready.is_none_or(|ready| ready < miss)) {
        early.entry(ready.map(|p: usize| block[p])).or_default().push(i);
      }
      last_miss = Some(position);
    }
    for &r in op_writes(op) {
      written.insert(r, position);
    }
  }
  early
}

/// Emit the prefetch of `e`'s first access.
fn prefetch(s: &mut String, id: usize, e: &aiur::native::NativeEntry) {
  let pc = e.pc;
  let _ = match &e.op {
    NativeOp::Call { function, args, .. } => writeln!(
      s,
      "rt.prefetch_call::<{}>({function}, &[{}]);",
      args.len(),
      regs(args)
    ),
    NativeOp::Store { value, .. } => {
      writeln!(s, "rt.prefetch_store::<{}>(&[{}]);", value.len(), regs(value))
    },
    NativeOp::Load { pointer, .. } => {
      writeln!(s, "rt.prefetch_load({id}, {pc}, r[{pointer}]);")
    },
    _ => Ok(()),
  };
}

struct Blake3CompressDirect {
  ret_pc: usize,
  total_ic: u64,
  range_map: usize,
  xor_map: usize,
  rot4_map: usize,
  rot7_map: usize,
}

#[allow(clippy::cast_possible_truncation)]
fn blake3_compress_ref_with_bumps(
  range_map: usize,
  xor_map: usize,
  rot4_map: usize,
  rot7_map: usize,
  raw: &[u8; 106],
) -> ([u8; 32], Vec<(usize, u16)>) {
  const IV: [u32; 4] = [0x6A09_E667, 0xBB67_AE85, 0x3C6E_F372, 0xA54F_F53A];
  const MSG_PERM: [usize; 16] =
    [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

  let mut bumps = Vec::with_capacity(930);
  bumps.push((range_map, u16::from(raw[104])));
  bumps.push((range_map, u16::from(raw[105])));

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

  let push4 = |bumps: &mut Vec<(usize, u16)>, map: usize, l: u32, r: u32| {
    let lb = l.to_le_bytes();
    let rb = r.to_le_bytes();
    for i in 0..4 {
      bumps.push((map, (u16::from(lb[i]) << 8) | u16::from(rb[i])));
    }
  };

  let mut g = |v: &mut [u32; 16],
               ai: usize,
               bi: usize,
               ci: usize,
               di: usize,
               mx: u32,
               my: u32| {
    v[ai] = v[ai].wrapping_add(v[bi]).wrapping_add(mx);
    push4(&mut bumps, xor_map, v[di], v[ai]);
    v[di] = (v[di] ^ v[ai]).rotate_right(16);
    v[ci] = v[ci].wrapping_add(v[di]);
    push4(&mut bumps, rot4_map, v[bi], v[ci]);
    v[bi] = (v[bi] ^ v[ci]).rotate_right(12);
    v[ai] = v[ai].wrapping_add(v[bi]).wrapping_add(my);
    push4(&mut bumps, xor_map, v[di], v[ai]);
    v[di] = (v[di] ^ v[ai]).rotate_right(8);
    v[ci] = v[ci].wrapping_add(v[di]);
    push4(&mut bumps, rot7_map, v[bi], v[ci]);
    v[bi] = (v[bi] ^ v[ci]).rotate_right(7);
  };

  for round in 0..7 {
    g(&mut v, 0, 4, 8, 12, m[0], m[1]);
    g(&mut v, 1, 5, 9, 13, m[2], m[3]);
    g(&mut v, 2, 6, 10, 14, m[4], m[5]);
    g(&mut v, 3, 7, 11, 15, m[6], m[7]);
    g(&mut v, 0, 5, 10, 15, m[8], m[9]);
    g(&mut v, 1, 6, 11, 12, m[10], m[11]);
    g(&mut v, 2, 7, 8, 13, m[12], m[13]);
    g(&mut v, 3, 4, 9, 14, m[14], m[15]);
    if round < 6 {
      m = std::array::from_fn(|i| m[MSG_PERM[i]]);
    }
  }

  let mut out = [0u8; 32];
  for w in 0..8 {
    push4(&mut bumps, xor_map, v[w], v[w + 8]);
    let x = (v[w] ^ v[w + 8]).to_le_bytes();
    out[w * 4..w * 4 + 4].copy_from_slice(&x);
  }
  bumps.sort_unstable();
  (out, bumps)
}

#[allow(clippy::too_many_arguments, clippy::cast_possible_truncation)]
fn eval_straight_line_blake3(
  f: &NativeFunction,
  source_code: &[aiur::bytecode::Instruction],
  modulus: u64,
  chain: &[usize],
  range_map: usize,
  xor_map: usize,
  rot4_map: usize,
  rot7_map: usize,
  input: &[u8; 106],
) -> Option<([u8; 32], Vec<(usize, u16)>)> {
  let m = u128::from(modulus);
  let mut r = vec![0u64; f.registers.max(f.inputs)];
  for (dst, &byte) in r.iter_mut().zip(input.iter()) {
    *dst = u64::from(byte);
  }
  for &(reg, val) in &f.initial {
    r[reg] = val % modulus;
  }
  let mut bumps = Vec::with_capacity(930);
  let read_u32 = |r: &[u64], ks: &[usize]| -> Option<u32> {
    let b0 = r[ks[0]];
    let b1 = r[ks[1]];
    let b2 = r[ks[2]];
    let b3 = r[ks[3]];
    if (b0 | b1 | b2 | b3) >= 256 {
      return None;
    }
    Some(u32::from_le_bytes([b0 as u8, b1 as u8, b2 as u8, b3 as u8]))
  };
  for &idx in chain {
    let e = &f.entries[idx];
    match &e.op {
      NativeOp::Literal { dest, value } => r[*dest] = *value % modulus,
      NativeOp::Copy { dest, source } => {
        let vals: Vec<u64> = source.iter().map(|&s| r[s]).collect();
        for (&d, v) in dest.iter().zip(vals) {
          r[d] = v;
        }
      },
      NativeOp::Neg { dest, source } => {
        let v = r[*source];
        r[*dest] = if v == 0 { 0 } else { modulus - v };
      },
      NativeOp::Binary { dest, operator, left, right } => {
        let a = u128::from(r[*left]);
        let b = u128::from(r[*right]);
        r[*dest] = match operator {
          Binary::Add => ((a + b) % m) as u64,
          Binary::Sub => ((a + m - b) % m) as u64,
          Binary::Mul => ((a * b) % m) as u64,
          Binary::Div => return None,
        };
      },
      NativeOp::Hint { key, dest } => {
        let sum = match source_code
          .get(e.pc)
          .and_then(DirectHint::match_instruction)?
        {
          DirectHint::U32Add => {
            read_u32(&r, &key[0..4])?.wrapping_add(read_u32(&r, &key[4..8])?)
          },
          DirectHint::U32Add3 => read_u32(&r, &key[0..4])?
            .wrapping_add(read_u32(&r, &key[4..8])?)
            .wrapping_add(read_u32(&r, &key[8..12])?),
          _ => return None,
        };
        for (&d, b) in dest.iter().zip(sum.to_le_bytes()) {
          r[d] = u64::from(b);
        }
      },
      NativeOp::Map { function, args, dest } => {
        if *function == range_map {
          let a = r[args[0]];
          if a >= 256 {
            return None;
          }
          bumps.push((range_map, a as u16));
          r[dest[0]] = a;
        } else {
          let a = r[args[0]];
          let b = r[args[1]];
          if (a | b) >= 256 {
            return None;
          }
          bumps.push((*function, ((a << 8) | b) as u16));
          let x = a ^ b;
          if *function == xor_map {
            r[dest[0]] = x;
          } else if *function == rot4_map {
            r[dest[0]] = x >> 4;
            r[dest[1]] = (x & 15) << 4;
          } else if *function == rot7_map {
            r[dest[0]] = x >> 7;
            r[dest[1]] = (x & 127) << 1;
          } else {
            return None;
          }
        }
      },
      NativeOp::Nop => {},
      NativeOp::Return { values } => {
        let mut out = [0u8; 32];
        for (dst, &reg) in out.iter_mut().zip(values.iter()) {
          let v = r[reg];
          if v >= 256 {
            return None;
          }
          *dst = v as u8;
        }
        bumps.sort_unstable();
        return Some((out, bumps));
      },
      _ => return None,
    }
  }
  None
}

/// Recognizes the compiled straight-line `Blake3::compress` (`106 -> 32`)
/// circuit and verifies both its structural invariants (single basic block,
/// exact hint and closed-form map counts) and concrete output + fixed-table
/// tally multiset equivalence against [`blake3_compress_ref_with_bumps`].
fn detect_blake3_compress_direct(
  program: &aiur::Program,
  plan: &NativePlan,
  closed: &[Option<ClosedForm>],
  id: usize,
  f: &NativeFunction,
) -> Option<Blake3CompressDirect> {
  if f.name != "Blake3::compress"
    || f.inputs != 106
    || f.outputs != 32
    || f.entries.is_empty()
  {
    return None;
  }
  let functions = plan.functions.len();
  let source_code = &program.functions[id].code;
  let mut chain = Vec::with_capacity(f.entries.len());
  let mut total_ic = 0u64;
  let mut add_hints = 0usize;
  let mut add3_hints = 0usize;
  let mut range_map: Option<usize> = None;
  let mut xor_map: Option<usize> = None;
  let mut rot4_map: Option<usize> = None;
  let mut rot7_map: Option<usize> = None;
  let mut range_bumps = 0usize;
  let mut xor_bumps = 0usize;
  let mut rot4_bumps = 0usize;
  let mut rot7_bumps = 0usize;
  let mut ret_pc: Option<usize> = None;

  let mut cur = 0usize;
  for _ in 0..f.entries.len() {
    let e = f.entries.get(cur)?;
    chain.push(cur);
    total_ic = total_ic.checked_add(e.instructions)?;
    match &e.op {
      NativeOp::Literal { .. }
      | NativeOp::Copy { .. }
      | NativeOp::Neg { .. }
      | NativeOp::Nop => {},
      NativeOp::Binary { operator, .. } => {
        if matches!(operator, Binary::Div) {
          return None;
        }
      },
      NativeOp::Hint { key, dest } => {
        match source_code.get(e.pc).and_then(DirectHint::match_instruction)? {
          DirectHint::U32Add if key.len() == 8 && dest.len() == 4 => {
            add_hints += 1;
          },
          DirectHint::U32Add3 if key.len() == 12 && dest.len() == 4 => {
            add3_hints += 1;
          },
          _ => return None,
        }
      },
      NativeOp::Map { function, args, dest } => {
        let form = closed.get((*function).checked_sub(functions)?)?.as_ref()?;
        let bind = |slot: &mut Option<usize>, count: &mut usize| -> bool {
          if let Some(prev) = *slot
            && prev != *function
          {
            return false;
          }
          *slot = Some(*function);
          *count += 1;
          true
        };
        if form.radix == [256]
          && form.outputs == ["a"]
          && args.len() == 1
          && dest.len() == 1
        {
          if !bind(&mut range_map, &mut range_bumps) {
            return None;
          }
        } else if form.radix == [256, 256]
          && form.outputs == ["a ^ b"]
          && args.len() == 2
          && dest.len() == 1
        {
          if !bind(&mut xor_map, &mut xor_bumps) {
            return None;
          }
        } else if form.radix == [256, 256]
          && form.outputs == ["(a ^ b) >> 4", "((a ^ b) & 15) << 4"]
          && args.len() == 2
          && dest.len() == 2
        {
          if !bind(&mut rot4_map, &mut rot4_bumps) {
            return None;
          }
        } else if form.radix == [256, 256]
          && form.outputs == ["(a ^ b) >> 7", "((a ^ b) & 127) << 1"]
          && args.len() == 2
          && dest.len() == 2
        {
          if !bind(&mut rot7_map, &mut rot7_bumps) {
            return None;
          }
        } else {
          return None;
        }
      },
      NativeOp::Return { values } if values.len() == 32 => {
        ret_pc = Some(e.pc);
        break;
      },
      _ => return None,
    }
    cur = e.next?;
  }

  let (
    Some(ret_pc),
    Some(range_map),
    Some(xor_map),
    Some(rot4_map),
    Some(rot7_map),
  ) = (ret_pc, range_map, xor_map, rot4_map, rot7_map)
  else {
    return None;
  };
  if add_hints != 112
    || add3_hints != 112
    || range_bumps != 2
    || xor_bumps != 480
    || rot4_bumps != 224
    || rot7_bumps != 224
  {
    return None;
  }
  if range_map == xor_map
    || range_map == rot4_map
    || range_map == rot7_map
    || xor_map == rot4_map
    || xor_map == rot7_map
    || rot4_map == rot7_map
  {
    return None;
  }

  // Verify exact output and fixed-table tally multiset on two distinct inputs.
  #[allow(clippy::cast_possible_truncation)]
  let vectors: [[u8; 106]; 2] = [
    std::array::from_fn(|i| ((i * 73 + 19) & 0xff) as u8),
    std::array::from_fn(|i| ((i * 137 + 211) & 0xff) as u8),
  ];
  for input in &vectors {
    let actual = eval_straight_line_blake3(
      f,
      source_code,
      plan.modulus,
      &chain,
      range_map,
      xor_map,
      rot4_map,
      rot7_map,
      input,
    )?;
    let expected = blake3_compress_ref_with_bumps(
      range_map, xor_map, rot4_map, rot7_map, input,
    );
    if actual != expected {
      return None;
    }
  }

  Some(Blake3CompressDirect {
    ret_pc,
    total_ic,
    range_map,
    xor_map,
    rot4_map,
    rot7_map,
  })
}

fn body(
  s: &mut String,
  vis: &str,
  chunk_size: Option<usize>,
  program: &aiur::Program,
  plan: &NativePlan,
  closed: &[Option<ClosedForm>],
  id: usize,
  f: &NativeFunction,
) {
  if let Some(fast) =
    detect_blake3_compress_direct(program, plan, closed, id, f)
  {
    let _ = writeln!(
      s,
      "#[inline(never)]\n\
       #[allow(non_snake_case, clippy::all)]\n\
       {vis}fn f_{id}<B: FieldBackend<Word = u64>>(rt: &mut Runtime<'_, B>, row: usize, a: [B::Element; 106]) \
       -> Result<[B::Element; 32], Failed> {{\n\
       if let Some(o) = rt.blake3_compress_direct({id}, row, {ret_pc}, {total_ic}, {range_map}, {xor_map}, {rot4_map}, {rot7_map}, &a)? {{\n\
       return Ok(o);\n\
       }}\n\
       f_{id}_slow::<B>(rt, row, a)\n\
       }}",
      ret_pc = fast.ret_pc,
      total_ic = fast.total_ic,
      range_map = fast.range_map,
      xor_map = fast.xor_map,
      rot4_map = fast.rot4_map,
      rot7_map = fast.rot7_map,
    );
    emit_body(
      s,
      "",
      &format!("f_{id}_slow"),
      "#[cold]\n",
      chunk_size,
      program,
      plan,
      closed,
      id,
      f,
    );
    return;
  }
  emit_body(
    s,
    vis,
    &format!("f_{id}"),
    "",
    chunk_size,
    program,
    plan,
    closed,
    id,
    f,
  );
}

#[allow(clippy::too_many_arguments)]
fn emit_body(
  s: &mut String,
  vis: &str,
  fn_name: &str,
  extra_attrs: &str,
  chunk_size: Option<usize>,
  program: &aiur::Program,
  plan: &NativePlan,
  closed: &[Option<ClosedForm>],
  id: usize,
  f: &NativeFunction,
) {
  let functions = plan.functions.len();
  let source_code = &program.functions[id].code;
  let entries = &f.entries;
  let mut preds = vec![0usize; entries.len()];
  let mut targets = vec![false; entries.len()];
  for e in entries {
    if let Some(n) = e.next {
      preds[n] += 1;
    }
    match &e.op {
      NativeOp::Branch { target, .. } | NativeOp::Jump { target } => {
        preds[*target] += 1;
        targets[*target] = true;
      },
      _ => {},
    }
  }
  let leader = |i: usize| i == 0 || targets[i] || preds[i] != 1;
  let _ = writeln!(
    s,
    "{extra_attrs}#[inline(never)]\n\
     #[allow(non_snake_case, unused_mut, unused_variables, unused_assignments, \
     unreachable_code, clippy::all)]\n\
     {vis}fn {fn_name}<B: FieldBackend<Word = u64>>(rt: &mut Runtime<'_, B>, row: usize, a: [B::Element; {n}]) \
     -> Result<[B::Element; {m}], Failed> {{\n\
     let fd = rt.field();\n\
     let mut r = [fd.zero(); {regs}];\n\
     let mut ic: u64 = 0;",
    n = f.inputs,
    m = f.outputs,
    regs = f.registers.max(f.inputs)
  );
  for i in 0..f.inputs {
    let _ = writeln!(s, "r[{i}] = a[{i}];");
  }
  for (r, v) in &f.initial {
    if *v != 0 {
      let _ = writeln!(s, "r[{r}] = fd.from_u64({v});");
    }
  }
  s.push_str("let mut s: usize = 0;\nloop {\nmatch s {\n");
  let closed_map = |op: &NativeOp| match op {
    NativeOp::Map { function, .. } => closed[*function - functions]
      .as_ref()
      .map(|form| (*function, form.radix.iter().product::<u64>())),
    _ => None,
  };
  for start in (0..entries.len()).filter(|&i| leader(i)) {
    let _ = writeln!(s, "{start} => {{");
    // Each block fetches the counters of the fixed tables it counts once.
    let mut tallied = std::collections::BTreeMap::new();
    let mut i = start;
    loop {
      let e = &entries[i];
      if let Some((map, rows)) = closed_map(&e.op) {
        tallied.insert(map, rows);
      }
      if matches!(
        e.op,
        NativeOp::Jump { .. } | NativeOp::Return { .. } | NativeOp::Fail { .. }
      ) {
        break;
      }
      match e.next {
        Some(n) if !leader(n) => i = n,
        _ => break,
      }
    }
    for (map, rows) in &tallied {
      let _ =
        writeln!(s, "let t_{map} = unsafe {{ rt.tally::<{rows}>({map}) }};");
    }
    let early = early_prefetches(entries, start, leader);
    for &j in early.get(&None).into_iter().flatten() {
      prefetch(s, id, &entries[j]);
    }
    let mut i = start;
    loop {
      let e = &entries[i];
      let pc = e.pc;
      let _ = writeln!(s, "ic += {};", e.instructions);
      let mut terminated = false;
      match &e.op {
        NativeOp::Literal { dest, value } => {
          let _ = writeln!(s, "r[{dest}] = fd.from_u64({value});");
        },
        NativeOp::Copy { dest, source } => {
          if let ([d], [src]) = (dest.as_slice(), source.as_slice()) {
            let _ = writeln!(s, "r[{d}] = r[{src}];");
          } else {
            let _ = writeln!(
              s,
              "{{ let t = [{}]; {} }}",
              regs(source),
              writes(dest, "t")
            );
          }
        },
        NativeOp::Neg { dest, source } => {
          let _ = writeln!(s, "r[{dest}] = fd.neg(r[{source}]);");
        },
        NativeOp::Binary { dest, operator, left, right } => {
          let _ = match operator {
            Binary::Add => {
              writeln!(s, "r[{dest}] = fd.add(r[{left}], r[{right}]);")
            },
            Binary::Sub => {
              writeln!(s, "r[{dest}] = fd.sub(r[{left}], r[{right}]);")
            },
            Binary::Mul => {
              writeln!(s, "r[{dest}] = fd.mul(r[{left}], r[{right}]);")
            },
            Binary::Div => writeln!(
              s,
              "r[{dest}] = rt.divide({id}, {pc}, r[{left}], r[{right}])?;"
            ),
          };
        },
        NativeOp::Guard { tests: t, message } => {
          if !t.is_empty() {
            let _ = writeln!(
              s,
              "if !({}) {{ return Err(rt.fail({id}, {pc}, {message:?})); }}",
              tests(t)
            );
          }
        },
        NativeOp::Branch { tests: t, target } => {
          let _ =
            writeln!(s, "if !({}) {{ s = {target}; continue; }}", tests(t));
        },
        NativeOp::Jump { target } => {
          let _ = writeln!(s, "s = {target}; continue;");
          terminated = true;
        },
        NativeOp::Call { function, args, dest } => {
          debug_assert!(*function < functions);
          let callee = match chunk_size {
            Some(cs) => format!("super::p{}::c_{function}", *function / cs),
            None => format!("c_{function}"),
          };
          let _ = writeln!(
            s,
            "{{ let o = {callee}::<B>(rt, {id}, {pc}, [{}])?; {} }}",
            regs(args),
            writes(dest, "o")
          );
        },
        NativeOp::Map { function, args, dest }
          if closed[*function - functions].is_some() =>
        {
          let form = closed[*function - functions].as_ref().unwrap();
          let names = ["a", "b"];
          let mut code = String::from("{ ");
          for (name, arg) in names.iter().zip(args) {
            let _ = write!(code, "let {name} = fd.to_u64(r[{arg}]); ");
          }
          let bounds = names
            .iter()
            .zip(&form.radix)
            .map(|(n, d)| format!("{n} < {d}"))
            .collect::<Vec<_>>()
            .join(" && ");
          let row = names
            .iter()
            .zip(&form.radix)
            .skip(1)
            .fold(String::from("a"), |row, (n, d)| {
              format!("({row}) * {d} + {n}")
            });
          let _ = write!(
            code,
            "if {bounds} {{ t_{function}.bump(({row}) as usize); "
          );
          if args.len() == 1 {
            code.push_str("let b = 0u64; ");
          }
          for (d, expr) in dest.iter().zip(&form.outputs) {
            let _ = write!(code, "r[{d}] = fd.from_u64({expr}); ");
          }
          let _ = write!(
            code,
            "}} else {{ let mut o = [fd.zero(); {}]; rt.map({id}, {pc}, {function}, &[{}], &mut o)?; {} }} }}",
            dest.len(),
            regs(args),
            writes(dest, "o")
          );
          let _ = writeln!(s, "{code}");
        },
        NativeOp::Map { function, args, dest } => {
          let _ = writeln!(
            s,
            "{{ let mut o = [fd.zero(); {}]; rt.map({id}, {pc}, {function}, &[{}], &mut o)?; {} }}",
            dest.len(),
            regs(args),
            writes(dest, "o")
          );
        },
        NativeOp::Store { value, dest } => {
          let _ = writeln!(
            s,
            "r[{dest}] = rt.store::<{}>({id}, {pc}, &[{}])?;",
            value.len(),
            regs(value)
          );
        },
        NativeOp::Load { pointer, dest } => {
          let _ = writeln!(
            s,
            "{{ let mut o = [fd.zero(); {}]; rt.load::<{}>({id}, {pc}, r[{pointer}], &mut o)?; {} }}",
            dest.len(),
            dest.len(),
            writes(dest, "o")
          );
        },
        NativeOp::Hint { key, dest } => {
          if let Some(direct) = source_code
            .get(pc)
            .and_then(DirectHint::match_instruction)
            .filter(|d| key.len() == d.inputs() && dest.len() == d.outputs())
          {
            let method = direct.runtime_method();
            let _ = writeln!(
              s,
              "{{ let o = rt.{method}({id}, {pc}, &[{}])?; {} }}",
              regs(key),
              writes(dest, "o")
            );
          } else if let Some(io) = source_code
            .get(pc)
            .and_then(DirectIoRead::match_instruction)
            .filter(|d| key.len() == 2 && dest.len() == d.outputs())
          {
            let out_len = io.outputs();
            let _ = writeln!(
              s,
              "{{ let o = rt.hint_io_read::<{out_len}>({id}, {pc}, &[{}])?; {} }}",
              regs(key),
              writes(dest, "o")
            );
          } else {
            let _ = writeln!(
              s,
              "{{ let mut o = [fd.zero(); {}]; rt.hint({id}, {pc}, &[{}], &mut o)?; {} }}",
              dest.len(),
              regs(key),
              writes(dest, "o")
            );
          }
        },
        NativeOp::Assert { left, right, message } => {
          if let ([a], [b]) = (left.as_slice(), right.as_slice()) {
            let _ = writeln!(
              s,
              "if r[{a}] != r[{b}] {{ let l = fd.to_u64(r[{a}]); let rv = fd.to_u64(r[{b}]); \
               let m = format!(\"{{}} (got=0x{{l:x}} ({{l}}), expected=0x{{rv:x}} ({{rv}}))\", {message:?}); \
               return Err(rt.fail({id}, {pc}, &m)); }}"
            );
          } else if !left.is_empty() {
            let pairs = left
              .iter()
              .zip(right)
              .map(|(a, b)| format!("(r[{a}], r[{b}])"))
              .collect::<Vec<_>>()
              .join(", ");
            let _ = writeln!(
              s,
              "for (idx, (lv, rv)) in [{pairs}].into_iter().enumerate() {{ \
               if lv != rv {{ let l = fd.to_u64(lv); let r_val = fd.to_u64(rv); \
               let m = format!(\"{{}} (word {{idx}}: got=0x{{l:x}} ({{l}}), expected=0x{{r_val:x}} ({{r_val}}))\", {message:?}); \
               return Err(rt.fail({id}, {pc}, &m)); }} }}"
            );
          }
        },
        NativeOp::Nop => {},
        NativeOp::Return { values } => {
          let _ = writeln!(
            s,
            "{{ let o = [{}]; rt.count(ic)?; rt.finish::<{}>({id}, row, {pc}, &o)?; return Ok(o); }}",
            regs(values),
            values.len()
          );
          terminated = true;
        },
        NativeOp::Fail { message } => {
          let _ = writeln!(s, "return Err(rt.fail({id}, {pc}, {message:?}));");
          terminated = true;
        },
        NativeOp::PtrEq { dest, left, right } => {
          let _ = writeln!(
            s,
            "r[{dest}] = fd.from_u64(u64::from(r[{left}] == r[{right}]));"
          );
        },
      }
      for &j in early.get(&Some(i)).into_iter().flatten() {
        prefetch(s, id, &entries[j]);
      }
      if terminated {
        break;
      }
      match e.next {
        Some(n) if !leader(n) => i = n,
        Some(n) => {
          let _ = writeln!(s, "s = {n}; continue;");
          break;
        },
        None => {
          let _ = writeln!(
            s,
            "return Err(rt.fail({id}, {pc}, \"control reached the end of the function\"));"
          );
          break;
        },
      }
    }
    s.push_str("}\n");
  }
  s.push_str("_ => unreachable!(\"invalid block\"),\n}\n}\n}\n");
}

#[cfg(test)]
mod tests {
  use aiur::{
    bytecode::{Entry, Function, Instruction, Program, Type, VERSION},
    value::IoType,
  };

  const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;

  #[test]
  fn assert_codegen_formats_mismatched_values_for_scalar_and_slice() {
    let pair = Type::Tuple { items: vec![Type::Field; 2] };
    let io_pair = IoType::Tuple { items: vec![IoType::Field; 2] };
    let program = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      functions: vec![
        Function {
          name: "scalar".into(),
          params: vec![Type::Field, Type::Field],
          result: Type::Field,
          registers: 2,
          code: vec![
            Instruction::AssertEq {
              left: vec![0],
              right: vec![1],
              message: Some("verifier returned non-1".into()),
              runtime_check: true,
            },
            Instruction::Ret { value: vec![0] },
          ],
        },
        Function {
          name: "slice".into(),
          params: vec![pair.clone(), pair],
          result: Type::Field,
          registers: 4,
          code: vec![
            Instruction::AssertEq {
              left: vec![0, 1],
              right: vec![2, 3],
              message: Some("pair mismatch".into()),
              runtime_check: true,
            },
            Instruction::Ret { value: vec![0] },
          ],
        },
      ],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![
        Entry {
          name: "scalar".into(),
          function: 0,
          inputs: vec![IoType::Field, IoType::Field],
          output: Some(IoType::Field),
        },
        Entry {
          name: "slice".into(),
          function: 1,
          inputs: vec![io_pair.clone(), io_pair],
          output: Some(IoType::Field),
        },
      ],
    }
    .check()
    .unwrap();

    let source = crate::native_executor(&program, "AssertDiag").unwrap();
    assert!(
      source.contains(
        "format!(\"{} (got=0x{l:x} ({l}), expected=0x{rv:x} ({rv}))\", \"verifier returned non-1\")"
      ),
      "{source}"
    );
    assert!(
      source.contains(
        "format!(\"{} (word {idx}: got=0x{l:x} ({l}), expected=0x{r_val:x} ({r_val}))\", \"pair mismatch\")"
      ),
      "{source}"
    );
  }

  #[test]
  fn direct_hint_codegen_emits_inline_methods_and_preserves_generic_fallback() {
    let fields = |n: usize| Type::Tuple { items: vec![Type::Field; n] };
    let io_fields = |n: usize| IoType::Tuple { items: vec![IoType::Field; n] };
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
        "f_u32_bytes",
        "u32.bytes",
        Type::Field,
        bytes.clone(),
        IoType::Field,
        io_bytes.clone(),
        1usize,
        4usize,
      ),
      (
        "f_u32_sub",
        "u32.sub",
        pair.clone(),
        bytes.clone(),
        io_pair.clone(),
        io_bytes.clone(),
        2,
        4,
      ),
      (
        "f_u32_add",
        "u32.add",
        words(2),
        bytes.clone(),
        io_words(2),
        io_bytes.clone(),
        8,
        4,
      ),
      (
        "f_u32_add3",
        "u32.add3",
        words(3),
        bytes.clone(),
        io_words(3),
        io_bytes.clone(),
        12,
        4,
      ),
      (
        "f_u32_lt",
        "u32.lt",
        pair.clone(),
        words(3),
        io_pair.clone(),
        io_words(3),
        2,
        12,
      ),
      (
        "f_bytes_le",
        "bytes_le",
        Type::Field,
        word8.clone(),
        IoType::Field,
        io_word8.clone(),
        1,
        8,
      ),
      (
        "f_divmod",
        "ixcc.divmod",
        pair.clone(),
        pair,
        io_pair.clone(),
        io_pair,
        2,
        2,
      ),
      (
        "f_divmod64",
        "ixcc.divmod64",
        Type::Tuple { items: vec![word8.clone(), word8] },
        bytes,
        IoType::Tuple { items: vec![io_word8.clone(), io_word8] },
        io_bytes,
        16,
        4,
      ),
      // Non-direct custom hint must stay on generic rt.hint.
      (
        "f_custom",
        "custom.io",
        Type::Field,
        Type::Field,
        IoType::Field,
        IoType::Field,
        1,
        1,
      ),
      // Wrong-signature u32.bytes must stay on generic rt.hint.
      (
        "f_wrong_sig",
        "u32.bytes",
        Type::Field,
        Type::Field,
        IoType::Field,
        IoType::Field,
        1,
        1,
      ),
      // Direct IO read hints (IxVM scalar + Stark 1/8/64-element reads).
      (
        "f_ixvm_read",
        "ixvm.io.read",
        fields(2),
        Type::Field,
        io_fields(2),
        IoType::Field,
        2,
        1,
      ),
      (
        "f_stark_read8",
        "stark.io.read8",
        fields(2),
        fields(8),
        io_fields(2),
        io_fields(8),
        2,
        8,
      ),
      (
        "f_stark_read64",
        "stark.io.read64",
        fields(2),
        fields(64),
        io_fields(2),
        io_fields(64),
        2,
        64,
      ),
      // Wrong-signature ixvm.io.read must stay on generic rt.hint.
      (
        "f_wrong_io",
        "ixvm.io.read",
        Type::Field,
        Type::Field,
        IoType::Field,
        IoType::Field,
        1,
        1,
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
      });
      entries.push(Entry {
        name: name.into(),
        function: id,
        inputs: vec![io_key],
        output: Some(io_out),
      });
    }

    let program = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      functions,
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries,
    }
    .check()
    .unwrap();

    let source = crate::native_executor(&program, "DirectHints").unwrap();
    for expected in [
      "rt.hint_u32_bytes(0, 0,",
      "rt.hint_u32_sub(1, 0,",
      "rt.hint_u32_add(2, 0,",
      "rt.hint_u32_add3(3, 0,",
      "rt.hint_u32_lt(4, 0,",
      "rt.hint_bytes_le(5, 0,",
      "rt.hint_ixcc_divmod(6, 0,",
      "rt.hint_ixcc_divmod64(7, 0,",
      "rt.hint(8, 0,",
      "rt.hint(9, 0,",
      "rt.hint_io_read::<1>(10, 0,",
      "rt.hint_io_read::<8>(11, 0,",
      "rt.hint_io_read::<64>(12, 0,",
      "rt.hint(13, 0,",
      "rt.begin_or_read::<2, 1>(caller, pc, 10,",
      "rt.begin_or_read::<2, 8>(caller, pc, 11,",
      "rt.begin::<2, 64>(caller, pc, 12,",
    ] {
      assert!(source.contains(expected), "missing {expected} in:\n{source}");
    }
  }

  #[test]
  fn large_program_partitions_functions_into_submodules() {
    let n = super::SUBMODULE_THRESHOLD + 4;
    let mut functions = Vec::with_capacity(n);
    for i in 0..n {
      let code = if i + 1 < n {
        vec![
          Instruction::Call { function: i + 1, args: vec![0], dest: vec![1] },
          Instruction::Ret { value: vec![1] },
        ]
      } else {
        vec![Instruction::Ret { value: vec![0] }]
      };
      functions.push(Function {
        name: format!("fn_{i}"),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 2,
        code,
      });
    }
    let program = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      functions,
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "root".into(),
        function: 0,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    }
    .check()
    .unwrap();
    let source = crate::native_executor(&program, "Chunked").unwrap();
    assert!(source.contains("mod p0 {"));
    assert!(source.contains("mod p1 {"));
    assert!(source.contains("p0::f_0::<B>(rt, row, a)?"));
    assert!(source.contains("super::p1::c_"));
  }

  #[test]
  fn compact_registers_shrinks_large_ssa_chain_and_preserves_branches_and_uninit()
   {
    use aiur::bytecode::Binary;
    use aiur::native::{NativeEntry, NativeFunction, NativeOp};
    // Build a 200-step straight-line SSA chain plus a branch reading an
    // uninitialized-zero register (r[5]) and a multi-dest copy.
    let mut entries = Vec::new();
    // Entry 0: branch on r[0] == 0 -> jump to entry 203 (reads uninit r[5])
    entries.push(NativeEntry {
      pc: 0,
      instructions: 1,
      op: NativeOp::Branch { tests: vec![(0, 1)], target: 203 },
      next: Some(1),
    });
    let mut prev = 0usize;
    for step in 0..200 {
      let dst = 10 + step;
      entries.push(NativeEntry {
        pc: step + 1,
        instructions: 1,
        op: NativeOp::Binary {
          dest: dst,
          operator: Binary::Add,
          left: prev,
          right: 1, // live input r[1]
        },
        next: Some(step + 2),
      });
      prev = dst;
    }
    // Entry 201: multi-dest copy reading (prev, r[5]) into (210, 211)
    entries.push(NativeEntry {
      pc: 201,
      instructions: 1,
      op: NativeOp::Copy { dest: vec![210, 211], source: vec![prev, 5] },
      next: Some(202),
    });
    // Entry 202: return [210, 211]
    entries.push(NativeEntry {
      pc: 202,
      instructions: 1,
      op: NativeOp::Return { values: vec![210, 211] },
      next: None,
    });
    // Entry 203: branch target returning uninitialized r[5] and initial r[6]
    entries.push(NativeEntry {
      pc: 203,
      instructions: 1,
      op: NativeOp::Return { values: vec![5, 6] },
      next: None,
    });

    let func = NativeFunction {
      name: "ssa_chain".into(),
      inputs: 2,
      outputs: 2,
      registers: 212,
      initial: vec![(6, 42), (7, 0), (8, 99)], // r[7]=0 and dead r[8] pruned
      entries,
    };
    let compacted = super::compact_registers(&func);
    assert!(
      compacted.registers <= 8,
      "212 SSA registers should compact to <=8, got {}",
      compacted.registers
    );
    // Live initial (r[6]=42) kept, dead r[8] and zero r[7] pruned.
    assert_eq!(compacted.initial.len(), 1);
    assert_eq!(compacted.initial[0].1, 42);
    // Uninitialized r[5] must never be overwritten by the chain before entry 201.
    let NativeOp::Return { values } = &compacted.entries[203].op else {
      panic!("expected return at 203");
    };
    let slot_r5 = values[0];
    let slot_r6 = values[1];
    assert_ne!(slot_r5, 0);
    assert_ne!(slot_r5, 1);
    assert_ne!(slot_r5, slot_r6);
    for e in &compacted.entries[1..=200] {
      let NativeOp::Binary { dest, .. } = e.op else {
        panic!("expected binary");
      };
      assert_ne!(
        dest, slot_r5,
        "chain clobbered live uninitialized-zero register slot {slot_r5}"
      );
    }
  }

  #[test]
  fn blake3_compress_ref_matches_empty_digest_and_rejects_bogus_body() {
    // Official BLAKE3 empty-message compression: IV as cv, zero block,
    // counter=0, block_len=0, flags = CHUNK_START(1) | CHUNK_END(2) | ROOT(8) = 11.
    let mut raw = [0u8; 106];
    let iv: [u32; 8] = [
      0x6A09_E667,
      0xBB67_AE85,
      0x3C6E_F372,
      0xA54F_F53A,
      0x510E_527F,
      0x9B05_688C,
      0x1F83_D9AB,
      0x5BE0_CD19,
    ];
    for (i, w) in iv.iter().enumerate() {
      raw[i * 4..i * 4 + 4].copy_from_slice(&w.to_le_bytes());
    }
    raw[104] = 0;
    raw[105] = 11;
    let (out, bumps) =
      super::blake3_compress_ref_with_bumps(10, 11, 12, 13, &raw);
    let expected: [u8; 32] = [
      0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6, 0xa0, 0x40, 0x4d, 0xea,
      0x36, 0xdc, 0xc9, 0x49, 0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7,
      0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62,
    ];
    assert_eq!(out, expected);
    assert_eq!(bumps.len(), 930);
    assert_eq!(bumps.iter().filter(|&&(m, _)| m == 10).count(), 2);
    assert_eq!(bumps.iter().filter(|&&(m, _)| m == 11).count(), 480);
    assert_eq!(bumps.iter().filter(|&&(m, _)| m == 12).count(), 224);
    assert_eq!(bumps.iter().filter(|&&(m, _)| m == 13).count(), 224);

    // A non-BLAKE3 function named `Blake3::compress` with signature 106 -> 32
    // must NOT emit `rt.blake3_compress_direct`.
    let fields = |n: usize| Type::Tuple { items: vec![Type::Field; n] };
    let io_fields = |n: usize| IoType::Tuple { items: vec![IoType::Field; n] };
    let program = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      functions: vec![Function {
        name: "Blake3::compress".into(),
        params: vec![fields(106)],
        result: fields(32),
        registers: 106,
        code: vec![Instruction::Ret { value: (0..32).collect() }],
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "compress".into(),
        function: 0,
        inputs: vec![io_fields(106)],
        output: Some(io_fields(32)),
      }],
    }
    .check()
    .unwrap();
    let source = crate::native_executor(&program, "FakeBlake3").unwrap();
    assert!(!source.contains("blake3_compress_direct"), "{source}");
  }
}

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
  /// Concrete `FieldBackend` type path; `None` emits a generic
  /// `impl<B> Kernel<B>`.
  pub(crate) backend: Option<&'a str>,
}

pub(crate) fn kernel(k: &Kernel<'_>) -> String {
  let mut s = String::new();
  let vis = if k.public { "pub " } else { "" };
  let name = k.name;
  let _ = writeln!(
    s,
    "#[doc = \"Generated native executor (fingerprint {fp}).\"]\n\
     #[derive(Clone, Copy, Debug, Default)]\n{vis}struct {name};",
    fp = k.fingerprint
  );
  s.push_str("const _: () = {\n");
  s.push_str(
    "#[allow(unused_imports)]\n\
     use ::aiur::native::{Begin, Failed, Kernel, Runtime, grow};\n\
     use ::aiur::field::FieldBackend;\n\
",
  );
  let concrete = k.backend.is_some();
  let (elem, call_turbofish) = if let Some(backend) = k.backend {
    let _ = writeln!(s, "type B = {backend};");
    s.push_str("type E = <B as FieldBackend>::Element;\n");
    let _ = writeln!(s, "impl Kernel<B> for {name} {{");
    ("E", "")
  } else {
    let _ =
      writeln!(s, "impl<B: FieldBackend<Word = u64>> Kernel<B> for {name} {{");
    ("B::Element", "::<B>")
  };
  let _ = writeln!(s, "const FINGERPRINT: &'static str = {:?};", k.fingerprint);
  let _ = writeln!(
    s,
    "fn run(rt: &mut Runtime<'_, B>, function: usize, row: usize, \
     args: &[{elem}], output: &mut Vec<{elem}>) -> Result<(), Failed> {{\n\
     match function {{"
  );
  for (id, f) in k.plan.functions.iter().enumerate() {
    let _ = writeln!(
      s,
      "{id} => {{ let a: [{elem}; {n}] = args.try_into().expect(\"argument width\"); \
       let o = f_{id}{call_turbofish}(rt, row, a)?; output.extend_from_slice(&o); }}",
      n = f.inputs
    );
  }
  s.push_str("_ => unreachable!(\"unknown function\"),\n}\nOk(())\n}\n}\n");
  let closed = closed_forms(k.program);
  for (id, f) in k.plan.functions.iter().enumerate() {
    call_wrapper(&mut s, id, f, concrete);
    body(&mut s, k.program, k.plan, &closed, id, f, concrete);
  }
  s.push_str("};\n");
  s
}

fn call_wrapper(s: &mut String, id: usize, f: &NativeFunction, concrete: bool) {
  let (n, m) = (f.inputs, f.outputs);
  let (generics, elem, call_turbofish) = if concrete {
    ("", "E", "")
  } else {
    ("<B: FieldBackend<Word = u64>>", "B::Element", "::<B>")
  };
  if m <= 8 {
    let _ = writeln!(
      s,
      "#[inline(never)]\n#[allow(non_snake_case, clippy::all)]\n\
       fn c_{id}{generics}(rt: &mut Runtime<'_, B>, caller: usize, pc: usize, \
       a: [{elem}; {n}]) -> Result<[{elem}; {m}], Failed> {{\n\
       let mut o = [rt.field().zero(); {m}];\n\
       match rt.begin_or_read::<{n}, {m}>(caller, pc, {id}, &a, &mut o)? {{\n\
       None => Ok(o),\n\
       Some(row) => grow(65536 + 2 * {regs} * ::core::mem::size_of::<{elem}>(), \
       || f_{id}{call_turbofish}(rt, row, a)),\n}}\n}}",
      regs = f.registers
    );
  } else {
    let _ = writeln!(
      s,
      "#[inline(never)]\n#[allow(non_snake_case, clippy::all)]\n\
       fn c_{id}{generics}(rt: &mut Runtime<'_, B>, caller: usize, pc: usize, \
       a: [{elem}; {n}]) -> Result<[{elem}; {m}], Failed> {{\n\
       match rt.begin::<{n}, {m}>(caller, pc, {id}, &a)? {{\n\
       Begin::Cached(row) => {{ let mut o = [rt.field().zero(); {m}]; \
       rt.read_output({id}, row, &mut o); Ok(o) }}\n\
       Begin::Started(row) => grow(65536 + 2 * {regs} * ::core::mem::size_of::<{elem}>(), \
       || f_{id}{call_turbofish}(rt, row, a)),\n}}\n}}",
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

fn body(
  s: &mut String,
  program: &aiur::Program,
  plan: &NativePlan,
  closed: &[Option<ClosedForm>],
  id: usize,
  f: &NativeFunction,
  concrete: bool,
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
  let (generics, elem, call_turbofish) = if concrete {
    ("", "E", "")
  } else {
    ("<B: FieldBackend<Word = u64>>", "B::Element", "::<B>")
  };
  let _ = writeln!(
    s,
    "#[inline(never)]\n\
     #[allow(non_snake_case, unused_mut, unused_variables, unused_assignments, \
     unreachable_code, clippy::all)]\n\
     fn f_{id}{generics}(rt: &mut Runtime<'_, B>, row: usize, a: [{elem}; {n}]) \
     -> Result<[{elem}; {m}], Failed> {{\n\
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
    let _ = writeln!(s, "r[{r}] = fd.from_u64({v});");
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
          let _ = writeln!(
            s,
            "{{ let o = c_{function}{call_turbofish}(rt, {id}, {pc}, [{}])?; {} }}",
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
  fn concrete_executor_emits_monomorphic_functions_and_same_fingerprint() {
    let program = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      functions: vec![
        Function {
          name: "callee".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 1,
          code: vec![Instruction::Ret { value: vec![0] }],
        },
        Function {
          name: "caller".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 2,
          code: vec![
            Instruction::Call { function: 0, args: vec![0], dest: vec![1] },
            Instruction::Ret { value: vec![1] },
          ],
        },
      ],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "caller".into(),
        function: 1,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    }
    .check()
    .unwrap();

    let generic = crate::native_executor(&program, "Sample").unwrap();
    let concrete = crate::native_executor_concrete(
      &program,
      "Sample",
      "::aiur::field::NativeField<::multi_stark::types::Val>",
    )
    .unwrap();

    assert_eq!(generic.lines().next(), concrete.lines().next());
    assert!(generic.contains("impl<B: FieldBackend<Word = u64>> Kernel<B>"));
    assert!(concrete.contains(
      "type B = ::aiur::field::NativeField<::multi_stark::types::Val>;"
    ));
    assert!(concrete.contains("type E = <B as FieldBackend>::Element;"));
    assert!(concrete.contains("impl Kernel<B> for Sample {"));
    assert!(concrete.contains("fn c_0(rt: &mut Runtime<'_, B>,"));
    assert!(concrete.contains("fn f_1(rt: &mut Runtime<'_, B>,"));
    assert!(concrete.contains("let o = c_0(rt, 1, 0, [r[0]])?;"));
    assert!(!concrete.contains("<B: FieldBackend"));
    assert!(!concrete.contains("::<B>"));
    assert!(crate::native_executor_concrete(&program, "Sample", "  ").is_err());
  }
}

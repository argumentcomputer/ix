//! Rust source for a native kernel.
//!
//! Each function is lowered through [`crate::opt::optimize_function`] (forward
//! constant propagation, path refinement, algebraic simplification, dead-code
//! elimination, dead-destination division lowering, switch collapsing,
//! read-only input promotion, and exact backward-liveness register compaction)
//! and emitted over a compacted local register array. Forward-only (acyclic)
//! CFGs are emitted directly as structured dominator-tree labeled blocks
//! (`'b_j: { ... }`, `break 'b_j;`) with zero block duplication and no state-
//! machine dispatch loop; cyclic CFGs fall back to a `match s` loop.
use crate::opt::{
  DomLayout, OptBlock, OptFunction, OptOp, OptTerm, PrefetchSpec, Val,
  block_early_prefetches, call_wrapper_entry_prefetches, compute_heavy_callees,
  compute_stack_plan, optimize_function, spec_same_target,
};
use aiur::bytecode::Binary;
use aiur::native::{
  DirectHint, DirectIoRead, NativeFunction, NativeOp, NativePlan,
};
use std::collections::{BTreeMap, BTreeSet};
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
    let (n, m) = (f.inputs, f.outputs);
    let _ = match m {
      0 => writeln!(
        s,
        "{id} => {{ let a: &[B::Element; {n}] = args.try_into().expect(\"argument width\"); \
         {target}::<B, false>(rt, row, a)?; }}"
      ),
      1 => writeln!(
        s,
        "{id} => {{ let a: &[B::Element; {n}] = args.try_into().expect(\"argument width\"); \
         let o = {target}::<B, false>(rt, row, a)?; output.push(o); }}"
      ),
      _ => writeln!(
        s,
        "{id} => {{ let a: &[B::Element; {n}] = args.try_into().expect(\"argument width\"); \
         let mut o = [rt.field().zero(); {m}]; {target}::<B, false>(rt, row, a, &mut o)?; \
         output.extend_from_slice(&o); }}"
      ),
    };
  }
  s.push_str(
    "_ => unreachable!(\"unknown function\"),\n}\nOk(())\n}\n\
     fn run_demand<B: FieldBackend<Word = u64>>(rt: &mut Runtime<'_, B>, function: usize, row: usize, \
     args: &[B::Element], output: &mut Vec<B::Element>) -> Result<(), Failed> {\n\
     match function {\n",
  );
  for (id, f) in k.plan.functions.iter().enumerate() {
    let target = match chunk_size {
      Some(cs) => format!("p{}::f_{id}", id / cs),
      None => format!("f_{id}"),
    };
    let (n, m) = (f.inputs, f.outputs);
    let _ = match m {
      0 => writeln!(
        s,
        "{id} => {{ let a: &[B::Element; {n}] = args.try_into().expect(\"argument width\"); \
         {target}::<B, true>(rt, row, a)?; }}"
      ),
      1 => writeln!(
        s,
        "{id} => {{ let a: &[B::Element; {n}] = args.try_into().expect(\"argument width\"); \
         let o = {target}::<B, true>(rt, row, a)?; output.push(o); }}"
      ),
      _ => writeln!(
        s,
        "{id} => {{ let a: &[B::Element; {n}] = args.try_into().expect(\"argument width\"); \
         let mut o = [rt.field().zero(); {m}]; {target}::<B, true>(rt, row, a, &mut o)?; \
         output.extend_from_slice(&o); }}"
      ),
    };
  }
  s.push_str("_ => unreachable!(\"unknown function\"),\n}\nOk(())\n}\n}\n");
  // Shared cold helpers kept out-of-line so hot blocks stay compact and
  // LLVM treats fallback/failure paths as cold.
  s.push_str(
    "#[cold]\n#[inline(never)]\n#[allow(dead_code)]\n\
     fn map_slow<B: FieldBackend<Word = u64>, const N: usize, const M: usize>(\
     rt: &mut Runtime<'_, B>, id: usize, pc: usize, map: usize, \
     args: &[B::Element; N]) -> Result<[B::Element; M], Failed> {\n\
     let mut o = [rt.field().zero(); M];\n\
     rt.map(id, pc, map, args, &mut o)?;\n\
     Ok(o)\n}\n\
     #[cold]\n#[inline(never)]\n#[allow(dead_code)]\n\
     fn map_slow_unit<B: FieldBackend<Word = u64>, const N: usize>(\
     rt: &mut Runtime<'_, B>, id: usize, pc: usize, map: usize, \
     args: &[B::Element; N]) -> Result<(), Failed> {\n\
     rt.map(id, pc, map, args, &mut [])\n}\n\
     #[cold]\n#[inline(never)]\n#[allow(dead_code)]\n\
     fn fail_assert_scalar<B: FieldBackend<Word = u64>>(\
     rt: &mut Runtime<'_, B>, id: usize, pc: usize, message: &str, \
     lv: B::Element, rv: B::Element) -> Failed {\n\
     let fd = rt.field();\n\
     let l = fd.to_u64(lv);\n\
     let r = fd.to_u64(rv);\n\
     let m = format!(\"{message} (got=0x{l:x} ({l}), expected=0x{r:x} ({r}))\");\n\
     rt.fail(id, pc, &m)\n}\n\
     #[cold]\n#[inline(never)]\n#[allow(dead_code)]\n\
     fn fail_assert_word<B: FieldBackend<Word = u64>>(\
     rt: &mut Runtime<'_, B>, id: usize, pc: usize, message: &str, \
     idx: usize, lv: B::Element, rv: B::Element) -> Failed {\n\
     let fd = rt.field();\n\
     let l = fd.to_u64(lv);\n\
     let r = fd.to_u64(rv);\n\
     let m = format!(\"{message} (word {idx}: got=0x{l:x} ({l}), expected=0x{r:x} ({r}))\");\n\
     rt.fail(id, pc, &m)\n}\n",
  );
  let closed = closed_forms(k.program);
  let optimized: Vec<OptFunction> = k
    .plan
    .functions
    .iter()
    .map(|f| optimize_function(f, k.plan.modulus, n_fns, &closed))
    .collect();
  let stack_plan = compute_stack_plan(&optimized);
  let is_heavy =
    compute_heavy_callees(k.plan, &optimized, &stack_plan, k.program);
  let leaf_plans: Vec<Option<PureLeafPlan>> = optimized
    .iter()
    .enumerate()
    .map(|(id, opt_f)| {
      detect_pure_leaf_plan(
        k.program,
        k.plan,
        &closed,
        id,
        &k.plan.functions[id],
        opt_f,
        stack_plan.skip_grow[id],
      )
    })
    .collect();
  if let Some(cs) = chunk_size {
    for (chunk_idx, chunk) in optimized.chunks(cs).enumerate() {
      let base = chunk_idx * cs;
      let _ = writeln!(
        s,
        "mod p{chunk_idx} {{\n\
         #[allow(unused_imports)]\n\
         use ::aiur::native::{{Begin, Failed, Runtime, grow}};\n\
         #[allow(unused_imports)]\n\
         use ::aiur::field::FieldBackend;"
      );
      for (offset, opt_f) in chunk.iter().enumerate() {
        let id = base + offset;
        let raw_f = &k.plan.functions[id];
        let entry_pf = call_wrapper_entry_prefetches(
          opt_f,
          stack_plan.skip_grow[id],
          &is_heavy,
        );
        call_wrapper(
          &mut s,
          "pub(super) ",
          id,
          opt_f,
          k.plan.no_memoize,
          raw_f.is_mutable,
          stack_plan.skip_grow[id],
          stack_plan.red_zone_base[id],
          &entry_pf,
          leaf_plans[id],
        );
        body(
          &mut s,
          "pub(super) ",
          Some(cs),
          k.program,
          k.plan,
          &closed,
          id,
          raw_f,
          opt_f,
          &is_heavy,
          &entry_pf,
          leaf_plans[id],
          &stack_plan.skip_grow,
        );
      }
      s.push_str("}\n");
    }
  } else {
    for (id, opt_f) in optimized.iter().enumerate() {
      let raw_f = &k.plan.functions[id];
      let entry_pf = call_wrapper_entry_prefetches(
        opt_f,
        stack_plan.skip_grow[id],
        &is_heavy,
      );
      call_wrapper(
        &mut s,
        "",
        id,
        opt_f,
        k.plan.no_memoize,
        raw_f.is_mutable,
        stack_plan.skip_grow[id],
        stack_plan.red_zone_base[id],
        &entry_pf,
        leaf_plans[id],
      );
      body(
        &mut s, "", None, k.program, k.plan, &closed, id, raw_f, opt_f,
        &is_heavy, &entry_pf, leaf_plans[id], &stack_plan.skip_grow,
      );
    }
  }
  s.push_str("}\n");
  s
}

fn emit_wrapper_val(v: Val) -> String {
  match v {
    Val::Arg(i) => format!("a[{i}]"),
    Val::Const(0) => "fd.zero()".into(),
    Val::Const(1) => "fd.one()".into(),
    Val::Const(c) => format!("fd.from_canonical_u64({c})"),
    Val::Reg(_) => unreachable!("wrapper prefetch cannot reference local reg"),
  }
}

fn emit_wrapper_prefetches(id: usize, specs: &[PrefetchSpec]) -> String {
  if specs.is_empty() {
    return String::new();
  }
  let needs_fd = specs.iter().any(|sp| match sp {
    PrefetchSpec::Load { pointer, .. } => matches!(pointer, Val::Const(_)),
    PrefetchSpec::Call { args, .. } => {
      args.iter().any(|v| matches!(v, Val::Const(_)))
    },
  });
  let mut p = String::new();
  if needs_fd {
    p.push_str("let fd = rt.field();\n");
  }
  for spec in specs {
    match spec {
      PrefetchSpec::Load { pc, pointer } => {
        let _ = writeln!(
          p,
          "rt.prefetch_load({id}, {pc}, {});",
          emit_wrapper_val(*pointer)
        );
      },
      PrefetchSpec::Call { function, args } => {
        let vals = args
          .iter()
          .map(|&v| emit_wrapper_val(v))
          .collect::<Vec<_>>()
          .join(", ");
        let _ = writeln!(
          p,
          "rt.prefetch_call::<{}>({function}, &[{vals}]);",
          args.len()
        );
      },
    }
  }
  p
}

#[allow(clippy::too_many_arguments)]
fn call_wrapper(
  s: &mut String,
  vis: &str,
  id: usize,
  f: &OptFunction,
  no_memoize: bool,
  is_mutable: bool,
  skip_grow: bool,
  red_zone_base: usize,
  entry_pf: &[PrefetchSpec],
  leaf_plan: Option<PureLeafPlan>,
) {
  let (n, m) = (f.inputs, f.outputs);
  let regs = f.registers;
  let pf = emit_wrapper_prefetches(id, entry_pf);
  let invoke = |extra_arg: &str| {
    if skip_grow {
      format!("f_{id}::<B, DEMAND>(rt, row, a{extra_arg})")
    } else {
      format!(
        "grow({red_zone_base} + 2 * {regs} * ::core::mem::size_of::<B::Element>(), \
         || f_{id}::<B, DEMAND>(rt, row, a{extra_arg}))"
      )
    }
  };
  let pf = if pf.is_empty() {
    pf
  } else if n == 2 && !no_memoize && !is_mutable {
    format!("if !DEMAND && !rt.has_direct_u8_pair({id}) {{\n{pf}}}\n")
  } else {
    format!("if !DEMAND {{\n{pf}}}\n")
  };
  if is_mutable {
    match m {
      0 => {
        let call = invoke("");
        let _ = writeln!(
          s,
          "#[inline(never)]\n#[allow(non_snake_case, dead_code, clippy::all)]\n\
           {vis}fn c_{id}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, caller: usize, pc: usize, \
           a: &[B::Element; {n}]) -> Result<(), Failed> {{\n\
           {pf}let row = rt.begin_mutable::<{n}>(caller, pc, {id}, a)?;\n\
           {call}\n}}"
        );
      },
      1 => {
        let call = invoke("");
        let _ = writeln!(
          s,
          "#[inline(never)]\n#[allow(non_snake_case, dead_code, clippy::all)]\n\
           {vis}fn c_{id}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, caller: usize, pc: usize, \
           a: &[B::Element; {n}]) -> Result<B::Element, Failed> {{\n\
           {pf}let row = rt.begin_mutable::<{n}>(caller, pc, {id}, a)?;\n\
           {call}\n}}"
        );
      },
      _ => {
        let call = invoke(", o");
        let _ = writeln!(
          s,
          "#[inline(never)]\n#[allow(non_snake_case, dead_code, clippy::all)]\n\
           {vis}fn c_{id}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, caller: usize, pc: usize, \
           a: &[B::Element; {n}], o: &mut [B::Element; {m}]) -> Result<(), Failed> {{\n\
           {pf}let row = rt.begin_mutable::<{n}>(caller, pc, {id}, a)?;\n\
           {call}\n}}"
        );
      },
    }
    return;
  }
  if no_memoize {
    match m {
      0 => {
        let call = invoke("");
        let _ = writeln!(
          s,
          "#[inline(never)]\n#[allow(non_snake_case, dead_code, clippy::all)]\n\
           {vis}fn c_{id}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, \
           a: &[B::Element; {n}]) -> Result<(), Failed> {{\n\
           {pf}let row = rt.begin_push_pure::<{n}>({id}, a);\n\
           {call}\n}}"
        );
      },
      1 => {
        let call = invoke("");
        let _ = writeln!(
          s,
          "#[inline(never)]\n#[allow(non_snake_case, dead_code, clippy::all)]\n\
           {vis}fn c_{id}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, \
           a: &[B::Element; {n}]) -> Result<B::Element, Failed> {{\n\
           {pf}let row = rt.begin_push_pure::<{n}>({id}, a);\n\
           {call}\n}}"
        );
      },
      _ => {
        let call = invoke(", o");
        let _ = writeln!(
          s,
          "#[inline(never)]\n#[allow(non_snake_case, dead_code, clippy::all)]\n\
           {vis}fn c_{id}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, \
           a: &[B::Element; {n}], o: &mut [B::Element; {m}]) -> Result<(), Failed> {{\n\
           {pf}let row = rt.begin_push_pure::<{n}>({id}, a);\n\
           {call}\n}}"
        );
      },
    }
    return;
  }
  if let Some(leaf) = leaf_plan {
    let sound_call = match (m, leaf.fast) {
      (0, Some(BytesLeFastLeaf::CheckU24 { range_map, total_ic })) => format!(
        "return rt.call_bytes_le_check_u24(caller, pc, {id}, {range_map}, {total_ic}, a, |rt, a| f_{id}_body::<B, false>(rt, a));"
      ),
      (0, Some(BytesLeFastLeaf::CheckU56 { range_map, total_ic })) => format!(
        "return rt.call_bytes_le_check_u56(caller, pc, {id}, {range_map}, {total_ic}, a, |rt, a| f_{id}_body::<B, false>(rt, a));"
      ),
      (2, Some(BytesLeFastLeaf::DivMod256_56 { range_map, total_ic })) => {
        format!(
          "return rt.call_bytes_le_divmod_256_56(caller, pc, {id}, {range_map}, {total_ic}, a, o, |rt, a, o| f_{id}_body::<B, false>(rt, a, o));"
        )
      },
      (2, Some(BytesLeFastLeaf::SubBorrow56 { range_map, total_ic })) => {
        format!(
          "return rt.call_bytes_le_sub_borrow_56(caller, pc, {id}, {range_map}, {total_ic}, a, o, |rt, a, o| f_{id}_body::<B, false>(rt, a, o));"
        )
      },
      (0, _) => format!(
        "return rt.call_pure_leaf::<{n}, 0, _>(caller, pc, {id}, a, &mut o, |rt, a, _o| f_{id}_body::<B, false>(rt, a));"
      ),
      (1, _) => format!(
        "rt.call_pure_leaf::<{n}, 1, _>(caller, pc, {id}, a, &mut o, |rt, a, o| {{ o[0] = f_{id}_body::<B, false>(rt, a)?; Ok(()) }})?;\nreturn Ok(o[0]);"
      ),
      (_, _) => format!(
        "return rt.call_pure_leaf::<{n}, {m}, _>(caller, pc, {id}, a, o, |rt, a, o| f_{id}_body::<B, false>(rt, a, o));"
      ),
    };
    match m {
      0 => {
        let _ = writeln!(
          s,
          "#[inline(never)]\n#[allow(non_snake_case, dead_code, clippy::all)]\n\
           {vis}fn c_{id}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, caller: usize, pc: usize, \
           a: &[B::Element; {n}]) -> Result<(), Failed> {{\n\
           let mut o = [rt.field().zero(); 0];\n\
           if !DEMAND {{\n{sound_call}\n}}\n\
           match rt.begin_or_read_mode::<{n}, 0, DEMAND>(caller, pc, {id}, a, &mut o)? {{\n\
           None => Ok(()),\n\
           Some(row) => f_{id}::<B, DEMAND>(rt, row, a),\n}}\n}}"
        );
      },
      1 => {
        let _ = writeln!(
          s,
          "#[inline(never)]\n#[allow(non_snake_case, dead_code, clippy::all)]\n\
           {vis}fn c_{id}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, caller: usize, pc: usize, \
           a: &[B::Element; {n}]) -> Result<B::Element, Failed> {{\n\
           let mut o = [rt.field().zero(); 1];\n\
           if !DEMAND {{\n{sound_call}\n}}\n\
           match rt.begin_or_read_mode::<{n}, 1, DEMAND>(caller, pc, {id}, a, &mut o)? {{\n\
           None => Ok(o[0]),\n\
           Some(row) => f_{id}::<B, DEMAND>(rt, row, a),\n}}\n}}"
        );
      },
      2..=8 => {
        let _ = writeln!(
          s,
          "#[inline(never)]\n#[allow(non_snake_case, dead_code, clippy::all)]\n\
           {vis}fn c_{id}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, caller: usize, pc: usize, \
           a: &[B::Element; {n}], o: &mut [B::Element; {m}]) -> Result<(), Failed> {{\n\
           if !DEMAND {{\n{sound_call}\n}}\n\
           match rt.begin_or_read_mode::<{n}, {m}, DEMAND>(caller, pc, {id}, a, o)? {{\n\
           None => Ok(()),\n\
           Some(row) => f_{id}::<B, DEMAND>(rt, row, a, o),\n}}\n}}"
        );
      },
      _ => unreachable!("pure leaf outputs <= 8"),
    }
    return;
  }
  let begin_or_read = |m_lit: usize, out_expr: &str| {
    format!(
      "rt.begin_or_read_mode::<{n}, {m_lit}, DEMAND>(caller, pc, {id}, a, {out_expr})?"
    )
  };
  let begin_wide =
    format!("rt.begin_mode::<{n}, {m}, DEMAND>(caller, pc, {id}, a)?");
  match m {
    0 => {
      let call = invoke("");
      let bor = begin_or_read(0, "&mut o");
      let _ = writeln!(
        s,
        "#[inline(never)]\n#[allow(non_snake_case, dead_code, clippy::all)]\n\
         {vis}fn c_{id}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, caller: usize, pc: usize, \
         a: &[B::Element; {n}]) -> Result<(), Failed> {{\n\
         {pf}let mut o = [rt.field().zero(); 0];\n\
         match {bor} {{\n\
         None => Ok(()),\n\
         Some(row) => {call},\n}}\n}}"
      );
    },
    1 => {
      let call = invoke("");
      let bor = begin_or_read(1, "&mut o");
      let _ = writeln!(
        s,
        "#[inline(never)]\n#[allow(non_snake_case, dead_code, clippy::all)]\n\
         {vis}fn c_{id}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, caller: usize, pc: usize, \
         a: &[B::Element; {n}]) -> Result<B::Element, Failed> {{\n\
         {pf}let mut o = [rt.field().zero(); 1];\n\
         match {bor} {{\n\
         None => Ok(o[0]),\n\
         Some(row) => {call},\n}}\n}}"
      );
    },
    2..=8 => {
      let call = invoke(", o");
      let bor = begin_or_read(m, "o");
      let _ = writeln!(
        s,
        "#[inline(never)]\n#[allow(non_snake_case, dead_code, clippy::all)]\n\
         {vis}fn c_{id}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, caller: usize, pc: usize, \
         a: &[B::Element; {n}], o: &mut [B::Element; {m}]) -> Result<(), Failed> {{\n\
         {pf}match {bor} {{\n\
         None => Ok(()),\n\
         Some(row) => {call},\n}}\n}}"
      );
    },
    _ => {
      let call = invoke(", o");
      let _ = writeln!(
        s,
        "#[inline(never)]\n#[allow(non_snake_case, dead_code, clippy::all)]\n\
         {vis}fn c_{id}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, caller: usize, pc: usize, \
         a: &[B::Element; {n}], o: &mut [B::Element; {m}]) -> Result<(), Failed> {{\n\
         {pf}match {begin_wide} {{\n\
         Begin::Cached(row) => {{ rt.read_output_mode::<DEMAND>({id}, row, o); Ok(()) }}\n\
         Begin::Started(row) => {call},\n}}\n}}"
      );
    },
  }
}

fn emit_val(v: Val) -> String {
  match v {
    Val::Reg(r) => format!("r{r}"),
    Val::Arg(i) => format!("arg[{i}]"),
    Val::Const(0) => "fd.zero()".into(),
    Val::Const(1) => "fd.one()".into(),
    Val::Const(c) => format!("fd.from_canonical_u64({c})"),
  }
}

fn emit_vals(list: &[Val]) -> String {
  list.iter().map(|&v| emit_val(v)).collect::<Vec<_>>().join(", ")
}

fn emit_tests(list: &[(Val, u64)]) -> String {
  if list.is_empty() {
    return "true".into();
  }
  list
    .iter()
    .map(|&(v, c)| format!("{} == {}", emit_val(v), emit_val(Val::Const(c))))
    .collect::<Vec<_>>()
    .join(" && ")
}

fn emit_opt_writes(dest: &[Option<usize>], source: &str) -> String {
  dest
    .iter()
    .enumerate()
    .filter_map(|(i, d)| d.map(|r| format!("r{r} = {source}[{i}];")))
    .collect::<Vec<_>>()
    .join(" ")
}

/// A fixed table whose rows the generated code can compute: the input table
/// lists every argument tuple once in mixed-radix order (first argument most
/// significant) and each output column equals one of [`CANDIDATES`] on every
/// row. Calls then cost arithmetic and one counter increment.
pub(crate) struct ClosedForm {
  pub(crate) radix: Vec<u64>,
  pub(crate) outputs: Vec<&'static str>,
  pub(crate) eval_fns: Vec<fn(u64, u64) -> u64>,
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
      let mut eval_fns = vec![];
      for c in 0..columns {
        let (name, f) = CANDIDATES.iter().find(|(_, f)| {
          inputs.iter().zip(outputs).all(|(input, output)| {
            output.len() == columns
              && f(input[0], input.get(1).copied().unwrap_or(0)) == output[c]
          })
        })?;
        forms.push(*name);
        eval_fns.push(*f);
      }
      Some(ClosedForm { radix, outputs: forms, eval_fns })
    })
    .collect()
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
  if plan.no_memoize
    || f.is_mutable
    || f.name != "Blake3::compress"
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

#[derive(Clone, Copy, Debug)]
struct B2Round1M1Direct {
  ret_pc: usize,
  total_ic: u64,
  xor_map: usize,
  split7_map: usize,
}

#[derive(Clone, Copy, Debug)]
struct B2Round2M1Direct {
  ret_pc: usize,
  total_ic: u64,
  xor_map: usize,
  split7_map: usize,
}

fn mod_inv_u64(a: u64, modulus: u64) -> Option<u64> {
  let mut t = 0i128;
  let mut new_t = 1i128;
  let mut r = i128::from(modulus);
  let mut new_r = i128::from(a % modulus);
  while new_r != 0 {
    let q = r / new_r;
    (t, new_t) = (new_t, t - q * new_t);
    (r, new_r) = (new_r, r - q * new_r);
  }
  if r != 1 {
    return None;
  }
  if t < 0 {
    t += i128::from(modulus);
  }
  u64::try_from(t).ok()
}

#[allow(clippy::cast_possible_truncation)]
fn b2_round1_m1_ref_with_bumps(
  xor_map: usize,
  split7_map: usize,
  input: &[u64; 104],
) -> ([u64; 81], Vec<(usize, u16)>) {
  let mut bumps = Vec::with_capacity(247);
  let push8 = |bumps: &mut Vec<(usize, u16)>, map: usize, l: u64, r: u64| {
    let lb = l.to_le_bytes();
    let rb = r.to_le_bytes();
    for i in 0..8 {
      bumps.push((map, (u16::from(lb[i]) << 8) | u16::from(rb[i])));
    }
  };
  let mut am_lo = [0u64; 4];
  let mut am_hi = [0u64; 4];
  for i in 0..4 {
    am_lo[i] = input[i * 2];
    am_hi[i] = input[i * 2 + 1];
  }
  let mut vb = [0u64; 4];
  for i in 0..4 {
    vb[i] = u64::from_le_bytes(std::array::from_fn(|j| input[8 + i * 8 + j] as u8));
  }
  let mut vc = [0u64; 4];
  for i in 0..4 {
    vc[i] = input[40 + i * 2] | (input[40 + i * 2 + 1] << 32);
  }
  let mut vd = [0u64; 4];
  for i in 0..4 {
    vd[i] = u64::from_le_bytes(std::array::from_fn(|j| input[48 + i * 8 + j] as u8));
  }
  let mut m0r = [0u64; 12];
  for i in 0..12 {
    m0r[i] = input[80 + i * 2] | (input[80 + i * 2 + 1] << 32);
  }

  let mut v = [0u64; 16];
  for i in 0..4 {
    let mut b = vb[i];
    let mut c = vc[i];
    let mut d = vd[i];
    let sum_lo = am_lo[i] + (b & 0xffff_ffff);
    let res_lo = sum_lo & 0xffff_ffff;
    let sum_hi = am_hi[i] + (b >> 32) + (sum_lo >> 32);
    let mut va = res_lo | ((sum_hi & 0xffff_ffff) << 32);
    push8(&mut bumps, xor_map, d, va);
    d = (d ^ va).rotate_right(32);
    c = c.wrapping_add(d);
    push8(&mut bumps, xor_map, b, c);
    b = (b ^ c).rotate_right(24);
    va = va.wrapping_add(b).wrapping_add(m0r[i]);
    push8(&mut bumps, xor_map, d, va);
    d = (d ^ va).rotate_right(16);
    c = c.wrapping_add(d);
    push8(&mut bumps, split7_map, b, c);
    b = (b ^ c).rotate_right(63);
    v[i] = va;
    v[4 + i] = b;
    v[8 + i] = c;
    v[12 + i] = d;
  }

  let mut g_full = |ai: usize, bi: usize, ci: usize, di: usize, x: u64, y: u64| {
    v[ai] = v[ai].wrapping_add(v[bi]).wrapping_add(x);
    push8(&mut bumps, xor_map, v[di], v[ai]);
    v[di] = (v[di] ^ v[ai]).rotate_right(32);
    v[ci] = v[ci].wrapping_add(v[di]);
    push8(&mut bumps, xor_map, v[bi], v[ci]);
    v[bi] = (v[bi] ^ v[ci]).rotate_right(24);
    v[ai] = v[ai].wrapping_add(v[bi]).wrapping_add(y);
    push8(&mut bumps, xor_map, v[di], v[ai]);
    v[di] = (v[di] ^ v[ai]).rotate_right(16);
    v[ci] = v[ci].wrapping_add(v[di]);
    push8(&mut bumps, split7_map, v[bi], v[ci]);
    v[bi] = (v[bi] ^ v[ci]).rotate_right(63);
  };
  g_full(0, 5, 10, 15, m0r[4], m0r[5]);
  g_full(1, 6, 11, 12, m0r[6], m0r[7]);
  g_full(2, 7, 8, 13, m0r[8], m0r[9]);

  // G7 deferred byte 7.
  v[3] = v[3].wrapping_add(v[4]).wrapping_add(m0r[10]);
  push8(&mut bumps, xor_map, v[14], v[3]);
  v[14] = (v[14] ^ v[3]).rotate_right(32);
  v[9] = v[9].wrapping_add(v[14]);
  push8(&mut bumps, xor_map, v[4], v[9]);
  v[4] = (v[4] ^ v[9]).rotate_right(24);
  let sum_lo = (v[3] & 0xffff_ffff) + (v[4] & 0xffff_ffff) + (m0r[11] & 0xffff_ffff);
  let res_lo = sum_lo & 0xffff_ffff;
  let sum_hi = (v[3] >> 32) + (v[4] >> 32) + (m0r[11] >> 32) + (sum_lo >> 32);
  let res_hi_lo3 = sum_hi & 0x00ff_ffff;
  let hi_rem = sum_hi >> 24;
  let d7 = v[14].to_le_bytes();
  let r7 = (res_lo | (res_hi_lo3 << 32)).to_le_bytes();
  for k in 0..7 {
    bumps.push((xor_map, (u16::from(d7[k]) << 8) | u16::from(r7[k])));
  }
  let v14_out = [
    d7[2] ^ r7[2],
    d7[3] ^ r7[3],
    d7[4] ^ r7[4],
    d7[5] ^ r7[5],
    d7[6] ^ r7[6],
    d7[7],
    d7[0] ^ r7[0],
    d7[1] ^ r7[1],
  ];

  let mut out = [0u64; 81];
  for i in 0..3 {
    out[i * 2] = v[i] & 0xffff_ffff;
    out[i * 2 + 1] = v[i] >> 32;
  }
  out[6] = res_lo;
  out[7] = res_hi_lo3;
  for i in 0..4 {
    let bytes = v[4 + i].to_le_bytes();
    for j in 0..8 {
      out[8 + i * 8 + j] = u64::from(bytes[j]);
    }
  }
  for i in 0..4 {
    out[40 + i * 2] = v[8 + i] & 0xffff_ffff;
    out[40 + i * 2 + 1] = v[8 + i] >> 32;
  }
  for (idx, word) in [(0usize, v[12]), (1usize, v[13]), (3usize, v[15])] {
    let bytes = word.to_le_bytes();
    for j in 0..8 {
      out[48 + idx * 8 + j] = u64::from(bytes[j]);
    }
  }
  for j in 0..8 {
    out[64 + j] = u64::from(v14_out[j]);
  }
  out[80] = hi_rem;
  bumps.sort_unstable();
  (out, bumps)
}

#[allow(clippy::too_many_arguments, clippy::cast_possible_truncation)]
fn eval_straight_line_b2_round<const IN: usize>(
  f: &NativeFunction,
  source_code: &[aiur::bytecode::Instruction],
  modulus: u64,
  chain: &[usize],
  xor_map: usize,
  split7_map: usize,
  input: &[u64; IN],
) -> Option<([u64; 81], Vec<(usize, u16)>)> {
  let m = u128::from(modulus);
  let mut r = vec![0u64; f.registers.max(f.inputs)];
  for (dst, &val) in r.iter_mut().zip(input.iter()) {
    *dst = val % modulus;
  }
  for &(reg, val) in &f.initial {
    r[reg] = val % modulus;
  }
  let mut bumps = Vec::with_capacity(512);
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
          Binary::Div => {
            let inv = u128::from(mod_inv_u64(r[*right], modulus)?);
            ((a * inv) % m) as u64
          },
        };
      },
      NativeOp::Guard { tests, .. } => {
        for &(reg, expected) in tests {
          if r[reg] != expected % modulus {
            return None;
          }
        }
      },
      NativeOp::Assert { left, right, .. } => {
        if left.len() != right.len() {
          return None;
        }
        for (&l, &ri) in left.iter().zip(right.iter()) {
          if r[l] != r[ri] {
            return None;
          }
        }
      },
      NativeOp::Hint { key, dest } => {
        if source_code.get(e.pc).and_then(DirectHint::match_instruction)
          != Some(DirectHint::U32Bytes)
          || key.len() != 1
          || dest.len() != 4
        {
          return None;
        }
        let val = r[key[0]];
        for (i, &d) in dest.iter().enumerate() {
          r[d] = (val >> (i * 8)) & 0xff;
        }
      },
      NativeOp::Map { function, args, dest } => {
        if args.len() != 2 {
          return None;
        }
        let a = r[args[0]];
        let b = r[args[1]];
        if (a | b) >= 256 {
          return None;
        }
        let key = ((a << 8) | b) as u16;
        bumps.push((*function, key));
        if *function == xor_map && dest.len() == 1 {
          r[dest[0]] = a ^ b;
        } else if *function == split7_map && dest.len() == 2 {
          let x = a ^ b;
          r[dest[0]] = x >> 7;
          r[dest[1]] = (x & 127) << 1;
        } else {
          return None;
        }
      },
      NativeOp::Nop => {},
      NativeOp::Return { values } => {
        if values.len() != 81 {
          return None;
        }
        let mut out = [0u64; 81];
        for (dst, &reg) in out.iter_mut().zip(values.iter()) {
          *dst = r[reg];
        }
        bumps.sort_unstable();
        return Some((out, bumps));
      },
      _ => return None,
    }
  }
  None
}

/// Recognizes the compiled straight-line `MmcsV7::b2_round1_m1` (`104 -> 81`)
/// circuit and verifies both its structural invariants (single basic block,
/// exact `u32.bytes` hint and closed-form map counts) and concrete output +
/// fixed-table tally multiset equivalence against
/// [`b2_round1_m1_ref_with_bumps`].
fn detect_b2_round1_m1_direct(
  program: &aiur::Program,
  plan: &NativePlan,
  closed: &[Option<ClosedForm>],
  id: usize,
  f: &NativeFunction,
) -> Option<B2Round1M1Direct> {
  if plan.no_memoize
    || f.is_mutable
    || f.name != "MmcsV7::b2_round1_m1"
    || f.inputs != 104
    || f.outputs != 81
    || plan.modulus <= (3u64 << 32)
    || f.entries.is_empty()
  {
    return None;
  }
  let functions = plan.functions.len();
  let source_code = &program.functions[id].code;
  let mut chain = Vec::with_capacity(f.entries.len());
  let mut total_ic = 0u64;
  let mut u32_bytes_hints = 0usize;
  let mut xor_map: Option<usize> = None;
  let mut split7_map: Option<usize> = None;
  let mut xor_bumps = 0usize;
  let mut split7_bumps = 0usize;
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
      | NativeOp::Binary { .. }
      | NativeOp::Guard { .. }
      | NativeOp::Assert { .. }
      | NativeOp::Nop => {},
      NativeOp::Hint { key, dest } => {
        match source_code.get(e.pc).and_then(DirectHint::match_instruction)? {
          DirectHint::U32Bytes if key.len() == 1 && dest.len() == 4 => {
            u32_bytes_hints += 1;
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
        if form.radix == [256, 256]
          && form.outputs == ["a ^ b"]
          && args.len() == 2
          && dest.len() == 1
        {
          if !bind(&mut xor_map, &mut xor_bumps) {
            return None;
          }
        } else if form.radix == [256, 256]
          && form.outputs == ["(a ^ b) >> 7", "((a ^ b) & 127) << 1"]
          && args.len() == 2
          && dest.len() == 2
        {
          if !bind(&mut split7_map, &mut split7_bumps) {
            return None;
          }
        } else {
          return None;
        }
      },
      NativeOp::Return { values } if values.len() == 81 => {
        ret_pc = Some(e.pc);
        break;
      },
      _ => return None,
    }
    cur = e.next?;
  }

  let (Some(ret_pc), Some(xor_map), Some(split7_map)) =
    (ret_pc, xor_map, split7_map)
  else {
    return None;
  };
  if u32_bytes_hints != 62
    || xor_bumps != 191
    || split7_bumps != 56
    || xor_map == split7_map
  {
    return None;
  }

  // Verify exact output and fixed-table tally multiset on two distinct vectors
  // exercising carry-out = 2 on fused `am` limbs and deferred G7 byte-7 `hi_rem`.
  let make_vec = |seed: u64, force_high_am: bool| -> [u64; 104] {
    let mut inp = [0u64; 104];
    for i in 0..8 {
      let base = seed.wrapping_mul((i as u64) + 17) ^ 0x9e37_79b9_7f4a_7c15;
      inp[i] = if force_high_am {
        (1u64 << 32) + (base & 0xffff_fffe)
      } else {
        (base & 0xffff_ffff) + ((base >> 32) & 0xffff_ffff)
      };
    }
    for i in 8..40 {
      inp[i] = (seed.wrapping_mul(31).wrapping_add(i as u64 * 73)) & 0xff;
    }
    for i in 40..48 {
      inp[i] = (seed.wrapping_mul((i as u64) + 3) ^ 0xa5a5_5a5a) & 0xffff_ffff;
    }
    for i in 48..80 {
      inp[i] = (seed.wrapping_mul(19).wrapping_add(i as u64 * 137)) & 0xff;
    }
    for i in 80..104 {
      inp[i] = (seed.wrapping_mul((i as u64) + 11) ^ 0x55aa_ff00) & 0xffff_ffff;
    }
    inp
  };
  let vectors = [make_vec(0x1234_5678, false), make_vec(0xfedc_ba98, true)];
  for input in &vectors {
    let actual = eval_straight_line_b2_round::<104>(
      f,
      source_code,
      plan.modulus,
      &chain,
      xor_map,
      split7_map,
      input,
    )?;
    let expected = b2_round1_m1_ref_with_bumps(xor_map, split7_map, input);
    if actual != expected {
      return None;
    }
  }

  Some(B2Round1M1Direct { ret_pc, total_ic, xor_map, split7_map })
}

#[allow(clippy::cast_possible_truncation)]
fn b2_round2_m1_ref_with_bumps(
  xor_map: usize,
  split7_map: usize,
  input: &[u64; 136],
) -> ([u64; 81], Vec<(usize, u16)>) {
  let mut bumps = Vec::with_capacity(503);
  let push8 = |bumps: &mut Vec<(usize, u16)>, map: usize, l: u64, r: u64| {
    let lb = l.to_le_bytes();
    let rb = r.to_le_bytes();
    for i in 0..8 {
      bumps.push((map, (u16::from(lb[i]) << 8) | u16::from(rb[i])));
    }
  };
  let mut am_lo = [0u64; 4];
  let mut am_hi = [0u64; 4];
  for i in 0..4 {
    am_lo[i] = input[i * 2];
    am_hi[i] = input[i * 2 + 1];
  }
  let mut vb = [0u64; 4];
  for i in 0..4 {
    vb[i] = u64::from_le_bytes(std::array::from_fn(|j| input[8 + i * 8 + j] as u8));
  }
  let mut vc = [0u64; 4];
  for i in 0..4 {
    vc[i] = input[40 + i * 2] | (input[40 + i * 2 + 1] << 32);
  }
  let mut vd = [0u64; 4];
  for i in 0..4 {
    vd[i] = u64::from_le_bytes(std::array::from_fn(|j| input[48 + i * 8 + j] as u8));
  }
  let mut m0r = [0u64; 12];
  for i in 0..12 {
    m0r[i] = input[80 + i * 2] | (input[80 + i * 2 + 1] << 32);
  }
  let mut m1 = [0u64; 16];
  for i in 0..16 {
    m1[i] = input[104 + i * 2] | (input[104 + i * 2 + 1] << 32);
  }

  let mut v = [0u64; 16];
  for i in 0..4 {
    let mut b = vb[i];
    let mut c = vc[i];
    let mut d = vd[i];
    let sum_lo = am_lo[i] + (b & 0xffff_ffff);
    let res_lo = sum_lo & 0xffff_ffff;
    let sum_hi = am_hi[i] + (b >> 32) + (sum_lo >> 32);
    let mut va = res_lo | ((sum_hi & 0xffff_ffff) << 32);
    push8(&mut bumps, xor_map, d, va);
    d = (d ^ va).rotate_right(32);
    c = c.wrapping_add(d);
    push8(&mut bumps, xor_map, b, c);
    b = (b ^ c).rotate_right(24);
    va = va.wrapping_add(b).wrapping_add(m0r[i]);
    push8(&mut bumps, xor_map, d, va);
    d = (d ^ va).rotate_right(16);
    c = c.wrapping_add(d);
    push8(&mut bumps, split7_map, b, c);
    b = (b ^ c).rotate_right(63);
    v[i] = va;
    v[4 + i] = b;
    v[8 + i] = c;
    v[12 + i] = d;
  }

  let mut g_full = |ai: usize, bi: usize, ci: usize, di: usize, x: u64, y: u64| {
    v[ai] = v[ai].wrapping_add(v[bi]).wrapping_add(x);
    push8(&mut bumps, xor_map, v[di], v[ai]);
    v[di] = (v[di] ^ v[ai]).rotate_right(32);
    v[ci] = v[ci].wrapping_add(v[di]);
    push8(&mut bumps, xor_map, v[bi], v[ci]);
    v[bi] = (v[bi] ^ v[ci]).rotate_right(24);
    v[ai] = v[ai].wrapping_add(v[bi]).wrapping_add(y);
    push8(&mut bumps, xor_map, v[di], v[ai]);
    v[di] = (v[di] ^ v[ai]).rotate_right(16);
    v[ci] = v[ci].wrapping_add(v[di]);
    push8(&mut bumps, split7_map, v[bi], v[ci]);
    v[bi] = (v[bi] ^ v[ci]).rotate_right(63);
  };
  // Round 1 diagonal half (all 4 full).
  g_full(0, 5, 10, 15, m0r[4], m0r[5]);
  g_full(1, 6, 11, 12, m0r[6], m0r[7]);
  g_full(2, 7, 8, 13, m0r[8], m0r[9]);
  g_full(3, 4, 9, 14, m0r[10], m0r[11]);
  // Round 2 column half (all 4 full).
  g_full(0, 4, 8, 12, m1[0], m1[1]);
  g_full(1, 5, 9, 13, m1[2], m1[3]);
  g_full(2, 6, 10, 14, m1[4], m1[5]);
  g_full(3, 7, 11, 15, m1[6], m1[7]);
  // Round 2 diagonal half (G12..G14 full, G15 deferred byte 7).
  g_full(0, 5, 10, 15, m1[8], m1[9]);
  g_full(1, 6, 11, 12, m1[10], m1[11]);
  g_full(2, 7, 8, 13, m1[12], m1[13]);

  v[3] = v[3].wrapping_add(v[4]).wrapping_add(m1[14]);
  push8(&mut bumps, xor_map, v[14], v[3]);
  v[14] = (v[14] ^ v[3]).rotate_right(32);
  v[9] = v[9].wrapping_add(v[14]);
  push8(&mut bumps, xor_map, v[4], v[9]);
  v[4] = (v[4] ^ v[9]).rotate_right(24);
  let sum_lo = (v[3] & 0xffff_ffff) + (v[4] & 0xffff_ffff) + (m1[15] & 0xffff_ffff);
  let res_lo = sum_lo & 0xffff_ffff;
  let sum_hi = (v[3] >> 32) + (v[4] >> 32) + (m1[15] >> 32) + (sum_lo >> 32);
  let res_hi_lo3 = sum_hi & 0x00ff_ffff;
  let hi_rem = sum_hi >> 24;
  let d7 = v[14].to_le_bytes();
  let r7 = (res_lo | (res_hi_lo3 << 32)).to_le_bytes();
  for k in 0..7 {
    bumps.push((xor_map, (u16::from(d7[k]) << 8) | u16::from(r7[k])));
  }
  let v14_out = [
    d7[2] ^ r7[2],
    d7[3] ^ r7[3],
    d7[4] ^ r7[4],
    d7[5] ^ r7[5],
    d7[6] ^ r7[6],
    d7[7],
    d7[0] ^ r7[0],
    d7[1] ^ r7[1],
  ];

  let mut out = [0u64; 81];
  for i in 0..3 {
    out[i * 2] = v[i] & 0xffff_ffff;
    out[i * 2 + 1] = v[i] >> 32;
  }
  out[6] = res_lo;
  out[7] = res_hi_lo3;
  for i in 0..4 {
    let bytes = v[4 + i].to_le_bytes();
    for j in 0..8 {
      out[8 + i * 8 + j] = u64::from(bytes[j]);
    }
  }
  for i in 0..4 {
    out[40 + i * 2] = v[8 + i] & 0xffff_ffff;
    out[40 + i * 2 + 1] = v[8 + i] >> 32;
  }
  for (idx, word) in [(0usize, v[12]), (1usize, v[13]), (3usize, v[15])] {
    let bytes = word.to_le_bytes();
    for j in 0..8 {
      out[48 + idx * 8 + j] = u64::from(bytes[j]);
    }
  }
  for j in 0..8 {
    out[64 + j] = u64::from(v14_out[j]);
  }
  out[80] = hi_rem;
  bumps.sort_unstable();
  (out, bumps)
}

/// Recognizes the compiled straight-line `MmcsV7::b2_round2_m1` (`136 -> 81`)
/// circuit and verifies both its structural invariants (single basic block,
/// exact `u32.bytes` hint and closed-form map counts) and concrete output +
/// fixed-table tally multiset equivalence against
/// [`b2_round2_m1_ref_with_bumps`].
fn detect_b2_round2_m1_direct(
  program: &aiur::Program,
  plan: &NativePlan,
  closed: &[Option<ClosedForm>],
  id: usize,
  f: &NativeFunction,
) -> Option<B2Round2M1Direct> {
  if plan.no_memoize
    || f.is_mutable
    || f.name != "MmcsV7::b2_round2_m1"
    || f.inputs != 136
    || f.outputs != 81
    || plan.modulus <= (3u64 << 32)
    || f.entries.is_empty()
  {
    return None;
  }
  let functions = plan.functions.len();
  let source_code = &program.functions[id].code;
  let mut chain = Vec::with_capacity(f.entries.len());
  let mut total_ic = 0u64;
  let mut u32_bytes_hints = 0usize;
  let mut xor_map: Option<usize> = None;
  let mut split7_map: Option<usize> = None;
  let mut xor_bumps = 0usize;
  let mut split7_bumps = 0usize;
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
      | NativeOp::Binary { .. }
      | NativeOp::Guard { .. }
      | NativeOp::Assert { .. }
      | NativeOp::Nop => {},
      NativeOp::Hint { key, dest } => {
        match source_code.get(e.pc).and_then(DirectHint::match_instruction)? {
          DirectHint::U32Bytes if key.len() == 1 && dest.len() == 4 => {
            u32_bytes_hints += 1;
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
        if form.radix == [256, 256]
          && form.outputs == ["a ^ b"]
          && args.len() == 2
          && dest.len() == 1
        {
          if !bind(&mut xor_map, &mut xor_bumps) {
            return None;
          }
        } else if form.radix == [256, 256]
          && form.outputs == ["(a ^ b) >> 7", "((a ^ b) & 127) << 1"]
          && args.len() == 2
          && dest.len() == 2
        {
          if !bind(&mut split7_map, &mut split7_bumps) {
            return None;
          }
        } else {
          return None;
        }
      },
      NativeOp::Return { values } if values.len() == 81 => {
        ret_pc = Some(e.pc);
        break;
      },
      _ => return None,
    }
    cur = e.next?;
  }

  let (Some(ret_pc), Some(xor_map), Some(split7_map)) =
    (ret_pc, xor_map, split7_map)
  else {
    return None;
  };
  if u32_bytes_hints != 126
    || xor_bumps != 383
    || split7_bumps != 120
    || xor_map == split7_map
  {
    return None;
  }

  let make_vec = |seed: u64, force_high_am: bool| -> [u64; 136] {
    let mut inp = [0u64; 136];
    for i in 0..8 {
      let base = seed.wrapping_mul((i as u64) + 17) ^ 0x9e37_79b9_7f4a_7c15;
      inp[i] = if force_high_am {
        (1u64 << 32) + (base & 0xffff_fffe)
      } else {
        (base & 0xffff_ffff) + ((base >> 32) & 0xffff_ffff)
      };
    }
    for i in 8..40 {
      inp[i] = (seed.wrapping_mul(31).wrapping_add(i as u64 * 73)) & 0xff;
    }
    for i in 40..48 {
      inp[i] = (seed.wrapping_mul((i as u64) + 3) ^ 0xa5a5_5a5a) & 0xffff_ffff;
    }
    for i in 48..80 {
      inp[i] = (seed.wrapping_mul(19).wrapping_add(i as u64 * 137)) & 0xff;
    }
    for i in 80..136 {
      inp[i] = (seed.wrapping_mul((i as u64) + 11) ^ 0x55aa_ff00) & 0xffff_ffff;
    }
    inp
  };
  let vectors = [make_vec(0x1234_5678, false), make_vec(0xfedc_ba98, true)];
  for input in &vectors {
    let actual = eval_straight_line_b2_round::<136>(
      f,
      source_code,
      plan.modulus,
      &chain,
      xor_map,
      split7_map,
      input,
    )?;
    let expected = b2_round2_m1_ref_with_bumps(xor_map, split7_map, input);
    if actual != expected {
      return None;
    }
  }

  Some(B2Round2M1Direct { ret_pc, total_ic, xor_map, split7_map })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BytesLeFastLeaf {
  CheckU24 { range_map: usize, total_ic: u64 },
  CheckU56 { range_map: usize, total_ic: u64 },
  DivMod256_56 { range_map: usize, total_ic: u64 },
  SubBorrow56 { range_map: usize, total_ic: u64 },
}

#[derive(Clone, Copy, Debug)]
struct PureLeafPlan {
  fast: Option<BytesLeFastLeaf>,
}

fn type_is_all_field(ty: &aiur::bytecode::Type) -> bool {
  match ty {
    aiur::bytecode::Type::Field => true,
    aiur::bytecode::Type::Tuple { items } => {
      items.iter().all(type_is_all_field)
    },
    _ => false,
  }
}

#[allow(clippy::cast_possible_truncation)]
fn eval_straight_line_bytes_le(
  f: &NativeFunction,
  source_code: &[aiur::bytecode::Instruction],
  modulus: u64,
  chain: &[usize],
  range_map: usize,
  input: &[u64],
) -> Option<(Vec<u64>, Vec<u16>)> {
  let m = u128::from(modulus);
  let mut r = vec![0u64; f.registers.max(f.inputs)];
  for (dst, &v) in r.iter_mut().zip(input.iter()) {
    *dst = v % modulus;
  }
  for &(reg, val) in &f.initial {
    r[reg] = val % modulus;
  }
  let mut bumps = Vec::with_capacity(8);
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
      NativeOp::Guard { tests, .. } => {
        for &(reg, expected) in tests {
          if r[reg] != expected % modulus {
            return None;
          }
        }
      },
      NativeOp::Assert { left, right, .. } => {
        if left.len() != right.len() {
          return None;
        }
        for (&l, &ri) in left.iter().zip(right.iter()) {
          if r[l] != r[ri] {
            return None;
          }
        }
      },
      NativeOp::Hint { key, dest } => {
        if source_code.get(e.pc).and_then(DirectHint::match_instruction)
          != Some(DirectHint::BytesLe)
          || key.len() != 1
          || dest.len() != 8
        {
          return None;
        }
        let val = r[key[0]];
        for (i, &d) in dest.iter().enumerate() {
          r[d] = (val >> (i * 8)) & 0xff;
        }
      },
      NativeOp::Map { function, args, dest } => {
        if *function != range_map || args.len() != 2 || !dest.is_empty() {
          return None;
        }
        let a = r[args[0]];
        let b = r[args[1]];
        if (a | b) >= 256 {
          return None;
        }
        bumps.push(((a << 8) | b) as u16);
      },
      NativeOp::Nop => {},
      NativeOp::Return { values } => {
        let out: Vec<u64> = values.iter().map(|&reg| r[reg]).collect();
        bumps.sort_unstable();
        return Some((out, bumps));
      },
      _ => return None,
    }
  }
  None
}

#[allow(clippy::cast_possible_truncation)]
fn expected_u56_bumps(val: u64) -> Vec<u16> {
  let mut v = vec![
    (((val & 0xff) << 8) | ((val >> 8) & 0xff)) as u16,
    ((((val >> 16) & 0xff) << 8) | ((val >> 24) & 0xff)) as u16,
    ((((val >> 32) & 0xff) << 8) | ((val >> 40) & 0xff)) as u16,
    (((val >> 48) & 0xff) << 8) as u16,
  ];
  v.sort_unstable();
  v
}

#[allow(clippy::cast_possible_truncation)]
fn expected_u24_bumps(val: u64) -> Vec<u16> {
  let mut v = vec![
    (((val & 0xff) << 8) | ((val >> 8) & 0xff)) as u16,
    (((val >> 16) & 0xff) << 8) as u16,
  ];
  v.sort_unstable();
  v
}

/// Structurally detects and mathematically verifies (by running the exact
/// bytecode evaluator on multiple test vectors, checking outputs, `range_pair`
/// tally multiset, and out-of-range rejection) the four hot pure `BytesLe`
/// arithmetic leaves (`check_u24`, `check_u56`, `divmod_256_56`,
/// `sub_borrow_56`).
fn detect_bytes_le_fast_leaf(
  program: &aiur::Program,
  plan: &NativePlan,
  closed: &[Option<ClosedForm>],
  id: usize,
  f: &NativeFunction,
) -> Option<BytesLeFastLeaf> {
  const U56: u64 = 1u64 << 56;
  if plan.modulus <= (1u64 << 57) || f.entries.is_empty() {
    return None;
  }
  if !matches!((f.inputs, f.outputs), (1, 0) | (1, 2) | (2, 2)) {
    return None;
  }
  let functions = plan.functions.len();
  let source_code = &program.functions[id].code;
  let mut chain = Vec::with_capacity(f.entries.len());
  let mut total_ic = 0u64;
  let mut bytes_le_hints = 0usize;
  let mut range_map: Option<usize> = None;
  let mut map_calls = 0usize;
  let mut cur = 0usize;
  let mut visited = vec![false; f.entries.len()];
  loop {
    if cur >= f.entries.len() || visited[cur] {
      return None;
    }
    visited[cur] = true;
    chain.push(cur);
    let e = &f.entries[cur];
    total_ic = total_ic.checked_add(e.instructions)?;
    match &e.op {
      NativeOp::Literal { .. }
      | NativeOp::Copy { .. }
      | NativeOp::Neg { .. }
      | NativeOp::Guard { .. }
      | NativeOp::Assert { .. }
      | NativeOp::Nop => {},
      NativeOp::Binary { operator, .. } => {
        if *operator == Binary::Div {
          return None;
        }
      },
      NativeOp::Hint { key, dest } => {
        if source_code.get(e.pc).and_then(DirectHint::match_instruction)
          != Some(DirectHint::BytesLe)
          || key.len() != 1
          || dest.len() != 8
        {
          return None;
        }
        bytes_le_hints += 1;
      },
      NativeOp::Map { function, args, dest } => {
        let map_idx = (*function).checked_sub(functions)?;
        let form = closed.get(map_idx)?.as_ref()?;
        if form.radix != [256, 256]
          || !form.outputs.is_empty()
          || args.len() != 2
          || !dest.is_empty()
        {
          return None;
        }
        if let Some(prev) = range_map
          && prev != *function
        {
          return None;
        }
        range_map = Some(*function);
        map_calls += 1;
      },
      NativeOp::Return { values } if values.len() == f.outputs => break,
      _ => return None,
    }
    cur = e.next?;
  }
  if bytes_le_hints != 1 {
    return None;
  }
  let range_map = range_map?;
  match (f.inputs, f.outputs, map_calls) {
    (1, 0, 2) => {
      for x in [0u64, 0x12_3456, 0xff_ffff] {
        let (out, bumps) = eval_straight_line_bytes_le(
          f,
          source_code,
          plan.modulus,
          &chain,
          range_map,
          &[x],
        )?;
        if !out.is_empty() || bumps != expected_u24_bumps(x) {
          return None;
        }
      }
      if eval_straight_line_bytes_le(
        f,
        source_code,
        plan.modulus,
        &chain,
        range_map,
        &[1u64 << 24],
      )
      .is_some()
      {
        return None;
      }
      Some(BytesLeFastLeaf::CheckU24 { range_map, total_ic })
    },
    (1, 0, 4) => {
      for x in [0u64, 0x12_3456_789a_bcde, U56 - 1] {
        let (out, bumps) = eval_straight_line_bytes_le(
          f,
          source_code,
          plan.modulus,
          &chain,
          range_map,
          &[x],
        )?;
        if !out.is_empty() || bumps != expected_u56_bumps(x) {
          return None;
        }
      }
      if eval_straight_line_bytes_le(
        f,
        source_code,
        plan.modulus,
        &chain,
        range_map,
        &[U56],
      )
      .is_some()
      {
        return None;
      }
      Some(BytesLeFastLeaf::CheckU56 { range_map, total_ic })
    },
    (1, 2, 4) => {
      for x in [0u64, 0x12_3456_789a_bcde, U56 - 1] {
        let (out, bumps) = eval_straight_line_bytes_le(
          f,
          source_code,
          plan.modulus,
          &chain,
          range_map,
          &[x],
        )?;
        if out != [x >> 8, x & 0xff] || bumps != expected_u56_bumps(x) {
          return None;
        }
      }
      if eval_straight_line_bytes_le(
        f,
        source_code,
        plan.modulus,
        &chain,
        range_map,
        &[U56],
      )
      .is_some()
      {
        return None;
      }
      Some(BytesLeFastLeaf::DivMod256_56 { range_map, total_ic })
    },
    (2, 2, 4) => {
      for (a, b) in [
        (0u64, 0u64),
        (100, 30),
        (30, 100),
        (0xdead_beef, 4_294_967_296),
        (U56 - 1, 4_294_967_296),
      ] {
        let (out, bumps) = eval_straight_line_bytes_le(
          f,
          source_code,
          plan.modulus,
          &chain,
          range_map,
          &[a, b],
        )?;
        let ge = a >= b;
        let rem = if ge { a - b } else { U56 + a - b };
        let expected_out = [if ge { rem } else { 0 }, u64::from(ge)];
        if out != expected_out || bumps != expected_u56_bumps(rem) {
          return None;
        }
      }
      Some(BytesLeFastLeaf::SubBorrow56 { range_map, total_ic })
    },
    _ => None,
  }
}

fn detect_pure_leaf_plan(
  program: &aiur::Program,
  plan: &NativePlan,
  closed: &[Option<ClosedForm>],
  id: usize,
  raw_f: &NativeFunction,
  opt_f: &OptFunction,
  skip_grow: bool,
) -> Option<PureLeafPlan> {
  if plan.no_memoize || raw_f.is_mutable || !skip_grow || opt_f.outputs > 8 {
    return None;
  }
  if !type_is_all_field(&program.functions[id].result) {
    return None;
  }
  let is_leaf = opt_f.blocks.iter().all(|b| {
    b.ops.iter().all(|op| {
      !matches!(
        op,
        OptOp::Call { .. }
          | OptOp::Load { .. }
          | OptOp::Store { .. }
          | OptOp::Alloc { .. }
          | OptOp::Read { .. }
          | OptOp::Write { .. }
          | OptOp::AllocSlice { .. }
          | OptOp::SliceRead { .. }
          | OptOp::SliceWrite { .. }
          | OptOp::SliceSub { .. }
      )
    })
  });
  if !is_leaf {
    return None;
  }
  let fast = detect_bytes_le_fast_leaf(program, plan, closed, id, raw_f);
  Some(PureLeafPlan { fast })
}

#[allow(clippy::too_many_arguments)]
fn body(
  s: &mut String,
  vis: &str,
  chunk_size: Option<usize>,
  program: &aiur::Program,
  plan: &NativePlan,
  closed: &[Option<ClosedForm>],
  id: usize,
  raw_f: &NativeFunction,
  opt_f: &OptFunction,
  is_heavy: &[bool],
  entry_pf: &[PrefetchSpec],
  leaf_plan: Option<PureLeafPlan>,
  skip_grow: &[bool],
) {
  let unchecked_finish = type_is_all_field(&program.functions[id].result);
  if let Some(leaf) = leaf_plan {
    let (n, m) = (opt_f.inputs, opt_f.outputs);
    let body_attrs = if leaf.fast.is_some() { "#[cold]\n" } else { "" };
    emit_opt_body(
      s,
      "",
      &format!("f_{id}_body"),
      body_attrs,
      chunk_size,
      program,
      plan,
      closed,
      id,
      opt_f,
      is_heavy,
      entry_pf,
      skip_grow,
      true,
      unchecked_finish,
    );
    match m {
      0 => {
        let _ = writeln!(
          s,
          "#[inline(never)]\n#[allow(non_snake_case, clippy::all)]\n\
           {vis}fn f_{id}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, row: usize, arg: &[B::Element; {n}]) -> Result<(), Failed> {{\n\
           f_{id}_body::<B, DEMAND>(rt, arg)?;\n\
           rt.finish_mode::<0, DEMAND>({id}, row, 0, &[])\n}}"
        );
      },
      1 => {
        let _ = writeln!(
          s,
          "#[inline(never)]\n#[allow(non_snake_case, clippy::all)]\n\
           {vis}fn f_{id}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, row: usize, arg: &[B::Element; {n}]) -> Result<B::Element, Failed> {{\n\
           let res = f_{id}_body::<B, DEMAND>(rt, arg)?;\n\
           let o = [res];\n\
           rt.finish_mode::<1, DEMAND>({id}, row, 0, &o)?;\n\
           Ok(res)\n}}"
        );
      },
      _ => {
        let _ = writeln!(
          s,
          "#[inline(never)]\n#[allow(non_snake_case, clippy::all)]\n\
           {vis}fn f_{id}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, row: usize, arg: &[B::Element; {n}], out: &mut [B::Element; {m}]) -> Result<(), Failed> {{\n\
           f_{id}_body::<B, DEMAND>(rt, arg, out)?;\n\
           rt.finish_mode::<{m}, DEMAND>({id}, row, 0, out)\n}}"
        );
      },
    }
    return;
  }
  if let Some(fast) =
    detect_blake3_compress_direct(program, plan, closed, id, raw_f)
  {
    let _ = writeln!(
      s,
      "#[inline(never)]\n\
       #[allow(non_snake_case, clippy::all)]\n\
       {vis}fn f_{id}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, row: usize, a: &[B::Element; 106], out: &mut [B::Element; 32]) \
       -> Result<(), Failed> {{\n\
       if !DEMAND {{\n\
       if let Some(res) = rt.blake3_compress_direct({id}, row, {ret_pc}, {total_ic}, {range_map}, {xor_map}, {rot4_map}, {rot7_map}, a)? {{\n\
       *out = res;\n\
       return Ok(());\n\
       }}\n\
       }}\n\
       f_{id}_slow::<B, DEMAND>(rt, row, a, out)\n\
       }}",
      ret_pc = fast.ret_pc,
      total_ic = fast.total_ic,
      range_map = fast.range_map,
      xor_map = fast.xor_map,
      rot4_map = fast.rot4_map,
      rot7_map = fast.rot7_map,
    );
    emit_opt_body(
      s,
      "",
      &format!("f_{id}_slow"),
      "#[cold]\n",
      chunk_size,
      program,
      plan,
      closed,
      id,
      opt_f,
      is_heavy,
      entry_pf,
      skip_grow,
      false,
      unchecked_finish,
    );
    return;
  }
  if let Some(fast) =
    detect_b2_round1_m1_direct(program, plan, closed, id, raw_f)
  {
    let _ = writeln!(
      s,
      "#[inline(never)]\n\
       #[allow(non_snake_case, clippy::all)]\n\
       {vis}fn f_{id}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, row: usize, a: &[B::Element; 104], out: &mut [B::Element; 81]) \
       -> Result<(), Failed> {{\n\
       if !DEMAND {{\n\
       if rt.b2_round1_m1_direct({id}, row, {ret_pc}, {total_ic}, {xor_map}, {split7_map}, a, out)? {{\n\
       return Ok(());\n\
       }}\n\
       }}\n\
       f_{id}_slow::<B, DEMAND>(rt, row, a, out)\n\
       }}",
      ret_pc = fast.ret_pc,
      total_ic = fast.total_ic,
      xor_map = fast.xor_map,
      split7_map = fast.split7_map,
    );
    emit_opt_body(
      s,
      "",
      &format!("f_{id}_slow"),
      "#[cold]\n",
      chunk_size,
      program,
      plan,
      closed,
      id,
      opt_f,
      is_heavy,
      entry_pf,
      skip_grow,
      false,
      unchecked_finish,
    );
    return;
  }
  if let Some(fast) =
    detect_b2_round2_m1_direct(program, plan, closed, id, raw_f)
  {
    let _ = writeln!(
      s,
      "#[inline(never)]\n\
       #[allow(non_snake_case, clippy::all)]\n\
       {vis}fn f_{id}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, row: usize, a: &[B::Element; 136], out: &mut [B::Element; 81]) \
       -> Result<(), Failed> {{\n\
       if !DEMAND {{\n\
       if rt.b2_round2_m1_direct({id}, row, {ret_pc}, {total_ic}, {xor_map}, {split7_map}, a, out)? {{\n\
       return Ok(());\n\
       }}\n\
       }}\n\
       f_{id}_slow::<B, DEMAND>(rt, row, a, out)\n\
       }}",
      ret_pc = fast.ret_pc,
      total_ic = fast.total_ic,
      xor_map = fast.xor_map,
      split7_map = fast.split7_map,
    );
    emit_opt_body(
      s,
      "",
      &format!("f_{id}_slow"),
      "#[cold]\n",
      chunk_size,
      program,
      plan,
      closed,
      id,
      opt_f,
      is_heavy,
      entry_pf,
      skip_grow,
      false,
      unchecked_finish,
    );
    return;
  }
  emit_opt_body(
    s,
    vis,
    &format!("f_{id}"),
    "",
    chunk_size,
    program,
    plan,
    closed,
    id,
    opt_f,
    is_heavy,
    entry_pf,
    skip_grow,
    false,
    unchecked_finish,
  );
}

struct EmitCtx<'a> {
  id: usize,
  plan: &'a NativePlan,
  chunk_size: Option<usize>,
  source_code: &'a [aiur::bytecode::Instruction],
  closed: &'a [Option<ClosedForm>],
  opt: &'a OptFunction,
  is_heavy: &'a [bool],
  entry_pf: &'a [PrefetchSpec],
  skip_grow: &'a [bool],
  use_ic_var: bool,
  leaf_no_finish: bool,
  unchecked_finish: bool,
}

impl<'a> EmitCtx<'a> {
  fn functions(&self) -> usize {
    self.plan.functions.len()
  }

  fn is_push_pure(&self, function: usize) -> bool {
    self.plan.no_memoize && !self.plan.functions[function].is_mutable
  }

  fn emit_finish(&self, m: usize, pc: usize, out_expr: &str) -> String {
    let id = self.id;
    if self.plan.functions[id].is_mutable {
      format!("rt.finish_mutable::<{m}>({id}, row, {pc}, {out_expr})?;")
    } else if self.plan.no_memoize {
      format!("rt.finish_push_pure::<{m}>({id}, row, {pc}, {out_expr})?;")
    } else if self.leaf_no_finish {
      String::new()
    } else if self.unchecked_finish {
      format!(
        "if !DEMAND {{ rt.finish_unchecked::<{m}>({id}, row, {pc}, {out_expr})?; }} \
         else {{ rt.finish_mode::<{m}, DEMAND>({id}, row, {pc}, {out_expr})?; }}"
      )
    } else {
      format!("rt.finish_mode::<{m}, DEMAND>({id}, row, {pc}, {out_expr})?;")
    }
  }

  fn helper_prefix(&self) -> &'static str {
    if self.chunk_size.is_some() { "super::" } else { "" }
  }

  fn callee_path(&self, function: usize) -> String {
    match self.chunk_size {
      Some(cs) => format!("super::p{}::c_{function}", function / cs),
      None => format!("c_{function}"),
    }
  }

  fn closed_map_info(&self, op: &OptOp) -> Option<(usize, u64)> {
    match op {
      OptOp::Map { function, .. } | OptOp::BumpTally { function, .. } => {
        let form = self
          .closed
          .get((*function).checked_sub(self.functions())?)?
          .as_ref()?;
        Some((*function, form.radix.iter().product::<u64>()))
      },
      _ => None,
    }
  }

  fn is_closed_map(&self, function: usize) -> bool {
    function
      .checked_sub(self.functions())
      .and_then(|idx| self.closed.get(idx))
      .is_some_and(Option::is_some)
  }

  fn is_fail_block(&self, bid: usize) -> bool {
    matches!(
      self.opt.blocks[bid].term,
      OptTerm::Fail { .. } | OptTerm::EndOfFunction { .. }
    )
  }

  fn is_tiny_leaf(&self, bid: usize) -> bool {
    let b = &self.opt.blocks[bid];
    b.ops.is_empty()
      && matches!(
        b.term,
        OptTerm::Fail { .. }
          | OptTerm::EndOfFunction { .. }
          | OptTerm::Return { .. }
      )
  }

  fn ic_expr(&self, block_ic: u64) -> String {
    if !self.use_ic_var {
      format!("{block_ic}")
    } else if block_ic == 0 {
      "ic".into()
    } else {
      format!("ic + {block_ic}")
    }
  }
}

fn op_scratch_width(ctx: &EmitCtx<'_>, op: &OptOp) -> Option<usize> {
  match op {
    OptOp::Call { dest, .. } if dest.len() >= 2 => Some(dest.len()),
    OptOp::Load { dest, .. } => Some(dest.len()),
    OptOp::Read { dest, .. } | OptOp::SliceRead { dest, .. }
      if !dest.is_empty() =>
    {
      Some(dest.len())
    },
    OptOp::Map { function, dest, .. }
      if !ctx.is_closed_map(*function) && !dest.is_empty() =>
    {
      Some(dest.len())
    },
    OptOp::Hint { pc, key, dest } if !dest.is_empty() => {
      let direct = ctx
        .source_code
        .get(*pc)
        .and_then(DirectHint::match_instruction)
        .is_some_and(|d| key.len() == d.inputs() && dest.len() == d.outputs());
      let io = ctx
        .source_code
        .get(*pc)
        .and_then(DirectIoRead::match_instruction)
        .is_some_and(|d| key.len() == 2 && dest.len() == d.outputs());
      (!direct && !io).then_some(dest.len())
    },
    _ => None,
  }
}

fn ensure_out_buf(
  s: &mut String,
  reused: &BTreeSet<usize>,
  declared: &mut BTreeSet<usize>,
  width: usize,
) -> Option<String> {
  if reused.contains(&width) {
    if declared.insert(width) {
      let _ = writeln!(s, "let mut o_{width} = [fd.zero(); {width}];");
    }
    Some(format!("o_{width}"))
  } else {
    None
  }
}

fn emit_prefetch_spec(s: &mut String, id: usize, spec: &PrefetchSpec) {
  let _ = match spec {
    PrefetchSpec::Load { pc, pointer } => {
      writeln!(s, "rt.prefetch_load({id}, {pc}, {});", emit_val(*pointer))
    },
    PrefetchSpec::Call { function, args } => writeln!(
      s,
      "rt.prefetch_call::<{}>({function}, &[{}]);",
      args.len(),
      emit_vals(args)
    ),
  };
}

fn emit_op(
  ctx: &EmitCtx<'_>,
  s: &mut String,
  op: &OptOp,
  reused_bufs: &BTreeSet<usize>,
  declared_bufs: &mut BTreeSet<usize>,
) {
  let id = ctx.id;
  let hp = ctx.helper_prefix();
  match op {
    OptOp::Assign { dest, value } => {
      let _ = writeln!(s, "r{dest} = {};", emit_val(*value));
    },
    OptOp::Copy { dest, source } => {
      let mut has_conflict = false;
      for (i, &d) in dest.iter().enumerate() {
        if dest[i + 1..].contains(&d) || source.contains(&Val::Reg(d)) {
          has_conflict = true;
          break;
        }
      }
      if !has_conflict {
        for (&d, &v) in dest.iter().zip(source) {
          let _ = writeln!(s, "r{d} = {};", emit_val(v));
        }
      } else {
        let writes = dest
          .iter()
          .enumerate()
          .map(|(i, d)| format!("r{d} = t[{i}];"))
          .collect::<Vec<_>>()
          .join(" ");
        let _ = writeln!(s, "{{ let t = [{}]; {writes} }}", emit_vals(source));
      }
    },
    OptOp::Neg { dest, source } => {
      let _ = writeln!(s, "r{dest} = fd.neg({});", emit_val(*source));
    },
    OptOp::Binary { dest, operator, left, right } => {
      let l = emit_val(*left);
      let r = emit_val(*right);
      let _ = match operator {
        Binary::Add => writeln!(s, "r{dest} = fd.add({l}, {r});"),
        Binary::Sub => writeln!(s, "r{dest} = fd.sub({l}, {r});"),
        Binary::Mul => writeln!(s, "r{dest} = fd.mul({l}, {r});"),
        Binary::Div => unreachable!("Div is represented by OptOp::Div"),
      };
    },
    OptOp::Div { pc, dest, left, right } => {
      let _ = writeln!(
        s,
        "r{dest} = rt.divide({id}, {pc}, {}, {})?;",
        emit_val(*left),
        emit_val(*right)
      );
    },
    OptOp::CheckNonZero { pc, value } => {
      let _ = writeln!(
        s,
        "if {} == fd.zero() {{ return Err(rt.fail({id}, {pc}, \"division by zero\")); }}",
        emit_val(*value)
      );
    },
    OptOp::CheckNe { pc, left, right } => {
      let _ = writeln!(
        s,
        "if {} == {} {{ return Err(rt.fail({id}, {pc}, \"division by zero\")); }}",
        emit_val(*left),
        emit_val(*right)
      );
    },
    OptOp::PtrEq { dest, left, right } => {
      let _ = writeln!(
        s,
        "r{dest} = fd.from_canonical_u64(u64::from({} == {}));",
        emit_val(*left),
        emit_val(*right)
      );
    },
    OptOp::Guard { pc, tests, message } => {
      if !tests.is_empty() {
        let _ = writeln!(
          s,
          "if !({}) {{ return Err(rt.fail({id}, {pc}, {message:?})); }}",
          emit_tests(tests)
        );
      }
    },
    OptOp::Call { pc, function, args, dest } => {
      debug_assert!(*function < ctx.functions());
      let callee = ctx.callee_path(*function);
      let push_pure = ctx.is_push_pure(*function);
      let call_prefix = if push_pure {
        format!("{callee}::<B, DEMAND>(rt, &[{}]", emit_vals(args))
      } else {
        format!("{callee}::<B, DEMAND>(rt, {id}, {pc}, &[{}]", emit_vals(args))
      };
      match dest.len() {
        0 => {
          let _ = writeln!(s, "{call_prefix})?;");
        },
        1 => {
          if let Some(d) = dest[0] {
            let _ = writeln!(s, "r{d} = {call_prefix})?;");
          } else {
            let _ = writeln!(s, "let _ = {call_prefix})?;");
          }
        },
        m => {
          if let Some(buf) = ensure_out_buf(s, reused_bufs, declared_bufs, m) {
            let w = emit_opt_writes(dest, &buf);
            let _ = writeln!(s, "{call_prefix}, &mut {buf})?; {w}");
          } else {
            let w = emit_opt_writes(dest, "o");
            let _ = writeln!(
              s,
              "{{ let mut o = [fd.zero(); {m}]; {call_prefix}, &mut o)?; {w} }}"
            );
          }
        },
      }
    },
    OptOp::BumpTally { function, row } => {
      let _ = writeln!(s, "t_{function}.bump({row});");
    },
    OptOp::Map { pc, function, args, dest } if ctx.is_closed_map(*function) => {
      let form = ctx.closed[*function - ctx.functions()].as_ref().unwrap();
      let names = ["a", "b"];
      let mut code = String::from("{ ");
      for (name, &arg) in names.iter().zip(args) {
        match arg {
          Val::Const(c) => {
            let _ = write!(code, "let {name} = {c}u64; ");
          },
          _ => {
            let _ = write!(code, "let {name} = fd.to_u64({}); ", emit_val(arg));
          },
        }
      }
      let bounds = if form.radix.len() == 2
        && form.radix[0] == form.radix[1]
        && form.radix[0].is_power_of_two()
      {
        format!("(a | b) < {}", form.radix[0])
      } else {
        names
          .iter()
          .zip(&form.radix)
          .map(|(n, d)| format!("{n} < {d}"))
          .collect::<Vec<_>>()
          .join(" && ")
      };
      let row = if form.radix.len() == 2 && form.radix[1].is_power_of_two() {
        format!("((a << {}) | b)", form.radix[1].trailing_zeros())
      } else {
        names
          .iter()
          .zip(&form.radix)
          .skip(1)
          .fold(String::from("a"), |row, (n, d)| format!("({row}) * {d} + {n}"))
      };
      let _ =
        write!(code, "if {bounds} {{ t_{function}.bump(({row}) as usize); ");
      if args.len() == 1 {
        code.push_str("let b = 0u64; ");
      }
      for (d_opt, expr) in dest.iter().zip(&form.outputs) {
        if let Some(d) = *d_opt {
          let _ = write!(code, "r{d} = fd.from_canonical_u64({expr}); ");
        }
      }
      if dest.is_empty() {
        let _ = write!(
          code,
          "}} else {{ {hp}map_slow_unit::<B, {}>(rt, {id}, {pc}, {function}, &[{}])?; }} }}",
          args.len(),
          emit_vals(args)
        );
      } else {
        let w = emit_opt_writes(dest, "o");
        if w.is_empty() {
          let _ = write!(
            code,
            "}} else {{ let _ = {hp}map_slow::<B, {}, {}>(rt, {id}, {pc}, {function}, &[{}])?; }} }}",
            args.len(),
            dest.len(),
            emit_vals(args)
          );
        } else {
          let _ = write!(
            code,
            "}} else {{ let o = {hp}map_slow::<B, {}, {}>(rt, {id}, {pc}, {function}, &[{}])?; {w} }} }}",
            args.len(),
            dest.len(),
            emit_vals(args)
          );
        }
      }
      let _ = writeln!(s, "{code}");
    },
    OptOp::Map { pc, function, args, dest } => {
      if dest.is_empty() {
        let _ = writeln!(
          s,
          "rt.map({id}, {pc}, {function}, &[{}], &mut [])?;",
          emit_vals(args)
        );
      } else {
        let m = dest.len();
        if let Some(buf) = ensure_out_buf(s, reused_bufs, declared_bufs, m) {
          let w = emit_opt_writes(dest, &buf);
          let _ = writeln!(
            s,
            "rt.map({id}, {pc}, {function}, &[{}], &mut {buf})?; {w}",
            emit_vals(args)
          );
        } else {
          let w = emit_opt_writes(dest, "o");
          let _ = writeln!(
            s,
            "{{ let mut o = [fd.zero(); {m}]; rt.map({id}, {pc}, {function}, &[{}], &mut o)?; {w} }}",
            emit_vals(args)
          );
        }
      }
    },
    OptOp::Store { pc, value, dest } => {
      if let Some(d) = *dest {
        let _ = writeln!(
          s,
          "r{d} = rt.store_mode::<{}, DEMAND>({id}, {pc}, &[{}])?;",
          value.len(),
          emit_vals(value)
        );
      } else {
        let _ = writeln!(
          s,
          "let _ = rt.store_mode::<{}, DEMAND>({id}, {pc}, &[{}])?;",
          value.len(),
          emit_vals(value)
        );
      }
    },
    OptOp::Load { pc, pointer, dest } => {
      let m = dest.len();
      if let Some(buf) = ensure_out_buf(s, reused_bufs, declared_bufs, m) {
        let w = emit_opt_writes(dest, &buf);
        let _ = writeln!(
          s,
          "rt.load_mode::<{m}, DEMAND>({id}, {pc}, {}, &mut {buf})?; {w}",
          emit_val(*pointer)
        );
      } else {
        let w = emit_opt_writes(dest, "o");
        let _ = writeln!(
          s,
          "{{ let mut o = [fd.zero(); {m}]; rt.load_mode::<{m}, DEMAND>({id}, {pc}, {}, &mut o)?; {w} }}",
          emit_val(*pointer)
        );
      }
    },
    OptOp::Hint { pc, key, dest } => {
      if let Some(direct) = ctx
        .source_code
        .get(*pc)
        .and_then(DirectHint::match_instruction)
        .filter(|d| key.len() == d.inputs() && dest.len() == d.outputs())
      {
        let method = direct.runtime_method();
        let w = emit_opt_writes(dest, "o");
        if w.is_empty() {
          let _ = writeln!(
            s,
            "let _ = rt.{method}({id}, {pc}, &[{}])?;",
            emit_vals(key)
          );
        } else {
          let _ = writeln!(
            s,
            "{{ let o = rt.{method}({id}, {pc}, &[{}])?; {w} }}",
            emit_vals(key)
          );
        }
      } else if let Some(io) = ctx
        .source_code
        .get(*pc)
        .and_then(DirectIoRead::match_instruction)
        .filter(|d| key.len() == 2 && dest.len() == d.outputs())
      {
        let out_len = io.outputs();
        let w = emit_opt_writes(dest, "o");
        if w.is_empty() {
          let _ = writeln!(
            s,
            "let _ = rt.hint_io_read::<{out_len}>({id}, {pc}, &[{}])?;",
            emit_vals(key)
          );
        } else {
          let _ = writeln!(
            s,
            "{{ let o = rt.hint_io_read::<{out_len}>({id}, {pc}, &[{}])?; {w} }}",
            emit_vals(key)
          );
        }
      } else if dest.is_empty() {
        let _ =
          writeln!(s, "rt.hint({id}, {pc}, &[{}], &mut [])?;", emit_vals(key));
      } else {
        let m = dest.len();
        if let Some(buf) = ensure_out_buf(s, reused_bufs, declared_bufs, m) {
          let w = emit_opt_writes(dest, &buf);
          let _ = writeln!(
            s,
            "rt.hint({id}, {pc}, &[{}], &mut {buf})?; {w}",
            emit_vals(key)
          );
        } else {
          let w = emit_opt_writes(dest, "o");
          let _ = writeln!(
            s,
            "{{ let mut o = [fd.zero(); {m}]; rt.hint({id}, {pc}, &[{}], &mut o)?; {w} }}",
            emit_vals(key)
          );
        }
      }
    },
    OptOp::Assert { pc, total_len, pairs, message } => {
      if *total_len == 1 {
        if let &[(0, a, b)] = pairs.as_slice() {
          let la = emit_val(a);
          let rb = emit_val(b);
          let _ = writeln!(
            s,
            "if {la} != {rb} {{ return Err({hp}fail_assert_scalar::<B>(rt, {id}, {pc}, {message:?}, {la}, {rb})); }}"
          );
        }
      } else if !pairs.is_empty() {
        for &(idx, a, b) in pairs {
          let la = emit_val(a);
          let rb = emit_val(b);
          let _ = writeln!(
            s,
            "if {la} != {rb} {{ return Err({hp}fail_assert_word::<B>(rt, {id}, {pc}, {message:?}, {idx}, {la}, {rb})); }}"
          );
        }
      }
    },
    OptOp::Alloc { pc, values, dest } => {
      if let Some(d) = *dest {
        let _ = writeln!(
          s,
          "r{d} = rt.ram_alloc::<{}>({id}, {pc}, &[{}])?;",
          values.len(),
          emit_vals(values)
        );
      } else {
        let _ = writeln!(
          s,
          "let _ = rt.ram_alloc::<{}>({id}, {pc}, &[{}])?;",
          values.len(),
          emit_vals(values)
        );
      }
    },
    OptOp::Read { pc, pointer, dest } => {
      let m = dest.len();
      if m == 0 {
        let _ = writeln!(
          s,
          "rt.ram_read::<0>({id}, {pc}, {}, &mut [])?;",
          emit_val(*pointer)
        );
      } else if let Some(buf) = ensure_out_buf(s, reused_bufs, declared_bufs, m)
      {
        let w = emit_opt_writes(dest, &buf);
        let _ = writeln!(
          s,
          "rt.ram_read::<{m}>({id}, {pc}, {}, &mut {buf})?; {w}",
          emit_val(*pointer)
        );
      } else {
        let w = emit_opt_writes(dest, "o");
        let _ = writeln!(
          s,
          "{{ let mut o = [fd.zero(); {m}]; rt.ram_read::<{m}>({id}, {pc}, {}, &mut o)?; {w} }}",
          emit_val(*pointer)
        );
      }
    },
    OptOp::Write { pc, pointer, values } => {
      let _ = writeln!(
        s,
        "rt.ram_write::<{}>({id}, {pc}, {}, &[{}])?;",
        values.len(),
        emit_val(*pointer),
        emit_vals(values)
      );
    },
    OptOp::AllocSlice { pc, init, len, dest } => {
      let w = emit_opt_writes(dest, "o");
      if w.is_empty() {
        let _ = writeln!(
          s,
          "let _ = rt.slice_alloc::<{}>({id}, {pc}, &[{}], {})?;",
          init.len(),
          emit_vals(init),
          emit_val(*len)
        );
      } else {
        let _ = writeln!(
          s,
          "{{ let o = rt.slice_alloc::<{}>({id}, {pc}, &[{}], {})?; {w} }}",
          init.len(),
          emit_vals(init),
          emit_val(*len)
        );
      }
    },
    OptOp::SliceRead { pc, slice, index, dest } => {
      let m = dest.len();
      let s0 = emit_val(slice[0]);
      let s1 = emit_val(slice[1]);
      let idx = emit_val(*index);
      if m == 0 {
        let _ = writeln!(
          s,
          "rt.slice_read::<0>({id}, {pc}, {s0}, {s1}, {idx}, &mut [])?;"
        );
      } else if let Some(buf) = ensure_out_buf(s, reused_bufs, declared_bufs, m)
      {
        let w = emit_opt_writes(dest, &buf);
        let _ = writeln!(
          s,
          "rt.slice_read::<{m}>({id}, {pc}, {s0}, {s1}, {idx}, &mut {buf})?; {w}"
        );
      } else {
        let w = emit_opt_writes(dest, "o");
        let _ = writeln!(
          s,
          "{{ let mut o = [fd.zero(); {m}]; rt.slice_read::<{m}>({id}, {pc}, {s0}, {s1}, {idx}, &mut o)?; {w} }}"
        );
      }
    },
    OptOp::SliceWrite { pc, slice, index, values } => {
      let _ = writeln!(
        s,
        "rt.slice_write::<{}>({id}, {pc}, {}, {}, {}, &[{}])?;",
        values.len(),
        emit_val(slice[0]),
        emit_val(slice[1]),
        emit_val(*index),
        emit_vals(values)
      );
    },
    OptOp::SliceSub { pc, slice, start, len, dest } => {
      let w = emit_opt_writes(dest, "o");
      let s0 = emit_val(slice[0]);
      let s1 = emit_val(slice[1]);
      let st = emit_val(*start);
      let nl = emit_val(*len);
      if w.is_empty() {
        let _ = writeln!(
          s,
          "let _ = rt.slice_sub({id}, {pc}, {s0}, {s1}, {st}, {nl})?;"
        );
      } else {
        let _ = writeln!(
          s,
          "{{ let o = rt.slice_sub({id}, {pc}, {s0}, {s1}, {st}, {nl})?; {w} }}"
        );
      }
    },
  }
}

/// Check if the last op in `block.ops` directly produces `block.term`'s
/// `Return` values and can write straight into `out` (or return directly for
/// width 1) without going through `r[..]` or a temporary scratch buffer.
fn can_tail_forward_return(ctx: &EmitCtx<'_>, block: &OptBlock) -> bool {
  let OptTerm::Return { values, .. } = &block.term else {
    return false;
  };
  let Some(last) = block.ops.last() else {
    return false;
  };
  let m = values.len();
  if m == 0 {
    return false;
  }
  let matches_1to1 = |dest: &[Option<usize>]| -> bool {
    dest.len() == m
      && dest
        .iter()
        .zip(values)
        .all(|(&d, &v)| d.is_some_and(|r| v == Val::Reg(r)))
  };
  match last {
    OptOp::Call { dest, .. } => matches_1to1(dest),
    OptOp::Load { dest, .. }
    | OptOp::Read { dest, .. }
    | OptOp::SliceRead { dest, .. }
    | OptOp::Hint { dest, .. }
      if m >= 2 =>
    {
      matches_1to1(dest)
    },
    OptOp::Map { function, dest, .. }
      if m >= 2 && !ctx.is_closed_map(*function) =>
    {
      matches_1to1(dest)
    },
    _ => false,
  }
}

/// Emit `block.ops` (plus tail-forwarded `Return` if applicable). Returns
/// `true` if `block.term` was already emitted by tail-return forwarding.
fn emit_block_ops(
  ctx: &EmitCtx<'_>,
  s: &mut String,
  bid: usize,
  in_scope_tallies: &mut BTreeSet<usize>,
) -> bool {
  let block = &ctx.opt.blocks[bid];
  let mut needed = BTreeMap::new();
  for op in &block.ops {
    if let Some((map, rows)) = ctx.closed_map_info(op)
      && !in_scope_tallies.contains(&map)
    {
      needed.insert(map, rows);
    }
  }
  for (map, rows) in needed {
    let _ =
      writeln!(s, "let t_{map} = unsafe {{ rt.tally::<{rows}>({map}) }};");
    in_scope_tallies.insert(map);
  }

  let tail_fwd = can_tail_forward_return(ctx, block);
  let emit_len = if tail_fwd { block.ops.len() - 1 } else { block.ops.len() };
  let early = block_early_prefetches(&ctx.opt.blocks, bid, ctx.is_heavy);

  // Only hoist scratch output buffers `o_{width}` when that width is used >= 2
  // times in this block, and scope them strictly to `block.ops[..emit_len]` so
  // their stack slots never stay live across nested arms or recursive calls.
  let mut buf_counts: BTreeMap<usize, usize> = BTreeMap::new();
  for op in &block.ops[..emit_len] {
    if let Some(w) = op_scratch_width(ctx, op) {
      *buf_counts.entry(w).or_insert(0) += 1;
    }
  }
  let reused_bufs: BTreeSet<usize> =
    buf_counts.into_iter().filter_map(|(w, c)| (c >= 2).then_some(w)).collect();
  let mut declared_bufs = BTreeSet::new();
  let wrap_reused = !reused_bufs.is_empty();
  if wrap_reused {
    s.push_str("{\n");
  }

  for spec in early.get(&None).into_iter().flatten() {
    if bid == 0 && ctx.entry_pf.iter().any(|ep| spec_same_target(ep, spec)) {
      continue;
    }
    emit_prefetch_spec(s, ctx.id, spec);
  }
  for (idx, op) in block.ops[..emit_len].iter().enumerate() {
    let repeated_from_prev = idx > 0
      && match (&block.ops[idx - 1], op) {
        (
          OptOp::Call { function: f1, args: a1, dest: d1, .. },
          OptOp::Call { pc: pc2, function: f2, args: a2, dest: d2 },
        ) if f1 == f2
          && a1 == a2
          && (a2.len() == 1 || a2.len() == 2)
          && d2.len() >= 2
          && d1.len() == d2.len()
          && ctx.skip_grow[*f2]
          && reused_bufs.contains(&d2.len())
          && !d1
            .iter()
            .any(|d| d.is_some_and(|r| a2.contains(&Val::Reg(r)))) =>
        {
          let m = d2.len();
          let buf = format!("o_{m}");
          let w = emit_opt_writes(d2, &buf);
          let callee = ctx.callee_path(*f2);
          let id = ctx.id;
          let _ = writeln!(
            s,
            "if !DEMAND {{ rt.repeat_mru0_hit({id}, {pc2}, {f2})?; }} \
             else {{ {callee}::<B, DEMAND>(rt, {id}, {pc2}, &[{}], &mut {buf})?; }} {w}",
            emit_vals(a2)
          );
          true
        },
        _ => false,
      };
    if !repeated_from_prev {
      emit_op(ctx, s, op, &reused_bufs, &mut declared_bufs);
    }
    for spec in early.get(&Some(idx)).into_iter().flatten() {
      emit_prefetch_spec(s, ctx.id, spec);
    }
  }
  if wrap_reused {
    s.push_str("}\n");
  }

  if !tail_fwd {
    return false;
  }

  let id = ctx.id;
  let OptTerm::Return { pc: ret_pc, values } = &block.term else {
    unreachable!();
  };
  let m = values.len();
  let ic_expr = ctx.ic_expr(block.ic);
  let last = block.ops.last().unwrap();

  if m == 1 {
    let OptOp::Call { pc: call_pc, function, args, .. } = last else {
      unreachable!();
    };
    let callee = ctx.callee_path(*function);
    let call_expr = if ctx.is_push_pure(*function) {
      format!("{callee}::<B, DEMAND>(rt, &[{}])?", emit_vals(args))
    } else {
      format!("{callee}::<B, DEMAND>(rt, {id}, {call_pc}, &[{}])?", emit_vals(args))
    };
    let finish_call = ctx.emit_finish(1, *ret_pc, "&o");
    let _ = writeln!(
      s,
      "{{ let o = [{call_expr}]; rt.count({ic_expr})?; \
       {finish_call} return Ok(o[0]); }}"
    );
    return true;
  }

  // `m >= 2`: write straight into `out: &mut [B::Element; m]`.
  match last {
    OptOp::Call { pc: call_pc, function, args, .. } => {
      let callee = ctx.callee_path(*function);
      if ctx.is_push_pure(*function) {
        let _ = writeln!(
          s,
          "{callee}::<B, DEMAND>(rt, &[{}], out)?;",
          emit_vals(args)
        );
      } else {
        let _ = writeln!(
          s,
          "{callee}::<B, DEMAND>(rt, {id}, {call_pc}, &[{}], out)?;",
          emit_vals(args)
        );
      }
    },
    OptOp::Load { pc: load_pc, pointer, .. } => {
      let _ = writeln!(
        s,
        "rt.load_mode::<{m}, DEMAND>({id}, {load_pc}, {}, out)?;",
        emit_val(*pointer)
      );
    },
    OptOp::Read { pc: read_pc, pointer, .. } => {
      let _ = writeln!(
        s,
        "rt.ram_read::<{m}>({id}, {read_pc}, {}, out)?;",
        emit_val(*pointer)
      );
    },
    OptOp::SliceRead { pc: read_pc, slice, index, .. } => {
      let _ = writeln!(
        s,
        "rt.slice_read::<{m}>({id}, {read_pc}, {}, {}, {}, out)?;",
        emit_val(slice[0]),
        emit_val(slice[1]),
        emit_val(*index)
      );
    },
    OptOp::Map { pc: map_pc, function, args, .. } => {
      let _ = writeln!(
        s,
        "rt.map({id}, {map_pc}, {function}, &[{}], out)?;",
        emit_vals(args)
      );
    },
    OptOp::Hint { pc: hint_pc, key, .. } => {
      if let Some(direct) = ctx
        .source_code
        .get(*hint_pc)
        .and_then(DirectHint::match_instruction)
        .filter(|d| key.len() == d.inputs() && m == d.outputs())
      {
        let method = direct.runtime_method();
        let _ = writeln!(
          s,
          "*out = rt.{method}({id}, {hint_pc}, &[{}])?;",
          emit_vals(key)
        );
      } else if let Some(io) = ctx
        .source_code
        .get(*hint_pc)
        .and_then(DirectIoRead::match_instruction)
        .filter(|d| key.len() == 2 && m == d.outputs())
      {
        let out_len = io.outputs();
        let _ = writeln!(
          s,
          "*out = rt.hint_io_read::<{out_len}>({id}, {hint_pc}, &[{}])?;",
          emit_vals(key)
        );
      } else {
        let _ =
          writeln!(s, "rt.hint({id}, {hint_pc}, &[{}], out)?;", emit_vals(key));
      }
    },
    _ => unreachable!(),
  }
  let finish_call = ctx.emit_finish(m, *ret_pc, "out");
  if finish_call.is_empty() {
    let _ = writeln!(s, "rt.count({ic_expr})?; return Ok(());");
  } else {
    let _ = writeln!(s, "rt.count({ic_expr})?; {finish_call} return Ok(());");
  }
  true
}

fn emit_return_or_fail_term(
  ctx: &EmitCtx<'_>,
  s: &mut String,
  block: &OptBlock,
) -> bool {
  let id = ctx.id;
  match &block.term {
    OptTerm::Return { pc, values } => {
      let ic_expr = ctx.ic_expr(block.ic);
      match values.len() {
        0 => {
          let finish_call = ctx.emit_finish(0, *pc, "&[]");
          if finish_call.is_empty() {
            let _ = writeln!(s, "{{ rt.count({ic_expr})?; return Ok(()); }}");
          } else {
            let _ = writeln!(
              s,
              "{{ rt.count({ic_expr})?; {finish_call} return Ok(()); }}"
            );
          }
        },
        1 => {
          let finish_call = ctx.emit_finish(1, *pc, "&o");
          if finish_call.is_empty() {
            let _ = writeln!(
              s,
              "{{ let o = {}; rt.count({ic_expr})?; return Ok(o); }}",
              emit_val(values[0])
            );
          } else {
            let _ = writeln!(
              s,
              "{{ let o = [{}]; rt.count({ic_expr})?; {finish_call} return Ok(o[0]); }}",
              emit_val(values[0])
            );
          }
        },
        m => {
          let finish_call = ctx.emit_finish(m, *pc, "out");
          if finish_call.is_empty() {
            let _ = writeln!(
              s,
              "{{ *out = [{}]; rt.count({ic_expr})?; return Ok(()); }}",
              emit_vals(values)
            );
          } else {
            let _ = writeln!(
              s,
              "{{ *out = [{}]; rt.count({ic_expr})?; {finish_call} return Ok(()); }}",
              emit_vals(values)
            );
          }
        },
      }
      true
    },
    OptTerm::Fail { pc, message } => {
      let _ = writeln!(s, "return Err(rt.fail({id}, {pc}, {message:?}));");
      true
    },
    OptTerm::EndOfFunction { pc } => {
      let _ = writeln!(
        s,
        "return Err(rt.fail({id}, {pc}, \"control reached the end of the function\"));"
      );
      true
    },
    _ => false,
  }
}

fn emit_edge_dom(
  ctx: &EmitCtx<'_>,
  s: &mut String,
  target: usize,
  dom: &DomLayout,
  in_scope_tallies: &BTreeSet<usize>,
) {
  if dom.in_edges[target] == 1 {
    emit_dom_node(ctx, s, target, dom, in_scope_tallies);
  } else {
    let _ = writeln!(s, "break 'b_{target};");
  }
}

fn emit_dom_node(
  ctx: &EmitCtx<'_>,
  s: &mut String,
  bid: usize,
  dom: &DomLayout,
  in_scope_tallies: &BTreeSet<usize>,
) {
  let joins = &dom.joins[bid];
  for &j in joins.iter().rev() {
    let _ = writeln!(s, "'b_{j}: {{");
  }

  let block = &ctx.opt.blocks[bid];
  let mut block_tallies = in_scope_tallies.clone();
  let already_returned = emit_block_ops(ctx, s, bid, &mut block_tallies);

  if !already_returned && !emit_return_or_fail_term(ctx, s, block) {
    if ctx.use_ic_var && block.ic > 0 {
      let _ = writeln!(s, "ic += {};", block.ic);
    }
    match &block.term {
      OptTerm::Jump { target } => {
        emit_edge_dom(ctx, s, *target, dom, &block_tallies);
      },
      OptTerm::Branch { tests, target, fallthrough } => {
        let tgt_large =
          dom.in_edges[*target] == 1 && !ctx.is_tiny_leaf(*target);
        let ft_large =
          dom.in_edges[*fallthrough] == 1 && !ctx.is_tiny_leaf(*fallthrough);
        if !tgt_large && ft_large {
          let _ = writeln!(s, "if !({}) {{", emit_tests(tests));
          emit_edge_dom(ctx, s, *target, dom, &block_tallies);
          s.push_str("}\n");
          emit_edge_dom(ctx, s, *fallthrough, dom, &block_tallies);
        } else if !ft_large {
          let _ = writeln!(s, "if {} {{", emit_tests(tests));
          emit_edge_dom(ctx, s, *fallthrough, dom, &block_tallies);
          s.push_str("}\n");
          emit_edge_dom(ctx, s, *target, dom, &block_tallies);
        } else {
          let _ = writeln!(s, "if {} {{", emit_tests(tests));
          emit_edge_dom(ctx, s, *fallthrough, dom, &block_tallies);
          s.push_str("} else {\n");
          emit_edge_dom(ctx, s, *target, dom, &block_tallies);
          s.push_str("}\n");
        }
      },
      OptTerm::Switch { scrutinee, arms, default_ic, default_target } => {
        let _ = writeln!(s, "match fd.to_u64({}) {{", emit_val(*scrutinee));
        for &(val, extra_ic, tgt) in arms {
          let _ = writeln!(s, "{val} => {{");
          if ctx.use_ic_var && extra_ic > 0 && !ctx.is_fail_block(tgt) {
            let _ = writeln!(s, "ic += {extra_ic};");
          }
          emit_edge_dom(ctx, s, tgt, dom, &block_tallies);
          s.push_str("}\n");
        }
        s.push_str("_ => {\n");
        if ctx.use_ic_var
          && *default_ic > 0
          && !ctx.is_fail_block(*default_target)
        {
          let _ = writeln!(s, "ic += {default_ic};");
        }
        emit_edge_dom(ctx, s, *default_target, dom, &block_tallies);
        s.push_str("}\n}\n");
      },
      OptTerm::Return { .. }
      | OptTerm::Fail { .. }
      | OptTerm::EndOfFunction { .. } => unreachable!(),
    }
  }

  for &j in joins {
    s.push_str("}\n");
    emit_dom_node(ctx, s, j, dom, in_scope_tallies);
  }
}

fn emit_cyclic_fallback(ctx: &EmitCtx<'_>, s: &mut String) {
  s.push_str("let mut s: usize = 0;\nloop {\nmatch s {\n");
  for (bid, block) in ctx.opt.blocks.iter().enumerate() {
    let _ = writeln!(s, "{bid} => {{");
    let mut tallies = BTreeSet::new();
    let already_returned = emit_block_ops(ctx, s, bid, &mut tallies);
    if !already_returned && !emit_return_or_fail_term(ctx, s, block) {
      if ctx.use_ic_var && block.ic > 0 {
        let _ = writeln!(s, "ic += {};", block.ic);
      }
      match &block.term {
        OptTerm::Jump { target } => {
          let _ = writeln!(s, "s = {target}; continue;");
        },
        OptTerm::Branch { tests, target, fallthrough } => {
          let _ = writeln!(
            s,
            "if !({}) {{ s = {target}; continue; }}\ns = {fallthrough}; continue;",
            emit_tests(tests)
          );
        },
        OptTerm::Switch { scrutinee, arms, default_ic, default_target } => {
          let _ = writeln!(s, "match fd.to_u64({}) {{", emit_val(*scrutinee));
          for &(val, extra_ic, tgt) in arms {
            if ctx.use_ic_var && extra_ic > 0 && !ctx.is_fail_block(tgt) {
              let _ = writeln!(
                s,
                "{val} => {{ ic += {extra_ic}; s = {tgt}; continue; }}"
              );
            } else {
              let _ = writeln!(s, "{val} => {{ s = {tgt}; continue; }}");
            }
          }
          if ctx.use_ic_var
            && *default_ic > 0
            && !ctx.is_fail_block(*default_target)
          {
            let _ = writeln!(
              s,
              "_ => {{ ic += {default_ic}; s = {default_target}; continue; }}\n}}"
            );
          } else {
            let _ =
              writeln!(s, "_ => {{ s = {default_target}; continue; }}\n}}");
          }
        },
        OptTerm::Return { .. }
        | OptTerm::Fail { .. }
        | OptTerm::EndOfFunction { .. } => unreachable!(),
      }
    }
    s.push_str("}\n");
  }
  s.push_str("_ => unreachable!(\"invalid block\"),\n}\n}\n");
}

#[allow(clippy::too_many_arguments)]
fn emit_opt_body(
  s: &mut String,
  vis: &str,
  fn_name: &str,
  extra_attrs: &str,
  chunk_size: Option<usize>,
  program: &aiur::Program,
  plan: &NativePlan,
  closed: &[Option<ClosedForm>],
  id: usize,
  opt: &OptFunction,
  is_heavy: &[bool],
  entry_pf: &[PrefetchSpec],
  skip_grow: &[bool],
  leaf_no_finish: bool,
  unchecked_finish: bool,
) {
  let (n, m) = (opt.inputs, opt.outputs);
  let row_param = if leaf_no_finish { "" } else { "row: usize, " };
  let sig = match m {
    0 => format!(
      "{vis}fn {fn_name}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, {row_param}arg: &[B::Element; {n}]) \
       -> Result<(), Failed>"
    ),
    1 => format!(
      "{vis}fn {fn_name}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, {row_param}arg: &[B::Element; {n}]) \
       -> Result<B::Element, Failed>"
    ),
    _ => format!(
      "{vis}fn {fn_name}<B: FieldBackend<Word = u64>, const DEMAND: bool>(rt: &mut Runtime<'_, B>, {row_param}arg: &[B::Element; {n}], out: &mut [B::Element; {m}]) \
       -> Result<(), Failed>"
    ),
  };
  let _ = writeln!(
    s,
    "{extra_attrs}#[inline(never)]\n\
     #[allow(non_snake_case, unused_mut, unused_variables, unused_assignments, \
     unreachable_code, clippy::all)]\n\
     {sig} {{\n\
     let fd = rt.field();"
  );
  if opt.registers > 0 {
    let mut inits: Vec<String> = vec!["fd.zero()".into(); opt.registers];
    for &(arg_i, slot) in &opt.live_inputs {
      inits[slot] = format!("arg[{arg_i}]");
    }
    for &(slot, v) in &opt.initial {
      inits[slot] = emit_val(Val::Const(v));
    }
    for (slot, init) in inits.iter().enumerate() {
      let _ = writeln!(s, "let mut r{slot} = {init};");
    }
  }

  let has_return =
    opt.blocks.iter().any(|b| matches!(b.term, OptTerm::Return { .. }));
  let use_ic_var = has_return && opt.blocks.len() > 1;
  if use_ic_var {
    s.push_str("let mut ic: u64 = 0;\n");
  }

  if opt.blocks.is_empty() {
    s.push_str("unreachable!(\"empty function\")\n}\n");
    return;
  }

  let ctx = EmitCtx {
    id,
    plan,
    chunk_size,
    source_code: &program.functions[id].code,
    closed,
    opt,
    is_heavy,
    entry_pf,
    skip_grow,
    use_ic_var,
    leaf_no_finish,
    unchecked_finish,
  };

  if let Some(dom) = &opt.dom {
    let empty_tallies = BTreeSet::new();
    emit_dom_node(&ctx, s, 0, dom, &empty_tallies);
  } else {
    emit_cyclic_fallback(&ctx, s);
  }
  s.push_str("}\n");
}

#[cfg(test)]
mod tests {
  use aiur::{
    bytecode::{Binary, Entry, Function, Instruction, Program, Type, VERSION},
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
      no_memoize: false,
      functions: vec![
        Function {
          name: "scalar".into(),
          params: vec![Type::Field, Type::Field],
          result: Type::Field,
          registers: 2,
          is_mutable: false,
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
          is_mutable: false,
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
        "format!(\"{message} (got=0x{l:x} ({l}), expected=0x{r:x} ({r}))\")"
      ),
      "{source}"
    );
    assert!(
      source.contains(
        "format!(\"{message} (word {idx}: got=0x{l:x} ({l}), expected=0x{r:x} ({r}))\")"
      ),
      "{source}"
    );
    assert!(
      source.contains(
        "fail_assert_scalar::<B>(rt, 0, 0, \"verifier returned non-1\","
      ),
      "{source}"
    );
    assert!(
      source.contains("fail_assert_word::<B>(rt, 1, 0, \"pair mismatch\", 0,"),
      "{source}"
    );
    assert!(
      source.contains("fail_assert_word::<B>(rt, 1, 0, \"pair mismatch\", 1,"),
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
        is_mutable: false,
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
      no_memoize: false,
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
      "rt.begin_or_read_mode::<2, 1, DEMAND>(caller, pc, 10,",
      "rt.begin_or_read_mode::<2, 8, DEMAND>(caller, pc, 11,",
      "rt.begin_mode::<2, 64, DEMAND>(caller, pc, 12,",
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
        is_mutable: false,
        code,
      });
    }
    let program = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      no_memoize: false,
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
    assert!(source.contains("p0::f_0::<B, false>(rt, row, a)?"));
    assert!(source.contains("p0::f_0::<B, true>(rt, row, a)?"));
    assert!(source.contains("super::p1::c_"));
  }

  #[test]
  fn optimizer_shrinks_ssa_chain_inlines_constants_and_preserves_merged_uninit()
  {
    use aiur::native::{NativeEntry, NativeFunction, NativeOp};
    // Build a 200-step straight-line SSA chain plus a diamond where r[5] is
    // written on one branch and left at its initial value 42 on the other,
    // then read after the merge (so r[5] must stay initialized & live!).
    let mut entries = Vec::new();
    // Entry 0: if r[0] == 1 fall through to chain (writes r[5] = prev);
    // else jump to entry 203 (leaves r[5] = initial 42) -> merges at 204.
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
          right: 1,
        },
        next: Some(step + 2),
      });
      prev = dst;
    }
    // Entry 201: copy prev into r[5], r[6] (initial 99, read-only constant) into 211
    entries.push(NativeEntry {
      pc: 201,
      instructions: 1,
      op: NativeOp::Copy { dest: vec![5, 211], source: vec![prev, 6] },
      next: Some(202),
    });
    entries.push(NativeEntry {
      pc: 202,
      instructions: 1,
      op: NativeOp::Jump { target: 204 },
      next: None,
    });
    // Entry 203: leaves r[5] untouched (initial 42), sets 211 = r[7] (uninit 0)
    entries.push(NativeEntry {
      pc: 203,
      instructions: 1,
      op: NativeOp::Copy { dest: vec![211], source: vec![7] },
      next: Some(204),
    });
    // Entry 204: merge returning [r[5], r[211]]
    entries.push(NativeEntry {
      pc: 204,
      instructions: 1,
      op: NativeOp::Return { values: vec![5, 211] },
      next: None,
    });

    let func = NativeFunction {
      name: "ssa_diamond".into(),
      inputs: 2,
      outputs: 2,
      registers: 212,
      is_mutable: false,
      initial: vec![(5, 42), (6, 99), (8, 123)],
      entries,
    };
    let opt = crate::opt::optimize_function(&func, GOLDILOCKS, 0, &[]);
    assert!(
      opt.registers <= 6,
      "212 SSA registers should compact to <=6, got {}",
      opt.registers
    );
    // r[5]=42 is live across the untouched branch and must remain initialized;
    // r[6]=99 was inlined into entry 201 and dead r[8]=123 pruned.
    assert_eq!(opt.initial.len(), 1, "initial = {:?}", opt.initial);
    assert_eq!(opt.initial[0].1, 42);
    assert!(opt.dom.is_some(), "acyclic CFG should have dominator layout");
  }

  #[test]
  fn dead_div_lowers_to_check_ne_and_switch_eliminates_loop() {
    let program = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      no_memoize: false,
      functions: vec![Function {
        name: "dead_div_and_switch".into(),
        params: vec![Type::Field, Type::Field],
        result: Type::Field,
        registers: 6,
        is_mutable: false,
        code: vec![
          // r[2] = 7; r[3] = r[1] - r[2]; r[4] = 1 / r[3] (dead dest!)
          Instruction::Literal { dest: 2, value: 7 },
          Instruction::Binary {
            operator: Binary::Sub,
            dest: 3,
            left: 1,
            right: 2,
          },
          Instruction::Literal { dest: 5, value: 1 },
          Instruction::Binary {
            operator: Binary::Div,
            dest: 4,
            left: 5,
            right: 3,
          },
          // 3-way branch chain on r[0] == 0 | 1 | 2
          Instruction::Branch { tests: vec![(0, 0)], otherwise: 6 },
          Instruction::Ret { value: vec![1] },
          Instruction::Branch { tests: vec![(0, 1)], otherwise: 8 },
          Instruction::Ret { value: vec![5] },
          Instruction::Branch { tests: vec![(0, 2)], otherwise: 10 },
          Instruction::Ret { value: vec![2] },
          Instruction::Fail { message: "bad tag".into() },
        ],
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "main".into(),
        function: 0,
        inputs: vec![IoType::Field, IoType::Field],
        output: Some(IoType::Field),
      }],
    }
    .check()
    .unwrap();

    let source = crate::native_executor(&program, "DeadDivSwitch").unwrap();
    assert!(
      !source.contains("rt.divide("),
      "dead div should not call rt.divide:\n{source}"
    );
    assert!(
      source.contains("\"division by zero\""),
      "dead div must preserve division-by-zero check:\n{source}"
    );
    assert!(
      !source.contains("loop {"),
      "acyclic function must not emit dispatch loop:\n{source}"
    );
    assert!(
      source.contains("match fd.to_u64("),
      "3-way branch chain should collapse to match:\n{source}"
    );
  }

  #[test]
  fn blake3_compress_ref_matches_empty_digest_and_rejects_bogus_body() {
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

    let fields = |n: usize| Type::Tuple { items: vec![Type::Field; n] };
    let io_fields = |n: usize| IoType::Tuple { items: vec![IoType::Field; n] };
    let program = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      no_memoize: false,
      functions: vec![Function {
        name: "Blake3::compress".into(),
        params: vec![fields(106)],
        result: fields(32),
        registers: 106,
        is_mutable: false,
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

  #[test]
  fn fake_b2_round1_m1_is_not_detected_as_direct() {
    let fields = |n| Type::Tuple { items: vec![Type::Field; n] };
    let io_fields = |n| IoType::Tuple { items: vec![IoType::Field; n] };
    let program = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      no_memoize: false,
      functions: vec![Function {
        name: "MmcsV7::b2_round1_m1".into(),
        params: vec![fields(104)],
        result: fields(81),
        registers: 104,
        code: vec![Instruction::Ret { value: (0..81).collect() }],
        is_mutable: false,
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "round1".into(),
        function: 0,
        inputs: vec![io_fields(104)],
        output: Some(io_fields(81)),
      }],
    }
    .check()
    .unwrap();
    let source = crate::native_executor(&program, "FakeB2Round1").unwrap();
    assert!(!source.contains("b2_round1_m1_direct"), "{source}");
  }

  #[test]
  fn fake_b2_round2_m1_is_not_detected_as_direct() {
    let fields = |n| Type::Tuple { items: vec![Type::Field; n] };
    let io_fields = |n| IoType::Tuple { items: vec![IoType::Field; n] };
    let program = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      no_memoize: false,
      functions: vec![Function {
        name: "MmcsV7::b2_round2_m1".into(),
        params: vec![fields(136)],
        result: fields(81),
        registers: 136,
        code: vec![Instruction::Ret { value: (0..81).collect() }],
        is_mutable: false,
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "round2".into(),
        function: 0,
        inputs: vec![io_fields(136)],
        output: Some(io_fields(81)),
      }],
    }
    .check()
    .unwrap();
    let source = crate::native_executor(&program, "FakeB2Round2").unwrap();
    assert!(!source.contains("b2_round2_m1_direct"), "{source}");
  }

  #[test]
  fn prefetch_scheduling_hoists_wrapper_entry_and_skips_leaf_helpers() {
    let pair = Type::Tuple { items: vec![Type::Field, Type::Field] };
    let ptr_pair = Type::Ptr { target: Box::new(pair.clone()) };
    let program = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      no_memoize: false,
      functions: vec![
        // f_0: tiny acyclic leaf arithmetic helper (no Load/Store)
        Function {
          name: "leaf_add".into(),
          params: vec![Type::Field, Type::Field],
          result: Type::Field,
          registers: 3,
          is_mutable: false,
          code: vec![
            Instruction::Binary {
              operator: Binary::Add,
              dest: 2,
              left: 0,
              right: 1,
            },
            Instruction::Ret { value: vec![2] },
          ],
        },
        // f_1: heavy 1-arg ROM reader (starts with Load on arg[0])
        Function {
          name: "read_tag".into(),
          params: vec![ptr_pair.clone()],
          result: Type::Field,
          registers: 3,
          is_mutable: false,
          code: vec![
            Instruction::Load {
              r#type: pair.clone(),
              pointer: 0,
              dest: vec![1, 2],
            },
            Instruction::Ret { value: vec![1] },
          ],
        },
        // f_2: calls f_1(arg[0]), branches on tag == 0, then loads arg[0] and
        // calls leaf_add twice on the same args.
        Function {
          name: "walk".into(),
          params: vec![ptr_pair.clone()],
          result: Type::Field,
          registers: 6,
          is_mutable: false,
          code: vec![
            Instruction::Call { function: 1, args: vec![0], dest: vec![1] },
            Instruction::Branch { tests: vec![(1, 0)], otherwise: 3 },
            Instruction::Ret { value: vec![1] },
            Instruction::Load {
              r#type: pair.clone(),
              pointer: 0,
              dest: vec![2, 3],
            },
            Instruction::Call { function: 0, args: vec![2, 3], dest: vec![4] },
            Instruction::Call { function: 0, args: vec![2, 3], dest: vec![5] },
            Instruction::Ret { value: vec![5] },
          ],
        },
        // f_3: entry point storing a pair and invoking walk.
        Function {
          name: "main".into(),
          params: vec![Type::Field, Type::Field],
          result: Type::Field,
          registers: 4,
          is_mutable: false,
          code: vec![
            Instruction::Store { r#type: pair, value: vec![0, 1], dest: 2 },
            Instruction::Call { function: 2, args: vec![2], dest: vec![3] },
            Instruction::Ret { value: vec![3] },
          ],
        },
      ],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "main".into(),
        function: 3,
        inputs: vec![IoType::Field, IoType::Field],
        output: Some(IoType::Field),
      }],
    }
    .check()
    .unwrap();

    let source = crate::native_executor(&program, "PrefetchTest").unwrap();
    // c_1 hoists entry Load before begin_or_read.
    let c1 = source
      .split("fn c_1<")
      .nth(1)
      .and_then(|s| s.split("fn f_1<").next())
      .expect("c_1 wrapper");
    assert!(c1.contains("rt.prefetch_load(1, 0, a[0]);"), "c_1:\n{c1}");
    // c_2 hoists entry heavy 1-arg call c_1 AND narrow-branch Load before begin_or_read.
    let c2 = source
      .split("fn c_2<")
      .nth(1)
      .and_then(|s| s.split("fn f_2<").next())
      .expect("c_2 wrapper");
    assert!(c2.contains("rt.prefetch_call::<1>(1, &[a[0]]);"), "c_2:\n{c2}");
    assert!(c2.contains("rt.prefetch_load(2, 3, a[0]);"), "c_2:\n{c2}");
    // f_2 does not re-emit the wrapper-hoisted Load prefetch or prefetch leaf f_0.
    let f2 = source.split("fn f_2<").nth(1).expect("f_2 body");
    assert!(!f2.contains("rt.prefetch_load(2, 3,"), "dup in f_2:\n{f2}");
    assert!(!f2.contains("rt.prefetch_call::<2>(0,"), "leaf prefetched:\n{f2}");
  }

  #[test]
  fn no_memoize_and_mutable_slice_codegen_emits_push_log_and_ram_ops() {
    let mut_slice_f = Type::MutSlice { target: Box::new(Type::Field) };
    let program = Program {
      version: 3,
      modulus: GOLDILOCKS,
      no_memoize: true,
      functions: vec![
        // fn 0: pure no_memoize helper taking MutSlice, running SliceSub + SliceLen
        Function {
          name: "sub_len".into(),
          params: vec![mut_slice_f],
          result: Type::Field,
          registers: 7,
          is_mutable: false,
          code: vec![
            Instruction::Literal { dest: 2, value: 1 },
            Instruction::Literal { dest: 3, value: 2 },
            Instruction::SliceSub {
              r#type: Type::Field,
              slice: vec![0, 1],
              start: 2,
              len: 3,
              dest: vec![4, 5],
            },
            Instruction::SliceLen {
              r#type: Type::Field,
              slice: vec![4, 5],
              dest: 6,
            },
            Instruction::Ret { value: vec![6] },
          ],
        },
        // fn 1: mutable entry exercising all RAM + slice opcodes + pure call
        Function {
          name: "main".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 14,
          is_mutable: true,
          code: vec![
            Instruction::Alloc {
              r#type: Type::Field,
              values: vec![0],
              dest: 1,
            },
            Instruction::Read {
              r#type: Type::Field,
              pointer: 1,
              dest: vec![2],
            },
            Instruction::Write {
              r#type: Type::Field,
              pointer: 1,
              values: vec![2],
            },
            Instruction::MutPtrEq { dest: 3, left: 1, right: 1 },
            Instruction::Literal { dest: 4, value: 4 },
            Instruction::AllocSlice {
              r#type: Type::Field,
              init: vec![0],
              len: 4,
              dest: vec![5, 6],
            },
            Instruction::Literal { dest: 7, value: 0 },
            Instruction::SliceWrite {
              r#type: Type::Field,
              slice: vec![5, 6],
              index: 7,
              values: vec![3],
            },
            Instruction::SliceRead {
              r#type: Type::Field,
              slice: vec![5, 6],
              index: 7,
              dest: vec![8],
            },
            Instruction::Call { function: 0, args: vec![5, 6], dest: vec![9] },
            Instruction::Binary {
              dest: 10,
              operator: Binary::Add,
              left: 8,
              right: 9,
            },
            Instruction::Ret { value: vec![10] },
          ],
        },
      ],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "main".into(),
        function: 1,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    }
    .check()
    .unwrap();

    let source = crate::native_executor(&program, "MutSliceCodegen").unwrap();
    // Zero QueryMap hash lookups or prefetch_call in no_memoize program!
    assert!(!source.contains("rt.begin_or_read"), "{source}");
    assert!(!source.contains("rt.begin::<"), "{source}");
    assert!(!source.contains("rt.begin_mode::<"), "{source}");
    assert!(!source.contains("rt.call_pure_leaf"), "{source}");
    assert!(!source.contains("rt.finish::<"), "{source}");
    assert!(!source.contains("rt.finish_mode::<"), "{source}");
    assert!(!source.contains("rt.prefetch_call"), "{source}");
    // Pure no_memoize function uses begin_push_pure + finish_push_pure + slice_sub.
    assert!(source.contains("rt.begin_push_pure::<2>(0, a);"), "{source}");
    assert!(source.contains("rt.finish_push_pure::<1>(0, row,"), "{source}");
    assert!(source.contains("rt.slice_sub(0, 2,"), "{source}");
    // Mutable function uses begin_mutable + finish_mutable + all RAM/slice ops.
    assert!(
      source.contains("rt.begin_mutable::<1>(caller, pc, 1, a)?;"),
      "{source}"
    );
    assert!(source.contains("rt.finish_mutable::<1>(1, row,"), "{source}");
    assert!(source.contains("rt.ram_alloc::<1>(1, 0,"), "{source}");
    assert!(source.contains("rt.ram_read::<1>(1, 1,"), "{source}");
    assert!(source.contains("rt.ram_write::<1>(1, 2,"), "{source}");
    assert!(source.contains("rt.slice_alloc::<1>(1, 5,"), "{source}");
    assert!(source.contains("rt.slice_write::<1>(1, 7,"), "{source}");
    assert!(source.contains("rt.slice_read::<1>(1, 8,"), "{source}");
    // Call to push-pure fn 0 passes no caller/pc arguments.
    assert!(source.contains("c_0::<B, DEMAND>(rt, &["), "{source}");
  }

  #[test]
  fn hybrid_program_keeps_memoized_pure_and_push_mutable_separate() {
    let program = Program {
      version: 3,
      modulus: GOLDILOCKS,
      no_memoize: false,
      functions: vec![
        // fn 0: pure memoized helper
        Function {
          name: "pure_inc".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 3,
          is_mutable: false,
          code: vec![
            Instruction::Literal { dest: 1, value: 1 },
            Instruction::Binary {
              dest: 2,
              operator: Binary::Add,
              left: 0,
              right: 1,
            },
            Instruction::Ret { value: vec![2] },
          ],
        },
        // fn 1: mutable caller invoking pure memoized fn 0
        Function {
          name: "mut_main".into(),
          params: vec![Type::Field],
          result: Type::Field,
          registers: 4,
          is_mutable: true,
          code: vec![
            Instruction::Alloc {
              r#type: Type::Field,
              values: vec![0],
              dest: 1,
            },
            Instruction::Read {
              r#type: Type::Field,
              pointer: 1,
              dest: vec![2],
            },
            Instruction::Call { function: 0, args: vec![2], dest: vec![3] },
            Instruction::Ret { value: vec![3] },
          ],
        },
      ],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "mut_main".into(),
        function: 1,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    }
    .check()
    .unwrap();

    let source = crate::native_executor(&program, "HybridCodegen").unwrap();
    // Pure memoized fn 0 keeps memoized leaf/mode path (never push-log).
    assert!(
      source.contains(
        "rt.begin_or_read_mode::<1, 1, DEMAND>(caller, pc, 0, a, &mut o)?"
      ),
      "{source}"
    );
    assert!(
      source.contains("rt.call_pure_leaf::<1, 1, _>(caller, pc, 0,"),
      "{source}"
    );
    assert!(source.contains("rt.finish_mode::<1, DEMAND>(0, row,"), "{source}");
    // Mutable fn 1 uses begin_mutable + finish_mutable.
    assert!(
      source.contains("rt.begin_mutable::<1>(caller, pc, 1, a)?;"),
      "{source}"
    );
    assert!(source.contains("rt.finish_mutable::<1>(1, row,"), "{source}");
  }
}

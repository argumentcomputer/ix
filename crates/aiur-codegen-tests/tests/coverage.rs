//! The generated executor must reproduce the interpreter's record, row for
//! row, and its failures, at the same function and instruction.
use aiur::bytecode::Program;
use aiur::bytecode::Type;
use aiur::execute::ExecutionError;
use aiur::field::{FieldBackend, NativeField};
use aiur::hints::HintEntry;
use aiur::native::record_diff;
use multi_stark::p3_goldilocks::Goldilocks;

#[allow(warnings, clippy::all, clippy::pedantic)]
mod generated {
  include!(concat!(env!("OUT_DIR"), "/coverage.rs"));
}
#[allow(warnings, clippy::all, clippy::pedantic)]
mod generated_concrete {
  include!(concat!(env!("OUT_DIR"), "/coverage_concrete.rs"));
}
use generated::Coverage;
use generated_concrete::CoverageConcrete;

fn program() -> Program {
  serde_json::from_slice(include_bytes!("fixtures/coverage.json")).unwrap()
}

fn hints() -> Vec<HintEntry> {
  (0..32)
    .map(|key| HintEntry {
      channel: String::new(),
      r#type: Type::Field,
      key_type: Type::Field,
      key: vec![key],
      output: vec![key * 7 + 1],
    })
    .collect()
}

const CASES: &[(&str, &[u64])] = &[
  ("main", &[0, 1, 2, 5, 12, 31]),
  ("fib", &[0, 1, 20]),
  ("even", &[0, 7, 40]),
  ("rom", &[0, 3]),
  ("table", &[0, 7, 8, 1000]),
  ("guard", &[5, 4]),
  ("divide", &[1, 9, 0]),
  ("assert", &[3, 4]),
  ("fail", &[0, 1]),
  ("cycle", &[0]),
  ("dangling", &[0, 17]),
  ("unchecked", &[3, 8]),
  ("xored", &[0, 2, 3, 4, 9]),
];

fn same_error(a: &ExecutionError, b: &ExecutionError) -> bool {
  a.function == b.function
    && a.instruction == b.instruction
    && a.message == b.message
}

fn check<K: aiur::native::Kernel<B>, B: FieldBackend<Word = u64>>(
  program: &aiur::bytecode::CheckedProgram<B>,
  field: B,
) {
  let prepared = program.prepare_hints(&hints()).unwrap();
  let native = prepared.bind_native::<K>().unwrap();
  let mut successes = 0;
  let mut failures = 0;
  for (entry, inputs) in CASES {
    for &x in *inputs {
      let args = vec![field.from_u64(x)];
      let a = prepared.execute(entry, args.clone());
      let b = native.execute(entry, args);
      match (a, b) {
        (Ok(a), Ok(b)) => {
          record_diff(&a, &b).unwrap_or_else(|e| panic!("{entry}({x}): {e}"));
          successes += 1;
        },
        (Err(a), Err(b)) => {
          assert!(same_error(&a, &b), "{entry}({x}): {a} vs {b}");
          failures += 1;
        },
        (a, b) => panic!(
          "{entry}({x}): interpreter {:?}, native {:?}",
          a.map(|r| r.output),
          b.map(|r| r.output)
        ),
      }
    }
  }
  assert!(
    successes >= 20 && failures >= 9,
    "{successes} successes, {failures} failures"
  );
}

#[test]
fn native_records_match_the_interpreter_over_a_prime_field() {
  let program = program().check().unwrap();
  check::<Coverage, _>(&program, program.field());
}

#[test]
fn native_records_match_the_interpreter_over_goldilocks() {
  let program = program().check_field::<Goldilocks>().unwrap();
  check::<Coverage, _>(&program, NativeField::<Goldilocks>::new());
}

#[test]
fn concrete_native_records_match_the_interpreter_over_goldilocks() {
  let program = program().check_field::<multi_stark::types::Val>().unwrap();
  check::<CoverageConcrete, _>(
    &program,
    NativeField::<multi_stark::types::Val>::new(),
  );
}

#[test]
fn binding_rejects_a_different_program() {
  let mut changed = program();
  changed.functions[9].name = "divide2".into();
  let changed = changed.check().unwrap();
  let prepared = changed.prepare_hints(&hints()).unwrap();
  match prepared.bind_native::<Coverage>() {
    Err(e) => assert!(e.contains("fingerprint"), "{e}"),
    Ok(_) => panic!("a kernel bound to a different program"),
  }
}

#[test]
fn native_records_match_the_interpreter_with_map_overrides() {
  let program = program().check_field::<Goldilocks>().unwrap();
  let field = NativeField::<Goldilocks>::new();
  let mut overrides = aiur::maps::MapOverrides::new();
  overrides
    .insert_fixed::<1, 1>("double", move |[x]| {
      let x = field.to_u64(x);
      if x >= 8 {
        return Err("double: input out of range".into());
      }
      Ok((usize::try_from(x).unwrap(), [field.from_u64(2 * x)]))
    })
    .unwrap();
  let prepared = program
    .prepare_hints(&hints())
    .unwrap()
    .with_map_overrides(&overrides)
    .unwrap();
  let native = prepared.bind_native::<Coverage>().unwrap();
  for (entry, inputs) in
    [("table", &[0u64, 5, 7, 8, 1000][..]), ("main", &[0, 3, 12][..])]
  {
    for &x in inputs {
      let args = vec![field.from_u64(x)];
      match (prepared.execute(entry, args.clone()), native.execute(entry, args))
      {
        (Ok(a), Ok(b)) => {
          record_diff(&a, &b).unwrap_or_else(|e| panic!("{entry}({x}): {e}"))
        },
        (Err(a), Err(b)) => {
          assert!(same_error(&a, &b), "{entry}({x}): {a} vs {b}")
        },
        _ => panic!("{entry}({x}): only one executor failed"),
      }
    }
  }
}

#[test]
fn binding_rejects_an_override_that_disagrees_with_its_table() {
  let program = program().check_field::<Goldilocks>().unwrap();
  let field = NativeField::<Goldilocks>::new();
  let mut overrides = aiur::maps::MapOverrides::new();
  overrides
    .insert_fixed::<2, 1>("xor", move |[a, b]| {
      let (a, b) = (field.to_u64(a), field.to_u64(b));
      if a >= 4 || b >= 4 {
        return Err("xor: input out of range".into());
      }
      let row = usize::try_from(a * 4 + b).unwrap();
      Ok((row, [field.from_u64((a ^ b) + u64::from(row == 5))]))
    })
    .unwrap();
  let prepared = program
    .prepare_hints(&hints())
    .unwrap()
    .with_map_overrides(&overrides)
    .unwrap();
  match prepared.bind_native::<Coverage>() {
    Err(e) => assert!(e.contains("disagrees"), "{e}"),
    Ok(_) => {
      panic!("bound a kernel to an override that disagrees with its table")
    },
  }
}

#[test]
fn executor_names_must_be_identifiers() {
  let program = program().check().unwrap();
  assert!(aiur_codegen::native_executor(&program, "not valid").is_err());
  assert!(aiur_codegen::native_executor(&program, "9lives").is_err());
}

#[test]
fn native_demand_matches_interpreter_demand_and_eager_coverage() {
  let checked = program().check_field::<Goldilocks>().unwrap();
  let field = NativeField::<Goldilocks>::new();
  let prepared = checked.prepare_hints(&hints()).unwrap();
  let native = prepared.bind_native::<Coverage>().unwrap();

  let retained: Vec<usize> = checked
    .program()
    .functions
    .iter()
    .enumerate()
    .filter_map(|(i, f)| matches!(f.name.as_str(), "fib" | "even").then_some(i))
    .collect();
  assert_eq!(retained.len(), 2);
  let plan = aiur::DemandPlan::prepare(&checked, &retained);

  let mut successes = 0;
  let mut failures = 0;
  for (entry, inputs) in CASES {
    for &x in *inputs {
      let args = vec![field.from_u64(x)];
      let interp_d = prepared.execute_demand(entry, args.clone(), &plan);
      let native_d = native.execute_demand(entry, args.clone(), &plan);
      let eager = native.execute(entry, args);
      match (interp_d, native_d, eager) {
        (Ok(a), Ok(b), Ok(e)) => {
          assert_eq!(a.output, b.output, "{entry}({x}): demand outputs differ");
          assert_eq!(b.output, e.output, "{entry}({x}): eager output differs");
          for &fn_id in &retained {
            let rows_a: Vec<_> = a
              .queries
              .callable_iter(fn_id)
              .map(|(k, v)| {
                (k.into_owned(), v.output.into_owned(), v.multiplicity)
              })
              .collect();
            let rows_b: Vec<_> = b
              .queries
              .callable_iter(fn_id)
              .map(|(k, v)| {
                (k.into_owned(), v.output.into_owned(), v.multiplicity)
              })
              .collect();
            let rows_e: Vec<_> = e
              .queries
              .callable_iter(fn_id)
              .map(|(k, v)| {
                (k.into_owned(), v.output.into_owned(), v.multiplicity)
              })
              .collect();
            assert_eq!(
              rows_a, rows_b,
              "{entry}({x}) fn {fn_id}: native vs interp demand retained rows differ"
            );
            assert_eq!(
              rows_b, rows_e,
              "{entry}({x}) fn {fn_id}: native demand vs eager retained rows differ"
            );
          }
          successes += 1;
        },
        (Err(a), Err(b), Err(e)) => {
          assert!(same_error(&a, &b), "{entry}({x}): demand {a} vs {b}");
          assert!(
            same_error(&b, &e),
            "{entry}({x}): demand vs eager {b} vs {e}"
          );
          failures += 1;
        },
        (a, b, e) => panic!(
          "{entry}({x}): mismatch interp_d={:?} native_d={:?} eager={:?}",
          a.map(|r| r.output),
          b.map(|r| r.output),
          e.map(|r| r.output),
        ),
      }
    }
  }
  assert!(
    successes >= 20 && failures >= 9,
    "{successes} successes, {failures} failures"
  );
}

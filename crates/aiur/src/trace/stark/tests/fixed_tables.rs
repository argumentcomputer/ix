//! The fixed tables `fixed_tables` builds, written as text for the Lean
//! mirror (`Ix.Cert.MultiStark.FixedTables`) to compare cell by cell.
//!
//! `tests/fixtures/fixed-tables.ixa` is [`rich`]'s package, and
//! `tests/fixtures/fixed-tables.txt` its fixed tables;
//! `tests/fixtures/fixed-tables-key.ixa`, `fixed-tables-key.txt`,
//! `fixed-tables-key.vk` and `fixed-tables-key.claims` are [`fixture`]'s
//! package, fixed tables, batch verifying key and the serialized public claim
//! of `root(3) = 9`. Set `AIUR_WRITE_FIXTURES=1` to rewrite them.
//!
//! `AIUR_DUMP_FIXED_TABLES=<package.ixa>:<out.txt>` writes the fixed tables
//! of another compiled package, such as the IxVM program, in the same format.
use super::*;
use crate::bytecode::{Map, Table};

/// The fixed tables of `plan`, one per group of maps of equal row count, in
/// circuit order: height, preprocessed width and rows (empty for a group
/// whose input table has no rows, which gets no fixed trace).
fn dump(plan: &TracePlan<'_>) -> String {
  let mut circuits = vec![];
  let mut names = vec![];
  let tables =
    tables::fixed_tables(plan, &mut circuits, &mut names, 1, true, 0, false)
      .unwrap();
  let mut out = format!("aiur-fixed-tables/1\n{}\n", tables.len());
  for (table, circuit) in tables.iter().zip(&circuits) {
    out.push_str(&format!("{} {}\n", table.height, table.preprocessed_width));
    if let Some(matrix) = &circuit.preprocessed {
      for row in matrix.values.chunks(matrix.width) {
        let row: Vec<String> =
          row.iter().map(|v| v.as_canonical_u64().to_string()).collect();
        out.push_str(&row.join(" "));
        out.push('\n');
      }
    }
  }
  out
}

/// [`fixture`]'s program with more maps: two maps sharing an input
/// table (`square`, `cube`), a group of another row count (`sum`, five rows
/// of pairs, padded to eight), a unit table of one row, and a map of empty
/// tables.
fn rich() -> (CheckedProgram, TraceArtifact) {
  let (program, artifact) = fixture();
  let mut p = program.program().clone();
  let field = Type::Field;
  let tuple = |items: Vec<Type>| Type::Tuple { items };
  let table = |name: &str, r#type: Type, rows: Vec<Vec<u64>>| Table {
    name: name.into(),
    r#type,
    rows,
  };
  let map = |name: &str,
             params: Vec<Type>,
             result: Type,
             io: (usize, usize)| {
    Map { name: name.into(), params, result, input: io.0, output: io.1 }
  };
  p.tables.push(table("zs", field.clone(), vec![vec![8], vec![27], vec![64]]));
  p.tables.push(table(
    "pairs",
    tuple(vec![field.clone(), field.clone()]),
    (1..=5).map(|i| vec![i, 10 * i]).collect(),
  ));
  p.tables.push(table(
    "sums",
    field.clone(),
    (1..=5).map(|i| vec![11 * i]).collect(),
  ));
  p.tables.push(table("unit", tuple(vec![]), vec![vec![]]));
  p.tables.push(table("none", tuple(vec![field.clone()]), vec![]));
  p.tables.push(table("none_out", field.clone(), vec![]));
  p.maps.push(map("cube", vec![field.clone()], field.clone(), (0, 2)));
  p.maps.push(map(
    "sum",
    vec![field.clone(), field.clone()],
    field.clone(),
    (3, 4),
  ));
  p.maps.push(map("unit", vec![], tuple(vec![]), (5, 5)));
  p.maps.push(map("none", vec![field.clone()], field, (6, 7)));
  (p.check().unwrap(), artifact)
}

/// Batch claims as the verifiers read them (`stark_verifier::claims_bytes`):
/// the claim count, then each claim's length and words, all `u64` LE.
fn claims_bytes(claims: &[Vec<Val>]) -> Vec<u8> {
  let mut bytes = (claims.len() as u64).to_le_bytes().to_vec();
  for claim in claims {
    bytes.extend_from_slice(&(claim.len() as u64).to_le_bytes());
    for word in claim {
      bytes.extend_from_slice(&word.as_canonical_u64().to_le_bytes());
    }
  }
  bytes
}

/// The package of a test program, at the current bytecode version: the
/// programs of this module are written at version 1, which the Lean decoder
/// (`Aiur.Tiling.Ixa.decodePackage`) does not read.
fn package_of(
  program: &CheckedProgram,
  artifact: &TraceArtifact,
) -> crate::artifact::Package {
  let mut program = program.program().clone();
  program.version = crate::bytecode::VERSION;
  crate::artifact::Package { program, trace: Some(activate(artifact.clone())) }
}

fn fixture_path(name: &str) -> String {
  format!("{}/tests/fixtures/{name}", env!("CARGO_MANIFEST_DIR"))
}

/// The stored fixture `name`, rewritten first under `AIUR_WRITE_FIXTURES`.
fn check_fixture(name: &str, bytes: &[u8]) {
  let path = fixture_path(name);
  if std::env::var_os("AIUR_WRITE_FIXTURES").is_some() {
    std::fs::write(&path, bytes).unwrap();
  }
  assert_eq!(
    std::fs::read(&path).unwrap(),
    bytes,
    "{name}: rewrite with AIUR_WRITE_FIXTURES=1"
  );
}

#[test]
fn fixed_tables_fixtures_are_current() {
  let (program, artifact) = rich();
  let package = package_of(&program, &artifact);
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let text = dump(&plan);
  assert!(text.starts_with("aiur-fixed-tables/1\n4\n4 4\n"), "{text}");
  check_fixture("fixed-tables.ixa", &package.encode());
  check_fixture("fixed-tables.txt", text.as_bytes());

  let (program, artifact) = fixture();
  let package = package_of(&program, &artifact);
  let plan = TracePlan::new(&program, activate(artifact)).unwrap();
  let backend = Backend::for_batch_verification(&plan, parameters()).unwrap();
  let key = backend.verifying_key_bytes().unwrap();
  // The public claim of `root(3) = 9` and the entry index a verifier reads
  // from the claim of zero arguments, as `ix-prover`'s `identity` does.
  let claim = backend.claim("root", &[3], &[9]).unwrap();
  assert_eq!(claim[..2], backend.claim("root", &[0], &[0]).unwrap()[..2]);
  check_fixture("fixed-tables-key.ixa", &package.encode());
  check_fixture("fixed-tables-key.txt", dump(&plan).as_bytes());
  check_fixture("fixed-tables-key.vk", &key);
  check_fixture("fixed-tables-key.claims", &claims_bytes(&[claim]));
}

#[test]
fn dump_fixed_tables_of_package() {
  let Ok(spec) = std::env::var("AIUR_DUMP_FIXED_TABLES") else {
    return;
  };
  let (input, output) = spec.split_once(':').unwrap();
  let bytes = std::fs::read(input).unwrap();
  let (program, trace) =
    crate::artifact::Package::decode(&bytes).unwrap().traced().unwrap();
  let mut program = program.check().unwrap();
  program.track_depth(&trace).unwrap();
  let plan = TracePlan::new(&program, trace).unwrap();
  std::fs::write(output, dump(&plan)).unwrap();
}

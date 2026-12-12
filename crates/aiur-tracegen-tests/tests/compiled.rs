//! Compiled writers (`AIUR_GPU_TRACE=compiled`) against host population on
//! `aiur`'s fixtures: every compiled tile's words, and proof bytes, which
//! also cover the range tables the gap limbs use.
#![cfg(feature = "cuda")]
use aiur::{
  bytecode::CheckedProgram,
  trace::{
    TraceArtifact, TracePlan,
    stark::{Backend, Parameters},
  },
};
use multi_stark::batch::Retention;
use std::{path::Path, sync::Mutex};

/// `AIUR_GPU_TRACE` is read when a backend is built.
static ENVIRONMENT: Mutex<()> = Mutex::new(());

// At the proved inner preset (query proof of work 20), which the key floor requires.
const PARAMETERS: Parameters = Parameters {
  log_blowup: 2,
  num_queries: 136,
  commit_proof_of_work_bits: 0,
  query_proof_of_work_bits: 20,
};

fn fixture(name: &str, depth: bool) -> (CheckedProgram, TraceArtifact) {
  let path =
    format!("{}/../aiur/tests/fixtures/{name}.ixa", env!("CARGO_MANIFEST_DIR"));
  let (package, _) = aiur::artifact::Package::load(Path::new(&path)).unwrap();
  let (program, trace) = package.traced().unwrap();
  let mut program = program.check().unwrap();
  if depth {
    program.track_depth(&trace).unwrap();
  }
  (program, trace)
}

fn backend<'p, 'a>(plan: &'p TracePlan<'a>, mode: &str) -> Backend<'p, 'a> {
  let _guard = ENVIRONMENT.lock().unwrap_or_else(|e| e.into_inner());
  // SAFETY: tests that read or write the environment hold the lock.
  unsafe { std::env::set_var("AIUR_GPU_TRACE", mode) };
  Backend::for_batch(plan, PARAMETERS).unwrap()
}

/// Checks the compiled tiles of `circuits` (at least) against the host,
/// then proves `entry(arg)` with host and compiled population for each
/// shard height in `rows` and compares the bytes.
fn compiled_matches_host(
  name: &str,
  depth: bool,
  entry: &str,
  args: &[u64],
  circuits: &[&str],
  rows: &[usize],
) {
  aiur::trace::stark::compiled::register(match name {
    "depth" => &aiur_tracegen_tests::depth::BUNDLE,
    "memory" => &aiur_tracegen_tests::memory::BUNDLE,
    _ => &aiur_tracegen_tests::grouping::BUNDLE,
  });
  let (program, trace) = fixture(name, depth);
  let plan = TracePlan::new(&program, trace).unwrap();
  let record = program.execute(entry, args.to_vec()).unwrap();
  let compiled = backend(&plan, "compiled");
  let (_, tiles, _) = compiled.check_device_tiles(&record).unwrap();
  for circuit in circuits {
    assert!(
      tiles
        .iter()
        .any(|t| t.circuit == *circuit && t.provider == "gpu_codegen"),
      "{circuit} has no compiled writer"
    );
  }
  for tile in &tiles {
    assert_eq!((tile.mismatches, tile.noncanonical), (0, 0), "{tile:?}");
  }
  let host = backend(&plan, "cpu");
  for &rows in rows {
    let layout = host.uniform_layout(&record, rows).unwrap();
    let prove = |backend: &Backend<'_, '_>, retention| {
      backend
        .prove_incremental(
          &record,
          entry,
          args,
          &record.output,
          &layout,
          retention,
        )
        .unwrap()
        .to_bytes()
        .unwrap()
    };
    let expected = prove(&host, Retention::Retain);
    for retention in [Retention::Retain, Retention::Regenerate] {
      assert_eq!(
        prove(&compiled, retention),
        expected,
        "{name} with {rows} rows, {retention:?}"
      );
    }
  }
}

/// Exact slots (`even`/`odd`, `owned`/`link`), gap slots with two limbs
/// (`fib`) and external slots (`run`).
#[test]
fn compiled_depth_circuits_match_host_population() {
  compiled_matches_host(
    "depth",
    true,
    "Depth::run",
    &[1], // 2^(12 - 12) = depth::at(12)
    &["Depth::fib", "Depth::even", "Depth::odd", "Depth::run"],
    &[4, 64],
  );
}

/// Stores and loads of widths 0, 1 and 2, with cells shared across types.
#[test]
fn compiled_memory_circuits_match_host_population() {
  for args in [[3, 0, 7], [3, 3, 3]] {
    compiled_matches_host("memory", false, "root", &args, &["root"], &[2, 8]);
  }
}

/// A grouped circuit with ROM stores and loads.
#[test]
fn compiled_grouped_circuits_match_host_population() {
  compiled_matches_host(
    "grouping",
    false,
    "Grouped::run",
    &[3],
    &["arithmetic_and_memory"],
    &[2, 8],
  );
}

/// Advice arena reads (`ixvm.io.read` and `ixvm.io.read2`) over both byte and
/// word arenas, matching host tiles and STARK proof bytes.
#[test]
fn compiled_arena_read_circuit_matches_host_population() {
  use aiur::{
    hints::HintChannels,
    library::{
      advice::{Advice, Entry, Payload},
      io::StreamAdvice,
    },
  };
  aiur::trace::stark::compiled::register(&aiur_tracegen_tests::arena::BUNDLE);
  let (program, trace) = aiur_tracegen_tests::arena_fixture::build();
  let plan = TracePlan::new(&program, trace).unwrap();
  let advice = Advice::from_entries(
    program.field(),
    [
      Entry { channel: 0, key: &[1], payload: Payload::Bytes(&[7, 0, 255, 9]) },
      Entry { channel: 2, key: &[2], payload: Payload::Bytes(&[3]) },
      Entry {
        channel: 2,
        key: &[3],
        payload: Payload::Words(&[
          aiur_tracegen_tests::arena_fixture::GOLDILOCKS_MODULUS - 1,
          1 << 40,
        ]),
      },
    ],
  )
  .unwrap();
  let mut channels = HintChannels::new();
  advice.register_read::<1>("ixvm.io.read", true, &mut channels).unwrap();
  advice.register_read::<2>("ixvm.io.read2", false, &mut channels).unwrap();
  let hints = program.prepare_hint_channels(&[], &channels).unwrap();
  let compiled = backend(&plan, "compiled");
  let host = backend(&plan, "cpu");
  for args in [vec![0, 0], vec![0, 2], vec![2, 0], vec![2, 1]] {
    let record = hints.execute("root", args.clone()).unwrap();
    let (_, tiles, _) = compiled.check_device_tiles(&record).unwrap();
    assert!(
      tiles.iter().any(|t| t.circuit == "root" && t.provider == "gpu_codegen"),
      "root has no compiled writer"
    );
    for tile in &tiles {
      assert_eq!((tile.mismatches, tile.noncanonical), (0, 0), "{tile:?}");
    }
    for rows in [2, 8] {
      let layout = host.uniform_layout(&record, rows).unwrap();
      let prove = |b: &Backend<'_, '_>, retention| {
        b.prove_incremental(
          &record,
          "root",
          &args,
          &record.output,
          &layout,
          retention,
        )
        .unwrap()
        .to_bytes()
        .unwrap()
      };
      let expected = prove(&host, Retention::Retain);
      for retention in [Retention::Retain, Retention::Regenerate] {
        assert_eq!(
          prove(&compiled, retention),
          expected,
          "arena read {args:?} with {rows} rows, {retention:?}"
        );
      }
    }
  }
}

/// Vectorized (`planVersion=4`, K=4 and K=2 with tail-padded active rows and
/// depth slots) circuits bind compiled CUDA writers, match host population and
/// `population.cu` byte-for-byte across tiles, and produce valid identical
/// proofs.
#[test]
fn compiled_vectorized_depth_circuits_match_host_and_interpreter() {
  use aiur::trace::VectorizedChip;
  aiur::trace::stark::compiled::register(
    &aiur_tracegen_tests::depth_vectorized::BUNDLE,
  );
  let (program, mut trace) = fixture("depth", true);
  trace.version = 4;
  trace.vectorized = vec![
    VectorizedChip { chip: "Depth::fib".into(), lanes: 4 },
    VectorizedChip { chip: "Depth::even".into(), lanes: 2 },
    VectorizedChip { chip: "Depth::odd".into(), lanes: 2 },
  ];
  let plan = TracePlan::new(&program, trace).unwrap();
  // `Depth::run(1)` records 13 `fib` rows (K=4 -> 4 phys rows, 3 tail lanes),
  // 7 `even` rows (K=2 -> 4 phys rows, 1 tail lane), and 6 `odd` rows (K=2 ->
  // 3 exact phys rows).
  let entry = "Depth::run";
  let args = [1u64];
  let record = program.execute(entry, args.to_vec()).unwrap();
  let compiled = backend(&plan, "compiled");
  let (_, tiles, _) = compiled.check_device_tiles(&record).unwrap();
  for circuit in ["Depth::fib", "Depth::even", "Depth::odd", "Depth::run"] {
    assert!(
      tiles
        .iter()
        .any(|t| t.circuit == circuit && t.provider == "gpu_codegen"),
      "{circuit} has no compiled writer"
    );
    assert!(
      tiles
        .iter()
        .any(|t| t.circuit == circuit && t.provider == "gpu_interpreter"),
      "{circuit} has no interpreter comparison"
    );
  }
  for tile in &tiles {
    assert_eq!((tile.mismatches, tile.noncanonical), (0, 0), "{tile:?}");
  }
  let host = backend(&plan, "cpu");
  let interpreted = backend(&plan, "generated");
  for rows in [2, 4, 64] {
    let layout = host.uniform_layout(&record, rows).unwrap();
    let prove = |b: &Backend<'_, '_>, retention| {
      b.prove_incremental(
        &record,
        entry,
        &args,
        &record.output,
        &layout,
        retention,
      )
      .unwrap()
    };
    let expected = prove(&host, Retention::Retain);
    let expected_bytes = expected.to_bytes().unwrap();
    host.verify_batch(entry, &args, &record.output, &expected).unwrap();
    assert_eq!(
      prove(&interpreted, Retention::Regenerate).to_bytes().unwrap(),
      expected_bytes,
      "vectorized depth interpreter mismatch with {rows} rows"
    );
    for retention in [Retention::Retain, Retention::Regenerate] {
      let proof = prove(&compiled, retention);
      host.verify_batch(entry, &args, &record.output, &proof).unwrap();
      assert_eq!(
        proof.to_bytes().unwrap(),
        expected_bytes,
        "vectorized depth compiled mismatch with {rows} rows, {retention:?}"
      );
    }
  }
}

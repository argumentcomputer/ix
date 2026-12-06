//! The formal Aiur recursive verifier (`MultiStark::verify_multi_stark_proof`)
//! on the batch fixtures of `Tests/Fixtures/MultiStark/` (written by
//! `multi_stark_fixtures.rs`). The valid one-shard and multishard fixtures
//! use stage-1 pinning. A changed value at `z₀`, a key with the
//! pinning flag cleared or out of range, a pinned proof without its values,
//! and an unpinned batch of two shards are rejected.
//!
//! Needs the exported recursion package (`stark-export export-trace`), named
//! by `IX_RECURSION_TEST_ARTIFACT`.

use aiur::field::FieldBackend;
use multi_stark::batch::BatchProof;
use multi_stark::types::{GoldilocksBlake3V6Config, Val};
use std::path::{Path, PathBuf};

fn fixtures() -> PathBuf {
  Path::new(env!("CARGO_MANIFEST_DIR")).join("../../Tests/Fixtures/MultiStark")
}

struct Fixture {
  key: Vec<u8>,
  claims: Vec<u8>,
  proof: Vec<u8>,
}

impl Fixture {
  fn load(dir: &str) -> Self {
    let dir = fixtures().join(dir);
    let read = |name: &str| std::fs::read(dir.join(name)).unwrap();
    Self {
      key: read("system.bin"),
      claims: read("claims.bin"),
      proof: read("proof.bin"),
    }
  }
}

/// The offset of the pinning flag in a key: the 6-byte header, the 32-byte
/// `vk_digest` and seven `u16` parameters.
const PINNING_FLAG_OFFSET: usize = 6 + 32 + 2 * 7;

#[test]
#[ignore = "requires IX_RECURSION_TEST_ARTIFACT to name an exported recursion package"]
fn recursive_verifier_checks_pinned_batches() {
  let path = std::env::var("IX_RECURSION_TEST_ARTIFACT").unwrap();
  let (package, _) = aiur::artifact::Package::load(path.as_ref()).unwrap();
  let program = package.program.check_field::<Val>().unwrap();
  let run = |key: &[u8], claims: &[u8], proof: &[u8]| {
    let invocation = stark_verifier::invocation(key, claims, proof);
    let args = program.field().decode(&invocation.args).unwrap();
    stark_verifier::prepare(&program, &invocation.streams)
      .unwrap()
      .execute(&invocation.entry, args)
      .map(|_| ())
      .map_err(|e| e.to_string())
  };
  for dir in ["", "memseg_two_shard", "prep_first", "single_no_prep"] {
    let f = Fixture::load(dir);
    assert_eq!(
      f.key[PINNING_FLAG_OFFSET..PINNING_FLAG_OFFSET + 2],
      [1, 0],
      "fixture {dir:?}"
    );
    run(&f.key, &f.claims, &f.proof)
      .unwrap_or_else(|e| panic!("fixture {dir:?} rejected: {e}"));
  }

  // A shard of `two_shard` leaves a circuit with a fixed trace inactive,
  // which the recursive verifier rejects.
  let f = Fixture::load("two_shard");
  assert!(
    run(&f.key, &f.claims, &f.proof).is_err(),
    "accepted a shard with an inactive fixed table"
  );

  let f = Fixture::load("memseg_two_shard");
  // The low byte of the first coefficient of the last value at `z₀`, the
  // last 24 bytes of the proof.
  let mut tampered = f.proof.clone();
  let at = tampered.len() - 24;
  tampered[at] ^= 1;
  assert!(
    run(&f.key, &f.claims, &tampered).is_err(),
    "accepted a changed value at z0"
  );

  let mut unpinned = f.key.clone();
  unpinned[PINNING_FLAG_OFFSET] = 0;
  assert!(
    run(&unpinned, &f.claims, &f.proof).is_err(),
    "accepted a pinned proof under a key with the flag cleared"
  );

  let mut flag = f.key.clone();
  flag[PINNING_FLAG_OFFSET] = 2;
  assert!(
    run(&flag, &f.claims, &f.proof).is_err(),
    "accepted a pinning flag of 2"
  );

  let mut stripped =
    BatchProof::<GoldilocksBlake3V6Config>::from_bytes(&f.proof).unwrap();
  assert!(!stripped.pinned.is_empty());
  stripped.pinned.clear();
  assert!(
    run(&f.key, &f.claims, &stripped.to_bytes().unwrap()).is_err(),
    "accepted a pinned batch without its values at z0"
  );

  let f = Fixture::load("unpinned_two_shard");
  let one_shard =
    std::fs::read(fixtures().join("unpinned_two_shard/one_shard.bin")).unwrap();
  assert!(
    run(&f.key, &f.claims, &one_shard).is_err(),
    "accepted a valid unpinned one-shard batch"
  );
  assert_eq!(f.key[PINNING_FLAG_OFFSET..PINNING_FLAG_OFFSET + 2], [0, 0]);
  assert!(
    run(&f.key, &f.claims, &f.proof).is_err(),
    "accepted an unpinned batch of two shards"
  );
}

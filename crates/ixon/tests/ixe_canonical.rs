//! Canonical environments must survive full decoding and re-encoding verbatim.

use ixon::Env;
use std::path::Path;

fn check_directory_64b(dir: &Path) -> usize {
  let mut n = 0;
  for entry in std::fs::read_dir(dir).unwrap() {
    let entry = entry.unwrap();
    let path = entry.path();
    let kind = entry.file_type().unwrap();
    if kind.is_dir() {
      n += check_directory_64b(&path);
    } else if kind.is_file() && path.extension().is_some_and(|x| x == "ixe") {
      let bytes = std::fs::read(&path).unwrap();
      let mut input = bytes.as_slice();
      let env =
        Env::get(&mut input).unwrap_or_else(|e| panic!("{path:?}: {e}"));
      assert!(input.is_empty(), "{path:?}: unread suffix");
      let mut encoded = Vec::new();
      env.put(&mut encoded).unwrap();
      assert!(encoded == bytes, "{path:?}: reencoding mismatch");
      n += 1;
    }
  }
  n
}

fn check_legacy_v05_directory_rejected(dir: &Path) -> usize {
  let mut n = 0;
  for entry in std::fs::read_dir(dir).unwrap() {
    let entry = entry.unwrap();
    let path = entry.path();
    let kind = entry.file_type().unwrap();
    if kind.is_dir() {
      n += check_legacy_v05_directory_rejected(&path);
    } else if kind.is_file() && path.extension().is_some_and(|x| x == "ixe") {
      let bytes = std::fs::read(&path).unwrap();
      let mut input = bytes.as_slice();
      assert!(
        Env::get(&mut input).is_err(),
        "{path:?}: legacy 32B v0.5 .ixe fixture must fail closed under 64B B2M16 Env::get"
      );
      n += 1;
    }
  }
  n
}

#[test]
fn fixtures_reencode_byte_for_byte() {
  let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
  for relative in
    ["IxCCAiur/tests/general-certified-gate", "crates/ixon/tests/fixtures"]
  {
    assert!(
      check_directory_64b(&root.join(relative)) > 0,
      "missing 64B fixtures in {relative}"
    );
  }
  // During migration only the annotation suite is still frozen at v0.5.
  // Check the format by provenance. A decode error on any migrated file
  // (including the synthetic kernel refusal) must never count as success.
  let fixtures = root.join("IxCC/fixtures");
  let mut migrated = 0;
  let mut legacy = 0;
  for entry in std::fs::read_dir(&fixtures).unwrap() {
    let entry = entry.unwrap();
    let path = entry.path();
    if entry.file_type().unwrap().is_dir() {
      if entry.file_name() == "annotations" {
        legacy += check_legacy_v05_directory_rejected(&path);
      } else {
        migrated += check_directory_64b(&path);
      }
    } else {
      assert!(!path.extension().is_some_and(|e| e == "ixe"), "{path:?}");
    }
  }
  assert_eq!((migrated, legacy), (71, 29));
}

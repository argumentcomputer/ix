use crate::statement::{CanonicalTree, ShardSet, SubjectTree, merge_sorted};
use ix_common::address::Address;
use ixon::shard::ShardInfo;
use ixon::{Axiom, Constant, ConstantInfo, Expr};
use std::sync::Arc;

mod admission;
mod lanes;
mod plan;
mod prepare;
mod scheduler;

fn addr(label: &str) -> Address {
  Address::hash(label.as_bytes())
}

/// A claim context for statements built without an environment.
pub(crate) fn ctx() -> ixon::ClaimContext {
  ixon::ClaimContext {
    spec: ixon::proof::spec_digest(),
    binding: addr("test-binding"),
    axioms: None,
    binding_assumed: false,
    literal_class: false,
  }
}

#[test]
fn sorted_merge_is_a_set_union() {
  let a = addr("a");
  let b = addr("b");
  let c = addr("c");
  let mut left = vec![a.clone(), c.clone()];
  let mut right = vec![b.clone(), c.clone()];
  left.sort_unstable();
  right.sort_unstable();
  let merged = merge_sorted(&left, &right);
  assert_eq!(merged.len(), 3);
  assert!(merged.windows(2).all(|window| window[0] < window[1]));
}

#[test]
fn cached_canonical_path_matches_root() {
  let mut leaves: Vec<Address> =
    (0..17).map(|index| addr(&format!("leaf-{index}"))).collect();
  leaves.sort_unstable();
  let tree = CanonicalTree::from_sorted(leaves.clone()).unwrap().unwrap();
  for leaf in leaves {
    let path = tree.merkle_proof(&leaf).expect("member path");
    assert!(ixon::merkle::verify_merkle_proof(&tree.root, &leaf, &path));
  }
}

#[test]
fn structural_path_uses_cached_child_roots() {
  let mut left_leaves = vec![addr("a"), addr("b")];
  let mut right_leaves = vec![addr("c"), addr("d")];
  left_leaves.sort_unstable();
  right_leaves.sort_unstable();
  let left =
    SubjectTree::canonical(left_leaves.clone(), ShardSet::singleton(0, 2))
      .unwrap();
  let right =
    SubjectTree::canonical(right_leaves.clone(), ShardSet::singleton(1, 2))
      .unwrap();
  let joined = SubjectTree::structural(left, right);
  for leaf in left_leaves.iter().chain(&right_leaves) {
    let owner = usize::from(right_leaves.contains(leaf));
    let path = joined.merkle_proof(leaf, owner).expect("member path");
    assert!(ixon::merkle::verify_merkle_proof(&joined.root, leaf, &path));
  }
}

/// Pinned encodings of the word identity: the identity blob, both outer
/// claims, their serialized claim lists and their aggregate-cache keys.
#[test]
fn word_identity_has_stable_test_vectors() {
  use crate::{
    Identity,
    protocol::{ChildKind, WordIdentity},
  };
  let words = WordIdentity::new(0, b"ixvm-vk", 3, b"aggr-vk", 5, vec![7; 40]);
  assert_eq!(
    hex(&words.allowed),
    "4c2905523b4840c087e0036177ce254f4c78b13de3e32c7614d5ce8a219c2ed5\
     17be23828154a60e29bc6f1a0538de9676ed5c3e39367cbd023da50fbebee718\
     0300000000000000\
     9c01971c20ece84370d9b0805f5d17ed1c62baf34db280a0ec98fb156d2ef6f9\
     88cfa5381b85b633595c1f7714c4eb8707bb9f4e3fc3578eb52d3480906050f1\
     0500000000000000"
  );
  let claim_digest: [u64; 16] = [
    2887434467, 2755698809, 766022211, 3625753977, 1449584145, 823879279,
    4208896617, 3570022119, 3275515561, 2538337396, 2909338020, 3777122769,
    3360491365, 1955287103, 2949500568, 2745589299,
  ];
  let allowed_digest: [u64; 16] = [
    2546496126, 1492352910, 3349729938, 71507806, 2778810147, 647494402,
    916200070, 2824012777, 2647983093, 1287755040, 816042417, 3379295341,
    2178765715, 51305174, 669518475, 1597991636,
  ];
  let ixvm: Vec<u64> = [0, 3].into_iter().chain(claim_digest).collect();
  let aggr: Vec<u64> =
    [0, 5].into_iter().chain(allowed_digest).chain(claim_digest).collect();
  for (kind, outer, claims, key) in [
    (
      ChildKind::Ixvm,
      &ixvm,
      "6d1003b4ba9c8a93039b81a4daada652539c86b1058f58d95acc27d1717dd964",
      "3ad42ad7f3a936cf3c23344e6caf82c245ec4880e25333d694f4966ef2cd8fff\
       9e088074e9897649e3397c41093173ce42e593449d306fb5c407fdccf1504d9e",
    ),
    (
      ChildKind::Aggr,
      &aggr,
      "22a305357f81691cd05a53697272e4300c7654811c3c012884eb8c74eb4c1938",
      "610985cd61f399bac87909068d233b08348a5595f190b878d7b8132a62678b7b\
       f3f034878bd38b17d9f7d23029f7719f7df97bd14eb747fd9e9ec9b3f96a319b",
    ),
  ] {
    assert_eq!(&words.outer_claim(kind, b"claim bytes"), outer);
    assert_eq!(
      blake3::hash(&words.claims_bytes(outer)).to_hex().as_str(),
      claims
    );
    assert_eq!(words.cache_key(outer).hex(), key);
  }
  // Matches Lean `Aggr.aggregateCacheKey` (`Tests/AggrSemantics.lean`).
  assert_eq!(
    words_cache_key(b"vk", &[1, 2, 3]),
    "78eb78a957afa0606d1135c185ae5cf2eec8306c4ad42bca9f82e36007d9cafa\
     d76507a3eb44c07eb69648b3dcb53fca817f39650609f34c71720ccf14ce0911"
  );
}

fn words_cache_key(aggr_key: &[u8], outer: &[u64]) -> String {
  use crate::{Identity, protocol::WordIdentity};
  WordIdentity::new(0, b"", 0, aggr_key, 0, vec![7; 40])
    .cache_key(&outer.to_vec())
    .hex()
}

fn hex(bytes: &[u8]) -> String {
  bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn store_axiom(env: &ixon::Env, typ: Arc<Expr>, refs: Vec<Address>) -> Address {
  let constant = Constant {
    info: ConstantInfo::Axio(Axiom { is_unsafe: false, lvls: 0, typ }),
    sharing: Vec::new(),
    refs,
    univs: Vec::new(),
    binders: Vec::new(),
  };
  let mut bytes = Vec::new();
  constant.put(&mut bytes);
  let address = Address::hash(&bytes);
  env.store_const(address.clone(), constant);
  address
}

fn shard(id: u32, block: Address) -> ShardInfo {
  ShardInfo {
    id,
    blocks: vec![block],
    heartbeats: 0,
    own_size: 0,
    foreign_blocks: Vec::new(),
    cross_ingress: 0,
    assumption_root: None,
    measured_peak_bytes: 0,
    measured_record_bytes: 0,
  }
}

#[test]
fn v7_range_wire_matches_the_circuit() {
  let digest = std::array::from_fn(|i| i as u8);
  let lo = 1u64 << 33;
  let hi = lo + 3;
  let bytes = crate::protocol::encode_v7_range_statement(
    &digest,
    lo,
    hi,
    [2, 4, 6, 8, 10],
  );
  assert_eq!(bytes.len(), 121);
  assert_eq!(bytes[0], 0x52);
  assert_eq!(&bytes[1..65], &digest);
  let decoded: Vec<_> = bytes[65..]
    .chunks_exact(8)
    .map(|word| u64::from_le_bytes(word.try_into().unwrap()))
    .collect();
  assert_eq!(decoded, [lo, hi, 2, 4, 6, 8, 10]);
}

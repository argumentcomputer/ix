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
  let claim_digest: [u64; 8] = [
    2887434467, 2755698809, 766022211, 3625753977, 1449584145, 823879279,
    4208896617, 3570022119,
  ];
  let allowed_digest: [u64; 8] = [
    2546496126, 1492352910, 3349729938, 71507806, 2778810147, 647494402,
    916200070, 2824012777,
  ];
  let ixvm: Vec<u64> = [0, 3].into_iter().chain(claim_digest).collect();
  let aggr: Vec<u64> =
    [0, 5].into_iter().chain(allowed_digest).chain(claim_digest).collect();
  for (kind, outer, claims, key) in [
    (
      ChildKind::Ixvm,
      &ixvm,
      "d04a6f2d2015ba5aca17da3a4e7719da62f710aa4f810a053f5b7abe8c6f6265",
      "7f0e6c33b39d786f283759955548663db41b7cc4dad164e11ecd0fc7f1938649\
       ebb62bce5c47c3b01e4f5b605b0a7867d1a9456af038db0ea9eca047d3862298",
    ),
    (
      ChildKind::Aggr,
      &aggr,
      "b4e08313ba1500933074df49f7a0d64c8cc355991ba1da268e8f1f849ab340ea",
      "9de304fe2f43bad4c25b5fef55e6346188e8c5048b797ce58aef05436fe53f93\
       774a5f1d4bd3bf0851cbd6da937250618b8ec7db57c30bcbff604d0002576896",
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
    "4479a4dec2f96c7d5acba4d1d50605ec9ffb6300dbf868c757455016345ee395\
     d612492f682cba8066489c76264a17fa820f50f32a29dd183c8039234a4d1fbb"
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

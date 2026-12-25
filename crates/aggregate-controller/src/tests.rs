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
    "61354e65068e0ba95abf72bf4b240ab30c1017addae4a68a21968671ae1fc39a\
     0300000000000000\
     7a5bd2e82c761a0f6dcd467e1e50246760055d4f83a9612124ae702cbe1ed0f0\
     0500000000000000"
  );
  let claim_digest: [u64; 8] = [
    2887434467, 2755698809, 766022211, 3625753977, 1449584145, 823879279,
    4208896617, 3570022119,
  ];
  let allowed_digest: [u64; 8] = [
    4107913596, 1351852653, 3787333179, 3282950517, 1328131340, 3381950530,
    1095652209, 1347201303,
  ];
  let ixvm: Vec<u64> = [0, 3].into_iter().chain(claim_digest).collect();
  let aggr: Vec<u64> =
    [0, 5].into_iter().chain(allowed_digest).chain(claim_digest).collect();
  for (kind, outer, claims, key) in [
    (
      ChildKind::Ixvm,
      &ixvm,
      "d04a6f2d2015ba5aca17da3a4e7719da62f710aa4f810a053f5b7abe8c6f6265",
      "cb2d6112b050bad1afe3d9fd922918175d2f33d469eb28d5a711036e85fa7356\
       dcb35c296a7d6b83e69c65b0506f4e1b1c0cbe4664663d9679dabc125ef0016c",
    ),
    (
      ChildKind::Aggr,
      &aggr,
      "170b8eee3ffcc08f7b7e9b96bd39cd473cbe083f658206a0ef49e8847c760f3e",
      "06ebe021e58f229654a22daa146c0563b7e7571d3d477a2c4c2328ba95d6d8bd\
       bf391cfc32a1c6048c0b788ce078bfd1b146657d4856550ec4cd7e276ad4e74a",
    ),
  ] {
    assert_eq!(&words.outer_claim(kind, b"claim bytes"), outer);
    assert_eq!(
      blake3::hash(&words.claims_bytes(outer)).to_hex().as_str(),
      claims
    );
    assert_eq!(words.cache_key(outer).hex(), key);
  }
  // The cache-key layout of the earlier aggregate cache, kept unchanged.
  assert_eq!(
    words_cache_key(b"vk", &[1, 2, 3]),
    "dea6b152635c04309bcbf7d4bb4b001c2296135e4236f892adeb26f8d948a432\
     a361e348f165a37c6863ef6ad3dadd93b815762216a026ffe168e30fd5c45ff4"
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

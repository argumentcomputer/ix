//! Canonical and free-form Merkle trees over `Address` leaves.
//!
//! Two construction modes share the same hash primitives:
//!
//! - **Canonical** (`merkle_root_canonical`): lex-sorted, deduped leaves;
//!   odd levels padded with the zero sentinel. Used for env merkle roots
//!   (deterministic env identity) and as the default builder for
//!   assumption-tree roots.
//! - **Free-form** (`merkle_join`): O(1) composition of two existing
//!   subtree roots into a new root. Used to aggregate the assumption
//!   sets of two claims without re-sorting all leaves.
//!
//! ## Domain separation
//!
//! Leaves are hashed as `blake3(0x00 || addr)` and internal nodes as
//! `blake3(0x01 || left || right)`. Follows RFC 6962 (Certificate
//! Transparency) convention. Strictly speaking the prefix bytes are
//! redundant for our scheme because leaf inputs (32 B) and node inputs
//! (64 B) have distinct lengths — so cross-length Blake3 collision is
//! the only attack vector and that's infeasible. But the prefix bytes
//! make the security argument structural rather than parametric, robust
//! under future refactors (variable-length leaves, raw-address mixing
//! into trees) and hash swaps (Poseidon2 sponge has fixed arity and
//! doesn't give the length argument for free).
//!
//! ## Odd-leaf padding
//!
//! The canonical builder pads odd levels with a fixed `[0u8; 32]`
//! sentinel rather than duplicating the trailing leaf. Duplication
//! introduces CVE-2012-2459-style malleability where two distinct leaf
//! lists can produce the same root.

use ix_common::address::{Address, AddressV05, AddressV1};
use ix_common::domain::DomainTag;

/// Domain-separation prefix for leaf hashes.
pub const LEAF_DOMAIN: u8 = 0x00;

/// Domain-separation prefix for internal-node hashes.
pub const NODE_DOMAIN: u8 = 0x01;

/// Zero sentinel used to pad odd levels of canonical trees.
pub const ZERO_SENTINEL: [u8; 64] = [0u8; 64];

// ---------------------------------------------------------------------------
// Primitives
// ---------------------------------------------------------------------------

/// Hash a leaf value into its canonical leaf-level digest.
#[inline]
pub fn leaf_hash(addr: &Address) -> Address {
  let mut buf = [0u8; 1 + Address::SIZE];
  buf[0] = LEAF_DOMAIN;
  buf[1..].copy_from_slice(addr.as_bytes());
  Address::hash(&buf)
}

/// Hash a pair of child digests into their parent internal-node digest.
#[inline]
pub fn node_hash(left: &Address, right: &Address) -> Address {
  let mut buf = [0u8; 1 + 2 * Address::SIZE];
  buf[0] = NODE_DOMAIN;
  buf[1..1 + Address::SIZE].copy_from_slice(left.as_bytes());
  buf[1 + Address::SIZE..].copy_from_slice(right.as_bytes());
  Address::hash(&buf)
}

/// The fixed zero-sentinel address used as canonical-tree padding.
#[inline]
pub fn zero_address() -> Address {
  Address::ZERO
}

/// Legacy `v0.5` canonical 32-byte BLAKE3 Merkle root (strictly for migration).
pub fn merkle_root_canonical_v05(leaves: &[AddressV05]) -> Option<AddressV05> {
  let mut sorted: Vec<AddressV05> = leaves.to_vec();
  sorted.sort_unstable();
  sorted.dedup();
  if sorted.is_empty() {
    return None;
  }
  let leaf_v05 = |a: &AddressV05| -> AddressV05 {
    let mut h = blake3::Hasher::new();
    h.update(&[LEAF_DOMAIN]);
    h.update(a.as_bytes());
    AddressV05::from_blake3_hash(h.finalize())
  };
  let node_v05 = |l: &AddressV05, r: &AddressV05| -> AddressV05 {
    let mut h = blake3::Hasher::new();
    h.update(&[NODE_DOMAIN]);
    h.update(l.as_bytes());
    h.update(r.as_bytes());
    AddressV05::from_blake3_hash(h.finalize())
  };
  if sorted.len() == 1 {
    return Some(leaf_v05(&sorted[0]));
  }
  let mut level: Vec<AddressV05> = sorted.iter().map(leaf_v05).collect();
  let zero = AddressV05::zero();
  while level.len() > 1 {
    let mut next = Vec::with_capacity(level.len().div_ceil(2));
    let mut i = 0;
    while i < level.len() {
      let l = &level[i];
      let r = level.get(i + 1).unwrap_or(&zero);
      next.push(node_v05(l, r));
      i += 2;
    }
    level = next;
  }
  level.into_iter().next()
}

// ---------------------------------------------------------------------------
// Canonical builder
// ---------------------------------------------------------------------------

/// Build the canonical merkle root over a leaf set. Leaves are lex-sorted
/// and deduplicated before hashing. Returns:
///
/// - `None` if `leaves` is empty (post-dedup).
/// - `Some(leaf_hash(x))` for a single leaf (no internal node).
/// - Otherwise an internal-node root with odd levels padded by
///   `zero_address()`.
pub fn merkle_root_canonical(leaves: &[Address]) -> Option<Address> {
  let mut sorted: Vec<Address> = leaves.to_vec();
  sorted.sort_unstable();
  sorted.dedup();
  if sorted.is_empty() {
    return None;
  }
  if sorted.len() == 1 {
    return Some(leaf_hash(&sorted[0]));
  }
  let mut level: Vec<Address> = sorted.iter().map(leaf_hash).collect();
  let zero = zero_address();
  while level.len() > 1 {
    let mut next = Vec::with_capacity(level.len().div_ceil(2));
    let mut i = 0;
    while i < level.len() {
      let l = &level[i];
      let r = level.get(i + 1).unwrap_or(&zero);
      next.push(node_hash(l, r));
      i += 2;
    }
    level = next;
  }
  Some(level.into_iter().next().unwrap())
}

/// Host-side variant of [`merkle_root_canonical`] for callers that
/// already hold lex-sorted, deduplicated leaves (e.g. the serializers'
/// const table — map keys are unique by construction and sorted right
/// before this call). Skips the clone + re-sort + dedup and hashes
/// leaves and levels in parallel; the pairing is positional, so the
/// root is bit-identical to [`merkle_root_canonical`] on the same set.
#[cfg(not(target_arch = "riscv64"))]
pub fn merkle_root_canonical_sorted(
  sorted_unique: &[Address],
) -> Option<Address> {
  use rayon::prelude::*;
  debug_assert!(
    sorted_unique.windows(2).all(|w| w[0] < w[1]),
    "merkle_root_canonical_sorted: leaves must be sorted and unique"
  );
  if sorted_unique.is_empty() {
    return None;
  }
  if sorted_unique.len() == 1 {
    return Some(leaf_hash(&sorted_unique[0]));
  }
  let mut level: Vec<Address> =
    sorted_unique.par_iter().map(leaf_hash).collect();
  let zero = zero_address();
  while level.len() > 1 {
    level = level
      .par_chunks(2)
      .map(|pair| node_hash(&pair[0], pair.get(1).unwrap_or(&zero)))
      .collect();
  }
  Some(level.into_iter().next().unwrap())
}

// ---------------------------------------------------------------------------
// Free-form composition
// ---------------------------------------------------------------------------

/// Combine two existing subtree roots into a new free-form root in O(1).
///
/// The result is a non-canonical tree even if both inputs were canonical;
/// the verifier accepts both forms and the leaf set is recovered by
/// walking the tree from witness data, not by assuming any specific
/// shape.
#[inline]
pub fn merkle_join(left: &Address, right: &Address) -> Address {
  node_hash(left, right)
}

// ---------------------------------------------------------------------------
// Membership proofs
// ---------------------------------------------------------------------------

/// A merkle-path step: `(sibling, is_left)`. `is_left = true` means the
/// sibling sits on the left side at this level, so verification combines
/// it as `node_hash(sibling, current)`; otherwise `node_hash(current,
/// sibling)`.
pub type MerklePath = Vec<(Address, bool)>;

/// Produce a sibling-path for `target` in the canonical tree over
/// `leaves`. Returns `None` if `target` is not in the (post-dedup) leaf
/// set. Returns an empty path for a single-leaf tree.
pub fn merkle_proof_canonical(
  leaves: &[Address],
  target: &Address,
) -> Option<MerklePath> {
  let mut sorted: Vec<Address> = leaves.to_vec();
  sorted.sort_unstable();
  sorted.dedup();
  let mut pos = sorted.binary_search(target).ok()?;
  if sorted.len() == 1 {
    return Some(Vec::new());
  }
  let mut level: Vec<Address> = sorted.iter().map(leaf_hash).collect();
  let zero = zero_address();
  let mut path: MerklePath = Vec::new();
  while level.len() > 1 {
    let sibling_idx = pos ^ 1;
    let sibling =
      level.get(sibling_idx).cloned().unwrap_or_else(|| zero.clone());
    let is_left = pos & 1 == 1;
    path.push((sibling, is_left));
    // Build next level.
    let mut next = Vec::with_capacity(level.len().div_ceil(2));
    let mut i = 0;
    while i < level.len() {
      let l = &level[i];
      let r = level.get(i + 1).unwrap_or(&zero);
      next.push(node_hash(l, r));
      i += 2;
    }
    level = next;
    pos /= 2;
  }
  Some(path)
}

/// Verify a merkle membership proof against any root (canonical or
/// free-form). The path is shape-agnostic — verification just hashes
/// upward using each sibling at its recorded side.
pub fn verify_merkle_proof(
  root: &Address,
  leaf: &Address,
  path: &[(Address, bool)],
) -> bool {
  let mut current = leaf_hash(leaf);
  for (sibling, is_left) in path {
    current = if *is_left {
      node_hash(sibling, &current)
    } else {
      node_hash(&current, sibling)
    };
  }
  current == *root
}

// ---------------------------------------------------------------------------
// Ix 1.0 Single-Compression 128-Byte BLAKE2b-512 Merkle Trees
// ---------------------------------------------------------------------------

/// `Ix 1.0` leaf hash: single-block `BLAKE2b-512(personal = "ix/mrk/leaf/v1\0\0", addr[64])`.
#[inline]
pub fn leaf_hash_v1(addr: &AddressV1) -> AddressV1 {
  AddressV1::from_bytes(DomainTag::IxMrkLeaf.hash_bytes(addr.as_bytes()))
}

/// `Ix 1.0` internal-node hash: exact single-compression 128-byte
/// `BLAKE2b-512(personal = "ix/mrk/node/v1\0\0", left[64] || right[64])`.
#[inline]
pub fn node_hash_v1(left: &AddressV1, right: &AddressV1) -> AddressV1 {
  AddressV1::from_bytes(DomainTag::IxMrkNode.compress_pair_with_salt(
    &[0u8; 16],
    left.as_bytes(),
    right.as_bytes(),
  ))
}

/// O(1) free-form join of two `Ix 1.0` Merkle subtree roots (1 compression).
#[inline]
pub fn merkle_join_v1(left: &AddressV1, right: &AddressV1) -> AddressV1 {
  node_hash_v1(left, right)
}

/// Build the canonical `Ix 1.0` Merkle root (sorted, deduped, odd levels
/// padded with `AddressV1::ZERO`).
pub fn merkle_root_canonical_v1(leaves: &[AddressV1]) -> Option<AddressV1> {
  let mut sorted: Vec<AddressV1> = leaves.to_vec();
  sorted.sort_unstable();
  sorted.dedup();
  merkle_root_canonical_sorted_v1(&sorted)
}

/// Host-side canonical `Ix 1.0` Merkle root for strictly ascending unique leaves.
pub fn merkle_root_canonical_sorted_v1(
  sorted_unique: &[AddressV1],
) -> Option<AddressV1> {
  debug_assert!(
    sorted_unique.windows(2).all(|w| w[0] < w[1]),
    "merkle_root_canonical_sorted_v1: leaves must be sorted and unique"
  );
  if sorted_unique.is_empty() {
    return None;
  }
  if sorted_unique.len() == 1 {
    return Some(leaf_hash_v1(&sorted_unique[0]));
  }
  let mut level: Vec<AddressV1> =
    sorted_unique.iter().map(leaf_hash_v1).collect();
  while level.len() > 1 {
    let mut next = Vec::with_capacity(level.len().div_ceil(2));
    let mut i = 0;
    while i < level.len() {
      let l = &level[i];
      let r = level.get(i + 1).unwrap_or(&AddressV1::ZERO);
      next.push(node_hash_v1(l, r));
      i += 2;
    }
    level = next;
  }
  level.into_iter().next()
}

/// A `v1.0` Merkle membership path step: `(sibling, is_left)`.
pub type MerklePathV1 = Vec<(AddressV1, bool)>;

/// Produce a canonical sibling-path for `target` in the `Ix 1.0` tree over `leaves`.
pub fn merkle_proof_canonical_v1(
  leaves: &[AddressV1],
  target: &AddressV1,
) -> Option<MerklePathV1> {
  let mut sorted: Vec<AddressV1> = leaves.to_vec();
  sorted.sort_unstable();
  sorted.dedup();
  let mut pos = sorted.binary_search(target).ok()?;
  if sorted.len() == 1 {
    return Some(Vec::new());
  }
  let mut level: Vec<AddressV1> = sorted.iter().map(leaf_hash_v1).collect();
  let mut path: MerklePathV1 = Vec::new();
  while level.len() > 1 {
    let sibling_idx = pos ^ 1;
    let sibling = level.get(sibling_idx).copied().unwrap_or(AddressV1::ZERO);
    let is_left = (pos & 1) == 1;
    path.push((sibling, is_left));
    let mut next = Vec::with_capacity(level.len().div_ceil(2));
    let mut i = 0;
    while i < level.len() {
      let l = &level[i];
      let r = level.get(i + 1).unwrap_or(&AddressV1::ZERO);
      next.push(node_hash_v1(l, r));
      i += 2;
    }
    level = next;
    pos /= 2;
  }
  Some(path)
}

/// Verify an `Ix 1.0` Merkle membership proof against any canonical or joined root.
pub fn verify_merkle_proof_v1(
  root: &AddressV1,
  leaf: &AddressV1,
  path: &[(AddressV1, bool)],
) -> bool {
  let mut current = leaf_hash_v1(leaf);
  for (sibling, is_left) in path {
    current = if *is_left {
      node_hash_v1(sibling, &current)
    } else {
      node_hash_v1(&current, sibling)
    };
  }
  current == *root
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
  use super::*;
  use quickcheck::{Arbitrary, Gen};
  use quickcheck_macros::quickcheck;

  fn addr(seed: &[u8]) -> Address {
    Address::hash(seed)
  }

  // ---------- Canonical builder ----------

  #[test]
  fn canonical_empty() {
    assert!(merkle_root_canonical(&[]).is_none());
  }

  #[test]
  fn canonical_single() {
    let a = addr(b"only");
    let root = merkle_root_canonical(std::slice::from_ref(&a)).unwrap();
    assert_eq!(root, leaf_hash(&a));
  }

  #[test]
  fn canonical_sort_invariant() {
    let a = addr(b"a");
    let b = addr(b"b");
    let r1 = merkle_root_canonical(&[a.clone(), b.clone()]).unwrap();
    let r2 = merkle_root_canonical(&[b, a]).unwrap();
    assert_eq!(r1, r2);
  }

  #[test]
  fn canonical_dedup() {
    let a = addr(b"a");
    let b = addr(b"b");
    let r1 = merkle_root_canonical(&[a.clone(), a.clone(), b.clone()]).unwrap();
    let r2 = merkle_root_canonical(&[a, b]).unwrap();
    assert_eq!(r1, r2);
  }

  #[test]
  fn canonical_distinguishes() {
    let a = addr(b"a");
    let b = addr(b"b");
    let r1 = merkle_root_canonical(std::slice::from_ref(&a)).unwrap();
    let r2 = merkle_root_canonical(&[a, b]).unwrap();
    assert_ne!(r1, r2);
  }

  #[test]
  fn canonical_no_malleability() {
    // [a, a] deduplicates to [a], producing leaf_hash(a). A two-leaf
    // tree built from [a, a] without dedup would produce node_hash(
    // leaf_hash(a), leaf_hash(a)), which must differ.
    let a = addr(b"a");
    let deduped = merkle_root_canonical(&[a.clone(), a.clone()]).unwrap();
    let two_leaf_no_dedup = node_hash(&leaf_hash(&a), &leaf_hash(&a));
    assert_ne!(deduped, two_leaf_no_dedup);
    assert_eq!(deduped, leaf_hash(&a));
  }

  // ---------- Domain separation ----------

  #[test]
  fn leaf_vs_node_disjoint() {
    let a = addr(b"a");
    let z = zero_address();
    // leaf_hash(a) = blake3(0x00 || a)
    // node_hash(a, ZERO) = blake3(0x01 || a || ZERO)
    // Different domain prefixes AND different input lengths.
    assert_ne!(leaf_hash(&a), node_hash(&a, &z));
  }

  // ---------- Free-form (merkle_join) ----------

  #[test]
  fn join_is_node_hash() {
    let a = addr(b"a");
    let b = addr(b"b");
    assert_eq!(merkle_join(&a, &b), node_hash(&a, &b));
  }

  #[test]
  fn join_non_commutative() {
    let a = addr(b"a");
    let b = addr(b"b");
    assert_ne!(merkle_join(&a, &b), merkle_join(&b, &a));
  }

  #[test]
  fn join_canonical_inequal() {
    // Building a free-form tree by joining two canonical subtrees over
    // {a, b} and {c} produces a different root than the canonical tree
    // over {a, b, c} — and that's fine. Same leaf set, different
    // protocol-level claims.
    let a = addr(b"a");
    let b = addr(b"b");
    let c = addr(b"c");
    let left = merkle_root_canonical(&[a.clone(), b.clone()]).unwrap();
    let right = merkle_root_canonical(std::slice::from_ref(&c)).unwrap();
    let joined = merkle_join(&left, &right);
    let canonical = merkle_root_canonical(&[a, b, c]).unwrap();
    assert_ne!(joined, canonical);
  }

  #[test]
  fn join_composes_membership() {
    // After joining two canonical subtrees, leaves on each side are
    // still provable by appending the join-step sibling to their
    // sub-proofs.
    let a = addr(b"a");
    let b = addr(b"b");
    let c = addr(b"c");
    let left_leaves = vec![a.clone(), b.clone()];
    let right_leaves = vec![c.clone()];
    let left_root = merkle_root_canonical(&left_leaves).unwrap();
    let right_root = merkle_root_canonical(&right_leaves).unwrap();
    let joined = merkle_join(&left_root, &right_root);

    // Prove `a` is in the joined tree: sub-proof through left subtree,
    // then sibling = right_root (on the right), so is_left = false.
    let mut path = merkle_proof_canonical(&left_leaves, &a).unwrap();
    path.push((right_root.clone(), false));
    assert!(verify_merkle_proof(&joined, &a, &path));

    // Prove `c` is in the joined tree: empty sub-proof (single-leaf
    // right subtree), then sibling = left_root on the left.
    let mut path = merkle_proof_canonical(&right_leaves, &c).unwrap();
    path.push((left_root, true));
    assert!(verify_merkle_proof(&joined, &c, &path));
  }

  // ---------- Membership ----------

  #[test]
  fn proof_single_leaf() {
    let a = addr(b"only");
    let root = merkle_root_canonical(std::slice::from_ref(&a)).unwrap();
    let path = merkle_proof_canonical(std::slice::from_ref(&a), &a).unwrap();
    assert!(path.is_empty());
    assert!(verify_merkle_proof(&root, &a, &path));
  }

  #[test]
  fn proof_two_leaves() {
    let a = addr(b"a");
    let b = addr(b"b");
    let leaves = vec![a.clone(), b.clone()];
    let root = merkle_root_canonical(&leaves).unwrap();
    let path_a = merkle_proof_canonical(&leaves, &a).unwrap();
    let path_b = merkle_proof_canonical(&leaves, &b).unwrap();
    assert!(verify_merkle_proof(&root, &a, &path_a));
    assert!(verify_merkle_proof(&root, &b, &path_b));
  }

  #[test]
  fn proof_three_leaves_odd_padding() {
    let a = addr(b"a");
    let b = addr(b"b");
    let c = addr(b"c");
    let leaves = vec![a.clone(), b.clone(), c.clone()];
    let root = merkle_root_canonical(&leaves).unwrap();
    for leaf in &leaves {
      let path = merkle_proof_canonical(&leaves, leaf).unwrap();
      assert!(verify_merkle_proof(&root, leaf, &path));
    }
  }

  #[test]
  fn proof_rejects_nonmember_direct() {
    let a = addr(b"a");
    let b = addr(b"b");
    let leaves = vec![a.clone(), b];
    let x = addr(b"x");
    assert!(merkle_proof_canonical(&leaves, &x).is_none());
  }

  // ---------- Quickcheck properties ----------

  // Small helper: distinct random addresses.
  fn gen_distinct_addrs(g: &mut Gen, n: usize) -> Vec<Address> {
    let mut seen: std::collections::HashSet<Address> =
      std::collections::HashSet::new();
    while seen.len() < n {
      seen.insert(Address::arbitrary(g));
    }
    seen.into_iter().collect()
  }

  #[quickcheck]
  fn prop_proof_roundtrip_canonical(seed: u8) -> bool {
    let mut g = Gen::new(16);
    // 1..=12 leaves
    let n = ((seed as usize) % 12) + 1;
    let leaves = gen_distinct_addrs(&mut g, n);
    let root = merkle_root_canonical(&leaves).unwrap();
    leaves.iter().all(|leaf| {
      let path = merkle_proof_canonical(&leaves, leaf).unwrap();
      verify_merkle_proof(&root, leaf, &path)
    })
  }

  #[quickcheck]
  fn prop_proof_rejects_nonmember(seed: u8) -> bool {
    let mut g = Gen::new(16);
    let n = ((seed as usize) % 10) + 1;
    let leaves = gen_distinct_addrs(&mut g, n);
    let root = merkle_root_canonical(&leaves).unwrap();
    // Fresh address: definitely not in `leaves`.
    let mut nonmember = Address::arbitrary(&mut g);
    while leaves.contains(&nonmember) {
      nonmember = Address::arbitrary(&mut g);
    }
    // Any path the prover *could* try for a nonmember fails. Quick
    // check: take a real member's path and try to verify it against
    // the nonmember leaf.
    let real_leaf = &leaves[0];
    let real_path = merkle_proof_canonical(&leaves, real_leaf).unwrap();
    !verify_merkle_proof(&root, &nonmember, &real_path)
  }

  #[quickcheck]
  fn prop_proof_roundtrip_joined(seed: u8) -> bool {
    let mut g = Gen::new(16);
    let n_left = ((seed as usize) % 5) + 1;
    let n_right = (((seed >> 4) as usize) % 5) + 1;
    let left_leaves = gen_distinct_addrs(&mut g, n_left);
    let right_leaves = gen_distinct_addrs(&mut g, n_right);
    let left_root = merkle_root_canonical(&left_leaves).unwrap();
    let right_root = merkle_root_canonical(&right_leaves).unwrap();
    let joined = merkle_join(&left_root, &right_root);

    let left_ok = left_leaves.iter().all(|leaf| {
      let mut path = merkle_proof_canonical(&left_leaves, leaf).unwrap();
      path.push((right_root.clone(), false));
      verify_merkle_proof(&joined, leaf, &path)
    });
    let right_ok = right_leaves.iter().all(|leaf| {
      let mut path = merkle_proof_canonical(&right_leaves, leaf).unwrap();
      path.push((left_root.clone(), true));
      verify_merkle_proof(&joined, leaf, &path)
    });
    left_ok && right_ok
  }

  // ---------- Ix 1.0 Single-Compression 128 B BLAKE2b-512 Merkle ----------

  #[test]
  fn merkle_v1_single_block_domain_sep_and_proofs() {
    let a = AddressV1::hash(b"leaf-a");
    let b = AddressV1::hash(b"leaf-b");
    let c = AddressV1::hash(b"leaf-c");

    // Empty & single leaf.
    assert!(merkle_root_canonical_v1(&[]).is_none());
    assert_eq!(merkle_root_canonical_v1(&[a]), Some(leaf_hash_v1(&a)));

    // Sort & dedup invariance (CVE-2012-2459 defense).
    assert_eq!(
      merkle_root_canonical_v1(&[b, a, a]),
      merkle_root_canonical_v1(&[a, b])
    );
    assert_ne!(
      merkle_root_canonical_v1(&[a, a]),
      Some(node_hash_v1(&leaf_hash_v1(&a), &leaf_hash_v1(&a)))
    );

    // Domain separation: parameter-block personal tags, NOT 129-byte prefix spills.
    let mut pair128 = Vec::with_capacity(128);
    pair128.extend_from_slice(a.as_bytes());
    pair128.extend_from_slice(b.as_bytes());
    let direct_node = ix_common::domain::blake2b_checked(
      64,
      b"",
      b"",
      b"ix/mrk/node/v1\0\0",
      &pair128,
    )
    .unwrap();
    assert_eq!(node_hash_v1(&a, &b).as_bytes(), direct_node.as_slice());

    let direct_leaf = ix_common::domain::blake2b_checked(
      64,
      b"",
      b"",
      b"ix/mrk/leaf/v1\0\0",
      a.as_bytes(),
    )
    .unwrap();
    assert_eq!(leaf_hash_v1(&a).as_bytes(), direct_leaf.as_slice());
    assert_ne!(leaf_hash_v1(&a), node_hash_v1(&a, &AddressV1::ZERO));
    assert_ne!(merkle_join_v1(&a, &b), merkle_join_v1(&b, &a));

    // Odd-leaf canonical membership & non-member rejection.
    let leaves = vec![a, b, c];
    let root = merkle_root_canonical_v1(&leaves).unwrap();
    for leaf in &leaves {
      let path = merkle_proof_canonical_v1(&leaves, leaf).unwrap();
      assert!(verify_merkle_proof_v1(&root, leaf, &path));
    }
    let outsider = AddressV1::hash(b"outsider");
    assert!(merkle_proof_canonical_v1(&leaves, &outsider).is_none());
    let p_a = merkle_proof_canonical_v1(&leaves, &a).unwrap();
    assert!(!verify_merkle_proof_v1(&root, &outsider, &p_a));

    // Join composes membership proofs.
    let lr = merkle_root_canonical_v1(&[a, b]).unwrap();
    let rr = merkle_root_canonical_v1(&[c]).unwrap();
    let joined = merkle_join_v1(&lr, &rr);
    let mut pa = merkle_proof_canonical_v1(&[a, b], &a).unwrap();
    pa.push((rr, false));
    assert!(verify_merkle_proof_v1(&joined, &a, &pa));
    let mut pc = merkle_proof_canonical_v1(&[c], &c).unwrap();
    pc.push((lr, true));
    assert!(verify_merkle_proof_v1(&joined, &c, &pc));
  }
}

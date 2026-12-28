//! `B2M16`-topology layer-boundary Merkle tree (`layerMerkleRoot`), mirroring
//! `Ix/Zkml/LayerMerkle.lean` bit-for-bit.
//!
//! Each layer boundary activation tensor `a_i` (`0 <= i <= L`) is hashed via
//! [`b2m16_root`] to `h_i : Digest64`. The ordered sequence `[h_0, ..., h_L]` is
//! committed into a single 64-byte `layerMerkleRoot` using the `B2M16` `left_split`
//! binary topology with dedicated `Ix.Zkml` domain tags (`ix/zkml/mlf/v1` and
//! `ix/zkml/mnd/v1`) binding exact `(leaf_idx, total_leaves, is_root)` and
//! `(left_count, right_count, is_root)`.

use core::fmt;

use crate::b2m16::{
  DIGEST_ZERO, Digest64, ZkmlDomainTag, b2m16_root, compress_pair_with_salt_personal,
  hash_with_salt_personal, left_split,
};

/// Exact ceiling base-2 logarithm (`log2_ceil(0) = log2_ceil(1) = 0`), mirroring
/// `Ix.Zkml.log2Ceil`.
#[inline]
pub const fn log2_ceil(mut n: usize) -> usize {
  let mut r = 0usize;
  while n > 1 {
    n = n.div_ceil(2);
    r += 1;
  }
  r
}

/// Hash a raw layer activation tensor into its 64-byte `B2M16` boundary digest.
#[inline]
pub fn layer_digest_of_tensor(activation_bytes: &[u8]) -> Digest64 {
  b2m16_root(activation_bytes)
}

/// 16-byte leaf salt: `leaf_idx_u64_le || total_leaves_u32_le || is_root_u32_le`.
#[inline]
pub fn layer_leaf_salt(leaf_idx: usize, total_leaves: usize, is_root: bool) -> [u8; 16] {
  let mut salt = [0u8; 16];
  salt[0..8].copy_from_slice(&(leaf_idx as u64).to_le_bytes());
  let total_u32 = u32::try_from(total_leaves).expect("total_leaves fits u32");
  salt[8..12].copy_from_slice(&total_u32.to_le_bytes());
  salt[12..16].copy_from_slice(&u32::from(is_root).to_le_bytes());
  salt
}

/// 16-byte node salt: `left_count_u64_le || right_count_u32_le || is_root_u32_le`.
#[inline]
pub fn layer_node_salt(left_count: usize, right_count: usize, is_root: bool) -> [u8; 16] {
  let mut salt = [0u8; 16];
  salt[0..8].copy_from_slice(&(left_count as u64).to_le_bytes());
  let right_u32 = u32::try_from(right_count).expect("right_count fits u32");
  salt[8..12].copy_from_slice(&right_u32.to_le_bytes());
  salt[12..16].copy_from_slice(&u32::from(is_root).to_le_bytes());
  salt
}

/// Domain-separated leaf hash for boundary `leaf_idx` of `total_leaves`.
#[inline]
pub fn hash_layer_leaf(
  digest: &Digest64,
  leaf_idx: usize,
  total_leaves: usize,
  is_root: bool,
) -> Digest64 {
  let salt = layer_leaf_salt(leaf_idx, total_leaves, is_root);
  hash_with_salt_personal(&salt, &ZkmlDomainTag::LayerMerkleLeaf.personal(), digest)
}

/// Domain-separated internal node compression binding subtree counts `(left_count, right_count)`.
#[inline]
pub fn hash_layer_node(
  left: &Digest64,
  right: &Digest64,
  left_count: usize,
  right_count: usize,
  is_root: bool,
) -> Digest64 {
  let salt = layer_node_salt(left_count, right_count, is_root);
  compress_pair_with_salt_personal(
    &salt,
    &ZkmlDomainTag::LayerMerkleNode.personal(),
    left,
    right,
  )
}

fn compute_subtree_root(
  boundaries: &[Digest64],
  start: usize,
  count: usize,
  total_leaves: usize,
  is_root: bool,
) -> Digest64 {
  if count <= 1 {
    let leaf = boundaries.get(start).unwrap_or(&DIGEST_ZERO);
    return hash_layer_leaf(leaf, start, total_leaves, is_root);
  }
  let split = usize::try_from(left_split(count as u64)).expect("split fits usize");
  let left_cv = compute_subtree_root(boundaries, start, split, total_leaves, false);
  let right_cv =
    compute_subtree_root(boundaries, start + split, count - split, total_leaves, false);
  hash_layer_node(&left_cv, &right_cv, split, count - split, is_root)
}

/// Compute the 64-byte `layerMerkleRoot` committing `[h_0, ..., h_L]`.
pub fn layer_merkle_root(boundaries: &[Digest64]) -> Digest64 {
  if boundaries.is_empty() {
    return DIGEST_ZERO;
  }
  compute_subtree_root(boundaries, 0, boundaries.len(), boundaries.len(), true)
}

/// Compact top-down Merkle inclusion proof for a single boundary digest `h_i`.
/// Path directions and subtree sizes are uniquely determined by `(total_leaves, leaf_idx)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayerOpening {
  pub leaf_idx: usize,
  pub total_leaves: usize,
  pub siblings: Vec<Digest64>,
}

/// Structured fail-closed error for layer Merkle openings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LayerMerkleError {
  EmptyTree,
  LeafIndexOutOfBounds { leaf_idx: usize, total_leaves: usize },
  TotalLeavesMismatch { expected: usize, actual: usize },
  MalformedPath,
  RootMismatch {
    expected: Box<Digest64>,
    actual: Box<Digest64>,
  },
}

impl fmt::Display for LayerMerkleError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::EmptyTree => write!(f, "LayerMerkle: empty tree"),
      Self::LeafIndexOutOfBounds { leaf_idx, total_leaves } => {
        write!(f, "LayerMerkle: leaf index {leaf_idx} >= {total_leaves}")
      }
      Self::TotalLeavesMismatch { expected, actual } => {
        write!(f, "LayerMerkle: total_leaves mismatch (expected {expected}, got {actual})")
      }
      Self::MalformedPath => write!(f, "LayerMerkle: malformed sibling path length"),
      Self::RootMismatch { .. } => write!(f, "LayerMerkle: computed root does not match expected root"),
    }
  }
}

impl std::error::Error for LayerMerkleError {}

fn open_subtree_path(
  boundaries: &[Digest64],
  start: usize,
  count: usize,
  leaf_idx: usize,
  total_leaves: usize,
  out: &mut Vec<Digest64>,
) {
  if count <= 1 {
    return;
  }
  let split = usize::try_from(left_split(count as u64)).expect("split fits usize");
  if leaf_idx < start + split {
    let right_cv =
      compute_subtree_root(boundaries, start + split, count - split, total_leaves, false);
    out.push(right_cv);
    open_subtree_path(boundaries, start, split, leaf_idx, total_leaves, out);
  } else {
    let left_cv = compute_subtree_root(boundaries, start, split, total_leaves, false);
    out.push(left_cv);
    open_subtree_path(boundaries, start + split, count - split, leaf_idx, total_leaves, out);
  }
}

/// Generate the canonical Merkle inclusion proof for `leaf_idx < boundaries.len()`.
pub fn open_layer(boundaries: &[Digest64], leaf_idx: usize) -> Option<LayerOpening> {
  if leaf_idx >= boundaries.len() {
    return None;
  }
  let mut siblings = Vec::with_capacity(log2_ceil(boundaries.len()));
  open_subtree_path(boundaries, 0, boundaries.len(), leaf_idx, boundaries.len(), &mut siblings);
  Some(LayerOpening {
    leaf_idx,
    total_leaves: boundaries.len(),
    siblings,
  })
}

fn verify_subtree_path(
  start: usize,
  count: usize,
  leaf_idx: usize,
  total_leaves: usize,
  is_root: bool,
  leaf_digest: &Digest64,
  siblings: &[Digest64],
) -> Option<Digest64> {
  if count <= 1 {
    if siblings.is_empty() && leaf_idx == start {
      return Some(hash_layer_leaf(leaf_digest, leaf_idx, total_leaves, is_root));
    }
    return None;
  }
  let (sib, rest) = siblings.split_first()?;
  let split = usize::try_from(left_split(count as u64)).expect("split fits usize");
  if leaf_idx < start + split {
    let left_cv =
      verify_subtree_path(start, split, leaf_idx, total_leaves, false, leaf_digest, rest)?;
    Some(hash_layer_node(&left_cv, sib, split, count - split, is_root))
  } else {
    let right_cv = verify_subtree_path(
      start + split,
      count - split,
      leaf_idx,
      total_leaves,
      false,
      leaf_digest,
      rest,
    )?;
    Some(hash_layer_node(sib, &right_cv, split, count - split, is_root))
  }
}

/// Verify a [`LayerOpening`] fail-closed against `expected_root` and `expected_total_leaves`.
pub fn verify_layer_opening(
  expected_root: &Digest64,
  expected_total_leaves: usize,
  leaf_digest: &Digest64,
  opening: &LayerOpening,
) -> Result<(), LayerMerkleError> {
  if expected_total_leaves == 0 {
    return Err(LayerMerkleError::EmptyTree);
  }
  if opening.total_leaves != expected_total_leaves {
    return Err(LayerMerkleError::TotalLeavesMismatch {
      expected: expected_total_leaves,
      actual: opening.total_leaves,
    });
  }
  if opening.leaf_idx >= expected_total_leaves {
    return Err(LayerMerkleError::LeafIndexOutOfBounds {
      leaf_idx: opening.leaf_idx,
      total_leaves: expected_total_leaves,
    });
  }
  let computed = verify_subtree_path(
    0,
    expected_total_leaves,
    opening.leaf_idx,
    expected_total_leaves,
    true,
    leaf_digest,
    &opening.siblings,
  )
  .ok_or(LayerMerkleError::MalformedPath)?;
  if computed == *expected_root {
    Ok(())
  } else {
    Err(LayerMerkleError::RootMismatch {
      expected: Box::new(*expected_root),
      actual: Box::new(computed),
    })
  }
}

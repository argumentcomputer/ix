//! Anchored `IxNS` epoch checkpoints under `refs/ix/ns/epochs` (`EA 07` binary
//! wire bytes, **ZERO JSON**) plus bit-exact **`513 B` `B2M16` `Ix.Margin`**
//! inclusion-proof construction & verification mirroring `Ix/Margin.lean` and
//! `Ix/Merkle.lean`.

use ix_common::address::Address;
use ix_common::version::IxVersion;

use crate::error::{IxGitError, Result};
use crate::object_store::{ObjectClass, ObjectKind, PutObjectOutcome};
use crate::oid::GitOid;
use crate::repo::{IxGitRepo, TreeMap};
use crate::wire::{TAG_EPOCH_BUNDLE, WireReader, WireWriter};

/// Canonical Git ref holding anchored `IxNS` epoch checkpoints.
pub const NS_EPOCHS_REF: &str = "refs/ix/ns/epochs";
/// Blob filename inside each epoch checkpoint commit.
const EPOCH_BLOB: &str = "epoch.ixon";

/// Maximum path-only `Ix.Margin` depth (`2^8 = 256` leaves, exact `1 + 8*64 = 513 B`).
pub const MARGIN_MAX_DEPTH: usize = 8;
/// Maximum embedded-leaf `Ix.Margin` depth (`2^7 = 128` leaves, exact `65 + 7*64 = 513 B`).
pub const MARGIN_MAX_EMBEDDED_DEPTH: usize = 7;
/// Maximum byte length of a `513 B` `B2M16` `Ix.Margin` proof.
pub const MARGIN_MAX_WIRE_BYTES: usize = 513;

/// `Ix.Merkle.leafHash` (`B2M16([0x00] || addr[64])`), matching `Ix/Merkle.lean` bit-for-bit.
#[must_use]
pub fn merkle_leaf_hash(addr: &Address) -> Address {
  let mut buf = [0u8; 65];
  buf[0] = 0x00;
  buf[1..65].copy_from_slice(addr.as_bytes());
  Address::hash(&buf)
}

/// `Ix.Merkle.nodeHash` (`B2M16([0x01] || left[64] || right[64])`), matching `Ix/Merkle.lean` bit-for-bit.
#[must_use]
pub fn merkle_node_hash(left: &Address, right: &Address) -> Address {
  let mut buf = [0u8; 129];
  buf[0] = 0x01;
  buf[1..65].copy_from_slice(left.as_bytes());
  buf[65..129].copy_from_slice(right.as_bytes());
  Address::hash(&buf)
}

/// Computes `Ix.Merkle.merkleRootCanonical` over `leaves` (byte-lexical sort,
/// dedup, `Address::ZERO` odd-level padding).
#[must_use]
pub fn merkle_root_canonical(leaves: &[Address]) -> Option<Address> {
  let mut sorted: Vec<Address> = leaves.to_vec();
  sorted.sort();
  sorted.dedup();
  if sorted.is_empty() {
    return None;
  }
  if sorted.len() == 1 {
    return Some(merkle_leaf_hash(&sorted[0]));
  }
  let mut level: Vec<Address> = sorted.iter().map(merkle_leaf_hash).collect();
  while level.len() > 1 {
    let next_len = level.len().div_ceil(2);
    let mut next = Vec::with_capacity(next_len);
    for k in 0..next_len {
      let l = level[2 * k];
      let r = if 2 * k + 1 < level.len() {
        level[2 * k + 1]
      } else {
        Address::ZERO
      };
      next.push(merkle_node_hash(&l, &r));
    }
    level = next;
  }
  Some(level[0])
}

/// Builds a canonical path-only `513 B` `B2M16` `Ix.Margin` inclusion proof
/// (`[index : u8] [sibling_0 : 64 B] ... [sibling_{d-1} : 64 B]`, `<= 256` leaves).
pub fn build_margin_proof(
  leaves: &[Address],
  target: &Address,
) -> Result<(Address, Vec<u8>)> {
  let mut sorted: Vec<Address> = leaves.to_vec();
  sorted.sort();
  sorted.dedup();
  if sorted.is_empty() || sorted.len() > (1usize << MARGIN_MAX_DEPTH) {
    return Err(IxGitError::WireFormat {
      reason: format!(
        "margin table size {} out of range 1..=256",
        sorted.len()
      ),
    });
  }
  let Some(idx) = sorted.iter().position(|a| a == target) else {
    return Err(IxGitError::ObjectNotFound(*target));
  };
  let mut level: Vec<Address> = sorted.iter().map(merkle_leaf_hash).collect();
  let mut pos = idx;
  let mut siblings: Vec<Address> = Vec::new();
  while level.len() > 1 {
    let sib_idx = pos ^ 1;
    let sib = if sib_idx < level.len() { level[sib_idx] } else { Address::ZERO };
    siblings.push(sib);
    let next_len = level.len().div_ceil(2);
    let mut next = Vec::with_capacity(next_len);
    for k in 0..next_len {
      let l = level[2 * k];
      let r = if 2 * k + 1 < level.len() {
        level[2 * k + 1]
      } else {
        Address::ZERO
      };
      next.push(merkle_node_hash(&l, &r));
    }
    level = next;
    pos /= 2;
  }
  let root = level[0];
  let mut out = Vec::with_capacity(1 + 64 * siblings.len());
  out.push(u8::try_from(idx).expect("idx < 256"));
  for s in &siblings {
    out.extend_from_slice(s.as_bytes());
  }
  debug_assert!(out.len() <= MARGIN_MAX_WIRE_BYTES);
  Ok((root, out))
}

/// Verifies a canonical compact `<= 513 B` path-only `Ix.Margin` proof against `(root, leaf)`.
/// Rejects empty, misaligned, depth > 8, non-canonical high index bits, or mismatched roots.
#[must_use]
pub fn verify_margin_proof(
  root: &Address,
  leaf: &Address,
  proof_bytes: &[u8],
) -> bool {
  if proof_bytes.is_empty() || proof_bytes.len() > MARGIN_MAX_WIRE_BYTES {
    return false;
  }
  let body_len = proof_bytes.len() - 1;
  if !body_len.is_multiple_of(64) {
    return false;
  }
  let depth = body_len / 64;
  if depth > MARGIN_MAX_DEPTH {
    return false;
  }
  let index = usize::from(proof_bytes[0]);
  if index >= (1usize << depth) {
    return false;
  }
  let mut cur = merkle_leaf_hash(leaf);
  for level in 0..depth {
    let lo = 1 + 64 * level;
    let Ok(sib) = Address::from_slice(&proof_bytes[lo..lo + 64]) else {
      return false;
    };
    let is_left = ((index >> level) & 1) == 1;
    cur = if is_left {
      merkle_node_hash(&sib, &cur)
    } else {
      merkle_node_hash(&cur, &sib)
    };
  }
  &cur == root
}

/// Anchored `IxNS` epoch checkpoint persisted at `refs/ix/ns/epochs` (`EA 07`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EpochCheckpoint {
  pub epoch_seq: u64,
  pub ixns_root: Address,
  pub env_root: Address,
  pub margin_root: Option<Address>,
  /// Optional anchored milestone `CertiWHIR` (`F9 04`/`F9 05`) proof stored in `refs/ix/store/v1.0/objects`.
  pub milestone_proof_addr: Option<Address>,
  /// Optional embedded `<= 513 B` `Ix.Margin` inclusion proof for a featured root leaf.
  pub margin_proof_513: Option<Vec<u8>>,
}

impl EpochCheckpoint {
  /// Encodes canonical binary `EA 07` (`epochBundle`) wire bytes (ZERO JSON).
  pub fn encode_canonical(&self) -> Result<Vec<u8>> {
    if let Some(mp) = &self.margin_proof_513
      && mp.len() > MARGIN_MAX_WIRE_BYTES
    {
      return Err(IxGitError::WireFormat {
        reason: format!(
          "margin_proof_513 length {} exceeds {} B budget",
          mp.len(),
          MARGIN_MAX_WIRE_BYTES
        ),
      });
    }
    let mut w = WireWriter::with_capacity(256);
    w.write_tag_header(TAG_EPOCH_BUNDLE, IxVersion::CURRENT);
    w.write_u64_le(self.epoch_seq);
    w.write_addr(&self.ixns_root);
    w.write_addr(&self.env_root);
    w.write_opt(self.margin_root.as_ref(), |w, a| {
      w.write_addr(a);
      Ok(())
    })?;
    w.write_opt(self.milestone_proof_addr.as_ref(), |w, a| {
      w.write_addr(a);
      Ok(())
    })?;
    w.write_opt(self.margin_proof_513.as_ref(), |w, b| w.write_bytes(b))?;
    Ok(w.into_bytes())
  }

  /// Decodes canonical binary `EA 07` wire bytes into an [`EpochCheckpoint`].
  pub fn decode_canonical(bytes: &[u8]) -> Result<Self> {
    let mut r = WireReader::new(bytes);
    r.read_tag_header(TAG_EPOCH_BUNDLE)?;
    let epoch_seq = r.read_u64_le()?;
    let ixns_root = r.read_addr()?;
    let env_root = r.read_addr()?;
    let margin_root = r.read_opt(WireReader::read_addr)?;
    let milestone_proof_addr = r.read_opt(WireReader::read_addr)?;
    let margin_proof_513 = r.read_opt(WireReader::read_bytes)?;
    r.finish()?;
    if let Some(mp) = &margin_proof_513
      && mp.len() > MARGIN_MAX_WIRE_BYTES
    {
      return Err(IxGitError::WireFormat {
        reason: format!(
          "margin_proof_513 length {} exceeds {} B budget",
          mp.len(),
          MARGIN_MAX_WIRE_BYTES
        ),
      });
    }
    Ok(Self {
      epoch_seq,
      ixns_root,
      env_root,
      margin_root,
      milestone_proof_addr,
      margin_proof_513,
    })
  }
}

impl IxGitRepo {
  /// Stores a `<= 513 B` `Ix.Margin` proof as an inline [`ObjectClass::SmallReceipt`]
  /// in `refs/ix/store/v1.0/objects`.
  pub fn store_margin_proof(
    &self,
    margin_proof_bytes: &[u8],
  ) -> Result<PutObjectOutcome> {
    if margin_proof_bytes.len() > MARGIN_MAX_WIRE_BYTES {
      return Err(IxGitError::WireFormat {
        reason: format!(
          "margin proof {} B exceeds {} B budget",
          margin_proof_bytes.len(),
          MARGIN_MAX_WIRE_BYTES
        ),
      });
    }
    self.object_put(
      margin_proof_bytes,
      ObjectKind::Proof,
      ObjectClass::SmallReceipt,
      Vec::new(),
    )
  }

  /// Appends a strictly monotonic `EA 07` [`EpochCheckpoint`] to `refs/ix/ns/epochs` via CAS.
  pub fn append_epoch_checkpoint(
    &self,
    expected_tip: Option<GitOid>,
    checkpoint: &EpochCheckpoint,
  ) -> Result<GitOid> {
    let _guard = self.lock_maintenance_shared()?;
    if let Some(prev_oid) = expected_tip {
      let prev = self.read_epoch_at(prev_oid)?;
      if checkpoint.epoch_seq != prev.epoch_seq.saturating_add(1) {
        return Err(IxGitError::InvalidIdentifier {
          kind: "epoch_seq",
          value: checkpoint.epoch_seq.to_string(),
          reason: format!("expected sequential epoch_seq {}", prev.epoch_seq + 1),
        });
      }
    }
    if let Some(proof_addr) = checkpoint.milestone_proof_addr
      && !self.object_has(&proof_addr)?
    {
      return Err(IxGitError::ObjectNotFound(proof_addr));
    }
    let encoded = checkpoint.encode_canonical()?;
    let blob_oid = self.write_blob(&encoded)?;
    let mut tree = TreeMap::new();
    tree.insert(
      EPOCH_BLOB.as_bytes().to_vec(),
      (gix::objs::tree::EntryKind::Blob.into(), blob_oid),
    );
    let tree_oid = self.write_tree(&tree)?;
    let parents: Vec<GitOid> = expected_tip.into_iter().collect();
    let commit_oid = self.write_commit(
      tree_oid,
      &parents,
      &format!("ns/epochs: epoch {}", checkpoint.epoch_seq),
    )?;
    self.cas_ref(NS_EPOCHS_REF, expected_tip, commit_oid)?;
    Ok(commit_oid)
  }

  /// Reads an [`EpochCheckpoint`] at a specific commit OID.
  pub fn read_epoch_at(&self, oid: GitOid) -> Result<EpochCheckpoint> {
    let commit = self.read_commit(oid)?;
    let bytes = self
      .read_tree_path_blob(commit.tree, &[EPOCH_BLOB.as_bytes()])?
      .ok_or_else(|| IxGitError::CorruptRepository {
        reason: format!("epoch commit {oid} missing `{EPOCH_BLOB}`"),
      })?;
    EpochCheckpoint::decode_canonical(&bytes)
  }

  /// Reads the current tip [`EpochCheckpoint`] at `refs/ix/ns/epochs`.
  pub fn read_latest_epoch(&self) -> Result<Option<(GitOid, EpochCheckpoint)>> {
    let _guard = self.lock_maintenance_shared()?;
    let Some(tip) = self.read_ref(NS_EPOCHS_REF)? else {
      return Ok(None);
    };
    Ok(Some((tip, self.read_epoch_at(tip)?)))
  }
}

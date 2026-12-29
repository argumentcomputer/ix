//! PR & merge-candidate review records under `refs/ix/reviews/<128-hex>/ops`
//! encoded strictly in canonical binary `E9 1A` (`reviewRecord`) wire bytes
//! (**ZERO JSON**), anchoring durable milestone `CertiWHIR` (`F9 04`/`F9 05`)
//! proofs and PQ review signatures (`F9 20`/`F9 21`/`F9 22`).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use ix_common::address::Address;
use ix_common::version::IxVersion;

use crate::error::{IxGitError, Result};
use crate::object_store::{
  ObjectClass, ObjectKind, PutObjectOutcome, StoredObject,
};
use crate::oid::GitOid;
use crate::repo::{IxGitRepo, TreeMap};
use crate::wire::{
  TAG_REVIEW_RECORD, WireReader, WireWriter, is_pq_signature_tag,
};

/// Prefix for all headless review refs.
pub const REVIEWS_REF_PREFIX: &str = "refs/ix/reviews/";
/// Suffix for per-review op-log refs.
pub const REVIEWS_OPS_SUFFIX: &str = "/ops";
/// Blob filename inside each review op commit.
const REVIEW_OP_BLOB: &str = "review.ixon";

/// Full ref path `refs/ix/reviews/<128-hex>/ops`.
#[must_use]
pub fn review_ops_ref(review_id: &Address) -> String {
  format!("{REVIEWS_REF_PREFIX}{}{REVIEWS_OPS_SUFFIX}", review_id.hex())
}

/// Review disposition verdict.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReviewVerdict {
  Proposed = 0,
  Comment = 1,
  RequestChanges = 2,
  Approved = 3,
  Merged = 4,
  Closed = 5,
}

impl ReviewVerdict {
  pub const fn try_from_u8(v: u8) -> std::result::Result<Self, u8> {
    match v {
      0 => Ok(Self::Proposed),
      1 => Ok(Self::Comment),
      2 => Ok(Self::RequestChanges),
      3 => Ok(Self::Approved),
      4 => Ok(Self::Merged),
      5 => Ok(Self::Closed),
      other => Err(other),
    }
  }
}

/// One causal review record in `refs/ix/reviews/<128-hex>/ops` (`E9 1A`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReviewRecord {
  pub lamport_ts: u64,
  pub reviewer: String,
  pub target_lane: String,
  pub base_rev: GitOid,
  pub candidate_rev: GitOid,
  pub verdict: ReviewVerdict,
  pub summary: String,
  /// Optional `64 B` `B2M16` address of an anchored milestone `CertiWHIR` proof
  /// (`F9 04`/`F9 05`) stored in `refs/ix/store/v1.0/objects`.
  pub milestone_proof_addr: Option<Address>,
  /// Optional PQ review signature bytes (`F9 20` / `F9 21` / `F9 22` header).
  pub pq_signature: Option<Vec<u8>>,
}

impl ReviewRecord {
  /// Encodes this record into canonical binary `E9 1A` (`reviewRecord`) bytes (ZERO JSON).
  pub fn encode_canonical(&self) -> Result<Vec<u8>> {
    if let Some(sig) = &self.pq_signature
      && !is_pq_signature_tag(sig)
    {
      return Err(IxGitError::WireFormat {
        reason: "review pq_signature must start with F9 20/21/22 production header"
          .to_owned(),
      });
    }
    let mut w = WireWriter::with_capacity(256);
    w.write_tag_header(TAG_REVIEW_RECORD, IxVersion::CURRENT);
    w.write_u64_le(self.lamport_ts);
    w.write_str(&self.reviewer)?;
    w.write_str(&self.target_lane)?;
    w.write_git_oid(self.base_rev);
    w.write_git_oid(self.candidate_rev);
    w.write_u8(self.verdict as u8);
    w.write_str(&self.summary)?;
    w.write_opt(self.milestone_proof_addr.as_ref(), |w, a| {
      w.write_addr(a);
      Ok(())
    })?;
    w.write_opt(self.pq_signature.as_ref(), |w, s| w.write_bytes(s))?;
    Ok(w.into_bytes())
  }

  /// Decodes canonical binary `E9 1A` bytes into a [`ReviewRecord`].
  pub fn decode_canonical(bytes: &[u8]) -> Result<Self> {
    let mut r = WireReader::new(bytes);
    r.read_tag_header(TAG_REVIEW_RECORD)?;
    let lamport_ts = r.read_u64_le()?;
    let reviewer = r.read_str()?;
    let target_lane = r.read_str()?;
    let base_rev = r.read_git_oid()?;
    let candidate_rev = r.read_git_oid()?;
    let raw_v = r.read_u8()?;
    let verdict =
      ReviewVerdict::try_from_u8(raw_v).map_err(|b| IxGitError::WireFormat {
        reason: format!("unknown ReviewVerdict {b}"),
      })?;
    let summary = r.read_str()?;
    let milestone_proof_addr = r.read_opt(WireReader::read_addr)?;
    let pq_signature = r.read_opt(WireReader::read_bytes)?;
    r.finish()?;
    if let Some(sig) = &pq_signature
      && !is_pq_signature_tag(sig)
    {
      return Err(IxGitError::WireFormat {
        reason: "review pq_signature has invalid PQ signature tag".to_owned(),
      });
    }
    Ok(Self {
      lamport_ts,
      reviewer,
      target_lane,
      base_rev,
      candidate_rev,
      verdict,
      summary,
      milestone_proof_addr,
      pq_signature,
    })
  }

  /// Computes the `64 B` `B2M16` content address of this review record.
  pub fn record_hash(&self) -> Result<Address> {
    Ok(Address::hash(&self.encode_canonical()?))
  }
}

/// Deterministically folded state of a review under `refs/ix/reviews/<id>/ops`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoldedReview {
  pub review_id: Address,
  pub target_lane: String,
  pub base_rev: GitOid,
  pub candidate_rev: GitOid,
  pub verdict: ReviewVerdict,
  pub anchored_proofs: BTreeSet<Address>,
  pub approvals: BTreeSet<String>,
  pub records: Vec<ReviewRecord>,
}

/// Deterministically folds a map of `(record_hash, ReviewRecord)` entries.
pub fn fold_review_records(
  review_id: &Address,
  records: &BTreeMap<Address, ReviewRecord>,
) -> Result<FoldedReview> {
  if records.is_empty() {
    return Err(IxGitError::CorruptRepository {
      reason: format!("review {} has zero records", review_id.hex()),
    });
  }
  let mut ordered: Vec<(&Address, &ReviewRecord)> = records.iter().collect();
  ordered.sort_by(|(ha, ra), (hb, rb)| {
    (ra.lamport_ts, ha.as_bytes()).cmp(&(rb.lamport_ts, hb.as_bytes()))
  });

  let first = ordered[0].1;
  let mut target_lane = first.target_lane.clone();
  let mut base_rev = first.base_rev;
  let mut candidate_rev = first.candidate_rev;
  let mut verdict = first.verdict;
  let mut anchored_proofs = BTreeSet::new();
  let mut approvals = BTreeSet::new();
  let mut out_records = Vec::with_capacity(ordered.len());

  for (_, rec) in ordered {
    target_lane = rec.target_lane.clone();
    base_rev = rec.base_rev;
    candidate_rev = rec.candidate_rev;
    verdict = rec.verdict;
    if let Some(p) = rec.milestone_proof_addr {
      anchored_proofs.insert(p);
    }
    if rec.verdict == ReviewVerdict::Approved {
      approvals.insert(rec.reviewer.clone());
    }
    out_records.push(rec.clone());
  }

  Ok(FoldedReview {
    review_id: *review_id,
    target_lane,
    base_rev,
    candidate_rev,
    verdict,
    anchored_proofs,
    approvals,
    records: out_records,
  })
}

impl IxGitRepo {
  /// Stores a durable milestone `CertiWHIR` (`F9 04`/`F9 05`) proof under
  /// `refs/ix/store/v1.0/objects` using [`ObjectClass::AnchoredMilestoneProof`].
  ///
  /// Under default `InlineProofsPolicy::Anchored`, proofs `<= 600 KiB` are
  /// stored inline in Git; proofs `> 600 KiB` emit a `152 B` `IXPT v1.0` pointer.
  pub fn store_anchored_milestone_proof(
    &self,
    proof_bytes: &[u8],
    fetch_hints: Vec<String>,
  ) -> Result<PutObjectOutcome> {
    self.object_put(
      proof_bytes,
      ObjectKind::Proof,
      ObjectClass::AnchoredMilestoneProof,
      fetch_hints,
    )
  }

  /// Creates a new review proposal under `refs/ix/reviews/<128-hex>/ops`.
  pub fn create_review(&self, rec: &ReviewRecord) -> Result<(Address, GitOid)> {
    let _guard = self.lock_maintenance_shared()?;
    if let Some(proof_addr) = rec.milestone_proof_addr {
      // Ensure referenced milestone proof exists in `refs/ix/store/v1.0/objects`.
      if !matches!(
        self.object_get_entry(&proof_addr)?,
        Some(StoredObject::Inline(_) | StoredObject::Pointer(_))
      ) {
        return Err(IxGitError::ObjectNotFound(proof_addr));
      }
    }
    let encoded = rec.encode_canonical()?;
    let review_id = Address::hash(&encoded);
    let ref_name = review_ops_ref(&review_id);
    let blob_oid = self.write_blob(&encoded)?;
    let mut tree = TreeMap::new();
    tree.insert(
      REVIEW_OP_BLOB.as_bytes().to_vec(),
      (gix::objs::tree::EntryKind::Blob.into(), blob_oid),
    );
    let tree_oid = self.write_tree(&tree)?;
    let commit_oid = self.write_commit(
      tree_oid,
      &[],
      &format!("review({}): propose", review_id.hex()),
    )?;
    self.cas_ref(&ref_name, None, commit_oid)?;
    Ok((review_id, commit_oid))
  }

  /// Appends a [`ReviewRecord`] to an existing `refs/ix/reviews/<id>/ops`.
  pub fn append_review_record(
    &self,
    review_id: &Address,
    rec: &ReviewRecord,
  ) -> Result<(GitOid, Address)> {
    let _guard = self.lock_maintenance_shared()?;
    let ref_name = review_ops_ref(review_id);
    let Some(tip) = self.read_ref(&ref_name)? else {
      return Err(IxGitError::ObjectNotFound(*review_id));
    };
    if let Some(proof_addr) = rec.milestone_proof_addr
      && !self.object_has(&proof_addr)?
    {
      return Err(IxGitError::ObjectNotFound(proof_addr));
    }
    let encoded = rec.encode_canonical()?;
    let rec_hash = Address::hash(&encoded);
    let blob_oid = self.write_blob(&encoded)?;
    let mut tree = TreeMap::new();
    tree.insert(
      REVIEW_OP_BLOB.as_bytes().to_vec(),
      (gix::objs::tree::EntryKind::Blob.into(), blob_oid),
    );
    let tree_oid = self.write_tree(&tree)?;
    let commit_oid = self.write_commit(
      tree_oid,
      &[tip],
      &format!("review({}): {:?}", review_id.hex(), rec.verdict),
    )?;
    self.cas_ref(&ref_name, Some(tip), commit_oid)?;
    Ok((commit_oid, rec_hash))
  }

  /// Collects and folds all review records under `refs/ix/reviews/<id>/ops`.
  pub fn fold_review(
    &self,
    review_id: &Address,
  ) -> Result<Option<FoldedReview>> {
    let _guard = self.lock_maintenance_shared()?;
    let ref_name = review_ops_ref(review_id);
    let Some(tip) = self.read_ref(&ref_name)? else {
      return Ok(None);
    };
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    let mut map = BTreeMap::new();
    queue.push_back(tip);
    while let Some(oid) = queue.pop_front() {
      if !visited.insert(oid) {
        continue;
      }
      let commit = self.read_commit(oid)?;
      if let Some(bytes) =
        self.read_tree_path_blob(commit.tree, &[REVIEW_OP_BLOB.as_bytes()])?
      {
        let hash = Address::hash(&bytes);
        let rec = ReviewRecord::decode_canonical(&bytes)?;
        map.insert(hash, rec);
      }
      for parent in commit.parents {
        if !visited.contains(&parent) {
          queue.push_back(parent);
        }
      }
    }
    fold_review_records(review_id, &map).map(Some)
  }
}

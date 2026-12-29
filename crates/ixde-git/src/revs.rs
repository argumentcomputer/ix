//! Headless lane revisions under `refs/ix/revs/<lane>` carrying canonical
//! binary `E9 0A` `WorkspaceRevision` envelopes and optional `evidence.ixon`
//! + `source/` projections.

use std::collections::BTreeMap;

use crate::error::{IxGitError, Result};
use crate::oid::GitOid;
use crate::repo::{IxGitRepo, TreeMap};

/// Ref namespace prefix for headless workspace revision lanes.
pub const REVS_REF_PREFIX: &str = "refs/ix/revs/";

/// Canonical blob filename for the serialized `E9 0A` `WorkspaceRevision` manifest.
pub const REVISION_IXON_FILE: &str = "revision.ixon";

/// Optional blob filename for the serialized `EvidenceBundle`.
pub const EVIDENCE_IXON_FILE: &str = "evidence.ixon";

/// Optional subtree name holding projected `*.ix` / `*.ixp` / `*.lean` source files.
pub const SOURCE_SUBTREE_DIR: &str = "source";

/// Validates a lane identifier against `[a-z0-9][a-z0-9._/-]*` plus Git ref hygiene.
pub fn validate_lane_name(lane: &str) -> Result<()> {
  let err = |reason: &str| IxGitError::InvalidLaneName {
    lane: lane.to_owned(),
    reason: reason.to_owned(),
  };
  let mut bytes = lane.bytes();
  let Some(first) = bytes.next() else {
    return Err(err("lane name cannot be empty"));
  };
  if !(first.is_ascii_lowercase() || first.is_ascii_digit()) {
    return Err(err("lane name must start with `[a-z0-9]`"));
  }
  for b in bytes {
    if !(b.is_ascii_lowercase()
      || b.is_ascii_digit()
      || matches!(b, b'.' | b'_' | b'/' | b'-'))
    {
      return Err(err("lane name must match `[a-z0-9][a-z0-9._/-]*`"));
    }
  }
  if lane.ends_with('/') || lane.ends_with('.') || lane.ends_with(".lock") {
    return Err(err("lane name cannot end with `/`, `.`, or `.lock`"));
  }
  if lane.contains("//") || lane.contains("..") {
    return Err(err("lane name cannot contain `//` or `..`"));
  }
  for seg in lane.split('/') {
    if seg.is_empty()
      || seg.starts_with('.')
      || seg.ends_with('.')
      || seg.ends_with(".lock")
    {
      return Err(err("invalid lane path segment"));
    }
  }
  Ok(())
}

/// Returns the full Git ref path `refs/ix/revs/<lane>` after validating `lane`.
pub fn lane_ref_name(lane: &str) -> Result<String> {
  validate_lane_name(lane)?;
  Ok(format!("{REVS_REF_PREFIX}{lane}"))
}

/// Tree payload committed under `refs/ix/revs/<lane>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RevisionTreePayload {
  /// Canonical binary `E9 0A` `revision.ixon` bytes.
  pub revision_ixon: Vec<u8>,
  /// Optional canonical binary `evidence.ixon` bytes.
  pub evidence_ixon: Option<Vec<u8>>,
  /// Optional relative-path source projection written under `source/`.
  pub source_projection: BTreeMap<String, Vec<u8>>,
}

/// A revision commit read back from `refs/ix/revs/<lane>` or by OID.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoredRevisionCommit {
  pub oid: GitOid,
  pub parents: Vec<GitOid>,
  pub message: String,
  pub payload: RevisionTreePayload,
}

impl IxGitRepo {
  /// Reads the current commit OID at `refs/ix/revs/<lane>`, if the lane exists.
  pub fn read_lane_tip(&self, lane: &str) -> Result<Option<GitOid>> {
    let ref_name = lane_ref_name(lane)?;
    self.read_ref(&ref_name)
  }

  /// Atomically advances `refs/ix/revs/<lane>` from `expected_old` to a new
  /// commit carrying `payload`, enforcing `parents.len() <= 2` and causal
  /// parent chaining when `expected_old` is `Some`.
  pub fn cas_lane_revision(
    &self,
    lane: &str,
    expected_old: Option<GitOid>,
    parents: &[GitOid],
    payload: &RevisionTreePayload,
    message: &str,
  ) -> Result<GitOid> {
    let _guard = self.lock_maintenance_shared()?;
    let ref_name = lane_ref_name(lane)?;

    if parents.len() > 2 {
      return Err(IxGitError::Git(format!(
        "lane revision supports 0, 1, or 2 parents (got {})",
        parents.len()
      )));
    }
    if let Some(old) = expected_old
      && parents.first() != Some(&old)
    {
      return Err(IxGitError::Git(format!(
        "first parent must equal expected_old {old} for lane `{lane}`"
      )));
    }

    let mut root = TreeMap::new();
    let rev_blob = self.write_blob(&payload.revision_ixon)?;
    root.insert(
      REVISION_IXON_FILE.as_bytes().to_vec(),
      (gix::objs::tree::EntryKind::Blob.into(), rev_blob),
    );
    if let Some(evidence) = &payload.evidence_ixon {
      let ev_blob = self.write_blob(evidence)?;
      root.insert(
        EVIDENCE_IXON_FILE.as_bytes().to_vec(),
        (gix::objs::tree::EntryKind::Blob.into(), ev_blob),
      );
    }
    if !payload.source_projection.is_empty() {
      let src_tree =
        self.write_nested_files_tree(&payload.source_projection)?;
      root.insert(
        SOURCE_SUBTREE_DIR.as_bytes().to_vec(),
        (gix::objs::tree::EntryKind::Tree.into(), src_tree),
      );
    }
    let root_tree = self.write_tree(&root)?;
    let commit_oid = self.write_commit(root_tree, parents, message)?;
    self.cas_ref(&ref_name, expected_old, commit_oid)?;
    Ok(commit_oid)
  }

  /// Creates an O(1) lane fork (`refs/ix/revs/<to_lane>`) pointing to the exact
  /// current commit OID of `from_lane` without copying any files.
  pub fn fork_lane(&self, from_lane: &str, to_lane: &str) -> Result<GitOid> {
    let _guard = self.lock_maintenance_shared()?;
    let from_ref = lane_ref_name(from_lane)?;
    let to_ref = lane_ref_name(to_lane)?;
    let Some(tip) = self.read_ref(&from_ref)? else {
      return Err(IxGitError::Git(format!(
        "cannot fork missing lane `{from_lane}`"
      )));
    };
    self.cas_ref(&to_ref, None, tip)?;
    Ok(tip)
  }

  /// Reads the commit and tree payload at a specific revision OID.
  pub fn read_revision_at(&self, oid: GitOid) -> Result<StoredRevisionCommit> {
    let _guard = self.lock_maintenance_shared()?;
    let commit = self.read_commit(oid)?;
    let root = self.read_tree(commit.tree)?;

    let Some((rev_mode, rev_oid)) = root.get(REVISION_IXON_FILE.as_bytes())
    else {
      return Err(IxGitError::CorruptRepository {
        reason: format!(
          "revision commit {oid} is missing `{REVISION_IXON_FILE}`"
        ),
      });
    };
    if *rev_mode != gix::objs::tree::EntryKind::Blob.into() {
      return Err(IxGitError::CorruptRepository {
        reason: format!("`{REVISION_IXON_FILE}` in commit {oid} is not a blob"),
      });
    }
    let revision_ixon = self.read_blob(*rev_oid)?;

    let evidence_ixon = match root.get(EVIDENCE_IXON_FILE.as_bytes()) {
      Some((mode, ev_oid)) => {
        if *mode != gix::objs::tree::EntryKind::Blob.into() {
          return Err(IxGitError::CorruptRepository {
            reason: format!(
              "`{EVIDENCE_IXON_FILE}` in commit {oid} is not a blob"
            ),
          });
        }
        Some(self.read_blob(*ev_oid)?)
      },
      None => None,
    };

    let source_projection = match root.get(SOURCE_SUBTREE_DIR.as_bytes()) {
      Some((mode, src_oid)) => {
        if *mode != gix::objs::tree::EntryKind::Tree.into() {
          return Err(IxGitError::CorruptRepository {
            reason: format!(
              "`{SOURCE_SUBTREE_DIR}` in commit {oid} is not a tree"
            ),
          });
        }
        self.read_nested_files_tree(*src_oid)?
      },
      None => BTreeMap::new(),
    };

    Ok(StoredRevisionCommit {
      oid: commit.oid,
      parents: commit.parents,
      message: commit.message,
      payload: RevisionTreePayload {
        revision_ixon,
        evidence_ixon,
        source_projection,
      },
    })
  }

  /// Reads the current tip revision of `lane`, if present.
  pub fn read_lane_revision(
    &self,
    lane: &str,
  ) -> Result<Option<StoredRevisionCommit>> {
    let Some(tip) = self.read_lane_tip(lane)? else {
      return Ok(None);
    };
    self.read_revision_at(tip).map(Some)
  }

  /// Lists all active lanes under `refs/ix/revs/` with their tip OIDs.
  pub fn list_lanes(&self) -> Result<Vec<(String, GitOid)>> {
    let refs = self.list_refs(REVS_REF_PREFIX)?;
    Ok(
      refs
        .into_iter()
        .filter_map(|(r, oid)| {
          r.strip_prefix(REVS_REF_PREFIX).map(|lane| (lane.to_owned(), oid))
        })
        .collect(),
    )
  }
}

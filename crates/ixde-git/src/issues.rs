//! Proof-linked issue causal DAGs under `refs/ix/issues/<128-hex>/ops` encoded
//! strictly in canonical binary `E9 19` (`issueOp`) wire bytes (**ZERO JSON**),
//! with deterministic CRDT fold and fail-closed witness verification (supporting
//! `F8 03` `HostAdmissionReceipt`, `F9 04`/`F9 05` `CertiWHIR`, `F9 00`/`F9 02`
//! `CertiFRI`, `513 B` `Ix.Margin`, and `CheckEnv`/`ElabV2`).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use ix_common::address::Address;
use ix_common::version::IxVersion;

use crate::error::{IxGitError, Result};
use crate::object_store::StoredObject;
use crate::oid::GitOid;
use crate::repo::{IxGitRepo, TreeMap};
use crate::wire::{
  TAG_CERTIFRI_128, TAG_CERTIFRI_128_ZK, TAG_HOST_ADMISSION_RECEIPT,
  TAG_ISSUE_OP, WireReader, WireWriter, is_certiwhir_proof,
};

/// Prefix for all headless issue refs.
pub const ISSUES_REF_PREFIX: &str = "refs/ix/issues/";
/// Suffix for per-issue op-log refs.
pub const ISSUES_OPS_SUFFIX: &str = "/ops";
/// Blob filename inside each issue op commit.
const ISSUE_OP_BLOB: &str = "op.ixon";

/// Full ref path `refs/ix/issues/<128-hex>/ops`.
#[must_use]
pub fn issue_ops_ref(issue_id: &Address) -> String {
  format!("{ISSUES_REF_PREFIX}{}{ISSUES_OPS_SUFFIX}", issue_id.hex())
}

/// Cryptographic receipt / verification kind that can gate issue closure.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum WitnessKind {
  CheckEnv = 0,
  Eval = 1,
  HostAdmission = 2,
  CertiFri = 3,
  CertiWhir = 4,
  ElabV2 = 5,
  Margin513 = 6,
}

impl WitnessKind {
  pub const fn try_from_u8(v: u8) -> std::result::Result<Self, u8> {
    match v {
      0 => Ok(Self::CheckEnv),
      1 => Ok(Self::Eval),
      2 => Ok(Self::HostAdmission),
      3 => Ok(Self::CertiFri),
      4 => Ok(Self::CertiWhir),
      5 => Ok(Self::ElabV2),
      6 => Ok(Self::Margin513),
      other => Err(other),
    }
  }
}

/// Optional proof-gated closure policy for an issue.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum AcceptanceSpec {
  #[default]
  Open,
  RequireWitness {
    required_kinds: BTreeSet<WitnessKind>,
    target_env_root: Option<Address>,
  },
}

/// A witness receipt attached to an issue (`64 B` `B2M16` addresses).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct WitnessAttachment {
  pub kind: WitnessKind,
  pub receipt_addr: Address,
  pub target_env_root: Address,
}

/// Issue lifecycle state.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IssueStatus {
  Open = 0,
  InProgress = 1,
  Blocked = 2,
  Closed = 3,
}

impl IssueStatus {
  pub const fn try_from_u8(v: u8) -> std::result::Result<Self, u8> {
    match v {
      0 => Ok(Self::Open),
      1 => Ok(Self::InProgress),
      2 => Ok(Self::Blocked),
      3 => Ok(Self::Closed),
      other => Err(other),
    }
  }
}

/// Operation variant inside `refs/ix/issues/<128-hex>/ops`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IssueOpKind {
  Create {
    title: String,
    body: String,
    labels: Vec<String>,
    acceptance_spec: AcceptanceSpec,
  },
  Comment {
    body: String,
  },
  SetStatus {
    status: IssueStatus,
  },
  SetAcceptanceSpec {
    spec: AcceptanceSpec,
  },
  BindSession {
    session_id: String,
  },
  AttachWitness {
    witness: WitnessAttachment,
  },
  AddLabels {
    labels: Vec<String>,
  },
  LinkRevision {
    rev_oid: GitOid,
  },
  Close {
    resolution: String,
    witness_addr: Option<Address>,
  },
}

/// One causal operation in `refs/ix/issues/<128-hex>/ops` (`E9 19`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IssueOp {
  pub lamport_ts: u64,
  pub author: String,
  pub parents: Vec<Address>,
  pub kind: IssueOpKind,
}

fn write_acceptance_spec(
  w: &mut WireWriter,
  spec: &AcceptanceSpec,
) -> Result<()> {
  match spec {
    AcceptanceSpec::Open => {
      w.write_u8(0);
      Ok(())
    },
    AcceptanceSpec::RequireWitness { required_kinds, target_env_root } => {
      w.write_u8(1);
      let kinds: Vec<WitnessKind> = required_kinds.iter().copied().collect();
      w.write_slice(&kinds, |w, k| {
        w.write_u8(*k as u8);
        Ok(())
      })?;
      w.write_opt(target_env_root.as_ref(), |w, a| {
        w.write_addr(a);
        Ok(())
      })
    },
  }
}

fn read_acceptance_spec(r: &mut WireReader<'_>) -> Result<AcceptanceSpec> {
  match r.read_u8()? {
    0 => Ok(AcceptanceSpec::Open),
    1 => {
      let kinds = r.read_vec(|r| {
        let raw = r.read_u8()?;
        WitnessKind::try_from_u8(raw).map_err(|b| IxGitError::WireFormat {
          reason: format!("unknown WitnessKind {b}"),
        })
      })?;
      let target_env_root = r.read_opt(WireReader::read_addr)?;
      Ok(AcceptanceSpec::RequireWitness {
        required_kinds: kinds.into_iter().collect(),
        target_env_root,
      })
    },
    other => Err(IxGitError::WireFormat {
      reason: format!("unknown AcceptanceSpec tag {other}"),
    }),
  }
}

impl IssueOp {
  /// Encodes this operation into canonical binary `E9 19` (`issueOp`) bytes (ZERO JSON).
  pub fn encode_canonical(&self) -> Result<Vec<u8>> {
    let mut w = WireWriter::with_capacity(128);
    w.write_tag_header(TAG_ISSUE_OP, IxVersion::CURRENT);
    w.write_u64_le(self.lamport_ts);
    w.write_str(&self.author)?;
    w.write_slice(&self.parents, |w, a| {
      w.write_addr(a);
      Ok(())
    })?;
    match &self.kind {
      IssueOpKind::Create { title, body, labels, acceptance_spec } => {
        w.write_u8(0);
        w.write_str(title)?;
        w.write_str(body)?;
        w.write_slice(labels, |w, s| w.write_str(s))?;
        write_acceptance_spec(&mut w, acceptance_spec)?;
      },
      IssueOpKind::Comment { body } => {
        w.write_u8(1);
        w.write_str(body)?;
      },
      IssueOpKind::SetStatus { status } => {
        w.write_u8(2);
        w.write_u8(*status as u8);
      },
      IssueOpKind::SetAcceptanceSpec { spec } => {
        w.write_u8(3);
        write_acceptance_spec(&mut w, spec)?;
      },
      IssueOpKind::BindSession { session_id } => {
        w.write_u8(4);
        w.write_str(session_id)?;
      },
      IssueOpKind::AttachWitness { witness } => {
        w.write_u8(5);
        w.write_u8(witness.kind as u8);
        w.write_addr(&witness.receipt_addr);
        w.write_addr(&witness.target_env_root);
      },
      IssueOpKind::AddLabels { labels } => {
        w.write_u8(6);
        w.write_slice(labels, |w, s| w.write_str(s))?;
      },
      IssueOpKind::LinkRevision { rev_oid } => {
        w.write_u8(7);
        w.write_git_oid(*rev_oid);
      },
      IssueOpKind::Close { resolution, witness_addr } => {
        w.write_u8(8);
        w.write_str(resolution)?;
        w.write_opt(witness_addr.as_ref(), |w, a| {
          w.write_addr(a);
          Ok(())
        })?;
      },
    }
    Ok(w.into_bytes())
  }

  /// Decodes canonical binary `E9 19` bytes into an `IssueOp`.
  pub fn decode_canonical(bytes: &[u8]) -> Result<Self> {
    let mut r = WireReader::new(bytes);
    r.read_tag_header(TAG_ISSUE_OP)?;
    let lamport_ts = r.read_u64_le()?;
    let author = r.read_str()?;
    let parents = r.read_vec(WireReader::read_addr)?;
    let kind = match r.read_u8()? {
      0 => IssueOpKind::Create {
        title: r.read_str()?,
        body: r.read_str()?,
        labels: r.read_vec(WireReader::read_str)?,
        acceptance_spec: read_acceptance_spec(&mut r)?,
      },
      1 => IssueOpKind::Comment { body: r.read_str()? },
      2 => {
        let raw = r.read_u8()?;
        let status =
          IssueStatus::try_from_u8(raw).map_err(|b| IxGitError::WireFormat {
            reason: format!("unknown IssueStatus {b}"),
          })?;
        IssueOpKind::SetStatus { status }
      },
      3 => IssueOpKind::SetAcceptanceSpec { spec: read_acceptance_spec(&mut r)? },
      4 => IssueOpKind::BindSession { session_id: r.read_str()? },
      5 => {
        let raw_kind = r.read_u8()?;
        let kind = WitnessKind::try_from_u8(raw_kind).map_err(|b| {
          IxGitError::WireFormat { reason: format!("unknown WitnessKind {b}") }
        })?;
        let receipt_addr = r.read_addr()?;
        let target_env_root = r.read_addr()?;
        IssueOpKind::AttachWitness {
          witness: WitnessAttachment { kind, receipt_addr, target_env_root },
        }
      },
      6 => IssueOpKind::AddLabels { labels: r.read_vec(WireReader::read_str)? },
      7 => IssueOpKind::LinkRevision { rev_oid: r.read_git_oid()? },
      8 => IssueOpKind::Close {
        resolution: r.read_str()?,
        witness_addr: r.read_opt(WireReader::read_addr)?,
      },
      other => {
        return Err(IxGitError::WireFormat {
          reason: format!("unknown IssueOpKind discriminant {other}"),
        });
      },
    };
    r.finish()?;
    Ok(Self { lamport_ts, author, parents, kind })
  }

  /// Computes the `64 B` `B2M16` content address of this operation.
  pub fn op_hash(&self) -> Result<Address> {
    Ok(Address::hash(&self.encode_canonical()?))
  }
}

/// One rendered comment inside a [`FoldedIssue`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IssueComment {
  pub op_hash: Address,
  pub lamport_ts: u64,
  pub author: String,
  pub body: String,
}

/// Deterministically CRDT-folded issue state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoldedIssue {
  pub issue_id: Address,
  pub title: String,
  pub body: String,
  pub status: IssueStatus,
  pub resolution: Option<String>,
  pub acceptance_spec: AcceptanceSpec,
  pub labels: BTreeSet<String>,
  pub bound_sessions: BTreeSet<String>,
  pub linked_revisions: BTreeSet<GitOid>,
  pub witnesses: BTreeSet<WitnessAttachment>,
  pub comments: Vec<IssueComment>,
  pub op_count: usize,
}

/// Fail-closed verifier consulted when closing a witness-gated issue or folding its DAG.
pub trait IssueWitnessVerifier {
  fn verify_witness(
    &self,
    repo: &IxGitRepo,
    witness: &WitnessAttachment,
  ) -> Result<()>;
}

/// Default fail-closed witness verifier checking presence and `64 B` `B2M16`
/// integrity of `witness.receipt_addr` in `refs/ix/store/v1.0/objects`, plus
/// wire-tag validation (`F8 03` / `IXHC` with `64 B` roots, `F9 04`/`F9 05`
/// `CertiWHIR`, `F9 00`/`F9 02` `CertiFRI`, and `<= 513 B` `Margin513`).
#[derive(Clone, Copy, Debug, Default)]
pub struct StoreWitnessVerifier;

impl IssueWitnessVerifier for StoreWitnessVerifier {
  fn verify_witness(
    &self,
    repo: &IxGitRepo,
    witness: &WitnessAttachment,
  ) -> Result<()> {
    let entry = repo
      .object_get_entry(&witness.receipt_addr)?
      .ok_or(IxGitError::ObjectNotFound(witness.receipt_addr))?;

    match (witness.kind, entry) {
      (WitnessKind::HostAdmission, StoredObject::Inline(bytes)) => {
        // Support both `F8 03` tagged receipts (`[0xF8, 0x03] || host_spec[64] || binding[64] || content_root[64] ...`)
        // AND raw `IXHC` v1 (`Ix 0.7` 64-byte roots: `0..4="IXHC"`, `4=1`, `8..72=spec`, `72..136=binding`, `136..200=content_root`).
        if bytes.len() >= 194 && bytes[0..2] == TAG_HOST_ADMISSION_RECEIPT {
          let content_root = &bytes[130..194];
          if content_root != witness.target_env_root.as_bytes() {
            return Err(IxGitError::IntegrityMismatch {
              address: witness.receipt_addr,
              expected: witness.target_env_root.hex(),
              actual: Address::from_slice(content_root)
                .map(|a| a.hex())
                .unwrap_or_default(),
            });
          }
          return Ok(());
        }
        if bytes.len() >= 201 && &bytes[0..4] == b"IXHC" && bytes[4] == 1 {
          let content_root = &bytes[136..200];
          if content_root != witness.target_env_root.as_bytes() {
            return Err(IxGitError::IntegrityMismatch {
              address: witness.receipt_addr,
              expected: witness.target_env_root.hex(),
              actual: Address::from_slice(content_root)
                .map(|a| a.hex())
                .unwrap_or_default(),
            });
          }
          return Ok(());
        }
        Err(IxGitError::InvalidIdentifier {
          kind: "HostAdmission witness",
          value: witness.receipt_addr.hex(),
          reason: "receipt is neither a valid F8 03 nor 64B IXHC v1 statement"
            .to_owned(),
        })
      },
      (WitnessKind::HostAdmission, StoredObject::Pointer(_)) => {
        Err(IxGitError::InvalidIdentifier {
          kind: "HostAdmission witness",
          value: witness.receipt_addr.hex(),
          reason: "small HostAdmission receipt must be stored inline".to_owned(),
        })
      },
      (WitnessKind::CertiWhir, StoredObject::Inline(bytes)) => {
        if !is_certiwhir_proof(&bytes) {
          return Err(IxGitError::InvalidIdentifier {
            kind: "CertiWHIR witness",
            value: witness.receipt_addr.hex(),
            reason: "blob is not a valid F9 04/F9 05 CertiWHIR proof".to_owned(),
          });
        }
        Ok(())
      },
      (WitnessKind::CertiFri, StoredObject::Inline(bytes)) => {
        if bytes.len() < 4
          || (bytes[0..2] != TAG_CERTIFRI_128
            && bytes[0..2] != TAG_CERTIFRI_128_ZK)
        {
          return Err(IxGitError::InvalidIdentifier {
            kind: "CertiFRI witness",
            value: witness.receipt_addr.hex(),
            reason: "blob is not a valid F9 00/F9 02 CertiFRI proof".to_owned(),
          });
        }
        Ok(())
      },
      (WitnessKind::Margin513, StoredObject::Inline(bytes)) => {
        if bytes.is_empty() || bytes.len() > 513 || (bytes.len() - 1) % 64 != 0
        {
          return Err(IxGitError::InvalidIdentifier {
            kind: "Margin513 witness",
            value: witness.receipt_addr.hex(),
            reason: format!(
              "margin proof has invalid byte length {} (expected 1 + 64*d <= 513)",
              bytes.len()
            ),
          });
        }
        Ok(())
      },
      (_, StoredObject::Inline(bytes)) => {
        if bytes.is_empty() {
          return Err(IxGitError::InvalidIdentifier {
            kind: "witness receipt",
            value: witness.receipt_addr.hex(),
            reason: "witness receipt blob cannot be empty".to_owned(),
          });
        }
        Ok(())
      },
      (_, StoredObject::Pointer(ptr)) => {
        if ptr.b2m16_root != witness.receipt_addr {
          return Err(IxGitError::IntegrityMismatch {
            address: witness.receipt_addr,
            expected: witness.receipt_addr.hex(),
            actual: ptr.b2m16_root.hex(),
          });
        }
        Ok(())
      },
    }
  }
}

fn check_witnesses_satisfy_spec(
  repo: &IxGitRepo,
  issue_id: &Address,
  spec: &AcceptanceSpec,
  witnesses: &BTreeSet<WitnessAttachment>,
  explicit_witness_addr: Option<Address>,
  verifier: &dyn IssueWitnessVerifier,
) -> Result<()> {
  let AcceptanceSpec::RequireWitness { required_kinds, target_env_root } = spec
  else {
    return Ok(());
  };
  if required_kinds.is_empty() {
    return Err(IxGitError::ProofWitnessRequired {
      issue_id: *issue_id,
      reason: "RequireWitness spec has empty required_kinds".to_owned(),
    });
  }

  let mut satisfied_kinds = BTreeSet::new();
  let mut matched_explicit = explicit_witness_addr.is_none();

  for w in witnesses {
    if let Some(req_root) = target_env_root
      && &w.target_env_root != req_root
    {
      continue;
    }
    if verifier.verify_witness(repo, w).is_ok() {
      satisfied_kinds.insert(w.kind);
      if explicit_witness_addr == Some(w.receipt_addr) {
        matched_explicit = true;
      }
    }
  }

  if !matched_explicit {
    return Err(IxGitError::ProofWitnessRequired {
      issue_id: *issue_id,
      reason: format!(
        "explicit witness {:?} is not attached or failed verification",
        explicit_witness_addr
      ),
    });
  }
  for kind in required_kinds {
    if !satisfied_kinds.contains(kind) {
      return Err(IxGitError::ProofWitnessRequired {
        issue_id: *issue_id,
        reason: format!(
          "missing verified `{kind:?}` witness matching acceptance spec"
        ),
      });
    }
  }
  Ok(())
}

/// Deterministically folds an issue's causal op set into [`FoldedIssue`].
pub fn fold_issue_ops(
  repo: &IxGitRepo,
  issue_id: &Address,
  ops: &BTreeMap<Address, IssueOp>,
  verifier: &dyn IssueWitnessVerifier,
) -> Result<FoldedIssue> {
  if ops.is_empty() {
    return Err(IxGitError::CorruptRepository {
      reason: format!("issue {} has zero operations", issue_id.hex()),
    });
  }
  let mut ordered: Vec<(&Address, &IssueOp)> = ops.iter().collect();
  ordered.sort_by(|(ha, oa), (hb, ob)| {
    (oa.lamport_ts, ha.as_bytes()).cmp(&(ob.lamport_ts, hb.as_bytes()))
  });

  let mut labels = BTreeSet::new();
  let mut bound_sessions = BTreeSet::new();
  let mut linked_revisions = BTreeSet::new();
  let mut witnesses = BTreeSet::new();
  let mut acceptance_spec = AcceptanceSpec::Open;

  for (_hash, op) in &ordered {
    match &op.kind {
      IssueOpKind::Create { labels: ls, acceptance_spec: spec, .. } => {
        for l in ls {
          labels.insert(l.clone());
        }
        acceptance_spec = spec.clone();
      },
      IssueOpKind::SetAcceptanceSpec { spec } => {
        acceptance_spec = spec.clone();
      },
      IssueOpKind::BindSession { session_id } => {
        bound_sessions.insert(session_id.clone());
      },
      IssueOpKind::AttachWitness { witness } => {
        witnesses.insert(witness.clone());
      },
      IssueOpKind::AddLabels { labels: ls } => {
        for l in ls {
          labels.insert(l.clone());
        }
      },
      IssueOpKind::LinkRevision { rev_oid } => {
        linked_revisions.insert(*rev_oid);
      },
      IssueOpKind::Comment { .. }
      | IssueOpKind::SetStatus { .. }
      | IssueOpKind::Close { .. } => {},
    }
  }

  let mut title = String::new();
  let mut body = String::new();
  let mut status = IssueStatus::Open;
  let mut resolution = None;
  let mut comments = Vec::new();

  for &(hash, op) in &ordered {
    match &op.kind {
      IssueOpKind::Create { title: t, body: b, .. } => {
        title = t.clone();
        body = b.clone();
      },
      IssueOpKind::Comment { body: cbody } => {
        comments.push(IssueComment {
          op_hash: *hash,
          lamport_ts: op.lamport_ts,
          author: op.author.clone(),
          body: cbody.clone(),
        });
      },
      IssueOpKind::SetStatus { status: next } => {
        if *next == IssueStatus::Closed {
          if check_witnesses_satisfy_spec(
            repo,
            issue_id,
            &acceptance_spec,
            &witnesses,
            None,
            verifier,
          )
          .is_ok()
          {
            status = IssueStatus::Closed;
          }
        } else {
          status = *next;
        }
      },
      IssueOpKind::Close { resolution: res, witness_addr } => {
        if check_witnesses_satisfy_spec(
          repo,
          issue_id,
          &acceptance_spec,
          &witnesses,
          *witness_addr,
          verifier,
        )
        .is_ok()
        {
          status = IssueStatus::Closed;
          resolution = Some(res.clone());
        }
      },
      IssueOpKind::SetAcceptanceSpec { .. }
      | IssueOpKind::BindSession { .. }
      | IssueOpKind::AttachWitness { .. }
      | IssueOpKind::AddLabels { .. }
      | IssueOpKind::LinkRevision { .. } => {},
    }
  }

  Ok(FoldedIssue {
    issue_id: *issue_id,
    title,
    body,
    status,
    resolution,
    acceptance_spec,
    labels,
    bound_sessions,
    linked_revisions,
    witnesses,
    comments,
    op_count: ordered.len(),
  })
}

impl IxGitRepo {
  /// Creates a new issue under `refs/ix/issues/<128-hex B2M16(genesis)>/ops`.
  pub fn create_issue(&self, op: &IssueOp) -> Result<(Address, GitOid)> {
    let _guard = self.lock_maintenance_shared()?;
    if !matches!(op.kind, IssueOpKind::Create { .. }) {
      return Err(IxGitError::InvalidIdentifier {
        kind: "issue genesis op",
        value: format!("{:?}", op.kind),
        reason: "genesis operation must be IssueOpKind::Create".to_owned(),
      });
    }
    let encoded = op.encode_canonical()?;
    let issue_id = Address::hash(&encoded);
    let ref_name = issue_ops_ref(&issue_id);

    let blob_oid = self.write_blob(&encoded)?;
    let mut tree = TreeMap::new();
    tree.insert(
      ISSUE_OP_BLOB.as_bytes().to_vec(),
      (gix::objs::tree::EntryKind::Blob.into(), blob_oid),
    );
    let tree_oid = self.write_tree(&tree)?;
    let commit_oid = self.write_commit(
      tree_oid,
      &[],
      &format!("issue({}): create", issue_id.hex()),
    )?;
    self.cas_ref(&ref_name, None, commit_oid)?;
    Ok((issue_id, commit_oid))
  }

  /// Appends a binary `E9 19` [`IssueOp`] to `refs/ix/issues/<128-hex>/ops`,
  /// failing closed with [`IxGitError::ProofWitnessRequired`] if closing a
  /// proof-gated issue without valid verified witness(es).
  pub fn append_issue_op(
    &self,
    issue_id: &Address,
    op: &IssueOp,
    verifier: &dyn IssueWitnessVerifier,
  ) -> Result<(GitOid, Address)> {
    let _guard = self.lock_maintenance_shared()?;
    let ref_name = issue_ops_ref(issue_id);
    let Some(tip) = self.read_ref(&ref_name)? else {
      return Err(IxGitError::ObjectNotFound(*issue_id));
    };

    match &op.kind {
      IssueOpKind::Close { witness_addr, .. } => {
        let existing_ops = self.collect_issue_ops_from(tip)?;
        let folded = fold_issue_ops(self, issue_id, &existing_ops, verifier)?;
        check_witnesses_satisfy_spec(
          self,
          issue_id,
          &folded.acceptance_spec,
          &folded.witnesses,
          *witness_addr,
          verifier,
        )?;
      },
      IssueOpKind::SetStatus { status: IssueStatus::Closed } => {
        let existing_ops = self.collect_issue_ops_from(tip)?;
        let folded = fold_issue_ops(self, issue_id, &existing_ops, verifier)?;
        check_witnesses_satisfy_spec(
          self,
          issue_id,
          &folded.acceptance_spec,
          &folded.witnesses,
          None,
          verifier,
        )?;
      },
      _ => {},
    }

    let encoded = op.encode_canonical()?;
    let op_hash = Address::hash(&encoded);
    let blob_oid = self.write_blob(&encoded)?;
    let mut tree = TreeMap::new();
    tree.insert(
      ISSUE_OP_BLOB.as_bytes().to_vec(),
      (gix::objs::tree::EntryKind::Blob.into(), blob_oid),
    );
    let tree_oid = self.write_tree(&tree)?;
    let commit_oid = self.write_commit(
      tree_oid,
      &[tip],
      &format!("issue({}): op {}", issue_id.hex(), op_hash.hex()),
    )?;
    self.cas_ref(&ref_name, Some(tip), commit_oid)?;
    Ok((commit_oid, op_hash))
  }

  /// Writes a detached issue op commit (for divergent CRDT merge tests).
  pub fn write_issue_op_commit(
    &self,
    issue_id: &Address,
    parents: &[GitOid],
    op: &IssueOp,
  ) -> Result<(GitOid, Address)> {
    let _guard = self.lock_maintenance_shared()?;
    let encoded = op.encode_canonical()?;
    let op_hash = Address::hash(&encoded);
    let blob_oid = self.write_blob(&encoded)?;
    let mut tree = TreeMap::new();
    tree.insert(
      ISSUE_OP_BLOB.as_bytes().to_vec(),
      (gix::objs::tree::EntryKind::Blob.into(), blob_oid),
    );
    let tree_oid = self.write_tree(&tree)?;
    let commit_oid = self.write_commit(
      tree_oid,
      parents,
      &format!("issue({}): op {}", issue_id.hex(), op_hash.hex()),
    )?;
    Ok((commit_oid, op_hash))
  }

  /// Merges a divergent remote issue tip into `refs/ix/issues/<id>/ops`.
  pub fn merge_issue_tip(
    &self,
    issue_id: &Address,
    remote_tip: GitOid,
  ) -> Result<GitOid> {
    let _guard = self.lock_maintenance_shared()?;
    let ref_name = issue_ops_ref(issue_id);
    let local_tip = self.read_ref(&ref_name)?;
    match local_tip {
      None => {
        self.cas_ref(&ref_name, None, remote_tip)?;
        Ok(remote_tip)
      },
      Some(local) if local == remote_tip => Ok(local),
      Some(local) => {
        let empty_tree = self.write_tree(&TreeMap::new())?;
        let mut parents = vec![local, remote_tip];
        parents.sort();
        let merge_oid = self.write_deterministic_commit(
          empty_tree,
          &parents,
          &format!("issue({}): merge causal op DAG", issue_id.hex()),
        )?;
        self.cas_ref(&ref_name, Some(local), merge_oid)?;
        Ok(merge_oid)
      },
    }
  }

  /// Collects all unique [`IssueOp`] records reachable from `tip`.
  pub fn collect_issue_ops_from(
    &self,
    tip: GitOid,
  ) -> Result<BTreeMap<Address, IssueOp>> {
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    let mut ops = BTreeMap::new();
    queue.push_back(tip);
    while let Some(oid) = queue.pop_front() {
      if !visited.insert(oid) {
        continue;
      }
      let commit = self.read_commit(oid)?;
      if let Some(bytes) =
        self.read_tree_path_blob(commit.tree, &[ISSUE_OP_BLOB.as_bytes()])?
      {
        let hash = Address::hash(&bytes);
        let op = IssueOp::decode_canonical(&bytes)?;
        ops.insert(hash, op);
      }
      for parent in commit.parents {
        if !visited.contains(&parent) {
          queue.push_back(parent);
        }
      }
    }
    Ok(ops)
  }

  /// Deterministically folds `refs/ix/issues/<id>/ops` using `verifier`.
  pub fn fold_issue(
    &self,
    issue_id: &Address,
    verifier: &dyn IssueWitnessVerifier,
  ) -> Result<Option<FoldedIssue>> {
    let _guard = self.lock_maintenance_shared()?;
    let ref_name = issue_ops_ref(issue_id);
    let Some(tip) = self.read_ref(&ref_name)? else {
      return Ok(None);
    };
    let ops = self.collect_issue_ops_from(tip)?;
    fold_issue_ops(self, issue_id, &ops, verifier).map(Some)
  }
}

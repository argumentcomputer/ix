//! Private-by-default agent session state under `refs/ix/agents/<session>/{state,certs,private}`
//! encoded strictly in canonical binary `E9 0B` (`eventsLog`) / `E9 1B` (`convNode`)
//! wire bytes (**ZERO JSON**), with default push refspec isolation.

use ix_common::address::Address;
use ix_common::version::IxVersion;

use crate::error::{IxGitError, Result};
use crate::object_store::{ObjectClass, ObjectKind, PutObjectOutcome};
use crate::oid::GitOid;
use crate::repo::{IxGitRepo, TreeMap};
use crate::wire::{TAG_EVENTS_LOG, WireReader, WireWriter};

/// Prefix for private-by-default agent session refs.
pub const AGENTS_REF_PREFIX: &str = "refs/ix/agents/";
/// Suffix for each session's state ref.
pub const AGENTS_STATE_SUFFIX: &str = "/state";
/// Suffix for each session's detached certificates ref.
pub const AGENTS_CERTS_SUFFIX: &str = "/certs";
/// Suffix for each session's local-only private scratch ref.
pub const AGENTS_PRIVATE_SUFFIX: &str = "/private";

const SESSION_MANIFEST_BLOB: &str = "manifest.ixon";
const SESSION_TURN_BLOB: &str = "turn.ixon";
const AGENT_SUBKIND_MANIFEST: u8 = 0x01;
const AGENT_SUBKIND_TURN: u8 = 0x02;

/// Validates an agent session identifier (`[a-z0-9][a-z0-9._-]*`).
pub fn validate_session_id(session_id: &str) -> Result<()> {
  let err = |reason: &str| IxGitError::InvalidIdentifier {
    kind: "agent session_id",
    value: session_id.to_owned(),
    reason: reason.to_owned(),
  };
  let mut bytes = session_id.bytes();
  let Some(first) = bytes.next() else {
    return Err(err("session_id cannot be empty"));
  };
  if !(first.is_ascii_lowercase() || first.is_ascii_digit()) {
    return Err(err("session_id must start with `[a-z0-9]`"));
  }
  for b in bytes {
    if !(b.is_ascii_lowercase()
      || b.is_ascii_digit()
      || matches!(b, b'.' | b'_' | b'-'))
    {
      return Err(err("session_id must match `[a-z0-9][a-z0-9._-]*`"));
    }
  }
  if session_id.ends_with(".lock") || session_id.contains("..") {
    return Err(err("unsafe session_id"));
  }
  Ok(())
}

/// Full ref path `refs/ix/agents/<session>/state`.
pub fn agent_session_ref(session_id: &str) -> Result<String> {
  validate_session_id(session_id)?;
  Ok(format!("{AGENTS_REF_PREFIX}{session_id}{AGENTS_STATE_SUFFIX}"))
}

/// Full ref path `refs/ix/agents/<session>/certs`.
pub fn agent_certs_ref(session_id: &str) -> Result<String> {
  validate_session_id(session_id)?;
  Ok(format!("{AGENTS_REF_PREFIX}{session_id}{AGENTS_CERTS_SUFFIX}"))
}

/// Full ref path `refs/ix/agents/<session>/private`.
pub fn agent_private_ref(session_id: &str) -> Result<String> {
  validate_session_id(session_id)?;
  Ok(format!("{AGENTS_REF_PREFIX}{session_id}{AGENTS_PRIVATE_SUFFIX}"))
}

/// Returns `true` if `ref_name` belongs to the private-by-default agent namespace.
#[must_use]
pub fn is_private_agent_ref(ref_name: &str) -> bool {
  ref_name.starts_with(AGENTS_REF_PREFIX)
}

/// Returns the default `ixde push` refspecs for `Ix 0.7`.
///
/// `refs/ix/agents/*` is **excluded by default** and included only when
/// `include_agents == true` (still excluding `refs/ix/agents/*/private`).
#[must_use]
pub fn default_push_refspecs(include_agents: bool) -> Vec<String> {
  let mut specs = vec![
    "refs/ix/revs/*:refs/ix/revs/*".to_owned(),
    "refs/ix/store/v1.0/objects:refs/ix/store/v1.0/objects".to_owned(),
    "refs/ix/wiki/*:refs/ix/wiki/*".to_owned(),
    "refs/ix/issues/*:refs/ix/issues/*".to_owned(),
    "refs/ix/reviews/*:refs/ix/reviews/*".to_owned(),
    "refs/ix/ns/epochs:refs/ix/ns/epochs".to_owned(),
  ];
  if include_agents {
    specs.push("refs/ix/agents/*/state:refs/ix/agents/*/state".to_owned());
    specs.push("refs/ix/agents/*/certs:refs/ix/agents/*/certs".to_owned());
  }
  specs
}

/// 12-dimensional resource accounting snapshot aligned with `AgentM`'s `Meter`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MeterSnapshot {
  pub local_ops: u64,
  pub kernel_ticks: u64,
  pub checked_nodes: u64,
  pub checked_bytes: u64,
  pub projection_cpu_millis: u64,
  pub projection_wall_millis: u64,
  pub projection_peak_rss_bytes: u64,
  pub input_tokens: u64,
  pub output_tokens: u64,
  pub external_reserved: u64,
  pub external_settled: u64,
  pub spawned_child_grants: u64,
}

impl MeterSnapshot {
  fn write(&self, w: &mut WireWriter) {
    w.write_u64_le(self.local_ops);
    w.write_u64_le(self.kernel_ticks);
    w.write_u64_le(self.checked_nodes);
    w.write_u64_le(self.checked_bytes);
    w.write_u64_le(self.projection_cpu_millis);
    w.write_u64_le(self.projection_wall_millis);
    w.write_u64_le(self.projection_peak_rss_bytes);
    w.write_u64_le(self.input_tokens);
    w.write_u64_le(self.output_tokens);
    w.write_u64_le(self.external_reserved);
    w.write_u64_le(self.external_settled);
    w.write_u64_le(self.spawned_child_grants);
  }

  fn read(r: &mut WireReader<'_>) -> Result<Self> {
    Ok(Self {
      local_ops: r.read_u64_le()?,
      kernel_ticks: r.read_u64_le()?,
      checked_nodes: r.read_u64_le()?,
      checked_bytes: r.read_u64_le()?,
      projection_cpu_millis: r.read_u64_le()?,
      projection_wall_millis: r.read_u64_le()?,
      projection_peak_rss_bytes: r.read_u64_le()?,
      input_tokens: r.read_u64_le()?,
      output_tokens: r.read_u64_le()?,
      external_reserved: r.read_u64_le()?,
      external_settled: r.read_u64_le()?,
      spawned_child_grants: r.read_u64_le()?,
    })
  }
}

/// Genesis metadata of an `AgentM` session stored at `refs/ix/agents/<session>/state`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SessionManifest {
  pub session_id: String,
  pub lane: String,
  pub base_rev: Option<GitOid>,
  pub created_by: String,
  pub model_id: String,
}

impl SessionManifest {
  /// Encodes canonical binary `E9 0B` (`sub-kind 0x01`) bytes (ZERO JSON).
  pub fn encode_canonical(&self) -> Result<Vec<u8>> {
    validate_session_id(&self.session_id)?;
    let mut w = WireWriter::with_capacity(128);
    w.write_tag_header(TAG_EVENTS_LOG, IxVersion::CURRENT);
    w.write_u8(AGENT_SUBKIND_MANIFEST);
    w.write_str(&self.session_id)?;
    w.write_str(&self.lane)?;
    w.write_opt(self.base_rev.as_ref(), |w, oid| {
      w.write_git_oid(*oid);
      Ok(())
    })?;
    w.write_str(&self.created_by)?;
    w.write_str(&self.model_id)?;
    Ok(w.into_bytes())
  }

  /// Decodes canonical binary `E9 0B` (`sub-kind 0x01`) bytes.
  pub fn decode_canonical(bytes: &[u8]) -> Result<Self> {
    let mut r = WireReader::new(bytes);
    r.read_tag_header(TAG_EVENTS_LOG)?;
    let sk = r.read_u8()?;
    if sk != AGENT_SUBKIND_MANIFEST {
      return Err(IxGitError::WireFormat {
        reason: format!("expected agent manifest sub-kind 0x01, got {sk:#04x}"),
      });
    }
    let session_id = r.read_str()?;
    let lane = r.read_str()?;
    let base_rev = r.read_opt(WireReader::read_git_oid)?;
    let created_by = r.read_str()?;
    let model_id = r.read_str()?;
    r.finish()?;
    validate_session_id(&session_id)?;
    Ok(Self { session_id, lane, base_rev, created_by, model_id })
  }
}

/// Human review disposition attached to an agent turn.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HumanReviewDecision {
  Pending,
  Accepted { reviewer: String, rev_oid: GitOid },
  Rejected { reviewer: String, reason: String },
}

/// One append-only turn record in an agent session's commit chain (`E9 0B` sub-kind `0x02`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TurnRecord {
  /// Strictly 1-based monotonic turn sequence number (`1, 2, ...`).
  pub turn_seq: u64,
  /// `64 B` `B2M16` address of the prompt payload.
  pub prompt_hash: Address,
  /// `64 B` `B2M16` address of the response payload.
  pub response_hash: Address,
  /// Cumulative 12-D resource meter snapshot after this turn.
  pub meter: MeterSnapshot,
  /// Optional candidate `WorkspaceRevision` commit OID produced by this turn.
  pub candidate_rev: Option<GitOid>,
  /// Optional ephemeral per-turn proof address (stored as `152 B` `IXPT v1.0` pointer under `Anchored`!).
  pub ephemeral_proof_addr: Option<Address>,
  /// Optional human review disposition.
  pub review_decision: Option<HumanReviewDecision>,
}

impl TurnRecord {
  /// Encodes canonical binary `E9 0B` (`sub-kind 0x02`) bytes (ZERO JSON).
  pub fn encode_canonical(&self) -> Result<Vec<u8>> {
    let mut w = WireWriter::with_capacity(320);
    w.write_tag_header(TAG_EVENTS_LOG, IxVersion::CURRENT);
    w.write_u8(AGENT_SUBKIND_TURN);
    w.write_u64_le(self.turn_seq);
    w.write_addr(&self.prompt_hash);
    w.write_addr(&self.response_hash);
    self.meter.write(&mut w);
    w.write_opt(self.candidate_rev.as_ref(), |w, oid| {
      w.write_git_oid(*oid);
      Ok(())
    })?;
    w.write_opt(self.ephemeral_proof_addr.as_ref(), |w, a| {
      w.write_addr(a);
      Ok(())
    })?;
    w.write_opt(self.review_decision.as_ref(), |w, dec| match dec {
      HumanReviewDecision::Pending => {
        w.write_u8(0);
        Ok(())
      },
      HumanReviewDecision::Accepted { reviewer, rev_oid } => {
        w.write_u8(1);
        w.write_str(reviewer)?;
        w.write_git_oid(*rev_oid);
        Ok(())
      },
      HumanReviewDecision::Rejected { reviewer, reason } => {
        w.write_u8(2);
        w.write_str(reviewer)?;
        w.write_str(reason)
      },
    })?;
    Ok(w.into_bytes())
  }

  /// Decodes canonical binary `E9 0B` (`sub-kind 0x02`) bytes.
  pub fn decode_canonical(bytes: &[u8]) -> Result<Self> {
    let mut r = WireReader::new(bytes);
    r.read_tag_header(TAG_EVENTS_LOG)?;
    let sk = r.read_u8()?;
    if sk != AGENT_SUBKIND_TURN {
      return Err(IxGitError::WireFormat {
        reason: format!("expected agent turn sub-kind 0x02, got {sk:#04x}"),
      });
    }
    let turn_seq = r.read_u64_le()?;
    let prompt_hash = r.read_addr()?;
    let response_hash = r.read_addr()?;
    let meter = MeterSnapshot::read(&mut r)?;
    let candidate_rev = r.read_opt(WireReader::read_git_oid)?;
    let ephemeral_proof_addr = r.read_opt(WireReader::read_addr)?;
    let review_decision = r.read_opt(|r| match r.read_u8()? {
      0 => Ok(HumanReviewDecision::Pending),
      1 => Ok(HumanReviewDecision::Accepted {
        reviewer: r.read_str()?,
        rev_oid: r.read_git_oid()?,
      }),
      2 => Ok(HumanReviewDecision::Rejected {
        reviewer: r.read_str()?,
        reason: r.read_str()?,
      }),
      other => Err(IxGitError::WireFormat {
        reason: format!("unknown HumanReviewDecision tag {other}"),
      }),
    })?;
    r.finish()?;
    Ok(Self {
      turn_seq,
      prompt_hash,
      response_hash,
      meter,
      candidate_rev,
      ephemeral_proof_addr,
      review_decision,
    })
  }
}

/// Complete replayed state of an agent session from genesis through tip.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgentSessionState {
  pub tip: GitOid,
  pub manifest: SessionManifest,
  pub turns: Vec<TurnRecord>,
}

impl IxGitRepo {
  /// Stores an ephemeral per-turn agent proof under `refs/ix/store/v1.0/objects`
  /// with [`ObjectClass::EphemeralProof`] (`152 B` `IXPT v1.0` pointer under
  /// default `InlineProofsPolicy::Anchored`!).
  pub fn store_ephemeral_turn_proof(
    &self,
    proof_bytes: &[u8],
    fetch_hints: Vec<String>,
  ) -> Result<PutObjectOutcome> {
    self.object_put(
      proof_bytes,
      ObjectKind::Proof,
      ObjectClass::EphemeralProof,
      fetch_hints,
    )
  }

  /// Creates a new private-by-default agent session under `refs/ix/agents/<session>/state`.
  pub fn create_agent_session(
    &self,
    manifest: &SessionManifest,
  ) -> Result<GitOid> {
    let _guard = self.lock_maintenance_shared()?;
    let ref_name = agent_session_ref(&manifest.session_id)?;
    let manifest_bytes = manifest.encode_canonical()?;
    let manifest_blob = self.write_blob(&manifest_bytes)?;
    let mut tree = TreeMap::new();
    tree.insert(
      SESSION_MANIFEST_BLOB.as_bytes().to_vec(),
      (gix::objs::tree::EntryKind::Blob.into(), manifest_blob),
    );
    let tree_oid = self.write_tree(&tree)?;
    let commit_oid = self.write_commit(
      tree_oid,
      &[],
      &format!("agent({}): create session", manifest.session_id),
    )?;
    self.cas_ref(&ref_name, None, commit_oid)?;
    Ok(commit_oid)
  }

  /// Appends the next sequential [`TurnRecord`] to `refs/ix/agents/<session>/state` via CAS.
  pub fn append_agent_turn(
    &self,
    session_id: &str,
    expected_tip: GitOid,
    turn: &TurnRecord,
  ) -> Result<GitOid> {
    let _guard = self.lock_maintenance_shared()?;
    let ref_name = agent_session_ref(session_id)?;

    let prev_commit = self.read_commit(expected_tip)?;
    let manifest_bytes = self
      .read_tree_path_blob(
        prev_commit.tree,
        &[SESSION_MANIFEST_BLOB.as_bytes()],
      )?
      .ok_or_else(|| IxGitError::CorruptRepository {
        reason: format!(
          "agent session `{session_id}` commit {expected_tip} missing manifest"
        ),
      })?;
    let manifest = SessionManifest::decode_canonical(&manifest_bytes)?;
    if manifest.session_id != session_id {
      return Err(IxGitError::CorruptRepository {
        reason: format!(
          "session manifest id `{}` != `{session_id}`",
          manifest.session_id
        ),
      });
    }
    let expected_seq = match self
      .read_tree_path_blob(prev_commit.tree, &[SESSION_TURN_BLOB.as_bytes()])?
    {
      Some(bytes) => {
        let prev_turn = TurnRecord::decode_canonical(&bytes)?;
        prev_turn.turn_seq.checked_add(1).ok_or_else(|| {
          IxGitError::CorruptRepository {
            reason: "turn_seq overflow".to_owned(),
          }
        })?
      },
      None => 1,
    };
    if turn.turn_seq != expected_seq {
      return Err(IxGitError::InvalidIdentifier {
        kind: "turn_seq",
        value: turn.turn_seq.to_string(),
        reason: format!("expected sequential turn_seq {expected_seq}"),
      });
    }

    let manifest_blob = self.write_blob(&manifest_bytes)?;
    let turn_bytes = turn.encode_canonical()?;
    let turn_blob = self.write_blob(&turn_bytes)?;
    let mut tree = TreeMap::new();
    tree.insert(
      SESSION_MANIFEST_BLOB.as_bytes().to_vec(),
      (gix::objs::tree::EntryKind::Blob.into(), manifest_blob),
    );
    tree.insert(
      SESSION_TURN_BLOB.as_bytes().to_vec(),
      (gix::objs::tree::EntryKind::Blob.into(), turn_blob),
    );
    let tree_oid = self.write_tree(&tree)?;
    let commit_oid = self.write_commit(
      tree_oid,
      &[expected_tip],
      &format!("agent({session_id}): turn {}", turn.turn_seq),
    )?;
    self.cas_ref(&ref_name, Some(expected_tip), commit_oid)?;
    Ok(commit_oid)
  }

  /// Replays the complete append-only turn chain of `session_id` from genesis through tip.
  pub fn read_agent_session(
    &self,
    session_id: &str,
  ) -> Result<Option<AgentSessionState>> {
    let _guard = self.lock_maintenance_shared()?;
    let ref_name = agent_session_ref(session_id)?;
    let Some(tip) = self.read_ref(&ref_name)? else {
      return Ok(None);
    };

    let mut chain = Vec::new();
    let mut cur = Some(tip);
    while let Some(oid) = cur {
      let commit = self.read_commit(oid)?;
      if commit.parents.len() > 1 {
        return Err(IxGitError::CorruptRepository {
          reason: format!(
            "agent session `{session_id}` commit {oid} has {} parents (must be linear)",
            commit.parents.len()
          ),
        });
      }
      let next_parent = commit.parents.first().copied();
      chain.push(commit);
      cur = next_parent;
    }
    chain.reverse();

    let genesis = chain.first().expect("non-empty chain");
    let genesis_manifest_bytes = self
      .read_tree_path_blob(genesis.tree, &[SESSION_MANIFEST_BLOB.as_bytes()])?
      .ok_or_else(|| IxGitError::CorruptRepository {
        reason: format!(
          "agent session `{session_id}` genesis missing manifest"
        ),
      })?;
    let manifest = SessionManifest::decode_canonical(&genesis_manifest_bytes)?;
    if manifest.session_id != session_id {
      return Err(IxGitError::CorruptRepository {
        reason: format!(
          "session manifest id `{}` != `{session_id}`",
          manifest.session_id
        ),
      });
    }

    let mut turns = Vec::with_capacity(chain.len().saturating_sub(1));
    for (idx, commit) in chain.iter().enumerate().skip(1) {
      let turn_bytes = self
        .read_tree_path_blob(commit.tree, &[SESSION_TURN_BLOB.as_bytes()])?
        .ok_or_else(|| IxGitError::CorruptRepository {
          reason: format!(
            "agent session `{session_id}` commit {} missing turn.ixon",
            commit.oid
          ),
        })?;
      let turn = TurnRecord::decode_canonical(&turn_bytes)?;
      let expected_seq = idx as u64;
      if turn.turn_seq != expected_seq {
        return Err(IxGitError::CorruptRepository {
          reason: format!(
            "agent session `{session_id}` turn_seq mismatch: expected {expected_seq}, got {}",
            turn.turn_seq
          ),
        });
      }
      turns.push(turn);
    }

    Ok(Some(AgentSessionState { tip, manifest, turns }))
  }
}

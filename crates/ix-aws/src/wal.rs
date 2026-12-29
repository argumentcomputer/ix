//! Crash-safe E0 `PendingBoundary` Write-Ahead Log (`DiskWal`) persisting
//! canonical binary `E9 23` [`InfraWalEntry`] records with atomic
//! `write-tmp -> fsync(file) -> rename -> fsync(dir)` durability (ZERO JSON!),
//! plus exact mirror of `IxDE.AgentM.Boundary` recovery state machine.

use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use ix_common::address::Address;

use crate::error::{IxAwsError, Result};
use crate::wire::{InfraWalEntry, Meter, WireEncoder, hex64_of_addr};

static TMP_NONCE: AtomicU64 = AtomicU64::new(1);

// ---------------------------------------------------------------------------
// 1. Crash-Safe Disk WAL (`E9 23` Canonical Binary Only)
// ---------------------------------------------------------------------------

/// Atomic on-disk WAL storing canonical binary `E9 23` [`InfraWalEntry`] files.
#[derive(Clone, Debug)]
pub struct DiskWal {
  dir: PathBuf,
}

impl DiskWal {
  /// Open or create a WAL directory.
  pub fn open(dir: impl AsRef<Path>) -> Result<Self> {
    let dir = dir.as_ref().to_path_buf();
    fs::create_dir_all(&dir).map_err(|e| {
      IxAwsError::WalIo(format!("create WAL dir {}: {e}", dir.display()))
    })?;
    Ok(Self { dir })
  }

  #[must_use]
  pub fn dir(&self) -> &Path {
    &self.dir
  }

  /// Deterministic canonical filename for `(lease_id, step_idx)` using `B2M16`
  /// hash of `lease_id` (prevents path traversal from arbitrary lease strings).
  #[must_use]
  pub fn entry_path(&self, lease_id: &str, step_idx: u64) -> PathBuf {
    let key_hash = hex64_of_addr(&Address::hash(lease_id.as_bytes()));
    self
      .dir
      .join(format!("wal_{}_{:06}.e923", &key_hash[..24], step_idx))
  }

  /// Atomically persist an `E9 23` [`InfraWalEntry`] BEFORE dispatching any
  /// mutating AWS call: write sibling temp file -> `fsync(file)` -> `rename` -> `fsync(dir)`.
  pub fn write_entry(&self, entry: &InfraWalEntry) -> Result<PathBuf> {
    let bytes = entry.encode();
    let final_path = self.entry_path(&entry.lease_id, entry.step_idx);
    let nonce = TMP_NONCE.fetch_add(1, Ordering::Relaxed);
    let tmp_name = format!(
      ".wal_tmp_{}_{}.tmp",
      std::process::id(),
      nonce
    );
    let tmp_path = self.dir.join(tmp_name);

    let mut file = OpenOptions::new()
      .create_new(true)
      .write(true)
      .open(&tmp_path)
      .map_err(|e| {
        IxAwsError::WalIo(format!("open WAL temp {}: {e}", tmp_path.display()))
      })?;
    file.write_all(&bytes).map_err(|e| {
      let _ = fs::remove_file(&tmp_path);
      IxAwsError::WalIo(format!("write WAL temp {}: {e}", tmp_path.display()))
    })?;
    file.sync_all().map_err(|e| {
      let _ = fs::remove_file(&tmp_path);
      IxAwsError::WalIo(format!("fsync WAL temp {}: {e}", tmp_path.display()))
    })?;
    drop(file);

    fs::rename(&tmp_path, &final_path).map_err(|e| {
      let _ = fs::remove_file(&tmp_path);
      IxAwsError::WalIo(format!(
        "atomic rename {} -> {}: {e}",
        tmp_path.display(),
        final_path.display()
      ))
    })?;

    // Durability barrier on parent directory metadata.
    if let Ok(dir_handle) = File::open(&self.dir) {
      let _ = dir_handle.sync_all();
    }

    Ok(final_path)
  }

  /// Read and decode one `E9 23` WAL entry fail-closed.
  pub fn read_entry(&self, lease_id: &str, step_idx: u64) -> Result<Option<InfraWalEntry>> {
    let path = self.entry_path(lease_id, step_idx);
    if !path.exists() {
      return Ok(None);
    }
    let bytes = fs::read(&path).map_err(|e| {
      IxAwsError::WalIo(format!("read WAL {}: {e}", path.display()))
    })?;
    Ok(Some(InfraWalEntry::decode(&bytes)?))
  }

  /// Load and validate all committed `.e923` WAL entries in deterministic sorted order.
  pub fn load_all(&self) -> Result<Vec<InfraWalEntry>> {
    let mut paths = Vec::new();
    for entry in fs::read_dir(&self.dir).map_err(|e| {
      IxAwsError::WalIo(format!("read WAL dir {}: {e}", self.dir.display()))
    })? {
      let entry = entry
        .map_err(|e| IxAwsError::WalIo(format!("iterate WAL dir: {e}")))?;
      let path = entry.path();
      if path.extension().and_then(|s| s.to_str()) == Some("e923") {
        paths.push(path);
      }
    }
    paths.sort();

    let mut out = Vec::with_capacity(paths.len());
    for path in paths {
      let bytes = fs::read(&path).map_err(|e| {
        IxAwsError::WalIo(format!("read WAL {}: {e}", path.display()))
      })?;
      out.push(InfraWalEntry::decode(&bytes)?);
    }
    Ok(out)
  }

  /// Find the latest WAL entry matching `lease_id` (by highest `step_idx`).
  pub fn find_by_lease(&self, lease_id: &str) -> Result<Option<InfraWalEntry>> {
    let all = self.load_all()?;
    Ok(
      all
        .into_iter()
        .filter(|e| e.lease_id == lease_id)
        .max_by_key(|e| e.step_idx),
    )
  }
}

// ---------------------------------------------------------------------------
// 2. E0 `PendingBoundary` State Machine (Mirroring `IxDE.AgentM.Boundary`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PqSigAlg {
  SlhDsaBlake2b256s, // F9 20
  SlhDsaShake256s,   // F9 21
  MlDsa87CoSig,      // F9 22
}

impl PqSigAlg {
  #[must_use]
  pub const fn tag_byte(self) -> u8 {
    match self {
      Self::SlhDsaBlake2b256s => 0x20,
      Self::SlhDsaShake256s => 0x21,
      Self::MlDsa87CoSig => 0x22,
    }
  }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqSignatureAttestation {
  pub alg: PqSigAlg,
  pub signer_key_addr: Address,
  pub sig_bytes: Vec<u8>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BoundaryClass {
  Compute,
  Projection,
  External,
  Human,
  Ingress,
  MessageSend,
  MessageReceive,
  Spawn,
  WikiRead,
  Infra,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DispatchState {
  Prepared,
  Dispatched { evidence_addr: Address },
  ResponseRecorded { response_addr: Address, evidence_addr: Address },
  OutcomeUnknown { evidence_addr: Address },
  Resolved { resolution_addr: Address },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RecoveryCapability {
  IdempotentByEffectId,
  StatusByProviderId,
  None,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RecoveryAction {
  BeginDispatch,
  RetryIdempotent,
  QueryStatus,
  MarkOutcomeUnknown,
  ReadyToFinalize,
  AwaitOperator,
  RetryAuthorized,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OperatorDecision {
  Confirm { response_addr: Address, evidence_addr: Address },
  RetryAuthorized { evidence_addr: Address },
  Abandon { evidence_addr: Address },
}

impl OperatorDecision {
  pub fn encode_into(&self, enc: &mut WireEncoder) {
    match self {
      Self::Confirm { response_addr, evidence_addr } => {
        enc.put_u8(0);
        enc.put_addr64(response_addr);
        enc.put_addr64(evidence_addr);
      },
      Self::RetryAuthorized { evidence_addr } => {
        enc.put_u8(1);
        enc.put_addr64(evidence_addr);
      },
      Self::Abandon { evidence_addr } => {
        enc.put_u8(2);
        enc.put_addr64(evidence_addr);
      },
    }
  }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OperatorResolutionEvidence {
  pub effect_id: Address,
  pub operator_principal: Address,
  pub decision: OperatorDecision,
  pub attestation: PqSignatureAttestation,
}

impl OperatorResolutionEvidence {
  /// Canonical `64 B` `B2M16` payload digest matching
  /// `IxDE.AgentM.Boundary.OperatorResolutionEvidence.signingPayloadAddr`.
  #[must_use]
  pub fn signing_payload_addr(&self) -> Address {
    let mut enc = WireEncoder::new();
    enc.put_raw(b"IXDE-OP-RES-V6:");
    enc.put_addr64(&self.effect_id);
    enc.put_addr64(&self.operator_principal);
    self.decision.encode_into(&mut enc);
    Address::hash(&enc.into_bytes())
  }

  pub fn verify<F>(&self, verify_pq: F, expected_effect_id: &Address) -> bool
  where
    F: Fn(PqSigAlg, &Address, &Address, &[u8]) -> bool,
  {
    self.effect_id == *expected_effect_id
      && verify_pq(
        self.attestation.alg,
        &self.attestation.signer_key_addr,
        &self.signing_payload_addr(),
        &self.attestation.sig_bytes,
      )
  }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PendingBoundary {
  pub session_manifest_addr: Address,
  pub expected_previous_turn_addr: Option<Address>,
  pub next_sequence: u64,
  pub op_index: u64,
  pub project_tree_addr: Address,
  pub meter_before: Meter,
  pub effect_id: Address,
  pub client_token: String,
  pub boundary_class: BoundaryClass,
  pub op_address: Address,
  pub request_address: Address,
  pub reservation: Meter,
  pub dispatch_state: DispatchState,
  pub provider_request_id: Option<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FinalBoundary {
  Resolved {
    boundary_class: BoundaryClass,
    op_addr: Address,
    response_addr: Address,
    evidence_addr: Address,
  },
  Abandoned {
    boundary_class: BoundaryClass,
    op_addr: Address,
    resolution_addr: Address,
  },
}

#[must_use]
pub fn provider_id_monotone(old: Option<&str>, new: Option<&str>) -> bool {
  match (old, new) {
    (None, _) => true,
    (Some(l), Some(r)) => l == r,
    (Some(_), None) => false,
  }
}

#[must_use]
pub fn same_intent(old: &PendingBoundary, new: &PendingBoundary) -> bool {
  old.session_manifest_addr == new.session_manifest_addr
    && old.expected_previous_turn_addr == new.expected_previous_turn_addr
    && old.next_sequence == new.next_sequence
    && old.op_index == new.op_index
    && old.project_tree_addr == new.project_tree_addr
    && old.meter_before == new.meter_before
    && old.effect_id == new.effect_id
    && old.client_token == new.client_token
    && old.boundary_class == new.boundary_class
    && old.op_address == new.op_address
    && old.request_address == new.request_address
    && old.reservation == new.reservation
}

pub fn transition_allowed<L, V>(
  load: L,
  verify_pq: V,
  old: &PendingBoundary,
  new: &PendingBoundary,
) -> bool
where
  L: Fn(&Address) -> Option<OperatorResolutionEvidence>,
  V: Fn(PqSigAlg, &Address, &Address, &[u8]) -> bool,
{
  if old == new {
    return true;
  }
  if !same_intent(old, new)
    || !provider_id_monotone(
      old.provider_request_id.as_deref(),
      new.provider_request_id.as_deref(),
    )
  {
    return false;
  }
  match (old.dispatch_state, new.dispatch_state) {
    (DispatchState::Prepared, DispatchState::Dispatched { .. }) => true,
    (DispatchState::Prepared, DispatchState::ResponseRecorded { .. }) => {
      old.boundary_class == BoundaryClass::Human
    },
    (DispatchState::Dispatched { .. }, DispatchState::ResponseRecorded { .. })
    | (DispatchState::Dispatched { .. }, DispatchState::OutcomeUnknown { .. }) => true,
    (
      DispatchState::OutcomeUnknown { .. },
      DispatchState::Resolved { resolution_addr },
    ) => load(&resolution_addr)
      .is_some_and(|res| res.verify(&verify_pq, &old.effect_id)),
    (
      DispatchState::Resolved { resolution_addr },
      DispatchState::Dispatched { .. },
    ) => load(&resolution_addr).is_some_and(|res| {
      res.verify(&verify_pq, &old.effect_id)
        && matches!(res.decision, OperatorDecision::RetryAuthorized { .. })
    }),
    _ => false,
  }
}

pub fn recovery_action<L, V>(
  load: L,
  verify_pq: V,
  capability: RecoveryCapability,
  pending: &PendingBoundary,
) -> RecoveryAction
where
  L: Fn(&Address) -> Option<OperatorResolutionEvidence>,
  V: Fn(PqSigAlg, &Address, &Address, &[u8]) -> bool,
{
  match pending.dispatch_state {
    DispatchState::Prepared => RecoveryAction::BeginDispatch,
    DispatchState::Dispatched { .. } => match capability {
      RecoveryCapability::IdempotentByEffectId => RecoveryAction::RetryIdempotent,
      RecoveryCapability::StatusByProviderId => RecoveryAction::QueryStatus,
      RecoveryCapability::None => RecoveryAction::MarkOutcomeUnknown,
    },
    DispatchState::ResponseRecorded { .. } => RecoveryAction::ReadyToFinalize,
    DispatchState::OutcomeUnknown { .. } => RecoveryAction::AwaitOperator,
    DispatchState::Resolved { resolution_addr } => {
      match load(&resolution_addr)
        .filter(|res| res.verify(&verify_pq, &pending.effect_id))
      {
        Some(res) => match res.decision {
          OperatorDecision::Confirm { .. } | OperatorDecision::Abandon { .. } => {
            RecoveryAction::ReadyToFinalize
          },
          OperatorDecision::RetryAuthorized { .. } => {
            RecoveryAction::RetryAuthorized
          },
        },
        None => RecoveryAction::AwaitOperator,
      }
    },
  }
}

pub fn final_boundary<L, V>(
  load: L,
  verify_pq: V,
  pending: &PendingBoundary,
) -> Option<FinalBoundary>
where
  L: Fn(&Address) -> Option<OperatorResolutionEvidence>,
  V: Fn(PqSigAlg, &Address, &Address, &[u8]) -> bool,
{
  match pending.dispatch_state {
    DispatchState::ResponseRecorded { response_addr, evidence_addr } => {
      Some(FinalBoundary::Resolved {
        boundary_class: pending.boundary_class,
        op_addr: pending.op_address,
        response_addr,
        evidence_addr,
      })
    },
    DispatchState::Resolved { resolution_addr } => {
      let res = load(&resolution_addr)
        .filter(|r| r.verify(&verify_pq, &pending.effect_id))?;
      match res.decision {
        OperatorDecision::Confirm { response_addr, evidence_addr } => {
          Some(FinalBoundary::Resolved {
            boundary_class: pending.boundary_class,
            op_addr: pending.op_address,
            response_addr,
            evidence_addr,
          })
        },
        OperatorDecision::Abandon { .. } => Some(FinalBoundary::Abandoned {
          boundary_class: pending.boundary_class,
          op_addr: pending.op_address,
          resolution_addr,
        }),
        OperatorDecision::RetryAuthorized { .. } => None,
      }
    },
    _ => None,
  }
}

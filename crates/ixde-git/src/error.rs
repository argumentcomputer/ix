use ix_common::address::Address;
use ix_common::b2m16::B2m16Error;
use ix_common::store::StoreError;
use thiserror::Error;

use crate::oid::GitOid;

/// Result alias for `ixde-git` operations.
pub type Result<T> = std::result::Result<T, IxGitError>;

/// Errors produced by the `IxDE 0.7` Hybrid 3B Git bridge (`refs/ix/*`).
#[derive(Debug, Error)]
pub enum IxGitError {
  /// Repository uses an unrecognized Git object format.
  #[error("unsupported Git object format `{found}`; {hint}")]
  UnsupportedObjectFormat { found: String, hint: String },

  /// Content hash (`64 B` `B2M16`) verification failed when reading or validating an object.
  #[error(
    "B2M16 integrity mismatch for {address}: expected {expected}, got {actual}",
    address = address.hex()
  )]
  IntegrityMismatch { address: Address, expected: String, actual: String },

  /// Incremental `16 KiB` `B2M16` (`E9 08`) outboard or chunk verification failed.
  #[error(
    "B2M16 streaming verification failed for {address} at chunk #{chunk_index}: {reason}",
    address = address.hex()
  )]
  B2m16VerificationFailed { address: Address, chunk_index: u64, reason: String },

  /// A `152 B` `E9 03` `IXPT v1.0` pointer record failed canonical decoding or validation.
  #[error("invalid IXPT v1.0 pointer record: {reason}")]
  InvalidPointer { reason: String },

  /// Canonical binary `IxON v6` / `TagRegistry` wire decoding failed.
  #[error("invalid binary wire record: {reason}")]
  WireFormat { reason: String },

  /// Requested `64 B` `B2M16` address was not found in `refs/ix/store/v1.0/objects`.
  #[error("object not found: {}", .0.hex())]
  ObjectNotFound(Address),

  /// Compare-and-swap ref update observed a different current target.
  #[error(
    "ref CAS conflict on `{ref_name}`: expected {expected:?}, found {actual:?}"
  )]
  RefConflict {
    ref_name: String,
    expected: Option<GitOid>,
    actual: Option<GitOid>,
  },

  /// Optimistic CAS loop exhausted its maximum retry budget.
  #[error("CAS contention exhausted after {attempts} attempts")]
  Contention { attempts: usize },

  /// Git reference name failed strict syntax validation.
  #[error("invalid Git ref name `{ref_name}`: {reason}")]
  InvalidRefName { ref_name: String, reason: String },

  /// Lane name failed `[a-z0-9][a-z0-9._/-]*` validation.
  #[error("invalid lane name `{lane}`: {reason}")]
  InvalidLaneName { lane: String, reason: String },

  /// Namespace identifier (page ID, session ID, path) failed validation.
  #[error("invalid {kind} `{value}`: {reason}")]
  InvalidIdentifier { kind: &'static str, value: String, reason: String },

  /// Closing a proof-gated issue failed because a required witness is missing
  /// or failed verification.
  #[error(
    "proof witness required to close issue {}: {reason}",
    issue_id.hex()
  )]
  ProofWitnessRequired { issue_id: Address, reason: String },

  /// Repository on-disk structure or tree invariants were violated.
  #[error("corrupt repository state: {reason}")]
  CorruptRepository { reason: String },

  /// Underlying `IxStore v10` (`DualStore`) error.
  #[error("IxStore v10 error: {0}")]
  Store(#[from] StoreError),

  /// Underlying `B2M16` error.
  #[error("B2M16 error: {0}")]
  B2m16(#[from] B2m16Error),

  /// Underlying Git / `gix` error.
  #[error("git error: {0}")]
  Git(String),

  /// Filesystem I/O error.
  #[error("I/O error: {0}")]
  Io(#[from] std::io::Error),
}

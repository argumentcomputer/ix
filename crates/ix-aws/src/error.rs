//! Structured error types for `crates/ix-aws`.

use thiserror::Error;

/// Unified fail-closed error type for `ix-aws` codecs, policy gates, SigV4,
/// disk WAL, and AWS API actuation.
#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum IxAwsError {
  #[error("wire format error: {0}")]
  Wire(String),

  #[error("CUE policy lattice conflict (⊥): unified org ⊓ project ⊓ agent policy is unsatisfiable")]
  PolicyLatticeConflict,

  #[error("Cedar policy denied request: {}", reasons.join(", "))]
  CedarDenied { reasons: Vec<String> },

  #[error("missing pinned SKU pricing for region={region}, family={family}")]
  MissingSkuPricing { region: String, family: String },

  #[error("budget exhausted: required {required} cents, available {available} cents")]
  BudgetExhausted { required: u64, available: u64 },

  #[error("guardrail receipt check failed: {0}")]
  GuardrailViolation(String),

  #[error("WAL I/O error: {0}")]
  WalIo(String),

  #[error("invalid E0 PendingBoundary transition: {0}")]
  InvalidBoundaryTransition(String),

  #[error("SigV4 error: {0}")]
  SigV4(String),

  #[error("HTTP/TLS transport error: {0}")]
  Transport(String),

  #[error("live AWS endpoint blocked by safety guard: {0}")]
  LiveAwsEndpointBlocked(String),

  #[error("AWS API error ({status}) {code}: {message}")]
  AwsApi { status: u16, code: String, message: String },

  #[error("EC2 DryRun=true IAM preflight failed ({code}): {message}")]
  DryRunPreflightFailed { code: String, message: String },

  #[error("EC2 IdempotentParameterMismatch for ClientToken {client_token}")]
  IdempotentParameterMismatch { client_token: String },

  #[error("EC2 fleet sweep found no capacity: {summary}")]
  NoCapacity { summary: String },

  #[error("EC2 fleet sweep exhausted vCPU quota across all regions: {summary}")]
  QuotaExhausted { summary: String },

  #[error("S3 412 Precondition Failed for key {key}")]
  S3PreconditionFailed412 { key: String, existing_etag: Option<String> },

  #[error("S3 B2M16 integrity mismatch for key {key}: expected {expected}, got {actual}")]
  S3IntegrityMismatch { key: String, expected: String, actual: String },

  #[error("XML decode error at outer AWS boundary: {0}")]
  XmlDecode(String),

  #[error("CostExplorer response decode error at outer AWS boundary: {0}")]
  CostExplorerDecode(String),

  #[error("invalid input: {0}")]
  InvalidInput(String),
}

pub type Result<T> = std::result::Result<T, IxAwsError>;

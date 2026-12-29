//! `ix-aws`: Minimal audited AWS SigV4 actuator, canonical `E9 1F..23` wire codecs,
//! Cedar/CUE policy mirror, live 60 s-min EC2 / continuous-stopped EBS billing,
//! and crash-safe E0 `PendingBoundary` disk WAL for **IxDE 0.7 Gate G5b**.
//!
//! Design invariants:
//! - **Zero heavy AWS SDK bloat**: pure-Rust AWS SigV4 (`sha2` + `base64`) +
//!   minimal sync HTTP/1.1 + `rustls` transport over ~10 audited operations.
//! - **Zero JSON** in `IxDE` wire formats, disk persistence, or CLI output:
//!   outer AWS XML/JSON responses are decoded strictly at the HTTP adapter boundary
//!   into canonical binary `E9 1F..23` `IxON v6` wire structs matching
//!   `IxDE/IxDE/Infra/Spec.lean` & `IxDE/IxDE/AgentM/Wire.lean` byte-for-byte.
//! - **Zero live AWS calls in tests**: verified against both in-process
//!   fault-injecting [`mock_aws::MockAwsTransport`] and loopback
//!   [`mock_aws::LocalMockAwsHttpServer`].

pub mod actuator;
pub mod billing;
pub mod ce_decode;
pub mod error;
pub mod mock_aws;
pub mod policy;
pub mod sigv4;
pub mod transport;
pub mod wal;
pub mod wire;
pub mod xml;

pub use actuator::{
  CapacityReservationOutcome, CapacityReservationRequest, CreateFleetOutcome,
  Ec2InstanceInfo, EndpointOverride, FleetOverride, InstanceOffering, InstanceQuery,
  IxAwsActuator, S3Precondition, S3PutOutcome, SubnetInfo, UndoAction,
};
pub use billing::{
  LiveBurnTicker, TrackedInstance, TrackedInstanceState, TrackedReservation,
  aws_live_tick_billing, ebs_stopped_cents, ec2_running_cents, worst_case_fleet_cents,
};
pub use error::{IxAwsError, Result};
pub use policy::{
  CanonStringSet, CedarCond, CedarDecision, CedarEffect, CedarRule, CostBoundOutcome,
  DomainSet, IamStatement, InfraAuthRequest, InfraPhase, PolicyConstraint,
  PolicyLattice, SynthesizedIamPolicy, cedar_eval, check_storage_policy,
  cost_bound_fleet, default_ixde_cedar_policy, synthesize_minimal_iam,
};
pub use sigv4::{AwsCredentials, UtcTimestamp, hmac_sha256, sha256, sha256_base64, sha256_hex};
pub use transport::{AwsTransport, HttpAwsTransport, HttpMethod, HttpRequest, HttpResponse, HttpScheme};
pub use wal::DiskWal;
pub use wire::{
  AWS_CLIENT_TOKEN_TTL_SEC, AccessMode, BudgetAccount, COST_DRIFT_FLAG_BPS, ControlOp,
  DeletionPolicy, EbsVolumeSpec, GuardrailReceiptV2, InfraCostPolicy, InfraFleetSpec,
  InfraReceipt, InfraStorageSpec, InfraWalEntry, InfraWalPhase, Meter, RevertableSpec,
  SkuPriceEntry, SkuSnapshot, derive_client_token, rollback_saga,
};

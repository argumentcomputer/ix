//! Minimal audited AWS actuator (~10 ops) over [`AwsTransport`] + pure-Rust
//! SigV4 + crash-safe `E9 23` [`DiskWal`] + Cedar/CUE policy gates + `Stop`-lane
//! bypass.
//!
//! Audited operations:
//! 1. `ec2_describe_subnets` & `ec2_describe_instance_type_offerings` (sweep planning)
//! 2. `ec2_dry_run_create_fleet` (`DryRun=true` IAM preflight)
//! 3. `ec2_create_fleet_sweep` (multi-region prioritized sweep with mandatory
//!    64-hex `B2M16` `ClientToken`, mandatory `ixde:*` tags, atomic `E9 23` WAL
//!    write before send, and `< 8 h` + `>= 8 h` crash recovery with 0 duplicates)
//! 4. `ec2_describe_instances` (by `tag:ixde:LeaseId`, `client-token`, or `instance-id`)
//! 5. `ec2_start_instance` / `ec2_stop_instance` / `ec2_terminate_instance` / `ec2_resize_instance`
//!    (`Stop`/`Terminate` routed through reserved `Stop` lane even at `0` budget!)
//! 6. `ec2_create_capacity_reservation` / `ec2_cancel_capacity_reservation` (deterministic `ClientToken`)
//! 7. `s3_cas_put` / `s3_cas_get` (`IxStore v10` `64 B` `B2M16` CAS with `If-None-Match: *` /
//!    `If-Match`, `x-amz-checksum-sha256`, and fail-closed `B2M16 == addr` re-verification)
//! 8. `ce_get_cost_and_usage` (`CostExplorer` reconciliation emitting canonical binary
//!    `E9 22` `InfraReceipt` flagging >5% drift vs `12-D Meter`)

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use ix_common::address::Address;

use crate::ce_decode::{decode_cost_explorer_total_cents, encode_cost_explorer_request};
use crate::error::{IxAwsError, Result};
use crate::policy::{PolicyLattice, check_storage_policy, cost_bound_fleet};
use crate::sigv4::{
  AwsCredentials, UtcTimestamp, aws_uri_encode, sha256_base64, sign_request,
};
use crate::transport::{AwsTransport, HttpMethod, HttpRequest, HttpResponse, HttpScheme};
use crate::wal::DiskWal;
use crate::wire::{
  BudgetAccount, ControlOp, GuardrailReceiptV2, InfraCostPolicy, InfraFleetSpec,
  InfraReceipt, InfraStorageSpec, InfraWalEntry, InfraWalPhase, Meter,
  RevertableSpec, derive_client_token, rollback_saga,
};
use crate::xml::{all_tag_bodies, body_as_xml_str, first_tag_body, first_tag_text, parse_aws_error_xml};

const EC2_API_VERSION: &str = "2016-11-15";

const THROTTLE_CODES: &[&str] = &[
  "RequestLimitExceeded",
  "Throttling",
  "ThrottlingException",
];
const QUOTA_CODES: &[&str] = &["VcpuLimitExceeded", "InstanceLimitExceeded"];
const CAPACITY_CODES: &[&str] = &["InsufficientInstanceCapacity"];

/// Custom endpoint override for local loopback mock HTTP/SigV4 testing or
/// private AWS VPC endpoints.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EndpointOverride {
  pub scheme: HttpScheme,
  pub host: String,
  pub port: Option<u16>,
}

impl EndpointOverride {
  #[must_use]
  pub fn localhost_http(port: u16) -> Self {
    Self {
      scheme: HttpScheme::Http,
      host: "127.0.0.1".into(),
      port: Some(port),
    }
  }
}

/// Clock source returning Unix epoch seconds (injectable for deterministic tests).
pub type ClockFn = Arc<dyn Fn() -> u64 + Send + Sync>;

/// Default wall-clock provider.
#[must_use]
pub fn system_clock() -> ClockFn {
  Arc::new(|| {
    std::time::SystemTime::now()
      .duration_since(std::time::UNIX_EPOCH)
      .map_or(0, |d| d.as_secs())
  })
}

/// One default subnet `(subnet_id, availability_zone)` returned by `DescribeSubnets`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubnetInfo {
  pub subnet_id: String,
  pub availability_zone: String,
}

/// One `(instance_type, availability_zone)` offering returned by `DescribeInstanceTypeOfferings`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstanceOffering {
  pub instance_type: String,
  pub availability_zone: String,
}

/// One `(instance_type, subnet_id, priority, availability_zone)` cell of a prioritized
/// EC2 `CreateFleet` request (matching `terraform-server/benchcli/aws.py`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FleetOverride {
  pub instance_type: String,
  pub subnet_id: String,
  pub priority: usize,
  pub availability_zone: String,
}

/// Build prioritized overrides for every candidate type in every default subnet
/// whose AZ offers that instance type. Priority is the type's position in `types`.
#[must_use]
pub fn build_fleet_overrides(
  types: &[String],
  subnets: &[SubnetInfo],
  offerings: &[InstanceOffering],
) -> Vec<FleetOverride> {
  let offered_set: BTreeSet<(&str, &str)> = offerings
    .iter()
    .map(|o| (o.instance_type.as_str(), o.availability_zone.as_str()))
    .collect();
  let mut out = Vec::new();
  for (priority, itype) in types.iter().enumerate() {
    for subnet in subnets {
      if offered_set.contains(&(itype.as_str(), subnet.availability_zone.as_str())) {
        out.push(FleetOverride {
          instance_type: itype.clone(),
          subnet_id: subnet.subnet_id.clone(),
          priority,
          availability_zone: subnet.availability_zone.clone(),
        });
      }
    }
  }
  out
}

/// Per-region sweep classification matching `terraform-server/benchcli/aws.py`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SweepRegionOutcome {
  Miss,
  Throttled,
  Exhausted,
}

/// One EC2 fleet item error decoded from `<errorSet><item>...</item></errorSet>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FleetItemError {
  pub error_code: String,
  pub error_message: String,
  pub instance_type: Option<String>,
  pub subnet_id: Option<String>,
}

/// Classify a launch-less `CreateFleet` error set.
#[must_use]
pub fn classify_fleet_errors(errors: &[FleetItemError]) -> SweepRegionOutcome {
  let codes: BTreeSet<&str> = errors.iter().map(|e| e.error_code.as_str()).collect();
  if codes.iter().any(|c| THROTTLE_CODES.contains(c)) {
    return SweepRegionOutcome::Throttled;
  }
  if !codes.is_empty() && codes.iter().all(|c| QUOTA_CODES.contains(c)) {
    return SweepRegionOutcome::Exhausted;
  }
  SweepRegionOutcome::Miss
}

/// Summarize launch-less fleet errors concisely by region & AZ.
#[must_use]
pub fn summarize_fleet_errors(
  region: &str,
  errors: &[FleetItemError],
  overrides: &[FleetOverride],
) -> Vec<String> {
  let az_of: BTreeMap<&str, &str> = overrides
    .iter()
    .map(|o| (o.subnet_id.as_str(), o.availability_zone.as_str()))
    .collect();
  let mut misses: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
  let mut other = Vec::new();
  for err in errors {
    let itype = err.instance_type.as_deref().unwrap_or("-");
    let az = err
      .subnet_id
      .as_deref()
      .and_then(|s| az_of.get(s).copied())
      .unwrap_or("-");
    if CAPACITY_CODES.contains(&err.error_code.as_str()) {
      misses.entry(itype).or_default().insert(az);
    } else {
      other.push(format!(
        "aws {region} {itype} {az}: {}: {}",
        err.error_code, err.error_message
      ));
    }
  }
  let mut lines = Vec::new();
  if !misses.is_empty() {
    let parts: Vec<String> = misses
      .into_iter()
      .map(|(t, zs)| {
        let joined = zs.into_iter().collect::<Vec<_>>().join(", ");
        format!("{t} in {joined}")
      })
      .collect();
    lines.push(format!("aws {region}: no capacity for {}", parts.join("; ")));
  }
  lines.extend(other);
  lines
}

/// Filter selector for `ec2_describe_instances`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InstanceQuery {
  ByLeaseId(String),
  ByClientToken(String),
  ByInstanceIds(Vec<String>),
}

/// Decoded EC2 instance metadata (strictly binary/typed Rust — zero JSON).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ec2InstanceInfo {
  pub instance_id: String,
  pub state: String,
  pub instance_type: String,
  pub availability_zone: String,
  pub client_token: Option<String>,
  pub capacity_reservation_id: Option<String>,
  pub tags: BTreeMap<String, String>,
}

impl Ec2InstanceInfo {
  #[must_use]
  pub fn is_live(&self) -> bool {
    !matches!(self.state.as_str(), "terminated" | "shutting-down")
  }
}

/// Result of a crash-safe `ec2_create_fleet_sweep`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CreateFleetOutcome {
  pub region: String,
  pub instance_id: String,
  pub was_idempotent_replay: bool,
  pub client_token: String,
  pub wal_entry: InfraWalEntry,
  pub guardrail: GuardrailReceiptV2,
  pub updated_account: BudgetAccount,
  pub worst_case_cents: u64,
}

/// Parameters for creating an EC2 Capacity Reservation with deterministic `ClientToken`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapacityReservationRequest {
  pub region: String,
  pub availability_zone: String,
  pub instance_type: String,
  pub instance_count: u64,
  pub lease_id: String,
  pub duration_seconds: u64,
  pub max_cost_cents: u64,
  pub intent_hash: Address,
}

/// Result of creating an EC2 Capacity Reservation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapacityReservationOutcome {
  pub reservation_id: String,
  pub client_token: String,
  pub end_date_rfc3339: String,
}

/// Native S3 conditional-write precondition (zero DynamoDB!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum S3Precondition {
  /// `If-None-Match: *` — immutable CAS write; fails with HTTP `412` if object exists.
  IfNoneMatchStar,
  /// `If-Match: <etag>` — optimistic CAS update matching exact ETag.
  IfMatch(String),
}

/// Result of `s3_cas_put`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum S3PutOutcome {
  Stored { key: String, addr: Address, etag: String, sha256_b64: String },
  PreconditionFailed412 { key: String, existing_etag: Option<String> },
}

/// Action type for `RevertableSpec` rollback sagas.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UndoAction {
  TerminateInstance { region: String, instance_id: String },
  StopInstance { region: String, instance_id: String },
  CancelCapacityReservation { region: String, reservation_id: String },
}

/// Minimal audited IxDE AWS actuator wrapping an [`AwsTransport`], pure-Rust
/// SigV4 signer, crash-safe `E9 23` [`DiskWal`], and injectable UTC clock.
pub struct IxAwsActuator<T: AwsTransport> {
  transport: T,
  creds: AwsCredentials,
  endpoint_override: Option<EndpointOverride>,
  wal: DiskWal,
  clock: ClockFn,
}

impl<T: AwsTransport> IxAwsActuator<T> {
  #[must_use]
  pub fn new(
    transport: T,
    creds: AwsCredentials,
    wal: DiskWal,
    endpoint_override: Option<EndpointOverride>,
    clock: ClockFn,
  ) -> Self {
    Self { transport, creds, endpoint_override, wal, clock }
  }

  #[must_use]
  pub fn transport(&self) -> &T {
    &self.transport
  }

  #[must_use]
  pub fn wal(&self) -> &DiskWal {
    &self.wal
  }

  #[must_use]
  pub fn now_epoch_sec(&self) -> u64 {
    (self.clock)()
  }

  /// Build mandatory `ixde:*` resource tags for every mutating compute resource.
  #[must_use]
  pub fn mandatory_tags(
    spec: &InfraFleetSpec,
    intent_hash: &Address,
    max_cost_cents: u64,
    now_epoch_sec: u64,
  ) -> Vec<(String, String)> {
    let expires_at = UtcTimestamp::from_unix_secs(
      now_epoch_sec.saturating_add(spec.lease_ttl_seconds),
    )
    .rfc3339();
    vec![
      ("Name".into(), spec.name.clone()),
      ("ixde:ManagedBy".into(), "ixde".into()),
      ("ixde:LeaseId".into(), spec.lease_id.clone()),
      ("ixde:IntentHash".into(), intent_hash.hex()),
      ("ixde:ExpiresAt".into(), expires_at),
      ("ixde:MaxCostCents".into(), max_cost_cents.to_string()),
      (
        "ixde:DeletionPolicy".into(),
        spec.deletion_policy.as_tag_str().into(),
      ),
    ]
  }

  // -------------------------------------------------------------------------
  // Low-level SigV4 EC2 / S3 / CostExplorer request builders
  // -------------------------------------------------------------------------

  fn ec2_endpoint(&self, region: &str) -> (HttpScheme, String, Option<u16>) {
    if let Some(ov) = &self.endpoint_override {
      (ov.scheme, ov.host.clone(), ov.port)
    } else {
      (HttpScheme::Https, format!("ec2.{region}.amazonaws.com"), None)
    }
  }

  fn s3_endpoint(&self, bucket: &str, region: &str) -> (HttpScheme, String, Option<u16>, bool) {
    if let Some(ov) = &self.endpoint_override {
      // Path-style addressing against local mock / custom endpoint: `/<bucket>/<key>`
      (ov.scheme, ov.host.clone(), ov.port, true)
    } else {
      (
        HttpScheme::Https,
        format!("{bucket}.s3.{region}.amazonaws.com"),
        None,
        false,
      )
    }
  }

  fn ce_endpoint(&self) -> (HttpScheme, String, Option<u16>) {
    if let Some(ov) = &self.endpoint_override {
      (ov.scheme, ov.host.clone(), ov.port)
    } else {
      (HttpScheme::Https, "ce.us-east-1.amazonaws.com".into(), None)
    }
  }

  fn send_ec2_query(
    &self,
    region: &str,
    action: &str,
    params: &[(String, String)],
  ) -> Result<HttpResponse> {
    let mut form_pairs: Vec<(String, String)> = Vec::with_capacity(params.len() + 2);
    form_pairs.push(("Action".into(), action.into()));
    form_pairs.push(("Version".into(), EC2_API_VERSION.into()));
    form_pairs.extend(params.iter().cloned());

    let encoded_body = form_pairs
      .iter()
      .map(|(k, v)| format!("{}={}", aws_uri_encode(k, true), aws_uri_encode(v, true)))
      .collect::<Vec<_>>()
      .join("&");

    let (scheme, host, port) = self.ec2_endpoint(region);
    let mut req = HttpRequest::new(HttpMethod::Post, scheme, host, port, "/");
    req.set_header(
      "content-type",
      "application/x-www-form-urlencoded; charset=utf-8",
    );
    req.body = encoded_body.into_bytes();

    let ts = UtcTimestamp::from_unix_secs(self.now_epoch_sec());
    sign_request(&mut req, &self.creds, region, "ec2", ts);
    self.transport.execute(&req)
  }

  fn expect_ec2_ok(&self, resp: &HttpResponse) -> Result<()> {
    if (200..300).contains(&resp.status) {
      return Ok(());
    }
    if let Some((code, message)) = parse_aws_error_xml(&resp.body) {
      return Err(IxAwsError::AwsApi { status: resp.status, code, message });
    }
    Err(IxAwsError::AwsApi {
      status: resp.status,
      code: "UnknownError".into(),
      message: String::from_utf8_lossy(&resp.body).into_owned(),
    })
  }

  // -------------------------------------------------------------------------
  // 1. EC2 Discovery (`DescribeSubnets` & `DescribeInstanceTypeOfferings`)
  // -------------------------------------------------------------------------

  pub fn ec2_describe_subnets(&self, region: &str) -> Result<Vec<SubnetInfo>> {
    let params = vec![
      ("Filter.1.Name".into(), "default-for-az".into()),
      ("Filter.1.Value.1".into(), "true".into()),
    ];
    let resp = self.send_ec2_query(region, "DescribeSubnets", &params)?;
    self.expect_ec2_ok(&resp)?;
    let xml = body_as_xml_str(&resp.body)?;
    let set = first_tag_body(xml, "subnetSet").unwrap_or(xml);
    let mut out = Vec::new();
    for item in all_tag_bodies(set, "item") {
      if let (Some(subnet_id), Some(az)) = (
        first_tag_text(item, "subnetId"),
        first_tag_text(item, "availabilityZone"),
      ) {
        out.push(SubnetInfo { subnet_id, availability_zone: az });
      }
    }
    Ok(out)
  }

  pub fn ec2_describe_instance_type_offerings(
    &self,
    region: &str,
    instance_types: &[String],
  ) -> Result<Vec<InstanceOffering>> {
    let mut params = vec![
      ("LocationType".into(), "availability-zone".into()),
      ("Filter.1.Name".into(), "instance-type".into()),
    ];
    for (idx, itype) in instance_types.iter().enumerate() {
      params.push((format!("Filter.1.Value.{}", idx + 1), itype.clone()));
    }
    let resp = self.send_ec2_query(region, "DescribeInstanceTypeOfferings", &params)?;
    self.expect_ec2_ok(&resp)?;
    let xml = body_as_xml_str(&resp.body)?;
    let set = first_tag_body(xml, "instanceTypeOfferingSet").unwrap_or(xml);
    let mut out = Vec::new();
    for item in all_tag_bodies(set, "item") {
      if let (Some(instance_type), Some(az)) = (
        first_tag_text(item, "instanceType"),
        first_tag_text(item, "location"),
      ) {
        out.push(InstanceOffering { instance_type, availability_zone: az });
      }
    }
    Ok(out)
  }

  // -------------------------------------------------------------------------
  // 2. EC2 `DryRun=true` IAM Preflight + Multi-Region `CreateFleet` Sweep
  // -------------------------------------------------------------------------

  #[allow(clippy::too_many_arguments)]
  fn build_create_fleet_params(
    launch_template_name: &str,
    spec: &InfraFleetSpec,
    overrides: &[FleetOverride],
    client_token: &str,
    tags: &[(String, String)],
    dry_run: bool,
  ) -> Vec<(String, String)> {
    let mut params = vec![
      ("Type".into(), "instant".into()),
      ("ClientToken".into(), client_token.to_owned()),
      (
        "LaunchTemplateConfigs.1.LaunchTemplateSpecification.LaunchTemplateName"
          .into(),
        launch_template_name.to_owned(),
      ),
      (
        "LaunchTemplateConfigs.1.LaunchTemplateSpecification.Version".into(),
        "$Default".into(),
      ),
      (
        "TargetCapacitySpecification.TotalTargetCapacity".into(),
        spec.instance_count.to_string(),
      ),
      (
        "TargetCapacitySpecification.DefaultTargetCapacityType".into(),
        if spec.is_spot { "spot" } else { "on-demand" }.into(),
      ),
      (
        "OnDemandOptions.AllocationStrategy".into(),
        "prioritized".into(),
      ),
      (
        "OnDemandOptions.CapacityReservationOptions.UsageStrategy".into(),
        "use-capacity-reservations-first".into(),
      ),
      ("IxdeSpecAddress".into(), spec.address().hex()),
    ];
    if dry_run {
      params.push(("DryRun".into(), "true".into()));
    }
    for (idx, ov) in overrides.iter().enumerate() {
      let n = idx + 1;
      params.push((
        format!("LaunchTemplateConfigs.1.Overrides.{n}.InstanceType"),
        ov.instance_type.clone(),
      ));
      params.push((
        format!("LaunchTemplateConfigs.1.Overrides.{n}.SubnetId"),
        ov.subnet_id.clone(),
      ));
      params.push((
        format!("LaunchTemplateConfigs.1.Overrides.{n}.Priority"),
        format!("{}.0", ov.priority),
      ));
    }
    // Mandatory tags attached to both instance and EBS volume resources.
    for (res_idx, resource_type) in ["instance", "volume"].iter().enumerate() {
      let r = res_idx + 1;
      params.push((
        format!("TagSpecification.{r}.ResourceType"),
        (*resource_type).to_owned(),
      ));
      for (t_idx, (k, v)) in tags.iter().enumerate() {
        let t = t_idx + 1;
        params.push((format!("TagSpecification.{r}.Tag.{t}.Key"), k.clone()));
        params.push((format!("TagSpecification.{r}.Tag.{t}.Value"), v.clone()));
      }
    }
    params
  }

  /// Run `CreateFleet` with `DryRun=true` to verify scoped IAM authorization
  /// before mutating any cloud state. AWS returns HTTP 412 `DryRunOperation`
  /// when IAM authorizes the call.
  pub fn ec2_dry_run_create_fleet(
    &self,
    region: &str,
    launch_template_name: &str,
    spec: &InfraFleetSpec,
    overrides: &[FleetOverride],
    client_token: &str,
    tags: &[(String, String)],
  ) -> Result<()> {
    let params = Self::build_create_fleet_params(
      launch_template_name,
      spec,
      overrides,
      client_token,
      tags,
      true,
    );
    let resp = self.send_ec2_query(region, "CreateFleet", &params)?;
    if let Some((code, message)) = parse_aws_error_xml(&resp.body) {
      if code == "DryRunOperation" {
        return Ok(());
      }
      return Err(IxAwsError::DryRunPreflightFailed { code, message });
    }
    if (200..300).contains(&resp.status) {
      return Ok(());
    }
    Err(IxAwsError::DryRunPreflightFailed {
      code: format!("HTTP_{}", resp.status),
      message: String::from_utf8_lossy(&resp.body).into_owned(),
    })
  }

  /// Crash-safe multi-region prioritized `CreateFleet` sweep:
  /// 1. Enforces `CUE` semilattice policy meet + Cedar + `SkuSnapshot` + `BudgetAccount`
  ///    + `u64` `GuardrailReceiptV2` BEFORE any cloud call.
  /// 2. Checks existing `DiskWal` `E9 23` entry for `spec.lease_id`:
  ///    - Already recorded `InstanceId` -> idempotent adoption.
  ///    - Missing `InstanceId` & `>= 28800 s` (`> 8 h` `ClientToken` expired) ->
  ///      recovers via `DescribeInstances(tag:ixde:LeaseId)` across candidate regions
  ///      with **ZERO duplicate launches**!
  ///    - Missing `InstanceId` & `< 28800 s` -> retries with exact WAL `ClientToken`.
  /// 3. For fresh launches: persists `E9 23` WAL (`Prepared` -> `Dispatched`) via
  ///    atomic fsync+rename BEFORE `CreateFleet`, runs `DryRun=true` IAM preflight,
  ///    and sweeps prioritized regions/AZs with mandatory `ixde:*` tags.
  #[allow(clippy::too_many_arguments)]
  pub fn ec2_create_fleet_sweep(
    &self,
    org_pol: &PolicyLattice,
    proj_pol: &PolicyLattice,
    agent_pol: &PolicyLattice,
    cost_pol: &InfraCostPolicy,
    session_addr: Address,
    plan_addr: Address,
    intent_hash: Address,
    weight_blob_root: Address,
    seq: u64,
    step_idx: u64,
    acct: &BudgetAccount,
    inbox_depth: usize,
    spec: &InfraFleetSpec,
    launch_template_name: &str,
    sweep_regions: &[String],
    candidate_types: &[String],
  ) -> Result<CreateFleetOutcome> {
    // Validate candidate sweep lists against Cedar allowlists before touching AWS.
    let regions_to_try: Vec<String> = if sweep_regions.is_empty() {
      vec![spec.region.clone()]
    } else {
      sweep_regions.to_vec()
    };
    let types_to_try: Vec<String> = if candidate_types.is_empty() {
      vec![spec.instance_family.clone()]
    } else {
      candidate_types.to_vec()
    };
    for r in &regions_to_try {
      if !cost_pol.allowed_regions.iter().any(|allowed| allowed == r) {
        return Err(IxAwsError::CedarDenied {
          reasons: vec![format!("forbid-unapproved-sweep-region:{r}")],
        });
      }
    }
    for t in &types_to_try {
      if !cost_pol.allowed_families.iter().any(|allowed| allowed == t) {
        return Err(IxAwsError::CedarDenied {
          reasons: vec![format!("forbid-unapproved-sweep-family:{t}")],
        });
      }
    }

    // Layer 1 hard gate: PolicyLattice meet + Cedar + SkuSnapshot + BudgetAccount + GuardrailV2.
    let bound = cost_bound_fleet(
      org_pol,
      proj_pol,
      agent_pol,
      cost_pol,
      intent_hash,
      weight_blob_root,
      acct,
      inbox_depth,
      spec,
    )?;

    let now = self.now_epoch_sec();
    let prior_wal = self.wal.read_entry(&spec.lease_id, step_idx)?;

    // Crash recovery path if WAL already exists for (lease_id, step_idx).
    let (client_token, base_wal) = if let Some(w) = prior_wal {
      if let Some(iid) = w.instance_id.clone() {
        let adopted_wal = InfraWalEntry {
          phase: InfraWalPhase::Adopted(iid.clone()),
          ..w
        };
        let _ = self.wal.write_entry(&adopted_wal);
        return Ok(CreateFleetOutcome {
          region: spec.region.clone(),
          instance_id: iid,
          was_idempotent_replay: true,
          client_token: adopted_wal.client_token.clone(),
          wal_entry: adopted_wal,
          guardrail: bound.guardrail,
          updated_account: bound.updated_account,
          worst_case_cents: bound.worst_case_cents,
        });
      }
      // Crashed mid-CreateFleet before InstanceId was recorded!
      if w.is_client_token_expired(now) {
        // > 8 h ClientToken expired: MUST recover via tag:ixde:LeaseId across regions!
        for region in &regions_to_try {
          let found =
            self.ec2_describe_instances(region, &InstanceQuery::ByLeaseId(w.lease_id.clone()))?;
          if let Some(live) = found.into_iter().find(Ec2InstanceInfo::is_live) {
            let adopted_wal = InfraWalEntry {
              instance_id: Some(live.instance_id.clone()),
              phase: InfraWalPhase::Adopted(live.instance_id.clone()),
              ..w
            };
            self.wal.write_entry(&adopted_wal)?;
            return Ok(CreateFleetOutcome {
              region: region.clone(),
              instance_id: live.instance_id,
              was_idempotent_replay: true,
              client_token: adopted_wal.client_token.clone(),
              wal_entry: adopted_wal,
              guardrail: bound.guardrail,
              updated_account: bound.updated_account,
              worst_case_cents: bound.worst_case_cents,
            });
          }
        }
      }
      (w.client_token.clone(), w)
    } else {
      // Fresh launch: write Prepared -> Dispatched WAL atomically BEFORE AWS call!
      let tok = derive_client_token(&session_addr, seq, step_idx, &spec.address());
      let w_prep = InfraWalEntry {
        plan_addr,
        step_idx,
        client_token: tok.clone(),
        lease_id: spec.lease_id.clone(),
        spec_addr: spec.address(),
        instance_id: None,
        created_epoch_sec: now,
        phase: InfraWalPhase::Prepared,
      };
      self.wal.write_entry(&w_prep)?;
      let w_disp = InfraWalEntry { phase: InfraWalPhase::Dispatched, ..w_prep };
      self.wal.write_entry(&w_disp)?;
      (tok, w_disp)
    };

    let tags = Self::mandatory_tags(spec, &intent_hash, bound.worst_case_cents, now);

    // Plan prioritized overrides per region (drops regions offering none of candidate_types).
    let mut planned: Vec<(String, Vec<FleetOverride>)> = Vec::new();
    for region in &regions_to_try {
      let subnets = self.ec2_describe_subnets(region)?;
      let offerings = self.ec2_describe_instance_type_offerings(region, &types_to_try)?;
      let overrides = build_fleet_overrides(&types_to_try, &subnets, &offerings);
      if !overrides.is_empty() {
        planned.push((region.clone(), overrides));
      }
    }
    if planned.is_empty() {
      let unk = InfraWalEntry { phase: InfraWalPhase::OutcomeUnknown, ..base_wal };
      let _ = self.wal.write_entry(&unk);
      return Err(IxAwsError::NoCapacity {
        summary: format!(
          "none of {:?} offered in any default subnet across {:?}",
          types_to_try, regions_to_try
        ),
      });
    }

    let mut region_summaries = Vec::new();
    let mut quota_exhausted_regions = 0usize;
    let total_planned = planned.len();

    for (region, overrides) in &planned {
      // Mandatory DryRun=true IAM preflight BEFORE actual CreateFleet!
      self.ec2_dry_run_create_fleet(
        region,
        launch_template_name,
        spec,
        overrides,
        &client_token,
        &tags,
      )?;

      let params = Self::build_create_fleet_params(
        launch_template_name,
        spec,
        overrides,
        &client_token,
        &tags,
        false,
      );
      let resp = match self.send_ec2_query(region, "CreateFleet", &params) {
        Ok(r) => r,
        Err(e) => {
          // Leave WAL in Dispatched (with instance_id = None) so crash recovery
          // adopts any launched box on retry (< 8h or >= 8h!).
          return Err(e);
        },
      };

      if !(200..300).contains(&resp.status) {
        if let Some((code, message)) = parse_aws_error_xml(&resp.body) {
          if code == "IdempotentParameterMismatch" {
            let unk = InfraWalEntry { phase: InfraWalPhase::OutcomeUnknown, ..base_wal };
            let _ = self.wal.write_entry(&unk);
            return Err(IxAwsError::IdempotentParameterMismatch { client_token });
          }
          if THROTTLE_CODES.contains(&code.as_str()) {
            region_summaries.push(format!("aws {region}: throttled ({code}): {message}"));
            continue;
          }
          if QUOTA_CODES.contains(&code.as_str()) {
            quota_exhausted_regions += 1;
            region_summaries.push(format!("aws {region}: quota exhausted ({code}): {message}"));
            continue;
          }
          let unk = InfraWalEntry { phase: InfraWalPhase::OutcomeUnknown, ..base_wal };
          let _ = self.wal.write_entry(&unk);
          return Err(IxAwsError::AwsApi { status: resp.status, code, message });
        }
        return Err(IxAwsError::AwsApi {
          status: resp.status,
          code: "CreateFleetHttpError".into(),
          message: String::from_utf8_lossy(&resp.body).into_owned(),
        });
      }

      let xml = body_as_xml_str(&resp.body)?;
      let replay_flag = resp
        .header("x-ixde-idempotent-replay")
        .is_some_and(|v| v == "true")
        || first_tag_text(xml, "ixdeIdempotentReplay").as_deref() == Some("true");

      // Parse `<fleetInstanceSet><item><instanceIds><item>i-...</item></instanceIds>`
      let mut launched_id: Option<String> = None;
      if let Some(inst_set) = first_tag_body(xml, "fleetInstanceSet") {
        for item in all_tag_bodies(inst_set, "item") {
          if let Some(ids) = first_tag_body(item, "instanceIds")
            && let Some(id_item) = first_tag_text(ids, "item")
            && !id_item.is_empty()
          {
            launched_id = Some(id_item);
            break;
          }
        }
      }
      if let Some(iid) = launched_id {
        let adopted_wal = InfraWalEntry {
          instance_id: Some(iid.clone()),
          phase: InfraWalPhase::Adopted(iid.clone()),
          ..base_wal
        };
        self.wal.write_entry(&adopted_wal)?;
        return Ok(CreateFleetOutcome {
          region: region.clone(),
          instance_id: iid,
          was_idempotent_replay: replay_flag,
          client_token,
          wal_entry: adopted_wal,
          guardrail: bound.guardrail,
          updated_account: bound.updated_account,
          worst_case_cents: bound.worst_case_cents,
        });
      }

      // Launch-less 200 response with per-AZ `<errorSet>`.
      let mut fleet_errors = Vec::new();
      if let Some(err_set) = first_tag_body(xml, "errorSet") {
        for item in all_tag_bodies(err_set, "item") {
          let error_code =
            first_tag_text(item, "errorCode").unwrap_or_else(|| "unknown".into());
          let error_message = first_tag_text(item, "errorMessage").unwrap_or_default();
          let instance_type = first_tag_text(item, "instanceType");
          let subnet_id = first_tag_text(item, "subnetId");
          fleet_errors.push(FleetItemError {
            error_code,
            error_message,
            instance_type,
            subnet_id,
          });
        }
      }
      region_summaries.extend(summarize_fleet_errors(region, &fleet_errors, overrides));
      if classify_fleet_errors(&fleet_errors) == SweepRegionOutcome::Exhausted {
        quota_exhausted_regions += 1;
      }
    }

    let unk = InfraWalEntry { phase: InfraWalPhase::OutcomeUnknown, ..base_wal };
    let _ = self.wal.write_entry(&unk);
    let summary = region_summaries.join("; ");
    if quota_exhausted_regions == total_planned {
      Err(IxAwsError::QuotaExhausted { summary })
    } else {
      Err(IxAwsError::NoCapacity { summary })
    }
  }

  // -------------------------------------------------------------------------
  // 3. EC2 `DescribeInstances` (by `tag:ixde:LeaseId` / `client-token` / `instance-id`)
  // -------------------------------------------------------------------------

  pub fn ec2_describe_instances(
    &self,
    region: &str,
    query: &InstanceQuery,
  ) -> Result<Vec<Ec2InstanceInfo>> {
    let mut params = Vec::new();
    match query {
      InstanceQuery::ByLeaseId(lease_id) => {
        params.push(("Filter.1.Name".into(), "tag:ixde:LeaseId".into()));
        params.push(("Filter.1.Value.1".into(), lease_id.clone()));
      },
      InstanceQuery::ByClientToken(tok) => {
        params.push(("Filter.1.Name".into(), "client-token".into()));
        params.push(("Filter.1.Value.1".into(), tok.clone()));
      },
      InstanceQuery::ByInstanceIds(ids) => {
        for (idx, id) in ids.iter().enumerate() {
          params.push((format!("InstanceId.{}", idx + 1), id.clone()));
        }
      },
    }
    let resp = self.send_ec2_query(region, "DescribeInstances", &params)?;
    self.expect_ec2_ok(&resp)?;
    let xml = body_as_xml_str(&resp.body)?;
    let mut out = Vec::new();
    for inst_set in all_tag_bodies(xml, "instancesSet") {
      for item in all_tag_bodies(inst_set, "item") {
        let Some(instance_id) = first_tag_text(item, "instanceId") else {
          continue;
        };
        let state = first_tag_body(item, "instanceState")
          .and_then(|s| first_tag_text(s, "name"))
          .unwrap_or_else(|| "unknown".into());
        let instance_type = first_tag_text(item, "instanceType").unwrap_or_default();
        let availability_zone = first_tag_body(item, "placement")
          .and_then(|p| first_tag_text(p, "availabilityZone"))
          .unwrap_or_default();
        let client_token = first_tag_text(item, "clientToken").filter(|s| !s.is_empty());
        let capacity_reservation_id =
          first_tag_text(item, "capacityReservationId").filter(|s| !s.is_empty());
        let mut tags = BTreeMap::new();
        if let Some(tag_set) = first_tag_body(item, "tagSet") {
          for t_item in all_tag_bodies(tag_set, "item") {
            if let (Some(k), Some(v)) =
              (first_tag_text(t_item, "key"), first_tag_text(t_item, "value"))
            {
              tags.insert(k, v);
            }
          }
        }
        out.push(Ec2InstanceInfo {
          instance_id,
          state,
          instance_type,
          availability_zone,
          client_token,
          capacity_reservation_id,
          tags,
        });
      }
    }
    Ok(out)
  }

  // -------------------------------------------------------------------------
  // 4. EC2 Start / Stop / Terminate / Resize (`Stop`-lane bypass!)
  // -------------------------------------------------------------------------

  /// Start a stopped EC2 instance (ordinary budgeted operation).
  pub fn ec2_start_instance(
    &self,
    region: &str,
    instance_id: &str,
    acct: &BudgetAccount,
    inbox_depth: usize,
    estimated_cents: u64,
  ) -> Result<(BudgetAccount, String)> {
    let meter = Meter::cloud_only(estimated_cents, 1);
    if !acct.admit_control_op(inbox_depth, ControlOp::OrdinaryWork(meter)) {
      return Err(IxAwsError::BudgetExhausted {
        required: estimated_cents,
        available: acct.remaining_cloud_cents(),
      });
    }
    let next_acct = acct.reserve(&meter).ok_or(IxAwsError::BudgetExhausted {
      required: estimated_cents,
      available: acct.remaining_cloud_cents(),
    })?;
    let resp = self.send_ec2_query(
      region,
      "StartInstances",
      &[("InstanceId.1".into(), instance_id.to_owned())],
    )?;
    self.expect_ec2_ok(&resp)?;
    let xml = body_as_xml_str(&resp.body)?;
    let state = first_tag_body(xml, "currentState")
      .and_then(|s| first_tag_text(s, "name"))
      .unwrap_or_else(|| "pending".into());
    Ok((next_acct, state))
  }

  /// Stop a running EC2 instance via the **reserved `Stop` lane** — succeeds
  /// even at `0` remaining `cloud_cents` budget and arbitrary inbox flood!
  pub fn ec2_stop_instance(
    &self,
    region: &str,
    instance_id: &str,
    acct: &BudgetAccount,
    inbox_depth: usize,
  ) -> Result<(BudgetAccount, String)> {
    debug_assert!(acct.admit_control_op(inbox_depth, ControlOp::Stop));
    let resp = self.send_ec2_query(
      region,
      "StopInstances",
      &[("InstanceId.1".into(), instance_id.to_owned())],
    )?;
    self.expect_ec2_ok(&resp)?;
    let xml = body_as_xml_str(&resp.body)?;
    let state = first_tag_body(xml, "currentState")
      .and_then(|s| first_tag_text(s, "name"))
      .unwrap_or_else(|| "stopping".into());
    Ok((acct.apply_stop(), state))
  }

  /// Terminate an EC2 instance via the **reserved `Stop` lane** — NEVER blocked
  /// by exhausted cloud budget or inbox flood!
  pub fn ec2_terminate_instance(
    &self,
    region: &str,
    instance_id: &str,
    acct: &BudgetAccount,
    inbox_depth: usize,
  ) -> Result<(BudgetAccount, String)> {
    debug_assert!(acct.admit_control_op(inbox_depth, ControlOp::EmergencyTerminateInfra));
    let resp = self.send_ec2_query(
      region,
      "TerminateInstances",
      &[("InstanceId.1".into(), instance_id.to_owned())],
    )?;
    self.expect_ec2_ok(&resp)?;
    let xml = body_as_xml_str(&resp.body)?;
    let state = first_tag_body(xml, "currentState")
      .and_then(|s| first_tag_text(s, "name"))
      .unwrap_or_else(|| "terminated".into());
    Ok((acct.apply_stop(), state))
  }

  /// Resize an EC2 instance (`StopInstances` -> `ModifyInstanceAttribute` -> `StartInstances`).
  /// Enforces Cedar allowed-family check and `BudgetAccount` headroom before resizing.
  #[allow(clippy::too_many_arguments)]
  pub fn ec2_resize_instance(
    &self,
    region: &str,
    instance_id: &str,
    new_instance_type: &str,
    cost_pol: &InfraCostPolicy,
    acct: &BudgetAccount,
    inbox_depth: usize,
    estimated_cents: u64,
  ) -> Result<BudgetAccount> {
    if !cost_pol
      .allowed_families
      .iter()
      .any(|allowed| allowed == new_instance_type)
    {
      return Err(IxAwsError::CedarDenied {
        reasons: vec![format!("forbid-unapproved-family:{new_instance_type}")],
      });
    }
    let meter = Meter::cloud_only(estimated_cents, 1);
    if !acct.admit_control_op(inbox_depth, ControlOp::OrdinaryWork(meter)) {
      return Err(IxAwsError::BudgetExhausted {
        required: estimated_cents,
        available: acct.remaining_cloud_cents(),
      });
    }
    let next_acct = acct.reserve(&meter).ok_or(IxAwsError::BudgetExhausted {
      required: estimated_cents,
      available: acct.remaining_cloud_cents(),
    })?;

    let stop_resp = self.send_ec2_query(
      region,
      "StopInstances",
      &[("InstanceId.1".into(), instance_id.to_owned())],
    )?;
    self.expect_ec2_ok(&stop_resp)?;

    let mod_resp = self.send_ec2_query(
      region,
      "ModifyInstanceAttribute",
      &[
        ("InstanceId".into(), instance_id.to_owned()),
        ("InstanceType.Value".into(), new_instance_type.to_owned()),
      ],
    )?;
    self.expect_ec2_ok(&mod_resp)?;

    let start_resp = self.send_ec2_query(
      region,
      "StartInstances",
      &[("InstanceId.1".into(), instance_id.to_owned())],
    )?;
    self.expect_ec2_ok(&start_resp)?;
    Ok(next_acct)
  }

  /// Execute a `Propellor`-style reverse compensating `undo` saga respecting
  /// `DeletionPolicy` (`.delete` terminates/stops/cancels via `Stop` lane; `.orphan` preserves).
  pub fn execute_rollback_saga<SetupOp>(
    &self,
    completed: &[RevertableSpec<SetupOp, UndoAction>],
    acct: &BudgetAccount,
    inbox_depth: usize,
  ) -> Result<BudgetAccount> {
    let mut current_acct = acct.clone();
    for undo in rollback_saga(completed) {
      match undo {
        UndoAction::TerminateInstance { region, instance_id } => {
          let (a, _) =
            self.ec2_terminate_instance(&region, &instance_id, &current_acct, inbox_depth)?;
          current_acct = a;
        },
        UndoAction::StopInstance { region, instance_id } => {
          let (a, _) =
            self.ec2_stop_instance(&region, &instance_id, &current_acct, inbox_depth)?;
          current_acct = a;
        },
        UndoAction::CancelCapacityReservation { region, reservation_id } => {
          let _ = self.ec2_cancel_capacity_reservation(&region, &reservation_id)?;
          current_acct = current_acct.apply_stop();
        },
      }
    }
    Ok(current_acct)
  }

  // -------------------------------------------------------------------------
  // 5. EC2 Capacity Reservations (`Create` / `Cancel` w/ Deterministic `ClientToken`)
  // -------------------------------------------------------------------------

  #[allow(clippy::too_many_arguments)]
  pub fn ec2_create_capacity_reservation(
    &self,
    cost_pol: &InfraCostPolicy,
    session_addr: Address,
    seq: u64,
    op_idx: u64,
    acct: &BudgetAccount,
    inbox_depth: usize,
    req: &CapacityReservationRequest,
  ) -> Result<(BudgetAccount, CapacityReservationOutcome)> {
    if req.duration_seconds == 0 || req.duration_seconds > cost_pol.max_lease_seconds {
      return Err(IxAwsError::CedarDenied {
        reasons: vec!["forbid-infinite-or-excess-lease".into()],
      });
    }
    if !cost_pol.allowed_regions.iter().any(|r| r == &req.region) {
      return Err(IxAwsError::CedarDenied {
        reasons: vec!["forbid-unapproved-region".into()],
      });
    }
    if !cost_pol
      .allowed_families
      .iter()
      .any(|f| f == &req.instance_type)
    {
      return Err(IxAwsError::CedarDenied {
        reasons: vec!["forbid-unapproved-family".into()],
      });
    }
    if req.max_cost_cents > cost_pol.max_spend_cents {
      return Err(IxAwsError::CedarDenied {
        reasons: vec!["forbid-over-spend-cap".into()],
      });
    }
    let meter = Meter::cloud_only(req.max_cost_cents, 1);
    if !acct.admit_control_op(inbox_depth, ControlOp::OrdinaryWork(meter)) {
      return Err(IxAwsError::BudgetExhausted {
        required: req.max_cost_cents,
        available: acct.remaining_cloud_cents(),
      });
    }
    let next_acct = acct.reserve(&meter).ok_or(IxAwsError::BudgetExhausted {
      required: req.max_cost_cents,
      available: acct.remaining_cloud_cents(),
    })?;

    let spec_digest = Address::hash(
      format!(
        "cr:{}:{}:{}:{}:{}",
        req.region, req.availability_zone, req.instance_type, req.instance_count, req.lease_id
      )
      .as_bytes(),
    );
    let client_token = derive_client_token(&session_addr, seq, op_idx, &spec_digest);
    let end_date = UtcTimestamp::from_unix_secs(
      self.now_epoch_sec().saturating_add(req.duration_seconds),
    )
    .rfc3339();

    let params = vec![
      ("ClientToken".into(), client_token.clone()),
      ("InstanceType".into(), req.instance_type.clone()),
      ("InstancePlatform".into(), "Linux/UNIX".into()),
      ("AvailabilityZone".into(), req.availability_zone.clone()),
      ("InstanceCount".into(), req.instance_count.to_string()),
      ("InstanceMatchCriteria".into(), "open".into()),
      ("EndDateType".into(), "limited".into()),
      ("EndDate".into(), end_date.clone()),
      ("TagSpecification.1.ResourceType".into(), "capacity-reservation".into()),
      ("TagSpecification.1.Tag.1.Key".into(), "ixde:ManagedBy".into()),
      ("TagSpecification.1.Tag.1.Value".into(), "ixde".into()),
      ("TagSpecification.1.Tag.2.Key".into(), "ixde:LeaseId".into()),
      ("TagSpecification.1.Tag.2.Value".into(), req.lease_id.clone()),
      ("TagSpecification.1.Tag.3.Key".into(), "ixde:IntentHash".into()),
      ("TagSpecification.1.Tag.3.Value".into(), req.intent_hash.hex()),
      ("TagSpecification.1.Tag.4.Key".into(), "ixde:ExpiresAt".into()),
      ("TagSpecification.1.Tag.4.Value".into(), end_date.clone()),
      ("TagSpecification.1.Tag.5.Key".into(), "ixde:MaxCostCents".into()),
      (
        "TagSpecification.1.Tag.5.Value".into(),
        req.max_cost_cents.to_string(),
      ),
    ];

    let resp = self.send_ec2_query(&req.region, "CreateCapacityReservation", &params)?;
    if !(200..300).contains(&resp.status) {
      if let Some((code, _)) = parse_aws_error_xml(&resp.body)
        && code == "IdempotentParameterMismatch"
      {
        return Err(IxAwsError::IdempotentParameterMismatch { client_token });
      }
      self.expect_ec2_ok(&resp)?;
    }
    let xml = body_as_xml_str(&resp.body)?;
    let reservation_id = first_tag_text(xml, "capacityReservationId").ok_or_else(|| {
      IxAwsError::XmlDecode("missing capacityReservationId in response".into())
    })?;
    Ok((
      next_acct,
      CapacityReservationOutcome {
        reservation_id,
        client_token,
        end_date_rfc3339: end_date,
      },
    ))
  }

  /// Cancel an open Capacity Reservation (always permitted on the `Stop` lane).
  pub fn ec2_cancel_capacity_reservation(
    &self,
    region: &str,
    reservation_id: &str,
  ) -> Result<bool> {
    let resp = self.send_ec2_query(
      region,
      "CancelCapacityReservation",
      &[("CapacityReservationId".into(), reservation_id.to_owned())],
    )?;
    self.expect_ec2_ok(&resp)?;
    let xml = body_as_xml_str(&resp.body)?;
    Ok(first_tag_text(xml, "return").as_deref() == Some("true"))
  }

  // -------------------------------------------------------------------------
  // 6. S3 `IxStore v10` `64 B` `B2M16` CAS (`Put` / `Get`, zero DynamoDB!)
  // -------------------------------------------------------------------------

  /// Canonical `IxStore v10` S3 object key under `storage.prefix_path`:
  /// `<prefix><hex[0..2]>/<hex128>`.
  #[must_use]
  pub fn cas_object_key(storage: &InfraStorageSpec, addr: &Address) -> String {
    let hex = addr.hex();
    let prefix = if storage.prefix_path.is_empty() || storage.prefix_path.ends_with('/') {
      storage.prefix_path.clone()
    } else {
      format!("{}/", storage.prefix_path)
    };
    format!("{prefix}{}/{hex}", &hex[..2])
  }

  /// Conditional `IxStore v10` S3 CAS write:
  /// - Enforces Cedar storage policy (forbids unencrypted buckets, Object Lock on
  ///   mutable Git ref prefixes, unapproved regions, unapproved `.orphan`).
  /// - Sends native `If-None-Match: *` or `If-Match: <etag>` (zero DynamoDB!).
  /// - Sends `x-amz-checksum-sha256` (base64 SHA-256) and `x-amz-server-side-encryption: aws:kms`.
  pub fn s3_cas_put(
    &self,
    cost_pol: &InfraCostPolicy,
    storage: &InfraStorageSpec,
    key_override: Option<&str>,
    payload: &[u8],
    precondition: S3Precondition,
  ) -> Result<S3PutOutcome> {
    check_storage_policy(cost_pol, storage)?;
    let addr = Address::hash(payload);
    let key = match key_override {
      Some(k) => k.trim_start_matches('/').to_owned(),
      None => Self::cas_object_key(storage, &addr),
    };
    let checksum_b64 = sha256_base64(payload);

    let (scheme, host, port, path_style) =
      self.s3_endpoint(&storage.bucket_name, &storage.region);
    let path = if path_style {
      format!("/{}/{key}", storage.bucket_name)
    } else {
      format!("/{key}")
    };

    let mut req = HttpRequest::new(HttpMethod::Put, scheme, host, port, path);
    req.set_header("content-type", "application/octet-stream");
    req.set_header("x-amz-checksum-sha256", checksum_b64.clone());
    req.set_header("x-amz-server-side-encryption", "aws:kms");
    match precondition {
      S3Precondition::IfNoneMatchStar => req.set_header("if-none-match", "*"),
      S3Precondition::IfMatch(etag) => req.set_header("if-match", etag),
    }
    req.body = payload.to_vec();

    let ts = UtcTimestamp::from_unix_secs(self.now_epoch_sec());
    sign_request(&mut req, &self.creds, &storage.region, "s3", ts);
    let resp = self.transport.execute(&req)?;

    if resp.status == 412 {
      let existing_etag = resp.header("etag").map(str::to_owned);
      return Ok(S3PutOutcome::PreconditionFailed412 { key, existing_etag });
    }
    if !(200..300).contains(&resp.status) {
      let (code, message) = parse_aws_error_xml(&resp.body).unwrap_or_else(|| {
        (
          format!("S3Http{}", resp.status),
          String::from_utf8_lossy(&resp.body).into_owned(),
        )
      });
      return Err(IxAwsError::AwsApi { status: resp.status, code, message });
    }

    let etag = resp
      .header("etag")
      .map(str::to_owned)
      .unwrap_or_else(|| format!("\"{}\"", &addr.hex()[..32]));
    Ok(S3PutOutcome::Stored { key, addr, etag, sha256_b64: checksum_b64 })
  }

  /// Fail-closed `IxStore v10` S3 CAS read:
  /// Fetches bytes from S3 and unconditionally recomputes `Address::hash(&body) == expected_addr`,
  /// rejecting even a **1-bit corruption** in transit or at rest!
  pub fn s3_cas_get(
    &self,
    storage: &InfraStorageSpec,
    key_override: Option<&str>,
    expected_addr: &Address,
  ) -> Result<Vec<u8>> {
    let key = match key_override {
      Some(k) => k.trim_start_matches('/').to_owned(),
      None => Self::cas_object_key(storage, expected_addr),
    };
    let (scheme, host, port, path_style) =
      self.s3_endpoint(&storage.bucket_name, &storage.region);
    let path = if path_style {
      format!("/{}/{key}", storage.bucket_name)
    } else {
      format!("/{key}")
    };

    let mut req = HttpRequest::new(HttpMethod::Get, scheme, host, port, path);
    req.set_header("x-amz-checksum-mode", "ENABLED");
    let ts = UtcTimestamp::from_unix_secs(self.now_epoch_sec());
    sign_request(&mut req, &self.creds, &storage.region, "s3", ts);
    let resp = self.transport.execute(&req)?;

    if !(200..300).contains(&resp.status) {
      let (code, message) = parse_aws_error_xml(&resp.body).unwrap_or_else(|| {
        (
          format!("S3Http{}", resp.status),
          String::from_utf8_lossy(&resp.body).into_owned(),
        )
      });
      return Err(IxAwsError::AwsApi { status: resp.status, code, message });
    }

    // Fail-closed B2M16 re-verification on EVERY read!
    let actual = Address::hash(&resp.body);
    if actual != *expected_addr {
      return Err(IxAwsError::S3IntegrityMismatch {
        key,
        expected: expected_addr.hex(),
        actual: actual.hex(),
      });
    }
    Ok(resp.body)
  }

  // -------------------------------------------------------------------------
  // 7. Cost Explorer Reconciliation (`ce_get_cost_and_usage` -> `E9 22` `InfraReceipt`)
  // -------------------------------------------------------------------------

  /// Query AWS Cost Explorer `GetCostAndUsage`, decode the outer HTTP response
  /// immediately at the adapter boundary into integer cents, and emit a canonical
  /// binary `E9 22` [`InfraReceipt`] flagging `> 5%` (`> 500` bps) drift vs `12-D Meter`.
  pub fn ce_get_cost_and_usage(
    &self,
    spec_addr: Address,
    lease_id: &str,
    start_date: &str,
    end_date: &str,
    estimated_cents: u64,
    active_instance_ids: Vec<String>,
  ) -> Result<InfraReceipt> {
    let (scheme, host, port) = self.ce_endpoint();
    let mut req = HttpRequest::new(HttpMethod::Post, scheme, host, port, "/");
    req.set_header("content-type", "application/x-amz-json-1.1");
    req.set_header("x-amz-target", "AWSInsightsIndexService.GetCostAndUsage");
    req.body = encode_cost_explorer_request(lease_id, start_date, end_date);

    let ts = UtcTimestamp::from_unix_secs(self.now_epoch_sec());
    // AWS Cost Explorer is a global us-east-1 signing endpoint.
    sign_request(&mut req, &self.creds, "us-east-1", "ce", ts);
    let resp = self.transport.execute(&req)?;
    if !(200..300).contains(&resp.status) {
      return Err(IxAwsError::AwsApi {
        status: resp.status,
        code: "CostExplorerError".into(),
        message: String::from_utf8_lossy(&resp.body).into_owned(),
      });
    }

    let observed_cents = decode_cost_explorer_total_cents(&resp.body)?;
    Ok(InfraReceipt::compute(
      spec_addr,
      lease_id.to_owned(),
      estimated_cents,
      observed_cents,
      active_instance_ids,
    ))
  }
}

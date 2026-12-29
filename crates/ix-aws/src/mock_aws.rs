//! Deterministic fault-injecting `MockAwsTransport` AND real loopback
//! `LocalMockAwsHttpServer` (verifying real AWS SigV4 signatures over HTTP/1.1
//! TCP sockets on `127.0.0.1:0`).
//!
//! Zero live AWS network calls — supports full fault injection:
//! - Crash mid-`CreateFleet` after launch before `InstanceId` ack
//! - AWS 8-hour (`28800 s`) `ClientToken` cache expiry
//! - `IdempotentParameterMismatch`
//! - `DryRun=true` (`DryRunOperation` 412) & `UnauthorizedOperation` denial
//! - Multi-region capacity misses / vCPU quota exhaustion / throttling
//! - Spot 2-minute reclaim notice + S3 CAS checkpoint drain
//! - S3 `If-None-Match: *` / `If-Match` `412 PreconditionFailed`
//! - S3 `x-amz-checksum-sha256` validation & 1-bit transit corruption injection
//! - CostExplorer `GetCostAndUsage` observed USD cost responses

use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::Duration;

use crate::error::{IxAwsError, Result};
use crate::sigv4::{AwsCredentials, sha256_base64, verify_request_signature};
use crate::transport::{AwsTransport, HttpMethod, HttpRequest, HttpResponse, HttpScheme};
use crate::wire::{AWS_CLIENT_TOKEN_TTL_SEC, hex_lower};
use crate::xml::escape_xml;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MockSubnet {
  pub subnet_id: String,
  pub availability_zone: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MockOffering {
  pub instance_type: String,
  pub availability_zone: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RegionFleetFault {
  InsufficientCapacity,
  VcpuLimitExceeded,
  Throttled,
  DryRunUnauthorized,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MockEc2Instance {
  pub instance_id: String,
  pub region: String,
  pub state: String,
  pub instance_type: String,
  pub availability_zone: String,
  pub client_token: String,
  pub spec_fingerprint: String,
  pub tags: BTreeMap<String, String>,
  pub launched_at_epoch: u64,
  pub spot_reclaim_notified: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MockTokenEntry {
  pub client_token: String,
  pub spec_fingerprint: String,
  pub resource_id: String,
  pub expires_at: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MockCapacityReservation {
  pub reservation_id: String,
  pub region: String,
  pub availability_zone: String,
  pub instance_type: String,
  pub instance_count: u64,
  pub client_token: String,
  pub state: String,
  pub end_date: String,
  pub tags: BTreeMap<String, String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MockS3Object {
  pub body: Vec<u8>,
  pub etag: String,
  pub sha256_b64: String,
}

/// Complete deterministic mock AWS state across EC2, S3, and Cost Explorer.
#[derive(Clone, Debug)]
pub struct MockAwsState {
  pub clock_epoch_sec: u64,
  pub verify_sigv4_creds: Option<AwsCredentials>,
  pub next_instance_num: u64,
  pub next_reservation_num: u64,
  pub launch_count: usize,
  pub dry_run_count: usize,
  pub sigv4_verified_count: usize,
  pub subnets: BTreeMap<String, Vec<MockSubnet>>,
  pub offerings: BTreeMap<String, Vec<MockOffering>>,
  pub region_faults: BTreeMap<String, RegionFleetFault>,
  /// If true, the NEXT `CreateFleet` succeeds inside mock AWS (creating the
  /// instance + caching the `ClientToken` for `28800 s`) and then simulates an
  /// abrupt transport crash BEFORE returning `InstanceId` to the client!
  pub crash_after_launch_once: bool,
  pub instances: Vec<MockEc2Instance>,
  pub token_cache: Vec<MockTokenEntry>,
  pub reservations: Vec<MockCapacityReservation>,
  pub s3_objects: BTreeMap<String, MockS3Object>,
  /// Fault hook: `(bucket/key) -> byte index` to XOR with `0x01` during S3 GET!
  pub s3_corrupt_on_get: BTreeMap<String, usize>,
  /// CostExplorer observed USD decimal strings keyed by `ixde:LeaseId`.
  pub ce_costs_usd: BTreeMap<String, String>,
}

impl Default for MockAwsState {
  fn default() -> Self {
    let mut subnets = BTreeMap::new();
    subnets.insert(
      "us-east-1".into(),
      vec![
        MockSubnet { subnet_id: "subnet-use1-a".into(), availability_zone: "us-east-1a".into() },
        MockSubnet { subnet_id: "subnet-use1-b".into(), availability_zone: "us-east-1b".into() },
      ],
    );
    subnets.insert(
      "us-west-2".into(),
      vec![MockSubnet {
        subnet_id: "subnet-usw2-a".into(),
        availability_zone: "us-west-2a".into(),
      }],
    );

    let mut offerings = BTreeMap::new();
    offerings.insert(
      "us-east-1".into(),
      vec![
        MockOffering { instance_type: "g7e.24xlarge".into(), availability_zone: "us-east-1a".into() },
        MockOffering { instance_type: "g7e.8xlarge".into(), availability_zone: "us-east-1b".into() },
        MockOffering { instance_type: "r8i.4xlarge".into(), availability_zone: "us-east-1a".into() },
      ],
    );
    offerings.insert(
      "us-west-2".into(),
      vec![
        MockOffering { instance_type: "g7e.24xlarge".into(), availability_zone: "us-west-2a".into() },
        MockOffering { instance_type: "g7e.8xlarge".into(), availability_zone: "us-west-2a".into() },
        MockOffering { instance_type: "r8i.4xlarge".into(), availability_zone: "us-west-2a".into() },
      ],
    );

    Self {
      clock_epoch_sec: 1_798_500_000,
      verify_sigv4_creds: None,
      next_instance_num: 1,
      next_reservation_num: 1,
      launch_count: 0,
      dry_run_count: 0,
      sigv4_verified_count: 0,
      subnets,
      offerings,
      region_faults: BTreeMap::new(),
      crash_after_launch_once: false,
      instances: Vec::new(),
      token_cache: Vec::new(),
      reservations: Vec::new(),
      s3_objects: BTreeMap::new(),
      s3_corrupt_on_get: BTreeMap::new(),
      ce_costs_usd: BTreeMap::new(),
    }
  }
}

impl MockAwsState {
  pub fn advance_clock(&mut self, delta_sec: u64) {
    self.clock_epoch_sec = self.clock_epoch_sec.saturating_add(delta_sec);
  }

  /// Trigger a Spot 2-minute reclaim warning on an active instance.
  pub fn trigger_spot_reclaim_notice(&mut self, instance_id: &str) -> bool {
    for inst in &mut self.instances {
      if inst.instance_id == instance_id && inst.state == "running" {
        inst.spot_reclaim_notified = true;
        return true;
      }
    }
    false
  }

  #[must_use]
  pub fn live_instances_by_lease(&self, lease_id: &str) -> Vec<String> {
    self
      .instances
      .iter()
      .filter(|i| {
        i.tags.get("ixde:LeaseId").map(String::as_str) == Some(lease_id)
          && i.state != "terminated"
      })
      .map(|i| i.instance_id.clone())
      .collect()
  }

  #[must_use]
  pub fn has_live_token(&self, token: &str) -> bool {
    self
      .token_cache
      .iter()
      .any(|e| e.client_token == token && self.clock_epoch_sec < e.expires_at)
  }

  /// Handle one signed HTTP request against the mock AWS backend.
  pub fn handle_request(&mut self, req: &HttpRequest) -> Result<HttpResponse> {
    let (region, service) = if let Some(creds) = &self.verify_sigv4_creds {
      match verify_request_signature(req, creds) {
        Ok(rs) => {
          self.sigv4_verified_count += 1;
          rs
        },
        Err(e) => {
          return Ok(xml_error_response(
            403,
            "SignatureDoesNotMatch",
            &e.to_string(),
          ));
        },
      }
    } else {
      infer_region_service(req)
    };

    match service.as_str() {
      "ec2" => self.handle_ec2(&region, req),
      "s3" => Ok(self.handle_s3(req)),
      "ce" => Ok(self.handle_ce(req)),
      other => Ok(xml_error_response(
        400,
        "UnknownService",
        &format!("mock AWS does not support service '{other}'"),
      )),
    }
  }

  fn handle_ec2(&mut self, region: &str, req: &HttpRequest) -> Result<HttpResponse> {
    let form = parse_form_urlencoded(&req.body);
    let action = form.get("Action").map(String::as_str).unwrap_or("");
    match action {
      "DescribeSubnets" => Ok(self.ec2_describe_subnets(region)),
      "DescribeInstanceTypeOfferings" => Ok(self.ec2_describe_offerings(region, &form)),
      "CreateFleet" => self.ec2_create_fleet(region, &form),
      "DescribeInstances" => Ok(self.ec2_describe_instances(region, &form)),
      "StartInstances" => Ok(self.ec2_change_state(&form, "running")),
      "StopInstances" => Ok(self.ec2_change_state(&form, "stopped")),
      "TerminateInstances" => Ok(self.ec2_change_state(&form, "terminated")),
      "ModifyInstanceAttribute" => Ok(self.ec2_modify_instance_attr(&form)),
      "CreateCapacityReservation" => Ok(self.ec2_create_capacity_reservation(region, &form)),
      "CancelCapacityReservation" => Ok(self.ec2_cancel_capacity_reservation(&form)),
      other => Ok(xml_error_response(
        400,
        "InvalidAction",
        &format!("unsupported EC2 action '{other}'"),
      )),
    }
  }

  fn ec2_describe_subnets(&self, region: &str) -> HttpResponse {
    let mut items = String::new();
    if let Some(list) = self.subnets.get(region) {
      for s in list {
        items.push_str(&format!(
          "<item><subnetId>{}</subnetId><availabilityZone>{}</availabilityZone></item>",
          escape_xml(&s.subnet_id),
          escape_xml(&s.availability_zone)
        ));
      }
    }
    xml_ok_response(&format!(
      "<DescribeSubnetsResponse><subnetSet>{items}</subnetSet></DescribeSubnetsResponse>"
    ))
  }

  fn ec2_describe_offerings(
    &self,
    region: &str,
    form: &BTreeMap<String, String>,
  ) -> HttpResponse {
    let mut filter_types = Vec::new();
    for (k, v) in form {
      if k.starts_with("Filter.1.Value.") {
        filter_types.push(v.as_str());
      }
    }
    let mut items = String::new();
    if let Some(list) = self.offerings.get(region) {
      for o in list {
        if filter_types.is_empty() || filter_types.contains(&o.instance_type.as_str()) {
          items.push_str(&format!(
            "<item><instanceType>{}</instanceType><location>{}</location></item>",
            escape_xml(&o.instance_type),
            escape_xml(&o.availability_zone)
          ));
        }
      }
    }
    xml_ok_response(&format!(
      "<DescribeInstanceTypeOfferingsResponse><instanceTypeOfferingSet>{items}</instanceTypeOfferingSet></DescribeInstanceTypeOfferingsResponse>"
    ))
  }

  fn ec2_create_fleet(
    &mut self,
    region: &str,
    form: &BTreeMap<String, String>,
  ) -> Result<HttpResponse> {
    let is_dry_run = form.get("DryRun").map(String::as_str) == Some("true");
    if is_dry_run {
      self.dry_run_count += 1;
      if self.region_faults.get(region) == Some(&RegionFleetFault::DryRunUnauthorized) {
        return Ok(xml_error_response(
          403,
          "UnauthorizedOperation",
          "You are not authorized to perform this operation.",
        ));
      }
      return Ok(xml_error_response(
        412,
        "DryRunOperation",
        "Request would have succeeded, but DryRun flag is set.",
      ));
    }

    let client_token = form
      .get("ClientToken")
      .cloned()
      .unwrap_or_default();
    if client_token.len() != 64 {
      return Ok(xml_error_response(
        400,
        "InvalidParameterValue",
        "ixde requires deterministic 64-hex B2M16 ClientToken",
      ));
    }

    let tags = extract_tags(form, "instance");
    for required in [
      "ixde:ManagedBy",
      "ixde:LeaseId",
      "ixde:IntentHash",
      "ixde:ExpiresAt",
      "ixde:MaxCostCents",
    ] {
      if !tags.contains_key(required) {
        return Ok(xml_error_response(
          400,
          "MissingTag",
          &format!("mandatory tag '{required}' missing from CreateFleet"),
        ));
      }
    }

    let itype = form
      .get("LaunchTemplateConfigs.1.Overrides.1.InstanceType")
      .cloned()
      .unwrap_or_else(|| "g7e.24xlarge".into());
    let subnet_id = form
      .get("LaunchTemplateConfigs.1.Overrides.1.SubnetId")
      .cloned()
      .unwrap_or_default();
    let spec_fp = form
      .get("IxdeSpecAddress")
      .cloned()
      .unwrap_or_else(|| format!("{region}:{itype}:{subnet_id}"));

    // Check active 8-hour ClientToken idempotency cache FIRST.
    if let Some(entry) = self
      .token_cache
      .iter()
      .find(|e| e.client_token == client_token && self.clock_epoch_sec < e.expires_at)
    {
      if entry.spec_fingerprint == spec_fp {
        let mut resp = xml_ok_response(&format!(
          "<CreateFleetResponse><fleetId>fleet-ixde</fleetId><ixdeIdempotentReplay>true</ixdeIdempotentReplay><fleetInstanceSet><item><instanceIds><item>{}</item></instanceIds></item></fleetInstanceSet></CreateFleetResponse>",
          escape_xml(&entry.resource_id)
        ));
        resp
          .headers
          .push(("x-ixde-idempotent-replay".into(), "true".into()));
        return Ok(resp);
      }
      return Ok(xml_error_response(
        400,
        "IdempotentParameterMismatch",
        "ClientToken was already used with a different CreateFleet specification",
      ));
    }

    // Apply per-region fault injection (capacity miss / quota exhaustion / throttling).
    if let Some(fault) = self.region_faults.get(region) {
      match fault {
        RegionFleetFault::InsufficientCapacity => {
          return Ok(xml_ok_response(&format!(
            "<CreateFleetResponse><fleetId>fleet-miss</fleetId><errorSet><item><errorCode>InsufficientInstanceCapacity</errorCode><errorMessage>No capacity</errorMessage><launchTemplateAndOverrides><overrides><instanceType>{}</instanceType><subnetId>{}</subnetId></overrides></launchTemplateAndOverrides></item></errorSet></CreateFleetResponse>",
            escape_xml(&itype),
            escape_xml(&subnet_id)
          )));
        },
        RegionFleetFault::VcpuLimitExceeded => {
          return Ok(xml_ok_response(&format!(
            "<CreateFleetResponse><fleetId>fleet-quota</fleetId><errorSet><item><errorCode>VcpuLimitExceeded</errorCode><errorMessage>vCPU quota exceeded</errorMessage><launchTemplateAndOverrides><overrides><instanceType>{}</instanceType><subnetId>{}</subnetId></overrides></launchTemplateAndOverrides></item></errorSet></CreateFleetResponse>",
            escape_xml(&itype),
            escape_xml(&subnet_id)
          )));
        },
        RegionFleetFault::Throttled => {
          return Ok(xml_error_response(
            503,
            "RequestLimitExceeded",
            "Request limit exceeded",
          ));
        },
        RegionFleetFault::DryRunUnauthorized => {
          return Ok(xml_error_response(
            403,
            "UnauthorizedOperation",
            "Unauthorized",
          ));
        },
      }
    }

    let az = self
      .subnets
      .get(region)
      .and_then(|list| list.iter().find(|s| s.subnet_id == subnet_id))
      .map_or_else(|| format!("{region}a"), |s| s.availability_zone.clone());

    let iid = format!("i-ixde-{:04}", self.next_instance_num);
    self.next_instance_num += 1;
    self.launch_count += 1;

    self.instances.push(MockEc2Instance {
      instance_id: iid.clone(),
      region: region.to_owned(),
      state: "running".into(),
      instance_type: itype,
      availability_zone: az,
      client_token: client_token.clone(),
      spec_fingerprint: spec_fp.clone(),
      tags,
      launched_at_epoch: self.clock_epoch_sec,
      spot_reclaim_notified: false,
    });
    self.token_cache.push(MockTokenEntry {
      client_token,
      spec_fingerprint: spec_fp,
      resource_id: iid.clone(),
      expires_at: self.clock_epoch_sec.saturating_add(AWS_CLIENT_TOKEN_TTL_SEC),
    });

    // Simulate crash mid-CreateFleet AFTER AWS created the instance & cached
    // ClientToken, BEFORE the HTTP response reaches the client!
    if self.crash_after_launch_once {
      self.crash_after_launch_once = false;
      return Err(IxAwsError::Transport(
        "simulated crash mid-CreateFleet before InstanceId ack".into(),
      ));
    }

    Ok(xml_ok_response(&format!(
      "<CreateFleetResponse><fleetId>fleet-ixde</fleetId><fleetInstanceSet><item><instanceIds><item>{}</item></instanceIds></item></fleetInstanceSet></CreateFleetResponse>",
      escape_xml(&iid)
    )))
  }

  fn ec2_describe_instances(
    &self,
    region: &str,
    form: &BTreeMap<String, String>,
  ) -> HttpResponse {
    let filter_name = form.get("Filter.1.Name").map(String::as_str);
    let filter_val = form.get("Filter.1.Value.1").map(String::as_str);
    let mut id_filters = Vec::new();
    for (k, v) in form {
      if k.starts_with("InstanceId.") {
        id_filters.push(v.as_str());
      }
    }

    let mut items = String::new();
    for inst in &self.instances {
      if inst.region != region {
        continue;
      }
      if !id_filters.is_empty() && !id_filters.contains(&inst.instance_id.as_str()) {
        continue;
      }
      match (filter_name, filter_val) {
        (Some("tag:ixde:LeaseId"), Some(lid)) => {
          if inst.tags.get("ixde:LeaseId").map(String::as_str) != Some(lid) {
            continue;
          }
        },
        (Some("client-token"), Some(tok)) if inst.client_token != tok => {
          continue;
        },
        _ => {},
      }
      let mut tag_xml = String::new();
      for (k, v) in &inst.tags {
        tag_xml.push_str(&format!(
          "<item><key>{}</key><value>{}</value></item>",
          escape_xml(k),
          escape_xml(v)
        ));
      }
      items.push_str(&format!(
        "<item><instanceId>{}</instanceId><instanceType>{}</instanceType><clientToken>{}</clientToken><instanceState><name>{}</name></instanceState><placement><availabilityZone>{}</availabilityZone></placement><tagSet>{tag_xml}</tagSet></item>",
        escape_xml(&inst.instance_id),
        escape_xml(&inst.instance_type),
        escape_xml(&inst.client_token),
        escape_xml(&inst.state),
        escape_xml(&inst.availability_zone),
      ));
    }

    xml_ok_response(&format!(
      "<DescribeInstancesResponse><reservationSet><item><instancesSet>{items}</instancesSet></item></reservationSet></DescribeInstancesResponse>"
    ))
  }

  fn ec2_change_state(
    &mut self,
    form: &BTreeMap<String, String>,
    new_state: &str,
  ) -> HttpResponse {
    let Some(iid) = form.get("InstanceId.1") else {
      return xml_error_response(400, "MissingParameter", "missing InstanceId.1");
    };
    let Some(inst) = self.instances.iter_mut().find(|i| &i.instance_id == iid) else {
      return xml_error_response(
        400,
        "InvalidInstanceID.NotFound",
        &format!("instance {iid} not found"),
      );
    };
    if inst.state == "terminated" && new_state != "terminated" {
      return xml_error_response(
        400,
        "IncorrectInstanceState",
        "cannot transition terminated instance",
      );
    }
    inst.state = new_state.to_owned();
    xml_ok_response(&format!(
      "<InstanceStateChangeResponse><instancesSet><item><instanceId>{}</instanceId><currentState><name>{}</name></currentState></item></instancesSet></InstanceStateChangeResponse>",
      escape_xml(iid),
      escape_xml(new_state)
    ))
  }

  fn ec2_modify_instance_attr(&mut self, form: &BTreeMap<String, String>) -> HttpResponse {
    let Some(iid) = form.get("InstanceId") else {
      return xml_error_response(400, "MissingParameter", "missing InstanceId");
    };
    let Some(new_type) = form.get("InstanceType.Value") else {
      return xml_error_response(400, "MissingParameter", "missing InstanceType.Value");
    };
    let Some(inst) = self.instances.iter_mut().find(|i| &i.instance_id == iid) else {
      return xml_error_response(400, "InvalidInstanceID.NotFound", "not found");
    };
    if inst.state != "stopped" {
      return xml_error_response(
        400,
        "IncorrectInstanceState",
        "instance must be stopped before resizing",
      );
    }
    inst.instance_type = new_type.clone();
    xml_ok_response("<ModifyInstanceAttributeResponse><return>true</return></ModifyInstanceAttributeResponse>")
  }

  fn ec2_create_capacity_reservation(
    &mut self,
    region: &str,
    form: &BTreeMap<String, String>,
  ) -> HttpResponse {
    let client_token = form.get("ClientToken").cloned().unwrap_or_default();
    if client_token.len() != 64 {
      return xml_error_response(
        400,
        "InvalidParameterValue",
        "CapacityReservation requires deterministic 64-hex B2M16 ClientToken",
      );
    }
    let az = form.get("AvailabilityZone").cloned().unwrap_or_default();
    let itype = form.get("InstanceType").cloned().unwrap_or_default();
    let count = form
      .get("InstanceCount")
      .and_then(|s| s.parse::<u64>().ok())
      .unwrap_or(1);
    let end_date = form.get("EndDate").cloned().unwrap_or_default();
    let fp = format!("cr:{region}:{az}:{itype}:{count}");

    if let Some(entry) = self
      .token_cache
      .iter()
      .find(|e| e.client_token == client_token && self.clock_epoch_sec < e.expires_at)
    {
      if entry.spec_fingerprint == fp {
        return xml_ok_response(&format!(
          "<CreateCapacityReservationResponse><capacityReservation><capacityReservationId>{}</capacityReservationId></capacityReservation></CreateCapacityReservationResponse>",
          escape_xml(&entry.resource_id)
        ));
      }
      return xml_error_response(
        400,
        "IdempotentParameterMismatch",
        "ClientToken already used for a different CapacityReservation",
      );
    }

    let cr_id = format!("cr-ixde-{:04}", self.next_reservation_num);
    self.next_reservation_num += 1;
    let tags = extract_tags(form, "capacity-reservation");
    self.reservations.push(MockCapacityReservation {
      reservation_id: cr_id.clone(),
      region: region.to_owned(),
      availability_zone: az,
      instance_type: itype,
      instance_count: count,
      client_token: client_token.clone(),
      state: "active".into(),
      end_date,
      tags,
    });
    self.token_cache.push(MockTokenEntry {
      client_token,
      spec_fingerprint: fp,
      resource_id: cr_id.clone(),
      expires_at: self.clock_epoch_sec.saturating_add(AWS_CLIENT_TOKEN_TTL_SEC),
    });

    xml_ok_response(&format!(
      "<CreateCapacityReservationResponse><capacityReservation><capacityReservationId>{}</capacityReservationId></capacityReservation></CreateCapacityReservationResponse>",
      escape_xml(&cr_id)
    ))
  }

  fn ec2_cancel_capacity_reservation(
    &mut self,
    form: &BTreeMap<String, String>,
  ) -> HttpResponse {
    let Some(cr_id) = form.get("CapacityReservationId") else {
      return xml_error_response(400, "MissingParameter", "missing CapacityReservationId");
    };
    let Some(cr) = self
      .reservations
      .iter_mut()
      .find(|r| &r.reservation_id == cr_id)
    else {
      return xml_error_response(400, "InvalidCapacityReservationId.NotFound", "not found");
    };
    cr.state = "cancelled".into();
    xml_ok_response("<CancelCapacityReservationResponse><return>true</return></CancelCapacityReservationResponse>")
  }

  fn handle_s3(&mut self, req: &HttpRequest) -> HttpResponse {
    let full_key = req.path.trim_start_matches('/').to_owned();
    match req.method {
      HttpMethod::Put => {
        // Validate mandatory x-amz-checksum-sha256 header!
        let actual_sha_b64 = sha256_base64(&req.body);
        if let Some(hdr_sha) = req.header("x-amz-checksum-sha256") {
          if hdr_sha != actual_sha_b64 {
            return xml_error_response(
              400,
              "BadDigest",
              "x-amz-checksum-sha256 does not match payload",
            );
          }
        } else {
          return xml_error_response(
            400,
            "InvalidRequest",
            "missing mandatory x-amz-checksum-sha256 header",
          );
        }

        // Enforce If-None-Match: *
        if req.header("if-none-match") == Some("*")
          && let Some(existing) = self.s3_objects.get(&full_key)
        {
          let mut resp = xml_error_response(
            412,
            "PreconditionFailed",
            "At least one of the pre-conditions you specified did not hold",
          );
          resp.headers.push(("etag".into(), existing.etag.clone()));
          return resp;
        }

        // Enforce If-Match: <etag>
        if let Some(want_etag) = req.header("if-match") {
          match self.s3_objects.get(&full_key) {
            Some(existing) if existing.etag == want_etag => {},
            other => {
              let mut resp = xml_error_response(
                412,
                "PreconditionFailed",
                "If-Match ETag did not match current object",
              );
              if let Some(ex) = other {
                resp.headers.push(("etag".into(), ex.etag.clone()));
              }
              return resp;
            },
          }
        }

        let etag = format!("\"{}\"", hex_lower(&crate::sigv4::sha256(&req.body)[..16]));
        self.s3_objects.insert(
          full_key,
          MockS3Object {
            body: req.body.clone(),
            etag: etag.clone(),
            sha256_b64: actual_sha_b64,
          },
        );
        HttpResponse {
          status: 200,
          headers: vec![("etag".into(), etag)],
          body: Vec::new(),
        }
      },
      HttpMethod::Get => {
        let Some(obj) = self.s3_objects.get(&full_key) else {
          return xml_error_response(404, "NoSuchKey", "The specified key does not exist.");
        };
        let mut body = obj.body.clone();
        if let Some(&byte_idx) = self.s3_corrupt_on_get.get(&full_key)
          && byte_idx < body.len()
        {
          body[byte_idx] ^= 0x01;
        }
        HttpResponse {
          status: 200,
          headers: vec![
            ("etag".into(), obj.etag.clone()),
            ("x-amz-checksum-sha256".into(), obj.sha256_b64.clone()),
          ],
          body,
        }
      },
      _ => xml_error_response(405, "MethodNotAllowed", "unsupported S3 method"),
    }
  }

  fn handle_ce(&self, req: &HttpRequest) -> HttpResponse {
    let body_str = String::from_utf8_lossy(&req.body);
    let mut matched_amount = "0.00";
    for (lease_id, usd) in &self.ce_costs_usd {
      if body_str.contains(lease_id) {
        matched_amount = usd.as_str();
        break;
      }
    }
    let payload = format!(
      "{{\"ResultsByTime\":[{{\"TimePeriod\":{{\"Start\":\"2026-12-28\",\"End\":\"2026-12-29\"}},\"Total\":{{\"UnblendedCost\":{{\"Amount\":\"{matched_amount}\",\"Unit\":\"USD\"}}}}}}]}}"
    );
    HttpResponse {
      status: 200,
      headers: vec![("content-type".into(), "application/x-amz-json-1.1".into())],
      body: payload.into_bytes(),
    }
  }
}

/// In-process deterministic fault-injecting [`AwsTransport`].
#[derive(Clone, Debug)]
pub struct MockAwsTransport {
  pub state: Arc<Mutex<MockAwsState>>,
}

impl MockAwsTransport {
  #[must_use]
  pub fn new(state: MockAwsState) -> Self {
    Self { state: Arc::new(Mutex::new(state)) }
  }

  #[must_use]
  pub fn clock_fn(&self) -> crate::actuator::ClockFn {
    let st = Arc::clone(&self.state);
    Arc::new(move || st.lock().map_or(0, |g| g.clock_epoch_sec))
  }
}

impl AwsTransport for MockAwsTransport {
  fn execute(&self, req: &HttpRequest) -> Result<HttpResponse> {
    let mut guard = self
      .state
      .lock()
      .map_err(|_| IxAwsError::Transport("mock state lock poisoned".into()))?;
    guard.handle_request(req)
  }
}

/// Real loopback HTTP/1.1 mock AWS server (`127.0.0.1:0`) exercising the real
/// [`crate::transport::HttpAwsTransport`] TCP framing and AWS SigV4 verification!
pub struct LocalMockAwsHttpServer {
  port: u16,
  state: Arc<Mutex<MockAwsState>>,
  shutdown: Arc<AtomicBool>,
  handle: Option<JoinHandle<()>>,
}

impl LocalMockAwsHttpServer {
  pub fn start(state: MockAwsState) -> Result<Self> {
    let listener = TcpListener::bind("127.0.0.1:0").map_err(|e| {
      IxAwsError::Transport(format!("bind local mock AWS server failed: {e}"))
    })?;
    let port = listener
      .local_addr()
      .map_err(|e| IxAwsError::Transport(format!("local_addr failed: {e}")))?
      .port();
    listener
      .set_nonblocking(true)
      .map_err(|e| IxAwsError::Transport(format!("set_nonblocking failed: {e}")))?;

    let state = Arc::new(Mutex::new(state));
    let shutdown = Arc::new(AtomicBool::new(false));

    let srv_state = Arc::clone(&state);
    let srv_shutdown = Arc::clone(&shutdown);
    let handle = thread::spawn(move || {
      while !srv_shutdown.load(Ordering::Relaxed) {
        match listener.accept() {
          Ok((stream, _)) => {
            let _ = stream.set_nonblocking(false);
            let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
            let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
            let _ = serve_one_http1(stream, &srv_state);
          },
          Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
            thread::sleep(Duration::from_millis(2));
          },
          Err(_) => break,
        }
      }
    });

    Ok(Self { port, state, shutdown, handle: Some(handle) })
  }

  #[must_use]
  pub const fn port(&self) -> u16 {
    self.port
  }

  #[must_use]
  pub fn state(&self) -> &Arc<Mutex<MockAwsState>> {
    &self.state
  }

  #[must_use]
  pub fn clock_fn(&self) -> crate::actuator::ClockFn {
    let st = Arc::clone(&self.state);
    Arc::new(move || st.lock().map_or(0, |g| g.clock_epoch_sec))
  }
}

impl Drop for LocalMockAwsHttpServer {
  fn drop(&mut self) {
    self.shutdown.store(true, Ordering::Relaxed);
    let _ = TcpStream::connect(("127.0.0.1", self.port));
    if let Some(h) = self.handle.take() {
      let _ = h.join();
    }
  }
}

fn serve_one_http1(mut stream: TcpStream, state: &Arc<Mutex<MockAwsState>>) -> Result<()> {
  let req = read_http1_request(&mut stream)?;
  let response = {
    let mut guard = state
      .lock()
      .map_err(|_| IxAwsError::Transport("server state lock poisoned".into()))?;
    match guard.handle_request(&req) {
      Ok(r) => r,
      Err(_) => {
        // Simulated abrupt connection drop (crash mid-CreateFleet!)
        return Ok(());
      },
    }
  };
  let mut wire = Vec::with_capacity(256 + response.body.len());
  let _ = write!(wire, "HTTP/1.1 {} OK\r\n", response.status);
  for (k, v) in &response.headers {
    let _ = write!(wire, "{k}: {v}\r\n");
  }
  let _ = write!(
    wire,
    "content-length: {}\r\nconnection: close\r\n\r\n",
    response.body.len()
  );
  wire.extend_from_slice(&response.body);
  let _ = stream.write_all(&wire);
  let _ = stream.flush();
  Ok(())
}

fn read_http1_request(stream: &mut TcpStream) -> Result<HttpRequest> {
  let mut reader = BufReader::new(stream);
  let mut req_line = String::new();
  reader
    .read_line(&mut req_line)
    .map_err(|e| IxAwsError::Transport(format!("server read request line: {e}")))?;
  let parts: Vec<&str> = req_line.split_whitespace().collect();
  if parts.len() < 2 {
    return Err(IxAwsError::Transport("malformed HTTP request line".into()));
  }
  let method = HttpMethod::parse(parts[0])?;
  let target = parts[1];
  let (path, query) = match target.split_once('?') {
    Some((p, q)) => (p.to_owned(), parse_query_pairs(q)),
    None => (target.to_owned(), Vec::new()),
  };

  let mut headers = Vec::new();
  let mut content_length = 0usize;
  let mut host = "127.0.0.1".to_owned();
  let mut port = None;
  loop {
    let mut line = String::new();
    let n = reader
      .read_line(&mut line)
      .map_err(|e| IxAwsError::Transport(format!("server read header: {e}")))?;
    if n == 0 || line == "\r\n" || line == "\n" {
      break;
    }
    if let Some((k, v)) = line.trim_end_matches(['\r', '\n']).split_once(':') {
      let name = k.trim().to_ascii_lowercase();
      let val = v.trim().to_owned();
      if name == "content-length" {
        content_length = val.parse::<usize>().unwrap_or(0);
      } else if name == "host" {
        if let Some((h, p)) = val.split_once(':') {
          host = h.to_owned();
          port = p.parse::<u16>().ok();
        } else {
          host = val.clone();
        }
      }
      headers.push((name, val));
    }
  }

  let mut body = vec![0u8; content_length];
  if content_length > 0 {
    reader
      .read_exact(&mut body)
      .map_err(|e| IxAwsError::Transport(format!("server read body: {e}")))?;
  }
  Ok(HttpRequest {
    method,
    scheme: HttpScheme::Http,
    host,
    port,
    path,
    query,
    headers,
    body,
  })
}

fn infer_region_service(req: &HttpRequest) -> (String, String) {
  if let Some(auth) = req.header("authorization")
    && let Some(cred_start) = auth.find("Credential=")
  {
    let rest = &auth[cred_start + "Credential=".len()..];
    let cred = rest.split(',').next().unwrap_or("");
    let parts: Vec<&str> = cred.split('/').collect();
    if parts.len() >= 4 {
      return (parts[2].to_owned(), parts[3].to_owned());
    }
  }
  ("us-east-1".into(), "ec2".into())
}

fn xml_ok_response(xml: &str) -> HttpResponse {
  HttpResponse {
    status: 200,
    headers: vec![("content-type".into(), "text/xml; charset=utf-8".into())],
    body: xml.as_bytes().to_vec(),
  }
}

fn xml_error_response(status: u16, code: &str, message: &str) -> HttpResponse {
  let xml = format!(
    "<Response><Errors><Error><Code>{}</Code><Message>{}</Message></Error></Errors></Response>",
    escape_xml(code),
    escape_xml(message)
  );
  HttpResponse {
    status,
    headers: vec![("content-type".into(), "text/xml; charset=utf-8".into())],
    body: xml.into_bytes(),
  }
}

fn parse_form_urlencoded(body: &[u8]) -> BTreeMap<String, String> {
  let s = String::from_utf8_lossy(body);
  parse_query_pairs(&s).into_iter().collect()
}

fn parse_query_pairs(s: &str) -> Vec<(String, String)> {
  if s.is_empty() {
    return Vec::new();
  }
  s.split('&')
    .filter(|p| !p.is_empty())
    .map(|pair| match pair.split_once('=') {
      Some((k, v)) => (percent_decode(k), percent_decode(v)),
      None => (percent_decode(pair), String::new()),
    })
    .collect()
}

fn percent_decode(s: &str) -> String {
  let bytes = s.as_bytes();
  let mut out = Vec::with_capacity(bytes.len());
  let mut i = 0;
  while i < bytes.len() {
    if bytes[i] == b'%' && i + 2 < bytes.len() {
      let hex = &s[i + 1..i + 3];
      if let Ok(b) = u8::from_str_radix(hex, 16) {
        out.push(b);
        i += 3;
        continue;
      }
    } else if bytes[i] == b'+' {
      out.push(b' ');
      i += 1;
      continue;
    }
    out.push(bytes[i]);
    i += 1;
  }
  String::from_utf8_lossy(&out).into_owned()
}

fn extract_tags(form: &BTreeMap<String, String>, resource_type: &str) -> BTreeMap<String, String> {
  let mut tags = BTreeMap::new();
  for r in 1..=8 {
    let rt_key = format!("TagSpecification.{r}.ResourceType");
    if form.get(&rt_key).map(String::as_str) != Some(resource_type) {
      continue;
    }
    for t in 1..=32 {
      let k_key = format!("TagSpecification.{r}.Tag.{t}.Key");
      let v_key = format!("TagSpecification.{r}.Tag.{t}.Value");
      if let (Some(k), Some(v)) = (form.get(&k_key), form.get(&v_key)) {
        tags.insert(k.clone(), v.clone());
      } else {
        break;
      }
    }
  }
  tags
}

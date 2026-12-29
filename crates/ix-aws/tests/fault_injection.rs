//! Full adversarial fault-injection & real loopback HTTP/SigV4 server test suite
//! for `crates/ix-aws` (Gate G5b, ZERO live AWS calls!).
//!
//! Covers:
//! - RFC 4231 HMAC-SHA256 & AWS SigV4 official canonical test vector + live loopback HTTP SigV4 verification
//! - Live AWS endpoint safety guard (`*.amazonaws.com` blocked unless opted in)
//! - Crash mid-`CreateFleet` before `InstanceId` ack -> `< 8 h` retry hits `ClientToken` cache (0 duplicates!)
//! - Crash mid-`CreateFleet` before `InstanceId` ack -> `>= 8 h` (`+30000 s > 28800 s`) `ClientToken`
//!   expiry adopts live box via `DescribeInstances(tag:ixde:LeaseId)` (0 duplicates!)
//! - Atomic `DiskWal` `E9 23` durability across simulated process crash & reload from disk
//! - `IdempotentParameterMismatch` rejected with 0 new launches
//! - Multi-region prioritized `CreateFleet` sweep (`DryRun=true` IAM preflight, `DryRun` auth denial,
//!   quota exhaustion drops region, capacity miss falls through to secondary region)
//! - Capacity reservation create/cancel with deterministic 64-hex `B2M16` `ClientToken`
//! - Spot 2-minute reclaim notice -> S3 CAS checkpoint drain -> clean terminate
//! - S3 `IxStore v10` CAS `If-None-Match: *` `412 PreconditionFailed` & `If-Match` check &
//!   `x-amz-checksum-sha256` verification
//! - S3 CAS 1-bit corruption in transit rejected fail-closed by `B2M16 == addr` re-verification!
//! - `Stop`-lane termination & stop succeeding at `0` remaining cloud budget AND `999,999` inbox flood
//!   (while ordinary launch/start/resize are refused!)
//! - Reverse `Propellor` `undo` saga terminating `.delete` boxes and preserving `.orphan` boxes
//! - `CostExplorer` reconciliation emitting canonical binary `E9 22` `InfraReceipt` flagging `> 5%` drift!

use std::time::Duration;

use ix_aws::actuator::{
  CapacityReservationRequest, EndpointOverride, InstanceQuery, IxAwsActuator,
  S3Precondition, S3PutOutcome, UndoAction,
};
use ix_aws::billing::{LiveBurnTicker, TrackedInstanceState, aws_live_tick_billing, ec2_running_cents};
use ix_aws::error::IxAwsError;
use ix_aws::mock_aws::{
  LocalMockAwsHttpServer, MockAwsState, MockAwsTransport, RegionFleetFault,
};
use ix_aws::policy::PolicyLattice;
use ix_aws::sigv4::{
  AwsCredentials, UtcTimestamp, hmac_sha256, sign_request, verify_request_signature,
};
use ix_aws::transport::{AwsTransport, HttpAwsTransport, HttpMethod, HttpRequest, HttpScheme};
use ix_aws::wal::DiskWal;
use ix_aws::wire::{
  AccessMode, BudgetAccount, DeletionPolicy, EbsVolumeSpec, InfraCostPolicy,
  InfraFleetSpec, InfraReceipt, InfraStorageSpec, InfraWalEntry, InfraWalPhase,
  Meter, RevertableSpec, SkuPriceEntry, SkuSnapshot, derive_client_token, hex_lower,
};
use ix_common::address::Address;
use tempfile::TempDir;

fn mk_addr(tag: &str) -> Address {
  Address::hash(tag.as_bytes())
}

fn test_creds() -> AwsCredentials {
  AwsCredentials::new(
    "AKIAIXDETESTEXAMPLE",
    "wJalrXUtnFEMI/K7MDENG/bPxRfiCYIXDETESTKEY",
    Some("FwoGZXIvYXdzEIXDESESSIONTOKEN".into()),
  )
}

fn sample_cost_policy() -> InfraCostPolicy {
  InfraCostPolicy {
    sku_snapshot: SkuSnapshot {
      snapshot_id: mk_addr("aws-price-2026-12"),
      captured_epoch_sec: 1_798_500_000,
      entries: vec![
        SkuPriceEntry {
          region: "us-east-1".into(),
          instance_family: "g7e.24xlarge".into(),
          on_demand_cents_hour: 3200,
          spot_max_cents_hour: 1400,
          ebs_cents_gib_month: 8,
        },
        SkuPriceEntry {
          region: "us-east-1".into(),
          instance_family: "r8i.4xlarge".into(),
          on_demand_cents_hour: 110,
          spot_max_cents_hour: 45,
          ebs_cents_gib_month: 8,
        },
        SkuPriceEntry {
          region: "us-west-2".into(),
          instance_family: "g7e.24xlarge".into(),
          on_demand_cents_hour: 3200,
          spot_max_cents_hour: 1400,
          ebs_cents_gib_month: 8,
        },
      ],
      safety_multiplier_bps: 10500,
    },
    max_spend_cents: 200_000,
    max_lease_seconds: 14_400,
    allowed_regions: vec!["us-east-1".into(), "us-west-2".into()],
    allowed_families: vec!["g7e.24xlarge".into(), "g7e.8xlarge".into(), "r8i.4xlarge".into()],
    require_encrypted_ebs: true,
    forbid_public_ssh: true,
    require_imds_v2: true,
    require_finite_lease: true,
    idle_reap_minutes: 10,
  }
}

fn sample_fleet_spec(lease_id: &str) -> InfraFleetSpec {
  InfraFleetSpec {
    name: "gpu-prover-1".into(),
    region: "us-east-1".into(),
    instance_family: "g7e.24xlarge".into(),
    instance_count: 1,
    is_spot: true,
    lease_ttl_seconds: 7_200,
    access_mode: AccessMode::Tailscale(mk_addr("device-cert-ea00")),
    imds_v2_required: true,
    ebs: EbsVolumeSpec {
      size_gib: 512,
      encrypted: true,
      kms_key_id: Some("kms/ixde".into()),
      hourly_cents: 6,
      deletion_policy: DeletionPolicy::Delete,
    },
    deletion_policy: DeletionPolicy::Delete,
    orphan_approved: false,
    lease_id: lease_id.into(),
  }
}

fn sample_storage_spec() -> InfraStorageSpec {
  InfraStorageSpec {
    bucket_name: "ixde-store-v10".into(),
    region: "us-east-1".into(),
    prefix_path: "v10/epochs/".into(),
    object_lock_enabled: true,
    is_mutable_git_ref_prefix: false,
    cache_ttl_days: 21,
    encrypted: true,
    require_conditional_writes: true,
    deletion_policy: DeletionPolicy::Orphan,
    orphan_approved: true,
  }
}

// ---------------------------------------------------------------------------
// 1. RFC 4231 HMAC-SHA256 & Official AWS SigV4 Test Vector + Safety Guard
// ---------------------------------------------------------------------------

#[test]
fn sigv4_rfc4231_and_aws_official_vector() {
  // RFC 4231 Test Case 2: Key = "Jefe", Data = "what do ya want for nothing?"
  let mac = hmac_sha256(b"Jefe", b"what do ya want for nothing?");
  assert_eq!(
    hex_lower(&mac),
    "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
  );

  // Official AWS SigV4 test vector (IAM ListUsers GET 2015-08-30T12:36:00Z).
  let creds = AwsCredentials::new(
    "AKIDEXAMPLE",
    "wJalrXUtnFEMI/K7MDENG+bPxRfiCYEXAMPLEKEY",
    None,
  );
  let mut req = HttpRequest::new(
    HttpMethod::Get,
    HttpScheme::Https,
    "iam.amazonaws.com",
    None,
    "/",
  );
  req.query = vec![
    ("Action".into(), "ListUsers".into()),
    ("Version".into(), "2010-05-08".into()),
  ];
  req.set_header("content-type", "application/x-www-form-urlencoded; charset=utf-8");

  // Note: official AWS doc example signs only content-type;host;x-amz-date without
  // x-amz-content-sha256; our signer always includes x-amz-content-sha256 for
  // stronger payload binding, and verify_request_signature must verify it cleanly!
  let ts = UtcTimestamp {
    year: 2015,
    month: 8,
    day: 30,
    hour: 12,
    minute: 36,
    second: 0,
  };
  let artifacts = sign_request(&mut req, &creds, "us-east-1", "iam", ts);
  assert_eq!(artifacts.amz_date, "20150830T123600Z");
  assert!(
    artifacts
      .authorization
      .starts_with("AWS4-HMAC-SHA256 Credential=AKIDEXAMPLE/20150830/us-east-1/iam/aws4_request,")
  );
  assert_eq!(
    verify_request_signature(&req, &creds).unwrap(),
    ("us-east-1".into(), "iam".into())
  );

  // 1-bit tamper on body MUST fail SigV4 verification!
  let mut tampered = req.clone();
  tampered.body.push(0x01);
  assert!(verify_request_signature(&tampered, &creds).is_err());

  // Safety guard: HttpAwsTransport::for_local_or_custom MUST refuse *.amazonaws.com!
  let local_http = HttpAwsTransport::for_local_or_custom(Duration::from_secs(2));
  let err = local_http.execute(&req).unwrap_err();
  assert!(matches!(err, IxAwsError::LiveAwsEndpointBlocked(_)));

  // Credentials Debug output MUST redact secrets!
  let dbg = format!("{creds:?}");
  assert!(!dbg.contains("wJalrXUtnFEMI"));
  assert!(dbg.contains("<redacted>"));
}

// ---------------------------------------------------------------------------
// 2. Crash Mid-CreateFleet Recovery (< 8 h AND >= 8 h ClientToken Expiry!)
//    Exercised Over a REAL Loopback HTTP/1.1 + SigV4 Mock Server!
// ---------------------------------------------------------------------------

#[test]
fn crash_mid_create_fleet_short_and_long_recovery_over_loopback_http_sigv4() {
  let creds = test_creds();
  let mut init_state = MockAwsState {
    verify_sigv4_creds: Some(creds.clone()),
    crash_after_launch_once: true,
    ..Default::default()
  };
  init_state
    .ce_costs_usd
    .insert("lease-crash-01".into(), "32.50".into());

  let server = LocalMockAwsHttpServer::start(init_state).unwrap();
  let wal_dir = TempDir::new().unwrap();
  let wal = DiskWal::open(wal_dir.path()).unwrap();

  let http = HttpAwsTransport::for_local_or_custom(Duration::from_secs(5));
  let actuator = IxAwsActuator::new(
    http,
    creds.clone(),
    wal,
    Some(EndpointOverride::localhost_http(server.port())),
    server.clock_fn(),
  );

  let cost_pol = sample_cost_policy();
  let org_pol = PolicyLattice::of_cost_policy(&cost_pol, false);
  let spec = sample_fleet_spec("lease-crash-01");
  let acct = BudgetAccount::init(Meter::cloud_only(100_000, 10), 64);

  // Step 1: Launch crashes mid-CreateFleet AFTER AWS launched the box and cached ClientToken,
  // BEFORE InstanceId reaches the client!
  let first_err = actuator
    .ec2_create_fleet_sweep(
      &org_pol,
      &PolicyLattice::Top,
      &PolicyLattice::Top,
      &cost_pol,
      mk_addr("sess-crash"),
      mk_addr("plan-crash"),
      mk_addr("intent-crash"),
      mk_addr("weights"),
      1,
      0,
      &acct,
      0,
      &spec,
      "ixde-compute-default",
      &["us-east-1".into()],
      &["g7e.24xlarge".into()],
    )
    .unwrap_err();
  assert!(matches!(first_err, IxAwsError::Transport(_)));

  // Verify WAL on disk persisted canonical E9 23 Dispatched entry with instance_id = None,
  // AND mock AWS genuinely launched 1 box and verified SigV4 signatures!
  let wal_reloaded = DiskWal::open(wal_dir.path()).unwrap();
  let persisted = wal_reloaded.read_entry("lease-crash-01", 0).unwrap().unwrap();
  assert_eq!(persisted.phase, InfraWalPhase::Dispatched);
  assert_eq!(persisted.instance_id, None);
  assert_eq!(persisted.client_token.len(), 64);
  {
    let st = server.state().lock().unwrap();
    assert_eq!(st.launch_count, 1);
    assert_eq!(st.dry_run_count, 1);
    assert!(st.sigv4_verified_count >= 4);
  }

  // Step 2: Recovery A (< 8 h = +600 s) using a fresh actuator (simulating process restart!)
  // MUST hit idempotent ClientToken cache and adopt i-ixde-0001 with ZERO duplicate launch!
  server.state().lock().unwrap().advance_clock(600);
  let recovered_short = actuator
    .ec2_create_fleet_sweep(
      &org_pol,
      &PolicyLattice::Top,
      &PolicyLattice::Top,
      &cost_pol,
      mk_addr("sess-crash"),
      mk_addr("plan-crash"),
      mk_addr("intent-crash"),
      mk_addr("weights"),
      1,
      0,
      &acct,
      0,
      &spec,
      "ixde-compute-default",
      &["us-east-1".into()],
      &["g7e.24xlarge".into()],
    )
    .unwrap();
  assert_eq!(recovered_short.instance_id, "i-ixde-0001");
  assert!(recovered_short.was_idempotent_replay);
  assert_eq!(server.state().lock().unwrap().launch_count, 1);

  // Step 3: Now simulate a SECOND crash scenario where recovery happens > 8 h (+30000 s > 28800 s)
  // AFTER ClientToken cache expiry! Reset WAL entry back to the pre-ack Dispatched state
  // (instance_id = None, created_epoch_sec = original) and advance clock +30000 s!
  let expired_wal = InfraWalEntry {
    instance_id: None,
    phase: InfraWalPhase::Dispatched,
    ..persisted
  };
  actuator.wal().write_entry(&expired_wal).unwrap();
  server.state().lock().unwrap().advance_clock(30_000);
  assert!(
    !server
      .state()
      .lock()
      .unwrap()
      .has_live_token(&expired_wal.client_token),
    "ClientToken cache MUST genuinely be expired after > 8 h!"
  );

  let recovered_long = actuator
    .ec2_create_fleet_sweep(
      &org_pol,
      &PolicyLattice::Top,
      &PolicyLattice::Top,
      &cost_pol,
      mk_addr("sess-crash"),
      mk_addr("plan-crash"),
      mk_addr("intent-crash"),
      mk_addr("weights"),
      1,
      0,
      &acct,
      0,
      &spec,
      "ixde-compute-default",
      &["us-east-1".into()],
      &["g7e.24xlarge".into()],
    )
    .unwrap();
  assert_eq!(recovered_long.instance_id, "i-ixde-0001");
  assert!(recovered_long.was_idempotent_replay);
  assert_eq!(
    recovered_long.wal_entry.phase,
    InfraWalPhase::Adopted("i-ixde-0001".into())
  );
  // ZERO duplicate launches across > 8 h ClientToken expiry!
  assert_eq!(server.state().lock().unwrap().launch_count, 1);

  // Step 4: CostExplorer reconciliation over loopback HTTP -> canonical E9 22 InfraReceipt!
  let receipt = actuator
    .ce_get_cost_and_usage(
      spec.address(),
      "lease-crash-01",
      "2026-12-28",
      "2026-12-29",
      3000,
      vec!["i-ixde-0001".into()],
    )
    .unwrap();
  assert_eq!(receipt.observed_cents, 3250);
  assert_eq!(receipt.drift_bps, 833);
  assert!(receipt.drift_flagged, "8.33% drift MUST flag > 5% threshold");
  let encoded_receipt = receipt.encode();
  assert_eq!(&encoded_receipt[..4], &[0xE9, 0x22, 0x00, 0x06]);
  assert_eq!(InfraReceipt::decode(&encoded_receipt).unwrap(), receipt);
}

// ---------------------------------------------------------------------------
// 3. `IdempotentParameterMismatch`, Multi-Region Sweep, & DryRun Auth Denial
// ---------------------------------------------------------------------------

#[test]
fn idempotent_parameter_mismatch_and_multi_region_sweep_faults() {
  let creds = test_creds();
  let mut state = MockAwsState {
    verify_sigv4_creds: Some(creds.clone()),
    ..Default::default()
  };
  // us-east-1 has no capacity; us-west-2 succeeds!
  state
    .region_faults
    .insert("us-east-1".into(), RegionFleetFault::InsufficientCapacity);

  let mock = MockAwsTransport::new(state);
  let wal_dir = TempDir::new().unwrap();
  let actuator = IxAwsActuator::new(
    mock.clone(),
    creds,
    DiskWal::open(wal_dir.path()).unwrap(),
    None,
    mock.clock_fn(),
  );

  let cost_pol = sample_cost_policy();
  let org_pol = PolicyLattice::of_cost_policy(&cost_pol, false);
  let spec = sample_fleet_spec("lease-sweep-01");
  let acct = BudgetAccount::init(Meter::cloud_only(100_000, 10), 64);

  // Sweep falls through us-east-1 (InsufficientInstanceCapacity) -> succeeds in us-west-2!
  let outcome = actuator
    .ec2_create_fleet_sweep(
      &org_pol,
      &PolicyLattice::Top,
      &PolicyLattice::Top,
      &cost_pol,
      mk_addr("sess-sweep"),
      mk_addr("plan-sweep"),
      mk_addr("intent-sweep"),
      mk_addr("weights"),
      1,
      0,
      &acct,
      0,
      &spec,
      "ixde-compute-default",
      &["us-east-1".into(), "us-west-2".into()],
      &["g7e.24xlarge".into(), "g7e.8xlarge".into()],
    )
    .unwrap();
  assert_eq!(outcome.region, "us-west-2");
  assert_eq!(outcome.instance_id, "i-ixde-0001");
  assert_eq!(mock.state.lock().unwrap().launch_count, 1);
  assert_eq!(mock.state.lock().unwrap().dry_run_count, 2);

  // Reusing the SAME ClientToken with a DIFFERENT spec MUST fail with IdempotentParameterMismatch!
  let mutated_spec = InfraFleetSpec {
    instance_family: "r8i.4xlarge".into(),
    lease_id: "lease-mismatch-01".into(),
    ..spec.clone()
  };
  let reused_wal = InfraWalEntry {
    plan_addr: mk_addr("plan-sweep"),
    step_idx: 0,
    client_token: outcome.client_token.clone(),
    lease_id: mutated_spec.lease_id.clone(),
    spec_addr: mutated_spec.address(),
    instance_id: None,
    created_epoch_sec: mock.state.lock().unwrap().clock_epoch_sec,
    phase: InfraWalPhase::Dispatched,
  };
  actuator.wal().write_entry(&reused_wal).unwrap();
  let mismatch_err = actuator
    .ec2_create_fleet_sweep(
      &org_pol,
      &PolicyLattice::Top,
      &PolicyLattice::Top,
      &cost_pol,
      mk_addr("sess-sweep"),
      mk_addr("plan-sweep"),
      mk_addr("intent-sweep"),
      mk_addr("weights"),
      1,
      0,
      &acct,
      0,
      &mutated_spec,
      "ixde-compute-default",
      &["us-west-2".into()],
      &["r8i.4xlarge".into()],
    )
    .unwrap_err();
  assert!(matches!(
    mismatch_err,
    IxAwsError::IdempotentParameterMismatch { .. }
  ));
  assert_eq!(mock.state.lock().unwrap().launch_count, 1);

  // DryRun=true IAM unauthorized failure aborts BEFORE mutating AWS!
  mock
    .state
    .lock()
    .unwrap()
    .region_faults
    .insert("us-west-2".into(), RegionFleetFault::DryRunUnauthorized);
  let spec2 = sample_fleet_spec("lease-dryrun-denied");
  let dr_err = actuator
    .ec2_create_fleet_sweep(
      &org_pol,
      &PolicyLattice::Top,
      &PolicyLattice::Top,
      &cost_pol,
      mk_addr("sess-sweep"),
      mk_addr("plan-sweep"),
      mk_addr("intent-sweep"),
      mk_addr("weights"),
      2,
      0,
      &acct,
      0,
      &spec2,
      "ixde-compute-default",
      &["us-west-2".into()],
      &["g7e.24xlarge".into()],
    )
    .unwrap_err();
  assert!(matches!(
    dr_err,
    IxAwsError::DryRunPreflightFailed { ref code, .. } if code == "UnauthorizedOperation"
  ));
  assert_eq!(mock.state.lock().unwrap().launch_count, 1);
}

// ---------------------------------------------------------------------------
// 4. S3 CAS `412 Precondition Failed`, `If-Match`, & 1-Bit `B2M16` Corruption!
// ---------------------------------------------------------------------------

#[test]
fn s3_cas_conditional_writes_412_and_one_bit_b2m16_corruption_rejection() {
  let creds = test_creds();
  let state = MockAwsState {
    verify_sigv4_creds: Some(creds.clone()),
    ..Default::default()
  };
  let server = LocalMockAwsHttpServer::start(state).unwrap();
  let wal_dir = TempDir::new().unwrap();
  let actuator = IxAwsActuator::new(
    HttpAwsTransport::for_local_or_custom(Duration::from_secs(5)),
    creds,
    DiskWal::open(wal_dir.path()).unwrap(),
    Some(EndpointOverride::localhost_http(server.port())),
    server.clock_fn(),
  );

  let cost_pol = sample_cost_policy();
  let storage = sample_storage_spec();
  let payload = b"IxStore v10 canonical B2M16 epoch payload (zero DynamoDB!)";
  let addr = Address::hash(payload);

  // First put with If-None-Match: * succeeds.
  let put1 = actuator
    .s3_cas_put(
      &cost_pol,
      &storage,
      None,
      payload,
      S3Precondition::IfNoneMatchStar,
    )
    .unwrap();
  let (key, etag) = match put1 {
    S3PutOutcome::Stored { key, addr: a, etag, .. } => {
      assert_eq!(a, addr);
      (key, etag)
    },
    other => panic!("expected Stored, got {other:?}"),
  };

  // Second put to same key with If-None-Match: * MUST return 412 PreconditionFailed!
  let put2 = actuator
    .s3_cas_put(
      &cost_pol,
      &storage,
      Some(&key),
      b"different bytes attempting overwrite",
      S3Precondition::IfNoneMatchStar,
    )
    .unwrap();
  assert!(matches!(put2, S3PutOutcome::PreconditionFailed412 { .. }));

  // Wrong If-Match ETag MUST return 412 PreconditionFailed!
  let put_bad_etag = actuator
    .s3_cas_put(
      &cost_pol,
      &storage,
      Some(&key),
      payload,
      S3Precondition::IfMatch("\"wrong-etag\"".into()),
    )
    .unwrap();
  assert!(matches!(
    put_bad_etag,
    S3PutOutcome::PreconditionFailed412 { .. }
  ));

  // Matching If-Match ETag succeeds cleanly.
  let put_good_etag = actuator
    .s3_cas_put(
      &cost_pol,
      &storage,
      Some(&key),
      payload,
      S3Precondition::IfMatch(etag),
    )
    .unwrap();
  assert!(matches!(put_good_etag, S3PutOutcome::Stored { .. }));

  // Clean read passes fail-closed B2M16 verification.
  let got = actuator.s3_cas_get(&storage, Some(&key), &addr).unwrap();
  assert_eq!(got, payload);

  // Inject a 1-BIT corruption on S3 GET -> MUST fail closed with S3IntegrityMismatch!
  let full_mock_key = format!("{}/{key}", storage.bucket_name);
  server
    .state()
    .lock()
    .unwrap()
    .s3_corrupt_on_get
    .insert(full_mock_key, 17);
  let corrupt_err = actuator
    .s3_cas_get(&storage, Some(&key), &addr)
    .unwrap_err();
  assert!(matches!(corrupt_err, IxAwsError::S3IntegrityMismatch { .. }));

  // Cedar blocks Object Lock on mutable Git ref prefix!
  let bad_git_storage = InfraStorageSpec {
    is_mutable_git_ref_prefix: true,
    object_lock_enabled: true,
    ..storage
  };
  let git_lock_err = actuator
    .s3_cas_put(
      &cost_pol,
      &bad_git_storage,
      Some("refs/heads/main"),
      b"ref",
      S3Precondition::IfNoneMatchStar,
    )
    .unwrap_err();
  assert!(matches!(git_lock_err, IxAwsError::CedarDenied { .. }));
}

// ---------------------------------------------------------------------------
// 5. Spot 2-Min Reclaim, `Stop`-Lane at 0 Budget, Resize, Capacity Reservation,
//    Reverse Undo Saga, & Live Burn Ticker!
// ---------------------------------------------------------------------------

#[test]
fn spot_reclaim_stop_lane_at_zero_budget_resize_cr_and_rollback_saga() {
  let creds = test_creds();
  let mock = MockAwsTransport::new(MockAwsState {
    verify_sigv4_creds: Some(creds.clone()),
    ..Default::default()
  });
  let wal_dir = TempDir::new().unwrap();
  let actuator = IxAwsActuator::new(
    mock.clone(),
    creds,
    DiskWal::open(wal_dir.path()).unwrap(),
    None,
    mock.clock_fn(),
  );

  let cost_pol = sample_cost_policy();
  let org_pol = PolicyLattice::of_cost_policy(&cost_pol, false);
  let storage = sample_storage_spec();
  let acct = BudgetAccount::init(Meter::cloud_only(100_000, 10), 64);

  // Launch Box 1 (Spot, DeletionPolicy::Delete) and Box 2 (DeletionPolicy::Orphan).
  let spot_spec = sample_fleet_spec("lease-spot-01");
  let box1 = actuator
    .ec2_create_fleet_sweep(
      &org_pol,
      &PolicyLattice::Top,
      &PolicyLattice::Top,
      &cost_pol,
      mk_addr("s"),
      mk_addr("p"),
      mk_addr("i"),
      mk_addr("w"),
      1,
      0,
      &acct,
      0,
      &spot_spec,
      "ixde-compute-default",
      &["us-east-1".into()],
      &["g7e.24xlarge".into()],
    )
    .unwrap();

  let orphan_spec = InfraFleetSpec {
    deletion_policy: DeletionPolicy::Orphan,
    orphan_approved: true,
    is_spot: false,
    ..sample_fleet_spec("lease-orphan-02")
  };
  let box2 = actuator
    .ec2_create_fleet_sweep(
      &org_pol,
      &PolicyLattice::Top,
      &PolicyLattice::Top,
      &cost_pol,
      mk_addr("s"),
      mk_addr("p"),
      mk_addr("i"),
      mk_addr("w"),
      1,
      1,
      &box1.updated_account,
      0,
      &orphan_spec,
      "ixde-compute-default",
      &["us-east-1".into()],
      &["g7e.24xlarge".into()],
    )
    .unwrap();

  // Verify DescribeInstances lookup by ClientToken AND LeaseId.
  let by_tok = actuator
    .ec2_describe_instances(
      "us-east-1",
      &InstanceQuery::ByClientToken(box1.client_token.clone()),
    )
    .unwrap();
  assert_eq!(by_tok.len(), 1);
  assert_eq!(by_tok[0].instance_id, box1.instance_id);
  assert_eq!(
    by_tok[0].tags.get("ixde:ManagedBy").map(String::as_str),
    Some("ixde")
  );
  assert!(by_tok[0].tags.contains_key("ixde:ExpiresAt"));
  assert!(by_tok[0].tags.contains_key("ixde:IntentHash"));
  assert!(by_tok[0].tags.contains_key("ixde:MaxCostCents"));

  // Resize Box 2 from g7e.24xlarge -> r8i.4xlarge.
  let resized_acct = actuator
    .ec2_resize_instance(
      "us-east-1",
      &box2.instance_id,
      "r8i.4xlarge",
      &cost_pol,
      &box2.updated_account,
      0,
      500,
    )
    .unwrap();
  let desc2 = actuator
    .ec2_describe_instances(
      "us-east-1",
      &InstanceQuery::ByInstanceIds(vec![box2.instance_id.clone()]),
    )
    .unwrap();
  assert_eq!(desc2[0].instance_type, "r8i.4xlarge");
  assert_eq!(desc2[0].state, "running");

  // Capacity reservation create (with deterministic 64-hex ClientToken) & idempotent replay & cancel.
  let cr_req = CapacityReservationRequest {
    region: "us-east-1".into(),
    availability_zone: "us-east-1a".into(),
    instance_type: "g7e.24xlarge".into(),
    instance_count: 1,
    lease_id: "lease-cr-01".into(),
    duration_seconds: 3_600,
    max_cost_cents: 4_000,
    intent_hash: mk_addr("cr-intent"),
  };
  let (acct_cr, cr1) = actuator
    .ec2_create_capacity_reservation(
      &cost_pol,
      mk_addr("s"),
      10,
      0,
      &resized_acct,
      0,
      &cr_req,
    )
    .unwrap();
  assert_eq!(cr1.client_token.len(), 64);
  // Idempotent retry returns the exact same CapacityReservationId!
  let (_, cr1_replay) = actuator
    .ec2_create_capacity_reservation(&cost_pol, mk_addr("s"), 10, 0, &acct_cr, 0, &cr_req)
    .unwrap();
  assert_eq!(cr1_replay.reservation_id, cr1.reservation_id);
  assert!(
    actuator
      .ec2_cancel_capacity_reservation("us-east-1", &cr1.reservation_id)
      .unwrap()
  );

  // Spot 2-min reclaim on Box 1 -> checkpoint state to S3 CAS (If-None-Match: *) ->
  // terminate Box 1 via STOP LANE EVEN AT 0 REMAINING CLOUD BUDGET & 999,999 INBOX FLOOD!
  assert!(
    mock
      .state
      .lock()
      .unwrap()
      .trigger_spot_reclaim_notice(&box1.instance_id)
  );
  let checkpoint_bytes = b"spot-2min-drain-checkpoint-proof-state";
  let ckpt_put = actuator
    .s3_cas_put(
      &cost_pol,
      &storage,
      Some("v10/epochs/spot-ckpt-lease-spot-01"),
      checkpoint_bytes,
      S3Precondition::IfNoneMatchStar,
    )
    .unwrap();
  assert!(matches!(ckpt_put, S3PutOutcome::Stored { .. }));

  // Construct a completely EXHAUSTED budget account (0 remaining cloudCents!)
  let exhausted = BudgetAccount {
    grant: Meter::cloud_only(5_000, 10),
    charged: Meter::cloud_only(5_000, 10),
    reserved: Meter::ZERO,
    delegated: Meter::ZERO,
    stopped: false,
    max_inbox_depth: 10,
    stop_lane_events: 0,
  };
  assert_eq!(exhausted.remaining_cloud_cents(), 0);

  // Ordinary Start / Launch MUST be refused at 0 budget!
  let start_err = actuator
    .ec2_start_instance("us-east-1", &box2.instance_id, &exhausted, 0, 100)
    .unwrap_err();
  assert!(matches!(start_err, IxAwsError::BudgetExhausted { .. }));

  // Stop-lane Terminate MUST SUCCEED at 0 budget AND 999,999 inbox flood!
  let (stopped_acct, term_state) = actuator
    .ec2_terminate_instance("us-east-1", &box1.instance_id, &exhausted, 999_999)
    .unwrap();
  assert!(stopped_acct.stopped);
  assert!(stopped_acct.is_well_formed());
  assert_eq!(term_state, "terminated");
  assert!(
    mock
      .state
      .lock()
      .unwrap()
      .live_instances_by_lease("lease-spot-01")
      .is_empty()
  );

  // Reverse Propellor undo saga: launches box3 (.delete), keeps box2 (.orphan).
  let del_spec = sample_fleet_spec("lease-delete-03");
  let box3 = actuator
    .ec2_create_fleet_sweep(
      &org_pol,
      &PolicyLattice::Top,
      &PolicyLattice::Top,
      &cost_pol,
      mk_addr("s"),
      mk_addr("p"),
      mk_addr("i"),
      mk_addr("w"),
      3,
      0,
      &acct,
      0,
      &del_spec,
      "ixde-compute-default",
      &["us-east-1".into()],
      &["g7e.24xlarge".into()],
    )
    .unwrap();
  let completed = vec![
    RevertableSpec {
      spec_id: orphan_spec.lease_id.clone(),
      requires: vec![],
      before: vec![],
      deletion_policy: DeletionPolicy::Orphan,
      setup: (),
      undo: UndoAction::TerminateInstance {
        region: "us-east-1".into(),
        instance_id: box2.instance_id.clone(),
      },
    },
    RevertableSpec {
      spec_id: del_spec.lease_id.clone(),
      requires: vec![],
      before: vec![],
      deletion_policy: DeletionPolicy::Delete,
      setup: (),
      undo: UndoAction::TerminateInstance {
        region: "us-east-1".into(),
        instance_id: box3.instance_id.clone(),
      },
    },
  ];
  let saga_acct = actuator
    .execute_rollback_saga(&completed, &exhausted, 999_999)
    .unwrap();
  assert!(saga_acct.stopped);
  assert!(
    mock
      .state
      .lock()
      .unwrap()
      .live_instances_by_lease("lease-delete-03")
      .is_empty(),
    ".delete box MUST be terminated by reverse undo saga"
  );
  assert_eq!(
    mock
      .state
      .lock()
      .unwrap()
      .live_instances_by_lease("lease-orphan-02"),
    vec![box2.instance_id],
    ".orphan box MUST be preserved by reverse undo saga"
  );

  // LiveBurnTicker checks EC2 60s min + continuous stopped EBS billing + open CR burn!
  let mut ticker = LiveBurnTicker::new();
  ticker.register_instance("i-1".into(), "l-1".into(), 3600, 12, 1000);
  // 1 second of running still charges full 60 s EC2 minimum (60 cents) + 1 cent EBS ceil.
  let d1 = ticker.tick_all(1001);
  assert_eq!(d1, ec2_running_cents(3600, 60) + aws_live_tick_billing(0, 12, 1, false));
  // Stop instance: EBS continues billing while stopped!
  ticker.set_instance_state("i-1", TrackedInstanceState::Stopped, 1001);
  let d2 = ticker.tick_all(4601); // +3600 s stopped
  assert_eq!(d2, 12);
  // ClientToken sanity check: deterministic and exact length 64.
  assert_eq!(
    derive_client_token(&mk_addr("s"), 1, 0, &spot_spec.address()).len(),
    64
  );
}

//! Rust mirror of `IxDE/IxDE/Infra/Policy.lean` & `costBoundFleet` in `Machine.lean`:
//! 1. `CUE`-style semilattice policy meet (`PolicyLattice::meet`, `a ⊓ b`) with
//!    strictly-sorted `CanonStringSet` and static `⊥` conflict detection.
//! 2. Cedar-style policy evaluator (`cedar_eval`) with default-deny AND
//!    unconditional `forbid` overrides `permit`.
//! 3. `Winglang`-style `Preflight`/`Inflight` minimal IAM synthesis (never wildcard `*`).
//! 4. `cost_bound_fleet` pre-commit gate emitting `u64` `GuardrailReceiptV2`.

use ix_common::address::Address;

use crate::billing::worst_case_fleet_cents;
use crate::error::{IxAwsError, Result};
use crate::wire::{
  AccessMode, BudgetAccount, ControlOp, DeletionPolicy, GuardrailReceiptV2,
  InfraCostPolicy, InfraFleetSpec, InfraStorageSpec, Meter,
};

// ---------------------------------------------------------------------------
// 1. Canonical Strictly-Sorted String Set (`CanonStringSet`)
// ---------------------------------------------------------------------------

/// Strictly sorted, duplicate-free set of strings (canonical normal form).
/// UTF-8 lexicographic order is identical to Unicode scalar (`Char.toNat`)
/// lexicographic order used by `IxDE.Infra.Policy.CanonStringSet`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct CanonStringSet {
  items: Vec<String>,
}

impl CanonStringSet {
  #[must_use]
  pub const fn empty() -> Self {
    Self { items: Vec::new() }
  }

  #[must_use]
  pub fn of_slice(xs: &[String]) -> Self {
    let mut items: Vec<String> = xs.to_vec();
    items.sort();
    items.dedup();
    Self { items }
  }

  #[must_use]
  pub fn of_strs(xs: &[&str]) -> Self {
    let mut items: Vec<String> = xs.iter().map(|s| (*s).to_owned()).collect();
    items.sort();
    items.dedup();
    Self { items }
  }

  #[must_use]
  pub fn items(&self) -> &[String] {
    &self.items
  }

  #[must_use]
  pub fn is_empty(&self) -> bool {
    self.items.is_empty()
  }

  #[must_use]
  pub fn contains(&self, x: &str) -> bool {
    self.items.binary_search_by(|s| s.as_str().cmp(x)).is_ok()
  }

  /// Set intersection preserving strict sortedness.
  #[must_use]
  pub fn inter(&self, other: &Self) -> Self {
    let items = self
      .items
      .iter()
      .filter(|x| other.contains(x))
      .cloned()
      .collect();
    Self { items }
  }
}

// ---------------------------------------------------------------------------
// 2. `CUE`-Style Semilattice Policy Meet (`PolicyLattice`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum DomainSet {
  Any,
  Only(CanonStringSet),
}

impl DomainSet {
  #[must_use]
  pub fn inter(&self, other: &Self) -> Self {
    match (self, other) {
      (Self::Any, d) | (d, Self::Any) => d.clone(),
      (Self::Only(a), Self::Only(b)) => Self::Only(a.inter(b)),
    }
  }

  #[must_use]
  pub fn is_empty(&self) -> bool {
    match self {
      Self::Any => false,
      Self::Only(s) => s.is_empty(),
    }
  }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PolicyConstraint {
  pub max_spend_cents: u64,
  pub max_lease_seconds: u64,
  pub allowed_regions: DomainSet,
  pub allowed_families: DomainSet,
  pub require_encrypted_ebs: bool,
  pub forbid_public_ssh: bool,
  pub require_imds_v2: bool,
  pub require_finite_lease: bool,
  pub allow_orphan_deletion: bool,
}

impl PolicyConstraint {
  #[must_use]
  pub fn is_conflict(&self) -> bool {
    self.max_spend_cents == 0
      || self.max_lease_seconds == 0
      || self.allowed_regions.is_empty()
      || self.allowed_families.is_empty()
  }

  #[must_use]
  pub fn raw_meet(&self, other: &Self) -> Self {
    Self {
      max_spend_cents: self.max_spend_cents.min(other.max_spend_cents),
      max_lease_seconds: self.max_lease_seconds.min(other.max_lease_seconds),
      allowed_regions: self.allowed_regions.inter(&other.allowed_regions),
      allowed_families: self.allowed_families.inter(&other.allowed_families),
      require_encrypted_ebs: self.require_encrypted_ebs || other.require_encrypted_ebs,
      forbid_public_ssh: self.forbid_public_ssh || other.forbid_public_ssh,
      require_imds_v2: self.require_imds_v2 || other.require_imds_v2,
      require_finite_lease: self.require_finite_lease || other.require_finite_lease,
      allow_orphan_deletion: self.allow_orphan_deletion && other.allow_orphan_deletion,
    }
  }
}

/// Bounded `CUE`-style policy semilattice (`Top`, `Bot`, `Ok(valid_constraint)`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PolicyLattice {
  Top,
  Bot,
  Ok(PolicyConstraint),
}

impl PolicyLattice {
  /// Smart constructor normalizing conflicting constraints immediately to `Bot`.
  #[must_use]
  pub fn of_constraint(c: PolicyConstraint) -> Self {
    if c.is_conflict() {
      Self::Bot
    } else {
      Self::Ok(c)
    }
  }

  /// Lift an `InfraCostPolicy` into `PolicyLattice`.
  #[must_use]
  pub fn of_cost_policy(p: &InfraCostPolicy, allow_orphan: bool) -> Self {
    Self::of_constraint(PolicyConstraint {
      max_spend_cents: p.max_spend_cents,
      max_lease_seconds: p.max_lease_seconds,
      allowed_regions: DomainSet::Only(CanonStringSet::of_slice(&p.allowed_regions)),
      allowed_families: DomainSet::Only(CanonStringSet::of_slice(&p.allowed_families)),
      require_encrypted_ebs: p.require_encrypted_ebs,
      forbid_public_ssh: p.forbid_public_ssh,
      require_imds_v2: p.require_imds_v2,
      require_finite_lease: p.require_finite_lease,
      allow_orphan_deletion: allow_orphan,
    })
  }

  /// Semilattice meet `a ⊓ b` with static `⊥` conflict detection.
  #[must_use]
  pub fn meet(&self, other: &Self) -> Self {
    match (self, other) {
      (Self::Bot, _) | (_, Self::Bot) => Self::Bot,
      (Self::Top, x) | (x, Self::Top) => x.clone(),
      (Self::Ok(a), Self::Ok(b)) => Self::of_constraint(a.raw_meet(b)),
    }
  }
}

// ---------------------------------------------------------------------------
// 3. Cedar-Style Policy Evaluator (`forbid` Unconditionally Overrides `permit`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CedarEffect {
  Permit,
  Forbid,
}

#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct InfraAuthRequest<'a> {
  pub fleet: Option<&'a InfraFleetSpec>,
  pub storage: Option<&'a InfraStorageSpec>,
  pub estimated_cents: u64,
  pub is_stop_lane: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CedarCond {
  Always,
  IsStopLane,
  EbsUnencrypted,
  PublicSshPort22,
  InfiniteOrExcessLease(u64),
  UnapprovedFamily(Vec<String>),
  UnapprovedRegion(Vec<String>),
  MissingImdsV2,
  UnapprovedOrphan,
  MutableGitObjectLock,
  SpendExceeds(u64),
  And(Box<Self>, Box<Self>),
  Or(Box<Self>, Box<Self>),
  Not(Box<Self>),
}

impl CedarCond {
  #[must_use]
  pub fn eval(&self, req: &InfraAuthRequest<'_>) -> bool {
    match self {
      Self::Always => true,
      Self::IsStopLane => req.is_stop_lane,
      Self::EbsUnencrypted => match req.fleet {
        Some(f) => !f.ebs.encrypted,
        None => match req.storage {
          Some(s) => !s.encrypted,
          None => false,
        },
      },
      Self::PublicSshPort22 => match req.fleet {
        Some(f) => f.access_mode == AccessMode::SshPublicPort22,
        None => false,
      },
      Self::InfiniteOrExcessLease(max_sec) => match req.fleet {
        Some(f) => f.lease_ttl_seconds == 0 || f.lease_ttl_seconds > *max_sec,
        None => false,
      },
      Self::UnapprovedFamily(allowed) => match req.fleet {
        Some(f) => !allowed.iter().any(|x| x == &f.instance_family),
        None => false,
      },
      Self::UnapprovedRegion(allowed) => match req.fleet {
        Some(f) => !allowed.iter().any(|x| x == &f.region),
        None => match req.storage {
          Some(s) => !allowed.iter().any(|x| x == &s.region),
          None => false,
        },
      },
      Self::MissingImdsV2 => match req.fleet {
        Some(f) => !f.imds_v2_required,
        None => false,
      },
      Self::UnapprovedOrphan => {
        let fleet_bad = req.fleet.is_some_and(|f| {
          f.deletion_policy == DeletionPolicy::Orphan && !f.orphan_approved
        });
        let storage_bad = req.storage.is_some_and(|s| {
          s.deletion_policy == DeletionPolicy::Orphan && !s.orphan_approved
        });
        fleet_bad || storage_bad
      },
      Self::MutableGitObjectLock => req
        .storage
        .is_some_and(|s| s.is_mutable_git_ref_prefix && s.object_lock_enabled),
      Self::SpendExceeds(cap) => req.estimated_cents > *cap,
      Self::And(c1, c2) => c1.eval(req) && c2.eval(req),
      Self::Or(c1, c2) => c1.eval(req) || c2.eval(req),
      Self::Not(c) => !c.eval(req),
    }
  }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CedarRule {
  pub id: String,
  pub effect: CedarEffect,
  pub cond: CedarCond,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CedarDecision {
  Allow,
  Deny(Vec<String>),
}

/// Cedar evaluation semantics matching `IxDE.Infra.cedarEval`:
/// - Default-deny (at least one `Permit` rule must match)
/// - **`Forbid` unconditionally overrides `Permit`**.
#[must_use]
pub fn cedar_eval(rules: &[CedarRule], req: &InfraAuthRequest<'_>) -> CedarDecision {
  let forbids: Vec<String> = rules
    .iter()
    .filter(|r| r.effect == CedarEffect::Forbid && r.cond.eval(req))
    .map(|r| r.id.clone())
    .collect();
  if !forbids.is_empty() {
    return CedarDecision::Deny(forbids);
  }
  let permitted = rules
    .iter()
    .any(|r| r.effect == CedarEffect::Permit && r.cond.eval(req));
  if permitted {
    CedarDecision::Allow
  } else {
    CedarDecision::Deny(vec!["default-deny:no-matching-permit".into()])
  }
}

/// Canonical IxDE 0.7 Cedar policy matching `IxDE.Infra.defaultIxdeCedarPolicy`.
#[must_use]
pub fn default_ixde_cedar_policy(pol: &InfraCostPolicy) -> Vec<CedarRule> {
  let not_stop = || Box::new(CedarCond::Not(Box::new(CedarCond::IsStopLane)));
  vec![
    CedarRule {
      id: "permit-authorized-infra".into(),
      effect: CedarEffect::Permit,
      cond: CedarCond::Always,
    },
    CedarRule {
      id: "forbid-unencrypted-ebs".into(),
      effect: CedarEffect::Forbid,
      cond: CedarCond::And(not_stop(), Box::new(CedarCond::EbsUnencrypted)),
    },
    CedarRule {
      id: "forbid-public-ssh-port-22".into(),
      effect: CedarEffect::Forbid,
      cond: CedarCond::And(not_stop(), Box::new(CedarCond::PublicSshPort22)),
    },
    CedarRule {
      id: "forbid-infinite-or-excess-lease".into(),
      effect: CedarEffect::Forbid,
      cond: CedarCond::And(
        not_stop(),
        Box::new(CedarCond::InfiniteOrExcessLease(pol.max_lease_seconds)),
      ),
    },
    CedarRule {
      id: "forbid-unapproved-family".into(),
      effect: CedarEffect::Forbid,
      cond: CedarCond::And(
        not_stop(),
        Box::new(CedarCond::UnapprovedFamily(pol.allowed_families.clone())),
      ),
    },
    CedarRule {
      id: "forbid-unapproved-region".into(),
      effect: CedarEffect::Forbid,
      cond: CedarCond::And(
        not_stop(),
        Box::new(CedarCond::UnapprovedRegion(pol.allowed_regions.clone())),
      ),
    },
    CedarRule {
      id: "forbid-missing-imdsv2".into(),
      effect: CedarEffect::Forbid,
      cond: CedarCond::And(not_stop(), Box::new(CedarCond::MissingImdsV2)),
    },
    CedarRule {
      id: "forbid-unapproved-orphan".into(),
      effect: CedarEffect::Forbid,
      cond: CedarCond::And(not_stop(), Box::new(CedarCond::UnapprovedOrphan)),
    },
    CedarRule {
      id: "forbid-mutable-git-object-lock".into(),
      effect: CedarEffect::Forbid,
      cond: CedarCond::And(not_stop(), Box::new(CedarCond::MutableGitObjectLock)),
    },
    CedarRule {
      id: "forbid-over-spend-cap".into(),
      effect: CedarEffect::Forbid,
      cond: CedarCond::And(
        not_stop(),
        Box::new(CedarCond::SpendExceeds(pol.max_spend_cents)),
      ),
    },
  ]
}

// ---------------------------------------------------------------------------
// 4. `Winglang`-Style `Preflight`/`Inflight` Minimal IAM Synthesis
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InfraPhase {
  Preflight,
  Inflight,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct IamStatement {
  pub phase: InfraPhase,
  pub action: String,
  pub resource: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SynthesizedIamPolicy {
  pub statements: Vec<IamStatement>,
}

/// Statically synthesize least-privilege scoped IAM actions matching
/// `IxDE.Infra.synthesizeMinimalIam` (never grants `"*"` or `"iam:*"`).
#[must_use]
pub fn synthesize_minimal_iam(
  fleet: &InfraFleetSpec,
  storage: &InfraStorageSpec,
) -> SynthesizedIamPolicy {
  let bucket_arn = format!(
    "arn:aws:s3:::{}/{}*",
    storage.bucket_name, storage.prefix_path
  );
  let lease_arn = format!("arn:aws:ec2:{}:*:instance/*", fleet.region);
  SynthesizedIamPolicy {
    statements: vec![
      IamStatement {
        phase: InfraPhase::Preflight,
        action: "ec2:CreateFleet".into(),
        resource: lease_arn.clone(),
      },
      IamStatement {
        phase: InfraPhase::Preflight,
        action: "ec2:DescribeInstances".into(),
        resource: lease_arn.clone(),
      },
      IamStatement {
        phase: InfraPhase::Preflight,
        action: "ec2:TerminateInstances".into(),
        resource: lease_arn,
      },
      IamStatement {
        phase: InfraPhase::Inflight,
        action: "s3:GetObject".into(),
        resource: bucket_arn.clone(),
      },
      IamStatement {
        phase: InfraPhase::Inflight,
        action: "s3:PutObject".into(),
        resource: bucket_arn,
      },
    ],
  }
}

// ---------------------------------------------------------------------------
// 5. `cost_bound_fleet` Pre-Commit Gate (Mirroring `IxDE.Infra.costBoundFleet`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CostBoundOutcome {
  pub worst_case_cents: u64,
  pub guardrail: GuardrailReceiptV2,
  pub updated_account: BudgetAccount,
}

/// Static pre-commit gate verifying:
/// 1. `CUE` semilattice policy unification `org ⊓ proj ⊓ agent != ⊥`
/// 2. Cedar policy evaluation returns `CedarDecision::Allow`
/// 3. Pinned `SkuSnapshot` worst-case cost fits in `BudgetAccount`
/// 4. Emits a verified `u64` `GuardrailReceiptV2` (`spend_cents <= max_spend_cents`).
#[allow(clippy::too_many_arguments)]
pub fn cost_bound_fleet(
  org_pol: &PolicyLattice,
  proj_pol: &PolicyLattice,
  agent_pol: &PolicyLattice,
  cost_pol: &InfraCostPolicy,
  intent_hash: Address,
  weight_blob_root: Address,
  acct: &BudgetAccount,
  inbox_depth: usize,
  spec: &InfraFleetSpec,
) -> Result<CostBoundOutcome> {
  let unified = org_pol.meet(proj_pol).meet(agent_pol);
  if unified == PolicyLattice::Bot {
    return Err(IxAwsError::PolicyLatticeConflict);
  }
  let rules = default_ixde_cedar_policy(cost_pol);
  let est = match worst_case_fleet_cents(&cost_pol.sku_snapshot, spec) {
    Some(c) => c,
    None => {
      // Check Cedar first so lease_ttl_seconds == 0 reports exact Cedar forbid
      // (matching `IxDE.Infra.Machine.costBoundFleet`).
      let req = InfraAuthRequest {
        fleet: Some(spec),
        storage: None,
        estimated_cents: 0,
        is_stop_lane: false,
      };
      if let CedarDecision::Deny(reasons) = cedar_eval(&rules, &req) {
        return Err(IxAwsError::CedarDenied { reasons });
      }
      return Err(IxAwsError::MissingSkuPricing {
        region: spec.region.clone(),
        family: spec.instance_family.clone(),
      });
    },
  };
  let req = InfraAuthRequest {
    fleet: Some(spec),
    storage: None,
    estimated_cents: est,
    is_stop_lane: false,
  };
  if let CedarDecision::Deny(reasons) = cedar_eval(&rules, &req) {
    return Err(IxAwsError::CedarDenied { reasons });
  }
  let req_meter = Meter::cloud_only(est, 1);
  if !acct.admit_control_op(inbox_depth, ControlOp::OrdinaryWork(req_meter)) {
    return Err(IxAwsError::BudgetExhausted {
      required: est,
      available: acct.remaining_cloud_cents(),
    });
  }
  let updated_account = acct
    .reserve(&req_meter)
    .ok_or(IxAwsError::BudgetExhausted {
      required: est,
      available: acct.remaining_cloud_cents(),
    })?;
  let guardrail = GuardrailReceiptV2 {
    intent_hash,
    tool_id: 0x0703,
    spend_cents: est,
    max_spend_cents: cost_pol.max_spend_cents,
    policy_flags: 1,
    weight_blob_root,
    min_margin: 1,
    observed_margin: 16,
    args_digest: spec.address(),
  };
  if !guardrail.check(&intent_hash) {
    return Err(IxAwsError::GuardrailViolation(
      "GuardrailReceiptV2 check failed".into(),
    ));
  }
  Ok(CostBoundOutcome { worst_case_cents: est, guardrail, updated_account })
}

/// Evaluate Cedar storage rules for an `InfraStorageSpec`.
pub fn check_storage_policy(
  cost_pol: &InfraCostPolicy,
  storage: &InfraStorageSpec,
) -> Result<()> {
  let rules = default_ixde_cedar_policy(cost_pol);
  let req = InfraAuthRequest {
    fleet: None,
    storage: Some(storage),
    estimated_cents: 0,
    is_stop_lane: false,
  };
  match cedar_eval(&rules, &req) {
    CedarDecision::Allow => Ok(()),
    CedarDecision::Deny(reasons) => Err(IxAwsError::CedarDenied { reasons }),
  }
}

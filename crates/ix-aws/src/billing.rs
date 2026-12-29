//! Live billing math mirroring `IxDE/IxDE/Infra/Spec.lean` & `Machine.lean`:
//! - EC2 per-second billing with strict **60-second minimum** (`ec2_running_cents`)
//! - Continuous EBS billing while stopped (`ebs_stopped_cents`)
//! - Worst-case fleet cost estimator from pinned `SkuSnapshot` (`worst_case_fleet_cents`)
//! - Live burn ticker (`LiveBurnTicker`) tracking running/stopped EC2 instances and
//!   open Capacity Reservations.

use std::collections::BTreeMap;

use crate::wire::{InfraFleetSpec, SkuSnapshot};

/// AWS EC2 per-second billing enforces a strict **60-second minimum** per running interval.
/// Matches `IxDE.Infra.ec2RunningCents` bit-for-bit.
#[must_use]
pub fn ec2_running_cents(hourly_cents: u64, elapsed_sec: u64) -> u64 {
  if elapsed_sec == 0 {
    return 0;
  }
  let bill_sec = u128::from(elapsed_sec.max(60));
  let num = u128::from(hourly_cents) * bill_sec + 3_599;
  (num / 3_600) as u64
}

/// EBS volumes continue billing continuously even while the attached EC2 box is stopped.
/// Matches `IxDE.Infra.ebsStoppedCents` bit-for-bit.
#[must_use]
pub fn ebs_stopped_cents(ebs_hourly_cents: u64, elapsed_sec: u64) -> u64 {
  if elapsed_sec == 0 {
    return 0;
  }
  let num = u128::from(ebs_hourly_cents) * u128::from(elapsed_sec) + 3_599;
  (num / 3_600) as u64
}

/// Worst-case fleet cost estimate (in `u64` cents) from a pinned `SkuSnapshot` (`E9 21`),
/// including EC2 compute (60 s min), EBS storage, `instance_count`, and `safety_multiplier_bps`.
/// Matches `IxDE.Infra.worstCaseFleetCents` bit-for-bit.
#[must_use]
pub fn worst_case_fleet_cents(sku: &SkuSnapshot, spec: &InfraFleetSpec) -> Option<u64> {
  if spec.lease_ttl_seconds == 0 || spec.instance_count == 0 {
    return None;
  }
  let entry = sku.lookup(&spec.region, &spec.instance_family)?;
  let ec2_rate = if spec.is_spot {
    entry.spot_max_cents_hour
  } else {
    entry.on_demand_cents_hour
  };
  let ec2_per_box = ec2_running_cents(ec2_rate, spec.lease_ttl_seconds);
  let ebs_per_box = ebs_stopped_cents(spec.ebs.hourly_cents, spec.lease_ttl_seconds);
  let per_box_total = u128::from(ec2_per_box).checked_add(u128::from(ebs_per_box))?;
  let raw_total = u128::from(spec.instance_count).checked_mul(per_box_total)?;
  let scaled_num = raw_total
    .checked_mul(u128::from(sku.safety_multiplier_bps))?
    .checked_add(9_999)?;
  let scaled = scaled_num / 10_000;
  u64::try_from(scaled).ok()
}

/// Live burn ticker matching `IxDE.Infra.awsLiveTickBilling`:
/// charges EC2 60 s-minimum + EBS while running, and continuous EBS while stopped.
#[must_use]
pub fn aws_live_tick_billing(
  ec2_hourly_cents: u64,
  ebs_hourly_cents: u64,
  elapsed_sec: u64,
  is_running: bool,
) -> u64 {
  if is_running {
    ec2_running_cents(ec2_hourly_cents, elapsed_sec)
      .wrapping_add(ebs_stopped_cents(ebs_hourly_cents, elapsed_sec))
  } else {
    ebs_stopped_cents(ebs_hourly_cents, elapsed_sec)
  }
}

/// Lifecycle state of an instance tracked by `LiveBurnTicker`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TrackedInstanceState {
  Running,
  Stopped,
  Terminated,
}

/// Per-instance rate & state tracked by `LiveBurnTicker`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrackedInstance {
  pub instance_id: String,
  pub lease_id: String,
  pub ec2_hourly_cents: u64,
  pub ebs_hourly_cents: u64,
  pub state: TrackedInstanceState,
  pub last_tick_epoch_sec: u64,
  pub accrued_cents: u64,
}

/// Open EC2 Capacity Reservation tracked by `LiveBurnTicker` (bills on-demand rate
/// continuously until cancelled or expired, whether used or not).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrackedReservation {
  pub reservation_id: String,
  pub hourly_cents: u64,
  pub active: bool,
  pub last_tick_epoch_sec: u64,
  pub accrued_cents: u64,
}

/// Stateful live burn ticker for Layer-2 runtime cost tracking.
#[derive(Clone, Debug, Default)]
pub struct LiveBurnTicker {
  instances: BTreeMap<String, TrackedInstance>,
  reservations: BTreeMap<String, TrackedReservation>,
}

impl LiveBurnTicker {
  #[must_use]
  pub fn new() -> Self {
    Self::default()
  }

  pub fn register_instance(
    &mut self,
    instance_id: String,
    lease_id: String,
    ec2_hourly_cents: u64,
    ebs_hourly_cents: u64,
    now_epoch_sec: u64,
  ) {
    self.instances.insert(
      instance_id.clone(),
      TrackedInstance {
        instance_id,
        lease_id,
        ec2_hourly_cents,
        ebs_hourly_cents,
        state: TrackedInstanceState::Running,
        last_tick_epoch_sec: now_epoch_sec,
        accrued_cents: 0,
      },
    );
  }

  pub fn register_reservation(
    &mut self,
    reservation_id: String,
    hourly_cents: u64,
    now_epoch_sec: u64,
  ) {
    self.reservations.insert(
      reservation_id.clone(),
      TrackedReservation {
        reservation_id,
        hourly_cents,
        active: true,
        last_tick_epoch_sec: now_epoch_sec,
        accrued_cents: 0,
      },
    );
  }

  /// Transition an instance's state after billing elapsed time up to `now_epoch_sec`.
  pub fn set_instance_state(
    &mut self,
    instance_id: &str,
    new_state: TrackedInstanceState,
    now_epoch_sec: u64,
  ) -> u64 {
    let Some(inst) = self.instances.get_mut(instance_id) else {
      return 0;
    };
    let delta = Self::bill_instance(inst, now_epoch_sec);
    inst.state = new_state;
    delta
  }

  /// Mark a capacity reservation cancelled after billing elapsed time up to `now_epoch_sec`.
  pub fn cancel_reservation(&mut self, reservation_id: &str, now_epoch_sec: u64) -> u64 {
    let Some(res) = self.reservations.get_mut(reservation_id) else {
      return 0;
    };
    let delta = Self::bill_reservation(res, now_epoch_sec);
    res.active = false;
    delta
  }

  /// Advance all tracked instances and active reservations to `now_epoch_sec`,
  /// returning incremental cents accrued in this tick.
  pub fn tick_all(&mut self, now_epoch_sec: u64) -> u64 {
    let mut delta = 0u64;
    for inst in self.instances.values_mut() {
      delta = delta.saturating_add(Self::bill_instance(inst, now_epoch_sec));
    }
    for res in self.reservations.values_mut() {
      delta = delta.saturating_add(Self::bill_reservation(res, now_epoch_sec));
    }
    delta
  }

  #[must_use]
  pub fn total_accrued_cents(&self) -> u64 {
    let inst_sum: u64 = self
      .instances
      .values()
      .fold(0u64, |acc, i| acc.saturating_add(i.accrued_cents));
    let res_sum: u64 = self
      .reservations
      .values()
      .fold(0u64, |acc, r| acc.saturating_add(r.accrued_cents));
    inst_sum.saturating_add(res_sum)
  }

  #[must_use]
  pub fn lease_accrued_cents(&self, lease_id: &str) -> u64 {
    self
      .instances
      .values()
      .filter(|i| i.lease_id == lease_id)
      .fold(0u64, |acc, i| acc.saturating_add(i.accrued_cents))
  }

  fn bill_instance(inst: &mut TrackedInstance, now_epoch_sec: u64) -> u64 {
    if now_epoch_sec <= inst.last_tick_epoch_sec {
      return 0;
    }
    let elapsed = now_epoch_sec - inst.last_tick_epoch_sec;
    inst.last_tick_epoch_sec = now_epoch_sec;
    let charge = match inst.state {
      TrackedInstanceState::Running => {
        aws_live_tick_billing(inst.ec2_hourly_cents, inst.ebs_hourly_cents, elapsed, true)
      },
      TrackedInstanceState::Stopped => {
        aws_live_tick_billing(0, inst.ebs_hourly_cents, elapsed, false)
      },
      TrackedInstanceState::Terminated => 0,
    };
    inst.accrued_cents = inst.accrued_cents.saturating_add(charge);
    charge
  }

  fn bill_reservation(res: &mut TrackedReservation, now_epoch_sec: u64) -> u64 {
    if !res.active || now_epoch_sec <= res.last_tick_epoch_sec {
      return 0;
    }
    let elapsed = now_epoch_sec - res.last_tick_epoch_sec;
    res.last_tick_epoch_sec = now_epoch_sec;
    let charge = ebs_stopped_cents(res.hourly_cents, elapsed);
    res.accrued_cents = res.accrued_cents.saturating_add(charge);
    charge
  }
}

//! What each execution is charged when the record pool admits it, and the
//! run's account of how those charges compared with the records measured.

use ixon::shard::{RECORD_STORAGE_FACTOR, ShardInfo, predicted_record_bytes};

use crate::format_gib;

/// The charge of an aggregation execution (a join or the root) before this
/// run has measured an aggregation record or either of its inputs' records:
/// at least every one of the 54 aggregation records (53 joins and the root)
/// of the 2026-11-04 Mathlib run (1 GPU, 1.5e9 cells), whose largest was
/// 43.4 GiB and mean 27.5 GiB.
pub(crate) const AGGREGATION_RECORD_BYTES: usize = 44 << 30;

/// Where a predicted record size comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Basis {
  /// The claim's record as a previous run measured it, from the manifest.
  Measured,
  /// The record model over the claim's owned and frontier bytes.
  Model,
  /// The larger of the aggregation's two inputs' measured records.
  Inputs,
  /// The largest aggregation record this run has measured, when an input's
  /// record was not measured in this run.
  Observed,
  /// [`AGGREGATION_RECORD_BYTES`].
  Constant,
}

impl Basis {
  fn name(self) -> String {
    match self {
      Self::Measured => "measured".into(),
      Self::Model => "model".into(),
      Self::Inputs => "larger input".into(),
      Self::Observed => "largest aggregation so far".into(),
      Self::Constant => "aggregation default".into(),
    }
  }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Prediction {
  pub bytes: usize,
  pub basis: Basis,
}

impl Prediction {
  pub(crate) fn describe(self) -> String {
    format!("{} GiB ({})", format_gib(self.bytes), self.basis.name())
  }
}

/// Growth of a claim's record from the row references a CUDA prover
/// records for per-shard device population (`aiur::refs`,
/// `AIUR_RECORD_REFS=1`), which [`predicted_record_bytes`], fitted before
/// they existed, leaves out. On Init claim 0 they took 2.05 GB beside
/// 25.8 GB of query and ROM storage (7.9%).
pub(crate) const RECORD_REFS_FACTOR: f64 = 1.08;

/// [`RECORD_REFS_FACTOR`] when executions record row references, else 1.
fn record_refs_factor() -> f64 {
  if std::env::var("AIUR_RECORD_REFS").as_deref() == Ok("1") {
    RECORD_REFS_FACTOR
  } else {
    1.0
  }
}

/// A claim's predicted record: its measured size when the manifest has
/// one, otherwise the record model ([`predicted_record_bytes`]) at the
/// default storage layout ([`RECORD_STORAGE_FACTOR`]) with any row
/// references ([`RECORD_REFS_FACTOR`]).
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn claim_prediction(info: &ShardInfo) -> Prediction {
  claim_prediction_with_factor(info, RECORD_STORAGE_FACTOR)
}

/// Like [`claim_prediction`], using an explicit backend-calibrated
/// `storage_factor` (see [`ixon::shard::record_storage_factor`]).
#[allow(clippy::cast_precision_loss, clippy::cast_possible_truncation)]
#[allow(clippy::cast_sign_loss)]
pub(crate) fn claim_prediction_with_factor(
  info: &ShardInfo,
  storage_factor: f64,
) -> Prediction {
  if info.measured_record_bytes != 0 {
    return Prediction {
      bytes: usize::try_from(info.measured_record_bytes).unwrap_or(usize::MAX),
      basis: Basis::Measured,
    };
  }
  let bytes = (predicted_record_bytes(info.own_size, info.cross_ingress) as f64
    * storage_factor
    * record_refs_factor()) as u64;
  Prediction {
    bytes: usize::try_from(bytes).unwrap_or(usize::MAX),
    basis: Basis::Model,
  }
}

/// Env-var overriding the overshoot buffer as a fraction of the record share
/// (`0.0..=1.0`; unset calibrates the buffer from predicted claim sizes).
pub(crate) const ADMISSION_BUFFER_RATIO_ENV: &str = "IX_ADMISSION_BUFFER_RATIO";

/// Minimum completed executions before live actual/predicted calibration
/// adjusts remaining model-predicted claims or input-predicted joins.
const CALIBRATION_MIN_SAMPLES: usize = 3;

/// Safety multiplier applied on top of observed p90 actual/predicted ratio.
const CALIBRATION_SAFETY_MARGIN: f64 = 1.10;

pub(crate) fn parse_admission_buffer_ratio(
  raw: Option<&str>,
) -> Result<Option<f64>, String> {
  match raw.map(str::trim).filter(|s| !s.is_empty()) {
    None => Ok(None),
    Some(value) => value
      .parse::<f64>()
      .ok()
      .filter(|v| v.is_finite() && (0.0..=1.0).contains(v))
      .map(Some)
      .ok_or_else(|| {
        format!(
          "{ADMISSION_BUFFER_RATIO_ENV} must be a finite number in 0.0..=1.0, got {value:?}"
        )
      }),
  }
}

pub(crate) fn admission_buffer_ratio_from_env() -> Result<Option<f64>, String> {
  match std::env::var(ADMISSION_BUFFER_RATIO_ENV) {
    Ok(value) => parse_admission_buffer_ratio(Some(&value)),
    Err(std::env::VarError::NotPresent) => parse_admission_buffer_ratio(None),
    Err(error) => Err(format!("{ADMISSION_BUFFER_RATIO_ENV}: {error}")),
  }
}

/// Overshoot buffer kept free by predicted admission.
///
/// Rather than holding a full record share `s` (35 GiB on a 249 GiB host),
/// sizes the cushion from the p90 predicted claim record:
/// - All `Basis::Measured` claims (rerun from `--out-ixes`): `p90 / 4`,
///   clamped to `[s/4, s/3]`.
/// - Model-predicted claims (cold run, empirical p90 overshoot ~1.24x):
///   `p90 / 2`, clamped to `[s/3, s/2]`.
///
/// `override_ratio` (`0.0..=1.0`, from [`ADMISSION_BUFFER_RATIO_ENV`]) forces
/// `round(share * ratio)` directly.
#[allow(
  clippy::cast_precision_loss,
  clippy::cast_possible_truncation,
  clippy::cast_sign_loss
)]
pub(crate) fn overshoot_buffer(
  share: usize,
  predictions: &[Prediction],
  override_ratio: Option<f64>,
) -> usize {
  if let Some(ratio) = override_ratio {
    return ((share as f64 * ratio).round() as usize).min(share);
  }
  if share == 0 {
    return 0;
  }
  if predictions.is_empty() {
    return (share / 2).max(1).min(share);
  }
  let mut sizes: Vec<usize> = predictions.iter().map(|p| p.bytes).collect();
  sizes.sort_unstable();
  let p90_idx = ((sizes.len() - 1) as f64 * 0.9).round() as usize;
  let p90 = sizes[p90_idx];
  let all_measured = predictions.iter().all(|p| p.basis == Basis::Measured);
  let (raw, lo, hi) = if all_measured {
    (p90.div_ceil(4), share / 4, share / 3)
  } else {
    (p90.div_ceil(2), share / 3, share / 2)
  };
  let hi = hi.max(lo).min(share);
  raw.clamp(lo, hi)
}

/// Scales `prediction` by a live calibration factor when present and non-zero.
#[allow(
  clippy::cast_precision_loss,
  clippy::cast_possible_truncation,
  clippy::cast_sign_loss
)]
pub(crate) fn scale_prediction(
  prediction: Prediction,
  factor: Option<f64>,
) -> Prediction {
  match factor {
    Some(f) if prediction.bytes > 0 => Prediction {
      bytes: ((prediction.bytes as f64 * f).round() as usize).max(1),
      basis: prediction.basis,
    },
    _ => prediction,
  }
}

/// An aggregation's predicted record: the larger of its two inputs'
/// records when both were measured in this run, otherwise the largest
/// aggregation record measured so far, otherwise
/// [`AGGREGATION_RECORD_BYTES`]. Over the 54 aggregations of the 2026-11-04
/// Mathlib run the larger input fell short 3 times, by at most 9.2 GiB (the
/// root, 32.2 GiB, joined inputs of 23.0 and 22.6 GiB), within the
/// overshoot buffer; the largest aggregation so far overcharged the median
/// aggregation by 1.6x.
pub(crate) fn aggregation_prediction(
  largest: Option<usize>,
  inputs: [Option<usize>; 2],
) -> Prediction {
  match (inputs, largest) {
    ([Some(left), Some(right)], None) => Prediction {
      bytes: left.max(right).max(AGGREGATION_RECORD_BYTES),
      basis: Basis::Inputs,
    },
    ([Some(left), Some(right)], Some(_)) => {
      Prediction { bytes: left.max(right), basis: Basis::Inputs }
    },
    (_, Some(bytes)) => Prediction { bytes, basis: Basis::Observed },
    (_, None) => {
      Prediction { bytes: AGGREGATION_RECORD_BYTES, basis: Basis::Constant }
    },
  }
}

/// How the run's admissions went, accumulated across passes.
#[derive(Clone, Debug, Default)]
pub(crate) struct AdmissionStats {
  /// The record share `s`.
  pub share: usize,
  /// The overshoot buffer kept free by predicted admission.
  pub buffer: usize,
  /// Per executed claim: the prediction it was admitted by and its
  /// measured record bytes.
  pub claims: Vec<(usize, usize)>,
  /// Per executed model-predicted claim: the uncorrected model prediction
  /// and the measured record bytes.
  pub model: Vec<(usize, usize)>,
  /// Per executed aggregation: predicted and measured record bytes.
  pub aggregations: Vec<(usize, usize)>,
  /// Per executed input-predicted internal aggregation (both inputs are joins):
  /// uncorrected `max(left, right)` input record bytes and the measured
  /// aggregation record bytes.
  pub aggr_inputs: Vec<(usize, usize)>,
  /// Per executed input-predicted leaf-bearing aggregation (at least one input
  /// is a leaf claim): kept separate from internal joins because leaf records
  /// (25–50 GiB) are much larger than aggregation records (12–16 GiB).
  pub leaf_aggr_inputs: Vec<(usize, usize)>,
  /// Executions cancelled for memory contention, and the executor-seconds
  /// they had run.
  pub cancellations: usize,
  pub discarded_secs: f64,
  pub peak_executing: usize,
}

#[allow(clippy::cast_precision_loss)]
fn ratio(predicted: usize, actual: usize) -> f64 {
  actual as f64 / predicted.max(1) as f64
}

#[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
#[allow(clippy::cast_precision_loss)]
fn quantile(sorted: &[f64], q: f64) -> f64 {
  sorted[((sorted.len() - 1) as f64 * q).round() as usize]
}

#[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
#[allow(clippy::cast_precision_loss)]
fn quantile_floor(sorted: &[f64], q: f64) -> f64 {
  sorted[((sorted.len() - 1) as f64 * q).floor() as usize]
}

fn live_calibration_factor(
  samples: &[(usize, usize)],
  min_samples: usize,
  q: f64,
  floor_index: bool,
  min_factor: f64,
  max_factor: f64,
) -> Option<f64> {
  if samples.len() < min_samples {
    return None;
  }
  let mut ratios: Vec<f64> = samples
    .iter()
    .filter(|&&(pred, _)| pred > 0)
    .map(|&(pred, actual)| ratio(pred, actual))
    .collect();
  if ratios.len() < min_samples {
    return None;
  }
  ratios.sort_by(f64::total_cmp);
  let target =
    if floor_index { quantile_floor(&ratios, q) } else { quantile(&ratios, q) };
  Some((target * CALIBRATION_SAFETY_MARGIN).clamp(min_factor, max_factor))
}

impl AdmissionStats {
  /// Live multiplier for remaining `Basis::Model` claim charges once enough
  /// claims have completed, using the floored upper quartile (`p75`) plus a
  /// +10% safety margin so a single heavy outlier claim does not inflate every
  /// remaining claim's charge while systematic under-prediction still scales up.
  pub(crate) fn model_calibration_factor(&self) -> Option<f64> {
    live_calibration_factor(
      &self.model,
      CALIBRATION_MIN_SAMPLES,
      0.75,
      true,
      0.25,
      4.0,
    )
  }

  /// Live multiplier for remaining `Basis::Inputs` internal aggregation
  /// charges once enough internal joins have completed.
  pub(crate) fn aggr_input_calibration_factor(&self) -> Option<f64> {
    live_calibration_factor(
      &self.aggr_inputs,
      CALIBRATION_MIN_SAMPLES,
      0.9,
      false,
      0.45,
      1.25,
    )
  }

  /// Live multiplier for remaining `Basis::Inputs` leaf-bearing aggregation
  /// charges once a leaf-join has completed.
  pub(crate) fn leaf_aggr_input_calibration_factor(&self) -> Option<f64> {
    live_calibration_factor(&self.leaf_aggr_inputs, 1, 0.9, false, 0.30, 10.0)
  }

  pub(crate) fn merge(&mut self, other: Self) {
    self.share = self.share.max(other.share);
    self.buffer = self.buffer.max(other.buffer);
    self.claims.extend(other.claims);
    self.model.extend(other.model);
    self.aggregations.extend(other.aggregations);
    self.aggr_inputs.extend(other.aggr_inputs);
    self.leaf_aggr_inputs.extend(other.leaf_aggr_inputs);
    self.cancellations += other.cancellations;
    self.discarded_secs += other.discarded_secs;
    self.peak_executing = self.peak_executing.max(other.peak_executing);
  }

  /// One line: the distribution of actual over predicted record size for
  /// claims and aggregations, how many claims outgrew their prediction and
  /// by more than the overshoot buffer, the most executions at once, and the
  /// cost of contention.
  pub(crate) fn summary(&self, freezes: usize, frozen_secs: f64) -> String {
    let buffer = if self.buffer > 0 { self.buffer } else { self.share };
    let distribution = |records: &[(usize, usize)]| {
      if records.is_empty() {
        return "none executed".to_string();
      }
      let mut ratios: Vec<f64> =
        records.iter().map(|&(p, a)| ratio(p, a)).collect();
      ratios.sort_by(f64::total_cmp);
      format!(
        "{} executed, actual/predicted min {:.2} p50 {:.2} p90 {:.2} max {:.2}",
        records.len(),
        ratios[0],
        quantile(&ratios, 0.5),
        quantile(&ratios, 0.9),
        ratios[ratios.len() - 1],
      )
    };
    let over = self.claims.iter().filter(|&&(p, a)| a > p).count();
    let beyond = self
      .claims
      .iter()
      .filter(|&&(p, a)| a > p.saturating_add(buffer))
      .count();
    format!(
      "admission: claims {} ({over} over prediction, {beyond} by more than the {} GiB buffer); record model alone {}; aggregations {}; at most {} executions at once; admission frozen {freezes} times for {frozen_secs:.0}s; {} executions cancelled for memory contention, discarding {:.0} executor-seconds",
      distribution(&self.claims),
      format_gib(buffer),
      distribution(&self.model),
      distribution(&self.aggregations),
      self.peak_executing,
      self.cancellations,
      self.discarded_secs,
    )
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  const GIB: usize = 1 << 30;

  #[test]
  fn overshoot_buffer_calibrates_model_measured_and_override() {
    let share = 35 * GIB;
    // Cold Mathlib-like 17 GiB model claims: p90/2 = 8.5 GiB clamped up to
    // share/3 (~11.7 GiB), freeing ~23.3 GiB vs the old full-share buffer.
    let model_17 = vec![Prediction { bytes: 17 * GIB, basis: Basis::Model }; 8];
    let buf = overshoot_buffer(share, &model_17, None);
    assert_eq!(buf, share / 3);

    // Heavier 30 GiB model claims: p90/2 = 15 GiB within [share/3, share/2].
    let model_30 = vec![Prediction { bytes: 30 * GIB, basis: Basis::Model }; 8];
    let buf = overshoot_buffer(share, &model_30, None);
    assert_eq!(buf, 15 * GIB);

    // Very large 50 GiB model claims: clamped at share/2.
    let model_50 = vec![Prediction { bytes: 50 * GIB, basis: Basis::Model }; 8];
    let buf = overshoot_buffer(share, &model_50, None);
    assert_eq!(buf, share / 2);

    // All measured claims: tighter [share/4, share/3] cushion.
    let measured_17 =
      vec![Prediction { bytes: 17 * GIB, basis: Basis::Measured }; 8];
    let buf = overshoot_buffer(share, &measured_17, None);
    assert_eq!(buf, share / 4);

    // Explicit env ratio override takes precedence.
    assert_eq!(overshoot_buffer(share, &model_17, Some(1.0)), share);
    assert_eq!(overshoot_buffer(share, &model_17, Some(0.0)), 0);
    assert_eq!(parse_admission_buffer_ratio(Some("0.5")).unwrap(), Some(0.5));
    assert!(parse_admission_buffer_ratio(Some("1.5")).is_err());
    assert!(parse_admission_buffer_ratio(Some("-0.1")).is_err());
    assert!(parse_admission_buffer_ratio(Some("nan")).is_err());
  }

  #[test]
  fn live_calibration_adjusts_model_and_join_charges_safely() {
    let mut stats = AdmissionStats::default();
    assert!(stats.model_calibration_factor().is_none());
    stats.model.push((20 * GIB, 14 * GIB));
    stats.model.push((20 * GIB, 15 * GIB));
    assert!(stats.model_calibration_factor().is_none());
    // 3rd sample unlocks calibration: p90 = 0.75 -> 0.75 * 1.10 = 0.825.
    stats.model.push((20 * GIB, 15 * GIB));
    let factor = stats.model_calibration_factor().unwrap();
    assert!((factor - 0.825).abs() < 1e-6, "got {factor}");
    let scaled = scale_prediction(
      Prediction { bytes: 20 * GIB, basis: Basis::Model },
      Some(factor),
    );
    assert_eq!(scaled.basis, Basis::Model);
    assert!(scaled.bytes < 20 * GIB && scaled.bytes > 15 * GIB);

    // Aggregations much smaller than leaf inputs calibrate down to floor 0.45
    // (internal) and 0.30 (leaf-bearing) independently so internal joins at
    // ~1.0x do not inflate leaf-join charges.
    stats.aggr_inputs =
      vec![(20 * GIB, 6 * GIB), (20 * GIB, 7 * GIB), (20 * GIB, 7 * GIB)];
    let aggr_factor = stats.aggr_input_calibration_factor().unwrap();
    assert!((aggr_factor - 0.45).abs() < 1e-6, "got {aggr_factor}");
    stats.leaf_aggr_inputs =
      vec![(40 * GIB, 14 * GIB), (40 * GIB, 14 * GIB), (40 * GIB, 15 * GIB)];
    let leaf_factor = stats.leaf_aggr_input_calibration_factor().unwrap();
    assert!((leaf_factor - (0.375 * 1.10)).abs() < 1e-6, "got {leaf_factor}");

    // A single heavy outlier claim does not inflate remaining claim charges,
    // while systematic under-prediction still scales up to the 4.0 ceiling.
    stats.model = vec![
      (50 * GIB, 32 * GIB),
      (65 * GIB, 53 * GIB),
      (70 * GIB, 45 * GIB),
      (69 * GIB, 49 * GIB),
      (60 * GIB, 87 * GIB),
    ];
    let outlier_resistant = stats.model_calibration_factor().unwrap();
    let expected = (53.0 / 65.0) * CALIBRATION_SAFETY_MARGIN;
    assert!(
      (outlier_resistant - expected).abs() < 1e-6,
      "got {outlier_resistant}, expected {expected}"
    );

    // Model calibration widens to [0.25, 4.0] for low/high-ratio workloads.
    stats.model = vec![(20 * GIB, GIB), (20 * GIB, GIB), (20 * GIB, GIB)];
    let low = stats.model_calibration_factor().unwrap();
    assert!((low - 0.25).abs() < 1e-6, "got {low}");
    stats.model =
      vec![(4 * GIB, 20 * GIB), (4 * GIB, 20 * GIB), (4 * GIB, 20 * GIB)];
    let high = stats.model_calibration_factor().unwrap();
    assert!((high - 4.0).abs() < 1e-6, "got {high}");
  }
}

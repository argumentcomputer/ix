//! Exact MultiSTARK v6 (Goldilocks, `ExtVal3`) FFT/NTT, LDE Merkle cell, and
//! trace word cost accounting computed directly from
//! [`aiur::trace::stark::ExecutionStatistics`] (and optionally an actual
//! [`aiur::trace::stark::streaming::BatchLayout`]).
//!
//! # Exact Plonky3 / `multi-stark` FFT pass accounting
//!
//! For each active circuit `c` with padded height `H_c` (power of two), blowup
//! `B = 2^log_blowup`, LDE height `L_c = B * H_c`, extension degree `D` (`3`
//! for `ExtVal3`), `W1_c = stage1_width` base-field columns,
//! `W2_c = stage2_width` base-field columns (note `CircuitStatistics::stage2_width`
//! is already multiplied by `D`), and `Q_c = quotient_degree` extension-field
//! quotient chunks (`D * Q_c` base-field columns):
//!
//! - **Stage 1 (`Radix2DitParallel::coset_lde_batch`):** 1 iDFT of size `H_c`
//!   plus `B` shifted coset DFTs of size `H_c` (zero-eliding the top
//!   `log_blowup` zero-padded layers): `W1_c * (B + 1) * H_c * log2(H_c)`
//!   base-field element-ops.
//! - **Stage 2 / LogUp (`coset_lde_batch`):**
//!   `W2_c * (B + 1) * H_c * log2(H_c)` base-field element-ops.
//! - **Quotient (split iDFT + chunk `coset_lde_batch`):**
//!   `D * (Q_c * H_c) * log2(Q_c * H_c) + (D * Q_c) * (B + 1) * H_c * log2(H_c)`
//!   base-field element-ops (matching `lookup_groups::FftCost`).
//! - **Radix-2 butterflies:** each radix-2 butterfly operates on 2 elements, so
//!   exact base-field butterflies equal `fft_ops / 2`.
//! - **Full-domain (`H log2 H + L log2 L`) upper bound:** we also record
//!   `(W1_c + W2_c + D * Q_c) * (H_c * log2(H_c) + L_c * log2(L_c))` for direct
//!   comparison against textbook un-elided LDE FFT counts.
//! - **LDE Merkle cells:** `L_c * (W1_c + W2_c + D * Q_c)` base-field cells
//!   hashed into Stage 1 + Stage 2 + Quotient Merkle trees, plus per-shard FRI
//!   Merkle cells `D * (2 * L_max - 1)`. Preprocessed fixed columns are
//!   committed once in setup and excluded from per-proof FFT/LDE work.

use aiur::{
  bytecode::Type,
  trace::{
    Action, Chip, FunctionPlan, Polynomial, TraceArtifact,
    stark::{CircuitMeasurements, ExecutionStatistics, streaming::BatchLayout},
  },
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap, HashSet};

/// `n * log2(n)` base-field FFT element operations for a power-of-two domain
/// of size `n` (`0` for `n <= 1`). Radix-2 butterflies equal `nlogn(n) / 2`.
#[inline]
pub fn nlogn(n: u128) -> u128 {
  if n <= 1 { 0 } else { n.saturating_mul(u128::from(n.ilog2())) }
}

/// Exact padded height of circuit `c` in a single-shard execution.
#[inline]
pub fn single_shard_padded_rows(c: &CircuitMeasurements) -> usize {
  if c.rows == 0 {
    0
  } else if c.shape.preprocessed_height > 0 {
    c.shape.preprocessed_height
  } else {
    c.rows.next_power_of_two()
  }
}

/// Per-circuit FFT, LDE, and trace word accounting (for one claim or aggregated
/// across many shards).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct CircuitFftCost {
  pub name: String,
  pub active_shards: usize,
  pub raw_rows: u128,
  pub padded_rows: u128,
  pub max_padded_rows: u128,
  pub stage1_cols: usize,
  pub stage2_cols: usize,
  pub quotient_degree: usize,
  pub is_fixed_table: bool,
  /// Exact `multi-stark` Plonky3 `coset_lde_batch` Stage-1 FFT element-ops.
  pub s1_fft_ops: u128,
  /// Exact `multi-stark` Plonky3 `coset_lde_batch` Stage-2 FFT element-ops.
  pub s2_fft_ops: u128,
  /// Exact `multi-stark` quotient split iDFT + chunk LDE FFT element-ops.
  pub q_fft_ops: u128,
  /// `s1_fft_ops + s2_fft_ops + q_fft_ops`.
  pub total_fft_ops: u128,
  /// Exact radix-2 butterflies (`total_fft_ops / 2`).
  pub total_fft_butterflies: u128,
  /// Full-domain un-elided `H log2 H + L log2 L` FFT element-ops.
  pub full_domain_fft_ops: u128,
  /// Full-domain radix-2 butterflies (`full_domain_fft_ops / 2`).
  pub full_domain_butterflies: u128,
  /// Base-field cells hashed into Stage 1 + Stage 2 + Quotient LDE Merkle trees.
  pub lde_cells: u128,
  pub stage1_words: u128,
  pub stage2_words: u128,
  pub quotient_words: u128,
}

impl CircuitFftCost {
  fn for_height(
    c: &CircuitMeasurements,
    raw_rows: usize,
    padded_rows: usize,
    log_blowup: usize,
    ext_degree: usize,
  ) -> Self {
    let h = padded_rows as u128;
    let blowup = 1u128 << log_blowup;
    let l = h << log_blowup;
    let ext = ext_degree as u128;
    let w1 = c.shape.stage1_width as u128;
    // `CircuitStatistics::stage2_width` is already in base-field (`Val`) cols.
    let w2_base = c.shape.stage2_width as u128;
    let q_ext = c.shape.quotient_degree as u128;
    let wq_base = ext.saturating_mul(q_ext);

    let lde_factor = blowup.saturating_add(1).saturating_mul(nlogn(h));
    let s1_fft_ops = w1.saturating_mul(lde_factor);
    let s2_fft_ops = w2_base.saturating_mul(lde_factor);
    let q_split_idft = ext.saturating_mul(nlogn(q_ext.saturating_mul(h)));
    let q_commit_lde = wq_base.saturating_mul(lde_factor);
    let q_fft_ops = q_split_idft.saturating_add(q_commit_lde);
    let total_fft_ops =
      s1_fft_ops.saturating_add(s2_fft_ops).saturating_add(q_fft_ops);

    let hl = nlogn(h).saturating_add(nlogn(l));
    let total_base_cols = w1.saturating_add(w2_base).saturating_add(wq_base);
    let full_domain_fft_ops = total_base_cols.saturating_mul(hl);
    let lde_cells = l.saturating_mul(total_base_cols);

    Self {
      name: c.shape.name.clone(),
      active_shards: usize::from(padded_rows > 0),
      raw_rows: raw_rows as u128,
      padded_rows: h,
      max_padded_rows: h,
      stage1_cols: c.shape.stage1_width,
      stage2_cols: c.shape.stage2_width,
      quotient_degree: c.shape.quotient_degree,
      is_fixed_table: c.shape.preprocessed_height > 0,
      s1_fft_ops,
      s2_fft_ops,
      q_fft_ops,
      total_fft_ops,
      total_fft_butterflies: total_fft_ops / 2,
      full_domain_fft_ops,
      full_domain_butterflies: full_domain_fft_ops / 2,
      lde_cells,
      stage1_words: h.saturating_mul(w1),
      stage2_words: h.saturating_mul(w2_base),
      quotient_words: h.saturating_mul(wq_base),
    }
  }

  fn merge_from(&mut self, other: &Self) {
    self.active_shards = self.active_shards.saturating_add(other.active_shards);
    self.raw_rows = self.raw_rows.saturating_add(other.raw_rows);
    self.padded_rows = self.padded_rows.saturating_add(other.padded_rows);
    self.max_padded_rows = self.max_padded_rows.max(other.max_padded_rows);
    self.s1_fft_ops = self.s1_fft_ops.saturating_add(other.s1_fft_ops);
    self.s2_fft_ops = self.s2_fft_ops.saturating_add(other.s2_fft_ops);
    self.q_fft_ops = self.q_fft_ops.saturating_add(other.q_fft_ops);
    self.total_fft_ops = self.total_fft_ops.saturating_add(other.total_fft_ops);
    self.total_fft_butterflies = self.total_fft_ops / 2;
    self.full_domain_fft_ops =
      self.full_domain_fft_ops.saturating_add(other.full_domain_fft_ops);
    self.full_domain_butterflies = self.full_domain_fft_ops / 2;
    self.lde_cells = self.lde_cells.saturating_add(other.lde_cells);
    self.stage1_words = self.stage1_words.saturating_add(other.stage1_words);
    self.stage2_words = self.stage2_words.saturating_add(other.stage2_words);
    self.quotient_words =
      self.quotient_words.saturating_add(other.quotient_words);
  }
}

/// Complete MultiSTARK v6 FFT/NTT & LDE summary for one claim (or aggregated
/// across a sharded run).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct FftSummary {
  pub log_blowup: usize,
  pub extension_degree: usize,
  pub trace_shards: usize,
  pub total_circuits: usize,
  pub active_circuits: usize,
  pub active_stage1_cols: usize,
  pub active_stage2_cols: usize,
  pub raw_rows: u128,
  pub padded_rows: u128,
  pub s1_fft_ops: u128,
  pub s2_fft_ops: u128,
  pub q_fft_ops: u128,
  pub total_fft_ops: u128,
  pub s1_fft_butterflies: u128,
  pub s2_fft_butterflies: u128,
  pub q_fft_butterflies: u128,
  pub total_fft_butterflies: u128,
  pub full_domain_fft_ops: u128,
  pub full_domain_butterflies: u128,
  pub lde_cells: u128,
  pub fri_lde_cells: u128,
  pub stage1_words: u128,
  pub stage2_words: u128,
  pub quotient_words: u128,
  /// Active circuits sorted descending by `total_fft_ops` (then `lde_cells`,
  /// then `name`).
  pub circuits: Vec<CircuitFftCost>,
}

impl FftSummary {
  /// Exact single-shard FFT/LDE summary directly from `execution_statistics`.
  pub fn from_execution_statistics(stats: &ExecutionStatistics) -> Self {
    let mut circuits = Vec::new();
    let mut max_lde = 0u128;
    let mut active_stage1_cols = 0usize;
    let mut active_stage2_cols = 0usize;
    for c in &stats.circuits {
      let padded = single_shard_padded_rows(c);
      if padded == 0 {
        continue;
      }
      active_stage1_cols += c.shape.stage1_width;
      active_stage2_cols += c.shape.stage2_width;
      max_lde = max_lde.max((padded as u128) << stats.log_blowup);
      circuits.push(CircuitFftCost::for_height(
        c,
        c.rows,
        padded,
        stats.log_blowup,
        stats.extension_degree,
      ));
    }
    let fri_lde_cells = if max_lde == 0 {
      0
    } else {
      (stats.extension_degree as u128)
        .saturating_mul(max_lde.saturating_mul(2).saturating_sub(1))
    };
    Self::finish(
      stats.log_blowup,
      stats.extension_degree,
      1,
      stats.circuits.len(),
      active_stage1_cols,
      active_stage2_cols,
      fri_lde_cells,
      circuits,
    )
  }

  /// Exact multi-shard FFT/LDE summary over the actual planned `BatchLayout`
  /// (each trace shard contributes its own active circuits and FRI pass).
  pub fn from_layout(
    stats: &ExecutionStatistics,
    layout: &BatchLayout,
  ) -> Self {
    let mut per_circuit: Vec<Option<CircuitFftCost>> =
      vec![None; stats.circuits.len()];
    let mut fri_lde_cells = 0u128;
    for shard in &layout.shards {
      let mut max_lde = 0u128;
      for (ci, (c, slice)) in
        stats.circuits.iter().zip(&shard.circuits).enumerate()
      {
        if slice.height == 0 {
          continue;
        }
        max_lde = max_lde.max((slice.height as u128) << stats.log_blowup);
        let entry = CircuitFftCost::for_height(
          c,
          slice.rows,
          slice.height,
          stats.log_blowup,
          stats.extension_degree,
        );
        match &mut per_circuit[ci] {
          Some(acc) => acc.merge_from(&entry),
          slot @ None => *slot = Some(entry),
        }
      }
      if max_lde > 0 {
        fri_lde_cells = fri_lde_cells.saturating_add(
          (stats.extension_degree as u128)
            .saturating_mul(max_lde.saturating_mul(2).saturating_sub(1)),
        );
      }
    }
    let mut active_stage1_cols = 0usize;
    let mut active_stage2_cols = 0usize;
    let mut circuits = Vec::new();
    for entry in per_circuit.into_iter().flatten() {
      active_stage1_cols += entry.stage1_cols;
      active_stage2_cols += entry.stage2_cols;
      circuits.push(entry);
    }
    Self::finish(
      stats.log_blowup,
      stats.extension_degree,
      layout.shards.len(),
      stats.circuits.len(),
      active_stage1_cols,
      active_stage2_cols,
      fri_lde_cells,
      circuits,
    )
  }

  #[allow(clippy::too_many_arguments)]
  fn finish(
    log_blowup: usize,
    extension_degree: usize,
    trace_shards: usize,
    total_circuits: usize,
    active_stage1_cols: usize,
    active_stage2_cols: usize,
    fri_lde_cells: u128,
    mut circuits: Vec<CircuitFftCost>,
  ) -> Self {
    circuits.sort_by(|a, b| {
      b.total_fft_ops
        .cmp(&a.total_fft_ops)
        .then_with(|| b.lde_cells.cmp(&a.lde_cells))
        .then_with(|| a.name.cmp(&b.name))
    });
    let mut out = Self {
      log_blowup,
      extension_degree,
      trace_shards,
      total_circuits,
      active_circuits: circuits.len(),
      active_stage1_cols,
      active_stage2_cols,
      fri_lde_cells,
      ..Self::default()
    };
    for c in &circuits {
      out.raw_rows = out.raw_rows.saturating_add(c.raw_rows);
      out.padded_rows = out.padded_rows.saturating_add(c.padded_rows);
      out.s1_fft_ops = out.s1_fft_ops.saturating_add(c.s1_fft_ops);
      out.s2_fft_ops = out.s2_fft_ops.saturating_add(c.s2_fft_ops);
      out.q_fft_ops = out.q_fft_ops.saturating_add(c.q_fft_ops);
      out.total_fft_ops = out.total_fft_ops.saturating_add(c.total_fft_ops);
      out.full_domain_fft_ops =
        out.full_domain_fft_ops.saturating_add(c.full_domain_fft_ops);
      out.lde_cells = out.lde_cells.saturating_add(c.lde_cells);
      out.stage1_words = out.stage1_words.saturating_add(c.stage1_words);
      out.stage2_words = out.stage2_words.saturating_add(c.stage2_words);
      out.quotient_words = out.quotient_words.saturating_add(c.quotient_words);
    }
    out.s1_fft_butterflies = out.s1_fft_ops / 2;
    out.s2_fft_butterflies = out.s2_fft_ops / 2;
    out.q_fft_butterflies = out.q_fft_ops / 2;
    out.total_fft_butterflies = out.total_fft_ops / 2;
    out.full_domain_butterflies = out.full_domain_fft_ops / 2;
    out.circuits = circuits;
    out
  }

  /// Return the top `k` circuits by `total_fft_ops`.
  pub fn top_circuits(&self, k: usize) -> &[CircuitFftCost] {
    &self.circuits[..self.circuits.len().min(k)]
  }

  /// Serialize summary with only the top `top_k` circuits (keeps JSON reports
  /// compact while preserving exact scalar totals).
  pub fn to_json_top(&self, top_k: usize) -> serde_json::Value {
    let top: Vec<_> = self
      .top_circuits(top_k)
      .iter()
      .map(|c| {
        serde_json::json!({
          "name": c.name,
          "active_shards": c.active_shards,
          "raw_rows": c.raw_rows,
          "padded_rows": c.padded_rows,
          "max_padded_rows": c.max_padded_rows,
          "stage1_cols": c.stage1_cols,
          "stage2_cols": c.stage2_cols,
          "quotient_degree": c.quotient_degree,
          "is_fixed_table": c.is_fixed_table,
          "s1_fft_ops": c.s1_fft_ops,
          "s2_fft_ops": c.s2_fft_ops,
          "q_fft_ops": c.q_fft_ops,
          "total_fft_ops": c.total_fft_ops,
          "total_fft_butterflies": c.total_fft_butterflies,
          "full_domain_fft_ops": c.full_domain_fft_ops,
          "full_domain_butterflies": c.full_domain_butterflies,
          "share_pct": pct(c.total_fft_ops, self.total_fft_ops),
          "lde_cells": c.lde_cells,
          "stage1_words": c.stage1_words,
          "stage2_words": c.stage2_words,
          "quotient_words": c.quotient_words,
        })
      })
      .collect();
    serde_json::json!({
      "log_blowup": self.log_blowup,
      "extension_degree": self.extension_degree,
      "trace_shards": self.trace_shards,
      "total_circuits": self.total_circuits,
      "active_circuits": self.active_circuits,
      "active_stage1_cols": self.active_stage1_cols,
      "active_stage2_cols": self.active_stage2_cols,
      "raw_rows": self.raw_rows,
      "padded_rows": self.padded_rows,
      "s1_fft_ops": self.s1_fft_ops,
      "s2_fft_ops": self.s2_fft_ops,
      "q_fft_ops": self.q_fft_ops,
      "total_fft_ops": self.total_fft_ops,
      "s1_fft_butterflies": self.s1_fft_butterflies,
      "s2_fft_butterflies": self.s2_fft_butterflies,
      "q_fft_butterflies": self.q_fft_butterflies,
      "total_fft_butterflies": self.total_fft_butterflies,
      "full_domain_fft_ops": self.full_domain_fft_ops,
      "full_domain_butterflies": self.full_domain_butterflies,
      "lde_cells": self.lde_cells,
      "fri_lde_cells": self.fri_lde_cells,
      "stage1_words": self.stage1_words,
      "stage2_words": self.stage2_words,
      "quotient_words": self.quotient_words,
      "top_circuits": top,
    })
  }
}

/// Accumulates exact FFT/LDE/word costs across multiple manifest shards.
#[derive(Clone, Debug, Default)]
pub struct FftAggregate {
  log_blowup: usize,
  extension_degree: usize,
  total_circuits: usize,
  shards: usize,
  trace_shards: usize,
  fri_lde_cells: u128,
  by_name: BTreeMap<String, CircuitFftCost>,
}

impl FftAggregate {
  pub fn new() -> Self {
    Self::default()
  }

  pub fn add_shard(&mut self, summary: &FftSummary) {
    if self.shards == 0 {
      self.log_blowup = summary.log_blowup;
      self.extension_degree = summary.extension_degree;
      self.total_circuits = summary.total_circuits;
    }
    self.shards += 1;
    self.trace_shards = self.trace_shards.saturating_add(summary.trace_shards);
    self.fri_lde_cells =
      self.fri_lde_cells.saturating_add(summary.fri_lde_cells);
    for c in &summary.circuits {
      self
        .by_name
        .entry(c.name.clone())
        .and_modify(|acc| acc.merge_from(c))
        .or_insert_with(|| c.clone());
    }
  }

  pub fn finish(self) -> FftSummary {
    let mut active_stage1_cols = 0usize;
    let mut active_stage2_cols = 0usize;
    let circuits: Vec<CircuitFftCost> = self
      .by_name
      .into_values()
      .inspect(|c| {
        active_stage1_cols += c.stage1_cols;
        active_stage2_cols += c.stage2_cols;
      })
      .collect();
    FftSummary::finish(
      self.log_blowup,
      self.extension_degree,
      self.trace_shards,
      self.total_circuits,
      active_stage1_cols,
      active_stage2_cols,
      self.fri_lde_cells,
      circuits,
    )
  }
}

#[allow(clippy::cast_precision_loss)]
pub fn mega(value: u128) -> f64 {
  value as f64 / 1e6
}

#[allow(clippy::cast_precision_loss)]
pub fn giga(value: u128) -> f64 {
  value as f64 / 1e9
}

#[allow(clippy::cast_precision_loss)]
pub fn pct(part: u128, total: u128) -> f64 {
  if total == 0 { 0.0 } else { (part as f64) * 100.0 / (total as f64) }
}

#[allow(clippy::cast_precision_loss)]
pub fn ratio_u128(num: u128, den: u128) -> f64 {
  if den == 0 { 0.0 } else { (num as f64) / (den as f64) }
}

pub fn ms_per_gbfly(prove_ms: f64, butterflies: u128) -> f64 {
  let g = giga(butterflies);
  if g > 0.0 { prove_ms / g } else { 0.0 }
}

fn default_true() -> bool {
  true
}

/// Exact per-chip grouping layout metrics matching
/// `Aiur/Examples/GroupingTune.lean` (`private`, `lifted`, `shared`,
/// `constraint_degree`, `C7a`-sorted `lookups` `(arg_deg, enable_deg)`), plus
/// Protocol v6 verifying-key `nodes` and `zeros` counts for `u16` wire-limit
/// guarding, optional `C7b` (`constraint_cap = 5`) metrics for `q >= 4` groups,
/// and GPU population eligibility (`gpu_eligible`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChipGroupingMetrics {
  pub name: String,
  pub width: usize,
  pub private: usize,
  pub shared: usize,
  pub lifted: usize,
  pub constraint_degree: usize,
  pub lookups: Vec<[usize; 2]>,
  pub nodes: usize,
  pub zeros: usize,
  #[serde(default)]
  pub private_cap5: usize,
  #[serde(default)]
  pub shared_cap5: usize,
  #[serde(default)]
  pub lifted_cap5: usize,
  #[serde(default)]
  pub constraint_degree_cap5: usize,
  #[serde(default)]
  pub lookups_cap5: Vec<[usize; 2]>,
  #[serde(default = "default_true")]
  pub gpu_eligible: bool,
}

/// Fixed maps supported by device trace population (`crates/aiur/src/trace.rs`).
const GPU_DEVICE_MAPS: &[&str] = &[
  "UInt8::from_field",
  "UInt8::raw_bit_decomposition",
  "UInt8::range_pair",
  "UInt8::raw_xor",
  "UInt8::raw_and",
  "UInt8::raw_or",
  "UInt8::raw_lt",
  "UInt8::raw_add",
  "UInt8::raw_sub",
  "UInt8::raw_mul",
  "UInt8::raw_xor_split4",
  "UInt8::raw_xor_split7",
  "UInt8::raw_sum_byte",
];

/// Word-hint channels supported by device trace population
/// (`crates/aiur/src/trace.rs`).
const GPU_DEVICE_HINTS: &[&str] = &[
  "u32.bytes",
  "u32.sub",
  "u32.add",
  "u32.add3",
  "u32.lt",
  "bytes_le",
  "ixcc.divmod",
  "ixcc.divmod64",
];

fn is_field_tuple(ty: &Type, len: Option<usize>) -> bool {
  match ty {
    Type::Tuple { items } => {
      len.is_none_or(|n| items.len() == n)
        && items.iter().all(|t| *t == Type::Field)
    },
    _ => false,
  }
}

/// Returns `true` when `action` is supported by GPU trace population
/// (matching `aiur::trace::stark::gpu::host_steps` / `step_hint_kind`), and
/// `false` for host-only hints (`ixvm.io.{claim,info,tag}`, `ixvm.params.*`,
/// `ixcc.guess.*`, `stark.io.info`, `kzg.io.div`, etc.) or unsupported fixed
/// maps.
pub fn action_gpu_eligible(
  action: &Action<u64>,
  map_names: &HashSet<&str>,
) -> bool {
  match action {
    Action::Hint { channel, key_type, r#type, .. } => {
      if channel.starts_with("ixcc.guess.")
        || channel.starts_with("ixvm.params.")
        || matches!(channel.as_str(), "stark.io.info" | "kzg.io.div")
      {
        return false;
      }
      if GPU_DEVICE_HINTS.contains(&channel.as_str()) {
        return true;
      }
      is_field_tuple(key_type, Some(2))
        && (*r#type == Type::Field || is_field_tuple(r#type, None))
    },
    Action::Call { name, .. } => {
      !map_names.contains(name.as_str())
        || GPU_DEVICE_MAPS.contains(&name.as_str())
    },
    _ => true,
  }
}

/// Returns `true` when every population step of `plan` runs on GPU.
pub fn function_plan_gpu_eligible(
  plan: &FunctionPlan<u64>,
  map_names: &HashSet<&str>,
) -> bool {
  plan.steps.iter().all(|step| action_gpu_eligible(&step.action, map_names))
}

/// Map each chip name in `trace` to whether every function targeting that chip
/// is GPU-eligible (`false` if any function invokes a host-only hint or
/// unsupported fixed map).
pub fn trace_chip_gpu_eligible(
  trace: &TraceArtifact<u64>,
  map_names: &HashSet<&str>,
) -> HashMap<String, bool> {
  let mut eligible: HashMap<String, bool> =
    trace.chips.iter().map(|c| (c.name.clone(), true)).collect();
  for f in &trace.functions {
    if !function_plan_gpu_eligible(f, map_names) {
      eligible.insert(f.chip.clone(), false);
    }
  }
  eligible
}

/// Conservative chip-name fallback used by [`chip_grouping_metrics`] when
/// `FunctionPlan` steps are not available. Prefer
/// [`chip_grouping_metrics_with_gpu`] with [`trace_chip_gpu_eligible`] when a
/// [`TraceArtifact`] is in scope.
fn default_chip_gpu_eligible(name: &str) -> bool {
  !matches!(
    name,
    "IxVMIO::read_claim"
      | "IxVMIO::read_info"
      | "IxVMIO::read_tag"
      | "IxVMIO::read_tag64"
      | "StarkIO::read_info"
      | "KzgIO::read_length"
      | "KzgIO::div4"
  )
}

const GOLDILOCKS_P: u64 = 0xffff_ffff_0000_0001;
const MAX_SUPPORT_TERMS: usize = 64;

fn gl_add(a: u64, b: u64) -> u64 {
  let sum = u128::from(a % GOLDILOCKS_P) + u128::from(b % GOLDILOCKS_P);
  u64::try_from(sum % u128::from(GOLDILOCKS_P)).unwrap_or(0)
}

fn gl_sub(a: u64, b: u64) -> u64 {
  let a = a % GOLDILOCKS_P;
  let b = b % GOLDILOCKS_P;
  if a >= b { a - b } else { GOLDILOCKS_P - (b - a) }
}

fn gl_mul(a: u64, b: u64) -> u64 {
  let prod = u128::from(a % GOLDILOCKS_P) * u128::from(b % GOLDILOCKS_P);
  u64::try_from(prod % u128::from(GOLDILOCKS_P)).unwrap_or(0)
}

fn poly_degree(p: &Polynomial<u64>) -> usize {
  match p {
    Polynomial::Const(_) => 0,
    Polynomial::Var(_) => 1,
    Polynomial::Add(xs) | Polynomial::Sub(xs) => {
      poly_degree(&xs[0]).max(poly_degree(&xs[1]))
    },
    Polynomial::Mul(xs) => {
      poly_degree(&xs[0]).saturating_add(poly_degree(&xs[1]))
    },
  }
}

fn poly_vars(p: &Polynomial<u64>, out: &mut Vec<usize>) {
  match p {
    Polynomial::Const(_) => {},
    Polynomial::Var(v) => out.push(*v),
    Polynomial::Add(xs) | Polynomial::Sub(xs) | Polynomial::Mul(xs) => {
      poly_vars(&xs[0], out);
      poly_vars(&xs[1], out);
    },
  }
}

fn poly_hash(p: &Polynomial<u64>) -> u64 {
  const MIX: u64 = 0x9e37_79b9_7f4a_7c15;
  match p {
    Polynomial::Const(c) => c.wrapping_mul(MIX) ^ 1,
    Polynomial::Var(v) => {
      u64::try_from(*v).unwrap_or(u64::MAX).wrapping_mul(MIX) ^ 2
    },
    Polynomial::Add(xs) => {
      poly_hash(&xs[0]).rotate_left(13)
        ^ poly_hash(&xs[1]).wrapping_mul(MIX)
        ^ 3
    },
    Polynomial::Sub(xs) => {
      poly_hash(&xs[0]).rotate_left(17)
        ^ poly_hash(&xs[1]).wrapping_mul(MIX)
        ^ 4
    },
    Polynomial::Mul(xs) => {
      poly_hash(&xs[0]).rotate_left(23)
        ^ poly_hash(&xs[1]).wrapping_mul(MIX)
        ^ 5
    },
  }
}

fn simp_add(a: Polynomial<u64>, b: Polynomial<u64>) -> Polynomial<u64> {
  match (a, b) {
    (Polynomial::Const(x), Polynomial::Const(y)) => {
      Polynomial::Const(gl_add(x, y))
    },
    (Polynomial::Const(0), y) => y,
    (x, Polynomial::Const(0)) => x,
    (x, y) => Polynomial::Add(Box::new([x, y])),
  }
}

fn simp_sub(a: Polynomial<u64>, b: Polynomial<u64>) -> Polynomial<u64> {
  if a == b {
    return Polynomial::Const(0);
  }
  match (a, b) {
    (Polynomial::Const(x), Polynomial::Const(y)) => {
      Polynomial::Const(gl_sub(x, y))
    },
    (x, Polynomial::Const(0)) => x,
    (x, y) => Polynomial::Sub(Box::new([x, y])),
  }
}

fn simp_mul(a: Polynomial<u64>, b: Polynomial<u64>) -> Polynomial<u64> {
  match (a, b) {
    (Polynomial::Const(0), _) | (_, Polynomial::Const(0)) => {
      Polynomial::Const(0)
    },
    (Polynomial::Const(x), Polynomial::Const(y)) => {
      Polynomial::Const(gl_mul(x, y))
    },
    (Polynomial::Const(1), y) => y,
    (x, Polynomial::Const(1)) => x,
    (x, y) => Polynomial::Mul(Box::new([x, y])),
  }
}

fn erase_priv(
  p: &Polynomial<u64>,
  priv_cols: &HashSet<usize>,
) -> Polynomial<u64> {
  match p {
    Polynomial::Const(c) => Polynomial::Const(*c % GOLDILOCKS_P),
    Polynomial::Var(v) => {
      if priv_cols.contains(v) {
        Polynomial::Const(0)
      } else {
        Polynomial::Var(*v)
      }
    },
    Polynomial::Add(xs) => {
      simp_add(erase_priv(&xs[0], priv_cols), erase_priv(&xs[1], priv_cols))
    },
    Polynomial::Sub(xs) => {
      simp_sub(erase_priv(&xs[0], priv_cols), erase_priv(&xs[1], priv_cols))
    },
    Polynomial::Mul(xs) => {
      simp_mul(erase_priv(&xs[0], priv_cols), erase_priv(&xs[1], priv_cols))
    },
  }
}

fn is_silent(p: &Polynomial<u64>, priv_cols: &HashSet<usize>) -> bool {
  erase_priv(p, priv_cols) == Polynomial::Const(0)
}

fn select_argument_aux(
  selector: usize,
  priv_cols: &HashSet<usize>,
  extra: Option<usize>,
  p: &Polynomial<u64>,
) -> (Polynomial<u64>, Polynomial<u64>, Polynomial<u64>) {
  match p {
    Polynomial::Const(c) => {
      let c = *c % GOLDILOCKS_P;
      let b = if c == 0 {
        Polynomial::Const(0)
      } else {
        simp_mul(Polynomial::Var(selector), Polynomial::Const(c))
      };
      (Polynomial::Const(c), Polynomial::Const(c), b)
    },
    Polynomial::Var(v) => {
      if priv_cols.contains(v) || extra == Some(*v) {
        (Polynomial::Const(0), Polynomial::Var(*v), Polynomial::Var(*v))
      } else {
        (
          Polynomial::Var(*v),
          Polynomial::Var(*v),
          Polynomial::Mul(Box::new([
            Polynomial::Var(selector),
            Polynomial::Var(*v),
          ])),
        )
      }
    },
    Polynomial::Add(xs) => {
      let (ea, sa, ba) =
        select_argument_aux(selector, priv_cols, extra, &xs[0]);
      let (eb, sb, bb) =
        select_argument_aux(selector, priv_cols, extra, &xs[1]);
      let e = simp_add(ea, eb);
      let s = simp_add(sa, sb);
      if e == Polynomial::Const(0) {
        (e, s.clone(), s)
      } else {
        let direct = simp_mul(Polynomial::Var(selector), s.clone());
        if poly_degree(&direct) <= 1 {
          (e, s, direct)
        } else {
          let cand = simp_add(ba, bb);
          let best = if poly_degree(&cand) < poly_degree(&direct) {
            cand
          } else {
            direct
          };
          (e, s, best)
        }
      }
    },
    Polynomial::Sub(xs) => {
      let (ea, sa, ba) =
        select_argument_aux(selector, priv_cols, extra, &xs[0]);
      let (eb, sb, bb) =
        select_argument_aux(selector, priv_cols, extra, &xs[1]);
      let e = simp_sub(ea, eb);
      let s = simp_sub(sa, sb);
      if e == Polynomial::Const(0) {
        (e, s.clone(), s)
      } else {
        let direct = simp_mul(Polynomial::Var(selector), s.clone());
        if poly_degree(&direct) <= 1 {
          (e, s, direct)
        } else {
          let cand = simp_sub(ba, bb);
          let best = if poly_degree(&cand) < poly_degree(&direct) {
            cand
          } else {
            direct
          };
          (e, s, best)
        }
      }
    },
    Polynomial::Mul(xs) => {
      let (ea, sa, ba) =
        select_argument_aux(selector, priv_cols, extra, &xs[0]);
      let (eb, sb, bb) =
        select_argument_aux(selector, priv_cols, extra, &xs[1]);
      let e = simp_mul(ea, eb);
      let s = simp_mul(sa.clone(), sb.clone());
      if e == Polynomial::Const(0) {
        (e, s.clone(), s)
      } else {
        let direct = simp_mul(Polynomial::Var(selector), s.clone());
        if poly_degree(&direct) <= 1 {
          (e, s, direct)
        } else {
          let left = simp_mul(ba, sb);
          let right = simp_mul(sa, bb);
          let best_rd = if poly_degree(&right) < poly_degree(&direct) {
            right
          } else {
            direct
          };
          let best = if poly_degree(&left) < poly_degree(&best_rd) {
            left
          } else {
            best_rd
          };
          (e, s, best)
        }
      }
    },
  }
}

fn select_argument_degree(
  selector: usize,
  priv_cols: &HashSet<usize>,
  extra: Option<usize>,
  p: &Polynomial<u64>,
) -> usize {
  poly_degree(&select_argument_aux(selector, priv_cols, extra, p).2)
}

fn supports_avoiding(
  skip: &HashSet<usize>,
  p: &Polynomial<u64>,
) -> Vec<Vec<usize>> {
  match p {
    Polynomial::Const(c) => {
      if *c % GOLDILOCKS_P == 0 {
        Vec::new()
      } else {
        vec![Vec::new()]
      }
    },
    Polynomial::Var(v) => {
      if skip.contains(v) {
        Vec::new()
      } else {
        vec![vec![*v]]
      }
    },
    Polynomial::Add(xs) | Polynomial::Sub(xs) => {
      let mut out = supports_avoiding(skip, &xs[0]);
      out.extend(supports_avoiding(skip, &xs[1]));
      out
    },
    Polynomial::Mul(xs) => {
      let sa = supports_avoiding(skip, &xs[0]);
      if sa.is_empty() {
        return Vec::new();
      }
      let sb = supports_avoiding(skip, &xs[1]);
      if sb.is_empty() {
        return Vec::new();
      }
      if sa.len().saturating_mul(sb.len()) <= MAX_SUPPORT_TERMS {
        let mut out = Vec::with_capacity(sa.len() * sb.len());
        for x in &sa {
          for y in &sb {
            let mut merged = x.clone();
            for &v in y {
              if !merged.contains(&v) {
                merged.push(v);
              }
            }
            out.push(merged);
          }
        }
        out
      } else if sa.len() <= sb.len() {
        sa
      } else {
        sb
      }
    },
  }
}

fn dedup_polys(polys: Vec<Polynomial<u64>>) -> Vec<Polynomial<u64>> {
  let mut seen: HashMap<u64, Vec<usize>> = HashMap::new();
  let mut out: Vec<Polynomial<u64>> = Vec::new();
  for p in polys {
    let h = poly_hash(&p);
    let bucket = seen.entry(h).or_default();
    if !bucket.iter().any(|&idx| out[idx] == p) {
      bucket.push(out.len());
      out.push(p);
    }
  }
  out
}

#[derive(Clone, Debug)]
struct CapMetrics {
  private: usize,
  shared: usize,
  lifted: usize,
  constraint_degree: usize,
  lookups: Vec<[usize; 2]>,
}

fn compute_cap_metrics(
  chip: &Chip<u64>,
  provided: &[Polynomial<u64>],
  all_args: &[Polynomial<u64>],
  required_enables: &[&Polynomial<u64>],
  constraint_cap: usize,
) -> CapMetrics {
  let selector = chip.activation;
  let threshold = constraint_cap.saturating_sub(1);

  let mut priv_cols: HashSet<usize> = HashSet::new();
  priv_cols.insert(selector);

  let mut required: Vec<&Polynomial<u64>> =
    chip.constraints.iter().filter(|c| poly_degree(c) > threshold).collect();
  required.extend(required_enables.iter().copied());

  let mut terms: Vec<Vec<usize>> = Vec::new();
  for p in &required {
    if !is_silent(p, &priv_cols) {
      for xs in supports_avoiding(&priv_cols, p) {
        if !xs.is_empty() {
          terms.push(xs);
        }
      }
    }
  }
  for _ in 0..chip.width {
    if terms.is_empty() {
      break;
    }
    let mut counts: HashMap<usize, usize> = HashMap::new();
    let mut best_var = selector;
    let mut best_score = 0usize;
    for xs in &terms {
      for &v in xs {
        if !priv_cols.contains(&v) {
          let sc = counts.entry(v).and_modify(|c| *c += 1).or_insert(1);
          if *sc > best_score || (*sc == best_score && v < best_var) {
            best_var = v;
            best_score = *sc;
          }
        }
      }
    }
    if best_score == 0 {
      break;
    }
    priv_cols.insert(best_var);
    terms.retain(|xs| !xs.contains(&best_var));
  }
  for p in &required {
    if !is_silent(p, &priv_cols) {
      let mut vars = Vec::new();
      poly_vars(p, &mut vars);
      for v in vars {
        priv_cols.insert(v);
      }
    }
  }

  let mut pending: Vec<Polynomial<u64>> = dedup_polys(
    all_args
      .iter()
      .filter(|p| select_argument_degree(selector, &priv_cols, None, p) > 2)
      .cloned()
      .collect(),
  );
  for _ in 0..chip.width {
    if pending.is_empty() {
      break;
    }
    let mut var_to_pending: HashMap<usize, Vec<usize>> = HashMap::new();
    for (idx, p) in pending.iter().enumerate() {
      let mut vars = Vec::new();
      poly_vars(p, &mut vars);
      vars.sort_unstable();
      vars.dedup();
      for v in vars {
        if !priv_cols.contains(&v) {
          var_to_pending.entry(v).or_default().push(idx);
        }
      }
    }
    let mut cands: Vec<(usize, usize, Vec<usize>)> = var_to_pending
      .into_iter()
      .map(|(v, idxs)| (v, idxs.len(), idxs))
      .collect();
    cands.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let mut best_var = selector;
    let mut best_score = 0usize;
    for (v, upper, idxs) in cands {
      if upper < best_score
        || (upper == best_score && best_score > 0 && v >= best_var)
      {
        break;
      }
      let mut sc = 0usize;
      for idx in idxs {
        if select_argument_degree(selector, &priv_cols, Some(v), &pending[idx])
          <= 2
        {
          sc += 1;
        }
      }
      if sc > best_score || (sc == best_score && sc > 0 && v < best_var) {
        best_var = v;
        best_score = sc;
      }
    }
    if best_score == 0 {
      break;
    }
    let mut next_priv = priv_cols.clone();
    next_priv.insert(best_var);
    let remaining: Vec<Polynomial<u64>> = pending
      .iter()
      .filter(|p| select_argument_degree(selector, &next_priv, None, p) > 2)
      .cloned()
      .collect();
    if remaining.len() >= pending.len() {
      break;
    }
    priv_cols = next_priv;
    pending = remaining;
  }

  let lifted = pending.len();
  let arg_deg = |ps: &[Polynomial<u64>]| -> usize {
    ps.iter()
      .map(|p| {
        let d = select_argument_degree(selector, &priv_cols, None, p);
        if d > 2 { 1 } else { d }
      })
      .max()
      .unwrap_or(0)
  };
  let mut lookups: Vec<[usize; 2]> =
    Vec::with_capacity(1 + chip.sends.len() + chip.memory.len());
  lookups.push([arg_deg(provided), 1]);
  for s in &chip.sends {
    lookups.push([arg_deg(&s.args), poly_degree(&s.enable)]);
  }
  for m in &chip.memory {
    let mut m_args = Vec::with_capacity(1 + m.values.len());
    m_args.push(m.address.clone());
    m_args.extend(m.values.iter().cloned());
    lookups.push([arg_deg(&m_args), poly_degree(&m.enable)]);
  }
  // `C7a`: align send/memory buckets by `(arg_deg desc, enable_deg desc)` while
  // keeping `receive` fixed at slot 0.
  if lookups.len() > 2 {
    lookups[1..].sort_by(|a, b| b[0].cmp(&a[0]).then_with(|| b[1].cmp(&a[1])));
  }

  let member_constraint_deg = chip
    .constraints
    .iter()
    .map(|c| {
      let d = poly_degree(c);
      if is_silent(c, &priv_cols) { d } else { d.saturating_add(1) }
    })
    .max()
    .unwrap_or(0);
  let constraint_degree =
    member_constraint_deg.max(if lifted == 0 { 2 } else { 3 });
  let private = priv_cols.len();
  let shared = chip.width.saturating_sub(private);

  CapMetrics { private, shared, lifted, constraint_degree, lookups }
}

/// Compute exact `Aiur.Optimized.Grouping` layout metrics (`private`, `shared`,
/// `lifted`, `constraint_degree`, `C7a`-sorted `lookups`), optional `C7b`
/// (`cap = 5`) metrics, and explicit `gpu_eligible` directly from an exported
/// [`Chip<u64>`], matching `Aiur/Examples/GroupingTune.lean` and
/// `Aiur/Aiur/Optimized/Grouping/Compile.lean`.
pub fn chip_grouping_metrics_with_gpu(
  chip: &Chip<u64>,
  nodes: usize,
  zeros: usize,
  gpu_eligible: bool,
) -> ChipGroupingMetrics {
  let max_raw_deg = chip.constraints.iter().map(poly_degree).max().unwrap_or(0);
  let base_cap: usize = if max_raw_deg > 3 { 5 } else { 3 };

  let mut provided: Vec<Polynomial<u64>> =
    Vec::with_capacity(chip.inputs.len() + chip.output.len() + 2);
  provided.push(Polynomial::Const(1));
  for &v in &chip.inputs {
    provided.push(Polynomial::Var(v));
  }
  provided.extend(chip.output.iter().cloned());
  if let Some(col) = chip.depth.column {
    provided.push(Polynomial::Var(col));
  }

  let mut all_args = provided.clone();
  let mut required_enables: Vec<&Polynomial<u64>> =
    Vec::with_capacity(chip.sends.len() + chip.memory.len());
  for s in &chip.sends {
    all_args.extend(s.args.iter().cloned());
    required_enables.push(&s.enable);
  }
  for m in &chip.memory {
    all_args.push(m.address.clone());
    all_args.extend(m.values.iter().cloned());
    required_enables.push(&m.enable);
  }

  let base = compute_cap_metrics(
    chip,
    &provided,
    &all_args,
    &required_enables,
    base_cap,
  );
  let cap5 = if max_raw_deg == 3 {
    compute_cap_metrics(chip, &provided, &all_args, &required_enables, 5)
  } else {
    base.clone()
  };

  ChipGroupingMetrics {
    name: chip.name.clone(),
    width: chip.width,
    private: base.private,
    shared: base.shared,
    lifted: base.lifted,
    constraint_degree: base.constraint_degree,
    lookups: base.lookups,
    nodes,
    zeros,
    private_cap5: cap5.private,
    shared_cap5: cap5.shared,
    lifted_cap5: cap5.lifted,
    constraint_degree_cap5: cap5.constraint_degree,
    lookups_cap5: cap5.lookups,
    gpu_eligible,
  }
}

/// Compute exact `Aiur.Optimized.Grouping` layout metrics directly from an
/// exported [`Chip<u64>`], inferring `gpu_eligible` from the chip name when
/// `FunctionPlan` steps are unavailable.
pub fn chip_grouping_metrics(
  chip: &Chip<u64>,
  nodes: usize,
  zeros: usize,
) -> ChipGroupingMetrics {
  chip_grouping_metrics_with_gpu(
    chip,
    nodes,
    zeros,
    default_chip_gpu_eligible(&chip.name),
  )
}

#[cfg(test)]
mod tests {
  use super::*;
  use aiur::trace::stark::{
    CircuitStatistics,
    streaming::{CircuitSlice, ShardLayout},
  };

  fn sample_stats() -> ExecutionStatistics {
    ExecutionStatistics {
      log_blowup: 2,
      extension_degree: 3,
      circuits: vec![
        CircuitMeasurements {
          shape: CircuitStatistics {
            name: "hot".into(),
            stage1_width: 20,
            stage2_width: 12,
            preprocessed_width: 0,
            preprocessed_height: 0,
            lookups: 8,
            lookup_group_size: 2,
            quotient_degree: 2,
          },
          rows: 100,
          cache_hits: 5,
        },
        CircuitMeasurements {
          shape: CircuitStatistics {
            name: "fixed_u8".into(),
            stage1_width: 1,
            stage2_width: 3,
            preprocessed_width: 3,
            preprocessed_height: 256,
            lookups: 1,
            lookup_group_size: 1,
            quotient_degree: 1,
          },
          rows: 256,
          cache_hits: 0,
        },
        CircuitMeasurements {
          shape: CircuitStatistics {
            name: "inactive".into(),
            stage1_width: 50,
            stage2_width: 18,
            preprocessed_width: 0,
            preprocessed_height: 0,
            lookups: 12,
            lookup_group_size: 2,
            quotient_degree: 2,
          },
          rows: 0,
          cache_hits: 0,
        },
      ],
    }
  }

  #[test]
  fn exact_fft_cost_matches_multistark_v6_formulas_and_layout() {
    let stats = sample_stats();
    let s = FftSummary::from_execution_statistics(&stats);
    assert_eq!(s.total_circuits, 3);
    assert_eq!(s.active_circuits, 2);
    assert_eq!(s.active_stage1_cols, 21);
    assert_eq!(s.active_stage2_cols, 15);

    // hot: H = 128 (log2 = 7), B = 4 (B+1 = 5), L = 512 (log2 = 9), D = 3, Q = 2
    // W1 = 20, W2_base = 12, Wq_base = 6
    let hot = s.circuits.iter().find(|c| c.name == "hot").unwrap();
    assert_eq!(hot.padded_rows, 128);
    assert_eq!(hot.s1_fft_ops, 20 * 5 * 128 * 7);
    assert_eq!(hot.s2_fft_ops, 12 * 5 * 128 * 7);
    assert_eq!(hot.q_fft_ops, 3 * (256 * 8) + 6 * 5 * 128 * 7);
    assert_eq!(hot.full_domain_fft_ops, (20 + 12 + 6) * (128 * 7 + 512 * 9));
    assert_eq!(hot.lde_cells, 512 * (20 + 12 + 6));
    assert_eq!(hot.stage1_words, 128 * 20);
    assert_eq!(hot.stage2_words, 128 * 12);
    assert_eq!(hot.quotient_words, 128 * 6);

    // fixed_u8: H = 256 (log2 = 8), L = 1024 (log2 = 10), W1 = 1, W2 = 3, Q = 1 (Wq = 3)
    // Preprocessed width (3) is setup-only and excluded from per-proof FFT/LDE.
    let fixed = s.circuits.iter().find(|c| c.name == "fixed_u8").unwrap();
    assert_eq!(fixed.s1_fft_ops, 5 * 256 * 8);
    assert_eq!(fixed.s2_fft_ops, 3 * 5 * 256 * 8);
    assert_eq!(fixed.q_fft_ops, 3 * (256 * 8) + 3 * 5 * 256 * 8);
    assert_eq!(fixed.lde_cells, 1024 * (1 + 3 + 3));

    // Single-shard BatchLayout must match from_execution_statistics identically.
    let layout = BatchLayout {
      version: 1,
      shards: vec![ShardLayout {
        circuits: vec![
          CircuitSlice { first: 0, rows: 100, height: 128 },
          CircuitSlice { first: 0, rows: 256, height: 256 },
          CircuitSlice { first: 0, rows: 0, height: 0 },
        ],
        fixed_counts: true,
      }],
      memory_intervals: vec![],
    };
    assert_eq!(FftSummary::from_layout(&stats, &layout), s);

    // Aggregation across 2 identical shards doubles all totals.
    let mut agg = FftAggregate::new();
    agg.add_shard(&s);
    agg.add_shard(&s);
    let doubled = agg.finish();
    assert_eq!(doubled.total_fft_ops, s.total_fft_ops * 2);
    assert_eq!(doubled.lde_cells, s.lde_cells * 2);
    assert_eq!(doubled.fri_lde_cells, s.fri_lde_cells * 2);
    assert_eq!(doubled.circuits[0].active_shards, 2);
  }

  #[test]
  fn chip_grouping_metrics_matches_select_argument_and_lifting() {
    use aiur::trace::{ChipDepth, Send as TraceSend};

    // Chip with width 5 (vars 0..3 + activation=4):
    // - send 0 has enable = var(0) (must become private) and arg = (1 - var(0)) * var(1)
    //   which select_argument rewrites to (s - var(0)) * var(1) of degree 2 -> lifted == 0!
    let chip = Chip {
      name: "Prog::test_sel".into(),
      width: 5,
      activation: 4,
      inputs: vec![1, 2],
      output: vec![Polynomial::Var(3)],
      constraints: vec![Polynomial::Mul(Box::new([
        Polynomial::Var(0),
        Polynomial::Sub(Box::new([Polynomial::Var(0), Polynomial::Const(1)])),
      ]))],
      sends: vec![TraceSend {
        channel: "Prog::callee".into(),
        args: vec![Polynomial::Mul(Box::new([
          Polynomial::Sub(Box::new([Polynomial::Const(1), Polynomial::Var(0)])),
          Polynomial::Var(1),
        ]))],
        result: vec![3],
        enable: Polynomial::Var(0),
      }],
      memory: vec![],
      depth: ChipDepth::default(),
    };
    let m = chip_grouping_metrics(&chip, 120, 15);
    assert_eq!(m.name, "Prog::test_sel");
    assert_eq!(m.width, 5);
    assert_eq!(m.private, 2); // activation (4) + enable var (0)
    assert_eq!(m.shared, 3);
    assert_eq!(m.lifted, 0);
    assert_eq!(m.constraint_degree, 2);
    assert_eq!(m.lookups, vec![[2, 1], [2, 1]]);
    assert_eq!(m.nodes, 120);
    assert_eq!(m.zeros, 15);

    // Chip with a quadratic argument var(1) * var(2) where neither factor is
    // private: making var(1) private drops it to degree 2 (1 extra private,
    // 0 lifted) — check that greedy factor selection lowers lifted to 0.
    let chip_quad = Chip {
      name: "Prog::test_quad".into(),
      width: 4,
      activation: 3,
      inputs: vec![0, 1],
      output: vec![Polynomial::Mul(Box::new([
        Polynomial::Var(1),
        Polynomial::Var(2),
      ]))],
      constraints: vec![],
      sends: vec![],
      memory: vec![],
      depth: ChipDepth::default(),
    };
    let mq = chip_grouping_metrics(&chip_quad, 40, 4);
    assert_eq!(mq.lifted, 0);
    assert_eq!(mq.private, 2); // activation (3) + factor var (1)
    assert_eq!(mq.shared, 2);
    assert!(mq.gpu_eligible);
  }

  #[test]
  fn chip_grouping_metrics_c7a_sorts_sends_and_computes_c7b_cap5() {
    use aiur::trace::{ChipDepth, Send as TraceSend};

    // Width 6 (vars 0..4 + activation=5):
    // - Cubic constraint var(1) * var(2) * var(3) forces var(1) private under cap=3
    //   (private=3, shared=3, constraint_degree=3), while cap=5 leaves it shared
    //   (private_cap5=2, shared_cap5=4, constraint_degree_cap5=4).
    // - Sends are intentionally unsorted so C7a sorting is exercised while keeping
    //   receive ([1, 1]) pinned at slot 0.
    let cubic = Polynomial::Mul(Box::new([
      Polynomial::Mul(Box::new([Polynomial::Var(1), Polynomial::Var(2)])),
      Polynomial::Var(3),
    ]));
    let en_deg2 =
      Polynomial::Mul(Box::new([Polynomial::Var(0), Polynomial::Var(0)]));
    let chip = Chip {
      name: "Prog::test_c7ab".into(),
      width: 6,
      activation: 5,
      inputs: vec![0],
      output: vec![Polynomial::Var(0)],
      constraints: vec![cubic],
      sends: vec![
        TraceSend {
          channel: "Prog::c0".into(),
          args: vec![Polynomial::Var(0)],
          result: vec![0],
          enable: Polynomial::Var(0),
        },
        TraceSend {
          channel: "Prog::c1".into(),
          args: vec![Polynomial::Var(4)],
          result: vec![0],
          enable: Polynomial::Var(0),
        },
        TraceSend {
          channel: "Prog::c2".into(),
          args: vec![Polynomial::Var(0)],
          result: vec![0],
          enable: en_deg2.clone(),
        },
        TraceSend {
          channel: "Prog::c3".into(),
          args: vec![Polynomial::Var(4)],
          result: vec![0],
          enable: en_deg2,
        },
      ],
      memory: vec![],
      depth: ChipDepth::default(),
    };
    let m = chip_grouping_metrics(&chip, 80, 10);
    assert_eq!(m.private, 3);
    assert_eq!(m.shared, 3);
    assert_eq!(m.lifted, 0);
    assert_eq!(m.constraint_degree, 3);
    assert_eq!(m.lookups, vec![[1, 1], [2, 2], [2, 1], [1, 2], [1, 1]]);
    assert_eq!(m.private_cap5, 2);
    assert_eq!(m.shared_cap5, 4);
    assert_eq!(m.lifted_cap5, 0);
    assert_eq!(m.constraint_degree_cap5, 4);
    assert_eq!(m.lookups_cap5, vec![[1, 1], [2, 2], [2, 1], [1, 2], [1, 1]]);
    assert!(m.gpu_eligible);

    // Backward compatibility: legacy JSON omitting cap5 / gpu_eligible still deserializes.
    let legacy = serde_json::json!({
      "name": "Prog::legacy",
      "width": 4,
      "private": 1,
      "shared": 3,
      "lifted": 0,
      "constraint_degree": 2,
      "lookups": [[1, 1]],
      "nodes": 10,
      "zeros": 2,
    });
    let parsed: ChipGroupingMetrics = serde_json::from_value(legacy).unwrap();
    assert_eq!(parsed.private_cap5, 0);
    assert!(parsed.lookups_cap5.is_empty());
    assert!(parsed.gpu_eligible);
  }

  #[test]
  fn gpu_eligibility_isolates_host_hints_and_unsupported_maps() {
    use aiur::trace::{ChipDepth, PopulationStep};

    let map_names: HashSet<&str> =
      HashSet::from(["UInt8::range_pair", "CustomMap::host_only"]);
    let two_fields = Type::Tuple { items: vec![Type::Field, Type::Field] };
    let key32 = Type::Tuple { items: vec![Type::Field; 32] };
    let hint = |channel: &str, key_type: Type, r#type: Type| Action::Hint {
      channel: channel.into(),
      instruction: 0,
      r#type,
      key_type,
      key: vec![],
      dest: vec![0],
    };

    assert!(action_gpu_eligible(
      &hint("u32.add", two_fields.clone(), two_fields.clone()),
      &map_names
    ));
    assert!(action_gpu_eligible(
      &hint("ixcc.divmod", two_fields.clone(), two_fields.clone()),
      &map_names
    ));
    assert!(action_gpu_eligible(
      &hint("ixvm.io.read", two_fields.clone(), Type::Field),
      &map_names
    ));
    assert!(!action_gpu_eligible(
      &hint("ixvm.io.claim", key32.clone(), two_fields.clone()),
      &map_names
    ));
    assert!(!action_gpu_eligible(
      &hint(
        "ixvm.io.info",
        Type::Tuple { items: vec![Type::Field, key32.clone()] },
        two_fields.clone(),
      ),
      &map_names
    ));
    assert!(!action_gpu_eligible(
      &hint(
        "ixvm.io.tag",
        Type::Tuple { items: vec![Type::Field, key32] },
        Type::Field,
      ),
      &map_names
    ));
    assert!(!action_gpu_eligible(
      &hint("ixcc.guess.splitRadix6", Type::Field, two_fields.clone()),
      &map_names
    ));
    assert!(!action_gpu_eligible(
      &hint("ixcc.guess.two_field", two_fields.clone(), Type::Field),
      &map_names
    ));
    let fields8 = Type::Tuple { items: vec![Type::Field; 8] };
    assert!(!action_gpu_eligible(
      &hint("ixvm.params.claim_len", Type::Field, Type::Field),
      &map_names
    ));
    assert!(!action_gpu_eligible(
      &hint("ixvm.params.count", Type::Field, Type::Field),
      &map_names
    ));
    assert!(!action_gpu_eligible(
      &hint("ixvm.params.key", two_fields.clone(), fields8),
      &map_names
    ));
    assert!(!action_gpu_eligible(
      &hint("ixvm.params.span", two_fields.clone(), two_fields.clone()),
      &map_names
    ));
    assert!(!action_gpu_eligible(
      &hint(
        "ixvm.params.tagkey",
        two_fields.clone(),
        Type::Tuple { items: vec![Type::Field; 32] },
      ),
      &map_names
    ));
    assert!(!action_gpu_eligible(
      &hint("stark.io.info", two_fields.clone(), two_fields.clone()),
      &map_names
    ));
    assert!(!action_gpu_eligible(
      &hint("kzg.io.div", two_fields.clone(), Type::Field),
      &map_names
    ));
    assert!(action_gpu_eligible(
      &Action::Call {
        name: "UInt8::range_pair".into(),
        args: vec![],
        dest: vec![],
      },
      &map_names
    ));
    assert!(!action_gpu_eligible(
      &Action::Call {
        name: "CustomMap::host_only".into(),
        args: vec![],
        dest: vec![],
      },
      &map_names
    ));
    assert!(action_gpu_eligible(
      &Action::Call { name: "Prog::callee".into(), args: vec![], dest: vec![] },
      &map_names
    ));

    let mk_chip = |name: &str| Chip {
      name: name.into(),
      width: 2,
      activation: 1,
      inputs: vec![0],
      output: vec![Polynomial::Var(0)],
      constraints: vec![],
      sends: vec![],
      memory: vec![],
      depth: ChipDepth::default(),
    };
    let trace = TraceArtifact {
      version: 1,
      modulus: GOLDILOCKS_P,
      limbs: vec![],
      chips: vec![mk_chip("Prog::gpu_ok"), mk_chip("Prog::host_guess")],
      functions: vec![
        FunctionPlan {
          name: "Prog::gpu_ok".into(),
          chip: "Prog::gpu_ok".into(),
          witnesses: 2,
          inputs: vec![0],
          output: vec![0],
          steps: vec![PopulationStep {
            guard: Polynomial::Const(1),
            action: hint("bytes_le", Type::Field, two_fields.clone()),
          }],
          writes: vec![],
        },
        FunctionPlan {
          name: "Prog::host_guess".into(),
          chip: "Prog::host_guess".into(),
          witnesses: 2,
          inputs: vec![0],
          output: vec![0],
          steps: vec![PopulationStep {
            guard: Polynomial::Const(1),
            action: hint("ixcc.guess.splitQuad", Type::Field, two_fields),
          }],
          writes: vec![],
        },
      ],
      groups: vec![],
      vectorized: vec![],
    };
    let map = trace_chip_gpu_eligible(&trace, &map_names);
    assert_eq!(map.get("Prog::gpu_ok"), Some(&true));
    assert_eq!(map.get("Prog::host_guess"), Some(&false));

    assert!(
      !chip_grouping_metrics(&mk_chip("IxVMIO::read_info"), 10, 2).gpu_eligible
    );
    assert!(
      chip_grouping_metrics(&mk_chip("IxVMIO::read_chunks16"), 10, 2)
        .gpu_eligible
    );
    assert!(
      chip_grouping_metrics(&mk_chip("IxVMIO::read_chunks32"), 10, 2)
        .gpu_eligible
    );
  }
}

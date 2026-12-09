//! Choose lookup group sizes from compiled constraint degrees and the FFT cost
//! tradeoff. This runs during backend assembly before exposing the system or
//! constructing its transcript.

use multi_stark::{
  expr::Source,
  graph::{ConstraintGraph, Node},
  lookup::{
    MAX_LOOKUP_GROUP, logup_constraint_count, logup_max_degree, stage2_width,
  },
  system::Circuit,
  types::Val,
};

/// Default per-byte FRI opening weight in leaf FFT-op equivalents for
/// [`LookupGroupPolicy::FriAware`]. Each opened base-field column costs
/// `8 * (num_queries + 2 * degree)` bytes in Stage 2 (`1,072 B/col` at
/// `num_queries = 128, degree = 3`) or `8 * (num_queries + degree)` bytes in
/// the quotient (`1,048 B/col`), plus recursive `ix_aggr` per-column opening
/// work (~`10M` FFT ops/col, or ~`9,300` ops/byte). A conservative weight of
/// `1_000` ops/byte ensures any strict reduction in opened columns dominates
/// tiny-height (`H <= 16`) quotient-intercept overhead without ever regressing
/// asymptotic (`H -> inf`) leaf FFT cost.
pub const DEFAULT_FRI_OP_WEIGHT: u128 = 1_000;

/// Policy controlling how [`retune_with_policy`] trades higher quotient degree
/// against narrower Stage-2 LogUp accumulator columns.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum LookupGroupPolicy {
  /// Require pure leaf-FFT dominance at every integer height `h >= 1`
  /// (exact legacy behavior matching `Aiur.MultiStarkSpec.retune`).
  #[default]
  FftDominance,
  /// Incorporate FRI query + OOD opening bytes (`1,072 B/col` Stage 2,
  /// `1,048 B/col` quotient at default Protocol v6 parameters) weighted by
  /// [`DEFAULT_FRI_OP_WEIGHT`] while preserving asymptotic leaf-FFT
  /// non-regression.
  FriAware,
  /// Like [`Self::FriAware`] with an explicit leaf-FFT-ops-per-FRI-byte weight.
  FriAwareWeighted(u128),
}

impl LookupGroupPolicy {
  /// Effective per-byte FRI opening weight (`0` for [`Self::FftDominance`]).
  pub const fn fri_op_weight(self) -> u128 {
    match self {
      Self::FftDominance => 0,
      Self::FriAware => DEFAULT_FRI_OP_WEIGHT,
      Self::FriAwareWeighted(weight) => weight,
    }
  }

  /// Parse a CLI policy name (`"fft"` / `"fft-dominance"` or `"fri"` /
  /// `"fri-aware"`).
  pub fn parse(raw: &str) -> Result<Self, String> {
    match raw {
      "fft" | "fft-dominance" => Ok(Self::FftDominance),
      "fri" | "fri-aware" => Ok(Self::FriAware),
      other => Err(format!(
        "unknown lookup-group policy {other:?} (expected \"fft\" or \"fri\")"
      )),
    }
  }

  pub const fn as_str(self) -> &'static str {
    match self {
      Self::FftDominance => "fft",
      Self::FriAware => "fri",
      Self::FriAwareWeighted(_) => "fri-weighted",
    }
  }
}

/// Per-shard FRI query + OOD opening bytes attributable to Stage-2 (`stage2`
/// base-field columns, opened at 2 OOD points) and quotient (`quotient * q_mult`
/// base-field columns, opened at 1 OOD point).
///
/// At Protocol v6 defaults (`num_queries = 128`, `degree = 3`, `is_zk = false`),
/// each Stage-2 base-field column costs `8 * (128 + 6) = 1,072` bytes and each
/// quotient base-field column costs `8 * (128 + 3) = 1,048` bytes.
pub fn fri_opening_bytes(
  stage2: usize,
  quotient: usize,
  degree: usize,
  is_zk: bool,
  num_queries: usize,
) -> Option<u128> {
  let d = u128::try_from(degree).ok()?;
  let q = u128::try_from(quotient).ok()?;
  let s2 = u128::try_from(stage2).ok()?;
  let queries = u128::try_from(num_queries).ok()?;
  let q_mult = if is_zk { d.checked_mul(2)? } else { d };
  let q_cols = q.checked_mul(q_mult)?;
  let s2_col_bytes = queries.checked_add(d.checked_mul(2)?)?.checked_mul(8)?;
  let q_col_bytes = queries.checked_add(d)?.checked_mul(8)?;
  s2.checked_mul(s2_col_bytes)?.checked_add(q_cols.checked_mul(q_col_bytes)?)
}

/// The group-dependent part of the FFT cost model, divided by row height,
/// paired with its per-shard FRI + OOD opening byte footprint.
/// For `h >= 2` leaf FFT cost is `h * (slope * log2(h) + intercept)`; `h = 1`
/// uses the clamped transform cost `one`. Main-trace work cancels across group
/// sizes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FftCost {
  one: u128,
  two: u128,
  slope: u128,
  intercept: u128,
  fri_bytes: u128,
}

impl FftCost {
  fn new(
    stage2: usize,
    quotient: usize,
    blowup: usize,
    degree: usize,
  ) -> Option<Self> {
    Self::new_with_fri(stage2, quotient, blowup, degree, false, 0)
  }

  fn new_with_fri(
    stage2: usize,
    quotient: usize,
    blowup: usize,
    degree: usize,
    is_zk: bool,
    num_queries: usize,
  ) -> Option<Self> {
    if !quotient.is_power_of_two() || !blowup.is_power_of_two() {
      return None;
    }
    let log_q = u128::from(quotient.ilog2());
    let log_b = u128::from(blowup.ilog2());
    let q_mult =
      if is_zk { (degree as u128).checked_mul(2)? } else { degree as u128 };
    let qd = (quotient as u128).checked_mul(q_mult)?;
    let b = blowup as u128;
    let trace = (b + 1).checked_mul(stage2 as u128)?;
    let slope = (b + 1).checked_mul((stage2 as u128).checked_add(qd)?)?;
    let intercept =
      qd.checked_mul(log_q.checked_add(b.checked_mul(log_b)?)?)?;
    let one = trace.checked_add(qd.checked_mul(
      log_q.max(1).checked_add(b.checked_mul(log_b.max(1))?)?,
    )?)?;
    let two = slope.checked_add(intercept)?;
    let fri_bytes = if num_queries == 0 {
      0
    } else {
      fri_opening_bytes(stage2, quotient, degree, is_zk, num_queries)?
    };
    Some(Self { one, two, slope, intercept, fri_bytes })
  }

  /// These three comparisons imply no larger leaf FFT cost for every integer
  /// height `h >= 1`, including both padded and unpadded statistics.
  const fn no_worse_than(self, other: Self) -> bool {
    self.one <= other.one && self.two <= other.two && self.slope <= other.slope
  }

  /// True iff `leaf_fft(self, H) + fri_op_weight * self.fri_bytes <=
  /// leaf_fft(other, H) + fri_op_weight * other.fri_bytes` for every
  /// power-of-two height `H = 2^k` (`k >= 0`). When `fri_op_weight == 0`,
  /// reduces identically to [`Self::no_worse_than`].
  fn no_worse_than_with_fri(self, other: Self, fri_op_weight: u128) -> bool {
    if fri_op_weight == 0 {
      return self.no_worse_than(other);
    }
    // Asymptotic non-regression as H -> infinity: never raise quotient degree
    // without strictly reducing opened-column slope (rejects equal-column ties).
    if self.slope > other.slope
      || (self.slope == other.slope && self.intercept > other.intercept)
    {
      return false;
    }
    let (Some(fri_self), Some(fri_other)) = (
      self.fri_bytes.checked_mul(fri_op_weight),
      other.fri_bytes.checked_mul(fri_op_weight),
    ) else {
      return false;
    };
    // Height H = 1.
    let (Some(self_one), Some(other_one)) =
      (self.one.checked_add(fri_self), other.one.checked_add(fri_other))
    else {
      return false;
    };
    if self_one > other_one {
      return false;
    }
    // Heights H = 2^k, k >= 1.
    if self.intercept <= other.intercept {
      // Leaf FFT difference is non-positive and non-increasing in k, so k = 1
      // (H = 2, where total leaf FFT is `2 * two`) is the tightest point.
      let (Some(self_two), Some(other_two)) = (
        self.two.checked_mul(2).and_then(|v| v.checked_add(fri_self)),
        other.two.checked_mul(2).and_then(|v| v.checked_add(fri_other)),
      ) else {
        return false;
      };
      return self_two <= other_two;
    }
    // Here self.slope < other.slope and self.intercept > other.intercept.
    // Leaf FFT penalty is positive only for 1 <= k <= floor(di / ds).
    let ds = other.slope - self.slope;
    let di = self.intercept - other.intercept;
    let k_max = di / ds;
    let Ok(k_max_u32) = u32::try_from(k_max) else {
      return false;
    };
    if k_max_u32 >= 120 {
      return false;
    }
    for k in 1..=k_max_u32 {
      let rem = di - ds * u128::from(k);
      let Some(penalty) = (1u128 << k).checked_mul(rem) else {
        return false;
      };
      let Some(lhs) = penalty.checked_add(fri_self) else {
        return false;
      };
      if lhs > fri_other {
        return false;
      }
    }
    if fri_self > fri_other {
      let k_first = k_max_u32 + 1;
      if k_first < 120 {
        let gain_per_row = ds * u128::from(k_first) - di;
        if let Some(leaf_gain) = (1u128 << k_first).checked_mul(gain_per_row)
          && fri_self - fri_other > leaf_gain
        {
          return false;
        }
      }
    }
    true
  }

  const fn score_with_fri(
    self,
    fri_op_weight: u128,
  ) -> (u128, u128, u128, u128) {
    if fri_op_weight == 0 {
      (self.slope, self.intercept, self.one, 0)
    } else {
      (self.slope, self.fri_bytes, self.intercept, self.one)
    }
  }
}

fn lookup_degrees(graph: &ConstraintGraph<Val>) -> Vec<(u32, u32)> {
  graph
    .lookups
    .iter()
    .map(|l| {
      let mult_deg = graph.degrees[l.multiplicity.index()];
      let payload_deg =
        l.args.iter().map(|&a| graph.degrees[a.index()]).max().unwrap_or(0);
      (mult_deg, payload_deg)
    })
    .collect()
}

fn logup_max_degree_for_order(
  degs: &[(u32, u32)],
  order: &[usize],
  group_size: usize,
) -> u32 {
  let group_size = group_size.max(1);
  order
    .chunks(group_size)
    .map(|chunk| {
      let sum: u32 = chunk.iter().map(|&i| degs[i].1).sum();
      let product_term = sum + 1;
      let mult_term =
        chunk.iter().map(|&i| degs[i].0 + sum - degs[i].1).max().unwrap_or(0);
      product_term.max(mult_term)
    })
    .max()
    .unwrap_or(1)
}

/// Deterministically pack lookup indices into `ceil(L / group)` buckets
/// (full chunks of size `group` plus an optional trailing remainder chunk) to
/// minimize the maximum chunk degree when lookups have mixed degrees.
fn balanced_lookup_order(degs: &[(u32, u32)], group: usize) -> Vec<usize> {
  let n = degs.len();
  if n <= 1 || group <= 1 {
    return (0..n).collect();
  }
  let num_chunks = n.div_ceil(group);
  let rem = n % group;
  let mut caps = vec![group; num_chunks];
  if rem != 0 {
    caps[num_chunks - 1] = rem;
  }
  let mut sorted: Vec<usize> = (0..n).collect();
  // Place highest payload-degree (then multiplicity-degree) lookups first so
  // they spread evenly across chunks and prefer the shorter remainder chunk.
  sorted.sort_by(|&a, &b| {
    (degs[b].1, degs[b].0, a).cmp(&(degs[a].1, degs[a].0, b))
  });
  let mut buckets: Vec<Vec<usize>> = vec![Vec::new(); num_chunks];
  let mut sum_payload = vec![0u32; num_chunks];
  for idx in sorted {
    let (mult_d, payload_d) = degs[idx];
    let best_bucket = (0..num_chunks)
      .filter(|&b| buckets[b].len() < caps[b])
      .min_by_key(|&b| {
        let new_sum = sum_payload[b] + payload_d;
        let prod = new_sum + 1;
        let mut worst_mult = mult_d + new_sum - payload_d;
        for &prev in &buckets[b] {
          let (pm, pp) = degs[prev];
          worst_mult = worst_mult.max(pm + new_sum - pp);
        }
        (prod.max(worst_mult), new_sum, caps[b], b)
      })
      .unwrap();
    buckets[best_bucket].push(idx);
    sum_payload[best_bucket] += payload_d;
  }
  buckets.into_iter().flatten().collect()
}

fn max_degree(circuit: &Circuit<Val>, group: usize) -> usize {
  circuit
    .graph
    .max_constraint_degree
    .max(logup_max_degree(&circuit.graph, group)) as usize
}

fn quotient_degree_from_max(max_degree: usize, is_zk: bool) -> Option<usize> {
  if is_zk {
    max_degree.max(1).checked_next_power_of_two()
  } else {
    (max_degree.max(2) - 1).checked_next_power_of_two()
  }
}

fn quotient_degree(
  circuit: &Circuit<Val>,
  group: usize,
  is_zk: bool,
) -> Option<usize> {
  quotient_degree_from_max(max_degree(circuit, group), is_zk)
}

/// Synchronize all derived logUp metadata for `group` before the system or
/// prover key is exposed. The prover key holds only preprocessed PCS data,
/// which lookup grouping does not change.
pub(super) fn set_group(
  circuit: &mut Circuit<Val>,
  group: usize,
  degree: usize,
) {
  circuit.lookup_group_size = group;
  circuit.stage_2_width = stage2_width(circuit.num_lookups, group, degree);
  circuit.constraint_count = circuit.graph.zeros.len()
    + logup_constraint_count(circuit.num_lookups, group, degree);
  circuit.max_constraint_degree = max_degree(circuit, group);
}

#[cfg(test)]
pub(super) fn retune(circuit: &mut Circuit<Val>, blowup: usize, degree: usize) {
  retune_with_policy(
    circuit,
    blowup,
    degree,
    false,
    0,
    LookupGroupPolicy::FftDominance,
  );
}

pub(super) fn retune_with_zk(
  circuit: &mut Circuit<Val>,
  blowup: usize,
  degree: usize,
  is_zk: bool,
) {
  retune_with_policy(
    circuit,
    blowup,
    degree,
    is_zk,
    0,
    LookupGroupPolicy::FftDominance,
  );
}

pub(super) fn retune_with_policy(
  circuit: &mut Circuit<Val>,
  blowup: usize,
  degree: usize,
  is_zk: bool,
  num_queries: usize,
  policy: LookupGroupPolicy,
) {
  // Authored Aiur constraints never reference stage 2. Retain the layout if a
  // circuit ever does, since changing its column count would change column IDs.
  if circuit
    .graph
    .nodes
    .iter()
    .any(|node| matches!(node, Node::Var(col) if col.source == Source::Stage2))
  {
    return;
  }
  let fri_weight = policy.fri_op_weight();
  let make_cost = |stage2: usize, quotient: usize| {
    if fri_weight == 0 {
      FftCost::new(stage2, quotient, blowup, degree)
    } else {
      FftCost::new_with_fri(
        stage2,
        quotient,
        blowup,
        degree,
        is_zk,
        num_queries,
      )
    }
  };
  let Some(initial_cost) =
    make_cost(circuit.stage_2_width, circuit.quotient_degree_for(is_zk))
  else {
    return;
  };
  let max_group = circuit.num_lookups.clamp(1, MAX_LOOKUP_GROUP);
  let degs = lookup_degrees(&circuit.graph);
  let has_mixed =
    degs.first().is_some_and(|first| degs.iter().any(|d| d != first));

  // For each allowed quotient degree (sorted ascending, starting from the
  // initial quotient), keep the lowest-cost grouping, preferring original
  // lookup order on ties so reordering only occurs for a strict cost win.
  let mut by_quotient: Vec<(usize, FftCost, usize, Option<Vec<usize>>)> =
    Vec::new();
  let mut record = |quotient: usize,
                    cost: FftCost,
                    group: usize,
                    order: Option<Vec<usize>>| {
    if let Some(entry) = by_quotient.iter_mut().find(|e| e.0 == quotient) {
      let better = cost.score_with_fri(fri_weight)
        < entry.1.score_with_fri(fri_weight)
        || (cost.score_with_fri(fri_weight)
          == entry.1.score_with_fri(fri_weight)
          && order.is_none()
          && entry.3.is_some());
      if better {
        *entry = (quotient, cost, group, order);
      }
    } else {
      by_quotient.push((quotient, cost, group, order));
    }
  };

  for group in 1..=max_group {
    let Some(quotient) = quotient_degree(circuit, group, is_zk) else {
      continue;
    };
    if quotient > blowup {
      continue;
    }
    let Some(cost) =
      make_cost(stage2_width(circuit.num_lookups, group, degree), quotient)
    else {
      continue;
    };
    record(quotient, cost, group, None);
  }

  if has_mixed {
    for group in 2..=max_group {
      let order = balanced_lookup_order(&degs, group);
      let max_deg = circuit
        .graph
        .max_constraint_degree
        .max(logup_max_degree_for_order(&degs, &order, group))
        as usize;
      let Some(quotient) = quotient_degree_from_max(max_deg, is_zk) else {
        continue;
      };
      if quotient > blowup {
        continue;
      }
      let Some(cost) =
        make_cost(stage2_width(circuit.num_lookups, group, degree), quotient)
      else {
        continue;
      };
      record(quotient, cost, group, Some(order));
    }
  }

  // Advance across ascending quotient degrees only when the higher-quotient
  // layout dominates the current best at every power-of-two height `h >= 1`
  // under `policy` (all integer heights `h >= 1` when `fri_weight == 0`).
  by_quotient.sort_by_key(|e| e.0);
  let mut best_group = circuit.lookup_group_size;
  let mut best_cost = initial_cost;
  let mut best_order: Option<Vec<usize>> = None;
  for (_, cost, group, order) in by_quotient {
    if cost.no_worse_than_with_fri(best_cost, fri_weight)
      && cost.score_with_fri(fri_weight) < best_cost.score_with_fri(fri_weight)
    {
      best_group = group;
      best_cost = cost;
      best_order = order;
    }
  }

  if let Some(order) = best_order {
    let original = std::mem::take(&mut circuit.graph.lookups);
    circuit.graph.lookups =
      order.into_iter().map(|i| original[i].clone()).collect();
  }
  set_group(circuit, best_group, degree);
}

#[cfg(test)]
mod tests {
  use super::*;
  use multi_stark::{
    expr::Expr,
    lookup::Lookup,
    system::{CircuitInputs, System, compute_vk_digest},
    types::{
      CommitmentParameters, ExtVal3, FriParameters, GoldilocksBlake3V6Config,
    },
  };

  fn cost_at(
    stage2: usize,
    quotient: usize,
    blowup: usize,
    h: usize,
    degree: usize,
  ) -> f64 {
    let [stage2, quotient, blowup, h, degree] =
      [stage2, quotient, blowup, h, degree]
        .map(|n| f64::from(u32::try_from(n).unwrap()));
    let transform = |n: f64| n * n.max(2.0).log2();
    (blowup + 1.0) * stage2 * transform(h)
      + degree * transform(quotient * h)
      + degree * quotient * transform(blowup * h)
  }

  #[test]
  fn fft_dominance_preserves_cost_at_small_and_large_heights() {
    for degree in [2usize, 3] {
      for blowup in [1, 2, 4, 8] {
        for before_q in [1, 2, 4, 8] {
          for after_q in [1, 2, 4, 8] {
            for before_s2 in [3, 6, 12, 24, 48, 192] {
              for after_s2 in [3, 6, 12, 24, 48, 192] {
                let before =
                  FftCost::new(before_s2, before_q, blowup, degree).unwrap();
                let after =
                  FftCost::new(after_s2, after_q, blowup, degree).unwrap();
                if after.no_worse_than(before) {
                  for h in [1, 2, 3, 7, 16, 255, 1_024, 65_536, 1 << 30] {
                    assert!(
                      cost_at(after_s2, after_q, blowup, h, degree)
                        <= cost_at(before_s2, before_q, blowup, h, degree)
                    );
                  }
                }
              }
            }
          }
        }
      }
    }
  }

  #[test]
  fn fft_cost_rejects_invalid_dimensions_and_overflow() {
    assert!(FftCost::new(1, 0, 4, 3).is_none());
    assert!(FftCost::new(1, 3, 4, 3).is_none());
    assert!(FftCost::new(1, 2, 3, 3).is_none());
    assert!(
      FftCost::new(
        usize::MAX,
        1 << (usize::BITS - 1),
        1 << (usize::BITS - 1),
        usize::MAX
      )
      .is_none()
    );
  }

  #[test]
  fn retune_allows_quotient_four_and_balances_mixed_degree_lookups() {
    let config = GoldilocksBlake3V6Config::new(
      CommitmentParameters { log_blowup: 2, cap_height: 0 },
      FriParameters {
        log_final_poly_len: 0,
        max_log_arity: 1,
        num_queries: 2,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: 0,
      },
    );
    let lin = |i: u32| Lookup::push(Expr::main(0), vec![Expr::main(i)]);
    let quad =
      |i: u32| Lookup::push(Expr::main(0), vec![Expr::main(i) * Expr::main(i)]);
    // Circuit 0: 14 quadratic-payload lookups => upgrades to group=2, q=4, s2: 42 -> 21 (D=3).
    // Circuit 1: [lin, quad, lin] => balanced packing puts quad in remainder chunk,
    // upgrading to group=2, s2: 9 -> 6 while keeping q=2.
    let (mut system, _) = System::new(
      config,
      [
        CircuitInputs {
          main_width: 4,
          lookups: (0..14).map(|i| quad(1 + (i % 3))).collect(),
          ..Default::default()
        },
        CircuitInputs {
          main_width: 4,
          lookups: vec![lin(1), quad(2), lin(3)],
          ..Default::default()
        },
      ],
    );
    assert_eq!(system.circuits[0].lookup_group_size, 1);
    assert_eq!(system.circuits[0].quotient_degree(), 2);
    assert_eq!(system.circuits[1].lookup_group_size, 1);
    assert_eq!(system.circuits[1].quotient_degree(), 2);

    for circuit in &mut system.circuits {
      retune(circuit, 4, 3);
    }
    assert_eq!(system.circuits[0].lookup_group_size, 2);
    assert_eq!(system.circuits[0].quotient_degree(), 4);
    assert_eq!(system.circuits[0].stage_2_width, 21);

    assert_eq!(system.circuits[1].lookup_group_size, 2);
    assert_eq!(system.circuits[1].quotient_degree(), 2);
    assert_eq!(system.circuits[1].stage_2_width, 6);

    // End-to-end STARK prove + verifying-key codec round-trip + verify with
    // both `q = 4` lookup grouping and balanced reordered `graph.lookups`.
    use multi_stark::{
      batch::ShardInput, p3_field::PrimeCharacteristicRing,
      p3_matrix::dense::RowMajorMatrix, system::SystemWitness,
    };
    let (mut system, key) = System::new(
      GoldilocksBlake3V6Config::new(
        CommitmentParameters { log_blowup: 2, cap_height: 0 },
        FriParameters {
          log_final_poly_len: 0,
          max_log_arity: 1,
          num_queries: 2,
          commit_proof_of_work_bits: 0,
          query_proof_of_work_bits: 0,
        },
      )
      .with_stage_1_pinning(true),
      [
        // Circuit 0 pushes 14 quadratic lookups (retuned to group=2, q=4)
        // plus pulls 1 linear lookup.
        CircuitInputs {
          main_width: 4,
          lookups: (0..14)
            .map(|_| {
              Lookup::push(Expr::main(0), vec![Expr::main(1) * Expr::main(2)])
            })
            .collect(),
          ..Default::default()
        },
        // Circuit 1 pulls the 14 messages in mixed [lin, quad, lin] groups so
        // balanced packing reorders its lookups too.
        CircuitInputs {
          main_width: 4,
          lookups: vec![
            Lookup::pull(Expr::main(0), vec![Expr::main(1)]),
            Lookup::pull(Expr::main(0), vec![Expr::main(2) * Expr::main(3)]),
            Lookup::pull(Expr::main(0), vec![Expr::main(1)]),
          ],
          ..Default::default()
        },
      ],
    );
    for circuit in &mut system.circuits {
      retune(circuit, 4, 3);
    }
    system.vk_digest = compute_vk_digest::<Val, ExtVal3>(&system.circuits);
    assert_eq!(system.circuits[0].quotient_degree(), 4);
    assert_eq!(system.circuits[0].lookup_group_size, 2);
    assert_eq!(system.circuits[1].quotient_degree(), 2);
    assert_eq!(system.circuits[1].lookup_group_size, 2);

    // Circuit 0 pushes 14 * 3 = 42 copies of `6` on row 0; Circuit 1 pulls
    // 3 * 14 = 42 copies of `6` across its mixed-degree lookups.
    let t0 = RowMajorMatrix::new(
      vec![
        Val::from_u64(3),
        Val::from_u64(2),
        Val::from_u64(3),
        Val::ZERO,
        Val::ZERO,
        Val::ZERO,
        Val::ZERO,
        Val::ZERO,
      ],
      4,
    );
    let t1 = RowMajorMatrix::new(
      vec![
        Val::from_u64(14),
        Val::from_u64(6),
        Val::from_u64(2),
        Val::from_u64(3),
        Val::ZERO,
        Val::ZERO,
        Val::ZERO,
        Val::ZERO,
      ],
      4,
    );
    let witness = SystemWitness::from_stage_1(vec![t0, t1], &system);
    let proof = system.prove_batch(
      &key,
      vec![ShardInput { claims: vec![], witness }],
      vec![],
    );
    let cp = CommitmentParameters { log_blowup: 2, cap_height: 0 };
    let fp = FriParameters {
      log_final_poly_len: 0,
      max_log_arity: 1,
      num_queries: 2,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
    };
    let vk_bytes = stark_key::to_bytes(&system, cp, fp);
    let vk =
      crate::trace::stark::VerifyingKey::from_bytes_below_floor(&vk_bytes)
        .unwrap();
    vk.verify(&[], &proof).unwrap();
  }

  #[test]
  fn retune_never_regresses_against_quotient_preserving_group() {
    let config = GoldilocksBlake3V6Config::new(
      CommitmentParameters { log_blowup: 2, cap_height: 0 },
      FriParameters {
        log_final_poly_len: 0,
        max_log_arity: 1,
        num_queries: 2,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: 0,
      },
    );
    let linear_lookups = |count| {
      (0..count)
        .map(|_| Lookup::push(Expr::main(0), vec![Expr::main(1)]))
        .collect()
    };
    let (mut system, _) = System::new(
      config,
      vec![
        // 11 linear lookups: g=2 keeps q=2 (s2=18), while g=4 raises q=4
        // (s2=9) and regresses small heights relative to (g=2, q=2).
        CircuitInputs {
          main_width: 2,
          lookups: linear_lookups(11),
          ..Default::default()
        },
        // 28 linear lookups: g=4 (q=4, s2=21) dominates g=2 (q=2, s2=42)
        // at every integer height h >= 1.
        CircuitInputs {
          main_width: 2,
          lookups: linear_lookups(28),
          ..Default::default()
        },
      ],
    );
    for circuit in &mut system.circuits {
      retune(circuit, 4, 3);
    }
    assert_eq!(system.circuits[0].quotient_degree(), 2);
    assert_eq!(system.circuits[0].lookup_group_size, 2);
    assert_eq!(system.circuits[1].quotient_degree(), 4);
    assert_eq!(system.circuits[1].lookup_group_size, 4);
  }

  fn exact_total_at_pow2(cost: FftCost, log_h: u32, fri_weight: u128) -> u128 {
    let leaf = if log_h == 0 {
      cost.one
    } else {
      (1u128 << log_h) * (cost.slope * u128::from(log_h) + cost.intercept)
    };
    leaf + cost.fri_bytes * fri_weight
  }

  #[test]
  fn fri_opening_bytes_matches_protocol_v6_constants() {
    // At Protocol v6 defaults (128 queries, ExtVal3 D = 3):
    // Stage 2: 8 * (128 + 2 * 3) = 1,072 B/col.
    // Quotient: 8 * (128 + 3) = 1,048 B/col.
    assert_eq!(fri_opening_bytes(1, 0, 3, false, 128), Some(1_072));
    assert_eq!(fri_opening_bytes(0, 1, 3, false, 128), Some(3 * 1_048));
    assert_eq!(fri_opening_bytes(0, 1, 3, true, 128), Some(6 * 1_048));
    assert_eq!(
      LookupGroupPolicy::parse("fft"),
      Ok(LookupGroupPolicy::FftDominance)
    );
    assert_eq!(
      LookupGroupPolicy::parse("fri"),
      Ok(LookupGroupPolicy::FriAware)
    );
    assert!(LookupGroupPolicy::parse("bogus").is_err());
  }

  #[test]
  fn fri_dominance_preserves_total_cost_at_all_power_of_two_heights() {
    for degree in [2usize, 3] {
      for blowup in [2usize, 4, 8] {
        for before_q in [1usize, 2, 4, 8] {
          for after_q in [1usize, 2, 4, 8] {
            for before_s2 in [3usize, 6, 9, 12, 18, 21, 24, 39, 48] {
              for after_s2 in [3usize, 6, 9, 12, 18, 21, 24, 39, 48] {
                let before = FftCost::new_with_fri(
                  before_s2, before_q, blowup, degree, false, 128,
                )
                .unwrap();
                let after = FftCost::new_with_fri(
                  after_s2, after_q, blowup, degree, false, 128,
                )
                .unwrap();
                for weight in [0u128, 1, 100, DEFAULT_FRI_OP_WEIGHT] {
                  if after.no_worse_than_with_fri(before, weight) {
                    for log_h in [0u32, 1, 2, 3, 4, 5, 6, 10, 16, 30] {
                      assert!(
                        exact_total_at_pow2(after, log_h, weight)
                          <= exact_total_at_pow2(before, log_h, weight),
                        "regression at degree={degree}, blowup={blowup}, \
                         before=({before_s2},{before_q}), after=({after_s2},{after_q}), \
                         weight={weight}, log_h={log_h}"
                      );
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  }

  #[test]
  fn fri_aware_retune_packs_mid_lookup_circuits_without_regressing_ties_and_verifies_end_to_end()
   {
    let make_config = || {
      GoldilocksBlake3V6Config::new(
        CommitmentParameters { log_blowup: 2, cap_height: 0 },
        FriParameters {
          log_final_poly_len: 0,
          max_log_arity: 1,
          num_queries: 2,
          commit_proof_of_work_bits: 0,
          query_proof_of_work_bits: 0,
        },
      )
      .with_stage_1_pinning(true)
    };
    let linear_lookups = |count| {
      (0..count)
        .map(|_| Lookup::push(Expr::main(0), vec![Expr::main(1)]))
        .collect()
    };
    let quad_lookups = |count| {
      (0..count)
        .map(|_| {
          Lookup::push(Expr::main(0), vec![Expr::main(1) * Expr::main(2)])
        })
        .collect()
    };
    let inputs = || {
      vec![
        // 0: 10 linear lookups => tie in opened cols (15+6 = 21 vs 9+12 = 21).
        // Must stay at (g=2, q=2) under both policies.
        CircuitInputs {
          main_width: 2,
          lookups: linear_lookups(10),
          ..Default::default()
        },
        // 1: 11 linear lookups => FriAware upgrades (g=2,q=2,s2=18) -> (g=4,q=4,s2=9),
        // saving 3 opened cols (3,360 B/shard at 128 queries).
        CircuitInputs {
          main_width: 2,
          lookups: linear_lookups(11),
          ..Default::default()
        },
        // 2: 20 linear lookups => FriAware upgrades (g=2,q=2,s2=30) -> (g=4,q=4,s2=15),
        // saving 9 opened cols (9,792 B/shard at 128 queries).
        CircuitInputs {
          main_width: 2,
          lookups: linear_lookups(20),
          ..Default::default()
        },
        // 3: 6 quadratic lookups => FriAware upgrades (g=1,q=2,s2=18) -> (g=2,q=4,s2=9),
        // saving 3 opened cols (3,360 B/shard at 128 queries).
        CircuitInputs {
          main_width: 3,
          lookups: quad_lookups(6),
          ..Default::default()
        },
      ]
    };

    let (mut fft_sys, _) = System::new(make_config(), inputs());
    for c in &mut fft_sys.circuits {
      retune_with_policy(c, 4, 3, false, 128, LookupGroupPolicy::FftDominance);
    }
    assert_eq!(
      fft_sys
        .circuits
        .iter()
        .map(|c| (c.lookup_group_size, c.quotient_degree(), c.stage_2_width))
        .collect::<Vec<_>>(),
      vec![(2, 2, 15), (2, 2, 18), (2, 2, 30), (1, 2, 18)]
    );

    let (mut fri_sys, _) = System::new(make_config(), inputs());
    for c in &mut fri_sys.circuits {
      retune_with_policy(c, 4, 3, false, 128, LookupGroupPolicy::FriAware);
    }
    assert_eq!(
      fri_sys
        .circuits
        .iter()
        .map(|c| (c.lookup_group_size, c.quotient_degree(), c.stage_2_width))
        .collect::<Vec<_>>(),
      vec![(2, 2, 15), (4, 4, 9), (4, 4, 15), (2, 4, 9)]
    );

    // Confirm byte savings at 128 queries match exact formula.
    let fri_delta_11 = fri_opening_bytes(18, 2, 3, false, 128).unwrap()
      - fri_opening_bytes(9, 4, 3, false, 128).unwrap();
    assert_eq!(fri_delta_11, 3_360);
    let fri_delta_20 = fri_opening_bytes(30, 2, 3, false, 128).unwrap()
      - fri_opening_bytes(15, 4, 3, false, 128).unwrap();
    assert_eq!(fri_delta_20, 9_792);

    // End-to-end STARK prove + VK wire codec + verify on a FriAware-retuned
    // 11-lookup circuit (g=4, q=4) paired with a receiver circuit.
    use multi_stark::{
      batch::ShardInput, p3_field::PrimeCharacteristicRing,
      p3_matrix::dense::RowMajorMatrix, system::SystemWitness,
    };
    let (mut system, key) = System::new(
      make_config(),
      [
        CircuitInputs {
          main_width: 2,
          lookups: linear_lookups(11),
          ..Default::default()
        },
        CircuitInputs {
          main_width: 2,
          lookups: vec![Lookup::pull(Expr::main(0), vec![Expr::main(1)])],
          ..Default::default()
        },
      ],
    );
    for c in &mut system.circuits {
      retune_with_policy(c, 4, 3, false, 128, LookupGroupPolicy::FriAware);
    }
    system.vk_digest = compute_vk_digest::<Val, ExtVal3>(&system.circuits);
    assert_eq!(system.circuits[0].lookup_group_size, 4);
    assert_eq!(system.circuits[0].quotient_degree(), 4);
    assert_eq!(system.circuits[0].stage_2_width, 9);

    let t0 = RowMajorMatrix::new(
      vec![Val::from_u64(1), Val::from_u64(42), Val::ZERO, Val::ZERO],
      2,
    );
    let t1 = RowMajorMatrix::new(
      vec![Val::from_u64(11), Val::from_u64(42), Val::ZERO, Val::ZERO],
      2,
    );
    let witness = SystemWitness::from_stage_1(vec![t0, t1], &system);
    let proof = system.prove_batch(
      &key,
      vec![ShardInput { claims: vec![], witness }],
      vec![],
    );
    let cp = CommitmentParameters { log_blowup: 2, cap_height: 0 };
    let fp = FriParameters {
      log_final_poly_len: 0,
      max_log_arity: 1,
      num_queries: 2,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
    };
    let vk_bytes = stark_key::to_bytes(&system, cp, fp);
    let vk =
      crate::trace::stark::VerifyingKey::from_bytes_below_floor(&vk_bytes)
        .unwrap();
    vk.verify(&[], &proof).unwrap();
  }
}

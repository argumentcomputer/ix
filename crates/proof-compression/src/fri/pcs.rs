use std::collections::{BTreeMap, BTreeSet};

use p3_field::{Field, PrimeCharacteristicRing, TwoAdicField};
use p3_util::reverse_bits_len;

#[cfg(test)]
#[path = "pcs_tests.rs"]
mod tests;

use super::AlgebraicInputs;
use super::Blake3Challenger;
use super::Blake3Domain;
use super::ByteGadgets;
use super::ByteValue;
use super::CubicValue as E;
use super::TranscriptCommitments;
use super::algebra::EXTENSION_DEGREE;
use super::blake3_domain;
use super::constrain_algebraic_checks;
use super::transcript::DEFAULT_FIELD_RETRIES;
use super::transcript::constrain_active_transcript;
use multi_stark::config::StarkGenericConfig;
use multi_stark::p3_adapter::fri_batching::{
  FriBatching, tensor_num_challenges,
};
use multi_stark::plonkish::Bool;
use multi_stark::plonkish::Circuit;
use multi_stark::plonkish::CircuitBuilder;
use multi_stark::plonkish::Value;
use multi_stark::system::{System, compute_vk_digest};
use multi_stark::types::{ExtVal3, GoldilocksBlake3V6Config, Val};

pub(super) type Digest = [ByteValue; 32];

/// Fixed active bitmap and heterogeneous trace heights. Preprocessed tables
/// must be active. Requires Protocol v6 (`F_p^3`, `FriBatching::Tensor`),
/// some preprocessing, cap zero, multi-arity FRI (`max_log_arity` in `1..=3`),
/// and arbitrary final polynomial degree (`log_final_poly_len >= 0`).
/// Both grinding phases are supported.
#[derive(Clone, Debug)]
pub struct FixedPcsShape {
  pub log_trace: u8,
  pub log_lde: usize,
  pub log_blowup: usize,
  pub log_final_poly_len: usize,
  pub max_log_arity: usize,
  /// Deterministic per-round FRI folding log-arities (`1..=max_log_arity`),
  /// matching `p3_fri::compute_log_arity_for_round` for this profile's heights.
  pub fri_log_arities: Vec<usize>,
  pub queries: usize,
  pub active: Vec<bool>,
  pub log_degrees: Vec<u8>,
  /// Maximum rejected candidates per field sample; exhaustion is rejected.
  pub max_field_retries: usize,
  /// Active opening index for each preprocessed matrix.
  pub preprocessed: Vec<usize>,
  /// LDE log heights, in each commitment's original matrix order.
  pub heights: [Vec<usize>; 4],
  /// Canonical batches: main, stage 2, quotient, preprocessing.
  pub widths: [Vec<usize>; 4],
  /// Whether stage-1 pinning (`z₀` + 3-point openings on main & preprocessed) is enabled.
  pub stage_1_pinning: bool,
}

/// Deterministic multi-arity FRI round schedule matching
/// `p3_fri::compute_log_arity_for_round` for strictly descending input LDE log
/// heights.
fn compute_fri_log_arities(
  unique_heights_desc: &[usize],
  log_final_height: usize,
  max_log_arity: usize,
) -> Vec<usize> {
  assert!(!unique_heights_desc.is_empty());
  assert!(max_log_arity > 0);
  let mut iter = unique_heights_desc.iter().copied().peekable();
  let mut cur_log_height = iter.next().unwrap();
  let mut log_arities = Vec::new();
  while cur_log_height > log_final_height {
    let next_input_log_height = iter.peek().copied();
    let max_fold_to_target = cur_log_height - log_final_height;
    let max_fold = next_input_log_height.map_or(max_fold_to_target, |next_h| {
      debug_assert!(cur_log_height > next_h);
      (cur_log_height - next_h).min(max_fold_to_target)
    });
    let log_arity = max_fold.min(max_log_arity);
    log_arities.push(log_arity);
    cur_log_height -= log_arity;
    if iter.peek() == Some(&cur_log_height) {
      iter.next();
    }
  }
  assert!(
    iter.peek().is_none(),
    "unconsumed input height below final FRI height"
  );
  log_arities
}

impl FixedPcsShape {
  pub fn new(system: &System<GoldilocksBlake3V6Config>, log_trace: u8) -> Self {
    Self::from_profile(
      system,
      &vec![true; system.circuits.len()],
      &vec![log_trace; system.circuits.len()],
    )
  }

  /// Heights are supplied in active-circuit order, not canonical order.
  pub fn from_profile(
    system: &System<GoldilocksBlake3V6Config>,
    active: &[bool],
    logs: &[u8],
  ) -> Self {
    let fri = system.config.fri_parameters();
    assert_eq!(system.config.cap_height(), 0);
    assert_eq!(
      system.config.fri_batching(),
      FriBatching::Tensor,
      "Protocol v6 requires FriBatching::Tensor"
    );
    assert_eq!(
      system.vk_digest,
      compute_vk_digest::<Val, ExtVal3>(&system.circuits),
      "system vk_digest does not match its circuits"
    );
    assert!(
      (1..=3).contains(&fri.max_log_arity),
      "supported max_log_arity is 1..=3"
    );
    assert!(
      fri.commit_proof_of_work_bits < 64 && fri.query_proof_of_work_bits < 64
    );
    assert!(fri.num_queries > 0);
    assert_eq!(active.len(), system.circuits.len());
    let circuits: Vec<_> = system
      .circuits
      .iter()
      .zip(active)
      .filter_map(|(c, &a)| a.then_some(c))
      .collect();
    assert_eq!(circuits.len(), logs.len());
    let log_blowup = system.config.log_blowup();
    let log_trace = *logs.iter().max().expect("at least one active circuit");
    let log_lde = usize::from(log_trace) + log_blowup;
    assert!(log_lde <= Val::TWO_ADICITY && log_lde < usize::BITS as usize);
    let log_final_height = log_blowup
      .checked_add(fri.log_final_poly_len)
      .expect("final FRI height overflow");
    assert!(
      log_final_height <= log_lde,
      "log_blowup + log_final_poly_len ({log_final_height}) exceeds max LDE log height ({log_lde})"
    );
    for (c, &enabled) in system.circuits.iter().zip(active) {
      assert!(
        c.preprocessed_width == 0 || enabled,
        "preprocessed tables must be active"
      );
    }
    let mut preprocessed = vec![];
    for (i, (c, &log)) in circuits.iter().zip(logs).enumerate() {
      assert!(
        c.quotient_degree() <= system.config.max_quotient_degree()
          && usize::from(log) <= system.config.max_log_degree()
          && usize::from(log) + c.quotient_degree().ilog2() as usize
            <= system.config.max_log_quotient_domain(),
        "trace/quotient domain exceeds PCS limits"
      );
      if c.preprocessed_width != 0 {
        assert_eq!(c.preprocessed_height, 1usize << log);
        preprocessed.push(i);
      }
    }
    assert!(!preprocessed.is_empty(), "this profile requires preprocessing");
    let heights: Vec<_> =
      logs.iter().map(|&h| usize::from(h) + log_blowup).collect();
    let unique_heights_desc: Vec<usize> = heights
      .iter()
      .copied()
      .collect::<BTreeSet<_>>()
      .into_iter()
      .rev()
      .collect();
    let log_min_height = *unique_heights_desc.last().unwrap();
    if fri.log_final_poly_len > 0 {
      assert!(
        log_min_height > log_final_height,
        "minimum LDE log height ({log_min_height}) must exceed log_blowup + log_final_poly_len ({log_final_height})"
      );
    }
    let fri_log_arities = compute_fri_log_arities(
      &unique_heights_desc,
      log_final_height,
      fri.max_log_arity,
    );
    let prep_heights = preprocessed.iter().map(|&i| heights[i]).collect();
    let prep_widths =
      preprocessed.iter().map(|&i| circuits[i].preprocessed_width).collect();
    Self {
      log_trace,
      log_lde,
      log_blowup,
      log_final_poly_len: fri.log_final_poly_len,
      max_log_arity: fri.max_log_arity,
      fri_log_arities,
      queries: fri.num_queries,
      active: active.to_vec(),
      log_degrees: logs.to_vec(),
      max_field_retries: DEFAULT_FIELD_RETRIES,
      preprocessed,
      heights: [heights.clone(), heights.clone(), heights, prep_heights],
      widths: [
        circuits.iter().map(|c| c.main_width).collect(),
        circuits.iter().map(|c| c.stage_2_width).collect(),
        circuits
          .iter()
          .map(|c| EXTENSION_DEGREE * c.quotient_degree())
          .collect(),
        prep_widths,
      ],
      stage_1_pinning: system.config.stage_1_pinning(),
    }
  }

  /// Number of FRI commit-phase folding rounds.
  pub fn fri_rounds(&self) -> usize {
    self.fri_log_arities.len()
  }

  /// Number of extension-field coefficients in the final FRI polynomial.
  pub fn final_poly_len(&self) -> usize {
    1usize << self.log_final_poly_len
  }

  /// Log height of the final FRI evaluation domain (`log_blowup + log_final_poly_len`).
  pub fn log_final_height(&self) -> usize {
    self.log_blowup + self.log_final_poly_len
  }

  /// Post-fold LDE log height (and Merkle path depth) for each FRI commit round.
  pub fn fri_folded_log_heights(&self) -> Vec<usize> {
    let mut cur = self.log_lde;
    self
      .fri_log_arities
      .iter()
      .map(|&log_arity| {
        cur -= log_arity;
        cur
      })
      .collect()
  }

  /// `(max_width, max_openings_per_height)` across all opened matrices, used
  /// by Protocol v6 `FriBatching::Tensor`.
  pub(super) fn tensor_dimensions(&self) -> (usize, usize) {
    let mut max_width = 0usize;
    let mut openings_per_height: BTreeMap<usize, usize> = BTreeMap::new();
    for batch in 0..4 {
      let points = if batch == 2 {
        1
      } else if self.stage_1_pinning && (batch == 0 || batch == 3) {
        3
      } else {
        2
      };
      for (&width, &height) in
        self.widths[batch].iter().zip(&self.heights[batch])
      {
        max_width = max_width.max(width);
        *openings_per_height.entry(height).or_insert(0) += points;
      }
    }
    let max_openings_per_height =
      openings_per_height.values().copied().max().unwrap_or(0);
    (max_width, max_openings_per_height)
  }
}

pub struct PcsQuery {
  pub input_rows: [Vec<Vec<Value>>; 4],
  pub input_paths: [Vec<Digest>; 4],
  /// Per-round FRI sibling evaluations (`(1 << log_arity) - 1` entries per round).
  pub fri_siblings: Vec<Vec<E>>,
  pub fri_paths: Vec<Vec<Digest>>,
}

pub struct PcsInputs {
  pub roots: Vec<Digest>,
  pub commit_pow: Vec<Value>,
  pub query_pow: Value,
  /// Coefficients of the final FRI polynomial (`1 << log_final_poly_len` entries).
  pub final_poly: Vec<E>,
  pub queries: Vec<PcsQuery>,
  pub(super) query_start: usize,
}

impl PcsInputs {
  pub(super) fn allocate_queries(
    b: &mut CircuitBuilder<Val>,
    bytes: &ByteGadgets,
    shape: &FixedPcsShape,
    queries: std::ops::Range<usize>,
  ) -> Self {
    assert!(queries.start <= queries.end && queries.end <= shape.queries);
    fn digest(b: &mut CircuitBuilder<Val>, bytes: &ByteGadgets) -> Digest {
      std::array::from_fn(|_| bytes.input(b, "Merkle digest byte"))
    }
    let rounds = shape.fri_rounds();
    let round_folded_heights = shape.fri_folded_log_heights();
    Self {
      roots: (0..rounds).map(|_| digest(b, bytes)).collect(),
      commit_pow: (0..rounds)
        .map(|_| b.input("commit grinding witness"))
        .collect(),
      query_pow: b.input("query grinding witness"),
      final_poly: (0..shape.final_poly_len())
        .map(|_| E::input(b, "FRI final poly coeff"))
        .collect(),
      query_start: queries.start,
      queries: queries
        .map(|_| PcsQuery {
          input_rows: std::array::from_fn(|batch| {
            shape.widths[batch]
              .iter()
              .map(|&width| {
                (0..width).map(|_| b.input("queried column")).collect()
              })
              .collect()
          }),
          input_paths: std::array::from_fn(|batch| {
            (0..*shape.heights[batch].iter().max().unwrap())
              .map(|_| digest(b, bytes))
              .collect()
          }),
          fri_siblings: shape
            .fri_log_arities
            .iter()
            .map(|&log_arity| {
              let num_siblings = (1usize << log_arity) - 1;
              (0..num_siblings).map(|_| E::input(b, "FRI sibling")).collect()
            })
            .collect(),
          fri_paths: round_folded_heights
            .iter()
            .map(|&log_folded_height| {
              (0..log_folded_height).map(|_| digest(b, bytes)).collect()
            })
            .collect(),
        })
        .collect(),
    }
  }
}

/// Private proof wires and the caller's claim interface. Shape and verifying
/// key are circuit constants; the enclosing builder controls public exposure.
pub struct FixedVerifierInputs {
  pub shape: FixedPcsShape,
  pub algebra: AlgebraicInputs,
  pub commitments: TranscriptCommitments,
  pub pcs: PcsInputs,
  /// Under stage-1 pinning, the claimed values at `z₀` (one row per active
  /// circuit, fixed columns followed by main columns). Empty without pinning.
  pub pinned: Vec<Vec<E>>,
  /// Derived query bits, useful for differential diagnostics, not inputs.
  pub query_bits: Vec<Vec<Bool>>,
}

/// Complete fixed-profile verifier, including Fiat-Shamir, algebra, Merkle
/// authentication, multilinear tensor opening reduction, every multi-arity FRI
/// fold, and final polynomial evaluation. The transcript rejects exhaustion of
/// its fixed field-sampling retry budget.
pub fn build_fixed_verifier(
  system: &System<GoldilocksBlake3V6Config>,
  log_trace: u8,
  claim_lengths: &[usize],
) -> (Circuit<Val>, FixedVerifierInputs) {
  let shape = FixedPcsShape::new(system, log_trace);
  build_profile_verifier(system, &shape, claim_lengths)
}

pub fn build_profile_verifier(
  system: &System<GoldilocksBlake3V6Config>,
  shape: &FixedPcsShape,
  claim_lengths: &[usize],
) -> (Circuit<Val>, FixedVerifierInputs) {
  let mut b = CircuitBuilder::new();
  let claims = claim_lengths
    .iter()
    .enumerate()
    .map(|(i, &len)| {
      (0..len).map(|j| b.public_input(format!("claim[{i}][{j}]"))).collect()
    })
    .collect();
  let bytes = ByteGadgets::new(&mut b);
  let inputs = constrain_fixed_verifier(&mut b, &bytes, system, shape, claims);
  (b.finish(), inputs)
}

/// Append verification using caller-owned claim wires and reusable byte tables.
pub fn constrain_fixed_verifier(
  b: &mut CircuitBuilder<Val>,
  bytes: &ByteGadgets,
  system: &System<GoldilocksBlake3V6Config>,
  shape: &FixedPcsShape,
  claims: Vec<Vec<Value>>,
) -> FixedVerifierInputs {
  // The caller's redundant shape fields must never reduce authentication.
  let queries = system.config.fri_parameters().num_queries;
  constrain_fixed_queries(b, bytes, system, shape, claims, 0..queries, true)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn constrain_fixed_queries(
  b: &mut CircuitBuilder<Val>,
  bytes: &ByteGadgets,
  system: &System<GoldilocksBlake3V6Config>,
  shape: &FixedPcsShape,
  claims: Vec<Vec<Value>>,
  queries: std::ops::Range<usize>,
  check_algebra: bool,
) -> FixedVerifierInputs {
  // Re-derive dimensions: callers cannot smuggle inconsistent public fields.
  let mut checked_shape =
    FixedPcsShape::from_profile(system, &shape.active, &shape.log_degrees);
  checked_shape.max_field_retries = shape.max_field_retries;
  let shape = checked_shape;
  let circuits: Vec<_> = system
    .circuits
    .iter()
    .zip(&shape.active)
    .filter_map(|(c, &a)| a.then_some(c))
    .collect();
  let algebra = AlgebraicInputs::with_claims(b, &circuits, claims);
  let commitments = TranscriptCommitments::allocate(b, bytes);
  let challenger = constrain_active_transcript(
    b,
    bytes,
    system,
    &shape.active,
    &shape.log_degrees,
    &algebra,
    &commitments,
    shape.max_field_retries,
  );
  if check_algebra {
    constrain_algebraic_checks(b, &circuits, &shape.log_degrees, &algebra);
  }
  assert!(
    !system.config.stage_1_pinning(),
    "ordinary verifier does not support stage-1 pinning; use batch verifier"
  );
  let pcs = PcsInputs::allocate_queries(b, bytes, &shape, queries);
  let query_bits = constrain_pcs(
    b,
    bytes,
    system,
    &shape,
    &algebra,
    &commitments,
    &pcs,
    None,
    challenger,
  );
  FixedVerifierInputs {
    shape,
    algebra,
    commitments,
    pcs,
    pinned: Vec::new(),
    query_bits,
  }
}

/// Constrain `pinning_point_ok(z0, log_degrees, log_blowup)`: `z0 != 0`, and
/// for every active circuit log degree `k`, `z0^(2^k) != 1` and
/// `(z0 * coset_shift^-1)^(2^(k + log_blowup)) != 1`.
pub(super) fn constrain_pinning_point_ok(
  b: &mut CircuitBuilder<Val>,
  z0: E,
  log_degrees: &[u8],
  log_blowup: usize,
) {
  let _ = z0.inverse(b);
  let one = E::constant(b, [Val::ONE, Val::ZERO, Val::ZERO]);
  let unshifted = z0.scale(b, Val::GENERATOR.inverse());
  let distinct: BTreeSet<usize> =
    log_degrees.iter().copied().map(usize::from).collect();
  for k in distinct {
    let mut p = z0;
    for _ in 0..k {
      p = p.mul(b, p);
    }
    let _ = p.sub(b, one).inverse(b);

    let mut u = unshifted;
    for _ in 0..(k + log_blowup) {
      u = u.mul(b, u);
    }
    let _ = u.sub(b, one).inverse(b);
  }
}

fn opening_rows<'a>(
  algebra: &'a AlgebraicInputs,
  shape: &FixedPcsShape,
  pinned: Option<&'a [Vec<E>]>,
  batch: usize,
  matrix: usize,
) -> Vec<&'a [E]> {
  let active_pos = if batch == 3 { shape.preprocessed[matrix] } else { matrix };
  let o = &algebra.openings[active_pos];
  match batch {
    0 => {
      let mut rows: Vec<&'a [E]> = o.main.iter().map(Vec::as_slice).collect();
      if let Some(pins) = pinned {
        let pin_row = &pins[active_pos];
        let fixed_w = pin_row.len() - shape.widths[0][active_pos];
        rows.push(&pin_row[fixed_w..]);
      }
      rows
    },
    1 => o.stage2.iter().map(Vec::as_slice).collect(),
    2 => vec![&o.quotient],
    3 => {
      let mut rows: Vec<&'a [E]> =
        o.preprocessed.iter().map(Vec::as_slice).collect();
      if let Some(pins) = pinned {
        let fixed_w = shape.widths[3][matrix];
        rows.push(&pins[active_pos][..fixed_w]);
      }
      rows
    },
    _ => unreachable!(),
  }
}

fn hash_fields(
  b: &mut CircuitBuilder<Val>,
  bytes: &ByteGadgets,
  values: impl IntoIterator<Item = Value>,
) -> Digest {
  let encoded: Vec<_> =
    values.into_iter().flat_map(|v| bytes.encode_field64(b, v)).collect();
  blake3_domain(b, bytes, Blake3Domain::MerkleLeaf, &encoded)
}

#[allow(clippy::too_many_arguments)]
fn authenticate(
  b: &mut CircuitBuilder<Val>,
  bytes: &ByteGadgets,
  root: &Digest,
  mut digest: Digest,
  bits: &[Bool],
  path: &[Digest],
  injections: &BTreeMap<usize, Digest>,
) {
  assert_eq!(bits.len(), path.len());
  for (level, (&bit, sibling)) in bits.iter().zip(path).enumerate() {
    let block: [_; 64] = std::array::from_fn(|i| {
      let (left, right) = if i < 32 {
        (sibling[i], digest[i])
      } else {
        (digest[i - 32], sibling[i - 32])
      };
      bytes.select(b, bit, left, right)
    });
    digest = blake3_domain(b, bytes, Blake3Domain::MerkleCompress, &block);
    if let Some(row_hash) = injections.get(&(bits.len() - level - 1)) {
      let block: Vec<_> = digest.into_iter().chain(*row_hash).collect();
      digest = blake3_domain(b, bytes, Blake3Domain::MerkleCompress, &block);
    }
  }
  for (actual, expected) in digest.into_iter().zip(root) {
    b.assert_equal(actual.value(), expected.value());
  }
}

/// g raised to the bit-reversal of a little-endian bit vector.
fn reversed_power(b: &mut CircuitBuilder<Val>, g: Val, bits: &[Bool]) -> Value {
  let one = b.constant(Val::ONE);
  let mut power = one;
  for (i, &bit) in bits.iter().enumerate() {
    let factor = b.constant(g.exp_power_of_2(bits.len() - 1 - i));
    let selected = b.select(bit, factor, one);
    power = b.mul(power, selected);
  }
  power
}

/// Expand multilinear tensor challenges into `len` weights matching
/// `multi_stark::p3_adapter::fri_batching::tensor_weights`.
fn expand_tensor_weights(
  b: &mut CircuitBuilder<Val>,
  challenges: &[E],
  len: usize,
) -> Vec<E> {
  if len == 0 {
    return Vec::new();
  }
  let one = E::constant(b, [Val::ONE, Val::ZERO, Val::ZERO]);
  let mut weights = Vec::with_capacity(len);
  weights.push(one);
  for &r in challenges {
    let prev_len = weights.len();
    for i in 0..prev_len {
      if weights.len() == len {
        break;
      }
      let w = weights[i].mul(b, r);
      weights.push(w);
    }
  }
  assert_eq!(weights.len(), len);
  weights
}

/// Reconstruct a `2^log_arity`-element FRI evaluation group in bit-reversed
/// leaf order by placing `folded` at the position encoded by little-endian
/// `pos_bits` and filling the remaining `2^log_arity - 1` slots with `siblings`
/// in ascending order.
fn assemble_fri_group(
  b: &mut CircuitBuilder<Val>,
  folded: E,
  siblings: &[E],
  pos_bits: &[Bool],
) -> Vec<E> {
  let log_arity = pos_bits.len();
  let arity = 1usize << log_arity;
  assert_eq!(siblings.len(), arity - 1);
  if log_arity == 1 {
    let lo = E::select(b, pos_bits[0], siblings[0], folded);
    let hi = E::select(b, pos_bits[0], folded, siblings[0]);
    return vec![lo, hi];
  }
  // One-hot indicators `eq[k] = [pos == k]` for `k in 0..arity` (`arity - 2`
  // base multiplications total).
  let one = b.constant(Val::ONE);
  let mut eq = vec![b.sub(one, pos_bits[0].value()), pos_bits[0].value()];
  for &bit in &pos_bits[1..] {
    let prev_len = eq.len();
    let mut next = vec![one; prev_len * 2];
    for (k, &eq_k) in eq.iter().enumerate() {
      let hi = b.mul(eq_k, bit.value());
      let lo = b.sub(eq_k, hi);
      next[k] = lo;
      next[k + prev_len] = hi;
    }
    eq = next;
  }
  // Suffix sums `gt[j] = [pos > j] = sum_{k > j} eq[k]` for `j in 1..arity - 1`.
  let mut gt = vec![one; arity];
  gt[arity - 2] = eq[arity - 1];
  for j in (1..arity - 2).rev() {
    gt[j] = b.add(gt[j + 1], eq[j + 1]);
  }
  let mut evals = Vec::with_capacity(arity);
  // Slot 0: `siblings[0] + eq[0] * (folded - siblings[0])`.
  let d0 = folded.sub(b, siblings[0]).mul_base(b, eq[0]);
  evals.push(siblings[0].add(b, d0));
  // Middle slots `1..arity - 1`:
  // `siblings[j - 1] + gt[j] * (siblings[j] - siblings[j - 1]) + eq[j] * (folded - siblings[j - 1])`.
  for j in 1..arity - 1 {
    let base = siblings[j - 1];
    let gt_term = siblings[j].sub(b, base).mul_base(b, gt[j]);
    let eq_term = folded.sub(b, base).mul_base(b, eq[j]);
    evals.push(base.add(b, gt_term).add(b, eq_term));
  }
  // Slot `arity - 1`: `siblings[arity - 2] + eq[arity - 1] * (folded - siblings[arity - 2])`.
  let last_sib = siblings[arity - 2];
  let d_last = folded.sub(b, last_sib).mul_base(b, eq[arity - 1]);
  evals.push(last_sib.add(b, d_last));
  evals
}

/// Fold a `2^log_arity`-element FRI evaluation group in bit-reversed order via
/// `log_arity` sequential radix-2 stages with challenges
/// `beta, beta^2, ..., beta^{2^{log_arity - 1}}`, matching
/// `p3_fri::TwoAdicFriFolding::fold_row`.
fn fold_fri_group(
  b: &mut CircuitBuilder<Val>,
  mut cur: Vec<E>,
  cur_log_height: usize,
  parent_bits: &[Bool],
  beta_steps: &[E],
) -> E {
  let log_arity = beta_steps.len();
  assert_eq!(cur.len(), 1usize << log_arity);
  assert_eq!(parent_bits.len(), cur_log_height - log_arity);
  let half_val = Val::ONE.halve();
  let mut inv_s_pow = reversed_power(
    b,
    Val::two_adic_generator(cur_log_height).inverse(),
    parent_bits,
  );
  for (step, &beta_step) in beta_steps.iter().enumerate() {
    let rem = log_arity - step;
    let half = 1usize << (rem - 1);
    let omega_inv = Val::two_adic_generator(rem).inverse();
    let beta_scaled = beta_step.mul_base(b, inv_s_pow);
    let mut next = Vec::with_capacity(half);
    for j in 0..half {
      let lo = cur[2 * j];
      let hi = cur[2 * j + 1];
      let twiddle = if rem == 1 {
        half_val
      } else {
        omega_inv.exp_u64(u64::try_from(reverse_bits_len(j, rem - 1)).unwrap())
          * half_val
      };
      let neg_twiddle = -twiddle;
      let sum = E(std::array::from_fn(|c| {
        b.linear_combination(
          &[(half_val, lo.0[c]), (half_val, hi.0[c])],
          Val::ZERO,
        )
      }));
      let diff_scaled = E(std::array::from_fn(|c| {
        b.linear_combination(
          &[(twiddle, lo.0[c]), (neg_twiddle, hi.0[c])],
          Val::ZERO,
        )
      }));
      let odd = diff_scaled.mul(b, beta_scaled);
      next.push(sum.add(b, odd));
    }
    cur = next;
    if step + 1 < log_arity {
      inv_s_pow = b.mul(inv_s_pow, inv_s_pow);
    }
  }
  assert_eq!(cur.len(), 1);
  cur[0]
}

#[allow(clippy::too_many_arguments)]
pub(super) fn constrain_pcs(
  b: &mut CircuitBuilder<Val>,
  bytes: &ByteGadgets,
  system: &System<GoldilocksBlake3V6Config>,
  shape: &FixedPcsShape,
  algebra: &AlgebraicInputs,
  commitments: &TranscriptCommitments,
  pcs: &PcsInputs,
  pin: Option<(E, &[Vec<E>])>,
  mut challenger: Blake3Challenger,
) -> Vec<Vec<Bool>> {
  assert_eq!(
    system.config.fri_batching(),
    FriBatching::Tensor,
    "Protocol v6 verifier requires FriBatching::Tensor"
  );
  assert_eq!(
    pin.is_some(),
    shape.stage_1_pinning,
    "pin presence must match shape.stage_1_pinning"
  );
  assert_eq!(pcs.roots.len(), shape.fri_rounds());
  assert_eq!(pcs.commit_pow.len(), shape.fri_rounds());
  assert_eq!(pcs.final_poly.len(), shape.final_poly_len());
  let pinned_rows = pin.map(|(_, rows)| rows);
  // PCS observes OOD evaluations in batch, matrix, point, column order.
  for batch in 0..4 {
    for matrix in 0..shape.widths[batch].len() {
      for row in opening_rows(algebra, shape, pinned_rows, batch, matrix) {
        for &value in row {
          challenger.observe_extension(b, bytes, value);
        }
      }
    }
  }
  // Sample Protocol v6 multilinear tensor batching challenges in canonical order:
  // k_col column challenges, then k_open opening-pair challenges.
  let (max_width, max_openings_per_height) = shape.tensor_dimensions();
  let k_col = tensor_num_challenges(max_width);
  let col_challenges: Vec<_> =
    (0..k_col).map(|_| challenger.sample_extension(b, bytes)).collect();
  let k_open = tensor_num_challenges(max_openings_per_height);
  let open_challenges: Vec<_> =
    (0..k_open).map(|_| challenger.sample_extension(b, bytes)).collect();
  let col_weights = expand_tensor_weights(b, &col_challenges, max_width);
  let open_weights =
    expand_tensor_weights(b, &open_challenges, max_openings_per_height);

  let betas: Vec<_> = pcs
    .roots
    .iter()
    .zip(&pcs.commit_pow)
    .map(|(root, &pow)| {
      challenger.observe_bytes(root);
      challenger.check_witness(
        b,
        bytes,
        system.config.fri_parameters().commit_proof_of_work_bits,
        pow,
      );
      challenger.sample_extension(b, bytes)
    })
    .collect();
  for &coeff in &pcs.final_poly {
    challenger.observe_extension(b, bytes, coeff);
  }
  for &log_arity in &shape.fri_log_arities {
    challenger.observe_constant(b, bytes, log_arity);
  }
  challenger.check_witness(
    b,
    bytes,
    system.config.fri_parameters().query_proof_of_work_bits,
    pcs.query_pow,
  );
  let queries: Vec<_> = (0..shape.queries)
    .map(|_| challenger.sample_bits(b, bytes, shape.log_lde))
    .collect();
  let preprocessed = system.preprocessed_commit.as_ref().unwrap().roots()[0]
    .map(|x| bytes.constant(b, x));
  let roots = [
    commitments.stage1,
    commitments.stage2,
    commitments.quotient,
    preprocessed,
  ];
  let zeta = algebra.challenges.zeta;
  let zero = E::constant(b, [Val::ZERO; EXTENSION_DEGREE]);

  // Precompute per-round folding challenge ladders (`beta, beta^2, ...`) and
  // reduced-opening injection powers (`beta^{2^log_arity}`) once outside the
  // query loop.
  let injection_heights: BTreeSet<usize> =
    shape.heights.iter().flatten().copied().collect();
  let mut round_beta_steps = Vec::with_capacity(betas.len());
  let mut round_beta_inject = Vec::with_capacity(betas.len());
  let mut precomp_log_height = shape.log_lde;
  for (&beta, &log_arity) in betas.iter().zip(&shape.fri_log_arities) {
    let mut steps = Vec::with_capacity(log_arity);
    let mut step_beta = beta;
    for step in 0..log_arity {
      steps.push(step_beta);
      if step + 1 < log_arity {
        step_beta = step_beta.mul(b, step_beta);
      }
    }
    precomp_log_height -= log_arity;
    let inject = injection_heights
      .contains(&precomp_log_height)
      .then(|| step_beta.mul(b, step_beta));
    round_beta_steps.push(steps);
    round_beta_inject.push(inject);
  }

  // Hoist per-(batch, matrix, point) tensor-weighted OOD dot products and
  // per-height opening indices once outside the query loop. Because
  // `col_weights` is shared across both opening points of a matrix, each query
  // also computes `sum_j col_weights[j] * opened[j]` only once per matrix.
  let mut opening_cursors: BTreeMap<usize, usize> = BTreeMap::new();
  let mut ood_terms: Vec<Vec<Vec<(usize, E)>>> = Vec::new();
  for batch in 0..4 {
    let mut per_matrix = Vec::new();
    for matrix in 0..shape.widths[batch].len() {
      let height = shape.heights[batch][matrix];
      let mut per_point = Vec::new();
      for row in opening_rows(algebra, shape, pinned_rows, batch, matrix) {
        let opening_idx = opening_cursors.entry(height).or_insert(0);
        let idx = *opening_idx;
        *opening_idx += 1;
        let mut weighted = zero;
        for (j, &at_z) in row.iter().enumerate() {
          let term = col_weights[j].mul(b, at_z);
          weighted = weighted.add(b, term);
        }
        per_point.push((idx, weighted));
      }
      per_matrix.push(per_point);
    }
    ood_terms.push(per_matrix);
  }
  let log_final_height = shape.log_final_height();
  for (offset, query) in pcs.queries.iter().enumerate() {
    assert_eq!(query.fri_siblings.len(), shape.fri_rounds());
    assert_eq!(query.fri_paths.len(), shape.fri_rounds());
    let query_index = pcs.query_start + offset;
    let bits = &queries[query_index];
    let mut reductions = BTreeMap::new();
    let mut denominators = BTreeMap::new();
    for &height in &shape.heights[0] {
      denominators.entry(height).or_insert_with(|| {
        let point = reversed_power(
          b,
          Val::two_adic_generator(height),
          &bits[shape.log_lde - height..],
        );
        let point = b.scale(point, Val::GENERATOR);
        let x = E::from_base(b, point);
        let next =
          zeta.scale(b, Val::two_adic_generator(height - shape.log_blowup));
        let mut denoms =
          vec![zeta.sub(b, x).inverse(b), next.sub(b, x).inverse(b)];
        if let Some((z0, _)) = pin {
          denoms.push(z0.sub(b, x).inverse(b));
        }
        denoms
      });
    }
    for (batch, root) in roots.iter().enumerate() {
      let mut rows: BTreeMap<usize, Vec<Value>> = BTreeMap::new();
      for (&height, row) in
        shape.heights[batch].iter().zip(&query.input_rows[batch])
      {
        rows.entry(height).or_default().extend(row);
      }
      let mut hashes: BTreeMap<_, _> = rows
        .into_iter()
        .map(|(h, row)| (h, hash_fields(b, bytes, row)))
        .collect();
      let (height, leaf) = hashes.pop_last().unwrap();
      authenticate(
        b,
        bytes,
        root,
        leaf,
        &bits[shape.log_lde - height..],
        &query.input_paths[batch],
        &hashes,
      );
      for (matrix, opened) in query.input_rows[batch].iter().enumerate() {
        let height = shape.heights[batch][matrix];
        let reduced = reductions.entry(height).or_insert(zero);
        let mut at_x = zero;
        for (j, &x) in opened.iter().enumerate() {
          let term = col_weights[j].mul_base(b, x);
          at_x = at_x.add(b, term);
        }
        for (point, &(opening_idx, ood_weighted)) in
          ood_terms[batch][matrix].iter().enumerate()
        {
          let difference = ood_weighted.sub(b, at_x);
          let scaled = open_weights[opening_idx].mul(b, difference);
          let term = scaled.mul(b, denominators[&height][point]);
          *reduced = reduced.add(b, term);
        }
      }
    }
    if let Some(constant) = reductions.get(&shape.log_blowup) {
      constant.assert_equal(b, zero);
    }
    let mut consumed_heights = BTreeSet::new();
    let mut folded = reductions[&shape.log_lde];
    consumed_heights.insert(shape.log_lde);
    let mut bit_offset = 0usize;
    let mut cur_log_height = shape.log_lde;
    for (round, (&log_arity, beta_steps)) in
      shape.fri_log_arities.iter().zip(&round_beta_steps).enumerate()
    {
      let pos_bits = &bits[bit_offset..bit_offset + log_arity];
      let parent_bits = &bits[bit_offset + log_arity..];
      let evals =
        assemble_fri_group(b, folded, &query.fri_siblings[round], pos_bits);
      let leaf = hash_fields(b, bytes, evals.iter().flat_map(|e| e.0));
      authenticate(
        b,
        bytes,
        &pcs.roots[round],
        leaf,
        parent_bits,
        &query.fri_paths[round],
        &BTreeMap::new(),
      );
      folded =
        fold_fri_group(b, evals, cur_log_height, parent_bits, beta_steps);
      cur_log_height -= log_arity;
      bit_offset += log_arity;
      if let Some(reduced) = reductions.get(&cur_log_height) {
        let beta_pow = round_beta_inject[round]
          .expect("injection challenge precomputed for height");
        let injected = beta_pow.mul(b, *reduced);
        folded = folded.add(b, injected);
        consumed_heights.insert(cur_log_height);
      }
    }
    assert_eq!(cur_log_height, log_final_height);
    assert_eq!(bit_offset, shape.log_lde - log_final_height);
    assert_eq!(
      consumed_heights.len(),
      reductions.len(),
      "every reduced opening height must be consumed during FRI"
    );
    let expected_final = if pcs.final_poly.len() == 1 {
      pcs.final_poly[0]
    } else {
      let x = reversed_power(
        b,
        Val::two_adic_generator(log_final_height),
        &bits[bit_offset..],
      );
      let mut coeffs = pcs.final_poly.iter().rev().copied();
      let mut eval = coeffs.next().expect("nonempty final polynomial");
      for coeff in coeffs {
        eval = eval.mul_base(b, x).add(b, coeff);
      }
      eval
    };
    folded.assert_equal(b, expected_final);
    tracing::info!(query = query_index + 1, total = shape.queries, stats = ?b.stats(), "Plonkish PCS query built");
  }
  queries
}

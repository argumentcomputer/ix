//! Key acceptance and the row budgets of a key: the checks the soundness
//! theorems take as hypotheses on a verifying key and on the size bounds of a
//! batch, and the largest row budgets at which they hold.
//!
//! It runs CertiFRI's `CertiFri/Stark/Admissible.lean` checks
//! (`System.admissible`, `Admissible.pinningOk`, `Admissible.mainWidthOk`,
//! and `Admissible.numericOk` for a key without pinning) at the bounds of an
//! Aiur batch, as the Lean wrapper of the verifier does:
//!
//! * at most `MAX_BATCH_SHARDS = 2^16` shards, one claim per shard,
//!   `2 · MAX_CLOSURE_PAIRS = 2^17` messages, and messages no longer than
//!   `max(3, longest lookup message)`;
//! * the largest log trace height `maxLogDegree = 32 − log_blowup` (the
//!   system CertiFRI builds from a key);
//! * Johnson list size `L` matching CertiFRI's `CertiFri.Stark.Preset.listBound`:
//!   `L = 5` (`C(5,2) = 10`) for binary (`log_blowup = 2`) keys, `L = 8`
//!   (`C(8,2) = 28`) for Endpoint 1 `balanced` (`4, 8, 3, 58, 0, 28`), `L = 10`
//!   (`C(10,2) = 45`) for Endpoint 1 `ultraZk` (`4, 8, 3, 55, 0, 30`), and
//!   `L = 8` for terminal unpinned Endpoint 1 `fast` (`4, 8, 3, 62, 0, 24`,
//!   which is rejected under `stage_1_pinning = true` because CertiFRI sets
//!   `Preset.pinned .fast = false`).
//!
//! A key without pinning is verified without row budgets, on batches of one
//! shard ([`crate::security::check_unpinned_batch`]): its numeric check is
//! `numericOk` at the preset's `L` and the bounds of one shard without messages
//! (CertiFRI `Profile.oneShard`, the hypotheses of
//! `soundness_verifyBatchTensorPrunedSpongeJ1_v6_569`), or, when its
//! parameters reach 128 unique-decoding query bits and admit batches of any
//! number of shards, `numericOk` at `L = 1` and the full bounds. A batch of
//! several shards under such a key also needs the two lookup rounds of that
//! check ([`unpinned_lookup_rounds_ok`]), whether or not the key is accepted.
//!
//! A round of `x` points out of `p³` is within the per-query budget
//! `(3/4) / 2^128` exactly when `x ≤ ROUND_BUDGET = ⌊3 p³ / 2^130⌋`. Under
//! pinning the verifier bounds the rows of a batch by what its headers state
//! (`Admissible.rowBudgetOk`): over the pairs (shard, active circuit),
//! `Σ 2^log_degree ≤ rows` and `Σ 2^log_degree · lookups(circuit) ≤
//! lookup_rows`. The budgets enter three rounds of `Admissible.pinningOk`:
//! the pinning point with `C(L,2) · rows` points, and the lookup rounds with
//! `2 · items` and `2 · items · λ` points, `items = S·C + lookup_rows + M`
//! (`λ` the longest message). The largest budgets are therefore
//!
//! ```text
//! rows        = ⌊ROUND_BUDGET / C(L,2)⌋
//! lookup_rows = ⌊ROUND_BUDGET / (2 · λ)⌋ − (S·C + M)
//! ```
//!
//! A key whose fixed messages `S·C + M` exceed `⌊ROUND_BUDGET / (2 · λ)⌋` is
//! rejected (its `γ` round fails at any budget).
//!
//! Every quantity is computed in `u128` with saturating arithmetic. All
//! operations are monotone and the budget is below `2^64`, so a saturated
//! value fails exactly the checks the unbounded one fails.

use multi_stark::{
  config::{BatchRowBudget, ProofConfig},
  graph::Node,
  system::{Circuit, System},
  types::{CommitmentParameters, FriParameters, GoldilocksBlake3V6Config},
};

/// `⌊3 p³ / 2^130⌋` for the Goldilocks prime `p`: a round of `x` points out of
/// `p³` is within `(3/4) / 2^128` exactly when `x ≤ ROUND_BUDGET`.
pub const ROUND_BUDGET: u128 = 13_835_058_045_618_487_300;

/// The Goldilocks prime.
const GOLDILOCKS_ORDER: u128 = 0xFFFF_FFFF_0000_0001;

/// The two-adicity of the Goldilocks field: traces are at most
/// `2^(32 − log_blowup)` rows.
const TWO_ADICITY: usize = 32;

/// The largest number of shards of a batch.
pub const MAX_BATCH_SHARDS: u128 = 1 << 16;

/// The public claims of one shard of an Aiur batch.
pub const SHARD_CLAIMS: u128 = 1;

/// The messages of an Aiur batch: two per `MEMSEG` closure pair.
pub const BATCH_MESSAGES: u128 = 2 * (1 << 16);

/// The lookup messages of a batch its traces do not send: the claims of
/// every shard and the batch messages, `S·C + M`.
pub const FIXED_ITEMS: u128 = MAX_BATCH_SHARDS * SHARD_CLAIMS + BATCH_MESSAGES;

/// The shortest message length the bounds allow (a closure message).
pub const MIN_MESSAGE_LEN: u128 = 3;

/// The binary (`log_blowup = 2`) Johnson list size (`CertiFri.Stark.Preset.binary.listBound`).
pub const BINARY_LIST_SIZE: u128 = 5;

/// The Endpoint 1 `balanced` (`4, 8, 3, 58, 0, 28`) Johnson list size
/// (`CertiFri.Stark.Preset.balanced.listBound`).
pub const EP1_BALANCED_LIST_SIZE: u128 = 8;

/// The Endpoint 1 `ultraZk` (`4, 8, 3, 55, 0, 30`) Johnson list size
/// (`CertiFri.Stark.Preset.ultraZk.listBound`).
pub const EP1_ULTRA_ZK_LIST_SIZE: u128 = 10;

/// The Endpoint 1 unpinned `fast` (`4, 8, 3, 62, 0, 24`) Johnson list size
/// (`CertiFri.Stark.Preset.fast.listBound`; unpinned terminal hops only).
pub const EP1_FAST_LIST_SIZE: u128 = 8;

/// The Endpoint 1 unpinned `balanced-lb5` (`5, 8, 3, 45, 0, 28`) Johnson list
/// size (`CertiFri.Stark.Preset.balancedLb5.listBound`; unpinned terminal hops only).
pub const EP1_BALANCED_LB5_LIST_SIZE: u128 = 12;

/// The Endpoint 1 unpinned `compact-lb5` (`5, 8, 3, 44, 0, 30`) Johnson list
/// size (`CertiFri.Stark.Preset.ultraZkLb5.listBound`; unpinned terminal hops only).
pub const EP1_ULTRA_ZK_LB5_LIST_SIZE: u128 = 13;

/// The Endpoint 1 unpinned `fast-lb5` (`5, 8, 3, 47, 0, 24`) Johnson list size
/// (`CertiFri.Stark.Preset.fastLb5.listBound`; unpinned terminal hops only).
pub const EP1_FAST_LB5_LIST_SIZE: u128 = 12;

/// `C(L, 2) = L · (L - 1) / 2`, the pairs of a Johnson list of size `L >= 2`.
pub const fn list_pairs(list_size: u128) -> Option<u128> {
  if list_size < 2 {
    return None;
  }
  Some(list_size * (list_size - 1) / 2)
}

/// The row budget for a pinned Johnson list size `L >= 2`: `⌊ROUND_BUDGET / C(L,2)⌋`.
pub const fn rows_budget_for_list_size(list_size: u128) -> u128 {
  match list_pairs(list_size) {
    Some(pairs) => ROUND_BUDGET / pairs,
    None => 0,
  }
}

/// `C(5, 2) = 10`, the pairs of the binary (`log_blowup = 2`) pinned Johnson list.
const PINNED_PAIRS: u128 = BINARY_LIST_SIZE * (BINARY_LIST_SIZE - 1) / 2;

/// The row budget of every binary (`log_blowup = 2`) pinned key,
/// `⌊ROUND_BUDGET / C(5,2)⌋`. For Endpoint 1 multi-arity pinned keys, use
/// [`rows_budget_for_list_size`] (`L = 8`, `C(8,2) = 28` for `balanced`;
/// `L = 10`, `C(10,2) = 45` for `ultraZk`) or [`row_budget_for_params`].
pub const ROWS_BUDGET: u128 = ROUND_BUDGET / PINNED_PAIRS;

/// Resolve the CertiFRI Johnson list size `L` (`CertiFri.Stark.Preset.listBound`)
/// for `(commitment, fri, pinned)`:
/// - `ProvedPreset::Binary` (`lb = 2`, `lfp = 0`, `mla = 1`, `q >= 128`, `qpow = 20`, `cpow <= 32`) -> `Some(5)`
/// - `ProvedPreset::Ep1Balanced` (`4, 8, 3, 58, 0, 28`) -> `Some(8)`
/// - `ProvedPreset::Ep1UltraZk` (`4, 8, 3, 55, 0, 30`) -> `Some(10)`
/// - `ProvedPreset::Ep1Fast` (`4, 8, 3, 62, 0, 24`) -> `Some(8)` when `!pinned`,
///   `None` when `pinned` (`CertiFri.Stark.Preset.pinned .fast = false`)
/// - Unrecognized `log_blowup == 4` tuples -> `None` when `pinned` (fail closed
///   on unproved pinned EP1 tuples), or conservative `Some(10)` (`EP1_ULTRA_ZK_LIST_SIZE`)
///   when `!pinned` (so below-floor dev unpinned outer tests still check `numeric_ok`
///   at the tightest EP1 bound while production decoders enforce `EP1_UNPINNED_PRESETS`)
/// - Below-floor synthetic test keys with `log_blowup != 4` -> `Some(5)`
pub const fn list_size_for_params(
  commitment: &CommitmentParameters,
  fri: &FriParameters,
  pinned: bool,
) -> Option<u128> {
  match crate::security::match_proved_preset(commitment, fri) {
    Some(preset) => {
      if pinned && !preset.supports_pinning() {
        None
      } else {
        Some(preset.list_size())
      }
    },
    None => {
      if commitment.log_blowup == 5 {
        if pinned { None } else { Some(EP1_ULTRA_ZK_LB5_LIST_SIZE) }
      } else if commitment.log_blowup == 4 {
        if pinned { None } else { Some(EP1_ULTRA_ZK_LIST_SIZE) }
      } else {
        Some(BINARY_LIST_SIZE)
      }
    },
  }
}

/// What key acceptance found for a key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Admission {
  /// The largest admissible row budgets of the key (`aiurBoundsOf`).
  pub budget: BatchRowBudget,
  /// `System.admissible`: `fixedOk`, `heightOk` and `lookupsPlainOk`.
  pub admissible: bool,
  /// `Admissible.numericOk` of a key without pinning: at `L = 1` and the
  /// full bounds when `unique_decoding_128`, otherwise at the preset's
  /// Johnson list size (`L = 5` binary, `L = 8` balanced/fast, `L = 10`
  /// ultraZk) and the bounds of one shard without messages.
  pub numeric_ok: bool,
  /// Whether the parameters reach 128 unique-decoding query bits, so that a
  /// key without pinning whose lookup rounds hold admits batches of more than
  /// one shard ([`crate::security::check_unpinned_batch`]).
  pub unique_decoding_128: bool,
  /// `Admissible.pinningOk` at the preset's Johnson list size (`L = 5` binary,
  /// `L = 8` balanced, `L = 10` ultraZk; `false` for pinned `fast` or
  /// off-preset `lb = 4`) and the budgets (pinned keys).
  pub pinning_ok: bool,
  /// `Admissible.mainWidthOk`.
  pub main_width_ok: bool,
  /// Whether the key carries the stage-1 pinning flag.
  pub pinned: bool,
}

impl Admission {
  /// Key acceptance: an admissible system and, for a pinned key, the pinning
  /// and main-width checks, for an unpinned key the numeric check.
  pub const fn accepted(&self) -> bool {
    self.admissible
      && if self.pinned {
        self.pinning_ok && self.main_width_ok
      } else {
        self.numeric_ok
      }
  }
}

/// The size bounds of an Aiur batch (`aiurSizeBounds`).
#[derive(Clone, Copy, Debug)]
struct Bounds {
  shards: u128,
  claims: u128,
  messages: u128,
  len: u128,
}

/// The largest lookup-row budget for messages of at most `len_bound`
/// elements: `⌊ROUND_BUDGET / (2 · len_bound)⌋ − FIXED_ITEMS`, `0` when the
/// fixed messages do not fit (`lookupRowsBudget`).
pub fn lookup_rows_budget(len_bound: u128) -> u128 {
  (ROUND_BUDGET / sat_mul(2, len_bound.max(1))).saturating_sub(FIXED_ITEMS)
}

fn sat_mul(a: u128, b: u128) -> u128 {
  a.saturating_mul(b)
}

fn sat_add(a: u128, b: u128) -> u128 {
  a.saturating_add(b)
}

fn pow2(k: usize) -> u128 {
  u32::try_from(k).ok().and_then(|k| 1u128.checked_shl(k)).unwrap_or(u128::MAX)
}

/// `x ≤ ROUND_BUDGET` (`Admissible.securityOk` over the cubic extension).
const fn security_ok(x: u128) -> bool {
  x <= ROUND_BUDGET
}

fn as_u128(x: usize) -> u128 {
  u128::try_from(x).unwrap_or(u128::MAX)
}

/// `Circuit.quotientDegree`: the least power of two at least
/// `max(maxConstraintDegree, 2) − 1`.
fn quotient_degree<F: multi_stark::traits::Field>(c: &Circuit<F>) -> u128 {
  as_u128((c.max_constraint_degree().max(2) - 1).next_power_of_two())
}

/// `lookupGroups`: `max(⌈lookups / max(k, 1)⌉, 1)`.
fn lookup_groups(lookups: usize, group_size: usize) -> u128 {
  let k = as_u128(group_size.max(1));
  as_u128(lookups).div_ceil(k).max(1)
}

/// `maxNodeDeg dcol dsel nodes`: the largest degree bound of a node, for
/// columns of degree `dcol` and first/last-row selectors of degree `dsel`.
fn max_node_deg<F>(dcol: u128, dsel: u128, nodes: &[Node<F>]) -> u128 {
  let mut buf: Vec<u128> = Vec::with_capacity(nodes.len());
  let at = |buf: &[u128], i: usize| buf.get(i).copied().unwrap_or(0);
  for node in nodes {
    let d = match node {
      Node::Const(_) | Node::Public(_) => 0,
      Node::Var(_) => dcol,
      Node::IsFirstRow | Node::IsLastRow => dsel,
      Node::IsTransition => 1,
      Node::Add(a, b) | Node::Sub(a, b) => {
        at(&buf, a.index()).max(at(&buf, b.index()))
      },
      Node::Mul(a, b) => sat_add(at(&buf, a.index()), at(&buf, b.index())),
      Node::Neg(a) => at(&buf, a.index()),
    };
    buf.push(d);
  }
  buf.into_iter().max().unwrap_or(0)
}

/// `zetaDegree c n dcol`.
fn zeta_degree<F: multi_stark::traits::Field>(
  c: &Circuit<F>,
  n: u128,
  dcol: u128,
) -> u128 {
  let factors = as_u128(c.lookup_group_size.max(1)) + 1;
  let node = max_node_deg(dcol, n.saturating_sub(1), &c.graph.nodes);
  let folded = sat_mul(factors, node.max(dcol.max(n.saturating_sub(1))));
  folded.max(sat_add(sat_mul(n, quotient_degree(c)), dcol))
}

/// `constraintBound sys 3`.
fn constraint_bound<F: multi_stark::traits::Field>(
  circuits: &[Circuit<F>],
) -> u128 {
  circuits
    .iter()
    .map(|c| {
      sat_add(
        as_u128(c.graph.zeros.len()),
        sat_mul(lookup_groups(c.graph.lookups.len(), c.lookup_group_size), 3),
      )
    })
    .max()
    .unwrap_or(0)
}

/// `zetaBound sys`.
fn zeta_bound<F: multi_stark::traits::Field>(
  circuits: &[Circuit<F>],
  max_log_degree: usize,
) -> u128 {
  circuits
    .iter()
    .map(|c| {
      (0..=max_log_degree)
        .map(|k| zeta_degree(c, pow2(k), pow2(k)))
        .max()
        .unwrap_or(0)
    })
    .max()
    .unwrap_or(0)
}

/// `cosetBound sys`.
fn coset_bound(
  circuits: usize,
  max_log_degree: usize,
  log_blowup: usize,
) -> u128 {
  sat_mul(sat_mul(8, as_u128(circuits)), pow2(max_log_degree + log_blowup))
}

/// `shardItems`: the claims of a shard and one message per row and lookup of
/// every circuit.
fn shard_items<F: multi_stark::traits::Field>(
  circuits: &[Circuit<F>],
  max_log_degree: usize,
  claims: u128,
) -> u128 {
  circuits.iter().fold(claims, |acc, c| {
    sat_add(acc, sat_mul(pow2(max_log_degree), as_u128(c.graph.lookups.len())))
  })
}

/// The longest lookup message of the circuits (`maxLookupLen`).
fn max_lookup_len<F: multi_stark::traits::Field>(
  circuits: &[Circuit<F>],
) -> u128 {
  circuits
    .iter()
    .flat_map(|c| c.graph.lookups.iter().map(|l| as_u128(l.args.len())))
    .max()
    .unwrap_or(0)
}

/// The `β`, `γ` lookup rounds of a key without pinning that admits batches of
/// several shards: `Admissible.numericOk` at list size `1` and the full Aiur
/// bounds, `2 · items ≤ ROUND_BUDGET` and `2 · items · len ≤ ROUND_BUDGET`,
/// with `items = MAX_BATCH_SHARDS · (1 + 2^(32 − log_blowup) · lookups) +
/// BATCH_MESSAGES`, `lookups` the lookups of all circuits and `len = max(3,
/// longest lookup message)` (`StarkVerifier::assert_unpinned_shards`,
/// `Ix.Cert.MultiStark.unpinnedRoundsOk`).
pub fn unpinned_lookup_rounds_ok<F: multi_stark::traits::Field>(
  circuits: &[Circuit<F>],
  log_blowup: usize,
) -> bool {
  let max_log_degree = TWO_ADICITY.saturating_sub(log_blowup);
  let items = sat_add(
    sat_mul(
      MAX_BATCH_SHARDS,
      shard_items(circuits, max_log_degree, SHARD_CLAIMS),
    ),
    BATCH_MESSAGES,
  );
  let len = MIN_MESSAGE_LEN.max(max_lookup_len(circuits));
  security_ok(sat_mul(2, items)) && security_ok(sat_mul(sat_mul(2, items), len))
}

/// `Admissible.numericOk p 3 L B sys`.
fn numeric_ok<F: multi_stark::traits::Field>(
  circuits: &[Circuit<F>],
  max_log_degree: usize,
  log_blowup: usize,
  list_size: u128,
  b: Bounds,
) -> bool {
  let items = sat_add(
    sat_mul(b.shards, shard_items(circuits, max_log_degree, b.claims)),
    b.messages,
  );
  let len = b.len.max(max_lookup_len(circuits));
  security_ok(sat_mul(list_size, constraint_bound(circuits).saturating_sub(1)))
    && security_ok(sat_add(
      sat_mul(list_size, zeta_bound(circuits, max_log_degree)),
      coset_bound(circuits.len(), max_log_degree, log_blowup),
    ))
    && security_ok(sat_mul(list_size, sat_mul(2, items)))
    && security_ok(sat_mul(list_size, sat_mul(sat_mul(2, items), len)))
    && bounds_max(circuits.len(), max_log_degree, b) < GOLDILOCKS_ORDER
}

/// `Admissible.boundsMax sys B`.
fn bounds_max(circuits: usize, max_log_degree: usize, b: Bounds) -> u128 {
  as_u128(circuits)
    .max(as_u128(max_log_degree))
    .max(b.shards)
    .max(b.claims)
    .max(b.messages)
    .max(b.len)
}

/// `Admissible.pinningOk p 3 L B sys` at the preset list size `list_size` and
/// row budgets `budget`.
fn pinning_ok<F: multi_stark::traits::Field>(
  circuits: &[Circuit<F>],
  max_log_degree: usize,
  log_blowup: usize,
  list_size: u128,
  b: Bounds,
  budget: BatchRowBudget,
) -> bool {
  let Some(pairs) = list_pairs(list_size) else {
    return false;
  };
  let row_items = sat_add(
    sat_add(sat_mul(b.shards, b.claims), budget.lookup_rows),
    b.messages,
  );
  let len = b.len.max(max_lookup_len(circuits));
  security_ok(sat_mul(list_size, constraint_bound(circuits).saturating_sub(1)))
    && security_ok(sat_add(
      sat_mul(list_size, zeta_bound(circuits, max_log_degree)),
      coset_bound(circuits.len(), max_log_degree, log_blowup),
    ))
    && security_ok(sat_mul(pairs, budget.rows))
    && security_ok(sat_mul(2, row_items))
    && security_ok(sat_mul(sat_mul(2, row_items), len))
    && bounds_max(circuits.len(), max_log_degree, b) < GOLDILOCKS_ORDER
}

/// `plainPrefixLen`: the longest prefix of nodes reading neither a stage-2
/// column nor a public value.
pub(crate) fn plain_prefix_len<F>(nodes: &[Node<F>]) -> usize {
  nodes
    .iter()
    .position(|n| match n {
      Node::Var(col) => col.source == multi_stark::expr::Source::Stage2,
      Node::Public(_) => true,
      _ => false,
    })
    .unwrap_or(nodes.len())
}

/// `System.admissible`: `fixedOk`, `heightOk`, `lookupsPlainOk`, and
/// `constraintsPlainOk` (`CertiFri.Stark.Admissible.constraintsPlainOk`).
fn admissible<SC: ProofConfig>(
  sys: &System<SC>,
  max_log_degree: usize,
) -> bool {
  let fixed_ok = sys.circuits.iter().enumerate().all(|(ci, c)| {
    sys.preprocessed_indices.get(ci).copied().flatten().is_some()
      || c.preprocessed_width == 0
  });
  let height_ok = sys.circuits.iter().all(|c| {
    let log = c.preprocessed_height.checked_ilog2().unwrap_or(0);
    usize::try_from(log).is_ok_and(|log| log <= max_log_degree)
  });
  let lookups_plain_ok = sys.circuits.iter().all(|c| {
    let k = plain_prefix_len(&c.graph.nodes);
    c.graph.lookups.iter().all(|l| {
      l.multiplicity.index() < k && l.args.iter().all(|a| a.index() < k)
    })
  });
  let constraints_plain_ok = sys.circuits.iter().all(|c| {
    let k = plain_prefix_len(&c.graph.nodes);
    c.graph.zeros.iter().all(|z| z.index() < k)
  });
  fixed_ok && height_ok && lookups_plain_ok && constraints_plain_ok
}

/// The largest admissible row budgets of a binary (`L = 5`) key with these
/// circuits (`aiurBoundsOf`): `ROWS_BUDGET`, and `lookup_rows_budget` at the
/// longest message `max(3, longest lookup message)`. For preset-aware budgets
/// (`L = 5` binary, `L = 8` balanced, `L = 10` ultraZk), use
/// [`row_budget_for_params`].
pub fn row_budget<F: multi_stark::traits::Field>(
  circuits: &[Circuit<F>],
) -> BatchRowBudget {
  row_budget_for_list_size(circuits, BINARY_LIST_SIZE)
}

/// The largest admissible row budgets of a pinned key at Johnson list size
/// `list_size` (`⌊ROUND_BUDGET / C(list_size, 2)⌋` rows, and
/// `lookup_rows_budget` at the longest message).
pub fn row_budget_for_list_size<F: multi_stark::traits::Field>(
  circuits: &[Circuit<F>],
  list_size: u128,
) -> BatchRowBudget {
  BatchRowBudget {
    rows: rows_budget_for_list_size(list_size),
    lookup_rows: lookup_rows_budget(
      MIN_MESSAGE_LEN.max(max_lookup_len(circuits)),
    ),
  }
}

/// The largest admissible row budgets of a pinned key at `(commitment, fri)`:
/// uses the exact CertiFRI preset Johnson list size (`L = 5` binary, `L = 8`
/// `balanced`, `L = 10` `ultraZk`), and fails closed (`rows = 0, lookup_rows = 0`)
/// for unproved pinned parameter sets such as `compact400KBFast`.
pub fn row_budget_for_params<F: multi_stark::traits::Field>(
  circuits: &[Circuit<F>],
  commitment: CommitmentParameters,
  fri: FriParameters,
) -> BatchRowBudget {
  match list_size_for_params(&commitment, &fri, true) {
    Some(l) => row_budget_for_list_size(circuits, l),
    None => BatchRowBudget { rows: 0, lookup_rows: 0 },
  }
}

/// **Key acceptance** of `sys`: the row budgets and the result of every check
/// at them.
pub fn admission(sys: &System<GoldilocksBlake3V6Config>) -> Admission {
  let log_blowup = sys.config.log_blowup();
  let commitment =
    CommitmentParameters { log_blowup, cap_height: sys.config.cap_height() };
  let fri = sys.config.fri_parameters();
  let unique_decoding_128 =
    crate::security::provable_ud_millibits(&commitment, &fri).is_some_and(
      |mb| mb >= crate::security::MIN_PROVABLE_SECURITY_BITS_128 * 1000,
    );
  let max_log_degree = TWO_ADICITY.saturating_sub(log_blowup);
  let pinned = sys.config.stage_1_pinning();
  let circuits = &sys.circuits;
  let bounds = Bounds {
    shards: MAX_BATCH_SHARDS,
    claims: SHARD_CLAIMS,
    messages: BATCH_MESSAGES,
    len: MIN_MESSAGE_LEN.max(max_lookup_len(circuits)),
  };
  let pinned_list_size = list_size_for_params(&commitment, &fri, true);
  let unpinned_list_size = list_size_for_params(&commitment, &fri, false);
  let budget = match pinned_list_size {
    Some(l) => row_budget_for_list_size(circuits, l),
    None => BatchRowBudget { rows: 0, lookup_rows: 0 },
  };
  let numeric_ok = if unique_decoding_128 {
    numeric_ok(circuits, max_log_degree, log_blowup, 1, bounds)
  } else {
    let one_shard = Bounds { shards: 1, messages: 0, ..bounds };
    unpinned_list_size.is_some_and(|l| {
      numeric_ok(circuits, max_log_degree, log_blowup, l, one_shard)
    })
  };
  let pinning_ok = pinned_list_size.is_some_and(|l| {
    pinning_ok(circuits, max_log_degree, log_blowup, l, bounds, budget)
  });
  Admission {
    budget,
    admissible: admissible(sys, max_log_degree),
    numeric_ok,
    unique_decoding_128,
    pinning_ok,
    main_width_ok: circuits.iter().all(|c| c.main_width > 0),
    pinned,
  }
}

/// The row budgets of an accepted key, or why the key is not accepted.
pub fn admitted_budget(
  sys: &System<GoldilocksBlake3V6Config>,
) -> Result<BatchRowBudget, String> {
  let a = admission(sys);
  if !a.accepted() {
    return Err(format!(
      "verifying key not accepted: admissible {}, numeric {}, pinning {}, \
       main width {}",
      a.admissible, a.numeric_ok, a.pinning_ok, a.main_width_ok
    ));
  }
  Ok(a.budget)
}

/// The row sums of a batch over its headers, each an activation bitmap and
/// the log trace heights of the active circuits (`Admissible.preambleRows`
/// with weights `1` and the lookups of the circuit): `(Σ 2^k, Σ 2^k ·
/// lookups)` over the pairs (shard, active circuit). A missing log height
/// reads `0` and a missing circuit has no lookups, as in Lean. Saturating.
pub fn row_sums<'h, F: multi_stark::traits::Field>(
  circuits: &[Circuit<F>],
  headers: impl IntoIterator<Item = (&'h [bool], &'h [u8])>,
) -> (u128, u128) {
  let mut rows = 0u128;
  let mut lookup_rows = 0u128;
  for (active, log_degrees) in headers {
    let pairs =
      active.iter().enumerate().filter_map(|(ci, &on)| on.then_some(ci));
    for (pos, ci) in pairs.enumerate() {
      let height =
        pow2(usize::from(log_degrees.get(pos).copied().unwrap_or(0)));
      let lookups =
        circuits.get(ci).map_or(0, |c| as_u128(c.graph.lookups.len()));
      rows = sat_add(rows, height);
      lookup_rows = sat_add(lookup_rows, sat_mul(height, lookups));
    }
  }
  (rows, lookup_rows)
}

/// **The row-budget check of a batch** (`Admissible.rowBudgetOk` at the key's
/// bounds): for a pinned key, every log trace height of the headers is at
/// most `32 − log_blowup` and the row sums are within the key's budgets; fails
/// for a pinned key that is not accepted. A key without pinning has no row
/// budgets ([`check_batch`]).
pub fn check_row_budget<'h>(
  sys: &System<GoldilocksBlake3V6Config>,
  headers: impl IntoIterator<Item = (&'h [bool], &'h [u8])> + Clone,
) -> Result<(), String> {
  if !sys.config.stage_1_pinning() {
    return Ok(());
  }
  let budget = admitted_budget(sys)?;
  let max_log_degree = TWO_ADICITY.saturating_sub(sys.config.log_blowup());
  if headers
    .clone()
    .into_iter()
    .any(|(_, lds)| lds.iter().any(|&k| usize::from(k) > max_log_degree))
  {
    return Err("batch log trace height exceeds the largest supported".into());
  }
  let (rows, lookup_rows) = row_sums(&sys.circuits, headers);
  if rows > budget.rows || lookup_rows > budget.lookup_rows {
    return Err(format!(
      "batch exceeds the key's row budget: rows {rows} (budget {}), lookup \
       rows {lookup_rows} (budget {})",
      budget.rows, budget.lookup_rows
    ));
  }
  Ok(())
}

/// **The size rule of a batch of `sys`**, read off its shard headers: under a
/// pinned key the row budgets ([`check_row_budget`]), under a key without
/// pinning one shard unless the parameters reach 128 unique-decoding query
/// bits and the key's lookup rounds hold at `MAX_BATCH_SHARDS` shards
/// ([`crate::security::check_unpinned_batch`]).
pub fn check_batch<'h>(
  sys: &System<GoldilocksBlake3V6Config>,
  headers: impl IntoIterator<Item = (&'h [bool], &'h [u8])> + Clone,
) -> Result<(), String> {
  if sys.config.stage_1_pinning() {
    return check_row_budget(sys, headers);
  }
  let commitment = CommitmentParameters {
    log_blowup: sys.config.log_blowup(),
    cap_height: sys.config.cap_height(),
  };
  crate::security::check_unpinned_batch(
    &sys.circuits,
    &commitment,
    &sys.config.fri_parameters(),
    headers.into_iter().count(),
  )
}

#[cfg(test)]
mod tests {
  use super::*;

  use crate::{from_bytes, to_bytes};
  use multi_stark::{
    expr::Expr,
    lookup::Lookup,
    system::CircuitInputs,
    types::{
      CommitmentParameters, FriParameters, GoldilocksBlake3V6Config, Val,
    },
  };
  use std::path::PathBuf;

  struct VectorKey {
    bytes: Vec<u8>,
    system: System<GoldilocksBlake3V6Config>,
  }

  /// A key of `circuits` circuits with `lookups` lookups of `len` arguments
  /// each, at `(log_blowup, num_queries, query PoW)`.
  fn synthetic_key(
    circuits: usize,
    lookups: usize,
    len: usize,
    (log_blowup, num_queries, query_pow): (usize, usize, usize),
    pinned: bool,
  ) -> VectorKey {
    let cp = CommitmentParameters { log_blowup, cap_height: 0 };
    let fp = FriParameters {
      log_final_poly_len: 0,
      max_log_arity: 1,
      num_queries,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: query_pow,
    };
    let width = 4;
    let inputs: Vec<CircuitInputs<Val>> = (0..circuits)
      .map(|ci| CircuitInputs {
        main_width: width,
        constraints: vec![Expr::main(0) * Expr::main(1) - Expr::main(2)],
        lookups: (0..lookups)
          .map(|li| {
            Lookup::push(
              Expr::main(3),
              (0..len)
                .map(|ai| {
                  Expr::main(u32::try_from((ci + li + ai) % width).unwrap())
                })
                .collect(),
            )
          })
          .collect(),
        ..Default::default()
      })
      .collect();
    let system = System::new(
      GoldilocksBlake3V6Config::new(cp, fp).with_stage_1_pinning(pinned),
      inputs,
    )
    .0;
    let bytes = to_bytes(&system, cp, fp);
    let system = if pinned {
      from_bytes(&bytes).expect("decode pinned budget vector").0
    } else {
      // Keep testing the generic unpinned budget arithmetic against Lean's
      // vectors, while checking that recursive key admission rejects them.
      let error = from_bytes(&bytes).err().expect("accepted unpinned vector");
      assert!(error.contains("stage-1 pinning flag"), "{error}");
      system
    };
    VectorKey { bytes, system }
  }

  /// The vector keys; the native Lean suite checks the same keys and
  /// numbers (`Tests/Fixtures/MultiStark/admission`).
  fn vectors() -> Vec<(&'static str, VectorKey)> {
    let v6 = (2, 128, 20);
    vec![
      ("one_circuit", synthetic_key(1, 1, 3, v6, true)),
      ("four_by_256_len16", synthetic_key(4, 256, 16, v6, true)),
      ("sixteen_by_512_len32", synthetic_key(16, 512, 32, v6, true)),
      ("four_by_1024_len48", synthetic_key(4, 1024, 48, v6, true)),
      ("unpinned_ud_160", synthetic_key(4, 256, 16, (2, 160, 20), false)),
      ("unpinned_johnson", synthetic_key(4, 256, 16, v6, false)),
      ("unpinned_ud_160_wide", synthetic_key(16, 512, 32, (2, 160, 20), false)),
    ]
  }

  fn fixture_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
      .join("../../Tests/Fixtures/MultiStark/admission")
  }

  fn check_or_regen(path: &std::path::Path, bytes: &[u8], what: &str) {
    if std::env::var_os("IX_REGEN_FIXTURES").is_some() {
      std::fs::create_dir_all(path.parent().unwrap()).unwrap();
      std::fs::write(path, bytes).unwrap();
    } else {
      assert_eq!(std::fs::read(path).unwrap(), bytes, "{what}");
    }
  }

  /// The admitted row budgets of the vector keys, the same on both sides:
  /// regenerate with `IX_REGEN_FIXTURES=1`.
  #[test]
  fn cross_language_row_budgets() {
    let dir = fixture_dir();
    let mut table = String::new();
    for (name, key) in vectors() {
      check_or_regen(&dir.join(format!("{name}.bin")), &key.bytes, name);
      let a = admission(&key.system);
      table.push_str(&format!(
        "{name} {} {} {}\n",
        a.budget.rows,
        a.budget.lookup_rows,
        a.accepted()
      ));
    }
    check_or_regen(&dir.join("vectors.txt"), table.as_bytes(), "vectors.txt");
  }

  /// `(key, shards, log height)`: batches of `shards` headers, each with
  /// every circuit active at `2^log` rows. `four_by_1024_len48` at `2^30`
  /// rows admits `32767` shards (`⌊(⌊ROUND_BUDGET / 96⌋ − 196608) / 2^42⌋`),
  /// so `32768` is over its lookup-row budget.
  fn batch_vectors() -> Vec<(&'static str, usize, u8)> {
    vec![
      ("one_circuit", 65536, 30),
      ("sixteen_by_512_len32", 1024, 23),
      ("four_by_1024_len48", 32767, 30),
      ("four_by_1024_len48", 32768, 30),
      ("four_by_1024_len48", 2, 31),
      ("unpinned_ud_160", 65536, 30),
      ("unpinned_johnson", 1, 30),
      ("unpinned_johnson", 2, 20),
      ("unpinned_ud_160_wide", 1, 20),
      ("unpinned_ud_160_wide", 2, 20),
    ]
  }

  /// The row sums and the budget check of `batch_vectors`, the same on both
  /// sides, including a batch over the budget and one over the largest
  /// trace height: regenerate with `IX_REGEN_FIXTURES=1`.
  #[test]
  fn cross_language_batch_budgets() {
    let keys: std::collections::HashMap<_, _> = vectors().into_iter().collect();
    let mut table = String::new();
    for (name, shards, log) in batch_vectors() {
      let system = &keys[name].system;
      let n = system.circuits.len();
      let headers = vec![(vec![true; n], vec![log; n]); shards];
      let views = headers.iter().map(|(a, l)| (a.as_slice(), l.as_slice()));
      let (rows, lookup_rows) = row_sums(&system.circuits, views.clone());
      let within = check_batch(system, views).is_ok();
      table.push_str(&format!(
        "{name} {shards} {log} {rows} {lookup_rows} {within}\n"
      ));
    }
    assert!(table.contains(
      "four_by_1024_len48 32767 30 140733193388032 144110790029344768 true"
    ));
    assert!(table.contains(
      "four_by_1024_len48 32768 30 140737488355328 144115188075855872 false"
    ));
    assert!(
      table
        .contains("four_by_1024_len48 2 31 17179869184 17592186044416 false")
    );
    let verdict = |prefix: &str| {
      table
        .lines()
        .find(|l| l.starts_with(prefix))
        .and_then(|l| l.rsplit(' ').next())
        .map(str::to_owned)
    };
    assert_eq!(verdict("unpinned_ud_160 65536 30 ").as_deref(), Some("true"));
    assert_eq!(verdict("unpinned_johnson 1 30 ").as_deref(), Some("true"));
    assert_eq!(verdict("unpinned_johnson 2 20 ").as_deref(), Some("false"));
    assert_eq!(verdict("unpinned_ud_160_wide 1 20 ").as_deref(), Some("true"));
    assert_eq!(verdict("unpinned_ud_160_wide 2 20 ").as_deref(), Some("false"));
    check_or_regen(
      &fixture_dir().join("batches.txt"),
      table.as_bytes(),
      "batches.txt",
    );
  }

  #[test]
  fn budgets_are_the_largest_admissible() {
    assert_eq!(ROWS_BUDGET, 1_383_505_804_561_848_730);
    for len in [3u128, 16, 48, 163, 1 << 20] {
      let budget = lookup_rows_budget(len);
      let items = |lr: u128| FIXED_ITEMS + lr;
      assert!(2 * items(budget) * len <= ROUND_BUDGET, "{len}");
      assert!(2 * items(budget + 1) * len > ROUND_BUDGET, "{len}");
    }
    const {
      assert!(PINNED_PAIRS * ROWS_BUDGET <= ROUND_BUDGET);
      assert!(PINNED_PAIRS * (ROWS_BUDGET + 1) > ROUND_BUDGET);
    }
    assert_eq!(lookup_rows_budget(u128::MAX / 4), 0);
  }

  /// `"field":value` for every occurrence of `field` in a flat JSON text.
  fn json_numbers(text: &str, field: &str) -> Vec<u128> {
    let key = format!("\"{field}\":");
    text
      .match_indices(&key)
      .map(|(i, _)| {
        let rest = &text[i + key.len()..];
        let end = rest.find(|c: char| !c.is_ascii_digit()).unwrap();
        rest[..end].parse().unwrap()
      })
      .collect()
  }

  /// The IxVM key's budgets from its statistics at `2^23` rows
  /// (`Tests/Fixtures/fri-security/ixvm-2p23.json`: 247 circuits, 3840
  /// lookups, longest message 140), and how many shards of that height they
  /// admit.
  #[test]
  fn ixvm_budgets() {
    let text = std::fs::read_to_string(
      PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../Tests/Fixtures/fri-security/ixvm-2p23.json"),
    )
    .unwrap();
    let lookups = json_numbers(&text, "lookups");
    let heights = json_numbers(&text, "height");
    let widths = json_numbers(&text, "max_lookup_width");
    assert_eq!((lookups.len(), heights.len(), widths.len()), (247, 247, 247));
    assert_eq!(lookups.iter().sum::<u128>(), 3_840);
    let len = widths.iter().copied().max().unwrap().max(MIN_MESSAGE_LEN);
    assert_eq!(len, 140);
    let budget = lookup_rows_budget(len);
    assert_eq!(ROUND_BUDGET / (2 * len), 49_410_921_591_494_597);
    assert_eq!(budget, 49_410_921_591_297_989);
    // Every circuit at `2^23` rows.
    let full = 3_840u128 << 23;
    assert_eq!(budget / full, 1_533_916);
    assert_eq!(ROWS_BUDGET / (247u128 << 23), 667_719_611);
    // The fixture's heights (fixed tables at their own height).
    let shard: u128 = lookups.iter().zip(&heights).map(|(l, h)| l * h).sum();
    let rows: u128 = heights.iter().sum();
    let fit = (budget / shard).min(ROWS_BUDGET / rows);
    assert!(fit >= 1_533_916, "{fit}");
    eprintln!(
      "ixvm: lookup-row budget {budget}, per full shard {full} (fixture {shard}), \
       rows {rows}; shards: lookup {}, rows {}, fixture {fit}, MAX_BATCH_ROWS {}",
      budget / full,
      ROWS_BUDGET / (247u128 << 23),
      (1u128 << 39) / rows
    );
  }

  /// Build a minimal valid `Circuit<Val>` whose `max_node_deg(n, n - 1, nodes)`
  /// equals `degree_mult * n` via a `O(log degree_mult)` binary-addition DAG
  /// (`zeros` is empty, so `quotient_degree = 1` and `zeta_degree(c, n, n) = 2 * degree_mult * n`).
  fn circuit_with_node_degree_mult(degree_mult: u64) -> Circuit<Val> {
    use multi_stark::{
      expr::{ColRef, RowOffset, Source},
      graph::{ConstraintGraph, NodeId},
    };
    assert!(degree_mult >= 1);
    let mut nodes: Vec<Node<Val>> = Vec::new();
    let mut degrees: Vec<u32> = Vec::new();
    let x0 = NodeId(0);
    nodes.push(Node::Var(ColRef {
      source: Source::Main,
      offset: RowOffset::Current,
      index: 0,
    }));
    degrees.push(1);
    let mut pows = vec![x0];
    let bits = 64 - degree_mult.leading_zeros();
    for _ in 1..bits {
      let prev = *pows.last().unwrap();
      let id = NodeId(u32::try_from(nodes.len()).unwrap());
      nodes.push(Node::Mul(prev, prev));
      degrees.push(degrees[prev.index()].saturating_mul(2));
      pows.push(id);
    }
    let mut acc: Option<NodeId> = None;
    for (b, &pid) in pows.iter().enumerate() {
      if (degree_mult >> b) & 1 == 1 {
        acc = Some(match acc {
          None => pid,
          Some(cur) => {
            let id = NodeId(u32::try_from(nodes.len()).unwrap());
            nodes.push(Node::Mul(cur, pid));
            degrees
              .push(degrees[cur.index()].saturating_add(degrees[pid.index()]));
            id
          },
        });
      }
    }
    let _ = acc.unwrap();
    let graph = ConstraintGraph {
      nodes,
      degrees,
      zeros: vec![],
      lookups: vec![],
      lookup_prefix_len: 0,
      max_constraint_degree: 0,
    };
    Circuit {
      graph,
      main_width: 1,
      preprocessed: None,
      preprocessed_width: 0,
      preprocessed_height: 0,
      num_lookups: 0,
      stage_2_width: 3,
      num_publics: 12,
      lookup_group_size: 1,
      constraint_count: 3,
      max_constraint_degree: 1,
    }
  }

  fn ep1_system_with_circuit(
    (lb, lfp, mla, q, cpow, qpow): (usize, usize, usize, usize, usize, usize),
    pinned: bool,
    circuit: Circuit<Val>,
  ) -> System<GoldilocksBlake3V6Config> {
    let cp = CommitmentParameters { log_blowup: lb, cap_height: 0 };
    let fp = FriParameters {
      log_final_poly_len: lfp,
      max_log_arity: mla,
      num_queries: q,
      commit_proof_of_work_bits: cpow,
      query_proof_of_work_bits: qpow,
    };
    let circuits = vec![circuit];
    let vk_digest = multi_stark::system::compute_vk_digest::<
      Val,
      multi_stark::types::ExtVal3,
    >(&circuits);
    System {
      config: GoldilocksBlake3V6Config::new(cp, fp)
        .with_stage_1_pinning(pinned),
      circuits,
      preprocessed_commit: None,
      preprocessed_indices: vec![None],
      vk_digest,
      vk_digest_64: [0u8; 64],
    }
  }

  /// Finding 18A regression: enforce exact CertiFRI preset Johnson list sizes
  /// (`L = 5` binary, `L = 8` `balanced` / unpinned `fast`, `L = 10` `ultraZk`)
  /// and reject pinned `fast` (`Preset.pinned .fast = false`), plus reject keys
  /// whose `pinning_ok` only passed under hardcoded `L = 5` but fail under
  /// `L = 8` or `L = 10`.
  #[test]
  fn ep1_preset_list_sizes_and_pinning_ok_drift_regression() {
    use crate::security::{
      EP1_BALANCED_PRESET, EP1_FAST_PRESET, EP1_ULTRA_ZK_PRESET,
    };

    // Exact row budgets for L=5 (C(5,2)=10), L=8 (C(8,2)=28), L=10 (C(10,2)=45).
    assert_eq!(list_pairs(BINARY_LIST_SIZE), Some(10));
    assert_eq!(list_pairs(EP1_BALANCED_LIST_SIZE), Some(28));
    assert_eq!(list_pairs(EP1_ULTRA_ZK_LIST_SIZE), Some(45));
    assert_eq!(rows_budget_for_list_size(8), ROUND_BUDGET / 28);
    assert_eq!(rows_budget_for_list_size(10), ROUND_BUDGET / 45);
    assert!(rows_budget_for_list_size(10) < rows_budget_for_list_size(8));
    assert!(rows_budget_for_list_size(8) < ROWS_BUDGET);

    // 1. Small valid circuit: balanced (L=8) and ultraZk (L=10) pass pinned & unpinned;
    //    fast fails pinned (Preset.pinned .fast = false) and passes unpinned (L=8).
    let bal_pin = ep1_system_with_circuit(
      EP1_BALANCED_PRESET,
      true,
      circuit_with_node_degree_mult(2),
    );
    let bal_adm = admission(&bal_pin);
    assert!(bal_adm.accepted());
    assert_eq!(bal_adm.budget.rows, ROUND_BUDGET / 28);
    assert_eq!(admitted_budget(&bal_pin).unwrap().rows, ROUND_BUDGET / 28);

    let ult_pin = ep1_system_with_circuit(
      EP1_ULTRA_ZK_PRESET,
      true,
      circuit_with_node_degree_mult(2),
    );
    let ult_adm = admission(&ult_pin);
    assert!(ult_adm.accepted());
    assert_eq!(ult_adm.budget.rows, ROUND_BUDGET / 45);
    assert_eq!(admitted_budget(&ult_pin).unwrap().rows, ROUND_BUDGET / 45);

    let fast_pin = ep1_system_with_circuit(
      EP1_FAST_PRESET,
      true,
      circuit_with_node_degree_mult(2),
    );
    let fast_pin_adm = admission(&fast_pin);
    assert!(!fast_pin_adm.pinning_ok, "pinned fast must fail pinning_ok");
    assert!(!fast_pin_adm.accepted(), "pinned fast must not be accepted");
    assert!(admitted_budget(&fast_pin).is_err());

    let fast_unpin = ep1_system_with_circuit(
      EP1_FAST_PRESET,
      false,
      circuit_with_node_degree_mult(2),
    );
    let fast_unpin_adm = admission(&fast_unpin);
    assert!(
      fast_unpin_adm.numeric_ok,
      "unpinned fast must pass numeric_ok at L=8"
    );
    assert!(fast_unpin_adm.accepted(), "unpinned fast must be accepted");
    assert!(admitted_budget(&fast_unpin).is_ok());

    // 2. Drift negative control: M = 4_000_000_000 at lb = 4 (n = 2^28) has
    //    zeta_bound = 2 * 4e9 * 2^28 = 2_147_483_648_000_000_000.
    //    5 * zeta + coset <= ROUND_BUDGET (would pass hardcoded L = 5!),
    //    but 8 * zeta + coset > ROUND_BUDGET (MUST fail L = 8 and L = 10!).
    let zb_4e9 =
      zeta_bound(&[circuit_with_node_degree_mult(4_000_000_000)], 28);
    let cb = coset_bound(1, 28, 4);
    assert!(5 * zb_4e9 + cb <= ROUND_BUDGET, "must pass under L=5");
    assert!(8 * zb_4e9 + cb > ROUND_BUDGET, "must fail under L=8");

    let bal_drift = ep1_system_with_circuit(
      EP1_BALANCED_PRESET,
      true,
      circuit_with_node_degree_mult(4_000_000_000),
    );
    assert!(
      !admission(&bal_drift).pinning_ok,
      "balanced pinned must reject L=5-only key at L=8"
    );
    assert!(admitted_budget(&bal_drift).is_err());

    let ult_drift = ep1_system_with_circuit(
      EP1_ULTRA_ZK_PRESET,
      true,
      circuit_with_node_degree_mult(4_000_000_000),
    );
    assert!(
      !admission(&ult_drift).pinning_ok,
      "ultraZk pinned must reject L=5-only key at L=10"
    );
    assert!(admitted_budget(&ult_drift).is_err());

    let fast_unpin_drift = ep1_system_with_circuit(
      EP1_FAST_PRESET,
      false,
      circuit_with_node_degree_mult(4_000_000_000),
    );
    assert!(
      !admission(&fast_unpin_drift).numeric_ok,
      "unpinned fast must reject L=5-only key at L=8"
    );

    // 3. Sharp L = 8 vs L = 10 separation: M = 3_000_000_000 has
    //    8 * zeta + coset <= ROUND_BUDGET < 10 * zeta + coset.
    //    Passes balanced (L = 8) & unpinned fast (L = 8), FAILS ultraZk (L = 10)!
    let zb_3e9 =
      zeta_bound(&[circuit_with_node_degree_mult(3_000_000_000)], 28);
    assert!(8 * zb_3e9 + cb <= ROUND_BUDGET, "must pass under L=8");
    assert!(10 * zb_3e9 + cb > ROUND_BUDGET, "must fail under L=10");

    let bal_ok = ep1_system_with_circuit(
      EP1_BALANCED_PRESET,
      true,
      circuit_with_node_degree_mult(3_000_000_000),
    );
    assert!(admission(&bal_ok).accepted(), "balanced (L=8) must accept M=3e9");

    let fast_unpin_ok = ep1_system_with_circuit(
      EP1_FAST_PRESET,
      false,
      circuit_with_node_degree_mult(3_000_000_000),
    );
    assert!(
      admission(&fast_unpin_ok).accepted(),
      "unpinned fast (L=8) must accept M=3e9"
    );

    let ult_fail = ep1_system_with_circuit(
      EP1_ULTRA_ZK_PRESET,
      true,
      circuit_with_node_degree_mult(3_000_000_000),
    );
    assert!(
      !admission(&ult_fail).pinning_ok,
      "ultraZk (L=10) must reject L=8-only key"
    );
    assert!(admitted_budget(&ult_fail).is_err());
  }

  /// Finding 30 regression: `admissible` / `admitted_budget` MUST enforce exact
  /// `CertiFri.Stark.Admissible.constraintsPlainOk` (`∀ z ∈ zeros, z < plain_prefix_len`),
  /// rejecting BOTH a `Public(_)` node inside `zeros` AND an unused `Public(_)` or
  /// `Stage2` node placed before a plain `zeros` root, while still accepting a plain
  /// zero root placed strictly before any unused trailing non-plain node.
  #[test]
  fn admission_enforces_exact_constraints_plain_ok() {
    use multi_stark::{
      expr::{ColRef, RowOffset, Source},
      graph::{ConstraintGraph, NodeId},
    };
    let make_sys = |nodes: Vec<Node<Val>>,
                    degrees: Vec<u32>,
                    zeros: Vec<NodeId>|
     -> System<GoldilocksBlake3V6Config> {
      let user_max =
        zeros.iter().map(|z| degrees[z.index()]).max().unwrap_or(0);
      let circuit = Circuit {
        graph: ConstraintGraph {
          nodes,
          degrees,
          zeros: zeros.clone(),
          lookups: vec![],
          lookup_prefix_len: 0,
          max_constraint_degree: user_max,
        },
        main_width: 1,
        preprocessed: None,
        preprocessed_width: 0,
        preprocessed_height: 0,
        num_lookups: 0,
        stage_2_width: 3,
        num_publics: 12,
        lookup_group_size: 1,
        constraint_count: zeros.len() + 3,
        max_constraint_degree: usize::try_from(user_max).unwrap().max(1),
      };
      ep1_system_with_circuit((2, 0, 1, 128, 0, 20), true, circuit)
    };
    let main0 = Node::Var(ColRef {
      source: Source::Main,
      offset: RowOffset::Current,
      index: 0,
    });
    let stage2_0 = Node::Var(ColRef {
      source: Source::Stage2,
      offset: RowOffset::Current,
      index: 0,
    });

    // 1. `Public(0)` directly in `zeros`: rejected (`plain_prefix_len == 0`).
    let sys_pub_zero =
      make_sys(vec![Node::Public(0)], vec![0], vec![NodeId(0)]);
    assert!(!admission(&sys_pub_zero).admissible);
    assert!(admitted_budget(&sys_pub_zero).is_err());

    // 2. `Public(0)` reached via `Mul(Main(0), Public(0))` in `zeros`: rejected.
    let sys_pub_reach = make_sys(
      vec![main0, Node::Public(0), Node::Mul(NodeId(0), NodeId(1))],
      vec![1, 0, 1],
      vec![NodeId(2)],
    );
    assert!(!admission(&sys_pub_reach).admissible);
    assert!(admitted_budget(&sys_pub_reach).is_err());

    // 3. Unused `Public(0)` placed BEFORE a plain `zeros` root (`zeros = [1]`):
    //    `plain_prefix_len == 0 <= 1` -> MUST be rejected!
    let sys_unused_pub_before =
      make_sys(vec![Node::Public(0), main0], vec![0, 1], vec![NodeId(1)]);
    assert!(!admission(&sys_unused_pub_before).admissible);
    assert!(admitted_budget(&sys_unused_pub_before).is_err());

    // 4. Unused `Stage2(0)` placed BEFORE a plain `zeros` root (`zeros = [1]`):
    //    `plain_prefix_len == 0 <= 1` -> MUST be rejected!
    let sys_unused_s2_before =
      make_sys(vec![stage2_0, main0], vec![1, 1], vec![NodeId(1)]);
    assert!(!admission(&sys_unused_s2_before).admissible);
    assert!(admitted_budget(&sys_unused_s2_before).is_err());

    // 5. Positive control: plain `zeros = [0]` strictly before trailing `Public(0)`.
    let sys_plain_ok =
      make_sys(vec![main0, Node::Public(0)], vec![1, 0], vec![NodeId(0)]);
    assert!(admission(&sys_plain_ok).admissible);
    assert!(admitted_budget(&sys_plain_ok).is_ok());
  }
}

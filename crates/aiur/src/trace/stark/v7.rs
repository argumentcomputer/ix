//! Protocol `v7` and `v7-zk` (128-bit Post-Quantum QROM-Q1) CPU STARK backends
//! for Aiur programs.
//!
//! Shares circuit lowering, vectorized ROM, fixed-table setup, and parallel
//! witness generation with [`super::Backend`], targeting:
//! - [`GoldilocksBlake2b512V7Config`] (`Goldilocks^5 = Fp[X]/(X^5 - 3)`,
//!   RFC 7693 `BLAKE2b-512` 64-byte digests & 16-byte `personal` domains,
//!   fixed-state chained-absorb / counter-mode-squeeze Fiat-Shamir transcript,
//!   mandatory `FriBatching::Tensor`, and Stage-1 out-of-domain pinning `z_0`).
//! - [`GoldilocksBlake2b512V7ZkConfig`] (the same PQ-128 protocol plus 2x
//!   odd-coset hiding PCS, 256-bit keyed `BLAKE2b-512` leaf salting, `W_R = 8`
//!   randomizer columns, telescoping half-stride quotient blinding, and
//!   standalone non-segmented ROM).
use super::*;
use multi_stark::{
  batch::{BatchPreamble, ShardInput},
  config::ProofConfig,
  graph::Node,
  p3_adapter::domain_blake2b::Blake2bDomain,
  p3_field::TwoAdicField,
  system::{Circuit, compute_vk_digest_v7},
  traits::Pcs,
  types::{
    ExtVal5, GoldilocksBlake2b512V7Config, GoldilocksBlake2b512V7ZkConfig,
    V7_EP1_COMMIT_PARAMS, V7_EP1_FRI_PARAMS, V7_INNER_COMMIT_PARAMS,
    V7_INNER_FRI_PARAMS,
  },
};
use stark_key::{
  admission::{
    BATCH_MESSAGES, FIXED_ITEMS, MAX_BATCH_SHARDS, MIN_MESSAGE_LEN,
    SHARD_CLAIMS,
  },
  security::{
    DIGEST_BYTES_BLAKE2B512, EXTENSION_DEGREE_V7, PROTOCOL_VERSION_V7,
    ShapeLimits, check_v7_pq_128, check_v7_shard_linear_tensor_cap,
    v7_linear_tensor_cap, v7_max_log_degree,
  },
};

/// `⌊3 p⁵ / (4 · 2^261)⌋` for the Goldilocks prime `p`: a round of `x` points
/// out of `p⁵` stays within the Protocol `v7` / `v7-zk` 128-bit QROM-Q1 RBR
/// budget `(3/4) / 2^261` iff `x <= V7_ROUND_BUDGET`
/// (`Ix.Cert.Security.Security128PqAudit`).
const V7_ROUND_BUDGET: u128 = 432_345_563_724_251_136;

/// Maximum number of shards permitted in a Protocol `v7` / `v7-zk` batch on
/// `Goldilocks^5` (`EXTENSION_DEGREE_V7 == 5`, `CDHZ25` cap harmonized to
/// `<= 4,096` shards with `+2`-bit union bound: inner `q = 187` / `142`).
const MAX_V7_BATCH_SHARDS: usize = 4_096;

/// Worst-case Protocol `v7` / `v7-zk` Johnson list size across INNER (`L = 10`)
/// and Endpoint 1 (`L = 14`), with `C(14, 2) = 91`.
const V7_MAX_LIST_SIZE: u128 = 14;
const V7_MAX_PINNED_PAIRS: u128 = V7_MAX_LIST_SIZE * (V7_MAX_LIST_SIZE - 1) / 2;

pub type V7BatchProof =
  multi_stark::batch::BatchProof<GoldilocksBlake2b512V7Config>;
pub type V7ZkBatchProof =
  multi_stark::batch::BatchProof<GoldilocksBlake2b512V7ZkConfig>;

fn v7_pow2(k: usize) -> u128 {
  u32::try_from(k).ok().and_then(|k| 1u128.checked_shl(k)).unwrap_or(u128::MAX)
}

fn v7_as_u128(x: usize) -> u128 {
  u128::try_from(x).unwrap_or(u128::MAX)
}

fn v7_lookup_groups(lookups: usize, group_size: usize) -> u128 {
  let k = v7_as_u128(group_size.max(1));
  v7_as_u128(lookups).div_ceil(k).max(1)
}

fn v7_max_lookup_len(circuits: &[Circuit<Val>]) -> u128 {
  circuits
    .iter()
    .flat_map(|c| c.graph.lookups.iter().map(|l| v7_as_u128(l.args.len())))
    .max()
    .unwrap_or(0)
}

fn v7_max_node_deg(dcol: u128, dsel: u128, nodes: &[Node<Val>]) -> u128 {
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
      Node::Mul(a, b) => {
        at(&buf, a.index()).saturating_add(at(&buf, b.index()))
      },
      Node::Neg(a) => at(&buf, a.index()),
    };
    buf.push(d);
  }
  buf.into_iter().max().unwrap_or(0)
}

/// Out-of-domain polynomial degree bound at `ζ` for a Protocol `v7` / `v7-zk`
/// circuit at trace height `n = 2^k`, matching `CertiFri.Stark.Admissible.zetaDegree`
/// (`is_zk == false`) and `CertiFri.Stark.AdmissibleZk.zetaDegreeMasked` over
/// `Circuit.hidingView` (`is_zk == true`):
/// - transparent (`is_zk == false`): `dcol = n`, `dmask = 0`, `qd_eff = qd`,
/// - hiding (`is_zk == true`): `dcol = 2 * n`, `dmask = 2 * n` (`n - 1 + dmask = 3 * n - 1`),
///   `qd_eff = 2 * qd_zk`.
fn v7_zeta_degree(c: &Circuit<Val>, n: u128, is_zk: bool) -> u128 {
  let dcol = if is_zk { n.saturating_mul(2) } else { n };
  let dmask = if is_zk { n.saturating_mul(2) } else { 0 };
  let dsel = n.saturating_sub(1);
  let factors = v7_as_u128(c.lookup_group_size.max(1)).saturating_add(1);
  let node = v7_max_node_deg(dcol, dsel, &c.graph.nodes);
  let boundary = dcol.max(dsel.saturating_add(dmask));
  let folded = factors.saturating_mul(node.max(boundary));
  let qd = v7_as_u128(c.quotient_degree_for(is_zk));
  let qd_eff = if is_zk { qd.saturating_mul(2) } else { qd };
  folded.max(n.saturating_mul(qd_eff).saturating_add(dcol))
}

/// Excluded out-of-domain coset point bound for Protocol `v7` / `v7-zk`,
/// matching `CertiFri.Stark.Admissible.cosetBound` (`is_zk == false`) and
/// `CertiFri.Stark.AdmissibleZk.cosetBoundZk` (`is_zk == true`, accounting for
/// the Stage-2 `use_zk_acc_mask` and `is_zk` quotient randomizer matrices):
/// - transparent: `8 * num_circuits * 2^(max_log_degree + log_blowup)`,
/// - hiding: `8 * (num_circuits + 1) * 2^(max_log_degree + 1 + log_blowup)`.
fn v7_coset_bound(
  num_circuits: usize,
  max_log_degree: usize,
  log_blowup: usize,
  is_zk: bool,
) -> u128 {
  let coset_circuits =
    v7_as_u128(num_circuits).saturating_add(u128::from(is_zk));
  8u128.saturating_mul(coset_circuits).saturating_mul(v7_pow2(
    max_log_degree
      .saturating_add(usize::from(is_zk))
      .saturating_add(log_blowup),
  ))
}

/// Sharp effective `max_log_degree` for Protocol `v7` / `v7-zk`, intersecting
/// the underlying config cap with CertiFRI's proved QROM-Q1 cap
/// (`<= 25/24` inner `lb=3`, `<= 23/22` EP1 `lb=4`). Fails closed on any
/// unsupported `log_blowup`.
fn v7_effective_max_log_degree(
  config_max_log_degree: usize,
  log_blowup: usize,
  is_zk: bool,
) -> Result<usize, String> {
  let cap = v7_max_log_degree(log_blowup, is_zk).ok_or_else(|| {
    format!(
      "unsupported Protocol v7 log_blowup {log_blowup}: expected 3 (inner) or 4 (EP1)"
    )
  })?;
  Ok(config_max_log_degree.min(cap))
}

fn v7_plain_prefix_len(nodes: &[Node<Val>]) -> usize {
  nodes
    .iter()
    .position(|n| match n {
      Node::Var(col) => col.source == multi_stark::expr::Source::Stage2,
      Node::Public(_) => true,
      _ => false,
    })
    .unwrap_or(nodes.len())
}

/// Admissible Protocol `v7` / `v7-zk` batch row budgets, enforcing the
/// 128-bit QROM-Q1 `Goldilocks^5` pinning and LogUp round budgets
/// (`V7_ROUND_BUDGET`). Note: the `CDHZ25` `<= 4,096`-shard cap bounds shard
/// count (`MAX_V7_BATCH_SHARDS`), not row count.
fn v7_row_budget(circuits: &[Circuit<Val>]) -> BatchRowBudget {
  let len = MIN_MESSAGE_LEN.max(v7_max_lookup_len(circuits));
  let rows = (V7_ROUND_BUDGET / V7_MAX_PINNED_PAIRS)
    .min(u128::from(MAX_BATCH_ROWS));
  let max_items = (V7_ROUND_BUDGET / 2u128.saturating_mul(len))
    .min(u128::from(Val::ORDER_U64 - 1));
  let lookup_rows = max_items.saturating_sub(FIXED_ITEMS);
  BatchRowBudget { rows, lookup_rows }
}

/// Validate Protocol `v7` / `v7-zk` system-level admission invariants
/// (mirroring `stark_key::admission::admitted_budget` and
/// `Ix.Cert.Security.Security128PqAudit`) and return its [`BatchRowBudget`].
fn check_v7_admission(
  circuits: &[Circuit<Val>],
  preprocessed_indices: &[Option<usize>],
  max_log_degree: usize,
  log_blowup: usize,
  is_zk: bool,
  stage_1_pinning: bool,
) -> Result<BatchRowBudget, String> {
  if !stage_1_pinning {
    return Err("Protocol v7 requires stage_1_pinning = true".into());
  }
  let v7_cap = v7_max_log_degree(log_blowup, is_zk).ok_or_else(|| {
    format!(
      "unsupported Protocol v7 log_blowup {log_blowup}: expected 3 (inner) or 4 (EP1)"
    )
  })?;
  if max_log_degree > v7_cap {
    return Err(format!(
      "Protocol v7{} max_log_degree {max_log_degree} exceeds proved QROM-Q1 cap {v7_cap} for log_blowup {log_blowup}",
      if is_zk { "-zk" } else { "" }
    ));
  }
  if circuits.is_empty() {
    return Err("Protocol v7 system has no circuits".into());
  }
  if preprocessed_indices.len() != circuits.len() {
    return Err("Protocol v7 preprocessed_indices length mismatch".into());
  }
  for (ci, c) in circuits.iter().enumerate() {
    if c.main_width == 0 {
      return Err(format!("Protocol v7 circuit {ci} has zero main_width"));
    }
    let has_prep = preprocessed_indices[ci].is_some();
    if !has_prep && (c.preprocessed_width != 0 || c.preprocessed_height != 0) {
      return Err(format!(
        "Protocol v7 circuit {ci} has preprocessed table missing from commitment"
      ));
    }
    if c.preprocessed_height != 0 {
      if !c.preprocessed_height.is_power_of_two() {
        return Err(format!(
          "Protocol v7 circuit {ci} has non-power-of-two preprocessed_height {}",
          c.preprocessed_height
        ));
      }
      let prep_log = c.preprocessed_height.ilog2() as usize;
      if prep_log > max_log_degree {
        return Err(format!(
          "Protocol v7 circuit {ci} preprocessed log height {prep_log} exceeds max_log_degree {max_log_degree}"
        ));
      }
    }
    let plain = v7_plain_prefix_len(&c.graph.nodes);
    if !c.graph.lookups.iter().all(|l| {
      l.multiplicity.index() < plain && l.args.iter().all(|a| a.index() < plain)
    }) {
      return Err(format!(
        "Protocol v7 circuit {ci} lookup references Stage2 or Public node"
      ));
    }
    if !c.graph.zeros.iter().all(|z| z.index() < plain) {
      return Err(format!(
        "Protocol v7 circuit {ci} constraint zero root lies outside plain prefix {plain} (violates constraintsPlainOk)"
      ));
    }
  }
  let constraint_bound = circuits
    .iter()
    .map(|c| {
      v7_as_u128(c.graph.zeros.len()).saturating_add(
        v7_lookup_groups(c.graph.lookups.len(), c.lookup_group_size)
          .saturating_mul(EXTENSION_DEGREE_V7 as u128),
      )
    })
    .max()
    .unwrap_or(0);
  if V7_MAX_LIST_SIZE.saturating_mul(constraint_bound.saturating_sub(1))
    > V7_ROUND_BUDGET
  {
    return Err("Protocol v7 constraint bound exceeds QROM-Q1 budget".into());
  }
  let n_max = v7_pow2(max_log_degree);
  let zeta_bound =
    circuits.iter().map(|c| v7_zeta_degree(c, n_max, is_zk)).max().unwrap_or(0);
  let coset_bound =
    v7_coset_bound(circuits.len(), max_log_degree, log_blowup, is_zk);
  if V7_MAX_LIST_SIZE.saturating_mul(zeta_bound).saturating_add(coset_bound)
    > V7_ROUND_BUDGET
  {
    return Err(
      "Protocol v7 zeta/coset degree bound exceeds QROM-Q1 budget".into(),
    );
  }
  let len = MIN_MESSAGE_LEN.max(v7_max_lookup_len(circuits));
  let budget = v7_row_budget(circuits);
  let row_items = FIXED_ITEMS.saturating_add(budget.lookup_rows);
  let bounds_max = v7_as_u128(circuits.len())
    .max(v7_as_u128(max_log_degree))
    .max(MAX_BATCH_SHARDS)
    .max(SHARD_CLAIMS)
    .max(BATCH_MESSAGES)
    .max(len);
  if budget.lookup_rows == 0
    || V7_MAX_PINNED_PAIRS.saturating_mul(budget.rows) > V7_ROUND_BUDGET
    || 2u128.saturating_mul(row_items) > V7_ROUND_BUDGET
    || 2u128.saturating_mul(row_items).saturating_mul(len) > V7_ROUND_BUDGET
    || row_items >= u128::from(Val::ORDER_U64)
    || bounds_max >= u128::from(Val::ORDER_U64)
  {
    return Err("Protocol v7 lookup/row budgets exceed QROM-Q1 bounds".into());
  }
  Ok(budget)
}

/// Pre-validate `CircuitInputs` before calling `System::new` so invalid
/// constraint degrees, widths, or preprocessed heights return `Err(...)`
/// instead of panicking inside `multi-stark`.
fn check_v7_inputs_before_system_new(
  inputs: &[CircuitInputs<Val>],
  names: &[String],
  log_blowup: usize,
  is_zk: bool,
  min_zk_height: usize,
) -> Result<(), String> {
  if inputs.is_empty() {
    return Err("multi-stark v7 system has no circuits".into());
  }
  let blowup = 1usize << log_blowup;
  let max_degree = if is_zk { blowup } else { blowup + 1 };
  for (i, (input, name)) in inputs.iter().zip(names).enumerate() {
    if input.main_width == 0 {
      return Err(format!("{name}: circuit {i} has zero main_width"));
    }
    let group_size = input.lookup_group_size.max(1);
    if group_size > multi_stark::lookup::MAX_LOOKUP_GROUP {
      return Err(format!(
        "{name}: lookup_group_size {group_size} exceeds MAX_LOOKUP_GROUP"
      ));
    }
    let user_degree = input.constraints.iter().map(degree).max().unwrap_or(0);
    let lookup_degree = input
      .lookups
      .iter()
      .map(|l| {
        (l.args.iter().map(degree).max().unwrap_or(0) + 1)
          .max(degree(&l.multiplicity))
      })
      .max()
      .unwrap_or(1);
    let actual_degree = user_degree.max(lookup_degree);
    if actual_degree > max_degree {
      return Err(format!(
        "{name}: increase log_blowup for {} constraint degree {actual_degree} (max {max_degree})",
        if is_zk { "v7-zk" } else { "v7" }
      ));
    }
    if is_zk
      && let Some(prep) = &input.preprocessed
      && prep.height() < min_zk_height
    {
      return Err(format!(
        "{name}: preprocessed height {} is below v7-zk minimum height {min_zk_height}",
        prep.height()
      ));
    }
  }
  Ok(())
}

/// Fail-closed Aiur preamble validation for Protocol `v7` and `v7-zk` proofs
/// (mirroring `batch::validate_preamble_with` plus `check_shard_htensor_cap`
/// and Protocol `v7` QROM-Q1 admission checks):
/// - enforces shard count `1..=4,096` (`MAX_V7_BATCH_SHARDS`), and requires
///   `headers.len() == 1` whenever any circuit in `system.circuits` is an
///   unsegmented `<ROM:w>` circuit (preventing cross-shard ROM equivocation at
///   `base_addr = 0`);
/// - verifies `preamble.headers[*].claims` matches expected `claims` exactly;
/// - rejects inactive fixed/preprocessed tables and height mismatches;
/// - enforces `min_log_degree <= log_degree <= v7_effective_max_log_degree`
///   (`<= 25/24` inner `lb=3`, `<= 23/22` EP1 `lb=4`);
/// - enforces weighted `MAX_BATCH_ROWS` (`2^39`), LogUp field-characteristic
///   budget (`< Val::ORDER_U64`), and v7 QROM-Q1 row/lookup-row budgets;
/// - enforces CertiFRI's linear `(kCol + kOpen) * 2^logMaxHeight` QROM-Q1
///   tensor-PCS budget (`<= 2^33` inner `lb=3`, `<= 2^32` EP1 `lb=4`) on every shard;
/// - restricts `preamble.messages` strictly to valid, ordered, non-overlapping
///   `MEMSEG` closure pairs for the system's segmented ROM widths (so systems
///   without segmented ROM reject ANY non-empty `preamble.messages`).
#[cfg(test)]
fn validate_v7_preamble_with<SC, C>(
  system: &System<SC>,
  min_log_degree: usize,
  claims: &[C],
  preamble: &BatchPreamble<SC>,
  allow_normalized_empty: bool,
  max_linear_tensor_cap: u128,
) -> Result<(), String>
where
  SC: ProofConfig,
  SC::Pcs: Pcs<F = Val>,
  C: AsRef<[Val]>,
{
  let admission = batch::analyze_system_admission(&system.circuits);
  validate_v7_preamble_with_admission(
    system,
    &admission,
    min_log_degree,
    claims,
    preamble,
    allow_normalized_empty,
    max_linear_tensor_cap,
  )
}

fn validate_v7_preamble_with_admission<SC, C>(
  system: &System<SC>,
  admission: &batch::SystemAdmission,
  min_log_degree: usize,
  claims: &[C],
  preamble: &BatchPreamble<SC>,
  allow_normalized_empty: bool,
  max_linear_tensor_cap: u128,
) -> Result<(), String>
where
  SC: ProofConfig,
  SC::Pcs: Pcs<F = Val>,
  C: AsRef<[Val]>,
{
  let log_blowup = system.config.log_blowup();
  let max_log_degree = v7_effective_max_log_degree(
    system.config.max_log_degree(),
    log_blowup,
    system.config.is_zk(),
  )?;
  let proved_linear_cap = v7_linear_tensor_cap(log_blowup).ok_or_else(|| {
    format!(
      "unsupported Protocol v7 log_blowup {log_blowup}: expected 3 (inner) or 4 (EP1)"
    )
  })?;
  let linear_tensor_cap = max_linear_tensor_cap.min(proved_linear_cap);
  let budget = check_v7_admission(
    &system.circuits,
    &system.preprocessed_indices,
    max_log_degree,
    log_blowup,
    system.config.is_zk(),
    system.config.stage_1_pinning(),
  )?;
  let headers = &preamble.headers;
  if headers.is_empty() || headers.len() > MAX_V7_BATCH_SHARDS {
    return Err("invalid batch shard count".into());
  }
  if admission.has_forbidden_memseg {
    return Err(
      "non-canonical circuit contains forbidden MEMSEG = 16 lookup".into(),
    );
  }
  if admission.has_unsegmented_rom && headers.len() != 1 {
    return Err(
      "unsegmented ROM circuit requires a single-shard batch (headers.len() == 1)"
        .into(),
    );
  }
  if !headers
    .iter()
    .flat_map(|h| h.claims.iter().map(Vec::as_slice))
    .eq(claims.iter().map(C::as_ref))
  {
    return Err("batch public claims mismatch".into());
  }
  let rom_widths = &admission.rom_widths;
  let mut field_lookup_budget = claims
    .len()
    .checked_add(preamble.messages.len())
    .map(|n| n as u128)
    .filter(|&n| n < u128::from(Val::ORDER_U64))
    .ok_or("batch height/lookup budget exceeds field")?;
  let mut weighted_rows = 0u128;
  let mut unweighted_rows = 0u128;
  let mut unweighted_lookup_rows = 0u128;
  for (shard_idx, header) in headers.iter().enumerate() {
    if header.active.len() != system.circuits.len()
      || !header.active.contains(&true)
    {
      return Err("invalid circuit activation".into());
    }
    let mut degrees = header.log_degrees.iter();
    for (ci, (circuit, &on)) in
      system.circuits.iter().zip(&header.active).enumerate()
    {
      if !on {
        if circuit.preprocessed_height != 0 {
          return Err("inactive fixed table".into());
        }
        continue;
      }
      let log = *degrees.next().ok_or("missing trace height")?;
      if usize::from(log) < min_log_degree {
        return Err(format!(
          "shard {shard_idx} circuit {ci} log degree {log} is below minimum {min_log_degree}"
        ));
      }
      if usize::from(log) > max_log_degree {
        return Err(
          "trace height exceeds the configuration's height cap".into(),
        );
      }
      let height = 1u128 << log;
      if circuit.preprocessed_height != 0
        && circuit.preprocessed_height as u128 != height
      {
        return Err("fixed table height mismatch".into());
      }
      let weight = u128::from(admission.row_weights[ci]);
      weighted_rows = height
        .checked_mul(weight)
        .and_then(|w| weighted_rows.checked_add(w))
        .filter(|&r| r <= u128::from(MAX_BATCH_ROWS))
        .ok_or("batch rows exceed the row bound (2^39)")?;
      unweighted_rows = unweighted_rows.saturating_add(height);
      unweighted_lookup_rows = unweighted_lookup_rows
        .saturating_add(height.saturating_mul(circuit.num_lookups as u128));
      field_lookup_budget = field_lookup_budget
        .checked_add(height.saturating_mul(circuit.num_lookups.max(1) as u128))
        .filter(|&n| n < u128::from(Val::ORDER_U64))
        .ok_or("batch height/lookup budget exceeds field")?;
    }
    if degrees.next().is_some() {
      return Err("extra trace heights".into());
    }
    check_v7_shard_linear_tensor_cap(
      system,
      &header.active,
      &header.log_degrees,
      log_blowup,
      linear_tensor_cap,
    )
    .map_err(|e| format!("shard {shard_idx}: {e}"))?;
  }
  let (rows_cap, lookup_rows_cap) = match system.config.batch_row_budget() {
    Some(cfg) => {
      (budget.rows.min(cfg.rows), budget.lookup_rows.min(cfg.lookup_rows))
    },
    None => (budget.rows, budget.lookup_rows),
  };
  if unweighted_rows > rows_cap || unweighted_lookup_rows > lookup_rows_cap {
    return Err(format!(
      "batch exceeds the v7 key's row budget: rows {unweighted_rows} (budget {rows_cap}), \
       lookup rows {unweighted_lookup_rows} (budget {lookup_rows_cap})"
    ));
  }
  let max_len = MIN_MESSAGE_LEN.max(v7_max_lookup_len(&system.circuits)).max(
    claims.iter().map(|c| v7_as_u128(c.as_ref().len())).max().unwrap_or(0),
  );
  let actual_items = v7_as_u128(claims.len())
    .saturating_add(v7_as_u128(preamble.messages.len()))
    .saturating_add(unweighted_lookup_rows);
  if actual_items >= u128::from(Val::ORDER_U64)
    || 2u128.saturating_mul(actual_items).saturating_mul(max_len)
      > V7_ROUND_BUDGET
  {
    return Err("batch lookup items exceed v7 QROM-Q1 round budget".into());
  }
  let messages = &preamble.messages;
  if !messages.len().is_multiple_of(2) {
    return Err("unpaired memory boundaries".into());
  }
  let num_pairs = messages.len() / 2;
  let max_pairs = batch::MAX_CLOSURE_PAIRS
    .min(headers.len().saturating_mul(rom_widths.len()));
  if num_pairs > max_pairs {
    return Err("too many memory boundary messages".into());
  }
  if allow_normalized_empty
    && (headers.len() != 1 || num_pairs != rom_widths.len())
  {
    return Err("invalid normalized memory boundaries".into());
  }
  let mut previous = None;
  for (idx, pair) in messages.as_chunks::<2>().0.iter().enumerate() {
    let (pull, push) = (&pair[0], &pair[1]);
    if pull.multiplicity != -Val::ONE
      || push.multiplicity != Val::ONE
      || pull.args.len() != 3
      || push.args.len() != 3
      || pull.args[0] != Val::from_u64(MEMSEG)
      || push.args[0] != pull.args[0]
      || push.args[1] != pull.args[1]
    {
      return Err("invalid memory boundary message".into());
    }
    let width = pull.args[1].as_canonical_u64();
    if rom_widths.binary_search(&width).is_err() {
      return Err("unknown ROM width in memory boundary message".into());
    }
    let a = pull.args[2].as_canonical_u64();
    let b = push.args[2].as_canonical_u64();
    if allow_normalized_empty {
      if width != rom_widths[idx] || a != 0 || a > b {
        return Err("invalid normalized memory interval".into());
      }
    } else if a >= b {
      return Err("empty or inverted memory interval".into());
    }
    if previous.is_some_and(|(w, end)| width < w || (width == w && a < end)) {
      return Err("overlapping or unordered memory intervals".into());
    }
    previous = Some((width, b));
  }
  Ok(())
}

/// Protocol `v7` / `v7-zk` FRI and commitment parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct V7Parameters {
  pub log_blowup: usize,
  pub num_queries: usize,
  pub commit_proof_of_work_bits: usize,
  pub query_proof_of_work_bits: usize,
  pub max_log_arity: usize,
  pub log_final_poly_len: usize,
}

impl V7Parameters {
  /// Canonical Protocol `v7` inner-layer parameters (IxVM, Recursion,
  /// Aggregation): `(lb=3, q=187, cpow=0, qpow=28, max_log_arity=1, lfp=0)`.
  /// Clears 128-bit QROM-Q1 under `CDHZ25` for up to `4,096` shards.
  pub const INNER_DEFAULT: Self = Self {
    log_blowup: V7_INNER_COMMIT_PARAMS.log_blowup,
    num_queries: stark_key::security::V7_INNER_NUM_QUERIES,
    commit_proof_of_work_bits: V7_INNER_FRI_PARAMS.commit_proof_of_work_bits,
    query_proof_of_work_bits: V7_INNER_FRI_PARAMS.query_proof_of_work_bits,
    max_log_arity: V7_INNER_FRI_PARAMS.max_log_arity,
    log_final_poly_len: V7_INNER_FRI_PARAMS.log_final_poly_len,
  };

  /// Canonical Protocol `v7` inner-layer `log_blowup = 4` `CDHZ25` parameters:
  /// `(lb=4, q=142, cpow=0, qpow=28, max_log_arity=1, lfp=0)`.
  /// Clears 128-bit QROM-Q1 under `CDHZ25` for up to `4,096` shards.
  pub const INNER_LB4_DEFAULT: Self = Self {
    log_blowup: 4,
    num_queries: stark_key::security::V7_INNER_LB4_NUM_QUERIES,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: stark_key::security::V7_INNER_QUERY_POW_BITS,
    max_log_arity: 1,
    log_final_poly_len: 0,
  };

  /// Canonical Protocol `v7` / `v7-zk` Endpoint 1 parameters:
  /// `(lb=4, q=136, cpow=0, qpow=28, max_log_arity=3, lfp=8)`.
  /// Clears 128-bit QROM-Q1 under `CDHZ25`.
  pub const EP1_DEFAULT: Self = Self {
    log_blowup: V7_EP1_COMMIT_PARAMS.log_blowup,
    num_queries: V7_EP1_FRI_PARAMS.num_queries,
    commit_proof_of_work_bits: V7_EP1_FRI_PARAMS.commit_proof_of_work_bits,
    query_proof_of_work_bits: V7_EP1_FRI_PARAMS.query_proof_of_work_bits,
    max_log_arity: V7_EP1_FRI_PARAMS.max_log_arity,
    log_final_poly_len: V7_EP1_FRI_PARAMS.log_final_poly_len,
  };

  pub const fn commitment(self) -> CommitmentParameters {
    CommitmentParameters { log_blowup: self.log_blowup, cap_height: 0 }
  }

  pub const fn fri(self) -> FriParameters {
    FriParameters {
      log_final_poly_len: self.log_final_poly_len,
      max_log_arity: self.max_log_arity,
      num_queries: self.num_queries,
      commit_proof_of_work_bits: self.commit_proof_of_work_bits,
      query_proof_of_work_bits: self.query_proof_of_work_bits,
    }
  }

  /// Maximum FRI shape admitted by Protocol `v7` / `v7-zk` presets:
  /// folding arity up to 8 (`max_log_arity <= 3`, covering both `INNER_DEFAULT`
  /// binary folding and `EP1_DEFAULT` 8-ary folding) and a final polynomial of
  /// at most `2^8` coefficients (`log_final_poly_len <= 8`).
  pub const MAX_SHAPE_LIMITS: ShapeLimits =
    ShapeLimits { max_log_arity: 3, max_log_final_poly_len: 8 };

  /// Verify that these parameters clear the 128-bit QROM-Q1 PQ security floor
  /// under explicit [`ShapeLimits`].
  pub fn check_with_shape(self, shape: ShapeLimits) -> Result<(), String> {
    check_v7_pq_128(
      EXTENSION_DEGREE_V7,
      PROTOCOL_VERSION_V7,
      DIGEST_BYTES_BLAKE2B512,
      true,
      &self.commitment(),
      &self.fri(),
      shape,
    )
  }

  /// Verify that these parameters clear the 128-bit QROM-Q1 PQ security floor
  /// under [`Self::MAX_SHAPE_LIMITS`].
  pub fn check(self) -> Result<(), String> {
    self.check_with_shape(Self::MAX_SHAPE_LIMITS)
  }
}

impl Default for V7Parameters {
  fn default() -> Self {
    Self::INNER_DEFAULT
  }
}

fn validate_v7_device(device: Option<i32>) -> Result<(), String> {
  if device.is_some_and(|d| d < 0) {
    return Err("negative CUDA device".into());
  }
  #[cfg(not(feature = "cuda"))]
  if device.is_some() {
    return Err(
      "GPU device requested from a CPU build; build with the cuda feature"
        .into(),
    );
  }
  Ok(())
}

/// Construct the CPU Protocol `v7` `multi-stark` config.
fn build_v7_config(parameters: V7Parameters) -> GoldilocksBlake2b512V7Config {
  GoldilocksBlake2b512V7Config::new(parameters.commitment(), parameters.fri())
}

/// Construct the CUDA Protocol `v7` `multi-stark` config pinned to `device`.
#[cfg(feature = "cuda")]
fn build_v7_cuda_config(
  parameters: V7Parameters,
  device: i32,
) -> multi_stark::cuda::CudaGoldilocksV7Config {
  multi_stark::cuda::CudaGoldilocksV7Config::on_device(
    parameters.commitment(),
    parameters.fri(),
    device,
  )
}

/// Construct the CPU Protocol `v7-zk` `multi-stark` config.
fn build_v7_zk_config(
  parameters: V7Parameters,
) -> GoldilocksBlake2b512V7ZkConfig {
  GoldilocksBlake2b512V7ZkConfig::new(parameters.commitment(), parameters.fri())
}

/// Construct the CUDA Protocol `v7-zk` `multi-stark` config pinned to `device`.
#[cfg(feature = "cuda")]
fn build_v7_zk_cuda_config(
  parameters: V7Parameters,
  device: i32,
) -> multi_stark::cuda::CudaGoldilocksV7ZkConfig {
  multi_stark::cuda::CudaGoldilocksV7ZkConfig::on_device(
    parameters.commitment(),
    parameters.fri(),
    device,
  )
}

/// Protocol `v7` (128-bit QROM-Q1, `Goldilocks^5` + `BLAKE2b-512` +
/// Stage-1 pinning) backend for an Aiur [`TracePlan`].
pub struct V7Backend<'p, 'a, B: WitnessField = PrimeField> {
  plan: Shared<'p, TracePlan<'a, B>>,
  system: System<GoldilocksBlake2b512V7Config>,
  #[cfg(feature = "cuda")]
  cuda: Option<(
    System<multi_stark::cuda::CudaGoldilocksV7Config>,
    ProverKey<multi_stark::cuda::CudaGoldilocksV7Config>,
  )>,
  admission: std::sync::OnceLock<batch::SystemAdmission>,
  key: ProverKey<GoldilocksBlake2b512V7Config>,
  tables: Vec<tables::FixedTable>,
  rom: rom::Rom,
  lookup_plans: Vec<witness::LookupPlan>,
  member_lookup_plans: Vec<witness::MemberLookupPlan>,
  circuit_chips: Vec<Vec<usize>>,
  circuit_lanes: Vec<usize>,
  members: Vec<Vec<usize>>,
  placements: Vec<grouping::Placement>,
  parameters: V7Parameters,
  device: Option<i32>,
}

impl<'p, 'a, B: WitnessField> V7Backend<'p, 'a, B> {
  /// Build a CPU Protocol `v7` backend enforcing the 128-bit QROM-Q1 floor.
  pub fn new(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, None, true, false)
  }

  /// Build a Protocol `v7` backend targeting an optional CUDA device (rejecting
  /// GPU requests in CPU-only builds and negative device indices).
  pub fn new_on_device(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, device, true, false)
  }

  /// Build a CPU Protocol `v7` backend for verification (ignores GPU placement).
  pub fn for_verification(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, None, true, false)
  }

  /// Build a CPU Protocol `v7` backend without enforcing the 128-bit PQ floor
  /// (for unit tests with small query counts / PoW). Never use in production.
  #[doc(hidden)]
  pub fn new_below_floor(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, None, false, false)
  }

  /// Build a test-only segmented-ROM Protocol `v7` backend (emitting `MEMSEG`
  /// boundary lookups on `<ROM:w>`) without enforcing the 128-bit PQ floor.
  #[cfg(test)]
  fn new_segmented_below_floor(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, None, false, true)
  }

  fn build(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
    device: Option<i32>,
    floor: bool,
    segmented: bool,
  ) -> Result<Self, String> {
    validate_v7_device(device)?;
    if floor {
      parameters.check()?;
    } else if !stark_key::security::LOG_BLOWUP_RANGE
      .contains(&parameters.log_blowup)
      || parameters.num_queries == 0
      || !(1..=V7Parameters::MAX_SHAPE_LIMITS.max_log_arity)
        .contains(&parameters.max_log_arity)
      || parameters.log_final_poly_len
        > V7Parameters::MAX_SHAPE_LIMITS.max_log_final_poly_len
    {
      return Err(
        "expected log_blowup in 1..=4, positive num_queries, max_log_arity in 1..=3, and log_final_poly_len <= 8"
          .into(),
      );
    }
    let plan: Shared<'p, TracePlan<'a, B>> = plan.into();
    if plan.program.field.modulus() != Val::ORDER_U64 {
      return Err(
        "multi-stark v7 adapter requires the Goldilocks field".into(),
      );
    }

    let max_log_deg = v7_effective_max_log_degree(
      Val::TWO_ADICITY - parameters.log_blowup,
      parameters.log_blowup,
      false,
    )?;
    let min_log_deg = if parameters.log_final_poly_len > 0 {
      parameters.log_final_poly_len + 1
    } else {
      0
    };
    if min_log_deg > max_log_deg {
      return Err(format!(
        "v7 min_log_degree ({min_log_deg}) exceeds max_log_degree ({max_log_deg})"
      ));
    }
    let min_height = 1usize << min_log_deg;

    let rom = rom::Rom::new(&plan, RomLayout::Vectorized);
    let mut inputs = vec![];
    let mut names = vec![];
    let placements = grouping::build(&plan, &rom, &mut inputs, &mut names)?;
    let function_circuits = inputs.len();
    let tables = tables::fixed_tables(
      &plan,
      &mut inputs,
      &mut names,
      parameters.log_blowup,
      true,
      min_height,
      false,
    )?;
    rom.append_circuits(&mut inputs, &mut names, segmented)?;
    check_v7_inputs_before_system_new(
      &inputs,
      &names,
      parameters.log_blowup,
      false,
      0,
    )?;

    let blowup = 1usize << parameters.log_blowup;
    let ext_degree = EXTENSION_DEGREE_V7;
    #[cfg(feature = "cuda")]
    let cuda_inputs = device.is_some().then(|| inputs.clone());
    let config = build_v7_config(parameters);
    let (mut system, key) = System::new(config, inputs);
    for circuit in &mut system.circuits {
      lookup_groups::retune_with_zk(circuit, blowup, ext_degree, false);
    }
    system.vk_digest_64 = compute_vk_digest_v7::<Val, ExtVal5>(
      &system.circuits,
      Blake2bDomain::V7VerifyingKey,
    );
    system.vk_digest.copy_from_slice(&system.vk_digest_64[..32]);
    let effective_max_log_degree = v7_effective_max_log_degree(
      system.config.max_log_degree(),
      system.config.log_blowup(),
      false,
    )?;
    let budget = check_v7_admission(
      &system.circuits,
      &system.preprocessed_indices,
      effective_max_log_degree,
      system.config.log_blowup(),
      false,
      system.config.stage_1_pinning(),
    )?;
    let System {
      config,
      circuits,
      preprocessed_commit,
      preprocessed_indices,
      vk_digest,
      vk_digest_64,
    } = system;
    let system = System {
      config: config.with_batch_row_budget(budget),
      circuits,
      preprocessed_commit,
      preprocessed_indices,
      vk_digest,
      vk_digest_64,
    };
    #[cfg(feature = "cuda")]
    let cuda = match (device, cuda_inputs) {
      (Some(dev), Some(c_inputs)) => {
        let cuda_config = build_v7_cuda_config(parameters, dev);
        let (mut cuda_system, cuda_key) = System::new(cuda_config, c_inputs);
        for circuit in &mut cuda_system.circuits {
          lookup_groups::retune_with_zk(circuit, blowup, ext_degree, false);
        }
        cuda_system.vk_digest_64 = compute_vk_digest_v7::<Val, ExtVal5>(
          &cuda_system.circuits,
          Blake2bDomain::V7VerifyingKey,
        );
        cuda_system.vk_digest.copy_from_slice(&cuda_system.vk_digest_64[..32]);
        if cuda_system.vk_digest_64 != system.vk_digest_64
          || cuda_system.preprocessed_indices != system.preprocessed_indices
        {
          return Err(
            "v7 CUDA system vk_digest_64 or preprocessed_indices mismatch vs CPU"
              .into(),
          );
        }
        let System {
          config: cuda_cfg,
          circuits: cuda_circuits,
          preprocessed_commit: cuda_prep_commit,
          preprocessed_indices: cuda_prep_indices,
          vk_digest: cuda_vk_digest,
          vk_digest_64: cuda_vk_digest_64,
        } = cuda_system;
        let cuda_system = System {
          config: cuda_cfg.with_batch_row_budget(budget),
          circuits: cuda_circuits,
          preprocessed_commit: cuda_prep_commit,
          preprocessed_indices: cuda_prep_indices,
          vk_digest: cuda_vk_digest,
          vk_digest_64: cuda_vk_digest_64,
        };
        Some((cuda_system, cuda_key))
      },
      _ => None,
    };

    let lookup_plans = system
      .circuits
      .iter()
      .map(|circuit| witness::LookupPlan::compile(&circuit.graph))
      .collect::<Result<_, _>>()?;
    let member_lookup_plans =
      witness::compile_member_lookup_plans(&placements, &system.circuits)?;
    let mut circuit_chips = vec![vec![]; function_circuits];
    let mut circuit_lanes = vec![1usize; function_circuits];
    for (chip, placement) in placements.iter().enumerate() {
      circuit_chips[placement.circuit].push(chip);
      circuit_lanes[placement.circuit] = placement.lanes;
    }
    let mut members = vec![vec![]; function_circuits];
    for (function, &chip) in plan.members.iter().enumerate() {
      members[placements[chip].circuit].push(function);
    }

    Ok(Self {
      plan,
      system,
      #[cfg(feature = "cuda")]
      cuda,
      admission: std::sync::OnceLock::new(),
      key,
      tables,
      rom,
      lookup_plans,
      member_lookup_plans,
      circuit_chips,
      circuit_lanes,
      members,
      placements,
      parameters,
      device,
    })
  }

  fn admission(&self) -> &batch::SystemAdmission {
    self
      .admission
      .get_or_init(|| batch::analyze_system_admission(&self.system.circuits))
  }

  fn witness_view(&self) -> witness::WitnessView<'_, '_, B> {
    witness::WitnessView {
      plan: &self.plan,
      circuits: &self.system.circuits,
      tables: &self.tables,
      rom: &self.rom,
      lookup_plans: &self.lookup_plans,
      member_lookup_plans: &self.member_lookup_plans,
      circuit_chips: &self.circuit_chips,
      circuit_lanes: &self.circuit_lanes,
      members: &self.members,
      placements: &self.placements,
    }
  }

  pub const fn parameters(&self) -> V7Parameters {
    self.parameters
  }

  pub const fn device(&self) -> Option<i32> {
    self.device
  }

  pub const fn system(&self) -> &System<GoldilocksBlake2b512V7Config> {
    &self.system
  }

  /// 64-byte (`BLAKE2b-512`) verifying-key digest bound in every Protocol `v7`
  /// transcript.
  pub const fn vk_digest_64(&self) -> [u8; 64] {
    self.system.vk_digest_64
  }

  /// Configured Protocol `v7` batch row budget enforced by the verifier.
  pub fn row_budget(&self) -> Option<BatchRowBudget> {
    self.system.config.batch_row_budget()
  }

  /// Effective Protocol `v7` QROM-Q1 `max_log_degree` cap (`<= 25` inner,
  /// `<= 23` EP1).
  pub fn max_log_degree(&self) -> usize {
    v7_effective_max_log_degree(
      self.system.config.max_log_degree(),
      self.system.config.log_blowup(),
      false,
    )
    .unwrap_or(0)
  }

  fn check_shape(&self, active: &[bool], degrees: &[u8]) -> Result<(), String> {
    check_shape_for_with_weights(
      &self.system.circuits,
      Some(&self.admission().row_weights),
      self.max_log_degree(),
      self.system.config.min_log_degree(),
      active,
      degrees,
    )
  }

  pub fn claim(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
  ) -> Result<Vec<Val>, String> {
    build_claim(&self.plan, entry, args, output)
  }

  /// Generate a full witness for a single execution record.
  pub fn generate(
    &self,
    record: &Execution<B>,
    entry: &str,
    args: &[B::Element],
  ) -> Result<SystemWitness<Val>, String> {
    let min_height = if self.parameters.log_final_poly_len > 0 {
      1usize << (self.parameters.log_final_poly_len + 1)
    } else {
      1
    };
    let witness = self.witness_view().generate_with_min_active_height::<true>(
      record,
      Some((entry, args)),
      min_height,
    )?;
    let (active, degrees) =
      trace_shape_for(&self.system.circuits, &witness.traces, &[])?;
    self.check_shape(&active, &degrees)?;
    Ok(witness)
  }

  /// Prove a single-shard Protocol `v7` execution with Stage-1 pinning.
  pub fn prove(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    witness: SystemWitness<Val>,
  ) -> Result<V7BatchProof, String> {
    let claim = self.claim(entry, args, output)?;
    let (active, degrees) =
      trace_shape_for(&self.system.circuits, &witness.traces, &[])?;
    self.check_shape(&active, &degrees)?;
    if witness.lookups.len() != self.system.circuits.len() {
      return Err("wrong lookup witness count".into());
    }
    #[cfg(feature = "cuda")]
    if let Some((cuda_system, cuda_key)) = &self.cuda {
      let stage1 = cuda_system.prove_stage_1(witness);
      let cuda_proof = cuda_system
        .prove_one_shard(cuda_key, &[claim.as_slice()], stage1)
        .map_err(|err| format!("v7 CUDA prove failed: {err:?}"))?;
      let bytes = cuda_proof
        .to_bytes()
        .map_err(|err| format!("v7 CUDA proof encode: {err}"))?;
      return decode_v7_batch_proof(&bytes)
        .map_err(|err| format!("v7 CUDA proof decode: {err}"));
    }
    let stage1 = self.system.prove_stage_1(witness);
    self
      .system
      .prove_one_shard(&self.key, &[claim.as_slice()], stage1)
      .map_err(|err| format!("v7 prove failed: {err:?}"))
  }

  /// Verify a single-shard Protocol `v7` pinned proof, enforcing Aiur
  /// preamble, row/lookup-budget, fixed-table, sharp `max_log_degree`, and
  /// CertiFRI's linear `(kCol + kOpen) * 2^H` QROM-Q1 tensor-PCS invariants.
  pub fn verify(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    proof: &V7BatchProof,
  ) -> Result<(), String> {
    let linear_cap =
      v7_linear_tensor_cap(self.system.config.log_blowup()).ok_or_else(|| {
        format!(
          "unsupported Protocol v7 log_blowup {}: expected 3 (inner) or 4 (EP1)",
          self.system.config.log_blowup()
        )
      })?;
    self.verify_with_htensor_cap(entry, args, output, proof, linear_cap)
  }

  /// Verify a single-shard Protocol `v7` pinned proof with an explicit
  /// linear tensor-PCS cap (always intersected with CertiFRI's proved QROM-Q1
  /// budget `2^33` inner / `2^32` EP1).
  pub fn verify_with_htensor_cap(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    proof: &V7BatchProof,
    max_linear_tensor_cap: u128,
  ) -> Result<(), String> {
    if proof.preamble.headers.len() != 1
      || proof.proofs.len() != 1
      || !proof.preamble.messages.is_empty()
      || proof.pinned.len() != 1
    {
      return Err(
        "v7 single-shard proof must have 1 shard, 1 pin table, and no messages"
          .into(),
      );
    }
    let claim = self.claim(entry, args, output)?;
    validate_v7_preamble_with_admission(
      &self.system,
      self.admission(),
      self.system.config.min_log_degree(),
      &[claim.as_slice()],
      &proof.preamble,
      false,
      max_linear_tensor_cap,
    )?;
    self
      .system
      .verify_one_shard(&[claim.as_slice()], proof)
      .map_err(|err| format!("v7 verify failed: {err:?}"))
  }

  /// Prove a multi-shard Protocol `v7` pinned batch (`shards`: `(claims, witness)`).
  pub fn prove_batch(
    &self,
    shards: Vec<(Vec<Vec<Val>>, SystemWitness<Val>)>,
  ) -> V7BatchProof {
    #[cfg(feature = "cuda")]
    if let Some((cuda_system, cuda_key)) = &self.cuda {
      let inputs: Vec<ShardInput<multi_stark::cuda::CudaGoldilocksV7Config>> =
        shards
          .into_iter()
          .map(|(claims, witness)| ShardInput { claims, witness })
          .collect();
      let cuda_proof = cuda_system.prove_batch(cuda_key, inputs, vec![]);
      let bytes = cuda_proof.to_bytes().expect("v7 CUDA batch proof encode");
      return decode_v7_batch_proof(&bytes)
        .expect("v7 CUDA batch proof decode");
    }
    let inputs: Vec<ShardInput<GoldilocksBlake2b512V7Config>> = shards
      .into_iter()
      .map(|(claims, witness)| ShardInput { claims, witness })
      .collect();
    self.system.prove_batch(&self.key, inputs, vec![])
  }

  /// Verify a multi-shard Protocol `v7` pinned batch proof against the
  /// expected public `claims`, enforcing Aiur preamble invariants (exact
  /// claim match, strict `MEMSEG` boundary pairs, active fixed tables,
  /// sharp `max_log_degree`, weighted `MAX_BATCH_ROWS`, LogUp field-characteristic
  /// budget, v7 QROM-Q1 row budgets, and CertiFRI's linear `(kCol + kOpen) * 2^H`
  /// tensor-PCS budget).
  pub fn verify_batch(
    &self,
    claims: &[Vec<Val>],
    proof: &V7BatchProof,
  ) -> Result<(), String> {
    let linear_cap =
      v7_linear_tensor_cap(self.system.config.log_blowup()).ok_or_else(|| {
        format!(
          "unsupported Protocol v7 log_blowup {}: expected 3 (inner) or 4 (EP1)",
          self.system.config.log_blowup()
        )
      })?;
    self.verify_batch_with_htensor_cap(claims, proof, linear_cap)
  }

  /// Verify a multi-shard Protocol `v7` pinned batch proof with an explicit
  /// linear tensor-PCS cap (always intersected with CertiFRI's proved QROM-Q1
  /// budget `2^33` inner / `2^32` EP1).
  pub fn verify_batch_with_htensor_cap(
    &self,
    claims: &[Vec<Val>],
    proof: &V7BatchProof,
    max_linear_tensor_cap: u128,
  ) -> Result<(), String> {
    if proof.preamble.headers.len() != proof.proofs.len()
      || proof.pinned.len() != proof.preamble.headers.len()
    {
      return Err("invalid batch shard count".into());
    }
    validate_v7_preamble_with_admission(
      &self.system,
      self.admission(),
      self.system.config.min_log_degree(),
      claims,
      &proof.preamble,
      false,
      max_linear_tensor_cap,
    )?;
    let claim_slices: Vec<&[Val]> = claims.iter().map(Vec::as_slice).collect();
    self
      .system
      .verify_batch_statement(&claim_slices, &proof.preamble.messages, proof)
      .map_err(|err| format!("v7 batch verify failed: {err:?}"))
  }
}

/// Protocol `v7-zk` (zero-knowledge 128-bit QROM-Q1, `Goldilocks^5` +
/// `64 B` keyed `BLAKE2b-512` leaf salts + `W_R = 8` randomizer + Stage-1
/// pinning) backend for an Aiur [`TracePlan`].
pub struct V7ZkBackend<'p, 'a, B: WitnessField = PrimeField> {
  plan: Shared<'p, TracePlan<'a, B>>,
  system: System<GoldilocksBlake2b512V7ZkConfig>,
  #[cfg(feature = "cuda")]
  cuda: Option<(
    System<multi_stark::cuda::CudaGoldilocksV7ZkConfig>,
    ProverKey<multi_stark::cuda::CudaGoldilocksV7ZkConfig>,
  )>,
  admission: std::sync::OnceLock<batch::SystemAdmission>,
  key: ProverKey<GoldilocksBlake2b512V7ZkConfig>,
  tables: Vec<tables::FixedTable>,
  rom: rom::Rom,
  lookup_plans: Vec<witness::LookupPlan>,
  member_lookup_plans: Vec<witness::MemberLookupPlan>,
  circuit_chips: Vec<Vec<usize>>,
  circuit_lanes: Vec<usize>,
  members: Vec<Vec<usize>>,
  placements: Vec<grouping::Placement>,
  parameters: V7Parameters,
  device: Option<i32>,
}

impl<'p, 'a, B: WitnessField> V7ZkBackend<'p, 'a, B> {
  /// Build a CPU Protocol `v7-zk` backend enforcing the 128-bit QROM-Q1 floor.
  pub fn new(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, None, true)
  }

  /// Build a Protocol `v7-zk` backend targeting an optional CUDA device
  /// (rejecting GPU requests in CPU-only builds and negative device indices).
  pub fn new_on_device(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, device, true)
  }

  /// Build a CPU Protocol `v7-zk` backend for verification (ignores GPU
  /// placement).
  pub fn for_verification(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, None, true)
  }

  /// Build a CPU Protocol `v7-zk` backend without enforcing the 128-bit PQ floor
  /// (for unit tests with small query counts / PoW). Never use in production.
  #[doc(hidden)]
  pub fn new_below_floor(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, None, false)
  }

  fn build(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
    device: Option<i32>,
    floor: bool,
  ) -> Result<Self, String> {
    validate_v7_device(device)?;
    if floor {
      parameters.check()?;
    } else if !stark_key::security::LOG_BLOWUP_RANGE
      .contains(&parameters.log_blowup)
      || parameters.num_queries == 0
      || !(1..=V7Parameters::MAX_SHAPE_LIMITS.max_log_arity)
        .contains(&parameters.max_log_arity)
      || parameters.log_final_poly_len
        > V7Parameters::MAX_SHAPE_LIMITS.max_log_final_poly_len
    {
      return Err(
        "expected log_blowup in 1..=4, positive num_queries, max_log_arity in 1..=3, and log_final_poly_len <= 8"
          .into(),
      );
    }
    let plan: Shared<'p, TracePlan<'a, B>> = plan.into();
    if plan.program.field.modulus() != Val::ORDER_U64 {
      return Err(
        "multi-stark v7-zk adapter requires the Goldilocks field".into(),
      );
    }
    let ext_degree = EXTENSION_DEGREE_V7;
    let max_log_deg = v7_effective_max_log_degree(
      Val::TWO_ADICITY - parameters.log_blowup - 1,
      parameters.log_blowup,
      true,
    )?;
    let _ = parameters
      .num_queries
      .checked_shl(u32::try_from(parameters.max_log_arity).unwrap_or(u32::MAX))
      .and_then(|q| q.checked_add(2 * ext_degree))
      .and_then(usize::checked_next_power_of_two)
      .ok_or("v7-zk num_queries overflows minimum trace height")?;
    let min_zk_log_deg = stark_key::security::min_zk_log_degree_for_arity(
      parameters.num_queries,
      ext_degree,
      parameters.max_log_arity,
    );
    let min_log_deg =
      min_zk_log_deg.max(if parameters.log_final_poly_len > 0 {
        parameters.log_final_poly_len + 1
      } else {
        0
      });
    if min_log_deg > max_log_deg {
      return Err(format!(
        "v7-zk min_log_degree ({min_log_deg}) exceeds max_log_degree ({max_log_deg})"
      ));
    }
    let min_height = 1usize << min_log_deg;
    let min_zk_height = 1usize << min_zk_log_deg;

    let rom = rom::Rom::new(&plan, RomLayout::Vectorized);
    let mut inputs = vec![];
    let mut names = vec![];
    let placements = grouping::build(&plan, &rom, &mut inputs, &mut names)?;
    let function_circuits = inputs.len();
    let tables = tables::fixed_tables(
      &plan,
      &mut inputs,
      &mut names,
      parameters.log_blowup,
      true,
      min_height,
      true,
    )?;
    rom.append_circuits(&mut inputs, &mut names, false)?;
    check_v7_inputs_before_system_new(
      &inputs,
      &names,
      parameters.log_blowup,
      true,
      min_zk_height,
    )?;

    let blowup = 1usize << parameters.log_blowup;
    #[cfg(feature = "cuda")]
    let cuda_inputs = device.is_some().then(|| inputs.clone());
    let config = build_v7_zk_config(parameters);
    let (mut system, key) = System::new(config, inputs);
    for circuit in &mut system.circuits {
      lookup_groups::retune_with_zk(circuit, blowup, ext_degree, true);
    }
    system.vk_digest_64 = compute_vk_digest_v7::<Val, ExtVal5>(
      &system.circuits,
      Blake2bDomain::V7ZkVerifyingKey,
    );
    system.vk_digest.copy_from_slice(&system.vk_digest_64[..32]);
    let effective_max_log_degree = v7_effective_max_log_degree(
      system.config.max_log_degree(),
      system.config.log_blowup(),
      true,
    )?;
    let budget = check_v7_admission(
      &system.circuits,
      &system.preprocessed_indices,
      effective_max_log_degree,
      system.config.log_blowup(),
      true,
      system.config.stage_1_pinning(),
    )?;
    let System {
      config,
      circuits,
      preprocessed_commit,
      preprocessed_indices,
      vk_digest,
      vk_digest_64,
    } = system;
    let system = System {
      config: config.with_batch_row_budget(budget),
      circuits,
      preprocessed_commit,
      preprocessed_indices,
      vk_digest,
      vk_digest_64,
    };
    #[cfg(feature = "cuda")]
    let cuda = match (device, cuda_inputs) {
      (Some(dev), Some(c_inputs)) => {
        let cuda_config = build_v7_zk_cuda_config(parameters, dev);
        let (mut cuda_system, cuda_key) = System::new(cuda_config, c_inputs);
        for circuit in &mut cuda_system.circuits {
          lookup_groups::retune_with_zk(circuit, blowup, ext_degree, true);
        }
        cuda_system.vk_digest_64 = compute_vk_digest_v7::<Val, ExtVal5>(
          &cuda_system.circuits,
          Blake2bDomain::V7ZkVerifyingKey,
        );
        cuda_system.vk_digest.copy_from_slice(&cuda_system.vk_digest_64[..32]);
        if cuda_system.vk_digest_64 != system.vk_digest_64
          || cuda_system.preprocessed_indices != system.preprocessed_indices
        {
          return Err(
            "v7-zk CUDA system vk_digest_64 or preprocessed_indices mismatch vs CPU"
              .into(),
          );
        }
        let System {
          config: cuda_cfg,
          circuits: cuda_circuits,
          preprocessed_commit: cuda_prep_commit,
          preprocessed_indices: cuda_prep_indices,
          vk_digest: cuda_vk_digest,
          vk_digest_64: cuda_vk_digest_64,
        } = cuda_system;
        let cuda_system = System {
          config: cuda_cfg.with_batch_row_budget(budget),
          circuits: cuda_circuits,
          preprocessed_commit: cuda_prep_commit,
          preprocessed_indices: cuda_prep_indices,
          vk_digest: cuda_vk_digest,
          vk_digest_64: cuda_vk_digest_64,
        };
        Some((cuda_system, cuda_key))
      },
      _ => None,
    };

    let lookup_plans = system
      .circuits
      .iter()
      .map(|circuit| witness::LookupPlan::compile(&circuit.graph))
      .collect::<Result<_, _>>()?;
    let member_lookup_plans =
      witness::compile_member_lookup_plans(&placements, &system.circuits)?;
    let mut circuit_chips = vec![vec![]; function_circuits];
    let mut circuit_lanes = vec![1usize; function_circuits];
    for (chip, placement) in placements.iter().enumerate() {
      circuit_chips[placement.circuit].push(chip);
      circuit_lanes[placement.circuit] = placement.lanes;
    }
    let mut members = vec![vec![]; function_circuits];
    for (function, &chip) in plan.members.iter().enumerate() {
      members[placements[chip].circuit].push(function);
    }

    Ok(Self {
      plan,
      system,
      #[cfg(feature = "cuda")]
      cuda,
      admission: std::sync::OnceLock::new(),
      key,
      tables,
      rom,
      lookup_plans,
      member_lookup_plans,
      circuit_chips,
      circuit_lanes,
      members,
      placements,
      parameters,
      device,
    })
  }

  fn admission(&self) -> &batch::SystemAdmission {
    self
      .admission
      .get_or_init(|| batch::analyze_system_admission(&self.system.circuits))
  }

  fn witness_view(&self) -> witness::WitnessView<'_, '_, B> {
    witness::WitnessView {
      plan: &self.plan,
      circuits: &self.system.circuits,
      tables: &self.tables,
      rom: &self.rom,
      lookup_plans: &self.lookup_plans,
      member_lookup_plans: &self.member_lookup_plans,
      circuit_chips: &self.circuit_chips,
      circuit_lanes: &self.circuit_lanes,
      members: &self.members,
      placements: &self.placements,
    }
  }

  pub const fn parameters(&self) -> V7Parameters {
    self.parameters
  }

  pub const fn device(&self) -> Option<i32> {
    self.device
  }

  pub const fn system(&self) -> &System<GoldilocksBlake2b512V7ZkConfig> {
    &self.system
  }

  pub const fn vk_digest_64(&self) -> [u8; 64] {
    self.system.vk_digest_64
  }

  /// Configured Protocol `v7-zk` batch row budget enforced by the verifier.
  pub fn row_budget(&self) -> Option<BatchRowBudget> {
    self.system.config.batch_row_budget()
  }

  pub fn min_log_degree(&self) -> usize {
    self.system.config.min_log_degree()
  }

  /// Effective Protocol `v7-zk` QROM-Q1 `max_log_degree` cap (`<= 24` inner,
  /// `<= 22` EP1).
  pub fn max_log_degree(&self) -> usize {
    v7_effective_max_log_degree(
      self.system.config.max_log_degree(),
      self.system.config.log_blowup(),
      true,
    )
    .unwrap_or(0)
  }

  fn check_shape(&self, active: &[bool], degrees: &[u8]) -> Result<(), String> {
    check_shape_for_with_weights(
      &self.system.circuits,
      Some(&self.admission().row_weights),
      self.max_log_degree(),
      self.min_log_degree(),
      active,
      degrees,
    )
  }

  pub fn claim(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
  ) -> Result<Vec<Val>, String> {
    build_claim(&self.plan, entry, args, output)
  }

  pub fn generate(
    &self,
    record: &Execution<B>,
    entry: &str,
    args: &[B::Element],
  ) -> Result<SystemWitness<Val>, String> {
    let min_log_deg =
      self.min_log_degree().max(if self.parameters.log_final_poly_len > 0 {
        self.parameters.log_final_poly_len + 1
      } else {
        0
      });
    let min_height = 1usize << min_log_deg;
    let witness = self.witness_view().generate_with_min_active_height::<true>(
      record,
      Some((entry, args)),
      min_height,
    )?;
    let (active, degrees) =
      trace_shape_for(&self.system.circuits, &witness.traces, &[])?;
    self.check_shape(&active, &degrees)?;
    Ok(witness)
  }

  pub fn prove(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    witness: SystemWitness<Val>,
  ) -> Result<V7ZkBatchProof, String> {
    let claim = self.claim(entry, args, output)?;
    let (active, degrees) =
      trace_shape_for(&self.system.circuits, &witness.traces, &[])?;
    self.check_shape(&active, &degrees)?;
    if witness.lookups.len() != self.system.circuits.len() {
      return Err("wrong lookup witness count".into());
    }
    #[cfg(feature = "cuda")]
    if let Some((cuda_system, cuda_key)) = &self.cuda {
      let stage1 = cuda_system.prove_stage_1(witness);
      let cuda_proof = cuda_system
        .prove_one_shard(cuda_key, &[claim.as_slice()], stage1)
        .map_err(|err| format!("v7-zk CUDA prove failed: {err:?}"))?;
      let bytes = cuda_proof
        .to_bytes()
        .map_err(|err| format!("v7-zk CUDA proof encode: {err}"))?;
      return decode_v7_zk_batch_proof(&bytes)
        .map_err(|err| format!("v7-zk CUDA proof decode: {err}"));
    }
    let stage1 = self.system.prove_stage_1(witness);
    self
      .system
      .prove_one_shard(&self.key, &[claim.as_slice()], stage1)
      .map_err(|err| format!("v7-zk prove failed: {err:?}"))
  }

  /// Prove a Protocol `v7-zk` execution after enforcing the 256-bit
  /// caller-provided `zk_seed.len() >= 32` entropy floor
  /// ([`stark_key::security::check_v7_zk_seed`]). Per-commitment `64 B` keyed
  /// `BLAKE2b-512` leaf salts and randomizer polynomials are drawn inside
  /// `multi-stark` from fresh OS CSPRNG seeds.
  pub fn prove_with_seed(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    witness: SystemWitness<Val>,
    zk_seed: &[u8],
  ) -> Result<V7ZkBatchProof, String> {
    stark_key::security::check_v7_zk_seed(zk_seed)?;
    self.prove(entry, args, output, witness)
  }

  /// Verify a single-shard Protocol `v7-zk` pinned proof, enforcing Aiur
  /// preamble, row/lookup-budget, fixed-table, sharp `max_log_degree`, and
  /// CertiFRI's linear `(kCol + kOpen) * 2^H` QROM-Q1 tensor-PCS invariants.
  pub fn verify(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    proof: &V7ZkBatchProof,
  ) -> Result<(), String> {
    let linear_cap =
      v7_linear_tensor_cap(self.system.config.log_blowup()).ok_or_else(|| {
        format!(
          "unsupported Protocol v7-zk log_blowup {}: expected 3 (inner) or 4 (EP1)",
          self.system.config.log_blowup()
        )
      })?;
    self.verify_with_htensor_cap(entry, args, output, proof, linear_cap)
  }

  /// Verify a single-shard Protocol `v7-zk` pinned proof with an explicit
  /// linear tensor-PCS cap (always intersected with CertiFRI's proved QROM-Q1
  /// budget `2^33` inner / `2^32` EP1).
  pub fn verify_with_htensor_cap(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    proof: &V7ZkBatchProof,
    max_linear_tensor_cap: u128,
  ) -> Result<(), String> {
    if proof.preamble.headers.len() != 1
      || proof.proofs.len() != 1
      || !proof.preamble.messages.is_empty()
      || proof.pinned.len() != 1
    {
      return Err(
        "v7-zk single-shard proof must have 1 shard, 1 pin table, and no messages"
          .into(),
      );
    }
    let claim = self.claim(entry, args, output)?;
    validate_v7_preamble_with_admission(
      &self.system,
      self.admission(),
      self.min_log_degree(),
      &[claim.as_slice()],
      &proof.preamble,
      false,
      max_linear_tensor_cap,
    )?;
    self
      .system
      .verify_one_shard(&[claim.as_slice()], proof)
      .map_err(|err| format!("v7-zk verify failed: {err:?}"))
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::trace::TracePlan;
  use crate::trace::stark::tests::fixture;
  use stark_key::security::{
    V7_EP1_LINEAR_TENSOR_CAP, V7_INNER_LINEAR_TENSOR_CAP,
  };

  #[test]
  fn v7_default_parameters_clear_128bit_pq_floor() {
    V7Parameters::INNER_DEFAULT.check().unwrap();
    V7Parameters::EP1_DEFAULT.check().unwrap();
    let weak = V7Parameters {
      log_blowup: 2,
      num_queries: 128,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 20,
      max_log_arity: 1,
      log_final_poly_len: 0,
    };
    assert!(weak.check().is_err());
    // Out-of-bounds FRI shapes must be rejected rather than accepted vacuously.
    let bad_arity =
      V7Parameters { max_log_arity: 4, ..V7Parameters::EP1_DEFAULT };
    assert!(bad_arity.check().is_err());
    let zero_arity =
      V7Parameters { max_log_arity: 0, ..V7Parameters::INNER_DEFAULT };
    assert!(zero_arity.check().is_err());
    let bad_final_poly =
      V7Parameters { log_final_poly_len: 9, ..V7Parameters::EP1_DEFAULT };
    assert!(bad_final_poly.check().is_err());
    // Binary shape limit rejects 8-ary EP1 parameters.
    assert!(
      V7Parameters::EP1_DEFAULT.check_with_shape(ShapeLimits::BINARY).is_err()
    );
    // Strict P1-2.3 parity: `cpow == 0` on all presets and exact `q == 136` on EP-1.
    assert!(
      V7Parameters {
        commit_proof_of_work_bits: 1,
        ..V7Parameters::INNER_DEFAULT
      }
      .check()
      .is_err()
    );
    assert!(
      V7Parameters {
        commit_proof_of_work_bits: 16,
        ..V7Parameters::INNER_DEFAULT
      }
      .check()
      .is_err()
    );
    let inner_lb4 = V7Parameters {
      log_blowup: 4,
      num_queries: stark_key::security::V7_INNER_LB4_NUM_QUERIES,
      ..V7Parameters::INNER_DEFAULT
    };
    inner_lb4.check().unwrap();
    assert!(
      V7Parameters { commit_proof_of_work_bits: 1, ..inner_lb4 }
        .check()
        .is_err()
    );
    assert!(
      V7Parameters { num_queries: 137, ..V7Parameters::EP1_DEFAULT }
        .check()
        .is_err()
    );
    assert!(
      V7Parameters {
        commit_proof_of_work_bits: 1,
        ..V7Parameters::EP1_DEFAULT
      }
      .check()
      .is_err()
    );
  }

  #[test]
  fn v7_and_v7_zk_prove_and_verify_aiur_program_on_cpu() {
    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let record = program.execute("root", vec![3]).expect("execute");

    // 1. Protocol v7 (binary inner style, Stage-1 pinned)
    let params = V7Parameters {
      log_blowup: 3,
      num_queries: 16,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 8,
      max_log_arity: 1,
      log_final_poly_len: 0,
    };
    let backend =
      V7Backend::new_below_floor(&plan, params).expect("v7 backend");
    assert_ne!(backend.vk_digest_64(), [0u8; 64]);
    assert_eq!(backend.system().vk_digest, backend.vk_digest_64()[..32]);
    let v7_budget = backend.row_budget().expect("v7 row budget configured");
    assert!(v7_budget.rows <= u128::from(MAX_BATCH_ROWS));
    assert!(v7_budget.lookup_rows > 0);
    let w = backend.generate(&record, "root", &[3]).expect("witness");
    let proof = backend.prove("root", &[3], &[9], w).expect("v7 prove");
    backend.verify("root", &[3], &[9], &proof).expect("v7 verify");
    // Wrong output claim must fail verification.
    assert!(backend.verify("root", &[3], &[8], &proof).is_err());
    // Overly tight htensor cap must fail verification.
    assert!(
      backend.verify_with_htensor_cap("root", &[3], &[9], &proof, 1).is_err()
    );

    // 2. Protocol v7-zk (8-ary EP1 style, 256-bit salted BLAKE2b-512, W_R = 8)
    let params_zk = V7Parameters {
      log_blowup: 4,
      num_queries: 16,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 8,
      max_log_arity: 3,
      log_final_poly_len: 2,
    };
    let zk =
      V7ZkBackend::new_below_floor(&plan, params_zk).expect("v7-zk backend");
    assert_ne!(zk.vk_digest_64(), [0u8; 64]);
    assert_eq!(zk.system().vk_digest, zk.vk_digest_64()[..32]);
    assert_ne!(zk.vk_digest_64(), backend.vk_digest_64());
    let zk_budget = zk.row_budget().expect("v7-zk row budget configured");
    assert!(zk_budget.rows <= u128::from(MAX_BATCH_ROWS));
    assert!(zk_budget.lookup_rows > 0);
    let w_zk = zk.generate(&record, "root", &[3]).expect("zk witness");
    let proof_zk = zk.prove("root", &[3], &[9], w_zk).expect("v7-zk prove");
    zk.verify("root", &[3], &[9], &proof_zk).expect("v7-zk verify");
    assert!(zk.verify("root", &[3], &[8], &proof_zk).is_err());
    assert!(
      zk.verify_with_htensor_cap("root", &[3], &[9], &proof_zk, 1).is_err()
    );
  }

  fn fast_v7_params() -> V7Parameters {
    V7Parameters {
      log_blowup: 3,
      num_queries: 4,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 1,
      log_final_poly_len: 0,
    }
  }

  fn zero_residual_witness(
    system: &System<GoldilocksBlake2b512V7Config>,
    include_fixed_tables: bool,
  ) -> SystemWitness<Val> {
    let mut traces = Vec::with_capacity(system.circuits.len());
    let mut lookups = Vec::with_capacity(system.circuits.len());
    for (ci, circuit) in system.circuits.iter().enumerate() {
      let height = if ci == 0 {
        1
      } else if include_fixed_tables && circuit.preprocessed_height != 0 {
        circuit.preprocessed_height
      } else {
        0
      };
      traces.push(RowMajorMatrix::new(
        vec![Val::ZERO; height * circuit.main_width],
        circuit.main_width,
      ));
      let widths: Vec<usize> =
        circuit.graph.lookups.iter().map(|l| l.args.len()).collect();
      lookups
        .push(multi_stark::lookup::LookupValues::shape_only(height, &widths));
    }
    SystemWitness { traces, lookups }
  }

  /// ROM-free Aiur fixture (`leaf(x) = square(x)` with a fixed table and zero
  /// `<ROM:w>` circuits), safe for multi-shard batches with `messages = []`.
  fn rom_free_fixture()
  -> (crate::bytecode::CheckedProgram, crate::trace::TraceArtifact) {
    use serde_json::json;
    let f = || json!({"kind":"field"});
    let v = |i: usize| json!({"var":i});
    let k = |x: u64| json!({"const":x});
    let program: crate::Program = serde_json::from_value(json!({
      "version": 1,
      "modulus": Val::ORDER_U64,
      "enums": [],
      "functions": [
        {
          "name": "leaf",
          "params": [f()],
          "result": f(),
          "registers": 2,
          "code": [
            {"op": "call", "function": 1, "args": [0], "dest": [1]},
            {"op": "ret", "value": [1]}
          ]
        }
      ],
      "maps": [
        {"name": "square", "params": [f()], "result": f(), "input": 0, "output": 1}
      ],
      "tables": [
        {"name": "xs", "type": {"kind": "tuple", "items": [f()]}, "rows": [[2], [3], [4]]},
        {"name": "ys", "type": f(), "rows": [[4], [9], [16]]}
      ],
      "entries": [
        {"name": "leaf", "function": 0, "inputs": [f()], "output": f()}
      ]
    }))
    .unwrap();
    let artifact = crate::trace::tests::raw_artifact(json!({
      "version": 1,
      "modulus": Val::ORDER_U64,
      "functions": [
        {
          "name": "leaf",
          "chip": "leaf",
          "witnesses": 2,
          "inputs": [0],
          "output": [1],
          "steps": [
            {
              "guard": k(1),
              "action": {"op": "call", "name": "square", "args": [v(0)], "dest": [1]}
            }
          ],
          "writes": [
            {"column": 0, "source": 0, "guard": k(1)},
            {"column": 1, "source": 1, "guard": k(1)}
          ]
        }
      ],
      "chips": [
        {
          "name": "leaf",
          "width": 2,
          "inputs": [0],
          "output": [v(1)],
          "constraints": [],
          "memory": [],
          "sends": [
            {"channel": "square", "args": [v(0)], "result": [1], "enable": k(1)}
          ]
        }
      ]
    }));
    (program.check().unwrap(), artifact)
  }

  #[test]
  fn v7_verify_batch_roundtrip_and_rejects_wrong_claims() {
    // 1. ROM-free program: multi-shard batch verification is sound and enforces
    // exact claims, ordering, shard count, and htensor cap.
    let (program, artifact) = rom_free_fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let backend =
      V7Backend::new_below_floor(&plan, fast_v7_params()).expect("v7 backend");
    assert!(
      !batch::has_unsegmented_rom(&backend.system().circuits),
      "rom_free_fixture must have no unsegmented ROM circuits"
    );

    let rec1 = program.execute("leaf", vec![3]).expect("execute leaf(3)");
    let rec2 = program.execute("leaf", vec![2]).expect("execute leaf(2)");
    let w1 = backend.generate(&rec1, "leaf", &[3]).expect("witness 1");
    let w2 = backend.generate(&rec2, "leaf", &[2]).expect("witness 2");
    let c1 = backend.claim("leaf", &[3], &[9]).expect("claim 1");
    let c2 = backend.claim("leaf", &[2], &[4]).expect("claim 2");
    let wrong = backend.claim("leaf", &[3], &[8]).expect("wrong claim");

    let proof =
      backend.prove_batch(vec![(vec![c1.clone()], w1), (vec![c2.clone()], w2)]);

    // Positive: matching expected claims pass.
    backend
      .verify_batch(&[c1.clone(), c2.clone()], &proof)
      .expect("valid 2-shard v7 batch on ROM-free program");

    // Negative: wrong claim value, wrong order, or wrong count must fail.
    let err = backend
      .verify_batch(&[wrong, c2.clone()], &proof)
      .expect_err("wrong claim must be rejected");
    assert!(err.contains("claims mismatch"), "unexpected err: {err}");
    assert!(backend.verify_batch(&[c2.clone(), c1.clone()], &proof).is_err());
    assert!(backend.verify_batch(std::slice::from_ref(&c1), &proof).is_err());
    assert!(backend.verify_batch(&[], &proof).is_err());
    assert!(
      backend.verify_batch_with_htensor_cap(&[c1, c2], &proof, 1).is_err()
    );

    // 2. Program with unsegmented `<ROM:1>` (`fixture()`): single-shard batch
    // passes, while any multi-shard batch (even with honest witnesses) fails
    // closed.
    let (rom_program, rom_artifact) = fixture();
    let rom_plan =
      TracePlan::new(&rom_program, crate::trace::tests::activate(rom_artifact))
        .expect("rom trace plan");
    let rom_backend = V7Backend::new_below_floor(&rom_plan, fast_v7_params())
      .expect("rom v7 backend");
    assert!(batch::has_unsegmented_rom(&rom_backend.system().circuits));
    let r1 = rom_program.execute("root", vec![3]).expect("execute root(3)");
    let r2 = rom_program.execute("root", vec![2]).expect("execute root(2)");
    let rw1 = rom_backend.generate(&r1, "root", &[3]).expect("rom witness 1");
    let rw2 = rom_backend.generate(&r2, "root", &[2]).expect("rom witness 2");
    let rc1 = rom_backend.claim("root", &[3], &[9]).expect("rom claim 1");
    let rc2 = rom_backend.claim("root", &[2], &[4]).expect("rom claim 2");

    let single_proof =
      rom_backend.prove_batch(vec![(vec![rc1.clone()], rw1.clone())]);
    rom_backend
      .verify_batch(std::slice::from_ref(&rc1), &single_proof)
      .expect("1-shard v7 batch on unsegmented ROM must pass");

    let two_shard_proof = rom_backend
      .prove_batch(vec![(vec![rc1.clone()], rw1), (vec![rc2.clone()], rw2)]);
    let err = rom_backend
      .verify_batch(&[rc1, rc2], &two_shard_proof)
      .expect_err("2-shard v7 batch on unsegmented ROM must fail closed");
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "unexpected err: {err}"
    );
  }

  #[test]
  fn v7_verify_batch_rejects_two_shard_rom_equivocation_forgery() {
    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let backend =
      V7Backend::new_below_floor(&plan, fast_v7_params()).expect("v7 backend");
    assert!(
      batch::has_unsegmented_rom(&backend.system().circuits),
      "fixture V7Backend must contain an unsegmented <ROM:1> circuit"
    );
    let rom_ci = backend
      .system()
      .circuits
      .iter()
      .position(|c| {
        batch::circuit_rom_width(c).is_some()
          && batch::circuit_memseg_width(c).is_none()
      })
      .expect("unsegmented <ROM:1> circuit");

    // Honest execution: `root(3) = 9`.
    let rec = program.execute("root", vec![3]).expect("execute root(3)");
    assert_eq!(rec.output, vec![9]);
    let honest_witness =
      backend.generate(&rec, "root", &[3]).expect("honest witness");

    // Reconstruct redteam-beta's exact 2-shard ROM-equivocation forgery for
    // the false claim `root(3) = 999`:
    // - Shard 0 (`claims = [root(3) = 999]`): `root` row has `r3 = 999`,
    //   pushing `[ROM, 1, 0, 9]` and `[ROM, 1, 0, 999]`; `leaf` + `square`
    //   handle `(3, 9)`; `<ROM:1>` row 0 (`base_addr = 0`, `count_0 = 1`,
    //   `payload_0 = 9`) pulls `[ROM, 1, 0, 9]`. Residual = `+[ROM, 1, 0, 999]`.
    // - Shard 1 (`claims = []`): `root`/`leaf` inactive; `square` active with
    //   all counts = 0; `<ROM:1>` row 0 (`base_addr = 0`, `count_0 = 1`,
    //   `payload_0 = 999`) pulls `[ROM, 1, 0, 999]`. Residual = `-[ROM, 1, 0, 999]`.
    let forged_claim =
      backend.claim("root", &[3], &[999]).expect("forged claim");
    let mut shard0_traces = honest_witness.traces;
    assert_eq!(shard0_traces[0].values[3], Val::from_u64(9));
    shard0_traces[0].values[3] = Val::from_u64(999);
    assert_eq!(shard0_traces[rom_ci].values[0], Val::ZERO);
    assert_eq!(shard0_traces[rom_ci].values[1], Val::from_u64(2));
    assert_eq!(shard0_traces[rom_ci].values[2], Val::ONE);
    assert_eq!(shard0_traces[rom_ci].values[3], Val::from_u64(9));
    shard0_traces[rom_ci].values[1] = Val::ONE;
    let shard0_witness =
      SystemWitness::from_stage_1(shard0_traces, backend.system());

    let mut shard1_traces = Vec::with_capacity(backend.system().circuits.len());
    for (ci, circuit) in backend.system().circuits.iter().enumerate() {
      if ci == rom_ci {
        let mut row = Val::zero_vec(circuit.main_width);
        row[0] = Val::ZERO; // base_addr = 0
        row[1] = Val::ONE; // count_0 = 1
        row[2] = Val::ONE; // active_0 = 1
        row[3] = Val::from_u64(999); // forged payload_0 = 999
        shard1_traces.push(RowMajorMatrix::new(row, circuit.main_width));
      } else if circuit.preprocessed_height != 0 {
        shard1_traces.push(RowMajorMatrix::new(
          Val::zero_vec(circuit.preprocessed_height * circuit.main_width),
          circuit.main_width,
        ));
      } else {
        shard1_traces.push(RowMajorMatrix::new(vec![], circuit.main_width));
      }
    }
    let shard1_witness =
      SystemWitness::from_stage_1(shard1_traces, backend.system());

    let forged_proof = backend.system.prove_batch(
      &backend.key,
      vec![
        ShardInput {
          claims: vec![forged_claim.clone()],
          witness: shard0_witness,
        },
        ShardInput { claims: vec![], witness: shard1_witness },
      ],
      vec![],
    );

    // Confirm the forgery is cryptographically valid at the raw multi-stark
    // layer (passes AIR, FRI, Stage-1 pinning, and global LogUp balance).
    backend
      .system
      .verify_batch(&forged_proof)
      .expect("raw multi-stark accepts 2-shard ROM-equivocation forgery");

    // `V7Backend::verify_batch` MUST reject it fail-closed.
    let err = backend
      .verify_batch(&[forged_claim], &forged_proof)
      .expect_err("2-shard ROM-equivocation forgery must be rejected");
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "unexpected err: {err}"
    );
  }

  /// Regression test for Alpha-8 on Protocol v7: a `WideStage`-style
  /// preprocessed (`preprocessed_height > 0`) unsegmented `<ROM:1>` circuit
  /// with pull multiplicity `Node::Sub(Const(0), Var(0))` (`0 - mult`) and no
  /// `MEMSEG = 16` passes `validate_v7_preamble_with` on 1 shard and is
  /// rejected fail-closed on 2 shards.
  #[test]
  fn v7_preamble_rejects_multi_shard_on_wide_stage_preprocessed_sub_zero_rom() {
    use multi_stark::{expr::Expr, graph::Node, lookup::Lookup};

    let prep = RowMajorMatrix::new(
      vec![Val::ZERO, Val::ONE, Val::from_u64(2), Val::from_u64(3)],
      1,
    );
    let wide_rom = CircuitInputs {
      main_width: 2,
      preprocessed: Some(prep),
      constraints: vec![],
      lookups: vec![Lookup::push(
        Expr::constant(Val::ZERO) - Expr::main(0),
        vec![
          Expr::constant(Val::from_u64(ROM)),
          Expr::constant(Val::ONE),
          Expr::preprocessed(0),
          Expr::main(1),
        ],
      )],
      ..Default::default()
    };
    let params = fast_v7_params();
    let config =
      GoldilocksBlake2b512V7Config::new(params.commitment(), params.fri());
    let (mut system, key) = System::new(config, vec![wide_rom]);
    let rom_circuit = &system.circuits[0];
    assert_eq!(rom_circuit.preprocessed_height, 4);
    assert_eq!(batch::circuit_rom_width(rom_circuit), None);
    assert_eq!(batch::circuit_memseg_width(rom_circuit), None);
    assert!(batch::circuit_has_unsegmented_rom_pull(rom_circuit));
    assert!(batch::has_unsegmented_rom(&system.circuits));

    let w = SystemWitness::from_stage_1(
      vec![RowMajorMatrix::new(Val::zero_vec(4 * 2), 2)],
      &system,
    );
    let empty_claims: Vec<Vec<Val>> = vec![];

    // 1-shard proof passes `validate_v7_preamble_with`.
    let one_shard = system.prove_batch(
      &key,
      vec![ShardInput { claims: vec![], witness: w.clone() }],
      vec![],
    );
    validate_v7_preamble_with(
      &system,
      0,
      &empty_claims,
      &one_shard.preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect("1-shard WideStage unsegmented ROM must pass v7 preamble check");

    // 2-shard proof passes raw `system.verify_batch` but MUST fail closed in
    // `validate_v7_preamble_with`.
    let two_shard = system.prove_batch(
      &key,
      vec![
        ShardInput { claims: vec![], witness: w.clone() },
        ShardInput { claims: vec![], witness: w },
      ],
      vec![],
    );
    system
      .verify_batch(&two_shard)
      .expect("raw multi-stark accepts 2-shard WideStage ROM");
    let err = validate_v7_preamble_with(
      &system,
      0,
      &empty_claims,
      &two_shard.preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("2-shard WideStage unsegmented ROM must fail closed in v7");
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "unexpected err: {err}"
    );

    // Also test an explicit unfolded `Node::Sub(Const(0), Var(0))` graph node
    // (as in a deserialized key where `0 - mult` was not folded to `Neg`).
    {
      use multi_stark::graph::NodeId;
      let g = &mut system.circuits[0].graph;
      let var_id = match g.nodes[g.lookups[0].multiplicity.0 as usize] {
        Node::Neg(inner) => inner,
        other => panic!("expected Neg(var) from 0 - main(0), got {other:?}"),
      };
      let zero_id = NodeId(u32::try_from(g.nodes.len()).unwrap());
      g.nodes.push(Node::Const(Val::ZERO));
      let sub_id = NodeId(u32::try_from(g.nodes.len()).unwrap());
      g.nodes.push(Node::Sub(zero_id, var_id));
      g.lookups[0].multiplicity = sub_id;
    }
    assert!(matches!(
      system.circuits[0].graph.nodes
        [system.circuits[0].graph.lookups[0].multiplicity.0 as usize],
      Node::Sub(z, _) if matches!(system.circuits[0].graph.nodes[z.0 as usize], Node::Const(c) if c == Val::ZERO)
    ));
    assert_eq!(batch::circuit_rom_width(&system.circuits[0]), None);
    assert!(batch::circuit_has_unsegmented_rom_pull(&system.circuits[0]));
    validate_v7_preamble_with(
      &system,
      0,
      &empty_claims,
      &one_shard.preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect("1-shard unfolded Sub(0, mult) WideStage ROM must pass in v7");
    let err = validate_v7_preamble_with(
      &system,
      0,
      &empty_claims,
      &two_shard.preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("2-shard unfolded Sub(0, mult) WideStage ROM must fail in v7");
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "unexpected err: {err}"
    );
  }

  /// Regression test for Finding 17B in Protocol v7: `Periodic.Compact.circuit`
  /// and `SingleCircuit.pack` preprocessed circuits with `Main`-dependent
  /// lookup args are accepted on 1 shard and rejected on 2 shards, while a
  /// read-only fixed map table remains accepted on 2 shards.
  #[test]
  fn v7_periodic_compact_and_single_circuit_reject_multi_shard_while_fixed_map_passes()
   {
    use multi_stark::{
      batch::ShardInput,
      expr::Expr,
      lookup::Lookup,
      p3_field::PrimeCharacteristicRing,
      p3_matrix::dense::RowMajorMatrix,
      system::{CircuitInputs, System, SystemWitness},
    };

    let params = fast_v7_params();
    let empty_claims: Vec<Vec<Val>> = vec![];

    // 1. Periodic.Compact-style circuit (height = 8, Main arg in lookup).
    let mut compact_prep = Val::zero_vec(8 * 4);
    for row in 0..8usize {
      compact_prep[row * 4] = Val::ONE;
      compact_prep[row * 4 + 2] = Val::from_u64(ROM);
      compact_prep[row * 4 + 3] = Val::from_usize(row);
    }
    let compact_circuit = CircuitInputs {
      main_width: 2,
      preprocessed: Some(RowMajorMatrix::new(compact_prep, 4)),
      constraints: vec![],
      lookups: vec![Lookup::push(
        Expr::constant(Val::ZERO) - Expr::preprocessed(0) * Expr::main(0),
        vec![Expr::preprocessed(2), Expr::preprocessed(3), Expr::main(1)],
      )],
      ..Default::default()
    };
    let (compact_sys, compact_pk) = System::new(
      GoldilocksBlake2b512V7Config::new(params.commitment(), params.fri()),
      vec![compact_circuit],
    );
    assert!(batch::has_unsegmented_rom(&compact_sys.circuits));
    let cw = SystemWitness::from_stage_1(
      vec![RowMajorMatrix::new(Val::zero_vec(8 * 2), 2)],
      &compact_sys,
    );
    let compact_1 = compact_sys.prove_batch(
      &compact_pk,
      vec![ShardInput { claims: vec![], witness: cw.clone() }],
      vec![],
    );
    validate_v7_preamble_with(
      &compact_sys,
      0,
      &empty_claims,
      &compact_1.preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect("1-shard Periodic.Compact circuit must pass in v7");
    let compact_2 = compact_sys.prove_batch(
      &compact_pk,
      vec![
        ShardInput { claims: vec![], witness: cw.clone() },
        ShardInput { claims: vec![], witness: cw },
      ],
      vec![],
    );
    let err = validate_v7_preamble_with(
      &compact_sys,
      0,
      &empty_claims,
      &compact_2.preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("2-shard Periodic.Compact circuit must fail in v7");
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "unexpected err: {err}"
    );

    // 2. Read-only fixed map table (height = 256, args purely Const/Preprocessed)
    //    must still pass 2-shard v7 preamble validation.
    let mut table_prep = Vec::with_capacity(256 * 2);
    for row in 0..256usize {
      table_prep.push(Val::from_usize(row));
      table_prep.push(Val::from_usize((row * row) & 0xff));
    }
    let fixed_map = CircuitInputs {
      main_width: 1,
      preprocessed: Some(RowMajorMatrix::new(table_prep, 2)),
      constraints: vec![],
      lookups: vec![Lookup::pull(
        Expr::main(0),
        vec![
          Expr::constant(Val::from_u64(3)),
          Expr::preprocessed(0),
          Expr::preprocessed(1),
        ],
      )],
      ..Default::default()
    };
    let (table_sys, table_pk) = System::new(
      GoldilocksBlake2b512V7Config::new(params.commitment(), params.fri()),
      vec![fixed_map],
    );
    assert!(!batch::has_unsegmented_rom(&table_sys.circuits));
    let tw = SystemWitness::from_stage_1(
      vec![RowMajorMatrix::new(Val::zero_vec(256), 1)],
      &table_sys,
    );
    let table_2 = table_sys.prove_batch(
      &table_pk,
      vec![
        ShardInput { claims: vec![], witness: tw.clone() },
        ShardInput { claims: vec![], witness: tw },
      ],
      vec![],
    );
    validate_v7_preamble_with(
      &table_sys,
      0,
      &empty_claims,
      &table_2.preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect("2-shard read-only fixed map table must pass in v7");
  }

  #[test]
  fn v7_verify_batch_rejects_forged_messages_and_arbitrary_claims() {
    use multi_stark::batch::BatchMessage;

    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let backend =
      V7Backend::new_below_floor(&plan, fast_v7_params()).expect("v7 backend");

    // Construct a REAL cryptographically valid proof forging an arbitrary
    // false claim `root(3) = 999` by cancelling it with `messages = [(c, -1)]`
    // against a trivial 0-residual shard (Finding 6A PoC).
    let forged_claim =
      backend.claim("root", &[3], &[999]).expect("forged claim");
    let zero_witness = zero_residual_witness(backend.system(), true);
    let forged_proof = backend.system.prove_batch(
      &backend.key,
      vec![ShardInput {
        claims: vec![forged_claim.clone()],
        witness: zero_witness,
      }],
      vec![BatchMessage {
        args: forged_claim.clone(),
        multiplicity: -Val::ONE,
      }],
    );

    // Raw multi-stark accepts this forged proof because it leaves preamble
    // claims and messages to the caller.
    backend
      .system
      .verify_batch(&forged_proof)
      .expect("raw multi-stark accepts self-cancelling forged batch");

    // V7Backend::verify_batch MUST reject it even when expected claims match
    // `headers[0].claims`.
    let err = backend
      .verify_batch(std::slice::from_ref(&forged_claim), &forged_proof)
      .expect_err("forged messages = [(c, -1)] must be rejected");
    assert!(
      err.contains("unpaired memory boundaries")
        || err.contains("too many memory boundary messages")
        || err.contains("invalid memory boundary message"),
      "unexpected err: {err}"
    );

    // Paired forged messages `[(c, -1), (c, +1)]` must also be rejected.
    let zero_witness_2 = zero_residual_witness(backend.system(), true);
    let paired_forged = backend.system.prove_batch(
      &backend.key,
      vec![ShardInput { claims: vec![], witness: zero_witness_2 }],
      vec![
        BatchMessage { args: forged_claim.clone(), multiplicity: -Val::ONE },
        BatchMessage { args: forged_claim, multiplicity: Val::ONE },
      ],
    );
    backend
      .system
      .verify_batch(&paired_forged)
      .expect("raw multi-stark accepts paired cancelling messages");
    let err = backend
      .verify_batch(&[], &paired_forged)
      .expect_err("paired non-MEMSEG messages must be rejected");
    assert!(
      err.contains("too many memory boundary messages")
        || err.contains("invalid memory boundary message"),
      "unexpected err: {err}"
    );

    // Paired MEMSEG-shaped messages on a non-segmented v7 system (rom_widths
    // empty) must also be rejected.
    let mut memseg_preamble = forged_proof.preamble.clone();
    memseg_preamble.headers[0].claims.clear();
    memseg_preamble.messages = vec![
      BatchMessage {
        args: vec![Val::from_u64(MEMSEG), Val::from_u64(1), Val::ZERO],
        multiplicity: -Val::ONE,
      },
      BatchMessage {
        args: vec![Val::from_u64(MEMSEG), Val::from_u64(1), Val::ONE],
        multiplicity: Val::ONE,
      },
    ];
    let err = validate_v7_preamble_with(
      backend.system(),
      0,
      &Vec::<Vec<Val>>::new(),
      &memseg_preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("MEMSEG messages on non-segmented system must be rejected");
    assert!(
      err.contains("too many memory boundary messages"),
      "unexpected err: {err}"
    );
  }

  #[test]
  fn v7_preamble_rejects_invalid_memseg_intervals_on_segmented_system() {
    use multi_stark::{batch::BatchMessage, expr::Expr, lookup::Lookup};

    // Build a minimal v7 system containing a canonical scalar segmented
    // `<ROM:1>` circuit (`main_width = 4`, 1 ROM pull + 1 MEMSEG push +
    // 1 MEMSEG pull, matching `rom.rs:145-193`) to exercise strict MEMSEG
    // pair rules.
    let one_e = || Expr::constant(Val::ONE);
    let rom_input = CircuitInputs {
      main_width: 4, // [count, active, addr, payload_0]
      constraints: vec![
        Expr::main(1) * (Expr::main(1) - one_e()),
        Expr::main(0) * (one_e() - Expr::main(1)),
        Expr::IsTransition * Expr::main_next(1) * (Expr::main(1) - one_e()),
        Expr::IsTransition
          * Expr::main_next(1)
          * (Expr::main_next(2) - Expr::main(2) - one_e()),
      ],
      lookups: vec![
        Lookup::pull(
          Expr::main(0),
          vec![
            Expr::constant(Val::from_u64(ROM)),
            Expr::constant(Val::from_u64(1)),
            Expr::main(2),
            Expr::main(3),
          ],
        ),
        Lookup::push(
          Expr::main(1),
          vec![
            Expr::constant(Val::from_u64(MEMSEG)),
            Expr::constant(Val::from_u64(1)),
            Expr::main(2),
          ],
        ),
        Lookup::pull(
          Expr::main(1),
          vec![
            Expr::constant(Val::from_u64(MEMSEG)),
            Expr::constant(Val::from_u64(1)),
            Expr::main(2) + Expr::constant(Val::ONE),
          ],
        ),
      ],
      ..Default::default()
    };
    let params = fast_v7_params();
    let config =
      GoldilocksBlake2b512V7Config::new(params.commitment(), params.fri());
    let (system, key) = System::new(config, vec![rom_input]);
    let w = SystemWitness {
      traces: vec![RowMajorMatrix::new(vec![Val::ZERO; 4], 4)],
      lookups: vec![multi_stark::lookup::LookupValues::shape_only(
        1,
        &[4, 3, 3],
      )],
    };
    let base_proof = system.prove_batch(
      &key,
      vec![
        ShardInput { claims: vec![], witness: w.clone() },
        ShardInput { claims: vec![], witness: w },
      ],
      vec![],
    );
    let empty_claims: Vec<Vec<Val>> = vec![];

    let mk_pair = |width: u64, a: u64, b: u64| {
      [
        BatchMessage {
          args: vec![
            Val::from_u64(MEMSEG),
            Val::from_u64(width),
            Val::from_u64(a),
          ],
          multiplicity: -Val::ONE,
        },
        BatchMessage {
          args: vec![
            Val::from_u64(MEMSEG),
            Val::from_u64(width),
            Val::from_u64(b),
          ],
          multiplicity: Val::ONE,
        },
      ]
    };

    // Valid ordered, non-overlapping MEMSEG pairs pass preamble validation.
    let mut good = base_proof.preamble.clone();
    good.messages.extend(mk_pair(1, 0, 5));
    good.messages.extend(mk_pair(1, 5, 9));
    validate_v7_preamble_with(
      &system,
      0,
      &empty_claims,
      &good,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect("valid ordered non-overlapping MEMSEG pairs");

    // Overlapping intervals `[0, 5)` and `[4, 9)` rejected.
    let mut overlap = base_proof.preamble.clone();
    overlap.messages.extend(mk_pair(1, 0, 5));
    overlap.messages.extend(mk_pair(1, 4, 9));
    let err = validate_v7_preamble_with(
      &system,
      0,
      &empty_claims,
      &overlap,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("overlapping intervals must be rejected");
    assert!(err.contains("overlapping or unordered"), "unexpected err: {err}");

    // Empty / inverted interval `[5, 5)` rejected.
    let mut inverted = base_proof.preamble.clone();
    inverted.messages.extend(mk_pair(1, 5, 5));
    let err = validate_v7_preamble_with(
      &system,
      0,
      &empty_claims,
      &inverted,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("empty interval must be rejected");
    assert!(err.contains("empty or inverted"), "unexpected err: {err}");

    // Unknown ROM width `2` rejected.
    let mut bad_width = base_proof.preamble.clone();
    bad_width.messages.extend(mk_pair(2, 0, 5));
    let err = validate_v7_preamble_with(
      &system,
      0,
      &empty_claims,
      &bad_width,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("unknown ROM width must be rejected");
    assert!(err.contains("unknown ROM width"), "unexpected err: {err}");

    // Arbitrary non-MEMSEG message pair rejected.
    let mut forged = base_proof.preamble.clone();
    forged.messages.push(BatchMessage {
      args: vec![Val::from_u64(CALL), Val::from_u64(0), Val::from_u64(1)],
      multiplicity: -Val::ONE,
    });
    forged.messages.push(BatchMessage {
      args: vec![Val::from_u64(CALL), Val::from_u64(0), Val::from_u64(2)],
      multiplicity: Val::ONE,
    });
    let err = validate_v7_preamble_with(
      &system,
      0,
      &empty_claims,
      &forged,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("non-MEMSEG pair must be rejected");
    assert!(
      err.contains("invalid memory boundary message"),
      "unexpected err: {err}"
    );
  }

  #[test]
  fn v7_verify_batch_rejects_excessive_rows_shards_and_lookup_budget() {
    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let backend =
      V7Backend::new_below_floor(&plan, fast_v7_params()).expect("v7 backend");
    let record = program.execute("root", vec![3]).expect("execute");
    let w = backend.generate(&record, "root", &[3]).expect("witness");
    let claim = backend.claim("root", &[3], &[9]).expect("claim");
    let proof = backend.prove("root", &[3], &[9], w).expect("prove");

    // Build a segmented-ROM v7 backend for multi-shard row-bound checks so
    // `validate_v7_preamble_with` admits multi-shard preambles and exercises
    // the 2^39 unweighted and weighted row caps.
    let seg_backend =
      V7Backend::new_segmented_below_floor(&plan, fast_v7_params())
        .expect("segmented v7 backend");
    assert!(!batch::has_unsegmented_rom(&seg_backend.system().circuits));

    // 1. Under CDHZ25 (`MAX_V7_BATCH_SHARDS = 1_000`), 16385 shards are rejected
    // immediately by the shard cap before reaching `MAX_BATCH_ROWS` (2^39).
    let mut big_header = proof.preamble.headers[0].clone();
    big_header.claims.clear();
    // Set circuit 0 (function circuit, not fixed table) to max_log_degree = 25.
    assert_eq!(seg_backend.system().circuits[0].preprocessed_height, 0);
    assert!(big_header.active[0]);
    big_header.log_degrees[0] = 25;
    let over_rows_preamble = BatchPreamble {
      headers: vec![big_header.clone(); 16385],
      messages: vec![],
    };
    let empty_claims: Vec<Vec<Val>> = vec![];
    let err = validate_v7_preamble_with(
      seg_backend.system(),
      0,
      &empty_claims,
      &over_rows_preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("16385 shards must be rejected by CDHZ25 shard cap");
    assert!(
      err.contains("invalid batch shard count"),
      "unexpected err: {err}"
    );

    // 2. Exceeding CDHZ25 Fp^5 shard count (4097 > 4096) must be rejected.
    let mut small_header = proof.preamble.headers[0].clone();
    small_header.claims.clear();
    let over_shards_preamble = BatchPreamble {
      headers: vec![small_header; MAX_V7_BATCH_SHARDS + 1],
      messages: vec![],
    };
    let err = validate_v7_preamble_with(
      backend.system(),
      0,
      &empty_claims,
      &over_shards_preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("shard count 4097 > 4096 must be rejected on Fp^5");
    assert!(err.contains("invalid batch shard count"), "unexpected err: {err}");

    // 3. Zero shards must be rejected.
    let zero_shards_preamble =
      BatchPreamble { headers: vec![], messages: vec![] };
    let err = validate_v7_preamble_with(
      backend.system(),
      0,
      &empty_claims,
      &zero_shards_preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("0 shards must be rejected");
    assert!(err.contains("invalid batch shard count"), "unexpected err: {err}");

    // 4. Exceeding sharp v7 inner max_log_degree (26 > 25) must be rejected.
    let mut over_height_proof = proof.clone();
    over_height_proof.preamble.headers[0].log_degrees[0] = 26;
    let err = backend
      .verify_batch(std::slice::from_ref(&claim), &over_height_proof)
      .expect_err("log_degree > max_log_degree (25) must be rejected");
    assert!(err.contains("height cap"), "unexpected err: {err}");

    // 5. Also verify single-shard `V7Backend::verify` rejects exceeding row
    // cap / height cap.
    let err = backend
      .verify("root", &[3], &[9], &over_height_proof)
      .expect_err("single-shard verify must reject height > max_log_degree");
    assert!(err.contains("height cap"), "unexpected err: {err}");

    // 6. Weighted MAX_BATCH_ROWS (2^39): on fixture()'s segmented vectorized
    // `<ROM:1>` circuit (weight K = rom_lanes(1) > 1), a shard count whose
    // unweighted rows stay strictly below 2^39 while weighted rows exceed 2^39
    // must still be rejected.
    let rom_ci = seg_backend
      .system()
      .circuits
      .iter()
      .position(|c| batch::circuit_row_weight(c) > 1)
      .expect("fixture has a vectorized ROM circuit with weight > 1");
    let rom_weight =
      batch::circuit_row_weight(&seg_backend.system().circuits[rom_ci]);
    let rom_active_pos = proof.preamble.headers[0].active[..rom_ci]
      .iter()
      .filter(|&&on| on)
      .count();
    assert!(proof.preamble.headers[0].active[rom_ci]);
    let mut rom_header = proof.preamble.headers[0].clone();
    rom_header.claims.clear();
    rom_header.log_degrees[rom_active_pos] = 25;
    let shards_over_weighted = usize::try_from(
      (MAX_BATCH_ROWS / (u64::from(1u32 << 25) * rom_weight)) + 1,
    )
    .unwrap();
    // Unweighted rows are strictly below 2^39, but weighted rows exceed 2^39.
    assert!(
      (shards_over_weighted as u128) * (1u128 << 25)
        < u128::from(MAX_BATCH_ROWS)
    );
    let over_weighted_preamble = BatchPreamble {
      headers: vec![rom_header; shards_over_weighted],
      messages: vec![],
    };
    let err = validate_v7_preamble_with(
      seg_backend.system(),
      0,
      &empty_claims,
      &over_weighted_preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("weighted rows > MAX_BATCH_ROWS must be rejected");
    assert!(
      err.contains("batch rows exceed the row bound (2^39)"),
      "unexpected err: {err}"
    );

    // 7. LogUp field-characteristic lookup budget (>= Val::ORDER_U64) and v7
    // QROM-Q1 lookup-row budget must both be enforced within MAX_V7_BATCH_SHARDS (4,096).
    let params = fast_v7_params();
    let base_input = CircuitInputs {
      main_width: 2,
      constraints: vec![Expr::main(0) - Expr::main(0)],
      ..Default::default()
    };
    let (mut sys_field_cap, key_cap) = System::new(
      GoldilocksBlake2b512V7Config::new(params.commitment(), params.fri()),
      vec![base_input],
    );
    let w_cap = SystemWitness {
      traces: vec![RowMajorMatrix::new(vec![Val::ZERO; 2], 2)],
      lookups: vec![multi_stark::lookup::LookupValues::shape_only(1, &[])],
    };
    let cap_proof = sys_field_cap.prove_batch(
      &key_cap,
      vec![ShardInput { claims: vec![], witness: w_cap }],
      vec![],
    );
    let mut cap_header = cap_proof.preamble.headers[0].clone();
    cap_header.log_degrees[0] = 25; // 1000 * 2^25 ≈ 3.35e10 <= 2^39
    let cap_preamble =
      BatchPreamble { headers: vec![cap_header; MAX_V7_BATCH_SHARDS], messages: vec![] };
    // 7a. Exceeding LogUp field characteristic: 1000 * 2^25 * 2^30 ≈ 3.6e19 >= p.
    sys_field_cap.circuits[0].num_lookups = 1usize << 30;
    let err = validate_v7_preamble_with(
      &sys_field_cap,
      0,
      &empty_claims,
      &cap_preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("lookup budget >= Val::ORDER_U64 must be rejected");
    assert!(
      err.contains("lookup budget exceeds field"),
      "unexpected err: {err}"
    );
    // 7b. Below field characteristic, yet exceeding v7 QROM-Q1 lookup_rows
    // budget (`V7_ROUND_BUDGET / 6 - FIXED_ITEMS ≈ 7.2e16`):
    // 1000 * 2^25 * 2^24 ≈ 5.6e17 > 7.2e16, while 5.6e17 < p ≈ 1.84e19.
    sys_field_cap.circuits[0].num_lookups = 1usize << 24;
    let err = validate_v7_preamble_with(
      &sys_field_cap,
      0,
      &empty_claims,
      &cap_preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("lookup rows > v7 QROM-Q1 budget must be rejected");
    assert!(
      err.contains("exceeds the v7 key's row budget"),
      "unexpected err: {err}"
    );
  }

  #[test]
  fn v7_and_v7_zk_reject_inactive_fixed_table_and_height_mismatch() {
    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let backend =
      V7Backend::new_below_floor(&plan, fast_v7_params()).expect("v7 backend");

    // Locate the fixed table (`square`, preprocessed_height != 0).
    let fixed_ci = backend
      .system()
      .circuits
      .iter()
      .position(|c| c.preprocessed_height != 0)
      .expect("fixture has a preprocessed fixed table");

    // 1. Construct a REAL cryptographically valid V7BatchProof omitting the
    // fixed table (`active[fixed_ci] = false`).
    let no_fixed_witness = zero_residual_witness(backend.system(), false);
    let no_fixed_proof = backend.system.prove_batch(
      &backend.key,
      vec![ShardInput { claims: vec![], witness: no_fixed_witness }],
      vec![],
    );
    assert!(!no_fixed_proof.preamble.headers[0].active[fixed_ci]);
    // Raw multi-stark skips inactive fixed tables and accepts the proof.
    backend
      .system
      .verify_batch(&no_fixed_proof)
      .expect("raw multi-stark skips inactive fixed table");
    // V7Backend::verify_batch MUST reject it!
    let err = backend
      .verify_batch(&[], &no_fixed_proof)
      .expect_err("inactive fixed table must be rejected in verify_batch");
    assert!(err.contains("inactive fixed table"), "unexpected err: {err}");

    // 2. Single-shard V7Backend::verify must also reject an inactive fixed
    // table and a fixed-table height mismatch.
    let record = program.execute("root", vec![3]).expect("execute");
    let w = backend.generate(&record, "root", &[3]).expect("witness");
    let proof = backend.prove("root", &[3], &[9], w).expect("v7 prove");
    let fixed_active_pos = proof.preamble.headers[0].active[..fixed_ci]
      .iter()
      .filter(|&&on| on)
      .count();

    let mut inactive_proof = proof.clone();
    inactive_proof.preamble.headers[0].active[fixed_ci] = false;
    inactive_proof.preamble.headers[0].log_degrees.remove(fixed_active_pos);
    let err = backend
      .verify("root", &[3], &[9], &inactive_proof)
      .expect_err("inactive fixed table must be rejected in v7 verify");
    assert!(err.contains("inactive fixed table"), "unexpected err: {err}");

    let mut mismatch_proof = proof;
    mismatch_proof.preamble.headers[0].log_degrees[fixed_active_pos] += 1;
    let err = backend
      .verify("root", &[3], &[9], &mismatch_proof)
      .expect_err("fixed table height mismatch must be rejected in v7 verify");
    assert!(
      err.contains("fixed table height mismatch"),
      "unexpected err: {err}"
    );

    // 3. V7ZkBackend::verify must likewise reject inactive fixed tables and
    // fixed-table height mismatches, as well as log_degree < min_log_degree.
    let params_zk = V7Parameters {
      log_blowup: 4,
      num_queries: 4,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 3,
      log_final_poly_len: 2,
    };
    let zk =
      V7ZkBackend::new_below_floor(&plan, params_zk).expect("v7-zk backend");
    let zk_fixed_ci = zk
      .system()
      .circuits
      .iter()
      .position(|c| c.preprocessed_height != 0)
      .expect("fixture has a preprocessed fixed table");
    let w_zk = zk.generate(&record, "root", &[3]).expect("zk witness");
    let proof_zk = zk.prove("root", &[3], &[9], w_zk).expect("v7-zk prove");
    let zk_fixed_pos = proof_zk.preamble.headers[0].active[..zk_fixed_ci]
      .iter()
      .filter(|&&on| on)
      .count();

    let mut zk_inactive = proof_zk.clone();
    zk_inactive.preamble.headers[0].active[zk_fixed_ci] = false;
    zk_inactive.preamble.headers[0].log_degrees.remove(zk_fixed_pos);
    let err = zk
      .verify("root", &[3], &[9], &zk_inactive)
      .expect_err("inactive fixed table must be rejected in v7-zk verify");
    assert!(err.contains("inactive fixed table"), "unexpected err: {err}");

    let mut zk_mismatch = proof_zk.clone();
    zk_mismatch.preamble.headers[0].log_degrees[zk_fixed_pos] += 1;
    let err = zk
      .verify("root", &[3], &[9], &zk_mismatch)
      .expect_err("fixed table height mismatch must be rejected in v7-zk");
    assert!(
      err.contains("fixed table height mismatch"),
      "unexpected err: {err}"
    );

    let mut zk_too_small = proof_zk;
    assert!(zk.min_log_degree() > 0);
    zk_too_small.preamble.headers[0].log_degrees[0] = 0;
    let err = zk
      .verify("root", &[3], &[9], &zk_too_small)
      .expect_err("log_degree < min_log_degree must be rejected in v7-zk");
    assert!(err.contains("below minimum"), "unexpected err: {err}");
  }

  #[test]
  fn v7_build_rejects_invalid_degrees_and_bad_inputs_without_panicking() {
    use multi_stark::expr::Expr;

    // Degree 4 exceeds transparent v7 blowup=2 (max degree 3) and v7-zk (max 2).
    let x = Expr::main(0);
    let deg4 = x.clone() * x.clone() * x.clone() * x.clone();
    let deg3 = x.clone() * x.clone() * x;
    let high_deg_input = CircuitInputs {
      main_width: 1,
      constraints: vec![deg4],
      ..Default::default()
    };
    let names = vec!["high_deg".to_string()];
    let err =
      check_v7_inputs_before_system_new(&[high_deg_input], &names, 1, false, 0)
        .expect_err("degree 4 at log_blowup=1 must error cleanly");
    assert!(err.contains("constraint degree 4"), "unexpected err: {err}");

    // Degree 3 is accepted by transparent v7 at log_blowup=1, rejected by v7-zk.
    let deg3_input = CircuitInputs {
      main_width: 1,
      constraints: vec![deg3],
      ..Default::default()
    };
    check_v7_inputs_before_system_new(
      std::slice::from_ref(&deg3_input),
      &names,
      1,
      false,
      0,
    )
    .expect("degree 3 fits transparent log_blowup=1");
    let err =
      check_v7_inputs_before_system_new(&[deg3_input], &names, 1, true, 0)
        .expect_err("degree 3 exceeds v7-zk log_blowup=1 (max degree 2)");
    assert!(err.contains("v7-zk constraint degree 3"), "unexpected err: {err}");

    // Zero main_width rejected cleanly.
    let zero_w = CircuitInputs { main_width: 0, ..Default::default() };
    let err = check_v7_inputs_before_system_new(&[zero_w], &names, 3, false, 0)
      .expect_err("zero main_width must error cleanly");
    assert!(err.contains("zero main_width"), "unexpected err: {err}");

    // Bad below-floor parameters rejected cleanly without panicking.
    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    assert!(
      V7Backend::new_below_floor(
        &plan,
        V7Parameters { max_log_arity: 0, ..fast_v7_params() },
      )
      .is_err()
    );
    assert!(
      V7ZkBackend::new_below_floor(
        &plan,
        V7Parameters { num_queries: 1 << 28, ..fast_v7_params() },
      )
      .is_err()
    );
  }

  /// Regression test for Finding 15A: `v7_zeta_degree` and `check_v7_admission`
  /// match `CertiFri.Stark.AdmissibleZk` verbatim (`dcol = 2*N`, `dmask = 2*N`,
  /// `2 * qd_zk`, and `coset_bound = 8 * (circuits.len() + 1) * 2^(ld + 1 + lb)`),
  /// rejecting adversarial ZK circuits that passed the old undercounted formula.
  #[test]
  fn v7_zk_admission_matches_admissible_zk_and_rejects_undercounted_circuits() {
    use multi_stark::{
      expr::{ColRef, RowOffset, Source},
      graph::{ConstraintGraph, NodeId},
    };

    let make_circuit =
      |nodes: Vec<Node<Val>>,
       lookup_group_size: usize,
       max_constraint_degree: usize| Circuit {
        preprocessed: None,
        preprocessed_width: 0,
        preprocessed_height: 0,
        main_width: 1,
        stage_2_width: EXTENSION_DEGREE_V7,
        num_publics: 0,
        num_lookups: 0,
        lookup_group_size,
        constraint_count: 0,
        max_constraint_degree,
        graph: ConstraintGraph {
          degrees: vec![0; nodes.len()],
          nodes,
          zeros: vec![],
          lookups: vec![],
          lookup_prefix_len: 0,
          max_constraint_degree: u32::try_from(max_constraint_degree)
            .unwrap_or(u32::MAX),
        },
      };

    // Helper implementing the old (undercounted) ZK formula for contrast.
    let old_zk_bound =
      |circuits: &[Circuit<Val>], ld: usize, lb: usize| -> u128 {
        let n = v7_pow2(ld);
        let z = circuits
          .iter()
          .map(|c| {
            let factors = v7_as_u128(c.lookup_group_size.max(1)) + 1;
            let node = v7_max_node_deg(n, n - 1, &c.graph.nodes);
            let folded = factors * node.max(n.max(n - 1));
            let qd = v7_as_u128(c.quotient_degree_for(true));
            folded.max(n * qd + n)
          })
          .max()
          .unwrap_or(0);
        let coset = 8u128 * v7_as_u128(circuits.len()) * v7_pow2(ld + 1 + lb);
        V7_MAX_LIST_SIZE * z + coset
      };

    // 1. Exact numeric parity with `AdmissibleZk.lean:37-55`:
    //    - `dmask = 2*n` -> `n - 1 + dmask = 3*n - 1`
    //    - `2 * qd_zk` + `dcol = 2*n`
    //    - `coset_bound` uses `circuits.len() + 1`
    let trivial = make_circuit(vec![Node::Const(Val::ZERO)], 1, 1);
    assert_eq!(v7_zeta_degree(&trivial, 16, false), 32);
    // ZK: factors=2, dcol=32, dmask=32, dsel=15 -> boundary=47, folded=94;
    // q_term = 16 * (2 * 1) + 32 = 64 -> max(94, 64) = 94.
    assert_eq!(v7_zeta_degree(&trivial, 16, true), 94);
    let q8 = make_circuit(vec![Node::Const(Val::ZERO)], 1, 8);
    // ZK: q_term = 16 * (2 * 8) + 32 = 288 > folded = 94.
    assert_eq!(v7_zeta_degree(&q8, 16, true), 288);
    assert_eq!(v7_coset_bound(1, 22, 4, false), 8 * (1u128 << 26));
    assert_eq!(v7_coset_bound(1, 22, 4, true), 8 * 2 * (1u128 << 27));

    // 2. Adversarial ZK circuit via `dcol = 2*N` (31 repeated squarings of a
    //    column variable at `max_log_degree = 22, log_blowup = 4`):
    //    old formula: 14 * (2 * 2^31 * 2^22) + 2^30 = 2.522e17 <= V7_ROUND_BUDGET (PASSED!)
    //    new formula: 14 * (2 * 2^31 * 2^23) + 2^31 = 5.044e17 >  V7_ROUND_BUDGET (REJECTED!)
    let mut sq_nodes = vec![Node::Var(ColRef {
      source: Source::Main,
      index: 0,
      offset: RowOffset::Current,
    })];
    for k in 0..31u32 {
      sq_nodes.push(Node::Mul(NodeId(k), NodeId(k)));
    }
    let adv_dcol = make_circuit(sq_nodes, 1, 1);
    assert!(
      old_zk_bound(std::slice::from_ref(&adv_dcol), 22, 4) <= V7_ROUND_BUDGET,
      "old undercounted formula would have admitted adv_dcol"
    );
    let err = check_v7_admission(&[adv_dcol], &[None], 22, 4, true, true)
      .expect_err("adversarial ZK dcol circuit must be rejected");
    assert!(err.contains("zeta/coset degree bound"), "unexpected err: {err}");

    // 3. Adversarial ZK circuit driven purely by the lookup-boundary-mask
    //    `dmask = 2*N` (`3*N - 1` vs `N`):
    let adv_dmask =
      make_circuit(vec![Node::Const(Val::ZERO)], 2_500_000_000, 1);
    assert!(
      old_zk_bound(std::slice::from_ref(&adv_dmask), 22, 4) <= V7_ROUND_BUDGET,
      "old undercounted formula would have admitted adv_dmask"
    );
    let err = check_v7_admission(&[adv_dmask], &[None], 22, 4, true, true)
      .expect_err("adversarial ZK dmask circuit must be rejected");
    assert!(err.contains("zeta/coset degree bound"), "unexpected err: {err}");

    // 4. Adversarial ZK circuit driven purely by the `2 * qd_zk` quotient-slice
    //    multiplier (`qd_zk = 2^32` at `N = 2^22`):
    let adv_qd = make_circuit(vec![Node::Const(Val::ZERO)], 1, 1usize << 32);
    assert!(
      old_zk_bound(std::slice::from_ref(&adv_qd), 22, 4) <= V7_ROUND_BUDGET,
      "old undercounted formula would have admitted adv_qd"
    );
    let err = check_v7_admission(&[adv_qd], &[None], 22, 4, true, true)
      .expect_err("adversarial ZK 2*qd_zk circuit must be rejected");
    assert!(err.contains("zeta/coset degree bound"), "unexpected err: {err}");
  }

  /// Regression test for Finding 15B: sharp QROM-Q1 `max_log_degree` caps
  /// (`<= 25/24` inner `lb=3`, `<= 23/22` EP1 `lb=4`) and CertiFRI's linear
  /// `(kCol + kOpen) * 2^H` tensor-PCS budget (`<= 2^33` inner / `<= 2^32` EP1)
  /// are enforced across `check_v7_admission`, `V7Backend`, and `V7ZkBackend`.
  #[test]
  fn v7_rejects_over_cap_log_degree_and_linear_tensor_budget() {
    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let record = program.execute("root", vec![3]).expect("execute");

    // 1. Inner (lb=3): transparent cap 25, ZK cap 24.
    let inner_params = fast_v7_params();
    let inner_v7 =
      V7Backend::new_below_floor(&plan, inner_params).expect("inner v7");
    assert_eq!(inner_v7.max_log_degree(), 25);
    let inner_w = inner_v7.generate(&record, "root", &[3]).expect("witness");
    let inner_claim = inner_v7.claim("root", &[3], &[9]).expect("claim");
    let inner_proof =
      inner_v7.prove("root", &[3], &[9], inner_w).expect("prove");
    inner_v7.verify("root", &[3], &[9], &inner_proof).expect("honest inner v7");

    // `ld = 26` (`H = 29`) must be rejected even if caller passes `u128::MAX`.
    let mut inner_ld26 = inner_proof.clone();
    inner_ld26.preamble.headers[0].log_degrees[0] = 26;
    let err = inner_v7
      .verify_with_htensor_cap("root", &[3], &[9], &inner_ld26, u128::MAX)
      .expect_err("inner v7 ld=26 (H=29) must be rejected");
    assert!(err.contains("height cap"), "unexpected err: {err}");
    let err = inner_v7
      .verify_batch_with_htensor_cap(
        std::slice::from_ref(&inner_claim),
        &inner_ld26,
        u128::MAX,
      )
      .expect_err("inner v7 batch ld=26 must be rejected");
    assert!(err.contains("height cap"), "unexpected err: {err}");
    assert!(
      check_v7_admission(
        &inner_v7.system().circuits,
        &inner_v7.system().preprocessed_indices,
        26,
        3,
        false,
        true,
      )
      .is_err()
    );
    check_v7_admission(
      &inner_v7.system().circuits,
      &inner_v7.system().preprocessed_indices,
      25,
      3,
      false,
      true,
    )
    .expect("inner v7 max_log_degree=25 is admitted");

    // 2. EP1 (lb=4): transparent cap 23, ZK cap 22.
    let ep1_params = V7Parameters {
      log_blowup: 4,
      num_queries: 4,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 3,
      log_final_poly_len: 2,
    };
    let ep1_v7 = V7Backend::new_below_floor(&plan, ep1_params).expect("ep1 v7");
    assert_eq!(ep1_v7.max_log_degree(), 23);
    let ep1_w = ep1_v7.generate(&record, "root", &[3]).expect("ep1 witness");
    let ep1_proof = ep1_v7.prove("root", &[3], &[9], ep1_w).expect("ep1 prove");
    ep1_v7.verify("root", &[3], &[9], &ep1_proof).expect("honest ep1 v7");
    let mut ep1_ld24 = ep1_proof;
    ep1_ld24.preamble.headers[0].log_degrees[0] = 24;
    let err = ep1_v7
      .verify("root", &[3], &[9], &ep1_ld24)
      .expect_err("EP1 v7 ld=24 (H=28) must be rejected");
    assert!(err.contains("height cap"), "unexpected err: {err}");
    assert!(
      check_v7_admission(
        &ep1_v7.system().circuits,
        &ep1_v7.system().preprocessed_indices,
        24,
        4,
        false,
        true,
      )
      .is_err()
    );
    check_v7_admission(
      &ep1_v7.system().circuits,
      &ep1_v7.system().preprocessed_indices,
      23,
      4,
      false,
      true,
    )
    .expect("EP1 v7 max_log_degree=23 is admitted");

    // 3. ZK EP1 (lb=4, cap 22) & ZK inner (lb=3, cap 24).
    let ep1_zk =
      V7ZkBackend::new_below_floor(&plan, ep1_params).expect("ep1 v7-zk");
    assert_eq!(ep1_zk.max_log_degree(), 22);
    let ep1_zk_w = ep1_zk.generate(&record, "root", &[3]).expect("zk witness");
    let ep1_zk_proof =
      ep1_zk.prove("root", &[3], &[9], ep1_zk_w).expect("zk prove");
    ep1_zk.verify("root", &[3], &[9], &ep1_zk_proof).expect("honest ep1 v7-zk");
    let mut ep1_zk_ld23 = ep1_zk_proof;
    ep1_zk_ld23.preamble.headers[0].log_degrees[0] = 23;
    let err = ep1_zk
      .verify("root", &[3], &[9], &ep1_zk_ld23)
      .expect_err("EP1 v7-zk ld=23 (H=28) must be rejected");
    assert!(err.contains("height cap"), "unexpected err: {err}");
    assert!(
      check_v7_admission(
        &ep1_zk.system().circuits,
        &ep1_zk.system().preprocessed_indices,
        23,
        4,
        true,
        true,
      )
      .is_err()
    );

    let inner_zk =
      V7ZkBackend::new_below_floor(&plan, inner_params).expect("inner v7-zk");
    assert_eq!(inner_zk.max_log_degree(), 24);
    assert!(
      check_v7_admission(
        &inner_zk.system().circuits,
        &inner_zk.system().preprocessed_indices,
        25,
        3,
        true,
        true,
      )
      .is_err()
    );

    // 4. Direct linear tensor-PCS budget check `(kCol + kOpen) * 2^H > cap` on
    //    real v7 systems at `H = 29` (inner, cap `2^33`) and `H = 28` (EP1, cap `2^32`).
    let wide_input = CircuitInputs {
      main_width: 1 << 14, // k_col >= 14, plus k_open >= 3 -> K >= 17
      constraints: vec![Expr::main(0) - Expr::main(0)],
      ..Default::default()
    };
    let (wide_inner_sys, _) = System::new(
      GoldilocksBlake2b512V7Config::new(
        inner_params.commitment(),
        inner_params.fri(),
      ),
      vec![wide_input.clone()],
    );
    let err = check_v7_shard_linear_tensor_cap(
      &wide_inner_sys,
      &[true],
      &[26],
      3,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err("inner K>=17 at H=29 exceeds 2^33 linear tensor-PCS budget");
    assert!(err.contains("v7 linear tensor-PCS cap"), "unexpected err: {err}");
    check_v7_shard_linear_tensor_cap(
      &wide_inner_sys,
      &[true],
      &[25],
      3,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect("inner K<=32 at H=28 fits 2^33 linear tensor-PCS budget");

    let (wide_ep1_sys, _) = System::new(
      GoldilocksBlake2b512V7Config::new(
        ep1_params.commitment(),
        ep1_params.fri(),
      ),
      vec![wide_input],
    );
    let err = check_v7_shard_linear_tensor_cap(
      &wide_ep1_sys,
      &[true],
      &[24],
      4,
      V7_EP1_LINEAR_TENSOR_CAP,
    )
    .expect_err("EP1 K>=17 at H=28 exceeds 2^32 linear tensor-PCS budget");
    assert!(err.contains("v7 linear tensor-PCS cap"), "unexpected err: {err}");
    check_v7_shard_linear_tensor_cap(
      &wide_ep1_sys,
      &[true],
      &[23],
      4,
      V7_EP1_LINEAR_TENSOR_CAP,
    )
    .expect("EP1 K<=32 at H=27 fits 2^32 linear tensor-PCS budget");
  }

  /// Regression test for Findings 30 & 31 on Protocol `v7`:
  /// - `check_v7_admission` enforces exact `constraintsPlainOk` (rejecting
  ///   both `Public(_)` inside `zeros` and unused `Public(_)`/`Stage2` before
  ///   a plain zero root);
  /// - `validate_v7_preamble_with` rejects a 2-shard unsegmented ROM spoofed
  ///   with an inert `Lookup { mult = Const(0), args = [Const(16), Const(1), Const(0)] }`.
  #[test]
  fn v7_enforces_constraints_plain_ok_and_rejects_memseg_spoof() {
    use multi_stark::{
      expr::{ColRef, Expr, RowOffset, Source},
      graph::{ConstraintGraph, NodeId},
      lookup::Lookup,
    };

    let make_circ =
      |nodes: Vec<Node<Val>>, degrees: Vec<u32>, zeros: Vec<NodeId>| {
        let user_max =
          zeros.iter().map(|z| degrees[z.index()]).max().unwrap_or(0);
        Circuit {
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
          stage_2_width: 5,
          num_publics: 20,
          lookup_group_size: 1,
          constraint_count: zeros.len() + 5,
          max_constraint_degree: usize::try_from(user_max).unwrap().max(1),
        }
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

    // Public(0) directly in zeros -> rejected.
    let err = check_v7_admission(
      &[make_circ(vec![Node::Public(0)], vec![0], vec![NodeId(0)])],
      &[None],
      25,
      3,
      false,
      true,
    )
    .expect_err("v7 must reject Public(0) in zeros");
    assert!(err.contains("constraintsPlainOk"), "{err}");

    // Unused Public(0) before plain zero root -> rejected.
    let err = check_v7_admission(
      &[make_circ(vec![Node::Public(0), main0], vec![0, 1], vec![NodeId(1)])],
      &[None],
      25,
      3,
      false,
      true,
    )
    .expect_err("v7 must reject unused Public(0) before zeros");
    assert!(err.contains("constraintsPlainOk"), "{err}");

    // Unused Stage2(0) before plain zero root -> rejected.
    let err = check_v7_admission(
      &[make_circ(vec![stage2_0, main0], vec![1, 1], vec![NodeId(1)])],
      &[None],
      25,
      3,
      false,
      true,
    )
    .expect_err("v7 must reject unused Stage2(0) before zeros");
    assert!(err.contains("constraintsPlainOk"), "{err}");

    // Positive control: plain zero root before trailing Public(0) -> accepted.
    check_v7_admission(
      &[make_circ(vec![main0, Node::Public(0)], vec![1, 0], vec![NodeId(0)])],
      &[None],
      25,
      3,
      false,
      true,
    )
    .expect("v7 must accept plain zero before trailing Public(0)");

    // Finding 31 spoof on v7: unsegmented `<ROM:1>` + inert `MEMSEG = 16`
    // lookup MUST be rejected on 2 shards.
    let spoof_rom = CircuitInputs {
      main_width: 4,
      constraints: vec![],
      lookups: vec![
        Lookup::pull(
          Expr::main(0),
          vec![
            Expr::constant(Val::from_u64(ROM)),
            Expr::constant(Val::ONE),
            Expr::main(2),
            Expr::main(3),
          ],
        ),
        Lookup::push(
          Expr::constant(Val::ZERO),
          vec![
            Expr::constant(Val::from_u64(MEMSEG)),
            Expr::constant(Val::ONE),
            Expr::constant(Val::ZERO),
          ],
        ),
      ],
      ..Default::default()
    };
    let params = fast_v7_params();
    let config =
      GoldilocksBlake2b512V7Config::new(params.commitment(), params.fri());
    let (sys, key) = System::new(config, vec![spoof_rom]);
    assert!(batch::has_unsegmented_rom(&sys.circuits));
    let w = SystemWitness {
      traces: vec![RowMajorMatrix::new(vec![Val::ZERO; 4], 4)],
      lookups: vec![multi_stark::lookup::LookupValues::shape_only(1, &[4, 3])],
    };
    let two_shard = sys.prove_batch(
      &key,
      vec![
        ShardInput { claims: vec![], witness: w.clone() },
        ShardInput { claims: vec![], witness: w },
      ],
      vec![],
    );
    let empty_claims: Vec<Vec<Val>> = vec![];
    let err = validate_v7_preamble_with(
      &sys,
      0,
      &empty_claims,
      &two_shard.preamble,
      false,
      V7_INNER_LINEAR_TENSOR_CAP,
    )
    .expect_err(
      "v7 must reject 2-shard unsegmented ROM spoofed with inert MEMSEG",
    );
    assert!(
      err.contains("unsegmented ROM circuit requires a single-shard batch"),
      "{err}"
    );
  }

  #[test]
  fn v7_device_guards_and_zk_seed_floor_and_canonical_decode() {
    V7Parameters::INNER_LB4_DEFAULT.check().unwrap();
    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let record = program.execute("root", vec![3]).expect("execute");

    // Negative CUDA device rejected on both V7 and V7Zk.
    assert!(
      V7Backend::new_on_device(&plan, V7Parameters::INNER_DEFAULT, Some(-1))
        .is_err()
    );
    assert!(
      V7ZkBackend::new_on_device(&plan, V7Parameters::INNER_DEFAULT, Some(-1))
        .is_err()
    );
    #[cfg(not(feature = "cuda"))]
    {
      assert!(
        V7Backend::new_on_device(&plan, V7Parameters::INNER_DEFAULT, Some(0))
          .is_err()
      );
      assert!(
        V7ZkBackend::new_on_device(&plan, V7Parameters::INNER_DEFAULT, Some(0))
          .is_err()
      );
    }

    // Verification constructors default to CPU (`device() == None`).
    let v7_ver =
      V7Backend::for_verification(&plan, V7Parameters::INNER_DEFAULT)
        .expect("v7 for_verification");
    assert_eq!(v7_ver.device(), None);
    let v7zk_ver =
      V7ZkBackend::for_verification(&plan, V7Parameters::INNER_DEFAULT)
        .expect("v7-zk for_verification");
    assert_eq!(v7zk_ver.device(), None);

    // `prove_with_seed` rejects `< 32`-byte seeds and accepts `>= 32`-byte
    // seeds, roundtripping cleanly through `decode_v7_zk_batch_proof`.
    let params = fast_v7_params();
    let v7 = V7Backend::new_below_floor(&plan, params).expect("v7");
    let w7 = v7.generate(&record, "root", &[3]).expect("w7");
    let p7 = v7.prove("root", &[3], &[9], w7).expect("p7");
    let b7 = p7.to_bytes().expect("p7 bytes");
    let d7 = decode_v7_batch_proof(&b7).expect("decode v7");
    assert_eq!(d7.to_bytes().expect("re-encode v7"), b7);
    v7.verify("root", &[3], &[9], &d7).expect("verify decoded v7");

    let v7zk = V7ZkBackend::new_below_floor(&plan, params).expect("v7zk");
    let w_short = v7zk.generate(&record, "root", &[3]).expect("w_short");
    let err = v7zk
      .prove_with_seed("root", &[3], &[9], w_short, &[0x11u8; 31])
      .err()
      .expect("31-byte zk_seed must be rejected");
    assert!(err.contains("seed too short"), "{err}");

    let w_ok = v7zk.generate(&record, "root", &[3]).expect("w_ok");
    let p7zk = v7zk
      .prove_with_seed("root", &[3], &[9], w_ok, &[0xABu8; 32])
      .expect("32-byte zk_seed accepted");
    let b7zk = p7zk.to_bytes().expect("p7zk bytes");
    let d7zk = decode_v7_zk_batch_proof(&b7zk).expect("decode v7-zk");
    assert_eq!(d7zk.to_bytes().expect("re-encode v7-zk"), b7zk);
    v7zk.verify("root", &[3], &[9], &d7zk).expect("verify decoded v7-zk");
  }
}

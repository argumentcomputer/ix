//! Detection, metadata extraction, and fail-closed verification for fixed-`kind=0`
//! `IxVM` verifying-key aggregation programs compiled by `MultiStark.FixedIxvmKey`
//! (`stark-export export-trace --aggregate --ixvm-vk <vk>`).
//!
//! A fixed-`IxVM`-VK aggregation artifact preserves the exact `MultiStark::ix_aggr`
//! 16-word `allowed_digest || claim_digest` ABI while baking the `kind = 0` (`IxVM`)
//! verifying key into six static `FixedIxvmKey::key_*` lookup tables and asserting
//! `ixvm_vk_digest == DIGEST_0..7` in-circuit (`FixedIxvmKey::assert_vk_digest`).
//! `kind = 1` (`ix_aggr` internal nodes) and Shape 17 (`aggr_dynamic_link`) still
//! verify their verifying keys dynamically via `SystemDeserialize` / `StarkVerifier`.
//!
//! Nothing here weakens circuit soundness (0 TCB): in-circuit assertions still
//! enforce `DIGEST_0..7` and every table-backed constraint/lookup check, while
//! out-of-circuit detection lets `Formal`, `ix-prover`, and the CLI:
//! 1. Fail closed immediately if an `aggr` artifact pins a different `IxVM` VK than
//!    the loaded `IxVM` system (or pinned `tools/formal-aiur.keys` digest), and
//! 2. Omit the unused IO channel 1 key 0 (`IxVM` VK bytes) stream on `kind = 0`
//!    children while keeping channel 1 key 1 (`aggr` VK bytes) for `kind = 1`.

use std::collections::{HashMap, HashSet};

use aiur::bytecode::{Instruction, Program, Table};

const FIXED_IXVM_PREFIX: &str = "FixedIxvmKey::";
const FIXED_IXVM_V7_PREFIX: &str = "FixedIxvmKeyV7::";
const VERIFY_CHILD_FIXED: &str = "Aggregation::aggr_verify_child_fixed";
const VERIFY_CHILD_FIXED_V7: &str = "AggregationV7::aggr_verify_child_fixed";

const MAP_NODE_SUFFIX: &str = "key_node";
const MAP_ID_SUFFIX: &str = "key_id";
const MAP_LOOKUP_SUFFIX: &str = "key_lookup";
const MAP_CIRCUIT_SUFFIX: &str = "key_circuit";
const MAP_TLIMB_SUFFIX: &str = "key_tlimb";
const MAP_PREP_CAP_SUFFIX: &str = "key_prep_cap";

/// All three Protocol `v6` `Aggregation` functions into which
/// `FixedIxvmKey::assert_vk_digest` is inlined by `MultiStark.FixedIxvmKey`.
const ASSERT_VK_DIGEST_CALLERS_V6: [&str; 3] = [
  VERIFY_CHILD_FIXED,
  "Aggregation::aggr_range_leaf",
  "Aggregation::aggr_range_root",
];

/// All three Protocol `v7` `AggregationV7` functions into which
/// `FixedIxvmKey::assert_vk_digest` is inlined for fixed-VK `aggregation_v7_c`.
const ASSERT_VK_DIGEST_CALLERS_V7: [&str; 3] = [
  VERIFY_CHILD_FIXED_V7,
  "AggregationV7::aggr_range_leaf",
  "AggregationV7::aggr_range_root",
];

/// Protocol `v6` (`Fp^3`) `tlimb_values` rows fixed independently of the
/// verifying key: the seed head `3, 2, 0, 1`, the stage-1 pinning limb (`1`),
/// and the `observe_shape` prefix `3, 2`.
const CONST_TLIMBS_V6: [(usize, u64, &str); 7] = [
  (0, 3, "seed extension degree"),
  (1, 2, "seed modulus tag"),
  (2, 0, "seed constant 0"),
  (3, 1, "seed constant 1"),
  (11, 1, "stage-1 pinning"),
  (12, 3, "shape extension degree"),
  (13, 2, "shape modulus tag"),
];

/// Protocol `v7` (`Fp^5`, `X^5 - 3`, `FriBatching::Tensor`) `tlimb_values` rows
/// fixed independently of the verifying key: the seed head `5, 1, 3, 1`, the
/// stage-1 pinning limb (`1`), and the `observe_shape` prefix `5, 1, 3`.
const CONST_TLIMBS_V7: [(usize, u64, &str); 8] = [
  (0, 5, "seed extension degree"),
  (1, 1, "seed extension kind"),
  (2, 3, "seed modulus w"),
  (3, 1, "seed fri batching"),
  (11, 1, "stage-1 pinning"),
  (12, 5, "shape extension degree"),
  (13, 1, "shape extension kind"),
  (14, 3, "shape modulus w"),
];

/// Number of header limbs before the per-circuit shape rows in Protocol `v6`
/// (`12` seed + `2` shape tag + `4` `system.vk_digest` + `1` `circuit_count`).
const SHAPE_TLIMB_BASE_V6: usize = 19;

/// Number of header limbs before the per-circuit shape rows in Protocol `v7`
/// (`12` seed + `3` shape tag + `8` `system.vk_digest_64` + `1` `circuit_count`).
const SHAPE_TLIMB_BASE_V7: usize = 24;

/// Names of the 7 per-circuit shape limbs, in `circuitShapeLimbs` order.
const SHAPE_LIMB_NAMES: [&str; 7] = [
  "constraint_count",
  "max_constraint_degree",
  "preprocessed_height",
  "preprocessed_width",
  "main_width",
  "stage_2_width",
  "lookup_group_size",
];

/// Supported extension degrees baked into fixed-VK aggregation artifacts:
/// `3` for Protocol `v6` (`Fp^3`) and `5` for Protocol `v7` (`Fp^5`).
pub const EXT_DEGREE_V6: u64 = 3;
pub const EXT_DEGREE_V7: u64 = 5;

const DIGEST_MSG_PREFIX: &str = "fixed ixvm vk: digest word ";
const DIGEST_MSG_SUFFIX: &str = " mismatch";

/// Metadata extracted from a compiled `MultiStark.FixedIxvmKey` aggregation program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixedIxvmKeyInfo {
  /// 64-byte `B2M16` digest of the raw Protocol v6 `IxVM` verifying-key bytes,
  /// decoded from `FixedIxvmKey::assert_vk_digest` (`DIGEST_0..15`).
  pub vk_digest: [u8; 64],
  /// 32-byte internal Multi-STARK `system.vk_digest` baked into
  /// `FixedIxvmKey::tlimb_values[14..18]`.
  pub system_vk_digest: [u8; 32],
  /// Baked-in Protocol v6 parameters:
  /// `[log_blowup, cap_height, log_final_poly_len, max_log_arity, num_queries,
  ///   commit_pow_bits, query_pow_bits]`.
  pub params: [u16; 7],
  /// Number of circuits baked into `FixedIxvmKey::circuit_values`.
  pub circuit_count: usize,
  /// Number of flattened constraint-graph nodes baked into `FixedIxvmKey::node_values`.
  pub node_count: usize,
  /// Number of flattened node-id rows baked into `FixedIxvmKey::id_values`.
  pub id_count: usize,
  /// Number of flattened lookups baked into `FixedIxvmKey::lookup_values`.
  pub lookup_count: usize,
  /// Number of transcript seed/shape limbs baked into `FixedIxvmKey::tlimb_values`
  /// (`19 + 7 * circuit_count`).
  pub tlimb_count: usize,
  /// Preprocessed commitment cap root baked into `FixedIxvmKey::prep_cap_values`
  /// (`Some([u8; 32])` when `HAS_COMMIT == 1`, `None` when `HAS_COMMIT == 0`).
  pub preprocessed_commit: Option<[u8; 32]>,
}

impl FixedIxvmKeyInfo {
  /// Inspect `program` and extract its fixed-`IxVM`-VK metadata if it was
  /// compiled with `MultiStark.FixedIxvmKey`.
  ///
  /// Returns:
  /// - `Ok(None)` if `program` contains no `FixedIxvmKey::*` markers (standard
  ///   dynamic-VK `ix_aggr`, `IxVM`, recursive verifier, or any other program).
  /// - `Ok(Some(info))` if `program` is a well-formed fixed-`IxVM`-VK aggregator
  ///   whose tables and all three `assert_vk_digest` sites are mutually consistent.
  /// - `Err(_)` (fail-closed) if any `FixedIxvmKey` marker is present but required
  ///   maps, table shapes, or `DIGEST_0..7` assertions are missing or inconsistent.
  ///
  /// `tlimb_values` must have the `buildTlimbs` layout of `19 + 7 * n` rows:
  /// - rows 0-3 are `3, 2, 0, 1`, row 11 (stage-1 pinning) is `1`, and rows
  ///   12-13 are `3, 2`;
  /// - rows 4-10 (parameters) and 14-17 (`system.vk_digest`) are decoded into
  ///   [`Self::params`] and [`Self::system_vk_digest`] for
  ///   [`Self::verify_against_vk`];
  /// - row 18 equals the `circuit_values` row count `n`;
  /// - rows `19 + 7 * i ..` equal `circuitShapeLimbs` recomputed from
  ///   `circuit_values[i]` (`constraint_count = zero_count + stage_2_width`,
  ///   with `stage_2_width = max 1 ⌈lookup_count / k⌉ * 3` also required of
  ///   the `circuit_values` row itself).
  ///
  /// The shape limbs are thereby tied to `circuit_values`, not to a verifying
  /// key: [`Self`] keeps only aggregate counts of the tables, so
  /// [`Self::verify_against_vk`] cannot compare individual circuits.
  pub fn detect(program: &Program<u64>) -> Result<Option<Self>, String> {
    let has_v7_prefix =
      program.maps.iter().any(|m| m.name.starts_with(FIXED_IXVM_V7_PREFIX))
        || program
          .tables
          .iter()
          .any(|t| t.name.starts_with(FIXED_IXVM_V7_PREFIX))
        || program
          .functions
          .iter()
          .any(|f| f.name.starts_with(FIXED_IXVM_V7_PREFIX));
    let has_v7_caller =
      program.functions.iter().any(|f| f.name == VERIFY_CHILD_FIXED_V7);
    let has_marker = has_v7_prefix
      || has_v7_caller
      || program.maps.iter().any(|m| m.name.starts_with(FIXED_IXVM_PREFIX))
      || program.tables.iter().any(|t| t.name.starts_with(FIXED_IXVM_PREFIX))
      || program.functions.iter().any(|f| {
        f.name.starts_with(FIXED_IXVM_PREFIX) || f.name == VERIFY_CHILD_FIXED
      });
    if !has_marker {
      return Ok(None);
    }

    let map_prefix =
      if has_v7_prefix { FIXED_IXVM_V7_PREFIX } else { FIXED_IXVM_PREFIX };
    let map_name = |suffix: &str| format!("{map_prefix}{suffix}");

    let (_, node_vals) = find_indexed_map(program, &map_name(MAP_NODE_SUFFIX), None)?;
    let (_, id_vals) = find_indexed_map(program, &map_name(MAP_ID_SUFFIX), None)?;
    let (_, lookup_vals) =
      find_indexed_map(program, &map_name(MAP_LOOKUP_SUFFIX), Some(3))?;
    let (_, circuit_vals) =
      find_indexed_map(program, &map_name(MAP_CIRCUIT_SUFFIX), Some(13))?;
    let (_, tlimb_vals) =
      find_indexed_map(program, &map_name(MAP_TLIMB_SUFFIX), Some(8))?;
    let (_, prep_cap_vals) =
      find_indexed_map(program, &map_name(MAP_PREP_CAP_SUFFIX), Some(8))?;

    let first_tlimb = tlimb_vals
      .rows
      .first()
      .ok_or("fixed ixvm vk: tlimb_values is empty")?;
    let ext_degree = decode_u64_limb(first_tlimb, "seed extension degree")?;
    if ext_degree != EXT_DEGREE_V6 && ext_degree != EXT_DEGREE_V7 {
      return Err(format!(
        "fixed ixvm vk: tlimb_values[0] (seed extension degree) is {ext_degree}, expected {EXT_DEGREE_V6} or {EXT_DEGREE_V7}"
      ));
    }
    if (has_v7_prefix || has_v7_caller) && ext_degree != EXT_DEGREE_V7 {
      return Err(format!(
        "fixed ixvm vk: Protocol v7 fixed-VK markers require extension degree {EXT_DEGREE_V7}, got {ext_degree}"
      ));
    }

    let is_v7 = ext_degree == EXT_DEGREE_V7;
    let id_row_width = id_vals.rows.first().map_or(1, Vec::len);
    for (row_idx, row) in id_vals.rows.iter().enumerate() {
      if row.len() != id_row_width {
        return Err(format!(
          "fixed ixvm vk: map {} output row {row_idx} has width {}, expected {id_row_width}",
          map_name(MAP_ID_SUFFIX),
          row.len()
        ));
      }
    }
    let grid_v7 = match id_row_width {
      1 => false,
      2 if is_v7 => true,
      other => {
        return Err(format!(
          "fixed ixvm vk: map {} output row 0 has width {other}, expected 1{}",
          map_name(MAP_ID_SUFFIX),
          if is_v7 { " or 2" } else { "" }
        ));
      },
    };

    let (digest_range, circuits_row, const_tlimbs, callers): (
      std::ops::Range<usize>,
      usize,
      &[(usize, u64, &str)],
      &[&str; 3],
    ) = if is_v7 {
      (15..23, 23, &CONST_TLIMBS_V7, &ASSERT_VK_DIGEST_CALLERS_V7)
    } else {
      (14..18, 18, &CONST_TLIMBS_V6, &ASSERT_VK_DIGEST_CALLERS_V6)
    };
    let shape_base =
      if is_v7 { SHAPE_TLIMB_BASE_V7 } else { SHAPE_TLIMB_BASE_V6 };

    let circuit_count = if grid_v7 {
      if tlimb_vals.rows.len() <= circuits_row {
        return Err(format!(
          "fixed ixvm vk: tlimb_values has {} rows, missing circuits row {circuits_row}",
          tlimb_vals.rows.len()
        ));
      }
      let baked = decode_u64_limb(&tlimb_vals.rows[circuits_row], "circuits")?;
      let count = usize::try_from(baked)
        .map_err(|_| format!("fixed ixvm vk: circuits={baked} exceeds usize"))?;
      if count == 0
        || circuit_vals.rows.len() < count
        || circuit_vals.rows.len() < 4096
        || !circuit_vals.rows.len().is_power_of_two()
      {
        return Err(format!(
          "fixed ixvm vk: grid-aligned circuit_values has {} rows for circuits={count} (expected power-of-two >= 4096)",
          circuit_vals.rows.len()
        ));
      }
      for (pad_idx, row) in circuit_vals.rows[count..].iter().enumerate() {
        if row.iter().any(|&v| v != 0) {
          return Err(format!(
            "fixed ixvm vk: non-zero padding row in circuit_values[{}]",
            count + pad_idx
          ));
        }
      }
      count
    } else {
      circuit_vals.rows.len()
    };

    let expected_tlimbs = shape_base
      .checked_add(circuit_count.saturating_mul(7))
      .ok_or("fixed ixvm vk: tlimb count overflow")?;
    if grid_v7 {
      if tlimb_vals.rows.len() < expected_tlimbs
        || tlimb_vals.rows.len() < 4096
        || !tlimb_vals.rows.len().is_power_of_two()
      {
        return Err(format!(
          "fixed ixvm vk: grid-aligned tlimb_values has {} rows for {expected_tlimbs} logical limbs (expected power-of-two >= 4096)",
          tlimb_vals.rows.len()
        ));
      }
      for (pad_idx, row) in tlimb_vals.rows[expected_tlimbs..].iter().enumerate() {
        if row.iter().any(|&v| v != 0) {
          return Err(format!(
            "fixed ixvm vk: non-zero padding row in tlimb_values[{}]",
            expected_tlimbs + pad_idx
          ));
        }
      }
    } else if tlimb_vals.rows.len() != expected_tlimbs {
      return Err(format!(
        "fixed ixvm vk: tlimb_values has {} rows, expected {shape_base} + 7 * {circuit_count} = {expected_tlimbs}",
        tlimb_vals.rows.len()
      ));
    }

    let expected_prep_rows = if is_v7 { 8 } else { 4 };
    let preprocessed_commit = match prep_cap_vals.rows.len() {
      0 => None,
      n if n == expected_prep_rows
        || (grid_v7 && n >= 4096 && n.is_power_of_two()) =>
      {
        if n > expected_prep_rows {
          for (pad_idx, row) in
            prep_cap_vals.rows[expected_prep_rows..].iter().enumerate()
          {
            if row.iter().any(|&v| v != 0) {
              return Err(format!(
                "fixed ixvm vk: non-zero padding row in prep_cap_values[{}]",
                expected_prep_rows + pad_idx
              ));
            }
          }
        }
        let mut cap = [0u8; 32];
        for (limb_idx, row) in
          prep_cap_vals.rows[..expected_prep_rows].iter().enumerate()
        {
          let limb = decode_u64_limb(row, "prep_cap")?;
          if limb_idx < 4 {
            cap[limb_idx * 8..(limb_idx + 1) * 8]
              .copy_from_slice(&limb.to_le_bytes());
          }
        }
        Some(cap)
      },
      other => {
        return Err(format!(
          "fixed ixvm vk: prep_cap_values has {other} rows, expected 0 or {expected_prep_rows}"
        ));
      },
    };

    let mut params = [0u16; 7];
    for (i, slot) in params.iter_mut().enumerate() {
      let val = decode_u64_limb(&tlimb_vals.rows[4 + i], "params")?;
      *slot = u16::try_from(val).map_err(|_err| {
        format!("fixed ixvm vk: params[{i}] value {val} exceeds u16::MAX")
      })?;
    }

    let mut system_vk_digest = [0u8; 32];
    for (limb_idx, row) in tlimb_vals.rows[digest_range].iter().enumerate() {
      let limb = decode_u64_limb(row, "system_vk_digest")?;
      if limb_idx < 4 {
        system_vk_digest[limb_idx * 8..(limb_idx + 1) * 8]
          .copy_from_slice(&limb.to_le_bytes());
      }
    }

    let baked_circuits =
      decode_u64_limb(&tlimb_vals.rows[circuits_row], "circuits")?;
    if baked_circuits != circuit_count as u64 {
      return Err(format!(
        "fixed ixvm vk: tlimb_values[{circuits_row}] circuits={baked_circuits} disagrees with circuit_values rows={circuit_count}"
      ));
    }

    for &(row, expected, label) in const_tlimbs {
      let val = decode_u64_limb(&tlimb_vals.rows[row], label)?;
      if val != expected {
        return Err(format!(
          "fixed ixvm vk: tlimb_values[{row}] ({label}) is {val}, expected {expected}"
        ));
      }
    }

    for (ci, circuit_row) in circuit_vals.rows[..circuit_count].iter().enumerate() {
      let expected =
        shape_limbs_from_circuit_row(ci, circuit_row, ext_degree)?;
      let base = shape_base + 7 * ci;
      for (j, (&want, name)) in
        expected.iter().zip(SHAPE_LIMB_NAMES).enumerate()
      {
        let row = base + j;
        let got = decode_u64_limb(&tlimb_vals.rows[row], name)?;
        if got != want {
          return Err(format!(
            "fixed ixvm vk: tlimb_values[{row}] (circuit {ci} {name}) is {got}, but circuit_values[{ci}] implies {want}"
          ));
        }
      }
    }

    let (node_count, id_count, lookup_count) = if grid_v7 {
      let mut logical_nodes = 0usize;
      let mut logical_zeros = 0usize;
      let mut logical_lookups = 0usize;
      for (ci, row) in circuit_vals.rows[..circuit_count].iter().enumerate() {
        let nb = usize::try_from(row[0]).map_err(|_| "node_base overflow")?;
        let nc = usize::try_from(row[1]).map_err(|_| "node_count overflow")?;
        let zb = usize::try_from(row[2]).map_err(|_| "zero_base overflow")?;
        let zc = usize::try_from(row[3]).map_err(|_| "zero_count overflow")?;
        let lb = usize::try_from(row[5]).map_err(|_| "lookup_base overflow")?;
        let lc = usize::try_from(row[6]).map_err(|_| "lookup_count overflow")?;
        if nb != logical_nodes || lb != logical_lookups {
          return Err(format!(
            "fixed ixvm vk: circuit_values[{ci}] span mismatch (node_base={nb} vs {logical_nodes}, lookup_base={lb} vs {logical_lookups})"
          ));
        }
        let _ = zb;
        logical_nodes = logical_nodes.checked_add(nc).ok_or("node_count overflow")?;
        logical_zeros = logical_zeros.checked_add(zc).ok_or("zero_count overflow")?;
        logical_lookups = logical_lookups.checked_add(lc).ok_or("lookup_count overflow")?;
      }
      if lookup_vals.rows.len() < logical_lookups
        || lookup_vals.rows.len() < 4096
        || !lookup_vals.rows.len().is_power_of_two()
      {
        return Err(format!(
          "fixed ixvm vk: grid-aligned lookup_values has {} rows for {logical_lookups} lookups (expected power-of-two >= 4096)",
          lookup_vals.rows.len()
        ));
      }
      for (pad_idx, row) in lookup_vals.rows[logical_lookups..].iter().enumerate() {
        if row.iter().any(|&v| v != 0) {
          return Err(format!(
            "fixed ixvm vk: non-zero padding row in lookup_values[{}]",
            logical_lookups + pad_idx
          ));
        }
      }
      let mut logical_args = 0usize;
      for row in &lookup_vals.rows[..logical_lookups] {
        let ac = usize::try_from(row[2]).map_err(|_| "arg_count overflow")?;
        logical_args = logical_args.checked_add(ac).ok_or("arg_count overflow")?;
      }
      let logical_ids = logical_zeros
        .checked_add(logical_args)
        .ok_or("id_count overflow")?;

      if node_vals.rows.len() < 65536
        || !node_vals.rows.len().is_power_of_two()
        || node_vals.rows.len().saturating_mul(4) < logical_nodes
      {
        return Err(format!(
          "fixed ixvm vk: grid-aligned node_values has {} packed rows for {logical_nodes} nodes (expected power-of-two >= 65536)",
          node_vals.rows.len()
        ));
      }
      let node_row_w = node_vals.rows.first().map_or(0, Vec::len);
      if node_row_w == 0 || !node_row_w.is_multiple_of(4) {
        return Err(format!(
          "fixed ixvm vk: grid-aligned node_values row width {node_row_w} is not a positive multiple of 4"
        ));
      }
      let slot_w = node_row_w / 4;
      for slot_idx in logical_nodes..node_vals.rows.len() * 4 {
        let row = &node_vals.rows[slot_idx / 4];
        if row.len() != node_row_w {
          return Err(format!(
            "fixed ixvm vk: node_values[{}] width {} != {node_row_w}",
            slot_idx / 4,
            row.len()
          ));
        }
        let s = (slot_idx % 4) * slot_w;
        if row[s..s + slot_w].iter().any(|&v| v != 0) {
          return Err(format!(
            "fixed ixvm vk: non-zero padding node slot {slot_idx}"
          ));
        }
      }

      if id_vals.rows.len() < 65536
        || !id_vals.rows.len().is_power_of_two()
        || id_vals.rows.len().saturating_mul(2) < logical_ids
      {
        return Err(format!(
          "fixed ixvm vk: grid-aligned id_values has {} packed rows for {logical_ids} ids (expected power-of-two >= 65536)",
          id_vals.rows.len()
        ));
      }
      for slot_idx in logical_ids..id_vals.rows.len() * 2 {
        if id_vals.rows[slot_idx / 2][slot_idx % 2] != 0 {
          return Err(format!(
            "fixed ixvm vk: non-zero padding id slot {slot_idx}"
          ));
        }
      }
      (logical_nodes, logical_ids, logical_lookups)
    } else {
      (node_vals.rows.len(), id_vals.rows.len(), lookup_vals.rows.len())
    };

    let mut canonical_words: Option<[u32; 16]> = None;
    for &caller in callers {
      let words = extract_asserted_digest_words(program, caller)?;
      match canonical_words {
        None => canonical_words = Some(words),
        Some(prev) if prev == words => {},
        Some(prev) => {
          return Err(format!(
            "fixed ixvm vk: {caller} asserts digest {} which disagrees with {}",
            hex_bytes(&pack_digest_words(words)),
            hex_bytes(&pack_digest_words(prev)),
          ));
        },
      }
    }
    let words = canonical_words
      .ok_or("fixed ixvm vk: missing assert_vk_digest callers")?;
    let vk_digest = pack_digest_words(words);

    Ok(Some(Self {
      vk_digest,
      system_vk_digest,
      params,
      circuit_count,
      node_count,
      id_count,
      lookup_count,
      tlimb_count: expected_tlimbs,
      preprocessed_commit,
    }))
  }

  /// Extension degree baked into this fixed-`IxVM`-VK metadata (`3` for
  /// Protocol `v6` with `19 + 7 * circuit_count` tlimbs, `5` for Protocol `v7`
  /// with `24 + 7 * circuit_count` tlimbs).
  pub fn ext_degree(&self) -> Result<u64, String> {
    let per_circuit = self
      .circuit_count
      .checked_mul(7)
      .ok_or("fixed-IxVM-VK check: tlimb count overflow")?;
    let header = self
      .tlimb_count
      .checked_sub(per_circuit)
      .ok_or_else(|| {
        format!(
          "fixed-IxVM-VK check: tlimb_count {} is smaller than 7 * {}",
          self.tlimb_count, self.circuit_count
        )
      })?;
    match header {
      SHAPE_TLIMB_BASE_V6 => Ok(EXT_DEGREE_V6),
      SHAPE_TLIMB_BASE_V7 => Ok(EXT_DEGREE_V7),
      other => Err(format!(
        "fixed-IxVM-VK check: unsupported tlimb header count {other} (expected {SHAPE_TLIMB_BASE_V6} for v6 or {SHAPE_TLIMB_BASE_V7} for v7)"
      )),
    }
  }

  /// Returns `true` when this fixed-`IxVM`-VK metadata targets Protocol `v7`
  /// (`Fp^5`, `EXT_DEGREE = 5`).
  pub fn is_v7(&self) -> bool {
    self.ext_degree() == Ok(EXT_DEGREE_V7)
  }

  /// Lowercase 128-character hex representation of [`Self::vk_digest`].
  pub fn vk_digest_hex(&self) -> String {
    hex_bytes(&self.vk_digest)
  }

  /// Require that `expected_digest` (a 64-byte `B2M16` digest of an `IxVM` VK)
  /// equals [`Self::vk_digest`].
  pub fn verify_digest(
    &self,
    expected_digest: &[u8; 64],
  ) -> Result<(), String> {
    if self.vk_digest != *expected_digest {
      return Err(format!(
        "fixed-IxVM-VK aggregation artifact pins IxVM VK digest {}, but expected {}",
        hex_bytes(&self.vk_digest),
        hex_bytes(expected_digest),
      ));
    }
    Ok(())
  }

  /// Fail-closed verification that `ixvm_vk_bytes` (Protocol v6 serialized
  /// verifying key) matches [`Self::vk_digest`], `system.vk_digest`
  /// (`tlimb_values` rows 14-17), the 7 parameters (rows 4-10), the circuit
  /// count (row 18 and `circuit_values`), the preprocessed commitment root,
  /// and the total node, id, and lookup table sizes.
  ///
  /// Not compared against the key: the per-circuit `circuit_values` rows and
  /// the per-circuit shape limbs (rows `19..`), nor the contents of the node,
  /// id, and lookup tables. [`Self::detect`] only requires those shape limbs to
  /// agree with `circuit_values`, and the rows that do not depend on the key
  /// (0-3, 11, 12-13) to hold their fixed values.
  pub fn verify_against_vk(&self, ixvm_vk_bytes: &[u8]) -> Result<(), String> {
    let actual_digest =
      *ix_common::address::Address::hash(ixvm_vk_bytes).as_bytes();
    if actual_digest != self.vk_digest {
      return Err(format!(
        "fixed-IxVM-VK aggregation artifact pins IxVM VK digest {}, but the loaded IxVM system derives {}",
        hex_bytes(&self.vk_digest),
        hex_bytes(&actual_digest),
      ));
    }
    if self.ext_degree()? == EXT_DEGREE_V7 {
      return self.verify_against_v7_vk_inner(ixvm_vk_bytes, true);
    }
    let (system, cp, fp) = stark_key::from_bytes(ixvm_vk_bytes)
      .map_err(|e| format!("fixed-IxVM-VK check: invalid IxVM VK: {e}"))?;
    if system.vk_digest != self.system_vk_digest {
      return Err(format!(
        "fixed-IxVM-VK aggregation artifact internal system vk_digest {} disagrees with IxVM VK {}",
        hex_bytes(&self.system_vk_digest),
        hex_bytes(&system.vk_digest),
      ));
    }
    let expected_params = [
      u16::try_from(cp.log_blowup).map_err(|_err| "log_blowup overflow")?,
      u16::try_from(cp.cap_height).map_err(|_err| "cap_height overflow")?,
      u16::try_from(fp.log_final_poly_len)
        .map_err(|_err| "log_final_poly_len overflow")?,
      u16::try_from(fp.max_log_arity)
        .map_err(|_err| "max_log_arity overflow")?,
      u16::try_from(fp.num_queries).map_err(|_err| "num_queries overflow")?,
      u16::try_from(fp.commit_proof_of_work_bits)
        .map_err(|_err| "commit_pow_bits overflow")?,
      u16::try_from(fp.query_proof_of_work_bits)
        .map_err(|_err| "query_pow_bits overflow")?,
    ];
    if self.params != expected_params {
      return Err(format!(
        "fixed-IxVM-VK aggregation artifact parameters {:?} disagree with IxVM VK {:?}",
        self.params, expected_params
      ));
    }
    if system.circuits.len() != self.circuit_count {
      return Err(format!(
        "fixed-IxVM-VK aggregation artifact has {} circuits, but IxVM VK has {}",
        self.circuit_count,
        system.circuits.len()
      ));
    }
    let expected_tlimbs = SHAPE_TLIMB_BASE_V6
      .checked_add(system.circuits.len().saturating_mul(7))
      .ok_or("fixed-IxVM-VK check: tlimb count overflow")?;
    if self.tlimb_count != expected_tlimbs {
      return Err(format!(
        "fixed-IxVM-VK aggregation artifact has {} tlimbs, expected {SHAPE_TLIMB_BASE_V6} + 7 * {} = {expected_tlimbs}",
        self.tlimb_count,
        system.circuits.len()
      ));
    }
    let actual_prep_commit = match &system.preprocessed_commit {
      None => None,
      Some(commit) => {
        let [root] = commit.roots() else {
          return Err(format!(
            "fixed-IxVM-VK check: expected single-root preprocessed cap, got {} roots",
            commit.roots().len()
          ));
        };
        Some(*root)
      },
    };
    if actual_prep_commit != self.preprocessed_commit {
      return Err(
        "fixed-IxVM-VK aggregation artifact preprocessed commitment disagrees with IxVM VK"
          .into(),
      );
    }
    let mut nodes = 0usize;
    let mut ids = 0usize;
    let mut lookups = 0usize;
    for circuit in &system.circuits {
      nodes += circuit.graph.nodes.len();
      ids += circuit.graph.zeros.len();
      lookups += circuit.graph.lookups.len();
      for lookup in &circuit.graph.lookups {
        ids += lookup.args.len();
      }
    }
    if nodes != self.node_count
      || ids != self.id_count
      || lookups != self.lookup_count
    {
      return Err(format!(
        "fixed-IxVM-VK aggregation tables (nodes={}, ids={}, lookups={}) disagree with IxVM VK (nodes={nodes}, ids={ids}, lookups={lookups})",
        self.node_count, self.id_count, self.lookup_count
      ));
    }
    Ok(())
  }

  fn verify_against_v7_vk_inner(
    &self,
    ixvm_vk_bytes: &[u8],
    enforce_floor: bool,
  ) -> Result<(), String> {
    let (system, params) = stark_verifier::v7::v7_vk_from_bytes_with_floor(
      ixvm_vk_bytes,
      enforce_floor,
    )
    .map_err(|e| format!("fixed-IxVM-VK check: invalid v7 IxVM VK: {e}"))?;
    if system.vk_digest != self.system_vk_digest {
      return Err(format!(
        "fixed-IxVM-VK aggregation artifact internal system vk_digest {} disagrees with v7 IxVM VK {}",
        hex_bytes(&self.system_vk_digest),
        hex_bytes(&system.vk_digest),
      ));
    }
    let expected_params = [
      u16::try_from(params.log_blowup)
        .map_err(|_err| "log_blowup overflow")?,
      0u16,
      u16::try_from(params.log_final_poly_len)
        .map_err(|_err| "log_final_poly_len overflow")?,
      u16::try_from(params.max_log_arity)
        .map_err(|_err| "max_log_arity overflow")?,
      u16::try_from(params.num_queries)
        .map_err(|_err| "num_queries overflow")?,
      u16::try_from(params.commit_proof_of_work_bits)
        .map_err(|_err| "commit_pow_bits overflow")?,
      u16::try_from(params.query_proof_of_work_bits)
        .map_err(|_err| "query_pow_bits overflow")?,
    ];
    if self.params != expected_params {
      return Err(format!(
        "fixed-IxVM-VK aggregation artifact parameters {:?} disagree with v7 IxVM VK {:?}",
        self.params, expected_params
      ));
    }
    if system.circuits.len() != self.circuit_count {
      return Err(format!(
        "fixed-IxVM-VK aggregation artifact has {} circuits, but v7 IxVM VK has {}",
        self.circuit_count,
        system.circuits.len()
      ));
    }
    let expected_tlimbs = SHAPE_TLIMB_BASE_V7
      .checked_add(system.circuits.len().saturating_mul(7))
      .ok_or("fixed-IxVM-VK check: tlimb count overflow")?;
    if self.tlimb_count != expected_tlimbs {
      return Err(format!(
        "fixed-IxVM-VK aggregation artifact has {} tlimbs, expected {SHAPE_TLIMB_BASE_V7} + 7 * {} = {expected_tlimbs}",
        self.tlimb_count,
        system.circuits.len()
      ));
    }
    let actual_prep_commit = match &system.preprocessed_commit {
      None => None,
      Some(commit) => {
        let [root] = commit.roots() else {
          return Err(format!(
            "fixed-IxVM-VK check: expected single-root v7 preprocessed cap, got {} roots",
            commit.roots().len()
          ));
        };
        let mut prefix = [0u8; 32];
        for (i, &w) in root[..4].iter().enumerate() {
          prefix[i * 8..(i + 1) * 8].copy_from_slice(&w.to_le_bytes());
        }
        Some(prefix)
      },
    };
    if actual_prep_commit != self.preprocessed_commit {
      return Err(
        "fixed-IxVM-VK aggregation artifact preprocessed commitment disagrees with v7 IxVM VK"
          .into(),
      );
    }
    let mut nodes = 0usize;
    let mut ids = 0usize;
    let mut lookups = 0usize;
    for circuit in &system.circuits {
      nodes += circuit.graph.nodes.len();
      ids += circuit.graph.zeros.len();
      lookups += circuit.graph.lookups.len();
      for lookup in &circuit.graph.lookups {
        ids += lookup.args.len();
      }
    }
    if nodes != self.node_count
      || ids != self.id_count
      || lookups != self.lookup_count
    {
      return Err(format!(
        "fixed-IxVM-VK aggregation tables (nodes={}, ids={}, lookups={}) disagree with v7 IxVM VK (nodes={nodes}, ids={ids}, lookups={lookups})",
        self.node_count, self.id_count, self.lookup_count
      ));
    }
    Ok(())
  }
}

fn find_indexed_map<'a>(
  program: &'a Program<u64>,
  name: &str,
  expected_out_width: Option<usize>,
) -> Result<(&'a Table<u64>, &'a Table<u64>), String> {
  let map = program
    .maps
    .iter()
    .find(|m| m.name == name)
    .ok_or_else(|| format!("fixed ixvm vk: missing required map {name}"))?;
  let input = program
    .tables
    .get(map.input)
    .ok_or_else(|| format!("fixed ixvm vk: invalid input table for {name}"))?;
  let output = program
    .tables
    .get(map.output)
    .ok_or_else(|| format!("fixed ixvm vk: invalid output table for {name}"))?;
  if input.rows.len() != output.rows.len() {
    return Err(format!(
      "fixed ixvm vk: map {name} input rows ({}) != output rows ({})",
      input.rows.len(),
      output.rows.len()
    ));
  }
  for (row_idx, row) in input.rows.iter().enumerate() {
    if row.as_slice() != [row_idx as u64] {
      return Err(format!(
        "fixed ixvm vk: map {name} input row {row_idx} is {row:?}, expected [{row_idx}]"
      ));
    }
  }
  if let Some(width) = expected_out_width {
    for (row_idx, row) in output.rows.iter().enumerate() {
      if row.len() != width {
        return Err(format!(
          "fixed ixvm vk: map {name} output row {row_idx} has width {}, expected {width}",
          row.len()
        ));
      }
    }
  }
  Ok((input, output))
}

fn decode_u64_limb(row: &[u64], label: &str) -> Result<u64, String> {
  if row.len() != 8 {
    return Err(format!(
      "fixed ixvm vk: {label} limb has width {}, expected 8",
      row.len()
    ));
  }
  let mut bytes = [0u8; 8];
  for (i, &w) in row.iter().enumerate() {
    bytes[i] = u8::try_from(w).map_err(|_err| {
      format!("fixed ixvm vk: {label} limb byte {i} value {w} exceeds 255")
    })?;
  }
  Ok(u64::from_le_bytes(bytes))
}

/// `SysCircuitData.stage2Width`: `max 1 ⌈lookups / max 1 k⌉ * ext_degree`.
fn stage2_width(lookups: u64, group_size: u64, ext_degree: u64) -> Option<u64> {
  lookups.div_ceil(group_size.max(1)).max(1).checked_mul(ext_degree)
}

/// The 7 `circuitShapeLimbs` values implied by one 13-field
/// `FixedIxvmKey::circuit_values` row
/// `[node_base, node_count, zero_base, zero_count, max_degree, lookup_base,
///   lookup_count, lookup_group_size, main_width, preprocessed_width,
///   preprocessed_height, stage_2_width, prep_index_plus_1]`,
/// after requiring that its `stage_2_width` matches `stage2Width`.
fn shape_limbs_from_circuit_row(
  ci: usize,
  row: &[u64],
  ext_degree: u64,
) -> Result<[u64; 7], String> {
  let &[
    _node_base,
    _node_count,
    _zero_base,
    zero_count,
    max_degree,
    _lookup_base,
    lookup_count,
    group_size,
    main_width,
    prep_width,
    prep_height,
    s2w,
    _prep_index_plus_1,
  ] = row
  else {
    return Err(format!(
      "fixed ixvm vk: circuit_values[{ci}] has width {}, expected 13",
      row.len()
    ));
  };
  let expected_s2w =
    stage2_width(lookup_count, group_size, ext_degree).ok_or_else(|| {
      format!("fixed ixvm vk: circuit_values[{ci}] stage_2_width overflow")
    })?;
  if s2w != expected_s2w {
    return Err(format!(
      "fixed ixvm vk: circuit_values[{ci}] stage_2_width {s2w} disagrees with {lookup_count} lookups in groups of {group_size} (expected {expected_s2w})"
    ));
  }
  let constraint_count = zero_count.checked_add(s2w).ok_or_else(|| {
    format!("fixed ixvm vk: circuit_values[{ci}] constraint_count overflow")
  })?;
  Ok([
    constraint_count,
    max_degree,
    prep_height,
    prep_width,
    main_width,
    s2w,
    group_size,
  ])
}

fn parse_digest_word_message(msg: &str) -> Option<usize> {
  let middle =
    msg.strip_prefix(DIGEST_MSG_PREFIX)?.strip_suffix(DIGEST_MSG_SUFFIX)?;
  let idx = middle.parse::<usize>().ok()?;
  (idx < 16).then_some(idx)
}

fn extract_asserted_digest_words(
  program: &Program<u64>,
  func_name: &str,
) -> Result<[u32; 16], String> {
  let func = program
    .functions
    .iter()
    .find(|f| f.name == func_name)
    .ok_or_else(|| format!("fixed ixvm vk: missing function {func_name}"))?;

  let mut merge_targets = HashSet::new();
  for instr in &func.code {
    match instr {
      Instruction::Branch { otherwise, .. } => {
        merge_targets.insert(*otherwise);
      },
      Instruction::Jump { target } => {
        merge_targets.insert(*target);
      },
      _ => {},
    }
  }

  let mut consts: HashMap<usize, u64> = HashMap::new();
  let mut words: [Option<u32>; 16] = [None; 16];

  for (pc, instr) in func.code.iter().enumerate() {
    if merge_targets.contains(&pc) {
      consts.clear();
    }
    match instr {
      Instruction::Literal { dest, value } => {
        consts.insert(*dest, *value);
      },
      Instruction::Copy { dest, source } => {
        let copied: Vec<Option<u64>> =
          source.iter().map(|s| consts.get(s).copied()).collect();
        for (&d, val) in dest.iter().zip(copied) {
          match val {
            Some(v) => {
              consts.insert(d, v);
            },
            None => {
              consts.remove(&d);
            },
          }
        }
      },
      Instruction::Neg { dest, .. }
      | Instruction::Binary { dest, .. }
      | Instruction::Store { dest, .. }
      | Instruction::PtrEq { dest, .. }
      | Instruction::Alloc { dest, .. }
      | Instruction::MutPtrEq { dest, .. }
      | Instruction::SliceLen { dest, .. } => {
        consts.remove(dest);
      },
      Instruction::Call { dest, .. }
      | Instruction::Load { dest, .. }
      | Instruction::Hint { dest, .. }
      | Instruction::Read { dest, .. }
      | Instruction::AllocSlice { dest, .. }
      | Instruction::SliceRead { dest, .. }
      | Instruction::SliceSub { dest, .. } => {
        for d in dest {
          consts.remove(d);
        }
      },
      Instruction::AssertEq {
        left,
        right,
        message: Some(msg),
        runtime_check,
      } => {
        if let Some(word_idx) = parse_digest_word_message(msg) {
          if !runtime_check {
            return Err(format!(
              "fixed ixvm vk: {func_name} digest word {word_idx} assertion has runtime_check=false"
            ));
          }
          let ([l], [r]) = (left.as_slice(), right.as_slice()) else {
            return Err(format!(
              "fixed ixvm vk: {func_name} digest word {word_idx} assertion must compare single fields"
            ));
          };
          let raw = match (consts.get(l).copied(), consts.get(r).copied()) {
            (None, Some(v)) | (Some(v), None) => v,
            (Some(a), Some(b)) if a == b => a,
            (Some(a), Some(b)) => {
              return Err(format!(
                "fixed ixvm vk: {func_name} digest word {word_idx} compares conflicting constants {a} and {b}"
              ));
            },
            (None, None) => {
              return Err(format!(
                "fixed ixvm vk: {func_name} digest word {word_idx} assertion does not bind a constant literal"
              ));
            },
          };
          let word = u32::try_from(raw).map_err(|_err| {
            format!(
              "fixed ixvm vk: {func_name} digest word {word_idx} value {raw} exceeds u32::MAX"
            )
          })?;
          match words[word_idx] {
            None => words[word_idx] = Some(word),
            Some(prev) if prev == word => {},
            Some(prev) => {
              return Err(format!(
                "fixed ixvm vk: {func_name} asserts conflicting values {prev:#x} and {word:#x} for digest word {word_idx}"
              ));
            },
          }
        }
      },
      Instruction::Jump { .. }
      | Instruction::Ret { .. }
      | Instruction::Fail { .. } => {
        consts.clear();
      },
      Instruction::Guard { .. }
      | Instruction::Branch { .. }
      | Instruction::Write { .. }
      | Instruction::SliceWrite { .. }
      | Instruction::AssertEq { message: None, .. } => {},
    }
  }

  let mut out = [0u32; 16];
  for (i, slot) in words.into_iter().enumerate() {
    out[i] = slot.ok_or_else(|| {
      format!("fixed ixvm vk: {func_name} is missing digest word {i} assertion")
    })?;
  }
  Ok(out)
}

fn pack_digest_words(words: [u32; 16]) -> [u8; 64] {
  let mut out = [0u8; 64];
  for (i, word) in words.into_iter().enumerate() {
    out[i * 4..(i + 1) * 4].copy_from_slice(&word.to_le_bytes());
  }
  out
}

fn hex_bytes(bytes: &[u8]) -> String {
  bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::system::{ProtocolParameters, System};
  use aiur::{
    bytecode::{Constructor, Entry, Enum, Function, Map, Type, VERSION},
    field::FieldBackend,
    value::IoType,
  };
  use multi_stark::types::Val;
  use std::path::Path;

  const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;
  const GROUPING_FIXTURE: &str =
    concat!(env!("CARGO_MANIFEST_DIR"), "/../aiur/tests/fixtures/grouping.ixa");
  const MEMORY_FIXTURE: &str =
    concat!(env!("CARGO_MANIFEST_DIR"), "/../aiur/tests/fixtures/memory.ixa");

  fn u64_limb(val: u64) -> Vec<u64> {
    val.to_le_bytes().into_iter().map(u64::from).collect()
  }

  fn digest_limbs(bytes: &[u8; 32]) -> Vec<Vec<u64>> {
    bytes
      .as_chunks::<8>()
      .0
      .iter()
      .map(|chunk| chunk.iter().copied().map(u64::from).collect())
      .collect()
  }

  fn digest_words(bytes: &[u8; 64]) -> [u32; 16] {
    let mut out = [0u32; 16];
    for (i, chunk) in bytes.as_chunks::<4>().0.iter().enumerate() {
      out[i] = u32::from_le_bytes(*chunk);
    }
    out
  }

  fn assert_digest_function(name: &str, words: [u32; 16]) -> Function<u64> {
    let mut code = Vec::with_capacity(33);
    for (i, &w) in words.iter().enumerate() {
      let lit_reg = 16 + i;
      code.push(Instruction::Literal { dest: lit_reg, value: u64::from(w) });
      code.push(Instruction::AssertEq {
        left: vec![i],
        right: vec![lit_reg],
        message: Some(format!("fixed ixvm vk: digest word {i} mismatch")),
        runtime_check: true,
      });
    }
    code.push(Instruction::Ret { value: vec![] });
    Function {
      name: name.to_owned(),
      params: vec![Type::Tuple { items: vec![Type::Field; 16] }],
      result: Type::Tuple { items: vec![] },
      registers: 32,
      code,
      is_mutable: false,
    }
  }

  /// Build a synthetic `MultiStark.FixedIxvmKey`-shaped bytecode program whose
  /// tables, `tlimb_values`, and `assert_vk_digest` functions match `vk_bytes`.
  fn synthetic_fixed_program(vk_bytes: &[u8]) -> Program<u64> {
    let vk_digest = *ix_common::address::Address::hash(vk_bytes).as_bytes();
    let words = digest_words(&vk_digest);
    let (system, cp, fp) = stark_key::from_bytes(vk_bytes).unwrap();

    let mut node_rows = Vec::new();
    let mut id_rows = Vec::new();
    let mut lookup_rows = Vec::new();
    let mut circuit_rows = Vec::new();
    for (ci, circuit) in system.circuits.iter().enumerate() {
      let node_base = node_rows.len() as u64;
      for _ in &circuit.graph.nodes {
        // SysNode::IsFirstRow (constructor tag 3, padded to 4 words)
        node_rows.push(vec![3, 0, 0, 0]);
      }
      let zero_base = id_rows.len() as u64;
      for z in &circuit.graph.zeros {
        id_rows.push(vec![u64::from(z.0)]);
      }
      let lookup_base = lookup_rows.len() as u64;
      for lk in &circuit.graph.lookups {
        let arg_base = id_rows.len() as u64;
        for a in &lk.args {
          id_rows.push(vec![u64::from(a.0)]);
        }
        lookup_rows.push(vec![
          u64::from(lk.multiplicity.0),
          arg_base,
          lk.args.len() as u64,
        ]);
      }
      let prep_idx_plus1 = system
        .preprocessed_indices
        .get(ci)
        .copied()
        .flatten()
        .map_or(0, |v| (v + 1) as u64);
      circuit_rows.push(vec![
        node_base,
        circuit.graph.nodes.len() as u64,
        zero_base,
        circuit.graph.zeros.len() as u64,
        circuit.max_constraint_degree as u64,
        lookup_base,
        circuit.graph.lookups.len() as u64,
        circuit.lookup_group_size as u64,
        circuit.main_width as u64,
        circuit.preprocessed_width as u64,
        circuit.preprocessed_height as u64,
        circuit.stage_2_width as u64,
        prep_idx_plus1,
      ]);
    }

    let mut tlimb_rows = vec![
      u64_limb(3),
      u64_limb(2),
      u64_limb(0),
      u64_limb(1),
      u64_limb(cp.log_blowup as u64),
      u64_limb(cp.cap_height as u64),
      u64_limb(fp.log_final_poly_len as u64),
      u64_limb(fp.max_log_arity as u64),
      u64_limb(fp.num_queries as u64),
      u64_limb(fp.commit_proof_of_work_bits as u64),
      u64_limb(fp.query_proof_of_work_bits as u64),
      u64_limb(1), // stage_1_pinning = 1 (layout 7)
      u64_limb(3),
      u64_limb(2),
    ];
    tlimb_rows.extend(digest_limbs(&system.vk_digest));
    tlimb_rows.push(u64_limb(system.circuits.len() as u64));
    for circuit in &system.circuits {
      tlimb_rows.push(u64_limb(circuit.constraint_count as u64));
      tlimb_rows.push(u64_limb(circuit.max_constraint_degree as u64));
      tlimb_rows.push(u64_limb(circuit.preprocessed_height as u64));
      tlimb_rows.push(u64_limb(circuit.preprocessed_width as u64));
      tlimb_rows.push(u64_limb(circuit.main_width as u64));
      tlimb_rows.push(u64_limb(circuit.stage_2_width as u64));
      tlimb_rows.push(u64_limb(circuit.lookup_group_size as u64));
    }

    let prep_cap_rows = match &system.preprocessed_commit {
      Some(cap) => digest_limbs(&cap.roots()[0]),
      None => Vec::new(),
    };

    let idx_rows =
      |n: usize| (0..n).map(|i| vec![i as u64]).collect::<Vec<_>>();
    let arr_ty = |n: usize| Type::Tuple { items: vec![Type::Field; n] };
    let idx_ty = Type::Tuple { items: vec![Type::Field] };
    let sys_node_ty = Type::Enum { name: "SystemDeserialize::SysNode".into() };

    let tables = vec![
      Table {
        name: "FixedIxvmKey::node_inputs".into(),
        r#type: idx_ty.clone(),
        rows: idx_rows(node_rows.len()),
      },
      Table {
        name: "FixedIxvmKey::node_values".into(),
        r#type: sys_node_ty.clone(),
        rows: node_rows,
      },
      Table {
        name: "FixedIxvmKey::id_inputs".into(),
        r#type: idx_ty.clone(),
        rows: idx_rows(id_rows.len()),
      },
      Table {
        name: "FixedIxvmKey::id_values".into(),
        r#type: Type::Field,
        rows: id_rows,
      },
      Table {
        name: "FixedIxvmKey::lookup_inputs".into(),
        r#type: idx_ty.clone(),
        rows: idx_rows(lookup_rows.len()),
      },
      Table {
        name: "FixedIxvmKey::lookup_values".into(),
        r#type: arr_ty(3),
        rows: lookup_rows,
      },
      Table {
        name: "FixedIxvmKey::circuit_inputs".into(),
        r#type: idx_ty.clone(),
        rows: idx_rows(circuit_rows.len()),
      },
      Table {
        name: "FixedIxvmKey::circuit_values".into(),
        r#type: arr_ty(13),
        rows: circuit_rows,
      },
      Table {
        name: "FixedIxvmKey::tlimb_inputs".into(),
        r#type: idx_ty.clone(),
        rows: idx_rows(tlimb_rows.len()),
      },
      Table {
        name: "FixedIxvmKey::tlimb_values".into(),
        r#type: arr_ty(8),
        rows: tlimb_rows,
      },
      Table {
        name: "FixedIxvmKey::prep_cap_inputs".into(),
        r#type: idx_ty,
        rows: idx_rows(prep_cap_rows.len()),
      },
      Table {
        name: "FixedIxvmKey::prep_cap_values".into(),
        r#type: arr_ty(8),
        rows: prep_cap_rows,
      },
    ];

    let maps = vec![
      Map {
        name: format!("{FIXED_IXVM_PREFIX}{MAP_NODE_SUFFIX}"),
        params: vec![Type::Field],
        result: sys_node_ty,
        input: 0,
        output: 1,
      },
      Map {
        name: format!("{FIXED_IXVM_PREFIX}{MAP_ID_SUFFIX}"),
        params: vec![Type::Field],
        result: Type::Field,
        input: 2,
        output: 3,
      },
      Map {
        name: format!("{FIXED_IXVM_PREFIX}{MAP_LOOKUP_SUFFIX}"),
        params: vec![Type::Field],
        result: arr_ty(3),
        input: 4,
        output: 5,
      },
      Map {
        name: format!("{FIXED_IXVM_PREFIX}{MAP_CIRCUIT_SUFFIX}"),
        params: vec![Type::Field],
        result: arr_ty(13),
        input: 6,
        output: 7,
      },
      Map {
        name: format!("{FIXED_IXVM_PREFIX}{MAP_TLIMB_SUFFIX}"),
        params: vec![Type::Field],
        result: arr_ty(8),
        input: 8,
        output: 9,
      },
      Map {
        name: format!("{FIXED_IXVM_PREFIX}{MAP_PREP_CAP_SUFFIX}"),
        params: vec![Type::Field],
        result: arr_ty(8),
        input: 10,
        output: 11,
      },
    ];

    // Also include a function that calls `key_node` and `key_circuit` to test
    // execution + `aiur-codegen` native executor generation over the fixed maps.
    let probe_fn = Function {
      name: "FixedIxvmKey::probe_maps".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 19,
      code: vec![
        // Call `key_node` (callable index = functions.len() + 0 = 4)
        Instruction::Call {
          function: 4,
          args: vec![0],
          dest: vec![1, 2, 3, 4],
        },
        // Call `key_circuit` (callable index = functions.len() + 3 = 7)
        Instruction::Call {
          function: 7,
          args: vec![0],
          dest: vec![5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17],
        },
        Instruction::Binary {
          dest: 18,
          operator: aiur::bytecode::Binary::Add,
          left: 1,
          right: 6,
        },
        Instruction::Ret { value: vec![18] },
      ],
      is_mutable: false,
    };

    let functions = vec![
      assert_digest_function(ASSERT_VK_DIGEST_CALLERS_V6[0], words),
      assert_digest_function(ASSERT_VK_DIGEST_CALLERS_V6[1], words),
      assert_digest_function(ASSERT_VK_DIGEST_CALLERS_V6[2], words),
      probe_fn,
    ];

    let sys_node_enum = Enum {
      name: "SystemDeserialize::SysNode".into(),
      constructors: vec![
        Constructor { name: "Const".into(), fields: vec![Type::Field] },
        Constructor {
          name: "Var".into(),
          fields: vec![Type::Field, Type::Field, Type::Field],
        },
        Constructor { name: "Public".into(), fields: vec![Type::Field] },
        Constructor { name: "IsFirstRow".into(), fields: vec![] },
        Constructor { name: "IsLastRow".into(), fields: vec![] },
        Constructor { name: "IsTransition".into(), fields: vec![] },
        Constructor {
          name: "Add".into(),
          fields: vec![Type::Field, Type::Field],
        },
        Constructor {
          name: "Sub".into(),
          fields: vec![Type::Field, Type::Field],
        },
        Constructor {
          name: "Mul".into(),
          fields: vec![Type::Field, Type::Field],
        },
        Constructor { name: "Neg".into(), fields: vec![Type::Field] },
      ],
    };

    Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      no_memoize: false,
      functions,
      enums: vec![sys_node_enum],
      tables,
      maps,
      entries: vec![
        Entry {
          name: ASSERT_VK_DIGEST_CALLERS_V6[0].into(),
          function: 0,
          inputs: vec![IoType::Tuple { items: vec![IoType::Field; 16] }],
          output: Some(IoType::Tuple { items: vec![] }),
        },
        Entry {
          name: "FixedIxvmKey::probe_maps".into(),
          function: 3,
          inputs: vec![IoType::Field],
          output: Some(IoType::Field),
        },
      ],
    }
  }

  fn digest64_limbs(bytes: &[u8; 64]) -> Vec<Vec<u64>> {
    bytes
      .as_chunks::<8>()
      .0
      .iter()
      .map(|chunk| chunk.iter().copied().map(u64::from).collect())
      .collect()
  }

  /// Build a synthetic Protocol `v7` (`EXT_DEGREE = 5`, layout 8)
  /// fixed-`IxVM`-VK aggregation program matching `vk_bytes`.
  fn synthetic_fixed_v7_program(vk_bytes: &[u8]) -> Program<u64> {
    let vk_digest = *ix_common::address::Address::hash(vk_bytes).as_bytes();
    let words = digest_words(&vk_digest);
    let (system, params) = stark_verifier::v7::v7_vk_from_bytes(vk_bytes).unwrap();

    let mut node_rows = Vec::new();
    let mut id_rows = Vec::new();
    let mut lookup_rows = Vec::new();
    let mut circuit_rows = Vec::new();
    for (ci, circuit) in system.circuits.iter().enumerate() {
      let node_base = node_rows.len() as u64;
      for _ in &circuit.graph.nodes {
        node_rows.push(vec![3, 0, 0, 0]);
      }
      let zero_base = id_rows.len() as u64;
      for z in &circuit.graph.zeros {
        id_rows.push(vec![u64::from(z.0)]);
      }
      let lookup_base = lookup_rows.len() as u64;
      for lk in &circuit.graph.lookups {
        let arg_base = id_rows.len() as u64;
        for a in &lk.args {
          id_rows.push(vec![u64::from(a.0)]);
        }
        lookup_rows.push(vec![
          u64::from(lk.multiplicity.0),
          arg_base,
          lk.args.len() as u64,
        ]);
      }
      let prep_idx_plus1 = system
        .preprocessed_indices
        .get(ci)
        .copied()
        .flatten()
        .map_or(0, |v| (v + 1) as u64);
      circuit_rows.push(vec![
        node_base,
        circuit.graph.nodes.len() as u64,
        zero_base,
        circuit.graph.zeros.len() as u64,
        circuit.max_constraint_degree as u64,
        lookup_base,
        circuit.graph.lookups.len() as u64,
        circuit.lookup_group_size as u64,
        circuit.main_width as u64,
        circuit.preprocessed_width as u64,
        circuit.preprocessed_height as u64,
        circuit.stage_2_width as u64,
        prep_idx_plus1,
      ]);
    }

    let mut tlimb_rows = vec![
      u64_limb(EXT_DEGREE_V7),
      u64_limb(1),
      u64_limb(3),
      u64_limb(1),
      u64_limb(params.log_blowup as u64),
      u64_limb(0),
      u64_limb(params.log_final_poly_len as u64),
      u64_limb(params.max_log_arity as u64),
      u64_limb(params.num_queries as u64),
      u64_limb(params.commit_proof_of_work_bits as u64),
      u64_limb(params.query_proof_of_work_bits as u64),
      u64_limb(1),
      u64_limb(EXT_DEGREE_V7),
      u64_limb(1),
      u64_limb(3),
    ];
    tlimb_rows.extend(digest64_limbs(&system.vk_digest_64));
    tlimb_rows.push(u64_limb(system.circuits.len() as u64));
    for circuit in &system.circuits {
      tlimb_rows.push(u64_limb(circuit.constraint_count as u64));
      tlimb_rows.push(u64_limb(circuit.max_constraint_degree as u64));
      tlimb_rows.push(u64_limb(circuit.preprocessed_height as u64));
      tlimb_rows.push(u64_limb(circuit.preprocessed_width as u64));
      tlimb_rows.push(u64_limb(circuit.main_width as u64));
      tlimb_rows.push(u64_limb(circuit.stage_2_width as u64));
      tlimb_rows.push(u64_limb(circuit.lookup_group_size as u64));
    }

    let prep_cap_rows = match &system.preprocessed_commit {
      Some(cap) => {
        let mut raw = [0u8; 64];
        for (i, &w) in cap.roots()[0].iter().enumerate() {
          raw[i * 8..(i + 1) * 8].copy_from_slice(&w.to_le_bytes());
        }
        digest64_limbs(&raw)
      },
      None => Vec::new(),
    };

    let idx_rows =
      |n: usize| (0..n).map(|i| vec![i as u64]).collect::<Vec<_>>();
    let arr_ty = |n: usize| Type::Tuple { items: vec![Type::Field; n] };
    let idx_ty = Type::Tuple { items: vec![Type::Field] };
    let sys_node_ty = Type::Enum { name: "SystemDeserializeV7::SysNode".into() };

    let tables = vec![
      Table {
        name: "FixedIxvmKeyV7::node_inputs".into(),
        r#type: idx_ty.clone(),
        rows: idx_rows(node_rows.len()),
      },
      Table {
        name: "FixedIxvmKeyV7::node_values".into(),
        r#type: sys_node_ty.clone(),
        rows: node_rows,
      },
      Table {
        name: "FixedIxvmKeyV7::id_inputs".into(),
        r#type: idx_ty.clone(),
        rows: idx_rows(id_rows.len()),
      },
      Table {
        name: "FixedIxvmKeyV7::id_values".into(),
        r#type: Type::Field,
        rows: id_rows,
      },
      Table {
        name: "FixedIxvmKeyV7::lookup_inputs".into(),
        r#type: idx_ty.clone(),
        rows: idx_rows(lookup_rows.len()),
      },
      Table {
        name: "FixedIxvmKeyV7::lookup_values".into(),
        r#type: arr_ty(3),
        rows: lookup_rows,
      },
      Table {
        name: "FixedIxvmKeyV7::circuit_inputs".into(),
        r#type: idx_ty.clone(),
        rows: idx_rows(circuit_rows.len()),
      },
      Table {
        name: "FixedIxvmKeyV7::circuit_values".into(),
        r#type: arr_ty(13),
        rows: circuit_rows,
      },
      Table {
        name: "FixedIxvmKeyV7::tlimb_inputs".into(),
        r#type: idx_ty.clone(),
        rows: idx_rows(tlimb_rows.len()),
      },
      Table {
        name: "FixedIxvmKeyV7::tlimb_values".into(),
        r#type: arr_ty(8),
        rows: tlimb_rows,
      },
      Table {
        name: "FixedIxvmKeyV7::prep_cap_inputs".into(),
        r#type: idx_ty,
        rows: idx_rows(prep_cap_rows.len()),
      },
      Table {
        name: "FixedIxvmKeyV7::prep_cap_values".into(),
        r#type: arr_ty(8),
        rows: prep_cap_rows,
      },
    ];

    let maps = vec![
      Map {
        name: format!("{FIXED_IXVM_V7_PREFIX}{MAP_NODE_SUFFIX}"),
        params: vec![Type::Field],
        result: sys_node_ty,
        input: 0,
        output: 1,
      },
      Map {
        name: format!("{FIXED_IXVM_V7_PREFIX}{MAP_ID_SUFFIX}"),
        params: vec![Type::Field],
        result: Type::Field,
        input: 2,
        output: 3,
      },
      Map {
        name: format!("{FIXED_IXVM_V7_PREFIX}{MAP_LOOKUP_SUFFIX}"),
        params: vec![Type::Field],
        result: arr_ty(3),
        input: 4,
        output: 5,
      },
      Map {
        name: format!("{FIXED_IXVM_V7_PREFIX}{MAP_CIRCUIT_SUFFIX}"),
        params: vec![Type::Field],
        result: arr_ty(13),
        input: 6,
        output: 7,
      },
      Map {
        name: format!("{FIXED_IXVM_V7_PREFIX}{MAP_TLIMB_SUFFIX}"),
        params: vec![Type::Field],
        result: arr_ty(8),
        input: 8,
        output: 9,
      },
      Map {
        name: format!("{FIXED_IXVM_V7_PREFIX}{MAP_PREP_CAP_SUFFIX}"),
        params: vec![Type::Field],
        result: arr_ty(8),
        input: 10,
        output: 11,
      },
    ];

    let functions = vec![
      assert_digest_function(ASSERT_VK_DIGEST_CALLERS_V7[0], words),
      assert_digest_function(ASSERT_VK_DIGEST_CALLERS_V7[1], words),
      assert_digest_function(ASSERT_VK_DIGEST_CALLERS_V7[2], words),
    ];

    let sys_node_enum = Enum {
      name: "SystemDeserializeV7::SysNode".into(),
      constructors: vec![
        Constructor { name: "Const".into(), fields: vec![Type::Field] },
        Constructor {
          name: "Var".into(),
          fields: vec![Type::Field, Type::Field, Type::Field],
        },
        Constructor { name: "Public".into(), fields: vec![Type::Field] },
        Constructor { name: "IsFirstRow".into(), fields: vec![] },
        Constructor { name: "IsLastRow".into(), fields: vec![] },
        Constructor { name: "IsTransition".into(), fields: vec![] },
        Constructor {
          name: "Add".into(),
          fields: vec![Type::Field, Type::Field],
        },
        Constructor {
          name: "Sub".into(),
          fields: vec![Type::Field, Type::Field],
        },
        Constructor {
          name: "Mul".into(),
          fields: vec![Type::Field, Type::Field],
        },
        Constructor { name: "Neg".into(), fields: vec![Type::Field] },
      ],
    };

    Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      no_memoize: false,
      functions,
      enums: vec![sys_node_enum],
      tables,
      maps,
      entries: vec![Entry {
        name: ASSERT_VK_DIGEST_CALLERS_V7[0].into(),
        function: 0,
        inputs: vec![IoType::Tuple { items: vec![IoType::Field; 16] }],
        output: Some(IoType::Tuple { items: vec![] }),
      }],
    }
  }

  fn load_system(path: &str) -> System {
    let program = crate::load_program(Path::new(path)).unwrap();
    System::prepare(&program, ProtocolParameters::default()).unwrap()
  }

  #[test]
  fn detect_returns_none_for_non_fixed_programs() {
    for path in [GROUPING_FIXTURE, MEMORY_FIXTURE] {
      let loaded = crate::load_program(Path::new(path)).unwrap();
      assert_eq!(loaded.fixed_ixvm_key(), None);
      assert_eq!(
        FixedIxvmKeyInfo::detect(loaded.checked().program()).unwrap(),
        None
      );
    }
  }

  #[test]
  fn detect_verify_execute_and_codegen_synthetic_fixed_ixvm_program() {
    let grouping = load_system(GROUPING_FIXTURE);
    let memory = load_system(MEMORY_FIXTURE);

    let (grouping_sys, _, _) = stark_key::from_bytes(grouping.key()).unwrap();
    let program = synthetic_fixed_program(grouping.key());
    let info = FixedIxvmKeyInfo::detect(&program).unwrap().unwrap();
    let expected_digest = *ix_common::address::Address::hash(grouping.key()).as_bytes();
    assert_eq!(info.vk_digest, expected_digest);
    assert_eq!(info.system_vk_digest, grouping_sys.vk_digest);
    assert_eq!(info.circuit_count, grouping_sys.circuits.len());
    assert!(info.circuit_count > 0);
    assert!(info.node_count > 0);
    assert_eq!(info.tlimb_count, 19 + 7 * info.circuit_count);

    // Honest VK & digest checks pass.
    info.verify_digest(&expected_digest).unwrap();
    info.verify_against_vk(grouping.key()).unwrap();

    // Negative control 1: wrong kind=0 VK (different system) rejected fail-closed.
    let err = info.verify_against_vk(memory.key()).unwrap_err();
    assert!(err.contains("pins IxVM VK digest"), "{err}");

    // Negative control 2: 1-bit flipped kind=0 digest rejected fail-closed.
    let mut bad_digest = expected_digest;
    bad_digest[7] ^= 1;
    assert!(info.verify_digest(&bad_digest).is_err());

    // Execute the checked bytecode: honest digest accepted, wrong digest rejected.
    let checked = program.clone().check_field::<Val>().unwrap();
    let hints = checked.prepare_hints(&[]).unwrap();
    let honest_args: Vec<_> = digest_words(&expected_digest)
      .into_iter()
      .map(|w| checked.field().from_u64(u64::from(w)))
      .collect();
    hints.execute(ASSERT_VK_DIGEST_CALLERS_V6[0], honest_args.clone()).unwrap();

    let mut bad_args = honest_args;
    bad_args[3] =
      checked.field().from_u64(checked.field().to_u64(bad_args[3]) ^ 1);
    let exec_err = hints
      .execute(ASSERT_VK_DIGEST_CALLERS_V6[0], bad_args)
      .unwrap_err()
      .to_string();
    assert!(
      exec_err.contains("fixed ixvm vk: digest word 3 mismatch"),
      "{exec_err}"
    );

    // Execute fixed-table map lookups (`SysNode` enum + 13-field `circuit_values`).
    let zero = checked.field().from_u64(0);
    let probe = hints.execute("FixedIxvmKey::probe_maps", vec![zero]).unwrap();
    assert_eq!(probe.output.len(), 1);

    // Native codegen (`aiur-codegen`) compiles enum-valued + wide fixed tables cleanly.
    let generated =
      aiur_codegen::native_executor(&checked, "FixedAggrTest").unwrap();
    assert!(generated.contains("struct FixedAggrTest;"));
    assert!(generated.contains(checked.native_fingerprint()));
    assert!(generated.contains("rt.map("));

    // Also verify `memory.ixa` (exercising both `HAS_COMMIT == 0` and `1` paths).
    let mem_program = synthetic_fixed_program(memory.key());
    let mem_info = FixedIxvmKeyInfo::detect(&mem_program).unwrap().unwrap();
    mem_info.verify_against_vk(memory.key()).unwrap();
    assert!(mem_info.verify_against_vk(grouping.key()).is_err());
    let mem_checked = mem_program.check_field::<Val>().unwrap();
    let mem_generated =
      aiur_codegen::native_executor(&mem_checked, "FixedAggrMemTest").unwrap();
    assert!(mem_generated.contains("struct FixedAggrMemTest;"));
  }

  #[test]
  fn detect_fails_closed_on_malformed_or_inconsistent_fixed_ixvm_programs() {
    let grouping = load_system(GROUPING_FIXTURE);
    let base = synthetic_fixed_program(grouping.key());

    // 1. Missing required map (`FixedIxvmKey::key_lookup`).
    let mut missing_map = base.clone();
    missing_map
      .maps
      .retain(|m| m.name != format!("{FIXED_IXVM_PREFIX}{MAP_LOOKUP_SUFFIX}"));
    assert!(FixedIxvmKeyInfo::detect(&missing_map).is_err());

    // 2. Missing `assert_vk_digest` caller (`aggr_range_root`).
    let mut missing_caller = base.clone();
    missing_caller
      .functions
      .retain(|f| f.name != ASSERT_VK_DIGEST_CALLERS_V6[2]);
    assert!(FixedIxvmKeyInfo::detect(&missing_caller).is_err());

    // 3. Disagreeing digest word between `aggr_verify_child_fixed` and `aggr_range_leaf`.
    let mut disagree = base.clone();
    if let Instruction::Literal { value, .. } =
      &mut disagree.functions[1].code[6]
    {
      *value ^= 1;
    }
    let err = FixedIxvmKeyInfo::detect(&disagree).unwrap_err();
    assert!(err.contains("disagrees"), "{err}");

    // 4. Deferred (`runtime_check = false`) digest assertion must be rejected.
    let mut deferred = base.clone();
    if let Instruction::AssertEq { runtime_check, .. } =
      &mut deferred.functions[0].code[1]
    {
      *runtime_check = false;
    }
    let err = FixedIxvmKeyInfo::detect(&deferred).unwrap_err();
    assert!(err.contains("runtime_check=false"), "{err}");

    // 5. Digest word exceeding u32::MAX must be rejected.
    let mut overflow = base.clone();
    if let Instruction::Literal { value, .. } =
      &mut overflow.functions[0].code[0]
    {
      *value = u64::from(u32::MAX) + 1;
    }
    assert!(FixedIxvmKeyInfo::detect(&overflow).is_err());

    // 6. Invalid `prep_cap_values` row count (2 instead of 0 or 4) rejected.
    let mut bad_prep = base.clone();
    bad_prep.tables[10].rows = vec![vec![0], vec![1]];
    bad_prep.tables[11].rows = vec![vec![0; 8], vec![0; 8]];
    assert!(FixedIxvmKeyInfo::detect(&bad_prep).is_err());

    // 7. Every key-independent constant row must hold its `buildTlimbs` value.
    for (row, expected, label) in CONST_TLIMBS_V6 {
      let mut bad_const = base.clone();
      bad_const.tables[9].rows[row] = u64_limb(expected ^ 4);
      let err = FixedIxvmKeyInfo::detect(&bad_const).unwrap_err();
      assert!(err.contains(&format!("tlimb_values[{row}] ({label})")), "{err}");
    }

    // 8. Stage-1 pinning limb other than 1 (e.g. an unpinned key's 0 or bogus 2).
    for bad_pin in [0u64, 2u64] {
      let mut unpinned = base.clone();
      unpinned.tables[9].rows[11] = u64_limb(bad_pin);
      let err = FixedIxvmKeyInfo::detect(&unpinned).unwrap_err();
      assert!(err.contains("tlimb_values[11] (stage-1 pinning)"), "{err}");
    }

    // 9. Each shape limb of the last circuit must match `circuit_values`.
    let last = base.tables[7].rows.len() - 1;
    for (j, name) in SHAPE_LIMB_NAMES.iter().enumerate() {
      let row = SHAPE_TLIMB_BASE_V6 + 7 * last + j;
      let mut bad_shape = base.clone();
      bad_shape.tables[9].rows[row][0] ^= 1;
      let err = FixedIxvmKeyInfo::detect(&bad_shape).unwrap_err();
      assert!(
        err.contains(&format!("tlimb_values[{row}] (circuit {last} {name})")),
        "{err}"
      );
    }

    // 10. `circuit_values` stage-2 width inconsistent with its lookup count.
    let mut bad_s2w = base.clone();
    bad_s2w.tables[7].rows[0][11] += EXT_DEGREE_V6;
    let err = FixedIxvmKeyInfo::detect(&bad_s2w).unwrap_err();
    assert!(err.contains("circuit_values[0] stage_2_width"), "{err}");

    // 11. Tampered `tlimb_values[14..18]` (`system_vk_digest`) rejected.
    let mut bad_tlimb = base.clone();
    bad_tlimb.tables[9].rows[14][0] ^= 1;
    let info = FixedIxvmKeyInfo::detect(&bad_tlimb).unwrap().unwrap();
    let err = info.verify_against_vk(grouping.key()).unwrap_err();
    assert!(err.contains("system vk_digest"), "{err}");

    let mut bad_tlimb_hi = base.clone();
    bad_tlimb_hi.tables[9].rows[17][7] ^= 1;
    let info_hi = FixedIxvmKeyInfo::detect(&bad_tlimb_hi).unwrap().unwrap();
    let err = info_hi.verify_against_vk(grouping.key()).unwrap_err();
    assert!(err.contains("system vk_digest"), "{err}");

    // 12. Tampered `tlimb_values[18]` (`baked_circuits`) rejected fail-closed.
    let mut bad_circuits = base.clone();
    bad_circuits.tables[9].rows[18][0] ^= 1;
    let err = FixedIxvmKeyInfo::detect(&bad_circuits).unwrap_err();
    assert!(err.contains("tlimb_values[18]"), "{err}");

    // 13. Stale layout-6 (`18 + 7 * n`, missing `rows[11]` stage-1 pinning) rejected.
    let mut stale_layout6 = base;
    stale_layout6.tables[9].rows.remove(11);
    stale_layout6.tables[8].rows.pop();
    let err = FixedIxvmKeyInfo::detect(&stale_layout6).unwrap_err();
    assert!(err.contains("expected 19 + 7 *"), "{err}");
  }

  #[test]
  fn detect_verify_and_fail_closed_for_v7_ext_degree_5_fixed_ixvm_programs() {
    use crate::v7::V7System;
    use aiur::trace::stark::V7Parameters;

    let grouping_prog = crate::load_program(Path::new(GROUPING_FIXTURE)).unwrap();
    let memory_prog = crate::load_program(Path::new(MEMORY_FIXTURE)).unwrap();
    let grouping_v6 = load_system(GROUPING_FIXTURE);
    let grouping_v7 =
      V7System::prepare(&grouping_prog, V7Parameters::INNER_DEFAULT).unwrap();
    let memory_v7 =
      V7System::prepare(&memory_prog, V7Parameters::INNER_DEFAULT).unwrap();
    let grouping_vk = grouping_v7.vk_bytes().unwrap();
    let memory_vk = memory_v7.vk_bytes().unwrap();

    let (sys_g, _) = stark_verifier::v7::v7_vk_from_bytes(&grouping_vk).unwrap();
    let base = synthetic_fixed_v7_program(&grouping_vk);
    let info = FixedIxvmKeyInfo::detect(&base).unwrap().unwrap();
    assert_eq!(info.ext_degree(), Ok(EXT_DEGREE_V7));
    assert!(info.is_v7());
    assert_eq!(
      info.vk_digest,
      *ix_common::address::Address::hash(&grouping_vk).as_bytes()
    );
    assert_eq!(info.system_vk_digest, sys_g.vk_digest);
    assert_eq!(info.circuit_count, sys_g.circuits.len());
    assert_eq!(info.tlimb_count, SHAPE_TLIMB_BASE_V7 + 7 * info.circuit_count);

    // Honest v7 VK passes; wrong v7 VK and cross-protocol v6 VK fail closed.
    info.verify_against_vk(&grouping_vk).unwrap();
    assert!(info.verify_against_vk(&memory_vk).is_err());
    assert!(info.verify_against_vk(grouping_v6.key()).is_err());

    // Memory fixture (also checks prep_cap handling for v7).
    let mem_prog = synthetic_fixed_v7_program(&memory_vk);
    let mem_info = FixedIxvmKeyInfo::detect(&mem_prog).unwrap().unwrap();
    assert_eq!(mem_info.ext_degree(), Ok(EXT_DEGREE_V7));
    mem_info.verify_against_vk(&memory_vk).unwrap();
    assert!(mem_info.verify_against_vk(&grouping_vk).is_err());

    // Negative controls on v7 fixed VK:
    // 1. Every v7 constant limb must hold its expected value.
    for (row, expected, label) in CONST_TLIMBS_V7 {
      let mut bad = base.clone();
      bad.tables[9].rows[row] = u64_limb(expected ^ 4);
      let err = FixedIxvmKeyInfo::detect(&bad).unwrap_err();
      assert!(err.contains(&format!("tlimb_values[{row}] ({label})")), "{err}");
    }

    // 2. v6 stage_2_width (degree 3 instead of 5) rejected in v7 table.
    let mut bad_s2w = base.clone();
    bad_s2w.tables[7].rows[0][11] =
      stage2_width(bad_s2w.tables[7].rows[0][6], bad_s2w.tables[7].rows[0][7], EXT_DEGREE_V6)
        .unwrap();
    let err = FixedIxvmKeyInfo::detect(&bad_s2w).unwrap_err();
    assert!(err.contains("circuit_values[0] stage_2_width"), "{err}");

    // 3. v6-sized 4-row prep_cap rejected in v7 (must be 0 or 8).
    let mut bad_prep = base.clone();
    bad_prep.tables[10].rows = (0..4).map(|i| vec![i]).collect();
    bad_prep.tables[11].rows = vec![vec![0; 8]; 4];
    let err = FixedIxvmKeyInfo::detect(&bad_prep).unwrap_err();
    assert!(err.contains("expected 0 or 8"), "{err}");

    // 4. Tampered v7 system_vk_digest fails verify_against_vk.
    let mut bad_digest = base.clone();
    bad_digest.tables[9].rows[15][0] ^= 1;
    let bad_info = FixedIxvmKeyInfo::detect(&bad_digest).unwrap().unwrap();
    let err = bad_info.verify_against_vk(&grouping_vk).unwrap_err();
    assert!(err.contains("system vk_digest"), "{err}");

    // 5. v6 prefix with v7 extension degree (5) and v7 layout also works cleanly.
    let mut shared_prefix = base;
    for t in &mut shared_prefix.tables {
      t.name = t.name.replace(FIXED_IXVM_V7_PREFIX, FIXED_IXVM_PREFIX);
    }
    for m in &mut shared_prefix.maps {
      m.name = m.name.replace(FIXED_IXVM_V7_PREFIX, FIXED_IXVM_PREFIX);
    }
    let shared_info = FixedIxvmKeyInfo::detect(&shared_prefix).unwrap().unwrap();
    assert_eq!(shared_info.ext_degree(), Ok(EXT_DEGREE_V7));
    shared_info.verify_against_vk(&grouping_vk).unwrap();

    // 6. Grid-aligned `{2^16, 2^12}` Protocol v7 fixed-VK tables: detect, verify_against_vk,
    //    and fail-closed tamper rejection on non-zero padding slots!
    let mut grid = synthetic_fixed_v7_program(&memory_vk);
    let orig_node_w = grid.tables[1].rows.first().map_or(4, Vec::len);
    let node_rows = std::mem::take(&mut grid.tables[1].rows);
    let node_grid = 65536usize;
    grid.tables[0].rows = (0..node_grid).map(|i| vec![i as u64]).collect();
    grid.tables[1].rows = (0..node_grid)
      .map(|q| {
        let mut row = Vec::with_capacity(orig_node_w * 4);
        for s in 0..4 {
          if let Some(nr) = node_rows.get(q * 4 + s) {
            row.extend_from_slice(nr);
          } else {
            row.extend(std::iter::repeat_n(0u64, orig_node_w));
          }
        }
        row
      })
      .collect();
    let id_rows = std::mem::take(&mut grid.tables[3].rows);
    let id_grid = 65536usize;
    grid.tables[2].rows = (0..id_grid).map(|i| vec![i as u64]).collect();
    grid.tables[3].rows = (0..id_grid)
      .map(|q| {
        vec![
          id_rows.get(q * 2).map_or(0, |r| r[0]),
          id_rows.get(q * 2 + 1).map_or(0, |r| r[0]),
        ]
      })
      .collect();
    for (in_idx, out_idx, width) in [(4usize, 5usize, 3usize), (6, 7, 13), (8, 9, 8)] {
      let cur = grid.tables[out_idx].rows.len();
      grid.tables[in_idx].rows = (0..4096).map(|i| vec![i as u64]).collect();
      grid.tables[out_idx]
        .rows
        .extend(std::iter::repeat_n(vec![0u64; width], 4096 - cur));
    }
    if !grid.tables[11].rows.is_empty() {
      let cur = grid.tables[11].rows.len();
      grid.tables[10].rows = (0..4096).map(|i| vec![i as u64]).collect();
      grid.tables[11]
        .rows
        .extend(std::iter::repeat_n(vec![0u64; 8], 4096 - cur));
    }
    let grid_info = FixedIxvmKeyInfo::detect(&grid).unwrap().unwrap();
    assert_eq!(grid_info, mem_info);
    grid_info.verify_against_vk(&memory_vk).unwrap();
    assert!(grid_info.verify_against_vk(&grouping_vk).is_err());

    // Tampering any padding slot in grid-aligned tables must fail closed.
    let mut bad_pad_node = grid.clone();
    bad_pad_node.tables[1].rows[node_grid - 1][0] = 1;
    assert!(FixedIxvmKeyInfo::detect(&bad_pad_node).is_err());

    let mut bad_pad_id = grid.clone();
    bad_pad_id.tables[3].rows[id_grid - 1][1] = 1;
    assert!(FixedIxvmKeyInfo::detect(&bad_pad_id).is_err());

    let mut bad_pad_circ = grid.clone();
    bad_pad_circ.tables[7].rows[4095][8] = 1;
    assert!(FixedIxvmKeyInfo::detect(&bad_pad_circ).is_err());

    let mut bad_pad_tlimb = grid.clone();
    bad_pad_tlimb.tables[9].rows[4095][0] = 1;
    assert!(FixedIxvmKeyInfo::detect(&bad_pad_tlimb).is_err());
  }
}

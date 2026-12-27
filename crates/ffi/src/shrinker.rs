//! Retired legacy Endpoint 1 `Fp^3` (`IXSTARK6\0`) STARK shrinker FFI exports
//! plus external verifying-key structural validation (`rs_stark_key_validate_v6`).
//!
//! Legacy Protocol `v6` (`Fp^3` + BLAKE3, `IXSTARK6\0` v1/v2/v3) was retired in
//! `Ix 0.6.0` in favor of Pure `v7` (`Fp^5` + `BLAKE2b-512` `F9 00` / `F9 02`)
//! and `< 500 KiB` `CertiWHIR` (`F9 04` / `F9 05`). All 8 `rs_stark_shrinker_*`
//! `extern "C"` symbols remain solely as fail-closed stubs so link closure stays
//! intact.

use lean_ffi::object::{
  LeanBorrowed, LeanByteArray, LeanIOResult, LeanOwned, LeanString,
};

const RETIRED_V6_SHRINKER_ERR: &str =
  "Protocol v6 Endpoint 1 STARK shrinker (IXSTARK6) was retired in Ix 0.6.0; \
   use Pure v7 (F9 00 / F9 02) + CertiWHIR (F9 04 / F9 05)";

#[cfg(test)]
fn retired_v6_shrinker_result<T>() -> Result<T, String> {
  Err(RETIRED_V6_SHRINKER_ERR.into())
}

#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_shrink_aiur(
  _outer_artifact: LeanString<LeanBorrowed<'_>>,
  _expected_outer_digest: LeanByteArray<LeanBorrowed<'_>>,
  _hop1_artifact: LeanString<LeanBorrowed<'_>>,
  _hop1_layout_path: LeanString<LeanBorrowed<'_>>,
  _inner_vk: LeanByteArray<LeanBorrowed<'_>>,
  _inner_claims: LeanByteArray<LeanBorrowed<'_>>,
  _inner_proof: LeanByteArray<LeanBorrowed<'_>>,
  _is_zk: bool,
  _profile: u8,
  _has_device: bool,
  _device: u32,
  _wide_export_bin: LeanString<LeanBorrowed<'_>>,
  _wide_export_cache: LeanString<LeanBorrowed<'_>>,
  _spill_dir: LeanString<LeanBorrowed<'_>>,
  _pins: LeanString<LeanBorrowed<'_>>,
  _dev_keys: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_V6_SHRINKER_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_verify_aiur(
  _outer_artifact: LeanString<LeanBorrowed<'_>>,
  _expected_outer_digest: LeanByteArray<LeanBorrowed<'_>>,
  _hop1_artifact: LeanString<LeanBorrowed<'_>>,
  _hop1_layout_path: LeanString<LeanBorrowed<'_>>,
  _envelope: LeanByteArray<LeanBorrowed<'_>>,
  _expected_inner_vk_digest: LeanByteArray<LeanBorrowed<'_>>,
  _expected_claim_digest: LeanByteArray<LeanBorrowed<'_>>,
  _wide_export_bin: LeanString<LeanBorrowed<'_>>,
  _wide_export_cache: LeanString<LeanBorrowed<'_>>,
  _pins: LeanString<LeanBorrowed<'_>>,
  _dev_keys: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_V6_SHRINKER_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_verify_aiur_inputs(
  _outer_artifact: LeanString<LeanBorrowed<'_>>,
  _expected_outer_digest: LeanByteArray<LeanBorrowed<'_>>,
  _hop1_artifact: LeanString<LeanBorrowed<'_>>,
  _hop1_layout_path: LeanString<LeanBorrowed<'_>>,
  _envelope: LeanByteArray<LeanBorrowed<'_>>,
  _expected_inner_vk_digest: LeanByteArray<LeanBorrowed<'_>>,
  _expected_claim_digest: LeanByteArray<LeanBorrowed<'_>>,
  _wide_export_bin: LeanString<LeanBorrowed<'_>>,
  _wide_export_cache: LeanString<LeanBorrowed<'_>>,
  _pins: LeanString<LeanBorrowed<'_>>,
  _dev_keys: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_V6_SHRINKER_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_aiur_pins(
  _outer_artifact: LeanString<LeanBorrowed<'_>>,
  _expected_outer_digest: LeanByteArray<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_V6_SHRINKER_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_shrink_aiur_tiling2(
  _bundle_dir: LeanString<LeanBorrowed<'_>>,
  _inner_vk: LeanByteArray<LeanBorrowed<'_>>,
  _inner_claims: LeanByteArray<LeanBorrowed<'_>>,
  _inner_proof: LeanByteArray<LeanBorrowed<'_>>,
  _is_zk: bool,
  _profile: u8,
  _has_device: bool,
  _device: u32,
  _spill_dir: LeanString<LeanBorrowed<'_>>,
  _prover_cache_dir: LeanString<LeanBorrowed<'_>>,
  _pins: LeanString<LeanBorrowed<'_>>,
  _dev_keys: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_V6_SHRINKER_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_export_tiling2_pins(
  _bundle_dir: LeanString<LeanBorrowed<'_>>,
  _out_dir: LeanString<LeanBorrowed<'_>>,
  _has_device: bool,
  _device: u32,
  _prover_cache_dir: LeanString<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_V6_SHRINKER_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_verify_aiur_tiling2_pinned(
  _outer_vk_bytes: LeanByteArray<LeanBorrowed<'_>>,
  _expected_outer_vk_digest: LeanByteArray<LeanBorrowed<'_>>,
  _meta_json: LeanString<LeanBorrowed<'_>>,
  _expected_outer_meta_digest: LeanByteArray<LeanBorrowed<'_>>,
  _envelope: LeanByteArray<LeanBorrowed<'_>>,
  _expected_inner_vk_digest: LeanByteArray<LeanBorrowed<'_>>,
  _expected_claim_digest: LeanByteArray<LeanBorrowed<'_>>,
  _pins: LeanString<LeanBorrowed<'_>>,
  _dev_keys: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_V6_SHRINKER_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_verify_aiur_tiling2_pinned_inputs(
  _outer_vk_bytes: LeanByteArray<LeanBorrowed<'_>>,
  _expected_outer_vk_digest: LeanByteArray<LeanBorrowed<'_>>,
  _meta_json: LeanString<LeanBorrowed<'_>>,
  _expected_outer_meta_digest: LeanByteArray<LeanBorrowed<'_>>,
  _envelope: LeanByteArray<LeanBorrowed<'_>>,
  _expected_inner_vk_digest: LeanByteArray<LeanBorrowed<'_>>,
  _expected_claim_digest: LeanByteArray<LeanBorrowed<'_>>,
  _pins: LeanString<LeanBorrowed<'_>>,
  _dev_keys: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_V6_SHRINKER_ERR)
}

/// Validate a raw Protocol `v6` Multi-STARK external verifying key on the host
/// via `stark_key::from_bytes` (structural DAG, derived degrees, blowup budget,
/// `lookup_prefix_len`, `Stage2` isolation, canonical `vk_digest`, preprocessed
/// trailer, and full Protocol `v6` security floor), `admitted_budget`, and
/// unsegmented-ROM rejection (blocking multi-shard ROM equivocation inside
/// Shape-17 `Aggregation::aggr_dynamic_link`), and return its 32-byte BLAKE3
/// content digest (matching Shape 17 `Aggregation.lean:1408` `ext_vk_addr`).
pub(crate) fn validate_external_vk_v6(
  bytes: &[u8],
) -> Result<[u8; 32], String> {
  let (system, _, _) = stark_key::from_bytes(bytes)?;
  let _ = stark_key::admission::admitted_budget(&system)?;
  if aiur::trace::stark::batch::has_unsegmented_rom(&system.circuits) {
    return Err(
      "external verifying key contains an unsegmented ROM circuit \
       (unsupported by multi-shard in-circuit Aggregation::aggr_dynamic_link)"
        .into(),
    );
  }
  if aiur::trace::stark::batch::has_dynamic_vk_unsafe_weight(&system.circuits) {
    return Err(
      "external verifying key contains an unsafe CALL/ROM lookup weight shape \
       (excess per-row send sum, non-canonical pull, or multi-lane preprocessed pull)"
        .into(),
    );
  }
  Ok(*blake3::hash(bytes).as_bytes())
}

#[unsafe(no_mangle)]
extern "C" fn rs_stark_key_validate_v6(
  vk_bytes: LeanByteArray<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  match validate_external_vk_v6(vk_bytes.as_bytes()) {
    Ok(digest) => LeanIOResult::ok(LeanByteArray::from_bytes(&digest)),
    Err(err) => LeanIOResult::error_string(&err),
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn retired_v6_shrinker_ffi_fails_closed() {
    let err = retired_v6_shrinker_result::<()>().unwrap_err();
    assert!(err.contains("Protocol v6") && err.contains("retired"), "{err}");
    assert!(err.contains("IXSTARK6") && err.contains("CertiWHIR"), "{err}");
  }

  fn sample_v6_vk_bytes() -> Vec<u8> {
    use aiur::trace::stark::{MEMSEG, Parameters};
    const ROM_CHANNEL: u64 = 2;
    use multi_stark::{
      expr::Expr,
      lookup::Lookup,
      p3_field::PrimeCharacteristicRing,
      p3_matrix::dense::RowMajorMatrix,
      system::{CircuitInputs, System},
      types::{GoldilocksBlake3V6Config, Val},
    };
    let cp = Parameters::DEFAULT.commitment();
    let fp = Parameters::DEFAULT.fri();
    let (system, _pk) = System::new(
      GoldilocksBlake3V6Config::new(cp, fp).with_stage_1_pinning(true),
      [
        // Canonical scalar segmented `<ROM:2>` (`main_width = 5`, non-preprocessed).
        CircuitInputs {
          main_width: 5,
          constraints: vec![
            Expr::main(1) * (Expr::main(1) - Expr::constant(Val::ONE)),
            Expr::main(0) * (Expr::constant(Val::ONE) - Expr::main(1)),
            Expr::IsTransition
              * Expr::main_next(1)
              * (Expr::main(1) - Expr::constant(Val::ONE)),
            Expr::IsTransition
              * Expr::main_next(1)
              * (Expr::main_next(2) - Expr::main(2) - Expr::constant(Val::ONE)),
          ],
          lookups: vec![
            Lookup::pull(
              Expr::main(0),
              vec![
                Val::from_u64(ROM_CHANNEL).into(),
                Val::from_u64(2).into(),
                Expr::main(2),
                Expr::main(3),
                Expr::main(4),
              ],
            ),
            Lookup::push(
              Expr::main(1),
              vec![
                Val::from_u64(MEMSEG).into(),
                Val::from_u64(2).into(),
                Expr::main(2),
              ],
            ),
            Lookup::pull(
              Expr::main(1),
              vec![
                Val::from_u64(MEMSEG).into(),
                Val::from_u64(2).into(),
                Expr::main(2) + Expr::constant(Val::ONE),
              ],
            ),
          ],
          ..Default::default()
        },
        // Read-only fixed table (`preprocessed_height = 2`, args only read Preprocessed).
        CircuitInputs {
          main_width: 1,
          preprocessed: Some(RowMajorMatrix::new_col(vec![Val::ZERO; 2])),
          lookups: vec![Lookup::pull(
            Expr::main(0),
            vec![Val::from_u64(3).into(), Expr::preprocessed(0)],
          )],
          ..Default::default()
        },
      ],
    );
    stark_key::to_bytes(&system, cp, fp)
  }

  #[test]
  fn external_vk_v6_host_validation_rejects_malformed_and_tampered_keys() {
    assert!(validate_external_vk_v6(&[]).is_err());
    assert!(validate_external_vk_v6(&[0u8; 64]).is_err());
    let vk_bytes = sample_v6_vk_bytes();
    // Production-floor fixture VK must pass and return its exact BLAKE3 digest.
    let digest = validate_external_vk_v6(&vk_bytes)
      .expect("production-floor v6 VK must pass");
    assert_eq!(digest, *blake3::hash(&vk_bytes).as_bytes());
    // Tampered vk_digest header byte must be rejected.
    let mut tampered = vk_bytes.clone();
    tampered[6] ^= 1;
    assert!(
      validate_external_vk_v6(&tampered).is_err(),
      "tampered vk_digest must be rejected"
    );
    // Below-floor parameters (weak num_queries=16, query_pow=0) must be rejected.
    let (system, cp, mut weak_fp) =
      stark_key::from_bytes(&vk_bytes).expect("decode fixture VK");
    weak_fp.num_queries = 16;
    weak_fp.query_proof_of_work_bits = 0;
    let weak_bytes = stark_key::to_bytes(&system, cp, weak_fp);
    assert!(
      validate_external_vk_v6(&weak_bytes).is_err(),
      "below-floor VK must be rejected by production validate_external_vk_v6"
    );
  }

  /// Build a self-consistent single-circuit Protocol v6 VK (valid header,
  /// default 128-bit floor params with `log_blowup = 2, stage_1_pinning = 1`,
  /// canonical `vk_digest`, and optional preprocessed commitment) for
  /// adversarial admission & `quotientFits` negative controls.
  fn build_raw_v6_vk(
    main_width: u16,
    prep_width: u16,
    prep_height: u32,
    max_constraint_degree: u16,
    nodes: &[(u8, &[u8])],
    zeros: &[u16],
  ) -> Vec<u8> {
    use aiur::trace::stark::Parameters;
    use multi_stark::{
      p3_field::PrimeCharacteristicRing,
      types::{ExtVal3, Val},
    };
    let cp = Parameters::DEFAULT.commitment();
    let fp = Parameters::DEFAULT.fri();
    let mut buf = Vec::new();
    buf.extend_from_slice(&stark_key::KEY_LAYOUT_VERSION.to_le_bytes());
    buf.extend_from_slice(&3u16.to_le_bytes()); // extension_degree = 3
    buf.extend_from_slice(&1u16.to_le_bytes()); // FriBatching::Tensor
    let digest_off = buf.len();
    buf.extend_from_slice(&[0u8; 32]); // placeholder vk_digest
    buf.extend_from_slice(&u16::try_from(cp.log_blowup).unwrap().to_le_bytes());
    buf.extend_from_slice(&u16::try_from(cp.cap_height).unwrap().to_le_bytes());
    buf.extend_from_slice(
      &u16::try_from(fp.log_final_poly_len).unwrap().to_le_bytes(),
    );
    buf.extend_from_slice(
      &u16::try_from(fp.max_log_arity).unwrap().to_le_bytes(),
    );
    buf
      .extend_from_slice(&u16::try_from(fp.num_queries).unwrap().to_le_bytes());
    buf.extend_from_slice(
      &u16::try_from(fp.commit_proof_of_work_bits).unwrap().to_le_bytes(),
    );
    buf.extend_from_slice(
      &u16::try_from(fp.query_proof_of_work_bits).unwrap().to_le_bytes(),
    );
    buf.extend_from_slice(&1u16.to_le_bytes()); // stage_1_pinning = 1
    buf.extend_from_slice(&1u16.to_le_bytes()); // 1 circuit
    buf.extend_from_slice(&main_width.to_le_bytes());
    buf.extend_from_slice(&prep_width.to_le_bytes());
    buf.extend_from_slice(&prep_height.to_le_bytes());
    buf.extend_from_slice(&max_constraint_degree.to_le_bytes());
    buf.push(1u8); // lookup_group_size = 1
    buf.extend_from_slice(&u16::try_from(nodes.len()).unwrap().to_le_bytes());
    buf.extend_from_slice(&0u16.to_le_bytes()); // lookup_prefix_len = 0
    for &(tag, payload) in nodes {
      buf.push(tag);
      buf.extend_from_slice(payload);
    }
    buf.extend_from_slice(&u16::try_from(zeros.len()).unwrap().to_le_bytes());
    for &z in zeros {
      buf.extend_from_slice(&z.to_le_bytes());
    }
    buf.extend_from_slice(&0u16.to_le_bytes()); // lookup_count = 0
    if prep_height > 0 {
      // cap_height = 0 => 1 root (32 bytes) and preprocessed_indices = [Some(0)]
      buf.push(1u8);
      buf.extend_from_slice(&1u16.to_le_bytes());
      buf.extend_from_slice(&[0x11u8; 32]);
      buf.extend_from_slice(&0u16.to_le_bytes());
    } else {
      buf.push(0u8);
      buf.extend_from_slice(&0xFFFFu16.to_le_bytes());
    }
    // Compute the exact canonical vk_digest by mirroring multi-stark's preimage
    // or decoding via multi_stark::system::Circuit if needed.
    let mut parsed_nodes = Vec::with_capacity(nodes.len());
    let mut degrees = Vec::with_capacity(nodes.len());
    for &(tag, payload) in nodes {
      let (node, deg): (multi_stark::graph::Node<Val>, u32) = match tag {
        2 => (multi_stark::graph::Node::Public(u32::from(payload[0])), 0),
        5 => (multi_stark::graph::Node::IsTransition, 0),
        12 => {
          let col = u16::from_le_bytes([payload[0], payload[1]]);
          (
            multi_stark::graph::Node::Var(multi_stark::expr::ColRef {
              source: multi_stark::expr::Source::Main,
              offset: multi_stark::expr::RowOffset::Current,
              index: u32::from(col),
            }),
            1,
          )
        },
        14 => {
          let col = u16::from_le_bytes([payload[0], payload[1]]);
          (
            multi_stark::graph::Node::Var(multi_stark::expr::ColRef {
              source: multi_stark::expr::Source::Stage2,
              offset: multi_stark::expr::RowOffset::Current,
              index: u32::from(col),
            }),
            1,
          )
        },
        8 => {
          let a = u16::from_le_bytes([payload[0], payload[1]]);
          let b = u16::from_le_bytes([payload[2], payload[3]]);
          (
            multi_stark::graph::Node::Mul(
              multi_stark::graph::NodeId(u32::from(a)),
              multi_stark::graph::NodeId(u32::from(b)),
            ),
            degrees[usize::from(a)] + degrees[usize::from(b)],
          )
        },
        _ => (multi_stark::graph::Node::Const(Val::ZERO), 0),
      };
      parsed_nodes.push(node);
      degrees.push(deg);
    }
    let user_max =
      zeros.iter().map(|&z| degrees[usize::from(z)]).max().unwrap_or(0);
    let circ = multi_stark::system::Circuit {
      graph: multi_stark::graph::ConstraintGraph {
        nodes: parsed_nodes,
        degrees,
        zeros: zeros
          .iter()
          .map(|&z| multi_stark::graph::NodeId(u32::from(z)))
          .collect(),
        lookups: vec![],
        lookup_prefix_len: 0,
        max_constraint_degree: user_max,
      },
      main_width: usize::from(main_width),
      preprocessed: None,
      preprocessed_width: usize::from(prep_width),
      preprocessed_height: prep_height as usize,
      num_lookups: 0,
      stage_2_width: 3,
      num_publics: 12,
      lookup_group_size: 1,
      constraint_count: zeros.len() + 3,
      max_constraint_degree: usize::from(max_constraint_degree),
    };
    let vk_digest =
      multi_stark::system::compute_vk_digest::<Val, ExtVal3>(&[circ]);
    buf[digest_off..digest_off + 32].copy_from_slice(&vk_digest);
    buf
  }

  #[test]
  fn external_vk_v6_rejects_all_four_admission_and_quotient_attacks() {
    // Attack 1: 65-node `isTransition^(2^64)` graph (`zeros = [64]`,
    // `max_constraint_degree = 1`) fails `check_quotient_fits`.
    let mut mul_payloads: Vec<[u8; 4]> = Vec::new();
    for i in 0..64u16 {
      let mut p = [0u8; 4];
      p[..2].copy_from_slice(&i.to_le_bytes());
      p[2..].copy_from_slice(&i.to_le_bytes());
      mul_payloads.push(p);
    }
    let mut is_trans_nodes: Vec<(u8, &[u8])> = vec![(5, &[])]; // IsTransition
    for p in &mul_payloads {
      is_trans_nodes.push((8, p.as_slice())); // Mul(i, i)
    }
    let atk1 = build_raw_v6_vk(1, 0, 0, 1, &is_trans_nodes, &[64]);
    let err1 = validate_external_vk_v6(&atk1)
      .expect_err("Attack 1 (isTransition^(2^64)) must be rejected");
    assert!(err1.contains("quotient chunks"), "{err1}");

    // Attack 2: `main_width == 0` passes `stark_key::from_bytes` alone,
    // yet MUST be rejected by `validate_external_vk_v6` via `admitted_budget`!
    let atk2 = build_raw_v6_vk(0, 0, 0, 1, &[], &[]);
    assert!(
      stark_key::from_bytes(&atk2).is_ok(),
      "Attack 2 isolates admitted_budget (main_width == 0)"
    );
    let err2 = validate_external_vk_v6(&atk2)
      .expect_err("Attack 2 (main_width == 0) must be rejected");
    assert!(err2.contains("main width false"), "{err2}");

    // Attack 3: `preprocessed_height = 2^31` at `log_blowup = 2` (exceeds
    // `2^(32 - 2) = 2^30`) passes `stark_key::from_bytes` alone, yet MUST be
    // rejected by `validate_external_vk_v6` via `admitted_budget`!
    let atk3 = build_raw_v6_vk(1, 1, 1u32 << 31, 1, &[], &[]);
    assert!(
      stark_key::from_bytes(&atk3).is_ok(),
      "Attack 3 isolates admitted_budget (preprocessed_height = 2^31 at log_blowup = 2)"
    );
    let err3 = validate_external_vk_v6(&atk3)
      .expect_err("Attack 3 (preprocessed_height = 2^31) must be rejected");
    assert!(err3.contains("admissible false"), "{err3}");

    // Attack 4: `zetaBound > ROUND_BUDGET` via 32-node dead `var^(2^31)` chain
    // (`zeros = []`, `max_constraint_degree = 1`, `main_width = 1`): passes
    // `stark_key::from_bytes` alone (`2^31 <= u32::MAX`), yet `5 * zetaBound >=
    // 5 * 2^62 > ROUND_BUDGET`, so `validate_external_vk_v6` MUST reject it!
    let idx0 = 0u16.to_le_bytes();
    let mut zeta_nodes: Vec<(u8, &[u8])> = vec![(12, &idx0)]; // Var(Main, Current, 0)
    for p in &mul_payloads[..31] {
      zeta_nodes.push((8, p.as_slice())); // Mul(i, i) -> degree 2^31 at node 31
    }
    let atk4 = build_raw_v6_vk(1, 0, 0, 1, &zeta_nodes, &[]);
    assert!(
      stark_key::from_bytes(&atk4).is_ok(),
      "Attack 4 isolates admitted_budget (zetaBound > ROUND_BUDGET)"
    );
    let err4 = validate_external_vk_v6(&atk4)
      .expect_err("Attack 4 (zetaBound > ROUND_BUDGET) must be rejected");
    assert!(err4.contains("pinning false"), "{err4}");

    // Attack 5 (Finding 30): `Public(0)` inside `zeros` (`zeros = [0]`),
    // unused `Public(0)` before plain `zeros = [1]`, and unused `Stage2(0)`
    // before plain `zeros = [1]` MUST all be rejected by `validate_external_vk_v6`!
    let pub0 = [0u8];
    let atk5a = build_raw_v6_vk(1, 0, 0, 0, &[(2, &pub0)], &[0]);
    let err5a = validate_external_vk_v6(&atk5a)
      .expect_err("Attack 5a (Public(0) in zeros) must be rejected");
    assert!(err5a.contains("constraintsPlainOk"), "{err5a}");

    let atk5b = build_raw_v6_vk(1, 0, 0, 1, &[(2, &pub0), (12, &idx0)], &[1]);
    let err5b = validate_external_vk_v6(&atk5b)
      .expect_err("Attack 5b (unused Public(0) before zeros) must be rejected");
    assert!(err5b.contains("constraintsPlainOk"), "{err5b}");

    let atk5c = build_raw_v6_vk(1, 0, 0, 1, &[(14, &idx0), (12, &idx0)], &[1]);
    let err5c = validate_external_vk_v6(&atk5c)
      .expect_err("Attack 5c (unused Stage2(0) before zeros) must be rejected");
    assert!(err5c.contains("constraintsPlainOk"), "{err5c}");
  }

  /// Regression test for Finding 17A Vector 2 (Shape-17 `aggr_dynamic_link`
  /// external VK host admission): `validate_external_vk_v6` MUST reject any
  /// external VK carrying an unsegmented `ROM = 2` circuit, a preprocessed
  /// `Periodic.Compact.circuit`-style circuit, or a `SingleCircuit.pack`-style
  /// circuit, while still admitting segmented `MEMSEG` VKs and read-only fixed
  /// map table VKs.
  #[test]
  fn external_vk_v6_rejects_unsegmented_rom_and_periodic_compact_keys() {
    use aiur::trace::stark::Parameters;
    use multi_stark::{
      expr::Expr,
      lookup::Lookup,
      p3_field::PrimeCharacteristicRing,
      p3_matrix::dense::RowMajorMatrix,
      system::{CircuitInputs, System},
      types::{GoldilocksBlake3V6Config, Val},
    };
    const ROM_CHANNEL: u64 = 2;

    let cp = Parameters::DEFAULT.commitment();
    let fp = Parameters::DEFAULT.fri();
    let build_vk = |circuits: Vec<CircuitInputs<Val>>| -> Vec<u8> {
      let (system, _pk) = System::new(
        GoldilocksBlake3V6Config::new(cp, fp).with_stage_1_pinning(true),
        circuits,
      );
      stark_key::to_bytes(&system, cp, fp)
    };

    // 1. Standalone unsegmented `<ROM:1>` (`preprocessed_height = 0`, no MEMSEG).
    let unseg_rom_vk = build_vk(vec![CircuitInputs {
      main_width: 3, // [addr, count, val]
      constraints: vec![],
      lookups: vec![Lookup::pull(
        Expr::main(1),
        vec![
          Expr::constant(Val::from_u64(ROM_CHANNEL)),
          Expr::constant(Val::ONE),
          Expr::main(0),
          Expr::main(2),
        ],
      )],
      ..Default::default()
    }]);
    assert!(
      stark_key::from_bytes(&unseg_rom_vk).is_ok(),
      "unsegmented ROM VK parses under stark_key::from_bytes"
    );
    let err = validate_external_vk_v6(&unseg_rom_vk)
      .expect_err("unsegmented ROM=2 external VK must be rejected");
    assert!(err.contains("unsegmented ROM"), "{err}");

    // 2. `Periodic.Compact.circuit`-style external VK (`preprocessed_height = 8`,
    //    args = [Var(Preprocessed, 2), Var(Preprocessed, 3), Var(Main, 1)],
    //    mult = Sub(0, Mul(Var(Preprocessed, 0), Var(Main, 0)))).
    let mut compact_prep = Val::zero_vec(8 * 4);
    for row in 0..8usize {
      compact_prep[row * 4] = Val::ONE;
      compact_prep[row * 4 + 2] = Val::from_u64(ROM_CHANNEL);
      compact_prep[row * 4 + 3] = Val::from_usize(row);
    }
    let compact_vk = build_vk(vec![CircuitInputs {
      main_width: 2,
      preprocessed: Some(RowMajorMatrix::new(compact_prep, 4)),
      constraints: vec![],
      lookups: vec![Lookup::push(
        Expr::constant(Val::ZERO) - Expr::preprocessed(0) * Expr::main(0),
        vec![Expr::preprocessed(2), Expr::preprocessed(3), Expr::main(1)],
      )],
      ..Default::default()
    }]);
    assert!(
      stark_key::from_bytes(&compact_vk).is_ok(),
      "Periodic.Compact VK parses under stark_key::from_bytes"
    );
    let err = validate_external_vk_v6(&compact_vk)
      .expect_err("Periodic.Compact-style external VK must be rejected");
    assert!(err.contains("unsegmented ROM"), "{err}");

    // 3. `SingleCircuit.pack`-style external VK (`preprocessed_height = 8`,
    //    args containing `Add(Const(1), Var(Main, 2))`).
    let single_vk = build_vk(vec![CircuitInputs {
      main_width: 3,
      preprocessed: Some(RowMajorMatrix::new(vec![Val::ONE; 8], 1)),
      constraints: vec![],
      lookups: vec![Lookup::push(
        Expr::preprocessed(0) * Expr::main(0),
        vec![Expr::preprocessed(0), Expr::constant(Val::ONE) + Expr::main(2)],
      )],
      ..Default::default()
    }]);
    let err = validate_external_vk_v6(&single_vk)
      .expect_err("SingleCircuit.pack-style external VK must be rejected");
    assert!(err.contains("unsegmented ROM"), "{err}");

    // 4. Positive control: read-only fixed map table (`preprocessed_height = 256`,
    //    `mult = Neg(Var(Main, 0))`, `args = [Const(3), Var(Preprocessed, 0),
    //    Var(Preprocessed, 1)]`) MUST STILL be accepted.
    let mut table_prep = Vec::with_capacity(256 * 2);
    for row in 0..256usize {
      table_prep.push(Val::from_usize(row));
      table_prep.push(Val::from_usize((row * row) & 0xff));
    }
    let fixed_map_vk = build_vk(vec![CircuitInputs {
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
    }]);
    let digest = validate_external_vk_v6(&fixed_map_vk)
      .expect("read-only fixed map table external VK must be accepted");
    assert_eq!(digest, *blake3::hash(&fixed_map_vk).as_bytes());

    // 5. Finding 31 negative controls: appending an inert zero-multiplicity
    //    `MEMSEG = 16` lookup to `unseg_rom_vk`, `compact_vk`, or `single_vk`,
    //    or using `Mul(Const(p - 1), count)` on `ROM = 2`, MUST still be
    //    rejected by `validate_external_vk_v6`!
    let inert_memseg = || {
      Lookup::push(
        Expr::constant(Val::ZERO),
        vec![
          Expr::constant(Val::from_u64(aiur::trace::stark::MEMSEG)),
          Expr::constant(Val::ONE),
          Expr::constant(Val::ZERO),
        ],
      )
    };

    let unseg_rom_spoof_vk = build_vk(vec![CircuitInputs {
      main_width: 3,
      constraints: vec![],
      lookups: vec![
        Lookup::pull(
          Expr::main(1),
          vec![
            Expr::constant(Val::from_u64(ROM_CHANNEL)),
            Expr::constant(Val::ONE),
            Expr::main(0),
            Expr::main(2),
          ],
        ),
        inert_memseg(),
      ],
      ..Default::default()
    }]);
    let err = validate_external_vk_v6(&unseg_rom_spoof_vk)
      .expect_err("unseg_rom_vk + inert MEMSEG spoof must be rejected");
    assert!(err.contains("unsegmented ROM"), "{err}");

    let mut compact_prep2 = Val::zero_vec(8 * 4);
    for row in 0..8usize {
      compact_prep2[row * 4] = Val::ONE;
      compact_prep2[row * 4 + 2] = Val::from_u64(ROM_CHANNEL);
      compact_prep2[row * 4 + 3] = Val::from_usize(row);
    }
    let compact_spoof_vk = build_vk(vec![CircuitInputs {
      main_width: 2,
      preprocessed: Some(RowMajorMatrix::new(compact_prep2, 4)),
      constraints: vec![],
      lookups: vec![
        Lookup::push(
          Expr::constant(Val::ZERO) - Expr::preprocessed(0) * Expr::main(0),
          vec![Expr::preprocessed(2), Expr::preprocessed(3), Expr::main(1)],
        ),
        inert_memseg(),
      ],
      ..Default::default()
    }]);
    let err = validate_external_vk_v6(&compact_spoof_vk)
      .expect_err("compact_vk + inert MEMSEG spoof must be rejected");
    assert!(err.contains("unsegmented ROM"), "{err}");

    let single_spoof_vk = build_vk(vec![CircuitInputs {
      main_width: 3,
      preprocessed: Some(RowMajorMatrix::new(vec![Val::ONE; 8], 1)),
      constraints: vec![],
      lookups: vec![
        Lookup::push(
          Expr::preprocessed(0) * Expr::main(0),
          vec![Expr::preprocessed(0), Expr::constant(Val::ONE) + Expr::main(2)],
        ),
        inert_memseg(),
      ],
      ..Default::default()
    }]);
    let err = validate_external_vk_v6(&single_spoof_vk)
      .expect_err("single_vk + inert MEMSEG spoof must be rejected");
    assert!(err.contains("unsegmented ROM"), "{err}");

    let neg_one = Val::ZERO - Val::ONE;
    let mul_neg1_rom_vk = build_vk(vec![CircuitInputs {
      main_width: 3,
      constraints: vec![],
      lookups: vec![Lookup::push(
        Expr::constant(neg_one) * Expr::main(1),
        vec![
          Expr::constant(Val::from_u64(ROM_CHANNEL)),
          Expr::constant(Val::ONE),
          Expr::main(0),
          Expr::main(2),
        ],
      )],
      ..Default::default()
    }]);
    let err = validate_external_vk_v6(&mul_neg1_rom_vk)
      .expect_err("Mul(Const(p-1), count) ROM=2 pull must be rejected");
    assert!(err.contains("unsegmented ROM"), "{err}");
  }
}

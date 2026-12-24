//! Verifies that all three shipped Endpoint 1 `OuterFriParams` profiles
//! (`COMPACT_400KB_BALANCED`, `COMPACT_400KB_FAST`, `ULTRA_COMPACT_400KB_ZK`,
//! defined in `stark_shrinker::params` since the Plonkish shrinker was removed),
//! their `AIUR_*_PARAMS` aliases, and `STAGE_1_PINNING_V6` match their Lean
//! mirrors in `Ix/Aiur/Parameters.lean` field-for-field.

use stark_shrinker::{
  AIUR_COMPACT_PARAMS, AIUR_DEFAULT_PARAMS, AIUR_FAST_PARAMS,
  AIUR_LB5_COMPACT_PARAMS, AIUR_LB5_DEFAULT_PARAMS, AIUR_LB5_FAST_PARAMS,
  AIUR_PROFILE_NAMES, AIUR_PROFILES, AIUR_TILING2_PROFILES,
  envelope::ShrinkMode, params::OuterFriParams,
};

const LEAN_PARAMETERS_PATH: &str =
  concat!(env!("CARGO_MANIFEST_DIR"), "/../../Ix/Aiur/Parameters.lean");

fn read_lean_parameters() -> String {
  std::fs::read_to_string(LEAN_PARAMETERS_PATH)
    .unwrap_or_else(|e| panic!("failed to read {LEAN_PARAMETERS_PATH}: {e}"))
}

/// Extract the declared field names of `structure <name> where` in order so
/// positional `⟨...⟩` constructor parsing cannot silently drift if fields are
/// reordered.
fn parse_structure_fields(source: &str, struct_name: &str) -> Vec<String> {
  let header = format!("structure {struct_name} where");
  let mut in_struct = false;
  let mut fields = Vec::new();
  for line in source.lines() {
    if !in_struct {
      if line.trim() == header {
        in_struct = true;
      }
      continue;
    }
    if line.trim().is_empty() || !line.starts_with("  ") {
      break;
    }
    let trimmed = line.trim();
    if trimmed.starts_with("--") {
      continue;
    }
    let field_name = trimmed
      .split(':')
      .next()
      .unwrap_or_else(|| {
        panic!("malformed field line in {struct_name}: {line}")
      })
      .trim()
      .to_owned();
    fields.push(field_name);
  }
  assert!(
    in_struct && !fields.is_empty(),
    "structure {struct_name} not found in {LEAN_PARAMETERS_PATH}"
  );
  fields
}

/// Extract a unique `def <name> : Nat := <value>` binding from `Parameters.lean`.
fn parse_nat_def(source: &str, def_name: &str) -> usize {
  let prefix = format!("def {def_name} : Nat := ");
  let mut values = source.lines().filter_map(|line| {
    let rest = line.trim().strip_prefix(&prefix)?;
    rest.split(|c: char| !c.is_ascii_digit()).next()?.parse::<usize>().ok()
  });
  let val = values.next().unwrap_or_else(|| {
    panic!("{def_name} not found in {LEAN_PARAMETERS_PATH}")
  });
  assert!(
    values.next().is_none(),
    "{def_name} defined more than once in {LEAN_PARAMETERS_PATH}"
  );
  val
}

/// Extract a unique `def <name> : <type_name> := ⟨n_0, ..., n_{k-1}⟩` tuple.
fn parse_tuple_def<const N: usize>(
  source: &str,
  def_name: &str,
  type_name: &str,
) -> [usize; N] {
  let prefix = format!("def {def_name} : {type_name} := ⟨");
  let mut matches = source.lines().filter_map(|line| {
    let rest = line.trim().strip_prefix(&prefix)?;
    let inner = rest.strip_suffix('⟩')?;
    let nums: Vec<usize> = inner
      .split(',')
      .map(|tok| {
        tok.trim().parse::<usize>().unwrap_or_else(|e| {
          panic!("non-integer field '{tok}' in {def_name}: {e}")
        })
      })
      .collect();
    assert_eq!(
      nums.len(),
      N,
      "{def_name} expected {N} fields, found {}: {nums:?}",
      nums.len()
    );
    let arr: [usize; N] = nums.try_into().unwrap();
    Some(arr)
  });
  let val = matches.next().unwrap_or_else(|| {
    panic!("{def_name} not found in {LEAN_PARAMETERS_PATH}")
  });
  assert!(
    matches.next().is_none(),
    "{def_name} defined more than once in {LEAN_PARAMETERS_PATH}"
  );
  val
}

fn assert_outer_fri_matches_lean(
  source: &str,
  label: &str,
  rust_params: OuterFriParams,
  commitment_def: &str,
  fri_def: &str,
) {
  let [log_blowup, cap_height] =
    parse_tuple_def::<2>(source, commitment_def, "CommitmentParameters");
  let [
    log_final_poly_len,
    max_log_arity,
    num_queries,
    commit_pow_bits,
    query_pow_bits,
  ] = parse_tuple_def::<5>(source, fri_def, "FriParameters");

  assert_eq!(
    log_blowup, rust_params.log_blowup,
    "{label}: log_blowup mismatch (Lean {commitment_def} vs Rust)"
  );
  assert_eq!(
    cap_height, rust_params.cap_height,
    "{label}: cap_height mismatch (Lean {commitment_def} vs Rust)"
  );
  assert_eq!(
    log_final_poly_len, rust_params.log_final_poly_len,
    "{label}: log_final_poly_len mismatch (Lean {fri_def} vs Rust)"
  );
  assert_eq!(
    max_log_arity, rust_params.max_log_arity,
    "{label}: max_log_arity mismatch (Lean {fri_def} vs Rust)"
  );
  assert_eq!(
    num_queries, rust_params.num_queries,
    "{label}: num_queries mismatch (Lean {fri_def} vs Rust)"
  );
  assert_eq!(
    commit_pow_bits, rust_params.commit_proof_of_work_bits,
    "{label}: commit_proof_of_work_bits mismatch (Lean {fri_def} vs Rust)"
  );
  assert_eq!(
    query_pow_bits, rust_params.query_proof_of_work_bits,
    "{label}: query_proof_of_work_bits mismatch (Lean {fri_def} vs Rust)"
  );
}

#[test]
fn ep1_lean_mirror_matches_all_shipped_profiles() {
  let source = read_lean_parameters();

  // Guard positional constructor field ordering in `Ix/Aiur/Parameters.lean`.
  assert_eq!(
    parse_structure_fields(&source, "CommitmentParameters"),
    vec!["logBlowup", "capHeight"],
    "CommitmentParameters field order changed in {LEAN_PARAMETERS_PATH}"
  );
  assert_eq!(
    parse_structure_fields(&source, "FriParameters"),
    vec![
      "logFinalPolyLen",
      "maxLogArity",
      "numQueries",
      "commitProofOfWorkBits",
      "queryProofOfWorkBits",
    ],
    "FriParameters field order changed in {LEAN_PARAMETERS_PATH}"
  );

  // Check all three canonical `OuterFriParams` constants against Lean.
  assert_outer_fri_matches_lean(
    &source,
    "OuterFriParams::COMPACT_400KB_BALANCED",
    OuterFriParams::COMPACT_400KB_BALANCED,
    "ep1BalancedCommitmentParameters",
    "ep1BalancedFriParameters",
  );
  assert_outer_fri_matches_lean(
    &source,
    "OuterFriParams::COMPACT_400KB_FAST",
    OuterFriParams::COMPACT_400KB_FAST,
    "ep1FastCommitmentParameters",
    "ep1FastFriParameters",
  );
  assert_outer_fri_matches_lean(
    &source,
    "OuterFriParams::ULTRA_COMPACT_400KB_ZK",
    OuterFriParams::ULTRA_COMPACT_400KB_ZK,
    "ep1CompactCommitmentParameters",
    "ep1CompactFriParameters",
  );

  // Check the shipped `AIUR_*_PARAMS` aliases equal the canonical constants
  // AND match the same Lean mirrors.
  assert_eq!(AIUR_DEFAULT_PARAMS, OuterFriParams::COMPACT_400KB_BALANCED);
  assert_eq!(AIUR_FAST_PARAMS, OuterFriParams::COMPACT_400KB_FAST);
  assert_eq!(AIUR_COMPACT_PARAMS, OuterFriParams::ULTRA_COMPACT_400KB_ZK);
  assert_outer_fri_matches_lean(
    &source,
    "AIUR_DEFAULT_PARAMS",
    AIUR_DEFAULT_PARAMS,
    "ep1BalancedCommitmentParameters",
    "ep1BalancedFriParameters",
  );
  assert_outer_fri_matches_lean(
    &source,
    "AIUR_FAST_PARAMS",
    AIUR_FAST_PARAMS,
    "ep1FastCommitmentParameters",
    "ep1FastFriParameters",
  );
  assert_outer_fri_matches_lean(
    &source,
    "AIUR_COMPACT_PARAMS",
    AIUR_COMPACT_PARAMS,
    "ep1CompactCommitmentParameters",
    "ep1CompactFriParameters",
  );

  // Check all three blowup-32 (lb=5) terminal outer FRI profiles against Lean.
  assert_eq!(
    AIUR_LB5_DEFAULT_PARAMS,
    OuterFriParams::COMPACT_400KB_BALANCED_LB5
  );
  assert_eq!(AIUR_LB5_FAST_PARAMS, OuterFriParams::COMPACT_400KB_FAST_LB5);
  assert_eq!(
    AIUR_LB5_COMPACT_PARAMS,
    OuterFriParams::ULTRA_COMPACT_400KB_ZK_LB5
  );
  assert_outer_fri_matches_lean(
    &source,
    "AIUR_LB5_DEFAULT_PARAMS",
    AIUR_LB5_DEFAULT_PARAMS,
    "ep1BalancedLb5CommitmentParameters",
    "ep1BalancedLb5FriParameters",
  );
  assert_outer_fri_matches_lean(
    &source,
    "AIUR_LB5_FAST_PARAMS",
    AIUR_LB5_FAST_PARAMS,
    "ep1FastLb5CommitmentParameters",
    "ep1FastLb5FriParameters",
  );
  assert_outer_fri_matches_lean(
    &source,
    "AIUR_LB5_COMPACT_PARAMS",
    AIUR_LB5_COMPACT_PARAMS,
    "ep1CompactLb5CommitmentParameters",
    "ep1CompactLb5FriParameters",
  );

  // Check the Stage-1 pinning and v6 protocol constants. `ep1Stage1PinningV6`
  // is the flag of the pinned Endpoint 1 outer form (`Ep1PureVerifier`); the
  // shipped Aiur v3 shrinker writes its outer proof as one unpinned shard.
  assert_eq!(
    parse_nat_def(&source, "ep1Stage1PinningV6"),
    stark_key::security::STAGE_1_PINNING_V6,
    "ep1Stage1PinningV6 mismatch"
  );
  assert_eq!(
    parse_nat_def(&source, "stage1PinningV6"),
    stark_key::security::STAGE_1_PINNING_V6,
    "stage1PinningV6 mismatch"
  );
  assert_eq!(
    parse_nat_def(&source, "extensionDegreeV6"),
    stark_key::security::EXTENSION_DEGREE_V6,
    "extensionDegreeV6 mismatch"
  );
  assert_eq!(
    parse_nat_def(&source, "protocolVersionV6"),
    stark_key::security::PROTOCOL_VERSION_V6,
    "protocolVersionV6 mismatch"
  );
}

#[test]
fn ep1_all_admitted_transparent_profiles_are_mirrored() {
  // Adding a new transparent EP1 profile to `AIUR_PROFILES` or
  // `AIUR_PROFILE_NAMES` without mirroring it in `Ix/Aiur/Parameters.lean`
  // must fail this test immediately.
  assert_eq!(
    AIUR_PROFILE_NAMES,
    [
      ("balanced", AIUR_DEFAULT_PARAMS),
      ("fast", AIUR_FAST_PARAMS),
      ("compact", AIUR_COMPACT_PARAMS),
      ("balanced-lb5", AIUR_LB5_DEFAULT_PARAMS),
      ("fast-lb5", AIUR_LB5_FAST_PARAMS),
      ("compact-lb5", AIUR_LB5_COMPACT_PARAMS),
    ]
  );

  let transparent_profiles: Vec<OuterFriParams> = AIUR_PROFILES
    .iter()
    .filter_map(|&(mode, params)| {
      (mode == ShrinkMode::Stark128).then_some(params)
    })
    .collect();
  assert_eq!(
    transparent_profiles,
    vec![AIUR_DEFAULT_PARAMS, AIUR_FAST_PARAMS, AIUR_COMPACT_PARAMS],
    "admitted transparent EP1 profiles drifted from the three mirrored Lean profiles"
  );

  let transparent_lb5_profiles: Vec<OuterFriParams> = AIUR_TILING2_PROFILES
    .iter()
    .filter_map(|&(mode, params)| {
      (mode == ShrinkMode::Stark128).then_some(params)
    })
    .collect();
  assert_eq!(
    transparent_lb5_profiles,
    vec![
      AIUR_LB5_DEFAULT_PARAMS,
      AIUR_LB5_FAST_PARAMS,
      AIUR_LB5_COMPACT_PARAMS,
    ],
    "admitted transparent lb=5 EP1 profiles drifted from the three mirrored Lean profiles"
  );
}

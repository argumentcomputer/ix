import MultiStark.Program
import MultiStark.Package
import MultiStark.FunctionGroups

/-! # FRI-tailored aggressive function grouping for Endpoint 1 STARK compression

Unlike BN254/BLS12-381 KZG (where ultra-narrow `W = 8` tiling minimizes G1 column
commitments), Goldilocks `Fp^3` FRI STARK proof size is dominated by:
1. Per-query opened columns (`stage_1 + stage_2 + quotient + preprocessed` across all
   active circuits, multiplied by `num_queries` and DEEP OOD openings).
2. Number of distinct committed trace heights and FRI commit rounds.

Keeping ~35+ separate verifier function circuits (as in `MultiStark.functionGroups`,
which optimizes for FFT throughput under `lb = 2` aggregation) inflates `stage_2` and
quotient columns by `~35 * (stage_2_acc + 3..6 * q_deg)` under `v6` and `v6-zk`!

`starkShrinkFunctionGroups` collapses all `CompressWrap::verify_root` verifier functions
into **6 width-balanced groups + 2 isolated singletons** (`CompressWrap::verify_root` as
entry and `Blake3::compress` as the single ~500-column hot circuit, keeping narrow hot
loops unbloated). Combined with Lean `WideExport` (`lean-wide-v1`, fixed-address scalar
ROMs with zero `MEMSEG` leakage), FRI-arity height alignment (`max_log_arity = 3`,
`log_final_poly_len = 8`), and `compact_codec`, this yields a 100% Lean-compiled Aiur
Endpoint 1 STARK shrinker with zero hand-written circuits. -/

namespace MultiStark
open Aiur

-- Re-verify the exact CompressWrap program against the Goldilocks libraries.
#aiur_check libraries.append compressWrapSource

/-- Aggressive FRI-tailored function grouping policy for Endpoint 1 (`--stark-128` and
`--stark-128-zk`) over `CompressWrap::verify_root` (and `MultiStark::verify_multi_stark_proof`).

Every function name is verified against `MultiStark/MultiStark/Modules/*.lean` and
`MultiStark/MultiStark/FunctionGroups.lean`. Physical deduplication is resolved before
grouping; any inlined member is skipped and entrypoints (`CompressWrap::verify_root`,
or `MultiStark::verify_multi_stark_proof` when selected as entry) automatically retain
singleton circuits. `Blake3::compress` is intentionally left ungrouped so its ~500-column
compression state does not bloat narrow loops. -/
def starkShrinkFunctionGroups : List (String × List String) := [
  -- Group 0: High-frequency narrow arithmetic, row selection, and list-length loops.
  ("shrink_narrow_hot", [
    "Pcs::rows_pop",
    "Pcs::select_rows",
    "Pcs::select_rows_le",
    "Pcs::ro_fold_1pt",
    "Pcs::ro_fold_2pt",
    "Pcs::ro_fold_3pt",
    "Pcs::bucket_update_1pt",
    "Pcs::bucket_update_2pt",
    "Pcs::bucket_update_3pt",
    "ProofDeserialize::read_u64_vec_n",
    "SystemDeserialize::read_vk_u8",
    "SystemDeserialize::read_vk_u16",
    "UInt32::less_than_fields",
    "UInt64::eq",
    "StarkVerifier::assert_same_limbs",
    "StarkVerifier::assert_same_claims",
    "${\"name\":\"Lists::length\",\"types\":[{\"array\":{\"element\":\"field\",\"length\":8}}]}"
  ]),
  -- Group 1: Byte-stream IO, deserialization inner loops, and byte packing.
  ("shrink_stream_io", [
    "StarkIO::read_byte_stream",
    "Blake3::compress_chunks",
    "StarkHash::b3_dk_compress_chunks",
    "Blake3::pad_block",
    "ProofDeserialize::read_count_at",
    "ProofDeserialize::read_u8",
    "ProofDeserialize::read_u8_at",
    "ProofDeserialize::read_u64",
    "ProofDeserialize::read_u64_vec",
    "ProofDeserialize::read_u64_vec_vec_n",
    "ProofDeserialize::read_u64_vec_vec_vec_n",
    "ProofDeserialize::read_ext_vec",
    "ProofDeserialize::read_ext_vec_n",
    "ProofDeserialize::read_digest_vec_at_n",
    "StarkVerifier::b8_onto",
    "StarkHash::b3_w4_onto",
    "StarkVerifier::limbs_onto",
    "StarkVerifier::rev_onto",
    "StarkVerifier::cons8",
    "SystemDeserialize::read_vk_tag",
    "SystemDeserialize::read_nodes_n",
    "SystemDeserialize::read_node_ids_n",
    "SystemDeserialize::read_sys_lookups_n"
  ]),
  -- Group 2: Wide BLAKE3 block/layer drivers and MMCS Merkle frontier verification
  -- (excluding `Blake3::compress`, which stays an isolated singleton).
  ("shrink_blake3_mid", [
    "Blake3::hash_blocks",
    "Blake3::take_block",
    "Blake3::finish",
    "Blake3::bytes_to_block",
    "Blake3::compress_block",
    "Blake3::compress_layer",
    "Blake3::next_layer",
    "StarkHash::b3_dk_hash_blocks",
    "StarkHash::b3_dk_finish",
    "StarkHash::b3_dk_compress_layer",
    "StarkHash::b3_dk_next_layer",
    "StarkHash::b3_rows_chunks",
    "StarkHash::digest_eq",
    "Mmcs::mmcs_compress",
    "Mmcs::mmcs_verify_multi",
    "Mmcs::frontier_leaves",
    "Mmcs::frontier_sort",
    "Mmcs::frontier_split",
    "Mmcs::frontier_merge",
    "Mmcs::frontier_level",
    "Mmcs::frontier_fold",
    "Pcs::leaf_hash_at",
    "Pcs::compress_ordered",
    "Pcs::inject_maybe"
  ]),
  -- Group 3: FRI query loop, tensor batching weights, and PCS opening verification.
  ("shrink_pcs_fri", [
    "Pcs::open_batch_2pt",
    "Pcs::open_batch_3pt",
    "Pcs::open_quotient",
    "Pcs::open_prep",
    "Pcs::open_prep_3pt",
    "Pcs::append_pin_rows",
    "Pcs::fri_fold2",
    "Pcs::eg3_inv_nonzero",
    "Pcs::exp_by_bits",
    "Pcs::bits_to_num",
    "Pcs::glist_rev",
    "Pcs::finalize_buckets",
    "Pcs::build_init_buckets",
    "Pcs::build_height_infos",
    "Pcs::verify_one_query",
    "Pcs::verify_query",
    "Pcs::query_loop",
    "Pcs::rollin",
    "Pcs::verify_commit_multi",
    "Pcs::peel_step_sibs",
    "Pcs::peel_round_rows",
    "Pcs::extract_step_sibs",
    "Pcs::drop_index_bits",
    "Pcs::sample_query_indices",
    "Pcs::pcs_betas",
    "Pcs::pcs_check_witness",
    "Pcs::ext_row_onto",
    "Pcs::points_onto",
    "Pcs::round_onto",
    "Pcs::prep_count",
    "Pcs::obs_log_arities",
    "Pcs::heights_all",
    "Pcs::heights_prep",
    "Pcs::heights_max",
    "Pcs::heights_fit",
    "Pcs::has_height",
    "Pcs::insert_height_desc",
    "Pcs::collect_heights_desc",
    "Pcs::round_max_width",
    "Pcs::openings_at_height",
    "Pcs::max_openings_across_heights",
    "Pcs::tensor_num_challenges_loop",
    "Pcs::sample_ext_n",
    "Pcs::scale_ext_list",
    "Pcs::take_ext_list",
    "Pcs::tensor_weights_loop"
  ]),
  -- Group 4: OOD constraint-graph evaluation, LogUp steps, and Fiat-Shamir transcript.
  ("shrink_ood_eval", [
    "StarkVerifier::eval_at",
    "StarkVerifier::fold_roots",
    "StarkVerifier::ood_fold",
    "StarkVerifier::ood_loop",
    "StarkVerifier::logup_steps_fold",
    "StarkVerifier::logup_fingerprint",
    "StarkVerifier::triple_mul",
    "StarkVerifier::from_ext_basis",
    "StarkVerifier::reconstruct_ext_row",
    "StarkVerifier::quotient_eval",
    "StarkVerifier::quotient_degree_of",
    "StarkVerifier::fingerprint_vals",
    "StarkVerifier::claims_acc",
    "StarkVerifier::messages_acc",
    "StarkVerifier::last_acc",
    "StarkVerifier::ext_exp_pow2",
    "StarkVerifier::pinning_heights_ok",
    "StarkVerifier::split_pins",
    "StarkVerifier::shard_pins_ok",
    "StarkVerifier::pins_ok",
    "StarkVerifier::two_adic_gen",
    "StarkVerifier::pow2",
    "Transcript::ch_sample8",
    "Transcript::ch_sample_field",
    "Transcript::ch_sample_ext",
    "Transcript::ch_sample_bits",
    "Transcript::batch_fiat_shamir",
    "Transcript::shard_fiat_shamir"
  ]),
  -- Group 5: Cold control flow, preamble validation, outer headers, and list helpers.
  ("shrink_cold_control", [
    "MultiStark::verify_multi_stark_proof",
    "UInt64::is_zero",
    "UInt64::wrapping_succ",
    "UInt64::to_field",
    "ProofDeserialize::read_count",
    "ProofDeserialize::read_u8_vec_n",
    "ProofDeserialize::read_digest_vec_at",
    "ProofDeserialize::read_ext_vec_vec",
    "ProofDeserialize::read_ext_vec_vec_n",
    "ProofDeserialize::read_opened_round",
    "ProofDeserialize::read_opened_round_n",
    "ProofDeserialize::read_merkle_cap_vec_n",
    "ProofDeserialize::read_batch_opening_vec_n",
    "ProofDeserialize::read_commit_phase_step_vec_n",
    "ProofDeserialize::read_active_n",
    "ProofDeserialize::read_preprocessed",
    "ProofDeserialize::read_proof",
    "ProofDeserialize::assert_u64_list_lt_p",
    "ProofDeserialize::assert_u64_list_list_lt_p",
    "ProofDeserialize::read_header_vec_n",
    "ProofDeserialize::read_message_vec_n",
    "ProofDeserialize::read_proof_vec_n",
    "SystemDeserialize::read_vk_u16_limb",
    "SystemDeserialize::read_vk_u32_limb",
    "SystemDeserialize::read_vk_u64",
    "SystemDeserialize::read_field",
    "SystemDeserialize::read_vk_cap_n",
    "SystemDeserialize::lookup_groups_count",
    "SystemDeserialize::read_sys_circuits_n",
    "SystemDeserialize::read_opt_commit",
    "SystemDeserialize::read_opt_idx_n",
    "StarkVerifier::cap_onto",
    "StarkVerifier::log_degrees_onto",
    "StarkVerifier::take_bits",
    "StarkVerifier::snoc_b8",
    "StarkVerifier::snoc_cap",
    "StarkVerifier::accs_onto",
    "StarkVerifier::active_onto",
    "StarkVerifier::assert_bits",
    "StarkVerifier::select_active_circuits",
    "StarkVerifier::select_active_prep",
    "StarkVerifier::count_onto",
    "StarkVerifier::claims_onto",
    "StarkVerifier::claims_onto_each",
    "StarkVerifier::header_onto",
    "StarkVerifier::headers_onto",
    "StarkVerifier::messages_onto",
    "StarkVerifier::messages_onto_each",
    "StarkVerifier::assert_same_bits",
    "StarkVerifier::assert_same_u8s",
    "StarkVerifier::assert_same_cap",
    "StarkVerifier::log_degree_ok",
    "StarkVerifier::assert_log_degrees_ok",
    "StarkVerifier::count_ones",
    "StarkVerifier::assert_shard_count_ok",
    "StarkVerifier::at_most_row_bound",
    "SystemDeserialize::plain_prefix_len",
    "SystemDeserialize::u64_max",
    "SystemDeserialize::circuit_zeta_ub",
    "SystemDeserialize::assert_pinning_budget",
    "SystemDeserialize::circuits_pinning_stats",
    "SystemDeserialize::assert_pinning_ok",
    "StarkVerifier::claims_stats",
    "StarkVerifier::headers_claims_stats",
    "StarkVerifier::rom_lanes_of",
    "StarkVerifier::pair_in_list",
    "StarkVerifier::aff_terms_scale",
    "StarkVerifier::aff_terms_add",
    "StarkVerifier::aff_terms_eq",
    "StarkVerifier::aff_drop_power",
    "StarkVerifier::aff_lookup_small",
    "StarkVerifier::aff_lookup_jumps",
    "StarkVerifier::build_affs",
    "StarkVerifier::aff_terms_match_actives",
    "StarkVerifier::find_memseg_cand_w",
    "StarkVerifier::rom_payload_match",
    "StarkVerifier::has_lookup_rom_pull",
    "StarkVerifier::has_lookup_memseg",
    "StarkVerifier::check_vec_rom_lookups",
    "StarkVerifier::node_is_addr_step",
    "StarkVerifier::node_is_trans_and_next",
    "StarkVerifier::has_zero_rom_eq",
    "StarkVerifier::check_vec_rom_zeros",
    "StarkVerifier::circuit_memseg_width",
    "StarkVerifier::aff_uniform_vars",
    "StarkVerifier::aff_drop_term",
    "StarkVerifier::aff_nodes_append",
    "StarkVerifier::collect_mul_factors",
    "StarkVerifier::aff_node_in_list",
    "StarkVerifier::aff_drop_all_cols",
    "StarkVerifier::check_mbool_pair",
    "StarkVerifier::check_le_sum_pair",
    "StarkVerifier::process_pair_dir",
    "StarkVerifier::process_pair",
    "StarkVerifier::scan_zeros_facts",
    "StarkVerifier::scan_vbool_lite",
    "StarkVerifier::zwo_step_inner",
    "StarkVerifier::zwo_step",
    "StarkVerifier::zwo_close",
    "StarkVerifier::aff_terms_zwo",
    "StarkVerifier::try_lift_triple_perm",
    "StarkVerifier::lift_triples",
    "StarkVerifier::all_in_list",
    "StarkVerifier::add_pairs_with",
    "StarkVerifier::add_clique_pairs",
    "StarkVerifier::add_zwo_list",
    "StarkVerifier::split_lin_sb",
    "StarkVerifier::lift_lins",
    "StarkVerifier::lift_excls",
    "StarkVerifier::lift_tags_inner",
    "StarkVerifier::lift_tags",
    "StarkVerifier::lift_zaffs_zwo",
    "StarkVerifier::lift_mbools_cliques",
    "StarkVerifier::cols_eq",
    "StarkVerifier::cols_in_list",
    "StarkVerifier::add_cross_pairs",
    "StarkVerifier::lift_m_excls",
    "StarkVerifier::lift_le_sums_inner",
    "StarkVerifier::lift_le_sums",
    "StarkVerifier::build_bool_facts",
    "StarkVerifier::build_bool_facts_lite",
    "StarkVerifier::collect_ancestors",
    "StarkVerifier::anc_disj_one",
    "StarkVerifier::anc_disj_lists",
    "StarkVerifier::all_disj_with",
    "StarkVerifier::all_pairs_disjoint",
    "StarkVerifier::aff_drop_zeros",
    "StarkVerifier::push_copies",
    "StarkVerifier::partition_aff_terms",
    "StarkVerifier::insert_clique",
    "StarkVerifier::build_cliques",
    "StarkVerifier::sum_cliques_ub",
    "StarkVerifier::push_buckets",
    "StarkVerifier::expand_pos_buckets",
    "StarkVerifier::place_neg_in_buckets",
    "StarkVerifier::match_all_negs",
    "StarkVerifier::has_zwo_aff",
    "StarkVerifier::aff_nonneg_ub_core",
    "StarkVerifier::score_mbool_peel",
    "StarkVerifier::pick_best_mbool",
    "StarkVerifier::peel_mbools_loop",
    "StarkVerifier::aff_nonneg_ub",
    "StarkVerifier::node_nonneg_ub",
    "StarkVerifier::node_is_main_cur",
    "StarkVerifier::node_is_neg_main_cur",
    "StarkVerifier::call_pull_weight",
    "StarkVerifier::circuit_lane_pulls_loop",
    "StarkVerifier::circuit_unseg_rom_loop",
    "StarkVerifier::circuit_row_weights",
    "StarkVerifier::build_refs_main",
    "StarkVerifier::args_ref_main",
    "StarkVerifier::lookups_ref_main_arg",
    "StarkVerifier::circuit_forbidden_memseg_loop",
    "StarkVerifier::sys_has_canon_rom",
    "StarkVerifier::sys_has_forbidden_memseg_loop",
    "StarkVerifier::assert_no_forbidden_memseg",
    "StarkVerifier::circuit_unseg_rom_lks_loop",
    "StarkVerifier::circuit_has_unsegmented_rom",
    "StarkVerifier::sys_has_unsegmented_rom",
    "StarkVerifier::assert_unsegmented_rom_shards_ok",
    "StarkVerifier::field_in_list",
    "StarkVerifier::system_rom_widths",
    "StarkVerifier::shard_rows",
    "StarkVerifier::batch_rows",
    "StarkVerifier::lookups_ok",
    "StarkVerifier::assert_batch_bounds",
    "StarkVerifier::three_limbs",
    "StarkVerifier::le_step",
    "StarkVerifier::bytes8_le",
    "StarkVerifier::assert_closure_pairs_n",
    "StarkVerifier::assert_closure_pairs",
    "StarkVerifier::assert_closure_widths_loop",
    "StarkVerifier::assert_closure_widths_ok",
    "StarkVerifier::verify_shard",
    "StarkVerifier::verify_shards",
    "StarkVerifier::batch_claims",
    "StarkVerifier::verify_batch",
    "StarkVerifier::read_claims_n",
    "StarkVerifier::read_claim_vals_n",
    "${\"name\":\"Lists::is_empty\",\"types\":[\"field\"]}",
    "${\"name\":\"Lists::length\",\"types\":[\"field\"]}",
    "${\"name\":\"Lists::length\",\"types\":[{\"named\":{\"args\":[],\"name\":\"ProofDeserialize::Proof\"}}]}",
    "${\"name\":\"Lists::length\",\"types\":[{\"named\":{\"args\":[],\"name\":\"ProofDeserialize::BatchMessage\"}}]}",
    "${\"name\":\"Lists::length\",\"types\":[{\"named\":{\"args\":[],\"name\":\"SystemDeserialize::SysCircuit\"}}]}",
    "${\"name\":\"Lists::length\",\"types\":[{\"named\":{\"args\":[],\"name\":\"ProofDeserialize::ShardHeader\"}}]}",
    "${\"name\":\"Lists::length\",\"types\":[{\"named\":{\"args\":[],\"name\":\"ProofDeserialize::CommitPhaseMultiStep\"}}]}",
    "${\"name\":\"Lists::length\",\"types\":[{\"named\":{\"args\":[],\"name\":\"SystemDeserialize::SysLookup\"}}]}",
    "${\"name\":\"Lists::concat\",\"types\":[\"field\"]}",
    "${\"name\":\"Lists::concat\",\"types\":[{\"array\":{\"element\":\"field\",\"length\":3}}]}",
    "${\"name\":\"Lists::concat\",\"types\":[{\"array\":{\"element\":\"field\",\"length\":8}}]}",
    "${\"name\":\"Lists::lookup\",\"types\":[{\"array\":{\"element\":\"field\",\"length\":3}}]}",
    "${\"name\":\"Lists::lookup\",\"types\":[{\"named\":{\"args\":[],\"name\":\"SystemDeserialize::SysNode\"}}]}",
    "${\"name\":\"Lists::lookup\",\"types\":[{\"ptr\":{\"target\":{\"array\":{\"element\":{\"array\":{\"element\":\"field\",\"length\":8}},\"length\":4}}}}]}",
    "${\"name\":\"Lists::drop\",\"types\":[{\"array\":{\"element\":\"field\",\"length\":3}}]}",
    "${\"name\":\"Lists::drop\",\"types\":[{\"named\":{\"args\":[],\"name\":\"SystemDeserialize::SysNode\"}}]}",
    "${\"name\":\"Lists::drop\",\"types\":[{\"ptr\":{\"target\":{\"array\":{\"element\":{\"array\":{\"element\":\"field\",\"length\":8}},\"length\":4}}}}]}"
  ])
]

/-- Check that every group name is distinct, every member function appears in at most one
group, and neither the entry `CompressWrap::verify_root` nor the ultra-wide hot circuit
`Blake3::compress` is merged into a group. -/
def starkShrinkGroupsWellFormed : Bool :=
  let groupNames := starkShrinkFunctionGroups.map Prod.fst
  let allMembers := starkShrinkFunctionGroups.flatMap Prod.snd
  groupNames.length == groupNames.eraseDups.length &&
  allMembers.length == allMembers.eraseDups.length &&
  starkShrinkFunctionGroups.all (fun (_, ms) => ms.length ≥ 2) &&
  !allMembers.contains "CompressWrap::verify_root" &&
  !allMembers.contains "Blake3::compress"

#guard starkShrinkGroupsWellFormed

/-- Identity digest of the FRI-tailored StarkShrink package: commits to both
`compressWrapDigest` (program + libraries) and `starkShrinkFunctionGroups`. -/
def starkShrinkDigest : String :=
  aiur_eval% hexDigest (s!"ix/stark-shrink/v1\n{compressWrapDigest}\n{reprStr starkShrinkFunctionGroups}")

/-- Compile the FRI-tailored `CompressWrap::verify_root` `.ixa` package using
`starkShrinkFunctionGroups` and the verified depth pass. -/
def compileStarkShrinkPackage (trace : Bool := true) : IO ByteArray :=
  compileCompressWrapPackage starkShrinkFunctionGroups trace

/-- Compile the FRI-tailored `MultiStark::verify_multi_stark_proof` `.ixa` package
using `starkShrinkFunctionGroups` (used for 1-hop direct shrinking when the caller
binds `(inner_vk_digest, claim_digest)` directly without the `CompressWrap` statement
prefix). -/
def compileStarkShrinkVerifierPackage (trace : Bool := true) : IO ByteArray :=
  compilePackage false starkShrinkFunctionGroups trace

end MultiStark
